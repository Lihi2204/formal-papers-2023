module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Mantas Ališauskas, Giedrius
   Alkauskas, Valdas Dičiūnas, "Full Grid Lattice Polygons with Maximal Sum of Squares of
   Edge-Lengths", arXiv:2311.03011, https://arxiv.org/abs/2311.03011. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_03011.FjordPolygons

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Main Lower Bound Theorem, Proposition 2 Repair, and Conjecture Disproof

Formalizes the main theorem of the paper, the sharp domain repair and counterexample for
Proposition 2 Part 2, and the counterexample disproving the Main Conjecture:

1. `seqAlphaNum` and `seqAlpha`: the 9-branch piecewise polynomial sequence $\alpha(n)$ modulo $9$,
   its divisibility `dvd_seqAlphaNum`, its exact rational form `seqAlpha_cast_eq`, and its
   identification `seqAlpha_eq_fjordFormula` with `fjordFormula n ((n - 3) / 3) ((n - 2) / 3)`
   for $n \ge 3$.
2. Main Theorem (`seqAlpha_le_seqA`, `seqAlpha_le_seqA_real`): $\alpha(n) \le a(n)$ for $n \ge 9$.
3. Proposition 2 Part 2 sharp repair (`fjordFormula_le_thirds_of_le_nineteen`) for $9 \le n \le 19$
   and counterexample (`fjordFormula_twenty_five_five_gt`, `not_fjordFormula_max_at_thirds`) at
   $n = 20$, where $s(20; 5, 5) = 41894 > 41884 = s(20; 5, 6)$.
4. Disproof of the Main Conjecture (`fortyOneEightNineFour_le_seqA_twenty`, `seqAlpha_twenty_eq`,
   `not_seqA_eq_seqAlpha_forall`, `not_seqA_eq_seqAlpha_int`): at $n = 20$,
   $a(20) \ge 41894 > 41884 = \alpha(20)$.

## Main declarations

* `Papers.arxiv_2311_03011.seqAlphaNum`, `Papers.arxiv_2311_03011.seqAlpha`: numerator and
  integer-valued lower-bound sequence $\alpha(n)$.
* `Papers.arxiv_2311_03011.seqAlpha_cast_eq`: exact rational formula modulo $9$.
* `Papers.arxiv_2311_03011.seqAlpha_eq_fjordFormula`: equivalence with the third-diagonal fjord
  parameterization for $n \ge 3$.
* `Papers.arxiv_2311_03011.seqAlpha_le_seqA`, `Papers.arxiv_2311_03011.seqAlpha_le_seqA_real`:
  Main Theorem lower bound $\alpha(n) \le a(n)$ for $n \ge 9$.
* `Papers.arxiv_2311_03011.fjordFormula_le_thirds_of_le_nineteen`,
  `Papers.arxiv_2311_03011.not_fjordFormula_max_at_thirds`: sharp $9 \le n \le 19$ repair and
  $n = 20$ counterexample for Proposition 2 Part 2.
* `Papers.arxiv_2311_03011.not_seqA_eq_seqAlpha_forall`: disproof of the Main Conjecture.

## Source correspondence

* `full-grid.tex` Section 1.2 (`lines 183-205`): Main Theorem.
* `full-grid.tex` Section 1.3 (`lines 216-217`): Main Conjecture.
* `full-grid.tex` Section 3.2 (`lines 323-332`): Proposition 2.

## Formalization Notes

* `full-grid.tex` (`line 331`): Proposition 2 Part 2 claims that
  $s(n; p, q)$ is maximized at $p = \lfloor (n - 3) / 3 \rfloor$ and
  $q = \lfloor (n - 2) / 3 \rfloor$ for all $n \ge 9$. This holds for $9 \le n \le 19$ but fails
  at $n = 20$, where $s(20; 5, 5) = 41894 > 41884 = s(20; 5, 6)$.
* `full-grid.tex` (`lines 216-217`): the Main Conjecture
  $a(n) = \alpha(n)$ for all $n \ge 9$ is false because $a(20) \ge s(20; 5, 5) = 41894 > 41884
  = \alpha(20)$.
-/

public section

namespace Papers.arxiv_2311_03011

/-! ### The sequence `seqAlpha` modulo 9 -/

/-- Numerator `729 * α(n)` of the main lower-bound sequence in the Main Theorem. -/
def seqAlphaNum (n : ℕ) : ℤ :=
  216 * (n : ℤ) ^ 4 - 464 * (n : ℤ) ^ 3 +
    if n % 9 = 0 then -972 * (n : ℤ) ^ 2 + 4374 * (n : ℤ) - 1458
    else if n % 9 = 1 then -876 * (n : ℤ) ^ 2 + 2766 * (n : ℤ) - 1642
    else if n % 9 = 2 then -924 * (n : ℤ) ^ 2 + 2838 * (n : ℤ) - 1724
    else if n % 9 = 3 then -972 * (n : ℤ) ^ 2 + 4266 * (n : ℤ) - 1728
    else if n % 9 = 4 then -876 * (n : ℤ) ^ 2 + 2658 * (n : ℤ) - 1804
    else if n % 9 = 5 then -924 * (n : ℤ) ^ 2 + 2622 * (n : ℤ) - 1400
    else if n % 9 = 6 then -972 * (n : ℤ) ^ 2 + 4266 * (n : ℤ) - 1188
    else if n % 9 = 7 then -876 * (n : ℤ) ^ 2 + 2658 * (n : ℤ) - 1264
    else -924 * (n : ℤ) ^ 2 + 2838 * (n : ℤ) - 1292

/-- Definitional equation for `seqAlphaNum`. -/
lemma seqAlphaNum_def (n : ℕ) :
    seqAlphaNum n =
      216 * (n : ℤ) ^ 4 - 464 * (n : ℤ) ^ 3 +
        if n % 9 = 0 then -972 * (n : ℤ) ^ 2 + 4374 * (n : ℤ) - 1458
        else if n % 9 = 1 then -876 * (n : ℤ) ^ 2 + 2766 * (n : ℤ) - 1642
        else if n % 9 = 2 then -924 * (n : ℤ) ^ 2 + 2838 * (n : ℤ) - 1724
        else if n % 9 = 3 then -972 * (n : ℤ) ^ 2 + 4266 * (n : ℤ) - 1728
        else if n % 9 = 4 then -876 * (n : ℤ) ^ 2 + 2658 * (n : ℤ) - 1804
        else if n % 9 = 5 then -924 * (n : ℤ) ^ 2 + 2622 * (n : ℤ) - 1400
        else if n % 9 = 6 then -972 * (n : ℤ) ^ 2 + 4266 * (n : ℤ) - 1188
        else if n % 9 = 7 then -876 * (n : ℤ) ^ 2 + 2658 * (n : ℤ) - 1264
        else -924 * (n : ℤ) ^ 2 + 2838 * (n : ℤ) - 1292 := by rfl

/-- Integer-valued lower-bound sequence $\alpha(n) = \mathrm{seqAlphaNum}(n) / 729$. -/
def seqAlpha (n : ℕ) : ℤ := seqAlphaNum n / 729

/-- Definitional equation for `seqAlpha`. -/
lemma seqAlpha_def (n : ℕ) : seqAlpha n = seqAlphaNum n / 729 := by rfl

private lemma seqAlphaNum_r0 (q : ℕ) :
    seqAlphaNum (9 * q) =
      729 * (1944 * (q : ℤ) ^ 4 - 464 * (q : ℤ) ^ 3 - 108 * (q : ℤ) ^ 2 + 54 * (q : ℤ) - 2) := by
  rw [seqAlphaNum_def]
  have hr : (9 * q) % 9 = 0 := by omega
  simp only [hr, ↓reduceIte]; push_cast; ring

private lemma seqAlphaNum_r1 (q : ℕ) :
    seqAlphaNum (9 * q + 1) =
      729 * (1944 * (q : ℤ) ^ 4 + 400 * (q : ℤ) ^ 3 - 108 * (q : ℤ) ^ 2 + 6 * (q : ℤ)) := by
  rw [seqAlphaNum_def]
  have hr : (9 * q + 1) % 9 = 1 := by omega
  simp only [hr]; norm_num; ring

private lemma seqAlphaNum_r2 (q : ℕ) :
    seqAlphaNum (9 * q + 2) =
      729 * (1944 * (q : ℤ) ^ 4 + 1264 * (q : ℤ) ^ 3 + 164 * (q : ℤ) ^ 2 + 6 * (q : ℤ)) := by
  rw [seqAlphaNum_def]
  have hr : (9 * q + 2) % 9 = 2 := by omega
  simp only [hr]; norm_num; ring

private lemma seqAlphaNum_r3 (q : ℕ) :
    seqAlphaNum (9 * q + 3) =
      729 * (1944 * (q : ℤ) ^ 4 + 2128 * (q : ℤ) ^ 3 + 724 * (q : ℤ) ^ 2 +
        114 * (q : ℤ) + 10) := by
  rw [seqAlphaNum_def]
  have hr : (9 * q + 3) % 9 = 3 := by omega
  simp only [hr]; norm_num; ring

private lemma seqAlphaNum_r4 (q : ℕ) :
    seqAlphaNum (9 * q + 4) =
      729 * (1944 * (q : ℤ) ^ 4 + 2992 * (q : ℤ) ^ 3 + 1588 * (q : ℤ) ^ 2 +
        354 * (q : ℤ) + 28) := by
  rw [seqAlphaNum_def]
  have hr : (9 * q + 4) % 9 = 4 := by omega
  simp only [hr]; norm_num; ring

private lemma seqAlphaNum_r5 (q : ℕ) :
    seqAlphaNum (9 * q + 5) =
      729 * (1944 * (q : ℤ) ^ 4 + 3856 * (q : ℤ) ^ 3 + 2724 * (q : ℤ) ^ 2 +
        822 * (q : ℤ) + 90) := by
  rw [seqAlphaNum_def]
  have hr : (9 * q + 5) % 9 = 5 := by omega
  simp only [hr]; norm_num; ring

private lemma seqAlphaNum_r6 (q : ℕ) :
    seqAlphaNum (9 * q + 6) =
      729 * (1944 * (q : ℤ) ^ 4 + 4720 * (q : ℤ) ^ 3 + 4148 * (q : ℤ) ^ 2 +
        1594 * (q : ℤ) + 232) := by
  rw [seqAlphaNum_def]
  have hr : (9 * q + 6) % 9 = 6 := by omega
  simp only [hr]; norm_num; ring

private lemma seqAlphaNum_r7 (q : ℕ) :
    seqAlphaNum (9 * q + 7) =
      729 * (1944 * (q : ℤ) ^ 4 + 5584 * (q : ℤ) ^ 3 + 5876 * (q : ℤ) ^ 2 +
        2698 * (q : ℤ) + 458) := by
  rw [seqAlphaNum_def]
  have hr : (9 * q + 7) % 9 = 7 := by omega
  simp only [hr]; norm_num; ring

private lemma seqAlphaNum_r8 (q : ℕ) :
    seqAlphaNum (9 * q + 8) =
      729 * (1944 * (q : ℤ) ^ 4 + 6448 * (q : ℤ) ^ 3 + 7876 * (q : ℤ) ^ 2 +
        4214 * (q : ℤ) + 836) := by
  rw [seqAlphaNum_def]
  have hr : (9 * q + 8) % 9 = 8 := by omega
  simp only [hr]; norm_num; ring

/-- `729` divides `seqAlphaNum n` for every `n : ℕ`. -/
lemma dvd_seqAlphaNum (n : ℕ) : (729 : ℤ) ∣ seqAlphaNum n := by
  set q : ℕ := n / 9
  have hrem : n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 3 ∨ n % 9 = 4 ∨
      n % 9 = 5 ∨ n % 9 = 6 ∨ n % 9 = 7 ∨ n % 9 = 8 := by omega
  rcases hrem with hr | hr | hr | hr | hr | hr | hr | hr | hr
  · rw [show n = 9 * q by omega, seqAlphaNum_r0]; exact dvd_mul_right 729 _
  · rw [show n = 9 * q + 1 by omega, seqAlphaNum_r1]; exact dvd_mul_right 729 _
  · rw [show n = 9 * q + 2 by omega, seqAlphaNum_r2]; exact dvd_mul_right 729 _
  · rw [show n = 9 * q + 3 by omega, seqAlphaNum_r3]; exact dvd_mul_right 729 _
  · rw [show n = 9 * q + 4 by omega, seqAlphaNum_r4]; exact dvd_mul_right 729 _
  · rw [show n = 9 * q + 5 by omega, seqAlphaNum_r5]; exact dvd_mul_right 729 _
  · rw [show n = 9 * q + 6 by omega, seqAlphaNum_r6]; exact dvd_mul_right 729 _
  · rw [show n = 9 * q + 7 by omega, seqAlphaNum_r7]; exact dvd_mul_right 729 _
  · rw [show n = 9 * q + 8 by omega, seqAlphaNum_r8]; exact dvd_mul_right 729 _

/-- Exact piecewise rational formula for `(seqAlpha n : ℝ)` matching the Main Theorem. -/
theorem seqAlpha_cast_eq (n : ℕ) :
    (seqAlpha n : ℝ) =
      8 / 27 * (n : ℝ) ^ 4 - 464 / 729 * (n : ℝ) ^ 3 +
        if n % 9 = 0 then -(4 / 3) * (n : ℝ) ^ 2 + 6 * (n : ℝ) - 2
        else if n % 9 = 1 then
          -(292 / 243) * (n : ℝ) ^ 2 + 922 / 243 * (n : ℝ) - 1642 / 729
        else if n % 9 = 2 then
          -(308 / 243) * (n : ℝ) ^ 2 + 946 / 243 * (n : ℝ) - 1724 / 729
        else if n % 9 = 3 then -(4 / 3) * (n : ℝ) ^ 2 + 158 / 27 * (n : ℝ) - 64 / 27
        else if n % 9 = 4 then
          -(292 / 243) * (n : ℝ) ^ 2 + 886 / 243 * (n : ℝ) - 1804 / 729
        else if n % 9 = 5 then
          -(308 / 243) * (n : ℝ) ^ 2 + 874 / 243 * (n : ℝ) - 1400 / 729
        else if n % 9 = 6 then -(4 / 3) * (n : ℝ) ^ 2 + 158 / 27 * (n : ℝ) - 44 / 27
        else if n % 9 = 7 then
          -(292 / 243) * (n : ℝ) ^ 2 + 886 / 243 * (n : ℝ) - 1264 / 729
        else -(308 / 243) * (n : ℝ) ^ 2 + 946 / 243 * (n : ℝ) - 1292 / 729 := by
  have hdvd : (729 : ℤ) ∣ seqAlphaNum n := dvd_seqAlphaNum n
  have hmul : (729 : ℝ) * (seqAlpha n : ℝ) = (seqAlphaNum n : ℝ) := by
    rw [seqAlpha_def]
    exact_mod_cast Int.mul_ediv_cancel' hdvd
  apply mul_left_cancel₀ (by norm_num : (729 : ℝ) ≠ 0)
  rw [hmul, seqAlphaNum_def]
  have hrem : n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 3 ∨ n % 9 = 4 ∨
      n % 9 = 5 ∨ n % 9 = 6 ∨ n % 9 = 7 ∨ n % 9 = 8 := by omega
  rcases hrem with hr | hr | hr | hr | hr | hr | hr | hr | hr <;>
    · simp [hr]; ring

private lemma seqBeta_mod0 (t : ℕ) :
    seqBeta (3 * t) =
      24 * (t : ℤ) ^ 4 - 32 * (t : ℤ) ^ 3 + 48 * (t : ℤ) ^ 2 - 54 * (t : ℤ) + 20 := by
  have h1 : (3 * t) % 3 = 0 := by omega
  have h : seqBetaNum (3 * t) =
      27 * (24 * (t : ℤ) ^ 4 - 32 * (t : ℤ) ^ 3 + 48 * (t : ℤ) ^ 2 - 54 * (t : ℤ) + 20) := by
    rw [seqBetaNum_def]; simp only [h1]; norm_num; ring
  rw [seqBeta_def, h, Int.mul_ediv_cancel_left _ (by decide)]

private lemma seqBeta_mod1 (t : ℕ) :
    seqBeta (3 * t + 1) = 24 * (t : ℤ) ^ 4 + 32 * (t : ℤ) ^ 2 - 30 * (t : ℤ) + 6 := by
  have h1 : (3 * t + 1) % 3 = 1 := by omega
  have h : seqBetaNum (3 * t + 1) =
      27 * (24 * (t : ℤ) ^ 4 + 32 * (t : ℤ) ^ 2 - 30 * (t : ℤ) + 6) := by
    rw [seqBetaNum_def]; simp only [h1, ↓reduceIte]; push_cast; ring
  rw [seqBeta_def, h, Int.mul_ediv_cancel_left _ (by decide)]

private lemma seqBeta_mod2 (t : ℕ) :
    seqBeta (3 * t + 2) =
      24 * (t : ℤ) ^ 4 + 32 * (t : ℤ) ^ 3 + 48 * (t : ℤ) ^ 2 - 6 * (t : ℤ) := by
  have h1 : (3 * t + 2) % 3 = 2 := by omega
  have h : seqBetaNum (3 * t + 2) =
      27 * (24 * (t : ℤ) ^ 4 + 32 * (t : ℤ) ^ 3 + 48 * (t : ℤ) ^ 2 - 6 * (t : ℤ)) := by
    rw [seqBetaNum_def]; simp only [h1]; norm_num; ring
  rw [seqBeta_def, h, Int.mul_ediv_cancel_left _ (by decide)]

private lemma gainU_mod0 (s : ℕ) :
    gainU (3 * s) = 16 * (s : ℤ) ^ 3 - 8 * (s : ℤ) ^ 2 - 6 * (s : ℤ) + 3 := by
  rw [gainU_def]
  have h1 : (3 * s) % 3 = 0 := by omega
  have hd : ((3 * s : ℕ) : ℤ) / 3 = (s : ℤ) := by omega
  simp only [h1, hd, ↓reduceIte]

private lemma gainU_mod1 (s : ℕ) :
    gainU (3 * s + 1) = 16 * (s : ℤ) ^ 3 + 8 * (s : ℤ) ^ 2 - 6 * (s : ℤ) + 1 := by
  rw [gainU_def]
  have h1 : (3 * s + 1) % 3 = 1 := by omega
  have hd : ((3 * s + 1 : ℕ) : ℤ) / 3 = (s : ℤ) := by omega
  simp only [h1, hd]; norm_num

private lemma gainU_mod2 (s : ℕ) :
    gainU (3 * s + 2) = 16 * (s : ℤ) ^ 3 + 24 * (s : ℤ) ^ 2 + 6 * (s : ℤ) + 1 := by
  rw [gainU_def]
  have h1 : (3 * s + 2) % 3 = 2 := by omega
  have hd : ((3 * s + 2 : ℕ) : ℤ) / 3 = (s : ℤ) := by omega
  simp only [h1, hd]; norm_num

/-- For `3 ≤ n`, `seqAlpha n` equals `fjordFormula n ((n - 3) / 3) ((n - 2) / 3)`. -/
theorem seqAlpha_eq_fjordFormula {n : ℕ} (hn : 3 ≤ n) :
    seqAlpha n = fjordFormula n ((n - 3) / 3) ((n - 2) / 3) := by
  set q : ℕ := n / 9
  have hrem : n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 2 ∨ n % 9 = 3 ∨ n % 9 = 4 ∨
      n % 9 = 5 ∨ n % 9 = 6 ∨ n % 9 = 7 ∨ n % 9 = 8 := by omega
  rcases hrem with hr | hr | hr | hr | hr | hr | hr | hr | hr
  · obtain ⟨k, hk⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
    have hn' : n = 9 * (k + 1) := by omega
    rw [show (n - 3) / 3 = 3 * k + 2 by omega, show (n - 2) / 3 = 3 * k + 2 by omega,
      hn', seqAlpha_def, seqAlphaNum_r0, Int.mul_ediv_cancel_left _ (by decide), fjordFormula_def]
    rw [show 9 * (k + 1) = 3 * (3 * k + 3) by omega, seqBeta_mod0]
    rw [show 3 * k + 2 + 2 = 3 * (k + 1) + 1 by omega, gainU_mod1]
    rw [show 3 * k + 2 + 1 = 3 * (k + 1) by omega, gainU_mod0]
    push_cast; ring
  · obtain ⟨k, hk⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
    have hn' : n = 9 * (k + 1) + 1 := by omega
    rw [show (n - 3) / 3 = 3 * k + 2 by omega, show (n - 2) / 3 = 3 * k + 2 by omega,
      hn', seqAlpha_def, seqAlphaNum_r1, Int.mul_ediv_cancel_left _ (by decide), fjordFormula_def]
    rw [show 9 * (k + 1) + 1 = 3 * (3 * k + 3) + 1 by omega, seqBeta_mod1]
    rw [show 3 * k + 2 + 2 = 3 * (k + 1) + 1 by omega, gainU_mod1]
    rw [show 3 * k + 2 + 1 = 3 * (k + 1) by omega, gainU_mod0]
    push_cast; ring
  · obtain ⟨k, hk⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
    have hn' : n = 9 * (k + 1) + 2 := by omega
    rw [show (n - 3) / 3 = 3 * k + 2 by omega, show (n - 2) / 3 = 3 * (k + 1) by omega,
      hn', seqAlpha_def, seqAlphaNum_r2, Int.mul_ediv_cancel_left _ (by decide), fjordFormula_def]
    rw [show 9 * (k + 1) + 2 = 3 * (3 * k + 3) + 2 by omega, seqBeta_mod2]
    rw [show 3 * k + 2 + 2 = 3 * (k + 1) + 1 by omega, gainU_mod1]
    push_cast; ring
  · have hn' : n = 9 * q + 3 := by omega
    rw [show (n - 3) / 3 = 3 * q by omega, show (n - 2) / 3 = 3 * q by omega,
      hn', seqAlpha_def, seqAlphaNum_r3, Int.mul_ediv_cancel_left _ (by decide), fjordFormula_def]
    rw [show 9 * q + 3 = 3 * (3 * q + 1) by omega, seqBeta_mod0]
    rw [gainU_mod2, gainU_mod1]
    push_cast; ring
  · have hn' : n = 9 * q + 4 := by omega
    rw [show (n - 3) / 3 = 3 * q by omega, show (n - 2) / 3 = 3 * q by omega,
      hn', seqAlpha_def, seqAlphaNum_r4, Int.mul_ediv_cancel_left _ (by decide), fjordFormula_def]
    rw [show 9 * q + 4 = 3 * (3 * q + 1) + 1 by omega, seqBeta_mod1]
    rw [gainU_mod2, gainU_mod1]
    push_cast; ring
  · have hn' : n = 9 * q + 5 := by omega
    rw [show (n - 3) / 3 = 3 * q by omega, show (n - 2) / 3 = 3 * q + 1 by omega,
      hn', seqAlpha_def, seqAlphaNum_r5, Int.mul_ediv_cancel_left _ (by decide), fjordFormula_def]
    rw [show 9 * q + 5 = 3 * (3 * q + 1) + 2 by omega, seqBeta_mod2]
    rw [gainU_mod2]
    push_cast; ring
  · have hn' : n = 9 * q + 6 := by omega
    rw [show (n - 3) / 3 = 3 * q + 1 by omega, show (n - 2) / 3 = 3 * q + 1 by omega,
      hn', seqAlpha_def, seqAlphaNum_r6, Int.mul_ediv_cancel_left _ (by decide), fjordFormula_def]
    rw [show 9 * q + 6 = 3 * (3 * q + 2) by omega, seqBeta_mod0]
    rw [show 3 * q + 1 + 2 = 3 * (q + 1) by omega, gainU_mod0]
    rw [show 3 * q + 1 + 1 = 3 * q + 2 by omega, gainU_mod2]
    push_cast; ring
  · have hn' : n = 9 * q + 7 := by omega
    rw [show (n - 3) / 3 = 3 * q + 1 by omega, show (n - 2) / 3 = 3 * q + 1 by omega,
      hn', seqAlpha_def, seqAlphaNum_r7, Int.mul_ediv_cancel_left _ (by decide), fjordFormula_def]
    rw [show 9 * q + 7 = 3 * (3 * q + 2) + 1 by omega, seqBeta_mod1]
    rw [show 3 * q + 1 + 2 = 3 * (q + 1) by omega, gainU_mod0]
    rw [show 3 * q + 1 + 1 = 3 * q + 2 by omega, gainU_mod2]
    push_cast; ring
  · have hn' : n = 9 * q + 8 := by omega
    rw [show (n - 3) / 3 = 3 * q + 1 by omega, show (n - 2) / 3 = 3 * q + 2 by omega,
      hn', seqAlpha_def, seqAlphaNum_r8, Int.mul_ediv_cancel_left _ (by decide), fjordFormula_def]
    rw [show 9 * q + 8 = 3 * (3 * q + 2) + 2 by omega, seqBeta_mod2]
    rw [show 3 * q + 1 + 2 = 3 * (q + 1) by omega, gainU_mod0]
    push_cast; ring

/-! ### Main Theorem (`thmm`) -/

/-- Main Theorem: for `9 ≤ n`, `seqAlpha n ≤ seqA n` over `ℤ`. -/
theorem seqAlpha_le_seqA {n : ℕ} (hn : 9 ≤ n) : seqAlpha n ≤ (seqA n : ℤ) := by
  rw [seqAlpha_eq_fjordFormula (by omega)]
  exact fjordFormula_le_seqA (by omega) (by omega) (by omega) (by omega) (by omega)

/-- Main Theorem (real form): for `9 ≤ n`, `(seqAlpha n : ℝ) ≤ (seqA n : ℝ)`. -/
theorem seqAlpha_le_seqA_real {n : ℕ} (hn : 9 ≤ n) : (seqAlpha n : ℝ) ≤ (seqA n : ℝ) := by
  exact_mod_cast seqAlpha_le_seqA hn

/-! ### Proposition 2 Part 2: sharp `9 ≤ n ≤ 19` repair and `n = 20` counterexample -/

/-- Bottom-fjord contribution to `fjordFormula n p q`. -/
def fjordPartP (n p : ℕ) : ℤ :=
  (p : ℤ) * ((n : ℤ) - p - 2) ^ 2 + (p : ℤ) * ((n : ℤ) - p - 1) ^ 2 - gainU (p + 2) - p

/-- Definitional equation for `fjordPartP`. -/
lemma fjordPartP_def (n p : ℕ) :
    fjordPartP n p =
      (p : ℤ) * ((n : ℤ) - p - 2) ^ 2 + (p : ℤ) * ((n : ℤ) - p - 1) ^ 2 -
        gainU (p + 2) - p := by rfl

/-- Right-fjord contribution to `fjordFormula n p q`. -/
def fjordPartQ (n q : ℕ) : ℤ :=
  (q : ℤ) * ((n : ℤ) - q - 2) ^ 2 + (q : ℤ) * ((n : ℤ) - q - 1) ^ 2 - gainU (q + 1) - q

/-- Definitional equation for `fjordPartQ`. -/
lemma fjordPartQ_def (n q : ℕ) :
    fjordPartQ n q =
      (q : ℤ) * ((n : ℤ) - q - 2) ^ 2 + (q : ℤ) * ((n : ℤ) - q - 1) ^ 2 -
        gainU (q + 1) - q := by rfl

private lemma fjordFormula_split (n p q : ℕ) :
    fjordFormula n p q =
      (seqBeta n - 4 * (n : ℤ) ^ 2 + 20 * (n : ℤ) - 18) +
        fjordPartP n p + fjordPartQ n q := by
  rw [fjordFormula_def, fjordPartP_def, fjordPartQ_def]
  ring

private def gainUVal (k : ℕ) : ℤ :=
  let s : ℤ := (k : ℤ) / 3
  if k % 3 = 0 then 16 * s ^ 3 - 8 * s ^ 2 - 6 * s + 3
  else if k % 3 = 1 then 16 * s ^ 3 + 8 * s ^ 2 - 6 * s + 1
  else 16 * s ^ 3 + 24 * s ^ 2 + 6 * s + 1

private lemma gainU_eq_gainUVal (k : ℕ) : gainU k = gainUVal k := by
  rw [gainU_def]; rfl

private def fjordPartPVal (n p : ℕ) : ℤ :=
  (p : ℤ) * ((n : ℤ) - p - 2) ^ 2 + (p : ℤ) * ((n : ℤ) - p - 1) ^ 2 - gainUVal (p + 2) - p

private def fjordPartQVal (n q : ℕ) : ℤ :=
  (q : ℤ) * ((n : ℤ) - q - 2) ^ 2 + (q : ℤ) * ((n : ℤ) - q - 1) ^ 2 - gainUVal (q + 1) - q

private lemma fjordPartP_eq_val (n p : ℕ) : fjordPartP n p = fjordPartPVal n p := by
  rw [fjordPartP_def, gainU_eq_gainUVal]; rfl

private lemma fjordPartQ_eq_val (n q : ℕ) : fjordPartQ n q = fjordPartQVal n q := by
  rw [fjordPartQ_def, gainU_eq_gainUVal]; rfl

private lemma fjordPartPVal_le_thirds :
    ∀ n ∈ List.range' 9 11, ∀ p ∈ List.range' 1 (n - 3),
      fjordPartPVal n p ≤ fjordPartPVal n ((n - 3) / 3) := by decide

private lemma fjordPartQVal_le_thirds :
    ∀ n ∈ List.range' 9 11, ∀ q ∈ List.range' 1 (n - 3),
      fjordPartQVal n q ≤ fjordPartQVal n ((n - 2) / 3) := by decide

/-- Sharp repair of Proposition 2 Part 2: for `9 ≤ n ≤ 19` and `1 ≤ p, q ≤ n - 3`,
`fjordFormula n p q` is maximized at `p = (n - 3) / 3` and `q = (n - 2) / 3`. -/
theorem fjordFormula_le_thirds_of_le_nineteen {n p q : ℕ} (hn9 : 9 ≤ n) (hn19 : n ≤ 19)
    (hp1 : 1 ≤ p) (hpn : p ≤ n - 3) (hq1 : 1 ≤ q) (hqn : q ≤ n - 3) :
    fjordFormula n p q ≤ fjordFormula n ((n - 3) / 3) ((n - 2) / 3) := by
  have hn_mem : n ∈ List.range' 9 11 := List.mem_range'.mpr ⟨n - 9, by omega, by omega⟩
  have hp_mem : p ∈ List.range' 1 (n - 3) := List.mem_range'.mpr ⟨p - 1, by omega, by omega⟩
  have hq_mem : q ∈ List.range' 1 (n - 3) := List.mem_range'.mpr ⟨q - 1, by omega, by omega⟩
  have hP : fjordPartP n p ≤ fjordPartP n ((n - 3) / 3) := by
    rw [fjordPartP_eq_val, fjordPartP_eq_val]
    exact fjordPartPVal_le_thirds n hn_mem p hp_mem
  have hQ : fjordPartQ n q ≤ fjordPartQ n ((n - 2) / 3) := by
    rw [fjordPartQ_eq_val, fjordPartQ_eq_val]
    exact fjordPartQVal_le_thirds n hn_mem q hq_mem
  rw [fjordFormula_split, fjordFormula_split]
  linarith

/-- Concrete counterexample to Proposition 2 Part 2 at `n = 20`:
`fjordFormula 20 5 6 = 41884 < 41894 = fjordFormula 20 5 5`. -/
theorem fjordFormula_twenty_five_five_gt :
    fjordFormula 20 ((20 - 3) / 3) ((20 - 2) / 3) < fjordFormula 20 5 5 := by
  simp only [fjordFormula_def, seqBeta_def, seqBetaNum_def, gainU_def]
  norm_num

/-- Disproof of the unrestricted Proposition 2 Part 2 optimality claim:
`p = (n - 3) / 3` and `q = (n - 2) / 3` do not maximize `fjordFormula n p q` for all `n ≥ 9`. -/
theorem not_fjordFormula_max_at_thirds :
    ¬ (∀ n : ℕ, 9 ≤ n → ∀ p q : ℕ, 1 ≤ p → p ≤ n - 3 → 1 ≤ q → q ≤ n - 3 →
        fjordFormula n p q ≤ fjordFormula n ((n - 3) / 3) ((n - 2) / 3)) := by
  intro h
  have hle := h 20 (by omega) 5 5 (by omega) (by omega) (by omega) (by omega)
  exact absurd hle (not_le_of_gt fjordFormula_twenty_five_five_gt)

/-! ### Disproof of the Main Conjecture -/

/-- Lower bound `41894 ≤ seqA 20` coming from the `(5, 5)`-fjord polygon at `n = 20`. -/
theorem fortyOneEightNineFour_le_seqA_twenty : 41894 ≤ seqA 20 := by
  have h1 : fjordFormula 20 5 5 = 41894 := by
    simp only [fjordFormula_def, seqBeta_def, seqBetaNum_def, gainU_def]
    norm_num
  have h2 := fjordFormula_le_seqA (n := 20) (p := 5) (q := 5)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  omega

/-- Exact value `seqAlpha 20 = 41884`. -/
theorem seqAlpha_twenty_eq : seqAlpha 20 = 41884 := by
  rw [seqAlpha_def, seqAlphaNum_def]
  norm_num

/-- Disproof of the Main Conjecture (real form):
it is false that `seqA n = seqAlpha n` for all `n ≥ 9`. -/
theorem not_seqA_eq_seqAlpha_forall :
    ¬ (∀ n : ℕ, 9 ≤ n → (seqA n : ℝ) = (seqAlpha n : ℝ)) := by
  intro h
  have h20 := h 20 (by omega)
  have hA : (41894 : ℝ) ≤ (seqA 20 : ℝ) := by exact_mod_cast fortyOneEightNineFour_le_seqA_twenty
  have hα : (seqAlpha 20 : ℝ) = 41884 := by exact_mod_cast seqAlpha_twenty_eq
  linarith

/-- Disproof of the Main Conjecture (`\label{conj}`, integer form):
it is false that `(seqA n : ℤ) = seqAlpha n` for all `n ≥ 9`. -/
theorem not_seqA_eq_seqAlpha_int :
    ¬ (∀ n : ℕ, 9 ≤ n → (seqA n : ℤ) = seqAlpha n) := by
  intro h
  have h20 := h 20 (by omega)
  have hA : (41894 : ℤ) ≤ (seqA 20 : ℤ) := by exact_mod_cast fortyOneEightNineFour_le_seqA_twenty
  have hα := seqAlpha_twenty_eq
  omega

end Papers.arxiv_2311_03011

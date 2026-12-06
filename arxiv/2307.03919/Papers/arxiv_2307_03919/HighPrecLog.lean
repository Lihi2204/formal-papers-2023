module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bibhu Prasad Tripathy, Bijan Kumar Patel,
   "Common terms of generalized Pell and Narayana's cows sequences", arXiv:2307.03919,
   https://arxiv.org/abs/2307.03919v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Real.SupergoldenRatio
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Papers.arxiv_2307_03919.LogBounds
public import Papers.arxiv_2307_03919.LogTaylor
public import Papers.arxiv_2307_03919.Narayana
public import Papers.arxiv_2307_03919.ReductionLemmas

import Mathlib.Tactic

/-!
# Certified 240-Digit Logarithm Enclosures and Large-$k$ Step 1 Reduction

Kernel-verifiable $240$-digit rational enclosures (`hi - lo = 10^{-240}`) for $\log \varphi$,
$\log \alpha$ (`Real.supergoldenRatio`), $\log(\alpha^3 c_\alpha (\varphi + 2))$,
$\tau = \log \alpha / \log \varphi$, and
$\mu_{\mathrm{LK}} = \log(\alpha^3 c_\alpha (\varphi + 2)) / \log \varphi$, together with the
Step 1 Dujella–Pethő reduction theorem `not_exists_largeK_step1` for Section 3.4 of
`arXiv:2307.03919v1` (eq. `(3.30)`, with repaired shift $\alpha^3 c_\alpha (\varphi + 2)$).

## Main declarations

* `Papers.arxiv_2307_03919.logPhi240_lo`, `Papers.arxiv_2307_03919.logPhi240_hi`,
  `Papers.arxiv_2307_03919.logPhi240_bounds`, `Papers.arxiv_2307_03919.logAlpha240_lo`,
  `Papers.arxiv_2307_03919.logAlpha240_hi`, `Papers.arxiv_2307_03919.logAlpha240_bounds`,
  `Papers.arxiv_2307_03919.logMuLK240_lo`, `Papers.arxiv_2307_03919.logMuLK240_hi`,
  `Papers.arxiv_2307_03919.logMuLK240_bounds`: $240$-digit certified logarithm enclosures.
* `Papers.arxiv_2307_03919.tauLK240_lo`, `Papers.arxiv_2307_03919.tauLK240_hi`,
  `Papers.arxiv_2307_03919.tauLK240_bounds`, `Papers.arxiv_2307_03919.muLK240_lo`,
  `Papers.arxiv_2307_03919.muLK240_hi`, `Papers.arxiv_2307_03919.muLK240_bounds`: $240$-digit
  certified ratio enclosures for $\tau$ and $\mu_{\mathrm{LK}}$.
* `Papers.arxiv_2307_03919.not_exists_largeK_step1`: Step 1 Dujella–Pethő reduction via $q_{236}$
  ruling out $0 \le m \le 8 \times 10^{112}$ and $k \ge 1114$.

## Source correspondence

* `main.tex` (`arXiv:2307.03919v1`), Section 3.4 (eq. `(3.30)` and
  lines 447–458): `not_exists_largeK_step1`.

## Formalization Notes

* Section 2.2 / Section 3.4: the Narayana Binet exponent shift $m + 2 \to m + 3$ shifts the
  constant term of eq. `(3.30)` from $\alpha^2 c_\alpha (\varphi + 2)$ to
  $\alpha^3 c_\alpha (\varphi + 2)$ (`narayana_binet_complex_unshifted_ne_zero` in `Narayana.lean`).
-/

public section

namespace Papers.arxiv_2307_03919

/-! ### 1. Scaled-Integer `atanh` Series Bounds -/

private def scale250 : ℕ := 10 ^ 250
private def d246 : ℕ := 10 ^ 246
private def d245 : ℕ := 10 ^ 245
private def d244 : ℕ := 10 ^ 244
private def d240 : ℕ := 10 ^ 240
private def d3 (a b c : ℕ) : ℕ := (a * 10 ^ 85 + b) * 10 ^ 85 + c
private def d2 (a b : ℕ) : ℕ := a * 10 ^ 70 + b
private lemma scale250_pos : 0 < scale250 := by unfold scale250; positivity
private lemma d246_pos : (0 : ℝ) < d246 := by unfold d246; positivity
private lemma d245_pos : (0 : ℝ) < d245 := by unfold d245; positivity
private lemma d244_pos : (0 : ℝ) < d244 := by unfold d244; positivity
private lemma d240_pos : (0 : ℝ) < d240 := by unfold d240; positivity

private def atanhLoopLo (m2 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | n + 1, j, p, acc => atanhLoopLo m2 n (j + 1) (p / m2) (acc + p / (2 * j + 1))
private def atanhScaledLo (m N S : ℕ) : ℕ := atanhLoopLo (m * m) N 0 (2 * S / m) 0
private def atanhLoopHi (m2 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, p, acc => (p, acc)
  | n + 1, j, p, acc =>
      atanhLoopHi m2 n (j + 1) ((p + m2 - 1) / m2) (acc + (p + 2 * j) / (2 * j + 1))
private def atanhScaledHi (m N S : ℕ) : ℕ :=
  let m2 := m * m; let (pEnd, acc) := atanhLoopHi m2 N 0 ((2 * S + m - 1) / m) 0
  let den := (2 * N + 1) * (m2 - 1); acc + (pEnd * m2 + den - 1) / den

private lemma nat_div_le_div_real (a b : ℕ) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]; exact_mod_cast Nat.div_mul_le_self a b
private lemma div_real_le_ceil_div (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : ℕ) : ℝ) := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb)]
  have hlt := Nat.lt_div_mul_add (a := a + b - 1) hb
  exact_mod_cast (by omega : a ≤ (a + b - 1) / b * b)

private lemma atanh_sum_split (m : ℝ) (n j : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (1 / m) ^ (2 * (j + i) + 1) / (2 * ((j + i : ℕ) : ℝ) + 1) =
      (1 / m) ^ (2 * j + 1) / (2 * (j : ℝ) + 1) +
      ∑ i ∈ Finset.range n, (1 / m) ^ (2 * (j + 1 + i) + 1) / (2 * ((j + 1 + i : ℕ) : ℝ) + 1) := by
  rw [Finset.sum_range_succ', add_comm, Nat.add_zero]
  exact congrArg ((1 / m) ^ (2 * j + 1) / (2 * (j : ℝ) + 1) + ·)
    (Finset.sum_congr rfl fun i _ ↦ by rw [show j + (i + 1) = j + 1 + i by omega])

private lemma atanhLoopLo_le (m : ℕ) (hm : 0 < m) (S : ℕ) :
    ∀ (n j p acc : ℕ), (p : ℝ) ≤ 2 * (S : ℝ) / ((m : ℝ) ^ (2 * j + 1)) →
      ((atanhLoopLo (m * m) n j p acc : ℕ) : ℝ) ≤ (acc : ℝ) + (S : ℝ) * (2 * ∑ i ∈ Finset.range n,
          ((1 : ℝ) / (m : ℝ)) ^ (2 * (j + i) + 1) / (2 * ((j + i : ℕ) : ℝ) + 1))
  | 0, _, _, _, _ => by simp [atanhLoopLo]
  | n + 1, j, p, acc, hp => by
      simp only [atanhLoopLo]
      have hp' : ((p / (m * m) : ℕ) : ℝ) ≤ 2 * (S : ℝ) / ((m : ℝ) ^ (2 * (j + 1) + 1)) :=
        (nat_div_le_div_real _ _).trans ((div_le_div_of_nonneg_right hp (by positivity)).trans_eq
          (by rw [Nat.cast_mul, div_div, ← sq, ← pow_add,
            show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by omega]))
      have ih := atanhLoopLo_le m hm S n (j + 1) (p / (m * m)) (acc + p / (2 * j + 1)) hp'
      have hterm : ((p / (2 * j + 1) : ℕ) : ℝ) ≤
          (S : ℝ) * (2 * (((1 : ℝ) / (m : ℝ)) ^ (2 * j + 1) / (2 * (j : ℝ) + 1))) :=
        (nat_div_le_div_real _ _).trans ((div_le_div_of_nonneg_right hp (by positivity)).trans_eq
          (by rw [one_div, inv_pow]; push_cast; ring))
      rw [atanh_sum_split]; rw [Nat.cast_add] at ih; linarith

private lemma atanhLoopHi_ge (m : ℕ) (hm : 0 < m) (S : ℕ) :
    ∀ (n j p acc : ℕ), 2 * (S : ℝ) / ((m : ℝ) ^ (2 * j + 1)) ≤ (p : ℝ) →
      2 * (S : ℝ) / ((m : ℝ) ^ (2 * (j + n) + 1)) ≤ ((atanhLoopHi (m * m) n j p acc).1 : ℝ) ∧
      (acc : ℝ) + (S : ℝ) * (2 * ∑ i ∈ Finset.range n,
          ((1 : ℝ) / (m : ℝ)) ^ (2 * (j + i) + 1) / (2 * ((j + i : ℕ) : ℝ) + 1)) ≤
        ((atanhLoopHi (m * m) n j p acc).2 : ℝ)
  | 0, _, _, _, hp => by simpa [atanhLoopHi] using hp
  | n + 1, j, p, acc, hp => by
      simp only [atanhLoopHi]
      have hp' : 2 * (S : ℝ) / ((m : ℝ) ^ (2 * (j + 1) + 1)) ≤
          (((p + m * m - 1) / (m * m) : ℕ) : ℝ) := by
        have heq : 2 * (S : ℝ) / ((m : ℝ) ^ (2 * (j + 1) + 1)) =
            (2 * (S : ℝ) / ((m : ℝ) ^ (2 * j + 1))) / ((m * m : ℕ) : ℝ) := by
          rw [Nat.cast_mul, div_div, ← sq, ← pow_add, show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by omega]
        exact heq.trans_le ((div_le_div_of_nonneg_right hp (by positivity)).trans
          (div_real_le_ceil_div p (m * m) (Nat.mul_pos hm hm)))
      have ih := atanhLoopHi_ge m hm S n (j + 1) ((p + m * m - 1) / (m * m))
        (acc + (p + 2 * j) / (2 * j + 1)) hp'
      have hterm : (S : ℝ) * (2 * (((1 : ℝ) / (m : ℝ)) ^ (2 * j + 1) / (2 * (j : ℝ) + 1))) ≤
          (((p + 2 * j) / (2 * j + 1) : ℕ) : ℝ) := by
        have heq : (S : ℝ) * (2 * (((1 : ℝ) / (m : ℝ)) ^ (2 * j + 1) / (2 * (j : ℝ) + 1))) =
            (2 * (S : ℝ) / ((m : ℝ) ^ (2 * j + 1))) / ((2 * j + 1 : ℕ) : ℝ) := by
          rw [one_div, inv_pow]; push_cast; ring
        exact heq.trans_le ((div_le_div_of_nonneg_right hp (by positivity)).trans
          ((div_real_le_ceil_div p (2 * j + 1) (by omega)).trans_eq
            (congrArg Nat.cast (congrArg (· / (2 * j + 1)) (by omega)))))
      refine ⟨(show j + (n + 1) = j + 1 + n by omega) ▸ ih.1, ?_⟩
      rw [atanh_sum_split]; rw [Nat.cast_add] at ih; linarith [ih.2]

private lemma atanhScaled_bounds {m N S : ℕ} (hm : 2 ≤ m) (hS : 0 < S) :
    ((atanhScaledLo m N S : ℕ) : ℝ) / (S : ℝ) ≤
      Real.log (((m + 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)) ∧
    Real.log (((m + 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)) ≤
      ((atanhScaledHi m N S : ℕ) : ℝ) / (S : ℝ) := by
  have hm0 : 0 < m := lt_of_lt_of_le (by decide) hm
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm0; have hSR : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hu0 : (0 : ℚ) ≤ mkRat 1 m := Rat.mkRat_nonneg (by omega) m
  have hu1 : mkRat 1 m < 1 := by
    rw [Rat.mkRat_eq_div]; exact (div_lt_one (by positivity)).mpr (by exact_mod_cast (by omega))
  have hu_cast : ((mkRat 1 m : ℚ) : ℝ) = (1 : ℝ) / (m : ℝ) := by
    rw [Rat.mkRat_eq_div]; push_cast; rfl
  have hid : (1 + ((mkRat 1 m : ℚ) : ℝ)) / (1 - ((mkRat 1 m : ℚ) : ℝ)) =
      ((m + 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) := by
    rw [hu_cast, Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    have h2m : (2 : ℝ) ≤ m := by exact_mod_cast hm
    field_simp [hmR.ne', (show (m : ℝ) - 1 ≠ 0 by linarith)]
  have hlow := atanhLower_le_log_div (N := N) hu0 hu1
  have hhigh := log_div_le_atanhUpper (N := N) hu0 hu1; rw [hid] at hlow hhigh
  have hlow' : 2 * ∑ j ∈ Finset.range N, ((1 : ℝ) / (m : ℝ)) ^ (2 * j + 1) / (2 * (j : ℝ) + 1) ≤
      Real.log (((m + 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)) := by
    simpa only [Rat.cast_mul, Rat.cast_ofNat, Rat.cast_sum, Rat.cast_div, Rat.cast_pow,
      Rat.cast_add, Rat.cast_one, Rat.cast_natCast, hu_cast] using hlow
  have hhigh' : Real.log (((m + 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)) ≤
      2 * ∑ j ∈ Finset.range N, ((1 : ℝ) / (m : ℝ)) ^ (2 * j + 1) / (2 * (j : ℝ) + 1) +
        2 * ((1 : ℝ) / (m : ℝ)) ^ (2 * N + 1) /
          ((2 * (N : ℝ) + 1) * (1 - ((1 : ℝ) / (m : ℝ)) ^ 2)) := by
    simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_sum, Rat.cast_div,
      Rat.cast_pow, Rat.cast_one, Rat.cast_natCast, Rat.cast_sub, hu_cast] using hhigh
  constructor
  · rw [div_le_iff₀ hSR]
    have hloop := atanhLoopLo_le m hm0 S N 0 (2 * S / m) 0
      (by simpa using nat_div_le_div_real (2 * S) m)
    simp only [Nat.cast_zero, zero_add] at hloop
    exact hloop.trans ((mul_le_mul_of_nonneg_left hlow' hSR.le).trans_eq (mul_comm _ _))
  · rw [le_div_iff₀ hSR]
    have hloop := atanhLoopHi_ge m hm0 S N 0 ((2 * S + m - 1) / m) 0
      (by simpa using div_real_le_ceil_div (2 * S) m hm0)
    simp only [Nat.cast_zero, zero_add] at hloop
    set res := atanhLoopHi (m * m) N 0 ((2 * S + m - 1) / m) 0
    have h4 : 4 ≤ m * m := Nat.mul_le_mul hm hm
    have hden_pos : 0 < (2 * N + 1) * (m * m - 1) := Nat.mul_pos (by omega) (by omega)
    have h1u2 : (1 : ℝ) - ((1 : ℝ) / (m : ℝ)) ^ 2 = ((m * m - 1 : ℕ) : ℝ) / ((m * m : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ m * m), Nat.cast_mul, Nat.cast_one]; field_simp [hmR.ne']
    have hrem : (S : ℝ) * (2 * ((1 : ℝ) / (m : ℝ)) ^ (2 * N + 1) /
          ((2 * (N : ℝ) + 1) * (1 - ((1 : ℝ) / (m : ℝ)) ^ 2))) ≤
        (((res.1 * (m * m) + (2 * N + 1) * (m * m - 1) - 1) /
          ((2 * N + 1) * (m * m - 1)) : ℕ) : ℝ) := by
      have hstep : (S : ℝ) * (2 * ((1 : ℝ) / (m : ℝ)) ^ (2 * N + 1) /
            ((2 * (N : ℝ) + 1) * (1 - ((1 : ℝ) / (m : ℝ)) ^ 2))) =
          (2 * (S : ℝ) / ((m : ℝ) ^ (2 * N + 1))) * ((m * m : ℕ) : ℝ) /
            (((2 * N + 1) * (m * m - 1) : ℕ) : ℝ) := by
        rw [h1u2, one_div, inv_pow, Nat.cast_mul]
        have hm21 : ((m * m - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hm2ne : ((m * m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
        push_cast; field_simp [hmR.ne', hm21, hm2ne, (by positivity : (2 * (N : ℝ) + 1) ≠ 0)]
      rw [hstep]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hloop.1 (by positivity))
        (by positivity)).trans ((by rw [Nat.cast_mul (res.1) (m * m)] :
          (res.1 : ℝ) * ((m * m : ℕ) : ℝ) / (((2 * N + 1) * (m * m - 1) : ℕ) : ℝ) =
            ((res.1 * (m * m) : ℕ) : ℝ) / (((2 * N + 1) * (m * m - 1) : ℕ) : ℝ)).trans_le
          (div_real_le_ceil_div (res.1 * (m * m)) ((2 * N + 1) * (m * m - 1)) hden_pos))
    have hmul := mul_le_mul_of_nonneg_left hhigh' hSR.le
    have hgoal : Real.log (((m + 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)) * (S : ℝ) ≤
        (res.2 : ℝ) + (((res.1 * (m * m) + (2 * N + 1) * (m * m - 1) - 1) /
          ((2 * N + 1) * (m * m - 1)) : ℕ) : ℝ) := by linarith [hloop.2, hrem, hmul]
    exact hgoal.trans_eq (by dsimp only [atanhScaledHi]; rw [Nat.cast_add])

/-! ### 2. Certified 250-Digit `log 2`, `log 3`, `log 5` and Chain Evaluator -/

private def atanh31Lo250 : ℕ := atanhScaledLo 31 84 scale250
private def atanh31Hi250 : ℕ := atanhScaledHi 31 84 scale250
private def atanh49Lo250 : ℕ := atanhScaledLo 49 74 scale250
private def atanh49Hi250 : ℕ := atanhScaledHi 49 74 scale250
private def atanh161Lo250 : ℕ := atanhScaledLo 161 57 scale250
private def atanh161Hi250 : ℕ := atanhScaledHi 161 57 scale250
private def log2Lo250 : ℕ := 7 * atanh31Lo250 + 5 * atanh49Lo250 + 3 * atanh161Lo250
private def log2Hi250 : ℕ := 7 * atanh31Hi250 + 5 * atanh49Hi250 + 3 * atanh161Hi250
private def log3Lo250 : ℕ := 11 * atanh31Lo250 + 8 * atanh49Lo250 + 5 * atanh161Lo250
private def log3Hi250 : ℕ := 11 * atanh31Hi250 + 8 * atanh49Hi250 + 5 * atanh161Hi250
private def log5Lo250 : ℕ := 16 * atanh31Lo250 + 12 * atanh49Lo250 + 7 * atanh161Lo250
private def log5Hi250 : ℕ := 16 * atanh31Hi250 + 12 * atanh49Hi250 + 7 * atanh161Hi250

private lemma log_lincomb_250 {a b c : ℕ} {x : ℝ}
    (heq : x = (a : ℝ) * Real.log ((32 / 30 : ℚ) : ℝ) +
      (b : ℝ) * Real.log ((50 / 48 : ℚ) : ℝ) + (c : ℝ) * Real.log ((162 / 160 : ℚ) : ℝ)) :
    ((a * atanh31Lo250 + b * atanh49Lo250 + c * atanh161Lo250 : ℕ) : ℝ) / (scale250 : ℝ) ≤ x ∧
    x ≤ ((a * atanh31Hi250 + b * atanh49Hi250 + c * atanh161Hi250 : ℕ) : ℝ) / (scale250 : ℝ) := by
  have h31 := atanhScaled_bounds (m := 31) (N := 84) (by omega) scale250_pos
  rw [show (((31 + 1 : ℕ) : ℝ) / ((31 - 1 : ℕ) : ℝ)) = ((32 / 30 : ℚ) : ℝ) by norm_num] at h31
  have h49 := atanhScaled_bounds (m := 49) (N := 74) (by omega) scale250_pos
  rw [show (((49 + 1 : ℕ) : ℝ) / ((49 - 1 : ℕ) : ℝ)) = ((50 / 48 : ℚ) : ℝ) by norm_num] at h49
  have h161 := atanhScaled_bounds (m := 161) (N := 57) (by omega) scale250_pos
  rw [show (((161 + 1 : ℕ) : ℝ) / ((161 - 1 : ℕ) : ℝ)) = ((162 / 160 : ℚ) : ℝ) by norm_num] at h161
  rw [heq]; simp only [Nat.cast_add, Nat.cast_mul, add_div, mul_div_assoc]
  exact ⟨add_le_add (add_le_add (mul_le_mul_of_nonneg_left h31.1 (Nat.cast_nonneg a))
      (mul_le_mul_of_nonneg_left h49.1 (Nat.cast_nonneg b)))
      (mul_le_mul_of_nonneg_left h161.1 (Nat.cast_nonneg c)),
    add_le_add (add_le_add (mul_le_mul_of_nonneg_left h31.2 (Nat.cast_nonneg a))
      (mul_le_mul_of_nonneg_left h49.2 (Nat.cast_nonneg b)))
      (mul_le_mul_of_nonneg_left h161.2 (Nat.cast_nonneg c))⟩

private def intMulIntervalLo (c : ℤ) (lo hi : ℕ) : ℤ := if 0 ≤ c then c * (lo : ℤ) else c * (hi : ℤ)
private def intMulIntervalHi (c : ℤ) (lo hi : ℕ) : ℤ := if 0 ≤ c then c * (hi : ℤ) else c * (lo : ℤ)
private lemma intMulInterval_bounds {c : ℤ} {lo hi : ℕ} {x : ℝ}
    (hlo : (lo : ℝ) / (scale250 : ℝ) ≤ x) (hhi : x ≤ (hi : ℝ) / (scale250 : ℝ)) :
    (intMulIntervalLo c lo hi : ℝ) / (scale250 : ℝ) ≤ (c : ℝ) * x ∧
    (c : ℝ) * x ≤ (intMulIntervalHi c lo hi : ℝ) / (scale250 : ℝ) := by
  unfold intMulIntervalLo intMulIntervalHi; by_cases hc : 0 ≤ c
  · rw [ite_eq_left hc, ite_eq_left hc]; push_cast; rw [mul_div_assoc, mul_div_assoc]
    exact ⟨mul_le_mul_of_nonneg_left hlo (Int.cast_nonneg hc),
      mul_le_mul_of_nonneg_left hhi (Int.cast_nonneg hc)⟩
  · rw [ite_eq_right hc, ite_eq_right hc]; push_cast; rw [mul_div_assoc, mul_div_assoc]
    exact ⟨mul_le_mul_of_nonpos_left hhi (Int.cast_nonpos.mpr (le_of_not_ge hc)),
      mul_le_mul_of_nonpos_left hlo (Int.cast_nonpos.mpr (le_of_not_ge hc))⟩

private def chainStep (steps : List (ℕ × ℕ)) (pLo pHi q : ℕ) (accLo accHi : ℤ) :
    ℕ × ℕ × ℕ × ℤ × ℤ :=
  match steps with
  | [] => (pLo, pHi, q, accLo, accHi)
  | (k, N) :: tl => chainStep tl (pLo * (k - 1)) (pHi * (k - 1)) (q * (k + 1))
      (accLo + (atanhScaledLo k N scale250 : ℤ)) (accHi + (atanhScaledHi k N scale250 : ℤ))

private lemma chainStep_sound :
    ∀ (steps : List (ℕ × ℕ)) (pLo pHi q : ℕ) (accLo accHi : ℤ) (y : ℝ),
      (∀ e ∈ steps, 2 ≤ e.1) → 0 < pLo → 0 < q → ((pLo : ℝ) / (q : ℝ)) ≤ y →
      y ≤ ((pHi : ℝ) / (q : ℝ)) →
      let res := chainStep steps pLo pHi q accLo accHi
      0 < res.1 ∧ 0 < res.2.2.1 ∧
      (res.2.2.2.1 : ℝ) / (scale250 : ℝ) + Real.log ((res.1 : ℝ) / (res.2.2.1 : ℝ)) ≤
        (accLo : ℝ) / (scale250 : ℝ) + Real.log y ∧
      (accHi : ℝ) / (scale250 : ℝ) + Real.log y ≤
        (res.2.2.2.2 : ℝ) / (scale250 : ℝ) + Real.log ((res.2.1 : ℝ) / (res.2.2.1 : ℝ))
  | [], pLo, _, q, _, _, y, _, hpLo, hq, hlo, hhi => by
      dsimp only [chainStep]; have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hlo
      exact ⟨hpLo, hq, by linarith [Real.log_le_log (by positivity) hlo],
        by linarith [Real.log_le_log hy_pos hhi]⟩
  | (k, N) :: tl, pLo, pHi, q, accLo, accHi, y, hsteps, hpLo, hq, hlo, hhi => by
      dsimp only [chainStep]; have hk : 2 ≤ k := hsteps (k, N) List.mem_cons_self
      have htl : ∀ e ∈ tl, 2 ≤ e.1 := fun e he ↦ hsteps e (List.mem_cons_of_mem _ he)
      have hkm1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hfac_pos : 0 < ((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) := by positivity
      let y' : ℝ := y * (((k - 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ))
      have ih := chainStep_sound tl (pLo * (k - 1)) (pHi * (k - 1)) (q * (k + 1))
        (accLo + (atanhScaledLo k N scale250 : ℤ)) (accHi + (atanhScaledHi k N scale250 : ℤ)) y'
        htl (Nat.mul_pos hpLo (by omega)) (Nat.mul_pos hq (by omega))
        (by dsimp only [y']; rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm]
            exact mul_le_mul_of_nonneg_right hlo hfac_pos.le)
        (by dsimp only [y']; rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm]
            exact mul_le_mul_of_nonneg_right hhi hfac_pos.le)
      have hat := atanhScaled_bounds (N := N) hk scale250_pos
      have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hlo
      have hlog_y' : Real.log y' =
          Real.log y - Real.log (((k + 1 : ℕ) : ℝ) / ((k - 1 : ℕ) : ℝ)) := by
        dsimp only [y']
        rw [Real.log_mul hy_pos.ne' hfac_pos.ne', Real.log_div hkm1.ne' (by positivity),
          Real.log_div (by positivity) hkm1.ne']; ring
      refine ⟨ih.1, ih.2.1, ih.2.2.1.trans (by
          rw [hlog_y', Int.cast_add, Int.cast_natCast, add_div]; linarith [hat.1]),
        (by rw [hlog_y', Int.cast_add, Int.cast_natCast, add_div]; linarith [hat.2] :
          (accHi : ℝ) / (scale250 : ℝ) + Real.log y ≤ _).trans ih.2.2.2⟩

private def logChainBounds (numLo numHi den : ℕ) (a b c : ℤ) (steps : List (ℕ × ℕ)) :
    Bool × ℤ × ℤ :=
  let facNum : ℕ := (2 ^ (-a).toNat) * (3 ^ (-b).toNat) * (5 ^ (-c).toNat)
  let facDen : ℕ := (2 ^ a.toNat) * (3 ^ b.toNat) * (5 ^ c.toNat)
  let initLo : ℤ := intMulIntervalLo a log2Lo250 log2Hi250 +
    intMulIntervalLo b log3Lo250 log3Hi250 + intMulIntervalLo c log5Lo250 log5Hi250
  let initHi : ℤ := intMulIntervalHi a log2Lo250 log2Hi250 +
    intMulIntervalHi b log3Lo250 log3Hi250 + intMulIntervalHi c log5Lo250 log5Hi250
  let (pLo, pHi, q, accLo, accHi) :=
    chainStep steps (numLo * facNum) (numHi * facNum) (den * facDen) initLo initHi
  let ok := decide (0 < numLo ∧ 0 < den ∧ q ≤ pLo ∧ pLo ≤ pHi ∧ steps.all (decide <| 2 ≤ ·.1))
  (ok, accLo + ((pLo - q) * scale250 / pLo : ℕ), accHi + (((pHi - q) * scale250 + q - 1) / q : ℕ))

private lemma log_ge_sub_one_div_self {r : ℝ} (hr : 0 < r) : (r - 1) / r ≤ Real.log r := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
  rw [Real.log_inv] at h; rw [show (r - 1) / r = 1 - r⁻¹ by field_simp [hr.ne']]; linarith

private lemma zpow_nat_div_real (p : ℕ) (z : ℤ) :
    ((p : ℝ) ^ z) = ((p ^ z.toNat : ℕ) : ℝ) / ((p ^ (-z).toNat : ℕ) : ℝ) := by
  by_cases hz : 0 ≤ z
  · rw [Int.toNat_of_nonpos (by omega : -z ≤ 0), pow_zero, Nat.cast_one, div_one, Nat.cast_pow,
      ← zpow_natCast, Int.toNat_of_nonneg hz]
  · rw [Int.toNat_of_nonpos (by omega : z ≤ 0), pow_zero, Nat.cast_one, Nat.cast_pow,
      ← zpow_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ -z), zpow_neg, one_div, inv_inv]

private lemma logChainBounds_sound {numLo numHi den : ℕ} {a b c : ℤ} {steps : List (ℕ × ℕ)}
    {x : ℝ} (hx_lo : (numLo : ℝ) / (den : ℝ) ≤ x) (hx_hi : x ≤ (numHi : ℝ) / (den : ℝ))
    (hok : (logChainBounds numLo numHi den a b c steps).1 = true) :
    ((logChainBounds numLo numHi den a b c steps).2.1 : ℝ) / (scale250 : ℝ) ≤ Real.log x ∧
    Real.log x ≤ ((logChainBounds numLo numHi den a b c steps).2.2 : ℝ) / (scale250 : ℝ) := by
  dsimp only [logChainBounds] at hok ⊢
  set facNum : ℕ := (2 ^ (-a).toNat) * (3 ^ (-b).toNat) * (5 ^ (-c).toNat)
  set facDen : ℕ := (2 ^ a.toNat) * (3 ^ b.toNat) * (5 ^ c.toNat)
  set initLo : ℤ := intMulIntervalLo a log2Lo250 log2Hi250 +
    intMulIntervalLo b log3Lo250 log3Hi250 + intMulIntervalLo c log5Lo250 log5Hi250
  set initHi : ℤ := intMulIntervalHi a log2Lo250 log2Hi250 +
    intMulIntervalHi b log3Lo250 log3Hi250 + intMulIntervalHi c log5Lo250 log5Hi250
  set res := chainStep steps (numLo * facNum) (numHi * facNum) (den * facDen) initLo initHi
  rcases decide_eq_true_iff.mp hok with ⟨hnumLo, hden, hq_le_pLo, hpLo_le_pHi, hall⟩
  have hsteps : ∀ e ∈ steps, 2 ≤ e.1 :=
    fun e he ↦ decide_eq_true_eq.mp (List.all_eq_true.mp hall e he)
  have hfacNum_pos : 0 < facNum := by dsimp only [facNum]; positivity
  have hfacDen_pos : 0 < facDen := by dsimp only [facDen]; positivity
  have hfac_nn : (0 : ℝ) ≤ (facNum : ℝ) / (facDen : ℝ) := by positivity
  let base : ℝ := (2 : ℝ) ^ a * (3 : ℝ) ^ b * (5 : ℝ) ^ c
  have hbase_eq : base = (facDen : ℝ) / (facNum : ℝ) := by
    dsimp only [base, facNum, facDen]
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
      zpow_nat_div_real 2 a, zpow_nat_div_real 3 b, zpow_nat_div_real 5 c]
    push_cast; ring
  let y : ℝ := x / base
  have hy_eq : y = x * ((facNum : ℝ) / (facDen : ℝ)) := by
    dsimp only [y]; rw [hbase_eq, div_div_eq_mul_div, mul_div_assoc]
  have hy_lo : ((numLo * facNum : ℕ) : ℝ) / ((den * facDen : ℕ) : ℝ) ≤ y := by
    rw [hy_eq, Nat.cast_mul numLo, Nat.cast_mul den, mul_div_mul_comm]
    exact mul_le_mul_of_nonneg_right hx_lo hfac_nn
  have hy_hi : y ≤ ((numHi * facNum : ℕ) : ℝ) / ((den * facDen : ℕ) : ℝ) := by
    rw [hy_eq, Nat.cast_mul numHi, Nat.cast_mul den, mul_div_mul_comm]
    exact mul_le_mul_of_nonneg_right hx_hi hfac_nn
  have hchain := chainStep_sound steps (numLo * facNum) (numHi * facNum) (den * facDen)
    initLo initHi y hsteps (Nat.mul_pos hnumLo hfacNum_pos) (Nat.mul_pos hden hfacDen_pos)
    hy_lo hy_hi
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx_lo
  have hlog_x : Real.log x = Real.log base + Real.log y := by
    dsimp only [y]; rw [Real.log_div hx_pos.ne' (by dsimp only [base]; positivity)]; ring
  have hlog_base : Real.log base =
      (a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 + (c : ℝ) * Real.log 5 := by
    dsimp only [base]; rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_zpow, Real.log_zpow, Real.log_zpow]
  have h2b : (log2Lo250 : ℝ) / (scale250 : ℝ) ≤ Real.log 2 ∧
      Real.log 2 ≤ (log2Hi250 : ℝ) / (scale250 : ℝ) :=
    log_lincomb_250 (a := 7) (b := 5) (c := 3) (by simpa using log_two_eq)
  have h3b : (log3Lo250 : ℝ) / (scale250 : ℝ) ≤ Real.log 3 ∧
      Real.log 3 ≤ (log3Hi250 : ℝ) / (scale250 : ℝ) :=
    log_lincomb_250 (a := 11) (b := 8) (c := 5) (by simpa using log_three_eq)
  have h5b : (log5Lo250 : ℝ) / (scale250 : ℝ) ≤ Real.log 5 ∧
      Real.log 5 ≤ (log5Hi250 : ℝ) / (scale250 : ℝ) :=
    log_lincomb_250 (a := 16) (b := 12) (c := 7) (by simpa using log_five_eq)
  have ha := intMulInterval_bounds (c := a) h2b.1 h2b.2
  have hb := intMulInterval_bounds (c := b) h3b.1 h3b.2
  have hc := intMulInterval_bounds (c := c) h5b.1 h5b.2
  have hinit_lo : (initLo : ℝ) / (scale250 : ℝ) ≤ Real.log base := by
    rw [hlog_base]; dsimp only [initLo]; rw [Int.cast_add, Int.cast_add, add_div, add_div]
    linarith [ha.1, hb.1, hc.1]
  have hinit_hi : Real.log base ≤ (initHi : ℝ) / (scale250 : ℝ) := by
    rw [hlog_base]; dsimp only [initHi]; rw [Int.cast_add, Int.cast_add, add_div, add_div]
    linarith [ha.2, hb.2, hc.2]
  have hpLo_pos : 0 < res.1 := hchain.1; have hq_pos : 0 < res.2.2.1 := hchain.2.1
  have hSR : (0 : ℝ) < scale250 := Nat.cast_pos.mpr scale250_pos
  have hrem_lo : (((res.1 - res.2.2.1) * scale250 / res.1 : ℕ) : ℝ) / (scale250 : ℝ) ≤
      Real.log ((res.1 : ℝ) / (res.2.2.1 : ℝ)) := by
    have h1 := nat_div_le_div_real ((res.1 - res.2.2.1) * scale250) res.1
    have h2 : (((res.1 - res.2.2.1) * scale250 : ℕ) : ℝ) / (res.1 : ℝ) / (scale250 : ℝ) =
        ((res.1 : ℝ) / (res.2.2.1 : ℝ) - 1) / ((res.1 : ℝ) / (res.2.2.1 : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_sub hq_le_pLo]
      field_simp [Nat.cast_ne_zero.mpr hpLo_pos.ne', Nat.cast_ne_zero.mpr hq_pos.ne', hSR.ne']
    exact (div_le_div_of_nonneg_right h1 hSR.le).trans
      (h2 ▸ log_ge_sub_one_div_self (by positivity))
  have hrem_hi : Real.log ((res.2.1 : ℝ) / (res.2.2.1 : ℝ)) ≤
      (((res.2.1 - res.2.2.1) * scale250 + res.2.2.1 - 1) / res.2.2.1 : ℕ) / (scale250 : ℝ) := by
    have hq_le_pHi : res.2.2.1 ≤ res.2.1 := hq_le_pLo.trans hpLo_le_pHi
    have hpHi_pos : 0 < res.2.1 := lt_of_lt_of_le hpLo_pos hpLo_le_pHi
    have h1 := div_real_le_ceil_div ((res.2.1 - res.2.2.1) * scale250) res.2.2.1 hq_pos
    have h2 : (res.2.1 : ℝ) / (res.2.2.1 : ℝ) - 1 =
        (((res.2.1 - res.2.2.1) * scale250 : ℕ) : ℝ) / (res.2.2.1 : ℝ) / (scale250 : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_sub hq_le_pHi]
      field_simp [Nat.cast_ne_zero.mpr hq_pos.ne', hSR.ne']
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans
      (h2 ▸ div_le_div_of_nonneg_right h1 hSR.le)
  rw [hlog_x]; refine ⟨?_, ?_⟩
  · rw [Int.cast_add, Int.cast_natCast, add_div]; linarith [hchain.2.2.1, hinit_lo, hrem_lo]
  · rw [Int.cast_add, Int.cast_natCast, add_div]; linarith [hchain.2.2.2, hinit_hi, hrem_hi]

/-! ### 3. Algebraic Enclosures for $\varphi$, $\alpha$, and $\alpha^3 c_\alpha (\varphi + 2)$ -/

private def phi246Lo : ℕ :=
  d3 16180339887498948482045868343656381177203091798057628621354486227052604628189
    244970720720418939113748475408807538689175212663386222353693179318006076672635443338
    9086595939582905638322661319928290267880675208766892501711696207032221043216269548626
private def phi246Hi : ℕ := phi246Lo + 1
private def alpha246Lo : ℕ :=
  d3 14655712318767680266567312252199391080255775684722857016431831112492629966850
    1784047812580119490927006438245566852600846062609464563956266575910064794019941728278
    5771908618117575090343922043765468427406562743451981784081503622446907184496996630082
private def alpha246Hi : ℕ := alpha246Lo + 1
private def muArg245Lo : ℕ :=
  d3 2212398810726416810321149799234149912710398858620623996526728248457981790545
    453797086830195054558885643530902366393695009576913136359143202657486904956889018466
    7108945407791646298112627632108142739904041475319216904546672543738496901596052055685
private def muArg245Hi : ℕ := muArg245Lo + 1

private lemma phi246_bounds :
    (phi246Lo : ℝ) / (d246 : ℝ) < Real.goldenRatio ∧
    Real.goldenRatio < (phi246Hi : ℝ) / (d246 : ℝ) := by
  have hd := d246_pos
  have hloR : (phi246Lo : ℝ) ^ 2 < (phi246Lo : ℝ) * (d246 : ℝ) + (d246 : ℝ) ^ 2 := by
    exact_mod_cast (by decide : phi246Lo ^ 2 < phi246Lo * d246 + d246 ^ 2)
  have hhiR : (phi246Hi : ℝ) * (d246 : ℝ) + (d246 : ℝ) ^ 2 < (phi246Hi : ℝ) ^ 2 := by
    exact_mod_cast (by decide : phi246Hi * d246 + d246 ^ 2 < phi246Hi ^ 2)
  have h1 : ((phi246Lo : ℝ) / (d246 : ℝ)) ^ 2 < (phi246Lo : ℝ) / (d246 : ℝ) + 1 := by
    rw [div_pow, ← sub_pos, show (phi246Lo : ℝ) / (d246 : ℝ) + 1 -
      (phi246Lo : ℝ) ^ 2 / (d246 : ℝ) ^ 2 = ((phi246Lo : ℝ) * (d246 : ℝ) + (d246 : ℝ) ^ 2 -
        (phi246Lo : ℝ) ^ 2) / (d246 : ℝ) ^ 2 by field_simp [hd.ne']]
    exact div_pos (by linarith) (sq_pos_of_pos hd)
  have h2 : (phi246Hi : ℝ) / (d246 : ℝ) + 1 < ((phi246Hi : ℝ) / (d246 : ℝ)) ^ 2 := by
    rw [div_pow, ← sub_pos, show (phi246Hi : ℝ) ^ 2 / (d246 : ℝ) ^ 2 -
      ((phi246Hi : ℝ) / (d246 : ℝ) + 1) = ((phi246Hi : ℝ) ^ 2 -
        ((phi246Hi : ℝ) * (d246 : ℝ) + (d246 : ℝ) ^ 2)) / (d246 : ℝ) ^ 2 by field_simp [hd.ne']]
    exact div_pos (by linarith) (sq_pos_of_pos hd)
  have hpos1 : 0 < (phi246Lo : ℝ) / (d246 : ℝ) + Real.goldenRatio - 1 := by
    linarith [Real.one_lt_goldenRatio, (by positivity : (0 : ℝ) ≤ (phi246Lo : ℝ) / (d246 : ℝ))]
  have hpos2 : 0 < (phi246Hi : ℝ) / (d246 : ℝ) + Real.goldenRatio - 1 := by
    linarith [Real.one_lt_goldenRatio, (by positivity : (0 : ℝ) ≤ (phi246Hi : ℝ) / (d246 : ℝ))]
  exact ⟨by nlinarith [Real.goldenRatio_sq], by nlinarith [Real.goldenRatio_sq]⟩

private lemma alpha246_bounds :
    (alpha246Lo : ℝ) / (d246 : ℝ) < Real.supergoldenRatio ∧
    Real.supergoldenRatio < (alpha246Hi : ℝ) / (d246 : ℝ) := by
  have hd := d246_pos
  have hloR : (alpha246Lo : ℝ) ^ 3 < (alpha246Lo : ℝ) ^ 2 * (d246 : ℝ) + (d246 : ℝ) ^ 3 := by
    exact_mod_cast (by decide : alpha246Lo ^ 3 < alpha246Lo ^ 2 * d246 + d246 ^ 3)
  have hhiR : (alpha246Hi : ℝ) ^ 2 * (d246 : ℝ) + (d246 : ℝ) ^ 3 < (alpha246Hi : ℝ) ^ 3 := by
    exact_mod_cast (by decide : alpha246Hi ^ 2 * d246 + d246 ^ 3 < alpha246Hi ^ 3)
  refine ⟨Real.lt_supergoldenRatio_iff.mpr ?_, Real.supergoldenRatio_lt_iff.mpr ?_⟩
  · rw [div_pow, div_pow, ← sub_pos, show (alpha246Lo : ℝ) ^ 2 / (d246 : ℝ) ^ 2 + 1 -
      (alpha246Lo : ℝ) ^ 3 / (d246 : ℝ) ^ 3 = ((alpha246Lo : ℝ) ^ 2 * (d246 : ℝ) +
        (d246 : ℝ) ^ 3 - (alpha246Lo : ℝ) ^ 3) / (d246 : ℝ) ^ 3 by field_simp [hd.ne']]
    exact div_pos (by linarith) (pow_pos hd 3)
  · rw [div_pow, div_pow, ← sub_pos, show (alpha246Hi : ℝ) ^ 3 / (d246 : ℝ) ^ 3 -
      ((alpha246Hi : ℝ) ^ 2 / (d246 : ℝ) ^ 2 + 1) = ((alpha246Hi : ℝ) ^ 3 -
        ((alpha246Hi : ℝ) ^ 2 * (d246 : ℝ) + (d246 : ℝ) ^ 3)) / (d246 : ℝ) ^ 3 by
      field_simp [hd.ne']]
    exact div_pos (by linarith) (pow_pos hd 3)

private lemma frac_add_two_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x / (x + 2) ≤ y / (y + 2) := by rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
private lemma muArg_rat_rewrite (a p : ℕ) :
    (((a : ℝ) / (d246 : ℝ)) ^ 3 / (((a : ℝ) / (d246 : ℝ)) ^ 3 + 2)) *
      ((p : ℝ) / (d246 : ℝ) + 2) * (d245 : ℝ) =
    (a : ℝ) ^ 3 * ((p : ℝ) + 2 * (d246 : ℝ)) * (d245 : ℝ) /
      (((a : ℝ) ^ 3 + 2 * (d246 : ℝ) ^ 3) * (d246 : ℝ)) := by
  have hd6 := d246_pos; have hd1 : 0 < ((a : ℝ) / (d246 : ℝ)) ^ 3 + 2 := by positivity
  have hd2 : ((a : ℝ) ^ 3 + 2 * (d246 : ℝ) ^ 3) * (d246 : ℝ) ≠ 0 := by positivity
  field_simp [hd6.ne', hd1.ne', hd2]

private lemma muArg245_bounds :
    (muArg245Lo : ℝ) / (d245 : ℝ) ≤
      Real.supergoldenRatio ^ 3 * cAlphaReal * (Real.goldenRatio + 2) ∧
    Real.supergoldenRatio ^ 3 * cAlphaReal * (Real.goldenRatio + 2) ≤
      (muArg245Hi : ℝ) / (d245 : ℝ) := by
  have hphi := phi246_bounds; have halpha := alpha246_bounds
  have hd6 := d246_pos; have hd5 := d245_pos; have hal_pos := Real.supergoldenRatio_pos
  have hc_eq : Real.supergoldenRatio ^ 3 * cAlphaReal =
      Real.supergoldenRatio ^ 3 / (Real.supergoldenRatio ^ 3 + 2) := by rw [cAlphaReal_def]; ring
  have hfrac_lo := hc_eq.symm ▸
    frac_add_two_mono (by positivity) (pow_le_pow_left₀ (by positivity) halpha.1.le 3)
  have hfrac_hi := hc_eq.symm ▸
    frac_add_two_mono (by positivity) (pow_le_pow_left₀ hal_pos.le halpha.2.le 3)
  have hloR : (muArg245Lo : ℝ) * (((alpha246Lo : ℝ) ^ 3 + 2 * (d246 : ℝ) ^ 3) * (d246 : ℝ)) ≤
      (alpha246Lo : ℝ) ^ 3 * ((phi246Lo : ℝ) + 2 * (d246 : ℝ)) * (d245 : ℝ) := by
    exact_mod_cast (by decide : muArg245Lo * ((alpha246Lo ^ 3 + 2 * d246 ^ 3) * d246) ≤
      alpha246Lo ^ 3 * (phi246Lo + 2 * d246) * d245)
  have hhiR : (alpha246Hi : ℝ) ^ 3 * ((phi246Hi : ℝ) + 2 * (d246 : ℝ)) * (d245 : ℝ) ≤
      (muArg245Hi : ℝ) * (((alpha246Hi : ℝ) ^ 3 + 2 * (d246 : ℝ) ^ 3) * (d246 : ℝ)) := by
    exact_mod_cast (by decide : alpha246Hi ^ 3 * (phi246Hi + 2 * d246) * d245 ≤
      muArg245Hi * ((alpha246Hi ^ 3 + 2 * d246 ^ 3) * d246))
  constructor
  · have hstep1 : (muArg245Lo : ℝ) / (d245 : ℝ) ≤
        (((alpha246Lo : ℝ) / (d246 : ℝ)) ^ 3 / (((alpha246Lo : ℝ) / (d246 : ℝ)) ^ 3 + 2)) *
          ((phi246Lo : ℝ) / (d246 : ℝ) + 2) := by
      rw [div_le_iff₀ hd5, muArg_rat_rewrite, le_div_iff₀ (by positivity)]; exact hloR
    exact hstep1.trans (mul_le_mul hfrac_lo (by linarith [hphi.1]) (by positivity)
      (mul_nonneg (pow_nonneg hal_pos.le 3) (by rw [cAlphaReal_def]; positivity)))
  · have hstep2 : (((alpha246Hi : ℝ) / (d246 : ℝ)) ^ 3 /
          (((alpha246Hi : ℝ) / (d246 : ℝ)) ^ 3 + 2)) * ((phi246Hi : ℝ) / (d246 : ℝ) + 2) ≤
        (muArg245Hi : ℝ) / (d245 : ℝ) := by
      rw [le_div_iff₀ hd5, muArg_rat_rewrite, div_le_iff₀ (by positivity)]; exact hhiR
    exact (mul_le_mul hfrac_hi (by linarith [hphi.2])
      (by linarith [Real.one_lt_goldenRatio]) (by positivity)).trans hstep2

/-! ### 4. Certified 240-Digit Logarithm and Ratio Enclosures -/

private def phiChain : List (ℕ × ℕ) :=
  [(307, 49), (189271, 23), (68651735812, 11), (7309411485930788333093, 6),
   (719976166433425738668283805581823983760807780436, 3),
   (d2 144261198965441193648309515
      1982311797278973128327805287203469650478469411762540355694863944219279, 1)]
private def alphaChain : List (ℕ × ℕ) :=
  [(4029, 34), (19371040, 17), (724399884460702, 8), (4954457828541420003616993093501, 4),
   (50025030465743299013365544570600097514941209475256858096444054, 2),
   (d2 1473871626504371096789562061328450873874493672977623207
      8656390951894234713135134529793857513139549840259249843994551300519611, 1)]
private def muChain : List (ℕ × ℕ) :=
  [(7918, 32), (82519167, 16), (7120185481730415, 8), (238836339793943835232430080532998, 4),
   (131119291996328507267142169200303125615944296812352489774482663836, 2),
   (d2 2820069102986785674358426476738967277535853669013875297132068
      5658059092980311593929387833873392449186457472832098562789492281641908, 1)]
private def logPhi244Lo : ℤ :=
  (d3 48121182505960344749775891342436842313518433438566051966101816884016386760
    8221774412009429122723474997231839958293656411272568323726737622753059241864409754182
    4170072118371502238239374691872752432791930187970790035617267969445457523053454341887 : ℕ)
private def logPhi244Hi : ℤ := logPhi244Lo + 1
private def logAlpha244Lo : ℤ :=
  (d3 38224508584003564132935849918485739375941642242019543002928393836165489055
    583182017013508515900912667348977966653267316832934073171077446127088662225674662507
    9530092290895145870327193060230535058202668800012379750551088296540798150441125271635 : ℕ)
private def logAlpha244Hi : ℤ := logAlpha244Lo + 1
private def logMuLK244Lo : ℤ :=
  (d3 79407736158916205578922289442196468843826882218369111258178066916962355594
    2628479406126624222130081420770777137686903962197590192254936405260735584099089559974
    5863987991458311326107540691729355431289072623671825601683808422011289554943357509382 : ℕ)
private def logMuLK244Hi : ℤ := logMuLK244Lo + 2

private lemma log_bounds_of_chain244 {numLo numHi den : ℕ} {a b c : ℤ} {steps : List (ℕ × ℕ)}
    {lo244 hi244 : ℤ} {x : ℝ}
    (hx_lo : (numLo : ℝ) / (den : ℝ) ≤ x) (hx_hi : x ≤ (numHi : ℝ) / (den : ℝ))
    (hcheck : let r := logChainBounds numLo numHi den a b c steps
      r.1 = true ∧ lo244 * 10 ^ 6 < r.2.1 ∧ r.2.2 < hi244 * 10 ^ 6) :
    (lo244 : ℝ) / (d244 : ℝ) < Real.log x ∧ Real.log x < (hi244 : ℝ) / (d244 : ℝ) := by
  rcases hcheck with ⟨hok, hloZ, hhiZ⟩; have h := logChainBounds_sound hx_lo hx_hi hok
  have hS : (scale250 : ℝ) = (d244 : ℝ) * (10 ^ 6 : ℝ) := by unfold scale250 d244; norm_num
  have hd4 := d244_pos; have h106 : (0 : ℝ) < (10 ^ 6 : ℝ) := by positivity
  have hloR : (lo244 : ℝ) * (10 ^ 6 : ℝ) <
      ((logChainBounds numLo numHi den a b c steps).2.1 : ℝ) := by exact_mod_cast hloZ
  have hhiR : ((logChainBounds numLo numHi den a b c steps).2.2 : ℝ) <
      (hi244 : ℝ) * (10 ^ 6 : ℝ) := by exact_mod_cast hhiZ
  exact ⟨(by rw [hS, div_lt_div_iff₀ hd4 (mul_pos hd4 h106)]; nlinarith :
      (lo244 : ℝ) / (d244 : ℝ) < _).trans_le h.1,
    h.2.trans_lt (by rw [hS, div_lt_div_iff₀ (mul_pos hd4 h106) hd4]; nlinarith)⟩

private lemma logPhi244_bounds :
    (logPhi244Lo : ℝ) / (d244 : ℝ) < Real.log Real.goldenRatio ∧
    Real.log Real.goldenRatio < (logPhi244Hi : ℝ) / (d244 : ℝ) :=
  log_bounds_of_chain244 phi246_bounds.1.le phi246_bounds.2.le (steps := phiChain)
    (a := -3) (b := -5) (c := 5) (by decide)
private lemma logAlpha244_bounds :
    (logAlpha244Lo : ℝ) / (d244 : ℝ) < Real.log Real.supergoldenRatio ∧
    Real.log Real.supergoldenRatio < (logAlpha244Hi : ℝ) / (d244 : ℝ) :=
  log_bounds_of_chain244 alpha246_bounds.1.le alpha246_bounds.2.le (steps := alphaChain)
    (a := -8) (b := 1) (c := 3) (by decide)
private lemma logMuLK244_bounds :
    (logMuLK244Lo : ℝ) / (d244 : ℝ) <
      Real.log (Real.supergoldenRatio ^ 3 * cAlphaReal * (Real.goldenRatio + 2)) ∧
    Real.log (Real.supergoldenRatio ^ 3 * cAlphaReal * (Real.goldenRatio + 2)) <
      (logMuLK244Hi : ℝ) / (d244 : ℝ) :=
  log_bounds_of_chain244 muArg245_bounds.1 muArg245_bounds.2 (steps := muChain)
    (a := 8) (b := 3) (c := -5) (by decide)

private lemma mkRat_d240_cast (n : ℤ) : ((mkRat n d240 : ℚ) : ℝ) = (n : ℝ) / (d240 : ℝ) := by
  rw [Rat.mkRat_eq_div]; push_cast; rfl
private def logPhi240LoNum : ℤ := logPhi244Lo / 10 ^ 4
private def logAlpha240LoNum : ℤ := logAlpha244Lo / 10 ^ 4
private def logMuLK240LoNum : ℤ := logMuLK244Lo / 10 ^ 4
private def tauLK240LoNum : ℤ :=
  (d3 7943385135905384857055767144431466294042821707999820226648602188955558
    7057906885530989055339610003432800981629080172446114155615599462045177886300679234587
    1065741347564139180331782242166445776041896194749126637325871344509320826509813186308 : ℕ)
private def tauLK240HiNum : ℤ := tauLK240LoNum + 1
private def muLK240LoNum : ℤ :=
  (d3 16501617795672554904443122620479845033859944133175154178681596805289799
    5808300044527447182706107349630741790594741959482962190864296929745776803103519974677
    9814596279847525410464795705160896399322540953579783456326019388086222728662890473812 : ℕ)
private def muLK240HiNum : ℤ := muLK240LoNum + 1

/-- Certified $240$-digit rational lower bound for $\log \varphi$. -/
def logPhi240_lo : ℚ := mkRat logPhi240LoNum d240
/-- Certified $240$-digit rational upper bound for $\log \varphi$. -/
def logPhi240_hi : ℚ := mkRat (logPhi240LoNum + 1) d240
/-- Certified $240$-digit rational lower bound for $\log \alpha$. -/
def logAlpha240_lo : ℚ := mkRat logAlpha240LoNum d240
/-- Certified $240$-digit rational upper bound for $\log \alpha$. -/
def logAlpha240_hi : ℚ := mkRat (logAlpha240LoNum + 1) d240
/-- Certified $240$-digit rational lower bound for $\log(\alpha^3 c_\alpha (\varphi + 2))$. -/
def logMuLK240_lo : ℚ := mkRat logMuLK240LoNum d240
/-- Certified $240$-digit rational upper bound for $\log(\alpha^3 c_\alpha (\varphi + 2))$. -/
def logMuLK240_hi : ℚ := mkRat (logMuLK240LoNum + 1) d240
/-- Certified $240$-digit rational lower bound for $\tau = \log \alpha / \log \varphi$. -/
def tauLK240_lo : ℚ := mkRat tauLK240LoNum d240
/-- Certified $240$-digit rational upper bound for $\tau = \log \alpha / \log \varphi$. -/
def tauLK240_hi : ℚ := mkRat tauLK240HiNum d240
/-- Certified $240$-digit rational lower bound across $\log \varphi$ for $\mu_{\mathrm{LK}}$. -/
def muLK240_lo : ℚ := mkRat muLK240LoNum d240
/-- Certified $240$-digit rational upper bound across $\log \varphi$ for $\mu_{\mathrm{LK}}$. -/
def muLK240_hi : ℚ := mkRat muLK240HiNum d240

private lemma bounds240_of_bounds244 {nLo nHi lo244 hi244 : ℤ} {x : ℝ}
    (hx : (lo244 : ℝ) / (d244 : ℝ) < x ∧ x < (hi244 : ℝ) / (d244 : ℝ))
    (hlo : nLo * 10 ^ 4 ≤ lo244) (hhi : hi244 ≤ nHi * 10 ^ 4) :
    ((mkRat nLo d240 : ℚ) : ℝ) < x ∧ x < ((mkRat nHi d240 : ℚ) : ℝ) := by
  rw [mkRat_d240_cast, mkRat_d240_cast]
  have hd : (d244 : ℝ) = (d240 : ℝ) * (10 ^ 4 : ℝ) := by unfold d244 d240; norm_num
  have hd0 := d240_pos; have h104 : (0 : ℝ) < (10 ^ 4 : ℝ) := by positivity
  have hloR : (nLo : ℝ) * (10 ^ 4 : ℝ) ≤ (lo244 : ℝ) := by exact_mod_cast hlo
  have hhiR : (hi244 : ℝ) ≤ (nHi : ℝ) * (10 ^ 4 : ℝ) := by exact_mod_cast hhi
  exact ⟨lt_of_le_of_lt (by rw [hd, div_le_div_iff₀ hd0 (mul_pos hd0 h104)]; nlinarith) hx.1,
    lt_of_lt_of_le hx.2 (by rw [hd, div_le_div_iff₀ (mul_pos hd0 h104) hd0]; nlinarith)⟩

/-- Certified $240$-digit enclosure for $\log \varphi$. -/
theorem logPhi240_bounds :
    (logPhi240_lo : ℝ) < Real.log Real.goldenRatio ∧
    Real.log Real.goldenRatio < (logPhi240_hi : ℝ) :=
  bounds240_of_bounds244 logPhi244_bounds (by decide) (by decide)
/-- Certified $240$-digit enclosure for $\log \alpha$. -/
theorem logAlpha240_bounds :
    (logAlpha240_lo : ℝ) < Real.log Real.supergoldenRatio ∧
    Real.log Real.supergoldenRatio < (logAlpha240_hi : ℝ) :=
  bounds240_of_bounds244 logAlpha244_bounds (by decide) (by decide)
/-- Certified $240$-digit enclosure for $\log(\alpha^3 c_\alpha (\varphi + 2))$. -/
theorem logMuLK240_bounds :
    (logMuLK240_lo : ℝ) <
      Real.log (Real.supergoldenRatio ^ 3 * cAlphaReal * (Real.goldenRatio + 2)) ∧
    Real.log (Real.supergoldenRatio ^ 3 * cAlphaReal * (Real.goldenRatio + 2)) <
      (logMuLK240_hi : ℝ) :=
  bounds240_of_bounds244 logMuLK244_bounds (by decide) (by decide)

private lemma ratio240_bounds {numLo numHi denLo denHi qLo qHi : ℤ} {x y : ℝ}
    (hx : (numLo : ℝ) / (d244 : ℝ) < x ∧ x < (numHi : ℝ) / (d244 : ℝ))
    (hy : (denLo : ℝ) / (d244 : ℝ) < y ∧ y < (denHi : ℝ) / (d244 : ℝ))
    (hpos : 0 < denLo ∧ 0 < qLo ∧ 0 < qHi)
    (hlo : qLo * denHi ≤ numLo * (d240 : ℤ)) (hhi : numHi * (d240 : ℤ) ≤ qHi * denLo) :
    ((mkRat qLo d240 : ℚ) : ℝ) < x / y ∧ x / y < ((mkRat qHi d240 : ℚ) : ℝ) := by
  rw [mkRat_d240_cast, mkRat_d240_cast]; have hd4 := d244_pos; have hd0 := d240_pos
  have hy_pos : 0 < y := lt_trans (div_pos (Int.cast_pos.mpr hpos.1) hd4) hy.1
  have hloR : (qLo : ℝ) * (denHi : ℝ) ≤ (numLo : ℝ) * (d240 : ℝ) := by exact_mod_cast hlo
  have hhiR : (numHi : ℝ) * (d240 : ℝ) ≤ (qHi : ℝ) * (denLo : ℝ) := by exact_mod_cast hhi
  refine ⟨(div_lt_div_iff₀ hd0 hy_pos).mpr ?_, (div_lt_div_iff₀ hy_pos hd0).mpr ?_⟩
  · have h2 : (qLo : ℝ) * ((denHi : ℝ) / (d244 : ℝ)) ≤
        (numLo : ℝ) / (d244 : ℝ) * (d240 : ℝ) := by
      rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff_of_pos_right hd4]; exact hloR
    linarith [mul_lt_mul_of_pos_left hy.2 (Int.cast_pos.mpr hpos.2.1),
      mul_lt_mul_of_pos_right hx.1 hd0]
  · have h2 : (numHi : ℝ) / (d244 : ℝ) * (d240 : ℝ) ≤
        (qHi : ℝ) * ((denLo : ℝ) / (d244 : ℝ)) := by
      rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff_of_pos_right hd4]; exact hhiR
    linarith [mul_lt_mul_of_pos_right hx.2 hd0,
      mul_lt_mul_of_pos_left hy.1 (Int.cast_pos.mpr hpos.2.2)]

/-- Certified $240$-digit enclosure for $\tau = \log \alpha / \log \varphi$. -/
theorem tauLK240_bounds :
    (tauLK240_lo : ℝ) < Real.log Real.supergoldenRatio / Real.log Real.goldenRatio ∧
    Real.log Real.supergoldenRatio / Real.log Real.goldenRatio < (tauLK240_hi : ℝ) :=
  ratio240_bounds logAlpha244_bounds logPhi244_bounds (by decide) (by decide) (by decide)
/-- Certified $240$-digit enclosure for $\mu_{\mathrm{LK}}$. -/
theorem muLK240_bounds :
    (muLK240_lo : ℝ) <
      Real.log (Real.supergoldenRatio ^ 3 * cAlphaReal * (Real.goldenRatio + 2)) /
        Real.log Real.goldenRatio ∧
    Real.log (Real.supergoldenRatio ^ 3 * cAlphaReal * (Real.goldenRatio + 2)) /
        Real.log Real.goldenRatio < (muLK240_hi : ℝ) :=
  ratio240_bounds logMuLK244_bounds logPhi244_bounds (by decide) (by decide) (by decide)

/-! ### 5. Large-$k$ Step 1 Dujella–Pethő Reduction via $q_{236}$ -/

private def qLK236 : ℕ := d2 312480201727216111530386865441163819362913987
  5088736400874889205195114363853234358597525895432843132534467900158441
private def pLK236 : ℤ := (d2 248215058966468462803652996843231664736115290
  402988728776237872157257212554806196743147744684716422443454385678237 : ℕ)
private def m0LK236 : ℤ := (d2 515642885761717921405355209391318664010478529
  5182749245760523288920898219093200657444358157650114042967122018705729 : ℕ)

private lemma frac_q_sub_eq (n p : ℤ) : (n : ℝ) / (d240 : ℝ) * (qLK236 : ℝ) - (p : ℝ) =
    ((n : ℝ) * (qLK236 : ℝ) - (p : ℝ) * (d240 : ℝ)) / (d240 : ℝ) := by field_simp [d240_pos.ne']
private lemma pow_557_decomp (x : ℝ) : (x ^ 185) ^ 3 * x ^ 2 = x ^ 557 := by
  rw [← pow_mul, ← pow_add]
private lemma step_rat_ineq {a b : ℝ} (ha : 0 < a) (h : 1684 * (qLK236 : ℝ) * a < 22 * b) :
    (16.84 : ℝ) * (qLK236 : ℝ) < (22 / 100 : ℝ) * (b / a) := by
  have hd := div_lt_div_of_pos_right h (by norm_num : (0 : ℝ) < 100)
  have h1 : (16.84 : ℝ) * (qLK236 : ℝ) * a < (22 / 100 : ℝ) * b := by
    rwa [show 1684 * (qLK236 : ℝ) * a / 100 = (16.84 : ℝ) * (qLK236 : ℝ) * a by ring,
      show 22 * b / 100 = (22 / 100 : ℝ) * b by ring] at hd
  rwa [mul_div_assoc', lt_div_iff₀ ha]

/-- Section 3.4 Large-$k$ Step 1 Dujella–Pethő reduction (`arXiv:2307.03919`, eq. (3.30),
repaired shift $\alpha^3 c_\alpha (\varphi + 2)$): no integers $0 \le m \le 8 \times 10^{112}$,
$s \in \mathbb{Z}$, and $k \ge 1114$ satisfy
$|m\tau - s + \mu_{\mathrm{LK}}| < 16.84\,\varphi^{-k/2}$. -/
theorem not_exists_largeK_step1 {m s k : ℤ} (hm0 : 0 ≤ m) (hmM : (m : ℝ) ≤ 8e112)
    (hk : 1114 ≤ k) :
    ¬ (|(m : ℝ) * (Real.log Real.supergoldenRatio / Real.log Real.goldenRatio) - (s : ℝ) +
        Real.log (Real.supergoldenRatio ^ 3 * cAlphaReal * (Real.goldenRatio + 2)) /
          Real.log Real.goldenRatio| <
      16.84 * Real.goldenRatio ^ (-(k : ℝ) / 2)) := by
  set τ : ℝ := Real.log Real.supergoldenRatio / Real.log Real.goldenRatio
  set μ : ℝ := Real.log (Real.supergoldenRatio ^ 3 * cAlphaReal * (Real.goldenRatio + 2)) /
    Real.log Real.goldenRatio
  have hτ := tauLK240_bounds; have hμ := muLK240_bounds
  rw [tauLK240_lo, tauLK240_hi, mkRat_d240_cast, mkRat_d240_cast] at hτ
  rw [muLK240_lo, muLK240_hi, mkRat_d240_cast, mkRat_d240_cast] at hμ
  have hd0 := d240_pos; have hq_nat : 0 < qLK236 := by decide
  have hq_pos : (0 : ℝ) < (qLK236 : ℝ) := Nat.cast_pos.mpr hq_nat
  have hτ_loR : (0 : ℝ) ≤ (tauLK240LoNum : ℝ) / (d240 : ℝ) * (qLK236 : ℝ) - (pLK236 : ℝ) := by
    rw [frac_q_sub_eq]; exact div_nonneg (by exact_mod_cast (by decide :
      0 ≤ tauLK240LoNum * (qLK236 : ℤ) - pLK236 * (d240 : ℤ))) hd0.le
  have hτ_hiR : (tauLK240HiNum : ℝ) / (d240 : ℝ) * (qLK236 : ℝ) - (pLK236 : ℝ) ≤
      (4 : ℝ) / (10 ^ 116 : ℝ) := by
    have h1 : (tauLK240HiNum : ℝ) * (qLK236 : ℝ) - (pLK236 : ℝ) * (d240 : ℝ) ≤
        4 * (10 ^ 124 : ℝ) := by exact_mod_cast (by decide :
          tauLK240HiNum * (qLK236 : ℤ) - pLK236 * (d240 : ℤ) ≤ 4 * 10 ^ 124)
    have hd_split : (d240 : ℝ) = (10 ^ 116 : ℝ) * (10 ^ 124 : ℝ) := by unfold d240; norm_num
    rw [frac_q_sub_eq, div_le_div_iff₀ hd0 (by positivity)]; nlinarith [hd_split]
  have hτ_dist : Real.distInt (τ * (qLK236 : ℝ)) ≤ (4 : ℝ) / (10 ^ 116 : ℝ) :=
    (Real.distInt_le_abs_sub_int _ pLK236).trans
      ((abs_of_nonneg (by linarith [mul_lt_mul_of_pos_right hτ.1 hq_pos])).trans_le
        (by linarith [mul_lt_mul_of_pos_right hτ.2 hq_pos]))
  have hμ_loR : -(1 / 2 : ℝ) <
      (muLK240LoNum : ℝ) / (d240 : ℝ) * (qLK236 : ℝ) - (m0LK236 : ℝ) := by
    have h1 : -(d240 : ℝ) <
        2 * ((muLK240LoNum : ℝ) * (qLK236 : ℝ) - (m0LK236 : ℝ) * (d240 : ℝ)) := by
      exact_mod_cast (by decide :
        -(d240 : ℤ) < 2 * (muLK240LoNum * (qLK236 : ℤ) - m0LK236 * (d240 : ℤ)))
    rw [frac_q_sub_eq, lt_div_iff₀ hd0]; linarith
  have hμ_hiR : (muLK240HiNum : ℝ) / (d240 : ℝ) * (qLK236 : ℝ) - (m0LK236 : ℝ) ≤
      -(2237 / 10000 : ℝ) := by
    have h1 : 10000 * ((muLK240HiNum : ℝ) * (qLK236 : ℝ) - (m0LK236 : ℝ) * (d240 : ℝ)) ≤
        -2237 * (d240 : ℝ) := by exact_mod_cast (by decide :
          10000 * (muLK240HiNum * (qLK236 : ℤ) - m0LK236 * (d240 : ℤ)) ≤ -2237 * (d240 : ℤ))
    rw [frac_q_sub_eq, div_le_iff₀ hd0]; linarith
  have hμ_dist : (2237 / 10000 : ℝ) ≤ Real.distInt (μ * (qLK236 : ℝ)) := by
    obtain ⟨n, hn⟩ := Real.exists_int_distInt_eq (μ * (qLK236 : ℝ))
    have hnhalf : |μ * (qLK236 : ℝ) - (n : ℝ)| ≤ 1 / 2 := hn ▸ Real.distInt_le_half _
    have hμ_neg : μ * (qLK236 : ℝ) - (m0LK236 : ℝ) ≤ -(2237 / 10000 : ℝ) := by
      linarith [mul_lt_mul_of_pos_right hμ.2 hq_pos]
    have hμ_gt : -(1 / 2 : ℝ) < μ * (qLK236 : ℝ) - (m0LK236 : ℝ) := by
      linarith [mul_lt_mul_of_pos_right hμ.1 hq_pos]
    have hdiff : |((m0LK236 - n : ℤ) : ℝ)| < 1 := by
      rw [Int.cast_sub, show (m0LK236 : ℝ) - (n : ℝ) =
        (μ * (qLK236 : ℝ) - (n : ℝ)) - (μ * (qLK236 : ℝ) - (m0LK236 : ℝ)) by ring]
      exact (abs_sub _ _).trans_lt
        (by rw [abs_of_neg (by linarith : μ * (qLK236 : ℝ) - (m0LK236 : ℝ) < 0)]; linarith)
    have hnm : m0LK236 = n := sub_eq_zero.mp (Int.abs_lt_one_iff.mp (by exact_mod_cast hdiff))
    rw [hn, ← hnm, abs_of_neg (by linarith)]; linarith
  have hε : (22 / 100 : ℝ) ≤
      Real.distInt (μ * (qLK236 : ℝ)) - 8e112 * Real.distInt (τ * (qLK236 : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hτ_dist (by norm_num : (0 : ℝ) ≤ 8e112)
    linarith [show (8e112 : ℝ) * ((4 : ℝ) / (10 ^ 116 : ℝ)) = 32 / 10000 by norm_num]
  have hq_abs_ge : (22 / 100 : ℝ) ≤ (qLK236 : ℝ) * |(m : ℝ) * τ - (s : ℝ) + μ| :=
    hε.trans (dujella_petho_lower_bound hq_nat τ μ 8e112 hm0 hmM s)
  intro hlt
  have hphi_gt1 := Real.one_lt_goldenRatio; have hphi_pos := zero_lt_one.trans hphi_gt1
  have hphi10 : (16180339887 / 10 ^ 10 : ℝ) < Real.goldenRatio :=
    (by rw [phi_lo_def]; push_cast; norm_num : _ < (phi_lo : ℝ)).trans phi_lo_lt
  have hpow_557 : (16180339887 / 10 ^ 10 : ℝ) ^ 557 < Real.goldenRatio ^ ((k : ℝ) / 2) := by
    have hkR : ((557 : ℕ) : ℝ) ≤ (k : ℝ) / 2 := by
      have : (1114 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      norm_num; linarith
    exact (pow_lt_pow_left₀ hphi10 (by norm_num) (by omega)).trans_le
      (Real.rpow_natCast Real.goldenRatio 557 ▸ Real.rpow_le_rpow_of_exponent_le hphi_gt1.le hkR)
  have hstep_R : (16.84 : ℝ) * (qLK236 : ℝ) <
      (22 / 100 : ℝ) * (16180339887 / 10 ^ 10 : ℝ) ^ 557 := by
    have hc := Nat.cast_lt (α := ℝ).mpr (by decide :
      1684 * qLK236 * (((10 ^ 10) ^ 185) ^ 3 * (10 ^ 10) ^ 2) <
        22 * ((16180339887 ^ 185) ^ 3 * 16180339887 ^ 2))
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hc
    rw [pow_557_decomp ((10 : ℝ) ^ 10), pow_557_decomp (16180339887 : ℝ)] at hc
    have haR_pos : (0 : ℝ) < (10 : ℝ) ^ 10 := by positivity
    rw [div_pow]; exact step_rat_ineq (pow_pos haR_pos 557) hc
  have hbound := hstep_R.trans (mul_lt_mul_of_pos_left hpow_557 (by norm_num : (0 : ℝ) < 22 / 100))
  have hphi_k_pos : 0 < Real.goldenRatio ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos hphi_pos _
  have hrhs_lt : (qLK236 : ℝ) * (16.84 * Real.goldenRatio ^ (-(k : ℝ) / 2)) < (22 / 100 : ℝ) := by
    rw [neg_div, Real.rpow_neg hphi_pos.le, show (qLK236 : ℝ) *
      (16.84 * (Real.goldenRatio ^ ((k : ℝ) / 2))⁻¹) = (16.84 * (qLK236 : ℝ)) /
        Real.goldenRatio ^ ((k : ℝ) / 2) by ring, div_lt_iff₀ hphi_k_pos]; linarith
  linarith [mul_lt_mul_of_pos_left hlt hq_pos]

end Papers.arxiv_2307_03919

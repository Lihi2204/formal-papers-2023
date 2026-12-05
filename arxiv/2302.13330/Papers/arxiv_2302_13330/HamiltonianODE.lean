module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Prałat, Harjas Singh, "Power of $k$
   Choices in the Semi-Random Graph Process", arXiv:2302.13330,
   https://arxiv.org/abs/2302.13330, DOI: https://doi.org/10.37236/11909. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_13330.HamiltonianODECore

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Rational-Barrier Lyapunov Exit Bound and Blowup Threshold for ODE `(12)`

Rational-barrier Lyapunov proof of `hamMaxTime k ε ≤ 297 / 100 < 3` (`k = 1` and `k ≥ 2`),
intermediate hitting time `x(σ₀) = 1 - ε / 2`, and canonical blowup threshold `hamThreshold k`
($u_k \in [1, 3)$) under standard Lean axioms for *Power of $k$ Choices in the Semi-Random Graph
Process* by Paweł Prałat and Harjas Singh (`arXiv:2302.13330`).

## Main declarations

* `hamMaxTime_le`, `hamMaxTime_lt_three`, `exists_hamHitTime`, `hamMaxTime_antitone`: analytic exit
  bound `hamMaxTime k ε ≤ 297 / 100 < 3` and existence of `σ₀` where `x(σ₀) = 1 - ε / 2`.
* `hamThreshold`, `one_le_hamThreshold`, `hamThreshold_lt_three`, `one_le_hamThreshold_lt_three`:
  canonical ODE `(12)` blowup threshold $u_k \in [1, 3)$.

## Source correspondence

Source file: `main.tex`:
* Section 5.1 (`\label{sec:ham_upperbound}`, lines 522--648).

## Formalization Notes

* None in ODE `(12)` analysis.
-/

public section

namespace Papers.arxiv_2302_13330

open Filter MeasureTheory Metric Real Set
open scoped ENNReal NNReal Topology

/-! ### Section 3: Rational-Barrier Lyapunov Exit Bound and Blowup Threshold `u_k ∈ [1, 3)` -/

section AnalyticExitBoundAndThreshold

private lemma mono_of_hasDerivAt_nonneg {f : ℝ → ℝ} {c d : ℝ} (hcd : c ≤ d)
    (hfc : ContinuousOn f (Set.Icc c d))
    (hfd : ∀ w ∈ Set.Ioo c d, ∃ d', HasDerivAt f d' w ∧ 0 ≤ d') : f c ≤ f d :=
  monotoneOn_of_deriv_nonneg (convex_Icc c d) hfc
    (fun w hw ↦ (hfd w (interior_Icc (α := ℝ) ▸
      hw)).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun w hw ↦ let ⟨_, hd', hn⟩ := hfd w (interior_Icc (α := ℝ) ▸ hw); hd'.deriv.symm ▸ hn)
    ⟨le_rfl, hcd⟩ ⟨hcd, le_rfl⟩ hcd

private lemma one_add_nat_mul_le_pow (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    1 + (k : ℝ) * c ≤ (1 + c) ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    push_cast
    calc 1 + ((m : ℝ) + 1) * c = (1 + (m : ℝ) * c) + c := by ring
      _ ≤ (1 + c) ^ m + c := by linarith
      _ ≤ (1 + c) ^ m + (1 + c) ^ m * c := by
          linarith [mul_le_mul_of_nonneg_right (one_le_pow₀ (by linarith : 1 ≤ 1 + c) (n := m)) hc]
      _ = (1 + c) ^ (m + 1) := by rw [pow_succ]; ring

private lemma one_sub_nat_mul_le_pow (k : ℕ) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    1 - (k : ℝ) * c ≤ (1 - c) ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    push_cast
    have hpow : (1 - c) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    calc 1 - ((m : ℝ) + 1) * c = (1 - (m : ℝ) * c) - c := by ring
      _ ≤ (1 - c) ^ m - c := by linarith
      _ ≤ (1 - c) ^ m - (1 - c) ^ m * c := by linarith [mul_le_of_le_one_left hc0 hpow]
      _ = (1 - c) ^ (m + 1) := by rw [pow_succ]; ring

private lemma pow_le_self_of_pos {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    r ^ k ≤ r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  calc r ^ (m + 1) = r ^ m * r := pow_succ r m
    _ ≤ 1 * r := mul_le_mul_of_nonneg_right (pow_le_one₀ hr0 hr1) hr0
    _ = r := one_mul r

private lemma ham_bernoulli_bounds {k : ℕ} (hk : 1 ≤ k) {x r : ℝ}
    (hr0 : 0 ≤ r) (h5r : 5 * r ≤ x) (hx1 : x < 1) :
    let u := 1 - x
    let s := Real.sqrt ((k : ℝ) * u)
    let a := (k : ℝ) * r
    (s ^ 2 + 2 * a) / (1 + s ^ 2 + 2 * a) ≤ 1 - (x - 2 * r) ^ k ∧
      -5 * a ≤ -x ^ k + 2 * (x - 2 * r) ^ k - (3 * r) ^ k ∧
      1 - s ^ 2 - 7 * a ≤ -x ^ k + 2 * (x - 2 * r) ^ k - (3 * r) ^ k := by
  dsimp only
  set u := 1 - x
  set s := Real.sqrt ((k : ℝ) * u)
  set a := (k : ℝ) * r
  have hu_pos : 0 < u := by dsimp [u]; linarith
  have hs2 : s ^ 2 = (k : ℝ) * u := Real.sq_sqrt (by positivity)
  have hc0 : 0 ≤ u + 2 * r := by positivity
  have hc1 : u + 2 * r ≤ 1 := by dsimp [u]; linarith
  have hxr_eq : x - 2 * r = 1 - (u + 2 * r) := by dsimp [u]; ring
  have hkc : (k : ℝ) * (u + 2 * r) = s ^ 2 + 2 * a := by rw [hs2]; dsimp [a]; ring
  have hbern1 : (x - 2 * r) ^ k * (1 + s ^ 2 + 2 * a) ≤ 1 := by
    rw [hxr_eq, show 1 + s ^ 2 + 2 * a = 1 + (k : ℝ) * (u + 2 * r) by linarith]
    calc (1 - (u + 2 * r)) ^ k * (1 + (k : ℝ) * (u + 2 * r))
        ≤ (1 - (u + 2 * r)) ^ k * (1 + (u + 2 * r)) ^ k :=
          mul_le_mul_of_nonneg_left (one_add_nat_mul_le_pow k hc0) (pow_nonneg (by linarith) k)
      _ = (1 - (u + 2 * r) ^ 2) ^ k := by rw [← mul_pow]; ring_nf
      _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
  have hz : (s ^ 2 + 2 * a) / (1 + s ^ 2 + 2 * a) ≤ 1 - (x - 2 * r) ^ k := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hdiff : x ^ k - (x - 2 * r) ^ k ≤ 2 * a := by
    have h := ham_abs_pow_sub_pow_le (a := x) (b := x - 2 * r) (M := 1) (k := k) zero_le_one
      (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)
    have habs : |x - (x - 2 * r)| = 2 * r := by
      rw [show x - (x - 2 * r) = 2 * r by ring, abs_of_nonneg (by linarith)]
    rw [one_pow, mul_one, habs] at h
    exact (le_abs_self _).trans (h.trans_eq (by dsimp [a]; ring))
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := (Nat.one_le_cast (α := ℝ)).mpr hk
  have h3rk : (3 * r) ^ k ≤ 3 * a :=
    (pow_le_self_of_pos hk (by linarith) (by linarith)).trans (by dsimp [a]; nlinarith)
  have hxr_nn : 0 ≤ (x - 2 * r) ^ k := pow_nonneg (by linarith) k
  have hxr_low : 1 - s ^ 2 - 2 * a ≤ (x - 2 * r) ^ k := by
    rw [hxr_eq, show 1 - s ^ 2 - 2 * a = 1 - (k : ℝ) * (u + 2 * r) by linarith]
    exact one_sub_nat_mul_le_pow k hc0 hc1
  exact ⟨hz, by linarith, by linarith⟩

private lemma ham_lyapunov_algebraic_ge_two {s a Q : ℝ} (hs : 0 < s) (ha : 0 ≤ a)
    (hQ1 : -5 * a ≤ Q) (hQ2 : 1 - s ^ 2 - 7 * a ≤ Q) :
    let z := (s ^ 2 + 2 * a) / (1 + s ^ 2 + 2 * a)
    3 / 4 ≤ z + (4 / 5) * z / s + (7 / 20) * Q * s ^ 2 / (s ^ 2 + 3 * a) ^ 2 := by
  dsimp only
  set z := (s ^ 2 + 2 * a) / (1 + s ^ 2 + 2 * a)
  have hden1 : 0 < 1 + s ^ 2 + 2 * a := by positivity
  have hden2 : 0 < s ^ 2 + 3 * a := by positivity
  rcases le_or_gt 1 s with hs1 | hs1
  · have hz_ge : s ^ 2 / (1 + s ^ 2) ≤ z := by
      dsimp [z]; rw [div_le_div_iff₀ (by positivity) hden1]; nlinarith
    have h1 : 9 / 10 ≤ z + (4 / 5) * z / s := by
      have hfac : z + (4 / 5) * z / s = z * ((5 * s + 4) / (5 * s)) := by field_simp [hs.ne']
      rw [hfac]
      calc (9 / 10 : ℝ) ≤ (s ^ 2 / (1 + s ^ 2)) * ((5 * s + 4) / (5 * s)) := by
            rw [div_mul_div_comm, div_le_div_iff₀ (by norm_num) (by positivity)]
            have hpoly : 0 ≤ 5 * s * (s - 1) * (s + 9) :=
              mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hs1)) (by linarith)
            linarith
        _ ≤ z * ((5 * s + 4) / (5 * s)) := mul_le_mul_of_nonneg_right hz_ge (by positivity)
    have h2 : -(7 / 48 : ℝ) ≤ (7 / 20) * Q * s ^ 2 / (s ^ 2 + 3 * a) ^ 2 := by
      calc -(7 / 48 : ℝ) ≤ (7 / 20) * (-5 * a) * s ^ 2 / (s ^ 2 + 3 * a) ^ 2 := by
            rw [le_div_iff₀ (sq_pos_of_pos hden2)]
            nlinarith [sq_nonneg (s ^ 2 - 3 * a)]
        _ ≤ (7 / 20) * Q * s ^ 2 / (s ^ 2 + 3 * a) ^ 2 := by gcongr
    linarith
  · have hstep : z + (4 / 5) * z / s +
        (7 / 20) * (1 - s ^ 2 - 7 * a) * s ^ 2 / (s ^ 2 + 3 * a) ^ 2 ≤
        z + (4 / 5) * z / s + (7 / 20) * Q * s ^ 2 / (s ^ 2 + 3 * a) ^ 2 := by gcongr
    refine le_trans ?_ hstep
    let t : ℝ := a / s
    have ht : 0 ≤ t := div_nonneg ha hs.le
    have ha_eq : a = t * s := (div_mul_cancel₀ a hs.ne').symm
    have hus : 0 ≤ 1 - s := by linarith
    dsimp [z]
    have hclear : 3 / 4 ≤ (s ^ 2 + 2 * a) / (1 + s ^ 2 + 2 * a) +
        4 / 5 * ((s ^ 2 + 2 * a) / (1 + s ^ 2 + 2 * a)) / s +
        7 / 20 * (1 - s ^ 2 - 7 * a) * s ^ 2 / (s ^ 2 + 3 * a) ^ 2 ↔
        0 ≤ (s ^ 2 + 2 * a) * (20 * s + 16) * (s ^ 2 + 3 * a) ^ 2 +
          7 * (1 - s ^ 2 - 7 * a) * s ^ 3 * (1 + s ^ 2 + 2 * a) -
          15 * s * (1 + s ^ 2 + 2 * a) * (s ^ 2 + 3 * a) ^ 2 := by
      have hd : 0 < 20 * s * (1 + s ^ 2 + 2 * a) * (s ^ 2 + 3 * a) ^ 2 := by positivity
      constructor <;> intro h
      · have hm := mul_le_mul_of_nonneg_right h hd.le
        field_simp [hs.ne', hden1.ne', hden2.ne'] at hm; linarith
      · rw [← sub_nonneg]
        have hq : (s ^ 2 + 2 * a) / (1 + s ^ 2 + 2 * a) +
            4 / 5 * ((s ^ 2 + 2 * a) / (1 + s ^ 2 + 2 * a)) / s +
            7 / 20 * (1 - s ^ 2 - 7 * a) * s ^ 2 / (s ^ 2 + 3 * a) ^ 2 - 3 / 4 =
            ((s ^ 2 + 2 * a) * (20 * s + 16) * (s ^ 2 + 3 * a) ^ 2 +
              7 * (1 - s ^ 2 - 7 * a) * s ^ 3 * (1 + s ^ 2 + 2 * a) -
              15 * s * (1 + s ^ 2 + 2 * a) * (s ^ 2 + 3 * a) ^ 2) /
              (20 * s * (1 + s ^ 2 + 2 * a) * (s ^ 2 + 3 * a) ^ 2) := by
          field_simp [hs.ne', hden1.ne', hden2.ne']; ring
        rw [hq]; exact div_nonneg h hd.le
    rw [hclear, ha_eq]
    let c0 := 288 * t * (t - 1 / 3) ^ 2 + 57 * (t - 16 / 57) ^ 2 + 143 / 57
    let c1 := 1242 * t * (t - 1 / 3) ^ 2 + 624 * (t - 263 / 1248) ^ 2 + 719 / 2496
    let c2 := 1998 * t * (t - 1 / 5) ^ 2 + 5021 / 5 * (t - 8173 / 50210) ^ 2 + 985571 / 2510500
    let c3 := 1422 * t ^ 3 + 482 * (t - 71 / 482) ^ 2 + 1707 / 482
    let c4 := 378 * t ^ 3 + 208 * (t - 5 / 104) ^ 2 + 287 / 52
    have hc0 : 0 ≤ c0 := by dsimp [c0]; positivity
    have hc1 : 0 ≤ c1 := by dsimp [c1]; positivity
    have hc2 : 0 ≤ c2 := by dsimp [c2]; positivity
    have hc3 : 0 ≤ c3 := by dsimp [c3]; positivity
    have hc4 : 0 ≤ c4 := by dsimp [c4]; positivity
    rw [show (s ^ 2 + 2 * (t * s)) * (20 * s + 16) * (s ^ 2 + 3 * (t * s)) ^ 2 +
        7 * (1 - s ^ 2 - 7 * (t * s)) * s ^ 3 * (1 + s ^ 2 + 2 * (t * s)) -
        15 * s * (1 + s ^ 2 + 2 * (t * s)) * (s ^ 2 + 3 * (t * s)) ^ 2 =
        s ^ 3 * ((1 - s) ^ 4 * c0 + s * (1 - s) ^ 3 * c1 + s ^ 2 * (1 - s) ^ 2 * c2 +
          s ^ 3 * (1 - s) * c3 + s ^ 4 * c4) by
      dsimp [c0, c1, c2, c3, c4]; ring]
    positivity

private lemma ham_lyapunov_algebraic_one {s a : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (ha : 0 ≤ a) :
    17 / 20 ≤ (s ^ 2 + 2 * a) + (3 / 5) * (s ^ 2 + 2 * a) / s +
      (2 / 5) * (1 - s ^ 2 - 7 * a) * s ^ 2 / (s ^ 2 + 2 * a) ^ 2 := by
  have hden : 0 < s ^ 2 + 2 * a := by positivity
  let t : ℝ := a / s
  have ht : 0 ≤ t := div_nonneg ha hs0.le
  have ha_eq : a = t * s := (div_mul_cancel₀ a hs0.ne').symm
  have hus : 0 ≤ 1 - s := by linarith
  have hclear : 17 / 20 ≤ (s ^ 2 + 2 * a) + (3 / 5) * (s ^ 2 + 2 * a) / s +
      (2 / 5) * (1 - s ^ 2 - 7 * a) * s ^ 2 / (s ^ 2 + 2 * a) ^ 2 ↔
      0 ≤ (s ^ 2 + 2 * a) ^ 3 * (20 * s + 12) + 8 * (1 - s ^ 2 - 7 * a) * s ^ 3 -
        17 * s * (s ^ 2 + 2 * a) ^ 2 := by
    have hd : 0 < 20 * s * (s ^ 2 + 2 * a) ^ 2 := by positivity
    constructor <;> intro h
    · have hm := mul_le_mul_of_nonneg_right h hd.le
      field_simp [hs0.ne', hden.ne'] at hm; linarith
    · rw [← sub_nonneg]
      have hq : (s ^ 2 + 2 * a) + (3 / 5) * (s ^ 2 + 2 * a) / s +
          (2 / 5) * (1 - s ^ 2 - 7 * a) * s ^ 2 / (s ^ 2 + 2 * a) ^ 2 - 17 / 20 =
          ((s ^ 2 + 2 * a) ^ 3 * (20 * s + 12) + 8 * (1 - s ^ 2 - 7 * a) * s ^ 3 -
            17 * s * (s ^ 2 + 2 * a) ^ 2) / (20 * s * (s ^ 2 + 2 * a) ^ 2) := by
        field_simp [hs0.ne', hden.ne']; ring
      rw [hq]; exact div_nonneg h hd.le
  rw [hclear, ha_eq]
  let d0 := 96 * t * (t - 1 / 2) ^ 2 + 28 * (t - 3 / 7) ^ 2 + 20 / 7
  let d1 := 1216 * t * (t - 1 / 2) ^ 2 + 612 * (t - 107 / 306) ^ 2 + 2015 / 153
  let d2 := 6880 * t * (t - 1 / 3) ^ 2 + 7580 / 3 * (t - 2174 / 5685) ^ 2 + 2328371 / 51165
  let d3 := 23040 * t * (t - 1 / 3) ^ 2 + 12780 * (t - 1843 / 6390) ^ 2 + 140216 / 3195
  let d4 := 50880 * t * (t - 1 / 4) ^ 2 + 28920 * (t - 1209 / 4820) ^ 2 + 87917 / 2410
  let d5 := 77952 * t * (t - 1 / 4) ^ 2 + 57960 * (t - 64 / 345) ^ 2 + 8904 / 115
  let d6 := 84672 * t * (t - 1 / 4) ^ 2 + 77448 * (t - 247 / 1844) ^ 2 + 229047 / 922
  let d7 := 65280 * t ^ 3 + 38040 * (t - 357 / 3170) ^ 2 + 867856 / 1585
  let d8 := 35040 * t ^ 3 + 26220 * (t - 88 / 2185) ^ 2 + 1200592 / 2185
  let d9 := 12480 * t ^ 3 + 11380 * (t + 93 / 5690) ^ 2 + 833471 / 2845
  let d10 := 2656 * t ^ 3 + 2852 * (t + 2 / 31) ^ 2 + 2701 / 31
  let d11 := 256 * t ^ 3 + 316 * (t + 17 / 158) ^ 2 + 896 / 79
  have hd0 : 0 ≤ d0 := by dsimp [d0]; positivity
  have hd1 : 0 ≤ d1 := by dsimp [d1]; positivity
  have hd2 : 0 ≤ d2 := by dsimp [d2]; positivity
  have hd3 : 0 ≤ d3 := by dsimp [d3]; positivity
  have hd4 : 0 ≤ d4 := by dsimp [d4]; positivity
  have hd5 : 0 ≤ d5 := by dsimp [d5]; positivity
  have hd6 : 0 ≤ d6 := by dsimp [d6]; positivity
  have hd7 : 0 ≤ d7 := by dsimp [d7]; positivity
  have hd8 : 0 ≤ d8 := by dsimp [d8]; positivity
  have hd9 : 0 ≤ d9 := by dsimp [d9]; positivity
  have hd10 : 0 ≤ d10 := by dsimp [d10]; positivity
  have hd11 : 0 ≤ d11 := by dsimp [d11]; positivity
  rw [show (s ^ 2 + 2 * (t * s)) ^ 3 * (20 * s + 12) + 8 * (1 - s ^ 2 - 7 * (t * s)) * s ^ 3 -
      17 * s * (s ^ 2 + 2 * (t * s)) ^ 2 =
      s ^ 3 * ((1 - s) ^ 11 * d0 + s * (1 - s) ^ 10 * d1 + s ^ 2 * (1 - s) ^ 9 * d2 +
        s ^ 3 * (1 - s) ^ 8 * d3 + s ^ 4 * (1 - s) ^ 7 * d4 + s ^ 5 * (1 - s) ^ 6 * d5 +
        s ^ 6 * (1 - s) ^ 5 * d6 + s ^ 7 * (1 - s) ^ 4 * d7 + s ^ 8 * (1 - s) ^ 3 * d8 +
        s ^ 9 * (1 - s) ^ 2 * d9 + s ^ 10 * (1 - s) * d10 + s ^ 11 * d11) by
    dsimp [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11]; ring]
  positivity

/-- **Analytic Exit-Time Upper Bound for ODE `(12)`**: for every `k ≥ 1` and `0 < ε ≤ 1 / 8`,
`hamMaxTime k ε ≤ 297 / 100`. -/
theorem hamMaxTime_le {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8) :
    hamMaxTime k ε ≤ 297 / 100 := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  let x : ℝ → ℝ := fun w ↦ hamMaxSol k ε w 0
  let yw : ℝ → ℝ := fun w ↦ hamMaxSol k ε w 1
  let r : ℝ → ℝ := fun w ↦ hamMaxSol k ε w 2
  let u : ℝ → ℝ := fun w ↦ 1 - x w
  let W : ℝ → ℝ := fun w ↦ 2 - 2 * x w - yw w
  have hbound : ∀ τ ∈ Set.Ioo 0 (hamMaxTime k ε), τ ≤ 297 / 100 := fun τ hτ ↦ by
    have hIcc : Set.Icc 0 τ ⊆ Set.Ico 0 (hamMaxTime k ε) := Set.Icc_subset_Ico_right hτ.2
    have hx_c := (hamMaxSol_continuousOn hε0 hε_le 0).mono hIcc
    have hy_c := (hamMaxSol_continuousOn hε0 hε_le 1).mono hIcc
    have hr_c := (hamMaxSol_continuousOn hε0 hε_le 2).mono hIcc
    have hu_c : ContinuousOn u (Set.Icc 0 τ) := continuousOn_const.sub hx_c
    have hW_c : ContinuousOn W (Set.Icc 0 τ) :=
      (continuousOn_const.sub (hx_c.const_mul 2)).sub hy_c
    rcases eq_or_lt_of_le hk with rfl | hk2
    · let den : ℝ → ℝ := fun w ↦ u w + 2 * r w
      let V : ℝ → ℝ := fun w ↦
        (1 / 2) * W w + (3 * Real.sqrt 2 / 5) * Real.sqrt (W w) - (2 / 5) * (r w / den w)
      have hden_ne : ∀ w ∈ Set.Icc 0 τ, den w ≠ 0 := fun w hw ↦ by
        obtain ⟨_, hy0, hr0, _, hxy1⟩ := hamMaxSol_invariants le_rfl hε0 hε_le (hIcc hw)
        dsimp [den, u, x, r]; linarith
      have hV_c : ContinuousOn V (Set.Icc 0 τ) :=
        ((hW_c.const_mul _).add ((Real.continuous_sqrt.comp_continuousOn hW_c).const_mul _)).sub
          ((hr_c.div (hu_c.add (hr_c.const_mul 2)) hden_ne).const_mul _)
      have hmono := mono_of_hasDerivAt_nonneg (f := fun w ↦ -V w - (17 / 20) * w) hτ.1.le
        (hV_c.neg.sub ((continuousOn_id' _).const_mul _)) fun w hw ↦ by
          have hw_ioo : w ∈ Set.Ioo 0 (hamMaxTime 1 ε) := ⟨hw.1, hw.2.trans hτ.2⟩
          obtain ⟨hx0, hy0, hr0, h5r, hxy1⟩ :=
            hamMaxSol_invariants le_rfl hε0 hε_le ⟨hw.1.le, hw_ioo.2⟩
          have hu_pos : 0 < u w := by dsimp [u, x]; linarith
          have hW_pos : 0 < W w := by dsimp [W, x, yw]; linarith
          have hW_le : W w ≤ 2 * u w := by dsimp [W, u, x, yw]; linarith
          have hden_pos : 0 < den w := by dsimp [den]; linarith
          let Z := x w - 2 * r w
          let dx := hamODEField 1 0 (w, hamMaxSol 1 ε w)
          let dy := hamODEField 1 1 (w, hamMaxSol 1 ε w)
          let dr := hamODEField 1 2 (w, hamMaxSol 1 ε w)
          let Q := -x w + 2 * Z - 3 * r w
          have hxd : HasDerivAt x dx w := hamMaxSol_hasDerivAt hε0 hε_le hw_ioo 0
          have hyd : HasDerivAt yw dy w := hamMaxSol_hasDerivAt hε0 hε_le hw_ioo 1
          have hrd : HasDerivAt r dr w := hamMaxSol_hasDerivAt hε0 hε_le hw_ioo 2
          have hud : HasDerivAt u (-dx) w :=
            ((hasDerivAt_const w (1 : ℝ)).sub hxd).congr_deriv (by ring)
          have hWd : HasDerivAt W (-2 * (1 - Z)) w := by
            refine (((hasDerivAt_const w (2 : ℝ)).sub (hxd.const_mul 2)).sub hyd).congr_deriv ?_
            simp only [dx, dy, hamODEField_zero, hamODEField_one, pow_one, Z, x, r]
            field_simp [hu_pos.ne']; ring
          have hWsqrt : HasDerivAt (fun v ↦ Real.sqrt (W v))
              ((-2 * (1 - Z)) / (2 * Real.sqrt (W w))) w := hWd.sqrt hW_pos.ne'
          have hdend : HasDerivAt den (-dx + 2 * dr) w := hud.add (hrd.const_mul 2)
          have hquot : HasDerivAt (fun v ↦ r v / den v) (Q * u w / (den w) ^ 2) w := by
            refine (hrd.div hdend hden_pos.ne').congr_deriv ?_
            congr 1
            have hu_ne : 1 - hamMaxSol 1 ε w 0 ≠ 0 := hu_pos.ne'
            simp only [den, dr, dx, hamODEField_zero, hamODEField_two, pow_one, Q, Z, u, x, r]
            field_simp [hu_ne]; ring
          have hVd : HasDerivAt V ((1 / 2) * (-2 * (1 - Z)) +
              (3 * Real.sqrt 2 / 5) * ((-2 * (1 - Z)) / (2 * Real.sqrt (W w))) -
              (2 / 5) * (Q * u w / (den w) ^ 2)) w :=
            ((hWd.const_mul (1 / 2)).add (hWsqrt.const_mul _)).sub (hquot.const_mul _)
          refine ⟨_, hVd.neg.sub ((hasDerivAt_id w).const_mul (17 / 20)), ?_⟩
          let s := Real.sqrt (u w)
          let a := r w
          have hs_pos : 0 < s := Real.sqrt_pos.mpr hu_pos
          have hs2 : s ^ 2 = u w := Real.sq_sqrt hu_pos.le
          have hs1 : s ≤ 1 := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by dsimp [u, x]; linarith)
          have hsqrtW_le : Real.sqrt (W w) ≤ Real.sqrt 2 * s := by
            calc Real.sqrt (W w) ≤ Real.sqrt (2 * u w) := Real.sqrt_le_sqrt hW_le
              _ = Real.sqrt 2 * s := Real.sqrt_mul (by norm_num) (u w)
          have h1Z_eq : 1 - Z = s ^ 2 + 2 * a := by rw [hs2]; dsimp [Z, u, a]; ring
          have hQ_eq : Q = 1 - s ^ 2 - 7 * a := by rw [hs2]; dsimp [Q, Z, u, a]; ring
          have hden_eq : den w = s ^ 2 + 2 * a := by dsimp [den, a]; rw [hs2]
          have hsqrt_term : (3 / 5) * (s ^ 2 + 2 * a) / s ≤
              -((3 * Real.sqrt 2 / 5) * ((-2 * (1 - Z)) / (2 * Real.sqrt (W w)))) := by
            have hW_s_pos : 0 < Real.sqrt (W w) := Real.sqrt_pos.mpr hW_pos
            have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
            rw [h1Z_eq, show -((3 * Real.sqrt 2 / 5) * ((-2 * (s ^ 2 + 2 * a)) /
                (2 * Real.sqrt (W w)))) =
              (3 * Real.sqrt 2 * (s ^ 2 + 2 * a)) / (5 * Real.sqrt (W w)) by
                field_simp [hW_s_pos.ne'],
              show (3 / 5) * (s ^ 2 + 2 * a) / s =
                (3 * Real.sqrt 2 * (s ^ 2 + 2 * a)) / (5 * (Real.sqrt 2 * s)) by
                field_simp [hs_pos.ne', hs2_pos.ne']]
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
          have halg := ham_lyapunov_algebraic_one hs_pos hs1 hr0
          have hQ_term : -(-(2 / 5) * (Q * u w / (den w) ^ 2)) =
              (2 / 5) * (1 - s ^ 2 - 7 * a) * s ^ 2 / (s ^ 2 + 2 * a) ^ 2 := by
            rw [hQ_eq, hden_eq, hs2]; ring
          linarith [show -((1 / 2) * (-2 * (1 - Z))) = s ^ 2 + 2 * a by rw [h1Z_eq]; ring]
      have hV0 : V 0 = 11 / 5 := by
        have hx0 : x 0 = 0 := hamMaxSol_zero hε0 hε_le 0
        have hy0 : yw 0 = 0 := hamMaxSol_zero hε0 hε_le 1
        have hr0 : r 0 = 0 := hamMaxSol_zero hε0 hε_le 2
        dsimp [V, W, u, den]; rw [hx0, hy0, hr0]
        have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have hW2 : (2 : ℝ) - 2 * 0 - 0 = 2 := by norm_num
        rw [hW2]; nlinarith
      have hVτ : -(1 / 5 : ℝ) ≤ V τ := by
        obtain ⟨_, hy0, hr0, _, hxy1⟩ := hamMaxSol_invariants le_rfl hε0 hε_le ⟨hτ.1.le, hτ.2⟩
        have hW_pos : 0 ≤ W τ := by dsimp [W, x, yw]; linarith
        have hden_pos : 0 < den τ := by dsimp [den, u, x]; linarith
        have hq_le : r τ / den τ ≤ 1 / 2 := by
          rw [div_le_iff₀ hden_pos]; dsimp [den, u, x]; linarith
        have h1 : 0 ≤ (1 / 2) * W τ + (3 * Real.sqrt 2 / 5) * Real.sqrt (W τ) := by positivity
        dsimp [V]; linarith
      linarith
    · have hk2' : 2 ≤ k := hk2
      let den : ℝ → ℝ := fun w ↦ u w + 3 * r w
      let V : ℝ → ℝ := fun w ↦
        (1 / 2) * W w + (4 * Real.sqrt 2 / (5 * Real.sqrt k)) * Real.sqrt (W w) -
          (7 / (20 * (k : ℝ))) * (r w / den w)
      have hden_ne : ∀ w ∈ Set.Icc 0 τ, den w ≠ 0 := fun w hw ↦ by
        obtain ⟨_, hy0, hr0, _, hxy1⟩ := hamMaxSol_invariants hk hε0 hε_le (hIcc hw)
        dsimp [den, u, x, r]; linarith
      have hV_c : ContinuousOn V (Set.Icc 0 τ) :=
        ((hW_c.const_mul _).add ((Real.continuous_sqrt.comp_continuousOn hW_c).const_mul _)).sub
          ((hr_c.div (hu_c.add (hr_c.const_mul 3)) hden_ne).const_mul _)
      have hmono := mono_of_hasDerivAt_nonneg (f := fun w ↦ -V w - (3 / 4) * w) hτ.1.le
        (hV_c.neg.sub ((continuousOn_id' _).const_mul _)) fun w hw ↦ by
          have hw_ioo : w ∈ Set.Ioo 0 (hamMaxTime k ε) := ⟨hw.1, hw.2.trans hτ.2⟩
          obtain ⟨hx0, hy0, hr0, h5r, hxy1⟩ :=
            hamMaxSol_invariants hk hε0 hε_le ⟨hw.1.le, hw_ioo.2⟩
          have hx1 : x w < 1 := by dsimp [x]; linarith
          have hu_pos : 0 < u w := by dsimp [u]; linarith
          have hW_pos : 0 < W w := by dsimp [W, x, yw]; linarith
          have hW_le : W w ≤ 2 * u w := by dsimp [W, u, x, yw]; linarith
          have hden_pos : 0 < den w := by dsimp [den]; linarith
          let Z := (x w - 2 * r w) ^ k
          let dx := hamODEField k 0 (w, hamMaxSol k ε w)
          let dy := hamODEField k 1 (w, hamMaxSol k ε w)
          let dr := hamODEField k 2 (w, hamMaxSol k ε w)
          let Q := -(x w) ^ k + 2 * Z - (3 * r w) ^ k
          have hxd : HasDerivAt x dx w := hamMaxSol_hasDerivAt hε0 hε_le hw_ioo 0
          have hyd : HasDerivAt yw dy w := hamMaxSol_hasDerivAt hε0 hε_le hw_ioo 1
          have hrd : HasDerivAt r dr w := hamMaxSol_hasDerivAt hε0 hε_le hw_ioo 2
          have hud : HasDerivAt u (-dx) w :=
            ((hasDerivAt_const w (1 : ℝ)).sub hxd).congr_deriv (by ring)
          have hWd : HasDerivAt W (-2 * (1 - Z)) w := by
            refine (((hasDerivAt_const w (2 : ℝ)).sub (hxd.const_mul 2)).sub hyd).congr_deriv ?_
            simp only [dx, dy, hamODEField_zero, hamODEField_one, Z, x, r]
            field_simp [hu_pos.ne']; ring
          have hWsqrt : HasDerivAt (fun v ↦ Real.sqrt (W v))
              ((-2 * (1 - Z)) / (2 * Real.sqrt (W w))) w := hWd.sqrt hW_pos.ne'
          have hdend : HasDerivAt den (-dx + 3 * dr) w := hud.add (hrd.const_mul 3)
          have hquot : HasDerivAt (fun v ↦ r v / den v) (Q * u w / (den w) ^ 2) w := by
            refine (hrd.div hdend hden_pos.ne').congr_deriv ?_
            congr 1
            have hu_ne : 1 - hamMaxSol k ε w 0 ≠ 0 := hu_pos.ne'
            simp only [den, dr, dx, hamODEField_zero, hamODEField_two, Q, Z, u, x, r]
            field_simp [hu_ne]; ring
          have hVd : HasDerivAt V ((1 / 2) * (-2 * (1 - Z)) +
              (4 * Real.sqrt 2 / (5 * Real.sqrt k)) * ((-2 * (1 - Z)) / (2 * Real.sqrt (W w))) -
              (7 / (20 * (k : ℝ))) * (Q * u w / (den w) ^ 2)) w :=
            ((hWd.const_mul (1 / 2)).add (hWsqrt.const_mul _)).sub (hquot.const_mul _)
          refine ⟨_, hVd.neg.sub ((hasDerivAt_id w).const_mul (3 / 4)), ?_⟩
          let s := Real.sqrt ((k : ℝ) * u w)
          let a := (k : ℝ) * r w
          have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
          have hs_eq : Real.sqrt k * Real.sqrt (u w) = s :=
            (Real.sqrt_mul (Nat.cast_nonneg k) (u w)).symm
          have hs2 : s ^ 2 = (k : ℝ) * u w := Real.sq_sqrt (by positivity)
          obtain ⟨hz_le, hQ1, hQ2⟩ := ham_bernoulli_bounds hk hr0 h5r hx1
          have halg := ham_lyapunov_algebraic_ge_two hs_pos (by positivity : 0 ≤ a) hQ1 hQ2
          have h1Z_nn : 0 ≤ 1 - Z := by
            have : Z ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
            linarith
          have hsqrtW_le : Real.sqrt k * Real.sqrt (W w) ≤ Real.sqrt 2 * s := by
            calc Real.sqrt k * Real.sqrt (W w)
                ≤ Real.sqrt k * Real.sqrt (2 * u w) :=
                  mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hW_le) (Real.sqrt_nonneg _)
              _ = Real.sqrt 2 * s := by
                  rw [Real.sqrt_mul (by norm_num) (u w), ← mul_assoc, mul_comm (Real.sqrt k),
                    mul_assoc, hs_eq]
          have hsqrt_term : (4 / 5) * (1 - Z) / s ≤
              -((4 * Real.sqrt 2 / (5 * Real.sqrt k)) *
                ((-2 * (1 - Z)) / (2 * Real.sqrt (W w)))) := by
            have hW_s_pos : 0 < Real.sqrt (W w) := Real.sqrt_pos.mpr hW_pos
            have hk_s_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
            have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
            rw [show -((4 * Real.sqrt 2 / (5 * Real.sqrt k)) *
                ((-2 * (1 - Z)) / (2 * Real.sqrt (W w)))) =
              (4 * Real.sqrt 2 * (1 - Z)) / (5 * (Real.sqrt k * Real.sqrt (W w))) by
                field_simp [hW_s_pos.ne', hk_s_pos.ne'],
              show (4 / 5) * (1 - Z) / s =
                (4 * Real.sqrt 2 * (1 - Z)) / (5 * (Real.sqrt 2 * s)) by
                field_simp [hs_pos.ne', hs2_pos.ne']]
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
          have hQ_term : -(-(7 / (20 * (k : ℝ))) * (Q * u w / (den w) ^ 2)) =
              (7 / 20) * Q * s ^ 2 / (s ^ 2 + 3 * a) ^ 2 := by
            have hs_den : s ^ 2 + 3 * a = (k : ℝ) * den w := by rw [hs2]; dsimp [a, den]; ring
            rw [hs_den, hs2]; field_simp [hk_pos.ne', hden_pos.ne']
          have hmono_z : (s ^ 2 + 2 * a) / (1 + s ^ 2 + 2 * a) +
              (4 / 5) * ((s ^ 2 + 2 * a) / (1 + s ^ 2 + 2 * a)) / s ≤
              (1 - Z) + (4 / 5) * (1 - Z) / s :=
            add_le_add hz_le (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hz_le (by norm_num)) hs_pos.le)
          linarith [show -((1 / 2) * (-2 * (1 - Z))) = 1 - Z by ring]
      have hV0 : V 0 ≤ 54 / 25 := by
        have hx0 : x 0 = 0 := hamMaxSol_zero hε0 hε_le 0
        have hy0 : yw 0 = 0 := hamMaxSol_zero hε0 hε_le 1
        have hr0 : r 0 = 0 := hamMaxSol_zero hε0 hε_le 2
        have hsqrt_k_ge : Real.sqrt 2 ≤ Real.sqrt k :=
          Real.sqrt_le_sqrt (by exact_mod_cast hk2')
        have hs2_le : Real.sqrt 2 ≤ 29 / 20 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 29 / 20)]
          exact Real.sqrt_le_sqrt (by norm_num)
        have hs2_sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have hdiv : (4 * Real.sqrt 2 / (5 * Real.sqrt k)) * Real.sqrt 2 ≤ 29 / 25 := by
          calc (4 * Real.sqrt 2 / (5 * Real.sqrt k)) * Real.sqrt 2
              = 8 / (5 * Real.sqrt k) := by
                rw [div_mul_eq_mul_div, mul_assoc, hs2_sq]; ring
            _ ≤ 8 / (5 * Real.sqrt 2) :=
                div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
            _ = (4 / 5) * Real.sqrt 2 := by
                have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
                field_simp [h2ne]; nlinarith
            _ ≤ 29 / 25 := by linarith
        dsimp [V, W, u, den]; rw [hx0, hy0, hr0]
        rw [show (2 : ℝ) - 2 * 0 - 0 = 2 by norm_num]; simp only [zero_div]; linarith
      have hVτ : -(7 / 120 : ℝ) ≤ V τ := by
        obtain ⟨_, hy0, hr0, _, hxy1⟩ := hamMaxSol_invariants hk hε0 hε_le ⟨hτ.1.le, hτ.2⟩
        have hW_pos : 0 ≤ W τ := by dsimp [W, x, yw]; linarith
        have hden_pos : 0 < den τ := by dsimp [den, u, x]; linarith
        have hq_le : r τ / den τ ≤ 1 / 3 := by
          rw [div_le_iff₀ hden_pos]; dsimp [den, u, x]; linarith
        have hk2_cast : (2 : ℝ) ≤ k := by exact_mod_cast hk2'
        have hcoef : (7 / (20 * (k : ℝ))) * (r τ / den τ) ≤ 7 / 120 := by
          have h740 : 7 / (20 * (k : ℝ)) ≤ 7 / 40 :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
          nlinarith only [h740, hq_le, div_nonneg hr0 hden_pos.le]
        have h1 : 0 ≤ (1 / 2) * W τ + (4 * Real.sqrt 2 / (5 * Real.sqrt k)) * Real.sqrt (W τ) := by
          positivity
        dsimp [V]; linarith
      linarith
  by_contra! hgt
  have hpos := hamMaxSol_pos (k := k) hε0 hε_le
  let τ := (297 / 100 + min 3 (hamMaxTime k ε)) / 2
  have hmin : 297 / 100 < min 3 (hamMaxTime k ε) := lt_min (by norm_num) hgt
  exact absurd (hbound τ ⟨by dsimp [τ]; linarith,
    by dsimp [τ]; linarith [min_le_right (3 : ℝ) (hamMaxTime k ε)]⟩) (by dsimp [τ]; linarith)

/-- Strictly under the `s = 3` boundary: `hamMaxTime k ε < 3` for `k ≥ 1`, `0 < ε ≤ 1 / 8`. -/
theorem hamMaxTime_lt_three {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8) :
    hamMaxTime k ε < 3 :=
  (hamMaxTime_le hk hε0 hε_le).trans_lt (by norm_num)

/-- Path density bound `x(s) ≤ s` on `[0, hamMaxTime k ε)` (`k ≥ 1`), via `(2 x + y)' ≤ 2`. -/
theorem hamMaxSol_zero_le_self {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8)
    {s : ℝ} (hs : s ∈ Set.Ico 0 (hamMaxTime k ε)) :
    hamMaxSol k ε s 0 ≤ s := by
  have hIcc : Set.Icc 0 s ⊆ Set.Ico 0 (hamMaxTime k ε) := Set.Icc_subset_Ico_right hs.2
  have hx_c := (hamMaxSol_continuousOn hε0 hε_le 0).mono hIcc
  have hy_c := (hamMaxSol_continuousOn hε0 hε_le 1).mono hIcc
  have hm := mono_of_hasDerivAt_nonneg
    (f := fun w ↦ 2 * w - (2 * hamMaxSol k ε w 0 + hamMaxSol k ε w 1)) hs.1
    (((continuousOn_id' _).const_mul 2).sub ((hx_c.const_mul 2).add hy_c)) fun w hw ↦ by
      have hw_ioo : w ∈ Set.Ioo 0 (hamMaxTime k ε) := ⟨hw.1, hw.2.trans hs.2⟩
      obtain ⟨_, hy0, hr0, h5r, hxy1⟩ := hamMaxSol_invariants hk hε0 hε_le ⟨hw.1.le, hw_ioo.2⟩
      have hu_pos : 0 < 1 - hamMaxSol k ε w 0 := by linarith
      have hd := (((hasDerivAt_id w).const_mul 2).sub
        (((hamMaxSol_hasDerivAt hε0 hε_le hw_ioo 0).const_mul 2).add
          (hamMaxSol_hasDerivAt hε0 hε_le hw_ioo 1)))
      refine ⟨_, hd, ?_⟩
      have hid : 2 * (1 : ℝ) - (2 * hamODEField k 0 (w, hamMaxSol k ε w) +
          hamODEField k 1 (w, hamMaxSol k ε w)) =
          2 * (hamMaxSol k ε w 0 - 2 * hamMaxSol k ε w 2) ^ k := by
        rw [hamODEField_zero, hamODEField_one]; field_simp [hu_pos.ne']; ring
      rw [hid]
      exact mul_nonneg zero_le_two (pow_nonneg (by linarith) k)
  have hy_nn := (hamMaxSol_invariants hk hε0 hε_le hs).2.1
  rw [hamMaxSol_zero hε0 hε_le 0, hamMaxSol_zero hε0 hε_le 1] at hm
  linarith

private lemma hamMaxSol_zero_mono {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8) :
    MonotoneOn (fun s ↦ hamMaxSol k ε s 0) (Set.Ico 0 (hamMaxTime k ε)) := fun a ha b hb hab ↦ by
  have hIcc : Set.Icc a b ⊆ Set.Ico 0 (hamMaxTime k ε) :=
    fun w hw ↦ ⟨ha.1.trans hw.1, hw.2.trans_lt hb.2⟩
  exact mono_of_hasDerivAt_nonneg hab ((hamMaxSol_continuousOn hε0 hε_le 0).mono hIcc) fun w hw ↦ by
    have hw_ioo : w ∈ Set.Ioo 0 (hamMaxTime k ε) := ⟨ha.1.trans_lt hw.1, hw.2.trans hb.2⟩
    obtain ⟨hx0, hy0, hr0, h5r, hxy1⟩ := hamMaxSol_invariants hk hε0 hε_le ⟨hw_ioo.1.le, hw_ioo.2⟩
    refine ⟨_, hamMaxSol_hasDerivAt hε0 hε_le hw_ioo 0, ?_⟩
    rw [hamODEField_zero]
    have h1 : (hamMaxSol k ε w 0) ^ k ≤ (hamMaxSol k ε w 0 + hamMaxSol k ε w 1) ^ k :=
      pow_le_pow_left₀ hx0 (by linarith) k
    have h2 : (hamMaxSol k ε w 0 - 2 * hamMaxSol k ε w 2) ^ k ≤ (hamMaxSol k ε w 0) ^ k :=
      pow_le_pow_left₀ (by linarith) (by linarith) k
    have h3 : 0 ≤ 1 + hamMaxSol k ε w 1 / (1 - hamMaxSol k ε w 0) :=
      add_nonneg zero_le_one (div_nonneg hy0 (by linarith))
    nlinarith only [h1, h2, h3]

/-- Uniform `4`-Lipschitz upper bound for `x` on `[0, hamMaxTime k ε)` (`k ≥ 1`). -/
theorem hamMaxSol_zero_lipschitz {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < hamMaxTime k ε) :
    hamMaxSol k ε b 0 - hamMaxSol k ε a 0 ≤ 4 * (b - a) := by
  have hIcc : Set.Icc a b ⊆ Set.Ico 0 (hamMaxTime k ε) :=
    fun w hw ↦ ⟨ha.trans hw.1, hw.2.trans_lt hb⟩
  have hm := mono_of_hasDerivAt_nonneg (f := fun w ↦ 4 * w - hamMaxSol k ε w 0) hab
    (((continuousOn_id' _).const_mul 4).sub ((hamMaxSol_continuousOn hε0 hε_le 0).mono hIcc))
    fun w hw ↦ by
      have hw_ioo : w ∈ Set.Ioo 0 (hamMaxTime k ε) := ⟨ha.trans_lt hw.1, hw.2.trans hb⟩
      obtain ⟨hx0, hy0, hr0, h5r, hxy1⟩ :=
        hamMaxSol_invariants hk hε0 hε_le ⟨hw_ioo.1.le, hw_ioo.2⟩
      refine ⟨_, ((hasDerivAt_id w).const_mul 4).sub (hamMaxSol_hasDerivAt hε0 hε_le hw_ioo 0), ?_⟩
      rw [hamODEField_zero]
      have hp1 : (hamMaxSol k ε w 0 + hamMaxSol k ε w 1) ^ k ≤ 1 :=
        pow_le_one₀ (by linarith) hxy1.le
      have hp0 : 0 ≤ (hamMaxSol k ε w 0) ^ k := pow_nonneg hx0 k
      have hpx1 : (hamMaxSol k ε w 0) ^ k ≤ 1 := pow_le_one₀ hx0 (by linarith)
      have hpxr0 : 0 ≤ (hamMaxSol k ε w 0 - 2 * hamMaxSol k ε w 2) ^ k :=
        pow_nonneg (by linarith) k
      have hpxr_le : (hamMaxSol k ε w 0 - 2 * hamMaxSol k ε w 2) ^ k ≤ (hamMaxSol k ε w 0) ^ k :=
        pow_le_pow_left₀ (by linarith) (by linarith) k
      have hy_div : hamMaxSol k ε w 1 / (1 - hamMaxSol k ε w 0) ≤ 1 :=
        (div_le_one (by linarith)).mpr (by linarith)
      have hsub1 : (hamMaxSol k ε w 0 + hamMaxSol k ε w 1) ^ k - (hamMaxSol k ε w 0) ^ k ≤ 1 := by
        linarith only [hp1, hp0]
      have hsub2 : 0 ≤ (hamMaxSol k ε w 0) ^ k - (hamMaxSol k ε w 0 - 2 * hamMaxSol k ε w 2) ^ k :=
        sub_nonneg.mpr hpxr_le
      have hsub3 : (hamMaxSol k ε w 0) ^ k - (hamMaxSol k ε w 0 - 2 * hamMaxSol k ε w 2) ^ k ≤ 1 :=
        by linarith only [hpx1, hpxr0]
      nlinarith only [hsub1, hsub2, hsub3, hy_div]
  linarith

/-- Existence of a hitting time `σ₀ ∈ [0, hamMaxTime k ε)` where `x(σ₀) = 1 - ε / 2` and `(s, y s)`
maintains `ℓ^∞`-distance at least `ε / 6` from `frontier (hamODEDomain ε)` on `[0, σ₀)`. -/
theorem exists_hamHitTime {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ 1 / 8) :
    ∃ σ₀ ∈ Set.Ico (0 : ℝ) (hamMaxTime k ε),
      hamMaxSol k ε σ₀ 0 = 1 - ε / 2 ∧
      (∀ s ∈ Set.Ico 0 σ₀,
        ε / 6 ≤ Metric.infDist (s, hamMaxSol k ε s) (frontier (hamODEDomain ε))) := by
  have hmax_le := hamMaxTime_le hk hε0 hε_le
  have hex_gt : ∃ s₁ ∈ Set.Ico (0 : ℝ) (hamMaxTime k ε), 1 - ε / 2 < hamMaxSol k ε s₁ 0 := by
    by_contra! hall
    have hdist_ge : ∀ s ∈ Set.Ico (0 : ℝ) (hamMaxTime k ε),
        ε / 6 ≤ Metric.infDist (s, hamMaxSol k ε s) (hamODEDomain ε)ᶜ := fun s hs ↦ by
      have hmem := hamMaxSol_mem_domain (k := k) hε0 hε_le hs
      obtain ⟨hx0, hy0, hr0, h5r, hxy1⟩ := hamMaxSol_invariants hk hε0 hε_le hs
      have hxs := hall s hs
      have hs_le : s ≤ 297 / 100 := hs.2.le.trans hmax_le
      rw [infDist_compl_eq_infDist_frontier_of_isBounded (isBounded_hamODEDomain hε0) hmem]
      exact le_infDist_frontier_hamODEDomain hε0 hmem (by positivity)
        (by dsimp; linarith [hs.1]) (by dsimp; linarith)
        (by dsimp; linarith) (by dsimp; linarith)
        (by dsimp; linarith) (by dsimp; linarith)
        (by dsimp; linarith) (by dsimp; linarith)
    have hev : ∀ᶠ s in 𝓝[<] hamMaxTime k ε,
        ε / 6 ≤ Metric.infDist (s, hamMaxSol k ε s) (hamODEDomain ε)ᶜ :=
      Filter.mem_of_superset (Ioo_mem_nhdsLT (hamMaxSol_pos hε0 hε_le))
        fun s hs ↦ hdist_ge s ⟨hs.1.le, hs.2⟩
    have hle0 : ε / 6 ≤ 0 := ge_of_tendsto (hamMaxSol_tendsto_compl hε0 hε_le) hev
    linarith
  obtain ⟨s₁, hs₁, hgt⟩ := hex_gt
  have hivt : 1 - ε / 2 ∈ (fun s ↦ hamMaxSol k ε s 0) '' Set.Icc 0 s₁ :=
    intermediate_value_Icc hs₁.1
      ((hamMaxSol_continuousOn hε0 hε_le 0).mono (Set.Icc_subset_Ico_right hs₁.2))
      ⟨by rw [hamMaxSol_zero hε0 hε_le 0]; linarith, hgt.le⟩
  obtain ⟨σ₀, hσ₀_mem, hσ₀_eq⟩ := hivt
  have hσ₀_ico : σ₀ ∈ Set.Ico 0 (hamMaxTime k ε) := ⟨hσ₀_mem.1, hσ₀_mem.2.trans_lt hs₁.2⟩
  refine ⟨σ₀, hσ₀_ico, hσ₀_eq, fun s hs ↦ ?_⟩
  have hs_ico : s ∈ Set.Ico 0 (hamMaxTime k ε) := ⟨hs.1, hs.2.trans hσ₀_ico.2⟩
  have hmem := hamMaxSol_mem_domain (k := k) hε0 hε_le hs_ico
  obtain ⟨hx0, hy0, hr0, h5r, hxy1⟩ := hamMaxSol_invariants hk hε0 hε_le hs_ico
  have hxs : hamMaxSol k ε s 0 ≤ 1 - ε / 2 :=
    (hamMaxSol_zero_mono hk hε0 hε_le hs_ico hσ₀_ico hs.2.le).trans_eq hσ₀_eq
  have hs_le : s ≤ 297 / 100 := hs_ico.2.le.trans hmax_le
  exact le_infDist_frontier_hamODEDomain hε0 hmem (by positivity)
    (by dsimp; linarith [hs.1]) (by dsimp; linarith)
    (by dsimp; linarith) (by dsimp; linarith)
    (by dsimp; linarith) (by dsimp; linarith)
    (by dsimp; linarith) (by dsimp; linarith)

/-- Monotonicity of `hamMaxTime k ε` as `ε` decreases (`0 < ε₁ ≤ ε₂ ≤ 1 / 8`). -/
theorem hamMaxTime_antitone {k : ℕ} (hk : 1 ≤ k) {ε₁ ε₂ : ℝ}
    (hε₁ : 0 < ε₁) (h12 : ε₁ ≤ ε₂) (hε₂ : ε₂ ≤ 1 / 8) :
    hamMaxTime k ε₂ ≤ hamMaxTime k ε₁ := by
  have hε₂0 : 0 < ε₂ := hε₁.trans_le h12
  have hε₁_le : ε₁ ≤ 1 / 8 := h12.trans hε₂
  by_contra! hgt
  let σ₀ := (hamMaxTime k ε₁ + hamMaxTime k ε₂) / 2
  have hpos₁ := hamMaxSol_pos (k := k) hε₁ hε₁_le
  have hσ₀_pos : 0 ≤ σ₀ := by dsimp [σ₀]; linarith
  have hσ₀_lt₂ : σ₀ < hamMaxTime k ε₂ := by dsimp [σ₀]; linarith
  have hsol_on : IsODESystemSolOn (hamODEField k) (hamODEDomain ε₁) 0 σ₀ (hamMaxSol k ε₂) := by
    have hsub_cc : Set.Icc 0 σ₀ ⊆ Set.Ico 0 (hamMaxTime k ε₂) := Set.Icc_subset_Ico_right hσ₀_lt₂
    have hsub_co : Set.Ico 0 σ₀ ⊆ Set.Ico 0 (hamMaxTime k ε₂) :=
      Set.Ico_subset_Ico_right hσ₀_lt₂.le
    rw [isODESystemSolOn_iff]
    refine ⟨hσ₀_pos, (isMaximalODESystemSol_iff.mp (hamMaxSol_maximal hε₂0 hε₂)).2.1,
      continuousOn_pi.mpr fun j ↦ (hamMaxSol_continuousOn hε₂0 hε₂ j).mono hsub_cc,
      fun s hs ↦ ?_, fun s hs j ↦ ((isMaximalODESystemSol_iff.mp
        (hamMaxSol_maximal hε₂0 hε₂)).2.2.2.1 s (hsub_co hs) j).mono hsub_co⟩
    rcases mem_hamODEDomain.mp (hamMaxSol_mem_domain (k := k) hε₂0 hε₂ (hsub_co hs)) with
      ⟨_, _, hx0, hx1, hy0, hy1, hr0, hr1⟩
    have hs_lt3 : s < 3 := (hsub_co hs).2.trans (hamMaxTime_lt_three hk hε₂0 hε₂)
    exact mem_hamODEDomain.mpr
      ⟨by linarith [hs.1], hs_lt3, hx0, by linarith, hy0, hy1, hr0, hr1⟩
  have hle := (hamMaxSol_unique_on hε₁ hε₁_le hsol_on).1
  dsimp [σ₀] at hle; linarith

/-- **Canonical ODE `(12)` Blowup Threshold `u_k`**: supremum of `hamMaxTime k ε` over
`ε ∈ (0, 1 / 8)`. -/
noncomputable def hamThreshold (k : ℕ) : ℝ :=
  sSup (hamMaxTime k '' Set.Ioo (0 : ℝ) (1 / 8))

/-- Every `ε ∈ (0, 1 / 8)` satisfies `hamMaxTime k ε ≤ hamThreshold k` (`k ≥ 1`). -/
theorem hamMaxTime_le_hamThreshold {k : ℕ} (hk : 1 ≤ k) {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 8)) :
    hamMaxTime k ε ≤ hamThreshold k :=
  le_csSup ⟨297 / 100, by rintro _ ⟨ε', hε', rfl⟩; exact hamMaxTime_le hk hε'.1 hε'.2.le⟩
    ⟨ε, hε, rfl⟩

/-- **Theorem 5.1 Lower Bound (`1 ≤ u_k`)**: for every `k ≥ 1`, `1 ≤ hamThreshold k`. -/
theorem one_le_hamThreshold {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ hamThreshold k := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let ε := min (1 / 16 : ℝ) (2 * δ)
  have hε_ioo : ε ∈ Set.Ioo (0 : ℝ) (1 / 8) :=
    ⟨lt_min (by norm_num) (by positivity), (min_le_left _ _).trans_lt (by norm_num)⟩
  obtain ⟨σ₀, hσ₀_ico, hσ₀_eq, _⟩ := exists_hamHitTime hk hε_ioo.1 hε_ioo.2.le
  have hle_s := hamMaxSol_zero_le_self hk hε_ioo.1 hε_ioo.2.le hσ₀_ico
  rw [hσ₀_eq] at hle_s
  have hσ_le : σ₀ ≤ hamThreshold k := hσ₀_ico.2.le.trans (hamMaxTime_le_hamThreshold hk hε_ioo)
  have hε_le_δ : ε ≤ 2 * δ := min_le_right _ _
  linarith

/-- **Theorem 5.1 Analytic Upper Bound (`u_k < 3`)**: for every `k ≥ 1`, `hamThreshold k < 3`. -/
theorem hamThreshold_lt_three {k : ℕ} (hk : 1 ≤ k) :
    hamThreshold k < 3 := by
  have hne : (hamMaxTime k '' Set.Ioo (0 : ℝ) (1 / 8)).Nonempty :=
    ⟨hamMaxTime k (1 / 16), 1 / 16, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hle : hamThreshold k ≤ 297 / 100 :=
    csSup_le hne (by rintro _ ⟨ε, hε, rfl⟩; exact hamMaxTime_le hk hε.1 hε.2.le)
  exact hle.trans_lt (by norm_num)

/-- Combined range `1 ≤ hamThreshold k ∧ hamThreshold k < 3` (`k ≥ 1`). -/
theorem one_le_hamThreshold_lt_three {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ hamThreshold k ∧ hamThreshold k < 3 :=
  ⟨one_le_hamThreshold hk, hamThreshold_lt_three hk⟩

end AnalyticExitBoundAndThreshold

end Papers.arxiv_2302_13330

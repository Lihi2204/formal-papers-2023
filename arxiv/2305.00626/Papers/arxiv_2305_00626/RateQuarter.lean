module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell and Paul Levrie, "On two-term
   hypergeometric recursions with free lower parameters", arXiv:2305.00626,
   https://arxiv.org/abs/2305.00626. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00626.CatalanKummerSeeds

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Rate-`1/4` Two-Term Hypergeometric Recursions and Series Accelerations

This module formalizes Sections 4.1 and 4.5 of Campbell and Levrie (`arXiv:2305.00626`), deriving
two-term recurrences and convergence-rate-`1/4` hypergeometric series accelerations for the
families `F(n, k) = (a)_k (b)_k / (n)_k^2`, `F(n, k) = (a)_k (b)_k / ((k + n) (n)_k^2)`, and
`F(n, k) = (a)_k (b)_k / ((n)_k (a + n)_k)`, together with all closed-form evaluations in
Examples 4.2–4.11 and Examples 4.28–4.31.

## Main declarations

* **Section 4.1 (`(a)_k (b)_k / (n)_k^2`)**:
  `Papers.arxiv_2305_00626.zeilbergerCertSq`, `zeilberger_diff_poch_two_div_sq`,
  `accelSqStep1`, `accelSqStep2`, `tsum_poch_two_div_sq_rec`, `hasSum_poch_two_div_sq_accel`,
  `tsum_poch_two_div_sq_accel`, `example_4_2_ramanujan`, `example_4_3_guillera`,
  `example_4_4_catalan`, `example_4_5`, `example_4_6_log_two`, `example_4_7`, `example_4_8`,
  `example_4_9`, `example_4_10`.
* **Section 4.1 shifted variant (`(a)_k (b)_k / ((k + n) (n)_k^2)`)**:
  `Papers.arxiv_2305_00626.zeilbergerCertSqShift`,
  `zeilberger_diff_poch_two_div_sq_shift`, `accelSqShiftStep1`, `accelSqShiftStep2`,
  `tsum_poch_two_div_sq_shift_rec`, `tsum_poch_two_div_sq_shift_accel`, `example_4_11`.
* **Section 4.5 (`(a)_k (b)_k / ((n)_k (a + n)_k)`)**:
  `Papers.arxiv_2305_00626.zeilbergerCertAdd`, `zeilberger_diff_poch_two_div_add`,
  `accelAddStep1`, `accelAddStep2`, `tsum_poch_two_div_add_rec`,
  `tsum_poch_two_div_add_accel`, `example_4_28`, `example_4_29`, `example_4_30`,
  `example_4_31_genHypergeom`, `example_4_31_twoFOne`.

## Source correspondence

* `FreeV48.tex` (`arXiv:2305.00626`):
  - Section 4.1: `zeilbergerCertSq`, `tsum_poch_two_div_sq_rec`,
    `tsum_poch_two_div_sq_accel`, `example_4_2_ramanujan`–`example_4_10`,
    `tsum_poch_two_div_sq_shift_rec`, `tsum_poch_two_div_sq_shift_accel`, `example_4_11`.
  - Section 4.5:
    `zeilbergerCertAdd`, `tsum_poch_two_div_add_rec`, `tsum_poch_two_div_add_accel`,
    `example_4_28`–`example_4_31_twoFOne`.
-/

public section

noncomputable section

open Filter Finset
open scoped Nat Topology

namespace Papers.arxiv_2305_00626

/-! ### Reusable Pochhammer shift, asymptotic, and seed helpers -/

section Helpers

private lemma poch_shift_one_eq {c : ℝ} (hc : c ≠ 0) (j : ℕ) :
    poch (c + 1) j = ((c + (j : ℝ)) / c) * poch c j := by
  have h1 := poch_succ c j; have h2 := poch_succ_left c j; field_simp [hc]; linarith

private lemma poch_div_add_one_eq {p q : ℝ} (hp : p ≠ 0) (hq : q ≠ 0) (j : ℕ) :
    poch (p / q + 1) j = ((p + q * (j : ℝ)) / p) * poch (p / q) j := by
  rw [poch_shift_one_eq (div_ne_zero hp hq) j]; field_simp [hp, hq]

private lemma poch_three_halves_eq_mul_half (j : ℕ) :
    poch (3 / 2) j = (2 * (j : ℝ) + 1) * poch (1 / 2) j := by
  have h := poch_div_add_one_eq (p := 1) (q := 2) one_ne_zero two_ne_zero j
  norm_num at h; linarith

private lemma poch_two_eq_mul_one (j : ℕ) :
    poch 2 j = ((j : ℝ) + 1) * poch 1 j := by
  have h := poch_shift_one_eq (c := 1) one_ne_zero j; norm_num at h; linarith

private lemma poch_rat_shift {r p q : ℝ} (hr : r = p / q + 1) (hp : p ≠ 0) (hq : q ≠ 0) (j : ℕ) :
    poch r j = ((p + q * (j : ℝ)) / p) * poch (p / q) j := by
  rw [hr]; exact poch_div_add_one_eq hp hq j

private lemma eventually_abs_le_of_tendsto {u : ℕ → ℝ} {L : ℝ} (hu : Tendsto u atTop (𝓝 L)) :
    ∃ M : ℝ, ∀ᶠ j in atTop, |u j| ≤ M := by
  refine ⟨|L| + 1, ?_⟩
  filter_upwards [(hu.abs).eventually (gt_mem_nhds (by linarith : |L| < |L| + 1))] with j hj
  exact hj.le

private lemma isLinearBounded_affine (c0 c1 : ℝ) :
    ∃ M : ℝ, ∀ᶠ k : ℕ in atTop, |c0 + c1 * (k : ℝ)| ≤ M * ((k : ℝ) + 1) := by
  refine ⟨|c0| + |c1|, Eventually.of_forall fun (k : ℕ) ↦ ?_⟩
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  calc |c0 + c1 * (k : ℝ)|
      ≤ |c0| + |c1 * (k : ℝ)| := abs_add_le _ _
    _ = |c0| + |c1| * (k : ℝ) := by rw [abs_mul, abs_of_nonneg hk]
    _ ≤ (|c0| + |c1|) * ((k : ℝ) + 1) := by
        have : 0 ≤ |c0| := abs_nonneg _; have : 0 ≤ |c1| := abs_nonneg _; nlinarith

private lemma tendsto_one_div_nat_pow : ∀ m : ℕ, 1 ≤ m →
    Tendsto (fun j : ℕ ↦ (1 : ℝ) / (j : ℝ) ^ m) atTop (𝓝 0)
  | 0, hm => by omega
  | 1, _ => by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
  | m + 2, _ => by
      have hm := (tendsto_one_div_nat_pow (m + 1) (by omega)).mul (tendsto_one_div_nat_pow 1 le_rfl)
      rw [mul_zero] at hm; exact hm.congr fun j ↦ by simp only [pow_succ]; ring

private lemma tendsto_rat_quad {a2 a1 a0 b2 b1 b0 : ℝ} (hb2 : b2 ≠ 0) :
    Tendsto (fun j : ℕ ↦
        (a2 * (j : ℝ) ^ 2 + a1 * (j : ℝ) + a0) / (b2 * (j : ℝ) ^ 2 + b1 * (j : ℝ) + b0))
      atTop (𝓝 (a2 / b2)) := by
  have h1 := tendsto_one_div_nat_pow 1 (by norm_num)
  have h2 := tendsto_one_div_nat_pow 2 (by norm_num)
  have hnum := (tendsto_const_nhds (x := a2)).add ((h1.const_mul a1).add (h2.const_mul a0))
  have hden := (tendsto_const_nhds (x := b2)).add ((h1.const_mul b1).add (h2.const_mul b0))
  simp only [mul_zero, add_zero] at hnum hden
  refine (hnum.div hden hb2).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with j hj
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj
  simp only [Pi.div_apply, pow_one]; field_simp [hj0]; ring

private lemma tsum_eq_of_accel_shift {a_seq u : ℕ → ℝ} {c S : ℝ} (hc : c ≠ 0)
    (hhas : HasSum a_seq S) (hterm : ∀ j : ℕ, a_seq j = c * u (j + 1)) :
    u 0 + S / c = ∑' j : ℕ, u j :=
  (hasSum_shift_one hc (hhas.congr_fun fun j ↦ (hterm j).symm)).tsum_eq.symm

private lemma tsum_poch_two_sub_div_two_sq {a : ℝ} (ha0 : 0 < a) (ha2 : a < 2) (ha1 : a ≠ 1) :
    ∑' k : ℕ, poch a k * poch (2 - a) k / (poch 2 k) ^ 2 =
      (1 - 1 / (Real.Gamma a * Real.Gamma (2 - a))) / (a - 1) ^ 2 := by
  have ha1' : a - 1 ≠ 0 := sub_ne_zero.mpr ha1
  have hs := summable_poch_two_div_two (a := a - 1) (b := 1 - a) (c := 1) (d := 1)
    (fun _ ↦ by positivity) (fun _ ↦ by positivity) (by ring_nf; norm_num)
  have hg := tsum_poch_two_div_one_eq_Gamma (a := a - 1) (b := 1 - a) (c := 1)
    (fun _ ↦ by positivity) (by ring_nf; norm_num)
  rw [show (1 : ℝ) - (a - 1) - (1 - a) = 1 by ring, show (1 : ℝ) - (a - 1) = 2 - a by ring,
    show (1 : ℝ) - (1 - a) = a by ring, Real.Gamma_one] at hg
  have hshift : ∀ k : ℕ,
      poch (a - 1) (k + 1) * poch (1 - a) (k + 1) / (poch 1 (k + 1) * poch 1 (k + 1)) =
        -(a - 1) ^ 2 * (poch a k * poch (2 - a) k / (poch 2 k) ^ 2) := fun k ↦ by
    have hpa := poch_succ_left (a - 1) k
    have hpb := poch_succ_left (1 - a) k
    have hp1 := poch_succ_left 1 k
    rw [sub_add_cancel] at hpa
    rw [show (1 : ℝ) - a + 1 = 2 - a by ring] at hpb
    rw [show (1 : ℝ) + 1 = 2 by norm_num] at hp1
    rw [hpa, hpb, hp1]
    have hp2 : poch 2 k ≠ 0 := (poch_pos (by norm_num) k).ne'
    field_simp [hp2]; ring
  have hts : (∑' m : ℕ, poch (a - 1) m * poch (1 - a) m / (poch 1 m * poch 1 m)) =
      1 - (a - 1) ^ 2 * ∑' k : ℕ, poch a k * poch (2 - a) k / (poch 2 k) ^ 2 := by
    rw [hs.tsum_eq_zero_add]
    simp only [poch_zero, mul_one, div_one]
    simp_rw [hshift]; rw [tsum_mul_left]; ring
  have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha0).ne'
  have hG2a : Real.Gamma (2 - a) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [hts] at hg
  have hg' : 1 - (a - 1) ^ 2 * ∑' k : ℕ, poch a k * poch (2 - a) k / (poch 2 k) ^ 2 =
      1 / (Real.Gamma a * Real.Gamma (2 - a)) := by rw [hg]; field_simp [hGa, hG2a]
  rw [eq_div_iff (pow_ne_zero 2 ha1')]; linarith

private lemma tsum_poch_one_sub_div_two_sq {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∑' k : ℕ, poch a k * poch (1 - a) k / (poch 2 k) ^ 2 =
      (1 / (Real.Gamma (2 - a) * Real.Gamma (1 + a)) - 1) / (a * (1 - a)) := by
  let u : ℕ → ℝ := fun k ↦ poch a k * poch (1 - a) k / (poch 1 k) ^ 2
  have hu0 : u 0 = 1 := by simp [u]
  have hu_lim : Tendsto u atTop (𝓝 0) :=
    (tendsto_poch_two_div_two_zero_of_lt (a := a) (b := 1 - a) (c := 1) (d := 1)
      (fun _ ↦ by positivity) (fun _ ↦ by positivity) (by norm_num)).congr fun k ↦ by
      dsimp [u]; ring
  have htel : ∀ k : ℕ,
      u k - u (k + 1) =
        poch a k * poch (1 - a) k / (poch 2 k * poch 1 k) -
          a * (1 - a) * (poch a k * poch (1 - a) k / (poch 2 k) ^ 2) := fun k ↦ by
    dsimp [u]
    have hp1 : poch 1 k ≠ 0 := (poch_pos zero_lt_one k).ne'
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [poch_succ a k, poch_succ (1 - a) k, poch_succ 1 k, poch_two_eq_factorial,
      poch_one_eq_factorial, Nat.factorial_succ, Nat.cast_mul]
    rw [poch_one_eq_factorial] at hp1
    push_cast; field_simp [hp1, hk1]; ring
  have hs1 := summable_poch_two_div_two (a := a) (b := 1 - a) (c := 2) (d := 1)
    (fun _ ↦ by positivity) (fun _ ↦ by positivity) (by norm_num)
  have hs2 := summable_poch_two_div_two (a := a) (b := 1 - a) (c := 2) (d := 2)
    (fun _ ↦ by positivity) (fun _ ↦ by positivity) (by norm_num)
  have hlim1 : Tendsto (fun N : ℕ ↦ u 0 - u N) atTop (𝓝 1) := by
    simpa [hu0] using (tendsto_const_nhds (x := (1 : ℝ))).sub hu_lim
  have hlim2 : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (u k - u (k + 1))) atTop
      (𝓝 ((∑' k : ℕ, poch a k * poch (1 - a) k / (poch 2 k * poch 1 k)) -
        a * (1 - a) * ∑' k : ℕ, poch a k * poch (1 - a) k / (poch 2 k) ^ 2)) := by
    have hs2' : Summable (fun k : ℕ ↦ poch a k * poch (1 - a) k / (poch 2 k) ^ 2) :=
      hs2.congr fun k ↦ by ring
    refine (hs1.hasSum.tendsto_sum_nat.sub
      (hs2'.hasSum.tendsto_sum_nat.const_mul (a * (1 - a)))).congr fun N ↦ ?_
    simp_rw [htel, Finset.sum_sub_distrib, Finset.mul_sum]
  have heq : (∑' k : ℕ, poch a k * poch (1 - a) k / (poch 2 k * poch 1 k)) -
      a * (1 - a) * ∑' k : ℕ, poch a k * poch (1 - a) k / (poch 2 k) ^ 2 = 1 :=
    tendsto_nhds_unique hlim2 (hlim1.congr fun N ↦ (Finset.sum_range_sub' u N).symm)
  have hg := tsum_poch_two_div_one_eq_Gamma (a := a) (b := 1 - a) (c := 2)
    (fun _ ↦ by positivity) (by norm_num)
  rw [show (2 : ℝ) - a - (1 - a) = 1 by ring, show (2 : ℝ) - (1 - a) = 1 + a by ring,
    Real.Gamma_two, Real.Gamma_one, one_mul] at hg
  rw [hg] at heq
  rw [eq_div_iff (mul_ne_zero ha0.ne' (by linarith))]; linarith

private lemma tsum_poch_sq_div_one_add_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∑' k : ℕ, poch a k * poch a k / (poch 1 k * poch (a + 1) k) =
      a * Real.Gamma a * Real.Gamma (1 - a) := by
  have hg := tsum_poch_two_div_one_eq_Gamma (a := a) (b := a) (c := a + 1)
    (fun _ ↦ by positivity) (by linarith)
  rw [show (a + 1) - a - a = 1 - a by ring, show (a + 1) - a = 1 by ring, Real.Gamma_one,
    Real.Gamma_add_one ha0.ne'] at hg
  rw [tsum_congr (fun k ↦ by ring : ∀ k : ℕ,
      poch a k * poch a k / (poch 1 k * poch (a + 1) k) =
        poch a k * poch a k / (poch (a + 1) k * poch 1 k)), hg]; ring

end Helpers

/-! ### Section 4.1: Acceleration for `(a)_k (b)_k / (n)_k^2` -/

section FamilyOne

/-- Zeilberger rational certificate `R(n, k)` for `F(n, k) = (a)_k (b)_k / (n)_k^2`. -/
def zeilbergerCertSq (a b n : ℝ) (k : ℕ) : ℝ :=
  -n ^ 2 * (-2 * n * (a + b - (k : ℝ) + 1) + a * b - a * (k : ℝ) + a - b * (k : ℝ) + b + 3 * n ^ 2)

/-- Unfolding lemma for `zeilbergerCertSq`. -/
theorem zeilbergerCertSq_def (a b n : ℝ) (k : ℕ) :
    zeilbergerCertSq a b n k =
      -n ^ 2 *
        (-2 * n * (a + b - (k : ℝ) + 1) + a * b - a * (k : ℝ) + a - b * (k : ℝ) + b + 3 * n ^ 2) :=
  by rw [zeilbergerCertSq]

/-- Zeilberger difference identity for `F(n, k) = (a)_k (b)_k / (n)_k^2` with companion
`G(n, k) = zeilbergerCertSq a b n k * F(n, k)`. -/
theorem zeilberger_diff_poch_two_div_sq {a b n : ℝ} (hn : ∀ k : ℕ, n + (k : ℝ) ≠ 0) (k : ℕ) :
    -(a - n) ^ 2 * (b - n) ^ 2 * (poch a k * poch b k / (poch (n + 1) k) ^ 2) +
        n ^ 2 * (-1 - a - b + 2 * n) * (-a - b + 2 * n) *
          (poch a k * poch b k / (poch n k) ^ 2) =
      zeilbergerCertSq a b n (k + 1) * (poch a (k + 1) * poch b (k + 1) / (poch n (k + 1)) ^ 2) -
        zeilbergerCertSq a b n k * (poch a k * poch b k / (poch n k) ^ 2) := by
  have hn0 : n ≠ 0 := by simpa using hn 0
  have hnk : n + (k : ℝ) ≠ 0 := hn k
  have hpn : poch n k ≠ 0 := poch_ne_zero fun i _ ↦ hn i
  rw [poch_shift_one_eq hn0 k, poch_succ a k, poch_succ b k, poch_succ n k]
  simp only [zeilbergerCertSq_def, Nat.cast_add, Nat.cast_one]
  field_simp [hn0, hnk, hpn]; ring

/-- Additive recurrence term `g_1(n)` for the `(a)_k (b)_k / (n)_k^2` family. -/
def accelSqStep1 (a b n : ℝ) : ℝ :=
  (a + b + a * b - 2 * (1 + a + b) * n + 3 * n ^ 2) / ((a + b - 2 * n) * (1 + a + b - 2 * n))

/-- Unfolding lemma for `accelSqStep1`. -/
theorem accelSqStep1_def (a b n : ℝ) :
    accelSqStep1 a b n =
      (a + b + a * b - 2 * (1 + a + b) * n + 3 * n ^ 2) /
        ((a + b - 2 * n) * (1 + a + b - 2 * n)) := by rw [accelSqStep1]

/-- Multiplicative recurrence factor `g_2(n)` for the `(a)_k (b)_k / (n)_k^2` family. -/
def accelSqStep2 (a b n : ℝ) : ℝ :=
  ((a - n) ^ 2 * (b - n) ^ 2) / ((a + b - 2 * n) * (1 + a + b - 2 * n) * n ^ 2)

/-- Unfolding lemma for `accelSqStep2`. -/
theorem accelSqStep2_def (a b n : ℝ) :
    accelSqStep2 a b n =
      ((a - n) ^ 2 * (b - n) ^ 2) / ((a + b - 2 * n) * (1 + a + b - 2 * n) * n ^ 2) := by
  rw [accelSqStep2]

/-- Two-term hypergeometric recursion for `f(n) = ∑' k, (a)_k (b)_k / (n)_k^2` whenever
`n + k ≠ 0` (`∀ k`) and `1 < 2 n - a - b`. -/
theorem tsum_poch_two_div_sq_rec {a b n : ℝ}
    (hn : ∀ k : ℕ, n + (k : ℝ) ≠ 0) (h : 1 < 2 * n - a - b) :
    ∑' k : ℕ, poch a k * poch b k / (poch n k) ^ 2 =
      accelSqStep1 a b n +
        accelSqStep2 a b n * ∑' k : ℕ, poch a k * poch b k / (poch (n + 1) k) ^ 2 := by
  have hn0 : n ≠ 0 := by simpa using hn 0
  have hn1 : ∀ k : ℕ, (n + 1) + (k : ℝ) ≠ 0 := fun k ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℝ)] using hn (k + 1)
  have hcurr : Summable (fun k : ℕ ↦ poch a k * poch b k / (poch n k) ^ 2) :=
    (summable_poch_two_div_two (a := a) (b := b) hn hn (by linarith)).congr fun k ↦ by ring
  have hnext : Summable (fun k : ℕ ↦ poch a k * poch b k / (poch (n + 1) k) ^ 2) :=
    (summable_poch_two_div_two (a := a) (b := b) hn1 hn1 (by linarith)).congr fun k ↦ by ring
  have hG : Tendsto (fun k : ℕ ↦ zeilbergerCertSq a b n k *
      (poch a k * poch b k / (poch n k) ^ 2)) atTop (𝓝 0) := by
    obtain ⟨M, hM⟩ := isLinearBounded_affine
      (-n ^ 2 * (-2 * n * (a + b + 1) + a * b + a + b + 3 * n ^ 2)) (-n ^ 2 * (2 * n - a - b))
    have hq : ∃ M : ℝ, ∀ᶠ k in atTop, |zeilbergerCertSq a b n k| ≤ M * ((k : ℝ) + 1) := by
      refine ⟨M, ?_⟩
      filter_upwards [hM] with k hk
      convert hk using 2; simp only [zeilbergerCertSq_def]; ring
    exact (tendsto_poly_mul_poch_two_div_two_zero (a := a) (b := b) hn hn (by linarith) hq).congr
      fun k ↦ by ring
  have hd1 : a + b - 2 * n ≠ 0 := by linarith
  have hd2 : 1 + a + b - 2 * n ≠ 0 := by linarith
  have hp2 : n ^ 2 * (-1 - a - b + 2 * n) * (-a - b + 2 * n) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hn0) (by linarith)) (by linarith)
  have hrec := tsum_zeilberger_recurrence hcurr hnext hG hp2 (zeilberger_diff_poch_two_div_sq hn)
  rw [hrec]
  simp only [accelSqStep1_def, accelSqStep2_def, zeilbergerCertSq_def, poch_zero, Nat.cast_zero]
  field_simp [hn0, hd1, hd2]; ring

private lemma tendsto_accelSqStep1 (a b n : ℝ) :
    Tendsto (fun j : ℕ ↦ accelSqStep1 a b (n + j)) atTop (𝓝 (3 / 4)) := by
  refine (tendsto_rat_quad (a2 := 3) (a1 := 6 * n - 2 * (1 + a + b))
    (a0 := a + b + a * b - 2 * (1 + a + b) * n + 3 * n ^ 2)
    (b2 := 4) (b1 := 8 * n - 4 * (a + b) - 2)
    (b0 := (a + b - 2 * n) * (1 + a + b - 2 * n)) (by norm_num)).congr fun j ↦ ?_
  simp only [accelSqStep1_def]; congr 1 <;> ring

private lemma tendsto_accelSqStep2 (a b n : ℝ) :
    Tendsto (fun j : ℕ ↦ accelSqStep2 a b (n + j)) atTop (𝓝 (1 / 4)) := by
  have h1 : Tendsto (fun j : ℕ ↦ (a - (n + (j : ℝ))) ^ 2 / (n + (j : ℝ)) ^ 2) atTop (𝓝 1) := by
    have hq := tendsto_rat_quad (a2 := 1) (a1 := 2 * n - 2 * a) (a0 := (a - n) ^ 2)
      (b2 := 1) (b1 := 2 * n) (b0 := n ^ 2) one_ne_zero
    rw [div_one] at hq; refine hq.congr fun j ↦ ?_; ring_nf
  have h2 : Tendsto (fun j : ℕ ↦
      (b - (n + (j : ℝ))) ^ 2 /
        ((a + b - 2 * (n + (j : ℝ))) * (1 + a + b - 2 * (n + (j : ℝ))))) atTop (𝓝 (1 / 4)) := by
    refine (tendsto_rat_quad (a2 := 1) (a1 := 2 * n - 2 * b) (a0 := (b - n) ^ 2)
      (b2 := 4) (b1 := 8 * n - 4 * (a + b) - 2)
      (b0 := (a + b - 2 * n) * (1 + a + b - 2 * n)) (by norm_num)).congr fun j ↦ ?_
    ring_nf
  have hmul := h1.mul h2
  rw [one_mul] at hmul
  refine hmul.congr fun j ↦ ?_; simp only [accelSqStep2_def]; rw [div_mul_div_comm]; ring

/-- Unconditional `HasSum` acceleration at convergence rate `1/4` for
`∑' k, (a)_k (b)_k / (n)_k^2` whenever `n + k ≠ 0` (`∀ k`) and `1 < 2 n - a - b`. -/
theorem hasSum_poch_two_div_sq_accel {a b n : ℝ}
    (hn : ∀ k : ℕ, n + (k : ℝ) ≠ 0) (h : 1 < 2 * n - a - b) :
    HasSum (fun j : ℕ ↦ (1 / 4 : ℝ) ^ j *
        pochRatio [n - a, n - a, n - b, n - b]
          [n - (a + b) / 2, n - (a + b + 1) / 2, n, n] j *
        accelSqStep1 a b (n + j))
      (∑' k : ℕ, poch a k * poch b k / (poch n k) ^ 2) := by
  let f : ℕ → ℝ := fun j ↦ ∑' k : ℕ, poch a k * poch b k / (poch (n + j) k) ^ 2
  let g1 : ℕ → ℝ := fun j ↦ accelSqStep1 a b (n + j)
  let g2 : ℕ → ℝ := fun j ↦ accelSqStep2 a b (n + j)
  have hrec : ∀ j : ℕ, f j = g1 j + g2 j * f (j + 1) := by
    intro j
    have hnj : ∀ k : ℕ, (n + j) + (k : ℝ) ≠ 0 := fun k ↦ by
      simpa [add_assoc, Nat.cast_add] using hn (j + k)
    have h1 := tsum_poch_two_div_sq_rec (a := a) (b := b) hnj
      (by linarith [Nat.cast_nonneg (α := ℝ) j])
    simpa only [f, g1, g2, Nat.cast_succ, add_assoc] using h1
  have hf_bdd : ∃ M : ℝ, ∀ᶠ j in atTop, |f j| ≤ M := by
    obtain ⟨M, hM⟩ := exists_bound_tsum_poch_two_div_two a b
    obtain ⟨J, hJ⟩ := exists_nat_gt (max |a| |b| + 2 - n)
    refine ⟨M, ?_⟩
    filter_upwards [eventually_ge_atTop J] with j hj
    have hj' : max |a| |b| + 2 ≤ n + j := by linarith [show (J : ℝ) ≤ j from Nat.cast_le.mpr hj]
    have heq : f j = ∑' k : ℕ, poch a k * poch b k / (poch (n + j) k * poch (n + j) k) :=
      tsum_congr fun k ↦ by ring
    rw [heq]; exact hM (n + j) (n + j) hj' hj'
  have hprod : ∀ j : ℕ, ∏ i ∈ Finset.range j, g2 i =
      (1 / 4 : ℝ) ^ j *
        pochRatio [n - a, n - a, n - b, n - b]
          [n - (a + b) / 2, n - (a + b + 1) / 2, n, n] j := by
    intro j
    refine prod_range_eq_pow_mul_pochRatio (fun i ↦ ?_) j
    simp only [g2, accelSqStep2_def, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one]
    have hd1 : a + b - 2 * (n + (i : ℝ)) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    have hd2 : 1 + a + b - 2 * (n + (i : ℝ)) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    have hni : n + (i : ℝ) ≠ 0 := hn i
    have hl1 : n - (a + b) / 2 + (i : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    have hl2 : n - (a + b + 1) / 2 + (i : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    field_simp [hd1, hd2, hni, hl1, hl2]; ring
  have hhas := hasSum_twoTermRecurrence_of_tendsto_g2 hrec (tendsto_accelSqStep2 a b n)
    (by norm_num) hf_bdd (eventually_abs_le_of_tendsto (tendsto_accelSqStep1 a b n))
  have hf0 : f 0 = ∑' k : ℕ, poch a k * poch b k / (poch n k) ^ 2 := by simp [f]
  rw [hf0] at hhas; exact hhas.congr_fun fun j ↦ by rw [hprod j]

/-- Rate-`1/4` series acceleration for `∑' k, (a)_k (b)_k / (n)_k^2` whenever `n + k ≠ 0` (`∀ k`)
and `1 < 2 n - a - b`. -/
theorem tsum_poch_two_div_sq_accel {a b n : ℝ}
    (hn : ∀ k : ℕ, n + (k : ℝ) ≠ 0) (h : 1 < 2 * n - a - b) :
    ∑' k : ℕ, poch a k * poch b k / (poch n k) ^ 2 =
      ∑' j : ℕ, (1 / 4 : ℝ) ^ j *
        pochRatio [n - a, n - a, n - b, n - b]
          [n - (a + b) / 2, n - (a + b + 1) / 2, n, n] j *
        accelSqStep1 a b (n + j) :=
  (hasSum_poch_two_div_sq_accel hn h).tsum_eq.symm

/-- Example 4.2 (`\eqref{Ramanujan1}`): Ramanujan's rate-`1/4` series for `4 / π`, obtained by
specializing the `(a)_k (b)_k / (n)_k^2` acceleration at `(a, b, n) = (1/2, 1/2, 2)`. -/
theorem example_4_2_ramanujan :
    4 / Real.pi =
      ∑' j : ℕ, (1 / 4 : ℝ) ^ j * pochRatio [1 / 2, 1 / 2, 1 / 2] [1, 1, 1] j *
        (6 * (j : ℝ) + 1) := by
  have hhas_acc := hasSum_poch_two_div_sq_accel (a := 1 / 2) (b := 1 / 2) (n := 2)
    (fun _ ↦ by positivity) (by norm_num)
  have hseed : (∑' k : ℕ, poch (1 / 2) k * poch (1 / 2) k / (poch 2 k) ^ 2) =
      16 / Real.pi - 4 := by simpa only [sq] using tsum_poch_half_sq_div_two_sq
  let u : ℕ → ℝ := fun j ↦
    (1 / 4 : ℝ) ^ j * pochRatio [1 / 2, 1 / 2, 1 / 2] [1, 1, 1] j * (6 * (j : ℝ) + 1)
  have hterm : ∀ j : ℕ,
      (1 / 4 : ℝ) ^ j *
        pochRatio [(2 : ℝ) - 1 / 2, (2 : ℝ) - 1 / 2, (2 : ℝ) - 1 / 2, (2 : ℝ) - 1 / 2]
          [(2 : ℝ) - (1 / 2 + 1 / 2) / 2, (2 : ℝ) - (1 / 2 + 1 / 2 + 1) / 2, 2, 2] j *
        accelSqStep1 (1 / 2) (1 / 2) ((2 : ℝ) + j) = 4 * u (j + 1) := fun j ↦ by
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hg1 : accelSqStep1 (1 / 2) (1 / 2) ((2 : ℝ) + j) =
        (6 * (j : ℝ) + 7) / (8 * ((j : ℝ) + 1)) := by
      simp only [accelSqStep1_def]
      rw [div_eq_div_iff (mul_ne_zero (by linarith) (by linarith)) (by positivity)]; ring
    dsimp only [u]
    rw [show [(2 : ℝ) - 1 / 2, (2 : ℝ) - 1 / 2, (2 : ℝ) - 1 / 2, (2 : ℝ) - 1 / 2] =
        [3 / 2, 3 / 2, 3 / 2, 3 / 2] by norm_num,
      show [(2 : ℝ) - (1 / 2 + 1 / 2) / 2, (2 : ℝ) - (1 / 2 + 1 / 2 + 1) / 2, (2 : ℝ), 2] =
        [3 / 2, 1, 2, 2] by norm_num, hg1, pow_succ, pochRatio_succ]
    simp only [pochRatio_def, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, Nat.cast_add, Nat.cast_one]
    rw [poch_three_halves_eq_mul_half, poch_two_eq_mul_one]; field_simp; ring
  refine Eq.trans ?_
    (tsum_eq_of_accel_shift (by norm_num : (4 : ℝ) ≠ 0) (hseed ▸ hhas_acc) hterm)
  simp only [pow_zero, pochRatio_zero, Nat.cast_zero]; ring

/-- Example 4.3 (`\eqref{GuillerainChu}`): Guillera's rate-`1/4` series for `π^2 / 4`, obtained
by specializing the `(a)_k (b)_k / (n)_k^2` acceleration at `(a, b, n) = (1/2, 1/2, 3/2)`. -/
theorem example_4_3_guillera :
    Real.pi ^ 2 / 4 =
      ∑' j : ℕ, (1 / 4 : ℝ) ^ j * pochRatio [1, 1, 1] [3 / 2, 3 / 2, 3 / 2] j *
        (3 * (j : ℝ) + 2) := by
  have hacc := tsum_poch_two_div_sq_accel (a := 1 / 2) (b := 1 / 2) (n := 3 / 2)
    (fun _ ↦ by positivity) (by norm_num)
  have hseed : (∑' k : ℕ, poch (1 / 2) k * poch (1 / 2) k / (poch (3 / 2) k) ^ 2) =
      Real.pi ^ 2 / 8 := by simpa only [sq] using tsum_poch_half_sq_div_three_halves_sq
  rw [hseed] at hacc
  have hterm : ∀ j : ℕ,
      (1 / 4 : ℝ) ^ j *
        pochRatio [(3 / 2 : ℝ) - 1 / 2, (3 / 2 : ℝ) - 1 / 2, (3 / 2 : ℝ) - 1 / 2,
          (3 / 2 : ℝ) - 1 / 2]
          [(3 / 2 : ℝ) - (1 / 2 + 1 / 2) / 2, (3 / 2 : ℝ) - (1 / 2 + 1 / 2 + 1) / 2,
            3 / 2, 3 / 2] j *
        accelSqStep1 (1 / 2) (1 / 2) ((3 / 2 : ℝ) + j) =
      (1 / 2 : ℝ) *
        ((1 / 4 : ℝ) ^ j * pochRatio [1, 1, 1] [3 / 2, 3 / 2, 3 / 2] j * (3 * (j : ℝ) + 2)) :=
    fun j ↦ by
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have hg1 : accelSqStep1 (1 / 2) (1 / 2) ((3 / 2 : ℝ) + j) =
          (3 * (j : ℝ) + 2) / (2 * (2 * (j : ℝ) + 1)) := by
        simp only [accelSqStep1_def]
        rw [div_eq_div_iff (mul_ne_zero (by linarith) (by linarith)) (by positivity)]; ring
      rw [show [(3 / 2 : ℝ) - 1 / 2, (3 / 2 : ℝ) - 1 / 2, (3 / 2 : ℝ) - 1 / 2,
          (3 / 2 : ℝ) - 1 / 2] = [1, 1, 1, 1] by norm_num,
        show [(3 / 2 : ℝ) - (1 / 2 + 1 / 2) / 2, (3 / 2 : ℝ) - (1 / 2 + 1 / 2 + 1) / 2,
          (3 / 2 : ℝ), 3 / 2] = [1, 1 / 2, 3 / 2, 3 / 2] by norm_num, hg1]
      simp only [pochRatio_def, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [poch_three_halves_eq_mul_half]; field_simp
  simp_rw [hterm, tsum_mul_left] at hacc; linarith

/-- Example 4.4: rate-`1/4` series for `6 * catalanConst`, obtained by specializing the
`(a)_k (b)_k / (n)_k^2` acceleration at `(a, b, n) = (1/2, 1, 3/2)`. -/
theorem example_4_4_catalan :
    6 * catalanConst =
      ∑' j : ℕ, (1 / 4 : ℝ) ^ j * pochRatio [1, 1] [5 / 4, 7 / 4] j *
        ((6 * (j : ℝ) + 5) / (2 * (j : ℝ) + 1)) := by
  have hacc := tsum_poch_two_div_sq_accel (a := 1 / 2) (b := 1) (n := 3 / 2)
    (fun _ ↦ by positivity) (by norm_num)
  rw [tsum_poch_half_one_div_three_halves_sq] at hacc
  have hterm : ∀ j : ℕ,
      (1 / 4 : ℝ) ^ j *
        pochRatio [(3 / 2 : ℝ) - 1 / 2, (3 / 2 : ℝ) - 1 / 2, (3 / 2 : ℝ) - 1, (3 / 2 : ℝ) - 1]
          [(3 / 2 : ℝ) - (1 / 2 + 1) / 2, (3 / 2 : ℝ) - (1 / 2 + 1 + 1) / 2, 3 / 2, 3 / 2] j *
        accelSqStep1 (1 / 2) 1 ((3 / 2 : ℝ) + j) =
      (1 / 3 : ℝ) *
        ((1 / 4 : ℝ) ^ j * pochRatio [1, 1] [5 / 4, 7 / 4] j *
          ((6 * (j : ℝ) + 5) / (2 * (j : ℝ) + 1))) := fun j ↦ by
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hg1 : accelSqStep1 (1 / 2) 1 ((3 / 2 : ℝ) + j) =
        (2 * (j : ℝ) + 1) * (6 * (j : ℝ) + 5) / ((4 * (j : ℝ) + 1) * (4 * (j : ℝ) + 3)) := by
      simp only [accelSqStep1_def]
      rw [div_eq_div_iff (mul_ne_zero (by linarith) (by linarith)) (by positivity)]; ring
    have hp54 := poch_rat_shift (r := 5 / 4) (p := 1) (q := 4) (by norm_num)
      one_ne_zero (by norm_num) j
    have hp74 := poch_rat_shift (r := 7 / 4) (p := 3) (q := 4) (by norm_num)
      (by norm_num) (by norm_num) j
    rw [show [(3 / 2 : ℝ) - 1 / 2, (3 / 2 : ℝ) - 1 / 2, (3 / 2 : ℝ) - 1, (3 / 2 : ℝ) - 1] =
        [1, 1, 1 / 2, 1 / 2] by norm_num,
      show [(3 / 2 : ℝ) - (1 / 2 + 1) / 2, (3 / 2 : ℝ) - (1 / 2 + 1 + 1) / 2,
        (3 / 2 : ℝ), 3 / 2] = [3 / 4, 1 / 4, 3 / 2, 3 / 2] by norm_num, hg1]
    simp only [pochRatio_def, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have hp12 : poch (1 / 2) j ≠ 0 := (poch_pos (by norm_num) j).ne'
    rw [poch_three_halves_eq_mul_half, hp54, hp74]; field_simp [hp12]; ring
  simp_rw [hterm, tsum_mul_left] at hacc; linarith

/-- Example 4.5: rate-`1/4` series for `2 * √2 / π`, obtained by specializing the
`(a)_k (b)_k / (n)_k^2` acceleration at `(a, b, n) = (3/4, 5/4, 2)`. -/
theorem example_4_5 :
    2 * Real.sqrt 2 / Real.pi =
      ∑' j : ℕ, (1 / 4 : ℝ) ^ j * pochRatio [-1 / 4, -1 / 4, 1 / 4, 1 / 4] [1 / 2, 1, 1, 1] j *
        (1 - 48 * (j : ℝ) ^ 2) := by
  have hseed : ∑' k : ℕ, poch (3 / 4) k * poch (5 / 4) k / (poch 2 k) ^ 2 =
      16 - 32 * Real.sqrt 2 / Real.pi := by
    have h := tsum_poch_two_sub_div_two_sq (a := 3 / 4) (by norm_num) (by norm_num) (by norm_num)
    rw [show (2 : ℝ) - 3 / 4 = 5 / 4 by norm_num] at h
    have hG54 : Real.Gamma (5 / 4) = (1 / 4 : ℝ) * Real.Gamma (1 / 4) := by
      rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    rw [h, hG54,
      show Real.Gamma (3 / 4) * ((1 / 4 : ℝ) * Real.Gamma (1 / 4)) =
        (1 / 4 : ℝ) * (Real.Gamma (1 / 4) * Real.Gamma (3 / 4)) by ring,
      Gamma_one_fourth_mul_Gamma_three_fourths]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hsq2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hpi, hsq2]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hhas_acc := hasSum_poch_two_div_sq_accel (a := 3 / 4) (b := 5 / 4) (n := 2)
    (fun _ ↦ by positivity) (by norm_num)
  let u : ℕ → ℝ := fun j ↦
    (1 / 4 : ℝ) ^ j * pochRatio [-1 / 4, -1 / 4, 1 / 4, 1 / 4] [1 / 2, 1, 1, 1] j *
      (1 - 48 * (j : ℝ) ^ 2)
  have hterm : ∀ j : ℕ,
      (1 / 4 : ℝ) ^ j *
        pochRatio [(2 : ℝ) - 3 / 4, (2 : ℝ) - 3 / 4, (2 : ℝ) - 5 / 4, (2 : ℝ) - 5 / 4]
          [(2 : ℝ) - (3 / 4 + 5 / 4) / 2, (2 : ℝ) - (3 / 4 + 5 / 4 + 1) / 2, 2, 2] j *
        accelSqStep1 (3 / 4) (5 / 4) ((2 : ℝ) + j) = (-16 : ℝ) * u (j + 1) := fun j ↦ by
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hg1 : accelSqStep1 (3 / 4) (5 / 4) ((2 : ℝ) + j) =
        (48 * (j : ℝ) ^ 2 + 96 * (j : ℝ) + 47) / (32 * ((j : ℝ) + 1) * (2 * (j : ℝ) + 1)) := by
      simp only [accelSqStep1_def]
      rw [div_eq_div_iff (mul_ne_zero (by linarith) (by linarith)) (by positivity)]; ring
    have hp54 := poch_rat_shift (r := 5 / 4) (p := 1) (q := 4) (by norm_num)
      one_ne_zero (by norm_num) j
    have hp34 := poch_rat_shift (r := 3 / 4) (p := -1) (q := 4) (by norm_num)
      (by norm_num) (by norm_num) j
    have h14j : 1 - 4 * (j : ℝ) ≠ 0 := fun h0 ↦ by
      have hnat : ((4 * j : ℕ) : ℝ) = ((1 : ℕ) : ℝ) := by push_cast; linarith
      exact absurd (Nat.cast_injective hnat) (by omega)
    dsimp only [u]
    rw [show [(2 : ℝ) - 3 / 4, (2 : ℝ) - 3 / 4, (2 : ℝ) - 5 / 4, (2 : ℝ) - 5 / 4] =
        [5 / 4, 5 / 4, 3 / 4, 3 / 4] by norm_num,
      show [(2 : ℝ) - (3 / 4 + 5 / 4) / 2, (2 : ℝ) - (3 / 4 + 5 / 4 + 1) / 2, (2 : ℝ), 2] =
        [1, 1 / 2, 2, 2] by norm_num, hg1, pow_succ, pochRatio_succ]
    simp only [pochRatio_def, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, Nat.cast_add, Nat.cast_one]
    rw [hp54, hp34, poch_two_eq_mul_one]; field_simp [h14j]; ring
  refine Eq.trans ?_
    (tsum_eq_of_accel_shift (by norm_num : (-16 : ℝ) ≠ 0) (hseed ▸ hhas_acc) hterm)
  simp only [pow_zero, pochRatio_zero, Nat.cast_zero]; ring

/-- Example 4.6: rate-`1/4` series for `3 * log 2`, obtained by specializing the
`(a)_k (b)_k / (n)_k^2` acceleration at `(a, b, n) = (3/2, 1, 2)`. -/
theorem example_4_6_log_two :
    3 * Real.log 2 =
      ∑' j : ℕ, (1 / 4 : ℝ) ^ j * pochRatio [1 / 2, 1 / 2] [5 / 4, 7 / 4] j *
        ((3 * (j : ℝ) + 2) / ((j : ℝ) + 1)) := by
  have hacc := tsum_poch_two_div_sq_accel (a := 3 / 2) (b := 1) (n := 2)
    (fun _ ↦ by positivity) (by norm_num)
  rw [tsum_poch_three_halves_one_div_two_sq] at hacc
  have hterm : ∀ j : ℕ,
      (1 / 4 : ℝ) ^ j *
        pochRatio [(2 : ℝ) - 3 / 2, (2 : ℝ) - 3 / 2, (2 : ℝ) - 1, (2 : ℝ) - 1]
          [(2 : ℝ) - (3 / 2 + 1) / 2, (2 : ℝ) - (3 / 2 + 1 + 1) / 2, 2, 2] j *
        accelSqStep1 (3 / 2) 1 ((2 : ℝ) + j) =
      (4 / 3 : ℝ) *
        ((1 / 4 : ℝ) ^ j * pochRatio [1 / 2, 1 / 2] [5 / 4, 7 / 4] j *
          ((3 * (j : ℝ) + 2) / ((j : ℝ) + 1))) := fun j ↦ by
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hg1 : accelSqStep1 (3 / 2) 1 ((2 : ℝ) + j) =
        4 * ((j : ℝ) + 1) * (3 * (j : ℝ) + 2) / ((4 * (j : ℝ) + 1) * (4 * (j : ℝ) + 3)) := by
      simp only [accelSqStep1_def]
      rw [div_eq_div_iff (mul_ne_zero (by linarith) (by linarith)) (by positivity)]; ring
    have hp54 := poch_rat_shift (r := 5 / 4) (p := 1) (q := 4) (by norm_num)
      one_ne_zero (by norm_num) j
    have hp74 := poch_rat_shift (r := 7 / 4) (p := 3) (q := 4) (by norm_num)
      (by norm_num) (by norm_num) j
    rw [show [(2 : ℝ) - 3 / 2, (2 : ℝ) - 3 / 2, (2 : ℝ) - 1, (2 : ℝ) - 1] =
        [1 / 2, 1 / 2, 1, 1] by norm_num,
      show [(2 : ℝ) - (3 / 2 + 1) / 2, (2 : ℝ) - (3 / 2 + 1 + 1) / 2, (2 : ℝ), 2] =
        [3 / 4, 1 / 4, 2, 2] by norm_num, hg1]
    simp only [pochRatio_def, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [poch_two_eq_mul_one, hp54, hp74]; field_simp [(poch_pos zero_lt_one j).ne']; ring
  simp_rw [hterm, tsum_mul_left] at hacc; linarith

/-- Example 4.7: rate-`1/4` series for `9 * √3 / (2 * π)`, obtained by specializing the
`(a)_k (b)_k / (n)_k^2` acceleration at `(a, b, n) = (1/3, 2/3, 2)`. -/
theorem example_4_7 :
    9 * Real.sqrt 3 / (2 * Real.pi) =
      ∑' j : ℕ, (1 / 4 : ℝ) ^ j * pochRatio [1 / 3, 1 / 3, 2 / 3, 2 / 3] [1, 1, 1, 3 / 2] j *
        (27 * (j : ℝ) ^ 2 + 18 * (j : ℝ) + 2) := by
  have hseed : ∑' k : ℕ, poch (1 / 3) k * poch (2 / 3) k / (poch 2 k) ^ 2 =
      81 * Real.sqrt 3 / (8 * Real.pi) - 9 / 2 := by
    have h := tsum_poch_one_sub_div_two_sq (a := 1 / 3) (by norm_num) (by norm_num)
    rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, show (2 : ℝ) - 1 / 3 = 5 / 3 by norm_num,
      show (1 : ℝ) + 1 / 3 = 4 / 3 by norm_num] at h
    have hG53 : Real.Gamma (5 / 3) = (2 / 3 : ℝ) * Real.Gamma (2 / 3) := by
      rw [show (5 / 3 : ℝ) = 2 / 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    have hG43 : Real.Gamma (4 / 3) = (1 / 3 : ℝ) * Real.Gamma (1 / 3) := by
      rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    rw [h, hG53, hG43,
      show (2 / 3 : ℝ) * Real.Gamma (2 / 3) * ((1 / 3 : ℝ) * Real.Gamma (1 / 3)) =
        (2 / 9 : ℝ) * (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) by ring,
      Gamma_one_third_mul_Gamma_two_thirds]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp [hpi]; ring
  have hhas_acc := hasSum_poch_two_div_sq_accel (a := 1 / 3) (b := 2 / 3) (n := 2)
    (fun _ ↦ by positivity) (by norm_num)
  let u : ℕ → ℝ := fun j ↦
    (1 / 4 : ℝ) ^ j * pochRatio [1 / 3, 1 / 3, 2 / 3, 2 / 3] [1, 1, 1, 3 / 2] j *
      (27 * (j : ℝ) ^ 2 + 18 * (j : ℝ) + 2)
  have hterm : ∀ j : ℕ,
      (1 / 4 : ℝ) ^ j *
        pochRatio [(2 : ℝ) - 1 / 3, (2 : ℝ) - 1 / 3, (2 : ℝ) - 2 / 3, (2 : ℝ) - 2 / 3]
          [(2 : ℝ) - (1 / 3 + 2 / 3) / 2, (2 : ℝ) - (1 / 3 + 2 / 3 + 1) / 2, 2, 2] j *
        accelSqStep1 (1 / 3) (2 / 3) ((2 : ℝ) + j) = (9 / 4 : ℝ) * u (j + 1) := fun j ↦ by
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hg1 : accelSqStep1 (1 / 3) (2 / 3) ((2 : ℝ) + j) =
        (27 * (j : ℝ) ^ 2 + 72 * (j : ℝ) + 47) / (18 * ((j : ℝ) + 1) * (2 * (j : ℝ) + 3)) := by
      simp only [accelSqStep1_def]
      rw [div_eq_div_iff (mul_ne_zero (by linarith) (by linarith)) (by positivity)]; ring
    have hp53 := poch_rat_shift (r := 5 / 3) (p := 2) (q := 3) (by norm_num)
      two_ne_zero (by norm_num) j
    have hp43 := poch_rat_shift (r := 4 / 3) (p := 1) (q := 3) (by norm_num)
      one_ne_zero (by norm_num) j
    dsimp only [u]
    rw [show [(2 : ℝ) - 1 / 3, (2 : ℝ) - 1 / 3, (2 : ℝ) - 2 / 3, (2 : ℝ) - 2 / 3] =
        [5 / 3, 5 / 3, 4 / 3, 4 / 3] by norm_num,
      show [(2 : ℝ) - (1 / 3 + 2 / 3) / 2, (2 : ℝ) - (1 / 3 + 2 / 3 + 1) / 2, (2 : ℝ), 2] =
        [3 / 2, 1, 2, 2] by norm_num, hg1, pow_succ, pochRatio_succ]
    simp only [pochRatio_def, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, Nat.cast_add, Nat.cast_one]
    rw [hp53, hp43, poch_two_eq_mul_one]; field_simp; ring
  refine Eq.trans ?_
    (tsum_eq_of_accel_shift (by norm_num : (9 / 4 : ℝ) ≠ 0) (hseed ▸ hhas_acc) hterm)
  simp only [pow_zero, pochRatio_zero, Nat.cast_zero]; ring

/-- Example 4.8: rate-`1/4` series for `√3 / 2`, obtained by specializing the
`(a)_k (b)_k / (n)_k^2` acceleration at `(a, b, n) = (1/3, 2/3, 3/2)`. -/
theorem example_4_8 :
    Real.sqrt 3 / 2 =
      ∑' j : ℕ, (1 / 4 : ℝ) ^ j *
        pochRatio [-1 / 6, -1 / 6, 1 / 6, 1 / 6] [1 / 2, 1 / 2, 1 / 2, 1] j *
        (1 + 36 * (j : ℝ) - 108 * (j : ℝ) ^ 2) := by
  have hhas_acc := hasSum_poch_two_div_sq_accel (a := 1 / 3) (b := 2 / 3) (n := 3 / 2)
    (fun _ ↦ by positivity) (by norm_num)
  let u : ℕ → ℝ := fun j ↦
    (1 / 4 : ℝ) ^ j * pochRatio [-1 / 6, -1 / 6, 1 / 6, 1 / 6] [1 / 2, 1 / 2, 1 / 2, 1] j *
      (1 + 36 * (j : ℝ) - 108 * (j : ℝ) ^ 2)
  have hterm : ∀ j : ℕ,
      (1 / 4 : ℝ) ^ j *
        pochRatio [(3 / 2 : ℝ) - 1 / 3, (3 / 2 : ℝ) - 1 / 3, (3 / 2 : ℝ) - 2 / 3,
          (3 / 2 : ℝ) - 2 / 3]
          [(3 / 2 : ℝ) - (1 / 3 + 2 / 3) / 2, (3 / 2 : ℝ) - (1 / 3 + 2 / 3 + 1) / 2,
            3 / 2, 3 / 2] j *
        accelSqStep1 (1 / 3) (2 / 3) ((3 / 2 : ℝ) + j) = (-9 : ℝ) * u (j + 1) := fun j ↦ by
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hg1 : accelSqStep1 (1 / 3) (2 / 3) ((3 / 2 : ℝ) + j) =
        (108 * (j : ℝ) ^ 2 + 180 * (j : ℝ) + 71) / (72 * ((j : ℝ) + 1) * (2 * (j : ℝ) + 1)) := by
      simp only [accelSqStep1_def]
      rw [div_eq_div_iff (mul_ne_zero (by linarith) (by linarith)) (by positivity)]; ring
    have hp76 := poch_rat_shift (r := 7 / 6) (p := 1) (q := 6) (by norm_num)
      one_ne_zero (by norm_num) j
    have hp56 := poch_rat_shift (r := 5 / 6) (p := -1) (q := 6) (by norm_num)
      (by norm_num) (by norm_num) j
    have h16j : 1 - 6 * (j : ℝ) ≠ 0 := fun h0 ↦ by
      have hnat : ((6 * j : ℕ) : ℝ) = ((1 : ℕ) : ℝ) := by push_cast; linarith
      exact absurd (Nat.cast_injective hnat) (by omega)
    dsimp only [u]
    rw [show [(3 / 2 : ℝ) - 1 / 3, (3 / 2 : ℝ) - 1 / 3, (3 / 2 : ℝ) - 2 / 3,
        (3 / 2 : ℝ) - 2 / 3] = [7 / 6, 7 / 6, 5 / 6, 5 / 6] by norm_num,
      show [(3 / 2 : ℝ) - (1 / 3 + 2 / 3) / 2, (3 / 2 : ℝ) - (1 / 3 + 2 / 3 + 1) / 2,
        (3 / 2 : ℝ), 3 / 2] = [1, 1 / 2, 3 / 2, 3 / 2] by norm_num, hg1, pow_succ, pochRatio_succ]
    simp only [pochRatio_def, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, Nat.cast_add, Nat.cast_one]
    rw [hp76, hp56, poch_three_halves_eq_mul_half]; field_simp [h16j]; ring
  refine Eq.trans ?_ (tsum_eq_of_accel_shift (by norm_num : (-9 : ℝ) ≠ 0)
    (tsum_poch_third_two_thirds_div_three_halves_sq ▸ hhas_acc) hterm)
  simp only [pow_zero, pochRatio_zero, Nat.cast_zero]; ring

/-- Example 4.9: rate-`1/4` series for `18 / π`, obtained by specializing the
`(a)_k (b)_k / (n)_k^2` acceleration at `(a, b, n) = (1/6, 5/6, 2)`. -/
theorem example_4_9 :
    18 / Real.pi =
      ∑' j : ℕ, (1 / 4 : ℝ) ^ j * pochRatio [1 / 6, 1 / 6, 5 / 6, 5 / 6] [1, 1, 1, 3 / 2] j *
        (108 * (j : ℝ) ^ 2 + 72 * (j : ℝ) + 5) := by
  have hseed : ∑' k : ℕ, poch (1 / 6) k * poch (5 / 6) k / (poch 2 k) ^ 2 =
      648 / (25 * Real.pi) - 36 / 5 := by
    have h := tsum_poch_one_sub_div_two_sq (a := 1 / 6) (by norm_num) (by norm_num)
    rw [show (1 : ℝ) - 1 / 6 = 5 / 6 by norm_num, show (2 : ℝ) - 1 / 6 = 11 / 6 by norm_num,
      show (1 : ℝ) + 1 / 6 = 7 / 6 by norm_num] at h
    have hG116 : Real.Gamma (11 / 6) = (5 / 6 : ℝ) * Real.Gamma (5 / 6) := by
      rw [show (11 / 6 : ℝ) = 5 / 6 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    have hG76 : Real.Gamma (7 / 6) = (1 / 6 : ℝ) * Real.Gamma (1 / 6) := by
      rw [show (7 / 6 : ℝ) = 1 / 6 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    rw [h, hG116, hG76,
      show (5 / 6 : ℝ) * Real.Gamma (5 / 6) * ((1 / 6 : ℝ) * Real.Gamma (1 / 6)) =
        (5 / 36 : ℝ) * (Real.Gamma (1 / 6) * Real.Gamma (5 / 6)) by ring,
      Gamma_one_sixth_mul_Gamma_five_sixths]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp [hpi]; ring
  have hhas_acc := hasSum_poch_two_div_sq_accel (a := 1 / 6) (b := 5 / 6) (n := 2)
    (fun _ ↦ by positivity) (by norm_num)
  let u : ℕ → ℝ := fun j ↦
    (1 / 4 : ℝ) ^ j * pochRatio [1 / 6, 1 / 6, 5 / 6, 5 / 6] [1, 1, 1, 3 / 2] j *
      (108 * (j : ℝ) ^ 2 + 72 * (j : ℝ) + 5)
  have hterm : ∀ j : ℕ,
      (1 / 4 : ℝ) ^ j *
        pochRatio [(2 : ℝ) - 1 / 6, (2 : ℝ) - 1 / 6, (2 : ℝ) - 5 / 6, (2 : ℝ) - 5 / 6]
          [(2 : ℝ) - (1 / 6 + 5 / 6) / 2, (2 : ℝ) - (1 / 6 + 5 / 6 + 1) / 2, 2, 2] j *
        accelSqStep1 (1 / 6) (5 / 6) ((2 : ℝ) + j) = (36 / 25 : ℝ) * u (j + 1) := fun j ↦ by
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hg1 : accelSqStep1 (1 / 6) (5 / 6) ((2 : ℝ) + j) =
        (108 * (j : ℝ) ^ 2 + 288 * (j : ℝ) + 185) / (72 * ((j : ℝ) + 1) * (2 * (j : ℝ) + 3)) := by
      simp only [accelSqStep1_def]
      rw [div_eq_div_iff (mul_ne_zero (by linarith) (by linarith)) (by positivity)]; ring
    have hp116 := poch_rat_shift (r := 11 / 6) (p := 5) (q := 6) (by norm_num)
      (by norm_num) (by norm_num) j
    have hp76 := poch_rat_shift (r := 7 / 6) (p := 1) (q := 6) (by norm_num)
      one_ne_zero (by norm_num) j
    dsimp only [u]
    rw [show [(2 : ℝ) - 1 / 6, (2 : ℝ) - 1 / 6, (2 : ℝ) - 5 / 6, (2 : ℝ) - 5 / 6] =
        [11 / 6, 11 / 6, 7 / 6, 7 / 6] by norm_num,
      show [(2 : ℝ) - (1 / 6 + 5 / 6) / 2, (2 : ℝ) - (1 / 6 + 5 / 6 + 1) / 2, (2 : ℝ), 2] =
        [3 / 2, 1, 2, 2] by norm_num, hg1, pow_succ, pochRatio_succ]
    simp only [pochRatio_def, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, Nat.cast_add, Nat.cast_one]
    rw [hp116, hp76, poch_two_eq_mul_one]; field_simp; ring
  refine Eq.trans ?_
    (tsum_eq_of_accel_shift (by norm_num : (36 / 25 : ℝ) ≠ 0) (hseed ▸ hhas_acc) hterm)
  simp only [pow_zero, pochRatio_zero, Nat.cast_zero]; ring

/-- Example 4.10: rate-`1/4` series for `√2 / 2`, obtained by specializing the
`(a)_k (b)_k / (n)_k^2` acceleration at `(a, b, n) = (1/4, 3/4, 3/2)`. -/
theorem example_4_10 :
    Real.sqrt 2 / 2 =
      ∑' j : ℕ, (1 / 4 : ℝ) ^ j *
        pochRatio [-1 / 4, -1 / 4, 1 / 4, 1 / 4] [1 / 2, 1 / 2, 1 / 2, 1] j *
        (1 + 16 * (j : ℝ) - 48 * (j : ℝ) ^ 2) := by
  have hhas_acc := hasSum_poch_two_div_sq_accel (a := 1 / 4) (b := 3 / 4) (n := 3 / 2)
    (fun _ ↦ by positivity) (by norm_num)
  let u : ℕ → ℝ := fun j ↦
    (1 / 4 : ℝ) ^ j * pochRatio [-1 / 4, -1 / 4, 1 / 4, 1 / 4] [1 / 2, 1 / 2, 1 / 2, 1] j *
      (1 + 16 * (j : ℝ) - 48 * (j : ℝ) ^ 2)
  have hterm : ∀ j : ℕ,
      (1 / 4 : ℝ) ^ j *
        pochRatio [(3 / 2 : ℝ) - 1 / 4, (3 / 2 : ℝ) - 1 / 4, (3 / 2 : ℝ) - 3 / 4,
          (3 / 2 : ℝ) - 3 / 4]
          [(3 / 2 : ℝ) - (1 / 4 + 3 / 4) / 2, (3 / 2 : ℝ) - (1 / 4 + 3 / 4 + 1) / 2,
            3 / 2, 3 / 2] j *
        accelSqStep1 (1 / 4) (3 / 4) ((3 / 2 : ℝ) + j) = (-4 : ℝ) * u (j + 1) := fun j ↦ by
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hg1 : accelSqStep1 (1 / 4) (3 / 4) ((3 / 2 : ℝ) + j) =
        (48 * (j : ℝ) ^ 2 + 80 * (j : ℝ) + 31) / (32 * ((j : ℝ) + 1) * (2 * (j : ℝ) + 1)) := by
      simp only [accelSqStep1_def]
      rw [div_eq_div_iff (mul_ne_zero (by linarith) (by linarith)) (by positivity)]; ring
    have hp54 := poch_rat_shift (r := 5 / 4) (p := 1) (q := 4) (by norm_num)
      one_ne_zero (by norm_num) j
    have hp34 := poch_rat_shift (r := 3 / 4) (p := -1) (q := 4) (by norm_num)
      (by norm_num) (by norm_num) j
    have h14j : 1 - 4 * (j : ℝ) ≠ 0 := fun h0 ↦ by
      have hnat : ((4 * j : ℕ) : ℝ) = ((1 : ℕ) : ℝ) := by push_cast; linarith
      exact absurd (Nat.cast_injective hnat) (by omega)
    dsimp only [u]
    rw [show [(3 / 2 : ℝ) - 1 / 4, (3 / 2 : ℝ) - 1 / 4, (3 / 2 : ℝ) - 3 / 4,
        (3 / 2 : ℝ) - 3 / 4] = [5 / 4, 5 / 4, 3 / 4, 3 / 4] by norm_num,
      show [(3 / 2 : ℝ) - (1 / 4 + 3 / 4) / 2, (3 / 2 : ℝ) - (1 / 4 + 3 / 4 + 1) / 2,
        (3 / 2 : ℝ), 3 / 2] = [1, 1 / 2, 3 / 2, 3 / 2] by norm_num, hg1, pow_succ, pochRatio_succ]
    simp only [pochRatio_def, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, Nat.cast_add, Nat.cast_one]
    rw [hp54, hp34, poch_three_halves_eq_mul_half]; field_simp [h14j]; ring
  refine Eq.trans ?_ (tsum_eq_of_accel_shift (by norm_num : (-4 : ℝ) ≠ 0)
    (tsum_poch_fourth_three_fourths_div_three_halves_sq ▸ hhas_acc) hterm)
  simp only [pow_zero, pochRatio_zero, Nat.cast_zero]; ring

end FamilyOne

/-! ### Section 4.1 variant: Acceleration for `(a)_k (b)_k / ((k + n) (n)_k^2)` -/

section FamilyOneShift

/-- Zeilberger rational certificate `R(n, k)` for `F(n, k) = (a)_k (b)_k / ((k + n) (n)_k^2)`. -/
def zeilbergerCertSqShift (a b n : ℝ) (k : ℕ) : ℝ :=
  n ^ 2 * ((a + b - 2 * n - 1) * (k : ℝ) + 2 * n * (a + b) - 3 * n ^ 2 - n - a * b)

/-- Unfolding lemma for `zeilbergerCertSqShift`. -/
theorem zeilbergerCertSqShift_def (a b n : ℝ) (k : ℕ) :
    zeilbergerCertSqShift a b n k =
      n ^ 2 * ((a + b - 2 * n - 1) * (k : ℝ) + 2 * n * (a + b) - 3 * n ^ 2 - n - a * b) := by
  rw [zeilbergerCertSqShift]

/-- Zeilberger difference identity for `F(n, k) = (a)_k (b)_k / ((k + n) (n)_k^2)` with companion
`G(n, k) = zeilbergerCertSqShift a b n k * F(n, k)`. -/
theorem zeilberger_diff_poch_two_div_sq_shift {a b n : ℝ}
    (hn : ∀ k : ℕ, n + (k : ℝ) ≠ 0) (k : ℕ) :
    -(a - n) * (a - n - 1) * (b - n) * (b - n - 1) *
        (poch a k * poch b k / (((k : ℝ) + (n + 1)) * (poch (n + 1) k) ^ 2)) +
      n ^ 2 * (a + b - 2 * n) * (a + b - 2 * n - 1) *
        (poch a k * poch b k / (((k : ℝ) + n) * (poch n k) ^ 2)) =
      zeilbergerCertSqShift a b n (k + 1) *
          (poch a (k + 1) * poch b (k + 1) / ((((k + 1 : ℕ) : ℝ) + n) * (poch n (k + 1)) ^ 2)) -
        zeilbergerCertSqShift a b n k *
          (poch a k * poch b k / (((k : ℝ) + n) * (poch n k) ^ 2)) := by
  have hn0 : n ≠ 0 := by simpa using hn 0
  have hnk : n + (k : ℝ) ≠ 0 := hn k
  have hnk1 : n + ((k + 1 : ℕ) : ℝ) ≠ 0 := hn (k + 1)
  have hpn : poch n k ≠ 0 := poch_ne_zero fun i _ ↦ hn i
  rw [poch_shift_one_eq hn0 k, poch_succ a k, poch_succ b k, poch_succ n k]
  simp only [zeilbergerCertSqShift_def, Nat.cast_add, Nat.cast_one]
  have hkn : (k : ℝ) + n ≠ 0 := fun h0 ↦ hnk (by linear_combination h0)
  have hkn1 : (k : ℝ) + (n + 1) ≠ 0 := fun h0 ↦ hnk1 (by push_cast; linear_combination h0)
  have hkn1' : (k : ℝ) + 1 + n ≠ 0 := fun h0 ↦ hnk1 (by push_cast; linear_combination h0)
  field_simp [hn0, hkn, hkn1, hkn1', hpn]; ring

/-- Additive recurrence term `g_1(n)` for the `(a)_k (b)_k / ((k + n) (n)_k^2)` family. -/
def accelSqShiftStep1 (a b n : ℝ) : ℝ :=
  (a * b + n + 3 * n ^ 2 - 2 * n * (a + b)) / (n * (a + b - 2 * n) * (a + b - 2 * n - 1))

/-- Unfolding lemma for `accelSqShiftStep1`. -/
theorem accelSqShiftStep1_def (a b n : ℝ) :
    accelSqShiftStep1 a b n =
      (a * b + n + 3 * n ^ 2 - 2 * n * (a + b)) /
        (n * (a + b - 2 * n) * (a + b - 2 * n - 1)) := by rw [accelSqShiftStep1]

/-- Multiplicative recurrence factor `g_2(n)` for the `(a)_k (b)_k / ((k + n) (n)_k^2)` family. -/
def accelSqShiftStep2 (a b n : ℝ) : ℝ :=
  ((a - n) * (a - n - 1) * (b - n) * (b - n - 1)) /
    (n ^ 2 * (a + b - 2 * n) * (a + b - 2 * n - 1))

/-- Unfolding lemma for `accelSqShiftStep2`. -/
theorem accelSqShiftStep2_def (a b n : ℝ) :
    accelSqShiftStep2 a b n =
      ((a - n) * (a - n - 1) * (b - n) * (b - n - 1)) /
        (n ^ 2 * (a + b - 2 * n) * (a + b - 2 * n - 1)) := by rw [accelSqShiftStep2]

/-- Two-term hypergeometric recursion for `∑' k, (a)_k (b)_k / ((k + n) (n)_k^2)` whenever
`n + k ≠ 0` (`∀ k`) and `0 < 2 n - a - b`. -/
theorem tsum_poch_two_div_sq_shift_rec {a b n : ℝ}
    (hn : ∀ k : ℕ, n + (k : ℝ) ≠ 0) (h : 0 < 2 * n - a - b) :
    ∑' k : ℕ, poch a k * poch b k / (((k : ℝ) + n) * (poch n k) ^ 2) =
      accelSqShiftStep1 a b n +
        accelSqShiftStep2 a b n *
          ∑' k : ℕ, poch a k * poch b k / (((k : ℝ) + (n + 1)) * (poch (n + 1) k) ^ 2) := by
  have hn0 : n ≠ 0 := by simpa using hn 0
  have hn1 : ∀ k : ℕ, (n + 1) + (k : ℝ) ≠ 0 := fun k ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℝ)] using hn (k + 1)
  have hcurr := summable_poch_two_div_two_shift_one (a := a) (b := b) hn h
  have hnext := summable_poch_two_div_two_shift_one (a := a) (b := b) hn1 (by linarith)
  have hG : Tendsto (fun k : ℕ ↦ zeilbergerCertSqShift a b n k *
      (poch a k * poch b k / (((k : ℝ) + n) * (poch n k) ^ 2))) atTop (𝓝 0) := by
    obtain ⟨M, hM⟩ := isLinearBounded_affine
      (n ^ 2 * (2 * n * (a + b) - 3 * n ^ 2 - n - a * b)) (n ^ 2 * (a + b - 2 * n - 1))
    refine tendsto_poly_mul_poch_two_div_two_shift_one_zero (a := a) (b := b) hn h
      ⟨M, by
        filter_upwards [hM] with k hk
        convert hk using 2; simp only [zeilbergerCertSqShift_def]; ring⟩
  have hd1 : a + b - 2 * n ≠ 0 := by linarith
  have hd2 : a + b - 2 * n - 1 ≠ 0 := by linarith
  have hp2 : n ^ 2 * (a + b - 2 * n) * (a + b - 2 * n - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hn0) hd1) hd2
  have hrec := tsum_zeilberger_recurrence hcurr hnext hG hp2
    (zeilberger_diff_poch_two_div_sq_shift hn)
  rw [hrec]
  simp only [accelSqShiftStep1_def, accelSqShiftStep2_def, zeilbergerCertSqShift_def, poch_zero,
    Nat.cast_zero]
  field_simp [hn0, hd1, hd2]; ring

private lemma tendsto_accelSqShiftStep1 (a b n : ℝ) :
    Tendsto (fun j : ℕ ↦ accelSqShiftStep1 a b (n + j)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun j : ℕ ↦ (1 : ℝ) / (n + (j : ℝ))) atTop (𝓝 0) :=
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_atTop_add_const_left atTop n tendsto_natCast_atTop_atTop)).congr fun j ↦ by simp
  have h2 : Tendsto (fun j : ℕ ↦
      (a * b + (n + (j : ℝ)) + 3 * (n + (j : ℝ)) ^ 2 - 2 * (n + (j : ℝ)) * (a + b)) /
        ((a + b - 2 * (n + (j : ℝ))) * (a + b - 2 * (n + (j : ℝ)) - 1))) atTop (𝓝 (3 / 4)) := by
    refine (tendsto_rat_quad (a2 := 3) (a1 := 6 * n + 1 - 2 * (a + b))
      (a0 := a * b + n + 3 * n ^ 2 - 2 * n * (a + b))
      (b2 := 4) (b1 := 8 * n - 4 * (a + b) + 2)
      (b0 := (a + b - 2 * n) * (a + b - 2 * n - 1)) (by norm_num)).congr fun j ↦ ?_
    ring_nf
  have hmul := h1.mul h2
  rw [zero_mul] at hmul
  refine hmul.congr fun j ↦ ?_; simp only [accelSqShiftStep1_def]; rw [div_mul_div_comm]; ring

private lemma tendsto_accelSqShiftStep2 (a b n : ℝ) :
    Tendsto (fun j : ℕ ↦ accelSqShiftStep2 a b (n + j)) atTop (𝓝 (1 / 4)) := by
  have h1 : Tendsto (fun j : ℕ ↦
      ((a - (n + (j : ℝ))) * (a - (n + (j : ℝ)) - 1)) / (n + (j : ℝ)) ^ 2) atTop (𝓝 1) := by
    have hq := tendsto_rat_quad (a2 := 1) (a1 := 2 * n + 1 - 2 * a) (a0 := (a - n) * (a - n - 1))
      (b2 := 1) (b1 := 2 * n) (b0 := n ^ 2) one_ne_zero
    rw [div_one] at hq; refine hq.congr fun j ↦ ?_; ring_nf
  have h2 : Tendsto (fun j : ℕ ↦
      ((b - (n + (j : ℝ))) * (b - (n + (j : ℝ)) - 1)) /
        ((a + b - 2 * (n + (j : ℝ))) * (a + b - 2 * (n + (j : ℝ)) - 1))) atTop (𝓝 (1 / 4)) := by
    refine (tendsto_rat_quad (a2 := 1) (a1 := 2 * n + 1 - 2 * b) (a0 := (b - n) * (b - n - 1))
      (b2 := 4) (b1 := 8 * n - 4 * (a + b) + 2)
      (b0 := (a + b - 2 * n) * (a + b - 2 * n - 1)) (by norm_num)).congr fun j ↦ ?_
    ring_nf
  have hmul := h1.mul h2
  rw [one_mul] at hmul
  refine hmul.congr fun j ↦ ?_; simp only [accelSqShiftStep2_def]; rw [div_mul_div_comm]; ring

/-- Rate-`1/4` series acceleration for `∑' k, (a)_k (b)_k / ((k + n) (n)_k^2)` whenever
`n + k ≠ 0` (`∀ k`) and `0 < 2 n - a - b`. -/
theorem tsum_poch_two_div_sq_shift_accel {a b n : ℝ}
    (hn : ∀ k : ℕ, n + (k : ℝ) ≠ 0) (h : 0 < 2 * n - a - b) :
    ∑' k : ℕ, poch a k * poch b k / (((k : ℝ) + n) * (poch n k) ^ 2) =
      ∑' j : ℕ, (1 / 4 : ℝ) ^ j *
        pochRatio [n - a, n + 1 - a, n - b, n + 1 - b]
          [n, n, n - (a + b) / 2, n - (a + b - 1) / 2] j *
        accelSqShiftStep1 a b (n + j) := by
  let f : ℕ → ℝ := fun j ↦
    ∑' k : ℕ, poch a k * poch b k / (((k : ℝ) + (n + j)) * (poch (n + j) k) ^ 2)
  let g1 : ℕ → ℝ := fun j ↦ accelSqShiftStep1 a b (n + j)
  let g2 : ℕ → ℝ := fun j ↦ accelSqShiftStep2 a b (n + j)
  have hrec : ∀ j : ℕ, f j = g1 j + g2 j * f (j + 1) := by
    intro j
    have hnj : ∀ k : ℕ, (n + j) + (k : ℝ) ≠ 0 := fun k ↦ by
      simpa [add_assoc, Nat.cast_add] using hn (j + k)
    have h1 := tsum_poch_two_div_sq_shift_rec (a := a) (b := b) hnj
      (by linarith [Nat.cast_nonneg (α := ℝ) j])
    simpa only [f, g1, g2, Nat.cast_succ, add_assoc] using h1
  have hf_bdd : ∃ M : ℝ, ∀ᶠ j in atTop, |f j| ≤ M := by
    obtain ⟨M, hM⟩ := exists_bound_tsum_poch_two_div_two_shift_one a b
    obtain ⟨J, hJ⟩ := exists_nat_gt (max |a| |b| + 2 - n)
    refine ⟨M, ?_⟩
    filter_upwards [eventually_ge_atTop J] with j hj
    exact hM (n + j) (by linarith [show (J : ℝ) ≤ j from Nat.cast_le.mpr hj])
  have hprod : ∀ j : ℕ, ∏ i ∈ Finset.range j, g2 i =
      (1 / 4 : ℝ) ^ j *
        pochRatio [n - a, n + 1 - a, n - b, n + 1 - b]
          [n, n, n - (a + b) / 2, n - (a + b - 1) / 2] j := by
    intro j
    refine prod_range_eq_pow_mul_pochRatio (fun i ↦ ?_) j
    simp only [g2, accelSqShiftStep2_def, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    have hd1 : a + b - 2 * (n + (i : ℝ)) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    have hd2 : a + b - 2 * (n + (i : ℝ)) - 1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    have hni : n + (i : ℝ) ≠ 0 := hn i
    have hl1 : n - (a + b) / 2 + (i : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    have hl2 : n - (a + b - 1) / 2 + (i : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    field_simp [hd1, hd2, hni, hl1, hl2]; ring
  have hts := tsum_twoTermRecurrence_of_tendsto_g2 hrec (tendsto_accelSqShiftStep2 a b n)
    (by norm_num) hf_bdd (eventually_abs_le_of_tendsto (tendsto_accelSqShiftStep1 a b n))
  have hf0 : f 0 = ∑' k : ℕ, poch a k * poch b k / (((k : ℝ) + n) * (poch n k) ^ 2) := by simp [f]
  rw [← hf0, ← hts]; exact tsum_congr fun j ↦ by rw [hprod j]

/-- **Example 4.11**: specializing the `(a)_k (b)_k / ((k + n) (n)_k^2)` acceleration at
`(a, b, n) = (-3/4, -1/4, 1)` yields `16384 * √2 / (105 * π)` with lower Pochhammer parameters
`[1, 2, 5/2, 3]`. -/
theorem example_4_11 :
    16384 * Real.sqrt 2 / (105 * Real.pi) =
      ∑' j : ℕ, (1 / 4 : ℝ) ^ j *
        pochRatio [5 / 4, 7 / 4, 9 / 4, 11 / 4] [1, 2, 5 / 2, 3] j *
        (16 * (j : ℝ) ^ 2 + 48 * (j : ℝ) + 33) := by
  have hseed : ∑' k : ℕ, poch (-3 / 4) k * poch (-1 / 4) k / (((k : ℝ) + 1) * (poch 1 k) ^ 2) =
      256 * Real.sqrt 2 / (105 * Real.pi) := by
    have hg := tsum_poch_two_div_one_eq_Gamma (a := -3 / 4) (b := -1 / 4) (c := 2)
      (fun _ ↦ by positivity) (by norm_num)
    have hG3 : Real.Gamma 3 = 2 := by
      rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
    rw [show (2 : ℝ) - (-3 / 4) - (-1 / 4) = 3 by norm_num,
      show (2 : ℝ) - (-3 / 4) = 11 / 4 by norm_num,
      show (2 : ℝ) - (-1 / 4) = 9 / 4 by norm_num, Real.Gamma_two, hG3] at hg
    have hG114 : Real.Gamma (11 / 4) = (21 / 16 : ℝ) * Real.Gamma (3 / 4) := by
      have h1 := Real.Gamma_add_one (show (7 / 4 : ℝ) ≠ 0 by norm_num)
      have h2 := Real.Gamma_add_one (show (3 / 4 : ℝ) ≠ 0 by norm_num)
      rw [show (7 / 4 : ℝ) + 1 = 11 / 4 by norm_num] at h1
      rw [show (3 / 4 : ℝ) + 1 = 7 / 4 by norm_num] at h2; rw [h1, h2]; ring
    have hG94 : Real.Gamma (9 / 4) = (5 / 16 : ℝ) * Real.Gamma (1 / 4) := by
      have h1 := Real.Gamma_add_one (show (5 / 4 : ℝ) ≠ 0 by norm_num)
      have h2 := Real.Gamma_add_one (show (1 / 4 : ℝ) ≠ 0 by norm_num)
      rw [show (5 / 4 : ℝ) + 1 = 9 / 4 by norm_num] at h1
      rw [show (1 / 4 : ℝ) + 1 = 5 / 4 by norm_num] at h2; rw [h1, h2]; ring
    have hcongr : (∑' k : ℕ, poch (-3 / 4) k * poch (-1 / 4) k /
        (((k : ℝ) + 1) * (poch 1 k) ^ 2)) =
        ∑' k : ℕ, poch (-3 / 4) k * poch (-1 / 4) k / (poch 2 k * poch 1 k) := by
      refine tsum_congr fun k ↦ ?_
      rw [poch_one_eq_factorial, poch_two_eq_factorial, Nat.factorial_succ, Nat.cast_mul]
      have hfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      push_cast; field_simp [hfac, hk1]
    rw [hcongr, hg, hG114, hG94,
      show (21 / 16 : ℝ) * Real.Gamma (3 / 4) * ((5 / 16 : ℝ) * Real.Gamma (1 / 4)) =
        (105 / 256 : ℝ) * (Real.Gamma (1 / 4) * Real.Gamma (3 / 4)) by ring,
      Gamma_one_fourth_mul_Gamma_three_fourths]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hsq2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hpi, hsq2]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hacc := tsum_poch_two_div_sq_shift_accel (a := -3 / 4) (b := -1 / 4) (n := 1)
    (fun _ ↦ by positivity) (by norm_num)
  rw [hseed] at hacc
  have hterm : ∀ j : ℕ,
      (1 / 4 : ℝ) ^ j *
        pochRatio [(1 : ℝ) - (-3 / 4), (1 : ℝ) + 1 - (-3 / 4),
          (1 : ℝ) - (-1 / 4), (1 : ℝ) + 1 - (-1 / 4)]
          [1, 1, (1 : ℝ) - (-3 / 4 + -1 / 4) / 2, (1 : ℝ) - (-3 / 4 + -1 / 4 - 1) / 2] j *
        accelSqShiftStep1 (-3 / 4) (-1 / 4) ((1 : ℝ) + j) =
      (1 / 64 : ℝ) *
        ((1 / 4 : ℝ) ^ j *
          pochRatio [5 / 4, 7 / 4, 9 / 4, 11 / 4] [1, 2, 5 / 2, 3] j *
          (16 * (j : ℝ) ^ 2 + 48 * (j : ℝ) + 33)) := fun j ↦ by
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hg1 : accelSqShiftStep1 (-3 / 4) (-1 / 4) ((1 : ℝ) + j) =
        3 * (16 * (j : ℝ) ^ 2 + 48 * (j : ℝ) + 33) /
          (32 * ((j : ℝ) + 1) * ((j : ℝ) + 2) * (2 * (j : ℝ) + 3)) := by
      simp only [accelSqShiftStep1_def]
      rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by linarith))
        (by positivity)]; ring
    have hp52 := poch_rat_shift (r := 5 / 2) (p := 3) (q := 2) (by norm_num)
      (by norm_num) two_ne_zero j
    have hp3 : poch 3 j = (((j : ℝ) + 2) / 2) * poch 2 j := by
      have h := poch_shift_one_eq (c := 2) (by norm_num) j; norm_num at h; linarith
    simp only [pochRatio_def, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [hg1]; norm_num
    have hp1 : poch 1 j ≠ 0 := (poch_pos zero_lt_one j).ne'
    have hp32 : poch (3 / 2) j ≠ 0 := (poch_pos (by norm_num) j).ne'
    have hj1 : (j : ℝ) + 1 ≠ 0 := by linarith
    have hj2 : (j : ℝ) + 2 ≠ 0 := by linarith
    have hj3 : 2 * (j : ℝ) + 3 ≠ 0 := by linarith
    rw [hp52, hp3, poch_two_eq_mul_one]; field_simp [hp1, hp32, hj1, hj2, hj3]; ring
  simp_rw [hterm, tsum_mul_left] at hacc
  have h64 := congrArg (· * (64 : ℝ)) hacc
  ring_nf at h64 ⊢; exact h64

end FamilyOneShift

/-! ### Section 4.5: Acceleration for `(a)_k (b)_k / ((n)_k (a + n)_k)` -/

section FamilyFive

/-- Zeilberger rational certificate `R(n, k)` for `F(n, k) = (a)_k (b)_k / ((n)_k (a + n)_k)`. -/
def zeilbergerCertAdd (a b n : ℝ) (k : ℕ) : ℝ :=
  -((a + n) * (n * (a + 2 * (k : ℝ) + 3 * n - 2) - b * ((k : ℝ) + 2 * n - 1)))

/-- Unfolding lemma for `zeilbergerCertAdd`. -/
theorem zeilbergerCertAdd_def (a b n : ℝ) (k : ℕ) :
    zeilbergerCertAdd a b n k =
      -((a + n) * (n * (a + 2 * (k : ℝ) + 3 * n - 2) - b * ((k : ℝ) + 2 * n - 1))) :=
  by rw [zeilbergerCertAdd]

/-- Zeilberger difference identity for `F(n, k) = (a)_k (b)_k / ((n)_k (a + n)_k)` with
companion `G(n, k) = zeilbergerCertAdd a b n k * F(n, k)`. -/
theorem zeilberger_diff_poch_two_div_add {a b n : ℝ}
    (hn : ∀ k : ℕ, n + (k : ℝ) ≠ 0) (han : ∀ k : ℕ, a + n + (k : ℝ) ≠ 0) (k : ℕ) :
    -(a - n) * (b - n) * (a - b + n) *
          (poch a k * poch b k / (poch (n + 1) k * poch (a + (n + 1)) k)) +
        (a + n) * (b - 2 * n) * (1 + b - 2 * n) *
          (poch a k * poch b k / (poch n k * poch (a + n) k)) =
      zeilbergerCertAdd a b n (k + 1) *
          (poch a (k + 1) * poch b (k + 1) / (poch n (k + 1) * poch (a + n) (k + 1))) -
        zeilbergerCertAdd a b n k * (poch a k * poch b k / (poch n k * poch (a + n) k)) := by
  have hn0 : n ≠ 0 := by simpa using hn 0
  have han0 : a + n ≠ 0 := by simpa using han 0
  have hnk : n + (k : ℝ) ≠ 0 := hn k
  have hank : a + n + (k : ℝ) ≠ 0 := han k
  have hpn : poch n k ≠ 0 := poch_ne_zero fun i _ ↦ hn i
  have hpan : poch (a + n) k ≠ 0 := poch_ne_zero fun i _ ↦ han i
  have hshift : poch (a + (n + 1)) k = ((a + n + (k : ℝ)) / (a + n)) * poch (a + n) k := by
    rw [show a + (n + 1) = (a + n) + 1 by ring]; exact poch_shift_one_eq han0 k
  rw [poch_shift_one_eq hn0 k, hshift, poch_succ a k, poch_succ b k, poch_succ n k,
    poch_succ (a + n) k]
  simp only [zeilbergerCertAdd_def, Nat.cast_add, Nat.cast_one]
  field_simp [hn0, han0, hnk, hank, hpn, hpan]; ring

/-- Additive recurrence term `g_1(n)` for the `(a)_k (b)_k / ((n)_k (a + n)_k)` family. -/
def accelAddStep1 (a b n : ℝ) : ℝ :=
  (b - 2 * b * n + n * (-2 + a + 3 * n)) / ((b - 2 * n) * (1 + b - 2 * n))

/-- Unfolding lemma for `accelAddStep1`. -/
theorem accelAddStep1_def (a b n : ℝ) :
    accelAddStep1 a b n =
      (b - 2 * b * n + n * (-2 + a + 3 * n)) / ((b - 2 * n) * (1 + b - 2 * n)) :=
  by rw [accelAddStep1]

/-- Multiplicative recurrence factor `g_2(n)` for the `(a)_k (b)_k / ((n)_k (a + n)_k)` family. -/
def accelAddStep2 (a b n : ℝ) : ℝ :=
  ((a - n) * (b - n) * (a - b + n)) / ((b - 2 * n) * (1 + b - 2 * n) * (a + n))

/-- Unfolding lemma for `accelAddStep2`. -/
theorem accelAddStep2_def (a b n : ℝ) :
    accelAddStep2 a b n =
      ((a - n) * (b - n) * (a - b + n)) / ((b - 2 * n) * (1 + b - 2 * n) * (a + n)) :=
  by rw [accelAddStep2]

private lemma tendsto_accelAddStep1 (a b n : ℝ) :
    Tendsto (fun j : ℕ ↦ accelAddStep1 a b (n + j)) atTop (𝓝 (3 / 4)) := by
  refine (tendsto_rat_quad (a2 := 3) (a1 := a - 2 * b + 6 * n - 2)
    (a0 := b - 2 * b * n + n * (-2 + a + 3 * n))
    (b2 := 4) (b1 := 8 * n - 4 * b - 2) (b0 := (b - 2 * n) * (1 + b - 2 * n))
    (by norm_num)).congr fun j ↦ ?_
  simp only [accelAddStep1_def]; ring_nf

private lemma tendsto_accelAddStep2 (a b n : ℝ) :
    Tendsto (fun j : ℕ ↦ accelAddStep2 a b (n + j)) atTop (𝓝 (1 / 4)) := by
  have h1 : Tendsto (fun j : ℕ ↦ (a - (n + (j : ℝ))) / (a + (n + (j : ℝ)))) atTop (𝓝 (-1)) := by
    have hq := tendsto_rat_quad (a2 := -1) (a1 := a - n) (a0 := 0)
      (b2 := 1) (b1 := a + n) (b0 := 0) one_ne_zero
    rw [show (-1 : ℝ) / 1 = -1 by norm_num] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with j hj
    have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj
    have h1j : 1 * (j : ℝ) ^ 2 + (a + n) * (j : ℝ) + 0 = (j : ℝ) * (a + (n + (j : ℝ))) := by ring
    have h2j : -1 * (j : ℝ) ^ 2 + (a - n) * (j : ℝ) + 0 = (j : ℝ) * (a - (n + (j : ℝ))) := by ring
    rw [h1j, h2j, mul_div_mul_left _ _ hj0]
  have h2 : Tendsto (fun j : ℕ ↦
      ((b - (n + (j : ℝ))) * (a - b + (n + (j : ℝ)))) /
        ((b - 2 * (n + (j : ℝ))) * (1 + b - 2 * (n + (j : ℝ))))) atTop (𝓝 (-1 / 4)) := by
    refine (tendsto_rat_quad (a2 := -1) (a1 := 2 * b - a - 2 * n)
      (a0 := (b - n) * (a - b + n))
      (b2 := 4) (b1 := 8 * n - 4 * b - 2) (b0 := (b - 2 * n) * (1 + b - 2 * n))
      (by norm_num)).congr fun j ↦ ?_
    ring_nf
  have hmul := h1.mul h2
  rw [show (-1 : ℝ) * (-1 / 4) = 1 / 4 by norm_num] at hmul
  refine hmul.congr fun j ↦ ?_
  simp only [accelAddStep2_def]; rw [div_mul_div_comm]; ring

/-- **Theorem 4.27**: two-term recursion for
`f(n) = ∑' k, (a)_k (b)_k / ((n)_k (a + n)_k)` under `1 < 2 n - b`. -/
theorem tsum_poch_two_div_add_rec {a b n : ℝ}
    (hn : ∀ k : ℕ, n + (k : ℝ) ≠ 0) (han : ∀ k : ℕ, a + n + (k : ℝ) ≠ 0)
    (h : 1 < 2 * n - b) :
    ∑' k : ℕ, poch a k * poch b k / (poch n k * poch (a + n) k) =
      accelAddStep1 a b n +
        accelAddStep2 a b n *
          ∑' k : ℕ, poch a k * poch b k / (poch (n + 1) k * poch (a + (n + 1)) k) := by
  have han0 : a + n ≠ 0 := by simpa using han 0
  have hd1 : b - 2 * n ≠ 0 := by linarith
  have hd2 : 1 + b - 2 * n ≠ 0 := by linarith
  have hs0 : Summable (fun k : ℕ ↦ poch a k * poch b k / (poch n k * poch (a + n) k)) :=
    summable_poch_two_div_two hn han (by linarith)
  have hs1 : Summable
      (fun k : ℕ ↦ poch a k * poch b k / (poch (n + 1) k * poch (a + (n + 1)) k)) := by
    have hn' : ∀ k : ℕ, (n + 1) + (k : ℝ) ≠ 0 := fun k ↦ by
      simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℝ)] using hn (k + 1)
    have han' : ∀ k : ℕ, (a + (n + 1)) + (k : ℝ) ≠ 0 := fun k ↦ by
      simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℝ)] using han (k + 1)
    exact summable_poch_two_div_two hn' han' (by linarith)
  obtain ⟨M, hM⟩ := isLinearBounded_affine
    (-(a + n) * (n * (a + 3 * n - 2) - b * (2 * n - 1))) (-(a + n) * (2 * n - b))
  have hlim : Tendsto
      (fun k : ℕ ↦ zeilbergerCertAdd a b n k * (poch a k * poch b k / (poch n k * poch (a + n) k)))
      atTop (𝓝 0) :=
    tendsto_poly_mul_poch_two_div_two_zero hn han (by linarith)
      ⟨M, by
        filter_upwards [hM] with k hk
        convert hk using 2; simp only [zeilbergerCertAdd_def]; ring⟩
  have hp2 : (a + n) * (b - 2 * n) * (1 + b - 2 * n) ≠ 0 :=
    mul_ne_zero (mul_ne_zero han0 hd1) hd2
  have hrec := tsum_zeilberger_recurrence hs0 hs1 hlim hp2 (zeilberger_diff_poch_two_div_add hn han)
  rw [hrec]
  simp only [accelAddStep1_def, accelAddStep2_def, zeilbergerCertAdd_def, poch_zero, Nat.cast_zero]
  field_simp [han0, hd1, hd2]; ring

/-- Iterated `1/4`-rate acceleration series for `∑' k, (a)_k (b)_k / ((n)_k (a + n)_k)` under
`n + k ≠ 0`, `a + n + k ≠ 0` (`∀ k`), and `1 < 2 n - b`. -/
theorem tsum_poch_two_div_add_accel {a b n : ℝ}
    (hn : ∀ k : ℕ, n + (k : ℝ) ≠ 0) (han : ∀ k : ℕ, a + n + (k : ℝ) ≠ 0)
    (h : 1 < 2 * n - b) :
    ∑' k : ℕ, poch a k * poch b k / (poch n k * poch (a + n) k) =
      ∑' j : ℕ, (1 / 4 : ℝ) ^ j *
        pochRatio [n - a, n - b, a - b + n] [a + n, n - b / 2, n - (b + 1) / 2] j *
        accelAddStep1 a b (n + j) := by
  let f : ℕ → ℝ := fun j ↦
    ∑' k : ℕ, poch a k * poch b k / (poch (n + j) k * poch (a + n + j) k)
  let g1 : ℕ → ℝ := fun j ↦ accelAddStep1 a b (n + j)
  let g2 : ℕ → ℝ := fun j ↦ accelAddStep2 a b (n + j)
  have hrec : ∀ j : ℕ, f j = g1 j + g2 j * f (j + 1) := by
    intro j
    have hnj : ∀ k : ℕ, (n + j) + (k : ℝ) ≠ 0 := fun k ↦ by
      simpa [add_assoc, Nat.cast_add] using hn (j + k)
    have hanj : ∀ k : ℕ, a + (n + j) + (k : ℝ) ≠ 0 := fun k ↦ by
      simpa [add_assoc, Nat.cast_add] using han (j + k)
    have h1 := tsum_poch_two_div_add_rec (a := a) (b := b) hnj hanj
      (by linarith [Nat.cast_nonneg (α := ℝ) j])
    have heq : (∑' k : ℕ, poch a k * poch b k /
        (poch ((n + j) + 1) k * poch (a + ((n + j) + 1)) k)) = f (j + 1) := by
      dsimp only [f]; simp only [Nat.cast_succ]; exact tsum_congr fun k ↦ by ring_nf
    rw [heq] at h1; simpa only [f, g1, g2, add_assoc] using h1
  have hf_bdd : ∃ M : ℝ, ∀ᶠ j in atTop, |f j| ≤ M := by
    obtain ⟨M, hM⟩ := exists_bound_tsum_poch_two_div_two a b
    obtain ⟨J, hJ⟩ := exists_nat_gt (max (max |a| |b| + 2 - n) (max |a| |b| + 2 - (a + n)))
    refine ⟨M, ?_⟩
    filter_upwards [eventually_ge_atTop J] with j hj
    have hj_le : (J : ℝ) ≤ j := Nat.cast_le.mpr hj
    exact hM (n + j) (a + n + j)
      (by linarith [lt_of_le_of_lt (le_max_left _ _) (hJ.trans_le hj_le)])
      (by linarith [lt_of_le_of_lt (le_max_right _ _) (hJ.trans_le hj_le)])
  have hprod : ∀ j : ℕ, ∏ i ∈ Finset.range j, g2 i =
      (1 / 4 : ℝ) ^ j *
        pochRatio [n - a, n - b, a - b + n] [a + n, n - b / 2, n - (b + 1) / 2] j := by
    intro j
    refine prod_range_eq_pow_mul_pochRatio (fun i ↦ ?_) j
    simp only [g2, accelAddStep2_def, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    have hd1 : b - 2 * (n + (i : ℝ)) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    have hd2 : 1 + b - 2 * (n + (i : ℝ)) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    have hani : a + (n + (i : ℝ)) ≠ 0 := by simpa [add_assoc] using han i
    have hl1 : a + n + (i : ℝ) ≠ 0 := han i
    have hl2 : n - b / 2 + (i : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    have hl3 : n - (b + 1) / 2 + (i : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    field_simp [hd1, hd2, hani, hl1, hl2, hl3]; ring
  have hts := tsum_twoTermRecurrence_of_tendsto_g2 hrec (tendsto_accelAddStep2 a b n)
    (by norm_num) hf_bdd (eventually_abs_le_of_tendsto (tendsto_accelAddStep1 a b n))
  have hf0 : f 0 = ∑' k : ℕ, poch a k * poch b k / (poch n k * poch (a + n) k) := by simp [f]
  rw [← hf0, ← hts]; exact tsum_congr fun j ↦ by rw [hprod j]

/-- **Example 4.28**: specializing Theorem 4.27 at `(a, b, n) = (1/4, 1/4, 1)` yields Chu's
`1/4`-rate series for `21 π / (8 √2)`. -/
theorem example_4_28 :
    21 * Real.pi / (8 * Real.sqrt 2) =
      ∑' j : ℕ, (1 / 4 : ℝ) ^ j * pochRatio [3 / 4, 3 / 4, 1] [5 / 4, 11 / 8, 15 / 8] j *
        (12 * (j : ℝ) ^ 2 + 15 * (j : ℝ) + 4) := by
  have hseed : ∑' k : ℕ, poch (1 / 4) k * poch (1 / 4) k / (poch 1 k * poch (1 / 4 + 1) k) =
      Real.pi / (2 * Real.sqrt 2) := by
    rw [tsum_poch_sq_div_one_add_one (by norm_num) (by norm_num),
      show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num,
      show (1 / 4 : ℝ) * Real.Gamma (1 / 4) * Real.Gamma (3 / 4) =
        (1 / 4 : ℝ) * (Real.Gamma (1 / 4) * Real.Gamma (3 / 4)) by ring,
      Gamma_one_fourth_mul_Gamma_three_fourths]
    have hsq2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hsq2]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hacc := tsum_poch_two_div_add_accel (a := 1 / 4) (b := 1 / 4) (n := 1)
    (fun _ ↦ by positivity) (fun _ ↦ by positivity) (by norm_num)
  rw [hseed] at hacc
  have hterm : ∀ j : ℕ,
      (1 / 4 : ℝ) ^ j *
        pochRatio [(1 : ℝ) - 1 / 4, (1 : ℝ) - 1 / 4, 1 / 4 - 1 / 4 + 1]
          [1 / 4 + 1, (1 : ℝ) - (1 / 4) / 2, (1 : ℝ) - (1 / 4 + 1) / 2] j *
        accelAddStep1 (1 / 4) (1 / 4) ((1 : ℝ) + j) =
      (4 / 21 : ℝ) *
        ((1 / 4 : ℝ) ^ j * pochRatio [3 / 4, 3 / 4, 1] [5 / 4, 11 / 8, 15 / 8] j *
          (12 * (j : ℝ) ^ 2 + 15 * (j : ℝ) + 4)) := fun j ↦ by
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hg1 : accelAddStep1 (1 / 4) (1 / 4) ((1 : ℝ) + j) =
        4 * (12 * (j : ℝ) ^ 2 + 15 * (j : ℝ) + 4) /
          ((8 * (j : ℝ) + 7) * (8 * (j : ℝ) + 3)) := by
      simp only [accelAddStep1_def]
      rw [div_eq_div_iff (mul_ne_zero (by linarith) (by linarith)) (by positivity)]; ring
    have hp118 := poch_rat_shift (r := 11 / 8) (p := 3) (q := 8) (by norm_num)
      (by norm_num) (by norm_num) j
    have hp158 := poch_rat_shift (r := 15 / 8) (p := 7) (q := 8) (by norm_num)
      (by norm_num) (by norm_num) j
    rw [show [(1 : ℝ) - 1 / 4, (1 : ℝ) - 1 / 4, 1 / 4 - 1 / 4 + 1] =
        [3 / 4, 3 / 4, 1] by norm_num,
      show [(1 / 4 : ℝ) + 1, (1 : ℝ) - (1 / 4) / 2, (1 : ℝ) - (1 / 4 + 1) / 2] =
        [5 / 4, 7 / 8, 3 / 8] by norm_num, hg1]
    simp only [pochRatio_def, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [hp118, hp158]; field_simp; ring
  simp_rw [hterm, tsum_mul_left] at hacc
  have h21 := congrArg (· * (21 / 4 : ℝ)) hacc
  ring_nf at h21 ⊢; exact h21

/-- **Example 4.29**: specializing Theorem 4.27 at `(a, b, n) = (1/3, 1/3, 1)` yields Chu and
Zhang's `1/4`-rate series for `20 π / (9 √3)`. -/
theorem example_4_29 :
    20 * Real.pi / (9 * Real.sqrt 3) =
      ∑' j : ℕ, (1 / 4 : ℝ) ^ j * pochRatio [2 / 3, 2 / 3, 1] [4 / 3, 4 / 3, 11 / 6] j *
        (9 * (j : ℝ) ^ 2 + 11 * (j : ℝ) + 3) := by
  have hseed : ∑' k : ℕ, poch (1 / 3) k * poch (1 / 3) k / (poch 1 k * poch (1 / 3 + 1) k) =
      2 * Real.pi / (3 * Real.sqrt 3) := by
    rw [tsum_poch_sq_div_one_add_one (by norm_num) (by norm_num),
      show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num,
      show (1 / 3 : ℝ) * Real.Gamma (1 / 3) * Real.Gamma (2 / 3) =
        (1 / 3 : ℝ) * (Real.Gamma (1 / 3) * Real.Gamma (2 / 3)) by ring,
      Gamma_one_third_mul_Gamma_two_thirds]; ring
  have hacc := tsum_poch_two_div_add_accel (a := 1 / 3) (b := 1 / 3) (n := 1)
    (fun _ ↦ by positivity) (fun _ ↦ by positivity) (by norm_num)
  rw [hseed] at hacc
  have hterm : ∀ j : ℕ,
      (1 / 4 : ℝ) ^ j *
        pochRatio [(1 : ℝ) - 1 / 3, (1 : ℝ) - 1 / 3, 1 / 3 - 1 / 3 + 1]
          [1 / 3 + 1, (1 : ℝ) - (1 / 3) / 2, (1 : ℝ) - (1 / 3 + 1) / 2] j *
        accelAddStep1 (1 / 3) (1 / 3) ((1 : ℝ) + j) =
      (3 / 10 : ℝ) *
        ((1 / 4 : ℝ) ^ j * pochRatio [2 / 3, 2 / 3, 1] [4 / 3, 4 / 3, 11 / 6] j *
          (9 * (j : ℝ) ^ 2 + 11 * (j : ℝ) + 3)) := fun j ↦ by
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hg1 : accelAddStep1 (1 / 3) (1 / 3) ((1 : ℝ) + j) =
        3 * (9 * (j : ℝ) ^ 2 + 11 * (j : ℝ) + 3) /
          (2 * (6 * (j : ℝ) + 5) * (3 * (j : ℝ) + 1)) := by
      simp only [accelAddStep1_def]
      rw [div_eq_div_iff (mul_ne_zero (by linarith) (by linarith)) (by positivity)]; ring
    have hp43 := poch_rat_shift (r := 4 / 3) (p := 1) (q := 3) (by norm_num)
      one_ne_zero (by norm_num) j
    have hp116 := poch_rat_shift (r := 11 / 6) (p := 5) (q := 6) (by norm_num)
      (by norm_num) (by norm_num) j
    rw [show [(1 : ℝ) - 1 / 3, (1 : ℝ) - 1 / 3, 1 / 3 - 1 / 3 + 1] =
        [2 / 3, 2 / 3, 1] by norm_num,
      show [(1 / 3 : ℝ) + 1, (1 : ℝ) - (1 / 3) / 2, (1 : ℝ) - (1 / 3 + 1) / 2] =
        [4 / 3, 5 / 6, 1 / 3] by norm_num, hg1]
    simp only [pochRatio_def, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [hp43, hp116]; field_simp; ring
  simp_rw [hterm, tsum_mul_left] at hacc
  have h10 := congrArg (· * (10 / 3 : ℝ)) hacc
  ring_nf at h10 ⊢; exact h10

/-- **Example 4.30** (`\eqref{55pi18}`): specializing Theorem 4.27 at `(a, b, n) = (1/6, 1/6, 1)`
yields the `1/4`-rate series for `55 π / 18`. -/
theorem example_4_30 :
    55 * Real.pi / 18 =
      ∑' j : ℕ, (1 / 4 : ℝ) ^ j * pochRatio [5 / 6, 5 / 6, 1] [7 / 6, 17 / 12, 23 / 12] j *
        (18 * (j : ℝ) ^ 2 + 23 * (j : ℝ) + 6) := by
  have hseed : ∑' k : ℕ, poch (1 / 6) k * poch (1 / 6) k / (poch 1 k * poch (1 / 6 + 1) k) =
      Real.pi / 3 := by
    rw [tsum_poch_sq_div_one_add_one (by norm_num) (by norm_num),
      show (1 : ℝ) - 1 / 6 = 5 / 6 by norm_num,
      show (1 / 6 : ℝ) * Real.Gamma (1 / 6) * Real.Gamma (5 / 6) =
        (1 / 6 : ℝ) * (Real.Gamma (1 / 6) * Real.Gamma (5 / 6)) by ring,
      Gamma_one_sixth_mul_Gamma_five_sixths]; ring
  have hacc := tsum_poch_two_div_add_accel (a := 1 / 6) (b := 1 / 6) (n := 1)
    (fun _ ↦ by positivity) (fun _ ↦ by positivity) (by norm_num)
  rw [hseed] at hacc
  have hterm : ∀ j : ℕ,
      (1 / 4 : ℝ) ^ j *
        pochRatio [(1 : ℝ) - 1 / 6, (1 : ℝ) - 1 / 6, 1 / 6 - 1 / 6 + 1]
          [1 / 6 + 1, (1 : ℝ) - (1 / 6) / 2, (1 : ℝ) - (1 / 6 + 1) / 2] j *
        accelAddStep1 (1 / 6) (1 / 6) ((1 : ℝ) + j) =
      (6 / 55 : ℝ) *
        ((1 / 4 : ℝ) ^ j * pochRatio [5 / 6, 5 / 6, 1] [7 / 6, 17 / 12, 23 / 12] j *
          (18 * (j : ℝ) ^ 2 + 23 * (j : ℝ) + 6)) := fun j ↦ by
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hg1 : accelAddStep1 (1 / 6) (1 / 6) ((1 : ℝ) + j) =
        6 * (18 * (j : ℝ) ^ 2 + 23 * (j : ℝ) + 6) /
          ((12 * (j : ℝ) + 11) * (12 * (j : ℝ) + 5)) := by
      simp only [accelAddStep1_def]
      rw [div_eq_div_iff (mul_ne_zero (by linarith) (by linarith)) (by positivity)]; ring
    have hp1712 := poch_rat_shift (r := 17 / 12) (p := 5) (q := 12) (by norm_num)
      (by norm_num) (by norm_num) j
    have hp2312 := poch_rat_shift (r := 23 / 12) (p := 11) (q := 12) (by norm_num)
      (by norm_num) (by norm_num) j
    rw [show [(1 : ℝ) - 1 / 6, (1 : ℝ) - 1 / 6, 1 / 6 - 1 / 6 + 1] =
        [5 / 6, 5 / 6, 1] by norm_num,
      show [(1 / 6 : ℝ) + 1, (1 : ℝ) - (1 / 6) / 2, (1 : ℝ) - (1 / 6 + 1) / 2] =
        [7 / 6, 11 / 12, 5 / 12] by norm_num, hg1]
    simp only [pochRatio_def, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [hp1712, hp2312]; field_simp; ring
  simp_rw [hterm, tsum_mul_left] at hacc; linarith

/-- **Example 4.31** (`\eqref{4thirdscube}`, `genHypergeom` form): specializing Theorem 4.27 at
`(a, b, n) = (1/6, 1/3, 5/6)` evaluates
`genHypergeom [1/2, 2/3] [1/6] (1 / 4) = (4 / 3) * 2 ^ (1/3)`. -/
theorem example_4_31_genHypergeom :
    (4 / 3 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 3) = genHypergeom [1 / 2, 2 / 3] [1 / 6] (1 / 4) := by
  have hseed :
      ∑' k : ℕ, poch (1 / 6) k * poch (1 / 3) k / (poch (5 / 6) k * poch (1 / 6 + 5 / 6) k) =
        (2 : ℝ) ^ ((1 : ℝ) / 3) := by
    have hg := tsum_poch_two_div_one_eq_Gamma (a := 1 / 6) (b := 1 / 3) (c := 5 / 6)
      (fun _ ↦ by positivity) (by norm_num)
    rw [show (5 / 6 : ℝ) - 1 / 6 - 1 / 3 = 1 / 3 by norm_num,
      show (5 / 6 : ℝ) - 1 / 6 = 2 / 3 by norm_num,
      show (5 / 6 : ℝ) - 1 / 3 = 1 / 2 by norm_num, Real.Gamma_one_half_eq] at hg
    rw [tsum_congr (fun k ↦ by rw [show (1 / 6 : ℝ) + 5 / 6 = 1 by norm_num] : ∀ k : ℕ,
        poch (1 / 6) k * poch (1 / 3) k / (poch (5 / 6) k * poch (1 / 6 + 5 / 6) k) =
          poch (1 / 6) k * poch (1 / 3) k / (poch (5 / 6) k * poch 1 k)), hg]
    have hG16 : Real.Gamma (1 / 6) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hG23 : Real.Gamma (2 / 3) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hsqpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    have hmul1 : Real.Gamma (1 / 6) * (Real.Gamma (5 / 6) * Real.Gamma (1 / 3)) =
        2 * Real.pi * Real.Gamma (1 / 3) := by
      rw [← mul_assoc, Gamma_one_sixth_mul_Gamma_five_sixths]
    have hmul2 : Real.Gamma (1 / 6) * (Real.Gamma (2 / 3) * Real.sqrt Real.pi) =
        Real.Gamma (1 / 3) * (2 : ℝ) ^ ((2 : ℝ) / 3) * Real.pi := by
      calc Real.Gamma (1 / 6) * (Real.Gamma (2 / 3) * Real.sqrt Real.pi)
          = (Real.Gamma (1 / 6) * Real.Gamma (2 / 3)) * Real.sqrt Real.pi := by ring
        _ = Real.Gamma (1 / 3) * (2 : ℝ) ^ ((2 : ℝ) / 3) *
              (Real.sqrt Real.pi * Real.sqrt Real.pi) := by
            rw [Gamma_one_sixth_mul_Gamma_two_thirds]; ring
        _ = Real.Gamma (1 / 3) * (2 : ℝ) ^ ((2 : ℝ) / 3) * Real.pi := by
            rw [Real.mul_self_sqrt Real.pi_pos.le]
    have hpow_prod : (2 : ℝ) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((2 : ℝ) / 3) = 2 := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    rw [div_eq_iff (mul_ne_zero hG23 hsqpi)]
    apply mul_left_cancel₀ hG16
    calc Real.Gamma (1 / 6) * (Real.Gamma (5 / 6) * Real.Gamma (1 / 3))
        = 2 * Real.pi * Real.Gamma (1 / 3) := hmul1
      _ = ((2 : ℝ) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((2 : ℝ) / 3)) * Real.pi * Real.Gamma (1 / 3) := by
          rw [hpow_prod]
      _ = (2 : ℝ) ^ ((1 : ℝ) / 3) *
            (Real.Gamma (1 / 3) * (2 : ℝ) ^ ((2 : ℝ) / 3) * Real.pi) := by ring
      _ = (2 : ℝ) ^ ((1 : ℝ) / 3) *
            (Real.Gamma (1 / 6) * (Real.Gamma (2 / 3) * Real.sqrt Real.pi)) := by rw [hmul2]
      _ = Real.Gamma (1 / 6) *
            ((2 : ℝ) ^ ((1 : ℝ) / 3) * (Real.Gamma (2 / 3) * Real.sqrt Real.pi)) := by ring
  have hacc := tsum_poch_two_div_add_accel (a := 1 / 6) (b := 1 / 3) (n := 5 / 6)
    (fun _ ↦ by positivity) (fun _ ↦ by positivity) (by norm_num)
  rw [hseed] at hacc
  have hterm : ∀ j : ℕ,
      (1 / 4 : ℝ) ^ j *
        pochRatio [(5 / 6 : ℝ) - 1 / 6, (5 / 6 : ℝ) - 1 / 3, 1 / 6 - 1 / 3 + 5 / 6]
          [1 / 6 + 5 / 6, (5 / 6 : ℝ) - (1 / 3) / 2, (5 / 6 : ℝ) - (1 / 3 + 1) / 2] j *
        accelAddStep1 (1 / 6) (1 / 3) ((5 / 6 : ℝ) + j) =
      (3 / 4 : ℝ) * (pochRatio [1 / 2, 2 / 3] [1 / 6] j * ((1 / 4 : ℝ) ^ j / (j ! : ℝ))) :=
    fun j ↦ by
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have hg1 : accelAddStep1 (1 / 6) (1 / 3) ((5 / 6 : ℝ) + j) = 3 / 4 := by
        simp only [accelAddStep1_def]
        rw [div_eq_div_iff (mul_ne_zero (by linarith) (by linarith)) (by norm_num)]; ring
      rw [show [(5 / 6 : ℝ) - 1 / 6, (5 / 6 : ℝ) - 1 / 3, 1 / 6 - 1 / 3 + 5 / 6] =
          [2 / 3, 1 / 2, 2 / 3] by norm_num,
        show [(1 / 6 : ℝ) + 5 / 6, (5 / 6 : ℝ) - (1 / 3) / 2, (5 / 6 : ℝ) - (1 / 3 + 1) / 2] =
          [1, 2 / 3, 1 / 6] by norm_num, hg1]
      simp only [pochRatio_def, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [poch_one_eq_factorial]; field_simp
  simp_rw [hterm, tsum_mul_left, ← genHypergeom_def] at hacc; linarith

/-- **Example 4.31** (`\eqref{4thirdscube}`, `₂F₁` form):
`₂F₁ (1/2) (2/3) (1/6) (1/4) = (4 / 3) * 2 ^ (1/3)`. -/
theorem example_4_31_twoFOne :
    (4 / 3 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 3) =
      ₂F₁ ((1 : ℝ) / 2) ((2 : ℝ) / 3) ((1 : ℝ) / 6) ((1 : ℝ) / 4) := by
  rw [example_4_31_genHypergeom,
    genHypergeom_two_one_eq_ordinaryHypergeometric ((1 : ℝ) / 2) ((2 : ℝ) / 3) ((1 : ℝ) / 6)
      ((1 : ℝ) / 4)]

end FamilyFive

end Papers.arxiv_2305_00626

end

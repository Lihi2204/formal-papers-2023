module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedek Kovács, Zoltán Lóránt Nagy,
   "Avoiding intersections of given size in finite affine spaces AG(n,2)", arXiv:2305.05632v3,
   https://arxiv.org/abs/2305.05632, DOI: https://doi.org/10.1016/j.jcta.2024.105959. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2305_05632.CSD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Canonical Signed-Digit Weight Bounds and Enumeration

This module extends `Papers.arxiv_2305_05632.CSD` with logarithmic bounds on CSD weights over
$[0, c]$, MSB-first signed dyadic prefix decompositions, and exact counting formulas for bounded
CSD-weight integers in $[1, 2^n]$ and $[0, 2^n]$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_05632.two_pow_lt_of_csdWeight_ge_two`,
  `Papers.arxiv_2305_05632.csdWeight_le_ceil_half_log_add_one`:
  logarithmic upper bound $s_2^*(x) \le \lceil (\log_2 c + 1) / 2 \rceil$ for $0 \le x \le c$.
* `Papers.arxiv_2305_05632.csdTermsMSB`, `Papers.arxiv_2305_05632.evalCSDTerm`,
  `Papers.arxiv_2305_05632.evalCSDTerms`, `Papers.arxiv_2305_05632.csdTermsMSB_spec`:
  MSB-first signed dyadic decomposition and prefix-sum divisibility specification.
* `Papers.arxiv_2305_05632.card_csdWeight_one_Icc`,
  `Papers.arxiv_2305_05632.two_mul_card_csdWeight_eq_Icc`,
  `Papers.arxiv_2305_05632.card_csdWeight_lt_Icc_real`,
  `Papers.arxiv_2305_05632.card_csdWeight_lt_Icc_nat_real`:
  exact enumeration of bounded-CSD-weight integers in $[1, 2^n]$ and $[0, 2^n]$.

## Source correspondence

* Proposition 3.10 (`th_signed`, `main.tex`, lines 468–474):
  `card_csdWeight_one_Icc`, `two_mul_card_csdWeight_eq_Icc`, `card_csdWeight_lt_Icc_real`.
* Theorems 3.11–3.12 (`combination_addition` / `combin_diff`, `main.tex`, lines
  482–513): `two_pow_lt_of_csdWeight_ge_two`, `csdWeight_le_ceil_half_log_add_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_05632

/-! ### Logarithmic upper bound on `[0, c]` and MSB-first dyadic prefix decomposition -/

private lemma csd_induction_local {P : ℤ → Prop} (h0 : P 0) (h1 : P 1) (hn1 : P (-1))
    (heven : ∀ q, q ≠ 0 → P q → P (2 * q))
    (hmod1 : ∀ q, q ≠ 0 → P q → P (4 * q + 1))
    (hmod3 : ∀ q, q ≠ 0 → P q → P (4 * q - 1)) (z : ℤ) : P z := by
  induction h : z.natAbs using Nat.strong_induction_on generalizing z with
  | _ k ih =>
    subst h
    by_cases hz : z = 0; · exact hz ▸ h0
    by_cases hev : z % 2 = 0
    · obtain ⟨q, rfl⟩ : ∃ q, z = 2 * q := ⟨z / 2, by omega⟩
      exact heven q (by omega) (ih q.natAbs (by omega) q rfl)
    · by_cases hm4 : z % 4 = 1
      · by_cases hz1 : z = 1; · exact hz1 ▸ h1
        obtain ⟨q, rfl⟩ : ∃ q, z = 4 * q + 1 := ⟨(z - 1) / 4, by omega⟩
        exact hmod1 q (by omega) (ih q.natAbs (by omega) q rfl)
      · by_cases hzn1 : z = -1; · exact hzn1 ▸ hn1
        obtain ⟨q, rfl⟩ : ∃ q, z = 4 * q - 1 := ⟨(z + 1) / 4, by omega⟩
        exact hmod3 q (by omega) (ih q.natAbs (by omega) q rfl)

private lemma two_pow_two_mul_csdWeight_le_three_mul_natAbs :
    ∀ z : ℤ, z ≠ 0 → 2 ^ (2 * csdWeight z - 1) + 1 ≤ 3 * z.natAbs := by
  intro z; induction z using csd_induction_local with
  | h0 => intro hz; exact absurd rfl hz
  | h1 | hn1 => intro _; simp
  | heven q hq ih => intro _; have := ih hq; rw [csdWeight_two_mul]; omega
  | hmod1 q hq ih =>
    intro _; have := ih hq; have := csdWeight_pos_iff.mpr hq
    rw [csdWeight_four_mul_add_one,
      show 2 * (csdWeight q + 1) - 1 = (2 * csdWeight q - 1) + 2 by omega, pow_add]; omega
  | hmod3 q hq ih =>
    intro _; have := ih hq; have := csdWeight_pos_iff.mpr hq
    rw [csdWeight_four_mul_sub_one,
      show 2 * (csdWeight q + 1) - 1 = (2 * csdWeight q - 1) + 2 by omega, pow_add]; omega

/-- Every positive natural number `x` with CSD weight `r ≥ 2` satisfies `2 ^ (2r - 3) < x`. -/
theorem two_pow_lt_of_csdWeight_ge_two {x : ℕ} (hx : 0 < x) (hw : 2 ≤ csdWeight x) :
    2 ^ (2 * csdWeight x - 3) < x := by
  have h := two_pow_two_mul_csdWeight_le_three_mul_natAbs x (by omega)
  rw [Int.natAbs_natCast, show 2 * csdWeight x - 1 = (2 * csdWeight x - 3) + 2 by omega,
    pow_add] at h
  omega

/-- For `1 ≤ c` and `x ≤ c`, the CSD weight of `x` is at most `⌈(log₂ c + 1) / 2⌉`. -/
theorem csdWeight_le_ceil_half_log_add_one {x c : ℕ} (hc : 1 ≤ c) (hx : x ≤ c) :
    (csdWeight x : ℝ) ≤ ((⌈(Real.logb 2 (c : ℝ) + 1) / 2⌉ : ℤ) : ℝ) := by
  suffices hlt : ((csdWeight x : ℤ) : ℝ) < (Real.logb 2 (c : ℝ) + 1) / 2 + 1 by
    change ((csdWeight x : ℤ) : ℝ) ≤ _
    exact_mod_cast (by
      by_contra! hgt
      have hceil := Int.le_ceil ((Real.logb 2 (c : ℝ) + 1) / 2)
      have hstep : (⌈(Real.logb 2 (c : ℝ) + 1) / 2⌉ : ℝ) + 1 ≤ ((csdWeight x : ℤ) : ℝ) := by
        exact_mod_cast (show ⌈(Real.logb 2 (c : ℝ) + 1) / 2⌉ + 1 ≤ (csdWeight x : ℤ) by omega)
      linarith : (csdWeight x : ℤ) ≤ ⌈(Real.logb 2 (c : ℝ) + 1) / 2⌉)
  have hlog_nonneg : 0 ≤ Real.logb 2 (c : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hc)
  by_cases hw : csdWeight x ≤ 1
  · have hw' : ((csdWeight x : ℤ) : ℝ) ≤ 1 := by exact_mod_cast hw
    linarith
  · push Not at hw
    have hx_pos : 0 < x := by
      rcases Nat.eq_zero_or_pos x with rfl | hpos
      · simp at hw
      · exact hpos
    have hpow : ((2 : ℝ) ^ (2 * csdWeight x - 3)) < (c : ℝ) := by
      exact_mod_cast (two_pow_lt_of_csdWeight_ge_two hx_pos hw).trans_le hx
    have hlog := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hpow
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one,
      Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat] at hlog
    push_cast at hlog ⊢; linarith

/-- Most-significant-first list of nonzero signed dyadic terms `(sign, d)` of `intToCSD z`,
representing `(if sign then 1 else -1) * 2 ^ d` in strictly decreasing exponent order. -/
def csdTermsMSB (z : ℤ) : List (Bool × ℕ) :=
  if z = 0 then []
  else if z % 2 = 0 then (csdTermsMSB (z / 2)).map (fun p ↦ (p.1, p.2 + 1))
  else if z % 4 = 1 then
    (csdTermsMSB ((z - 1) / 4)).map (fun p ↦ (p.1, p.2 + 2)) ++ [(true, 0)]
  else
    (csdTermsMSB ((z + 1) / 4)).map (fun p ↦ (p.1, p.2 + 2)) ++ [(false, 0)]
termination_by z.natAbs
decreasing_by all_goals omega

/-- Unfolding equation for `csdTermsMSB`. -/
theorem csdTermsMSB_def (z : ℤ) :
    csdTermsMSB z =
      if z = 0 then []
      else if z % 2 = 0 then (csdTermsMSB (z / 2)).map (fun p ↦ (p.1, p.2 + 1))
      else if z % 4 = 1 then
        (csdTermsMSB ((z - 1) / 4)).map (fun p ↦ (p.1, p.2 + 2)) ++ [(true, 0)]
      else
        (csdTermsMSB ((z + 1) / 4)).map (fun p ↦ (p.1, p.2 + 2)) ++ [(false, 0)] := by
  rw [csdTermsMSB]

@[simp] theorem csdTermsMSB_zero : csdTermsMSB 0 = [] := by rw [csdTermsMSB]; simp

private lemma csdTermsMSB_two_mul (q : ℤ) :
    csdTermsMSB (2 * q) = (csdTermsMSB q).map (fun p ↦ (p.1, p.2 + 1)) := by
  by_cases hq : q = 0; · subst hq; simp
  rw [csdTermsMSB]
  split_ifs <;> first | omega | exact congrArg (List.map _) (congrArg _ (by omega))

private lemma csdTermsMSB_four_mul_signed (b : Bool) (q : ℤ) :
    csdTermsMSB (4 * q + (if b then 1 else -1)) =
      (csdTermsMSB q).map (fun p ↦ (p.1, p.2 + 2)) ++ [(b, 0)] := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> rw [csdTermsMSB]
  · split_ifs <;> first | omega |
      exact congrArg (· ++ [(false, 0)]) (congrArg (List.map _) (congrArg _ (by omega)))
  · split_ifs <;> first | omega |
      exact congrArg (· ++ [(true, 0)]) (congrArg (List.map _) (congrArg _ (by omega)))

/-- Evaluates a single signed dyadic term `(sign, d)` to `(±1) * 2 ^ d`. -/
def evalCSDTerm (t : Bool × ℕ) : ℤ := (if t.1 then 1 else -1) * (2 : ℤ) ^ t.2

/-- Unapplied definition of `evalCSDTerm`. -/
theorem evalCSDTerm_def :
    evalCSDTerm = fun t : Bool × ℕ ↦ (if t.1 then 1 else -1) * (2 : ℤ) ^ t.2 := by rfl

@[simp] theorem evalCSDTerm_apply (s : Bool) (d : ℕ) :
    evalCSDTerm (s, d) = (if s then 1 else -1) * (2 : ℤ) ^ d := by rfl

/-- Evaluates a list of signed dyadic terms by summing their values. -/
def evalCSDTerms (ts : List (Bool × ℕ)) : ℤ := (ts.map evalCSDTerm).sum

/-- Unapplied definition of `evalCSDTerms`. -/
theorem evalCSDTerms_def :
    evalCSDTerms = fun ts : List (Bool × ℕ) ↦ (ts.map evalCSDTerm).sum := by rfl

@[simp] theorem evalCSDTerms_nil : evalCSDTerms [] = 0 := by rfl
@[simp] theorem evalCSDTerms_cons (t : Bool × ℕ) (ts : List (Bool × ℕ)) :
    evalCSDTerms (t :: ts) = evalCSDTerm t + evalCSDTerms ts := by simp [evalCSDTerms]
@[simp] theorem evalCSDTerms_append (ts₁ ts₂ : List (Bool × ℕ)) :
    evalCSDTerms (ts₁ ++ ts₂) = evalCSDTerms ts₁ + evalCSDTerms ts₂ := by simp [evalCSDTerms]

private lemma evalCSDTerms_map_shift (ts : List (Bool × ℕ)) (k : ℕ) :
    evalCSDTerms (ts.map (fun p ↦ (p.1, p.2 + k))) = (2 : ℤ) ^ k * evalCSDTerms ts := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rcases t with ⟨s, d⟩
    simp only [List.map_cons, evalCSDTerms_cons, evalCSDTerm_apply, pow_add, ih]; ring

/-- The number of terms in `csdTermsMSB z` equals `csdWeight z`. -/
theorem length_csdTermsMSB (z : ℤ) : (csdTermsMSB z).length = csdWeight z := by
  induction z using csd_induction_local with
  | h0 => simp
  | h1 => simpa using congrArg List.length (csdTermsMSB_four_mul_signed true 0)
  | hn1 => simpa using congrArg List.length (csdTermsMSB_four_mul_signed false 0)
  | heven q _ ih => simp [csdTermsMSB_two_mul, ih]
  | hmod1 q _ ih =>
    simpa [csdWeight_four_mul_add_one, ih] using
      congrArg List.length (csdTermsMSB_four_mul_signed true q)
  | hmod3 q _ ih =>
    have h := congrArg List.length (csdTermsMSB_four_mul_signed false q)
    rw [show 4 * q - 1 = 4 * q + -1 by ring]
    simpa [csdWeight_four_mul_sub_one q, show 4 * q + -1 = 4 * q - 1 by ring, ih] using h

/-- Summing the dyadic terms in `csdTermsMSB z` recovers `z`. -/
@[simp] theorem evalCSDTerms_csdTermsMSB (z : ℤ) : evalCSDTerms (csdTermsMSB z) = z := by
  induction z using csd_induction_local with
  | h0 => simp
  | h1 => simpa using congrArg evalCSDTerms (csdTermsMSB_four_mul_signed true 0)
  | hn1 => simpa using congrArg evalCSDTerms (csdTermsMSB_four_mul_signed false 0)
  | heven q _ ih => simp [csdTermsMSB_two_mul, evalCSDTerms_map_shift, ih]
  | hmod1 q _ ih =>
    have h := congrArg evalCSDTerms (csdTermsMSB_four_mul_signed true q)
    simp only [↓reduceIte, evalCSDTerms_append, evalCSDTerms_map_shift, ih, evalCSDTerms_cons,
      evalCSDTerm_apply, pow_zero, mul_one, evalCSDTerms_nil, add_zero] at h; linarith
  | hmod3 q _ ih =>
    have h := congrArg evalCSDTerms (csdTermsMSB_four_mul_signed false q)
    simp only [Bool.false_eq_true, ↓reduceIte, evalCSDTerms_append, evalCSDTerms_map_shift, ih,
      evalCSDTerms_cons, evalCSDTerm_apply, pow_zero, mul_one, evalCSDTerms_nil, add_zero] at h
    rw [show 4 * q - 1 = 4 * q + -1 by ring, h]; ring

private lemma pairwise_gap_four_mul_signed (b : Bool) (q : ℤ)
    (ih : (csdTermsMSB q).Pairwise (fun a c ↦ c.2 + 2 ≤ a.2)) :
    (csdTermsMSB (4 * q + (if b then 1 else -1))).Pairwise (fun a c ↦ c.2 + 2 ≤ a.2) := by
  rw [csdTermsMSB_four_mul_signed, List.pairwise_append]
  refine ⟨List.pairwise_map.mpr (ih.imp (by omega)), by simp, fun a ha c hc ↦ ?_⟩
  simp only [List.mem_map, List.mem_singleton] at ha hc; rcases ha with ⟨p, _, rfl⟩; subst hc; omega

/-- Exponents in `csdTermsMSB z` decrease by at least `2` at each step. -/
theorem csdTermsMSB_pairwise_gap (z : ℤ) :
    (csdTermsMSB z).Pairwise (fun a b ↦ b.2 + 2 ≤ a.2) := by
  induction z using csd_induction_local with
  | h0 => simp
  | h1 => simpa using pairwise_gap_four_mul_signed true 0 (by simp)
  | hn1 => simpa using pairwise_gap_four_mul_signed false 0 (by simp)
  | heven q _ ih => rw [csdTermsMSB_two_mul, List.pairwise_map]; exact ih.imp (by omega)
  | hmod1 q _ ih => simpa using pairwise_gap_four_mul_signed true q ih
  | hmod3 q _ ih => simpa [sub_eq_add_neg] using pairwise_gap_four_mul_signed false q ih

private lemma csdTermsMSB_prefix_int {n : ℕ} {z : ℤ} (hz0 : 0 ≤ z) (hzn : z ≤ (2 : ℤ) ^ n) :
    (∀ r ≤ (csdTermsMSB z).length,
      0 ≤ evalCSDTerms ((csdTermsMSB z).take r) ∧
      evalCSDTerms ((csdTermsMSB z).take r) ≤ (2 : ℤ) ^ n) ∧
    (∀ (r : ℕ) (hr : r < (csdTermsMSB z).length),
      ((csdTermsMSB z)[r]).2 ≤ n ∧
      (2 : ℤ) ^ ((csdTermsMSB z)[r]).2 ∣ evalCSDTerms ((csdTermsMSB z).take r)) := by
  induction n using Nat.strong_induction_on generalizing z with
  | _ n ih =>
    by_cases hz : z = 0; · subst hz; simp
    by_cases hz1 : z = 1
    · subst hz1
      have hc1 : csdTermsMSB 1 = [(true, 0)] := by simpa using csdTermsMSB_four_mul_signed true 0
      simp only [hc1, List.length_singleton]
      refine ⟨fun r hr ↦ match r with | 0 => by simp | 1 => by simp [hzn] | _ + 2 => by omega,
        fun r hr ↦ by have hr0 : r = 0 := (by omega); subst hr0; simp⟩
    by_cases heven : z % 2 = 0
    · obtain ⟨q, rfl⟩ : ∃ q, z = 2 * q := ⟨z / 2, by omega⟩
      rcases n with _ | k; · omega
      obtain ⟨hpref, hdvd⟩ := ih k (by omega) (z := q) (by omega) (by rw [pow_succ'] at hzn; omega)
      rw [csdTermsMSB_two_mul]; refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
      · simp only [List.length_map] at hr
        rw [← List.map_take, evalCSDTerms_map_shift, pow_one, pow_succ']
        have ⟨h0, h1⟩ := hpref r hr; exact ⟨by omega, by omega⟩
      · simp only [List.length_map] at hr; have ⟨hd1, hd2⟩ := hdvd r hr
        rw [List.getElem_map, ← List.map_take, evalCSDTerms_map_shift, pow_one, pow_succ']
        exact ⟨by omega, mul_dvd_mul_left 2 hd2⟩
    · obtain ⟨b, q, rfl⟩ : ∃ (b : Bool) (q : ℤ), z = 4 * q + (if b then 1 else -1) := by
        by_cases hm4 : z % 4 = 1
        · exact ⟨true, (z - 1) / 4, by simp; omega⟩
        · exact ⟨false, (z + 1) / 4, by simp; omega⟩
      rcases n with _ | _ | k
      · exfalso; cases b <;> simp only [↓reduceIte, Bool.false_eq_true, pow_zero] at hz0 hz1 hzn <;>
          omega
      · exfalso; cases b <;> norm_num at hz0 hz1 hzn <;> omega
      have hpow : (2 : ℤ) ^ (k + 2) = 4 * (2 : ℤ) ^ k := by rw [pow_succ', pow_succ']; ring
      have hq0 : 0 ≤ q := by cases b <;> simp at hz0 <;> omega
      have hqk : q ≤ (2 : ℤ) ^ k := by cases b <;> simp [hpow] at hzn <;> omega
      obtain ⟨hpref, hdvd⟩ := ih k (by omega) (z := q) hq0 hqk
      have hexp := csdTermsMSB_four_mul_signed b q
      set L := (csdTermsMSB q).length
      have hlen_map : ((csdTermsMSB q).map (fun p ↦ (p.1, p.2 + 2))).length = L := List.length_map _
      have hlen_full : (csdTermsMSB (4 * q + if b then 1 else -1)).length = L + 1 := by
        rw [hexp, List.length_append, hlen_map, List.length_singleton]
      refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
      · by_cases hr_lt : r ≤ L
        · rw [hexp, List.take_append_of_le_length (hlen_map.symm ▸ hr_lt), ← List.map_take,
            evalCSDTerms_map_shift]
          have ⟨h0, h1⟩ := hpref r hr_lt; exact ⟨by positivity, by rw [hpow]; norm_num; omega⟩
        · rw [show r = (csdTermsMSB (4 * q + if b then 1 else -1)).length by omega,
            List.take_length, evalCSDTerms_csdTermsMSB]; exact ⟨hz0, hzn⟩
      · by_cases hr_lt : r < L
        · have ⟨hd1, hd2⟩ := hdvd r hr_lt
          have hget : (csdTermsMSB (4 * q + if b then 1 else -1))[r] =
              (((csdTermsMSB q)[r]).1, ((csdTermsMSB q)[r]).2 + 2) := by
            simp only [hexp]
            rw [List.getElem_append_left (hlen_map.symm ▸ hr_lt), List.getElem_map]
          have htake : (csdTermsMSB (4 * q + if b then 1 else -1)).take r =
              ((csdTermsMSB q).take r).map (fun p ↦ (p.1, p.2 + 2)) := by
            rw [hexp, List.take_append_of_le_length (hlen_map.symm ▸ Nat.le_of_lt hr_lt),
              List.map_take]
          rw [hget, htake, evalCSDTerms_map_shift, pow_add, mul_comm ((2 : ℤ) ^ _)]
          exact ⟨by omega, mul_dvd_mul_left _ hd2⟩
        · obtain rfl : r = L := by omega
          have hget : (csdTermsMSB (4 * q + if b then 1 else -1))[L] = (b, 0) := by
            simp only [hexp]; rw [List.getElem_append_right (by omega)]; simp [hlen_map]
          rw [hget]; exact ⟨by omega, by simp⟩

/-- Complete MSB-first signed dyadic prefix-sum specification for `0 ≤ m ≤ 2 ^ n`:
`csdTermsMSB m` has length `csdWeight m`, evaluates to `m`, has exponents decreasing by at least `2`
at each step (all `≤ n`), keeps every prefix sum inside `[0, 2 ^ n]`, and satisfies `2 ^ d_r ∣ m_r`
for every step `r`. -/
theorem csdTermsMSB_spec {n m : ℕ} (hm : m ≤ 2 ^ n) :
    (csdTermsMSB m).length = csdWeight m ∧
    evalCSDTerms (csdTermsMSB m) = m ∧
    (csdTermsMSB m).Pairwise (fun a b ↦ b.2 + 2 ≤ a.2) ∧
    (∀ r ≤ (csdTermsMSB m).length,
      0 ≤ evalCSDTerms ((csdTermsMSB m).take r) ∧
      evalCSDTerms ((csdTermsMSB m).take r) ≤ (2 : ℤ) ^ n) ∧
    (∀ (r : ℕ) (hr : r < (csdTermsMSB m).length),
      ((csdTermsMSB m)[r]).2 ≤ n ∧
      (2 : ℤ) ^ ((csdTermsMSB m)[r]).2 ∣ evalCSDTerms ((csdTermsMSB m).take r)) := by
  have ⟨hpref, hdvd⟩ :=
    csdTermsMSB_prefix_int (n := n) (z := m) (by positivity) (by exact_mod_cast hm)
  exact ⟨length_csdTermsMSB m, evalCSDTerms_csdTermsMSB m, csdTermsMSB_pairwise_gap m, hpref, hdvd⟩

/-! ### Exact counting of bounded-CSD-weight integers in `[1, 2 ^ n]` and `[0, 2 ^ n]` -/

private lemma eq_two_pow_of_csdWeight_one {m : ℤ} (hm : 1 ≤ m) (hw : csdWeight m = 1) :
    ∃ k : ℕ, m = (2 : ℤ) ^ k := by
  have hlen : (csdTermsMSB m).length = 1 := (length_csdTermsMSB _).trans hw
  have hev := evalCSDTerms_csdTermsMSB m
  rcases hts : csdTermsMSB m with _ | ⟨⟨s, k⟩, _ | _⟩ <;> simp [hts] at hlen
  rw [hts, evalCSDTerms_cons, evalCSDTerms_nil, add_zero, evalCSDTerm_apply] at hev
  cases s
  · exfalso; simp only [Bool.false_eq_true, ↓reduceIte, neg_one_mul] at hev
    have hp : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
    omega
  · simp only [↓reduceIte, one_mul] at hev; exact ⟨k, hev.symm⟩

/-- Exact count of positive integers in `[1, 2 ^ n]` with CSD weight `1`: only the `n + 1` powers
`2 ^ 0, 2 ^ 1, ..., 2 ^ n` have CSD weight `1`. -/
theorem card_csdWeight_one_Icc (n : ℕ) :
    ((Finset.Icc 1 (2 ^ n)).filter (fun m ↦ csdWeight (m : ℤ) = 1)).card = n + 1 := by
  have heq : (Finset.Icc 1 (2 ^ n)).filter (fun m ↦ csdWeight (m : ℤ) = 1) =
      (Finset.range (n + 1)).image (fun k : ℕ ↦ (2 : ℤ) ^ k) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    refine ⟨fun ⟨⟨hm1, hmn⟩, hw⟩ ↦ ?_, fun ⟨k, hk, hm⟩ ↦ ?_⟩
    · obtain ⟨k, rfl⟩ := eq_two_pow_of_csdWeight_one hm1 hw
      have hkn : (2 : ℕ) ^ k ≤ 2 ^ n := by exact_mod_cast hmn
      exact ⟨k, Nat.lt_succ_of_le ((Nat.pow_le_pow_iff_right (by omega)).mp hkn), rfl⟩
    · subst hm
      have hle : (2 : ℤ) ^ k ≤ (2 : ℤ) ^ n := by
        exact_mod_cast Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ hk)
      exact ⟨⟨one_le_pow₀ (by norm_num), hle⟩, csdWeight_two_pow k⟩
  have hinj : Function.Injective (fun k : ℕ ↦ (2 : ℤ) ^ k) := fun a b hab ↦ by
    dsimp only at hab
    have hab' : (2 : ℕ) ^ a = 2 ^ b := by exact_mod_cast hab
    exact le_antisymm ((Nat.pow_le_pow_iff_right (by omega)).mp hab'.le)
      ((Nat.pow_le_pow_iff_right (by omega)).mp hab'.ge)
  rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_range]

private def eval0 : List CSDBlock → ℤ
  | [] => 0 | .zero :: r => 2 * eval0 r
  | .zeroPos :: r => 4 * eval0 r + 1 | .zeroNeg :: r => 4 * eval0 r - 1

private def decode0 : ℕ → ℤ → List CSDBlock
  | 0, _ => [] | 1, _ => [.zero]
  | L + 2, z =>
    if z % 2 = 0 then .zero :: decode0 (L + 1) (z / 2)
    else if z % 4 = 1 then .zeroPos :: decode0 L ((z - 1) / 4)
    else .zeroNeg :: decode0 L ((z + 1) / 4)

private lemma decode0_two_mul (L : ℕ) (q : ℤ) :
    decode0 (L + 2) (2 * q) = .zero :: decode0 (L + 1) q := by
  simp [decode0, show (2 * q) % 2 = 0 by omega, show 2 * q / 2 = q by omega]

private lemma decode0_four_mul_add_one (L : ℕ) (q : ℤ) :
    decode0 (L + 2) (4 * q + 1) = .zeroPos :: decode0 L q := by
  simp [decode0, show (4 * q + 1) % 2 ≠ 0 by omega, show (4 * q + 1) % 4 = 1 by omega]

private lemma decode0_four_mul_sub_one (L : ℕ) (q : ℤ) :
    decode0 (L + 2) (4 * q - 1) = .zeroNeg :: decode0 L q := by
  simp only [decode0]
  rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega)]
  exact congrArg (CSDBlock.zeroNeg :: ·) (congrArg (decode0 L) (by omega))

private def validRevBlocks : ℕ → ℕ → Finset (List CSDBlock)
  | 0, 0 => {[]} | 0, _ + 1 => ∅ | 1, 0 => {[.zero]} | 1, _ + 1 => ∅
  | L + 2, 0 => (validRevBlocks (L + 1) 0).image (CSDBlock.zero :: ·)
  | L + 2, k + 1 =>
    (validRevBlocks (L + 1) (k + 1)).image (CSDBlock.zero :: ·) ∪
      ((validRevBlocks L k).image (CSDBlock.zeroPos :: ·) ∪
        (validRevBlocks L k).image (CSDBlock.zeroNeg :: ·))

private lemma two_pow_mod_three_ne_zero (L : ℕ) : 2 ^ L % 3 ≠ 0 := by
  induction L with | zero => decide | succ L ih => rw [pow_succ]; omega

private lemma int_two_pow_mod_three_ne_zero (L : ℕ) : ((2 : ℤ) ^ L) % 3 ≠ 0 := by
  induction L with | zero => decide | succ L ih => rw [pow_succ]; omega

private lemma card_validRevBlocks : ∀ L k : ℕ,
    (validRevBlocks L k).card = (L - k).choose k * 2 ^ k
  | 0, 0 | 0, _ + 1 | 1, 0 => by simp [validRevBlocks]
  | 1, k + 1 => by cases k <;> simp [validRevBlocks]
  | L + 2, 0 => by
    rw [validRevBlocks, Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2),
      card_validRevBlocks (L + 1) 0]; simp
  | L + 2, k + 1 => by
    have hinj : ∀ b : CSDBlock, Function.Injective (b :: ·) := fun _ _ _ h ↦ (List.cons.inj h).2
    have hd1 : Disjoint ((validRevBlocks (L + 1) (k + 1)).image (CSDBlock.zero :: ·))
        ((validRevBlocks L k).image (CSDBlock.zeroPos :: ·) ∪
          (validRevBlocks L k).image (CSDBlock.zeroNeg :: ·)) := Finset.disjoint_left.mpr (by simp)
    have hd2 : Disjoint ((validRevBlocks L k).image (CSDBlock.zeroPos :: ·))
        ((validRevBlocks L k).image (CSDBlock.zeroNeg :: ·)) := Finset.disjoint_left.mpr (by simp)
    rw [validRevBlocks, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
      Finset.card_image_of_injective _ (hinj _), Finset.card_image_of_injective _ (hinj _),
      Finset.card_image_of_injective _ (hinj _),
      card_validRevBlocks (L + 1) (k + 1), card_validRevBlocks L k,
      show L + 1 - (k + 1) = L - k by omega]
    by_cases hkL : k ≤ L
    · rw [show L + 2 - (k + 1) = (L - k) + 1 by omega, Nat.choose_succ_succ, pow_succ]; ring
    · rw [show L - k = 0 by omega, show L + 2 - (k + 1) = 0 by omega]
      cases k with | zero => omega | succ m => simp

private lemma eval0_validRevBlocks : ∀ (L k : ℕ) {rbs : List CSDBlock},
    rbs ∈ validRevBlocks L k →
      3 * (eval0 rbs).natAbs < 2 ^ L ∧ csdWeight (eval0 rbs) = k ∧ decode0 L (eval0 rbs) = rbs
  | 0, 0, _, hr => by
    simp only [validRevBlocks, Finset.mem_singleton] at hr; subst hr; simp [eval0, decode0]
  | 0, _ + 1, _, hr | 1, _ + 1, _, hr => by simp [validRevBlocks] at hr
  | 1, 0, _, hr => by
    simp only [validRevBlocks, Finset.mem_singleton] at hr; subst hr; simp [eval0, decode0]
  | L + 2, 0, _, hr => by
    simp only [validRevBlocks, Finset.mem_image] at hr; rcases hr with ⟨r, hr, rfl⟩
    obtain ⟨hb, hw, hd⟩ := eval0_validRevBlocks (L + 1) 0 hr
    exact ⟨by rw [eval0, pow_succ']; omega, by simpa [eval0] using hw,
      by rw [eval0, decode0_two_mul, hd]⟩
  | L + 2, k + 1, _, hr => by
    simp only [validRevBlocks, Finset.mem_union, Finset.mem_image] at hr
    rcases hr with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · obtain ⟨hb, hw, hd⟩ := eval0_validRevBlocks (L + 1) (k + 1) hr
      exact ⟨by rw [eval0, pow_succ']; omega, by simpa [eval0] using hw,
        by rw [eval0, decode0_two_mul, hd]⟩
    · obtain ⟨hb, hw, hd⟩ := eval0_validRevBlocks L k hr
      exact ⟨by rw [eval0, pow_succ', pow_succ']; omega,
        by rw [eval0, csdWeight_four_mul_add_one, hw], by rw [eval0, decode0_four_mul_add_one, hd]⟩
    · obtain ⟨hb, hw, hd⟩ := eval0_validRevBlocks L k hr
      exact ⟨by rw [eval0, pow_succ', pow_succ']; omega,
        by rw [eval0, csdWeight_four_mul_sub_one, hw], by rw [eval0, decode0_four_mul_sub_one, hd]⟩

private lemma decode0_spec : ∀ (L : ℕ) (z : ℤ), 3 * z.natAbs < 2 ^ L →
    decode0 L z ∈ validRevBlocks L (csdWeight z) ∧ eval0 (decode0 L z) = z
  | 0, z, hz => by have hz0 : z = 0 := (by omega); subst hz0; simp [decode0, validRevBlocks, eval0]
  | 1, z, hz => by have hz0 : z = 0 := (by omega); subst hz0; simp [decode0, validRevBlocks, eval0]
  | L + 2, z, hz => by
    by_cases hev : z % 2 = 0
    · obtain ⟨q, rfl⟩ : ∃ q, z = 2 * q := ⟨z / 2, by omega⟩
      obtain ⟨hm, he⟩ := decode0_spec (L + 1) q (by rw [pow_succ'] at hz; omega)
      rw [decode0_two_mul, csdWeight_two_mul, eval0, he]; refine ⟨?_, rfl⟩
      rcases hw : csdWeight q with _ | k <;> rw [hw] at hm
      · exact Finset.mem_image_of_mem _ hm
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm)
    · have hmod := two_pow_mod_three_ne_zero L
      by_cases hm4 : z % 4 = 1
      · obtain ⟨q, rfl⟩ : ∃ q, z = 4 * q + 1 := ⟨(z - 1) / 4, by omega⟩
        obtain ⟨hm, he⟩ := decode0_spec L q (by rw [pow_succ', pow_succ'] at hz; omega)
        rw [decode0_four_mul_add_one, csdWeight_four_mul_add_one, eval0, he]
        exact ⟨Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm)),
          rfl⟩
      · obtain ⟨q, rfl⟩ : ∃ q, z = 4 * q - 1 := ⟨(z + 1) / 4, by omega⟩
        obtain ⟨hm, he⟩ := decode0_spec L q (by rw [pow_succ', pow_succ'] at hz; omega)
        rw [decode0_four_mul_sub_one, csdWeight_four_mul_sub_one, eval0, he]
        exact ⟨Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm)),
          rfl⟩

private lemma csdWeight_two_pow_add_of_three_mul_lt :
    ∀ (L : ℕ) (z : ℤ), 3 * z.natAbs < 2 ^ L → csdWeight ((2 : ℤ) ^ L + z) = csdWeight z + 1
  | 0, z, hz => by have hz0 : z = 0 := (by omega); subst hz0; simp
  | 1, z, hz => by
    have hz0 : z = 0 := (by omega); subst hz0; simpa using csdWeight_two_pow 1
  | L + 2, z, hz => by
    by_cases hev : z % 2 = 0
    · obtain ⟨q, rfl⟩ : ∃ q, z = 2 * q := ⟨z / 2, by omega⟩
      rw [show (2 : ℤ) ^ (L + 2) + 2 * q = 2 * ((2 : ℤ) ^ (L + 1) + q) by rw [pow_succ']; ring,
        csdWeight_two_mul, csdWeight_two_mul,
        csdWeight_two_pow_add_of_three_mul_lt (L + 1) q (by rw [pow_succ'] at hz; omega)]
    · have hmod := two_pow_mod_three_ne_zero L
      by_cases hm4 : z % 4 = 1
      · obtain ⟨q, rfl⟩ : ∃ q, z = 4 * q + 1 := ⟨(z - 1) / 4, by omega⟩
        rw [show (2 : ℤ) ^ (L + 2) + (4 * q + 1) = 4 * ((2 : ℤ) ^ L + q) + 1 by
            rw [pow_succ', pow_succ']; ring,
          csdWeight_four_mul_add_one, csdWeight_four_mul_add_one,
          csdWeight_two_pow_add_of_three_mul_lt L q (by rw [pow_succ', pow_succ'] at hz; omega)]
      · obtain ⟨q, rfl⟩ : ∃ q, z = 4 * q - 1 := ⟨(z + 1) / 4, by omega⟩
        rw [show (2 : ℤ) ^ (L + 2) + (4 * q - 1) = 4 * ((2 : ℤ) ^ L + q) - 1 by
            rw [pow_succ', pow_succ']; ring,
          csdWeight_four_mul_sub_one, csdWeight_four_mul_sub_one,
          csdWeight_two_pow_add_of_three_mul_lt L q (by rw [pow_succ', pow_succ'] at hz; omega)]

private lemma two_mul_card_validRevBlocks_sign {L k : ℕ} (hk : 1 ≤ k) :
    2 * ((validRevBlocks L k).filter (fun rbs ↦ 0 < eval0 rbs)).card =
      (validRevBlocks L k).card ∧
    2 * ((validRevBlocks L k).filter (fun rbs ↦ eval0 rbs < 0)).card =
      (validRevBlocks L k).card := by
  set posS := (validRevBlocks L k).filter (fun rbs ↦ 0 < eval0 rbs)
  set negS := (validRevBlocks L k).filter (fun rbs ↦ eval0 rbs < 0)
  have hunion : validRevBlocks L k = posS ∪ negS := by
    ext rbs; simp only [posS, negS, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hm ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    have ⟨_, hw, _⟩ := eval0_validRevBlocks L k hm
    rcases lt_or_gt_of_ne (csdWeight_pos_iff.mp (by omega : 0 < csdWeight (eval0 rbs))) with h | h
    · exact Or.inr ⟨hm, h⟩
    · exact Or.inl ⟨hm, h⟩
  have hdisj : Disjoint posS negS := Finset.disjoint_left.mpr fun rbs hp hn ↦ by
    simp only [posS, negS, Finset.mem_filter] at hp hn; omega
  have hbij : posS.card = negS.card := by
    refine Finset.card_bij (fun rbs _ ↦ decode0 L (-eval0 rbs)) ?_ ?_ ?_
    · intro rbs hr; simp only [posS, negS, Finset.mem_filter] at hr ⊢
      obtain ⟨hb, hw, _⟩ := eval0_validRevBlocks L k hr.1
      obtain ⟨hm, he⟩ := decode0_spec L (-eval0 rbs) (by simpa using hb)
      rw [csdWeight_neg, hw] at hm; exact ⟨hm, by linarith [hr.2]⟩
    · intro r₁ h₁ r₂ h₂ heq
      simp only [posS, Finset.mem_filter] at h₁ h₂
      obtain ⟨hb₁, _, hd₁⟩ := eval0_validRevBlocks L k h₁.1
      obtain ⟨hb₂, _, hd₂⟩ := eval0_validRevBlocks L k h₂.1
      have he₁ := (decode0_spec L (-eval0 r₁) (by simpa using hb₁)).2
      have he₂ := (decode0_spec L (-eval0 r₂) (by simpa using hb₂)).2
      rw [← hd₁, show eval0 r₁ = eval0 r₂ by linarith [congrArg eval0 heq], hd₂]
    · intro rbs hr; simp only [posS, negS, Finset.mem_filter] at hr ⊢
      obtain ⟨hb, hw, hd⟩ := eval0_validRevBlocks L k hr.1
      obtain ⟨hm, he⟩ := decode0_spec L (-eval0 rbs) (by simpa using hb)
      rw [csdWeight_neg, hw] at hm
      exact ⟨decode0 L (-eval0 rbs), ⟨hm, by linarith [hr.2]⟩, by rw [he, neg_neg, hd]⟩
  have hsum : (validRevBlocks L k).card = posS.card + negS.card := by
    conv_lhs => rw [hunion]
    exact Finset.card_union_of_disjoint hdisj
  omega

/-- Exact doubled count of integers in `[1, 2 ^ n]` with CSD weight `i ≥ 2`. -/
theorem two_mul_card_csdWeight_eq_Icc {n i : ℕ} (hi : 2 ≤ i) :
    2 * ((Finset.Icc 1 (2 ^ n)).filter (fun m ↦ csdWeight (m : ℤ) = i)).card =
      (n + 1 - i).choose i * 2 ^ i + (n + 1 - i).choose (i - 1) * 2 ^ (i - 1) := by
  set S := (Finset.Icc 1 ((2 : ℤ) ^ n)).filter (fun m ↦ csdWeight m = i)
  set S₁ := S.filter (fun m ↦ 3 * m < (2 : ℤ) ^ (n + 1))
  set S₂ := S.filter (fun m ↦ (2 : ℤ) ^ (n + 1) < 3 * m)
  have hmod := int_two_pow_mod_three_ne_zero (n + 1)
  have hsplit : S.card = S₁.card + S₂.card := by
    have hu : S = S₁ ∪ S₂ := by
      ext m; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun hm ↦ ?_, fun h ↦ h.elim And.left And.left⟩
      by_cases hlt : 3 * m < (2 : ℤ) ^ (n + 1)
      · exact Or.inl ⟨hm, hlt⟩
      · exact Or.inr ⟨hm, by omega⟩
    conv_lhs => rw [hu]
    exact Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun m h₁ h₂ ↦ by
      simp only [S₁, S₂, Finset.mem_filter] at h₁ h₂; omega)
  have hcard₁ : S₁.card = ((validRevBlocks (n + 1) i).filter (fun rbs ↦ 0 < eval0 rbs)).card := by
    symm; refine Finset.card_bij (fun rbs _ ↦ eval0 rbs) ?_ ?_ ?_
    · intro rbs hr; simp only [Finset.mem_filter, S₁, S, Finset.mem_Icc] at hr ⊢
      obtain ⟨hb, hw, _⟩ := eval0_validRevBlocks (n + 1) i hr.1
      have hb_int : (3 : ℤ) * ((eval0 rbs).natAbs : ℤ) < (2 : ℤ) ^ (n + 1) := by exact_mod_cast hb
      rw [Int.natAbs_of_nonneg hr.2.le] at hb_int
      exact ⟨⟨⟨by omega, by rw [pow_succ'] at hb_int; omega⟩, hw⟩, hb_int⟩
    · intro r₁ h₁ r₂ h₂ heq; simp only [Finset.mem_filter] at h₁ h₂
      rw [← (eval0_validRevBlocks (n + 1) i h₁.1).2.2, heq,
        (eval0_validRevBlocks (n + 1) i h₂.1).2.2]
    · intro m hm; simp only [S₁, S, Finset.mem_filter, Finset.mem_Icc] at hm
      obtain ⟨⟨⟨hm1, _⟩, hwm⟩, h3m⟩ := hm
      have h3m_nat : 3 * m.natAbs < 2 ^ (n + 1) := by
        have h' : (3 : ℤ) * (m.natAbs : ℤ) < (2 : ℤ) ^ (n + 1) := by
          rwa [Int.natAbs_of_nonneg (by omega)]
        exact_mod_cast h'
      obtain ⟨hmem, hev⟩ := decode0_spec (n + 1) m h3m_nat
      rw [hwm] at hmem
      exact ⟨decode0 (n + 1) m, Finset.mem_filter.mpr ⟨hmem, by linarith⟩, hev⟩
  have hcard₂ :
      S₂.card = ((validRevBlocks n (i - 1)).filter (fun rbs ↦ eval0 rbs < 0)).card := by
    symm; refine Finset.card_bij (fun rbs _ ↦ (2 : ℤ) ^ n + eval0 rbs) ?_ ?_ ?_
    · intro rbs hr; simp only [Finset.mem_filter, S₂, S, Finset.mem_Icc] at hr ⊢
      obtain ⟨hb, hw, _⟩ := eval0_validRevBlocks n (i - 1) hr.1
      have hb_int : (3 : ℤ) * ((eval0 rbs).natAbs : ℤ) < (2 : ℤ) ^ n := by exact_mod_cast hb
      have hneg_abs : ((eval0 rbs).natAbs : ℤ) = -eval0 rbs := by omega
      rw [hneg_abs] at hb_int
      refine ⟨⟨⟨by linarith, by linarith [hr.2]⟩, ?_⟩, by rw [pow_succ']; linarith⟩
      rw [csdWeight_two_pow_add_of_three_mul_lt n _ hb, hw]; omega
    · intro r₁ h₁ r₂ h₂ heq; simp only [Finset.mem_filter] at h₁ h₂
      rw [← (eval0_validRevBlocks n (i - 1) h₁.1).2.2, show eval0 r₁ = eval0 r₂ by linarith,
        (eval0_validRevBlocks n (i - 1) h₂.1).2.2]
    · intro m hm; simp only [S₂, S, Finset.mem_filter, Finset.mem_Icc] at hm
      obtain ⟨⟨⟨hm1, hmn⟩, hwm⟩, h3m⟩ := hm
      have hm_ne : m ≠ (2 : ℤ) ^ n := fun heq ↦ by rw [heq, csdWeight_two_pow] at hwm; omega
      set z : ℤ := m - (2 : ℤ) ^ n
      have hzb : 3 * z.natAbs < 2 ^ n := by
        have h' : (3 : ℤ) * (z.natAbs : ℤ) < (2 : ℤ) ^ n := by
          rw [show (z.natAbs : ℤ) = (2 : ℤ) ^ n - m by omega]; rw [pow_succ'] at h3m; linarith
        exact_mod_cast h'
      have hzw : csdWeight z = i - 1 := by
        have hadd := csdWeight_two_pow_add_of_three_mul_lt n z hzb
        rw [show (2 : ℤ) ^ n + z = m by omega, hwm] at hadd; omega
      obtain ⟨hmem, hev⟩ := decode0_spec n z hzb; rw [hzw] at hmem
      exact ⟨decode0 n z, Finset.mem_filter.mpr ⟨hmem, by omega⟩, by linarith⟩
  have hpos := (two_mul_card_validRevBlocks_sign (L := n + 1) (k := i) (by omega)).1
  have hneg := (two_mul_card_validRevBlocks_sign (L := n) (k := i - 1) (by omega)).2
  rw [hsplit, Nat.mul_add, hcard₁, hcard₂, hpos, hneg, card_validRevBlocks, card_validRevBlocks,
    show n - (i - 1) = n + 1 - i by omega]

/-- Exact real-valued count of integers in `[0, 2 ^ n]` with CSD weight strictly less than `r`
for `2 ≤ r`. -/
theorem card_csdWeight_lt_Icc_real {n r : ℕ} (hr : 2 ≤ r) :
    (((Finset.Icc 0 (2 ^ n)).filter (fun m ↦ csdWeight (m : ℤ) < r)).card : ℝ) =
      (n : ℝ) + 2 + (1 / 2 : ℝ) * ∑ i ∈ Finset.Icc 2 (r - 1),
        (((n + 1 - i).choose i : ℝ) * (2 : ℝ) ^ i +
          ((n + 1 - i).choose (i - 1) : ℝ) * (2 : ℝ) ^ (i - 1)) := by
  have h0 : (Finset.Icc 0 ((2 : ℤ) ^ n)).filter (fun m ↦ csdWeight m < r) =
      insert 0 ((Finset.Icc 1 ((2 : ℤ) ^ n)).filter (fun m ↦ csdWeight m < r)) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
    by_cases hm0 : m = 0
    · subst hm0; have hp : (0 : ℤ) ≤ (2 : ℤ) ^ n := by positivity
      simp [hp, show 0 < r by omega]
    · simp only [hm0, false_or]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨by omega, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨by omega, h2⟩, h3⟩⟩
  have h0_notMem : (0 : ℤ) ∉ (Finset.Icc 1 ((2 : ℤ) ^ n)).filter (fun m ↦ csdWeight m < r) := by
    simp
  have hfib : ((Finset.Icc 1 ((2 : ℤ) ^ n)).filter (fun m ↦ csdWeight m < r)).card =
      ∑ i ∈ Finset.Icc 1 (r - 1),
        ((Finset.Icc 1 ((2 : ℤ) ^ n)).filter (fun m ↦ csdWeight m = i)).card := by
    rw [← Finset.card_biUnion (fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun m h₁ h₂ ↦ by
      simp only [Finset.mem_filter] at h₁ h₂; exact hij (h₁.2.symm.trans h₂.2))]
    congr 1; ext m; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Icc]
    refine ⟨fun ⟨⟨hm1, hmn⟩, hlt⟩ ↦ ⟨csdWeight m, ⟨?_, by omega⟩, ⟨hm1, hmn⟩, rfl⟩,
      fun ⟨i, ⟨_, hi2⟩, ⟨hm1, hmn⟩, hw⟩ ↦ ⟨⟨hm1, hmn⟩, by omega⟩⟩
    exact Nat.succ_le_of_lt (csdWeight_pos_iff.mpr (by omega))
  have hicc : Finset.Icc 1 (r - 1) = insert 1 (Finset.Icc 2 (r - 1)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [h0, Finset.card_insert_of_notMem h0_notMem, hfib, hicc, Finset.sum_insert (by simp),
    card_csdWeight_one_Icc]
  push_cast
  have hsum_eq : ∑ x ∈ Finset.Icc 2 (r - 1),
        (((Finset.Icc 1 ((2 : ℤ) ^ n)).filter (fun m ↦ csdWeight m = x)).card : ℝ) =
      (1 / 2 : ℝ) * ∑ i ∈ Finset.Icc 2 (r - 1),
        (((n + 1 - i).choose i : ℝ) * (2 : ℝ) ^ i +
          ((n + 1 - i).choose (i - 1) : ℝ) * (2 : ℝ) ^ (i - 1)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have h2 : (2 : ℝ) *
        (((Finset.Icc 1 ((2 : ℤ) ^ n)).filter (fun m ↦ csdWeight m = i)).card : ℝ) =
        ((n + 1 - i).choose i : ℝ) * (2 : ℝ) ^ i +
          ((n + 1 - i).choose (i - 1) : ℝ) * (2 : ℝ) ^ (i - 1) := by
      exact_mod_cast two_mul_card_csdWeight_eq_Icc (n := n) (Finset.mem_Icc.mp hi).1
    linarith
  rw [hsum_eq]; ring

private lemma card_filter_Icc_nat_eq_int (a b : ℕ) (P : ℤ → Prop) [DecidablePred P] :
    ((Finset.Icc a b).filter (fun m : ℕ ↦ P (m : ℤ))).card =
      ((Finset.Icc (a : ℤ) (b : ℤ)).filter P).card := by
  refine Finset.card_bij (fun m _ ↦ (m : ℤ)) ?_ (fun _ _ _ _ h ↦ Nat.cast_injective h) ?_
  · intro m hm; simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
    exact ⟨⟨by exact_mod_cast hm.1.1, by exact_mod_cast hm.1.2⟩, hm.2⟩
  · intro z hz; simp only [Finset.mem_filter, Finset.mem_Icc] at hz
    have hz0 : 0 ≤ z := le_trans (by positivity) hz.1.1
    refine ⟨z.toNat, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, ?_⟩
    · simpa [Int.toNat_of_nonneg hz0] using hz.2
    · exact Int.toNat_of_nonneg hz0

/-- Natural-number interval variant of `card_csdWeight_one_Icc`. -/
theorem card_csdWeight_one_Icc_nat (n : ℕ) :
    ((Finset.Icc 1 (2 ^ n)).filter (fun m : ℕ ↦ csdWeight (m : ℤ) = 1)).card = n + 1 := by
  rw [card_filter_Icc_nat_eq_int 1 (2 ^ n) (fun z ↦ csdWeight z = 1), Nat.cast_one, Nat.cast_pow,
    Nat.cast_ofNat]
  exact card_csdWeight_one_Icc n

/-- Natural-number interval variant of `two_mul_card_csdWeight_eq_Icc`. -/
theorem two_mul_card_csdWeight_eq_Icc_nat {n i : ℕ} (hi : 2 ≤ i) :
    2 * ((Finset.Icc 1 (2 ^ n)).filter (fun m : ℕ ↦ csdWeight (m : ℤ) = i)).card =
      (n + 1 - i).choose i * 2 ^ i + (n + 1 - i).choose (i - 1) * 2 ^ (i - 1) := by
  rw [card_filter_Icc_nat_eq_int 1 (2 ^ n) (fun z ↦ csdWeight z = i), Nat.cast_one, Nat.cast_pow,
    Nat.cast_ofNat]
  exact two_mul_card_csdWeight_eq_Icc hi

/-- Natural-number interval variant of `card_csdWeight_lt_Icc_real`. -/
theorem card_csdWeight_lt_Icc_nat_real {n r : ℕ} (hr : 2 ≤ r) :
    (((Finset.Icc 0 (2 ^ n)).filter (fun m : ℕ ↦ csdWeight (m : ℤ) < r)).card : ℝ) =
      (n : ℝ) + 2 + (1 / 2 : ℝ) * ∑ i ∈ Finset.Icc 2 (r - 1),
        (((n + 1 - i).choose i : ℝ) * (2 : ℝ) ^ i +
          ((n + 1 - i).choose (i - 1) : ℝ) * (2 : ℝ) ^ (i - 1)) := by
  rw [card_filter_Icc_nat_eq_int 0 (2 ^ n) (fun z ↦ csdWeight z < r), Nat.cast_zero, Nat.cast_pow,
    Nat.cast_ofNat]
  exact card_csdWeight_lt_Icc_real hr

end Papers.arxiv_2305_05632

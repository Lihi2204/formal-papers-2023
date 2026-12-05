module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Ellis, Jason Shi, Thotsaporn Aek
   Thanatipanonda, Andrew Tu, "Two Games on Arithmetic Functions: SALIQUANT and NONTOTIENT",
   arXiv:2309.01231v1, https://arxiv.org/abs/2309.01231. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01231.Defs
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Cast.Order

import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# General Bounds and Special Families for SALIQUANT

This module develops the general Sprague–Grundy bounds, divisibility constraints, and exact
evaluations for special families of positions in **SALIQUANT** under standard Lean axioms.

1. **Odd positions and uniform upper bound**:
   - Every odd position `n` satisfies `saliquantSG n = (n - 1) / 2` (`saliquantSG_of_odd`).
   - Every positive position `n ≥ 1` satisfies `2 * saliquantSG n < n` (`two_mul_saliquantSG_lt`),
     and every even position `n ≥ 2` satisfies `2 * saliquantSG n + 2 ≤ n`.
   - Strengthened upper bounds when `3 ∣ n` (`saliquantSG (2 * n) ≤ n - 2`, sharp at `n = 15`)
     and when `5 ∣ n` (`saliquantSG (4 * n) ≤ 2 * n - 3`).
2. **Smallest-prime-divisor monotonicity and uniform lower bound**:
   - If `n ≥ 2`, then `saliquantSG (n - n / n.minFac) ≤ saliquantSG n` (`saliquantSG_minFac_le`),
     and in particular `saliquantSG n ≤ saliquantSG (2 * n)` (`saliquantSG_le_two_mul`).
   - Every `n` satisfies `n ≤ 4 * saliquantSG n + 2` (`le_four_mul_saliquantSG_add_two`), i.e.
     `((n : ℚ) - 2) / 4 ≤ saliquantSG n`.
3. **Divisibility criterion and positions of the form `2p`, `2pq`, `(2a+1)2^b`, `2(2^b - 1)`**:
   - If `saliquantSG (2 * n) + k = n`, then `2 * k - 1 ∣ n` (`dvd_of_saliquantSG_two_mul_add`).
   - Consequences for `2 * p` and `2 * (p * q)` with odd primes `p, q`, exact determination for
     primes `p ≥ 5` in terms of `saliquantSG (p + 1)`, the case `p ≡ 5 [MOD 6]`, and infinitely
     many positions attaining `saliquantSG n = (n - 2) / 4`.
   - Exact formula `saliquantSG ((2 * a + 1) * 2 ^ b) = (2 * a + 1) * 2 ^ (b - 1) - a - 1` for
     `a ∈ {0, 1, 2, 4}` and `b ≥ 1`, powers of `2`, infinitely many even positions attaining
     `saliquantSG n = (n - 2) / 2`, the two-value restriction for `21 * 2 ^ b`, and twice Mersenne
     numbers `2 * (2 ^ b - 1)`.

## Main declarations

- `saliquantSG_two_mul_add_one`, `saliquantSG_of_odd`, `two_mul_saliquantSG_lt`,
  `saliquantSG_lt_div_two`, `two_mul_saliquantSG_add_two_le_of_even`
- `saliquantSG_two_mul_le_of_three_dvd`, `saliquantSG_four_mul_le_of_five_dvd`,
  `saliquantSG_two_mul_15`
- `saliquantSG_minFac_le`, `saliquantSG_le_two_mul`, `le_four_mul_saliquantSG_add_two`,
  `sub_two_div_four_le_saliquantSG`
- `dvd_of_saliquantSG_two_mul_add`, `dvd_of_saliquantSG_two_mul_eq_sub`
- `saliquantSG_two_mul_prime`, `saliquantSG_two_mul_prime_mul_prime`,
  `eq_add_one_of_adj_two_mul_prime_of_saliquantSG`, `saliquantSG_two_mul_prime_of_add_one_eq`,
  `saliquantSG_two_mul_prime_of_add_one_ne`, `saliquantSG_two_mul_prime_of_mod_six`,
  `infinite_saliquantSG_eq_sub_two_div_four`
- `saliquantSG_odd_mul_two_pow_small`, `saliquantSG_two_pow`,
  `infinite_even_saliquantSG_eq_sub_two_div_two`, `saliquantSG_21_mul_two_pow`
- `lt_saliquantSG_two_mul_two_pow_sub_one`, `saliquantSG_two_mul_mersenne_prime`

## Source correspondence

- `Games_Crew.tex` (Section on SALIQUANT):
  - Odd values and uniform upper bound: `saliquantSG_two_mul_add_one`, `saliquantSG_of_odd`,
    `two_mul_saliquantSG_lt`, `saliquantSG_lt_div_two`.
  - Divisibility by `3` and `5` upper bounds: `saliquantSG_two_mul_le_of_three_dvd`,
    `saliquantSG_four_mul_le_of_five_dvd`, `saliquantSG_two_mul_15`.
  - Smallest prime factor lower bound and `n/4` lower bound: `saliquantSG_minFac_le`,
    `saliquantSG_le_two_mul`, `le_four_mul_saliquantSG_add_two`, `sub_two_div_four_le_saliquantSG`.
  - Divisibility lemma and `2p`/`2pq` corollaries: `dvd_of_saliquantSG_two_mul_add`,
    `dvd_of_saliquantSG_two_mul_eq_sub`, `saliquantSG_two_mul_prime`,
    `saliquantSG_two_mul_prime_mul_prime`.
  - Refinement for `2p` (`p ≥ 5`), `p ≡ 5 [MOD 6]`, and infinite lower-bound attainment:
    `eq_add_one_of_adj_two_mul_prime_of_saliquantSG`, `saliquantSG_two_mul_prime_of_add_one_eq`,
    `saliquantSG_two_mul_prime_of_add_one_ne`, `saliquantSG_two_mul_prime_of_mod_six`,
    `infinite_saliquantSG_eq_sub_two_div_four`.
  - Small odd parts `1, 3, 5, 9`, powers of `2`, `21 * 2^b`, and `2(2^b - 1)`:
    `saliquantSG_odd_mul_two_pow_small`, `saliquantSG_two_pow`,
    `infinite_even_saliquantSG_eq_sub_two_div_two`, `saliquantSG_21_mul_two_pow`,
    `lt_saliquantSG_two_mul_two_pow_sub_one`, `saliquantSG_two_mul_mersenne_prime`.
-/

public section

namespace Papers.arxiv_2309_01231

/-! ### 1. Odd Positions and Uniform Upper Bound -/

private lemma saliquantSG_upper_and_odd :
    ∀ n : ℕ, (1 ≤ n → 2 * saliquantSG n < n) ∧ (Odd n → saliquantSG n = (n - 1) / 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hupper : 1 ≤ n → 2 * saliquantSG n < n := by
      intro hn
      rcases Nat.even_or_odd n with he | ho
      · obtain ⟨k, rfl⟩ := he
        have hk : 1 ≤ k := by omega
        have hlt : saliquantSG (k + k) ≤ k - 1 := by
          refine saliquantSG_le_of_forall_lt fun x hx ↦ ?_
          rw [saliquantNatDigraph_adj_iff] at hx
          obtain ⟨hx1, hxn, hdvd⟩ := hx
          have hxle : x ≤ k + k - 2 := by
            by_contra! hgt
            have hxeq : x = k + k - 1 := by omega
            have hsub : k + k - x = 1 := by omega
            rw [hsub] at hdvd
            exact hdvd (one_dvd _)
          have ihx := (ih x hxn).1 hx1
          omega
        omega
      · obtain ⟨k, rfl⟩ := ho
        have hlt : saliquantSG (2 * k + 1) ≤ k := by
          refine saliquantSG_le_of_forall_lt fun x hx ↦ ?_
          rw [saliquantNatDigraph_adj_iff] at hx
          obtain ⟨hx1, hxn, _⟩ := hx
          have ihx := (ih x hxn).1 hx1
          omega
        omega
    refine ⟨hupper, fun ho ↦ ?_⟩
    obtain ⟨k, rfl⟩ := ho
    have hle : saliquantSG (2 * k + 1) ≤ k := by
      have := hupper (by omega)
      omega
    have hge : k ≤ saliquantSG (2 * k + 1) := by
      refine le_saliquantSG_of_forall fun b hb ↦ ?_
      refine ⟨2 * b + 1, ?_, ?_⟩
      · rw [saliquantNatDigraph_adj_iff]
        refine ⟨by omega, by omega, fun hdvd ↦ ?_⟩
        have h2 : 2 ∣ 2 * k + 1 - (2 * b + 1) := ⟨k - b, by omega⟩
        have h2dvd := dvd_trans h2 hdvd
        omega
      · have ihb := (ih (2 * b + 1) (by omega)).2 ⟨b, rfl⟩
        omega
    omega

/-- For any `k : ℕ`, `saliquantSG (2 * k + 1) = k`. -/
theorem saliquantSG_two_mul_add_one (k : ℕ) : saliquantSG (2 * k + 1) = k := by
  have := (saliquantSG_upper_and_odd (2 * k + 1)).2 ⟨k, rfl⟩
  omega

/-- Every odd natural number `n` has Sprague–Grundy value `(n - 1) / 2`. -/
theorem saliquantSG_of_odd {n : ℕ} (hn : Odd n) : saliquantSG n = (n - 1) / 2 :=
  (saliquantSG_upper_and_odd n).2 hn

/-- Every positive integer `n ≥ 1` satisfies `2 * saliquantSG n < n`. -/
theorem two_mul_saliquantSG_lt {n : ℕ} (hn : 1 ≤ n) : 2 * saliquantSG n < n :=
  (saliquantSG_upper_and_odd n).1 hn

/-- Rational form of the uniform upper bound: `(saliquantSG n : ℚ) < (n : ℚ) / 2` for `n ≥ 1`. -/
theorem saliquantSG_lt_div_two {n : ℕ} (hn : 1 ≤ n) : (saliquantSG n : ℚ) < (n : ℚ) / 2 := by
  have h : 2 * saliquantSG n < n := two_mul_saliquantSG_lt hn
  have hq : ((2 * saliquantSG n : ℕ) : ℚ) < (n : ℚ) := Nat.cast_lt.mpr h
  push_cast at hq
  linarith

/-- For every even integer `n ≥ 2`, `2 * saliquantSG n + 2 ≤ n`. -/
theorem two_mul_saliquantSG_add_two_le_of_even {n : ℕ} (hn : 2 ≤ n) (he : Even n) :
    2 * saliquantSG n + 2 ≤ n := by
  have hlt := two_mul_saliquantSG_lt (by omega : 1 ≤ n)
  obtain ⟨k, rfl⟩ := he
  omega

/-- For every `k ≥ 1`, `saliquantSG (2 * k) ≤ k - 1`. -/
theorem saliquantSG_two_mul_le {k : ℕ} (hk : 1 ≤ k) : saliquantSG (2 * k) ≤ k - 1 := by
  have hlt := two_mul_saliquantSG_lt (by omega : 1 ≤ 2 * k)
  omega

/-! ### 2. Divisibility-Based Upper Bounds -/

/-- If `n ≥ 1` is divisible by `3`, then `saliquantSG (2 * n) ≤ n - 2`. -/
theorem saliquantSG_two_mul_le_of_three_dvd {n : ℕ} (hn : 1 ≤ n) (h3 : 3 ∣ n) :
    saliquantSG (2 * n) ≤ n - 2 := by
  refine saliquantSG_le_of_forall_lt fun x hx ↦ ?_
  rw [saliquantNatDigraph_adj_iff] at hx
  obtain ⟨hx1, hxn, hdvd⟩ := hx
  have h1 : ¬ (2 * n - x = 1) := fun h ↦ hdvd (by rw [h]; exact one_dvd _)
  have h2 : ¬ (2 * n - x = 2) := fun h ↦ hdvd (by rw [h]; exact dvd_mul_right 2 n)
  have h3' : ¬ (2 * n - x = 3) := fun h ↦ hdvd (by rw [h]; exact dvd_mul_of_dvd_right h3 2)
  have hxle : x ≤ 2 * n - 4 := by omega
  have hlt := two_mul_saliquantSG_lt hx1
  omega

/-- If `n ≥ 1` is divisible by `5`, then `saliquantSG (4 * n) ≤ 2 * n - 3`. -/
theorem saliquantSG_four_mul_le_of_five_dvd {n : ℕ} (hn : 1 ≤ n) (h5 : 5 ∣ n) :
    saliquantSG (4 * n) ≤ 2 * n - 3 := by
  refine saliquantSG_le_of_forall_ne fun x hx ↦ ?_
  rw [saliquantNatDigraph_adj_iff] at hx
  obtain ⟨hx1, hxn, hdvd⟩ := hx
  have hn5 : 5 ≤ n := Nat.le_of_dvd hn h5
  have h1 : ¬ (4 * n - x = 1) := fun h ↦ hdvd (by rw [h]; exact one_dvd _)
  have h2 : ¬ (4 * n - x = 2) := fun h ↦ hdvd (by rw [h]; exact ⟨2 * n, by ring⟩)
  have h4 : ¬ (4 * n - x = 4) := fun h ↦ hdvd (by rw [h]; exact dvd_mul_right 4 n)
  have h5' : ¬ (4 * n - x = 5) := fun h ↦ hdvd (by rw [h]; exact dvd_mul_of_dvd_right h5 4)
  by_cases hx3 : 4 * n - x = 3
  · have hxeq : x = 2 * (2 * n - 2) + 1 := by omega
    rw [hxeq, saliquantSG_two_mul_add_one]
    omega
  · have hxle : x ≤ 4 * n - 6 := by omega
    have hlt := two_mul_saliquantSG_lt hx1
    omega

/-- Sharpness of `saliquantSG_two_mul_le_of_three_dvd` at `n = 15`:
`saliquantSG (2 * 15) = 15 - 2`. -/
theorem saliquantSG_two_mul_15 : saliquantSG (2 * 15) = 15 - 2 :=
  saliquantSG_30

/-! ### 3. Smallest Prime Factor Monotonicity and Uniform Lower Bound -/

/-- If `n ≥ 2` and `p = n.minFac`, then `saliquantSG (n - n / p) ≤ saliquantSG n`. -/
theorem saliquantSG_minFac_le {n : ℕ} (hn : 2 ≤ n) :
    saliquantSG (n - n / n.minFac) ≤ saliquantSG n := by
  refine saliquantSG_mono_options fun x hx ↦ ?_
  rw [saliquantNatDigraph_adj_iff] at hx ⊢
  obtain ⟨hx1, hxm, hdvd⟩ := hx
  have hp_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hp_pos : 0 < n.minFac := hp_prime.pos
  have hp_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hm_le : n - n / n.minFac < n := by
    have : 0 < n / n.minFac := Nat.div_pos (Nat.le_of_dvd (by omega) hp_dvd) hp_pos
    omega
  refine ⟨hx1, by omega, fun hkn ↦ ?_⟩
  obtain ⟨q, hq⟩ := hkn
  have hq2 : 2 ≤ q := by
    by_contra! hq1
    rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl <;> omega
  have hq_dvd_n : q ∣ n := Dvd.intro_left (n - x) hq.symm
  have hp_le_q : n.minFac ≤ q := Nat.minFac_le_of_dvd hq2 hq_dvd_n
  have hk_gt : n / n.minFac < n - x := by omega
  have hmul_gt : n / n.minFac * n.minFac < (n - x) * n.minFac :=
    Nat.mul_lt_mul_of_pos_right hk_gt hp_pos
  rw [Nat.div_mul_cancel hp_dvd] at hmul_gt
  have hmul_le : (n - x) * n.minFac ≤ (n - x) * q := Nat.mul_le_mul_left (n - x) hp_le_q
  omega

/-- Equivalent product form of `saliquantSG_minFac_le`:
`saliquantSG ((n.minFac - 1) * (n / n.minFac)) ≤ saliquantSG n` for `n ≥ 2`. -/
theorem saliquantSG_mul_pred_minFac_le {n : ℕ} (hn : 2 ≤ n) :
    saliquantSG ((n.minFac - 1) * (n / n.minFac)) ≤ saliquantSG n := by
  have hp_pos : 0 < n.minFac := (Nat.minFac_prime (by omega)).pos
  have hp_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have h_eq : (n.minFac - 1) * (n / n.minFac) = n - n / n.minFac := by
    rw [Nat.sub_mul, one_mul, Nat.mul_div_cancel' hp_dvd]
  rw [h_eq]
  exact saliquantSG_minFac_le hn

/-- For every positive integer `n ≥ 1`, `saliquantSG n ≤ saliquantSG (2 * n)`. -/
theorem saliquantSG_le_two_mul {n : ℕ} (hn : 1 ≤ n) : saliquantSG n ≤ saliquantSG (2 * n) := by
  have h2n : 2 ≤ 2 * n := by omega
  have hmin : (2 * n).minFac = 2 := by
    refine le_antisymm ?_ (Nat.minFac_prime (by omega)).two_le
    exact Nat.minFac_le_of_dvd (by decide) (dvd_mul_right 2 n)
  have h := saliquantSG_minFac_le h2n
  rw [hmin, Nat.mul_div_right _ (by decide), show 2 * n - n = n from by omega] at h
  exact h

private lemma odd_dvd_two_pow_mul_iff {m k d : ℕ} (hd : Odd d) :
    d ∣ 2 ^ m * k ↔ d ∣ k := by
  have hcop : Nat.Coprime d (2 ^ m) := hd.coprime_two_right.pow_right m
  exact hcop.dvd_mul_left

/-- Uniform lower bound: for every `n : ℕ`, `n ≤ 4 * saliquantSG n + 2`. -/
theorem le_four_mul_saliquantSG_add_two (n : ℕ) : n ≤ 4 * saliquantSG n + 2 := by
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
  · decide
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨t, ht⟩ := he
    have hn2 : n = 2 * t := by omega
    rcases Nat.even_or_odd t with het | hot
    · have h4 : 4 ∣ n := by
        obtain ⟨u, rfl⟩ := het
        exact ⟨u, by omega⟩
      have hne0 : n ≠ 0 := by omega
      let m := n.factorization 2
      let k := n / 2 ^ m
      have hpow_dvd : 2 ^ m ∣ n := Nat.ordProj_dvd n 2
      have hnk : n = 2 ^ m * k := (Nat.mul_div_cancel' hpow_dvd).symm
      have hk_odd : Odd k := Nat.odd_iff.mpr (Nat.mod_two_ne_zero.mp fun h2k ↦ by
        have h2dvd : 2 ∣ k := Nat.dvd_of_mod_eq_zero h2k
        exact Nat.not_dvd_ordCompl Nat.prime_two hne0 h2dvd)
      have hm2 : 2 ≤ m := by
        have h22 : 2 ^ 2 ∣ n := h4
        exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne0).mp h22
      have hk_pos : 1 ≤ k := hk_odd.pos
      have hk4 : 4 * k ≤ n := by
        calc 4 * k = 2 ^ 2 * k := by norm_num
          _ ≤ 2 ^ m * k := Nat.mul_le_mul_right k (Nat.pow_le_pow_right (by decide) hm2)
          _ = n := hnk.symm
      have h_even_diff : Even (n - k - 1) := by
        have hneven : Even n := ⟨t, ht⟩
        obtain ⟨a, ha⟩ := hk_odd
        obtain ⟨b, hb⟩ := hneven
        exact ⟨b - a - 1, by omega⟩
      have h_ge : (n - k - 1) / 2 ≤ saliquantSG n := by
        refine le_saliquantSG_of_forall fun b hb ↦ ?_
        refine ⟨2 * b + 1, ?_, saliquantSG_two_mul_add_one b⟩
        rw [saliquantNatDigraph_adj_iff]
        have hb_le : 2 * b + 1 ≤ n - k - 2 := by
          obtain ⟨q, hq⟩ := h_even_diff
          omega
        refine ⟨by omega, by omega, fun hdvd ↦ ?_⟩
        have hdiff_odd : Odd (n - (2 * b + 1)) := by
          obtain ⟨q, hq⟩ := (⟨t, ht⟩ : Even n)
          exact ⟨q - b - 1, by omega⟩
        have hdvd' : n - (2 * b + 1) ∣ 2 ^ m * k := by
          simpa only [hnk] using hdvd
        have hdvd_k : n - (2 * b + 1) ∣ k := (odd_dvd_two_pow_mul_iff hdiff_odd).mp hdvd'
        have hle_k : n - (2 * b + 1) ≤ k := Nat.le_of_dvd hk_pos hdvd_k
        omega
      have hn4 : 4 ≤ n := by omega
      omega
    · have ht_pos : 1 ≤ t := hot.pos
      have h1 := saliquantSG_le_two_mul ht_pos
      have h2 := saliquantSG_of_odd hot
      obtain ⟨r, hr⟩ := hot
      rw [← hn2] at h1
      omega
  · have h := saliquantSG_of_odd ho
    omega

/-- Rational form of the uniform lower bound: `((n : ℚ) - 2) / 4 ≤ saliquantSG n`. -/
theorem sub_two_div_four_le_saliquantSG (n : ℕ) : ((n : ℚ) - 2) / 4 ≤ saliquantSG n := by
  have h := le_four_mul_saliquantSG_add_two n
  have hq : (n : ℚ) ≤ ((4 * saliquantSG n + 2 : ℕ) : ℚ) := Nat.cast_le.mpr h
  push_cast at hq
  linarith

/-! ### 4. Divisibility Lemma and Prime / Semiprime Doublings -/

/-- If `n ≥ 1` and `saliquantSG (2 * n) + k = n`, then `2 * k - 1 ∣ n`. -/
theorem dvd_of_saliquantSG_two_mul_add {n k : ℕ} (hn : 1 ≤ n)
    (h : saliquantSG (2 * n) + k = n) : 2 * k - 1 ∣ n := by
  have hlt := two_mul_saliquantSG_lt (by omega : 1 ≤ 2 * n)
  have hk1 : 1 ≤ k := by omega
  have hkn : k ≤ n := by omega
  have h2k_le : 2 * k - 1 ≤ 2 * n := by omega
  have hsg : saliquantSG (2 * n - (2 * k - 1)) = saliquantSG (2 * n) := by
    have hsub : 2 * n - (2 * k - 1) = 2 * (n - k) + 1 := by omega
    rw [hsub, saliquantSG_two_mul_add_one]
    omega
  have hdvd2 : 2 * k - 1 ∣ 2 * n := by
    by_contra hnot
    exact saliquantSG_ne_of_not_dvd (by omega) h2k_le hnot hsg
  have hcop : Nat.Coprime (2 * k - 1) 2 := by
    have hodd : Odd (2 * k - 1) := ⟨k - 1, by omega⟩
    exact hodd.coprime_two_right
  exact hcop.dvd_of_dvd_mul_left hdvd2

/-- Subtraction form of the divisibility lemma: if `n ≥ 1`, `k ≤ n`, and
`saliquantSG (2 * n) = n - k`, then `2 * k - 1 ∣ n`. -/
theorem dvd_of_saliquantSG_two_mul_eq_sub {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n)
    (h : saliquantSG (2 * n) = n - k) : 2 * k - 1 ∣ n :=
  dvd_of_saliquantSG_two_mul_add hn (by omega)

/-- For an odd prime `p`, `saliquantSG (2 * p)` is either `p - 1` or `(p - 1) / 2`. -/
theorem saliquantSG_two_mul_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    saliquantSG (2 * p) = p - 1 ∨ saliquantSG (2 * p) = (p - 1) / 2 := by
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hlt := two_mul_saliquantSG_lt (by omega : 1 ≤ 2 * p)
  set s := saliquantSG (2 * p)
  set k := p - s
  have hsum : s + k = p := by omega
  have hdvd : 2 * k - 1 ∣ p := dvd_of_saliquantSG_two_mul_add hp.pos hsum
  rcases hp.eq_one_or_self_of_dvd (2 * k - 1) hdvd with h1 | hp_eq
  · left
    omega
  · right
    have hk_eq : 2 * k = p + 1 := by omega
    have hs_eq : 2 * s = p - 1 := by omega
    omega

/-- For odd primes `p, q`, `saliquantSG (2 * (p * q))` is one of `p * q - 1`,
`p * q - (p + 1) / 2`, `p * q - (q + 1) / 2`, or `(p * q - 1) / 2`. -/
theorem saliquantSG_two_mul_prime_mul_prime {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : q.Prime) (hq2 : q ≠ 2) :
    saliquantSG (2 * (p * q)) = p * q - 1 ∨
      saliquantSG (2 * (p * q)) = p * q - (p + 1) / 2 ∨
      saliquantSG (2 * (p * q)) = p * q - (q + 1) / 2 ∨
      saliquantSG (2 * (p * q)) = (p * q - 1) / 2 := by
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hq_odd : Odd q := hq.odd_of_ne_two hq2
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hpq_pos : 1 ≤ p * q := Nat.mul_pos hp.pos hq.pos
  have hlt := two_mul_saliquantSG_lt (by omega : 1 ≤ 2 * (p * q))
  set s := saliquantSG (2 * (p * q))
  set k := p * q - s
  have hsum : s + k = p * q := by omega
  have hdvd : 2 * k - 1 ∣ p * q := dvd_of_saliquantSG_two_mul_add hpq_pos hsum
  obtain ⟨a, b, ha, hb, hab⟩ := Nat.dvd_mul.mp hdvd
  rcases hp.eq_one_or_self_of_dvd a ha with ha1 | hap <;>
    rcases hq.eq_one_or_self_of_dvd b hb with hb1 | hbq
  · left
    rw [ha1, hb1] at hab
    omega
  · right; right; left
    rw [ha1, hbq, one_mul] at hab
    have h2k : 2 * k = q + 1 := by omega
    obtain ⟨m, hm⟩ := hq_odd
    have hk_eq : k = (q + 1) / 2 := by omega
    omega
  · right; left
    rw [hap, hb1, mul_one] at hab
    have h2k : 2 * k = p + 1 := by omega
    obtain ⟨m, hm⟩ := hp_odd
    have hk_eq : k = (p + 1) / 2 := by omega
    omega
  · right; right; right
    rw [hap, hbq] at hab
    have h2s : 2 * s = p * q - 1 := by omega
    omega

/-! ### 5. Refinement for `2p`, `p ≡ 5 [MOD 6]`, and Lower-Bound Attainment -/

/-- For a prime `p ≥ 5`, the only possible option of `2 * p` with Sprague–Grundy value
`(p - 1) / 2` is `p + 1`. -/
theorem eq_add_one_of_adj_two_mul_prime_of_saliquantSG {p x : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hadj : saliquantNatDigraph.Adj (2 * p) x) (hx : saliquantSG x = (p - 1) / 2) :
    x = p + 1 := by
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨k, hk⟩ := hp_odd
  rw [saliquantNatDigraph_adj_iff] at hadj
  obtain ⟨hx1, hxp, hdvd⟩ := hadj
  rcases Nat.even_or_odd x with he | ho
  · obtain ⟨n, hn⟩ := he
    have hx2n : x = 2 * n := by omega
    rw [hx2n] at hx hxp hdvd hx1
    have hn_pos : 1 ≤ n := by omega
    have hlt_n := two_mul_saliquantSG_lt (by omega : 1 ≤ 2 * n)
    have hn_gt_k : k < n := by omega
    have hnp : n < p := by omega
    have hdiv : 2 * n - p ∣ n := by
      have h_eq := dvd_of_saliquantSG_two_mul_add hn_pos (k := n - (p - 1) / 2) (by omega)
      have h2k : 2 * (n - (p - 1) / 2) - 1 = 2 * n - p := by omega
      rwa [h2k] at h_eq
    obtain ⟨d, hd⟩ := hdiv
    have h_eq_dp : d * p = (2 * d - 1) * n := by
      have hd_pos : 1 ≤ d := by
        by_contra! hd0
        have : d = 0 := by omega
        subst this
        omega
      have hmul : n = 2 * n * d - p * d := by
        calc n = (2 * n - p) * d := hd
          _ = 2 * n * d - p * d := Nat.sub_mul (2 * n) p d
      have hle_pd : p * d ≤ 2 * n * d := Nat.mul_le_mul_right d (by omega)
      have h_nat : n + p * d = 2 * n * d := by omega
      have h_2d : 2 * d * n = (2 * d - 1) * n + n := by
        rw [Nat.sub_mul, one_mul]
        have : n ≤ 2 * d * n := Nat.le_mul_of_pos_left n (by omega)
        omega
      have h_comm : 2 * n * d = 2 * d * n := by ring
      rw [h_comm, h_2d] at h_nat
      nlinarith
    have hcop : Nat.Coprime n p := (hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hn_pos hnp)).symm
    have hn_dvd_d : n ∣ d := hcop.dvd_of_dvd_mul_right ⟨2 * d - 1, by rw [h_eq_dp, mul_comm]⟩
    have hd_dvd_n : d ∣ n := Dvd.intro_left (2 * n - p) hd.symm
    have hnd : n = d := Nat.dvd_antisymm hn_dvd_d hd_dvd_n
    have h2np1 : 2 * n - p = 1 := by
      rw [← hnd] at hd
      have hd' : n * (2 * n - p) = n * 1 := by
        calc n * (2 * n - p) = (2 * n - p) * n := mul_comm _ _
          _ = n := hd.symm
          _ = n * 1 := (mul_one n).symm
      exact Nat.mul_left_cancel hn_pos hd'
    omega
  · exfalso
    rw [saliquantSG_of_odd ho] at hx
    obtain ⟨m, rfl⟩ := ho
    have hxp_eq : 2 * m + 1 = p := by omega
    rw [hxp_eq] at hdvd
    exact hdvd ⟨2, by omega⟩

private lemma adj_two_mul_prime_add_one {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    saliquantNatDigraph.Adj (2 * p) (p + 1) := by
  rw [saliquantNatDigraph_adj_iff]
  refine ⟨by omega, by omega, fun hdvd ↦ ?_⟩
  have hsub : 2 * p - (p + 1) = p - 1 := by omega
  rw [hsub] at hdvd
  have hp1 : 1 ≤ p := hp.pos
  have hcop : Nat.Coprime (p - 1) p := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have h2 : Nat.gcd (p - 1) (p - (p - 1)) = Nat.gcd (p - 1) p :=
      Nat.gcd_sub_self_right (by omega : p - 1 ≤ p)
    rw [← h2, show p - (p - 1) = 1 from by omega, Nat.gcd_one_right]
  have hdvd2 : p - 1 ∣ 2 := hcop.dvd_of_dvd_mul_right hdvd
  have hle2 : p - 1 ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
  omega

/-- If `p ≥ 5` is prime and `saliquantSG (p + 1) = (p - 1) / 2`, then
`saliquantSG (2 * p) = p - 1`. -/
theorem saliquantSG_two_mul_prime_of_add_one_eq {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (h : saliquantSG (p + 1) = (p - 1) / 2) : saliquantSG (2 * p) = p - 1 := by
  have hp2 : p ≠ 2 := by omega
  have hne : saliquantSG (2 * p) ≠ (p - 1) / 2 := by
    intro heq
    exact saliquantSG_ne_of_adj (adj_two_mul_prime_add_one hp hp5) (h.trans heq.symm)
  rcases saliquantSG_two_mul_prime hp hp2 with h1 | h2
  · exact h1
  · exact (hne h2).elim

/-- If `p ≥ 5` is prime and `saliquantSG (p + 1) ≠ (p - 1) / 2`, then
`saliquantSG (2 * p) = (p - 1) / 2`. -/
theorem saliquantSG_two_mul_prime_of_add_one_ne {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (h : saliquantSG (p + 1) ≠ (p - 1) / 2) : saliquantSG (2 * p) = (p - 1) / 2 := by
  have hp2 : p ≠ 2 := by omega
  have hle : saliquantSG (2 * p) ≤ (p - 1) / 2 := by
    refine saliquantSG_le_of_forall_ne fun x hx heq ↦ ?_
    have hxeq := eq_add_one_of_adj_two_mul_prime_of_saliquantSG hp hp5 hx heq
    exact h (hxeq ▸ heq)
  rcases saliquantSG_two_mul_prime hp hp2 with h1 | h2
  · exfalso
    rw [h1] at hle
    omega
  · exact h2

/-- If `p` is prime and `p ≡ 5 [MOD 6]`, then `saliquantSG (2 * p) = (p - 1) / 2`. -/
theorem saliquantSG_two_mul_prime_of_mod_six {p : ℕ} (hp : p.Prime) (hmod : p ≡ 5 [MOD 6]) :
    saliquantSG (2 * p) = (p - 1) / 2 := by
  have hmod6 : p % 6 = 5 := hmod
  obtain ⟨k, hk⟩ : ∃ k, p = 6 * k + 5 := ⟨p / 6, by omega⟩
  have hp5 : 5 ≤ p := by omega
  have hne : saliquantSG (p + 1) ≠ (p - 1) / 2 := by
    have hle : saliquantSG (p + 1) ≤ (p - 3) / 2 := by
      refine saliquantSG_le_of_forall_lt fun y hy ↦ ?_
      rw [saliquantNatDigraph_adj_iff] at hy
      obtain ⟨hy1, hyp, hdvd⟩ := hy
      have h1 : ¬ (p + 1 - y = 1) := fun h ↦ hdvd (by rw [h]; exact one_dvd _)
      have h2 : ¬ (p + 1 - y = 2) := fun h ↦ hdvd (by rw [h]; exact ⟨3 * k + 3, by omega⟩)
      have h3 : ¬ (p + 1 - y = 3) := fun h ↦ hdvd (by rw [h]; exact ⟨2 * k + 2, by omega⟩)
      have hyle : y ≤ p - 3 := by omega
      have hlt := two_mul_saliquantSG_lt hy1
      omega
    omega
  exact saliquantSG_two_mul_prime_of_add_one_ne hp hp5 hne

/-- There are infinitely many natural numbers `n ≥ 1` attaining the uniform lower bound
`saliquantSG n = (n - 2) / 4` (with `4 * saliquantSG n + 2 = n`). -/
theorem infinite_saliquantSG_eq_sub_two_div_four :
    Set.Infinite {n : ℕ | 1 ≤ n ∧ saliquantSG n = (n - 2) / 4 ∧ 4 * saliquantSG n + 2 = n} := by
  have hinf : Set.Infinite {p : ℕ | p.Prime ∧ p ≡ 5 [MOD 6]} :=
    Nat.infinite_setOfPred_prime_and_modEq (q := 6) (a := 5) (by decide) (by decide)
  have himg : Set.Infinite (Set.image (fun p ↦ 2 * p) {p : ℕ | p.Prime ∧ p ≡ 5 [MOD 6]}) :=
    hinf.image fun _ _ _ _ h ↦ by omega
  refine himg.mono ?_
  rintro n ⟨p, ⟨hp, hmod⟩, hn_eq⟩
  have hmod6 : p % 6 = 5 := hmod
  obtain ⟨k, hk⟩ : ∃ k, p = 6 * k + 5 := ⟨p / 6, by omega⟩
  have hsg := saliquantSG_two_mul_prime_of_mod_six hp hmod
  have hn2p : n = 2 * p := hn_eq.symm
  subst hn2p
  simp only [Set.mem_ofPred_eq]
  rw [hsg]
  refine ⟨by omega, ?_, ?_⟩ <;> omega

/-- Rational equality form: there are infinitely many `n ≥ 1` with
`(saliquantSG n : ℚ) = ((n : ℚ) - 2) / 4`. -/
theorem infinite_saliquantSG_eq_sub_two_div_four_rat :
    Set.Infinite {n : ℕ | 1 ≤ n ∧ (saliquantSG n : ℚ) = ((n : ℚ) - 2) / 4} := by
  refine infinite_saliquantSG_eq_sub_two_div_four.mono ?_
  rintro n ⟨hn, _, heq⟩
  refine ⟨hn, ?_⟩
  have hq : ((4 * saliquantSG n + 2 : ℕ) : ℚ) = (n : ℚ) := Nat.cast_inj.mpr heq
  push_cast at hq
  linarith

/-! ### 6. Small Odd Multiples of Powers of Two, Powers of Two, `21 * 2^b`, and `2(2^b - 1)` -/

private lemma saliquantSG_odd_mul_two_pow_small_base {a b : ℕ}
    (ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 4) (hb1 : 1 ≤ b) (hb2 : b ≤ 2) :
    saliquantSG ((2 * a + 1) * 2 ^ b) = (2 * a + 1) * 2 ^ (b - 1) - a - 1 := by
  rcases ha with rfl | rfl | rfl | rfl <;> interval_cases b
  · exact saliquantSG_two
  · exact saliquantSG_4
  · exact saliquantSG_6
  · exact saliquantSG_eq_of_table_42 (by decide) rfl
  · exact saliquantSG_eq_of_table_42 (by decide) rfl
  · exact saliquantSG_eq_of_table_42 (by decide) rfl
  · exact saliquantSG_eq_of_table_42 (by decide) rfl
  · exact saliquantSG_eq_of_table_42 (by decide) rfl

private lemma two_pow_eq_two_mul {b : ℕ} (hb : 1 ≤ b) : 2 ^ b = 2 * 2 ^ (b - 1) := by
  have h : b = (b - 1).succ := by omega
  conv_lhs => rw [h, Nat.pow_succ']

/-- Exact Sprague–Grundy value for `(2 * a + 1) * 2 ^ b` when `a ∈ {0, 1, 2, 4}` and `b ≥ 1`:
`saliquantSG ((2 * a + 1) * 2 ^ b) = (2 * a + 1) * 2 ^ (b - 1) - a - 1`. -/
theorem saliquantSG_odd_mul_two_pow_small {a b : ℕ} (ha : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 4)
    (hb : 1 ≤ b) :
    saliquantSG ((2 * a + 1) * 2 ^ b) = (2 * a + 1) * 2 ^ (b - 1) - a - 1 := by
  by_cases hb2 : b ≤ 2
  · exact saliquantSG_odd_mul_two_pow_small_base ha hb hb2
  · have hb3 : 3 ≤ b := by omega
    have hpow4 : 4 ≤ 2 ^ (b - 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (b - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow8 : 8 ≤ 2 ^ b := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb3
    have h2b : 2 ^ b = 2 * 2 ^ (b - 1) := two_pow_eq_two_mul hb
    set N := (2 * a + 1) * 2 ^ b
    set M := (2 * a + 1) * 2 ^ (b - 1) - a - 1
    have hN_ge : 4 * a + 4 ≤ (2 * a + 1) * 2 ^ (b - 1) := by nlinarith
    have h2M : 2 * M = N - 2 * a - 2 := by
      have hN_eq : N = 2 * ((2 * a + 1) * 2 ^ (b - 1)) := by
        dsimp [N]
        rw [h2b]
        ring
      omega
    rw [saliquantSG_eq_iff]
    constructor
    · intro x hx
      rw [saliquantNatDigraph_adj_iff] at hx
      obtain ⟨hx1, hxN, hdvd⟩ := hx
      rcases Nat.even_or_odd x with he | ho
      · have hdiff_even : Even (N - x) := by
          obtain ⟨t, ht⟩ := he
          have hNeven : Even N := ⟨(2 * a + 1) * 2 ^ (b - 1), by
            dsimp [N]
            rw [h2b]
            ring⟩
          obtain ⟨s, hs⟩ := hNeven
          exact ⟨s - t, by omega⟩
        obtain ⟨r, hr⟩ := hdiff_even
        have hdiff_ge : 2 * a + 2 ≤ N - x := by
          have h2dvd : 2 ∣ 2 ^ b := by simpa using Nat.pow_dvd_pow 2 (by omega : 1 ≤ b)
          have h4dvd : 4 ∣ 2 ^ b := by simpa using Nat.pow_dvd_pow 2 (by omega : 2 ≤ b)
          have h8dvd : 8 ∣ 2 ^ b := by simpa using Nat.pow_dvd_pow 2 hb3
          rcases ha with rfl | rfl | rfl | rfl
          · omega
          · have h2N : 2 ∣ N := dvd_mul_of_dvd_right h2dvd _
            by_contra! hlt
            have : N - x = 2 := by omega
            exact hdvd (this ▸ h2N)
          · have h2N : 2 ∣ N := dvd_mul_of_dvd_right h2dvd _
            have h4N : 4 ∣ N := dvd_mul_of_dvd_right h4dvd _
            by_contra! hlt
            have : N - x = 2 ∨ N - x = 4 := by omega
            rcases this with h | h <;> exact hdvd (h ▸ ‹_›)
          · have h2N : 2 ∣ N := dvd_mul_of_dvd_right h2dvd _
            have h4N : 4 ∣ N := dvd_mul_of_dvd_right h4dvd _
            have h8N : 8 ∣ N := dvd_mul_of_dvd_right h8dvd _
            have h6N : 6 ∣ N := by
              obtain ⟨u, hu⟩ := h2dvd
              exact ⟨3 * u, by dsimp [N]; rw [hu]; ring⟩
            by_contra! hlt
            have : N - x = 2 ∨ N - x = 4 ∨ N - x = 6 ∨ N - x = 8 := by omega
            rcases this with h | h | h | h
            · exact hdvd (h ▸ h2N)
            · exact hdvd (h ▸ h4N)
            · exact hdvd (h ▸ h6N)
            · exact hdvd (h ▸ h8N)
        have hxle : x ≤ 2 * M := by omega
        have hlt := two_mul_saliquantSG_lt hx1
        omega
      · intro heq
        rw [saliquantSG_of_odd ho] at heq
        obtain ⟨m, rfl⟩ := ho
        have hxeq : 2 * m + 1 = N - (2 * a + 1) := by omega
        have hsub : N - (2 * m + 1) = 2 * a + 1 := by omega
        rw [hsub] at hdvd
        exact hdvd (dvd_mul_right _ _)
    · intro m hm
      refine ⟨2 * m + 1, ?_, saliquantSG_two_mul_add_one m⟩
      rw [saliquantNatDigraph_adj_iff]
      have hxle : 2 * m + 1 ≤ N - (2 * a + 3) := by omega
      refine ⟨by omega, by omega, fun hdvd ↦ ?_⟩
      have hdiff_odd : Odd (N - (2 * m + 1)) := by
        have hNeven : Even N := ⟨(2 * a + 1) * 2 ^ (b - 1), by
          dsimp [N]
          rw [h2b]
          ring⟩
        obtain ⟨s, hs⟩ := hNeven
        exact ⟨s - m - 1, by omega⟩
      have hdvd_a : N - (2 * m + 1) ∣ 2 * a + 1 := by
        have hdvd' : N - (2 * m + 1) ∣ 2 ^ b * (2 * a + 1) := by
          simpa only [N, mul_comm] using hdvd
        exact (odd_dvd_two_pow_mul_iff hdiff_odd).mp hdvd'
      have hle_a : N - (2 * m + 1) ≤ 2 * a + 1 := Nat.le_of_dvd (by omega) hdvd_a
      omega

/-- Exact Sprague–Grundy value for powers of `2`: for `b ≥ 1`,
`saliquantSG (2 ^ b) = 2 ^ (b - 1) - 1`. -/
theorem saliquantSG_two_pow {b : ℕ} (hb : 1 ≤ b) : saliquantSG (2 ^ b) = 2 ^ (b - 1) - 1 := by
  have h := saliquantSG_odd_mul_two_pow_small (a := 0) (.inl rfl) hb
  simpa using h

/-- There are infinitely many even integers `n ≥ 1` attaining the uniform upper bound
`2 * saliquantSG n + 2 = n` (and `saliquantSG n = (n - 2) / 2`). -/
theorem infinite_even_saliquantSG_eq_sub_two_div_two :
    Set.Infinite {n : ℕ | 1 ≤ n ∧ Even n ∧ saliquantSG n = (n - 2) / 2 ∧
      2 * saliquantSG n + 2 = n} := by
  have hinf : Set.Infinite (Set.Ici 1 : Set ℕ) := Set.Ici_infinite 1
  have himg : Set.Infinite (Set.image (fun b : ℕ ↦ 2 ^ b) (Set.Ici 1)) := by
    refine hinf.image fun a _ b _ hab ↦ ?_
    exact Nat.pow_right_injective (by decide : 1 < 2) hab
  refine himg.mono ?_
  rintro n ⟨b, hb, hn_eq⟩
  have hb1 : 1 ≤ b := hb
  have hsg := saliquantSG_two_pow hb1
  have h2b : 2 ^ b = 2 * 2 ^ (b - 1) := two_pow_eq_two_mul hb1
  have hn2b : n = 2 ^ b := hn_eq.symm
  subst hn2b
  set t := 2 ^ (b - 1)
  have ht1 : 1 ≤ t := Nat.one_le_pow _ 2 (by decide)
  simp only [Set.mem_ofPred_eq]
  rw [hsg, h2b]
  refine ⟨by omega, ⟨t, by omega⟩, ?_, ?_⟩ <;> omega

/-- Rational equality form: there are infinitely many even `n ≥ 1` with
`(saliquantSG n : ℚ) = ((n : ℚ) - 2) / 2`. -/
theorem infinite_even_saliquantSG_eq_sub_two_div_two_rat :
    Set.Infinite {n : ℕ | 1 ≤ n ∧ Even n ∧ (saliquantSG n : ℚ) = ((n : ℚ) - 2) / 2} := by
  refine infinite_even_saliquantSG_eq_sub_two_div_two.mono ?_
  rintro n ⟨hn, he, _, heq⟩
  refine ⟨hn, he, ?_⟩
  have hq : ((2 * saliquantSG n + 2 : ℕ) : ℚ) = (n : ℚ) := Nat.cast_inj.mpr heq
  push_cast at hq
  linarith

/-- For `b ≥ 1`, `saliquantSG (21 * 2 ^ b)` is either `21 * 2 ^ (b - 1) - 11` or
`21 * 2 ^ (b - 1) - 4`. -/
theorem saliquantSG_21_mul_two_pow {b : ℕ} (hb : 1 ≤ b) :
    saliquantSG (21 * 2 ^ b) = 21 * 2 ^ (b - 1) - 11 ∨
      saliquantSG (21 * 2 ^ b) = 21 * 2 ^ (b - 1) - 4 := by
  by_cases hb1 : b = 1
  · subst hb1
    right
    simpa using saliquantSG_42
  · have hb2 : 2 ≤ b := by omega
    have hpow2 : 2 ≤ 2 ^ (b - 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (b - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow4 : 4 ≤ 2 ^ b := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb2
    have h2b : 2 ^ b = 2 * 2 ^ (b - 1) := two_pow_eq_two_mul hb
    set N := 21 * 2 ^ b
    set M₁ := 21 * 2 ^ (b - 1) - 11
    set M₂ := 21 * 2 ^ (b - 1) - 4
    have h42 : 42 ≤ 21 * 2 ^ (b - 1) := by nlinarith
    have h2M₁ : 2 * M₁ = N - 22 := by
      have hN : N = 2 * (21 * 2 ^ (b - 1)) := by dsimp [N]; rw [h2b]; ring
      omega
    have h2M₂ : 2 * M₂ = N - 8 := by
      have hN : N = 2 * (21 * 2 ^ (b - 1)) := by dsimp [N]; rw [h2b]; ring
      omega
    have hNeven : Even N := ⟨21 * 2 ^ (b - 1), by dsimp [N]; rw [h2b]; ring⟩
    have hge : M₁ ≤ saliquantSG N := by
      refine le_saliquantSG_of_forall fun m hm ↦ ?_
      refine ⟨2 * m + 1, ?_, saliquantSG_two_mul_add_one m⟩
      rw [saliquantNatDigraph_adj_iff]
      have hxle : 2 * m + 1 ≤ N - 23 := by omega
      refine ⟨by omega, by omega, fun hdvd ↦ ?_⟩
      have hdiff_odd : Odd (N - (2 * m + 1)) := by
        obtain ⟨s, hs⟩ := hNeven
        exact ⟨s - m - 1, by omega⟩
      have hdvd' : N - (2 * m + 1) ∣ 2 ^ b * 21 := by
        simpa only [N, mul_comm] using hdvd
      have hdvd21 : N - (2 * m + 1) ∣ 21 := (odd_dvd_two_pow_mul_iff hdiff_odd).mp hdvd'
      have hle21 : N - (2 * m + 1) ≤ 21 := Nat.le_of_dvd (by decide) hdvd21
      omega
    have hle : saliquantSG N ≤ M₂ := by
      refine saliquantSG_le_of_forall_ne fun x hx ↦ ?_
      rw [saliquantNatDigraph_adj_iff] at hx
      obtain ⟨hx1, hxN, hdvd⟩ := hx
      rcases Nat.even_or_odd x with he | ho
      · have hdiff_even : Even (N - x) := by
          obtain ⟨t, ht⟩ := he
          obtain ⟨s, hs⟩ := hNeven
          exact ⟨s - t, by omega⟩
        have h2dvd : 2 ∣ 2 ^ b := by simpa using Nat.pow_dvd_pow 2 hb
        have h4dvd : 4 ∣ 2 ^ b := by simpa using Nat.pow_dvd_pow 2 hb2
        have h2N : 2 ∣ N := dvd_mul_of_dvd_right h2dvd 21
        have h4N : 4 ∣ N := dvd_mul_of_dvd_right h4dvd 21
        have h6N : 6 ∣ N := by
          obtain ⟨u, hu⟩ := h2dvd
          exact ⟨7 * u, by dsimp [N]; rw [hu]; ring⟩
        have hdiff_ge : 8 ≤ N - x := by
          obtain ⟨r, hr⟩ := hdiff_even
          by_contra! hlt
          have : N - x = 2 ∨ N - x = 4 ∨ N - x = 6 := by omega
          rcases this with h | h | h
          · exact hdvd (h ▸ h2N)
          · exact hdvd (h ▸ h4N)
          · exact hdvd (h ▸ h6N)
        have hxle : x ≤ 2 * M₂ := by omega
        have hlt := two_mul_saliquantSG_lt hx1
        omega
      · intro heq
        rw [saliquantSG_of_odd ho] at heq
        obtain ⟨m, rfl⟩ := ho
        have hsub : N - (2 * m + 1) = 7 := by omega
        rw [hsub] at hdvd
        exact hdvd ⟨3 * 2 ^ b, by dsimp [N]; ring⟩
    have hgap : ∀ m, M₁ < m → m < M₂ → saliquantSG N ≠ m := by
      intro m hm1 hm2
      have hadj : saliquantNatDigraph.Adj N (2 * m + 1) := by
        rw [saliquantNatDigraph_adj_iff]
        have hx1 : 1 ≤ 2 * m + 1 := by omega
        have hxle : 2 * m + 1 ≤ N - 9 := by omega
        have hxge : N - 19 ≤ 2 * m + 1 := by omega
        refine ⟨hx1, by omega, fun hdvd ↦ ?_⟩
        have hdiff_odd : Odd (N - (2 * m + 1)) := by
          obtain ⟨s, hs⟩ := hNeven
          exact ⟨s - m - 1, by omega⟩
        have hdvd' : N - (2 * m + 1) ∣ 2 ^ b * 21 := by
          simpa only [N, mul_comm] using hdvd
        have hdvd21 : N - (2 * m + 1) ∣ 21 := (odd_dvd_two_pow_mul_iff hdiff_odd).mp hdvd'
        have h_cases : N - (2 * m + 1) = 9 ∨ N - (2 * m + 1) = 11 ∨
            N - (2 * m + 1) = 13 ∨ N - (2 * m + 1) = 15 ∨
            N - (2 * m + 1) = 17 ∨ N - (2 * m + 1) = 19 := by
          obtain ⟨r, hr⟩ := hdiff_odd
          omega
        rcases h_cases with h | h | h | h | h | h <;> rw [h] at hdvd21 <;> revert hdvd21 <;> decide
      have hne := saliquantSG_ne_of_adj hadj
      rw [saliquantSG_two_mul_add_one] at hne
      exact hne.symm
    rcases eq_or_lt_of_le hge with h1 | hgt1
    · exact .inl h1.symm
    · rcases eq_or_lt_of_le hle with h2 | hlt2
      · exact .inr h2
      · exact (hgap (saliquantSG N) hgt1 hlt2 rfl).elim

/-! ### 7. Twice Mersenne Numbers -/

/-- For `b ≥ 3`, `2 ^ (b - 1) - 1 < saliquantSG (2 * (2 ^ b - 1))`. -/
theorem lt_saliquantSG_two_mul_two_pow_sub_one {b : ℕ} (hb : 3 ≤ b) :
    2 ^ (b - 1) - 1 < saliquantSG (2 * (2 ^ b - 1)) := by
  have hpow8 : 8 ≤ 2 ^ b := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb
  have h2b : 2 ^ b = 2 * 2 ^ (b - 1) := two_pow_eq_two_mul (by omega)
  have hadj : saliquantNatDigraph.Adj (2 * (2 ^ b - 1)) (2 ^ b) := by
    rw [saliquantNatDigraph_adj_iff]
    refine ⟨by omega, by omega, fun hdvd ↦ ?_⟩
    have hsub : 2 * (2 ^ b - 1) - 2 ^ b = 2 ^ b - 2 := by omega
    rw [hsub] at hdvd
    have hcop : Nat.Coprime (2 ^ b - 2) (2 ^ b - 1) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have h2 : Nat.gcd (2 ^ b - 2) (2 ^ b - 1 - (2 ^ b - 2)) =
          Nat.gcd (2 ^ b - 2) (2 ^ b - 1) :=
        Nat.gcd_sub_self_right (by omega : 2 ^ b - 2 ≤ 2 ^ b - 1)
      rw [← h2, show 2 ^ b - 1 - (2 ^ b - 2) = 1 from by omega, Nat.gcd_one_right]
    have hdvd2 : 2 ^ b - 2 ∣ 2 := hcop.dvd_of_dvd_mul_right hdvd
    have hle2 : 2 ^ b - 2 ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
    omega
  have hne : saliquantSG (2 * (2 ^ b - 1)) ≠ 2 ^ (b - 1) - 1 := by
    rw [← saliquantSG_two_pow (by omega : 1 ≤ b)]
    exact (saliquantSG_ne_of_adj hadj).symm
  have hlb := le_four_mul_saliquantSG_add_two (2 * (2 ^ b - 1))
  omega

/-- For `b ≥ 3`, if `2 ^ b - 1` is prime, then `saliquantSG (2 * (2 ^ b - 1)) = 2 ^ b - 2`. -/
theorem saliquantSG_two_mul_mersenne_prime {b : ℕ} (hb : 3 ≤ b) (hp : (2 ^ b - 1).Prime) :
    saliquantSG (2 * (2 ^ b - 1)) = 2 ^ b - 2 := by
  have hpow8 : 8 ≤ 2 ^ b := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb
  have h2b : 2 ^ b = 2 * 2 ^ (b - 1) := two_pow_eq_two_mul (by omega)
  have hp2 : 2 ^ b - 1 ≠ 2 := by omega
  have hlt := lt_saliquantSG_two_mul_two_pow_sub_one hb
  rcases saliquantSG_two_mul_prime hp hp2 with h1 | h2
  · rw [h1]
    omega
  · exfalso
    rw [h2] at hlt
    omega

end Papers.arxiv_2309_01231

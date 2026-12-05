module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molly FitzGibbons, Steven J. Miller, Amanda
   Verga, "Dynamics of the Fibonacci Order of Appearance Map", arXiv:2309.14501,
   https://arxiv.org/abs/2309.14501. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_14501.Auxiliary
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Set.Finite.Basic

/-!
# Infinite Families Iterating to Fixed Points of the Form $12 \cdot 5^k$

This module formalizes Section 4 and the Appendix of `arXiv:2309.14501`, proving under standard
Lean axioms that every power of $2$ iterates to the fixed point $12$ with an exact closed form
for its fixed point order, and that for every $k \ge 0$ infinitely many positive integers
$2^a \cdot 5^k$ ($a \ge 1$) iterate to the fixed point $12 \cdot 5^k$.

## Main declarations

* `Papers.arxiv_2309_14501.fibOrder_iterate_two_pow`,
  `Papers.arxiv_2309_14501.fibOrder_iterate_two_pow_eq_twelve`: exact formula and saturation
  to $12$ for $z^k(2^a)$.
* `Papers.arxiv_2309_14501.hasFiniteFixedPointOrder_two_pow`,
  `Papers.arxiv_2309_14501.fixedPointOrder_two_pow_eq`,
  `Papers.arxiv_2309_14501.fixedPointOrder_two_pow_eq_ceil`: every $2^a$ ($a \ge 1$) reaches $12$,
  with exact fixed point order $(a + 1) / 2 - 1 = \lceil a / 2 \rceil - 1$ for $a \ge 4$.
* `Papers.arxiv_2309_14501.fibOrder_iterate_four_mul_five_pow`,
  `Papers.arxiv_2309_14501.fibOrder_iterate_two_mul_five_pow`: explicit trajectories
  $z^2(4 \cdot 5^b) = 12 \cdot 5^b$ and $z^4(2 \cdot 5^b) = 12 \cdot 5^b$.
* `Papers.arxiv_2309_14501.fibOrder_iterate_two_pow_mul_five_pow`,
  `Papers.arxiv_2309_14501.infinite_iterate_to_twelve_mul_five_pow`: every $2^a \cdot 5^b$
  ($a \ge 1$) iterates to $12 \cdot 5^b$, giving infinitely many integers reaching each fixed
  point $12 \cdot 5^k$.

## Source correspondence

* `main.tex` (`arXiv:2309.14501`):
  * Section 4, Lemma 4.1: `fibOrder_iterate_two_pow`,
    `fibOrder_iterate_two_pow_eq_twelve`.
  * Section 4, Lemma 4.2: `hasFiniteFixedPointOrder_two_pow`,
    `fixedPointOrder_two_pow_eq`, `fixedPointOrder_two_pow_eq_ceil`.
  * Appendix, items 1–2:
    `fibOrder_iterate_four_mul_five_pow`, `fibOrder_iterate_two_mul_five_pow`.
  * Section 1 & Section 4, Theorem 1.4:
    `fibOrder_iterate_two_pow_mul_five_pow`, `infinite_iterate_to_twelve_mul_five_pow`.

## Formalization Notes

* **Lemma 4.1 (`\label{z^i(2^a)equals}`, line 416)**: the statement asserts
  $z^k(2^a) = \mathrm{lcm}(2^{a - 2k} \cdot 3, 4)$ for all integers $k \ge 2$ and $a \ge 4$,
  and its inductive proof (lines 439–448) evaluates $\mathrm{lcm}(2^{a - 2(k + 1)} \cdot 3, 4)$
  when $a \le 2k + 2$, where $a - 2(k + 1)$ can be negative (for example, $a = 4, k = 3$
  produces the non-integer $2^{-2} \cdot 3 = 3/4$). We guard `fibOrder_iterate_two_pow` with
  `2 * k ≤ a` and provide the saturation statement `fibOrder_iterate_two_pow_eq_twelve` (`= 12`)
  for `a < 2 * k`.
* **Appendix item 2 (`\label{2,4timespow5iterateto12}`, line 718)**: the final display writes
  $z^4(2 \cdot 5^b) = z^2(4 \cdot 5^b) = 12$, omitting the factor $5^b$ (which fails for every
  $b \ge 1$, e.g., $z^4(2 \cdot 5^1) = 60 \ne 12$). `fibOrder_iterate_two_mul_five_pow`
  formalizes the repaired identity `12 * 5 ^ b`.
-/

@[expose] public section

namespace Papers.arxiv_2309_14501

/-! ### Iterates on powers of 2 -/

private lemma fibOrder_lcm_two_pow_three_four (m : ℕ) :
    fibOrder (Nat.lcm (2 ^ m * 3) 4) = Nat.lcm (2 ^ (m - 2) * 3) 4 := by
  by_cases hm : m ≤ 2
  · have hlcm : Nat.lcm (2 ^ m * 3) 4 = 12 := by
      interval_cases m <;> decide
    rw [hlcm, fibOrder_twelve, show m - 2 = 0 by omega]
    decide
  · have hm3 : 3 ≤ m := by omega
    have h4dvd : 4 ∣ 2 ^ m * 3 := by
      have h2m : 2 ^ 2 ∣ 2 ^ m := Nat.pow_dvd_pow 2 (by omega)
      exact dvd_mul_of_dvd_left (by simpa using h2m) 3
    have hlcm : Nat.lcm (2 ^ m * 3) 4 = 2 ^ m * 3 := Nat.lcm_eq_left h4dvd
    have hcop : Nat.Coprime (2 ^ m) 3 := (by decide : Nat.Coprime 2 3).pow_left m
    rw [hlcm, fibOrder_mul_of_coprime (Nat.one_le_pow m 2 (by decide)) (by decide) hcop,
      fibOrder_two_pow hm3, fibOrder_three]

private lemma fibOrder_iterate_two_pow_all {k a : ℕ} (hk : 2 ≤ k) (ha : 4 ≤ a) :
    fibOrder^[k] (2 ^ a) = Nat.lcm (2 ^ (a - 2 * k) * 3) 4 := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [Function.iterate_succ_apply', Function.iterate_one, fibOrder_two_pow (by omega)]
    have hcop : Nat.Coprime (2 ^ (a - 2)) 3 := (by decide : Nat.Coprime 2 3).pow_left (a - 2)
    rw [fibOrder_mul_of_coprime (Nat.one_le_pow _ 2 (by decide)) (by decide) hcop, fibOrder_three]
    by_cases ha4 : a = 4
    · subst ha4
      rw [show (4 - 2 : ℕ) = 2 by decide, show (2 : ℕ) ^ 2 = 4 by decide, fibOrder_four]
      decide
    · have ha5 : 5 ≤ a := by omega
      rw [fibOrder_two_pow (by omega), show a - 2 - 2 = a - 2 * 2 by omega]
  | succ k hk ih =>
    rw [Function.iterate_succ_apply', ih, fibOrder_lcm_two_pow_three_four,
      show a - 2 * k - 2 = a - 2 * (k + 1) by omega]

/-- Exact formula for $z^k(2^a)$ when $k \ge 2$ and $2k \le a$:
$z^k(2^a) = \mathrm{lcm}(2^{a - 2k} \cdot 3, 4)$. -/
theorem fibOrder_iterate_two_pow {k a : ℕ} (hk : 2 ≤ k) (hka : 2 * k ≤ a) :
    fibOrder^[k] (2 ^ a) = Nat.lcm (2 ^ (a - 2 * k) * 3) 4 :=
  fibOrder_iterate_two_pow_all hk (by omega)

/-- Saturation of iterates on powers of $2$: for $k \ge 2$ and $4 \le a < 2k$, $z^k(2^a) = 12$. -/
theorem fibOrder_iterate_two_pow_eq_twelve {k a : ℕ} (hk : 2 ≤ k) (ha : 4 ≤ a)
    (hlt : a < 2 * k) : fibOrder^[k] (2 ^ a) = 12 := by
  rw [fibOrder_iterate_two_pow_all hk ha, show a - 2 * k = 0 by omega]
  decide

/-! ### Fixed point order of powers of 2 -/

private lemma fibOrder_sixteen : fibOrder 16 = 12 := by
  simpa [show (16 : ℕ) = 2 ^ 4 by decide] using fibOrder_two_pow (a := 4) (by decide)

private lemma fibOrder_twentyFour : fibOrder 24 = 12 := by
  rw [show (24 : ℕ) = 8 * 3 by decide,
    fibOrder_mul_of_coprime (by decide) (by decide) (by decide), fibOrder_eight, fibOrder_three]
  decide

private lemma fibOrder_fortyEight : fibOrder 48 = 12 := by
  rw [show (48 : ℕ) = 16 * 3 by decide,
    fibOrder_mul_of_coprime (by decide) (by decide) (by decide), fibOrder_sixteen, fibOrder_three]
  decide

private lemma fibOrder_iterate_two_pow_pred_not_fixed {a : ℕ} (ha : 4 ≤ a) :
    fibOrder^[((a + 1) / 2 - 1)] (2 ^ a) = 12 ∧
      ¬ IsFibFixedPoint (fibOrder^[((a + 1) / 2 - 1) - 1] (2 ^ a)) := by
  set k := (a + 1) / 2 - 1
  by_cases ha4 : a = 4
  · subst ha4
    have hk1 : k = 1 := rfl
    refine ⟨?_, ?_⟩
    · rw [hk1, Function.iterate_one, show (2 : ℕ) ^ 4 = 16 by decide, fibOrder_sixteen]
    · intro hfp
      have h16 := hfp.2
      rw [hk1, Nat.sub_self, Function.iterate_zero_apply, show (2 : ℕ) ^ 4 = 16 by decide,
        fibOrder_sixteen] at h16
      omega
  · have ha5 : 5 ≤ a := by omega
    have hk2 : 2 ≤ k := by omega
    have hka : 2 * k ≤ a := by omega
    have hm_le : a - 2 * k ≤ 2 := by omega
    have hiter_k : fibOrder^[k] (2 ^ a) = 12 := by
      rw [fibOrder_iterate_two_pow hk2 hka]
      set m := a - 2 * k
      have hm : m ≤ 2 := hm_le
      interval_cases m <;> decide
    refine ⟨hiter_k, ?_⟩
    by_cases ha5eq : a = 5
    · subst ha5eq
      have hk2' : k = 2 := rfl
      intro hfp
      have h24 := hfp.2
      rw [hk2', show (2 - 1 : ℕ) = 1 by decide, Function.iterate_one,
        fibOrder_two_pow (by decide), show 2 ^ (5 - 2) * 3 = 24 by decide,
        fibOrder_twentyFour] at h24
      omega
    · by_cases ha6eq : a = 6
      · subst ha6eq
        have hk2' : k = 2 := rfl
        intro hfp
        have h48 := hfp.2
        rw [hk2', show (2 - 1 : ℕ) = 1 by decide, Function.iterate_one,
          fibOrder_two_pow (by decide), show 2 ^ (6 - 2) * 3 = 48 by decide,
          fibOrder_fortyEight] at h48
        omega
      · have ha7 : 7 ≤ a := by omega
        have hk1_ge2 : 2 ≤ k - 1 := by omega
        have hk1_le : 2 * (k - 1) ≤ a := by omega
        have hprev : fibOrder^[k - 1] (2 ^ a) = 24 ∨ fibOrder^[k - 1] (2 ^ a) = 48 := by
          rw [fibOrder_iterate_two_pow hk1_ge2 hk1_le]
          set m := a - 2 * (k - 1)
          have hm3 : 3 ≤ m := by omega
          have hm4 : m ≤ 4 := by omega
          interval_cases m
          · left; decide
          · right; decide
        intro hfp
        rcases hprev with h24 | h48
        · have h := hfp.2
          rw [h24, fibOrder_twentyFour] at h
          omega
        · have h := hfp.2
          rw [h48, fibOrder_fortyEight] at h
          omega

/-- Exact fixed point order of $2^a$ for $a \ge 4$:
`fixedPointOrder (2 ^ a) = (a + 1) / 2 - 1`. -/
theorem fixedPointOrder_two_pow_eq {a : ℕ} (ha : 4 ≤ a) :
    fixedPointOrder (2 ^ a) = (a + 1) / 2 - 1 := by
  obtain ⟨hiter, hnfp⟩ := fibOrder_iterate_two_pow_pred_not_fixed ha
  refine fixedPointOrder_eq_of_pos (Nat.one_le_pow a 2 (by decide)) (by omega) ?_ hnfp
  rw [hiter]
  exact isFibFixedPoint_twelve

/-- Bridge between integer division and rational ceiling for the fixed point order of $2^a$ when
$a \ge 4$: `fixedPointOrder (2 ^ a) = Int.toNat ⌈(a : ℚ) / 2⌉ - 1`. -/
theorem fixedPointOrder_two_pow_eq_ceil {a : ℕ} (ha : 4 ≤ a) :
    fixedPointOrder (2 ^ a) = Int.toNat ⌈(a : ℚ) / 2⌉ - 1 := by
  set q := (a + 1) / 2
  have hceil : ⌈(a : ℚ) / 2⌉ = (q : ℤ) := by
    rw [Int.ceil_eq_iff]
    have hq1 : (2 : ℚ) * (q : ℚ) < (a : ℚ) + 2 := by
      exact_mod_cast (by omega : 2 * q < a + 2)
    have hq2 : (a : ℚ) ≤ (2 : ℚ) * (q : ℚ) := by
      exact_mod_cast (by omega : a ≤ 2 * q)
    constructor
    · rw [Int.cast_natCast]
      linarith
    · rw [Int.cast_natCast]
      linarith
  rw [fixedPointOrder_two_pow_eq ha, hceil, Int.toNat_natCast]

/-- Every positive power $2^a$ ($a \ge 1$) has finite fixed point order and iterates to the fixed
point $12$. -/
theorem hasFiniteFixedPointOrder_two_pow {a : ℕ} (ha : 1 ≤ a) :
    HasFiniteFixedPointOrder (2 ^ a) ∧ fibOrder^[fixedPointOrder (2 ^ a)] (2 ^ a) = 12 := by
  by_cases ha4 : 4 ≤ a
  · obtain ⟨hiter, _⟩ := fibOrder_iterate_two_pow_pred_not_fixed ha4
    have hfp : IsFibFixedPoint (fibOrder^[((a + 1) / 2 - 1)] (2 ^ a)) := by
      rw [hiter]
      exact isFibFixedPoint_twelve
    refine ⟨⟨Nat.one_le_pow a 2 (by decide), (a + 1) / 2 - 1, hfp⟩, ?_⟩
    rw [fixedPointOrder_two_pow_eq ha4, hiter]
  · have ha_le : a ≤ 3 := by omega
    interval_cases a
    · obtain ⟨_, _, h2_ord, h2_val, _⟩ := fibOrder_table_one_to_twelve
      rw [pow_one]
      have hfp : IsFibFixedPoint (fibOrder^[4] 2) := h2_val ▸ isFibFixedPoint_twelve
      refine ⟨⟨by decide, 4, hfp⟩, ?_⟩
      rw [h2_ord, h2_val]
    · obtain ⟨_, _, _, _, _, _, h4_ord, h4_val, _⟩ := fibOrder_table_one_to_twelve
      rw [show (2 : ℕ) ^ 2 = 4 by decide]
      have hfp : IsFibFixedPoint (fibOrder^[2] 4) := h4_val ▸ isFibFixedPoint_twelve
      refine ⟨⟨by decide, 2, hfp⟩, ?_⟩
      rw [h4_ord, h4_val]
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h8_ord, h8_val, _⟩ :=
        fibOrder_table_one_to_twelve
      rw [show (2 : ℕ) ^ 3 = 8 by decide]
      have hfp : IsFibFixedPoint (fibOrder^[2] 8) := h8_val ▸ isFibFixedPoint_twelve
      refine ⟨⟨by decide, 2, hfp⟩, ?_⟩
      rw [h8_ord, h8_val]

/-! ### Coprime iterate-LCM law and fixed-point fibers -/

private lemma fibOrder_iterate_mul_of_coprime {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hcop : Nat.Coprime x y) (t : ℕ) :
    fibOrder^[t] (x * y) = Nat.lcm (fibOrder^[t] x) (fibOrder^[t] y) := by
  induction t with
  | zero => simp [hcop.lcm_eq_mul]
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih,
      fibOrder_lcm (one_le_fibOrder_iterate hx t) (one_le_fibOrder_iterate hy t),
      Function.iterate_succ_apply', Function.iterate_succ_apply']

private lemma fibOrder_iterate_five_pow (b t : ℕ) : fibOrder^[t] (5 ^ b) = 5 ^ b :=
  fibOrder_iterate_eq_of_isFibFixedPoint (h := 0) (isFibFixedPoint_five_pow b) (Nat.zero_le t)

/-- Exact two-step trajectory $z^2(4 \cdot 5^b) = 12 \cdot 5^b$ for every $b \ge 0$. -/
theorem fibOrder_iterate_four_mul_five_pow (b : ℕ) :
    fibOrder^[2] (4 * 5 ^ b) = 12 * 5 ^ b := by
  have hcop45 : Nat.Coprime 4 (5 ^ b) := (by decide : Nat.Coprime 4 5).pow_right b
  have hcop125 : Nat.Coprime 12 (5 ^ b) := (by decide : Nat.Coprime 12 5).pow_right b
  have h4 : fibOrder^[2] 4 = 12 := by
    simp [Function.iterate_succ_apply', fibOrder_four, fibOrder_six]
  rw [fibOrder_iterate_mul_of_coprime (by decide) (Nat.one_le_pow b 5 (by decide)) hcop45 2,
    h4, fibOrder_iterate_five_pow, hcop125.lcm_eq_mul]

/-- Exact four-step trajectory $z^4(2 \cdot 5^b) = 12 \cdot 5^b$ for every $b \ge 0$. -/
theorem fibOrder_iterate_two_mul_five_pow (b : ℕ) :
    fibOrder^[4] (2 * 5 ^ b) = 12 * 5 ^ b := by
  have hcop25 : Nat.Coprime 2 (5 ^ b) := (by decide : Nat.Coprime 2 5).pow_right b
  have hcop125 : Nat.Coprime 12 (5 ^ b) := (by decide : Nat.Coprime 12 5).pow_right b
  have h2 : fibOrder^[4] 2 = 12 := by
    simp [Function.iterate_succ_apply', fibOrder_two, fibOrder_three, fibOrder_four, fibOrder_six]
  rw [fibOrder_iterate_mul_of_coprime (by decide) (Nat.one_le_pow b 5 (by decide)) hcop25 4,
    h2, fibOrder_iterate_five_pow, hcop125.lcm_eq_mul]

/-- Every integer $2^a \cdot 5^b$ ($a \ge 1, b \ge 0$) has finite fixed point order and iterates
to the fixed point $12 \cdot 5^b$. -/
theorem fibOrder_iterate_two_pow_mul_five_pow {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    HasFiniteFixedPointOrder (2 ^ a * 5 ^ b) ∧
      fibOrder^[fixedPointOrder (2 ^ a * 5 ^ b)] (2 ^ a * 5 ^ b) = 12 * 5 ^ b := by
  obtain ⟨_, hk2a⟩ := hasFiniteFixedPointOrder_two_pow ha
  set k := fixedPointOrder (2 ^ a)
  have h2a_pos : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
  have h5b_pos : 1 ≤ 5 ^ b := Nat.one_le_pow b 5 (by decide)
  have hcop25 : Nat.Coprime (2 ^ a) (5 ^ b) :=
    ((by decide : Nat.Coprime 2 5).pow_left a).pow_right b
  have hcop125 : Nat.Coprime 12 (5 ^ b) := (by decide : Nat.Coprime 12 5).pow_right b
  have hiter_k : fibOrder^[k] (2 ^ a * 5 ^ b) = 12 * 5 ^ b := by
    rw [fibOrder_iterate_mul_of_coprime h2a_pos h5b_pos hcop25 k, hk2a,
      fibOrder_iterate_five_pow, hcop125.lcm_eq_mul]
  have hn_pos : 1 ≤ 2 ^ a * 5 ^ b := Nat.mul_pos h2a_pos h5b_pos
  have hfp_k : IsFibFixedPoint (fibOrder^[k] (2 ^ a * 5 ^ b)) := by
    rw [hiter_k]
    exact isFibFixedPoint_twelve_mul_five_pow b
  have hfin : HasFiniteFixedPointOrder (2 ^ a * 5 ^ b) := ⟨hn_pos, k, hfp_k⟩
  refine ⟨hfin, ?_⟩
  have hle : fixedPointOrder (2 ^ a * 5 ^ b) ≤ k :=
    fixedPointOrder_le_of_isFibFixedPoint hn_pos hfp_k
  have hfp_min :
      IsFibFixedPoint (fibOrder^[fixedPointOrder (2 ^ a * 5 ^ b)] (2 ^ a * 5 ^ b)) :=
    isFibFixedPoint_iterate_fixedPointOrder hfin
  rw [← fibOrder_iterate_eq_of_isFibFixedPoint hfp_min hle, hiter_k]

/-- For every $k \ge 0$, infinitely many positive integers iterate to the fixed point
$12 \cdot 5^k$. -/
theorem infinite_iterate_to_twelve_mul_five_pow (k : ℕ) :
    {n : ℕ | 1 ≤ n ∧ HasFiniteFixedPointOrder n ∧
      fibOrder^[fixedPointOrder n] n = 12 * 5 ^ k}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun a : ℕ ↦ 2 ^ (a + 1) * 5 ^ k) ?_ ?_
  · intro a₁ a₂ h
    have hpow : 2 ^ (a₁ + 1) = 2 ^ (a₂ + 1) :=
      Nat.eq_of_mul_eq_mul_right (Nat.pow_pos (by decide : 0 < 5)) h
    have hsucc := Nat.pow_right_injective (by decide : 2 ≤ 2) hpow
    omega
  · intro a
    refine ⟨Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)), ?_⟩
    exact fibOrder_iterate_two_pow_mul_five_pow (by omega : 1 ≤ a + 1) k

end Papers.arxiv_2309_14501

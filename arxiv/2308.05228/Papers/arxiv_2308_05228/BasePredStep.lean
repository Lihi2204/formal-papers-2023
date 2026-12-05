module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Blau, Joshua Harrington, Sarah Lohrey,
   Eliel Sosis, Tony W. H. Wong, "Arithmetic progressions of integers that are relatively prime
   to their digital sums", arXiv:2308.05228 (v1), https://arxiv.org/abs/2308.05228v1, DOI:
   https://doi.org/10.1216/rmj.2026.56.13. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2308_05228.Basic

import Mathlib.Data.Int.ModEq
import Mathlib.FieldTheory.Finite.Basic

/-!
# Maximum Length of $(b - 1)$-Step Progressions for Even Bases and Concluding Results

Complete formalization (under standard Lean axioms) of the $(b - 1)$-step theorem for even bases,
its base-$2$ specialization for consecutive $2$-anti-Niven integers, and the lower bounds and open
conjectures in the concluding section of Blau, Harrington, Lohrey, Sosis, and Wong
(`arXiv:2308.05228v1`):

1. **Maximum length $2b + 1$ of $b$-anti-Niven $(b - 1)$-APs for even $b \ge 2$**: parity analysis
   on multiples of $b$ and shifted blocks establishes the sharp upper bound $t \le 2b + 1$, while
   an explicit sparse-power construction $c_m = \bigl(\sum_{i=1}^{(P - b + 1)/2} b^{r_i}\bigr) P$
   with $P = b^m + 1$ yields infinitely many $b$-anti-Niven $(b - 1)$-APs of length $2b + 1$.
2. **Consecutive $2$-anti-Niven integers**: specializing the even-base $(b - 1)$-step theorem to
   $b = 2$ shows that the maximum run of consecutive $2$-anti-Niven numbers has length $5$ and
   occurs infinitely often.
3. **Fermat-type bases $b = 2^r + 1$ and odd prime bases**: explicit constructions show that
   `maxAntiNivenAPLength b 2 ≥ b` whenever $b = 2^r + 1$ ($r \ge 0$) and
   `maxAntiNivenAPLength b (b - 1) ≥ 2b + 1` whenever $b$ is an odd prime.
4. **Open conjectures**: `Prop` predicates and unfolding characterizations for the odd-base
   even-step conjecture (`OddBaseEvenStepConjecture`, together with its conditional exact-length
   consequence `maxAntiNivenAPLength_eq_of_oddBaseEvenStepConjecture`) and for both the intended
   $b$-anti-Niven attainability formulation (`EvenBaseOddStepAntiNivenConjecture`) and the literal
   printed $b$-Niven wording (`EvenBaseOddStepNivenConjecture`) for even bases and odd steps.

## Main declarations

- **Even-base $(b - 1)$-APs**: `isAntiNivenAP_sub_one_length_le_of_even`,
  `infinite_isAntiNivenAP_sub_one_of_even`, `maxAntiNivenAPLength_sub_one_of_even`,
  `isGreatest_isAntiNivenAP_sub_one_of_even`, `maxAntiNivenAPLength_sub_one_and_infinite_of_even`.
- **Base-$2$ consecutive progressions**: `maxAntiNivenAPLength_two_one`,
  `isGreatest_isAntiNivenAP_two_one`, `infinite_isAntiNivenAP_two_one`,
  `maxAntiNivenAPLength_two_one_and_infinite`.
- **Lower bounds in special bases**: `exists_isAntiNivenAP_two_of_eq_two_pow_add_one`,
  `le_maxAntiNivenAPLength_two_of_eq_two_pow_add_one`, `isAntiNivenAP_one_sub_one_of_prime_odd`,
  `le_maxAntiNivenAPLength_sub_one_of_prime_odd`.
- **Conjectures and conditional consequences**: `OddBaseEvenStepConjecture`,
  `oddBaseEvenStepConjecture_def`, `oddBaseEvenStepConjecture_iff`,
  `maxAntiNivenAPLength_eq_of_oddBaseEvenStepConjecture`, `EvenBaseOddStepAntiNivenConjecture`,
  `evenBaseOddStepAntiNivenConjecture_def`, `evenBaseOddStepAntiNivenConjecture_iff`,
  `EvenBaseOddStepNivenConjecture`, `evenBaseOddStepNivenConjecture_def`,
  `evenBaseOddStepNivenConjecture_iff`.

## Source correspondence

- `main.tex` (`arXiv:2308.05228v1`), Theorem 3.5: `isAntiNivenAP_sub_one_length_le_of_even`,
  `infinite_isAntiNivenAP_sub_one_of_even`, `maxAntiNivenAPLength_sub_one_of_even`,
  `isGreatest_isAntiNivenAP_sub_one_of_even`, `maxAntiNivenAPLength_sub_one_and_infinite_of_even`.
- `main.tex`, Corollary 3.6:
  `maxAntiNivenAPLength_two_one`, `isGreatest_isAntiNivenAP_two_one`,
  `infinite_isAntiNivenAP_two_one`, `maxAntiNivenAPLength_two_one_and_infinite`.
- `main.tex`, Theorem 4.1:
  `exists_isAntiNivenAP_two_of_eq_two_pow_add_one`,
  `le_maxAntiNivenAPLength_two_of_eq_two_pow_add_one`.
- `main.tex`, Theorem 4.2:
  `isAntiNivenAP_one_sub_one_of_prime_odd`, `le_maxAntiNivenAPLength_sub_one_of_prime_odd`.
- `main.tex`, Conjecture 4.3:
  `OddBaseEvenStepConjecture`, `oddBaseEvenStepConjecture_def`, `oddBaseEvenStepConjecture_iff`,
  `maxAntiNivenAPLength_eq_of_oddBaseEvenStepConjecture`.
- `main.tex`, Conjecture 4.4:
  `EvenBaseOddStepAntiNivenConjecture` (the $b$-anti-Niven attainability formulation stated in the
  preceding prose on line 359), `evenBaseOddStepAntiNivenConjecture_def`,
  `evenBaseOddStepAntiNivenConjecture_iff`, `EvenBaseOddStepNivenConjecture` (the literal printed
  $b$-Niven wording on line 362), `evenBaseOddStepNivenConjecture_def`,
  `evenBaseOddStepNivenConjecture_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_05228

/-! ### 1. Maximum length $2b + 1$ of $b$-anti-Niven $(b - 1)$-APs for even $b$ -/

private lemma odd_digitSum_of_isAntiNiven_of_even {b m : ℕ} (hm : Even m)
    (han : IsAntiNiven b m) : Odd (digitSum b m) := by
  rw [isAntiNiven_iff] at han
  rcases Nat.even_or_odd (digitSum b m) with hs_even | hs_odd
  · rcases hm with ⟨k₁, rfl⟩
    rcases hs_even with ⟨k₂, hs⟩
    have hdvd : 2 ∣ Nat.gcd (digitSum b (k₁ + k₁)) (k₁ + k₁) :=
      Nat.dvd_gcd ⟨k₂, by omega⟩ ⟨k₁, by omega⟩
    rw [han.2.gcd_eq_one] at hdvd
    omega
  · exact hs_odd

/-- When $b \ge 2$ is even, every $b$-anti-Niven $(b - 1)$-AP has length at most $2b + 1$. -/
theorem isAntiNivenAP_sub_one_length_le_of_even {b n t : ℕ} (hb : 2 ≤ b) (heven : Even b)
    (hap : IsAntiNivenAP b n (b - 1) t) : t ≤ 2 * b + 1 := by
  by_contra hgt
  rw [isAntiNivenAP_iff] at hap
  rcases hap with ⟨_, _, _, hterm⟩
  rcases heven with ⟨kb, hkb⟩
  have hb2_even : b - 2 = 2 * (kb - 1) := by omega
  let j₀ := n % b
  let a := n / b + j₀
  have hj₀_lt : j₀ < b := Nat.mod_lt n (by omega)
  have hj₀_eq : n + j₀ * (b - 1) = a * b := by
    have hdiv : j₀ + b * (n / b) = n := Nat.mod_add_div n b
    have hb1 : 1 + (b - 1) = b := by omega
    calc
      n + j₀ * (b - 1) = (j₀ + b * (n / b)) + j₀ * (b - 1) := by rw [hdiv]
      _ = b * (n / b) + j₀ * (1 + (b - 1)) := by ring
      _ = b * (n / b) + j₀ * b := by rw [hb1]
      _ = a * b := by ring
  have ha_odd : Odd (digitSum b a) := by
    have h0 : IsAntiNiven b (a * b) := hj₀_eq ▸ hterm j₀ (by omega)
    have h0_even : Even (a * b) := ⟨a * kb, by rw [hkb]; ring⟩
    simpa only [digitSum_mul_base' hb] using odd_digitSum_of_isAntiNiven_of_even h0_even h0
  have ha1_odd : Odd (digitSum b (a + 1)) := by
    have h2b1 : 2 * (b - 1) = b + (b - 2) := by omega
    have hj₂_eq : n + (j₀ + 2) * (b - 1) = (a + 1) * b + (b - 2) := by
      calc
        n + (j₀ + 2) * (b - 1) = (n + j₀ * (b - 1)) + 2 * (b - 1) := by ring
        _ = a * b + (b + (b - 2)) := by rw [hj₀_eq, h2b1]
        _ = (a + 1) * b + (b - 2) := by ring
    have h2 : IsAntiNiven b ((a + 1) * b + (b - 2)) := hj₂_eq ▸ hterm (j₀ + 2) (by omega)
    have h2_even : Even ((a + 1) * b + (b - 2)) :=
      ⟨(a + 1) * kb + (kb - 1), by rw [hb2_even, hkb]; ring⟩
    have hsum_odd := odd_digitSum_of_isAntiNiven_of_even h2_even h2
    rw [digitSum_base_mul_add hb (by omega)] at hsum_odd
    rcases hsum_odd with ⟨u, hu⟩
    exact ⟨u - (kb - 1), by omega⟩
  have hdvd_a1 : b ∣ a + 1 := by
    by_contra hnd
    have hsucc := digitSum_succ_of_not_dvd hb hnd
    rcases ha_odd with ⟨u₁, hu₁⟩
    rcases ha1_odd with ⟨u₂, hu₂⟩
    omega
  rcases hdvd_a1 with ⟨_ | c, hc'⟩
  · exact absurd hc' (by simp)
  · have ha_eq : a = c * b + (b - 1) := by
      have h1 : a + 1 = c * b + b := by
        calc
          a + 1 = b * (c + 1) := hc'
          _ = c * b + b := by ring
      omega
    have h2b1 : 2 * (b - 1) = b + (b - 2) := by omega
    have hc1_odd : Odd (digitSum b (c + 1)) := by
      have hjb_eq : n + (j₀ + b) * (b - 1) = ((c + 1) * b + (b - 2)) * b := by
        calc
          n + (j₀ + b) * (b - 1) = (n + j₀ * (b - 1)) + b * (b - 1) := by ring
          _ = (c * b + (b - 1)) * b + b * (b - 1) := by rw [hj₀_eq, ha_eq]
          _ = c * b ^ 2 + (2 * (b - 1)) * b := by ring
          _ = c * b ^ 2 + (b + (b - 2)) * b := by rw [h2b1]
          _ = ((c + 1) * b + (b - 2)) * b := by ring
      have hb_term : IsAntiNiven b (((c + 1) * b + (b - 2)) * b) :=
        hjb_eq ▸ hterm (j₀ + b) (by omega)
      have hb_even : Even (((c + 1) * b + (b - 2)) * b) :=
        ⟨((c + 1) * b + (b - 2)) * kb, by rw [hkb]; ring⟩
      have hsum_odd := odd_digitSum_of_isAntiNiven_of_even hb_even hb_term
      rw [digitSum_mul_base' hb, digitSum_base_mul_add hb (by omega)] at hsum_odd
      rcases hsum_odd with ⟨u, hu⟩
      exact ⟨u - (kb - 1), by omega⟩
    have hjb2_eq : n + (j₀ + b + 2) * (b - 1) = ((c + 1) * b + (b - 1)) * b + (b - 2) := by
      have hb21 : b - 2 + 1 = b - 1 := by omega
      calc
        n + (j₀ + b + 2) * (b - 1) = (n + j₀ * (b - 1)) + (b + 2) * (b - 1) := by ring
        _ = (c * b + (b - 1)) * b + (b + 2) * (b - 1) := by rw [hj₀_eq, ha_eq]
        _ = c * b ^ 2 + (2 * (b - 1)) * b + (2 * (b - 1)) := by ring
        _ = c * b ^ 2 + (b + (b - 2)) * b + (b + (b - 2)) := by rw [h2b1]
        _ = c * b ^ 2 + b ^ 2 + (b - 2 + 1) * b + (b - 2) := by ring
        _ = ((c + 1) * b + (b - 1)) * b + (b - 2) := by rw [hb21]; ring
    have hbad : IsAntiNiven b (((c + 1) * b + (b - 1)) * b + (b - 2)) :=
      hjb2_eq ▸ hterm (j₀ + b + 2) (by omega)
    have hbad_even : Even (((c + 1) * b + (b - 1)) * b + (b - 2)) :=
      ⟨((c + 1) * b + (b - 1)) * kb + (kb - 1), by rw [hb2_even, hkb]; ring⟩
    have hbad_odd := odd_digitSum_of_isAntiNiven_of_even hbad_even hbad
    rw [digitSum_base_mul_add hb (by omega), digitSum_base_mul_add hb (by omega)] at hbad_odd
    rcases hc1_odd with ⟨u₁, hu₁⟩
    rcases hbad_odd with ⟨u₂, hu₂⟩
    omega

private lemma digitSum_sq_mul_add_mul_sub_one_eq_one {b c j : ℕ} (hb : 2 ≤ b) (hnd : ¬ b ∣ c + 1)
    (hj1 : 1 ≤ j) (hj2 : j ≤ 2 * b) (hjne : j ≠ b + 1) :
    digitSum b (c * b ^ 2 + j * (b - 1)) = digitSum b c + (b - 1) := by
  by_cases hj_le : j ≤ b
  · let u := j - 1
    let v := b - j
    have hj_eq : j = u + 1 := by omega
    have hb_eq : b = u + v + 1 := by omega
    have hb1_eq : b - 1 = u + v := by omega
    have hsplit : c * b ^ 2 + j * (b - 1) = (c * b + u) * b + v := by
      rw [hj_eq, hb1_eq, hb_eq]
      ring
    rw [hsplit, digitSum_base_mul_add hb (by omega), digitSum_base_mul_add hb (by omega)]
    omega
  · let u := j - (b + 2)
    let v := 2 * b - j
    have hb_eq : b = u + v + 2 := by omega
    have hb1_eq : b - 1 = u + v + 1 := by omega
    have hj_eq : j = 2 * u + v + 4 := by omega
    have hsplit : c * b ^ 2 + j * (b - 1) = ((c + 1) * b + u) * b + v := by
      rw [hj_eq, hb1_eq, hb_eq]
      ring
    rw [hsplit, digitSum_base_mul_add hb (by omega), digitSum_base_mul_add hb (by omega),
      digitSum_succ_of_not_dvd hb hnd]
    omega

private lemma digitSum_sq_mul_add_mul_sub_one_eq_two {b c j : ℕ} (hb : 2 ≤ b) (hnd : ¬ b ∣ c + 1)
    (hj : j = b + 1 ∨ j = 2 * b + 1) :
    digitSum b (c * b ^ 2 + j * (b - 1)) = digitSum b c + 2 * (b - 1) := by
  rcases hj with rfl | rfl
  · let w := b - 1
    have hb_eq : b = w + 1 := by omega
    have hsplit : c * b ^ 2 + (b + 1) * (b - 1) = (c * b + w) * b + w := by
      change c * b ^ 2 + (b + 1) * w = (c * b + w) * b + w
      rw [hb_eq]
      ring
    rw [hsplit, digitSum_base_mul_add hb (by omega), digitSum_base_mul_add hb (by omega)]
    omega
  · let w := b - 2
    have hb_eq : b = w + 2 := by omega
    have hb1_eq : b - 1 = w + 1 := by omega
    have hsplit : c * b ^ 2 + (2 * b + 1) * (b - 1) = ((c + 1) * b + w) * b + (w + 1) := by
      rw [hb1_eq, hb_eq]
      ring
    rw [hsplit, digitSum_base_mul_add hb (by omega), digitSum_base_mul_add hb (by omega),
      digitSum_succ_of_not_dvd hb hnd]
    omega

private def rPlusTwo (N m k : ℕ) : ℕ :=
  let u := 4 * m * (k + 1)
  if N % 2 = 1 then
    if k < N / 2 then (u + 1) * (m - 1) else u * (m - 1)
  else
    if k < N / 2 - 1 then (u + 1) * (m - 1)
    else if k < 2 * (N / 2) - 2 then u * (m - 1)
    else u * (m - 1) + 1

private lemma rPlusTwo_eq (N m k : ℕ) :
    rPlusTwo N m k =
      if N % 2 = 1 then
        if k < N / 2 then (4 * m * (k + 1) + 1) * (m - 1) else 4 * m * (k + 1) * (m - 1)
      else
        if k < N / 2 - 1 then (4 * m * (k + 1) + 1) * (m - 1)
        else if k < 2 * (N / 2) - 2 then 4 * m * (k + 1) * (m - 1)
        else 4 * m * (k + 1) * (m - 1) + 1 :=
  rfl

private def rSeq (N m k : ℕ) : ℕ :=
  rPlusTwo N m k - 2

private lemma rPlusTwo_bounds {N m k : ℕ} (hm : 2 ≤ m) :
    4 * m * (k + 1) * (m - 1) ≤ rPlusTwo N m k ∧
      rPlusTwo N m k ≤ (4 * m * (k + 1) + 1) * (m - 1) := by
  have hstep : 4 * m * (k + 1) * (m - 1) + 1 ≤ (4 * m * (k + 1) + 1) * (m - 1) := by
    calc
      4 * m * (k + 1) * (m - 1) + 1 ≤ 4 * m * (k + 1) * (m - 1) + (m - 1) := by omega
      _ = (4 * m * (k + 1) + 1) * (m - 1) := by ring
  rw [rPlusTwo_eq]
  split_ifs <;> omega

private lemma eight_le_rPlusTwo {N m k : ℕ} (hm : 2 ≤ m) : 8 ≤ rPlusTwo N m k := by
  have hle := (rPlusTwo_bounds (N := N) (k := k) hm).1
  have h1 : 8 ≤ 4 * m * (k + 1) :=
    le_trans (by omega : 8 ≤ 4 * m) (Nat.le_mul_of_pos_right (4 * m) (by omega))
  have h8 : 8 ≤ 4 * m * (k + 1) * (m - 1) :=
    le_trans h1 (Nat.le_mul_of_pos_right (4 * m * (k + 1)) (by omega))
  omega

private lemma rSeq_pos {N m k : ℕ} (hm : 2 ≤ m) : 1 ≤ rSeq N m k := by
  have h8 := eight_le_rPlusTwo (N := N) (k := k) hm
  change 1 ≤ rPlusTwo N m k - 2
  omega

private lemma rSeq_add_two {N m k : ℕ} (hm : 2 ≤ m) : rSeq N m k + 2 = rPlusTwo N m k := by
  have h8 := eight_le_rPlusTwo (N := N) (k := k) hm
  change rPlusTwo N m k - 2 + 2 = rPlusTwo N m k
  omega

private lemma rSeq_gap {N m k₁ k₂ : ℕ} (hm : 2 ≤ m) (hlt : k₁ < k₂) :
    rSeq N m k₁ + m + 1 ≤ rSeq N m k₂ := by
  have hb₁ := (rPlusTwo_bounds (N := N) (k := k₁) hm).2
  have hb₂ := (rPlusTwo_bounds (N := N) (k := k₂) hm).1
  have h8₁ := eight_le_rPlusTwo (N := N) (k := k₁) hm
  have h8₂ := eight_le_rPlusTwo (N := N) (k := k₂) hm
  have hmul_k : 4 * m * (k₁ + 2) * (m - 1) ≤ 4 * m * (k₂ + 1) * (m - 1) :=
    Nat.mul_le_mul_right (m - 1) (Nat.mul_le_mul_left (4 * m) (by omega))
  have h4m : m + 1 ≤ (4 * m - 1) * (m - 1) :=
    le_trans (by omega : m + 1 ≤ 4 * m - 1) (Nat.le_mul_of_pos_right (4 * m - 1) (by omega))
  have hid : 4 * m * (k₁ + 2) = (4 * m * (k₁ + 1) + 1) + (4 * m - 1) := by
    have h1 : 4 * m * (k₁ + 2) = 4 * m * (k₁ + 1) + 4 * m := by ring
    omega
  have hdiff : (4 * m * (k₁ + 1) + 1) * (m - 1) + (m + 1) ≤ 4 * m * (k₁ + 2) * (m - 1) := by
    conv_rhs => rw [hid, Nat.add_mul]
    exact Nat.add_le_add_left h4m _
  change (rPlusTwo N m k₁ - 2) + m + 1 ≤ rPlusTwo N m k₂ - 2
  omega

private def mergedExp (N m : ℕ) (idx : Fin (2 * N)) : ℕ :=
  if idx.1 % 2 = 0 then rSeq N m (idx.1 / 2) else rSeq N m (idx.1 / 2) + m

private lemma strictMono_mergedExp {N m : ℕ} (hm : 2 ≤ m) : StrictMono (mergedExp N m) := by
  intro i j hij
  have hij_val : i.1 < j.1 := hij
  change (if i.1 % 2 = 0 then rSeq N m (i.1 / 2) else rSeq N m (i.1 / 2) + m) <
    (if j.1 % 2 = 0 then rSeq N m (j.1 / 2) else rSeq N m (j.1 / 2) + m)
  by_cases hdiv : i.1 / 2 = j.1 / 2
  · have hi0 : i.1 % 2 = 0 := by omega
    have hj1 : ¬ j.1 % 2 = 0 := by omega
    simp only [hi0, hj1, ↓reduceIte, hdiv]
    omega
  · have hgap := rSeq_gap (N := N) hm (by omega : i.1 / 2 < j.1 / 2)
    split_ifs <;> omega

private lemma sum_pow_mergedExp (b N m : ℕ) :
    (∑ idx : Fin (2 * N), b ^ mergedExp N m idx) =
      (∑ i : Fin N, b ^ rSeq N m i.1) * (b ^ m + 1) := by
  have hgen : ∀ n : ℕ,
      (∑ idx : Fin (2 * n),
        b ^ (if idx.1 % 2 = 0 then rSeq N m (idx.1 / 2) else rSeq N m (idx.1 / 2) + m)) =
      (∑ i : Fin n, b ^ rSeq N m i.1) * (b ^ m + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      change (∑ idx : Fin ((2 * n + 1) + 1),
        b ^ (if idx.1 % 2 = 0 then rSeq N m (idx.1 / 2) else rSeq N m (idx.1 / 2) + m)) =
        (∑ i : Fin (n + 1), b ^ rSeq N m i.1) * (b ^ m + 1)
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
        Fin.sum_univ_castSucc (n := n)]
      simp only [Fin.val_last, Fin.val_castSucc]
      have hmod0 : (2 * n) % 2 = 0 := by omega
      have hne1 : ¬ (2 * n + 1) % 2 = 0 := by omega
      have hdiv0 : (2 * n) / 2 = n := by omega
      have hdiv1 : (2 * n + 1) / 2 = n := by omega
      simp only [ih, hmod0, hne1, ↓reduceIte, hdiv0, hdiv1, pow_add]
      ring
  exact hgen N

private lemma coprime_pow_add_one_of_le_two_mul {b m x : ℕ} (hb : 2 ≤ b) (heven : Even b)
    (hm : 2 ≤ m)
    (hmod : b ^ (m + 1) ≡ b [MOD ∏ p ∈ (Finset.range (2 * b + 1)).filter Nat.Prime, p])
    (hx1 : 1 ≤ x) (hx2 : x ≤ 2 * b) : (b ^ m + 1).Coprime x := by
  by_contra hncop
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hncop
  have hpP : p ∣ b ^ m + 1 := dvd_trans hpg (Nat.gcd_dvd_left _ _)
  have hpx : p ∣ x := dvd_trans hpg (Nat.gcd_dvd_right _ _)
  have hple : p ≤ 2 * b := le_trans (Nat.le_of_dvd (by omega) hpx) hx2
  have hpQ : p ∈ (Finset.range (2 * b + 1)).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
  have hp_prod : p ∣ ∏ q ∈ (Finset.range (2 * b + 1)).filter Nat.Prime, q :=
    Finset.dvd_prod_of_mem (fun q ↦ q) hpQ
  have hbm_pos : 1 ≤ b ^ m := Nat.one_le_pow m b (by omega)
  have hb_le : b ≤ b ^ (m + 1) := by
    calc
      b = b * 1 := (mul_one b).symm
      _ ≤ b * b ^ m := Nat.mul_le_mul_left b hbm_pos
      _ = b ^ (m + 1) := (pow_succ' b m).symm
  have hdvd_diff : (∏ q ∈ (Finset.range (2 * b + 1)).filter Nat.Prime, q) ∣ b ^ (m + 1) - b :=
    (Nat.modEq_iff_dvd' hb_le).mp hmod.symm
  have hdiff_eq : b ^ (m + 1) - b = b * (b ^ m - 1) := by
    have hadd : b * (b ^ m - 1) + b = b ^ (m + 1) := by
      calc
        b * (b ^ m - 1) + b = b * (b ^ m - 1 + 1) := by ring
        _ = b * b ^ m := by rw [Nat.sub_add_cancel hbm_pos]
        _ = b ^ (m + 1) := (pow_succ' b m).symm
    omega
  have hp_mul : p ∣ b * (b ^ m - 1) := hdiff_eq ▸ dvd_trans hp_prod hdvd_diff
  rcases hp.dvd_mul.mp hp_mul with hpb | hp_bm1
  · have hm_eq : m = (m - 1) + 1 := by omega
    have hp_bm : p ∣ b ^ m := by
      rw [hm_eq, pow_succ']
      exact dvd_mul_of_dvd_left hpb _
    have hp1 : p ∣ (b ^ m + 1) - b ^ m := Nat.dvd_sub hpP hp_bm
    have hp_le1 : p ≤ 1 := Nat.le_of_dvd Nat.one_pos (by simpa using hp1)
    have hp2 := hp.two_le
    omega
  · have hp2_dvd : p ∣ (b ^ m + 1) - (b ^ m - 1) := Nat.dvd_sub hpP hp_bm1
    have hsub2 : (b ^ m + 1) - (b ^ m - 1) = 2 := by omega
    rw [hsub2] at hp2_dvd
    have hp_le2 : p ≤ 2 := Nat.le_of_dvd (by omega) hp2_dvd
    have hp_ge2 := hp.two_le
    have hp_eq2 : p = 2 := by omega
    subst hp_eq2
    rcases heven with ⟨kb, hkb⟩
    have hm_eq : m = (m - 1) + 1 := by omega
    have h2_bm : 2 ∣ b ^ m := by
      refine ⟨kb * b ^ (m - 1), ?_⟩
      calc
        b ^ m = b * b ^ (m - 1) := by conv_lhs => rw [hm_eq, pow_succ']
        _ = 2 * (kb * b ^ (m - 1)) := by rw [hkb]; ring
    have h2_1 : 2 ∣ (b ^ m + 1) - b ^ m := Nat.dvd_sub hpP h2_bm
    omega

private lemma int_modEq_sum {ι : Type*} (s : Finset ι) {f g : ι → ℤ} {q : ℤ}
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD q]) :
    (∑ i ∈ s, f i) ≡ (∑ i ∈ s, g i) [ZMOD q] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    exact (h a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma sum_fin_ite_lt {M A : ℕ} (hA : A ≤ M) (x y : ℤ) :
    (∑ i : Fin M, if i.1 < A then x else y) = (A : ℤ) * x + ((M - A : ℕ) : ℤ) * y := by
  induction M with
  | zero =>
    have hA0 : A = 0 := by omega
    subst hA0
    simp
  | succ M ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    by_cases hAM : A ≤ M
    · have hnot : ¬ M < A := by omega
      have hsub : M + 1 - A = (M - A) + 1 := by omega
      simp only [ih hAM, hnot, ↓reduceIte, hsub]
      push_cast
      ring
    · have hA_eq : A = M + 1 := by omega
      subst hA_eq
      have hall : ∀ i : Fin M, (if i.1 < M + 1 then x else y) = x := fun i ↦ by
        have hlt : i.1 < M + 1 := by omega
        simp only [hlt, ↓reduceIte]
      simp only [hall, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        lt_add_iff_pos_right, zero_lt_one, ↓reduceIte, tsub_self, Nat.cast_zero, zero_mul,
        add_zero]
      push_cast
      ring

private lemma sum_pow_rPlusTwo_modEq {b N m q : ℕ} (hN : 2 ≤ N)
    (hbm1 : (b : ℤ) ^ (m - 1) ≡ -1 [ZMOD (q : ℤ)]) :
    (∑ i : Fin N, (b : ℤ) ^ rPlusTwo N m i.1) ≡
      (if N % 2 = 1 then 1 else 2 * (b : ℤ)) [ZMOD (q : ℤ)] := by
  have hterm_odd : ∀ k : ℕ,
      (b : ℤ) ^ ((4 * m * (k + 1) + 1) * (m - 1)) ≡ -1 [ZMOD (q : ℤ)] := fun k ↦ by
    have hexp : (4 * m * (k + 1) + 1) * (m - 1) = (m - 1) * (2 * (2 * m * (k + 1)) + 1) := by ring
    rw [hexp, pow_mul]
    have hneg : (-1 : ℤ) ^ (2 * (2 * m * (k + 1)) + 1) = -1 := by
      rw [pow_succ, pow_mul]
      norm_num
    simpa only [hneg] using hbm1.pow (2 * (2 * m * (k + 1)) + 1)
  have hterm_even : ∀ k : ℕ,
      (b : ℤ) ^ (4 * m * (k + 1) * (m - 1)) ≡ 1 [ZMOD (q : ℤ)] := fun k ↦ by
    have hexp : 4 * m * (k + 1) * (m - 1) = (m - 1) * (2 * (2 * m * (k + 1))) := by ring
    rw [hexp, pow_mul]
    have hpos : (-1 : ℤ) ^ (2 * (2 * m * (k + 1))) = 1 := by
      rw [pow_mul]
      norm_num
    simpa only [hpos] using hbm1.pow (2 * (2 * m * (k + 1)))
  have hterm_b : ∀ k : ℕ,
      (b : ℤ) ^ (4 * m * (k + 1) * (m - 1) + 1) ≡ (b : ℤ) [ZMOD (q : ℤ)] := fun k ↦ by
    rw [pow_succ]
    simpa only [one_mul] using (hterm_even k).mul_right (b : ℤ)
  by_cases hoddN : N % 2 = 1
  · simp only [hoddN, ↓reduceIte]
    let K := N / 2
    have hN_eq : N = 2 * K + 1 := by omega
    have hsum_mod : (∑ i : Fin N, (b : ℤ) ^ rPlusTwo N m i.1) ≡
        (∑ i : Fin N, if i.1 < K then (-1 : ℤ) else 1) [ZMOD (q : ℤ)] := by
      refine int_modEq_sum Finset.univ fun i _ ↦ ?_
      rw [rPlusTwo_eq]
      simp only [hoddN, ↓reduceIte]
      split_ifs with hlt
      · exact hterm_odd i.1
      · exact hterm_even i.1
    rw [sum_fin_ite_lt (by omega)] at hsum_mod
    have hsub : N - K = K + 1 := by omega
    rw [hsub] at hsum_mod
    have hval : (K : ℤ) * (-1) + ((K + 1 : ℕ) : ℤ) * 1 = 1 := by push_cast; ring
    rwa [hval] at hsum_mod
  · simp only [hoddN, ↓reduceIte]
    let K := N / 2
    have hK_pos : 1 ≤ K := by omega
    have hN_eq : N = 2 * K := by omega
    have hsum_mod : (∑ i : Fin N, (b : ℤ) ^ rPlusTwo N m i.1) ≡
        (∑ i : Fin N,
          if i.1 < K - 1 then (-1 : ℤ)
          else if i.1 < 2 * K - 2 then 1 else (b : ℤ)) [ZMOD (q : ℤ)] := by
      refine int_modEq_sum Finset.univ fun i _ ↦ ?_
      rw [rPlusTwo_eq]
      simp only [hoddN, ↓reduceIte]
      split_ifs with hlt1 hlt2
      · exact hterm_odd i.1
      · exact hterm_even i.1
      · exact hterm_b i.1
    have hsplit_ite : (∑ i : Fin N,
          if i.1 < K - 1 then (-1 : ℤ)
          else if i.1 < 2 * K - 2 then 1 else (b : ℤ)) =
        (∑ i : Fin N, if i.1 < K - 1 then (-2 : ℤ) else 0) +
          (∑ i : Fin N, if i.1 < 2 * K - 2 then (1 : ℤ) else (b : ℤ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> omega
    rw [hsplit_ite, sum_fin_ite_lt (by omega), sum_fin_ite_lt (by omega)] at hsum_mod
    have h2K : 2 * K - 2 = 2 * (K - 1) := by omega
    have hsubN : N - (2 * K - 2) = 2 := by omega
    rw [hsubN, h2K] at hsum_mod
    have hval : ((K - 1 : ℕ) : ℤ) * (-2) + ((N - (K - 1) : ℕ) : ℤ) * 0 +
        (((2 * (K - 1) : ℕ) : ℤ) * 1 + ((2 : ℕ) : ℤ) * (b : ℤ)) = 2 * (b : ℤ) := by
      push_cast
      ring
    rwa [hval] at hsum_mod

private lemma coprime_mul_add_right {d k r : ℕ} (h : d.Coprime r) : d.Coprime (k * d + r) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have hd_mul : Nat.gcd d (k * d + r) ∣ k * d := dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) k
  have hd_r : Nat.gcd d (k * d + r) ∣ r := (Nat.dvd_add_right hd_mul).mp (Nat.gcd_dvd_right _ _)
  exact Nat.eq_one_of_dvd_one (h.gcd_eq_one ▸ Nat.dvd_gcd (Nat.gcd_dvd_left _ _) hd_r)

private lemma coprime_pow_pred_add_one_term {b m N j : ℕ} (hb : 2 ≤ b) (heven : Even b)
    (hm : 2 ≤ m) (hN : 2 ≤ N)
    (hmod : b ^ (m + 1) ≡ b [MOD ∏ p ∈ (Finset.range (2 * b + 1)).filter Nat.Prime, p])
    (hPb1 : (b ^ m + 1) + (b - 1) = b * (b ^ (m - 1) + 1))
    (hj_two : j = b + 1 ∨ j = 2 * b + 1) :
    (b ^ (m - 1) + 1).Coprime
      (((∑ i : Fin N, b ^ rSeq N m i.1) * (b ^ m + 1)) * b ^ 2 + j * (b - 1)) := by
  let P := b ^ m + 1
  let c := (∑ i : Fin N, b ^ rSeq N m i.1) * P
  change (b ^ (m - 1) + 1).Coprime (c * b ^ 2 + j * (b - 1))
  by_contra hncop
  obtain ⟨q, hq, hqg⟩ := Nat.exists_prime_and_dvd hncop
  have hq_bm1 : q ∣ b ^ (m - 1) + 1 := dvd_trans hqg (Nat.gcd_dvd_left _ _)
  have hq_term : q ∣ c * b ^ 2 + j * (b - 1) := dvd_trans hqg (Nat.gcd_dvd_right _ _)
  have hm1_eq : m - 1 = (m - 2) + 1 := by omega
  have hq_ndvd_2 : ¬ q ∣ 2 := by
    intro hq2
    have hq_le2 : q ≤ 2 := Nat.le_of_dvd (by omega) hq2
    have hq_ge2 := hq.two_le
    have hq_eq2 : q = 2 := by omega
    subst hq_eq2
    rcases heven with ⟨kb, hkb⟩
    have h2_bm1 : 2 ∣ b ^ (m - 1) := by
      refine ⟨kb * b ^ (m - 2), ?_⟩
      calc
        b ^ (m - 1) = b * b ^ (m - 2) := by conv_lhs => rw [hm1_eq, pow_succ']
        _ = 2 * (kb * b ^ (m - 2)) := by rw [hkb]; ring
    have h2_1 : 2 ∣ (b ^ (m - 1) + 1) - b ^ (m - 1) := Nat.dvd_sub hq_bm1 h2_bm1
    omega
  have hq_ndvd_b : ¬ q ∣ b := by
    intro hqb
    have hq_pow : q ∣ b ^ (m - 1) := by
      rw [hm1_eq, pow_succ']
      exact dvd_mul_of_dvd_left hqb _
    have hq1 : q ∣ (b ^ (m - 1) + 1) - b ^ (m - 1) := Nat.dvd_sub hq_bm1 hq_pow
    have hle1 : q ≤ 1 := Nat.le_of_dvd Nat.one_pos (by simpa using hq1)
    have hq2 := hq.two_le
    omega
  have hq_ndvd_b1 : ¬ q ∣ b - 1 := by
    intro hqb1
    have hq_Pb1 : q ∣ P + (b - 1) := hPb1 ▸ dvd_mul_of_dvd_right hq_bm1 b
    have hq_P : q ∣ (P + (b - 1)) - (b - 1) := Nat.dvd_sub hq_Pb1 hqb1
    rw [Nat.add_sub_cancel] at hq_P
    have hq_le : q ≤ 2 * b := le_trans (Nat.le_of_dvd (by omega) hqb1) (by omega)
    have hcop_Pq := coprime_pow_add_one_of_le_two_mul hb heven hm hmod hq.one_lt.le hq_le
    have hq1 : q ∣ 1 := hcop_Pq.gcd_eq_one ▸ Nat.dvd_gcd hq_P (dvd_refl q)
    have hle1 : q ≤ 1 := Nat.le_of_dvd Nat.one_pos hq1
    have hq2 := hq.two_le
    omega
  obtain ⟨u, hu⟩ := hq_bm1
  have hbm1_zmod : (b : ℤ) ^ (m - 1) ≡ -1 [ZMOD (q : ℤ)] := by
    refine Int.modEq_iff_dvd.mpr ⟨-(u : ℤ), ?_⟩
    have hu_z : ((b ^ (m - 1) + 1 : ℕ) : ℤ) = (q : ℤ) * (u : ℤ) := by exact_mod_cast hu
    push_cast at hu_z
    linarith
  have hP_zmod : (P : ℤ) ≡ 1 - (b : ℤ) [ZMOD (q : ℤ)] := by
    have hPbu : P + (b - 1) = q * (b * u) := by rw [hPb1, hu]; ring
    refine Int.modEq_iff_dvd.mpr ⟨-((b * u : ℕ) : ℤ), ?_⟩
    have hPb1_z : ((P + (b - 1) : ℕ) : ℤ) = (q : ℤ) * ((b * u : ℕ) : ℤ) := by exact_mod_cast hPbu
    rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one] at hPb1_z
    linarith
  have hcb2_eq : c * b ^ 2 = (∑ i : Fin N, b ^ rPlusTwo N m i.1) * P := by
    calc
      c * b ^ 2 = (∑ i : Fin N, b ^ rSeq N m i.1) * b ^ 2 * P := by
        change (∑ i : Fin N, b ^ rSeq N m i.1) * P * b ^ 2 = _
        ring
      _ = (∑ i : Fin N, b ^ rSeq N m i.1 * b ^ 2) * P := by rw [Finset.sum_mul]
      _ = (∑ i : Fin N, b ^ rPlusTwo N m i.1) * P := by
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← pow_add, rSeq_add_two hm]
  have hS_mod := sum_pow_rPlusTwo_modEq hN hbm1_zmod
  have hterm_zero : ((c * b ^ 2 + j * (b - 1) : ℕ) : ℤ) ≡ 0 [ZMOD (q : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (Int.ofNat_dvd.mpr hq_term)
  have hterm_z : ((c * b ^ 2 + j * (b - 1) : ℕ) : ℤ) =
      (∑ i : Fin N, (b : ℤ) ^ rPlusTwo N m i.1) * (P : ℤ) + (j : ℤ) * ((b : ℤ) - 1) := by
    rw [hcb2_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
    push_cast
    rfl
  split_ifs at hS_mod with hoddN
  · rcases hj_two with hjb1 | hj2b1
    · have hmod_res : ((c * b ^ 2 + j * (b - 1) : ℕ) : ℤ) ≡
          (b : ℤ) * ((b : ℤ) - 1) [ZMOD (q : ℤ)] := by
        rw [hterm_z, hjb1, Nat.cast_add, Nat.cast_one]
        have h1 := (hS_mod.mul hP_zmod).add_right (((b : ℤ) + 1) * ((b : ℤ) - 1))
        have hid : (1 : ℤ) * (1 - (b : ℤ)) + ((b : ℤ) + 1) * ((b : ℤ) - 1) =
            (b : ℤ) * ((b : ℤ) - 1) := by ring
        rwa [hid] at h1
      have hdvd_z : (q : ℤ) ∣ ((b * (b - 1) : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
        exact Int.modEq_zero_iff_dvd.mp (hterm_zero.symm.trans hmod_res).symm
      rcases hq.dvd_mul.mp (Int.ofNat_dvd.mp hdvd_z) with hqb | hqb1
      · exact hq_ndvd_b hqb
      · exact hq_ndvd_b1 hqb1
    · have hmod_res : ((c * b ^ 2 + j * (b - 1) : ℕ) : ℤ) ≡
          2 * (b : ℤ) * ((b : ℤ) - 1) [ZMOD (q : ℤ)] := by
        rw [hterm_z, hj2b1]
        push_cast
        have h1 := (hS_mod.mul hP_zmod).add_right ((2 * (b : ℤ) + 1) * ((b : ℤ) - 1))
        have hid : (1 : ℤ) * (1 - (b : ℤ)) + (2 * (b : ℤ) + 1) * ((b : ℤ) - 1) =
            2 * (b : ℤ) * ((b : ℤ) - 1) := by ring
        rwa [hid] at h1
      have hdvd_z : (q : ℤ) ∣ ((2 * b * (b - 1) : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
        exact Int.modEq_zero_iff_dvd.mp (hterm_zero.symm.trans hmod_res).symm
      rcases hq.dvd_mul.mp (Int.ofNat_dvd.mp hdvd_z) with hq2b | hqb1
      · rcases hq.dvd_mul.mp hq2b with hq2 | hqb
        · exact hq_ndvd_2 hq2
        · exact hq_ndvd_b hqb
      · exact hq_ndvd_b1 hqb1
  · rcases hj_two with hjb1 | hj2b1
    · have hmod_res : ((c * b ^ 2 + j * (b - 1) : ℕ) : ℤ) ≡
          -(((b : ℤ) - 1) ^ 2) [ZMOD (q : ℤ)] := by
        rw [hterm_z, hjb1, Nat.cast_add, Nat.cast_one]
        have h1 := (hS_mod.mul hP_zmod).add_right (((b : ℤ) + 1) * ((b : ℤ) - 1))
        have hid : 2 * (b : ℤ) * (1 - (b : ℤ)) + ((b : ℤ) + 1) * ((b : ℤ) - 1) =
            -(((b : ℤ) - 1) ^ 2) := by ring
        rwa [hid] at h1
      have hdvd_neg : (q : ℤ) ∣ -(((b : ℤ) - 1) ^ 2) :=
        Int.modEq_zero_iff_dvd.mp (hterm_zero.symm.trans hmod_res).symm
      have hdvd_z : (q : ℤ) ∣ (((b - 1) ^ 2 : ℕ) : ℤ) := by
        rw [Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
        exact dvd_neg.mp hdvd_neg
      exact hq_ndvd_b1 (hq.dvd_of_dvd_pow (Int.ofNat_dvd.mp hdvd_z))
    · have hmod_res : ((c * b ^ 2 + j * (b - 1) : ℕ) : ℤ) ≡
          (b : ℤ) - 1 [ZMOD (q : ℤ)] := by
        rw [hterm_z, hj2b1]
        push_cast
        have h1 := (hS_mod.mul hP_zmod).add_right ((2 * (b : ℤ) + 1) * ((b : ℤ) - 1))
        have hid : 2 * (b : ℤ) * (1 - (b : ℤ)) + (2 * (b : ℤ) + 1) * ((b : ℤ) - 1) =
            (b : ℤ) - 1 := by ring
        rwa [hid] at h1
      have hdvd_z : (q : ℤ) ∣ ((b - 1 : ℕ) : ℤ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one]
        exact Int.modEq_zero_iff_dvd.mp (hterm_zero.symm.trans hmod_res).symm
      exact hq_ndvd_b1 (Int.ofNat_dvd.mp hdvd_z)

/-- When $b \ge 2$ is even, there exist infinitely many positive integers $n$ such that
$\{n + j(b - 1) : 0 \le j < 2b + 1\}$ is a $b$-anti-Niven $(b - 1)$-AP of length $2b + 1$. -/
theorem infinite_isAntiNivenAP_sub_one_of_even {b : ℕ} (hb : 2 ≤ b) (heven : Even b) :
    {n : ℕ | IsAntiNivenAP b n (b - 1) (2 * b + 1)}.Infinite := by
  let Q := (Finset.range (2 * b + 1)).filter Nat.Prime
  have hQ : ∀ p ∈ Q, p.Prime := fun p hp ↦ (Finset.mem_filter.mp hp).2
  let M := {m : ℕ | 2 ≤ m ∧ b ^ (m + 1) ≡ b [MOD ∏ p ∈ Q, p]}
  have hM_inf : M.Infinite := infinite_two_le_pow_succ_modEq_self_prod_primes hb hQ
  let P_of : ℕ → ℕ := fun m ↦ b ^ m + 1
  let N_of : ℕ → ℕ := fun m ↦ (P_of m - b + 1) / 2
  let c_of : ℕ → ℕ := fun m ↦ (∑ i : Fin (N_of m), b ^ rSeq (N_of m) m i.1) * P_of m
  let n_of : ℕ → ℕ := fun m ↦ c_of m * b ^ 2 + (b - 1)
  have h2b_le_sq : 2 * b ≤ b ^ 2 := by
    calc
      2 * b ≤ b * b := Nat.mul_le_mul_right b hb
      _ = b ^ 2 := (sq b).symm
  have hc_digitSum : ∀ m : ℕ, 2 ≤ m → digitSum b (c_of m) = P_of m - b + 1 ∧ 2 ≤ N_of m := by
    intro m hm
    rcases heven with ⟨kb, hkb⟩
    have hbm_ge : b + 2 ≤ b ^ m := by
      have h2 : b ^ 2 ≤ b ^ m := Nat.pow_le_pow_right (by omega) hm
      omega
    have hm_eq : m = (m - 1) + 1 := by omega
    have hbm_even : b ^ m = 2 * (kb * b ^ (m - 1)) := by
      calc
        b ^ m = b * b ^ (m - 1) := by conv_lhs => rw [hm_eq, pow_succ']
        _ = 2 * (kb * b ^ (m - 1)) := by rw [hkb]; ring
    have hPb_even : 2 * N_of m = P_of m - b + 1 := by
      change 2 * ((b ^ m + 1 - b + 1) / 2) = b ^ m + 1 - b + 1
      omega
    have hN_ge : 2 ≤ N_of m := by
      change 2 ≤ (b ^ m + 1 - b + 1) / 2
      omega
    have hc_eq : c_of m = ∑ idx : Fin (2 * N_of m), b ^ mergedExp (N_of m) m idx :=
      (sum_pow_mergedExp b (N_of m) m).symm
    rw [hc_eq, digitSum_sum_pow_strictMono hb (strictMono_mergedExp hm), hPb_even]
    exact ⟨rfl, hN_ge⟩
  refine Set.infinite_of_injOn_mapsTo (f := n_of) ?_ ?_ hM_inf
  · intro m₁ hm₁ m₂ hm₂ heq
    have hb2_pos : 0 < b ^ 2 := Nat.pow_pos (by omega)
    have hc_eq : c_of m₁ = c_of m₂ :=
      Nat.eq_of_mul_eq_mul_right hb2_pos (Nat.add_right_cancel heq)
    have hs₁ := (hc_digitSum m₁ hm₁.1).1
    have hs₂ := (hc_digitSum m₂ hm₂.1).1
    have hds_eq : P_of m₁ - b + 1 = P_of m₂ - b + 1 := by rw [← hs₁, ← hs₂, hc_eq]
    have hb_le₁ : b ≤ b ^ m₁ := le_trans (by omega : b ≤ b ^ 2)
      (Nat.pow_le_pow_right (by omega) hm₁.1)
    have hb_le₂ : b ≤ b ^ m₂ := le_trans (by omega : b ≤ b ^ 2)
      (Nat.pow_le_pow_right (by omega) hm₂.1)
    have hpow_eq : b ^ m₁ = b ^ m₂ := by
      change b ^ m₁ + 1 - b + 1 = b ^ m₂ + 1 - b + 1 at hds_eq
      omega
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · exact absurd hpow_eq (ne_of_lt (Nat.pow_lt_pow_right (by omega) hlt))
    · rfl
    · exact absurd hpow_eq (ne_of_gt (Nat.pow_lt_pow_right (by omega) hgt))
  · rintro m ⟨hm, hmod⟩
    obtain ⟨hds_c, hN_ge⟩ := hc_digitSum m hm
    let P := P_of m
    let N := N_of m
    let c := c_of m
    have hb_le_P : b + 3 ≤ P := by
      change b + 3 ≤ b ^ m + 1
      have h2 : b ^ 2 ≤ b ^ m := Nat.pow_le_pow_right (by omega) hm
      omega
    have hnd_c1 : ¬ b ∣ c + 1 := by
      have hb_dvd_sum : b ∣ ∑ i : Fin N, b ^ rSeq N m i.1 := by
        refine Finset.dvd_sum fun i _ ↦ ?_
        have hr_pos := rSeq_pos (N := N) (k := i.1) hm
        have hr_eq : rSeq N m i.1 = (rSeq N m i.1 - 1) + 1 := by omega
        rw [hr_eq, pow_succ']
        exact dvd_mul_right b _
      have hb_dvd_c : b ∣ c := dvd_mul_of_dvd_left hb_dvd_sum P
      intro hb_dvd_c1
      have hb1 : b ∣ (c + 1) - c := Nat.dvd_sub hb_dvd_c1 hb_dvd_c
      have hle1 : b ≤ 1 := Nat.le_of_dvd Nat.one_pos (by simpa using hb1)
      omega
    change IsAntiNivenAP b (c * b ^ 2 + (b - 1)) (b - 1) (2 * b + 1)
    rw [isAntiNivenAP_iff]
    refine ⟨Nat.add_pos_right _ (by omega), by omega, by omega, ?_⟩
    intro k hk
    let j := k + 1
    have hterm_eq : c * b ^ 2 + (b - 1) + k * (b - 1) = c * b ^ 2 + j * (b - 1) := by
      change c * b ^ 2 + (b - 1) + k * (b - 1) = c * b ^ 2 + (k + 1) * (b - 1)
      ring
    rw [hterm_eq, isAntiNiven_iff]
    refine ⟨Nat.add_pos_right _ (Nat.mul_pos (Nat.succ_pos k) (by omega)), ?_⟩
    by_cases hj_two : j = b + 1 ∨ j = 2 * b + 1
    · rw [digitSum_sq_mul_add_mul_sub_one_eq_two hb hnd_c1 hj_two, hds_c]
      have hm_eq : m = (m - 1) + 1 := by omega
      have hPb1 : P + (b - 1) = b * (b ^ (m - 1) + 1) := by
        have hP_eq : P = b * b ^ (m - 1) + 1 := by
          conv_lhs =>
            change b ^ m + 1
            rw [hm_eq, pow_succ']
        rw [hP_eq]
        have hb_pos : 1 ≤ b := by omega
        calc
          b * b ^ (m - 1) + 1 + (b - 1) = b * b ^ (m - 1) + (1 + (b - 1)) := by omega
          _ = b * b ^ (m - 1) + b := by rw [Nat.add_sub_of_le hb_pos]
          _ = b * (b ^ (m - 1) + 1) := by ring
      have hsum_eq : P - b + 1 + 2 * (b - 1) = b * (b ^ (m - 1) + 1) := by
        calc
          P - b + 1 + 2 * (b - 1) = P + (b - 1) := by omega
          _ = b * (b ^ (m - 1) + 1) := hPb1
      rw [hsum_eq]
      refine Nat.Coprime.mul_left ?_
        (coprime_pow_pred_add_one_term hb heven hm hN_ge hmod hPb1 hj_two)
      have hcop_b : b.Coprime (b - 1) := by
        have hsub : 1 * (b - 1) + 1 = b := by omega
        have h1 : (b - 1).Coprime (1 * (b - 1) + 1) :=
          coprime_mul_add_right (Nat.coprime_one_right (b - 1))
        rw [hsub] at h1
        exact h1.symm
      rcases hj_two with hjb1 | hj2b1
      · have hform : c * b ^ 2 + (b + 1) * (b - 1) = (c * b + (b - 1)) * b + (b - 1) := by ring
        rw [hjb1, hform]
        exact coprime_mul_add_right hcop_b
      · have hform : c * b ^ 2 + (2 * b + 1) * (b - 1) =
            (c * b + 2 * (b - 1)) * b + (b - 1) := by ring
        rw [hj2b1, hform]
        exact coprime_mul_add_right hcop_b
    · have hj_le2b : j ≤ 2 * b := by omega
      have hj_ne_b1 : j ≠ b + 1 := fun h ↦ hj_two (Or.inl h)
      rw [digitSum_sq_mul_add_mul_sub_one_eq_one hb hnd_c1 (Nat.succ_pos k) hj_le2b hj_ne_b1,
        hds_c]
      have hP_eq : P - b + 1 + (b - 1) = P := by omega
      rw [hP_eq]
      have hform : c * b ^ 2 + j * (b - 1) =
          ((∑ i : Fin N, b ^ rSeq N m i.1) * b ^ 2) * P + j * (b - 1) := by
        change (∑ i : Fin N, b ^ rSeq N m i.1) * P * b ^ 2 + j * (b - 1) = _
        ring
      rw [hform]
      have hcop_j := coprime_pow_add_one_of_le_two_mul (x := j) hb heven hm hmod
        (Nat.succ_pos k) hj_le2b
      have hcop_b1 := coprime_pow_add_one_of_le_two_mul (x := b - 1) hb heven hm hmod
        (by omega) (by omega)
      exact coprime_mul_add_right (hcop_j.mul_right hcop_b1)

/-- When $b \ge 2$ is even, the supremum length `maxAntiNivenAPLength b (b - 1)` of $b$-anti-Niven
$(b - 1)$-APs equals $2b + 1$. -/
theorem maxAntiNivenAPLength_sub_one_of_even {b : ℕ} (hb : 2 ≤ b) (heven : Even b) :
    maxAntiNivenAPLength b (b - 1) = (2 * b + 1 : ℕ) :=
  maxAntiNivenAPLength_eq_coe_of_exists_and_le
    (infinite_isAntiNivenAP_sub_one_of_even hb heven).nonempty
    fun _ _ hap ↦ isAntiNivenAP_sub_one_length_le_of_even hb heven hap

/-- When $b \ge 2$ is even, $2b + 1$ is the greatest length among all $b$-anti-Niven
$(b - 1)$-APs. -/
theorem isGreatest_isAntiNivenAP_sub_one_of_even {b : ℕ} (hb : 2 ≤ b) (heven : Even b) :
    IsGreatest {t : ℕ | ∃ n, IsAntiNivenAP b n (b - 1) t} (2 * b + 1) :=
  (maxAntiNivenAPLength_eq_coe_iff_isGreatest (Nat.succ_pos _)).mp
    (maxAntiNivenAPLength_sub_one_of_even hb heven)

/-- Combined maximum-length and infinitude theorem for $b$-anti-Niven $(b - 1)$-APs when $b \ge 2$
is even: the maximum length is $2b + 1$ and infinitely many starting integers achieve it. -/
theorem maxAntiNivenAPLength_sub_one_and_infinite_of_even {b : ℕ} (hb : 2 ≤ b) (heven : Even b) :
    maxAntiNivenAPLength b (b - 1) = (2 * b + 1 : ℕ) ∧
      {n : ℕ | IsAntiNivenAP b n (b - 1) (2 * b + 1)}.Infinite :=
  ⟨maxAntiNivenAPLength_sub_one_of_even hb heven,
    infinite_isAntiNivenAP_sub_one_of_even hb heven⟩

/-! ### 2. Consecutive $2$-anti-Niven integers ($b = 2$, $d = 1$) -/

/-- The supremum length of consecutive $2$-anti-Niven integers (`maxAntiNivenAPLength 2 1`) is
$5$. -/
theorem maxAntiNivenAPLength_two_one : maxAntiNivenAPLength 2 1 = 5 := by
  simpa using maxAntiNivenAPLength_sub_one_of_even (b := 2) (by omega) ⟨1, rfl⟩

/-- The greatest length of a block of consecutive $2$-anti-Niven integers is $5$. -/
theorem isGreatest_isAntiNivenAP_two_one : IsGreatest {t : ℕ | ∃ n, IsAntiNivenAP 2 n 1 t} 5 := by
  simpa using isGreatest_isAntiNivenAP_sub_one_of_even (b := 2) (by omega) ⟨1, rfl⟩

/-- Infinitely many positive integers $n$ start a run $\{n, n + 1, n + 2, n + 3, n + 4\}$ of $5$
consecutive $2$-anti-Niven numbers. -/
theorem infinite_isAntiNivenAP_two_one : {n : ℕ | IsAntiNivenAP 2 n 1 5}.Infinite := by
  simpa using infinite_isAntiNivenAP_sub_one_of_even (b := 2) (by omega) ⟨1, rfl⟩

/-- Combined maximum-length and infinitude result for consecutive $2$-anti-Niven numbers: the
maximum length is $5$ and occurs infinitely often. -/
theorem maxAntiNivenAPLength_two_one_and_infinite :
    maxAntiNivenAPLength 2 1 = 5 ∧ {n : ℕ | IsAntiNivenAP 2 n 1 5}.Infinite :=
  ⟨maxAntiNivenAPLength_two_one, infinite_isAntiNivenAP_two_one⟩

/-! ### 3. Lower bounds for $b = 2^r + 1$ ($2$-APs) and odd prime bases ($(b - 1)$-APs) -/

/-- Whenever $b = 2^r + 1$ for some $r \in \mathbb{N}$, there exists a $b$-anti-Niven $2$-AP of
length $b$. -/
theorem exists_isAntiNivenAP_two_of_eq_two_pow_add_one {b : ℕ} (hb : ∃ r : ℕ, b = 2 ^ r + 1) :
    ∃ n, IsAntiNivenAP b n 2 b := by
  obtain ⟨r, rfl⟩ := hb
  rcases eq_or_ne r 0 with rfl | hr0
  · refine ⟨2, ?_⟩
    change IsAntiNivenAP 2 2 2 2
    rw [isAntiNivenAP_iff]
    refine ⟨by omega, by omega, by omega, ?_⟩
    intro k hk
    rw [isAntiNiven_iff]
    rcases eq_or_ne k 0 with rfl | hk0
    · have h2 : (2 + 0 * 2 : ℕ) = 2 ^ 1 := rfl
      rw [h2, digitSum_pow (by omega : 2 ≤ 2)]
      exact ⟨by omega, Nat.coprime_one_left _⟩
    · have hk1 : k = 1 := by omega
      subst hk1
      have h4 : (2 + 1 * 2 : ℕ) = 2 ^ 2 := rfl
      rw [h4, digitSum_pow (by omega : 2 ≤ 2)]
      exact ⟨by omega, Nat.coprime_one_left _⟩
  · let b := 2 ^ r + 1
    have hb_def : b = 2 ^ r + 1 := rfl
    have h2r_ge : 2 ≤ 2 ^ r := by
      have hr_eq : r = (r - 1) + 1 := by omega
      rw [hr_eq, pow_succ']
      have hpos : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow (r - 1) 2 (by omega)
      omega
    have h2r_even : 2 ∣ 2 ^ r := by
      have hr_eq : r = (r - 1) + 1 := by omega
      rw [hr_eq, pow_succ']
      exact dvd_mul_right 2 _
    have hb2 : 2 ≤ b := by omega
    refine ⟨b, ?_⟩
    rw [isAntiNivenAP_iff]
    refine ⟨by omega, by omega, by omega, ?_⟩
    intro k hk
    rw [isAntiNiven_iff]
    refine ⟨by omega, ?_⟩
    by_cases hlt : 2 * k < b
    · have hform : b + k * 2 = 1 * b + 2 * k := by ring
      rw [hform, digitSum_base_mul_add hb2 hlt, digitSum_one hb2]
      by_contra hncop
      obtain ⟨q, hq, hqg⟩ := Nat.exists_prime_and_dvd hncop
      have hq1 : q ∣ 1 + 2 * k := dvd_trans hqg (Nat.gcd_dvd_left _ _)
      have hq2 : q ∣ 1 * b + 2 * k := dvd_trans hqg (Nat.gcd_dvd_right _ _)
      have hdiff : (1 * b + 2 * k) - (1 + 2 * k) = 2 ^ r := by
        rw [one_mul, hb_def]
        omega
      have hq_dvd2 : q ∣ 2 := hq.dvd_of_dvd_pow (hdiff ▸ Nat.dvd_sub hq2 hq1)
      have hq_le2 : q ≤ 2 := Nat.le_of_dvd (by omega) hq_dvd2
      have hq_ge2 := hq.two_le
      have hq_eq2 : q = 2 := by omega
      subst hq_eq2
      omega
    · let u := 2 * k - b
      have hu_def : u = 2 * k - b := rfl
      have hb_lt_2k : b < 2 * k := by
        rcases h2r_even with ⟨m, hm⟩
        omega
      have hu_lt : u < b := by omega
      have hform : b + k * 2 = 2 * b + u := by omega
      have hb3 : 2 < b := by omega
      rw [hform, digitSum_base_mul_add hb2 hu_lt, digitSum_of_lt hb2 hb3]
      by_contra hncop
      obtain ⟨q, hq, hqg⟩ := Nat.exists_prime_and_dvd hncop
      have hq1 : q ∣ 2 + u := dvd_trans hqg (Nat.gcd_dvd_left _ _)
      have hq2 : q ∣ 2 * b + u := dvd_trans hqg (Nat.gcd_dvd_right _ _)
      have hdiff : (2 * b + u) - (2 + u) = 2 ^ (r + 1) := by
        have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := pow_succ' 2 r
        omega
      have hq_dvd2 : q ∣ 2 := hq.dvd_of_dvd_pow (hdiff ▸ Nat.dvd_sub hq2 hq1)
      have hq_le2 : q ≤ 2 := Nat.le_of_dvd (by omega) hq_dvd2
      have hq_ge2 := hq.two_le
      have hq_eq2 : q = 2 := by omega
      subst hq_eq2
      rcases h2r_even with ⟨m, hm⟩
      rcases hq1 with ⟨w, hw⟩
      omega

/-- Whenever $b = 2^r + 1$ for some $r \in \mathbb{N}$, the supremum length of $b$-anti-Niven
$2$-APs is at least $b$. -/
theorem le_maxAntiNivenAPLength_two_of_eq_two_pow_add_one {b : ℕ}
    (hb : ∃ r : ℕ, b = 2 ^ r + 1) : (b : ℕ∞) ≤ maxAntiNivenAPLength b 2 := by
  have hb_pos : 0 < b := by
    obtain ⟨r, rfl⟩ := hb
    exact Nat.succ_pos _
  exact (coe_le_maxAntiNivenAPLength_iff hb_pos).mpr
    (exists_isAntiNivenAP_two_of_eq_two_pow_add_one hb)

/-- For every odd prime $b$, the progression $\{1 + k(b - 1) : 0 \le k < 2b + 1\}$ starting at $1$
is a $b$-anti-Niven $(b - 1)$-AP of length $2b + 1$. -/
theorem isAntiNivenAP_one_sub_one_of_prime_odd {b : ℕ} (hp : b.Prime) (hodd : Odd b) :
    IsAntiNivenAP b 1 (b - 1) (2 * b + 1) := by
  have hb3 : 3 ≤ b := by rcases hodd with ⟨m, hm⟩; have hb1 := hp.one_lt; omega
  have hb2 : 2 ≤ b := by omega
  rw [isAntiNivenAP_iff]
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro k hk
  rw [isAntiNiven_iff]
  refine ⟨by omega, ?_⟩
  by_cases hk0 : k = 0
  · subst hk0
    simp only [zero_mul, add_zero, digitSum_one hb2]
    exact Nat.coprime_one_left _
  · by_cases hk1 : k = 1
    · subst hk1
      have hform : 1 + 1 * (b - 1) = b ^ 1 := by rw [pow_one]; omega
      rw [hform, digitSum_pow hb2]
      exact Nat.coprime_one_left _
    · by_cases hkle : k ≤ b
      · let j := k - 1
        let r' := b - 1 - j
        have hj_lt : j < b := by omega
        have hr_lt : r' + 1 < b := by omega
        have hk_eq : k = j + 1 := by omega
        have hb1_eq : b - 1 = j + r' := by omega
        have hb_eq : b = j + r' + 1 := by omega
        have hform : 1 + k * (b - 1) = j * b + (r' + 1) := by rw [hk_eq, hb1_eq, hb_eq]; ring
        rw [hform, digitSum_base_mul_add hb2 hr_lt, digitSum_of_lt hb2 hj_lt]
        have hsum : j + (r' + 1) = b := by omega
        rw [hsum]
        refine hp.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
        have hdvd_r : b ∣ r' + 1 := (Nat.dvd_add_right (dvd_mul_left b j)).mp hdvd
        have hle_r : b ≤ r' + 1 := Nat.le_of_dvd (by omega) hdvd_r
        omega
      · by_cases hkb1 : k = b + 1
        · subst hkb1
          let w := b - 1
          have hb_eq : b = w + 1 := by omega
          have hform : 1 + (b + 1) * (b - 1) = b ^ 2 := by
            change 1 + (b + 1) * w = b ^ 2; rw [hb_eq]; ring
          rw [hform, digitSum_pow hb2]
          exact Nat.coprime_one_left _
        · let u := k - (b + 2)
          let r := 2 * b + 1 - k
          have hu_lt : u < b := by omega
          have hr_lt : r < b := by omega
          have hb_eq : b = u + r + 1 := by omega
          have hb1_eq : b - 1 = u + r := by omega
          have hk_eq : k = 2 * u + r + 3 := by omega
          have hform : 1 + k * (b - 1) = (1 * b + u) * b + r := by rw [hk_eq, hb1_eq, hb_eq]; ring
          rw [hform, digitSum_base_mul_add hb2 hr_lt, digitSum_base_mul_add hb2 hu_lt,
            digitSum_one hb2]
          have hsum : 1 + u + r = b := by omega
          rw [hsum]
          refine hp.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
          have hdvd_r : b ∣ r := (Nat.dvd_add_right (dvd_mul_left b _)).mp hdvd
          have hle_r : b ≤ r := Nat.le_of_dvd (by omega) hdvd_r
          omega

/-- For every odd prime $b$, the supremum length `maxAntiNivenAPLength b (b - 1)` of $b$-anti-Niven
$(b - 1)$-APs is at least $2b + 1$. -/
theorem le_maxAntiNivenAPLength_sub_one_of_prime_odd {b : ℕ} (hp : b.Prime) (hodd : Odd b) :
    (2 * b + 1 : ℕ∞) ≤ maxAntiNivenAPLength b (b - 1) :=
  (coe_le_maxAntiNivenAPLength_iff (Nat.succ_pos _)).mpr
    ⟨1, isAntiNivenAP_one_sub_one_of_prime_odd hp hodd⟩

/-! ### 4. Open conjectures and conditional consequences -/

/-- Conjecture (Blau–Harrington–Lohrey–Sosis–Wong, `arXiv:2308.05228v1`): for every odd base
$b > 2$ not of the form $2^r + 1$ ($r > 0$), every positive even common difference $d$, and the
least prime $p$ dividing $b - 1$ with $p \nmid d$, there exist infinitely many $b$-anti-Niven
$d$-APs of length $p - 1$. -/
def OddBaseEvenStepConjecture : Prop :=
  ∀ ⦃b d p : ℕ⦄, 2 < b → Odd b → (∀ r : ℕ, 0 < r → b ≠ 2 ^ r + 1) → 0 < d → Even d →
    IsLeast {q : ℕ | q.Prime ∧ q ∣ b - 1 ∧ ¬ q ∣ d} p →
    {n : ℕ | IsAntiNivenAP b n d (p - 1)}.Infinite

/-- Definitional unfolding of `OddBaseEvenStepConjecture`. -/
theorem oddBaseEvenStepConjecture_def :
    OddBaseEvenStepConjecture ↔
      ∀ ⦃b d p : ℕ⦄, 2 < b → Odd b → (∀ r : ℕ, 0 < r → b ≠ 2 ^ r + 1) → 0 < d → Even d →
        IsLeast {q : ℕ | q.Prime ∧ q ∣ b - 1 ∧ ¬ q ∣ d} p →
        {n : ℕ | IsAntiNivenAP b n d (p - 1)}.Infinite :=
  Iff.rfl

/-- Simp characterization of `OddBaseEvenStepConjecture`. -/
@[simp, grind =]
theorem oddBaseEvenStepConjecture_iff :
    OddBaseEvenStepConjecture ↔
      ∀ ⦃b d p : ℕ⦄, 2 < b → Odd b → (∀ r : ℕ, 0 < r → b ≠ 2 ^ r + 1) → 0 < d → Even d →
        IsLeast {q : ℕ | q.Prime ∧ q ∣ b - 1 ∧ ¬ q ∣ d} p →
        {n : ℕ | IsAntiNivenAP b n d (p - 1)}.Infinite :=
  Iff.rfl

/-- Conditional on `OddBaseEvenStepConjecture`, for any odd base $b > 2$ with $b \ne 2^r + 1$
($r > 0$), any positive even $d$, and the least prime $p \mid (b - 1)$ with $p \nmid d$, the
supremum length `maxAntiNivenAPLength b d` equals $p - 1$. -/
theorem maxAntiNivenAPLength_eq_of_oddBaseEvenStepConjecture (hconj : OddBaseEvenStepConjecture)
    {b d p : ℕ} (hb : 2 < b) (hodd : Odd b) (hpow : ∀ r : ℕ, 0 < r → b ≠ 2 ^ r + 1)
    (hd : 0 < d) (heven : Even d) (hp : IsLeast {q : ℕ | q.Prime ∧ q ∣ b - 1 ∧ ¬ q ∣ d} p) :
    maxAntiNivenAPLength b d = (p - 1 : ℕ) :=
  maxAntiNivenAPLength_eq_coe_of_exists_and_le
    (oddBaseEvenStepConjecture_iff.mp hconj hb hodd hpow hd heven hp).nonempty
    fun _ _ hap ↦ isAntiNivenAP_length_le_of_isLeast_prime hb hd hp hap

/-- Conjecture (intended $b$-anti-Niven attainability formulation, Blau–Harrington–Lohrey–Sosis–
Wong, `arXiv:2308.05228v1`): infinitely many pairs $(b, d)$ with $b \ge 6$ even and
$3 \le d \le b / 2$ odd admit a $b$-anti-Niven $d$-AP of length $\lceil 2b / d \rceil + 2$. -/
def EvenBaseOddStepAntiNivenConjecture : Prop :=
  {bd : ℕ × ℕ | 6 ≤ bd.1 ∧ Even bd.1 ∧ 3 ≤ bd.2 ∧ bd.2 ≤ bd.1 / 2 ∧ Odd bd.2 ∧
    ∃ n, IsAntiNivenAP bd.1 n bd.2 (⌈(2 * (bd.1 : ℚ)) / (bd.2 : ℚ)⌉₊ + 2)}.Infinite

/-- Definitional unfolding of `EvenBaseOddStepAntiNivenConjecture`. -/
theorem evenBaseOddStepAntiNivenConjecture_def :
    EvenBaseOddStepAntiNivenConjecture ↔
      {bd : ℕ × ℕ | 6 ≤ bd.1 ∧ Even bd.1 ∧ 3 ≤ bd.2 ∧ bd.2 ≤ bd.1 / 2 ∧ Odd bd.2 ∧
        ∃ n, IsAntiNivenAP bd.1 n bd.2 (⌈(2 * (bd.1 : ℚ)) / (bd.2 : ℚ)⌉₊ + 2)}.Infinite :=
  Iff.rfl

/-- Simp characterization of `EvenBaseOddStepAntiNivenConjecture`. -/
@[simp, grind =]
theorem evenBaseOddStepAntiNivenConjecture_iff :
    EvenBaseOddStepAntiNivenConjecture ↔
      {bd : ℕ × ℕ | 6 ≤ bd.1 ∧ Even bd.1 ∧ 3 ≤ bd.2 ∧ bd.2 ≤ bd.1 / 2 ∧ Odd bd.2 ∧
        ∃ n, IsAntiNivenAP bd.1 n bd.2 (⌈(2 * (bd.1 : ℚ)) / (bd.2 : ℚ)⌉₊ + 2)}.Infinite :=
  Iff.rfl

/-- Conjecture (literal printed $b$-Niven wording, Blau–Harrington–Lohrey–Sosis–Wong,
`arXiv:2308.05228v1`): infinitely many pairs $(b, d)$ with $b \ge 6$ even and $3 \le d \le b / 2$
odd admit a $b$-Niven $d$-AP of length $\lceil 2b / d \rceil + 2$. -/
def EvenBaseOddStepNivenConjecture : Prop :=
  {bd : ℕ × ℕ | 6 ≤ bd.1 ∧ Even bd.1 ∧ 3 ≤ bd.2 ∧ bd.2 ≤ bd.1 / 2 ∧ Odd bd.2 ∧
    ∃ n, IsNivenAP bd.1 n bd.2 (⌈(2 * (bd.1 : ℚ)) / (bd.2 : ℚ)⌉₊ + 2)}.Infinite

/-- Definitional unfolding of `EvenBaseOddStepNivenConjecture`. -/
theorem evenBaseOddStepNivenConjecture_def :
    EvenBaseOddStepNivenConjecture ↔
      {bd : ℕ × ℕ | 6 ≤ bd.1 ∧ Even bd.1 ∧ 3 ≤ bd.2 ∧ bd.2 ≤ bd.1 / 2 ∧ Odd bd.2 ∧
        ∃ n, IsNivenAP bd.1 n bd.2 (⌈(2 * (bd.1 : ℚ)) / (bd.2 : ℚ)⌉₊ + 2)}.Infinite :=
  Iff.rfl

/-- Simp characterization of `EvenBaseOddStepNivenConjecture`. -/
@[simp, grind =]
theorem evenBaseOddStepNivenConjecture_iff :
    EvenBaseOddStepNivenConjecture ↔
      {bd : ℕ × ℕ | 6 ≤ bd.1 ∧ Even bd.1 ∧ 3 ≤ bd.2 ∧ bd.2 ≤ bd.1 / 2 ∧ Odd bd.2 ∧
        ∃ n, IsNivenAP bd.1 n bd.2 (⌈(2 * (bd.1 : ℚ)) / (bd.2 : ℚ)⌉₊ + 2)}.Infinite :=
  Iff.rfl

end Papers.arxiv_2308_05228

end

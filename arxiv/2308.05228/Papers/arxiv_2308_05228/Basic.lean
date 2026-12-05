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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.FieldTheory.Finite.Basic

/-!
# Base-$b$ Digit Sums, Anti-Niven Progressions, and Prime-Divisor Bounds

Foundational definitions, positional-expansion identities, and shared arithmetic bounds for the
study of $b$-Niven and $b$-anti-Niven numbers in arithmetic progressions (in Lean with standard
axioms):

1. **Base-$b$ digit sum (`digitSum`)**: evaluation and structural identities for the sum of the
   base-$b$ digits of a natural number ($b \ge 2$), including single-digit and power-of-$b$
   values, positional decomposition $n = \sum_{j=0}^m a_j b^j$ with $s_b(n) = \sum_{j=0}^m a_j$,
   base-shift invariance, digit-disjoint addition $s_b(x + b^k y) = s_b(x) + s_b(y)$ for
   $x < b^k$, complement sums $s_b(b^m - 1 - u) + s_b(u) = m(b - 1)$, repunit-multiple digit sums
   $s_b(k(b^m - 1)) = m(b - 1)$ for $1 \le k \le b^m$, sums of distinct powers of $b$, and
   consecutive digit-sum parity obstructions.
2. **$b$-Niven and $b$-anti-Niven progressions**: predicates `IsNiven`, `IsNivenAP`,
   `IsInfiniteNivenAP`, `IsAntiNiven`, `IsAntiNivenAP`, `IsInfiniteAntiNivenAP`, and the
   extended-natural supremum `maxAntiNivenAPLength` in `ℕ∞` with complete order and `IsGreatest`
   characterizations.
3. **Congruence, upper-bound, and periodicity lemmas**: congruence $n \equiv s_b(n) \pmod{\delta}$
   for $\delta \mid (b - 1)$, the upper bound $t \le p - 1$ for $b$-anti-Niven $d$-APs when a
   prime $p \mid (b - 1)$ does not divide $d$, and the infinitude of exponents $m$ satisfying
   $b^m \equiv b \pmod{\prod_{q \in Q} q}$ for any finite set $Q$ of primes.

## Main declarations

- **Digit-sum toolkit**: `digitSum`, `digitSum_def`, `digitSum_zero`, `digitSum_of_lt`,
  `digitSum_one`, `digitSum_pos`, `digitSum_le`, `digitSum_ofDigits`,
  `exists_fin_sum_pow_and_digitSum_eq`, `digitSum_mul_base`, `digitSum_mul_base'`,
  `digitSum_mul_pow`, `digitSum_mul_pow'`, `digitSum_pow`, `digitSum_base_mul_add`,
  `digitSum_add_base_mul`, `digitSum_add_mul_pow`, `digitSum_mul_pow_add`,
  `digitSum_pow_sub_one`, `digitSum_pow_sub_one_sub`, `digitSum_mul_pow_sub_one`,
  `digitSum_sum_pow_strictMono`, `digitSum_succ_of_not_dvd`, `not_all_three_digitSum_odd`.
- **Niven and anti-Niven progressions**: `IsNiven`, `IsNivenAP`, `IsInfiniteNivenAP`,
  `IsAntiNiven`, `IsAntiNivenAP`, `IsAntiNivenAP.mono_length`, `IsInfiniteAntiNivenAP`,
  `maxAntiNivenAPLength`, `maxAntiNivenAPLength_le_coe_iff`, `coe_le_maxAntiNivenAPLength_iff`,
  `maxAntiNivenAPLength_eq_coe_iff_isGreatest`, `maxAntiNivenAPLength_eq_coe_of_exists_and_le`.
- **Divisibility, length bounds, and prime-product periodicity**:
  `modEq_digitSum_of_dvd_sub_one`, `dvd_iff_dvd_digitSum`, `not_isAntiNiven_of_dvd_sub_one`,
  `isAntiNivenAP_length_le_pred_of_prime`, `isAntiNivenAP_length_le_of_isLeast_prime`,
  `maxAntiNivenAPLength_le_of_isLeast_prime`, `infinite_pow_modEq_self_prod_primes`,
  `infinite_two_le_pow_modEq_self_prod_primes`, `infinite_two_le_pow_succ_modEq_self_prod_primes`,
  `isAntiNiven_ten_thirteen`, `not_isAntiNiven_ten_twelve`, `isNiven_ten_eighteen`.

## Source correspondence

- `main.tex` (`arXiv:2308.05228v1`), Section 1 (Introduction):
  `digitSum`, `exists_fin_sum_pow_and_digitSum_eq`, `IsNiven`, `IsNivenAP`, `IsInfiniteNivenAP`,
  `IsAntiNiven`, `IsAntiNivenAP`, `IsInfiniteAntiNivenAP`, `maxAntiNivenAPLength`.
- `main.tex`, Lemma 2.1:
  `modEq_digitSum_of_dvd_sub_one`, `dvd_iff_dvd_digitSum`, `not_isAntiNiven_of_dvd_sub_one`.
- `main.tex`, Theorem 2.5:
  `isAntiNivenAP_length_le_pred_of_prime`, `isAntiNivenAP_length_le_of_isLeast_prime`,
  `maxAntiNivenAPLength_le_of_isLeast_prime`.
- `main.tex`, Lemma 3.1:
  `infinite_pow_modEq_self_prod_primes`, `infinite_two_le_pow_modEq_self_prod_primes`,
  `infinite_two_le_pow_succ_modEq_self_prod_primes`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_05228

/-! ### 1. Base-$b$ digit sum and positional-expansion toolkit -/

/-- The sum $s_b(n)$ of the digits in the base-$b$ expansion of a natural number $n$. -/
def digitSum (b n : ℕ) : ℕ :=
  (Nat.digits b n).sum

/-- Definitional unfolding of `digitSum` as `(Nat.digits b n).sum`. -/
theorem digitSum_def (b n : ℕ) : digitSum b n = (Nat.digits b n).sum := by
  rfl

@[simp, grind =]
theorem digitSum_zero (b : ℕ) : digitSum b 0 = 0 := by
  simp [digitSum]

/-- Any natural number $n < b$ in a base $b \ge 2$ equals its own base-$b$ digit sum. -/
theorem digitSum_of_lt {b n : ℕ} (hb : 2 ≤ b) (hn : n < b) : digitSum b n = n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [digitSum_def, Nat.digits_of_two_le_of_pos hb (Nat.pos_of_ne_zero hn0),
      Nat.mod_eq_of_lt hn, Nat.div_eq_of_lt hn]
    simp

/-- In any base $b \ge 2$, the digit sum of $1$ is $1$. -/
theorem digitSum_one {b : ℕ} (hb : 2 ≤ b) : digitSum b 1 = 1 :=
  digitSum_of_lt hb (Nat.one_lt_two.trans_le hb)

/-- Every positive integer has a strictly positive base-$b$ digit sum when $b \ge 2$. -/
theorem digitSum_pos {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) : 0 < digitSum b n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [digitSum_def, Nat.digits_of_two_le_of_pos hb hn, List.sum_cons, ← digitSum_def]
    by_cases hlt : n < b
    · rw [Nat.mod_eq_of_lt hlt]
      omega
    · have hdiv_pos : 0 < n / b := Nat.div_pos (not_lt.mp hlt) (by omega)
      have hdiv_lt : n / b < n := Nat.div_lt_self hn (Nat.one_lt_two.trans_le hb)
      have hpos := ih (n / b) hdiv_lt hdiv_pos
      omega

/-- The base-$b$ digit sum of $n$ never exceeds $n$ when $b \ge 2$. -/
theorem digitSum_le {b n : ℕ} (hb : 2 ≤ b) : digitSum b n ≤ n :=
  calc
    digitSum b n = (Nat.digits b n).sum := digitSum_def b n
    _ ≤ Nat.ofDigits b (Nat.digits b n) := Nat.sum_le_ofDigits _ (by omega)
    _ = n := Nat.ofDigits_digits b n

/-- Evaluating `Nat.ofDigits b L` on a list of digits strictly below $b$ ($b \ge 2$) yields
base-$b$ digit sum `L.sum`. -/
theorem digitSum_ofDigits {b : ℕ} (hb : 2 ≤ b) {L : List ℕ} (hL : ∀ a ∈ L, a < b) :
    digitSum b (Nat.ofDigits b L) = L.sum := by
  rw [digitSum_def]
  exact Nat.sum_digits_ofDigits_eq_sum (Nat.one_lt_two.trans_le hb) ⟨rfl, hL⟩

/-- Every positive integer $n$ in base $b \ge 2$ admits a positional expansion
$n = \sum_{j=0}^m a_j b^j$ with digits $0 \le a_j \le b - 1$ and $s_b(n) = \sum_{j=0}^m a_j$. -/
theorem exists_fin_sum_pow_and_digitSum_eq {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) :
    ∃ (m : ℕ) (a : Fin (m + 1) → ℕ),
      (∀ j, a j ≤ b - 1) ∧
      n = ∑ j : Fin (m + 1), a j * b ^ (j : ℕ) ∧
      digitSum b n = ∑ j : Fin (m + 1), a j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : n < b
    · refine ⟨0, fun _ ↦ n, fun _ ↦ by dsimp; omega, ?_, ?_⟩
      · simp
      · simpa using digitSum_of_lt hb hlt
    · have hdiv_pos : 0 < n / b := Nat.div_pos (not_lt.mp hlt) (by omega)
      have hdiv_lt : n / b < n := Nat.div_lt_self hn (Nat.one_lt_two.trans_le hb)
      obtain ⟨m, a', ha', hsum_pow, hsum_dig⟩ := ih (n / b) hdiv_lt hdiv_pos
      refine ⟨m + 1, Fin.cons (n % b) a', ?_, ?_, ?_⟩
      · intro j
        refine Fin.cases ?_ (fun i ↦ ha' i) j
        rw [Fin.cons_zero]
        have hmod : n % b < b := Nat.mod_lt n (by omega)
        omega
      · rw [Fin.sum_univ_succ, Fin.cons_zero]
        simp only [Fin.val_zero, pow_zero, mul_one, Fin.cons_succ, Fin.val_succ, pow_succ]
        have hmul : ∑ i : Fin (m + 1), a' i * (b ^ (i : ℕ) * b) =
            (∑ i : Fin (m + 1), a' i * b ^ (i : ℕ)) * b := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        rw [hmul, ← hsum_pow, mul_comm (n / b) b, Nat.mod_add_div]
      · rw [Fin.sum_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ]
        rw [← hsum_dig, digitSum_def, Nat.digits_of_two_le_of_pos hb hn, List.sum_cons,
          ← digitSum_def]

/-- Decomposing $r + b q$ with $r < b$ in base $b \ge 2$ adds $r$ to the digit sum of $q$. -/
theorem digitSum_add_base_mul {b q r : ℕ} (hb : 2 ≤ b) (hr : r < b) :
    digitSum b (r + b * q) = r + digitSum b q := by
  by_cases h0 : r = 0 ∧ q = 0
  · rcases h0 with ⟨rfl, rfl⟩
    simp
  · have hne : r ≠ 0 ∨ q ≠ 0 := by omega
    rw [digitSum_def, Nat.digits_add b (Nat.one_lt_two.trans_le hb) r q hr hne, List.sum_cons,
      ← digitSum_def]

/-- Decomposing $q b + r$ with $r < b$ in base $b \ge 2$ adds $r$ to the digit sum of $q$. -/
theorem digitSum_base_mul_add {b q r : ℕ} (hb : 2 ≤ b) (hr : r < b) :
    digitSum b (q * b + r) = digitSum b q + r := by
  rw [mul_comm, add_comm, digitSum_add_base_mul hb hr, add_comm]

/-- Multiplying on the left by the base $b \ge 2$ preserves the base-$b$ digit sum. -/
theorem digitSum_mul_base {b n : ℕ} (hb : 2 ≤ b) : digitSum b (b * n) = digitSum b n := by
  simpa using digitSum_add_base_mul (q := n) (r := 0) hb (by omega)

/-- Multiplying on the right by the base $b \ge 2$ preserves the base-$b$ digit sum. -/
theorem digitSum_mul_base' {b n : ℕ} (hb : 2 ≤ b) : digitSum b (n * b) = digitSum b n := by
  rw [mul_comm, digitSum_mul_base hb]

/-- Multiplying on the left by $b^k$ ($b \ge 2$) preserves the base-$b$ digit sum. -/
theorem digitSum_mul_pow {b n k : ℕ} (hb : 2 ≤ b) : digitSum b (b ^ k * n) = digitSum b n := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_assoc, digitSum_mul_base hb, ih]

/-- Multiplying on the right by $b^k$ ($b \ge 2$) preserves the base-$b$ digit sum. -/
theorem digitSum_mul_pow' {b n k : ℕ} (hb : 2 ≤ b) : digitSum b (n * b ^ k) = digitSum b n := by
  rw [mul_comm, digitSum_mul_pow hb]

/-- Every power $b^k$ in base $b \ge 2$ has base-$b$ digit sum $1$. -/
theorem digitSum_pow {b k : ℕ} (hb : 2 ≤ b) : digitSum b (b ^ k) = 1 := by
  simpa [digitSum_one hb] using digitSum_mul_pow (n := 1) (k := k) hb

/-- When $x < b^k$ ($b \ge 2$), the base-$b$ digits of $x$ and $b^k y$ do not overlap, so
$s_b(x + b^k y) = s_b(x) + s_b(y)$. -/
theorem digitSum_add_mul_pow {b x y k : ℕ} (hb : 2 ≤ b) (hx : x < b ^ k) :
    digitSum b (x + b ^ k * y) = digitSum b x + digitSum b y := by
  have hb1 : 1 < b := Nat.one_lt_two.trans_le hb
  let L₁ := Nat.digitsAppend b k x
  let L₂ := Nat.digits b y
  have hlen : L₁.length = k := Nat.length_digitsAppend hb1 k hx
  have hof₁ : Nat.ofDigits b L₁ = x := (Nat.setInvOn_digitsAppend_ofDigits hb1 k).2 hx
  have hof : Nat.ofDigits b (L₁ ++ L₂) = x + b ^ k * y := by
    rw [Nat.ofDigits_append, hof₁, hlen, Nat.ofDigits_digits]
  have hlt : ∀ a ∈ L₁ ++ L₂, a < b := by
    intro a ha
    rcases List.mem_append.mp ha with ha₁ | ha₂
    · exact Nat.lt_of_mem_digitsAppend hb1 k a ha₁
    · exact Nat.digits_lt_base hb1 ha₂
  rw [← hof, digitSum_ofDigits hb hlt, List.sum_append, Nat.digitsAppend_sum_eq_digits_sum,
    ← digitSum_def, ← digitSum_def]

/-- Commuted form of `digitSum_add_mul_pow`: $s_b(y b^k + x) = s_b(y) + s_b(x)$ for $x < b^k$
and $b \ge 2$. -/
theorem digitSum_mul_pow_add {b x y k : ℕ} (hb : 2 ≤ b) (hx : x < b ^ k) :
    digitSum b (y * b ^ k + x) = digitSum b y + digitSum b x := by
  rw [mul_comm, add_comm, digitSum_add_mul_pow hb hx, add_comm]

/-- For $b \ge 2$ and $u < b^m$, complementing $u$ against $b^m - 1$ digitwise yields
$s_b(b^m - 1 - u) + s_b(u) = m(b - 1)$. -/
theorem digitSum_pow_sub_one_sub {b m u : ℕ} (hb : 2 ≤ b) (hu : u < b ^ m) :
    digitSum b (b ^ m - 1 - u) + digitSum b u = m * (b - 1) := by
  induction m generalizing u with
  | zero =>
    have hu0 : u = 0 := by simpa using hu
    subst hu0
    simp
  | succ m ih =>
    let q := u / b
    let r := u % b
    have hr : r < b := Nat.mod_lt u (by omega)
    have hq : q < b ^ m := Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using hu)
    have hbm_pos : 1 ≤ b ^ m := Nat.one_le_pow m b (by omega)
    have hdiv : r + b * q = u := Nat.mod_add_div u b
    have hsub : b ^ (m + 1) - 1 - u = (b - 1 - r) + b * (b ^ m - 1 - q) := by
      have hq_le : q ≤ b ^ m - 1 := by omega
      have hr_le : r ≤ b - 1 := by omega
      have hsum : ((b - 1 - r) + b * (b ^ m - 1 - q)) + u + 1 = b ^ (m + 1) :=
        calc
          ((b - 1 - r) + b * (b ^ m - 1 - q)) + u + 1 =
              b * (b ^ m - 1 - q + q) + (b - 1 - r + r) + 1 := by
            rw [← hdiv]
            ring
          _ = b * (b ^ m - 1) + (b - 1) + 1 := by
            rw [Nat.sub_add_cancel hq_le, Nat.sub_add_cancel hr_le]
          _ = b * (b ^ m - 1 + 1) := by
            have hb_sub : b - 1 + 1 = b := by omega
            calc
              b * (b ^ m - 1) + (b - 1) + 1 = b * (b ^ m - 1) + (b - 1 + 1) := by omega
              _ = b * (b ^ m - 1) + b := by rw [hb_sub]
              _ = b * (b ^ m - 1 + 1) := by ring
          _ = b ^ (m + 1) := by
            rw [Nat.sub_add_cancel hbm_pos, pow_succ']
      omega
    have hbr_lt : b - 1 - r < b := by omega
    rw [hsub, digitSum_add_base_mul hb hbr_lt, ← hdiv, digitSum_add_base_mul hb hr]
    have hih := ih hq
    have hmul : (m + 1) * (b - 1) = m * (b - 1) + (b - 1) := Nat.succ_mul m (b - 1)
    omega

/-- The $m$-digit repunit multiple $b^m - 1$ in base $b \ge 2$ has digit sum $m(b - 1)$. -/
theorem digitSum_pow_sub_one {b m : ℕ} (hb : 2 ≤ b) : digitSum b (b ^ m - 1) = m * (b - 1) := by
  have hpos : 0 < b ^ m := Nat.pow_pos (by omega)
  simpa using digitSum_pow_sub_one_sub hb hpos

/-- Every multiple $k(b^m - 1)$ with $b \ge 2$, $m \ge 1$, and $1 \le k \le b^m$ has base-$b$
digit sum $m(b - 1)$. -/
theorem digitSum_mul_pow_sub_one {b m k : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hle : k ≤ b ^ m) : digitSum b (k * (b ^ m - 1)) = m * (b - 1) := by
  let u := k - 1
  have hbm : 1 < b ^ m := Nat.one_lt_pow (by omega) (by omega)
  have hu : u < b ^ m := by omega
  have hu_le : u ≤ b ^ m - 1 := by omega
  have hsplit : k * (b ^ m - 1) = (b ^ m - 1 - u) + b ^ m * u := by
    have hk_eq : k = u + 1 := by omega
    have hpow_eq : b ^ m = (b ^ m - 1) + 1 := by omega
    calc
      k * (b ^ m - 1) = (u + 1) * (b ^ m - 1) := by rw [hk_eq]
      _ = (b ^ m - 1 - u + u) + (b ^ m - 1) * u := by
        rw [Nat.sub_add_cancel hu_le]
        ring
      _ = (b ^ m - 1 - u) + ((b ^ m - 1) + 1) * u := by ring
      _ = (b ^ m - 1 - u) + b ^ m * u := by rw [← hpow_eq]
  have hlt : b ^ m - 1 - u < b ^ m := by omega
  rw [hsplit, digitSum_add_mul_pow hb hlt, digitSum_pow_sub_one_sub hb hu]

private lemma sum_pow_lt_pow_of_strictMono {b k : ℕ} (hb : 2 ≤ b) {r : Fin (k + 1) → ℕ}
    (hr : StrictMono r) : ∑ i : Fin k, b ^ r i.castSucc < b ^ r (Fin.last k) := by
  induction k with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact Nat.pow_pos (by omega)
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hr' : StrictMono (fun i : Fin (k + 1) ↦ r i.castSucc) :=
      hr.comp fun _ _ h ↦ Fin.castSucc_lt_castSucc_iff.mpr h
    have hih : ∑ i : Fin k, b ^ r i.castSucc.castSucc < b ^ r (Fin.last k).castSucc := ih hr'
    have hstep : r (Fin.last k).castSucc + 1 ≤ r (Fin.last (k + 1)) :=
      hr (Fin.castSucc_lt_last (Fin.last k))
    calc
      (∑ i : Fin k, b ^ r i.castSucc.castSucc) + b ^ r (Fin.last k).castSucc <
          b ^ r (Fin.last k).castSucc + b ^ r (Fin.last k).castSucc := by omega
      _ = 2 * b ^ r (Fin.last k).castSucc := by ring
      _ ≤ b * b ^ r (Fin.last k).castSucc := Nat.mul_le_mul_right _ hb
      _ = b ^ (r (Fin.last k).castSucc + 1) := (pow_succ' b _).symm
      _ ≤ b ^ r (Fin.last (k + 1)) := Nat.pow_le_pow_right (by omega) hstep

/-- A sum of $k$ strictly increasing powers of $b$ ($b \ge 2$) has base-$b$ digit sum $k$. -/
theorem digitSum_sum_pow_strictMono {b k : ℕ} (hb : 2 ≤ b) {r : Fin k → ℕ} (hr : StrictMono r) :
    digitSum b (∑ i : Fin k, b ^ r i) = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hlt : ∑ i : Fin k, b ^ r i.castSucc < b ^ r (Fin.last k) :=
      sum_pow_lt_pow_of_strictMono hb hr
    have hr' : StrictMono (fun i : Fin k ↦ r i.castSucc) :=
      hr.comp fun _ _ h ↦ Fin.castSucc_lt_castSucc_iff.mpr h
    calc
      digitSum b ((∑ i : Fin k, b ^ r i.castSucc) + b ^ r (Fin.last k)) =
          digitSum b ((∑ i : Fin k, b ^ r i.castSucc) + b ^ r (Fin.last k) * 1) := by
        rw [mul_one]
      _ = digitSum b (∑ i : Fin k, b ^ r i.castSucc) + digitSum b 1 :=
        digitSum_add_mul_pow hb hlt
      _ = k + 1 := by rw [ih hr', digitSum_one hb]

/-- When $b \nmid n + 1$ ($b \ge 2$), incrementing $n$ produces no carry in base $b$, so
$s_b(n + 1) = s_b(n) + 1$. -/
theorem digitSum_succ_of_not_dvd {b n : ℕ} (hb : 2 ≤ b) (hnd : ¬ b ∣ n + 1) :
    digitSum b (n + 1) = digitSum b n + 1 := by
  let q := n / b
  let r := n % b
  have hr : r < b := Nat.mod_lt n (by omega)
  have hdiv : r + b * q = n := Nat.mod_add_div n b
  have hr_ne : r + 1 ≠ b := by
    intro heq
    apply hnd
    refine ⟨q + 1, ?_⟩
    calc
      n + 1 = (r + 1) + b * q := by omega
      _ = b + b * q := by rw [heq]
      _ = b * (q + 1) := by ring
  have hr1 : r + 1 < b := by omega
  have hn1 : n + 1 = (r + 1) + b * q := by omega
  rw [hn1, digitSum_add_base_mul hb hr1, ← hdiv, digitSum_add_base_mul hb hr]
  omega

/-- For any base $b \ge 2$ and any $a \in \mathbb{N}$, the three consecutive base-$b$ digit sums
$s_b(a)$, $s_b(a + 1)$, and $s_b(a + 2)$ cannot all be odd. -/
theorem not_all_three_digitSum_odd {b : ℕ} (hb : 2 ≤ b) (a : ℕ) :
    ¬ (Odd (digitSum b a) ∧ Odd (digitSum b (a + 1)) ∧ Odd (digitSum b (a + 2))) := by
  rintro ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩, ⟨k₃, hk₃⟩⟩
  by_cases hd₁ : b ∣ a + 1
  · have hnd₂ : ¬ b ∣ a + 2 := by
      rcases hd₁ with ⟨u, hu⟩
      rintro ⟨v, hv⟩
      have hbuv : b * v = b * u + 1 := by omega
      have hlt_uv : u < v := by
        by_contra huv
        have hle : b * v ≤ b * u := Nat.mul_le_mul_left b (not_lt.mp huv)
        omega
      have hsub : b * (v - u) = 1 := by
        rw [Nat.mul_sub]
        omega
      have hge : b ≤ b * (v - u) := Nat.le_mul_of_pos_right b (by omega)
      omega
    have hstep := digitSum_succ_of_not_dvd hb (n := a + 1) hnd₂
    change digitSum b (a + 2) = digitSum b (a + 1) + 1 at hstep
    omega
  · have hstep := digitSum_succ_of_not_dvd hb (n := a) hd₁
    omega

/-! ### 2. Niven and anti-Niven numbers, arithmetic progressions, and maximum length -/

/-- A positive integer $n$ is $b$-Niven if its base-$b$ digit sum divides $n$. -/
def IsNiven (b n : ℕ) : Prop :=
  0 < n ∧ digitSum b n ∣ n

theorem isNiven_def {b n : ℕ} : IsNiven b n ↔ 0 < n ∧ digitSum b n ∣ n := by
  rfl

@[simp, grind =]
theorem isNiven_iff {b n : ℕ} : IsNiven b n ↔ 0 < n ∧ digitSum b n ∣ n := by
  rfl

/-- The finite arithmetic progression $\{n + j d : 0 \le j < t\}$ (with $n, d, t > 0$) is a
$b$-Niven $d$-AP of length $t$ if every term is $b$-Niven. -/
def IsNivenAP (b n d t : ℕ) : Prop :=
  0 < n ∧ 0 < d ∧ 0 < t ∧ ∀ j < t, IsNiven b (n + j * d)

theorem isNivenAP_def {b n d t : ℕ} :
    IsNivenAP b n d t ↔ 0 < n ∧ 0 < d ∧ 0 < t ∧ ∀ j < t, IsNiven b (n + j * d) := by
  rfl

@[simp, grind =]
theorem isNivenAP_iff {b n d t : ℕ} :
    IsNivenAP b n d t ↔ 0 < n ∧ 0 < d ∧ 0 < t ∧ ∀ j < t, IsNiven b (n + j * d) := by
  rfl

/-- The infinite arithmetic progression $\{n + j d : j \ge 0\}$ (with $n, d > 0$) is an infinite
$b$-Niven $d$-AP if every term is $b$-Niven. -/
def IsInfiniteNivenAP (b n d : ℕ) : Prop :=
  0 < n ∧ 0 < d ∧ ∀ j : ℕ, IsNiven b (n + j * d)

theorem isInfiniteNivenAP_def {b n d : ℕ} :
    IsInfiniteNivenAP b n d ↔ 0 < n ∧ 0 < d ∧ ∀ j : ℕ, IsNiven b (n + j * d) := by
  rfl

@[simp, grind =]
theorem isInfiniteNivenAP_iff {b n d : ℕ} :
    IsInfiniteNivenAP b n d ↔ 0 < n ∧ 0 < d ∧ ∀ j : ℕ, IsNiven b (n + j * d) := by
  rfl

/-- A positive integer $n$ is $b$-anti-Niven if $\gcd(s_b(n), n) = 1$. -/
def IsAntiNiven (b n : ℕ) : Prop :=
  0 < n ∧ (digitSum b n).Coprime n

theorem isAntiNiven_def {b n : ℕ} : IsAntiNiven b n ↔ 0 < n ∧ (digitSum b n).Coprime n := by
  rfl

@[simp, grind =]
theorem isAntiNiven_iff {b n : ℕ} : IsAntiNiven b n ↔ 0 < n ∧ (digitSum b n).Coprime n := by
  rfl

/-- The finite arithmetic progression $\{n + j d : 0 \le j < t\}$ (with $n, d, t > 0$) is a
$b$-anti-Niven $d$-AP of length $t$ if every term is $b$-anti-Niven. -/
def IsAntiNivenAP (b n d t : ℕ) : Prop :=
  0 < n ∧ 0 < d ∧ 0 < t ∧ ∀ j < t, IsAntiNiven b (n + j * d)

theorem isAntiNivenAP_def {b n d t : ℕ} :
    IsAntiNivenAP b n d t ↔ 0 < n ∧ 0 < d ∧ 0 < t ∧ ∀ j < t, IsAntiNiven b (n + j * d) := by
  rfl

@[simp, grind =]
theorem isAntiNivenAP_iff {b n d t : ℕ} :
    IsAntiNivenAP b n d t ↔ 0 < n ∧ 0 < d ∧ 0 < t ∧ ∀ j < t, IsAntiNiven b (n + j * d) := by
  rfl

/-- Truncating a $b$-anti-Niven $d$-AP of length $t$ to any positive length $t' \le t$ yields a
$b$-anti-Niven $d$-AP of length $t'$. -/
theorem IsAntiNivenAP.mono_length {b n d t t' : ℕ} (h : IsAntiNivenAP b n d t) (ht' : 0 < t')
    (hle : t' ≤ t) : IsAntiNivenAP b n d t' :=
  ⟨h.1, h.2.1, ht', fun j hj ↦ h.2.2.2 j (lt_of_lt_of_le hj hle)⟩

/-- The infinite arithmetic progression $\{n + j d : j \ge 0\}$ (with $n, d > 0$) is an infinite
$b$-anti-Niven $d$-AP if every term is $b$-anti-Niven. -/
def IsInfiniteAntiNivenAP (b n d : ℕ) : Prop :=
  0 < n ∧ 0 < d ∧ ∀ j : ℕ, IsAntiNiven b (n + j * d)

theorem isInfiniteAntiNivenAP_def {b n d : ℕ} :
    IsInfiniteAntiNivenAP b n d ↔ 0 < n ∧ 0 < d ∧ ∀ j : ℕ, IsAntiNiven b (n + j * d) := by
  rfl

@[simp, grind =]
theorem isInfiniteAntiNivenAP_iff {b n d : ℕ} :
    IsInfiniteAntiNivenAP b n d ↔ 0 < n ∧ 0 < d ∧ ∀ j : ℕ, IsAntiNiven b (n + j * d) := by
  rfl

/-- Supremum in `ℕ∞` of all lengths $t$ of $b$-anti-Niven $d$-APs. Working in `ℕ∞` avoids any
boundedness precondition when taking suprema and records unboundedness as `⊤` rather than `0`. -/
noncomputable def maxAntiNivenAPLength (b d : ℕ) : ℕ∞ :=
  sSup (Nat.cast '' {t : ℕ | ∃ n, IsAntiNivenAP b n d t})

/-- Definitional unfolding of `maxAntiNivenAPLength`. -/
theorem maxAntiNivenAPLength_def (b d : ℕ) :
    maxAntiNivenAPLength b d = sSup (Nat.cast '' {t : ℕ | ∃ n, IsAntiNivenAP b n d t}) := by
  rfl

/-- `maxAntiNivenAPLength b d` is bounded above by a natural number $U$ if and only if every
$b$-anti-Niven $d$-AP has length at most $U$. -/
theorem maxAntiNivenAPLength_le_coe_iff {b d U : ℕ} :
    maxAntiNivenAPLength b d ≤ (U : ℕ∞) ↔ ∀ n t, IsAntiNivenAP b n d t → t ≤ U := by
  rw [maxAntiNivenAPLength_def, sSup_le_iff]
  constructor
  · intro h n t hap
    exact Nat.cast_le.mp (h (t : ℕ∞) ⟨t, ⟨n, hap⟩, rfl⟩)
  · rintro h _ ⟨t, ⟨n, hap⟩, rfl⟩
    exact Nat.cast_le.mpr (h n t hap)

/-- For $L > 0$, `(L : ℕ∞) ≤ maxAntiNivenAPLength b d` holds if and only if there exists a
$b$-anti-Niven $d$-AP of length $L$. -/
theorem coe_le_maxAntiNivenAPLength_iff {b d L : ℕ} (hL : 0 < L) :
    (L : ℕ∞) ≤ maxAntiNivenAPLength b d ↔ ∃ n, IsAntiNivenAP b n d L := by
  constructor
  · intro hle
    by_contra hno
    have hub : maxAntiNivenAPLength b d ≤ ((L - 1 : ℕ) : ℕ∞) := by
      refine maxAntiNivenAPLength_le_coe_iff.mpr fun n t hap ↦ ?_
      by_contra hlt
      exact hno ⟨n, hap.mono_length hL (by omega)⟩
    have hbad : L ≤ L - 1 := Nat.cast_le.mp (hle.trans hub)
    omega
  · rintro ⟨n, hap⟩
    rw [maxAntiNivenAPLength_def]
    exact le_sSup ⟨L, ⟨n, hap⟩, rfl⟩

/-- For $M > 0$, `maxAntiNivenAPLength b d = (M : ℕ∞)` holds if and only if $M$ is the greatest
length among all $b$-anti-Niven $d$-APs. -/
theorem maxAntiNivenAPLength_eq_coe_iff_isGreatest {b d M : ℕ} (hM : 0 < M) :
    maxAntiNivenAPLength b d = (M : ℕ∞) ↔ IsGreatest {t : ℕ | ∃ n, IsAntiNivenAP b n d t} M := by
  rw [le_antisymm_iff, maxAntiNivenAPLength_le_coe_iff, coe_le_maxAntiNivenAPLength_iff hM]
  constructor
  · rintro ⟨hub, hex⟩
    exact ⟨hex, fun t ⟨n, hap⟩ ↦ hub n t hap⟩
  · rintro ⟨hex, hub⟩
    exact ⟨fun n t hap ↦ hub ⟨n, hap⟩, hex⟩

/-- If a $b$-anti-Niven $d$-AP of length $M$ exists and every $b$-anti-Niven $d$-AP has length at
most $M$, then `maxAntiNivenAPLength b d = (M : ℕ∞)`. -/
theorem maxAntiNivenAPLength_eq_coe_of_exists_and_le {b d M : ℕ}
    (hex : ∃ n, IsAntiNivenAP b n d M) (hub : ∀ n t, IsAntiNivenAP b n d t → t ≤ M) :
    maxAntiNivenAPLength b d = (M : ℕ∞) :=
  le_antisymm (maxAntiNivenAPLength_le_coe_iff.mpr hub)
    (by
      rw [maxAntiNivenAPLength_def]
      exact le_sSup ⟨M, hex, rfl⟩)

/-! ### 3. Congruence modulo divisors of $b - 1$, prime length bound, and prime-product powers -/

/-- Whenever $\delta \mid (b - 1)$ with $b \ge 2$, every natural number $n$ is congruent modulo
$\delta$ to its base-$b$ digit sum $s_b(n)$. -/
theorem modEq_digitSum_of_dvd_sub_one {b δ : ℕ} (hb : 2 ≤ b) (hdvd : δ ∣ b - 1) (n : ℕ) :
    n ≡ digitSum b n [MOD δ] := by
  have hb1 : b ≡ 1 [MOD δ] := ((Nat.modEq_iff_dvd' (by omega)).mpr hdvd).symm
  have hdig := Nat.ofDigits_modEq' b 1 δ hb1 (Nat.digits b n)
  rwa [Nat.ofDigits_digits, Nat.ofDigits_one, ← digitSum_def] at hdig

/-- For $b \ge 2$, any positive divisor $\delta$ of $b - 1$, and any positive integer $n$,
$\delta$ divides $n$ if and only if $\delta$ divides $s_b(n)$. -/
theorem dvd_iff_dvd_digitSum {b δ n : ℕ} (hb : 2 ≤ b) (hδ : 0 < δ) (hdvd : δ ∣ b - 1)
    (hn : 0 < n) : δ ∣ n ↔ δ ∣ digitSum b n := by
  obtain ⟨m, a, _, hpow, hsum⟩ := exists_fin_sum_pow_and_digitSum_eq hb hn
  by_cases hδ1 : δ = 1
  · subst hδ1
    simp
  · have hδ_gt : 1 < δ := by omega
    have hb_mod : b % δ = 1 := by
      have hb_eq : b = (b - 1) + 1 := by omega
      rw [hb_eq, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt hδ_gt]
    have hb_modEq : b ≡ 1 [MOD δ] := by
      rw [Nat.ModEq, hb_mod, Nat.mod_eq_of_lt hδ_gt]
    have hsum_modEq : ∑ j : Fin (m + 1), a j * b ^ (j : ℕ) ≡ ∑ j : Fin (m + 1), a j [MOD δ] := by
      have hterm : ∀ j : Fin (m + 1), a j * b ^ (j : ℕ) ≡ a j [MOD δ] := fun j ↦ by
        simpa using (hb_modEq.pow (j : ℕ)).mul_left (a j)
      exact Finset.univ.induction_on (by rfl) fun j S hjS ih ↦ by
        rw [Finset.sum_insert hjS, Finset.sum_insert hjS]
        exact (hterm j).add ih
    have hn_mod : n % δ = digitSum b n % δ := by
      rw [hsum, hpow]
      exact hsum_modEq
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, hn_mod]

/-- No multiple $n$ of a divisor $\delta > 1$ of $b - 1$ ($b \ge 2$) can be $b$-anti-Niven. -/
theorem not_isAntiNiven_of_dvd_sub_one {b δ n : ℕ} (hb : 2 ≤ b) (hδ : 1 < δ) (hdvd : δ ∣ b - 1)
    (hdvdn : δ ∣ n) : ¬ IsAntiNiven b n := by
  rintro ⟨hn, hcop⟩
  have hdvds : δ ∣ digitSum b n := (dvd_iff_dvd_digitSum hb (by omega) hdvd hn).mp hdvdn
  have hdvd1 : δ ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvds hdvdn
  have hle1 : δ ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd1
  omega

/-- If $b > 2$, $d > 0$, and $p$ is a prime dividing $b - 1$ that does not divide $d$, then every
$b$-anti-Niven $d$-AP has length at most $p - 1$. -/
theorem isAntiNivenAP_length_le_pred_of_prime {b d p n t : ℕ} (hb : 2 < b) (hd : 0 < d)
    (hp : p.Prime) (hpb : p ∣ b - 1) (hpd : ¬ p ∣ d) (hap : IsAntiNivenAP b n d t) :
    t ≤ p - 1 := by
  by_contra hgt
  have hpt : p ≤ t := by
    have hp_pos : 0 < p := hp.pos
    omega
  let f : Fin p → Fin p := fun j ↦ ⟨(n + j.1 * d) % p, Nat.mod_lt _ hp.pos⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have hmod : (n + i.1 * d) % p = (n + j.1 * d) % p := congrArg Fin.val hij
    have hstep : ∀ u v : Fin p, u < v → (n + u.1 * d) % p = (n + v.1 * d) % p → False := by
      intro u v huv hmod_uv
      have hlt_mul : u.1 * d < v.1 * d := Nat.mul_lt_mul_of_pos_right huv hd
      have hle_add : n + u.1 * d ≤ n + v.1 * d := by omega
      have hdvd_diff : p ∣ (n + v.1 * d) - (n + u.1 * d) :=
        (Nat.modEq_iff_dvd' hle_add).mp hmod_uv
      rw [Nat.add_sub_add_left, ← Nat.sub_mul] at hdvd_diff
      rcases hp.dvd_mul.mp hdvd_diff with hdvd_uv | hdvd_d
      · have hle_p : p ≤ v.1 - u.1 := Nat.le_of_dvd (by omega) hdvd_uv
        omega
      · exact hpd hdvd_d
    rcases lt_trichotomy i j with hlt | rfl | hgt_ij
    · exact False.elim (hstep i j hlt hmod)
    · rfl
    · exact False.elim (hstep j i hgt_ij hmod.symm)
  obtain ⟨j, hj⟩ := Finite.injective_iff_surjective.mp hinj ⟨0, hp.pos⟩
  have hp_dvd : p ∣ n + j.1 * d := Nat.dvd_of_mod_eq_zero (congrArg Fin.val hj)
  exact not_isAntiNiven_of_dvd_sub_one (by omega) hp.one_lt hpb hp_dvd
    (hap.2.2.2 j.1 (lt_of_lt_of_le j.2 hpt))

/-- For $b > 2$ and $d > 0$, if $p$ is the least prime dividing $b - 1$ and not dividing $d$, then
every $b$-anti-Niven $d$-AP has length at most $p - 1$. -/
theorem isAntiNivenAP_length_le_of_isLeast_prime {b d p n t : ℕ} (hb : 2 < b) (hd : 0 < d)
    (hp : IsLeast {q : ℕ | q.Prime ∧ q ∣ b - 1 ∧ ¬ q ∣ d} p) (hap : IsAntiNivenAP b n d t) :
    t ≤ p - 1 :=
  isAntiNivenAP_length_le_pred_of_prime hb hd hp.1.1 hp.1.2.1 hp.1.2.2 hap

/-- Supremum form of the least-prime bound: for $b > 2$ and $d > 0$, if $p$ is the least prime
dividing $b - 1$ and not dividing $d$, then `maxAntiNivenAPLength b d ≤ (p - 1 : ℕ)`. -/
theorem maxAntiNivenAPLength_le_of_isLeast_prime {b d p : ℕ} (hb : 2 < b) (hd : 0 < d)
    (hp : IsLeast {q : ℕ | q.Prime ∧ q ∣ b - 1 ∧ ¬ q ∣ d} p) :
    maxAntiNivenAPLength b d ≤ (p - 1 : ℕ) :=
  maxAntiNivenAPLength_le_coe_iff.mpr fun _ _ hap ↦
    isAntiNivenAP_length_le_of_isLeast_prime hb hd hp hap

private lemma dvd_prod_primes_of_forall {n : ℕ} {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime)
    (hdvd : ∀ q ∈ Q, q ∣ n) : (∏ q ∈ Q, q) ∣ n := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    rw [Finset.prod_insert hpS]
    have hp : p.Prime := hQ p (Finset.mem_insert_self p S)
    have hS : ∀ q ∈ S, q.Prime := fun q hq ↦ hQ q (Finset.mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ S, q) := by
      refine Nat.Coprime.prod_right fun q hq ↦ ?_
      have hne : p ≠ q := fun heq ↦ hpS (heq ▸ hq)
      exact (Nat.coprime_primes hp (hS q hq)).mpr hne
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd p (Finset.mem_insert_self p S))
      (ih hS fun q hq ↦ hdvd q (Finset.mem_insert_of_mem hq))

private lemma pow_mul_prod_pred_add_one_modEq_self {b : ℕ} (hb : 2 ≤ b) {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime) (k : ℕ) :
    b ^ (k * (∏ q ∈ Q, (q - 1)) + 1) ≡ b [MOD ∏ q ∈ Q, q] := by
  have hle : b ≤ b ^ (k * (∏ q ∈ Q, (q - 1)) + 1) := by
    simpa using Nat.pow_le_pow_right (Nat.zero_lt_of_lt hb)
      (Nat.le_add_left 1 (k * (∏ q ∈ Q, (q - 1))))
  refine ((Nat.modEq_iff_dvd' hle).mpr ?_).symm
  refine dvd_prod_primes_of_forall hQ fun q hq ↦ ?_
  have hqp : q.Prime := hQ q hq
  have hmod_q : b ^ (k * (∏ r ∈ Q, (r - 1)) + 1) ≡ b [MOD q] := by
    by_cases hqb : q ∣ b
    · have hb0 : b ≡ 0 [MOD q] := Nat.modEq_zero_iff_dvd.mpr hqb
      calc
        b ^ (k * (∏ r ∈ Q, (r - 1)) + 1) = b ^ (k * (∏ r ∈ Q, (r - 1))) * b := pow_succ _ _
        _ ≡ b ^ (k * (∏ r ∈ Q, (r - 1))) * 0 [MOD q] := hb0.mul_left _
        _ = 0 := by rw [mul_zero]
        _ ≡ b [MOD q] := hb0.symm
    · have hcop : b.Coprime q := (hqp.coprime_iff_not_dvd.mpr hqb).symm
      have hflt : b ^ (q - 1) ≡ 1 [MOD q] := Nat.ModEq.pow_card_sub_one_eq_one hqp hcop
      obtain ⟨u, hu⟩ : q - 1 ∣ ∏ r ∈ Q, (r - 1) := Finset.dvd_prod_of_mem (fun r ↦ r - 1) hq
      have hexp : k * (∏ r ∈ Q, (r - 1)) + 1 = (q - 1) * (k * u) + 1 := by
        rw [hu]
        ring
      calc
        b ^ (k * (∏ r ∈ Q, (r - 1)) + 1) = (b ^ (q - 1)) ^ (k * u) * b := by
          rw [hexp, pow_succ, pow_mul]
        _ ≡ 1 ^ (k * u) * b [MOD q] := (hflt.pow (k * u)).mul_right b
        _ = b := by simp
  exact hmod_q.symm.dvd'

/-- For any base $b \ge 2$ and any finite set $Q$ of primes, there exist infinitely many integers
$m \ge 2$ such that $b^{m + 1} \equiv b \pmod{\prod_{q \in Q} q}$. -/
theorem infinite_two_le_pow_succ_modEq_self_prod_primes {b : ℕ} (hb : 2 ≤ b) {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime) : {m : ℕ | 2 ≤ m ∧ b ^ (m + 1) ≡ b [MOD ∏ q ∈ Q, q]}.Infinite := by
  let L := ∏ q ∈ Q, (q - 1)
  have hL_pos : 0 < L := Finset.prod_pos fun q hq ↦ by
    have h1 : 1 < q := (hQ q hq).one_lt
    omega
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ (k + 2) * L) ?_ ?_
  · intro x y hxy
    have heq : x + 2 = y + 2 := Nat.eq_of_mul_eq_mul_right hL_pos hxy
    omega
  · intro k
    refine ⟨?_, pow_mul_prod_pred_add_one_modEq_self hb hQ (k + 2)⟩
    calc
      2 = 2 * 1 := (mul_one 2).symm
      _ ≤ (k + 2) * L := Nat.mul_le_mul (by omega) hL_pos

/-- For any base $b \ge 2$ and any finite set $Q$ of primes, there exist infinitely many integers
$m \ge 2$ such that $b^m \equiv b \pmod{\prod_{q \in Q} q}$. -/
theorem infinite_two_le_pow_modEq_self_prod_primes {b : ℕ} (hb : 2 ≤ b) {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime) : {m : ℕ | 2 ≤ m ∧ b ^ m ≡ b [MOD ∏ q ∈ Q, q]}.Infinite := by
  have hinf := infinite_two_le_pow_succ_modEq_self_prod_primes hb hQ
  refine Set.infinite_of_injOn_mapsTo (fun x _ y _ hxy ↦ Nat.succ.inj hxy) ?_ hinf
  rintro m ⟨hm2, hmod⟩
  exact ⟨by omega, hmod⟩

/-- For any base $b \ge 2$ and any finite set $Q$ of primes, there exist infinitely many positive
integers $m$ such that $b^m \equiv b \pmod{\prod_{q \in Q} q}$. -/
theorem infinite_pow_modEq_self_prod_primes {b : ℕ} (hb : 2 ≤ b) {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime) : {m : ℕ | 0 < m ∧ b ^ m ≡ b [MOD ∏ q ∈ Q, q]}.Infinite := by
  refine Set.Infinite.mono ?_ (infinite_two_le_pow_modEq_self_prod_primes hb hQ)
  rintro m ⟨hm2, hmod⟩
  exact ⟨by omega, hmod⟩

/-! ### Concrete benchmarks -/

/-- In base $10$, $13$ has digit sum $4$ and $\gcd(4, 13) = 1$, so $13$ is $10$-anti-Niven. -/
theorem isAntiNiven_ten_thirteen : IsAntiNiven 10 13 := by
  rw [isAntiNiven_iff]
  have hs : digitSum 10 13 = 4 := by
    have h13 : (13 : ℕ) = 3 + 10 * 1 := rfl
    rw [h13, digitSum_add_base_mul (by omega) (by omega), digitSum_one (by omega)]
  rw [hs]
  exact ⟨by omega, by decide⟩

/-- In base $10$, $12$ has digit sum $3$ and $\gcd(3, 12) = 3 \ne 1$, so $12$ is not
$10$-anti-Niven. -/
theorem not_isAntiNiven_ten_twelve : ¬ IsAntiNiven 10 12 := by
  rw [isAntiNiven_iff]
  have hs : digitSum 10 12 = 3 := by
    have h12 : (12 : ℕ) = 2 + 10 * 1 := rfl
    rw [h12, digitSum_add_base_mul (by omega) (by omega), digitSum_one (by omega)]
  rw [hs]
  decide

/-- In base $10$, $18$ has digit sum $9$ and $9 \mid 18$, so $18$ is $10$-Niven. -/
theorem isNiven_ten_eighteen : IsNiven 10 18 := by
  rw [isNiven_iff]
  have hs : digitSum 10 18 = 9 := by
    have h18 : (18 : ℕ) = 8 + 10 * 1 := rfl
    rw [h18, digitSum_add_base_mul (by omega) (by omega), digitSum_one (by omega)]
  rw [hs]
  exact ⟨by omega, ⟨2, rfl⟩⟩

end Papers.arxiv_2308_05228

end

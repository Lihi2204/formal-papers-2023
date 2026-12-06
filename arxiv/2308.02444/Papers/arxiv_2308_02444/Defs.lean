module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. L. Stewart, "On sequences of integers
   with small prime factors", arXiv:2308.02444, https://arxiv.org/abs/2308.02444. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.MaxPrimeFac
public import Mathlib.Data.Nat.Nth

/-!
# Definitions for Sequences of Integers with Small Prime Factors

This module formalizes the foundational arithmetic and analytic definitions for C. L. Stewart's
*On sequences of integers with small prime factors* (`main.tex`),
under standard Lean axioms:

* `Int.greatestPrimeFactor`: the greatest prime factor $P(n)$ of an integer $n \in \mathbb{Z}$,
  with the convention $P(0) = P(\pm 1) = 1$;
* `Nat.smoothSeqSet`, `Nat.smoothSeq`, and `Nat.IsSmoothSeq`: the set of positive integers $m$
  satisfying $P(m) \le y(m)$, its $1$-indexed strictly increasing enumeration $(n_i)_{i=1}^\infty$
  (with $n_0 = 0$), and the abstract characterization of such enumerations together with its
  uniqueness and consecutive-term doubling bounds;
* `Real.iterClipLog` and `Real.stewartDelta`: the $k$-th iterate $\log_k$ of the clipped natural
  logarithm $t \mapsto \max(1, \log t)$ and the exponent function
  $\delta(x) = \exp(x \log_2 x / \log x)$.

## Main declarations

- `Int.greatestPrimeFactor`, `Int.greatestPrimeFactor_natCast_of_pos`,
  `Int.prime_greatestPrimeFactor_of_one_lt_natAbs`, `Int.greatestPrimeFactor_dvd`,
  `Int.le_greatestPrimeFactor`, `Int.greatestPrimeFactor_le_iff`: greatest prime factor $P(n)$ on
  $\mathbb{Z}$ and its divisibility and upper-bound characterizations.
- `Nat.smoothSeqSet`, `Nat.mem_smoothSeqSet_iff`, `Nat.mem_smoothSeqSet_iff_prime_dvd`,
  `Nat.infinite_smoothSeqSet`: the set of $y$-smooth positive integers $m$ with $P(m) \le y(m)$.
- `Nat.smoothSeq`, `Nat.strictMono_smoothSeq`, `Nat.smoothSeq_mem_smoothSeqSet`,
  `Nat.mem_smoothSeqSet_iff_exists_smoothSeq`, `Nat.smoothSeq_one`, `Nat.smoothSeq_two`,
  `Nat.smoothSeq_three`, `Nat.three_le_smoothSeq`: the $1$-indexed increasing sequence
  $(n_i)_{i=1}^\infty$ of `Nat.smoothSeqSet y` and its initial values and growth properties.
- `Nat.two_mul_mem_smoothSeqSet`, `Nat.smoothSeq_succ_le_two_mul`, `Nat.smoothSeq_sub_le`,
  `Nat.smoothSeq_gap_lt_two_mul`: closure under doubling and consecutive-gap upper bounds when $y$
  is nondecreasing on $(0, \infty)$ with $y(x) \ge 2$.
- `Nat.IsSmoothSeq`, `Nat.isSmoothSeq_smoothSeq`, `Nat.IsSmoothSeq.eq_smoothSeq`: existence and
  uniqueness of the $1$-indexed strictly increasing enumeration of `Nat.smoothSeqSet y`.
- `Real.iterClipLog`, `Real.monotoneOn_iterClipLog`, `Real.tendsto_iterClipLog_atTop`,
  `Real.eventually_iterClipLog_succ_eq_log`: the iterated clipped logarithm $\log_k$ and its
  monotonicity and asymptotic behavior.
- `Real.stewartDelta`, `Real.stewartDelta_pos`, `Real.one_lt_stewartDelta`,
  `Real.monotoneOn_stewartDelta`: the function $\delta(x) = \exp(x \log_2 x / \log x)$ and its
  positivity and monotonicity on $[e, \infty)$.

## Source correspondence

- Section 1, p. 2 (line 131, greatest prime factor $P(n)$ on $\mathbb{Z}$ with
  $P(0) = P(\pm 1) = 1$): `Int.greatestPrimeFactor`, `Int.greatestPrimeFactor_def`,
  `Int.greatestPrimeFactor_zero`, `Int.greatestPrimeFactor_one`,
  `Int.greatestPrimeFactor_neg_one`, `Int.greatestPrimeFactor_neg`,
  `Int.one_le_greatestPrimeFactor`, `Int.greatestPrimeFactor_pos`,
  `Int.greatestPrimeFactor_natCast_of_pos`, `Int.greatestPrimeFactor_natCast_prime`,
  `Int.prime_greatestPrimeFactor_of_one_lt_natAbs`, `Int.greatestPrimeFactor_dvd`,
  `Int.le_greatestPrimeFactor`, `Int.greatestPrimeFactor_le_iff`.
- Section 1, Eq. `\label{3}` (lines 131–134, increasing sequence $(n_i)_{i=1}^\infty$ of positive
  integers with $P(n_i) \le y(n_i)$): `Nat.smoothSeqSet`, `Nat.smoothSeqSet_def`,
  `Nat.mem_smoothSeqSet_iff`, `Nat.mem_smoothSeqSet_iff_prime_dvd`, `Nat.one_mem_smoothSeqSet`,
  `Nat.two_pow_mem_smoothSeqSet`, `Nat.infinite_smoothSeqSet`, `Nat.smoothSeq`,
  `Nat.smoothSeq_zero`, `Nat.smoothSeq_succ`, `Nat.strictMono_smoothSeq`,
  `Nat.smoothSeq_pos_iff`, `Nat.smoothSeq_pos`, `Nat.smoothSeq_mem_smoothSeqSet`,
  `Nat.mem_smoothSeqSet_iff_exists_smoothSeq`, `Nat.le_smoothSeq`,
  `Nat.tendsto_smoothSeq_atTop`, `Nat.smoothSeq_one`, `Nat.smoothSeq_two`,
  `Nat.smoothSeq_three`, `Nat.three_le_smoothSeq`, `Nat.IsSmoothSeq`, `Nat.isSmoothSeq_iff`,
  `Nat.isSmoothSeq_smoothSeq`, `Nat.IsSmoothSeq.eq_smoothSeq`.
- Section 3, Eq. `\label{a}` (lines 297–300, $2 n_i$ in the sequence, $n_{i+1} \le 2 n_i$,
  $n_{i+1} - n_i \le n_i$, and $n_{i+1} - n_i < 2 n_i$): `Nat.two_mul_mem_smoothSeqSet`,
  `Nat.smoothSeq_succ_le_two_mul`, `Nat.smoothSeq_sub_le`, `Nat.smoothSeq_gap_lt_two_mul`.
- Section 1, p. 2 (lines 135–148, iterated clipped logarithm $\log_k$ and
  $\delta(x) = \exp(x \log_2 x / \log x)$): `Real.iterClipLog`, `Real.iterClipLog_def`,
  `Real.iterClipLog_zero`, `Real.iterClipLog_one`, `Real.iterClipLog_succ`,
  `Real.iterClipLog_two`, `Real.one_le_iterClipLog`, `Real.iterClipLog_pos`,
  `Real.monotoneOn_iterClipLog`, `Real.tendsto_iterClipLog_atTop`,
  `Real.eventually_iterClipLog_succ_eq_log`, `Real.stewartDelta`, `Real.stewartDelta_def`,
  `Real.stewartDelta_pos`, `Real.one_lt_stewartDelta`, `Real.monotoneOn_stewartDelta`.

## Formalization notes

None.
-/

@[expose] public section

namespace Int

/-- The greatest prime factor $P(n)$ of an integer $n$, with the convention
$P(0) = P(\pm 1) = 1$. -/
def greatestPrimeFactor (n : ℤ) : ℕ :=
  max 1 n.natAbs.maxPrimeFac

/-- Definitional expansion of `Int.greatestPrimeFactor` in terms of `Nat.maxPrimeFac`. -/
lemma greatestPrimeFactor_def (n : ℤ) :
    greatestPrimeFactor n = max 1 n.natAbs.maxPrimeFac :=
  rfl

/-- Convention $P(0) = 1$ for `Int.greatestPrimeFactor`. -/
@[simp, grind =]
lemma greatestPrimeFactor_zero : greatestPrimeFactor 0 = 1 := by
  simp [greatestPrimeFactor]

/-- Convention $P(1) = 1$ for `Int.greatestPrimeFactor`. -/
@[simp, grind =]
lemma greatestPrimeFactor_one : greatestPrimeFactor 1 = 1 := by
  simp [greatestPrimeFactor]

/-- Negation invariance $P(-n) = P(n)$ for `Int.greatestPrimeFactor`. -/
@[simp, grind =]
lemma greatestPrimeFactor_neg (n : ℤ) :
    greatestPrimeFactor (-n) = greatestPrimeFactor n := by
  simp [greatestPrimeFactor]

/-- Convention $P(-1) = 1$ for `Int.greatestPrimeFactor`. -/
@[grind =]
lemma greatestPrimeFactor_neg_one : greatestPrimeFactor (-1) = 1 := by
  simp

/-- For every integer $n$, the greatest prime factor $P(n)$ is at least $1$. -/
@[simp]
lemma one_le_greatestPrimeFactor (n : ℤ) : 1 ≤ greatestPrimeFactor n :=
  le_max_left 1 _

/-- For every integer $n$, the greatest prime factor $P(n)$ is positive. -/
lemma greatestPrimeFactor_pos (n : ℤ) : 0 < greatestPrimeFactor n :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_greatestPrimeFactor n)

/-- For a positive natural number $n$, `Int.greatestPrimeFactor (n : ℤ)` agrees with
`Nat.maxPrimeFac n`. -/
lemma greatestPrimeFactor_natCast_of_pos {n : ℕ} (hn : 0 < n) :
    greatestPrimeFactor (n : ℤ) = n.maxPrimeFac := by
  rw [greatestPrimeFactor_def, natAbs_natCast, max_eq_right]
  exact Nat.one_le_maxPrimeFac_iff.2 hn

/-- The greatest prime factor of a prime $p$ cast to $\mathbb{Z}$ is $p$ itself. -/
@[simp]
lemma greatestPrimeFactor_natCast_prime {p : ℕ} (hp : p.Prime) :
    greatestPrimeFactor (p : ℤ) = p := by
  rw [greatestPrimeFactor_natCast_of_pos hp.pos, hp.maxPrimeFac_eq_self]

/-- For any integer $n$ with $|n| > 1$, its greatest prime factor $P(n)$ is prime. -/
lemma prime_greatestPrimeFactor_of_one_lt_natAbs {n : ℤ} (hn : 1 < n.natAbs) :
    (greatestPrimeFactor n).Prime := by
  have h1 : 1 ≤ n.natAbs.maxPrimeFac := Nat.one_le_maxPrimeFac_iff.2 (by omega)
  rw [greatestPrimeFactor_def, max_eq_right h1]
  exact Nat.prime_maxPrimeFac_of_one_lt hn

/-- For every integer $n$, its greatest prime factor $P(n)$ divides $n$ in $\mathbb{Z}$. -/
lemma greatestPrimeFactor_dvd (n : ℤ) : (greatestPrimeFactor n : ℤ) ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have h1 : 1 ≤ n.natAbs := Nat.one_le_iff_ne_zero.2 (natAbs_ne_zero.2 hn)
    rw [greatestPrimeFactor_def, max_eq_right (Nat.one_le_maxPrimeFac_iff.2 h1)]
    exact ofNat_dvd_left.2 Nat.maxPrimeFac_dvd

/-- Every prime $p$ dividing a nonzero integer $n$ is at most $P(n)$. -/
lemma le_greatestPrimeFactor {n : ℤ} (hn : n ≠ 0) {p : ℕ} (hp : p.Prime)
    (hdvd : (p : ℤ) ∣ n) : p ≤ greatestPrimeFactor n := by
  refine (Nat.le_maxPrimeFac (natAbs_ne_zero.2 hn) hp ?_).trans (le_max_right 1 _)
  exact ofNat_dvd_left.1 hdvd

/-- For $B \ge 1$ and $n \ne 0$, $P(n) \le B$ holds if and only if every prime dividing $n$ is at
most $B$. -/
lemma greatestPrimeFactor_le_iff {n : ℤ} {B : ℕ} (hB : 1 ≤ B) (hn : n ≠ 0) :
    greatestPrimeFactor n ≤ B ↔ ∀ p : ℕ, p.Prime → (p : ℤ) ∣ n → p ≤ B := by
  constructor
  · intro h p hp hdvd
    exact (le_greatestPrimeFactor hn hp hdvd).trans h
  · intro h
    by_cases hn1 : n.natAbs ≤ 1
    · have habs : n.natAbs = 1 := by
        have hpos := natAbs_pos.2 hn
        omega
      simpa [greatestPrimeFactor_def, habs] using hB
    · push Not at hn1
      exact h _ (prime_greatestPrimeFactor_of_one_lt_natAbs hn1) (greatestPrimeFactor_dvd n)

end Int

namespace Nat

/-- The set of positive integers $m$ whose greatest prime factor satisfies $P(m) \le y(m)$. -/
def smoothSeqSet (y : ℝ → ℝ) : Set ℕ :=
  {m : ℕ | 0 < m ∧ (Int.greatestPrimeFactor (m : ℤ) : ℝ) ≤ y m}

/-- The $1$-indexed strictly increasing enumeration $(n_i)_{i=1}^\infty$ of `smoothSeqSet y`,
extended by $n_0 = 0$. -/
noncomputable def smoothSeq (y : ℝ → ℝ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => Nat.nth (· ∈ smoothSeqSet y) i

/-- Predicate asserting that $n : \mathbb{N} \to \mathbb{N}$ is a strictly increasing $1$-indexed
enumeration of `smoothSeqSet y` on $\{1, 2, \dots\}$. -/
def IsSmoothSeq (y : ℝ → ℝ) (n : ℕ → ℕ) : Prop :=
  StrictMonoOn n (Set.Ici 1) ∧ n '' Set.Ici 1 = smoothSeqSet y

/-- Definitional expansion of `Nat.smoothSeqSet`. -/
lemma smoothSeqSet_def (y : ℝ → ℝ) :
    smoothSeqSet y = {m : ℕ | 0 < m ∧ (Int.greatestPrimeFactor (m : ℤ) : ℝ) ≤ y m} :=
  rfl

/-- Membership in `smoothSeqSet y` in terms of positivity and `Nat.maxPrimeFac`. -/
@[simp, grind =]
lemma mem_smoothSeqSet_iff {y : ℝ → ℝ} {m : ℕ} :
    m ∈ smoothSeqSet y ↔ 0 < m ∧ (m.maxPrimeFac : ℝ) ≤ y m :=
  and_congr_right fun hm ↦ by rw [Int.greatestPrimeFactor_natCast_of_pos hm]

/-- When $y(m) \ge 1$, a natural number $m$ belongs to `smoothSeqSet y` if and only if $m > 0$
and every prime factor $p$ of $m$ satisfies $p \le y(m)$. -/
lemma mem_smoothSeqSet_iff_prime_dvd {y : ℝ → ℝ} {m : ℕ} (hy : 1 ≤ y m) :
    m ∈ smoothSeqSet y ↔ 0 < m ∧ ∀ p : ℕ, p.Prime → p ∣ m → (p : ℝ) ≤ y m := by
  rw [mem_smoothSeqSet_iff]
  refine and_congr_right fun hm ↦ ⟨fun h p hp hdvd ↦ ?_, fun h ↦ ?_⟩
  · exact (Nat.cast_le.2 (le_maxPrimeFac hm.ne' hp hdvd)).trans h
  · obtain rfl | hm1 : m = 1 ∨ 1 < m := by omega
    · simpa using hy
    · exact h _ (prime_maxPrimeFac_of_one_lt hm1) maxPrimeFac_dvd

/-- Whenever $y(1) \ge 1$, the integer $1$ belongs to `smoothSeqSet y`. -/
lemma one_mem_smoothSeqSet {y : ℝ → ℝ} (hy : 1 ≤ y 1) : 1 ∈ smoothSeqSet y := by
  simpa using hy

/-- Whenever $y(x) \ge 2$ for all $x > 0$, every power of $2$ belongs to `smoothSeqSet y`. -/
lemma two_pow_mem_smoothSeqSet {y : ℝ → ℝ} (hy : ∀ x > 0, 2 ≤ y x) (k : ℕ) :
    2 ^ k ∈ smoothSeqSet y := by
  rcases eq_or_ne k 0 with rfl | hk
  · exact one_mem_smoothSeqSet (by linarith [hy 1 one_pos])
  · rw [mem_smoothSeqSet_iff, maxPrimeFac_pow hk, Prime.maxPrimeFac_eq_self prime_two, cast_ofNat]
    exact ⟨Nat.pos_of_ne_zero (pow_ne_zero k two_ne_zero), hy _ (by positivity)⟩

/-- Whenever $y(x) \ge 2$ for all $x > 0$, the set `smoothSeqSet y` is infinite. -/
lemma infinite_smoothSeqSet {y : ℝ → ℝ} (hy : ∀ x > 0, 2 ≤ y x) :
    (smoothSeqSet y).Infinite :=
  Set.infinite_of_injective_forall_mem (Nat.pow_right_injective (by norm_num : 1 < 2))
    (two_pow_mem_smoothSeqSet hy)

/-- The value of `smoothSeq y` at index $0$ is $0$. -/
@[simp, grind =]
lemma smoothSeq_zero (y : ℝ → ℝ) : smoothSeq y 0 = 0 :=
  rfl

/-- For every $i \in \mathbb{N}$, `smoothSeq y (i + 1)` is `Nat.nth (· ∈ smoothSeqSet y) i`. -/
lemma smoothSeq_succ (y : ℝ → ℝ) (i : ℕ) :
    smoothSeq y (i + 1) = Nat.nth (· ∈ smoothSeqSet y) i :=
  rfl

/-- Whenever $y(x) \ge 2$ for all $x > 0$, the sequence `smoothSeq y` is strictly monotone on
$\mathbb{N}$. -/
lemma strictMono_smoothSeq {y : ℝ → ℝ} (hy : ∀ x > 0, 2 ≤ y x) :
    StrictMono (smoothSeq y) := by
  have hinf : (Set.ofPred (· ∈ smoothSeqSet y)).Infinite := infinite_smoothSeqSet hy
  intro a b hab
  cases b with
  | zero => omega
  | succ l =>
    cases a with
    | zero =>
      rw [smoothSeq_zero, smoothSeq_succ]
      exact (mem_smoothSeqSet_iff.1 (nth_mem_of_infinite hinf l)).1
    | succ k =>
      rw [smoothSeq_succ, smoothSeq_succ]
      exact nth_strictMono hinf (Nat.succ_lt_succ_iff.1 hab)

/-- Whenever $y(x) \ge 2$ for all $x > 0$, `smoothSeq y i` is positive if and only if $i \ge 1$. -/
lemma smoothSeq_pos_iff {y : ℝ → ℝ} (hy : ∀ x > 0, 2 ≤ y x) {i : ℕ} :
    0 < smoothSeq y i ↔ 1 ≤ i := by
  cases i with
  | zero => simp
  | succ k =>
    simpa using strictMono_smoothSeq hy (Nat.zero_lt_succ k)

/-- Whenever $y(x) \ge 2$ for all $x > 0$, `smoothSeq y i` is positive for all $i \ge 1$. -/
lemma smoothSeq_pos {y : ℝ → ℝ} (hy : ∀ x > 0, 2 ≤ y x) {i : ℕ} (hi : 1 ≤ i) :
    0 < smoothSeq y i :=
  (smoothSeq_pos_iff hy).2 hi

/-- Whenever $y(x) \ge 2$ for all $x > 0$, every term `smoothSeq y i` with $i \ge 1$ belongs to
`smoothSeqSet y`. -/
lemma smoothSeq_mem_smoothSeqSet {y : ℝ → ℝ} (hy : ∀ x > 0, 2 ≤ y x) {i : ℕ} (hi : 1 ≤ i) :
    smoothSeq y i ∈ smoothSeqSet y := by
  cases i with
  | zero => omega
  | succ k =>
    rw [smoothSeq_succ]
    exact nth_mem_of_infinite (infinite_smoothSeqSet hy) k

/-- Whenever $y(x) \ge 2$ for all $x > 0$, a natural number $m$ belongs to `smoothSeqSet y` if and
only if $m = \mathrm{smoothSeq}\ y\ i$ for some $i \ge 1$. -/
lemma mem_smoothSeqSet_iff_exists_smoothSeq {y : ℝ → ℝ} (hy : ∀ x > 0, 2 ≤ y x) {m : ℕ} :
    m ∈ smoothSeqSet y ↔ ∃ i ≥ 1, smoothSeq y i = m := by
  constructor
  · intro hm
    have hr := range_nth_of_infinite (p := (· ∈ smoothSeqSet y)) (infinite_smoothSeqSet hy)
    have hm' : m ∈ Set.range (nth (· ∈ smoothSeqSet y)) := hr.symm ▸ hm
    rcases hm' with ⟨k, rfl⟩
    exact ⟨k + 1, Nat.le_add_left 1 k, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact smoothSeq_mem_smoothSeqSet hy hi

/-- Whenever $y(x) \ge 2$ for all $x > 0$, every index $i$ satisfies
$i \le \mathrm{smoothSeq}\ y\ i$. -/
lemma le_smoothSeq {y : ℝ → ℝ} (hy : ∀ x > 0, 2 ≤ y x) (i : ℕ) :
    i ≤ smoothSeq y i :=
  (strictMono_smoothSeq hy).id_le i

/-- Whenever $y(x) \ge 2$ for all $x > 0$, `smoothSeq y` tends to infinity along `Filter.atTop`. -/
lemma tendsto_smoothSeq_atTop {y : ℝ → ℝ} (hy : ∀ x > 0, 2 ≤ y x) :
    Filter.Tendsto (smoothSeq y) Filter.atTop Filter.atTop :=
  (strictMono_smoothSeq hy).tendsto_atTop

/-- Whenever $y(x) \ge 2$ for all $x > 0$, the first term of `smoothSeq y` is $1$. -/
lemma smoothSeq_one {y : ℝ → ℝ} (hy : ∀ x > 0, 2 ≤ y x) :
    smoothSeq y 1 = 1 := by
  have h1 : 1 ∈ smoothSeqSet y := one_mem_smoothSeqSet (by linarith [hy 1 one_pos])
  rcases (mem_smoothSeqSet_iff_exists_smoothSeq hy).1 h1 with ⟨i, hi, hi_eq⟩
  have hpos : 0 < smoothSeq y 1 := smoothSeq_pos hy le_rfl
  have hle : smoothSeq y 1 ≤ 1 := ((strictMono_smoothSeq hy).monotone hi).trans_eq hi_eq
  omega

/-- Whenever $y(x) \ge 2$ for all $x > 0$, the second term of `smoothSeq y` is $2$. -/
lemma smoothSeq_two {y : ℝ → ℝ} (hy : ∀ x > 0, 2 ≤ y x) :
    smoothSeq y 2 = 2 := by
  have h2 : 2 ∈ smoothSeqSet y := by simpa using two_pow_mem_smoothSeqSet hy 1
  rcases (mem_smoothSeqSet_iff_exists_smoothSeq hy).1 h2 with ⟨i, hi, hi_eq⟩
  have hs1 : smoothSeq y 1 = 1 := smoothSeq_one hy
  have hi2 : 2 ≤ i := by
    by_contra hlt
    have hi1 : i = 1 := by omega
    subst hi1
    omega
  have hgt : 1 < smoothSeq y 2 := hs1 ▸ strictMono_smoothSeq hy (by norm_num : 1 < 2)
  have hle : smoothSeq y 2 ≤ 2 := ((strictMono_smoothSeq hy).monotone hi2).trans_eq hi_eq
  omega

/-- Whenever $y(x) \ge 3$ for all $x > 0$, the third term of `smoothSeq y` is $3$. -/
lemma smoothSeq_three {y : ℝ → ℝ} (hy : ∀ x > 0, 3 ≤ y x) :
    smoothSeq y 3 = 3 := by
  have hy2 : ∀ x > 0, 2 ≤ y x := fun x hx ↦ by linarith [hy x hx]
  have h3 : 3 ∈ smoothSeqSet y := by
    rw [mem_smoothSeqSet_iff, Prime.maxPrimeFac_eq_self prime_three]
    exact ⟨by norm_num, by simpa using hy 3 (by positivity)⟩
  rcases (mem_smoothSeqSet_iff_exists_smoothSeq hy2).1 h3 with ⟨i, hi, hi_eq⟩
  have hs1 : smoothSeq y 1 = 1 := smoothSeq_one hy2
  have hs2 : smoothSeq y 2 = 2 := smoothSeq_two hy2
  have hi3 : 3 ≤ i := by
    by_contra hlt
    have hi12 : i = 1 ∨ i = 2 := by omega
    rcases hi12 with rfl | rfl <;> omega
  have hgt : 2 < smoothSeq y 3 := hs2 ▸ strictMono_smoothSeq hy2 (by norm_num : 2 < 3)
  have hle : smoothSeq y 3 ≤ 3 := ((strictMono_smoothSeq hy2).monotone hi3).trans_eq hi_eq
  omega

/-- Whenever $y(x) \ge 3$ for all $x > 0$, every term `smoothSeq y i` with $i \ge 3$ is at least
$3$. -/
lemma three_le_smoothSeq {y : ℝ → ℝ} (hy : ∀ x > 0, 3 ≤ y x) {i : ℕ} (hi : 3 ≤ i) :
    3 ≤ smoothSeq y i := by
  have hy2 : ∀ x > 0, 2 ≤ y x := fun x hx ↦ by linarith [hy x hx]
  exact (smoothSeq_three hy).symm.trans_le ((strictMono_smoothSeq hy2).monotone hi)

/-- If $y$ is nondecreasing on $(0, \infty)$ and satisfies $y(x) \ge 2$ for all $x > 0$, then
`smoothSeqSet y` is closed under multiplication by $2$. -/
lemma two_mul_mem_smoothSeqSet {y : ℝ → ℝ} (hy_mono : MonotoneOn y (Set.Ioi 0))
    (hy_ge : ∀ x > 0, 2 ≤ y x) {m : ℕ} (hm : m ∈ smoothSeqSet y) :
    2 * m ∈ smoothSeqSet y := by
  rw [mem_smoothSeqSet_iff] at hm ⊢
  refine ⟨by omega, ?_⟩
  rw [maxPrimeFac_mul two_ne_zero hm.1.ne', Prime.maxPrimeFac_eq_self prime_two, Nat.cast_max,
    Nat.cast_ofNat]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm.1
  have h2m_pos : (0 : ℝ) < (2 * m : ℕ) := Nat.cast_pos.2 (by omega)
  refine max_le (hy_ge _ h2m_pos) (hm.2.trans (hy_mono hm_pos h2m_pos ?_))
  exact_mod_cast Nat.le_mul_of_pos_left m zero_lt_two

/-- If $y$ is nondecreasing on $(0, \infty)$ and satisfies $y(x) \ge 2$ for all $x > 0$, then
$n_{i+1} \le 2 n_i$ for every $i \ge 1$. -/
lemma smoothSeq_succ_le_two_mul {y : ℝ → ℝ} (hy_mono : MonotoneOn y (Set.Ioi 0))
    (hy_ge : ∀ x > 0, 2 ≤ y x) {i : ℕ} (hi : 1 ≤ i) :
    smoothSeq y (i + 1) ≤ 2 * smoothSeq y i := by
  have hm : smoothSeq y i ∈ smoothSeqSet y := smoothSeq_mem_smoothSeqSet hy_ge hi
  have h2m : 2 * smoothSeq y i ∈ smoothSeqSet y := two_mul_mem_smoothSeqSet hy_mono hy_ge hm
  rcases (mem_smoothSeqSet_iff_exists_smoothSeq hy_ge).1 h2m with ⟨j, _, hj⟩
  have hpos : 0 < smoothSeq y i := smoothSeq_pos hy_ge hi
  have hlt : smoothSeq y i < smoothSeq y j := by omega
  have hij : i + 1 ≤ j := (strictMono_smoothSeq hy_ge).lt_iff_lt.1 hlt
  exact ((strictMono_smoothSeq hy_ge).monotone hij).trans_eq hj

/-- If $y$ is nondecreasing on $(0, \infty)$ and satisfies $y(x) \ge 2$ for all $x > 0$, then
$n_{i+1} - n_i \le n_i$ in $\mathbb{N}$ for every $i \ge 1$. -/
lemma smoothSeq_sub_le {y : ℝ → ℝ} (hy_mono : MonotoneOn y (Set.Ioi 0))
    (hy_ge : ∀ x > 0, 2 ≤ y x) {i : ℕ} (hi : 1 ≤ i) :
    smoothSeq y (i + 1) - smoothSeq y i ≤ smoothSeq y i := by
  have h := smoothSeq_succ_le_two_mul hy_mono hy_ge hi
  omega

/-- If $y$ is nondecreasing on $(0, \infty)$ and satisfies $y(x) \ge 2$ for all $x > 0$, then
$n_{i+1} - n_i < 2 n_i$ in $\mathbb{R}$ for every $i \ge 1$. -/
lemma smoothSeq_gap_lt_two_mul {y : ℝ → ℝ} (hy_mono : MonotoneOn y (Set.Ioi 0))
    (hy_ge : ∀ x > 0, 2 ≤ y x) {i : ℕ} (hi : 1 ≤ i) :
    (smoothSeq y (i + 1) : ℝ) - smoothSeq y i < 2 * smoothSeq y i := by
  have hle : (smoothSeq y (i + 1) : ℝ) ≤ (2 * smoothSeq y i : ℕ) :=
    Nat.cast_le.2 (smoothSeq_succ_le_two_mul hy_mono hy_ge hi)
  have hpos : (0 : ℝ) < smoothSeq y i := Nat.cast_pos.2 (smoothSeq_pos hy_ge hi)
  push_cast at hle
  linarith

/-- Definitional characterization of `Nat.IsSmoothSeq`. -/
lemma isSmoothSeq_iff {y : ℝ → ℝ} {n : ℕ → ℕ} :
    IsSmoothSeq y n ↔ StrictMonoOn n (Set.Ici 1) ∧ n '' Set.Ici 1 = smoothSeqSet y :=
  Iff.rfl

/-- Whenever $y(x) \ge 2$ for all $x > 0$, `smoothSeq y` satisfies `IsSmoothSeq y`. -/
lemma isSmoothSeq_smoothSeq {y : ℝ → ℝ} (hy : ∀ x > 0, 2 ≤ y x) :
    IsSmoothSeq y (smoothSeq y) := by
  refine ⟨(strictMono_smoothSeq hy).strictMonoOn _, ?_⟩
  ext m
  simp only [Set.mem_image, Set.mem_Ici]
  exact (mem_smoothSeqSet_iff_exists_smoothSeq hy).symm

/-- Uniqueness of the $1$-indexed smooth sequence: whenever $y(x) \ge 2$ for all $x > 0$, any
sequence $n$ satisfying `IsSmoothSeq y n` agrees with `smoothSeq y` for all $i \ge 1$. -/
lemma IsSmoothSeq.eq_smoothSeq {y : ℝ → ℝ} {n : ℕ → ℕ} (hy : ∀ x > 0, 2 ≤ y x)
    (hn : IsSmoothSeq y n) {i : ℕ} (hi : 1 ≤ i) :
    n i = smoothSeq y i := by
  have hf_mono : StrictMono (fun k ↦ n (k + 1)) := fun a b hab ↦
    hn.1 (Nat.le_add_left 1 a) (Nat.le_add_left 1 b) (Nat.add_lt_add_right hab 1)
  have hg_mono : StrictMono (fun k ↦ smoothSeq y (k + 1)) := fun a b hab ↦
    strictMono_smoothSeq hy (Nat.add_lt_add_right hab 1)
  have hrange : Set.range (fun k ↦ n (k + 1)) = Set.range (fun k ↦ smoothSeq y (k + 1)) := by
    ext m
    constructor
    · rintro ⟨k, rfl⟩
      have hm : n (k + 1) ∈ smoothSeqSet y := hn.2 ▸ ⟨k + 1, Nat.le_add_left 1 k, rfl⟩
      rcases (mem_smoothSeqSet_iff_exists_smoothSeq hy).1 hm with ⟨j, hj, hj_eq⟩
      exact ⟨j - 1, by simpa [Nat.sub_add_cancel hj] using hj_eq⟩
    · rintro ⟨k, rfl⟩
      have hm : smoothSeq y (k + 1) ∈ n '' Set.Ici 1 :=
        hn.2.symm ▸ smoothSeq_mem_smoothSeqSet hy (Nat.le_add_left 1 k)
      rcases hm with ⟨j, hj, hj_eq⟩
      exact ⟨j - 1, by simpa [Nat.sub_add_cancel hj] using hj_eq⟩
  have heq : ∀ k : ℕ, n (k + 1) = smoothSeq y (k + 1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      have hk_in : smoothSeq y (k + 1) ∈ Set.range (fun m ↦ n (m + 1)) := hrange ▸ ⟨k, rfl⟩
      rcases hk_in with ⟨m, hm⟩
      dsimp only at hm
      have hkm : k ≤ m := by
        by_contra hlt
        push Not at hlt
        have heqm : n (m + 1) = smoothSeq y (m + 1) := ih m hlt
        have hlt_val : smoothSeq y (m + 1) < smoothSeq y (k + 1) := hg_mono hlt
        omega
      have hle1 : n (k + 1) ≤ smoothSeq y (k + 1) := (hf_mono.monotone hkm).trans_eq hm
      have hn_in : n (k + 1) ∈ Set.range (fun m ↦ smoothSeq y (m + 1)) := hrange.symm ▸ ⟨k, rfl⟩
      rcases hn_in with ⟨m', hm'⟩
      dsimp only at hm'
      have hkm' : k ≤ m' := by
        by_contra hlt
        push Not at hlt
        have heqm' : n (m' + 1) = smoothSeq y (m' + 1) := ih m' hlt
        have hlt_val : n (m' + 1) < n (k + 1) := hf_mono hlt
        omega
      have hle2 : smoothSeq y (k + 1) ≤ n (k + 1) := (hg_mono.monotone hkm').trans_eq hm'
      omega
  simpa [Nat.sub_add_cancel hi] using heq (i - 1)

end Nat

namespace Real

/-- The $k$-th iterate of the clipped natural logarithm $t \mapsto \max(1, \log t)$. -/
noncomputable def iterClipLog (k : ℕ) (x : ℝ) : ℝ :=
  (fun t ↦ max 1 (Real.log t))^[k] x

/-- The exponent function $\delta(x) = \exp(x \log_2 x / \log x)$, where $\log_2$ denotes
`Real.iterClipLog 2`. -/
noncomputable def stewartDelta (x : ℝ) : ℝ :=
  Real.exp (x * iterClipLog 2 x / Real.log x)

/-- Definitional expansion of `Real.iterClipLog`. -/
lemma iterClipLog_def (k : ℕ) (x : ℝ) :
    iterClipLog k x = (fun t ↦ max 1 (Real.log t))^[k] x :=
  rfl

/-- Zero-fold iterate of the clipped logarithm: $\log_0 x = x$. -/
@[simp, grind =]
lemma iterClipLog_zero (x : ℝ) : iterClipLog 0 x = x :=
  rfl

/-- One-fold iterate of the clipped logarithm: $\log_1 x = \max(1, \log x)$. -/
@[simp, grind =]
lemma iterClipLog_one (x : ℝ) : iterClipLog 1 x = max 1 (Real.log x) :=
  rfl

/-- Step equation for `Real.iterClipLog`: $\log_{k+1} x = \max(1, \log(\log_k x))$. -/
lemma iterClipLog_succ (k : ℕ) (x : ℝ) :
    iterClipLog (k + 1) x = max 1 (Real.log (iterClipLog k x)) :=
  Function.iterate_succ_apply' (fun t ↦ max 1 (Real.log t)) k x

/-- Explicit formula for `Real.iterClipLog 2`. -/
lemma iterClipLog_two (x : ℝ) :
    iterClipLog 2 x = max 1 (Real.log (max 1 (Real.log x))) :=
  rfl

/-- For every $k \ge 1$ and $x \in \mathbb{R}$, `iterClipLog k x` is at least $1$. -/
lemma one_le_iterClipLog {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    1 ≤ iterClipLog k x := by
  cases k with
  | zero => omega
  | succ m =>
    rw [iterClipLog_succ]
    exact le_max_left 1 _

/-- For every $k \ge 1$ and $x \in \mathbb{R}$, `iterClipLog k x` is strictly positive. -/
lemma iterClipLog_pos {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    0 < iterClipLog k x :=
  lt_of_lt_of_le zero_lt_one (one_le_iterClipLog hk x)

/-- For every $k \in \mathbb{N}$, `iterClipLog k` is nondecreasing on $(0, \infty)$. -/
lemma monotoneOn_iterClipLog (k : ℕ) :
    MonotoneOn (iterClipLog k) (Set.Ioi 0) := by
  induction k with
  | zero => exact monotoneOn_id
  | succ m ih =>
    intro a ha b hb hab
    rw [iterClipLog_succ, iterClipLog_succ]
    have ha_pos : 0 < iterClipLog m a := by
      cases m with
      | zero => exact ha
      | succ l => exact iterClipLog_pos (Nat.succ_pos l) a
    exact max_le_max_left 1 (Real.log_le_log ha_pos (ih ha hb hab))

/-- For every $k \in \mathbb{N}$, `iterClipLog k x` tends to $+\infty$ as $x \to +\infty$. -/
lemma tendsto_iterClipLog_atTop (k : ℕ) :
    Filter.Tendsto (iterClipLog k) Filter.atTop Filter.atTop := by
  induction k with
  | zero => exact Filter.tendsto_id
  | succ m ih =>
    have hstep : Filter.Tendsto (fun t ↦ max 1 (Real.log t)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun t ↦ le_max_right 1 (Real.log t)) Real.tendsto_log_atTop
    have hcomp := hstep.comp ih
    simpa only [Function.comp_def, ← iterClipLog_succ] using hcomp

/-- For every $k \in \mathbb{N}$, `iterClipLog (k + 1) x = Real.log (iterClipLog k x)` holds
eventually as $x \to +\infty$. -/
lemma eventually_iterClipLog_succ_eq_log (k : ℕ) :
    ∀ᶠ x in Filter.atTop, iterClipLog (k + 1) x = Real.log (iterClipLog k x) := by
  have hlog : Filter.Tendsto (fun x ↦ Real.log (iterClipLog k x)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (tendsto_iterClipLog_atTop k)
  filter_upwards [hlog.eventually_ge_atTop 1] with x hx
  rw [iterClipLog_succ, max_eq_right hx]

/-- Definitional expansion of `Real.stewartDelta`. -/
lemma stewartDelta_def (x : ℝ) :
    stewartDelta x = Real.exp (x * iterClipLog 2 x / Real.log x) :=
  rfl

/-- For every $x \in \mathbb{R}$, `stewartDelta x` is strictly positive. -/
lemma stewartDelta_pos (x : ℝ) : 0 < stewartDelta x :=
  Real.exp_pos _

/-- For every $x \ge 2$, `stewartDelta x` is strictly greater than $1$. -/
lemma one_lt_stewartDelta {x : ℝ} (hx : 2 ≤ x) : 1 < stewartDelta x := by
  rw [stewartDelta_def, Real.one_lt_exp_iff]
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hiter : 0 < iterClipLog 2 x := iterClipLog_pos (by omega) x
  positivity

/-- The function `stewartDelta` is nondecreasing on $[e, \infty)$. -/
lemma monotoneOn_stewartDelta : MonotoneOn stewartDelta (Set.Ici (Real.exp 1)) := by
  intro a ha b hb hab
  rw [Set.mem_Ici] at ha hb
  rw [stewartDelta_def, stewartDelta_def, Real.exp_le_exp]
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have ha0 : 0 < a := lt_of_lt_of_le he ha
  have hb0 : 0 < b := lt_of_lt_of_le he hb
  have hloga1 : 1 ≤ Real.log a := by
    simpa [Real.log_exp] using Real.log_le_log he ha
  have hloga0 : 0 < Real.log a := lt_of_lt_of_le zero_lt_one hloga1
  have hlogb0 : 0 < Real.log b := lt_of_lt_of_le hloga0 (Real.log_le_log ha0 hab)
  have hdiv : a / Real.log a ≤ b / Real.log b := by
    rw [div_le_div_iff₀ hloga0 hlogb0]
    have hlog_ba : Real.log (b / a) ≤ b / a - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
    rw [Real.log_div hb0.ne' ha0.ne'] at hlog_ba
    have hmul : a * (Real.log b - Real.log a) ≤ b - a := by
      have h1 := mul_le_mul_of_nonneg_left hlog_ba ha0.le
      have h2 : a * (b / a - 1) = b - a := by
        field_simp
      linarith
    have hba : b - a ≤ (b - a) * Real.log a :=
      le_mul_of_one_le_right (sub_nonneg.2 hab) hloga1
    linarith
  have hiter : iterClipLog 2 a ≤ iterClipLog 2 b :=
    monotoneOn_iterClipLog 2 ha0 hb0 hab
  have hprod : a / Real.log a * iterClipLog 2 a ≤ b / Real.log b * iterClipLog 2 b :=
    mul_le_mul hdiv hiter (iterClipLog_pos (by omega) a).le (div_nonneg hb0.le hlogb0.le)
  simpa only [div_mul_eq_mul_div] using hprod

end Real

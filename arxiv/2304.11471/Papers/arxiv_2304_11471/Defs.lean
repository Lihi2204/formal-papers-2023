module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Krattenthaler, Thomas W. Müller,
   "The congruence properties of Romik's sequence of Taylor coefficients of Jacobi's theta
   function $\theta_3$", arXiv:2304.11471, https://arxiv.org/abs/2304.11471. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Padics.LegendreKummer
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Int.ModEq

/-!
# Core Sequences $u(n)$ and $v(n)$, Odd-Residue Products, and Classical Carry Criteria

This module formalizes the odd-residue products $\Pi_1(N)$ and $\Pi_3(N)$, the recursive integer
sequences $u(n)$ and $v(n)$ (together with their generalized parametric versions $u_{f, g}(n)$ and
$v_g(n)$), and the classical factorial and binomial $p$-adic valuation criteria from Sections 1--3
of Krattenthaler and Müller (`arXiv:2304.11471`) under standard Lean axioms.

## Main declarations

* `legendre_formula`, `legendre_formula_div`, `kummer_theorem`, `mul_carries_eq_digits_sum`,
  `carries_eq_digits_sum`: Legendre's formula, Kummer's carry theorem, and the digit-sum carry
  identity of Section 3.
* `pi1`, `pi3`: the squared odd-residue products $\Pi_1(N) = \prod_{j=1}^N (4j-1)^2$ and
  $\Pi_3(N) = \prod_{j=1}^N (4j-3)^2$.
* `genU`, `romikU`, `genU_half_prime_sub_one_modEq`, `romikU_half_prime_sub_one_modEq`: the
  generalized and Romik $u$-sequences and their congruence modulo odd primes at $(p - 1) / 2$.
* `two_dvd_sum_choose_mul`, `genRecV`, `romikV`, `two_mul_genRecV`, `two_mul_romikV`,
  `romikV_eq_field`: the integral $v$-recurrence and its characteristic-zero field reformulation.

## Source correspondence

* `main.tex` (`arXiv:2304.11471`, Sections 1--3):
  * `\eqref{eq:Pi13}`, Lemma `\ref{lem:Pi13}`: `pi1`, `pi3`, `pow_two_mul_div_dvd_pi1`,
    `pow_two_mul_div_dvd_pi3`, `pow_two_mul_div_add_dvd_pi3`, `two_mul_div_le_padicValNat_pi1`,
    `two_mul_div_le_padicValNat_pi3`, `two_mul_div_add_le_padicValNat_pi3`,
    `sq_dvd_pi1_half_prime_sub_one`, `not_dvd_pi1_half_prime_sub_one`.
  * `\eqref{eq:Rek1}`, `\eqref{eq:Rek1-Pi}`: `genU`, `romikU`, `romikU_one`, `romikU_two`,
    `genU_half_prime_sub_one_modEq`, `romikU_half_prime_sub_one_modEq`.
  * `\eqref{eq:Rek2}`, `\eqref{eq:vxdef}`: `two_dvd_sum_choose_mul`, `genRecV`, `romikV`,
    `two_mul_genRecV`, `two_mul_romikV`, `romikV_eq_field`, `romikV_one`, `romikV_two`.
  * Lemma `\ref{lem:4}`: `legendre_formula`, `legendre_formula_div`.
  * Lemma `\ref{lem:5}`: `kummer_theorem`.
  * Lemma `\ref{lem:4-5}`: `carries_eq_digits_sum`, `mul_carries_eq_digits_sum`.

## Formalization Notes

None.
-/

public section

open scoped Finset Nat

namespace Papers.arxiv_2304_11471

section ClassicalCriteria

/-- Legendre's formula in cleared-denominator form: for any prime $p$ and $N \ge 0$,
$(p - 1) v_p(N!) = N - s_p(N)$, where $s_p(N)$ is the sum of base-$p$ digits of $N$. -/
theorem legendre_formula {p : ℕ} (hp : p.Prime) (N : ℕ) :
    (p - 1) * padicValNat p (N !) = N - (p.digits N).sum := by
  rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp]
  exact Nat.sub_one_mul_factorization_factorial hp

/-- Legendre's formula in quotient form: for any prime $p$ and $N \ge 0$,
$v_p(N!) = (N - s_p(N)) / (p - 1)$. -/
theorem legendre_formula_div {p : ℕ} (hp : p.Prime) (N : ℕ) :
    padicValNat p (N !) = (N - (p.digits N).sum) / (p - 1) := by
  have h := legendre_formula hp N
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  rw [← h, Nat.mul_div_cancel_left _ hp1]

/-- Kummer's theorem: for any prime $p$ and $K \le N$, the $p$-adic valuation of $\binom{N}{K}$
equals the number of base-$p$ carries when adding $K$ and $N - K$. -/
theorem kummer_theorem {p : ℕ} (hp : p.Prime) {N K : ℕ} (hKN : K ≤ N) :
    padicValNat p (N.choose K) = Nat.padicCarries p K (N - K) :=
  Nat.padicValNat_choose_eq_padicCarries hp hKN

/-- Cleared-denominator form of the digit-sum carry identity: for a prime $p$ and $A, B \ge 0$,
$(p - 1) \cdot \mathrm{carries}_p(A, B) = s_p(A) + s_p(B) - s_p(A + B)$. -/
theorem mul_carries_eq_digits_sum {p : ℕ} (hp : p.Prime) (A B : ℕ) :
    (p - 1) * Nat.padicCarries p A B =
      (p.digits A).sum + (p.digits B).sum - (p.digits (A + B)).sum :=
  Nat.sub_one_mul_padicCarries_eq_digits_sum hp A B

/-- Quotient form of the digit-sum carry identity: for a prime $p$ and $A, B \in \mathbb{N}$,
$\mathrm{carries}_p(A, B) = (s_p(A) + s_p(B) - s_p(A + B)) / (p - 1)$. -/
theorem carries_eq_digits_sum {p : ℕ} (hp : p.Prime) (A B : ℕ) :
    Nat.padicCarries p A B =
      ((p.digits A).sum + (p.digits B).sum - (p.digits (A + B)).sum) / (p - 1) := by
  rw [← mul_carries_eq_digits_sum hp A B,
    Nat.mul_div_cancel_left _ (Nat.sub_pos_of_lt hp.one_lt)]

end ClassicalCriteria

section Products

/-- The product $\Pi_1(N) = \prod_{j=1}^N (4j - 1)^2$. -/
def pi1 (N : ℕ) : ℕ :=
  ∏ j ∈ Finset.Icc 1 N, (4 * j - 1) ^ 2

/-- The product $\Pi_3(N) = \prod_{j=1}^N (4j - 3)^2$. -/
def pi3 (N : ℕ) : ℕ :=
  ∏ j ∈ Finset.Icc 1 N, (4 * j - 3) ^ 2

/-- Definitional expansion of `pi1`. -/
theorem pi1_def (N : ℕ) : pi1 N = ∏ j ∈ Finset.Icc 1 N, (4 * j - 1) ^ 2 := by
  rfl

/-- Definitional expansion of `pi3`. -/
theorem pi3_def (N : ℕ) : pi3 N = ∏ j ∈ Finset.Icc 1 N, (4 * j - 3) ^ 2 := by
  rfl

@[simp]
theorem pi1_zero : pi1 0 = 1 := by
  simp [pi1]

@[simp]
theorem pi3_zero : pi3 0 = 1 := by
  simp [pi3]

/-- Recurrence step for $\Pi_1$: $\Pi_1(N + 1) = \Pi_1(N) (4(N + 1) - 1)^2$. -/
theorem pi1_succ (N : ℕ) : pi1 (N + 1) = pi1 N * (4 * (N + 1) - 1) ^ 2 := by
  simp [pi1, Finset.prod_Icc_succ_top (by omega : 1 ≤ N + 1)]

/-- Recurrence step for $\Pi_3$: $\Pi_3(N + 1) = \Pi_3(N) (4(N + 1) - 3)^2$. -/
theorem pi3_succ (N : ℕ) : pi3 (N + 1) = pi3 N * (4 * (N + 1) - 3) ^ 2 := by
  simp [pi3, Finset.prod_Icc_succ_top (by omega : 1 ≤ N + 1)]

/-- Every value $\Pi_1(N)$ is odd. -/
theorem odd_pi1 (N : ℕ) : Odd (pi1 N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pi1_succ]
    exact ih.mul (Odd.pow ⟨2 * N + 1, by omega⟩)

/-- Every value $\Pi_3(N)$ is odd. -/
theorem odd_pi3 (N : ℕ) : Odd (pi3 N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [pi3_succ]
    exact ih.mul (Odd.pow ⟨2 * N, by omega⟩)

/-- Every value $\Pi_1(N)$ is positive. -/
theorem pi1_pos (N : ℕ) : 0 < pi1 N :=
  (odd_pi1 N).pos

/-- Every value $\Pi_3(N)$ is positive. -/
theorem pi3_pos (N : ℕ) : 0 < pi3 N :=
  (odd_pi3 N).pos

private lemma pow_two_mul_dvd_prod_of_shift {p N M r : ℕ} {f : ℕ → ℕ} (hp : 0 < p)
    (hr1 : 1 ≤ r) (hM : ∀ q < M, q * p + r ≤ N) (hdvd : ∀ q < M, p ∣ f (q * p + r)) :
    p ^ (2 * M) ∣ ∏ j ∈ Finset.Icc 1 N, f j ^ 2 := by
  have hinj : Set.InjOn (fun q : ℕ ↦ q * p + r) ↑(Finset.range M) := fun a _ b _ hab ↦ by
    dsimp only at hab
    exact Nat.mul_right_cancel hp (Nat.add_right_cancel hab)
  have hsub : (Finset.range M).image (fun q ↦ q * p + r) ⊆ Finset.Icc 1 N := by
    intro j hj
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc] at hj ⊢
    rcases hj with ⟨q, hq, rfl⟩
    exact ⟨by omega, hM q hq⟩
  have hprod_dvd :
      ∏ q ∈ Finset.range M, p ^ 2 ∣
        ∏ j ∈ (Finset.range M).image (fun q ↦ q * p + r), f j ^ 2 := by
    rw [Finset.prod_image hinj]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq ↦
      pow_dvd_pow_of_dvd (hdvd q (Finset.mem_range.mp hq)) 2
  rw [Finset.prod_const, Finset.card_range, ← pow_mul] at hprod_dvd
  exact hprod_dvd.trans (Finset.prod_dvd_prod_of_subset _ _ (fun j ↦ f j ^ 2) hsub)

/-- Prime-power divisibility form of `\eqref{eq:vp-prod}` for $\Pi_1(N)$: for every odd prime $p$,
$p^{2 \lfloor N / p \rfloor} \mid \Pi_1(N)$. -/
theorem pow_two_mul_div_dvd_pi1 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (N : ℕ) :
    p ^ (2 * (N / p)) ∣ pi1 N := by
  obtain ⟨u, hu⟩ := hp.eq_two_or_odd'.resolve_left hp2
  have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hmod4 with h1 | h3
  · refine pow_two_mul_dvd_prod_of_shift hp.pos (r := (3 * p + 1) / 4) (by omega)
      (fun q hq ↦ ?_) (fun q _ ↦ ⟨4 * q + 3, ?_⟩)
    · have hmul : (q + 1) * p ≤ (N / p) * p := Nat.mul_le_mul_right p hq
      have hle : (N / p) * p ≤ N := Nat.div_mul_le_self N p
      rw [add_mul, one_mul] at hmul
      omega
    · have hlin : p * (4 * q + 3) = 4 * (q * p) + 3 * p := by ring
      omega
  · refine pow_two_mul_dvd_prod_of_shift hp.pos (r := (p + 1) / 4) (by omega)
      (fun q hq ↦ ?_) (fun q _ ↦ ⟨4 * q + 1, ?_⟩)
    · have hmul : (q + 1) * p ≤ (N / p) * p := Nat.mul_le_mul_right p hq
      have hle : (N / p) * p ≤ N := Nat.div_mul_le_self N p
      rw [add_mul, one_mul] at hmul
      omega
    · have hlin : p * (4 * q + 1) = 4 * (q * p) + p := by ring
      omega

/-- Prime-power divisibility form of `\eqref{eq:vp-prod}` for $\Pi_3(N)$: for every odd prime $p$,
$p^{2 \lfloor N / p \rfloor} \mid \Pi_3(N)$. -/
theorem pow_two_mul_div_dvd_pi3 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (N : ℕ) :
    p ^ (2 * (N / p)) ∣ pi3 N := by
  obtain ⟨u, hu⟩ := hp.eq_two_or_odd'.resolve_left hp2
  have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hmod4 with h1 | h3
  · refine pow_two_mul_dvd_prod_of_shift hp.pos (r := (p + 3) / 4) (by omega)
      (fun q hq ↦ ?_) (fun q _ ↦ ⟨4 * q + 1, ?_⟩)
    · have hmul : (q + 1) * p ≤ (N / p) * p := Nat.mul_le_mul_right p hq
      have hle : (N / p) * p ≤ N := Nat.div_mul_le_self N p
      rw [add_mul, one_mul] at hmul
      omega
    · have hlin : p * (4 * q + 1) = 4 * (q * p) + p := by ring
      omega
  · refine pow_two_mul_dvd_prod_of_shift hp.pos (r := (3 * p + 3) / 4) (by omega)
      (fun q hq ↦ ?_) (fun q _ ↦ ⟨4 * q + 3, ?_⟩)
    · have hmul : (q + 1) * p ≤ (N / p) * p := Nat.mul_le_mul_right p hq
      have hle : (N / p) * p ≤ N := Nat.div_mul_le_self N p
      rw [add_mul, one_mul] at hmul
      omega
    · have hlin : p * (4 * q + 3) = 4 * (q * p) + 3 * p := by ring
      omega

/-- Prime-power divisibility form of `\eqref{eq:4j-3+}`: when $p \equiv 1 \pmod{4}$,
$p^{2 \lfloor (N + 3(p - 1)/4) / p \rfloor} \mid \Pi_3(N)$. -/
theorem pow_two_mul_div_add_dvd_pi3 {p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) (N : ℕ) :
    p ^ (2 * ((N + 3 * (p - 1) / 4) / p)) ∣ pi3 N := by
  refine pow_two_mul_dvd_prod_of_shift hp.pos (r := (p + 3) / 4) (by omega)
    (fun q hq ↦ ?_) (fun q _ ↦ ⟨4 * q + 1, ?_⟩)
  · have hmul : (q + 1) * p ≤ ((N + 3 * (p - 1) / 4) / p) * p := Nat.mul_le_mul_right p hq
    have hle : ((N + 3 * (p - 1) / 4) / p) * p ≤ N + 3 * (p - 1) / 4 := Nat.div_mul_le_self _ p
    rw [add_mul, one_mul] at hmul
    omega
  · have hlin : p * (4 * q + 1) = 4 * (q * p) + p := by ring
    omega

/-- Lemma `\ref{lem:Pi13}`, first bound `\eqref{eq:vp-prod}`: for every odd prime $p$ and
$N \ge 0$, $v_p(\Pi_1(N)) \ge 2 \lfloor N / p \rfloor$. -/
theorem two_mul_div_le_padicValNat_pi1 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (N : ℕ) :
    2 * (N / p) ≤ padicValNat p (pi1 N) := by
  rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp]
  exact (hp.pow_dvd_iff_le_factorization (pi1_pos N).ne').mp (pow_two_mul_div_dvd_pi1 hp hp2 N)

/-- Lemma `\ref{lem:Pi13}`, second bound `\eqref{eq:vp-prod}`: for every odd prime $p$ and
$N \ge 0$, $v_p(\Pi_3(N)) \ge 2 \lfloor N / p \rfloor$. -/
theorem two_mul_div_le_padicValNat_pi3 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (N : ℕ) :
    2 * (N / p) ≤ padicValNat p (pi3 N) := by
  rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp]
  exact (hp.pow_dvd_iff_le_factorization (pi3_pos N).ne').mp (pow_two_mul_div_dvd_pi3 hp hp2 N)

/-- Lemma `\ref{lem:Pi13}`, strengthened bound `\eqref{eq:4j-3+}` for $p \equiv 1 \pmod{4}$:
$v_p(\Pi_3(N)) \ge 2 \lfloor (N + 3(p - 1)/4) / p \rfloor$. -/
theorem two_mul_div_add_le_padicValNat_pi3 {p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) (N : ℕ) :
    2 * ((N + 3 * (p - 1) / 4) / p) ≤ padicValNat p (pi3 N) := by
  rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp]
  exact (hp.pow_dvd_iff_le_factorization (pi3_pos N).ne').mp (pow_two_mul_div_add_dvd_pi3 hp hp1 N)

/-- For $p \equiv 3 \pmod{4}$, $p^2 \mid \Pi_1((p - 1) / 2)$. -/
theorem sq_dvd_pi1_half_prime_sub_one {p : ℕ} (hp3 : p % 4 = 3) :
    p ^ 2 ∣ pi1 ((p - 1) / 2) := by
  have hmem : (p + 1) / 4 ∈ Finset.Icc 1 ((p - 1) / 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hterm : p ^ 2 ∣ (4 * ((p + 1) / 4) - 1) ^ 2 := by
    rw [show 4 * ((p + 1) / 4) - 1 = p by omega]
  exact hterm.trans (Finset.dvd_prod_of_mem _ hmem)

/-- For a prime $p \equiv 1 \pmod{4}$, $p$ does not divide $\Pi_1((p - 1) / 2)$. -/
theorem not_dvd_pi1_half_prime_sub_one {p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) :
    ¬ (p ∣ pi1 ((p - 1) / 2)) := by
  intro hdvd
  rw [pi1_def] at hdvd
  have hex : ∀ s : Finset ℕ, p ∣ ∏ j ∈ s, (4 * j - 1) ^ 2 → ∃ j ∈ s, p ∣ (4 * j - 1) ^ 2 := by
    intro s hs
    classical
    induction s using Finset.induction_on with
    | empty => exact absurd hs hp.not_dvd_one
    | insert a s ha ih =>
      rw [Finset.prod_insert ha] at hs
      rcases hp.dvd_mul.mp hs with h1 | h2
      · exact ⟨a, Finset.mem_insert_self a s, h1⟩
      · obtain ⟨j, hj, hjd⟩ := ih h2
        exact ⟨j, Finset.mem_insert_of_mem hj, hjd⟩
  obtain ⟨j, hj, hjdvd⟩ := hex _ hdvd
  have hp_dvd : p ∣ 4 * j - 1 := hp.dvd_of_dvd_pow hjdvd
  rw [Finset.mem_Icc] at hj
  obtain ⟨k, hk⟩ := hp_dvd
  have hk_pos : 1 ≤ k := by
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [mul_zero] at hk
      omega
    · omega
  have hk_lt : k < 2 := by
    by_contra! hk2
    have h2p : p * 2 ≤ p * k := Nat.mul_le_mul_left p hk2
    omega
  have hk1 : k = 1 := by omega
  rw [hk1, mul_one] at hk
  omega

end Products

section SequenceU

/-- The generalized sequence $u_{f, g}(n)$ defined by strong recursion: $u_{f, g}(0) = 1$ and
$u_{f, g}(n) = f(n) - \sum_{m=0}^{n-1} \binom{2n+1}{2m+1} g(n - m) u_{f, g}(m)$ for $n \ge 1$. -/
def genU (f g : ℕ → ℤ) : ℕ → ℤ
  | 0 => 1
  | m + 1 =>
    f (m + 1) - ∑ j : Fin (m + 1),
      ((2 * (m + 1) + 1).choose (2 * j.1 + 1) : ℤ) * g (m + 1 - j.1) * genU f g j.1
termination_by k => k
decreasing_by exact j.2

/-- Romik's auxiliary sequence $(u(n))_{n \ge 0}$, obtained from `genU` with $f = \Pi_1$ and
$g = \Pi_3$. -/
def romikU (n : ℕ) : ℤ :=
  genU (fun j ↦ (pi1 j : ℤ)) (fun j ↦ (pi3 j : ℤ)) n

/-- Definitional characterization of `romikU` via `genU`. -/
theorem romikU_def (n : ℕ) :
    romikU n = genU (fun j ↦ (pi1 j : ℤ)) (fun j ↦ (pi3 j : ℤ)) n := by
  rfl

@[simp]
theorem genU_zero (f g : ℕ → ℤ) : genU f g 0 = 1 := by
  rw [genU]

/-- Unfolding of `genU` for positive indices $n > 0$. -/
theorem genU_eq (f g : ℕ → ℤ) {n : ℕ} (hn : 0 < n) :
    genU f g n =
      f n - ∑ m ∈ Finset.range n,
        ((2 * n + 1).choose (2 * m + 1) : ℤ) * g (n - m) * genU f g m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  rw [genU]
  congr 1
  exact Fin.sum_univ_eq_sum_range
    (fun m ↦ ((2 * (k + 1) + 1).choose (2 * m + 1) : ℤ) * g (k + 1 - m) * genU f g m) (k + 1)

@[simp]
theorem romikU_zero : romikU 0 = 1 :=
  genU_zero _ _

/-- Unfolding of `romikU` for positive indices $n > 0$. -/
theorem romikU_eq {n : ℕ} (hn : 0 < n) :
    romikU n =
      (pi1 n : ℤ) - ∑ m ∈ Finset.range n,
        ((2 * n + 1).choose (2 * m + 1) : ℤ) * (pi3 (n - m) : ℤ) * romikU m :=
  genU_eq _ _ hn

/-- Concrete initial value $u(1) = 6$. -/
theorem romikU_one : romikU 1 = 6 := by
  rw [romikU_eq (by omega)]
  norm_num [pi1, pi3]

/-- Concrete initial value $u(2) = 256$. -/
theorem romikU_two : romikU 2 = 256 := by
  rw [romikU_eq (by omega), Finset.sum_range_succ, Finset.sum_range_one, romikU_zero, romikU_one]
  have hch : Nat.choose 5 3 = 10 := by decide
  norm_num [pi1, pi3, Finset.prod_Icc_succ_top, hch]

/-- For every odd prime $p$, $u_{f, g}((p - 1) / 2) \equiv f((p - 1) / 2) \pmod{p}$, proved via
Kummer's carry theorem on $\binom{p}{2m + 1}$. -/
theorem genU_half_prime_sub_one_modEq (f g : ℕ → ℤ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    genU f g ((p - 1) / 2) ≡ f ((p - 1) / 2) [ZMOD (p : ℤ)] := by
  have hp3 : 3 ≤ p := lt_of_le_of_ne hp.two_le hp2.symm
  obtain ⟨u, hu⟩ := hp.eq_two_or_odd'.resolve_left hp2
  have hn_pos : 0 < (p - 1) / 2 := by omega
  have h2n1 : 2 * ((p - 1) / 2) + 1 = p := by omega
  rw [genU_eq f g hn_pos, h2n1]
  have hdvd : (p : ℤ) ∣ ∑ m ∈ Finset.range ((p - 1) / 2),
      (p.choose (2 * m + 1) : ℤ) * g ((p - 1) / 2 - m) * genU f g m := by
    refine Finset.dvd_sum fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    have hle : 2 * m + 1 ≤ p := by omega
    have hlt_mod : (2 * m + 1 + (p - (2 * m + 1))) % p ^ 1 < (2 * m + 1) % p ^ 1 := by
      rw [Nat.add_sub_cancel' hle, pow_one, Nat.mod_self, Nat.mod_eq_of_lt (by omega)]
      omega
    have hcarries : 1 ≤ Nat.padicCarries p (2 * m + 1) (p - (2 * m + 1)) :=
      Nat.one_le_padicCarries_of_mod_lt hp.one_lt (le_refl 1) hlt_mod
    have hfac : 1 ≤ (p.choose (2 * m + 1)).factorization p := by
      rwa [Nat.factorization_choose_eq_padicCarries hp hle]
    have hp_dvd : p ∣ p.choose (2 * m + 1) := by
      simpa only [pow_one] using
        dvd_trans (pow_dvd_pow p hfac) (Nat.ordProj_dvd (p.choose (2 * m + 1)) p)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hp_dvd) _) _
  rw [Int.ModEq, Int.sub_emod, Int.emod_eq_zero_of_dvd hdvd, sub_zero, Int.emod_emod]

/-- For every odd prime $p$, $u((p - 1) / 2) \equiv \Pi_1((p - 1) / 2) \pmod{p}$. -/
theorem romikU_half_prime_sub_one_modEq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    romikU ((p - 1) / 2) ≡ (pi1 ((p - 1) / 2) : ℤ) [ZMOD (p : ℤ)] :=
  genU_half_prime_sub_one_modEq _ _ hp hp2

end SequenceU

section SequenceV

private lemma even_four_mul_choose_two_mul {k : ℕ} (hk : 1 ≤ k) :
    Even ((4 * k).choose (2 * k)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
  have h1 : 4 * (m + 1) = (4 * m + 3) + 1 := by omega
  have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
  rw [h1, h2, Nat.choose_succ_succ (4 * m + 3) (2 * m + 1)]
  have hsymm : (4 * m + 3).choose (2 * m + 1) = (4 * m + 3).choose (2 * m + 2) := by
    rw [← Nat.choose_symm (by omega : 2 * m + 1 ≤ 4 * m + 3)]
    congr 1
    omega
  rw [hsymm, ← two_mul]
  exact even_two_mul _

/-- For any integer sequence $a$ and $n \ge 0$, the sum
$\sum_{m=1}^{n-1} \binom{2n}{2m} a(m) a(n - m)$ is divisible by $2$. -/
theorem two_dvd_sum_choose_mul (a : ℕ → ℤ) (n : ℕ) :
    (2 : ℤ) ∣ ∑ m ∈ Finset.Ico 1 n, ((2 * n).choose (2 * m) : ℤ) * a m * a (n - m) := by
  let F : ℕ → ℤ := fun m ↦ ((2 * n).choose (2 * m) : ℤ) * a m * a (n - m)
  change (2 : ℤ) ∣ ∑ m ∈ Finset.Ico 1 n, F m
  have hsymm : ∀ m ∈ Finset.Ico 1 n, F (n - m) = F m := by
    intro m hm
    rw [Finset.mem_Ico] at hm
    dsimp only [F]
    have hch : (2 * n).choose (2 * (n - m)) = (2 * n).choose (2 * m) := by
      rw [← Nat.choose_symm (by omega : 2 * m ≤ 2 * n)]
      congr 1
      omega
    rw [hch, show n - (n - m) = m by omega]
    ring
  have hbij :
      ∑ m ∈ (Finset.Ico 1 n).filter (fun m ↦ 2 * m < n), F m =
        ∑ m ∈ (Finset.Ico 1 n).filter (fun m ↦ n < 2 * m), F m := by
    refine Finset.sum_nbij (fun m ↦ n - m) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Ico] at hm ⊢
      omega
    · intro m₁ hm₁ m₂ hm₂ h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hm₁ hm₂
      dsimp only at h
      omega
    · intro m hm
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hm
      exact ⟨n - m,
        Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
          by omega⟩),
        by dsimp only; omega⟩
    · intro m hm
      exact (hsymm m (Finset.mem_filter.mp hm).1).symm
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    have hk_mem : k ∈ Finset.Ico 1 (k + k) := Finset.mem_Ico.mpr ⟨hk, by omega⟩
    have hsplit :
        ∑ m ∈ Finset.Ico 1 (k + k), F m =
          F k + (∑ m ∈ (Finset.Ico 1 (k + k)).filter (fun m ↦ 2 * m < k + k), F m +
            ∑ m ∈ (Finset.Ico 1 (k + k)).filter (fun m ↦ k + k < 2 * m), F m) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 (k + k)) (fun m ↦ m = k)]
      have h1 : (Finset.Ico 1 (k + k)).filter (fun m ↦ m = k) = {k} := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm ▸ hk_mem, h⟩⟩
      rw [h1, Finset.sum_singleton]
      congr 1
      rw [← Finset.sum_filter_add_sum_filter_not
        ((Finset.Ico 1 (k + k)).filter (fun m ↦ ¬ m = k)) (fun m ↦ 2 * m < k + k)]
      congr 1 <;> refine Finset.sum_congr (by ext m; simp; omega) fun _ _ ↦ rfl
    rw [hsplit, hbij, ← two_mul]
    refine dvd_add ?_ (dvd_mul_right 2 _)
    obtain ⟨q, hq⟩ := even_four_mul_choose_two_mul hk
    dsimp only [F]
    rw [show 2 * (k + k) = 4 * k by omega, hq]
    push_cast
    exact ⟨(q : ℤ) * a k * a (k + k - k), by ring⟩
  · have hsplit :
        ∑ m ∈ Finset.Ico 1 (2 * k + 1), F m =
          ∑ m ∈ (Finset.Ico 1 (2 * k + 1)).filter (fun m ↦ 2 * m < 2 * k + 1), F m +
            ∑ m ∈ (Finset.Ico 1 (2 * k + 1)).filter (fun m ↦ 2 * k + 1 < 2 * m), F m := by
      rw [← Finset.sum_filter_add_sum_filter_not
        (Finset.Ico 1 (2 * k + 1)) (fun m ↦ 2 * m < 2 * k + 1)]
      congr 1
      refine Finset.sum_congr (by ext m; simp; omega) fun _ _ ↦ rfl
    rw [hsplit, hbij, ← two_mul]
    exact dvd_mul_right 2 _

/-- The generalized sequence $v_g(n)$ defined by $v_g(0) = 1$ and
$v_g(n) = 2^{n-1} g(n) - \frac{1}{2} \sum_{m=1}^{n-1} \binom{2n}{2m} v_g(m) v_g(n - m)$ for
$n \ge 1$. -/
def genRecV (g : ℕ → ℤ) : ℕ → ℤ
  | 0 => 1
  | m + 1 =>
    (2 ^ (m + 1) * g (m + 1) - ∑ j : Fin m,
      ((2 * (m + 1)).choose (2 * (j.1 + 1)) : ℤ) *
        genRecV g (j.1 + 1) * genRecV g (m - j.1)) / 2
termination_by k => k
decreasing_by
  · exact Nat.succ_lt_succ j.2
  · omega

/-- Romik's auxiliary sequence $(v(n))_{n \ge 0}$, obtained from `genRecV` with $g = \Pi_3$. -/
def romikV (n : ℕ) : ℤ :=
  genRecV (fun j ↦ (pi3 j : ℤ)) n

/-- Definitional characterization of `romikV` via `genRecV`. -/
theorem romikV_def (n : ℕ) : romikV n = genRecV (fun j ↦ (pi3 j : ℤ)) n := by
  rfl

@[simp]
theorem genRecV_zero (g : ℕ → ℤ) : genRecV g 0 = 1 := by
  rw [genRecV]

private lemma genRecV_succ_eq_ediv (g : ℕ → ℤ) (m : ℕ) :
    genRecV g (m + 1) =
      (2 ^ (m + 1) * g (m + 1) - ∑ k ∈ Finset.Ico 1 (m + 1),
        ((2 * (m + 1)).choose (2 * k) : ℤ) * genRecV g k * genRecV g (m + 1 - k)) / 2 := by
  rw [genRecV]
  congr 2
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel,
    Fin.sum_univ_eq_sum_range (fun j ↦
      ((2 * (m + 1)).choose (2 * (j + 1)) : ℤ) * genRecV g (j + 1) * genRecV g (m - j)) m]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [add_comm 1 j, show m + 1 - (j + 1) = m - j by omega]

/-- Recurrence identity $2 v_g(n) = 2^n g(n) - \sum_{m=1}^{n-1} \binom{2n}{2m} v_g(m) v_g(n - m)$
for $n > 0$. -/
theorem two_mul_genRecV (g : ℕ → ℤ) {n : ℕ} (hn : 0 < n) :
    2 * genRecV g n =
      2 ^ n * g n - ∑ m ∈ Finset.Ico 1 n,
        ((2 * n).choose (2 * m) : ℤ) * genRecV g m * genRecV g (n - m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  rw [genRecV_succ_eq_ediv]
  refine Int.mul_ediv_cancel' (dvd_sub ?_ (two_dvd_sum_choose_mul (genRecV g) (k + 1)))
  rw [pow_succ']
  exact dvd_mul_of_dvd_left (dvd_mul_right 2 _) _

@[simp]
theorem romikV_zero : romikV 0 = 1 :=
  genRecV_zero _

/-- Recurrence identity $2 v(n) = 2^n \Pi_3(n) - \sum_{m=1}^{n-1} \binom{2n}{2m} v(m) v(n - m)$
for $n > 0$. -/
theorem two_mul_romikV {n : ℕ} (hn : 0 < n) :
    2 * romikV n =
      2 ^ n * (pi3 n : ℤ) - ∑ m ∈ Finset.Ico 1 n,
        ((2 * n).choose (2 * m) : ℤ) * romikV m * romikV (n - m) :=
  two_mul_genRecV _ hn

/-- Field form of the $v$-recurrence for $n > 0$:
$v(n) = 2^{n-1} \Pi_3(n) - \frac{1}{2} \sum_{m=1}^{n-1} \binom{2n}{2m} v(m) v(n - m)$. -/
theorem romikV_eq_field (K : Type*) [Field K] [CharZero K] {n : ℕ} (hn : 0 < n) :
    (romikV n : K) =
      (2 : K) ^ (n - 1) * (pi3 n : K) - (1 / 2 : K) * ∑ m ∈ Finset.Ico 1 n,
        ((2 * n).choose (2 * m) : K) * (romikV m : K) * (romikV (n - m) : K) := by
  have h := congrArg (Int.cast (R := K)) (two_mul_romikV hn)
  push_cast at h
  have hpow : (2 : K) ^ n = 2 * (2 : K) ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  rw [hpow] at h
  linear_combination (1 / 2 : K) * h

/-- Concrete initial value $v(1) = 1$. -/
theorem romikV_one : romikV 1 = 1 := by
  have h := two_mul_romikV (n := 1) (by omega)
  norm_num [pi3] at h
  omega

/-- Concrete initial value $v(2) = 47$. -/
theorem romikV_two : romikV 2 = 47 := by
  have h := two_mul_romikV (n := 2) (by omega)
  have hico : Finset.Ico 1 2 = {1} := rfl
  have hch : Nat.choose 4 2 = 6 := by decide
  rw [hico, Finset.sum_singleton, romikV_one] at h
  norm_num [pi3, Finset.prod_Icc_succ_top, hch] at h
  omega

end SequenceV

end Papers.arxiv_2304_11471

end

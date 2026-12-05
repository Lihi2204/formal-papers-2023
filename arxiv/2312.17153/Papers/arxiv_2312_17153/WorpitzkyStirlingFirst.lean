module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tian-Xiao He, "The $m$th-order Eulerian
   Numbers", arXiv:2312.17153 (v1), https://arxiv.org/abs/2312.17153v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Stirling
public import Mathlib.RingTheory.Binomial
public import Papers.arxiv_2312_17153.EulerianNumbers

/-!
# Worpitzky's Identities and First-Kind Stirling Inversion

This module formalizes the first- and second-order Worpitzky identities, the real-valued
function $\phi_{m; n}(x)$ together with its falling-factorial representation and third-order
specializations, and the inverse relation between Stirling numbers of the first kind and
second-order Eulerian numbers from Tian-Xiao He, *The $m$th-order Eulerian Numbers*
(`arXiv:2312.17153v1`), under standard Lean axioms:

1. **Integer-indexed boundaries and totalization guards**: `higherEulerianInt`,
   `stirlingFirstInt`, and `signedStirlingFirstInt` extend `higherEulerian`,
   `Nat.stirlingFirst`, and `Nat.signedStirlingFirst` by $0$ outside nonnegative indices (and at
   $n \le 0$ for $T^{(m)}_{n, k}$), preventing natural-number subtraction truncation when second
   indices take negative values and satisfying `higherEulerianInt_recurrence` for all
   $k \in \mathbb{Z}$.
2. **First- and second-order Worpitzky identities**: For $1 \le n$ and $x \in \mathbb{N}$,
   $\sum_{k=0}^{n-1} T^{(1)}_{n, k} \binom{x + k}{n} = x^n$ (`sum_higherEulerian_one_mul_choose`),
   extending to all $x \in \mathbb{R}$ as `worpitzkyPhi 1 n x = x ^ n` (`worpitzkyPhi_one_left`).
   For $1 \le n \le x$,
   $\sum_{k=0}^{n-1} T^{(2)}_{n, k} \binom{x + k}{2n} = \genfrac{[}{]}{0pt}{}{x}{x - n}$
   (`sum_higherEulerian_two_mul_choose`), yielding `worpitzkyPhi_two_natCast` and the third-order
   formulas `worpitzkyPhi_three_one`, `worpitzkyPhi_three_two`, and `worpitzkyPhi_three_three`.
3. **First-kind Stirling inversion**: Re-indexing the second-order Worpitzky identity yields the
   expansion of $\genfrac{[}{]}{0pt}{}{n}{n - k}$ in terms of $T^{(2)}_{k, 2k - i}$
   (`stirlingFirstInt_sub_eq_sum_higherEulerian_two`, `stirlingFirst_sub_eq_sum_higherEulerian_two`)
   and its formal power series inversion via `PowerSeries.invOneSubPow`
   (`higherEulerianInt_two_sub_eq_sum_stirlingFirst`, `higherEulerian_two_eq_sum_stirlingFirst`),
   alongside worked evaluations.

## Main declarations

* `Papers.arxiv_2312_17153.higherEulerianInt`,
  `Papers.arxiv_2312_17153.higherEulerianInt_recurrence`,
  `Papers.arxiv_2312_17153.stirlingFirstInt`,
  `Papers.arxiv_2312_17153.signedStirlingFirstInt`: integer-indexed extensions vanishing on
  out-of-range arguments and unrestricted triangular recurrence.
* `Papers.arxiv_2312_17153.worpitzkyPhi`,
  `Papers.arxiv_2312_17153.worpitzkyPhi_eq_sum_descPochhammer`,
  `Papers.arxiv_2312_17153.worpitzkyPhi_unfactorial_counterexample`: the real-valued Worpitzky
  polynomial, falling-factorial form, and counterexample to the missing factorial denominator.
* `Papers.arxiv_2312_17153.sum_higherEulerian_one_mul_choose`,
  `Papers.arxiv_2312_17153.worpitzkyPhi_one_left`,
  `Papers.arxiv_2312_17153.sum_higherEulerian_two_mul_choose`,
  `Papers.arxiv_2312_17153.worpitzkyPhi_two_natCast`: first- and second-order Worpitzky
  identities over $\mathbb{N}$ and $\mathbb{R}$.
* `Papers.arxiv_2312_17153.stirlingFirstInt_sub_eq_sum_higherEulerian_two`,
  `Papers.arxiv_2312_17153.stirlingFirst_sub_eq_sum_higherEulerian_two`,
  `Papers.arxiv_2312_17153.higherEulerianInt_two_sub_eq_sum_stirlingFirst`,
  `Papers.arxiv_2312_17153.higherEulerian_two_eq_sum_stirlingFirst`,
  `Papers.arxiv_2312_17153.signedStirlingFirst_sign_counterexample`: inverse relations between
  first-kind Stirling numbers and second-order Eulerian numbers, plus sign-exponent witness.

## Source correspondence

- `main.tex` (`arXiv:2312.17153v1`, Section 3):
  - `\label{thm:2.2}`, `\label{2.1}` (`main.tex:207-214`): `higherEulerianInt`,
    `higherEulerianInt_recurrence`.
  - `\label{thm:3.6}`, `\label{3.5-4}` (`main.tex:629-635`):
    `stirlingFirstInt_sub_eq_sum_higherEulerian_two`, `stirlingFirst_sub_eq_sum_higherEulerian_two`,
    `signedStirlingFirst_sub_eq_sum_higherEulerian_two`, `neg_one_pow_mul_signedStirlingFirst_sub`,
    `signedStirlingFirst_sign_counterexample`, `higherEulerianInt_two_sub_eq_sum_stirlingFirst`,
    `higherEulerian_two_eq_sum_stirlingFirst`.
  - Example 3.9 (`main.tex:661-698`): `stirlingFirst_two_one`, `signedStirlingFirst_two_one`,
    `stirlingFirst_three_one`, `signedStirlingFirst_three_one`, `stirlingFirst_four_two`,
    `signedStirlingFirst_four_two`, `higherEulerian_two_two_one_eq`,
    `higherEulerian_two_three_one_eq`, `higherEulerian_two_four_two_eq`.
  - `\label{def:3.6}`, `\label{3.6-3}` (`main.tex:712-737`):
    `worpitzkyPhi`, `worpitzkyPhi_eq_sum_descPochhammer`,
    `worpitzkyPhi_unfactorial_counterexample`, `sum_higherEulerian_one_mul_choose`,
    `worpitzkyPhi_one_left`, `sum_higherEulerian_two_mul_choose`, `worpitzkyPhi_two_natCast`,
    `worpitzkyPhi_two_natCast_eq_stirlingFirstInt`, `worpitzkyPhi_three_one`,
    `worpitzkyPhi_three_two`, `worpitzkyPhi_three_three`.

## Formalization Notes

- In `\label{3.5-3}` (`main.tex:633`, `arXiv:2312.17153v1`), the sign exponent relating
  $\genfrac{[}{]}{0pt}{}{n}{n - k}$ and $s(n, n - k)$ is printed as $(-1)^{n - k} s(n, n - k)$.
  Since $s(u, v) = (-1)^{u - v} \genfrac{[}{]}{0pt}{}{u}{v}$, substituting $(u, v) = (n, n - k)$
  gives $u - v = k$ for $k \le n$, so $\genfrac{[}{]}{0pt}{}{n}{n - k} = (-1)^k s(n, n - k)$.
  At $n = 3, k = 2$, $\genfrac{[}{]}{0pt}{}{3}{1} = 2$ and $s(3, 1) = 2$, whereas
  $(-1)^{3 - 2} s(3, 1) = -2 \ne 2$ (`signedStirlingFirst_sign_counterexample`); similarly at
  $n = 5, k = 2$, $\genfrac{[}{]}{0pt}{}{5}{3} = 35$ while $(-1)^{5 - 2} s(5, 3) = -35$.
- In `\label{3.6}` (`main.tex:716`, `arXiv:2312.17153v1`), the denominator in the falling-factorial
  form of $\phi_{m; n}(x)$ is printed as $mn$ instead of $(mn)!$. At $m = 3, n = 1, x = 3$,
  $\phi_{3; 1}(3) = \binom{3}{3} = 1$, whereas $T^{(3)}_{1, 0} \cdot (3)_3 / 3 = 6 / 3 = 2$
  (`worpitzkyPhi_unfactorial_counterexample`).
-/

@[expose] public section

open scoped Polynomial PowerSeries

namespace Papers.arxiv_2312_17153

/-! ### Integer-indexed Eulerian and Stirling extensions -/

/-- Integer-indexed extension of `higherEulerian m`, vanishing when $n \le 0$ or $k < 0$ (as well
as for $n \le k$). -/
def higherEulerianInt (m : ℕ) (n k : ℤ) : ℤ :=
  if 1 ≤ n ∧ 0 ≤ k then (higherEulerian m n.toNat k.toNat : ℤ) else 0

/-- Definitional expansion of `higherEulerianInt`. -/
theorem higherEulerianInt_def (m : ℕ) (n k : ℤ) :
    higherEulerianInt m n k =
      if 1 ≤ n ∧ 0 ≤ k then (higherEulerian m n.toNat k.toNat : ℤ) else 0 := rfl

/-- On natural numbers $n \ge 1$ and $k \in \mathbb{N}$, `higherEulerianInt` agrees with
`higherEulerian`. -/
@[simp, grind =]
theorem higherEulerianInt_natCast (m : ℕ) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    higherEulerianInt m (n : ℤ) (k : ℤ) = (higherEulerian m n k : ℤ) := by
  rw [higherEulerianInt_def]
  split_ifs with h
  · simp
  · exfalso; exact h ⟨by omega, Int.natCast_nonneg k⟩

/-- Boundary vanishing of `higherEulerianInt` when $n \le 0$. -/
theorem higherEulerianInt_of_nonpos_left (m : ℕ) {n : ℤ} (hn : n ≤ 0) (k : ℤ) :
    higherEulerianInt m n k = 0 := by
  rw [higherEulerianInt_def]; split_ifs with h <;> first | rfl | omega

/-- Boundary vanishing of `higherEulerianInt` when $k < 0$. -/
theorem higherEulerianInt_of_neg_right (m : ℕ) (n : ℤ) {k : ℤ} (hk : k < 0) :
    higherEulerianInt m n k = 0 := by
  rw [higherEulerianInt_def]; split_ifs with h <;> first | rfl | omega

/-- Boundary vanishing of `higherEulerianInt` above and on the diagonal ($n \le k$). -/
theorem higherEulerianInt_eq_zero_of_le (m : ℕ) {n k : ℤ} (hle : n ≤ k) :
    higherEulerianInt m n k = 0 := by
  rw [higherEulerianInt_def]
  split_ifs with h
  · have hn1 : 1 ≤ n.toNat := by omega
    have hnk : n.toNat ≤ k.toNat := by omega
    rw [higherEulerian_eq_zero_of_le m hn1 hnk, Nat.cast_zero]
  · rfl

/-- Unrestricted triangular recurrence for `higherEulerianInt`: for $1 \le m$, $2 \le n$, and all
$k \in \mathbb{Z}$ (in particular $0 \le k \le n - 1$, including $k = 0$),
$T^{(m)}_{n, k} = (k + 1) T^{(m)}_{n - 1, k} + (m n - k - m + 1) T^{(m)}_{n - 1, k - 1}$. -/
theorem higherEulerianInt_recurrence {m : ℕ} {n k : ℤ} (hm : 1 ≤ m) (hn : 2 ≤ n) :
    higherEulerianInt m n k =
      (k + 1) * higherEulerianInt m (n - 1) k +
        ((m : ℤ) * n - k - (m : ℤ) + 1) * higherEulerianInt m (n - 1) (k - 1) := by
  rcases lt_or_ge k 0 with hk0 | hk0
  · rw [higherEulerianInt_of_neg_right m n hk0, higherEulerianInt_of_neg_right m (n - 1) hk0,
      higherEulerianInt_of_neg_right m (n - 1) (by omega)]
    ring
  · obtain ⟨k', rfl⟩ := Int.eq_ofNat_of_zero_le hk0
    obtain ⟨n', rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
    obtain ⟨d, rfl⟩ : ∃ d, n' = d + 2 := ⟨n' - 2, by omega⟩
    have hsub_n : ((d + 2 : ℕ) : ℤ) - 1 = ((d + 1 : ℕ) : ℤ) := by omega
    cases k' with
    | zero =>
      rw [hsub_n, higherEulerianInt_natCast m (by omega) 0,
        higherEulerianInt_natCast m (by omega) 0, higherEulerian_zero_right,
        higherEulerian_zero_right, Nat.cast_zero, zero_add, one_mul, zero_sub,
        higherEulerianInt_of_neg_right m _ (by omega : (-1 : ℤ) < 0), mul_zero, add_zero]
    | succ j =>
      by_cases hlt : j + 1 < d + 2
      · have hsub_k : ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) := by omega
        have hjle : j ≤ m * (d + 1) := by
          have := Nat.le_mul_of_pos_left (d + 1) hm
          omega
        rw [hsub_n, hsub_k, higherEulerianInt_natCast m (by omega) (j + 1),
          higherEulerianInt_natCast m (by omega) (j + 1),
          higherEulerianInt_natCast m (by omega) j,
          higherEulerian_succ_succ hm (Nat.succ_pos d) j,
          Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hjle]
        push_cast
        ring
      · rw [higherEulerianInt_eq_zero_of_le m (by omega), hsub_n,
          higherEulerianInt_eq_zero_of_le m (by omega),
          show ((j + 1 : ℕ) : ℤ) - 1 = (j : ℤ) by omega,
          higherEulerianInt_eq_zero_of_le m (by omega)]
        ring

/-- Integer-indexed extension of `Nat.stirlingFirst`, vanishing whenever $n < 0$ or $k < 0$. -/
def stirlingFirstInt (n k : ℤ) : ℤ :=
  if 0 ≤ n ∧ 0 ≤ k then (Nat.stirlingFirst n.toNat k.toNat : ℤ) else 0

/-- Definitional expansion of `stirlingFirstInt`. -/
theorem stirlingFirstInt_def (n k : ℤ) :
    stirlingFirstInt n k =
      if 0 ≤ n ∧ 0 ≤ k then (Nat.stirlingFirst n.toNat k.toNat : ℤ) else 0 := rfl

/-- On natural numbers $n, k \in \mathbb{N}$, `stirlingFirstInt` agrees with
`Nat.stirlingFirst`. -/
@[simp, grind =]
theorem stirlingFirstInt_natCast (n k : ℕ) :
    stirlingFirstInt (n : ℤ) (k : ℤ) = (Nat.stirlingFirst n k : ℤ) := by
  rw [stirlingFirstInt_def]
  split_ifs with h
  · simp
  · exfalso; exact h ⟨Int.natCast_nonneg n, Int.natCast_nonneg k⟩

/-- Boundary vanishing of `stirlingFirstInt` when $n < 0$. -/
theorem stirlingFirstInt_of_neg_left {n : ℤ} (hn : n < 0) (k : ℤ) :
    stirlingFirstInt n k = 0 := by
  rw [stirlingFirstInt_def]; split_ifs with h <;> first | rfl | omega

/-- Boundary vanishing of `stirlingFirstInt` when $k < 0$. -/
theorem stirlingFirstInt_of_neg_right (n : ℤ) {k : ℤ} (hk : k < 0) :
    stirlingFirstInt n k = 0 := by
  rw [stirlingFirstInt_def]; split_ifs with h <;> first | rfl | omega

/-- Vanishing of `stirlingFirstInt` when $n < k$. -/
theorem stirlingFirstInt_eq_zero_of_lt {n k : ℤ} (hlt : n < k) :
    stirlingFirstInt n k = 0 := by
  rw [stirlingFirstInt_def]
  split_ifs with h
  · have hlt' : n.toNat < k.toNat := by omega
    rw [Nat.stirlingFirst_eq_zero_of_lt hlt', Nat.cast_zero]
  · rfl

/-- Main-diagonal evaluation of `stirlingFirstInt`: for $n \ge 0$, `stirlingFirstInt n n = 1`. -/
@[simp, grind =]
theorem stirlingFirstInt_self {n : ℤ} (hn : 0 ≤ n) : stirlingFirstInt n n = 1 := by
  rw [stirlingFirstInt_def]
  split_ifs with h
  · rw [Nat.stirlingFirst_self, Nat.cast_one]
  · exfalso; exact h ⟨hn, hn⟩

/-- Integer-indexed extension of `Nat.signedStirlingFirst`, vanishing whenever $n < 0$ or
$k < 0$. -/
def signedStirlingFirstInt (n k : ℤ) : ℤ :=
  if 0 ≤ n ∧ 0 ≤ k then Nat.signedStirlingFirst n.toNat k.toNat else 0

/-- Definitional expansion of `signedStirlingFirstInt`. -/
theorem signedStirlingFirstInt_def (n k : ℤ) :
    signedStirlingFirstInt n k =
      if 0 ≤ n ∧ 0 ≤ k then Nat.signedStirlingFirst n.toNat k.toNat else 0 := rfl

/-- On natural numbers $n, k \in \mathbb{N}$, `signedStirlingFirstInt` agrees with
`Nat.signedStirlingFirst`. -/
@[simp, grind =]
theorem signedStirlingFirstInt_natCast (n k : ℕ) :
    signedStirlingFirstInt (n : ℤ) (k : ℤ) = Nat.signedStirlingFirst n k := by
  rw [signedStirlingFirstInt_def]
  split_ifs with h
  · simp
  · exfalso; exact h ⟨Int.natCast_nonneg n, Int.natCast_nonneg k⟩

/-- Boundary vanishing of `signedStirlingFirstInt` when $n < 0$. -/
theorem signedStirlingFirstInt_of_neg_left {n : ℤ} (hn : n < 0) (k : ℤ) :
    signedStirlingFirstInt n k = 0 := by
  rw [signedStirlingFirstInt_def]; split_ifs with h <;> first | rfl | omega

/-- Boundary vanishing of `signedStirlingFirstInt` when $k < 0$. -/
theorem signedStirlingFirstInt_of_neg_right (n : ℤ) {k : ℤ} (hk : k < 0) :
    signedStirlingFirstInt n k = 0 := by
  rw [signedStirlingFirstInt_def]; split_ifs with h <;> first | rfl | omega

/-- Vanishing of `signedStirlingFirstInt` when $n < k$. -/
theorem signedStirlingFirstInt_eq_zero_of_lt {n k : ℤ} (hlt : n < k) :
    signedStirlingFirstInt n k = 0 := by
  rw [signedStirlingFirstInt_def]
  split_ifs with h
  · exact Nat.signedStirlingFirst_eq_zero_of_lt (by omega)
  · rfl

/-- Sign relation for `Nat.stirlingFirst n (n - k)` and `Nat.signedStirlingFirst n (n - k)`: for
$k \le n$, $\genfrac{[}{]}{0pt}{}{n}{n - k} = (-1)^k s(n, n - k)$. -/
theorem neg_one_pow_mul_signedStirlingFirst_sub {n k : ℕ} (hkn : k ≤ n) :
    (-1 : ℤ) ^ k * Nat.signedStirlingFirst n (n - k) = (Nat.stirlingFirst n (n - k) : ℤ) := by
  rw [Nat.signedStirlingFirst_def, Nat.sub_sub_self hkn, ← mul_assoc, ← pow_add,
    show k + k = 2 * k by omega, pow_mul, neg_one_sq, one_pow, one_mul]

/-- Signed Stirling conversion on `stirlingFirstInt`: for $0 \le n$ and $0 \le k$,
$(-1)^{n - k} s(n, k) = \genfrac{[}{]}{0pt}{}{n}{k}$. -/
theorem stirlingFirstInt_eq_signed {n k : ℤ} (hn : 0 ≤ n) (hk : 0 ≤ k) :
    (-1 : ℤ) ^ (n.toNat - k.toNat) * signedStirlingFirstInt n k = stirlingFirstInt n k := by
  rw [signedStirlingFirstInt_def, stirlingFirstInt_def]
  split_ifs with h
  · rw [Nat.signedStirlingFirst_def, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow,
      one_mul]
  · exfalso; exact h ⟨hn, hk⟩

/-- Counterexample at $n = 3, k = 2$ showing that $\genfrac{[}{]}{0pt}{}{n}{n - k}$ does not equal
$(-1)^{n - k} s(n, n - k)$ in general, because $n - (n - k) = k$ rather than $n - k$. -/
theorem signedStirlingFirst_sign_counterexample :
    Nat.stirlingFirst 3 (3 - 2) = 2 ∧
      Nat.signedStirlingFirst 3 (3 - 2) = 2 ∧
      (Nat.stirlingFirst 3 (3 - 2) : ℤ) ≠
        (-1 : ℤ) ^ (3 - 2) * Nat.signedStirlingFirst 3 (3 - 2) := by
  refine ⟨by decide, ?_, ?_⟩
  · simp [Nat.signedStirlingFirst_def, Nat.stirlingFirst]
  · simp [Nat.signedStirlingFirst_def, Nat.stirlingFirst]

/-- Counterexample at $n = 5, k = 2$ showing $\genfrac{[}{]}{0pt}{}{5}{3} = 35 \ne -35 =
(-1)^{5 - 2} s(5, 3)$. -/
theorem signedStirlingFirst_sign_counterexample_five_two :
    Nat.stirlingFirst 5 (5 - 2) = 35 ∧
      Nat.signedStirlingFirst 5 (5 - 2) = 35 ∧
      (Nat.stirlingFirst 5 (5 - 2) : ℤ) ≠
        (-1 : ℤ) ^ (5 - 2) * Nat.signedStirlingFirst 5 (5 - 2) := by
  refine ⟨by decide, ?_, ?_⟩
  · rw [Nat.signedStirlingFirst_def]; decide
  · rw [Nat.signedStirlingFirst_def]; decide

/-! ### Second-order and first-order Worpitzky identities over $\mathbb{N}$ -/

private lemma worpitzky_choose_step {M k : ℕ} (hk : k ≤ M) (r : ℕ) :
    (k + 1) * (r + k).choose (M + 1) + (M - k) * (r + k + 1).choose (M + 1) =
      r * (r + k).choose M := by
  have hsum : (k + 1) + (M - k) = M + 1 := by omega
  have hmul : (M + 1) * (r + k + 1).choose (M + 1) = (r + k + 1) * (r + k).choose M := by
    simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq (r + k) M).symm
  have hcancel :
      ((k + 1) * (r + k).choose (M + 1) + (M - k) * (r + k + 1).choose (M + 1)) +
        (k + 1) * (r + k).choose M =
      r * (r + k).choose M + (k + 1) * (r + k).choose M := by
    calc
      ((k + 1) * (r + k).choose (M + 1) + (M - k) * (r + k + 1).choose (M + 1)) +
          (k + 1) * (r + k).choose M
        = (k + 1) * ((r + k).choose M + (r + k).choose (M + 1)) +
            (M - k) * (r + k + 1).choose (M + 1) := by ring
      _ = (k + 1) * (r + k + 1).choose (M + 1) + (M - k) * (r + k + 1).choose (M + 1) := by
            rw [← Nat.choose_succ_succ]
      _ = ((k + 1) + (M - k)) * (r + k + 1).choose (M + 1) := by rw [← add_mul]
      _ = (M + 1) * (r + k + 1).choose (M + 1) := by rw [hsum]
      _ = (r + k + 1) * (r + k).choose M := hmul
      _ = r * (r + k).choose M + (k + 1) * (r + k).choose M := by ring
  exact Nat.add_right_cancel hcancel

private lemma sum_higherEulerian_two_mul_choose_step {n : ℕ} (hn : 1 ≤ n) (x : ℕ) :
    ∑ k ∈ Finset.range (n + 1), higherEulerian 2 (n + 1) k * (x + k).choose (2 * n + 1) =
      x * ∑ k ∈ Finset.range n, higherEulerian 2 n k * (x + k).choose (2 * n) := by
  calc
    ∑ k ∈ Finset.range (n + 1), higherEulerian 2 (n + 1) k * (x + k).choose (2 * n + 1)
      = higherEulerian 2 (n + 1) 0 * (x + 0).choose (2 * n + 1) +
          ∑ j ∈ Finset.range n,
            higherEulerian 2 (n + 1) (j + 1) * (x + (j + 1)).choose (2 * n + 1) := by
        rw [Finset.sum_range_succ', add_comm]
    _ = higherEulerian 2 n 0 * (x + 0).choose (2 * n + 1) +
          (∑ j ∈ Finset.range n,
            (j + 2) * higherEulerian 2 n (j + 1) * (x + j + 1).choose (2 * n + 1) +
            ∑ j ∈ Finset.range n,
              (2 * n - j) * higherEulerian 2 n j * (x + j + 1).choose (2 * n + 1)) := by
        rw [higherEulerian_zero_right, higherEulerian_zero_right, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [higherEulerian_succ_succ (by omega : 1 ≤ 2) hn j, add_mul,
          show x + (j + 1) = x + j + 1 by omega]
    _ = (∑ k ∈ Finset.range (n + 1),
            (k + 1) * higherEulerian 2 n k * (x + k).choose (2 * n + 1)) +
          ∑ j ∈ Finset.range n,
            (2 * n - j) * higherEulerian 2 n j * (x + j + 1).choose (2 * n + 1) := by
        rw [← add_assoc]
        congr 1
        rw [Finset.sum_range_succ'
          (fun k ↦ (k + 1) * higherEulerian 2 n k * (x + k).choose (2 * n + 1)) n, add_comm]
        simp [Nat.add_assoc]
    _ = (∑ k ∈ Finset.range n,
            (k + 1) * higherEulerian 2 n k * (x + k).choose (2 * n + 1)) +
          ∑ k ∈ Finset.range n,
            (2 * n - k) * higherEulerian 2 n k * (x + k + 1).choose (2 * n + 1) := by
        rw [Finset.sum_range_succ, higherEulerian_eq_zero_of_le 2 hn le_rfl]
        simp
    _ = ∑ k ∈ Finset.range n,
          higherEulerian 2 n k *
            ((k + 1) * (x + k).choose (2 * n + 1) +
              (2 * n - k) * (x + k + 1).choose (2 * n + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ k ∈ Finset.range n, higherEulerian 2 n k * (x * (x + k).choose (2 * n)) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ 2 * n := by have := Finset.mem_range.mp hk; omega
        rw [worpitzky_choose_step hkn x]
    _ = x * ∑ k ∈ Finset.range n, higherEulerian 2 n k * (x + k).choose (2 * n) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma sum_higherEulerian_two_mul_choose_succ_left {n : ℕ} (hn : 1 ≤ n) (x : ℕ) :
    ∑ k ∈ Finset.range (n + 1),
        higherEulerian 2 (n + 1) k * (x + 1 + k).choose (2 * (n + 1)) =
      x * (∑ k ∈ Finset.range n, higherEulerian 2 n k * (x + k).choose (2 * n)) +
        ∑ k ∈ Finset.range (n + 1), higherEulerian 2 (n + 1) k * (x + k).choose (2 * (n + 1)) := by
  have hpascal :
      ∑ k ∈ Finset.range (n + 1),
          higherEulerian 2 (n + 1) k * (x + 1 + k).choose (2 * (n + 1)) =
        (∑ k ∈ Finset.range (n + 1), higherEulerian 2 (n + 1) k * (x + k).choose (2 * n + 1)) +
          ∑ k ∈ Finset.range (n + 1),
            higherEulerian 2 (n + 1) k * (x + k).choose (2 * (n + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show x + 1 + k = x + k + 1 by omega, show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
      Nat.choose_succ_succ, mul_add]
  rw [hpascal, sum_higherEulerian_two_mul_choose_step hn x]

/-- **Second-order Worpitzky identity** over $\mathbb{N}$: for every $1 \le n \le x$,
$\sum_{k = 0}^{n - 1} T^{(2)}_{n, k} \binom{x + k}{2n} = \genfrac{[}{]}{0pt}{}{x}{x - n}$. -/
theorem sum_higherEulerian_two_mul_choose {n x : ℕ} (hn : 1 ≤ n) (hx : n ≤ x) :
    ∑ k ∈ Finset.range n, higherEulerian 2 n k * (x + k).choose (2 * n) =
      x.stirlingFirst (x - n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction m generalizing x with
  | zero =>
    obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
    simp [Nat.stirlingFirst_succ_self_left]
  | succ m ih =>
    obtain ⟨d, rfl⟩ : ∃ d, x = (m + 2) + d := ⟨x - (m + 2), by omega⟩
    clear hx
    induction d with
    | zero =>
      have hzero :
          ∑ k ∈ Finset.range (m + 2),
              higherEulerian 2 (m + 2) k * (m + 2 + 0 + k).choose (2 * (m + 2)) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkm : k < m + 2 := Finset.mem_range.mp hk
        rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero]
      rw [hzero, Nat.add_zero, Nat.sub_self, Nat.stirlingFirst_succ_zero]
    | succ d ihd =>
      have hstep := sum_higherEulerian_two_mul_choose_succ_left (Nat.succ_pos m) (m + 2 + d)
      have hm_le : m + 1 ≤ m + 2 + d := by omega
      have hsub1 : (m + 2 + d) - (m + 1) = d + 1 := by omega
      have hsub2 : (m + 2 + d) - (m + 2) = d := by omega
      have hsub3 : (m + 2 + d + 1) - (m + 1 + 1) = d + 1 := by omega
      rw [show m + 2 + (d + 1) = (m + 2 + d) + 1 by omega, hstep, ih hm_le, ihd,
        hsub1, hsub2, hsub3, Nat.stirlingFirst_succ_succ]

/-- Sharpness witness showing why $n \le x$ is required in `sum_higherEulerian_two_mul_choose`:
at $n = 1, x = 0$, natural-number subtraction gives $0 - 1 = 0$ and $\genfrac{[}{]}{0pt}{}{0}{0}
= 1$, whereas the left-hand side is $0$. -/
theorem sum_higherEulerian_two_mul_choose_zero_lt :
    ∑ k ∈ Finset.range 1, higherEulerian 2 1 k * (0 + k).choose (2 * 1) ≠
      (0 : ℕ).stirlingFirst (0 - 1) := by
  simp

/-- Sharpness witness showing why $1 \le n$ is required in `sum_higherEulerian_two_mul_choose`:
at $n = 0, x = 0$, the empty sum is $0$ whereas $\genfrac{[}{]}{0pt}{}{0}{0} = 1$. -/
theorem sum_higherEulerian_two_zero_ne :
    ∑ k ∈ Finset.range 0, higherEulerian 2 0 k * (0 + k).choose (2 * 0) ≠
      (0 : ℕ).stirlingFirst (0 - 0) := by
  simp

/-- **First-order Worpitzky identity** over $\mathbb{N}$ expressed via `higherEulerian 1`: for
every $n \ge 1$ and $x \in \mathbb{N}$,
$\sum_{k = 0}^{n - 1} T^{(1)}_{n, k} \binom{x + k}{n} = x^n$. -/
theorem sum_higherEulerian_one_mul_choose {n : ℕ} (hn : 1 ≤ n) (x : ℕ) :
    ∑ k ∈ Finset.range n, higherEulerian 1 n k * (x + k).choose n = x ^ n := by
  have h := Nat.sum_eulerianNumber_mul_choose hn x
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans h
  rw [higherEulerian_one_eq_eulerianNumber]

/-! ### Real-valued Worpitzky function and specializations -/

/-- The real-valued $m$th-order Worpitzky function
$\phi_{m; n}(x) = \sum_{k = 0}^{n - 1} T^{(m)}_{n, k} \binom{x + k}{m n}$ on $\mathbb{R}$,
modeled with `Ring.choose`. -/
noncomputable def worpitzkyPhi (m n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (higherEulerian m n k : ℝ) * Ring.choose (x + (k : ℝ)) (m * n)

/-- Definitional sum expansion of `worpitzkyPhi`. -/
theorem worpitzkyPhi_def (m n : ℕ) (x : ℝ) :
    worpitzkyPhi m n x =
      ∑ k ∈ Finset.range n, (higherEulerian m n k : ℝ) * Ring.choose (x + (k : ℝ)) (m * n) :=
  rfl

/-- At $n = 0$, `worpitzkyPhi m 0 x = 0`. -/
@[simp, grind =]
theorem worpitzkyPhi_zero_right (m : ℕ) (x : ℝ) : worpitzkyPhi m 0 x = 0 := by
  simp [worpitzkyPhi_def]

/-- Evaluation of `worpitzkyPhi m n` at a natural number $x \in \mathbb{N}$. -/
theorem worpitzkyPhi_natCast (m n x : ℕ) :
    worpitzkyPhi m n (x : ℝ) =
      ∑ k ∈ Finset.range n, ((higherEulerian m n k * (x + k).choose (m * n) : ℕ) : ℝ) := by
  rw [worpitzkyPhi_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Nat.cast_add, Ring.choose_natCast, Nat.cast_mul]

private lemma descPochhammer_smeval_eq_eval_real (N : ℕ) (x : ℝ) :
    (descPochhammer ℤ N).smeval x = (descPochhammer ℝ N).eval x := by
  rw [← Polynomial.aeval_eq_smeval, Polynomial.aeval_def, ← Polynomial.eval_map]
  simp

/-- Falling-factorial representation of `worpitzkyPhi` with the factorial denominator $(mn)!$:
$\phi_{m; n}(x) = \sum_{k = 0}^{n - 1} T^{(m)}_{n, k} \frac{(x + k)_{m n}}{(m n)!}$. -/
theorem worpitzkyPhi_eq_sum_descPochhammer (m n : ℕ) (x : ℝ) :
    worpitzkyPhi m n x =
      ∑ k ∈ Finset.range n,
        (higherEulerian m n k : ℝ) *
          ((descPochhammer ℝ (m * n)).eval (x + (k : ℝ)) / ((m * n).factorial : ℝ)) := by
  rw [worpitzkyPhi_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Ring.choose_eq_smul, descPochhammer_smeval_eq_eval_real, smul_eq_mul, div_eq_inv_mul]

/-- Counterexample at $(m, n, x) = (3, 1, 3)$ showing that the denominator in the falling-factorial
expansion of $\phi_{m; n}(x)$ must be $(mn)!$ rather than $mn$: `worpitzkyPhi 3 1 3 = 1`, whereas
replacing $3!$ by $3$ gives $2$. -/
theorem worpitzkyPhi_unfactorial_counterexample :
    worpitzkyPhi 3 1 3 = 1 ∧
      (∑ k ∈ Finset.range 1,
        (higherEulerian 3 1 k : ℝ) *
          ((descPochhammer ℝ (3 * 1)).eval (3 + (k : ℝ)) / ((3 * 1 : ℕ) : ℝ))) = 2 ∧
      worpitzkyPhi 3 1 3 ≠
        ∑ k ∈ Finset.range 1,
          (higherEulerian 3 1 k : ℝ) *
            ((descPochhammer ℝ (3 * 1)).eval (3 + (k : ℝ)) / ((3 * 1 : ℕ) : ℝ)) := by
  have h1 : worpitzkyPhi 3 1 3 = 1 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, worpitzkyPhi_natCast]
    simp
  have h2 :
      (∑ k ∈ Finset.range 1,
        (higherEulerian 3 1 k : ℝ) *
          ((descPochhammer ℝ (3 * 1)).eval (3 + (k : ℝ)) / ((3 * 1 : ℕ) : ℝ))) = 2 := by
    rw [Finset.sum_range_one]
    simp only [Nat.cast_zero, add_zero, Nat.mul_one, higherEulerian_one_left_zero, Nat.cast_one,
      one_mul, descPochhammer_eval_eq_prod_range, Finset.prod_range_succ, Finset.prod_range_zero,
      Nat.cast_ofNat]
    norm_num
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  norm_num

private noncomputable def worpitzkyPoly (m n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range n,
    Polynomial.C ((higherEulerian m n k : ℝ) / ((m * n).factorial : ℝ)) *
      (descPochhammer ℝ (m * n)).comp (Polynomial.X + Polynomial.C (k : ℝ))

private lemma eval_worpitzkyPoly (m n : ℕ) (x : ℝ) :
    (worpitzkyPoly m n).eval x = worpitzkyPhi m n x := by
  rw [worpitzkyPoly, Polynomial.eval_finsetSum, worpitzkyPhi_eq_sum_descPochhammer]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X]
  ring

/-- **First-order Worpitzky identity** on $\mathbb{R}$: for every $n \ge 1$ and $x \in \mathbb{R}$,
$\phi_{1; n}(x) = x^n$. -/
theorem worpitzkyPhi_one_left {n : ℕ} (hn : 1 ≤ n) (x : ℝ) : worpitzkyPhi 1 n x = x ^ n := by
  have hpoly : worpitzkyPoly 1 n = (Polynomial.X : ℝ[X]) ^ n := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.infinite_of_injective_forall_mem Nat.cast_injective fun r ↦ ?_
    simp only [Set.mem_ofPred_eq, eval_worpitzkyPoly, worpitzkyPhi_natCast, Polynomial.eval_pow,
      Polynomial.eval_X]
    rw [one_mul, ← Nat.cast_sum, sum_higherEulerian_one_mul_choose hn r, Nat.cast_pow]
  have hev := congr_arg (Polynomial.eval x) hpoly
  simpa [eval_worpitzkyPoly] using hev

/-- Sharpness witness for `worpitzkyPhi_one_left`: at $n = 0$, $\phi_{1; 0}(x) = 0 \ne 1 = x^0$. -/
theorem worpitzkyPhi_one_zero_ne (x : ℝ) : worpitzkyPhi 1 0 x ≠ x ^ 0 := by
  simp

/-- **Second-order Worpitzky identity** on $\mathbb{R}$ at integer points $x \ge n \ge 1$:
$\phi_{2; n}(x) = \genfrac{[}{]}{0pt}{}{x}{x - n}$. -/
theorem worpitzkyPhi_two_natCast {n x : ℕ} (hn : 1 ≤ n) (hx : n ≤ x) :
    worpitzkyPhi 2 n (x : ℝ) = (x.stirlingFirst (x - n) : ℝ) := by
  rw [worpitzkyPhi_natCast, ← Nat.cast_sum, sum_higherEulerian_two_mul_choose hn hx]

/-- Second-order Worpitzky identity on $\mathbb{R}$ at all natural numbers $x \in \mathbb{N}$ ($1
\le n$), using the integer-indexed `stirlingFirstInt`:
$\phi_{2; n}(x) = \mathrm{stirlingFirstInt}(x, x - n)$. -/
theorem worpitzkyPhi_two_natCast_eq_stirlingFirstInt {n : ℕ} (hn : 1 ≤ n) (x : ℕ) :
    worpitzkyPhi 2 n (x : ℝ) = (stirlingFirstInt (x : ℤ) ((x : ℤ) - (n : ℤ)) : ℝ) := by
  by_cases hx : n ≤ x
  · rw [worpitzkyPhi_two_natCast hn hx, show (x : ℤ) - (n : ℤ) = ((x - n : ℕ) : ℤ) by omega,
      stirlingFirstInt_natCast]
    exact_mod_cast rfl
  · have hlt : x < n := Nat.lt_of_not_ge hx
    rw [stirlingFirstInt_of_neg_right _ (by omega), Int.cast_zero, worpitzkyPhi_natCast]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkn : k < n := Finset.mem_range.mp hk
    rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero, Nat.cast_zero]

/-- Third-order specialization at $n = 1$: $\phi_{3; 1}(x) = \binom{x}{3}$. -/
theorem worpitzkyPhi_three_one (x : ℝ) : worpitzkyPhi 3 1 x = Ring.choose x 3 := by
  rw [worpitzkyPhi_def, Finset.sum_range_one]
  simp

/-- Third-order specialization at $n = 2$: $\phi_{3; 2}(x) = \binom{x}{6} + 3\binom{x + 1}{6}$. -/
theorem worpitzkyPhi_three_two (x : ℝ) :
    worpitzkyPhi 3 2 x = Ring.choose x 6 + 3 * Ring.choose (x + 1) 6 := by
  rw [worpitzkyPhi_def, Finset.sum_range_succ, Finset.sum_range_one]
  have h20 : higherEulerian 3 2 0 = 1 := higherEulerian_table_three.2.1
  have h21 : higherEulerian 3 2 1 = 3 := higherEulerian_table_three.2.2.1
  rw [h20, h21]
  simp only [Nat.cast_one, one_mul, Nat.cast_zero, add_zero, Nat.cast_ofNat]

/-- Third-order specialization at $n = 3$:
$\phi_{3; 3}(x) = \binom{x}{9} + 12\binom{x + 1}{9} + 15\binom{x + 2}{9}$. -/
theorem worpitzkyPhi_three_three (x : ℝ) :
    worpitzkyPhi 3 3 x =
      Ring.choose x 9 + 12 * Ring.choose (x + 1) 9 + 15 * Ring.choose (x + 2) 9 := by
  rw [worpitzkyPhi_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h30 : higherEulerian 3 3 0 = 1 := higherEulerian_table_three.2.2.2.1
  have h31 : higherEulerian 3 3 1 = 12 := higherEulerian_table_three.2.2.2.2.1
  have h32 : higherEulerian 3 3 2 = 15 := higherEulerian_table_three.2.2.2.2.2.1
  rw [h30, h31, h32]
  simp only [Nat.cast_one, one_mul, Nat.cast_zero, add_zero, Nat.cast_ofNat]

/-! ### Inverse relation between first-kind Stirling numbers and second-order Eulerian numbers -/

/-- Direct relation expressing integer-indexed unsigned Stirling numbers of the first kind in
terms of second-order Eulerian numbers: for every $k \ge 1$ and $n \in \mathbb{N}$,
$\genfrac{[}{]}{0pt}{}{n}{n - k} = \sum_{i = k + 1}^n T^{(2)}_{k, 2k - i} \binom{2k + n - i}{2k}$
(using `higherEulerianInt` and `stirlingFirstInt` to guard negative indices). -/
theorem stirlingFirstInt_sub_eq_sum_higherEulerian_two {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    stirlingFirstInt (n : ℤ) ((n : ℤ) - (k : ℤ)) =
      ∑ i ∈ Finset.Icc (k + 1) n,
        higherEulerianInt 2 (k : ℤ) (2 * (k : ℤ) - (i : ℤ)) *
          (((2 * k + n - i).choose (2 * k) : ℕ) : ℤ) := by
  by_cases hkn : k ≤ n
  · have hsum_bij :
        ∑ j ∈ Finset.range k,
            (higherEulerian 2 k j : ℤ) * (((n + j).choose (2 * k) : ℕ) : ℤ) =
          ∑ i ∈ Finset.Icc (k + 1) (2 * k),
            higherEulerianInt 2 (k : ℤ) (2 * (k : ℤ) - (i : ℤ)) *
              (((2 * k + n - i).choose (2 * k) : ℕ) : ℤ) := by
      refine Finset.sum_bij (fun j _ ↦ 2 * k - j) ?_ ?_ ?_ ?_
      · intro j hj
        have hjk : j < k := Finset.mem_range.mp hj
        rw [Finset.mem_Icc]
        omega
      · intro j₁ hj₁ j₂ hj₂ heq
        have h1 : j₁ < k := Finset.mem_range.mp hj₁
        have h2 : j₂ < k := Finset.mem_range.mp hj₂
        omega
      · intro i hi
        rw [Finset.mem_Icc] at hi
        refine ⟨2 * k - i, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj
        have hjk : j < k := Finset.mem_range.mp hj
        have hsub_int : 2 * (k : ℤ) - ((2 * k - j : ℕ) : ℤ) = (j : ℤ) := by omega
        rw [hsub_int, higherEulerianInt_natCast 2 hk j, show 2 * k + n - (2 * k - j) = n + j by
          omega]
    have hsplit :
        ∑ i ∈ Finset.Icc (k + 1) n,
            higherEulerianInt 2 (k : ℤ) (2 * (k : ℤ) - (i : ℤ)) *
              (((2 * k + n - i).choose (2 * k) : ℕ) : ℤ) =
          ∑ i ∈ Finset.Icc (k + 1) (2 * k),
            higherEulerianInt 2 (k : ℤ) (2 * (k : ℤ) - (i : ℤ)) *
              (((2 * k + n - i).choose (2 * k) : ℕ) : ℤ) := by
      have h1 :
          ∑ i ∈ Finset.Icc (k + 1) n,
              higherEulerianInt 2 (k : ℤ) (2 * (k : ℤ) - (i : ℤ)) *
                (((2 * k + n - i).choose (2 * k) : ℕ) : ℤ) =
            ∑ i ∈ Finset.Icc (k + 1) (min n (2 * k)),
              higherEulerianInt 2 (k : ℤ) (2 * (k : ℤ) - (i : ℤ)) *
                (((2 * k + n - i).choose (2 * k) : ℕ) : ℤ) := by
        symm
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left n (2 * k))) ?_
        intro i hi hnot
        rw [Finset.mem_Icc] at hi hnot
        have hi2k : 2 * k < i := by omega
        rw [higherEulerianInt_of_neg_right 2 _ (by omega), zero_mul]
      have h2 :
          ∑ i ∈ Finset.Icc (k + 1) (2 * k),
              higherEulerianInt 2 (k : ℤ) (2 * (k : ℤ) - (i : ℤ)) *
                (((2 * k + n - i).choose (2 * k) : ℕ) : ℤ) =
            ∑ i ∈ Finset.Icc (k + 1) (min n (2 * k)),
              higherEulerianInt 2 (k : ℤ) (2 * (k : ℤ) - (i : ℤ)) *
                (((2 * k + n - i).choose (2 * k) : ℕ) : ℤ) := by
        symm
        refine Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_right n (2 * k))) ?_
        intro i hi hnot
        rw [Finset.mem_Icc] at hi hnot
        have hni : n < i := by omega
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
      rw [h1, ← h2]
    rw [hsplit, ← hsum_bij, show (n : ℤ) - (k : ℤ) = ((n - k : ℕ) : ℤ) by omega,
      stirlingFirstInt_natCast]
    exact_mod_cast (sum_higherEulerian_two_mul_choose hk hkn).symm
  · have hlt : n < k := Nat.lt_of_not_ge hkn
    rw [stirlingFirstInt_of_neg_right _ (by omega),
      Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- Natural-number form of the direct relation for $1 \le k \le n$:
$\genfrac{[}{]}{0pt}{}{n}{n - k} =
\sum_{i = k + 1}^{\min(n, 2k)} T^{(2)}_{k, 2k - i} \binom{2k + n - i}{2k}$,
clamping the upper limit at $\min(n, 2k)$ so $2k - i$ remains nonnegative. -/
theorem stirlingFirst_sub_eq_sum_higherEulerian_two {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    n.stirlingFirst (n - k) =
      ∑ i ∈ Finset.Icc (k + 1) (min n (2 * k)),
        higherEulerian 2 k (2 * k - i) * (2 * k + n - i).choose (2 * k) := by
  suffices (n.stirlingFirst (n - k) : ℤ) =
      ∑ i ∈ Finset.Icc (k + 1) (min n (2 * k)),
        (higherEulerian 2 k (2 * k - i) : ℤ) * (((2 * k + n - i).choose (2 * k) : ℕ) : ℤ) by
    exact_mod_cast this
  rw [← stirlingFirstInt_natCast, show ((n - k : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) by omega,
    stirlingFirstInt_sub_eq_sum_higherEulerian_two hk n]
  have hsub :
      ∑ i ∈ Finset.Icc (k + 1) n,
          higherEulerianInt 2 (k : ℤ) (2 * (k : ℤ) - (i : ℤ)) *
            (((2 * k + n - i).choose (2 * k) : ℕ) : ℤ) =
        ∑ i ∈ Finset.Icc (k + 1) (min n (2 * k)),
          higherEulerianInt 2 (k : ℤ) (2 * (k : ℤ) - (i : ℤ)) *
            (((2 * k + n - i).choose (2 * k) : ℕ) : ℤ) := by
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_left n (2 * k))) ?_
    intro i hi hnot
    rw [Finset.mem_Icc] at hi hnot
    rw [higherEulerianInt_of_neg_right 2 _ (by omega), zero_mul]
  rw [hsub]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi2k : i ≤ 2 * k := (Finset.mem_Icc.mp hi).2.trans (min_le_right n (2 * k))
  rw [show 2 * (k : ℤ) - (i : ℤ) = ((2 * k - i : ℕ) : ℤ) by omega,
    higherEulerianInt_natCast 2 hk (2 * k - i)]

/-- Signed Stirling form of the direct relation for $1 \le k \le n$:
$s(n, n - k) = (-1)^k \sum_{i = k + 1}^{\min(n, 2k)} T^{(2)}_{k, 2k - i} \binom{2k + n - i}{2k}$.
-/
theorem signedStirlingFirst_sub_eq_sum_higherEulerian_two {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    Nat.signedStirlingFirst n (n - k) =
      (-1 : ℤ) ^ k *
        ∑ i ∈ Finset.Icc (k + 1) (min n (2 * k)),
          (higherEulerian 2 k (2 * k - i) : ℤ) * (((2 * k + n - i).choose (2 * k) : ℕ) : ℤ) := by
  have h1 := neg_one_pow_mul_signedStirlingFirst_sub hkn
  have h2 : (n.stirlingFirst (n - k) : ℤ) =
      ∑ i ∈ Finset.Icc (k + 1) (min n (2 * k)),
        (higherEulerian 2 k (2 * k - i) : ℤ) * (((2 * k + n - i).choose (2 * k) : ℕ) : ℤ) := by
    exact_mod_cast stirlingFirst_sub_eq_sum_higherEulerian_two hk hkn
  have hmul := congr_arg ((-1 : ℤ) ^ k * ·) h1
  rw [← mul_assoc, ← pow_add, show k + k = 2 * k by omega, pow_mul, neg_one_sq, one_pow,
    one_mul] at hmul
  rw [hmul, h2]

private lemma coeff_one_sub_X_pow_int (n j : ℕ) :
    PowerSeries.coeff j ((1 - PowerSeries.X : ℤ⟦X⟧) ^ n) = (-1 : ℤ) ^ j * (n.choose j : ℤ) := by
  have hcoe : (1 - PowerSeries.X : ℤ⟦X⟧) ^ n = (((1 - Polynomial.X : ℤ[X]) ^ n).toPowerSeries) := by
    simp
  rw [hcoe, Polynomial.coeff_coe]
  have hbin : (1 - Polynomial.X : ℤ[X]) ^ n =
      ∑ i ∈ Finset.range (n + 1), Polynomial.C ((-1 : ℤ) ^ i * (n.choose i : ℤ)) *
        Polynomial.X ^ i := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, ← Polynomial.C_eq_natCast,
      ← Polynomial.C_1, ← Polynomial.C_neg, ← Polynomial.C_pow, Polynomial.C_mul]
    ring
  rw [hbin, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hlt
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge fun h ↦ hlt (Finset.mem_range.mpr
      (Nat.lt_succ_of_le h))), Nat.cast_zero, mul_zero]

/-- Inverse relation expressing integer-indexed second-order Eulerian numbers in terms of
unsigned Stirling numbers of the first kind: for every $k \ge 1$ and $i \in \mathbb{N}$,
$T^{(2)}_{k, 2k - i} =
\sum_{n = 0}^i (-1)^{i - n} \genfrac{[}{]}{0pt}{}{n}{n - k} \binom{2k + 1}{i - n}$. -/
theorem higherEulerianInt_two_sub_eq_sum_stirlingFirst {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    higherEulerianInt 2 (k : ℤ) (2 * (k : ℤ) - (i : ℤ)) =
      ∑ n ∈ Finset.range (i + 1),
        (-1 : ℤ) ^ (i - n) * stirlingFirstInt (n : ℤ) ((n : ℤ) - (k : ℤ)) *
          (((2 * k + 1).choose (i - n) : ℕ) : ℤ) := by
  let A : ℤ⟦X⟧ := PowerSeries.mk fun n ↦ stirlingFirstInt (n : ℤ) ((n : ℤ) - (k : ℤ))
  let B : ℤ[X] := ∑ j ∈ Finset.Icc (k + 1) (2 * k),
    Polynomial.C (higherEulerianInt 2 (k : ℤ) (2 * (k : ℤ) - (j : ℤ))) * Polynomial.X ^ j
  have hBcoeff : ∀ j : ℕ, B.coeff j = higherEulerianInt 2 (k : ℤ) (2 * (k : ℤ) - (j : ℤ)) := by
    intro j
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    split_ifs with hj
    · rfl
    · rw [Finset.mem_Icc] at hj
      symm
      rcases lt_or_ge (2 * k) j with hgt | hle
      · exact higherEulerianInt_of_neg_right 2 _ (by omega)
      · exact higherEulerianInt_eq_zero_of_le 2 (by omega)
  have hprod : A = (B : ℤ⟦X⟧) * (PowerSeries.invOneSubPow ℤ (2 * k + 1) : ℤ⟦X⟧) := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
      PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun p q ↦
        PowerSeries.coeff p (B : ℤ⟦X⟧) *
          PowerSeries.coeff q (PowerSeries.mk fun r ↦ ((2 * k + r).choose (2 * k) : ℤ)))]
    simp_rw [Polynomial.coeff_coe, hBcoeff, PowerSeries.coeff_mk]
    rw [stirlingFirstInt_sub_eq_sum_higherEulerian_two hk n]
    have hcongr :
        ∑ j ∈ Finset.range (n + 1),
            higherEulerianInt 2 (k : ℤ) (2 * (k : ℤ) - (j : ℤ)) *
              (((2 * k + (n - j)).choose (2 * k) : ℕ) : ℤ) =
          ∑ j ∈ Finset.range (n + 1),
            higherEulerianInt 2 (k : ℤ) (2 * (k : ℤ) - (j : ℤ)) *
              (((2 * k + n - j).choose (2 * k) : ℕ) : ℤ) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show 2 * k + (n - j) = 2 * k + n - j by omega]
    rw [hcongr]
    refine Finset.sum_subset (fun j hj ↦ ?_) (fun j hj hnot ↦ ?_)
    · rw [Finset.mem_Icc] at hj
      exact Finset.mem_range.mpr (by omega)
    · rw [Finset.mem_range] at hj
      rw [Finset.mem_Icc] at hnot
      have hjk : j ≤ k := by omega
      rw [higherEulerianInt_eq_zero_of_le 2 (by omega), zero_mul]
  have hinv : A * (1 - PowerSeries.X : ℤ⟦X⟧) ^ (2 * k + 1) = (B : ℤ⟦X⟧) := by
    calc
      A * (1 - PowerSeries.X : ℤ⟦X⟧) ^ (2 * k + 1)
        = (B : ℤ⟦X⟧) *
            ((PowerSeries.invOneSubPow ℤ (2 * k + 1) : ℤ⟦X⟧) *
              (1 - PowerSeries.X : ℤ⟦X⟧) ^ (2 * k + 1)) := by rw [hprod, mul_assoc]
      _ = (B : ℤ⟦X⟧) * 1 := by
          rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
            PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one]
      _ = (B : ℤ⟦X⟧) := mul_one _
  have heq := congr_arg (PowerSeries.coeff i) hinv
  rw [Polynomial.coeff_coe, hBcoeff, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun p q ↦
      PowerSeries.coeff p A * PowerSeries.coeff q ((1 - PowerSeries.X : ℤ⟦X⟧) ^ (2 * k + 1)))]
    at heq
  rw [← heq]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [PowerSeries.coeff_mk, coeff_one_sub_X_pow_int]
  ring

/-- Natural-number index form of the inverse relation: for $1 \le u$ and $v < u$,
$T^{(2)}_{u, v} =
\sum_{n = u + 1}^{2u - v} (-1)^{2u - v - n} \genfrac{[}{]}{0pt}{}{n}{n - u}
\binom{2u + 1}{2u - v - n}$. -/
theorem higherEulerian_two_eq_sum_stirlingFirst {u v : ℕ} (hu : 1 ≤ u) (hvu : v < u) :
    (higherEulerian 2 u v : ℤ) =
      ∑ n ∈ Finset.Icc (u + 1) (2 * u - v),
        (-1 : ℤ) ^ (2 * u - v - n) * (Nat.stirlingFirst n (n - u) : ℤ) *
          (((2 * u + 1).choose (2 * u - v - n) : ℕ) : ℤ) := by
  have h := higherEulerianInt_two_sub_eq_sum_stirlingFirst hu (2 * u - v)
  have hv : 2 * (u : ℤ) - ((2 * u - v : ℕ) : ℤ) = (v : ℤ) := by omega
  rw [hv, higherEulerianInt_natCast 2 hu v] at h
  rw [h]
  symm
  have hsub :
      ∑ n ∈ Finset.Icc (u + 1) (2 * u - v),
          (-1 : ℤ) ^ (2 * u - v - n) * stirlingFirstInt (n : ℤ) ((n : ℤ) - (u : ℤ)) *
            (((2 * u + 1).choose (2 * u - v - n) : ℕ) : ℤ) =
        ∑ n ∈ Finset.range (2 * u - v + 1),
          (-1 : ℤ) ^ (2 * u - v - n) * stirlingFirstInt (n : ℤ) ((n : ℤ) - (u : ℤ)) *
            (((2 * u + 1).choose (2 * u - v - n) : ℕ) : ℤ) := by
    refine Finset.sum_subset (fun n hn ↦ ?_) (fun n hn hnot ↦ ?_)
    · rw [Finset.mem_Icc] at hn
      exact Finset.mem_range.mpr (by omega)
    · rw [Finset.mem_range] at hn
      rw [Finset.mem_Icc] at hnot
      have hnu : n ≤ u := by omega
      rcases eq_or_lt_of_le hnu with rfl | hlt
      · rw [sub_self, ← Nat.cast_zero, stirlingFirstInt_natCast]
        obtain ⟨u', hu'⟩ : ∃ u', n = u' + 1 := ⟨n - 1, by omega⟩
        rw [hu', Nat.stirlingFirst_succ_zero]
        simp
      · rw [stirlingFirstInt_of_neg_right _ (by omega), mul_zero, zero_mul]
  rw [← hsub]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hun : u + 1 ≤ n := (Finset.mem_Icc.mp hn).1
  rw [show (n : ℤ) - (u : ℤ) = ((n - u : ℕ) : ℤ) by omega, stirlingFirstInt_natCast]

/-! ### Worked evaluations -/

/-- Worked Stirling evaluation $\genfrac{[}{]}{0pt}{}{2}{1} = 1$. -/
theorem stirlingFirst_two_one : Nat.stirlingFirst 2 1 = 1 := by decide

/-- Worked signed Stirling evaluation $s(2, 1) = -1$. -/
theorem signedStirlingFirst_two_one : Nat.signedStirlingFirst 2 1 = -1 := by
  simp [Nat.signedStirlingFirst_def, Nat.stirlingFirst]

/-- Worked Stirling evaluation $\genfrac{[}{]}{0pt}{}{3}{1} = 2$. -/
theorem stirlingFirst_three_one : Nat.stirlingFirst 3 1 = 2 := by decide

/-- Worked signed Stirling evaluation $s(3, 1) = 2$. -/
theorem signedStirlingFirst_three_one : Nat.signedStirlingFirst 3 1 = 2 := by
  simp [Nat.signedStirlingFirst_def, Nat.stirlingFirst]

/-- Worked Stirling evaluation $\genfrac{[}{]}{0pt}{}{4}{2} = 11$. -/
theorem stirlingFirst_four_two : Nat.stirlingFirst 4 2 = 11 := by decide

/-- Worked signed Stirling evaluation $s(4, 2) = 11$. -/
theorem signedStirlingFirst_four_two : Nat.signedStirlingFirst 4 2 = 11 := by
  rw [Nat.signedStirlingFirst_def]; decide

/-- Worked second-order Eulerian evaluation $T^{(2)}_{2, 1} = 2$. -/
theorem higherEulerian_two_two_one_eq : higherEulerian 2 2 1 = 2 :=
  higherEulerian_table_two.2.2.1

/-- Worked second-order Eulerian evaluation $T^{(2)}_{3, 1} = 8$. -/
theorem higherEulerian_two_three_one_eq : higherEulerian 2 3 1 = 8 :=
  higherEulerian_two_three_one

/-- Worked second-order Eulerian evaluation $T^{(2)}_{4, 2} = 58$. -/
theorem higherEulerian_two_four_two_eq : higherEulerian 2 4 2 = 58 :=
  higherEulerian_table_two.2.2.2.2.2.2.2.2.1

/-- Explicit verification of the inverse-sum evaluations for $T^{(2)}_{2, 1}$, $T^{(2)}_{3, 1}$,
and $T^{(2)}_{4, 2}$ via `higherEulerian_two_eq_sum_stirlingFirst`. -/
theorem higherEulerian_two_inversion_examples :
    (∑ n ∈ Finset.Icc 3 3,
        (-1 : ℤ) ^ (3 - n) * (Nat.stirlingFirst n (n - 2) : ℤ) *
          ((5 : ℕ).choose (3 - n) : ℤ)) = 2 ∧
      (∑ n ∈ Finset.Icc 4 5,
        (-1 : ℤ) ^ (5 - n) * (Nat.stirlingFirst n (n - 3) : ℤ) *
          ((7 : ℕ).choose (5 - n) : ℤ)) = 8 ∧
      (∑ n ∈ Finset.Icc 5 6,
        (-1 : ℤ) ^ (6 - n) * (Nat.stirlingFirst n (n - 4) : ℤ) *
          ((9 : ℕ).choose (6 - n) : ℤ)) = 58 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using (higherEulerian_two_eq_sum_stirlingFirst (u := 2) (v := 1) (by omega)
      (by omega)).symm.trans (congrArg Nat.cast higherEulerian_two_two_one_eq)
  · simpa using (higherEulerian_two_eq_sum_stirlingFirst (u := 3) (v := 1) (by omega)
      (by omega)).symm.trans (congrArg Nat.cast higherEulerian_two_three_one_eq)
  · simpa using (higherEulerian_two_eq_sum_stirlingFirst (u := 4) (v := 2) (by omega)
      (by omega)).symm.trans (congrArg Nat.cast higherEulerian_two_four_two_eq)

/-- Explicit verification of the direct-sum evaluations for $\genfrac{[}{]}{0pt}{}{2}{1} = 1$,
$\genfrac{[}{]}{0pt}{}{3}{1} = 2$, and $\genfrac{[}{]}{0pt}{}{4}{2} = 11$ via
`stirlingFirst_sub_eq_sum_higherEulerian_two`. -/
theorem stirlingFirst_two_inversion_examples :
    (∑ i ∈ Finset.Icc 2 2, higherEulerian 2 1 (2 - i) * (4 - i).choose 2) = 1 ∧
      (∑ i ∈ Finset.Icc 3 3, higherEulerian 2 2 (4 - i) * (7 - i).choose 4) = 2 ∧
      (∑ i ∈ Finset.Icc 3 4, higherEulerian 2 2 (4 - i) * (8 - i).choose 4) = 11 := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 := (stirlingFirst_sub_eq_sum_higherEulerian_two (k := 1) (n := 2) (by omega)
      (by omega)).symm.trans stirlingFirst_two_one
    simpa only [show min 2 (2 * 1) = 2 by decide] using h1
  · have h2 := (stirlingFirst_sub_eq_sum_higherEulerian_two (k := 2) (n := 3) (by omega)
      (by omega)).symm.trans stirlingFirst_three_one
    simpa only [show min 3 (2 * 2) = 3 by decide] using h2
  · have h3 := (stirlingFirst_sub_eq_sum_higherEulerian_two (k := 2) (n := 4) (by omega)
      (by omega)).symm.trans stirlingFirst_four_two
    simpa only [show min 4 (2 * 2) = 4 by decide] using h3

end Papers.arxiv_2312_17153

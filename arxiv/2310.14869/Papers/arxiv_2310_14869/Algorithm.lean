module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rafik Belhadef and Henri-Alex Esbelin, "Periodicity of p-adic Expansion of Rational Number",
arXiv:2310.14869 (v1, arXiv:2310.14869v1, 2023-10-23; J. Math. Comput. Sci. 11 (2021), No. 2,
1704-1713, DOI 10.28919/jmcs/5384), https://arxiv.org/abs/2310.14869v1. Original paper copyright
(c) 2021, 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2310_14869/README.md. -/

public import PaperLib.NumberTheory.Padics.LaurentDigits

import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Rational $p$-adic Digit-Expansion Algorithm

This module formalizes the rational $p$-adic expansion algorithm and its foundational properties
from Belhadef and Esbelin, *Periodicity of $p$-adic Expansion of Rational Number*
(`arXiv:2310.14869v1`, Sections 1 and 2).

For a prime $p$ and nonnegative integers $c, d \in \mathbb{N}$ with $\gcd(d, p) = 1$, the
algorithm produces integer remainders $\beta_i$ and base-$p$ digits $\alpha_i \in \{0, \dots,
p - 1\}$ via $\beta_0 = c$, $\alpha_i = \beta_i d^{-1} \bmod p$, and
$\beta_{i+1} = (\beta_i - \alpha_i d) / p$. We prove that these sequences satisfy the fundamental
truncation identity $c = d \sum_{n=0}^{i-1} \alpha_n p^n + \beta_i p^i$, converge unconditionally
to $c / d \in \mathbb{Q}_p$, uniquely coincide with the canonical base-$p$ digits of $c / d$, and
extend by shifting to non-integral rationals $c / (p^j d) \in \mathbb{Q}_p \setminus \mathbb{Z}_p$.

## Main declarations

- `Papers.arxiv_2310_14869.rat_iff_periodic_or_ultimately_periodic`: rationality in $\mathbb{Q}_p$
  is equivalent to purely periodic or eventually periodic canonical Laurent base-$p$ digits.
- `Papers.arxiv_2310_14869.ratRemainder`, `Papers.arxiv_2310_14869.ratDigit`,
  `Papers.arxiv_2310_14869.IsRatAlgorithmSeq`: the remainder sequence $(\beta_i)$, digit
  sequence $(\alpha_i)$, and defining recurrence predicate, together with their unfolding,
  uniqueness, divisibility, and periodicity-propagation API.
- `Papers.arxiv_2310_14869.eq_mul_sum_ratDigit_add_ratRemainder_mul_pow`,
  `Papers.arxiv_2310_14869.div_eq_sum_ratDigit_add_div_mul_pow`: integer and $p$-adic truncation
  identities relating $c / d$, partial digit sums, and the remainder $\beta_i$.
- `Papers.arxiv_2310_14869.norm_div_sub_sum_ratDigit_le`,
  `Papers.arxiv_2310_14869.hasSum_ratDigit_mul_pow`,
  `Papers.arxiv_2310_14869.tsum_ratDigit_mul_pow`,
  `Papers.arxiv_2310_14869.digit_div_eq_ratDigit`,
  `Papers.arxiv_2310_14869.digit_div_of_neg`,
  `Papers.arxiv_2310_14869.eq_ratDigit_and_isRatAlgorithmSeq_of_hasSum`,
  `Papers.arxiv_2310_14869.eq_ratDigit_and_isRatAlgorithmSeq_of_tsum`: convergence of
  $\sum_{i=0}^{\infty} \alpha_i p^i$ to $c / d$ and equivalence with the canonical $p$-adic digit
  expansion.
- `Papers.arxiv_2310_14869.hasSum_ratDigit_mul_zpow_div_pow_mul`,
  `Papers.arxiv_2310_14869.digit_div_pow_mul_eq_ratDigit`,
  `Papers.arxiv_2310_14869.digit_div_pow_mul_of_lt`,
  `Papers.arxiv_2310_14869.ratRemainder_succ_eq_scaled`: shifted Laurent expansion and scaled
  remainder recurrence for non-integral rationals $c / (p^j d)$.

## Source correspondence

- `main.tex`:
  - Section 1, Theorem 1.1 (lines 102–105): `rat_iff_periodic_or_ultimately_periodic`.
  - Section 2, Definition 2.1 (`\label{algo-hensel}`, eq. `\label{frac}`,
    lines 135–150): `ratRemainder`, `ratDigit`, `IsRatAlgorithmSeq`, `ratRemainder_zero`,
    `ratDigit_def`, `ratRemainder_succ`, `isRatAlgorithmSeq_iff`, `ratDigit_lt`,
    `ratDigit_cast_zmod`, `dvd_ratRemainder_sub_ratDigit_mul`, `mul_ratRemainder_succ`,
    `ratRemainder_eq_ratDigit_mul_add`, `isRatAlgorithmSeq_ratDigit_ratRemainder`,
    `isRatAlgorithmSeq_unique`, `ratDigit_zero_ne_zero`, `ratRemainder_add_eq_of_eq`,
    `ratDigit_add_eq_of_ratRemainder_eq`, `ratRemainder_periodic_of_eq`,
    `ratDigit_periodic_of_ratRemainder_eq`.
  - Section 2, Lemma 2.2 (`\label{coef-hens}`, lines 152–158):
    `norm_div_sub_sum_ratDigit_le`, `hasSum_ratDigit_mul_pow`, `tsum_ratDigit_mul_pow`,
    `digit_div_eq_ratDigit`, `digit_div_of_neg`, `eq_ratDigit_and_isRatAlgorithmSeq_of_hasSum`,
    `eq_ratDigit_and_isRatAlgorithmSeq_of_tsum`.
  - Section 2, Lemma 2.3 (`\label{dev-ratio}`, eq. `\label{relatio}`, lines 195–202):
    `eq_mul_sum_ratDigit_add_ratRemainder_mul_pow`, `div_eq_sum_ratDigit_add_div_mul_pow`.
  - Section 2, Remark 2.4 (lines 225–242): `hasSum_ratDigit_mul_zpow_div_pow_mul`,
    `digit_div_pow_mul_eq_ratDigit`, `digit_div_pow_mul_of_lt`, `ratRemainder_succ_eq_scaled`.

## Formalization Notes

None in Sections 1 and 2; see `Periodicity.lean` and `README.md#formalization-notes` for
discrepancies in Section 3 (Main Theorem 3.1 Case 2.2 and Example 3.2 Table 4).
-/

public section

namespace Papers.arxiv_2310_14869

open Padic

section Algorithm

/-! ### Rationality and periodicity of Laurent base-$p$ digits -/

/-- A $p$-adic number $x \in \mathbb{Q}_p$ lies in the image of $\mathbb{Q} \hookrightarrow
\mathbb{Q}_p$ if and only if its canonical Laurent base-$p$ digit sequence is purely periodic or
eventually periodic. -/
theorem rat_iff_periodic_or_ultimately_periodic {p : ℕ} [Fact p.Prime] (x : ℚ_[p]) :
    x ∈ Set.range (Rat.cast : ℚ → ℚ_[p]) ↔
      x.HasPurelyPeriodicDigits ∨ x.HasEventuallyPeriodicDigits :=
  mem_range_ratCast_iff_pure_or_eventually_periodic x

/-! ### Remainder and digit recurrences for $c / d$ -/

/-- The integer remainder sequence $(\beta_i)_{i \in \mathbb{N}}$ produced by the base-$p$ rational
expansion algorithm for $(c, d)$: $\beta_0 = c$ and
$\beta_{i+1} = (\beta_i - \alpha_i d) / p$ where $\alpha_i = (\beta_i d^{-1} \bmod p) \in
\{0, \dots, p - 1\}$. -/
@[expose] def ratRemainder (p c d : ℕ) : ℕ → ℤ
  | 0 => (c : ℤ)
  | i + 1 =>
    let b := ratRemainder p c d i
    let a := ((b : ZMod p) * (d : ZMod p)⁻¹).val
    (b - (a : ℤ) * (d : ℤ)) / (p : ℤ)

/-- The base-$p$ digit sequence $(\alpha_i)_{i \in \mathbb{N}}$ produced by the rational expansion
algorithm for $(c, d)$, defined by $\alpha_i = (\beta_i d^{-1} \bmod p)$. -/
@[expose] def ratDigit (p c d : ℕ) (i : ℕ) : ℕ :=
  ((ratRemainder p c d i : ZMod p) * (d : ZMod p)⁻¹).val

/-- Predicate asserting that sequences $(\alpha_i)_{i \in \mathbb{N}}$ and
$(\beta_i)_{i \in \mathbb{N}}$ satisfy the base-$p$ rational expansion algorithm recurrence for
$(c, d)$, including exact divisibility $p \mid \beta_i - \alpha_i d$ at every step. -/
def IsRatAlgorithmSeq (p c d : ℕ) (α : ℕ → ℕ) (β : ℕ → ℤ) : Prop :=
  β 0 = (c : ℤ) ∧
    (∀ i, α i = ((β i : ZMod p) * (d : ZMod p)⁻¹).val) ∧
    (∀ i, (p : ℤ) ∣ β i - (α i : ℤ) * (d : ℤ) ∧
      β (i + 1) = (β i - (α i : ℤ) * (d : ℤ)) / (p : ℤ))

/-- The initial remainder $\beta_0$ equals $c$. -/
@[simp, grind =]
theorem ratRemainder_zero (p c d : ℕ) : ratRemainder p c d 0 = (c : ℤ) := by rfl

/-- Definitional unfolding of `ratDigit`. -/
theorem ratDigit_def (p c d i : ℕ) :
    ratDigit p c d i = ((ratRemainder p c d i : ZMod p) * (d : ZMod p)⁻¹).val := by rfl

/-- Recursive step formula expressing $\beta_{i+1}$ in terms of $\beta_i$ and $\alpha_i$. -/
theorem ratRemainder_succ (p c d i : ℕ) :
    ratRemainder p c d (i + 1) =
      (ratRemainder p c d i - (ratDigit p c d i : ℤ) * (d : ℤ)) / (p : ℤ) := by rfl

/-- Unfolding characterization of `IsRatAlgorithmSeq`. -/
@[simp, grind =]
theorem isRatAlgorithmSeq_iff {p c d : ℕ} {α : ℕ → ℕ} {β : ℕ → ℤ} :
    IsRatAlgorithmSeq p c d α β ↔
      β 0 = (c : ℤ) ∧
        (∀ i, α i = ((β i : ZMod p) * (d : ZMod p)⁻¹).val) ∧
        (∀ i, (p : ℤ) ∣ β i - (α i : ℤ) * (d : ℤ) ∧
          β (i + 1) = (β i - (α i : ℤ) * (d : ℤ)) / (p : ℤ)) := by rfl

private lemma natCast_zmod_ne_zero {p a : ℕ} [hp : Fact p.Prime] (hap : Nat.Coprime a p) :
    (a : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ a := (ZMod.natCast_eq_zero_iff a p).mp h0
  have h1 : p ∣ 1 := by
    rw [← hap.gcd_eq_one]
    exact Nat.dvd_gcd hdvd dvd_rfl
  exact hp.out.not_dvd_one h1

private lemma natCast_padic_ne_zero {p a : ℕ} [hp : Fact p.Prime] (hap : Nat.Coprime a p) :
    (a : ℚ_[p]) ≠ 0 := by
  intro h0
  have ha0 : a = 0 := Nat.cast_eq_zero.mp h0
  subst ha0
  exact hp.out.ne_one (by simpa using hap)

private lemma norm_natCast_eq_one_of_coprime {p d : ℕ} [hp : Fact p.Prime]
    (hdp : Nat.Coprime d p) : ‖(d : ℚ_[p])‖ = 1 := by
  have hndvd : ¬ p ∣ d := fun hdvd ↦ by
    have h1 : p ∣ 1 := by
      rw [← hdp.gcd_eq_one]
      exact Nat.dvd_gcd hdvd dvd_rfl
    exact hp.out.not_dvd_one h1
  rw [Padic.norm_eq_zpow_neg_valuation (natCast_padic_ne_zero hdp)]
  have hval : (d : ℚ_[p]).valuation = 0 := by
    rw [Padic.valuation_natCast, multiplicity_eq_zero_of_not_dvd hndvd, Nat.cast_zero]
  rw [hval, neg_zero, zpow_zero]

private lemma summable_natCast_mul_pow {p : ℕ} [Fact p.Prime] (α : ℕ → ℕ) :
    Summable (fun i : ℕ ↦ (α i : ℚ_[p]) * (p : ℚ_[p]) ^ i) := by
  have hzp : Summable (fun i : ℕ ↦ (α i : ℤ_[p]) * (p : ℤ_[p]) ^ i) := by
    simpa only [mul_comm] using PadicInt.summable_pow_mul (fun i : ℕ ↦ (α i : ℤ_[p]))
  simpa [Function.comp_def] using
    hzp.map PadicInt.Coe.ringHom PadicInt.isOpenEmbedding_coe.continuous

/-- For prime $p$, every digit $\alpha_i$ produced by the rational expansion algorithm satisfies
$\alpha_i < p$. -/
theorem ratDigit_lt {p : ℕ} [hp : Fact p.Prime] (c d i : ℕ) : ratDigit p c d i < p := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  exact ZMod.val_lt _

/-- For prime $p$, casting $\alpha_i$ into $\mathbb{Z}/p\mathbb{Z}$ recovers
$\beta_i d^{-1} \bmod p$. -/
theorem ratDigit_cast_zmod {p : ℕ} [hp : Fact p.Prime] (c d i : ℕ) :
    (ratDigit p c d i : ZMod p) = (ratRemainder p c d i : ZMod p) * (d : ZMod p)⁻¹ := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  exact ZMod.natCast_zmod_val _

/-- For prime $p$ and $\gcd(d, p) = 1$, $p$ divides $\beta_i - \alpha_i d$ at every step $i$. -/
theorem dvd_ratRemainder_sub_ratDigit_mul {p : ℕ} [Fact p.Prime] {c d : ℕ}
    (hdp : Nat.Coprime d p) (i : ℕ) :
    (p : ℤ) ∣ ratRemainder p c d i - (ratDigit p c d i : ℤ) * (d : ℤ) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ratDigit_cast_zmod, mul_assoc, inv_mul_cancel₀ (natCast_zmod_ne_zero hdp), mul_one, sub_self]

/-- For prime $p$ and $\gcd(d, p) = 1$, multiplying the next remainder $\beta_{i+1}$ by $p$
recovers $\beta_i - \alpha_i d$ exactly. -/
theorem mul_ratRemainder_succ {p : ℕ} [Fact p.Prime] {c d : ℕ} (hdp : Nat.Coprime d p) (i : ℕ) :
    (p : ℤ) * ratRemainder p c d (i + 1) =
      ratRemainder p c d i - (ratDigit p c d i : ℤ) * (d : ℤ) := by
  rw [ratRemainder_succ]
  exact Int.mul_ediv_cancel' (dvd_ratRemainder_sub_ratDigit_mul hdp i)

/-- For prime $p$ and $\gcd(d, p) = 1$, every remainder decomposes as
$\beta_i = \alpha_i d + \beta_{i+1} p$. -/
theorem ratRemainder_eq_ratDigit_mul_add {p : ℕ} [Fact p.Prime] {c d : ℕ}
    (hdp : Nat.Coprime d p) (i : ℕ) :
    ratRemainder p c d i =
      (ratDigit p c d i : ℤ) * (d : ℤ) + ratRemainder p c d (i + 1) * (p : ℤ) := by
  have h := mul_ratRemainder_succ (c := c) hdp i
  linarith

/-- For prime $p$ and $\gcd(d, p) = 1$, the canonical sequences `ratDigit p c d` and
`ratRemainder p c d` satisfy `IsRatAlgorithmSeq p c d`. -/
theorem isRatAlgorithmSeq_ratDigit_ratRemainder {p : ℕ} [Fact p.Prime] {c d : ℕ}
    (hdp : Nat.Coprime d p) :
    IsRatAlgorithmSeq p c d (ratDigit p c d) (ratRemainder p c d) :=
  ⟨ratRemainder_zero p c d, fun _ ↦ rfl,
    fun i ↦ ⟨dvd_ratRemainder_sub_ratDigit_mul hdp i, ratRemainder_succ p c d i⟩⟩

/-- Any pair of sequences satisfying `IsRatAlgorithmSeq p c d` coincides uniquely with
`(ratDigit p c d, ratRemainder p c d)`. -/
theorem isRatAlgorithmSeq_unique {p c d : ℕ} {α : ℕ → ℕ} {β : ℕ → ℤ}
    (h : IsRatAlgorithmSeq p c d α β) :
    α = ratDigit p c d ∧ β = ratRemainder p c d := by
  have hβ : ∀ i, β i = ratRemainder p c d i := by
    intro i
    induction i with
    | zero => exact h.1
    | succ i ih =>
      rw [(h.2.2 i).2, h.2.1 i, ih, ratRemainder_succ, ratDigit_def]
  have hα : ∀ i, α i = ratDigit p c d i := fun i ↦ by
    rw [h.2.1 i, hβ i, ratDigit_def]
  exact ⟨funext hα, funext hβ⟩

/-- When $p$ is prime and both $c$ and $d$ are coprime to $p$, the initial digit $\alpha_0$ is
nonzero. -/
theorem ratDigit_zero_ne_zero {p : ℕ} [Fact p.Prime] {c d : ℕ}
    (hcp : Nat.Coprime c p) (hdp : Nat.Coprime d p) :
    ratDigit p c d 0 ≠ 0 := by
  intro h0
  have hz : (ratDigit p c d 0 : ZMod p) = 0 := by rw [h0, Nat.cast_zero]
  rw [ratDigit_cast_zmod, ratRemainder_zero, Int.cast_natCast] at hz
  exact mul_ne_zero (natCast_zmod_ne_zero hcp) (inv_ne_zero (natCast_zmod_ne_zero hdp)) hz

/-- Equality of remainders at indices $i$ and $j$ propagates forward by any shift
$k \in \mathbb{N}$: $\beta_{i + k} = \beta_{j + k}$. -/
theorem ratRemainder_add_eq_of_eq {p c d i j : ℕ}
    (h : ratRemainder p c d i = ratRemainder p c d j) (k : ℕ) :
    ratRemainder p c d (i + k) = ratRemainder p c d (j + k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc, ratRemainder_succ, ratRemainder_succ,
      ratDigit_def, ratDigit_def, ih]

/-- Equality of remainders at indices $i$ and $j$ forces equality of digits at all shifted
indices: $\alpha_{i + k} = \alpha_{j + k}$. -/
theorem ratDigit_add_eq_of_ratRemainder_eq {p c d i j : ℕ}
    (h : ratRemainder p c d i = ratRemainder p c d j) (k : ℕ) :
    ratDigit p c d (i + k) = ratDigit p c d (j + k) := by
  rw [ratDigit_def, ratDigit_def, ratRemainder_add_eq_of_eq h k]

/-- A repeated remainder $\beta_{i + T} = \beta_i$ makes the remainder sequence periodic with
period $T$ from index $i$ onward. -/
theorem ratRemainder_periodic_of_eq {p c d i T : ℕ}
    (h : ratRemainder p c d (i + T) = ratRemainder p c d i) :
    ∀ n ≥ i, ratRemainder p c d (n + T) = ratRemainder p c d n := by
  intro n hn
  have h1 : n = i + (n - i) := (Nat.add_sub_of_le hn).symm
  have h2 : n + T = i + T + (n - i) := by omega
  rw [h2, ratRemainder_add_eq_of_eq h (n - i), ← h1]

/-- A repeated remainder $\beta_{i + T} = \beta_i$ makes the digit sequence periodic with period
$T$ from index $i$ onward. -/
theorem ratDigit_periodic_of_ratRemainder_eq {p c d i T : ℕ}
    (h : ratRemainder p c d (i + T) = ratRemainder p c d i) :
    ∀ n ≥ i, ratDigit p c d (n + T) = ratDigit p c d n := by
  intro n hn
  rw [ratDigit_def, ratDigit_def, ratRemainder_periodic_of_eq h n hn]

/-! ### Truncation identities -/

/-- For prime $p$, $\gcd(d, p) = 1$, and every $i \in \mathbb{N}$, the algorithm satisfies the
integer truncation identity $c = d \sum_{n=0}^{i-1} \alpha_n p^n + \beta_i p^i$. -/
theorem eq_mul_sum_ratDigit_add_ratRemainder_mul_pow {p : ℕ} [Fact p.Prime] {c d : ℕ}
    (hdp : Nat.Coprime d p) (i : ℕ) :
    (c : ℤ) =
      (d : ℤ) * (∑ n ∈ Finset.range i, (ratDigit p c d n : ℤ) * (p : ℤ) ^ n) +
        ratRemainder p c d i * (p : ℤ) ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ, pow_succ]
    calc (c : ℤ)
        = (d : ℤ) * (∑ n ∈ Finset.range i, (ratDigit p c d n : ℤ) * (p : ℤ) ^ n) +
            ratRemainder p c d i * (p : ℤ) ^ i := ih
      _ = (d : ℤ) * (∑ n ∈ Finset.range i, (ratDigit p c d n : ℤ) * (p : ℤ) ^ n) +
            ((ratDigit p c d i : ℤ) * (d : ℤ) + ratRemainder p c d (i + 1) * (p : ℤ)) *
              (p : ℤ) ^ i := by rw [← ratRemainder_eq_ratDigit_mul_add hdp i]
      _ = (d : ℤ) *
            ((∑ n ∈ Finset.range i, (ratDigit p c d n : ℤ) * (p : ℤ) ^ n) +
              (ratDigit p c d i : ℤ) * (p : ℤ) ^ i) +
            ratRemainder p c d (i + 1) * ((p : ℤ) ^ i * (p : ℤ)) := by ring

/-- For prime $p$, $\gcd(d, p) = 1$, and every $n \in \mathbb{N}$, the quotient $c / d \in
\mathbb{Q}_p$ splits into the $(n + 1)$-term partial sum plus $(\beta_{n+1} / d)\,p^{n+1}$. -/
theorem div_eq_sum_ratDigit_add_div_mul_pow {p : ℕ} [Fact p.Prime] {c d : ℕ}
    (hdp : Nat.Coprime d p) (n : ℕ) :
    (c : ℚ_[p]) / (d : ℚ_[p]) =
      (∑ i ∈ Finset.range (n + 1), (ratDigit p c d i : ℚ_[p]) * (p : ℚ_[p]) ^ i) +
        (ratRemainder p c d (n + 1) : ℚ_[p]) / (d : ℚ_[p]) * (p : ℚ_[p]) ^ (n + 1) := by
  have hd : (d : ℚ_[p]) ≠ 0 := natCast_padic_ne_zero hdp
  have hcast : (c : ℚ_[p]) =
      (d : ℚ_[p]) * (∑ i ∈ Finset.range (n + 1), (ratDigit p c d i : ℚ_[p]) * (p : ℚ_[p]) ^ i) +
        (ratRemainder p c d (n + 1) : ℚ_[p]) * (p : ℚ_[p]) ^ (n + 1) := by
    have hz := congrArg (Int.cast : ℤ → ℚ_[p])
      (eq_mul_sum_ratDigit_add_ratRemainder_mul_pow (c := c) hdp (n + 1))
    simpa [Int.cast_sum] using hz
  rw [div_eq_iff hd]
  calc (c : ℚ_[p])
      = (d : ℚ_[p]) *
          (∑ i ∈ Finset.range (n + 1), (ratDigit p c d i : ℚ_[p]) * (p : ℚ_[p]) ^ i) +
          (ratRemainder p c d (n + 1) : ℚ_[p]) * (p : ℚ_[p]) ^ (n + 1) := hcast
    _ = ((∑ i ∈ Finset.range (n + 1), (ratDigit p c d i : ℚ_[p]) * (p : ℚ_[p]) ^ i) +
          (ratRemainder p c d (n + 1) : ℚ_[p]) / (d : ℚ_[p]) * (p : ℚ_[p]) ^ (n + 1)) *
          (d : ℚ_[p]) := by field_simp

/-! ### Convergence and identification with canonical $p$-adic digits -/

/-- For prime $p$, $\gcd(d, p) = 1$, and every $n \in \mathbb{N}$, the partial sum of the first
$n + 1$ terms approximates $c / d \in \mathbb{Q}_p$ within $p^{-(n+1)}$. -/
theorem norm_div_sub_sum_ratDigit_le {p : ℕ} [Fact p.Prime] {c d : ℕ}
    (hdp : Nat.Coprime d p) (n : ℕ) :
    ‖(c : ℚ_[p]) / (d : ℚ_[p]) -
        ∑ i ∈ Finset.range (n + 1), (ratDigit p c d i : ℚ_[p]) * (p : ℚ_[p]) ^ i‖ ≤
      1 / (p : ℝ) ^ (n + 1) := by
  have hsub : (c : ℚ_[p]) / (d : ℚ_[p]) -
      ∑ i ∈ Finset.range (n + 1), (ratDigit p c d i : ℚ_[p]) * (p : ℚ_[p]) ^ i =
      (ratRemainder p c d (n + 1) : ℚ_[p]) / (d : ℚ_[p]) * (p : ℚ_[p]) ^ (n + 1) :=
    sub_eq_of_eq_add' (div_eq_sum_ratDigit_add_div_mul_pow hdp n)
  rw [hsub, norm_mul, norm_div, norm_natCast_eq_one_of_coprime hdp, div_one, norm_pow,
    Padic.norm_p, inv_pow, ← one_div]
  exact mul_le_of_le_one_left (by positivity) (Padic.norm_int_le_one _)

/-- For prime $p$ and $\gcd(d, p) = 1$, the digit series $\sum_{i=0}^{\infty} \alpha_i p^i$
converges unconditionally in $\mathbb{Q}_p$ to $c / d$. -/
theorem hasSum_ratDigit_mul_pow {p : ℕ} [hp : Fact p.Prime] {c d : ℕ}
    (hdp : Nat.Coprime d p) :
    HasSum (fun i : ℕ ↦ (ratDigit p c d i : ℚ_[p]) * (p : ℚ_[p]) ^ i)
      ((c : ℚ_[p]) / (d : ℚ_[p])) := by
  have hsumm : Summable (fun i : ℕ ↦ (ratDigit p c d i : ℚ_[p]) * (p : ℚ_[p]) ^ i) :=
    summable_natCast_mul_pow (ratDigit p c d)
  have ht1 : Filter.Tendsto
      (fun n : ℕ ↦ ∑ i ∈ Finset.range (n + 1), (ratDigit p c d i : ℚ_[p]) * (p : ℚ_[p]) ^ i)
      Filter.atTop (nhds (∑' i : ℕ, (ratDigit p c d i : ℚ_[p]) * (p : ℚ_[p]) ^ i)) :=
    hsumm.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
  have ht2 : Filter.Tendsto
      (fun n : ℕ ↦ ∑ i ∈ Finset.range (n + 1), (ratDigit p c d i : ℚ_[p]) * (p : ℚ_[p]) ^ i)
      Filter.atTop (nhds ((c : ℚ_[p]) / (d : ℚ_[p]))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hp1 : (1 : ℝ) < (p : ℝ) := Nat.one_lt_cast.mpr hp.out.one_lt
    have hinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
    have hpow0 : Filter.Tendsto (fun n : ℕ ↦ ((p : ℝ)⁻¹) ^ (n + 1)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hinv_lt).comp
        (Filter.tendsto_add_atTop_nat 1)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hpow0) ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    have hle := norm_div_sub_sum_ratDigit_le (c := c) hdp n
    have hlt : 1 / (p : ℝ) ^ (n + 1) < ε := by
      have hdist := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), inv_pow, ← one_div] at hdist
      exact hdist
    exact hle.trans_lt hlt
  have heq : (∑' i : ℕ, (ratDigit p c d i : ℚ_[p]) * (p : ℚ_[p]) ^ i) =
      (c : ℚ_[p]) / (d : ℚ_[p]) := tendsto_nhds_unique ht1 ht2
  exact heq ▸ hsumm.hasSum

/-- Topological sum evaluation $\sum_{i=0}^{\infty} \alpha_i p^i = c / d$ in $\mathbb{Q}_p$ for
prime $p$ and $\gcd(d, p) = 1$. -/
theorem tsum_ratDigit_mul_pow {p : ℕ} [Fact p.Prime] {c d : ℕ} (hdp : Nat.Coprime d p) :
    (∑' i : ℕ, (ratDigit p c d i : ℚ_[p]) * (p : ℚ_[p]) ^ i) = (c : ℚ_[p]) / (d : ℚ_[p]) :=
  (hasSum_ratDigit_mul_pow hdp).tsum_eq

private lemma digit_div_spec {p : ℕ} [Fact p.Prime] {c d : ℕ} (hdp : Nat.Coprime d p) :
    (∀ n < (0 : ℤ), ((c : ℚ_[p]) / (d : ℚ_[p])).digit n = 0) ∧
      (∀ i : ℕ, ((c : ℚ_[p]) / (d : ℚ_[p])).digit (i : ℤ) = ratDigit p c d i) := by
  have hsum : HasSum (fun k : ℕ ↦ (ratDigit p c d k : ℚ_[p]) * (p : ℚ_[p]) ^ ((0 : ℤ) + (k : ℤ)))
      ((c : ℚ_[p]) / (d : ℚ_[p])) := by
    refine (hasSum_ratDigit_mul_pow hdp).congr_fun fun k ↦ ?_
    rw [zero_add, zpow_natCast]
  simpa only [zero_add] using digit_eq_of_hasSum_from (ratDigit_lt c d) hsum

/-- For prime $p$ and $\gcd(d, p) = 1$, every nonnegative-indexed canonical Laurent base-$p$ digit
of $c / d \in \mathbb{Q}_p$ equals `ratDigit p c d i`. -/
theorem digit_div_eq_ratDigit {p : ℕ} [Fact p.Prime] {c d : ℕ} (hdp : Nat.Coprime d p) (i : ℕ) :
    ((c : ℚ_[p]) / (d : ℚ_[p])).digit i = ratDigit p c d i :=
  (digit_div_spec hdp).2 i

/-- For prime $p$ and $\gcd(d, p) = 1$, every negative-indexed canonical Laurent base-$p$ digit
of $c / d \in \mathbb{Q}_p$ vanishes. -/
theorem digit_div_of_neg {p : ℕ} [Fact p.Prime] {c d : ℕ} (hdp : Nat.Coprime d p)
    {n : ℤ} (hn : n < 0) :
    ((c : ℚ_[p]) / (d : ℚ_[p])).digit n = 0 :=
  (digit_div_spec hdp).1 n hn

/-- Conversely, for prime $p$ and $\gcd(d, p) = 1$, any digit sequence $\alpha : \mathbb{N} \to
\{0, \dots, p - 1\}$ whose base-$p$ series has sum $c / d$ in $\mathbb{Q}_p$ coincides with
`ratDigit p c d` and satisfies the rational expansion algorithm recurrence with
`ratRemainder p c d`. -/
theorem eq_ratDigit_and_isRatAlgorithmSeq_of_hasSum {p : ℕ} [Fact p.Prime] {c d : ℕ}
    (hdp : Nat.Coprime d p) {α : ℕ → ℕ} (hα : ∀ i, α i < p)
    (hsum : HasSum (fun i : ℕ ↦ (α i : ℚ_[p]) * (p : ℚ_[p]) ^ i) ((c : ℚ_[p]) / (d : ℚ_[p]))) :
    α = ratDigit p c d ∧ IsRatAlgorithmSeq p c d α (ratRemainder p c d) := by
  have hsum0 : HasSum (fun k : ℕ ↦ (α k : ℚ_[p]) * (p : ℚ_[p]) ^ ((0 : ℤ) + (k : ℤ)))
      ((c : ℚ_[p]) / (d : ℚ_[p])) := by
    refine hsum.congr_fun fun k ↦ ?_
    rw [zero_add, zpow_natCast]
  have hdig := (digit_eq_of_hasSum_from hα hsum0).2
  have hαeq : α = ratDigit p c d := by
    funext i
    have hi := hdig i
    rw [zero_add, digit_div_eq_ratDigit hdp i] at hi
    exact hi.symm
  exact ⟨hαeq, hαeq ▸ isRatAlgorithmSeq_ratDigit_ratRemainder hdp⟩

/-- Topological-sum form of uniqueness: for prime $p$ and $\gcd(d, p) = 1$, if
$\alpha_i < p$ for all $i$ and $\sum_{i=0}^{\infty} \alpha_i p^i = c / d$ in $\mathbb{Q}_p$, then
$\alpha = \mathrm{ratDigit}\,p\,c\,d$ and $(\alpha, \mathrm{ratRemainder}\,p\,c\,d)$ satisfies the
rational expansion algorithm recurrence. -/
theorem eq_ratDigit_and_isRatAlgorithmSeq_of_tsum {p : ℕ} [Fact p.Prime] {c d : ℕ}
    (hdp : Nat.Coprime d p) {α : ℕ → ℕ} (hα : ∀ i, α i < p)
    (htsum : (∑' i : ℕ, (α i : ℚ_[p]) * (p : ℚ_[p]) ^ i) = (c : ℚ_[p]) / (d : ℚ_[p])) :
    α = ratDigit p c d ∧ IsRatAlgorithmSeq p c d α (ratRemainder p c d) :=
  eq_ratDigit_and_isRatAlgorithmSeq_of_hasSum hdp hα (htsum ▸ (summable_natCast_mul_pow α).hasSum)

/-! ### Shifted Laurent expansion for non-integral rationals $c / (p^j d)$ -/

private lemma div_pow_mul_eq_div_div_pow {p c d : ℕ} [Fact p.Prime] (j : ℕ) :
    (c : ℚ_[p]) / ((p ^ j * d : ℕ) : ℚ_[p]) =
      ((c : ℚ_[p]) / (d : ℚ_[p])) / (p : ℚ_[p]) ^ j := by
  push_cast
  rw [div_div, mul_comm ((d : ℚ_[p])) ((p : ℚ_[p]) ^ j)]

/-- For prime $p$, $\gcd(d, p) = 1$, and $j \in \mathbb{N}$, shifting the base-$p$ series of
$c / d$ by $p^{-j}$ gives an unconditional Laurent expansion
$\sum_{k=0}^{\infty} \alpha_k p^{k - j} = c / (p^j d)$ in $\mathbb{Q}_p$. -/
theorem hasSum_ratDigit_mul_zpow_div_pow_mul {p : ℕ} [hp : Fact p.Prime] {c d : ℕ}
    (hdp : Nat.Coprime d p) (j : ℕ) :
    HasSum (fun k : ℕ ↦ (ratDigit p c d k : ℚ_[p]) * (p : ℚ_[p]) ^ ((k : ℤ) - (j : ℤ)))
      ((c : ℚ_[p]) / ((p ^ j * d : ℕ) : ℚ_[p])) := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hmul := (hasSum_ratDigit_mul_pow (c := c) hdp).mul_right ((p : ℚ_[p]) ^ (-(j : ℤ)))
  have htarget : ((c : ℚ_[p]) / (d : ℚ_[p])) * (p : ℚ_[p]) ^ (-(j : ℤ)) =
      (c : ℚ_[p]) / ((p ^ j * d : ℕ) : ℚ_[p]) := by
    rw [div_pow_mul_eq_div_div_pow, zpow_neg, zpow_natCast, ← div_eq_mul_inv]
  rw [htarget] at hmul
  refine hmul.congr_fun fun k ↦ ?_
  rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ hp0, ← sub_eq_add_neg]

/-- For prime $p$, $\gcd(d, p) = 1$, and $j, k \in \mathbb{N}$, the $(k - j)$-th canonical Laurent
base-$p$ digit of $c / (p^j d) \in \mathbb{Q}_p$ equals `ratDigit p c d k`. -/
theorem digit_div_pow_mul_eq_ratDigit {p : ℕ} [Fact p.Prime] {c d : ℕ}
    (hdp : Nat.Coprime d p) (j k : ℕ) :
    ((c : ℚ_[p]) / ((p ^ j * d : ℕ) : ℚ_[p])).digit ((k : ℤ) - (j : ℤ)) =
      ratDigit p c d k := by
  rw [div_pow_mul_eq_div_div_pow, digit_div_pow, digit_div_eq_ratDigit hdp k]

/-- For prime $p$, $\gcd(d, p) = 1$, and $j \in \mathbb{N}$, every canonical Laurent base-$p$ digit
of $c / (p^j d) \in \mathbb{Q}_p$ at index $n < -j$ vanishes. -/
theorem digit_div_pow_mul_of_lt {p : ℕ} [Fact p.Prime] {c d : ℕ} (hdp : Nat.Coprime d p)
    (j : ℕ) {n : ℤ} (hn : n < -(j : ℤ)) :
    ((c : ℚ_[p]) / ((p ^ j * d : ℕ) : ℚ_[p])).digit n = 0 := by
  have hrew : (c : ℚ_[p]) / ((p ^ j * d : ℕ) : ℚ_[p]) =
      ((c : ℚ_[p]) / (d : ℚ_[p])) * (p : ℚ_[p]) ^ (-(j : ℤ)) := by
    rw [div_pow_mul_eq_div_div_pow, div_eq_mul_inv, zpow_neg, zpow_natCast]
  rw [hrew, digit_mul_zpow_sub]
  exact digit_div_of_neg hdp (by omega)

/-- For prime $p$, $\gcd(d, p) = 1$, and $j, i \in \mathbb{N}$, scaling the denominator by $p^j$
preserves the remainder recurrence in the form
$\beta_{i+1} = (\beta_i p^j - \alpha_i (p^j d)) / p^{j+1}$ with exact divisibility by
$p^{j+1}$. -/
theorem ratRemainder_succ_eq_scaled {p : ℕ} [hp : Fact p.Prime] {c d : ℕ}
    (hdp : Nat.Coprime d p) (j i : ℕ) :
    (p : ℤ) ^ (j + 1) ∣
        ratRemainder p c d i * (p : ℤ) ^ j - (ratDigit p c d i : ℤ) * ((p ^ j * d : ℕ) : ℤ) ∧
      ratRemainder p c d (i + 1) =
        (ratRemainder p c d i * (p : ℤ) ^ j - (ratDigit p c d i : ℤ) * ((p ^ j * d : ℕ) : ℤ)) /
          (p : ℤ) ^ (j + 1) := by
  have hnum :
      ratRemainder p c d i * (p : ℤ) ^ j - (ratDigit p c d i : ℤ) * ((p ^ j * d : ℕ) : ℤ) =
        (p : ℤ) ^ (j + 1) * ratRemainder p c d (i + 1) := by
    rw [ratRemainder_eq_ratDigit_mul_add hdp i]
    push_cast
    ring
  have hpj : (p : ℤ) ^ (j + 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  refine ⟨⟨ratRemainder p c d (i + 1), hnum⟩, ?_⟩
  rw [hnum, Int.mul_ediv_cancel_left _ hpj]

end Algorithm

end Papers.arxiv_2310_14869

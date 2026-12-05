module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail Laraiedh, Sergei Silvestrov,
   "Averaging operators on $q$-deformed Witt and $q$-deformed $W(2,2)$ algebras",
   arXiv:2304.00662 (v1), https://arxiv.org/abs/2304.00662, DOI:
   https://doi.org/10.1080/00927872.2025.2460101. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Algebra.CharZero.Defs
public import TauCeti.QuantumGroups.QuantumInteger.Basic

import Mathlib.Tactic

/-!
# Asymmetric and Symmetric $q$-Numbers

This module develops the asymmetric $q$-numbers $\{n\}_q$ (`QDeformedWitt.qBrace`) and the
symmetric $q$-numbers $[n]_q$ (`QDeformedWitt.qBracket`) over an arbitrary field $K$ at integer
indices $n \in \mathbb{Z}$, providing the scalar foundation for the $q$-deformed Witt Hom-Lie
algebra $\mathcal{V}^q$ and the $q$-deformed $W(2, 2)$ Hom-Lie algebra $\mathcal{W}^q$.

For $q \neq \pm 1$, `QDeformedWitt.qBracket q n` agrees directly with `TauCeti.quantumInteger q n`
(`QDeformedWitt.qBracket_eq_quantumInteger`), while extending $[n]_q$ to the specializations
$q = 1$ ($[n]_1 = n$) and $q = -1$ ($[n]_{-1} = (-1)^{n - 1} n$). Moreover, for every nonzero
$q \in K$, both families are linked uniformly across all parameter regimes ($q = 1$, $q = -1$, and
$q \neq \pm 1$) by $[n]_q = q^{1 - n} \{n\}_{q^2}$ (`QDeformedWitt.qBracket_eq_zpow_mul_qBrace_sq`).

## Main declarations

- `QDeformedWitt.qBrace`, `QDeformedWitt.qBrace_def`, `QDeformedWitt.qBrace_one`,
  `QDeformedWitt.qBrace_of_ne_one`, `QDeformedWitt.one_sub_mul_qBrace`,
  `QDeformedWitt.qBrace_zero`, `QDeformedWitt.qBrace_one_index`,
  `QDeformedWitt.qBrace_add_one`, `QDeformedWitt.qBrace_add_one_eq_one_add_mul`,
  `QDeformedWitt.qBrace_add`, `QDeformedWitt.qBrace_neg`, `QDeformedWitt.zpow_mul_qBrace_neg`,
  `QDeformedWitt.qBrace_sub`, `QDeformedWitt.qBrace_sub_qBrace`,
  `QDeformedWitt.qBrace_sub_qBrace_eq`: definition and algebraic identities for $\{n\}_q$.
- `QDeformedWitt.qBrace_eq_zero_iff`, `QDeformedWitt.qBrace_one_eq_zero_iff`,
  `QDeformedWitt.qBrace_eq_zero_iff_all`, `QDeformedWitt.qBrace_eq_iff`,
  `QDeformedWitt.qBrace_one_eq_iff`, `QDeformedWitt.qBrace_add_of_zpow_eq_one`,
  `QDeformedWitt.qBrace_sub_of_zpow_eq_one`, `QDeformedWitt.qBrace_homJacobi_sum`: vanishing,
  equality, root-of-unity periodicity, and cyclic Hom-Jacobi identities for $\{n\}_q$.
- `QDeformedWitt.qBracket`, `QDeformedWitt.qBracket_def`, `QDeformedWitt.qBracket_one_param`,
  `QDeformedWitt.qBracket_neg_one_param`, `QDeformedWitt.qBracket_eq_quantumInteger`,
  `QDeformedWitt.qBracket_eq_zpow_mul_qBrace_sq`, `QDeformedWitt.qBracket_zero`,
  `QDeformedWitt.qBracket_one_index`, `QDeformedWitt.qBracket_neg`,
  `QDeformedWitt.qBracket_inv`, `QDeformedWitt.qBracket_add`,
  `QDeformedWitt.qBracket_add_right`, `QDeformedWitt.qBracket_sub`,
  `QDeformedWitt.qBracket_sub_left`, `QDeformedWitt.qBracket_two_mul`,
  `QDeformedWitt.qBracket_add_one`: definition, `TauCeti.quantumInteger` bridge, and algebraic
  recurrences for $[n]_q$.
- `QDeformedWitt.qBracket_eq_zero_iff`, `QDeformedWitt.qBracket_one_eq_zero_iff`,
  `QDeformedWitt.qBracket_neg_one_eq_zero_iff`,
  `QDeformedWitt.qBracket_eq_zero_iff_of_eq_one_or_neg_one`,
  `QDeformedWitt.qBracket_eq_zero_iff_all`, `QDeformedWitt.qBracket_add_of_zpow_eq_one`,
  `QDeformedWitt.qBracket_sub_of_zpow_eq_one`, `QDeformedWitt.qBracket_neg_one_shift`,
  `QDeformedWitt.qBracket_neg_one_add_two_mul`, `QDeformedWitt.qBracket_homJacobi_sum`: vanishing
  characterizations across $q \neq \pm 1$ and $q = \pm 1$, root-of-unity periodicity, even-shift
  sign factorization at $q = -1$, and cyclic Hom-Jacobi cancellation for $[n]_q$.
- `QDeformedWitt.map_qBrace`, `QDeformedWitt.map_qBracket`: field-homomorphism preservation for
  $\{n\}_q$ and $[n]_q$.

## Source correspondence

- Paper: Ismail Laraiedh and Sergei Silvestrov, *Averaging operators on $q$-deformed Witt and
  $q$-deformed $W(2,2)$ algebras*, `arXiv:2304.00662v1`
  (`main.tex`).
- Example `\label{ex1}` (lines 399–415): `QDeformedWitt.qBrace`, `QDeformedWitt.qBrace_def`,
  `QDeformedWitt.qBrace_one`, `QDeformedWitt.qBrace_of_ne_one`, `QDeformedWitt.qBrace_add_one`,
  `QDeformedWitt.qBrace_add_one_eq_one_add_mul`, `QDeformedWitt.qBrace_add`,
  `QDeformedWitt.qBrace_neg`, `QDeformedWitt.zpow_mul_qBrace_neg`, `QDeformedWitt.qBrace_sub`,
  `QDeformedWitt.qBrace_sub_qBrace_eq`, `QDeformedWitt.qBrace_eq_zero_iff`,
  `QDeformedWitt.qBrace_one_eq_zero_iff`, `QDeformedWitt.qBrace_eq_iff`,
  `QDeformedWitt.qBrace_one_eq_iff`, `QDeformedWitt.qBrace_homJacobi_sum`.
- Example `\label{ex2}` (lines 436–461): `QDeformedWitt.qBracket`, `QDeformedWitt.qBracket_def`,
  `QDeformedWitt.qBracket_one_param`, `QDeformedWitt.qBracket_neg_one_param`,
  `QDeformedWitt.qBracket_eq_quantumInteger`, `QDeformedWitt.qBracket_neg`,
  `QDeformedWitt.qBracket_inv`, `QDeformedWitt.qBracket_add`, `QDeformedWitt.qBracket_add_right`,
  `QDeformedWitt.qBracket_sub_left`, `QDeformedWitt.qBracket_eq_zero_iff`,
  `QDeformedWitt.qBracket_eq_zero_iff_of_eq_one_or_neg_one`,
  `QDeformedWitt.zpow_two_mul_eq_one_of_qBracket_eq_zero`,
  `QDeformedWitt.qBracket_neg_one_shift`, `QDeformedWitt.qBracket_homJacobi_sum`.

- Note on Example `\label{ex1}` (line 413): the summary property $\{m\} = 0 \Leftrightarrow q^m = 1$
  requires $q \neq 1$ for the reverse implication: at $q = 1$ over a field of characteristic zero,
  $1^m = 1$ holds for every $m \in \mathbb{Z}$ whereas $\{m\} = m$ vanishes only at $m = 0$
  (`QDeformedWitt.qBrace_one_eq_zero_iff`, `QDeformedWitt.qBrace_one_two_ne_zero`; compare Example
  `\label{ex2}` lines 455–460, where the analogous $q \neq \pm 1$ guard is stated explicitly for
  $[n]_q$, and Proposition `\label{propWitt}`, which assumes $q \neq 1$ explicitly).
-/

public section

namespace Papers.arxiv_2304_00662

namespace QDeformedWitt

section Field

variable {K : Type*} [Field K]

/-! ### Asymmetric $q$-numbers $\{n\}_q$ -/

/-- The asymmetric $q$-number $\{n\}_q$ for $q \in K$ and $n \in \mathbb{Z}$, equal to $(n : K)$ at
$q = 1$ and $(1 - q^n) / (1 - q)$ for $q \neq 1$. -/
noncomputable def qBrace (q : K) (n : ℤ) : K :=
  @ite _ (q = 1) (Classical.propDecidable _) (n : K) ((1 - q ^ n) / (1 - q))

/-- Defining conditional formula for `qBrace`. -/
theorem qBrace_def (q : K) (n : ℤ) :
    qBrace q n = @ite _ (q = 1) (Classical.propDecidable _) (n : K) ((1 - q ^ n) / (1 - q)) := by
  rw [qBrace]

/-- At $q = 1$, the asymmetric $q$-number $\{n\}_1$ is the integer cast $(n : K)$. -/
@[simp, grind =]
theorem qBrace_one (n : ℤ) : qBrace (1 : K) n = (n : K) := by
  simp [qBrace]

/-- For $q \neq 1$, $\{n\}_q = (1 - q^n) / (1 - q)$. -/
theorem qBrace_of_ne_one {q : K} (hq : q ≠ 1) (n : ℤ) :
    qBrace q n = (1 - q ^ n) / (1 - q) := by
  simp [qBrace, hq]

/-- Denominator-free identity $(1 - q) \{n\}_q = 1 - q^n$, valid for all $q \in K$ and
$n \in \mathbb{Z}$. -/
theorem one_sub_mul_qBrace (q : K) (n : ℤ) :
    (1 - q) * qBrace q n = 1 - q ^ n := by
  by_cases hq : q = 1
  · subst hq
    simp
  · have hsub : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
    rw [qBrace_of_ne_one hq, mul_div_cancel₀ _ hsub]

/-- Right-multiplied denominator-free identity $\{n\}_q (1 - q) = 1 - q^n$. -/
theorem qBrace_mul_one_sub (q : K) (n : ℤ) :
    qBrace q n * (1 - q) = 1 - q ^ n := by
  rw [mul_comm, one_sub_mul_qBrace]

/-- For every nonzero scalar `q : K`, `qBrace q n` coincides with `QAnalogue.signedQInt` at unit
`Units.mk0 q hq`. -/
theorem qBrace_eq_signedQInt {q : K} (hq : q ≠ 0) (n : ℤ) :
    qBrace q n = QAnalogue.signedQInt (Units.mk0 q hq) n := by
  by_cases hq1 : q = 1
  · subst hq1
    have hu : Units.mk0 (1 : K) hq = 1 := Units.ext rfl
    rw [qBrace_one, hu, QAnalogue.signedQInt_one_left]
  · have hsub : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
    have hmul := QAnalogue.one_sub_mul_signedQInt (Units.mk0 q hq) n
    have hpow : ((Units.mk0 q hq ^ n : Kˣ) : K) = q ^ n := by simp
    rw [Units.val_mk0, hpow] at hmul
    exact mul_left_cancel₀ hsub ((one_sub_mul_qBrace q n).trans hmul.symm)

@[simp, grind =]
theorem qBrace_zero (q : K) : qBrace q 0 = 0 := by
  by_cases hq : q = 1
  · subst hq
    simp
  · simp [qBrace_of_ne_one hq]

@[simp, grind =]
theorem qBrace_one_index (q : K) : qBrace q 1 = 1 := by
  by_cases hq : q = 1
  · subst hq
    simp
  · have hsub : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
    rw [qBrace_of_ne_one hq, zpow_one, div_self hsub]

/-- For $q \neq 0$, $\{-1\}_q = -q^{-1}$. -/
theorem qBrace_neg_one_index {q : K} (hq : q ≠ 0) : qBrace q (-1) = -q⁻¹ := by
  by_cases hq1 : q = 1
  · subst hq1
    simp
  · have hsub : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
    rw [qBrace_of_ne_one hq1, zpow_neg_one, div_eq_iff hsub]
    field_simp [hq]
    ring

/-- For every $q \in K$, $\{2\}_q = 1 + q$. -/
theorem qBrace_two_index (q : K) : qBrace q 2 = 1 + q := by
  by_cases hq : q = 1
  · subst hq
    norm_num
  · have hsub : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
    rw [qBrace_of_ne_one hq, zpow_two, div_eq_iff hsub]
    ring

/-- Addition law $\{m + n\}_q = \{m\}_q + q^m \{n\}_q$ for $q \neq 0$. -/
theorem qBrace_add {q : K} (hq : q ≠ 0) (m n : ℤ) :
    qBrace q (m + n) = qBrace q m + q ^ m * qBrace q n := by
  by_cases hq1 : q = 1
  · subst hq1
    simp [Int.cast_add]
  · have hsub : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
    rw [qBrace_of_ne_one hq1, qBrace_of_ne_one hq1, qBrace_of_ne_one hq1, zpow_add₀ hq,
      div_eq_iff hsub]
    field_simp [hsub]
    ring

/-- Step recurrence $\{m + 1\}_q = \{m\}_q + q^m$ for $q \neq 0$. -/
theorem qBrace_add_one {q : K} (hq : q ≠ 0) (m : ℤ) :
    qBrace q (m + 1) = qBrace q m + q ^ m := by
  rw [qBrace_add hq m 1, qBrace_one_index, mul_one]

/-- Multiplicative step recurrence $\{m + 1\}_q = 1 + q \{m\}_q$ for $q \neq 0$. -/
theorem qBrace_add_one_eq_one_add_mul {q : K} (hq : q ≠ 0) (m : ℤ) :
    qBrace q (m + 1) = 1 + q * qBrace q m := by
  rw [add_comm m 1, qBrace_add hq 1 m, qBrace_one_index, zpow_one]

/-- Scaled negation identity $q^m \{-m\}_q = -\{m\}_q$ for $q \neq 0$. -/
theorem zpow_mul_qBrace_neg {q : K} (hq : q ≠ 0) (m : ℤ) :
    q ^ m * qBrace q (-m) = -qBrace q m := by
  have h := qBrace_add hq m (-m)
  rw [add_neg_cancel, qBrace_zero] at h
  linear_combination -h

/-- Negation identity $\{-m\}_q = -q^{-m} \{m\}_q$ for $q \neq 0$. -/
theorem qBrace_neg {q : K} (hq : q ≠ 0) (m : ℤ) :
    qBrace q (-m) = -q ^ (-m) * qBrace q m := by
  have h : q ^ (-m) * (q ^ m * qBrace q (-m)) = q ^ (-m) * (-qBrace q m) :=
    congrArg (q ^ (-m) * ·) (zpow_mul_qBrace_neg hq m)
  rw [← mul_assoc, ← zpow_add₀ hq, neg_add_cancel, zpow_zero, one_mul] at h
  linear_combination h

/-- Subtraction law $\{m - n\}_q = \{m\}_q - q^{m - n} \{n\}_q$ for $q \neq 0$. -/
theorem qBrace_sub {q : K} (hq : q ≠ 0) (m n : ℤ) :
    qBrace q (m - n) = qBrace q m - q ^ (m - n) * qBrace q n := by
  rw [sub_eq_add_neg, qBrace_add hq m (-n), qBrace_neg hq n]
  have hexp : q ^ m * (-q ^ (-n) * qBrace q n) = -(q ^ (m + -n) * qBrace q n) := by
    rw [zpow_add₀ hq]
    ring
  rw [hexp, ← sub_eq_add_neg]

/-- Difference factorization $\{m\}_q - \{n\}_q = q^n \{m - n\}_q$ for $q \neq 0$. -/
theorem qBrace_sub_qBrace {q : K} (hq : q ≠ 0) (m n : ℤ) :
    qBrace q m - qBrace q n = q ^ n * qBrace q (m - n) := by
  have h := qBrace_add hq n (m - n)
  rw [add_sub_cancel] at h
  linear_combination h

/-- Quotient formula $\{m\}_q - \{n\}_q = (q^n - q^m) / (1 - q)$ for $q \neq 1$. -/
theorem qBrace_sub_qBrace_eq {q : K} (hq : q ≠ 1) (m n : ℤ) :
    qBrace q m - qBrace q n = (q ^ n - q ^ m) / (1 - q) := by
  rw [qBrace_of_ne_one hq m, qBrace_of_ne_one hq n, ← sub_div]
  ring_nf

/-- For $q \neq 1$, $\{m\}_q = 0$ if and only if $q^m = 1$. -/
theorem qBrace_eq_zero_iff {q : K} (hq : q ≠ 1) (m : ℤ) :
    qBrace q m = 0 ↔ q ^ m = 1 := by
  have hsub : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
  rw [qBrace_of_ne_one hq, div_eq_zero_iff, or_iff_left hsub, sub_eq_zero, eq_comm]

/-- Vanishing of $\{m\}_q$ implies $q^m = 1$ unconditionally for all $q \in K$. -/
theorem zpow_eq_one_of_qBrace_eq_zero {q : K} {m : ℤ} (h : qBrace q m = 0) :
    q ^ m = 1 := by
  have hmul := one_sub_mul_qBrace q m
  rw [h, mul_zero] at hmul
  exact (sub_eq_zero.mp hmul.symm).symm

/-- For $q \neq 1$, $\{m\}_q = \{n\}_q$ if and only if $q^m = q^n$. -/
theorem qBrace_eq_iff_zpow_eq {q : K} (hq : q ≠ 1) (m n : ℤ) :
    qBrace q m = qBrace q n ↔ q ^ m = q ^ n := by
  have hsub : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
  rw [← sub_eq_zero, qBrace_sub_qBrace_eq hq, div_eq_zero_iff, or_iff_left hsub, sub_eq_zero,
    eq_comm]

/-- For $q \neq 0$ and $q \neq 1$, $\{m\}_q = \{n\}_q$ if and only if $q^{m - n} = 1$. -/
theorem qBrace_eq_iff {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (m n : ℤ) :
    qBrace q m = qBrace q n ↔ q ^ (m - n) = 1 := by
  rw [← sub_eq_zero, qBrace_sub_qBrace hq0, mul_eq_zero,
    or_iff_right (zpow_ne_zero n hq0), qBrace_eq_zero_iff hq1]

/-- Periodicity $\{m + d\}_q = \{m\}_q$ when $q \neq 0$, $q \neq 1$, and $q^d = 1$. -/
theorem qBrace_add_of_zpow_eq_one {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1) {d : ℤ}
    (hd : q ^ d = 1) (m : ℤ) : qBrace q (m + d) = qBrace q m := by
  rw [qBrace_add hq0, (qBrace_eq_zero_iff hq1 d).mpr hd, mul_zero, add_zero]

/-- Periodicity $\{m - d\}_q = \{m\}_q$ when $q \neq 0$, $q \neq 1$, and $q^d = 1$. -/
theorem qBrace_sub_of_zpow_eq_one {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1) {d : ℤ}
    (hd : q ^ d = 1) (m : ℤ) : qBrace q (m - d) = qBrace q m := by
  rw [qBrace_sub hq0, (qBrace_eq_zero_iff hq1 d).mpr hd, mul_zero, sub_zero]

/-- At a generic quantum parameter, $\{m\}_q = 0$ if and only if $m = 0$. -/
theorem qBrace_eq_zero_iff_of_isGenericQuantumParameter {q : K}
    (hq : TauCeti.IsGenericQuantumParameter q) (m : ℤ) :
    qBrace q m = 0 ↔ m = 0 := by
  have hq1 : q ≠ 1 := by
    simpa using hq.pow_ne_one (n := 1) (by omega)
  rw [qBrace_eq_zero_iff hq1]
  refine ⟨fun hm ↦ hq.zpow_injective (hm.trans (zpow_zero q).symm), ?_⟩
  rintro rfl
  exact zpow_zero q

/-- Scalar cyclic Hom-Jacobi cancellation for the $q$-deformed Witt Hom-Lie algebra $\mathcal{V}^q$
with homogeneous degree-$k$ twist $\alpha_k(L_n) = (1 + q^{n - k}) L_{n + k}$. -/
theorem qBrace_homJacobi_sum {q : K} (hq : q ≠ 0) (k l m n : ℤ) :
    (1 + q ^ (l - k)) * (qBrace q m - qBrace q n) * (qBrace q (l + k) - qBrace q (m + n)) +
      (1 + q ^ (m - k)) * (qBrace q n - qBrace q l) * (qBrace q (m + k) - qBrace q (n + l)) +
      (1 + q ^ (n - k)) * (qBrace q l - qBrace q m) *
        (qBrace q (n + k) - qBrace q (l + m)) = 0 := by
  by_cases hq1 : q = 1
  · subst hq1
    simp only [one_zpow, qBrace_one]
    push_cast
    ring
  · have hsub : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
    have hzk : q ^ k ≠ 0 := zpow_ne_zero k hq
    simp only [qBrace_sub_qBrace_eq hq1, zpow_sub₀ hq, zpow_add₀ hq]
    field_simp [hsub, hzk]
    ring

/-! ### Symmetric $q$-numbers $[n]_q$ -/

/-- The symmetric $q$-number $[n]_q$ for $q \in K$ and $n \in \mathbb{Z}$, equal to $(n : K)$ at
$q = 1$, $(-1)^{n - 1} n$ at $q = -1$, and `TauCeti.quantumInteger q n`
$= (q^n - q^{-n}) / (q - q^{-1})$ for $q \neq \pm 1$. -/
noncomputable def qBracket (q : K) (n : ℤ) : K :=
  @ite _ (q = 1) (Classical.propDecidable _) (n : K)
    (@ite _ (q = -1) (Classical.propDecidable _) ((-1 : K) ^ (n - 1) * (n : K))
      (TauCeti.quantumInteger q n))

/-- Defining conditional formula for `qBracket`. -/
theorem qBracket_def (q : K) (n : ℤ) :
    qBracket q n =
      @ite _ (q = 1) (Classical.propDecidable _) (n : K)
        (@ite _ (q = -1) (Classical.propDecidable _) ((-1 : K) ^ (n - 1) * (n : K))
          (TauCeti.quantumInteger q n)) := by
  rw [qBracket]

/-- At $q = 1$, the symmetric $q$-number $[n]_1$ is $(n : K)$. -/
@[simp, grind =]
theorem qBracket_one_param (n : ℤ) : qBracket (1 : K) n = (n : K) := by
  simp [qBracket]

/-- At $q = -1$, $[n]_{-1} = (-1)^{n - 1} n$ over every field $K$ (including characteristic $2$,
where $-1 = 1$). -/
@[simp, grind =]
theorem qBracket_neg_one_param (n : ℤ) :
    qBracket (-1 : K) n = (-1 : K) ^ (n - 1) * (n : K) := by
  by_cases h : (-1 : K) = 1
  · simp [qBracket, h]
  · simp [qBracket, h]

/-- Alternate sign form $[n]_{-1} = (-1)^{n + 1} n$. -/
theorem qBracket_neg_one_eq_add_one (n : ℤ) :
    qBracket (-1 : K) n = (-1 : K) ^ (n + 1) * (n : K) := by
  have hexp : n + 1 = (n - 1) + 2 := by omega
  rw [qBracket_neg_one_param, hexp, zpow_add₀ (neg_ne_zero.mpr one_ne_zero), zpow_two]
  ring

/-- Alternate sign form $[n]_{-1} = -(-1)^n n$. -/
theorem qBracket_neg_one_eq_neg_zpow_mul (n : ℤ) :
    qBracket (-1 : K) n = -((-1 : K) ^ n * (n : K)) := by
  have hpow : (-1 : K) ^ n = -((-1 : K) ^ (n - 1)) := by
    calc
      (-1 : K) ^ n = (-1 : K) ^ ((n - 1) + 1) := by congr 1; omega
      _ = (-1 : K) ^ (n - 1) * (-1 : K) ^ (1 : ℤ) :=
        zpow_add₀ (neg_ne_zero.mpr one_ne_zero) (n - 1) 1
      _ = -((-1 : K) ^ (n - 1)) := by rw [zpow_one]; ring
  rw [qBracket_neg_one_param, hpow]
  ring

/-- Bridge to `TauCeti.quantumInteger`: for $q \neq 1$ and $q \neq -1$,
`qBracket q n = TauCeti.quantumInteger q n`. -/
theorem qBracket_eq_quantumInteger {q : K} (hq1 : q ≠ 1) (hqm1 : q ≠ -1) (n : ℤ) :
    qBracket q n = TauCeti.quantumInteger q n := by
  simp [qBracket, hq1, hqm1]

/-- Explicit quotient formula $[n]_q = (q^n - q^{-n}) / (q - q^{-1})$ for $q \neq 1$ and
$q \neq -1$. -/
theorem qBracket_of_ne_one_of_ne_neg_one {q : K} (hq1 : q ≠ 1) (hqm1 : q ≠ -1) (n : ℤ) :
    qBracket q n = (q ^ n - q ^ (-n)) / (q - q⁻¹) := by
  rw [qBracket_eq_quantumInteger hq1 hqm1, TauCeti.quantumInteger_def]

private lemma sub_inv_ne_zero_of_ne {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hqm1 : q ≠ -1) :
    q - q⁻¹ ≠ 0 := by
  intro h
  have hsq : q ^ 2 = 1 := by
    field_simp [hq0] at h
    linear_combination h
  rcases sq_eq_one_iff.mp hsq with rfl | rfl
  · exact hq1 rfl
  · exact hqm1 rfl

private lemma neg_one_zpow_add_two_mul (m t : ℤ) :
    (-1 : K) ^ (m + 2 * t) = (-1 : K) ^ m := by
  rw [zpow_add₀ (neg_ne_zero.mpr one_ne_zero), zpow_mul, zpow_two]
  simp

/-- Uniform factorization $[n]_q = q^{1 - n} \{n\}_{q^2}$ valid for every nonzero $q \in K$
across $q = 1$, $q = -1$, and $q \neq \pm 1$. -/
theorem qBracket_eq_zpow_mul_qBrace_sq {q : K} (hq : q ≠ 0) (n : ℤ) :
    qBracket q n = q ^ (1 - n) * qBrace (q ^ 2) n := by
  by_cases hq1 : q = 1
  · subst hq1
    simp
  · by_cases hqm1 : q = -1
    · subst hqm1
      have hexp : 1 - n = (n - 1) + 2 * (1 - n) := by omega
      rw [qBracket_neg_one_param, neg_one_sq, qBrace_one, hexp, neg_one_zpow_add_two_mul]
    · have hsq1 : q ^ 2 ≠ 1 := fun h ↦ (sq_eq_one_iff.mp h).elim hq1 hqm1
      have hsub : q - q⁻¹ ≠ 0 := sub_inv_ne_zero_of_ne hq hq1 hqm1
      have hsub2 : 1 - q ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hsq1)
      rw [qBracket_of_ne_one_of_ne_neg_one hq1 hqm1, qBrace_of_ne_one hsq1]
      have hpow2 : (q ^ 2) ^ n = (q ^ n) ^ 2 := by
        rw [← zpow_natCast q 2, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
      rw [hpow2, zpow_sub₀ hq, zpow_one, zpow_neg]
      have hzn : q ^ n ≠ 0 := zpow_ne_zero n hq
      field_simp [hq, hzn, hsub, hsub2]
      ring

@[simp, grind =]
theorem qBracket_zero (q : K) : qBracket q 0 = 0 := by
  by_cases hq1 : q = 1
  · subst hq1
    simp
  · by_cases hqm1 : q = -1
    · subst hqm1
      simp
    · rw [qBracket_eq_quantumInteger hq1 hqm1, TauCeti.quantumInteger_zero]

@[simp, grind =]
theorem qBracket_one_index {q : K} (hq : q ≠ 0) : qBracket q 1 = 1 := by
  rw [qBracket_eq_zpow_mul_qBrace_sq hq, sub_self, zpow_zero, one_mul, qBrace_one_index]

/-- For every nonzero $q \in K$, $[2]_q = q + q^{-1}$. -/
theorem qBracket_two_index {q : K} (hq : q ≠ 0) : qBracket q 2 = q + q⁻¹ := by
  have hexp : (1 : ℤ) - 2 = -1 := by omega
  rw [qBracket_eq_zpow_mul_qBrace_sq hq, hexp, zpow_neg_one, qBrace_two_index]
  field_simp [hq]
  ring

@[simp, grind =]
theorem qBracket_neg (q : K) (n : ℤ) : qBracket q (-n) = -qBracket q n := by
  by_cases hq1 : q = 1
  · subst hq1
    simp
  · by_cases hqm1 : q = -1
    · subst hqm1
      have hexp : -n - 1 = (n - 1) + 2 * (-n) := by omega
      rw [qBracket_neg_one_param, qBracket_neg_one_param, hexp, neg_one_zpow_add_two_mul,
        Int.cast_neg, mul_neg]
    · rw [qBracket_eq_quantumInteger hq1 hqm1, qBracket_eq_quantumInteger hq1 hqm1,
        TauCeti.quantumInteger_neg]

/-- Skew-symmetry of index differences $[m - n]_q = -[n - m]_q$. -/
theorem qBracket_sub_comm (q : K) (m n : ℤ) :
    qBracket q (m - n) = -qBracket q (n - m) := by
  rw [← neg_sub n m, qBracket_neg]

@[simp, grind =]
theorem qBracket_inv (q : K) (n : ℤ) : qBracket q⁻¹ n = qBracket q n := by
  by_cases hq1 : q = 1
  · subst hq1
    simp
  · by_cases hqm1 : q = -1
    · subst hqm1
      simp
    · have hqinv1 : q⁻¹ ≠ 1 := fun h ↦ hq1 (inv_eq_one.mp h)
      have hqinvm1 : q⁻¹ ≠ -1 := by
        intro h
        apply hqm1
        have h' := congrArg Inv.inv h
        simpa using h'
      rw [qBracket_eq_quantumInteger hqinv1 hqinvm1, qBracket_eq_quantumInteger hq1 hqm1,
        TauCeti.quantumInteger_inv]

/-- Addition law $[m + n]_q = q^{-n} [m]_q + q^m [n]_q$ for $q \neq 0$. -/
theorem qBracket_add {q : K} (hq : q ≠ 0) (m n : ℤ) :
    qBracket q (m + n) = q ^ (-n) * qBracket q m + q ^ m * qBracket q n := by
  have hsq0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
  rw [qBracket_eq_zpow_mul_qBrace_sq hq (m + n), qBracket_eq_zpow_mul_qBrace_sq hq m,
    qBracket_eq_zpow_mul_qBrace_sq hq n, qBrace_add hsq0 m n]
  have h1 : q ^ (1 - (m + n)) = q ^ (-n) * q ^ (1 - m) := by
    rw [← zpow_add₀ hq]
    congr 1
    omega
  have h2 : q ^ (1 - (m + n)) * (q ^ 2) ^ m = q ^ m * q ^ (1 - n) := by
    rw [← zpow_natCast q 2, ← zpow_mul, ← zpow_add₀ hq, ← zpow_add₀ hq]
    congr 1
    omega
  linear_combination (qBrace (q ^ 2) m) * h1 + (qBrace (q ^ 2) n) * h2

/-- Right-to-left addition identity $q^{-n} [m]_q + q^m [n]_q = [m + n]_q$ for $q \neq 0$. -/
theorem qBracket_add_right {q : K} (hq : q ≠ 0) (m n : ℤ) :
    q ^ (-n) * qBracket q m + q ^ m * qBracket q n = qBracket q (m + n) :=
  (qBracket_add hq m n).symm

/-- Subtraction law $[m - n]_q = q^n [m]_q - q^m [n]_q$ for $q \neq 0$. -/
theorem qBracket_sub {q : K} (hq : q ≠ 0) (m n : ℤ) :
    qBracket q (m - n) = q ^ n * qBracket q m - q ^ m * qBracket q n := by
  rw [sub_eq_add_neg, qBracket_add hq m (-n), neg_neg, qBracket_neg, mul_neg, ← sub_eq_add_neg]

/-- Left-to-right subtraction identity $q^n [m]_q - q^m [n]_q = [m - n]_q$ for $q \neq 0$. -/
theorem qBracket_sub_left {q : K} (hq : q ≠ 0) (m n : ℤ) :
    q ^ n * qBracket q m - q ^ m * qBracket q n = qBracket q (m - n) :=
  (qBracket_sub hq m n).symm

/-- Doubling identity $[2n]_q = (q^n + q^{-n}) [n]_q$ for $q \neq 0$. -/
theorem qBracket_two_mul {q : K} (hq : q ≠ 0) (n : ℤ) :
    qBracket q (2 * n) = (q ^ n + q ^ (-n)) * qBracket q n := by
  rw [two_mul, qBracket_add hq n n]
  ring

/-- Three-term Chebyshev recurrence $[n + 1]_q = (q + q^{-1}) [n]_q - [n - 1]_q$ for
$q \neq 0$. -/
theorem qBracket_add_one {q : K} (hq : q ≠ 0) (n : ℤ) :
    qBracket q (n + 1) = (q + q⁻¹) * qBracket q n - qBracket q (n - 1) := by
  rw [qBracket_add hq n 1, qBracket_sub hq n 1, qBracket_one_index hq, zpow_neg_one, zpow_one]
  ring

/-- For $q \neq 0$ and $q \neq \pm 1$, $[n]_q = 0$ if and only if $q^{2n} = 1$. -/
theorem qBracket_eq_zero_iff {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hqm1 : q ≠ -1) (n : ℤ) :
    qBracket q n = 0 ↔ q ^ (2 * n) = 1 := by
  rw [qBracket_eq_quantumInteger hq1 hqm1, TauCeti.quantumInteger_eq_zero_iff hq0]

/-- Vanishing of $[n]_q$ implies $q^{2n} = 1$ unconditionally for every nonzero $q \in K$
(including $q = \pm 1$, where $q^{2n} = 1$ holds for all $n \in \mathbb{Z}$). -/
theorem zpow_two_mul_eq_one_of_qBracket_eq_zero {q : K} (hq0 : q ≠ 0) {n : ℤ}
    (h : qBracket q n = 0) : q ^ (2 * n) = 1 := by
  by_cases hq1 : q = 1
  · subst hq1
    simp
  · by_cases hqm1 : q = -1
    · subst hqm1
      rw [zpow_mul, zpow_two]
      simp
    · exact (qBracket_eq_zero_iff hq0 hq1 hqm1 n).mp h

/-- At a generic quantum parameter, $[n]_q = 0$ if and only if $n = 0$. -/
theorem qBracket_eq_zero_iff_of_isGenericQuantumParameter {q : K}
    (hq : TauCeti.IsGenericQuantumParameter q) (n : ℤ) :
    qBracket q n = 0 ↔ n = 0 := by
  have hq1 : q ≠ 1 := by simpa using hq.pow_ne_one (n := 1) (by omega)
  have hqm1 : q ≠ -1 := by
    intro hm1
    apply hq.pow_ne_one (n := 2) (by omega)
    rw [hm1]
    norm_num
  rw [qBracket_eq_quantumInteger hq1 hqm1]
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra hn
    exact TauCeti.quantumInteger_ne_zero hq hn h
  · rintro rfl
    exact TauCeti.quantumInteger_zero q

/-- Periodicity $[m + d]_q = [m]_q$ when $q \neq 0$, $q \neq \pm 1$, and $q^d = 1$. -/
theorem qBracket_add_of_zpow_eq_one {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hqm1 : q ≠ -1)
    {d : ℤ} (hd : q ^ d = 1) (m : ℤ) : qBracket q (m + d) = qBracket q m := by
  have hd2 : q ^ (2 * d) = 1 := by rw [mul_comm, zpow_mul, hd, one_zpow]
  have hqd : q ^ (-d) = 1 := by rw [zpow_neg, hd, inv_one]
  rw [qBracket_add hq0 m d, (qBracket_eq_zero_iff hq0 hq1 hqm1 d).mpr hd2, hqd, one_mul, mul_zero,
    add_zero]

/-- Periodicity $[m - d]_q = [m]_q$ when $q \neq 0$, $q \neq \pm 1$, and $q^d = 1$. -/
theorem qBracket_sub_of_zpow_eq_one {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hqm1 : q ≠ -1)
    {d : ℤ} (hd : q ^ d = 1) (m : ℤ) : qBracket q (m - d) = qBracket q m := by
  have hnd : q ^ (-d) = 1 := by rw [zpow_neg, hd, inv_one]
  simpa [sub_eq_add_neg] using qBracket_add_of_zpow_eq_one hq0 hq1 hqm1 hnd m

/-- Even-shift sign factorization $[m + 2t]_{-1} = (-1)^{m - 1} [m + 2t]_1$, expressing the
equivalence between homogeneous averaging equations at $(q, d) \in \{-1\} \times 2\mathbb{Z}$ and
at $(1, d)$. -/
theorem qBracket_neg_one_shift (m t : ℤ) :
    qBracket (-1 : K) (m + 2 * t) = (-1 : K) ^ (m - 1) * qBracket (1 : K) (m + 2 * t) := by
  have hexp : m + 2 * t - 1 = (m - 1) + 2 * t := by omega
  rw [qBracket_neg_one_param, qBracket_one_param, hexp, neg_one_zpow_add_two_mul]

/-- Explicit expansion $[m + 2t]_{-1} = [m]_{-1} + (-1)^{m - 1} (2t)$ at $q = -1$. -/
theorem qBracket_neg_one_add_two_mul (m t : ℤ) :
    qBracket (-1 : K) (m + 2 * t) =
      qBracket (-1 : K) m + (-1 : K) ^ (m - 1) * ((2 * t : ℤ) : K) := by
  rw [qBracket_neg_one_shift, qBracket_one_param, qBracket_neg_one_param, Int.cast_add, mul_add]

/-- Negated even-shift sign factorization $[-(m + 2t)]_{-1} = (-1)^{m - 1} [-(m + 2t)]_1$. -/
theorem qBracket_neg_one_neg_shift (m t : ℤ) :
    qBracket (-1 : K) (-(m + 2 * t)) = (-1 : K) ^ (m - 1) * qBracket (1 : K) (-(m + 2 * t)) := by
  rw [qBracket_neg, qBracket_neg, qBracket_neg_one_shift, mul_neg]

/-- Scalar cyclic Hom-Jacobi cancellation for the $q$-deformed $W(2, 2)$ Hom-Lie algebra
$\mathcal{W}^q$ with homogeneous degree-$k$ twist
$\beta_k(L_n) = (q^{n - k} + q^{k - n}) L_{n + k}$. -/
theorem qBracket_homJacobi_sum {q : K} (hq : q ≠ 0) (k l m n : ℤ) :
    (q ^ (l - k) + q ^ (k - l)) * qBracket q (m - n) * qBracket q (l + k - (m + n)) +
      (q ^ (m - k) + q ^ (k - m)) * qBracket q (n - l) * qBracket q (m + k - (n + l)) +
      (q ^ (n - k) + q ^ (k - n)) * qBracket q (l - m) * qBracket q (n + k - (l + m)) = 0 := by
  by_cases hq1 : q = 1
  · subst hq1
    simp only [one_zpow, qBracket_one_param]
    push_cast
    ring
  · by_cases hqm1 : q = -1
    · subst hqm1
      have hterm (a b c : ℤ) :
          ((-1 : K) ^ (a - k) + (-1 : K) ^ (k - a)) * qBracket (-1 : K) (b - c) *
              qBracket (-1 : K) (a + k - (b + c)) =
            2 * ((b - c : ℤ) : K) * ((a + k - (b + c) : ℤ) : K) := by
        rw [qBracket_neg_one_param, qBracket_neg_one_param]
        have hsym : (-1 : K) ^ (k - a) = (-1 : K) ^ (a - k) := by
          have hexp : k - a = (a - k) + 2 * (k - a) := by omega
          rw [hexp, neg_one_zpow_add_two_mul]
        rw [hsym]
        have hprod : (-1 : K) ^ (a - k) * (-1 : K) ^ (b - c - 1) *
            (-1 : K) ^ (a + k - (b + c) - 1) = 1 := by
          have hm1 : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
          rw [← zpow_add₀ hm1, ← zpow_add₀ hm1]
          have hexp : a - k + (b - c - 1) + (a + k - (b + c) - 1) = 0 + 2 * (a - c - 1) := by
            omega
          rw [hexp, neg_one_zpow_add_two_mul, zpow_zero]
        linear_combination 2 * ((b - c : ℤ) : K) * ((a + k - (b + c) : ℤ) : K) * hprod
      rw [hterm l m n, hterm m n l, hterm n l m]
      push_cast
      ring
    · have hsub : q - q⁻¹ ≠ 0 := sub_inv_ne_zero_of_ne hq hq1 hqm1
      simp only [qBracket_of_ne_one_of_ne_neg_one hq1 hqm1, zpow_neg, zpow_sub₀ hq, zpow_add₀ hq]
      have hzl : q ^ l ≠ 0 := zpow_ne_zero l hq
      have hzm : q ^ m ≠ 0 := zpow_ne_zero m hq
      have hzn : q ^ n ≠ 0 := zpow_ne_zero n hq
      have hzk : q ^ k ≠ 0 := zpow_ne_zero k hq
      field_simp [hsub, hzl, hzm, hzn, hzk]
      ring

/-! ### Characteristic-zero vanishing and equality characterizations -/

section CharZero

variable [CharZero K]

/-- Over a field of characteristic zero, $\{m\}_1 = 0$ if and only if $m = 0$. -/
@[grind =]
theorem qBrace_one_eq_zero_iff (m : ℤ) : qBrace (1 : K) m = 0 ↔ m = 0 := by
  simp

/-- Over a field of characteristic zero, $\{2\}_1 = 2 \neq 0$ even though $1^2 = 1$, showing that
the reverse implication $q^m = 1 \Rightarrow \{m\}_q = 0$ requires $q \neq 1$. -/
theorem qBrace_one_two_ne_zero : qBrace (1 : K) 2 ≠ 0 ∧ (1 : K) ^ (2 : ℤ) = 1 := by
  simp

/-- Complete characteristic-zero vanishing criterion for $\{m\}_q$ across all $q \in K$. -/
theorem qBrace_eq_zero_iff_all (q : K) (m : ℤ) :
    qBrace q m = 0 ↔ (q = 1 ∧ m = 0) ∨ (q ≠ 1 ∧ q ^ m = 1) := by
  by_cases hq : q = 1
  · subst hq
    simp
  · simp [hq, qBrace_eq_zero_iff hq]

/-- Over a field of characteristic zero, $\{m\}_1 = \{n\}_1$ if and only if $m = n$. -/
@[grind =]
theorem qBrace_one_eq_iff (m n : ℤ) : qBrace (1 : K) m = qBrace (1 : K) n ↔ m = n := by
  simp

/-- Over a field of characteristic zero, $[n]_1 = 0$ if and only if $n = 0$. -/
@[grind =]
theorem qBracket_one_eq_zero_iff (n : ℤ) : qBracket (1 : K) n = 0 ↔ n = 0 := by
  simp

/-- Over a field of characteristic zero, $[n]_{-1} = 0$ if and only if $n = 0$. -/
@[grind =]
theorem qBracket_neg_one_eq_zero_iff (n : ℤ) : qBracket (-1 : K) n = 0 ↔ n = 0 := by
  have hp : (-1 : K) ^ (n - 1) ≠ 0 := zpow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  rw [qBracket_neg_one_param, mul_eq_zero, or_iff_right hp, Int.cast_eq_zero]

/-- Over a field of characteristic zero, when $q = 1$ or $q = -1$, $[n]_q = 0$ if and only if
$n = 0$. -/
theorem qBracket_eq_zero_iff_of_eq_one_or_neg_one {q : K} (hq : q = 1 ∨ q = -1) (n : ℤ) :
    qBracket q n = 0 ↔ n = 0 := by
  rcases hq with rfl | rfl
  · exact qBracket_one_eq_zero_iff n
  · exact qBracket_neg_one_eq_zero_iff n

/-- Complete characteristic-zero vanishing criterion for $[n]_q$ across all nonzero $q \in K$. -/
theorem qBracket_eq_zero_iff_all {q : K} (hq0 : q ≠ 0) (n : ℤ) :
    qBracket q n = 0 ↔
      ((q = 1 ∨ q = -1) ∧ n = 0) ∨ (q ≠ 1 ∧ q ≠ -1 ∧ q ^ (2 * n) = 1) := by
  by_cases hq1 : q = 1
  · subst hq1
    simp
  · by_cases hqm1 : q = -1
    · subst hqm1
      rw [qBracket_neg_one_eq_zero_iff]
      simp [hq1]
    · simp [hq1, hqm1, qBracket_eq_zero_iff hq0 hq1 hqm1]

end CharZero

end Field

section MapRingHom

variable {K L : Type*} [Field K] [Field L]

/-- Ring homomorphisms between fields preserve the asymmetric $q$-numbers $\{n\}_q$. -/
@[simp, grind =]
theorem map_qBrace (φ : K →+* L) (q : K) (n : ℤ) :
    φ (qBrace q n) = qBrace (φ q) n := by
  by_cases hq : q = 1
  · subst hq
    simp
  · have hφq : φ q ≠ 1 := fun h ↦ hq (φ.injective (by simpa using h))
    rw [qBrace_of_ne_one hq, qBrace_of_ne_one hφq]
    simp

/-- Ring homomorphisms between fields preserve the symmetric $q$-numbers $[n]_q$. -/
@[simp, grind =]
theorem map_qBracket (φ : K →+* L) (q : K) (n : ℤ) :
    φ (qBracket q n) = qBracket (φ q) n := by
  by_cases hq1 : q = 1
  · subst hq1
    simp
  · have hφq1 : φ q ≠ 1 := fun h ↦ hq1 (φ.injective (by simpa using h))
    by_cases hqm1 : q = -1
    · subst hqm1
      simp
    · have hφqm1 : φ q ≠ -1 := fun h ↦ hqm1 (φ.injective (by simpa using h))
      rw [qBracket_eq_quantumInteger hq1 hqm1, qBracket_eq_quantumInteger hφq1 hφqm1,
        φ.map_quantumInteger]

end MapRingHom

end QDeformedWitt

end Papers.arxiv_2304_00662

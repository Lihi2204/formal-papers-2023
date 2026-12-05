module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haihong He, Xiaoxia Wang, "Two curious
   q-supercongruences and their extensions", arXiv:2304.00960, https://arxiv.org/abs/2304.00960,
   DOI: https://doi.org/10.1515/forum-2023-0164. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.RamanujanPsi
public import PaperLib.NumberTheory.Supercongruence.RationalCongruence
public import PaperLib.RingTheory.HabiroRing.Cyclotomic
public import Mathlib.FieldTheory.RatFunc.Basic

import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Integer-Indexed $q$-Shifted Factorials, `RatFunc.QModEq`, and Cyclotomic Coprimality

Foundational algebraic lemmas for the formalization of He and Wang (`arXiv:2304.00960`),
*Two curious $q$-supercongruences and their extensions*, built on canonical `PaperLib` carriers:

1. **Negative-shift and quotient identities** for `QCalculus.qPochhammerZ` needed in the proofs
   of Lemma 2.1 and Theorem 4.2.
2. **Rational-function congruence bridges** for `RatFunc.QModEq` (`qModEq_of_eq_div` and
   `qModEq_cancel_left`).
3. **Denominator coprimality and cyclotomic criteria**: `CoeffDenomCoprime` via
   `RatFunc.IsQLocalAt`, coprimality of $\Phi_n(q)$ with $1 - q^z$ when $n \nmid z$, and
   nonvanishing criteria in `RatFunc ℚ`.

## Main declarations

* `Papers.arxiv_2304_00960.qPochhammerZ_neg_two`, `qPochhammer_sub_two_identity`,
  `qPochhammer_shift_div`, `qPochhammerZ_sub_two_div`: negative-shift identities for
  `QCalculus.qPochhammerZ`.
* `Papers.arxiv_2304_00960.qModEq_of_eq_div`, `qModEq_cancel_left`: division and cancellation
  helpers for `RatFunc.QModEq`.
* `Papers.arxiv_2304_00960.CoeffDenomCoprime`: `RatFunc.IsQLocalAt` coefficient-wise
  predicate on `Polynomial (RatFunc ℚ)`.
* `Papers.arxiv_2304_00960.isCoprime_cyclotomic_qPochhammer_base`: $\Phi_n(q)$-coprimality of
  $(q^d; q^d)_k$ for $\gcd(d, n) = 1$ and $k < n$.

## Source correspondence

* `main.tex`:
  - Introduction (`main.tex:105-123`): `QCalculus.qPochhammerZ`, `RatFunc.QModEq`.
  - Proof of Lemma 2.1 (, `main.tex:200`, `(2.7)`/`\eqref{eq:3}`,
    `(2.8)`/`\eqref{eq:2}`): `qPochhammer_sub_two_identity`, `qPochhammer_shift_div`,
    `qPochhammerZ_sub_two_div`.
-/

public section

namespace Papers.arxiv_2304_00960

open PaperLib

/-! ### Negative-shift identities for `QCalculus.qPochhammerZ` -/

section QPochhammerZIdentities

variable {K : Type*} [Field K]

/-- At $n = -2$, `QCalculus.qPochhammerZ x q (-2) = ((1 - x * q⁻¹) * (1 - x * (q ^ 2)⁻¹))⁻¹`. -/
theorem qPochhammerZ_neg_two (x q : K) :
    QCalculus.qPochhammerZ x q (-2) = ((1 - x * q⁻¹) * (1 - x * (q ^ 2)⁻¹))⁻¹ := by
  rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, QCalculus.qPochhammerZ_neg_natCast,
    TauCeti.qPochhammer_succ, TauCeti.qPochhammer_one]
  by_cases hq : q = 0
  · simp [hq]
  · have h1 : x * q ^ (-((2 : ℕ) : ℤ)) = x * (q ^ 2)⁻¹ := by
      rw [zpow_neg, zpow_natCast]
    have h2 : x * q ^ (-((2 : ℕ) : ℤ)) * q ^ 1 = x * q⁻¹ := by
      rw [pow_one, mul_assoc, ← zpow_add_one₀ hq, show -((2 : ℕ) : ℤ) + 1 = -1 by ring,
        zpow_neg_one]
    rw [h2, h1, mul_comm (1 - x * (q ^ 2)⁻¹)]

/-- Algebraic factorization identity shifting $q$-shifted factorial orders by $-2$: for $Q \ne 0$
with $1 - t \ne 0$ and $1 - t Q^{-1} \ne 0$,
$(t; Q)_k^r (t Q^{-1}; Q)_k = (1 - t Q^{-1})(1 - t)^{r+1} (t Q; Q)_{k-2}^{r+1}
(1 - t Q^k Q^{-1})^r$ for every $k \in \mathbb{N}$. -/
theorem qPochhammer_sub_two_identity {t Q : K} (hQ : Q ≠ 0) (ht : 1 - t ≠ 0)
    (htQ : 1 - t * Q⁻¹ ≠ 0) (r k : ℕ) :
    TauCeti.qPochhammer t Q k ^ r * TauCeti.qPochhammer (t * Q⁻¹) Q k =
      (1 - t * Q⁻¹) * (1 - t) ^ (r + 1) *
        QCalculus.qPochhammerZ (t * Q) Q ((k : ℤ) - 2) ^ (r + 1) *
        (1 - t * Q ^ k * Q⁻¹) ^ r := by
  rcases k with _ | _ | m
  · have hq0 : t * Q * Q⁻¹ = t := by field_simp [hQ]
    have hq2 : t * Q * (Q ^ 2)⁻¹ = t * Q⁻¹ := by
      rw [sq]
      field_simp [hQ]
    simp only [TauCeti.qPochhammer_zero, one_pow, mul_one, Nat.cast_zero, zero_sub,
      qPochhammerZ_neg_two, hq0, hq2, pow_zero]
    rw [mul_inv, mul_pow]
    calc
      1 = ((1 - t) * (1 - t)⁻¹) ^ (r + 1) * ((1 - t * Q⁻¹) * (1 - t * Q⁻¹)⁻¹) ^ (r + 1) := by
            rw [mul_inv_cancel₀ ht, mul_inv_cancel₀ htQ, one_pow, mul_one]
      _ = (1 - t * Q⁻¹) ^ (r + 1) * (1 - t) ^ (r + 1) *
            ((1 - t)⁻¹ ^ (r + 1) * (1 - t * Q⁻¹)⁻¹ ^ (r + 1)) := by
            rw [mul_pow, mul_pow]; ring
      _ = (1 - t * Q⁻¹) * (1 - t) ^ (r + 1) *
            ((1 - t)⁻¹ ^ (r + 1) * (1 - t * Q⁻¹)⁻¹ ^ (r + 1)) * (1 - t * Q⁻¹) ^ r := by
            rw [pow_succ' (1 - t * Q⁻¹) r]; ring
  · have hq0 : t * Q * Q⁻¹ = t := by field_simp [hQ]
    have hcast : (((0 + 1 : ℕ) : ℤ) - 2) = -1 := by omega
    rw [Nat.zero_add, TauCeti.qPochhammer_one, TauCeti.qPochhammer_one,
      show ((1 : ℕ) : ℤ) - 2 = -1 from hcast, QCalculus.qPochhammerZ_neg_one, hq0, pow_one,
      mul_assoc, inv_pow]
    field_simp [ht, htQ]
  · have hm : ((m + 2 : ℕ) : ℤ) - 2 = (m : ℤ) := by omega
    rw [hm, QCalculus.qPochhammerZ_natCast]
    have h1 : TauCeti.qPochhammer t Q (m + 2) =
        (1 - t) * TauCeti.qPochhammer (t * Q) Q m * (1 - t * Q ^ (m + 1)) := by
      rw [TauCeti.qPochhammer_succ_left, TauCeti.qPochhammer_succ]
      ring
    have h2 : TauCeti.qPochhammer (t * Q⁻¹) Q (m + 2) =
        (1 - t * Q⁻¹) * (1 - t) * TauCeti.qPochhammer (t * Q) Q m := by
      rw [TauCeti.qPochhammer_succ_left, TauCeti.qPochhammer_succ_left,
        mul_assoc t Q⁻¹ Q, inv_mul_cancel₀ hQ, mul_one, mul_assoc]
    have h3 : t * Q ^ (m + 2) * Q⁻¹ = t * Q ^ (m + 1) := by
      rw [pow_succ Q (m + 1)]
      field_simp [hQ]
    rw [h1, h2, h3, mul_pow, mul_pow, pow_succ (1 - t) r,
      pow_succ (TauCeti.qPochhammer (t * Q) Q m) r]
    ring

/-- Quotient shift identity $(x Q^m; Q)_k / (x; Q)_k = (x Q^k; Q)_m / (x; Q)_m$. -/
theorem qPochhammer_shift_div {x Q : K} {m k : ℕ} (hxk : TauCeti.qPochhammer x Q k ≠ 0)
    (hxm : TauCeti.qPochhammer x Q m ≠ 0) :
    TauCeti.qPochhammer (x * Q ^ m) Q k / TauCeti.qPochhammer x Q k =
      TauCeti.qPochhammer (x * Q ^ k) Q m / TauCeti.qPochhammer x Q m := by
  have h1 := TauCeti.qPochhammer_add x Q m k
  have h2 := TauCeti.qPochhammer_add x Q k m
  rw [add_comm k m] at h2
  have heq : TauCeti.qPochhammer x Q m * TauCeti.qPochhammer (x * Q ^ m) Q k =
      TauCeti.qPochhammer x Q k * TauCeti.qPochhammer (x * Q ^ k) Q m := by
    rw [← h1, h2]
  rw [div_eq_div_iff hxk hxm]
  linear_combination heq

/-- Negative-shift polynomial quotient identity: for $m \ge 2$ and $Q \ne 0$,
`QCalculus.qPochhammerZ (x * Q ^ m) Q (k - 2) / (x; Q)_k = (x * Q ^ k; Q)_{m - 2} / (x; Q)_m`. -/
theorem qPochhammerZ_sub_two_div {x Q : K} (hQ : Q ≠ 0) {m k : ℕ} (hm : 2 ≤ m)
    (hxk : TauCeti.qPochhammer x Q k ≠ 0) (hxm : TauCeti.qPochhammer x Q m ≠ 0) :
    QCalculus.qPochhammerZ (x * Q ^ m) Q ((k : ℤ) - 2) / TauCeti.qPochhammer x Q k =
      TauCeti.qPochhammer (x * Q ^ k) Q (m - 2) / TauCeti.qPochhammer x Q m := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  simp only [Nat.add_sub_cancel]
  rcases k with _ | _ | k
  · have hadd : TauCeti.qPochhammer x Q (m' + 2) =
        TauCeti.qPochhammer x Q m' * (1 - x * Q ^ m') * (1 - x * Q ^ (m' + 1)) := by
      rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ]
    have hm'0 : TauCeti.qPochhammer x Q m' ≠ 0 := by
      rw [hadd] at hxm; exact left_ne_zero_of_mul (left_ne_zero_of_mul hxm)
    have hfac1 : 1 - x * Q ^ (m' + 2) * Q⁻¹ = 1 - x * Q ^ (m' + 1) := by
      rw [pow_succ Q (m' + 1)]
      field_simp [hQ]
    have hfac2 : 1 - x * Q ^ (m' + 2) * (Q ^ 2)⁻¹ = 1 - x * Q ^ m' := by
      rw [pow_add Q m' 2]
      field_simp [pow_ne_zero 2 hQ]
    have hf1 : 1 - x * Q ^ (m' + 1) ≠ 0 := by
      rw [hadd] at hxm; exact right_ne_zero_of_mul hxm
    have hf2 : 1 - x * Q ^ m' ≠ 0 := by
      rw [hadd] at hxm; exact right_ne_zero_of_mul (left_ne_zero_of_mul hxm)
    simp only [Nat.cast_zero, zero_sub, qPochhammerZ_neg_two, TauCeti.qPochhammer_zero,
      div_one, pow_zero, mul_one, hfac1, hfac2]
    rw [hadd]
    field_simp [hm'0, hf1, hf2]
  · have hadd1 : TauCeti.qPochhammer x Q (m' + 2) =
        (1 - x) * TauCeti.qPochhammer (x * Q) Q m' * (1 - x * Q ^ (m' + 1)) := by
      rw [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ_left]
    have hm'0 : TauCeti.qPochhammer (x * Q) Q m' ≠ 0 := by
      rw [hadd1] at hxm; exact right_ne_zero_of_mul (left_ne_zero_of_mul hxm)
    have h1x : 1 - x ≠ 0 := by
      rw [hadd1] at hxm; exact left_ne_zero_of_mul (left_ne_zero_of_mul hxm)
    have hf1 : 1 - x * Q ^ (m' + 1) ≠ 0 := by
      rw [hadd1] at hxm; exact right_ne_zero_of_mul hxm
    have hfac1 : 1 - x * Q ^ (m' + 2) * Q⁻¹ = 1 - x * Q ^ (m' + 1) := by
      rw [pow_succ Q (m' + 1)]
      field_simp [hQ]
    have hcast : ((0 + 1 : ℕ) : ℤ) - 2 = -1 := by omega
    rw [Nat.zero_add, show ((1 : ℕ) : ℤ) - 2 = -1 from hcast, QCalculus.qPochhammerZ_neg_one,
      TauCeti.qPochhammer_one, pow_one, hfac1, hadd1]
    field_simp [h1x, hf1, hm'0]
  · have hk2 : ((k + 2 : ℕ) : ℤ) - 2 = (k : ℤ) := by omega
    rw [hk2, QCalculus.qPochhammerZ_natCast]
    have h1 : TauCeti.qPochhammer x Q (m' + 2) * TauCeti.qPochhammer (x * Q ^ (m' + 2)) Q k =
        TauCeti.qPochhammer x Q (k + 2) * TauCeti.qPochhammer (x * Q ^ (k + 2)) Q m' := by
      rw [← TauCeti.qPochhammer_add, ← TauCeti.qPochhammer_add,
        show m' + 2 + k = k + 2 + m' by ring]
    rw [div_eq_div_iff hxk hxm]
    rw [mul_comm (TauCeti.qPochhammer (x * Q ^ (m' + 2)) Q k),
      mul_comm (TauCeti.qPochhammer (x * Q ^ (k + 2)) Q m'), show k + 1 + 1 = k + 2 by ring]
    exact h1

end QPochhammerZIdentities

/-! ### `RatFunc.QModEq` division and cancellation helpers -/

section QModEqHelpers

/-- `RatFunc.QModEq P f g` holds whenever $f - g = N / D$ for polynomials $N, D \in F[X]$ with
$D \ne 0$, $P \mid N$, and `IsCoprime P D`. -/
theorem qModEq_of_eq_div {F : Type*} [Field F] {P N D : Polynomial F} {f g : RatFunc F}
    (hD : D ≠ 0) (hdiv : P ∣ N) (hcop : IsCoprime P D)
    (heq : f - g = algebraMap (Polynomial F) (RatFunc F) N /
      algebraMap (Polynomial F) (RatFunc F) D) :
    RatFunc.QModEq P f g := by
  have h := RatFunc.isQLocalAt_and_dvd_num_of_eq_div hD hcop.symm heq
  exact RatFunc.qModEq_iff_isCoprime_denom_and_dvd_num.mpr
    ⟨RatFunc.isQLocalAt_iff_isCoprime_denom.mp h.1, h.2 hdiv⟩

/-- Canceling a left factor $c$ whose numerator is coprime to $P$. -/
theorem qModEq_cancel_left {F : Type*} [Field F] {P : Polynomial F} {c f g : RatFunc F}
    (hnum : IsCoprime P c.num) (h : RatFunc.QModEq P (c * f) (c * g)) : RatFunc.QModEq P f g := by
  by_cases hc : c = 0
  · subst hc
    simp only [RatFunc.num_zero] at hnum
    obtain ⟨u, hu⟩ := isCoprime_zero_right.mp hnum
    have hP1 : IsUnit P := ⟨u, hu⟩
    exact RatFunc.qModEq_iff_isCoprime_denom_and_dvd_num.mpr ⟨⟨0, ↑u⁻¹, by simp [← hu]⟩, hP1.dvd⟩
  have hcinv : RatFunc.IsQLocalAt P c⁻¹ :=
    RatFunc.IsQLocalAt.inv (RatFunc.num_ne_zero hc) hnum.symm
  simpa only [← mul_assoc, inv_mul_cancel₀ hc, one_mul] using h.mul_left hcinv

end QModEqHelpers

/-! ### Denominator coprimality closure and cyclotomic criteria -/

section CyclotomicCoprime

/-- Both `.num` and `.denom` of a product stay coprime to `P` if those of the factors do. -/
theorem isCoprime_num_denom_mul {P : Polynomial ℚ} {x y : RatFunc ℚ}
    (hx_num : IsCoprime P x.num) (hx_den : IsCoprime P x.denom)
    (hy_num : IsCoprime P y.num) (hy_den : IsCoprime P y.denom) :
    IsCoprime P (x * y).num ∧ IsCoprime P (x * y).denom := by
  have hden : IsCoprime P (x * y).denom :=
    (hx_den.mul_right hy_den).of_isCoprime_of_dvd_right (RatFunc.denom_mul_dvd x y)
  have hmul := RatFunc.num_denom_mul x y
  have hcop : IsCoprime P ((x * y).num * (x.denom * y.denom)) := by
    rw [hmul]
    exact (hx_num.mul_right hy_num).mul_right hden
  exact ⟨IsCoprime.of_mul_right_left hcop, hden⟩

/-- Both `.num` and `.denom` of a finite product stay coprime to `P`. -/
theorem isCoprime_num_denom_prod {ι : Type*} {P : Polynomial ℚ} (s : Finset ι)
    (f : ι → RatFunc ℚ)
    (hf : ∀ i ∈ s, IsCoprime P (f i).num ∧ IsCoprime P (f i).denom) :
    IsCoprime P (∏ i ∈ s, f i).num ∧ IsCoprime P (∏ i ∈ s, f i).denom := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, RatFunc.num_one, RatFunc.denom_one]
    exact ⟨isCoprime_one_right, isCoprime_one_right⟩
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    exact isCoprime_num_denom_mul h1.1 h1.2 h2.1 h2.2

/-- Both `.num` and `.denom` of a quotient `algebraMap N / algebraMap D` stay coprime to `P`
when `N` and `D` are coprime to `P` and `D ≠ 0`. -/
theorem isCoprime_num_denom_div {P N D : Polynomial ℚ} {f : RatFunc ℚ} (hD : D ≠ 0)
    (hN : IsCoprime P N) (hDc : IsCoprime P D)
    (heq : f = algebraMap (Polynomial ℚ) (RatFunc ℚ) N /
      algebraMap (Polynomial ℚ) (RatFunc ℚ) D) :
    IsCoprime P f.num ∧ IsCoprime P f.denom := by
  have hden : IsCoprime P f.denom := by
    rw [heq]; exact hDc.of_isCoprime_of_dvd_right (RatFunc.denom_div_dvd N D)
  have hx := (RatFunc.num_mul_eq_mul_denom_iff hD).mpr heq
  have hcop : IsCoprime P (f.num * D) := by
    rw [hx]; exact hN.mul_right hden
  exact ⟨IsCoprime.of_mul_right_left hcop, hden⟩

/-- Predicate expressing that every coefficient of `F : Polynomial (RatFunc ℚ)` is `P`-local
(`RatFunc.IsQLocalAt P`). -/
@[expose] def CoeffDenomCoprime (P : Polynomial ℚ) (F : Polynomial (RatFunc ℚ)) : Prop :=
  ∀ i : ℕ, RatFunc.IsQLocalAt P (F.coeff i)

/-- Equivalence characterization of `CoeffDenomCoprime`. -/
theorem coeffDenomCoprime_iff {P : Polynomial ℚ} {F : Polynomial (RatFunc ℚ)} :
    CoeffDenomCoprime P F ↔ ∀ i : ℕ, RatFunc.IsQLocalAt P (F.coeff i) := Iff.rfl

/-- `CoeffDenomCoprime` for `0`. -/
theorem coeffDenomCoprime_zero (P : Polynomial ℚ) : CoeffDenomCoprime P 0 := fun i ↦ by
  simp only [Polynomial.coeff_zero]; exact RatFunc.isQLocalAt_zero P

/-- `CoeffDenomCoprime` for `1`. -/
theorem coeffDenomCoprime_one (P : Polynomial ℚ) : CoeffDenomCoprime P 1 := fun i ↦ by
  rcases eq_or_ne i 0 with rfl | hi
  · simp only [AddMonoidAlgebra.coeff_one_zero]; exact RatFunc.isQLocalAt_one P
  · simp only [Polynomial.coeff_one, hi, ite_false]; exact RatFunc.isQLocalAt_zero P

/-- `CoeffDenomCoprime` for `Polynomial.C c` when `P` is coprime to `c.denom`. -/
theorem coeffDenomCoprime_C {P : Polynomial ℚ} {c : RatFunc ℚ} (hc : IsCoprime P c.denom) :
    CoeffDenomCoprime P (Polynomial.C c) := fun i ↦ by
  rcases eq_or_ne i 0 with rfl | hi
  · simp only [Polynomial.coeff_C_zero]
    exact RatFunc.isQLocalAt_iff_isCoprime_denom.mpr hc.symm
  · simp only [Polynomial.coeff_C_of_ne_zero hi]; exact RatFunc.isQLocalAt_zero P

/-- `CoeffDenomCoprime` for `Polynomial.X`. -/
theorem coeffDenomCoprime_X (P : Polynomial ℚ) : CoeffDenomCoprime P Polynomial.X := fun i ↦ by
  rcases eq_or_ne i 1 with rfl | hi
  · simp only [Polynomial.coeff_X_one]; exact RatFunc.isQLocalAt_one P
  · rw [Polynomial.coeff_X_of_ne_one hi]; exact RatFunc.isQLocalAt_zero P

/-- `CoeffDenomCoprime` for `Polynomial.X ^ m`. -/
theorem coeffDenomCoprime_X_pow (P : Polynomial ℚ) (m : ℕ) :
    CoeffDenomCoprime P (Polynomial.X ^ m) := fun i ↦ by
  simp only [Polynomial.coeff_X_pow]
  split_ifs
  · exact RatFunc.isQLocalAt_one P
  · exact RatFunc.isQLocalAt_zero P

/-- `CoeffDenomCoprime` is closed under addition. -/
theorem CoeffDenomCoprime.add {P : Polynomial ℚ} {F G : Polynomial (RatFunc ℚ)}
    (hF : CoeffDenomCoprime P F) (hG : CoeffDenomCoprime P G) :
    CoeffDenomCoprime P (F + G) := fun i ↦ by
  rw [Polynomial.coeff_add]
  exact (hF i).add (hG i)

/-- `CoeffDenomCoprime` is closed under negation. -/
theorem CoeffDenomCoprime.neg {P : Polynomial ℚ} {F : Polynomial (RatFunc ℚ)}
    (hF : CoeffDenomCoprime P F) : CoeffDenomCoprime P (-F) := fun i ↦ by
  rw [Polynomial.coeff_neg]
  exact (hF i).neg

/-- `CoeffDenomCoprime` is closed under subtraction. -/
theorem CoeffDenomCoprime.sub {P : Polynomial ℚ} {F G : Polynomial (RatFunc ℚ)}
    (hF : CoeffDenomCoprime P F) (hG : CoeffDenomCoprime P G) :
    CoeffDenomCoprime P (F - G) := by
  simpa only [sub_eq_add_neg] using hF.add hG.neg

/-- `CoeffDenomCoprime` is closed under multiplication. -/
theorem CoeffDenomCoprime.mul {P : Polynomial ℚ} {F G : Polynomial (RatFunc ℚ)}
    (hF : CoeffDenomCoprime P F) (hG : CoeffDenomCoprime P G) :
    CoeffDenomCoprime P (F * G) := fun i ↦ by
  rw [Polynomial.coeff_mul]
  exact RatFunc.IsQLocalAt.sum _ fun x _ ↦ (hF x.1).mul (hG x.2)

/-- `CoeffDenomCoprime` is closed under natural-number powers. -/
theorem CoeffDenomCoprime.pow {P : Polynomial ℚ} {F : Polynomial (RatFunc ℚ)}
    (hF : CoeffDenomCoprime P F) (k : ℕ) : CoeffDenomCoprime P (F ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using coeffDenomCoprime_one P
  | succ k ih => simpa only [pow_succ] using ih.mul hF

/-- `CoeffDenomCoprime` is closed under finite sums. -/
theorem coeffDenomCoprime_sum {ι : Type*} {P : Polynomial ℚ} (s : Finset ι)
    (F : ι → Polynomial (RatFunc ℚ)) (hF : ∀ i ∈ s, CoeffDenomCoprime P (F i)) :
    CoeffDenomCoprime P (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using coeffDenomCoprime_zero P
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

/-- `CoeffDenomCoprime` is closed under finite products. -/
theorem coeffDenomCoprime_prod {ι : Type*} {P : Polynomial ℚ} (s : Finset ι)
    (F : ι → Polynomial (RatFunc ℚ)) (hF : ∀ i ∈ s, CoeffDenomCoprime P (F i)) :
    CoeffDenomCoprime P (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using coeffDenomCoprime_one P
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (hF i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

/-- Evaluating a `CoeffDenomCoprime` polynomial at `1` yields a `P`-local rational function. -/
theorem CoeffDenomCoprime.eval_one {P : Polynomial ℚ} {F : Polynomial (RatFunc ℚ)}
    (hF : CoeffDenomCoprime P F) : RatFunc.IsQLocalAt P (F.eval 1) := by
  rw [Polynomial.eval_eq_sum_range]
  refine RatFunc.IsQLocalAt.sum _ fun i _ ↦ ?_
  simpa only [one_pow, mul_one] using hF i

/-- The $n$-th cyclotomic polynomial over `ℚ` is coprime to `X`. -/
theorem isCoprime_cyclotomic_X (n : ℕ) : IsCoprime (Polynomial.cyclotomic n ℚ) Polynomial.X := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Polynomial.cyclotomic_zero]; exact isCoprime_one_left
  rw [isCoprime_comm,
    (Polynomial.irreducible_X : Irreducible (Polynomial.X : Polynomial ℚ)).coprime_iff_not_dvd]
  intro hdvd
  have h1 : (Polynomial.X : Polynomial ℚ) ∣ Polynomial.X ^ n - 1 :=
    hdvd.trans (Polynomial.cyclotomic.dvd_X_pow_sub_one n ℚ)
  rw [Polynomial.X_dvd_iff] at h1
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, AddMonoidAlgebra.coeff_one_zero] at h1
  split_ifs at h1 with h0n
  · exact hn h0n.symm
  · norm_num at h1

/-- The $n$-th cyclotomic polynomial over `ℚ` is coprime to `X ^ m`. -/
theorem isCoprime_cyclotomic_X_pow (n m : ℕ) :
    IsCoprime (Polynomial.cyclotomic n ℚ) (Polynomial.X ^ m) :=
  (isCoprime_cyclotomic_X n).pow_right

/-- When `¬ n ∣ k`, `cyclotomic n ℚ` is coprime to `X ^ k - 1`. -/
theorem isCoprime_cyclotomic_X_pow_sub_one {n k : ℕ} (hnk : ¬ n ∣ k) :
    IsCoprime (Polynomial.cyclotomic n ℚ) (Polynomial.X ^ k - 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Polynomial.cyclotomic_zero]; exact isCoprime_one_left
  have hkpos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ hnk (hk0 ▸ dvd_zero n)
  rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one hkpos ℚ]
  refine IsCoprime.prod_right fun d hd ↦ Polynomial.cyclotomic.isCoprime_rat ?_
  rintro rfl
  exact hnk (Nat.dvd_of_mem_divisors hd)

/-- When `¬ n ∣ k`, `cyclotomic n ℚ` is coprime to `1 - X ^ k`. -/
private lemma isCoprime_cyclotomic_one_sub_X_pow {n k : ℕ} (hnk : ¬ n ∣ k) :
    IsCoprime (Polynomial.cyclotomic n ℚ) (1 - Polynomial.X ^ k) := by
  simpa only [neg_sub] using (isCoprime_cyclotomic_X_pow_sub_one hnk).neg_right

/-- When `¬ n ∣ k`, `cyclotomic n ℚ` is coprime to `QAnalogue.polyQInt ℚ k`. -/
theorem isCoprime_cyclotomic_polyQInt {n k : ℕ} (hnk : ¬ n ∣ k) :
    IsCoprime (Polynomial.cyclotomic n ℚ) (QAnalogue.polyQInt ℚ k) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [Polynomial.cyclotomic_zero]; exact isCoprime_one_left
  have hkpos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ hnk (hk0 ▸ dvd_zero n)
  rw [QAnalogue.polyQInt_eq_prod_cyclotomic ℚ hkpos]
  refine IsCoprime.prod_right fun d hd ↦ Polynomial.cyclotomic.isCoprime_rat ?_
  rintro rfl
  exact hnk (Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hd))

/-- For every integer `z`, both `.num` and `.denom` of `(RatFunc.X : RatFunc ℚ) ^ z` are
coprime to `Polynomial.cyclotomic n ℚ`. -/
theorem isCoprime_cyclotomic_X_zpow (n : ℕ) (z : ℤ) :
    IsCoprime (Polynomial.cyclotomic n ℚ) ((RatFunc.X : RatFunc ℚ) ^ z).num ∧
      IsCoprime (Polynomial.cyclotomic n ℚ) ((RatFunc.X : RatFunc ℚ) ^ z).denom := by
  cases z with
  | ofNat m =>
    have heq : (RatFunc.X : RatFunc ℚ) ^ (m : ℤ) =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ m) /
          algebraMap (Polynomial ℚ) (RatFunc ℚ) 1 := by
      simp [RatFunc.algebraMap_X]
    exact isCoprime_num_denom_div one_ne_zero (isCoprime_cyclotomic_X_pow n m) isCoprime_one_right
      heq
  | negSucc m =>
    have heq : (RatFunc.X : RatFunc ℚ) ^ (Int.negSucc m) =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) 1 /
          algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ (m + 1)) := by
      rw [Int.negSucc_eq, ← Nat.cast_succ, zpow_neg, zpow_natCast, map_one, map_pow,
        RatFunc.algebraMap_X, one_div]
    exact isCoprime_num_denom_div (pow_ne_zero _ Polynomial.X_ne_zero) isCoprime_one_right
      (isCoprime_cyclotomic_X_pow n (m + 1)) heq

/-- When `¬ (n : ℤ) ∣ z`, both `.num` and `.denom` of `1 - (RatFunc.X : RatFunc ℚ) ^ z` are
coprime to `Polynomial.cyclotomic n ℚ`. -/
theorem isCoprime_cyclotomic_one_sub_X_zpow {n : ℕ} {z : ℤ} (hnz : ¬ (n : ℤ) ∣ z) :
    IsCoprime (Polynomial.cyclotomic n ℚ) (1 - (RatFunc.X : RatFunc ℚ) ^ z).num ∧
      IsCoprime (Polynomial.cyclotomic n ℚ) (1 - (RatFunc.X : RatFunc ℚ) ^ z).denom := by
  cases z with
  | ofNat m =>
    have hnk : ¬ n ∣ m := fun h ↦ hnz (Int.natCast_dvd_natCast.mpr h)
    have heq : 1 - (RatFunc.X : RatFunc ℚ) ^ (m : ℤ) =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (1 - Polynomial.X ^ m) /
          algebraMap (Polynomial ℚ) (RatFunc ℚ) 1 := by
      simp [RatFunc.algebraMap_X]
    exact isCoprime_num_denom_div one_ne_zero (isCoprime_cyclotomic_one_sub_X_pow hnk)
      isCoprime_one_right heq
  | negSucc m =>
    have hnk : ¬ n ∣ m + 1 := fun h ↦ hnz (by
      rw [Int.negSucc_eq]
      exact dvd_neg.mpr (Int.natCast_dvd_natCast.mpr h))
    have heq : 1 - (RatFunc.X : RatFunc ℚ) ^ (Int.negSucc m) =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ (m + 1) - 1) /
          algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ (m + 1)) := by
      rw [Int.negSucc_eq, ← Nat.cast_succ, zpow_neg, zpow_natCast, map_sub, map_one, map_pow,
        RatFunc.algebraMap_X]
      have hx : (RatFunc.X : RatFunc ℚ) ^ (m + 1) ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
      field_simp [hx]
    exact isCoprime_num_denom_div (pow_ne_zero _ Polynomial.X_ne_zero)
      (isCoprime_cyclotomic_X_pow_sub_one hnk) (isCoprime_cyclotomic_X_pow n (m + 1)) heq

/-- If none of `r + d * j` (`0 ≤ j < k`) is divisible by `n`, then both `.num` and `.denom` of
`TauCeti.qPochhammer (RatFunc.X ^ r) (RatFunc.X ^ d) k` are coprime to `cyclotomic n ℚ`. -/
theorem isCoprime_cyclotomic_qPochhammer_X_zpow {n d k : ℕ} {r : ℤ}
    (h : ∀ j < k, ¬ (n : ℤ) ∣ r + (d : ℤ) * (j : ℤ)) :
    IsCoprime (Polynomial.cyclotomic n ℚ)
        (TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ r)
          ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k).num ∧
      IsCoprime (Polynomial.cyclotomic n ℚ)
        (TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ r)
          ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k).denom := by
  rw [TauCeti.qPochhammer_def]
  refine isCoprime_num_denom_prod (Finset.range k) _ fun j hj ↦ ?_
  have hjlt : j < k := Finset.mem_range.mp hj
  have hpow : ((RatFunc.X : RatFunc ℚ) ^ r) * ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) ^ j =
      (RatFunc.X : RatFunc ℚ) ^ (r + (d : ℤ) * (j : ℤ)) := by
    rw [← zpow_natCast ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) j,
      ← zpow_mul (RatFunc.X : RatFunc ℚ) (d : ℤ) (j : ℤ),
      ← zpow_add₀ RatFunc.X_ne_zero]
  rw [hpow]
  exact isCoprime_cyclotomic_one_sub_X_zpow (h j hjlt)

/-- For `gcd d n = 1` and `k < n`, `(q^d; q^d)_k` in `RatFunc ℚ` has both `.num` and `.denom`
coprime to `cyclotomic n ℚ`. -/
theorem isCoprime_cyclotomic_qPochhammer_base {n d k : ℕ} (hcop : d.Coprime n) (hk : k < n) :
    IsCoprime (Polynomial.cyclotomic n ℚ)
        (TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ))
          ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k).num ∧
      IsCoprime (Polynomial.cyclotomic n ℚ)
        (TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ))
          ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k).denom := by
  refine isCoprime_cyclotomic_qPochhammer_X_zpow fun j hj hdvd ↦ ?_
  have hdvd' : n ∣ d * (j + 1) := by
    have heq : (d : ℤ) + (d : ℤ) * (j : ℤ) = ((d * (j + 1) : ℕ) : ℤ) := by push_cast; ring
    rw [heq, Int.natCast_dvd_natCast] at hdvd
    exact hdvd
  have hnj : n ∣ j + 1 := hcop.symm.dvd_of_dvd_mul_left hdvd'
  have hj1 : j + 1 < n := by omega
  exact absurd (Nat.le_of_dvd (Nat.succ_pos j) hnj) (not_le_of_gt hj1)

/-- `RatFunc.X ^ z = 1` in `RatFunc ℚ` holds if and only if `z = 0`. -/
@[simp]
theorem ratFunc_X_zpow_eq_one_iff (z : ℤ) : (RatFunc.X : RatFunc ℚ) ^ z = 1 ↔ z = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  cases z with
  | ofNat m =>
    have hpoly : (Polynomial.X : Polynomial ℚ) ^ m = 1 := by
      apply RatFunc.algebraMap_injective ℚ
      simpa only [Int.ofNat_eq_natCast, zpow_natCast, map_pow, RatFunc.algebraMap_X, map_one]
        using h
    have hdeg := congrArg Polynomial.natDegree hpoly
    simp at hdeg
    simp [hdeg]
  | negSucc m =>
    rw [Int.negSucc_eq, ← Nat.cast_succ, zpow_neg, zpow_natCast] at h
    have hinv : (RatFunc.X : RatFunc ℚ) ^ (m + 1) = 1 := by
      have h1 := congrArg Inv.inv h
      simpa only [inv_inv, inv_one] using h1
    have hpoly : (Polynomial.X : Polynomial ℚ) ^ (m + 1) = 1 := by
      apply RatFunc.algebraMap_injective ℚ
      simpa only [map_pow, RatFunc.algebraMap_X, map_one] using hinv
    have hdeg := congrArg Polynomial.natDegree hpoly
    simp at hdeg

/-- `1 - RatFunc.X ^ z ≠ 0` whenever `z ≠ 0`. -/
theorem one_sub_ratFunc_X_zpow_ne_zero {z : ℤ} (hz : z ≠ 0) :
    1 - (RatFunc.X : RatFunc ℚ) ^ z ≠ 0 :=
  sub_ne_zero.mpr (Ne.symm (mt (ratFunc_X_zpow_eq_one_iff z).mp hz))

/-- `TauCeti.qPochhammer (RatFunc.X ^ r) (RatFunc.X ^ d) k ≠ 0` whenever no exponent
`r + d * j` (`0 ≤ j < k`) vanishes. -/
theorem qPochhammer_X_zpow_ne_zero {d k : ℕ} {r : ℤ}
    (h : ∀ j < k, r + (d : ℤ) * (j : ℤ) ≠ 0) :
    TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ r)
      ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k ≠ 0 := by
  rw [TauCeti.qPochhammer_def, Finset.prod_ne_zero_iff]
  intro j hj
  have hpow : ((RatFunc.X : RatFunc ℚ) ^ r) * ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) ^ j =
      (RatFunc.X : RatFunc ℚ) ^ (r + (d : ℤ) * (j : ℤ)) := by
    rw [← zpow_natCast ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) j,
      ← zpow_mul (RatFunc.X : RatFunc ℚ) (d : ℤ) (j : ℤ),
      ← zpow_add₀ RatFunc.X_ne_zero]
  rw [hpow]
  exact one_sub_ratFunc_X_zpow_ne_zero (h j (Finset.mem_range.mp hj))

end CyclotomicCoprime

end Papers.arxiv_2304_00960

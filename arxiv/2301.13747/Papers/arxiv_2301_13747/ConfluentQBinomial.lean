module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Said Zriaa, Mohammed Mouçouf, "Algebraic
   identities on q-harmonic numbers and q-binomial coefficients", arXiv:2301.13747,
   https://arxiv.org/abs/2301.13747v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.BellPartialFraction
public import PaperLib.NumberTheory.Harmonic.QHarmonic

/-!
# Confluent Partial Fractions, $q$-Binomial Bell Expansions, and Asymptotic Residues

This module formalizes the general confluent partial fraction decomposition and its
specialization to geometric nodes $\{1, q^{-1}, \dots, q^{-n}\}$ from Section 2 of Said Zriaa
and Mohammed Mouçouf, *"Algebraic identities on q-harmonic numbers and q-binomial coefficients"*
(`arXiv:2301.13747v1`).

## Main declarations

* `Papers.arxiv_2301_13747.thm_confluentPartialFraction` and
  `Papers.arxiv_2301_13747.thm_confluentPartialFraction_complex`: confluent partial fraction
  decomposition via complete exponential Bell polynomials (Theorem 2.1).
* `Papers.arxiv_2301_13747.confluentNodeSeq_inv_pow_eq`,
  `Papers.arxiv_2301_13747.confluentNodeSeq_inv_pow_one`, and
  `Papers.arxiv_2301_13747.thm_qBinomialBellPartialFraction`: $q$-binomial Bell polynomial partial
  fraction decomposition at nodes $\alpha_i = q^{-i}$ (Theorem 2.2).
* `Papers.arxiv_2301_13747.cor_qBinomialDoublePolePartialFraction`: double-pole ($m = 2$)
  $q$-binomial partial fraction expansion in terms of $q$-harmonic numbers (Corollary 2.3).
* `Papers.arxiv_2301_13747.cor_qBinomialBellPartialFraction_monomial`,
  `Papers.arxiv_2301_13747.cor_qBinomialBellPartialFraction_one`, and
  `Papers.arxiv_2301_13747.cor_qBinomialSimplePolePartialFraction`: monomial, unit, and
  simple-pole ($m = 1$) specializations (Corollaries 2.8, 2.9, and 2.10).
* `Papers.arxiv_2301_13747.thm_qBinomialBellAsymptoticResidue`,
  `Papers.arxiv_2301_13747.cor_qBinomialSimplePoleResidue`,
  `Papers.arxiv_2301_13747.id_qEulerAlternatingSum`,
  `Papers.arxiv_2301_13747.id_eulerAlternatingSum`,
  `Papers.arxiv_2301_13747.tendsto_id_qEulerAlternatingSum_lhs`,
  `Papers.arxiv_2301_13747.tendsto_id_qEulerAlternatingSum_rhs`, and
  `Papers.arxiv_2301_13747.cor_qBinomialDoublePoleResidue`: asymptotic residue extraction at
  degree $m(n+1) - 1$, the $q$-analog of Euler's finite-difference formula with its $q \to 1$
  limit, and the double-pole residue formula (Theorem 2.11, Corollary 2.12, Identity 2.13, and
  Corollary 2.14).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2301.13747v1`, Section 2):
* Theorem 2.1: `thm_confluentPartialFraction`,
  `thm_confluentPartialFraction_complex`.
* Theorem 2.2: `confluentNodeSeq_inv_pow_eq`,
  `confluentNodeSeq_inv_pow_one`, `thm_qBinomialBellPartialFraction`.
* Corollary 2.3: `cor_qBinomialDoublePolePartialFraction`.
* Corollary 2.8: `cor_qBinomialBellPartialFraction_monomial`.
* Corollary 2.9: `cor_qBinomialBellPartialFraction_one`.
* Corollary 2.10: `cor_qBinomialSimplePolePartialFraction`.
* Theorem 2.11: `thm_qBinomialBellAsymptoticResidue`.
* Corollary 2.12: `cor_qBinomialSimplePoleResidue`.
* Identity 2.13: `id_qEulerAlternatingSum`, `id_eulerAlternatingSum`,
  `tendsto_id_qEulerAlternatingSum_lhs`, `tendsto_id_qEulerAlternatingSum_rhs`.
* Corollary 2.14: `cor_qBinomialDoublePoleResidue`.

## Formalization Notes

None for the results formalized in this file.
-/

public section

namespace Papers.arxiv_2301_13747

open Finset
open scoped Polynomial

section GeometricNodeHelpers

variable {K : Type*} [Field K]

private lemma injOn_inv_pow {q : K} (hq0 : q ≠ 0) {n : ℕ}
    (hqk : ∀ k ∈ Icc 1 n, q ^ k ≠ 1) :
    Set.InjOn (fun i : ℕ ↦ (q ^ i)⁻¹) (Icc 0 n) := by
  intro a ha b hb hab
  have hqab : q ^ a = q ^ b := inv_injective hab
  rcases le_total a b with hle | hle
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · exfalso
      have hb_le : a + d ≤ n := (mem_Icc.mp hb).2
      have hqd : q ^ d = 1 := by
        apply mul_left_cancel₀ (pow_ne_zero a hq0)
        rw [← pow_add, mul_one, hqab]
      exact hqk d (mem_Icc.mpr ⟨hd, by omega⟩) hqd
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · exfalso
      have ha_le : b + d ≤ n := (mem_Icc.mp ha).2
      have hqd : q ^ d = 1 := by
        apply mul_left_cancel₀ (pow_ne_zero b hq0)
        rw [← pow_add, mul_one, ← hqab]
      exact hqk d (mem_Icc.mpr ⟨hd, by omega⟩) hqd

private lemma inv_pow_sub_inv_pow_eq {q : K} (hq0 : q ≠ 0) (j i : ℕ) :
    (q ^ j)⁻¹ - (q ^ i)⁻¹ = (q ^ j)⁻¹ * (1 - q ^ ((j : ℤ) - (i : ℤ))) := by
  have hqj : q ^ j ≠ 0 := pow_ne_zero j hq0
  have hqi : q ^ i ≠ 0 := pow_ne_zero i hq0
  rw [zpow_sub₀ hq0, zpow_natCast, zpow_natCast]
  field_simp [hqj, hqi]

private lemma deletedInvProd_inv_pow_eq {q : K} (hq0 : q ≠ 0) {j n : ℕ} (hjn : j ≤ n)
    (hqk : ∀ k ∈ Icc 1 n, q ^ k ≠ 1) (m : ℕ) :
    Combinatorics.deletedInvProd (Icc 0 n) (fun i : ℕ ↦ (q ^ i)⁻¹) j m ((q ^ j)⁻¹) =
      (-1 : K) ^ (m * (n - j)) * q ^ (m * ((n + 1).choose 2 + j.choose 2)) *
        QAnalogue.qBinom q n j ^ m / TauCeti.qPochhammer q q n ^ m := by
  rw [Combinatorics.deletedInvProd_eq_inv_prod]
  have hprod :
      (∏ i ∈ (Icc 0 n).erase j, ((q ^ j)⁻¹ - (q ^ i)⁻¹) ^ m) =
        (∏ i ∈ (Icc 0 n).erase j, ((q ^ j)⁻¹ - (q ^ i)⁻¹)) ^ m :=
    Finset.prod_pow _ m _
  rw [hprod, Harmonic.prod_inv_pow_sub_inv_pow hq0 hjn hqk, mul_pow, mul_pow, div_pow,
    mul_inv, mul_inv, inv_div, inv_pow, inv_inv, ← pow_mul, ← pow_mul]
  have hsign : ((-1 : K) ^ ((n - j) * m))⁻¹ = (-1 : K) ^ (m * (n - j)) := by
    rw [← inv_pow, inv_neg, inv_one, mul_comm]
  rw [hsign, mul_comm ((n + 1).choose 2 + j.choose 2) m]
  ring

private lemma sub_inv_pow_pow_eq {q : K} (hq0 : q ≠ 0) (x : K) (j r : ℕ) :
    (x - (q ^ j)⁻¹) ^ r =
      (-1 : K) ^ r * (q ^ (j * r))⁻¹ * (1 - x * q ^ j) ^ r := by
  have hqj : q ^ j ≠ 0 := pow_ne_zero j hq0
  have h1 : x - (q ^ j)⁻¹ = (-1 : K) * (q ^ j)⁻¹ * (1 - x * q ^ j) := by
    field_simp [hqj]; ring
  rw [h1, mul_pow, mul_pow, inv_pow, ← pow_mul]

private lemma sign_confluent_qBinom (m n j i k : ℕ) (hjn : j ≤ n) (hik : i + k ≤ m) :
    (-1 : K) ^ k * (-1 : K) ^ (m * (n - j)) * (-1 : K) ^ (m * (n + 1)) /
      (-1 : K) ^ (m - i - k) = (-1 : K) ^ (m * j + i) := by
  have hinv : ((-1 : K) ^ (m - i - k))⁻¹ = (-1 : K) ^ (m - i - k) := by
    rw [← inv_pow, inv_neg, inv_one]
  rw [div_eq_mul_inv, hinv, ← pow_add, ← pow_add, ← pow_add]
  have hexp :
      k + m * (n - j) + m * (n + 1) + (m - i - k) + (m * j + i) =
        2 * (m * n + m) := by
    have hmnj : m * (n - j) + m * j = m * n := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hjn]
    have hmn1 : m * (n + 1) = m * n + m := Nat.mul_succ m n
    have hik' : (m - i - k) + i + k = m := by omega
    linarith
  have hsq : (-1 : K) ^ (k + m * (n - j) + m * (n + 1) + (m - i - k)) *
      (-1 : K) ^ (m * j + i) = 1 := by
    rw [← pow_add, hexp, pow_mul]
    norm_num
  have hself : (-1 : K) ^ (m * j + i) * (-1 : K) ^ (m * j + i) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc
    (-1 : K) ^ (k + m * (n - j) + m * (n + 1) + (m - i - k))
      = (-1 : K) ^ (k + m * (n - j) + m * (n + 1) + (m - i - k)) *
          ((-1 : K) ^ (m * j + i) * (-1 : K) ^ (m * j + i)) := by rw [hself, mul_one]
    _ = ((-1 : K) ^ (k + m * (n - j) + m * (n + 1) + (m - i - k)) *
          (-1 : K) ^ (m * j + i)) * (-1 : K) ^ (m * j + i) := by ring
    _ = (-1 : K) ^ (m * j + i) := by rw [hsq, one_mul]

private lemma qpow_confluent_qBinom {q : K} (hq0 : q ≠ 0) (m n j i k : ℕ) (hik : i + k ≤ m) :
    q ^ (m * ((n + 1).choose 2 + j.choose 2)) *
      (q ^ (m * (n + 1).choose 2))⁻¹ /
      (q ^ (j * (m - i - k)))⁻¹ =
        q ^ (m * (j + 1).choose 2) / q ^ (j * (i + k)) := by
  have hq_ne : ∀ r : ℕ, q ^ r ≠ 0 := fun r ↦ pow_ne_zero r hq0
  rw [div_inv_eq_mul, div_eq_mul_inv]
  have h1 :
      q ^ (m * ((n + 1).choose 2 + j.choose 2)) * (q ^ (m * (n + 1).choose 2))⁻¹ =
        q ^ (m * j.choose 2) := by
    rw [Nat.mul_add, pow_add, mul_right_comm, mul_inv_cancel₀ (hq_ne _), one_mul]
  rw [h1, ← pow_add]
  have hchoose : (j + 1).choose 2 = j.choose 2 + j := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  have hexp : m * j.choose 2 + j * (m - i - k) + j * (i + k) = m * (j + 1).choose 2 := by
    have hj_id : j * (m - i - k) + j * (i + k) = m * j := by
      rw [← Nat.mul_add, Nat.sub_sub, Nat.sub_add_cancel hik, mul_comm]
    rw [hchoose, Nat.mul_add m (j.choose 2) j, ← hj_id, add_assoc]
  rw [← hexp, pow_add q (m * j.choose 2 + j * (m - i - k)) (j * (i + k)),
    mul_assoc, mul_inv_cancel₀ (hq_ne _), mul_one]

end GeometricNodeHelpers

section ConfluentAndQBinomial

/-! ### Confluent Partial Fractions and $q$-Binomial Bell Expansions -/

/-- **Theorem 2.1 (`thm: ccc`)**: Confluent partial fraction decomposition via complete exponential
Bell polynomials over any field `K` of characteristic zero for nodes $\alpha_1, \dots, \alpha_s$
indexed by `Finset.Icc 1 s`. -/
theorem thm_confluentPartialFraction {K : Type*} [Field K] [CharZero K] {s m : ℕ}
    {α : ℕ → K} (hα : Set.InjOn α (Icc 1 s)) {Q : Polynomial K}
    (hdeg : Q.degree < (((Icc 1 s).card * m : ℕ) : WithBot ℕ)) {x : K}
    (hx : ∀ i ∈ Icc 1 s, x ≠ α i) :
    Q.eval x / (∏ i ∈ Icc 1 s, (x - α i) ^ m) =
      ∑ j ∈ Icc 1 s, ∑ i ∈ range m, ∑ k ∈ range (m - i),
        (-1 : K) ^ k * Combinatorics.deletedInvProd (Icc 1 s) α j m (α j) *
          Combinatorics.completeBellPoly k (Combinatorics.confluentNodeSeq (Icc 1 s) α j m) *
          (Polynomial.derivative^[i] Q).eval (α j) /
          ((i.factorial : K) * (k.factorial : K) * (x - α j) ^ (m - i - k)) :=
  Combinatorics.eval_div_prod_sub_pow_eq_sum_completeBellPoly hα hdeg hx

/-- **Theorem 2.1 (`thm: ccc`) over $\mathbb{C}$**: Complex confluent partial fraction
decomposition for distinct $\alpha_1, \dots, \alpha_s \in \mathbb{C}$ and $\deg(Q) < \deg(P)$. -/
theorem thm_confluentPartialFraction_complex {s m : ℕ} {α : ℕ → ℂ}
    (hα : Set.InjOn α (Icc 1 s)) {Q : Polynomial ℂ}
    (hdeg : Q.degree < (∏ i ∈ Icc 1 s, (Polynomial.X - Polynomial.C (α i)) ^ m).degree)
    {x : ℂ} (hx : ∀ i ∈ Icc 1 s, x ≠ α i) :
    Q.eval x / (∏ i ∈ Icc 1 s, (Polynomial.X - Polynomial.C (α i)) ^ m).eval x =
      ∑ j ∈ Icc 1 s, ∑ i ∈ range m, ∑ k ∈ range (m - i),
        (-1 : ℂ) ^ k * Combinatorics.deletedInvProd (Icc 1 s) α j m (α j) *
          Combinatorics.completeBellPoly k (Combinatorics.confluentNodeSeq (Icc 1 s) α j m) *
          (Polynomial.derivative^[i] Q).eval (α j) /
          ((i.factorial : ℂ) * (k.factorial : ℂ) * (x - α j) ^ (m - i - k)) :=
  Combinatorics.eval_div_prod_pow_eq_sum_completeBellPoly hα hdeg hx

/-- Auxiliary node sequence evaluation in **Theorem 2.2 (`thm: bbbb`)**: for geometric nodes
$\alpha_i = q^{-i}$ ($0 \le i \le n$) and $l \ge 1$,
$x_l = m(l - 1)! \sum_{i = 0, i \neq j}^n \frac{q^{jl}}{(1 - q^{j - i})^l}$. -/
theorem confluentNodeSeq_inv_pow_eq {K : Type*} [Field K] {q : K} (hq0 : q ≠ 0)
    (m n j l : ℕ) (hl : 1 ≤ l) :
    Combinatorics.confluentNodeSeq (Icc 0 n) (fun i : ℕ ↦ (q ^ i)⁻¹) j m l =
      (m : K) * ((l - 1).factorial : K) *
        ∑ i ∈ (Icc 0 n).erase j, q ^ (j * l) / (1 - q ^ ((j : ℤ) - (i : ℤ))) ^ l := by
  rw [Combinatorics.confluentNodeSeq_of_pos _ _ _ _ hl]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [inv_pow_sub_inv_pow_eq hq0 j i, mul_pow, inv_pow, ← pow_mul, one_div, mul_inv, inv_inv,
    div_eq_mul_inv, mul_comm]

/-- First auxiliary node sequence entry $x_1$ in **Theorem 2.2 (`thm: bbbb`)**:
$x_1 = \frac{q^j m}{1 - q}\bigl(\mathcal{H}_j(q) - q \mathcal{H}_{n - j}(q^{-1})\bigr)$. -/
theorem confluentNodeSeq_inv_pow_one {K : Type*} [Field K] {q : K} (hq0 : q ≠ 0)
    (hq1 : q ≠ 1) {j n : ℕ} (hjn : j ≤ n) (hqk : ∀ k ∈ Icc 1 n, q ^ k ≠ 1) (m : ℕ) :
    Combinatorics.confluentNodeSeq (Icc 0 n) (fun i : ℕ ↦ (q ^ i)⁻¹) j m 1 =
      q ^ j * (m : K) / (1 - q) *
        (Harmonic.qHarmonic j q - q * Harmonic.qHarmonic (n - j) q⁻¹) := by
  rw [Combinatorics.confluentNodeSeq_of_pos _ _ _ _ le_rfl]
  simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one, pow_one]
  exact Harmonic.mul_sum_one_div_inv_pow_sub (m : K) hq0 hq1 hjn hqk

/-- **Theorem 2.2 (`thm: bbbb`)**: Confluent $q$-binomial partial fraction expansion via complete
exponential Bell polynomials for $\deg(Q) < (n + 1)m$. -/
theorem thm_qBinomialBellPartialFraction {K : Type*} [Field K] [CharZero K] {m n : ℕ}
    {q : K} (hq0 : q ≠ 0) (hqk : ∀ k ∈ Icc 1 n, q ^ k ≠ 1) {Q : Polynomial K}
    (hdeg : Q.degree < (((n + 1) * m : ℕ) : WithBot ℕ)) {x : K}
    (hx : ∀ j ∈ Icc 0 n, 1 - x * q ^ j ≠ 0) :
    TauCeti.qPochhammer q q n ^ m * Q.eval x / TauCeti.qPochhammer x q (n + 1) ^ m =
      ∑ j ∈ Icc 0 n,
        QAnalogue.qBinom q n j ^ m * q ^ (m * (j + 1).choose 2) *
          ∑ i ∈ range m, ∑ k ∈ range (m - i),
            (-1 : K) ^ (m * j + i) *
              Combinatorics.completeBellPoly k
                (Combinatorics.confluentNodeSeq (Icc 0 n) (fun r : ℕ ↦ (q ^ r)⁻¹) j m) *
              (Polynomial.derivative^[i] Q).eval ((q ^ j)⁻¹) /
              ((i.factorial : K) * (k.factorial : K) * q ^ (j * (i + k)) *
                (1 - x * q ^ j) ^ (m - i - k)) := by
  let α : ℕ → K := fun r ↦ (q ^ r)⁻¹
  have hα : Set.InjOn α (Icc 0 n) := injOn_inv_pow hq0 hqk
  have hcard : (Icc 0 n).card = n + 1 := by simp
  have hdeg' : Q.degree < (((Icc 0 n).card * m : ℕ) : WithBot ℕ) := by
    simpa [hcard] using hdeg
  have hx' : ∀ j ∈ Icc 0 n, x ≠ α j := by
    intro j hj heq
    apply hx j hj
    rw [heq, inv_mul_cancel₀ (pow_ne_zero j hq0), sub_self]
  have hpf := Combinatorics.eval_div_prod_sub_pow_eq_sum_completeBellPoly hα hdeg' hx'
  have hden :
      (∏ i ∈ Icc 0 n, (x - α i) ^ m) =
        (-1 : K) ^ (m * (n + 1)) * (q ^ (m * (n + 1).choose 2))⁻¹ *
          TauCeti.qPochhammer x q (n + 1) ^ m := by
    rw [Finset.prod_pow, Harmonic.prod_sub_inv_pow hq0 x n, mul_pow, mul_pow, ← pow_mul, inv_pow,
      ← pow_mul, mul_comm (n + 1) m, mul_comm ((n + 1).choose 2) m]
  have hscale :
      TauCeti.qPochhammer q q n ^ m * Q.eval x / TauCeti.qPochhammer x q (n + 1) ^ m =
        (Q.eval x / ∏ i ∈ Icc 0 n, (x - α i) ^ m) *
          ((-1 : K) ^ (m * (n + 1)) * (q ^ (m * (n + 1).choose 2))⁻¹ *
            TauCeti.qPochhammer q q n ^ m) := by
    rw [hden]
    have hq_ne : q ^ (m * (n + 1).choose 2) ≠ 0 := pow_ne_zero _ hq0
    have hsign_ne : (-1 : K) ^ (m * (n + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [hq_ne, hsign_ne]
  rw [hscale, hpf, sum_mul]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := (mem_Icc.mp hj).2
  have hg := deletedInvProd_inv_pow_eq hq0 hjn hqk m
  rw [sum_mul, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [sum_mul, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hik : i + k ≤ m := by
    have hk' := mem_range.mp hk
    have hi' := mem_range.mp hi
    omega
  rw [hg, sub_inv_pow_pow_eq hq0 x j (m - i - k)]
  have hsign := sign_confluent_qBinom (K := K) m n j i k hjn hik
  have hqp := qpow_confluent_qBinom hq0 m n j i k hik
  have hqpoch : TauCeti.qPochhammer q q n ^ m ≠ 0 :=
    pow_ne_zero m (Harmonic.qPochhammer_self_ne_zero_of_pow_ne_one le_rfl hqk)
  have hq1 : q ^ (m * (n + 1).choose 2) ≠ 0 := pow_ne_zero _ hq0
  have hq2 : q ^ (j * (m - i - k)) ≠ 0 := pow_ne_zero _ hq0
  have hq3 : q ^ (j * (i + k)) ≠ 0 := pow_ne_zero _ hq0
  have hs1 : (-1 : K) ^ (m - i - k) ≠ 0 := pow_ne_zero _ (by norm_num)
  calc
    (-1 : K) ^ k *
          ((-1 : K) ^ (m * (n - j)) * q ^ (m * ((n + 1).choose 2 + j.choose 2)) *
            QAnalogue.qBinom q n j ^ m / TauCeti.qPochhammer q q n ^ m) *
          Combinatorics.completeBellPoly k (Combinatorics.confluentNodeSeq (Icc 0 n) α j m) *
          (Polynomial.derivative^[i] Q).eval (α j) /
          ((i.factorial : K) * (k.factorial : K) *
            ((-1 : K) ^ (m - i - k) * (q ^ (j * (m - i - k)))⁻¹ *
              (1 - x * q ^ j) ^ (m - i - k))) *
          ((-1 : K) ^ (m * (n + 1)) * (q ^ (m * (n + 1).choose 2))⁻¹ *
            TauCeti.qPochhammer q q n ^ m)
      = QAnalogue.qBinom q n j ^ m *
          (q ^ (m * ((n + 1).choose 2 + j.choose 2)) * (q ^ (m * (n + 1).choose 2))⁻¹ /
            (q ^ (j * (m - i - k)))⁻¹) *
          ((-1 : K) ^ k * (-1 : K) ^ (m * (n - j)) * (-1 : K) ^ (m * (n + 1)) /
            (-1 : K) ^ (m - i - k)) *
          Combinatorics.completeBellPoly k (Combinatorics.confluentNodeSeq (Icc 0 n) α j m) *
          (Polynomial.derivative^[i] Q).eval ((q ^ j)⁻¹) /
          ((i.factorial : K) * (k.factorial : K) * (1 - x * q ^ j) ^ (m - i - k)) := by
        dsimp only [α]
        field_simp [hqpoch, hq1, hq2, hs1]
    _ = QAnalogue.qBinom q n j ^ m *
          (q ^ (m * (j + 1).choose 2) / q ^ (j * (i + k))) *
          (-1 : K) ^ (m * j + i) *
          Combinatorics.completeBellPoly k (Combinatorics.confluentNodeSeq (Icc 0 n) α j m) *
          (Polynomial.derivative^[i] Q).eval ((q ^ j)⁻¹) /
          ((i.factorial : K) * (k.factorial : K) * (1 - x * q ^ j) ^ (m - i - k)) := by
        rw [hqp, hsign]
    _ = QAnalogue.qBinom q n j ^ m * q ^ (m * (j + 1).choose 2) *
          ((-1 : K) ^ (m * j + i) *
            Combinatorics.completeBellPoly k (Combinatorics.confluentNodeSeq (Icc 0 n) α j m) *
            (Polynomial.derivative^[i] Q).eval ((q ^ j)⁻¹) /
            ((i.factorial : K) * (k.factorial : K) * q ^ (j * (i + k)) *
              (1 - x * q ^ j) ^ (m - i - k))) := by
        field_simp [hq3]

/-- **Corollary 2.3 (`cor: algebaric`)**: Double-pole ($m = 2$) $q$-binomial partial fraction
expansion for $\deg(Q) < 2(n + 1)$ in terms of $q$-harmonic numbers. -/
theorem cor_qBinomialDoublePolePartialFraction {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hqk : ∀ k ∈ Icc 1 n, q ^ k ≠ 1)
    {Q : Polynomial K} (hdeg : Q.degree < ((2 * (n + 1) : ℕ) : WithBot ℕ)) {x : K}
    (hx : ∀ j ∈ Icc 0 n, 1 - x * q ^ j ≠ 0) :
    TauCeti.qPochhammer q q n ^ 2 * Q.eval x / TauCeti.qPochhammer x q (n + 1) ^ 2 =
      ∑ j ∈ Icc 0 n,
        QAnalogue.qBinom q n j ^ 2 * q ^ (j * (j + 1)) *
          (Q.eval ((q ^ j)⁻¹) / (1 - x * q ^ j) ^ 2 -
            (q ^ j)⁻¹ * (Polynomial.derivative Q).eval ((q ^ j)⁻¹) / (1 - x * q ^ j) +
            2 * Q.eval ((q ^ j)⁻¹) / (1 - x * q ^ j) *
              ((Harmonic.qHarmonic j q - q * Harmonic.qHarmonic (n - j) q⁻¹) / (1 - q))) := by
  have hdeg' : Q.degree < (((n + 1) * 2 : ℕ) : WithBot ℕ) := by
    simpa [mul_comm] using hdeg
  rw [thm_qBinomialBellPartialFraction hq0 hqk hdeg' hx]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := (mem_Icc.mp hj).2
  have hchoose : 2 * (j + 1).choose 2 = j * (j + 1) := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (j + 1) j,
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self j))]
  have hx1 := confluentNodeSeq_inv_pow_one hq0 hq1 hjn hqk 2
  have hsign_even : (-1 : K) ^ (2 * j) = 1 := by rw [pow_mul]; norm_num
  have hsign_odd : (-1 : K) ^ (2 * j + 1) = -1 := by rw [pow_add, hsign_even]; norm_num
  have hq_ne : q ^ j ≠ 0 := pow_ne_zero j hq0
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  have hxq : 1 - x * q ^ j ≠ 0 := hx j hj
  rw [hchoose]
  congr 1
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  rw [show (2 - 0 : ℕ) = 2 by rfl, show (2 - 1 : ℕ) = 1 by rfl]
  rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_one]
  rw [show (2 * j + 0 : ℕ) = 2 * j by rfl]
  simp only [Function.iterate_zero, id_eq, Function.iterate_one, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, mul_zero, pow_zero, mul_one, add_zero, zero_add,
    Combinatorics.completeBellPoly_zero, Combinatorics.completeBellPoly_one, hx1,
    hsign_even, hsign_odd]
  generalize Q.eval ((q ^ j)⁻¹) = aQ
  generalize (Polynomial.derivative Q).eval ((q ^ j)⁻¹) = dQ
  generalize Harmonic.qHarmonic j q - q * Harmonic.qHarmonic (n - j) q⁻¹ = dH
  field_simp [hq_ne, h1q, hxq]
  ring

/-- **Corollary 2.8**: Specialization of Theorem 2.2 to a monomial $Q(x) = x^l$ with
$0 \le l < (n + 1)m$. -/
theorem cor_qBinomialBellPartialFraction_monomial {K : Type*} [Field K] [CharZero K]
    {m n l : ℕ} (hl : l < (n + 1) * m) {q : K} (hq0 : q ≠ 0)
    (hqk : ∀ k ∈ Icc 1 n, q ^ k ≠ 1) {x : K}
    (hx : ∀ j ∈ Icc 0 n, 1 - x * q ^ j ≠ 0) :
    TauCeti.qPochhammer q q n ^ m * x ^ l / TauCeti.qPochhammer x q (n + 1) ^ m =
      ∑ j ∈ Icc 0 n,
        QAnalogue.qBinom q n j ^ m * q ^ (m * (j + 1).choose 2) *
          ∑ i ∈ range m, ∑ k ∈ range (m - i),
            (l.choose i : K) * (-1 : K) ^ (m * j + i) *
              Combinatorics.completeBellPoly k
                (Combinatorics.confluentNodeSeq (Icc 0 n) (fun r : ℕ ↦ (q ^ r)⁻¹) j m) /
              ((k.factorial : K) * q ^ (j * (k + l)) * (1 - x * q ^ j) ^ (m - i - k)) := by
  have hdeg : (Polynomial.X ^ l : Polynomial K).degree < (((n + 1) * m : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_X_pow]
    exact Nat.cast_lt.mpr hl
  have hmain := thm_qBinomialBellPartialFraction (Q := Polynomial.X ^ l) hq0 hqk hdeg hx
  simp only [Polynomial.eval_pow, Polynomial.eval_X] at hmain
  rw [hmain]
  refine sum_congr rfl fun j _ ↦ ?_
  congr 1
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.iterate_derivative_X_pow_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  by_cases hil : i ≤ l
  · have hdesc : (l.descFactorial i : K) = (l.choose i : K) * (i.factorial : K) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose l i |>.trans (mul_comm _ _)
    have hq_ne : q ^ j ≠ 0 := pow_ne_zero j hq0
    have hpow_l : q ^ (j * (k + l)) = q ^ (j * (i + k)) * q ^ (j * (l - i)) := by
      have hexp : j * (k + l) = j * (i + k) + j * (l - i) := by
        rw [← Nat.mul_add]
        congr 1
        omega
      rw [hexp, pow_add]
    rw [hdesc, inv_pow, ← pow_mul, hpow_l]
    have hfac : (i.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hq_li : q ^ (j * (l - i)) ≠ 0 := pow_ne_zero _ hq0
    field_simp [hfac, hq_li]
  · have hlt : l < i := Nat.lt_of_not_ge hil
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.choose_eq_zero_of_lt hlt]
    simp

/-- **Corollary 2.9**: Specialization of Corollary 2.8 at $l = 0$ ($Q(x) = 1$). -/
theorem cor_qBinomialBellPartialFraction_one {K : Type*} [Field K] [CharZero K]
    {m n : ℕ} (hm : 1 ≤ m) {q : K} (hq0 : q ≠ 0) (hqk : ∀ k ∈ Icc 1 n, q ^ k ≠ 1) {x : K}
    (hx : ∀ j ∈ Icc 0 n, 1 - x * q ^ j ≠ 0) :
    TauCeti.qPochhammer q q n ^ m / TauCeti.qPochhammer x q (n + 1) ^ m =
      ∑ j ∈ Icc 0 n,
        QAnalogue.qBinom q n j ^ m * q ^ (m * (j + 1).choose 2) *
          ∑ k ∈ range m,
            (-1 : K) ^ (m * j) *
              Combinatorics.completeBellPoly k
                (Combinatorics.confluentNodeSeq (Icc 0 n) (fun r : ℕ ↦ (q ^ r)⁻¹) j m) /
              ((k.factorial : K) * q ^ (j * k) * (1 - x * q ^ j) ^ (m - k)) := by
  have hl : 0 < (n + 1) * m := Nat.mul_pos (Nat.succ_pos n) hm
  have hmain := cor_qBinomialBellPartialFraction_monomial hl hq0 hqk hx
  simp only [pow_zero, mul_one] at hmain
  rw [hmain]
  refine sum_congr rfl fun j _ ↦ ?_
  congr 1
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Finset.sum_range_succ']
  have hzero :
      (∑ i ∈ range r, ∑ k ∈ range (r + 1 - (i + 1)),
        ((0 : ℕ).choose (i + 1) : K) * (-1 : K) ^ ((r + 1) * j + (i + 1)) *
          Combinatorics.completeBellPoly k
            (Combinatorics.confluentNodeSeq (Icc 0 n) (fun s : ℕ ↦ (q ^ s)⁻¹) j (r + 1)) /
          ((k.factorial : K) * q ^ (j * (k + 0)) *
            (1 - x * q ^ j) ^ (r + 1 - (i + 1) - k))) = 0 := by
    refine sum_eq_zero fun i _ ↦ sum_eq_zero fun k _ ↦ ?_
    simp [Nat.choose_eq_zero_of_lt (Nat.succ_pos i)]
  rw [hzero, zero_add]
  refine sum_congr rfl fun k _ ↦ ?_
  simp

/-- **Corollary 2.10 (`cor: SSS`)**: Simple-pole ($m = 1$) $q$-binomial partial fraction
decomposition for $\deg(Q) < n + 1$. -/
theorem cor_qBinomialSimplePolePartialFraction {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {q : K} (hq0 : q ≠ 0) (hqk : ∀ k ∈ Icc 1 n, q ^ k ≠ 1) {Q : Polynomial K}
    (hdeg : Q.degree < ((n + 1 : ℕ) : WithBot ℕ)) {x : K}
    (hx : ∀ j ∈ Icc 0 n, 1 - x * q ^ j ≠ 0) :
    TauCeti.qPochhammer q q n * Q.eval x / TauCeti.qPochhammer x q (n + 1) =
      ∑ j ∈ Icc 0 n,
        (-1 : K) ^ j * QAnalogue.qBinom q n j * q ^ (j + 1).choose 2 *
          Q.eval ((q ^ j)⁻¹) / (1 - x * q ^ j) := by
  have hdeg' : Q.degree < (((n + 1) * 1 : ℕ) : WithBot ℕ) := by simpa using hdeg
  have hmain := thm_qBinomialBellPartialFraction hq0 hqk hdeg' hx
  simp only [pow_one, one_mul, Finset.range_one, Finset.sum_singleton, tsub_zero,
    Function.iterate_zero, id_eq, Combinatorics.completeBellPoly_zero, Nat.factorial_zero,
    Nat.cast_one, add_zero, mul_zero, pow_zero] at hmain
  rw [hmain]
  refine sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Theorem 2.11 (`thm: aaaa`)**: Asymptotic residue identity at degree $m(n + 1) - 1$ for a
polynomial $Q(x)$ of degree $l \le m(n + 1) - 1$ with leading coefficient `Q.leadingCoeff`. -/
theorem thm_qBinomialBellAsymptoticResidue {K : Type*} [Field K] [CharZero K] {m n l : ℕ}
    (hm : 1 ≤ m) (hln : l ≤ m * (n + 1) - 1) {q : K} (hq0 : q ≠ 0)
    (hqk : ∀ k ∈ Icc 1 n, q ^ k ≠ 1) {Q : Polynomial K}
    (hdeg : Q.degree = (l : WithBot ℕ)) :
    (∑ j ∈ Icc 0 n,
      QAnalogue.qBinom q n j ^ m * q ^ (m * j.choose 2) *
        ∑ i ∈ range m,
          (-1 : K) ^ (m * j + i + 1) *
            Combinatorics.completeBellPoly (m - 1 - i)
              (Combinatorics.confluentNodeSeq (Icc 0 n) (fun r : ℕ ↦ (q ^ r)⁻¹) j m) *
            (Polynomial.derivative^[i] Q).eval ((q ^ j)⁻¹) /
            ((i.factorial : K) * ((m - 1 - i).factorial : K))) =
      if l < m * (n + 1) - 1 then 0
      else (-1 : K) ^ (m * (n + 1)) * TauCeti.qPochhammer q q n ^ m *
        (q ^ (m * (n + 1).choose 2))⁻¹ * Q.leadingCoeff := by
  let α : ℕ → K := fun r ↦ (q ^ r)⁻¹
  have hα : Set.InjOn α (Icc 0 n) := injOn_inv_pow hq0 hqk
  have hcard : 1 ≤ (Icc 0 n).card := by simp
  have hcard_eq : (Icc 0 n).card = n + 1 := by simp
  have hlt_top : Q.degree < (((Icc 0 n).card * m : ℕ) : WithBot ℕ) := by
    have hpos : 0 < m * (n + 1) := Nat.mul_pos hm (Nat.succ_pos n)
    rw [hdeg, hcard_eq, Nat.mul_comm (n + 1) m]
    exact Nat.cast_lt.mpr (by omega)
  have hres := Combinatorics.sum_completeBellPoly_iterate_derivative_eq_coeff hcard hα hm hlt_top
  rw [hcard_eq, mul_comm (n + 1) m] at hres
  have hscale :
      (∑ j ∈ Icc 0 n,
        QAnalogue.qBinom q n j ^ m * q ^ (m * j.choose 2) *
          ∑ i ∈ range m,
            (-1 : K) ^ (m * j + i + 1) *
              Combinatorics.completeBellPoly (m - 1 - i)
                (Combinatorics.confluentNodeSeq (Icc 0 n) α j m) *
              (Polynomial.derivative^[i] Q).eval ((q ^ j)⁻¹) /
              ((i.factorial : K) * ((m - 1 - i).factorial : K))) =
        ((-1 : K) ^ (m * (n + 1)) * TauCeti.qPochhammer q q n ^ m *
          (q ^ (m * (n + 1).choose 2))⁻¹) *
          (∑ j ∈ Icc 0 n, ∑ i ∈ range m,
            (-1 : K) ^ (m - 1 - i) * Combinatorics.deletedInvProd (Icc 0 n) α j m (α j) *
              Combinatorics.completeBellPoly (m - 1 - i)
                (Combinatorics.confluentNodeSeq (Icc 0 n) α j m) *
              (Polynomial.derivative^[i] Q).eval (α j) /
              ((i.factorial : K) * ((m - 1 - i).factorial : K))) := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := (mem_Icc.mp hj).2
    have hg := deletedInvProd_inv_pow_eq hq0 hjn hqk m
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    have hi_lt : i < m := mem_range.mp hi
    have hsign :
        (-1 : K) ^ (m * (n + 1)) * (-1 : K) ^ (m - 1 - i) * (-1 : K) ^ (m * (n - j)) =
          (-1 : K) ^ (m * j + i + 1) := by
      have hexp :
          m * (n + 1) + (m - 1 - i) + m * (n - j) + (m * j + i + 1) =
            2 * (m * n + m) := by
        have hmnj : m * (n - j) + m * j = m * n := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hjn]
        have hmn1 : m * (n + 1) = m * n + m := Nat.mul_succ m n
        have hm1 : (m - 1 - i) + i + 1 = m := by omega
        linarith
      have hsq : (-1 : K) ^ (m * j + i + 1) * (-1 : K) ^ (m * j + i + 1) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      have htot :
          (-1 : K) ^ (m * (n + 1)) * (-1 : K) ^ (m - 1 - i) * (-1 : K) ^ (m * (n - j)) *
            (-1 : K) ^ (m * j + i + 1) = 1 := by
        rw [← pow_add, ← pow_add, ← pow_add, hexp, pow_mul]; norm_num
      calc
        (-1 : K) ^ (m * (n + 1)) * (-1 : K) ^ (m - 1 - i) * (-1 : K) ^ (m * (n - j))
          = ((-1 : K) ^ (m * (n + 1)) * (-1 : K) ^ (m - 1 - i) * (-1 : K) ^ (m * (n - j))) *
              ((-1 : K) ^ (m * j + i + 1) * (-1 : K) ^ (m * j + i + 1)) := by rw [hsq, mul_one]
        _ = ((-1 : K) ^ (m * (n + 1)) * (-1 : K) ^ (m - 1 - i) * (-1 : K) ^ (m * (n - j)) *
              (-1 : K) ^ (m * j + i + 1)) * (-1 : K) ^ (m * j + i + 1) := by ring
        _ = (-1 : K) ^ (m * j + i + 1) := by rw [htot, one_mul]
    have hqpoch : TauCeti.qPochhammer q q n ^ m ≠ 0 :=
      pow_ne_zero m (Harmonic.qPochhammer_self_ne_zero_of_pow_ne_one le_rfl hqk)
    have hq_ne : q ^ (m * (n + 1).choose 2) ≠ 0 := pow_ne_zero _ hq0
    have hqpow_split :
        q ^ (m * ((n + 1).choose 2 + j.choose 2)) =
          q ^ (m * (n + 1).choose 2) * q ^ (m * j.choose 2) := by
      rw [Nat.mul_add, pow_add]
    calc
      QAnalogue.qBinom q n j ^ m * q ^ (m * j.choose 2) *
            ((-1 : K) ^ (m * j + i + 1) *
              Combinatorics.completeBellPoly (m - 1 - i)
                (Combinatorics.confluentNodeSeq (Icc 0 n) α j m) *
              (Polynomial.derivative^[i] Q).eval ((q ^ j)⁻¹) /
              ((i.factorial : K) * ((m - 1 - i).factorial : K)))
        = QAnalogue.qBinom q n j ^ m * q ^ (m * j.choose 2) *
            ((-1 : K) ^ (m * (n + 1)) * (-1 : K) ^ (m - 1 - i) * (-1 : K) ^ (m * (n - j))) *
            Combinatorics.completeBellPoly (m - 1 - i)
              (Combinatorics.confluentNodeSeq (Icc 0 n) α j m) *
            (Polynomial.derivative^[i] Q).eval (α j) /
            ((i.factorial : K) * ((m - 1 - i).factorial : K)) := by
          rw [hsign]; dsimp [α]; ring
      _ = (-1 : K) ^ (m * (n + 1)) * TauCeti.qPochhammer q q n ^ m *
            (q ^ (m * (n + 1).choose 2))⁻¹ *
            ((-1 : K) ^ (m - 1 - i) *
              ((-1 : K) ^ (m * (n - j)) *
                q ^ (m * ((n + 1).choose 2 + j.choose 2)) * QAnalogue.qBinom q n j ^ m /
                TauCeti.qPochhammer q q n ^ m) *
              Combinatorics.completeBellPoly (m - 1 - i)
                (Combinatorics.confluentNodeSeq (Icc 0 n) α j m) *
              (Polynomial.derivative^[i] Q).eval (α j) /
              ((i.factorial : K) * ((m - 1 - i).factorial : K))) := by
          rw [hqpow_split]
          field_simp [hqpoch, hq_ne]
      _ = (-1 : K) ^ (m * (n + 1)) * TauCeti.qPochhammer q q n ^ m *
            (q ^ (m * (n + 1).choose 2))⁻¹ *
            ((-1 : K) ^ (m - 1 - i) * Combinatorics.deletedInvProd (Icc 0 n) α j m (α j) *
              Combinatorics.completeBellPoly (m - 1 - i)
                (Combinatorics.confluentNodeSeq (Icc 0 n) α j m) *
              (Polynomial.derivative^[i] Q).eval (α j) /
              ((i.factorial : K) * ((m - 1 - i).factorial : K))) := by
          rw [← hg]
  rw [hscale, hres]
  split_ifs with hlt
  · have hcoeff : Q.coeff (m * (n + 1) - 1) = 0 := by
      apply Polynomial.coeff_eq_zero_of_degree_lt
      rw [hdeg]
      exact Nat.cast_lt.mpr hlt
    rw [hcoeff, mul_zero]
  · have heq : l = m * (n + 1) - 1 := Nat.le_antisymm hln (Nat.le_of_not_lt hlt)
    have hnd : Q.natDegree = m * (n + 1) - 1 := by
      rw [← heq]
      exact Polynomial.natDegree_eq_of_degree_eq_some hdeg
    rw [← hnd, Polynomial.coeff_natDegree]

/-- **Corollary 2.12**: Simple-pole ($m = 1$) specialization of Theorem 2.11 for a polynomial $Q(x)$
of degree $l \le n$. -/
theorem cor_qBinomialSimplePoleResidue {K : Type*} [Field K] [CharZero K] {n l : ℕ}
    (hln : l ≤ n) {q : K} (hq0 : q ≠ 0) (hqk : ∀ k ∈ Icc 1 n, q ^ k ≠ 1)
    {Q : Polynomial K} (hdeg : Q.degree = (l : WithBot ℕ)) :
    (∑ j ∈ Icc 0 n,
      QAnalogue.qBinom q n j * q ^ j.choose 2 * (-1 : K) ^ j * Q.eval ((q ^ j)⁻¹)) =
      if l < n then 0
      else (-1 : K) ^ n * TauCeti.qPochhammer q q n * (q ^ (n + 1).choose 2)⁻¹ *
        Q.leadingCoeff := by
  have hln' : l ≤ 1 * (n + 1) - 1 := by omega
  have hmain := thm_qBinomialBellAsymptoticResidue le_rfl hln' hq0 hqk hdeg
  simp only [one_mul, Nat.add_sub_cancel, Finset.range_one, Finset.sum_singleton,
    tsub_self, Combinatorics.completeBellPoly_zero, Function.iterate_zero, id_eq,
    Nat.factorial_zero, Nat.cast_one, mul_one, div_one, pow_one] at hmain
  have hsum :
      (∑ j ∈ Icc 0 n, QAnalogue.qBinom q n j * q ^ j.choose 2 * (-1 : K) ^ j *
        Q.eval ((q ^ j)⁻¹)) =
        -(∑ j ∈ Icc 0 n, QAnalogue.qBinom q n j * q ^ j.choose 2 *
          ((-1 : K) ^ (j + 1) * Q.eval ((q ^ j)⁻¹))) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ]
    ring
  rw [hsum, hmain]
  split_ifs with hlt
  · simp
  · rw [pow_succ]
    ring

/-- **Identity 2.13 ($q$-analog of Euler's formula)**: Alternating $q$-binomial power sum of
$q$-integers $[j]_q^l$ for $0 \le l \le n$. -/
theorem id_qEulerAlternatingSum {K : Type*} [Field K] [CharZero K] {n l : ℕ} (hln : l ≤ n)
    {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hqk : ∀ k ∈ Icc 1 n, q ^ k ≠ 1) :
    (∑ j ∈ Icc 0 n,
      QAnalogue.qBinom q n j * q ^ ((j.choose 2 : ℤ) - (j * l : ℤ)) * (-1 : K) ^ j *
        QAnalogue.qInt q j ^ l) =
      if l < n then 0
      else (-1 : K) ^ n * (TauCeti.qPochhammer q q n / (1 - q) ^ n) *
        (q ^ (n + 1).choose 2)⁻¹ := by
  let Q : Polynomial K := (Polynomial.X - Polynomial.C 1) ^ l
  have hmonic : Q.Monic := (Polynomial.monic_X_sub_C (1 : K)).pow l
  have hdeg : Q.degree = (l : WithBot ℕ) := by
    rw [Polynomial.degree_pow, Polynomial.degree_X_sub_C, nsmul_eq_mul, mul_one]
  have hcor := cor_qBinomialSimplePoleResidue hln hq0 hqk hdeg
  rw [hmonic.leadingCoeff, mul_one] at hcor
  have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  have heval : ∀ j : ℕ,
      Q.eval ((q ^ j)⁻¹) = (1 - q) ^ l * (q ^ (j * l))⁻¹ * QAnalogue.qInt q j ^ l := by
    intro j
    have hqj : q ^ j ≠ 0 := pow_ne_zero j hq0
    have hbase : (q ^ j)⁻¹ - 1 = (1 - q) * (q ^ j)⁻¹ * QAnalogue.qInt q j := by
      rw [QCalculus.qInt_eq_one_sub_pow_div hq1]
      field_simp [hqj, h1q]
    simp only [Q, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [hbase, mul_pow, mul_pow, inv_pow, ← pow_mul]
  have hmul :
      (1 - q) ^ l *
        (∑ j ∈ Icc 0 n,
          QAnalogue.qBinom q n j * q ^ ((j.choose 2 : ℤ) - (j * l : ℤ)) * (-1 : K) ^ j *
            QAnalogue.qInt q j ^ l) =
        ∑ j ∈ Icc 0 n,
          QAnalogue.qBinom q n j * q ^ j.choose 2 * (-1 : K) ^ j * Q.eval ((q ^ j)⁻¹) := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [heval j, ← Nat.cast_mul j l, zpow_sub₀ hq0, zpow_natCast, zpow_natCast]
    have hqjl : q ^ (j * l) ≠ 0 := pow_ne_zero _ hq0
    field_simp [hqjl]
  apply mul_left_cancel₀ (pow_ne_zero l h1q)
  rw [hmul, hcor]
  split_ifs with hlt
  · simp
  · have heq : l = n := Nat.le_antisymm hln (Nat.le_of_not_lt hlt)
    subst heq
    field_simp [pow_ne_zero l h1q]

/-- **Identity 2.13 (Classical Euler's formula)**: Alternating binomial power sum
$\sum_{j = 0}^n \binom{n}{j} (-1)^j j^l$ for $0 \le l \le n$ over any ring `R`. -/
theorem id_eulerAlternatingSum {R : Type*} [Ring R] {n l : ℕ} (hln : l ≤ n) :
    (∑ j ∈ Icc 0 n, (n.choose j : R) * (-1 : R) ^ j * (j : R) ^ l) =
      if l < n then 0 else (-1 : R) ^ n * (n.factorial : R) := by
  have hset : Icc 0 n = range (n + 1) := by
    ext j; simp only [mem_Icc, zero_le, true_and, mem_range]; omega
  rw [hset]
  exact Combinatorics.euler_alternating_sum_pow_eq hln

private lemma continuous_qInt_real (n : ℕ) : Continuous (fun q : ℝ ↦ QAnalogue.qInt q n) := by
  induction n with
  | zero => simp [continuous_const]
  | succ n ih =>
    simp only [QAnalogue.qInt_succ]
    exact ih.add (continuous_id.pow n)

private lemma continuous_qFactorial_real (n : ℕ) :
    Continuous (fun q : ℝ ↦ QAnalogue.qFactorial q n) := by
  induction n with
  | zero => simp [continuous_const]
  | succ n ih =>
    simp only [QAnalogue.qFactorial_succ]
    exact ih.mul (continuous_qInt_real (n + 1))

private lemma continuous_qBinom_real (n k : ℕ) :
    Continuous (fun q : ℝ ↦ QAnalogue.qBinom q n k) := by
  induction n generalizing k with
  | zero => cases k <;> simp [continuous_const]
  | succ n ih =>
    cases k with
    | zero => simp [continuous_const]
    | succ k =>
      simp only [QAnalogue.qBinom_succ_succ]
      exact ((continuous_id.pow (k + 1)).mul (ih (k + 1))).add (ih k)

private lemma tendsto_sum_real {α : Type*} (s : Finset α) {f : α → ℝ → ℝ} {l : Filter ℝ}
    {g : α → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

/-- **Identity 2.13 ($q \to 1$ limit, LHS)**: As $q \to 1$ in $\mathbb{R}$, the alternating
$q$-binomial power sum converges to Euler's binomial power sum. -/
theorem tendsto_id_qEulerAlternatingSum_lhs (n l : ℕ) :
    Filter.Tendsto
      (fun q : ℝ ↦ ∑ j ∈ Icc 0 n,
        QAnalogue.qBinom q n j * q ^ ((j.choose 2 : ℤ) - (j * l : ℤ)) * (-1 : ℝ) ^ j *
          QAnalogue.qInt q j ^ l)
      (nhdsWithin (1 : ℝ) {(1 : ℝ)}ᶜ)
      (nhds (∑ j ∈ Icc 0 n, (n.choose j : ℝ) * (-1 : ℝ) ^ j * (j : ℝ) ^ l)) := by
  refine tendsto_sum_real (Icc 0 n) fun j _ ↦ ?_
  have h1 : Filter.Tendsto (fun q : ℝ ↦ QAnalogue.qBinom q n j) (nhdsWithin 1 {1}ᶜ)
      (nhds (n.choose j : ℝ)) := by
    have ht := ((continuous_qBinom_real n j).continuousAt (x := (1 : ℝ))).tendsto
    rw [QAnalogue.qBinom_one_left] at ht
    exact tendsto_nhdsWithin_of_tendsto_nhds ht
  have h2 : Filter.Tendsto (fun q : ℝ ↦ q ^ ((j.choose 2 : ℤ) - (j * l : ℤ)))
      (nhdsWithin 1 {1}ᶜ) (nhds 1) := by
    have ht := (NormedField.continuousAt_zpow.mpr (Or.inl one_ne_zero) :
      ContinuousAt (fun q : ℝ ↦ q ^ ((j.choose 2 : ℤ) - (j * l : ℤ))) 1).tendsto
    rw [one_zpow] at ht
    exact tendsto_nhdsWithin_of_tendsto_nhds ht
  have h3 : Filter.Tendsto (fun q : ℝ ↦ QAnalogue.qInt q j ^ l) (nhdsWithin 1 {1}ᶜ)
      (nhds ((j : ℝ) ^ l)) := by
    have ht := ((continuous_qInt_real j).continuousAt (x := (1 : ℝ))).tendsto.pow l
    rw [QAnalogue.qInt_one_left] at ht
    exact tendsto_nhdsWithin_of_tendsto_nhds ht
  simpa only [mul_one] using ((h1.mul h2).mul tendsto_const_nhds).mul h3

/-- **Identity 2.13 ($q \to 1$ limit, RHS)**: As $q \to 1$ ($q \neq 1$) in $\mathbb{R}$, the
right-hand side of Identity 2.13 converges to the right-hand side of Euler's formula. -/
theorem tendsto_id_qEulerAlternatingSum_rhs (n l : ℕ) :
    Filter.Tendsto
      (fun q : ℝ ↦ if l < n then 0
        else (-1 : ℝ) ^ n * (TauCeti.qPochhammer q q n / (1 - q) ^ n) *
          (q ^ (n + 1).choose 2)⁻¹)
      (nhdsWithin (1 : ℝ) {(1 : ℝ)}ᶜ)
      (nhds (if l < n then 0 else (-1 : ℝ) ^ n * (n.factorial : ℝ))) := by
  split_ifs with hlt
  · exact tendsto_const_nhds
  · have h_eq :
        (fun q : ℝ ↦ (-1 : ℝ) ^ n * QAnalogue.qFactorial q n * (q ^ (n + 1).choose 2)⁻¹) =ᶠ[
          nhdsWithin (1 : ℝ) {(1 : ℝ)}ᶜ]
          (fun q : ℝ ↦ (-1 : ℝ) ^ n * (TauCeti.qPochhammer q q n / (1 - q) ^ n) *
            (q ^ (n + 1).choose 2)⁻¹) := by
      filter_upwards [self_mem_nhdsWithin] with q hq
      have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
      rw [QCalculus.qPochhammer_self_eq_one_sub_pow_mul_qFactorial,
        mul_div_cancel_left₀ _ (pow_ne_zero n h1q)]
    refine Filter.Tendsto.congr' h_eq ?_
    have hfac : Filter.Tendsto (fun q : ℝ ↦ QAnalogue.qFactorial q n) (nhdsWithin 1 {1}ᶜ)
        (nhds (n.factorial : ℝ)) := by
      have ht := ((continuous_qFactorial_real n).continuousAt (x := (1 : ℝ))).tendsto
      rw [QAnalogue.qFactorial_one_left] at ht
      exact tendsto_nhdsWithin_of_tendsto_nhds ht
    have hinv : Filter.Tendsto (fun q : ℝ ↦ (q ^ (n + 1).choose 2)⁻¹) (nhdsWithin 1 {1}ᶜ)
        (nhds 1) := by
      have hid : Filter.Tendsto (fun q : ℝ ↦ q) (nhds (1 : ℝ)) (nhds 1) :=
        continuousAt_id.tendsto
      have ht := (hid.pow ((n + 1).choose 2)).inv₀ (by rw [one_pow]; norm_num)
      rw [one_pow, inv_one] at ht
      exact tendsto_nhdsWithin_of_tendsto_nhds ht
    simpa only [mul_one] using (tendsto_const_nhds.mul hfac).mul hinv

/-- **Corollary 2.14 (`cor: dsdf`)**: Double-pole ($m = 2$) asymptotic residue identity for a
polynomial $Q(x)$ of degree $l \le 2n + 1$. -/
theorem cor_qBinomialDoublePoleResidue {K : Type*} [Field K] [CharZero K] {n l : ℕ}
    (hln : l ≤ 2 * n + 1) {q : K} (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (hqk : ∀ k ∈ Icc 1 n, q ^ k ≠ 1) {Q : Polynomial K}
    (hdeg : Q.degree = (l : WithBot ℕ)) :
    (∑ j ∈ Icc 0 n,
      QAnalogue.qBinom q n j ^ 2 * q ^ (j * (j - 1)) *
        ((Polynomial.derivative Q).eval ((q ^ j)⁻¹) -
          2 * q ^ j * Q.eval ((q ^ j)⁻¹) / (1 - q) *
            (Harmonic.qHarmonic j q - q * Harmonic.qHarmonic (n - j) q⁻¹))) =
      if l < 2 * n + 1 then 0
      else TauCeti.qPochhammer q q n ^ 2 * (q ^ (n * (n + 1)))⁻¹ * Q.leadingCoeff := by
  have hln' : l ≤ 2 * (n + 1) - 1 := by omega
  have hmain := thm_qBinomialBellAsymptoticResidue (m := 2) (by omega) hln' hq0 hqk hdeg
  have h2n1 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
  rw [h2n1] at hmain
  have hchoose_n : 2 * (n + 1).choose 2 = n * (n + 1) := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (n + 1) n,
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))]
  have hsign_n : (-1 : K) ^ (2 * (n + 1)) = 1 := by rw [pow_mul]; norm_num
  have hsum :
      (∑ j ∈ Icc 0 n,
        QAnalogue.qBinom q n j ^ 2 * q ^ (j * (j - 1)) *
          ((Polynomial.derivative Q).eval ((q ^ j)⁻¹) -
            2 * q ^ j * Q.eval ((q ^ j)⁻¹) / (1 - q) *
              (Harmonic.qHarmonic j q - q * Harmonic.qHarmonic (n - j) q⁻¹))) =
        ∑ j ∈ Icc 0 n,
          QAnalogue.qBinom q n j ^ 2 * q ^ (2 * j.choose 2) *
            ∑ i ∈ range 2,
              (-1 : K) ^ (2 * j + i + 1) *
                Combinatorics.completeBellPoly (2 - 1 - i)
                  (Combinatorics.confluentNodeSeq (Icc 0 n) (fun r : ℕ ↦ (q ^ r)⁻¹) j 2) *
                (Polynomial.derivative^[i] Q).eval ((q ^ j)⁻¹) /
                ((i.factorial : K) * ((2 - 1 - i).factorial : K)) := by
    refine sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := (mem_Icc.mp hj).2
    have hchoose_j : 2 * j.choose 2 = j * (j - 1) := by
      rw [Nat.choose_two_right,
        Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self j))]
    have hx1 := confluentNodeSeq_inv_pow_one hq0 hq1 hjn hqk 2
    have hsign0 : (-1 : K) ^ (2 * j + 1) = -1 := by
      rw [pow_add, pow_mul]; norm_num
    have hsign1 : (-1 : K) ^ (2 * j + 1 + 1) = 1 := by
      rw [pow_add, hsign0]; norm_num
    rw [hchoose_j]
    congr 1
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    rw [show (2 - 1 - 0 : ℕ) = 1 by rfl, show (2 - 1 - 1 : ℕ) = 0 by rfl]
    rw [show (2 * j + 0 + 1 : ℕ) = 2 * j + 1 by rfl]
    simp only [Function.iterate_zero, id_eq, Function.iterate_one,
      Combinatorics.completeBellPoly_zero, Combinatorics.completeBellPoly_one, hx1,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, mul_one, div_one, hsign0, hsign1]
    ring
  rw [hsum, hmain, hchoose_n, hsign_n, one_mul]

end ConfluentAndQBinomial

section NonVacuity

/-- Joint non-vacuity check on a non-degenerate object ($m = 2$, $n = 2$, $q = 2$, $x = 3$ over
$\mathbb{Q}$) confirming that all hypotheses of `thm_qBinomialBellPartialFraction`,
`cor_qBinomialDoublePolePartialFraction`, `cor_qBinomialSimplePolePartialFraction`,
`thm_qBinomialBellAsymptoticResidue`, and `id_qEulerAlternatingSum` are jointly satisfiable. -/
theorem confluentQBinomial_nonvacuity_witness :
    let q : ℚ := 2
    let x : ℚ := 3
    let n : ℕ := 2
    let m : ℕ := 2
    (1 ≤ m ∧ q ≠ 0 ∧ q ≠ 1 ∧ (∀ k ∈ Icc 1 n, q ^ k ≠ 1) ∧
      (∀ j ∈ Icc 0 n, 1 - x * q ^ j ≠ 0)) ∧
      ((-1 : ℚ) ^ n * (TauCeti.qPochhammer q q n / (1 - q) ^ n) *
        (q ^ (n + 1).choose 2)⁻¹ = 3 / 8) := by
  refine ⟨⟨by omega, by norm_num, by norm_num, ?_, ?_⟩, ?_⟩
  · intro k hk; rw [mem_Icc] at hk; rcases hk with ⟨_, h2⟩; have : k ≤ 2 := by omega
    interval_cases k <;> norm_num
  · intro j hj; rw [mem_Icc] at hj; rcases hj with ⟨_, h2⟩; have : j ≤ 2 := by omega
    interval_cases j <;> norm_num
  · norm_num [TauCeti.qPochhammer_succ, TauCeti.qPochhammer_zero]

end NonVacuity

end Papers.arxiv_2301_13747

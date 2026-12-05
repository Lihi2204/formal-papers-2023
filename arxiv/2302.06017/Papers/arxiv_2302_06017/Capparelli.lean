module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Berkovich, "On the q-binomial
   identities involving the Legendre symbol modulo 3", arXiv:2302.06017,
   https://arxiv.org/abs/2302.06017, DOI: https://doi.org/10.1016/j.disc.2023.113824. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.AsymmetricJacobi
public import PaperLib.NumberTheory.QSeries.BilateralBailey
public import PaperLib.NumberTheory.LegendreSymbol.Eisenstein

import PaperLib.NumberTheory.QSeries.WarnaarSums
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Section 1: Finite and Analytic Capparelli Identities and Preliminaries

Formalization of Section 1 of Alexander Berkovich, *"On the $q$-binomial identities involving the
Legendre symbol modulo $3$"* (`arXiv:2302.06017`, `main.tex`
lines 82–204), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `binomial_recurrence_counterexample_zero`, `binomial_recurrence_repaired`: disproof of
  `eq:Binom_rec` at `(m, n) = (0, 0)` and sharp repair for `0 < m + n`.
* `qBinom_tendsto_inv_qPochhammer`, `zBinom_central_tendsto_inv_qPochhammerInf`: limits `(104)`
  and `(106)`.
* `berkovich_uncu_capparelli_finite`: Theorem 1.1.
* `quintupleProduct_capid_eq`, `capparelli_analytic_identity`:  and .
* `quintuple_product_identity`, `polynomial_jacobi_triple_product`, `finite_q_binomial_sq`,
  `jacobi_triple_product_sq`, `eisenstein_odd_prime_formula`, `eisenstein_mod_three_formula`,
  `special_bailey_lemma`: Section 1 named background identities.

## Source correspondence

* `main.tex` lines 95--99: `binomial_recurrence_counterexample_zero`,
  `binomial_recurrence_repaired`.
* `main.tex` lines 101--107: `qBinom_tendsto_inv_qPochhammer`,
  `zBinom_central_tendsto_inv_qPochhammerInf`.
* `main.tex` lines 120--126: `berkovich_uncu_capparelli_finite`.
* `main.tex` lines 129--137: `capparelli_analytic_identity`,
  `quintupleProduct_capid_eq`.
* `main.tex` lines 139--200: `quintuple_product_identity`,
  `polynomial_jacobi_triple_product`, `finite_q_binomial_sq`, `jacobi_triple_product_sq`,
  `eisenstein_odd_prime_formula`, `eisenstein_mod_three_formula`, `special_bailey_lemma`.

## Formalization Notes

At `(m, n) = (0, 0)`, the unrestricted $q$-binomial recurrence  evaluates to
`1` on the left-hand side and `0` on the right (`binomial_recurrence_counterexample_zero`);
adding `0 < m + n` restores equality (`binomial_recurrence_repaired`).
-/

public section

namespace Papers.arxiv_2302_06017

/-! ### `q`-Binomial recurrence erratum and asymptotic limits -/

section RecurrenceAndLimits

/-- Counterexample to the unrestricted `q`-binomial recurrence at `(m, n) = (0, 0)` and `q = 1`:
the left-hand side equals `1` whereas the right-hand side equals `0`. -/
theorem binomial_recurrence_counterexample_zero :
    QAnalogue.zBinom (1 : ℤ) (0 + 0) 0 ≠
      QAnalogue.zBinom (1 : ℤ) (0 + 0 - 1) 0 +
        (1 : ℤ) ^ (0 : ℕ) * QAnalogue.zBinom (1 : ℤ) (0 + 0 - 1) (0 - 1) := by
  simp

/-- Sharp `q`-binomial Pascal recurrence over any division ring `K`: for `0 ≤ m`, `0 ≤ n`, and
`0 < m + n`, $\binom{m+n}{m}_q = \binom{m+n-1}{m}_q + q^n \binom{m+n-1}{m-1}_q$. -/
theorem binomial_recurrence_repaired {K : Type*} [DivisionRing K] (q : K) {m n : ℤ}
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hmn : 0 < m + n) :
    QAnalogue.zBinom q (m + n) m =
      QAnalogue.zBinom q (m + n - 1) m + q ^ n * QAnalogue.zBinom q (m + n - 1) (m - 1) := by
  lift m to ℕ using hm; lift n to ℕ using hn
  have h := QAnalogue.zBinom_succ_left'_zpow q (n := (m : ℤ) + n - 1) (by omega) m
  rwa [show ((m : ℤ) + n - 1) + 1 = (m : ℤ) + n by ring,
    show (m : ℤ) + n - (m : ℤ) = (n : ℤ) by ring] at h

/-- Asymptotic limit of fixed-lower-index `q`-binomial coefficients: for `‖q‖ < 1` in a complete
normed field `𝕜` and `j : ℕ`, $\lim_{L \to \infty} \binom{L}{j}_q = (q; q)_j^{-1}$. -/
theorem qBinom_tendsto_inv_qPochhammer {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) (j : ℕ) :
    Filter.Tendsto (fun L : ℕ ↦ QAnalogue.qBinom q L j) Filter.atTop
      (nhds (TauCeti.qPochhammer q q j)⁻¹) :=
  QAnalogue.tendsto_qBinom_atTop hq j

/-- Asymptotic limit of near-central `q`-binomial coefficients: for `‖q‖ < 1` in a complete normed
field `𝕜`, `a ∈ {0, 1}`, and `j : ℤ`,
$\lim_{L \to \infty} \binom{2L + a}{L - j}_q = (q; q)_\infty^{-1}$. -/
theorem zBinom_central_tendsto_inv_qPochhammerInf {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q : 𝕜} (hq : ‖q‖ < 1) {a : ℕ} (ha : a = 0 ∨ a = 1) (j : ℤ) :
    Filter.Tendsto (fun L : ℕ ↦ QAnalogue.zBinom q (2 * (L : ℤ) + a) ((L : ℤ) - j)) Filter.atTop
      (nhds (TauCeti.qPochhammerInf q q)⁻¹) := by
  rcases ha with rfl | rfl <;> exact QAnalogue.tendsto_zBinom_two_mul_add_sub hq _ j

end RecurrenceAndLimits

/-! ### Theorem 1.1: Finite Berkovich–Uncu Capparelli identity -/

section Theorem13

open TauCeti (qPochhammer qPochhammerInf qPochhammer_succ qPochhammer_succ_left
  qPochhammer_zero_right map_qPochhammer)
open QAnalogue (qBinom zBinom map_qBinom zBinom_natCast zBinom_eq_qPochhammer_mul_invQPoch
  zBinom_zero_base)
open QSeries.A2Bailey

private def trinomialT0 {K : Type*} [Field K] (N : ℕ) (j : ℤ) (q : K) : K :=
  ∑ k ∈ Finset.range (N + 1),
    q ^ ((k : ℤ) * ((k : ℤ) + j)) * qPochhammer q q N * invQPoch q k *
      invQPoch q ((k : ℤ) + j) * invQPoch q ((N : ℤ) - 2 * k - j)

private def trinomialR {K : Type*} [Field K] (N : ℕ) (j : ℤ) (q : K) : K :=
  ∑ k ∈ Finset.range (N + 1),
    q ^ (((N : ℤ) - k - j) * ((N : ℤ) - k) + (k : ℤ) * (k + j)) * qPochhammer q q N *
      invQPoch q k * invQPoch q ((k : ℤ) + j) * invQPoch q ((N : ℤ) - 2 * k - j)

private lemma invQPoch_mul_qPochhammer {K : Type*} [Field K] {q : K}
    (hq : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0) (N : ℕ) :
    invQPoch q N * qPochhammer q q N = 1 := by
  rw [invQPoch_natCast, inv_mul_cancel₀ (qPochhammer_self_ne_zero hq N)]

private lemma sum_range_eq_sum_Icc_zero {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℤ → M) :
    ∑ k ∈ Finset.range (n + 1), f k = ∑ k ∈ Finset.Icc (0 : ℤ) n, f k :=
  Finset.sum_nbij' (fun k : ℕ ↦ (k : ℤ)) (fun k : ℤ ↦ k.toNat)
    (fun _ hk ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega)
    (fun _ hk ↦ by simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega)
    (fun _ _ ↦ Int.toNat_natCast _)
    (fun _ hk ↦ by rw [Finset.mem_Icc] at hk; omega) (fun _ _ ↦ rfl)

private lemma trinomialT0_eq_filter {K : Type*} [Field K] (N : ℕ) (j : ℤ) (q : K) :
    trinomialT0 N j q = ∑ k ∈ (Finset.range (N + 1)).filter
      (fun k : ℕ ↦ 0 ≤ (k : ℤ) + j ∧ 0 ≤ (N : ℤ) - 2 * k - j),
      q ^ ((k : ℤ) * ((k : ℤ) + j)) * qPochhammer q q N * invQPoch q k *
        invQPoch q ((k : ℤ) + j) * invQPoch q ((N : ℤ) - 2 * k - j) := by
  rw [trinomialT0, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with h
  · rfl
  · rcases not_and_or.mp h with hlt | hlt <;> simp [invQPoch_of_neg q (not_le.mp hlt)]

private lemma trinomialT0_neg {K : Type*} [Field K] (N : ℕ) (j : ℤ) (q : K) :
    trinomialT0 N (-j) q = trinomialT0 N j q := by
  rw [trinomialT0_eq_filter, trinomialT0_eq_filter]
  refine Finset.sum_nbij' (fun k ↦ ((k : ℤ) - j).toNat) (fun k' ↦ ((k' : ℤ) + j).toNat)
    (fun _ hk ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega)
    (fun _ hk ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega)
    (fun _ hk ↦ by simp only [Finset.mem_filter] at hk; omega)
    (fun _ hk ↦ by simp only [Finset.mem_filter] at hk; omega) fun k hk ↦ ?_
  simp only [Finset.mem_filter] at hk
  have hkj : (((k : ℤ) - j).toNat : ℤ) = (k : ℤ) - j := by omega
  rw [hkj, show ((k : ℤ) - j) * (((k : ℤ) - j) + j) = (k : ℤ) * ((k : ℤ) + -j) by ring,
    show ((k : ℤ) - j) + j = (k : ℤ) by ring,
    show (N : ℤ) - 2 * ((k : ℤ) - j) - j = (N : ℤ) - 2 * k - -j by ring,
    show (k : ℤ) + -j = (k : ℤ) - j by ring]
  ring

private lemma sum_range_qChuVandermonde {K : Type*} [Field K] {q : K} (hq0 : q ≠ 0)
    (hq : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0) (m n : ℕ) (k : ℤ) :
    (∑ j ∈ Finset.range (m + 1), q ^ ((j : ℤ) * (j + k)) * invQPoch q j *
      invQPoch q ((j : ℤ) + k) * invQPoch q ((m : ℤ) - j) * invQPoch q ((n : ℤ) - k - j)) =
    qPochhammer q q (m + n) * invQPoch q m * invQPoch q n * invQPoch q ((m : ℤ) + k) *
      invQPoch q ((n : ℤ) - k) := by
  rw [sum_range_eq_sum_Icc_zero m (fun j ↦ q ^ (j * (j + k)) * invQPoch q j *
    invQPoch q (j + k) * invQPoch q ((m : ℤ) - j) * invQPoch q ((n : ℤ) - k - j))]
  exact qChuVandermonde_invQPoch hq0 hq m n k

private lemma zBinom_two_mul_eq_sum_trinomialR {K : Type*} [Field K] {q : K} (hq0 : q ≠ 0)
    (hq : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0) (L : ℕ) (j : ℤ) :
    zBinom q (2 * (L : ℤ)) ((L : ℤ) - j) =
      ∑ N ∈ Finset.range (L + 1), zBinom q (L : ℤ) N * trinomialR N j q := by
  let t1 : ℕ → ℕ → K := fun N k ↦ qPochhammer q q L *
    (q ^ (((N : ℤ) - k - j) * ((N : ℤ) - k) + (k : ℤ) * (k + j)) *
      invQPoch q ((L : ℤ) - N) * invQPoch q k * invQPoch q ((k : ℤ) + j) *
      invQPoch q ((N : ℤ) - 2 * k - j))
  let t2 : ℕ → ℕ → K := fun r k ↦ qPochhammer q q L * (q ^ ((r : ℤ) * ((r : ℤ) - j)) *
    (q ^ ((k : ℤ) * ((k : ℤ) + j)) * invQPoch q k * invQPoch q ((k : ℤ) + j) *
      invQPoch q (((L - r : ℕ) : ℤ) - k) * invQPoch q ((r : ℤ) - j - k)))
  have hL : ∀ N ∈ Finset.range (L + 1),
      zBinom q (L : ℤ) N * trinomialR N j q = ∑ k ∈ Finset.range (N + 1), t1 N k := fun N _ ↦ by
    rw [zBinom_natCast, qBinom_eq_qPochhammer_mul_invQPoch hq L N, trinomialR, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    linear_combination (t1 N k) * invQPoch_mul_qPochhammer hq N
  have hswap :
      (∑ p ∈ (Finset.range (L + 1)).sigma (fun N ↦ Finset.range (N + 1)), t1 p.1 p.2) =
      ∑ p ∈ (Finset.range (L + 1)).sigma (fun r ↦ Finset.range (L - r + 1)), t2 p.1 p.2 := by
    refine Finset.sum_nbij' (fun p ↦ ⟨p.1 - p.2, p.2⟩) (fun p ↦ ⟨p.1 + p.2, p.2⟩)
      (fun _ hp ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega)
      (fun _ hp ↦ by simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega)
      (fun _ hp ↦ Sigma.ext
        (by simp only [Finset.mem_sigma, Finset.mem_range] at hp; dsimp; omega) (heq_of_eq rfl))
      (fun _ _ ↦ Sigma.ext (by dsimp; omega) (heq_of_eq rfl)) fun p hp ↦ ?_
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have hqpow :
        q ^ (((p.1 : ℤ) - p.2 - j) * ((p.1 : ℤ) - p.2) + (p.2 : ℤ) * (p.2 + j)) =
          q ^ (((p.1 - p.2 : ℕ) : ℤ) * (((p.1 - p.2 : ℕ) : ℤ) - j)) *
            q ^ ((p.2 : ℤ) * ((p.2 : ℤ) + j)) := by
      rw [← zpow_add₀ hq0]; congr 1
      rw [show ((p.1 - p.2 : ℕ) : ℤ) = (p.1 : ℤ) - p.2 by omega]; ring
    dsimp only [t1, t2]
    rw [hqpow, show (((L - (p.1 - p.2) : ℕ) : ℤ) - p.2) = (L : ℤ) - p.1 by omega,
      show ((p.1 - p.2 : ℕ) : ℤ) - j - p.2 = (p.1 : ℤ) - 2 * p.2 - j by omega]
    ring
  have hinner : ∀ r ∈ Finset.range (L + 1),
      (∑ k ∈ Finset.range (L - r + 1), t2 r k) = qPochhammer q q L * qPochhammer q q L *
        (q ^ ((r : ℤ) * ((r : ℤ) + -j)) * invQPoch q r * invQPoch q ((r : ℤ) + -j) *
          invQPoch q ((L : ℤ) - r) * invQPoch q ((L : ℤ) - (-j) - r)) := fun r hr ↦ by
    rw [Finset.mem_range] at hr
    dsimp only [t2]
    rw [← Finset.mul_sum, ← Finset.mul_sum, sum_range_qChuVandermonde hq0 hq (L - r) r j,
      show L - r + r = L by omega, show ((L - r : ℕ) : ℤ) = (L : ℤ) - r by omega,
      show (L : ℤ) - r + j = (L : ℤ) - (-j) - r by ring, sub_eq_add_neg (r : ℤ) j]
    ring
  symm
  rw [Finset.sum_congr rfl hL,
    ← Finset.sum_sigma (Finset.range (L + 1)) (fun N ↦ Finset.range (N + 1))
      (fun p : (a : ℕ) × ℕ ↦ t1 p.1 p.2),
    hswap, Finset.sum_sigma, Finset.sum_congr rfl hinner, ← Finset.mul_sum,
    sum_range_qChuVandermonde hq0 hq L L (-j)]
  have hzb := zBinom_eq_qPochhammer_mul_invQPoch hq (2 * L) ((L : ℤ) - j)
  rw [Nat.cast_mul, Nat.cast_ofNat] at hzb
  rw [hzb, show L + L = 2 * L by ring, show (L : ℤ) - -j = (L : ℤ) + j by ring,
    show 2 * (L : ℤ) - ((L : ℤ) - j) = (L : ℤ) + j by ring, ← sub_eq_add_neg (L : ℤ) j]
  linear_combination
    (qPochhammer q q (2 * L) * invQPoch q ((L : ℤ) - j) * invQPoch q ((L : ℤ) + j) *
      (1 + qPochhammer q q L * invQPoch q L)) * invQPoch_mul_qPochhammer hq L

section PowerSeriesMod3

open PowerSeries

private lemma ne_zero_of_sq_add_add_one {E : Type*} [Field E] {w : E}
    (hw : w ^ 2 + w + 1 = 0) : w ≠ 0 := by
  rintro rfl; norm_num at hw

private noncomputable def eqSeries {E : Type*} [Field E] (q z : E) : E⟦X⟧ :=
  mk fun n ↦ invQPoch q n * z ^ n

private lemma coeff_eqSeries {E : Type*} [Field E] (q z : E) (n : ℕ) :
    coeff n (eqSeries q z) = invQPoch q n * z ^ n := coeff_mk _ _

private lemma one_sub_mul_eqSeries {E : Type*} [Field E] {q : E}
    (hq : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0) (z : E) :
    (1 - C z * X) * eqSeries q z = eqSeries q (q * z) := by
  ext n; rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul]
  rcases n with _ | n
  · simp [coeff_eqSeries]
  · have h := one_sub_mul_invQPoch_succ hq (n : ℤ)
    rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring,
      invQPoch_natCast, invQPoch_natCast, zpow_natCast] at h
    rw [← pow_one (X : E⟦X⟧), coeff_X_pow_mul, coeff_eqSeries, coeff_eqSeries, coeff_eqSeries,
      invQPoch_natCast, invQPoch_natCast, mul_pow, pow_succ z n]
    linear_combination (z * z ^ n) * h

private lemma qPochhammer_mul_eqSeries {E : Type*} [Field E] {q : E}
    (hq : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0) (a : ℕ) (z : E) :
    qPochhammer (C z * X) (C q) a * eqSeries q z = eqSeries q (z * q ^ a) := by
  induction a generalizing z with
  | zero => simp
  | succ a ih =>
    rw [qPochhammer_succ_left, show C z * X * C q = C (z * q) * X by
        rw [mul_assoc, mul_comm X (C q), ← mul_assoc, ← map_mul],
      mul_assoc, mul_left_comm (1 - C z * X), one_sub_mul_eqSeries hq z, mul_comm q z,
      ih (z * q), pow_succ', mul_assoc]

private noncomputable def cubeInvQPochSeries {E : Type*} [Field E] (q : E) : E⟦X⟧ :=
  mk fun n ↦ if 3 ∣ n then invQPoch (q ^ 3) ((n / 3 : ℕ) : ℤ) else 0

private lemma eqSeries_prod_three_eq {E : Type*} [Field E] {q : E}
    (hq : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0) {w : E} (hw : w ^ 2 + w + 1 = 0) :
    eqSeries q 1 * eqSeries q w * eqSeries q w⁻¹ = cubeInvQPochSeries q := by
  have hw0 : w ≠ 0 := ne_zero_of_sq_add_add_one hw
  have hw_add : 1 + w + w⁻¹ = 0 := mul_right_cancel₀ hw0 <| by
    rw [add_mul, add_mul, one_mul, inv_mul_cancel₀ hw0, zero_mul]; linear_combination hw
  have hq3 : ∀ r : ℕ, 1 - (q ^ 3) ^ (r + 1) ≠ 0 := fun r ↦ by
    rw [← pow_mul, show 3 * (r + 1) = (3 * r + 2) + 1 by ring]; exact hq (3 * r + 2)
  have hs : (C w : E⟦X⟧) * C w⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hw0, map_one]
  have ha : (C w : E⟦X⟧) + C w⁻¹ = -1 := by
    have : (1 : E⟦X⟧) + (C w + C w⁻¹) = 0 := by
      rw [← map_one C, ← map_add, ← map_add, ← add_assoc, hw_add, map_zero]
    linear_combination this
  have h1X3 : (1 - C (1 : E) * X) * (1 - C w * X) * (1 - C w⁻¹ * X) = 1 - X ^ 3 := by
    rw [show (1 - C (1 : E) * X) * (1 - C w * X) * (1 - C w⁻¹ * X) =
      (1 - X) * (1 - (C w + C w⁻¹) * X + (C w * C w⁻¹) * X ^ 2) by rw [map_one, one_mul]; ring,
      ha, hs]; ring
  have hresc (z : E) : rescale q (eqSeries q z) = eqSeries q (q * z) := by
    ext n; rw [coeff_rescale, coeff_eqSeries, coeff_eqSeries, mul_pow]; ring
  have hL : (1 - X ^ 3) * (eqSeries q 1 * eqSeries q w * eqSeries q w⁻¹) =
      rescale q (eqSeries q 1 * eqSeries q w * eqSeries q w⁻¹) := by
    rw [← h1X3, show (1 - C (1 : E) * X) * (1 - C w * X) * (1 - C w⁻¹ * X) *
      (eqSeries q 1 * eqSeries q w * eqSeries q w⁻¹) = ((1 - C (1 : E) * X) * eqSeries q 1) *
        ((1 - C w * X) * eqSeries q w) * ((1 - C w⁻¹ * X) * eqSeries q w⁻¹) by ring,
      one_sub_mul_eqSeries hq 1, one_sub_mul_eqSeries hq w, one_sub_mul_eqSeries hq w⁻¹]
    simp only [map_mul, hresc]
  have hR : (1 - X ^ 3) * cubeInvQPochSeries q = rescale q (cubeInvQPochSeries q) := by
    ext n; rw [sub_mul, one_mul, map_sub, coeff_rescale]
    by_cases hn : n < 3
    · rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;>
        simp [cubeInvQPochSeries, coeff_X_pow_mul']
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
      rw [coeff_X_pow_mul', ite_eq_left_iff.mpr (by omega), show k + 3 - 3 = k by omega]
      simp only [cubeInvQPochSeries, coeff_mk]
      by_cases hk : 3 ∣ k
      · obtain ⟨m, rfl⟩ := hk
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨m + 1, by ring⟩ h),
          ite_eq_left_iff.mpr (fun h ↦ absurd ⟨m, rfl⟩ h),
          show (3 * m + 3) / 3 = m + 1 by omega, show 3 * m / 3 = m by omega,
          show q ^ (3 * m + 3) = (q ^ 3) ^ (m + 1) by rw [← pow_mul, mul_add, mul_one]]
        have h := one_sub_mul_invQPoch_succ hq3 (m : ℤ)
        rw [show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast] at h
        linear_combination h
      · have hk3 : ¬ 3 ∣ k + 3 := fun ⟨m, _⟩ ↦ hk ⟨m - 1, by omega⟩
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk3),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hk), sub_zero, mul_zero]
  ext n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | m
    · simp [coeff_mul, coeff_eqSeries, cubeInvQPochSeries]
    · have h1 := congrArg (coeff (m + 1)) hL; have h2 := congrArg (coeff (m + 1)) hR
      simp only [sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_rescale] at h1 h2
      split_ifs at h1 h2 with h3
      · exact mul_left_cancel₀ (by simpa using hq m)
          (by linear_combination h1 - h2 + ih (m + 1 - 3) (by omega))
      · exact mul_left_cancel₀ (by simpa using hq m) (by linear_combination h1 - h2)

private noncomputable def evenNegBinomSeries {E : Type*} [Field E] (q : E) : E⟦X⟧ :=
  mk fun n ↦
    if 2 ∣ n then (-1 : E) ^ (n / 2) * q ^ ((n / 2).choose 2) * invQPoch q ((n / 2 : ℕ) : ℤ)
    else 0

private lemma coeff_sum_qPochhammer_eq {E : Type*} [Field E] {q : E}
    (hq : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0) {w : E} (hw0 : w ≠ 0) (N k : ℕ) (hk : k ≤ N) :
    coeff k (∑ a ∈ Finset.range (N + 1),
        qPochhammer (C w * X) (C q) a * C (invQPoch q a) * (C w⁻¹ * X) ^ a) =
      coeff k (evenNegBinomSeries q * eqSeries q w⁻¹) := by
  let c : ℕ → ℕ → E := fun a m ↦ (-1 : E) ^ m * q ^ (m.choose 2) * invQPoch q m *
    invQPoch q ((a : ℤ) - m) * w ^ m * (w⁻¹) ^ a
  have hterm (a : ℕ) : qPochhammer (C w * X) (C q) a * C (invQPoch q a) * (C w⁻¹ * X) ^ a =
      ∑ m ∈ Finset.range (a + 1), C (c a m) * X ^ (m + a) := by
    rw [QCalculus.qPochhammer_eq_sum_qBinom, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hqb : qBinom q a m * invQPoch q a = invQPoch q m * invQPoch q ((a : ℤ) - m) := by
      rw [qBinom_eq_qPochhammer_mul_invQPoch hq a m]
      linear_combination (invQPoch q m * invQPoch q ((a : ℤ) - m)) * invQPoch_mul_qPochhammer hq a
    rw [show (-1 : E⟦X⟧) = C (-1) by simp, (map_qBinom (C : E →+* E⟦X⟧) q a m).symm,
      mul_pow, mul_pow, ← map_pow C (-1), ← map_pow C q, ← map_pow C w, ← map_pow C w⁻¹]
    simp only [mul_assoc]
    rw [mul_left_comm (X ^ m) (C (invQPoch q a)), mul_left_comm (X ^ m) (C ((w⁻¹) ^ a)),
      ← pow_add]
    simp only [← mul_assoc, ← map_mul]
    rw [show (-1 : E) ^ m * q ^ m.choose 2 * qBinom q a m * w ^ m * invQPoch q a * (w⁻¹) ^ a =
        c a m by dsimp [c]; linear_combination ((-1 : E) ^ m * q ^ m.choose 2 * w ^ m *
          (w⁻¹) ^ a) * hqb]
  rw [Finset.sum_congr rfl (fun a _ ↦ hterm a), map_sum]
  simp_rw [map_sum, coeff_C_mul_X_pow]
  rw [← Finset.sum_sigma (Finset.range (N + 1)) (fun a ↦ Finset.range (a + 1))
      (fun p : (a : ℕ) × ℕ ↦ if k = p.2 + p.1 then c p.1 p.2 else 0),
    ← Finset.sum_filter (p := fun p : Σ _ : ℕ, ℕ ↦ k = p.2 + p.1), coeff_mul]
  have h2 : (∑ p ∈ Finset.antidiagonal k,
        coeff p.1 (evenNegBinomSeries q) * coeff p.2 (eqSeries q w⁻¹)) =
      ∑ p ∈ (Finset.antidiagonal k).filter (fun p ↦ 2 ∣ p.1),
        (-1 : E) ^ (p.1 / 2) * q ^ ((p.1 / 2).choose 2) * invQPoch q ((p.1 / 2 : ℕ) : ℤ) *
          (invQPoch q p.2 * (w⁻¹) ^ p.2) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [evenNegBinomSeries, coeff_mk, coeff_eqSeries]; split_ifs <;> ring
  rw [h2]
  refine Finset.sum_nbij' (fun p ↦ (2 * p.2, p.1 - p.2)) (fun p ↦ ⟨p.1 / 2 + p.2, p.1 / 2⟩)
    (fun _ hp ↦ by simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range,
      Finset.mem_antidiagonal] at hp ⊢; omega)
    (fun _ hp ↦ by simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_sigma,
      Finset.mem_range] at hp ⊢; omega)
    (fun _ hp ↦ Sigma.ext
      (by simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hp; dsimp; omega)
      (heq_of_eq (by simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hp
                     dsimp; omega)))
    (fun _ hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp; ext <;> dsimp <;> omega)
    fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hp
  have hpow : w ^ p.2 * (w⁻¹) ^ p.1 = (w⁻¹) ^ (p.1 - p.2) := by
    conv_lhs => rw [show p.1 = p.2 + (p.1 - p.2) by omega, pow_add]
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hw0, one_pow, one_mul]
  dsimp only [c]
  rw [show 2 * p.2 / 2 = p.2 by omega, show ((p.1 : ℤ) - p.2) = ((p.1 - p.2 : ℕ) : ℤ) by omega]
  linear_combination
    ((-1 : E) ^ p.2 * q ^ (p.2.choose 2) * invQPoch q p.2 * invQPoch q ((p.1 - p.2 : ℕ) : ℤ)) *
      hpow

private lemma stepB_split_field {E : Type*} [Field E] {q : E} (hq : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0)
    {w : E} (hw : w ^ 2 + w + 1 = 0) (hdiff : w - w⁻¹ ≠ 0) (N : ℕ) :
    (∑ j ∈ Finset.Icc (-(N : ℤ)) N, (legendreSym 3 (j + 1) : E) * trinomialT0 N j q) =
      ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
        if 2 * m + 3 * n = N then
          (-1 : E) ^ m * q ^ (m * (m - 1) / 2) * qPochhammer q q N *
            invQPoch q m * invQPoch (q ^ 3) n
        else 0 := by
  have hw0 : w ≠ 0 := ne_zero_of_sq_add_add_one hw
  have hleg : (∑ j ∈ Finset.Icc (-(N : ℤ)) N, (legendreSym 3 (j + 1) : E) * trinomialT0 N j q) =
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N, w ^ j * trinomialT0 N j q := by
    apply mul_left_cancel₀ hdiff; rw [Finset.mul_sum, Finset.mul_sum]
    have h1 : (∑ j ∈ Finset.Icc (-(N : ℤ)) N,
          (w - w⁻¹) * ((legendreSym 3 (j + 1) : E) * trinomialT0 N j q)) =
        ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
          (w * (w ^ j * trinomialT0 N j q) - w⁻¹ ^ (j + 1) * trinomialT0 N j q) :=
      Finset.sum_congr rfl fun j _ ↦ by
        have hl := ZMod.legendreSym_three_mul_sub_inv_of_sq_add_add_one hw (j + 1)
        have hzj : w * w ^ j = w ^ (j + 1) := by rw [zpow_add_one₀ hw0, mul_comm]
        linear_combination (trinomialT0 N j q) * hl - (trinomialT0 N j q) * hzj
    have h2 : (∑ j ∈ Finset.Icc (-(N : ℤ)) N, w⁻¹ ^ (j + 1) * trinomialT0 N j q) =
        ∑ j ∈ Finset.Icc (-(N : ℤ)) N, w⁻¹ * (w ^ j * trinomialT0 N j q) :=
      Finset.sum_nbij' Neg.neg Neg.neg
        (fun _ hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
        (fun _ hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
        (fun _ _ ↦ neg_neg _) (fun _ _ ↦ neg_neg _) fun j _ ↦ by
          have hwpow : w⁻¹ ^ (j + 1) = w⁻¹ * w ^ (-j) := by
            rw [zpow_add_one₀ (inv_ne_zero hw0), inv_zpow, ← zpow_neg, mul_comm]
          rw [show (Neg.neg j : ℤ) = -j from rfl, trinomialT0_neg, hwpow, mul_assoc]
    rw [h1, Finset.sum_sub_distrib, h2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hleg]
  set Ptrunc : E⟦X⟧ := eqSeries q 1 *
    ∑ a ∈ Finset.range (N + 1), C (invQPoch q a) * (C w⁻¹ * X) ^ a * eqSeries q (w * q ^ a)
  have hPtrunc_eq : Ptrunc = (eqSeries q 1 * eqSeries q w) * ∑ a ∈ Finset.range (N + 1),
      qPochhammer (C w * X) (C q) a * C (invQPoch q a) * (C w⁻¹ * X) ^ a := by
    dsimp only [Ptrunc]; rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [← qPochhammer_mul_eqSeries hq a w]; ring
  have hcoeff_P : coeff N Ptrunc = coeff N (evenNegBinomSeries q * cubeInvQPochSeries q) := by
    rw [hPtrunc_eq, coeff_mul]
    trans ∑ p ∈ Finset.antidiagonal N, coeff p.1 (eqSeries q 1 * eqSeries q w) *
        coeff p.2 (evenNegBinomSeries q * eqSeries q w⁻¹)
    · exact Finset.sum_congr rfl fun p hp ↦ by
        rw [Finset.mem_antidiagonal] at hp; rw [coeff_sum_qPochhammer_eq hq hw0 N p.2 (by omega)]
    · rw [← coeff_mul,
        show (eqSeries q 1 * eqSeries q w) * (evenNegBinomSeries q * eqSeries q w⁻¹) =
          evenNegBinomSeries q * (eqSeries q 1 * eqSeries q w * eqSeries q w⁻¹) by ring,
        eqSeries_prod_three_eq hq hw]
  have hcoeff_P_eval : qPochhammer q q N * coeff N Ptrunc =
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N, w ^ j * trinomialT0 N j q := by
    dsimp only [Ptrunc]; rw [coeff_mul, Finset.mul_sum]
    have hinner : ∀ p ∈ Finset.antidiagonal N,
        qPochhammer q q N * (coeff p.1 (eqSeries q 1) * coeff p.2 (∑ a ∈ Finset.range (N + 1),
          C (invQPoch q a) * (C w⁻¹ * X) ^ a * eqSeries q (w * q ^ a))) =
        ∑ a ∈ Finset.range (N + 1), if a ≤ p.2 then
            qPochhammer q q N * (invQPoch q a * invQPoch q (p.2 - a : ℕ) *
              invQPoch q p.1 * (w⁻¹) ^ a * w ^ (p.2 - a) * q ^ (a * (p.2 - a)))
          else 0 := fun p _ ↦ by
      rw [map_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [mul_pow, show C (invQPoch q a) * (C w⁻¹ ^ a * X ^ a) * eqSeries q (w * q ^ a) =
          C (invQPoch q a * (w⁻¹) ^ a) * (X ^ a * eqSeries q (w * q ^ a)) by
            rw [← map_pow, map_mul]; ring, coeff_C_mul, coeff_X_pow_mul']
      split_ifs
      · simp only [coeff_eqSeries, one_pow, mul_one, mul_pow, ← pow_mul]; ring
      · ring
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_product',
      ← Finset.sum_filter (p := fun x : (ℕ × ℕ) × ℕ ↦ x.2 ≤ x.1.2)]
    symm
    have hsum_trinom : (∑ j ∈ Finset.Icc (-(N : ℤ)) N, w ^ j * trinomialT0 N j q) =
        ∑ p ∈ (Finset.Icc (-(N : ℤ)) N ×ˢ Finset.range (N + 1)).filter
            (fun p ↦ 0 ≤ (p.2 : ℤ) + p.1 ∧ 0 ≤ (N : ℤ) - 2 * p.2 - p.1),
          w ^ p.1 * (q ^ ((p.2 : ℤ) * ((p.2 : ℤ) + p.1)) * qPochhammer q q N * invQPoch q p.2 *
            invQPoch q ((p.2 : ℤ) + p.1) * invQPoch q ((N : ℤ) - 2 * p.2 - p.1)) := by
      simp_rw [trinomialT0, Finset.mul_sum, ← Finset.sum_product']
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs with h
      · rfl
      · rcases not_and_or.mp h with hlt | hlt <;> simp [invQPoch_of_neg q (not_le.mp hlt)]
    rw [hsum_trinom]
    refine Finset.sum_nbij'
      (fun p : ℤ × ℕ ↦ ((((N : ℤ) - 2 * p.2 - p.1).toNat, p.2 + ((p.2 : ℤ) + p.1).toNat), p.2))
      (fun x : (ℕ × ℕ) × ℕ ↦ ((x.1.2 : ℤ) - 2 * x.2, x.2))
      (fun _ hp ↦ by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_range, Finset.mem_antidiagonal] at hp ⊢; omega)
      (fun ⟨⟨_, _⟩, _⟩ hx ↦ by simp only [Finset.mem_filter, Finset.mem_product,
        Finset.mem_antidiagonal, Finset.mem_range, Finset.mem_Icc] at hx ⊢; omega)
      (fun _ hp ↦ Prod.ext
        (by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          Finset.mem_range] at hp; dsimp; omega) rfl)
      (fun ⟨⟨_, _⟩, _⟩ hx ↦ by simp only [Finset.mem_filter, Finset.mem_product,
        Finset.mem_antidiagonal, Finset.mem_range] at hx; ext <;> dsimp <;> omega)
      fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp
    have hb : (((p.2 : ℤ) + p.1).toNat : ℤ) = (p.2 : ℤ) + p.1 := by omega
    have hc : (((N : ℤ) - 2 * p.2 - p.1).toNat : ℤ) = (N : ℤ) - 2 * p.2 - p.1 := by omega
    have hqpow : q ^ ((p.2 : ℤ) * ((p.2 : ℤ) + p.1)) = q ^ (p.2 * ((p.2 : ℤ) + p.1).toNat) := by
      rw [← zpow_natCast, Nat.cast_mul, hb]
    have hwpow : w ^ p.1 = (w⁻¹) ^ p.2 * w ^ ((p.2 : ℤ) + p.1).toNat := by
      rw [← zpow_natCast w⁻¹, ← zpow_natCast w, hb, inv_zpow, ← zpow_neg,
        ← zpow_add₀ hw0, show -(p.2 : ℤ) + ((p.2 : ℤ) + p.1) = p.1 by ring]
    dsimp only
    rw [show p.2 + ((p.2 : ℤ) + p.1).toNat - p.2 = ((p.2 : ℤ) + p.1).toNat by omega,
      hqpow, hwpow, hb, hc]; ring
  have hcoeff_AB :
      qPochhammer q q N * coeff N (evenNegBinomSeries q * cubeInvQPochSeries q) =
        ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
          if 2 * m + 3 * n = N then
            (-1 : E) ^ m * q ^ (m * (m - 1) / 2) * qPochhammer q q N *
              invQPoch q m * invQPoch (q ^ 3) n
          else 0 := by
    rw [coeff_mul, Finset.mul_sum]
    have hAB1 : (∑ p ∈ Finset.antidiagonal N, qPochhammer q q N *
          (coeff p.1 (evenNegBinomSeries q) * coeff p.2 (cubeInvQPochSeries q))) =
        ∑ p ∈ (Finset.antidiagonal N).filter (fun p ↦ 2 ∣ p.1 ∧ 3 ∣ p.2),
          (-1 : E) ^ (p.1 / 2) * q ^ ((p.1 / 2) * ((p.1 / 2) - 1) / 2) *
            qPochhammer q q N * invQPoch q ((p.1 / 2 : ℕ) : ℤ) *
            invQPoch (q ^ 3) ((p.2 / 3 : ℕ) : ℤ) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [evenNegBinomSeries, cubeInvQPochSeries, coeff_mk]
      by_cases h1 : 2 ∣ p.1 <;> by_cases h2 : 3 ∣ p.2
      · simp [h1, h2, Nat.choose_two_right]; ring
      all_goals simp [h1, h2]
    rw [hAB1]; symm
    rw [← Finset.sum_product',
      ← Finset.sum_filter (p := fun mn : ℕ × ℕ ↦ 2 * mn.1 + 3 * mn.2 = N)]
    refine Finset.sum_nbij' (fun mn : ℕ × ℕ ↦ (2 * mn.1, 3 * mn.2))
      (fun p : ℕ × ℕ ↦ (p.1 / 2, p.2 / 3))
      (fun _ hmn ↦ by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_antidiagonal] at hmn ⊢; omega)
      (fun _ hp ↦ by simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_product,
        Finset.mem_range] at hp ⊢; omega)
      (fun _ _ ↦ by ext <;> dsimp <;> omega)
      (fun _ hp ↦ by
        simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp; ext <;> dsimp <;> omega)
      fun mn _ ↦ by
        dsimp
        rw [show 2 * mn.1 / 2 = mn.1 by omega, show 2 * (mn.1 : ℤ) / 2 = mn.1 by omega,
          show 3 * (mn.2 : ℤ) / 3 = mn.2 by omega]
  rw [← hcoeff_P_eval, hcoeff_P, hcoeff_AB]

private lemma stepB {K : Type*} [Field K] [CharZero K] {q : K}
    (hq : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0) (N : ℕ) :
    (∑ j ∈ Finset.Icc (-(N : ℤ)) N, (legendreSym 3 (j + 1) : K) * trinomialT0 N j q) =
      ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
        if 2 * m + 3 * n = N then
          (-1 : K) ^ m * q ^ (m * (m - 1) / 2) * qPochhammer q q N *
            invQPoch q m * invQPoch (q ^ 3) n
        else 0 := by
  let f : Polynomial K := Polynomial.X ^ 2 + Polynomial.X + 1
  let E := f.SplittingField
  let φ : K →+* E := algebraMap K E
  have hφ_inj : Function.Injective φ := RingHom.injective φ
  have hdeg : (f.map φ).degree ≠ 0 := by
    have hX1 : (Polynomial.X + Polynomial.C (1 : K)).natDegree <
        (Polynomial.X ^ 2 : Polynomial K).natDegree := by
      rw [Polynomial.natDegree_X_add_C, Polynomial.natDegree_X_pow]; decide
    have hf : f.natDegree = 2 := by
      simpa [f, add_assoc] using Polynomial.natDegree_add_eq_left_of_natDegree_lt hX1
    have hnat : (f.map φ).natDegree = 2 := by
      rw [Polynomial.natDegree_map_eq_of_injective hφ_inj, hf]
    rw [Polynomial.degree_eq_natDegree (Polynomial.ne_zero_of_natDegree_gt (hnat ▸ zero_lt_two)),
      hnat]; decide
  obtain ⟨w, hw_eval⟩ := (Polynomial.SplittingField.splits f).exists_eval_eq_zero hdeg
  have hw : w ^ 2 + w + 1 = 0 := by simpa [f, Polynomial.eval_map] using hw_eval
  have hw0 : w ≠ 0 := ne_zero_of_sq_add_add_one hw
  have hdiff : w - w⁻¹ ≠ 0 := fun h ↦ by
    have hsq : w ^ 2 = 1 := by
      have hm : (w - w⁻¹) * w = 0 := by rw [h, zero_mul]
      rw [sub_mul, inv_mul_cancel₀ hw0] at hm; linear_combination hm
    have h3 : (3 : E) = 0 := by linear_combination (2 - w) * (hw - hsq) + hsq
    have : (3 : K) = 0 := hφ_inj (by rw [map_ofNat, map_zero, h3])
    norm_num at this
  have hqE : ∀ m : ℕ, 1 - φ q ^ (m + 1) ≠ 0 := fun m hm ↦ hq m (hφ_inj (by simpa [φ] using hm))
  have map_invQPoch (a : K) (z : ℤ) : φ (invQPoch a z) = invQPoch (φ a) z := by
    rw [invQPoch_def, invQPoch_def]; split_ifs <;> simp [map_qPochhammer]
  have map_trinom (j : ℤ) : φ (trinomialT0 N j q) = trinomialT0 N j (φ q) := by
    dsimp only [trinomialT0]; rw [map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [map_mul, map_zpow₀, map_qPochhammer, map_invQPoch]
  apply hφ_inj
  have h1 : φ (∑ j ∈ Finset.Icc (-(N : ℤ)) N, (legendreSym 3 (j + 1) : K) * trinomialT0 N j q) =
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N, (legendreSym 3 (j + 1) : E) * trinomialT0 N j (φ q) := by
    simp only [map_sum, map_mul, map_intCast, map_trinom]
  have h2 : φ (∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
        if 2 * m + 3 * n = N then (-1 : K) ^ m * q ^ (m * (m - 1) / 2) * qPochhammer q q N *
          invQPoch q m * invQPoch (q ^ 3) n else 0) =
      ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
        if 2 * m + 3 * n = N then (-1 : E) ^ m * φ q ^ (m * (m - 1) / 2) *
          qPochhammer (φ q) (φ q) N * invQPoch (φ q) m * invQPoch (φ q ^ 3) n else 0 := by
    simp only [map_sum, apply_ite φ, map_mul, map_pow, map_neg, map_one, map_qPochhammer,
      map_invQPoch, map_zero]
  rw [h1, h2]
  exact stepB_split_field hqE hw hdiff N

end PowerSeriesMod3

section InversionAndFinish

private lemma two_mul_tri_div (n : ℕ) : (2 : ℤ) * ((n * (n + 1) / 2 : ℕ) : ℤ) = n * (n + 1) := by
  exact_mod_cast Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

private lemma qPochhammer_inv_self {K : Type*} [Field K] {q : K} (hq0 : q ≠ 0) (m : ℕ) :
    qPochhammer q⁻¹ q⁻¹ m = (-1 : K) ^ m * (q ^ (m * (m + 1) / 2))⁻¹ * qPochhammer q q m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [qPochhammer_succ, ih, qPochhammer_succ]
    have hfac : 1 - q⁻¹ * q⁻¹ ^ m = (-1 : K) * (q ^ (m + 1))⁻¹ * (1 - q ^ (m + 1)) := by
      rw [← pow_succ', inv_pow, pow_succ' q m]; field_simp [hq0]; ring
    have hexp : m * (m + 1) / 2 + (m + 1) = (m + 1) * (m + 2) / 2 := by
      have h1 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self m))
      have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (m + 1)))
      have : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by ring
      omega
    rw [hfac, pow_succ' (-1 : K) m, ← hexp, pow_add, mul_inv]; ring

private lemma invQPoch_inv_self {K : Type*} [Field K] {q : K} (hq0 : q ≠ 0) (m : ℕ) :
    invQPoch q⁻¹ (m : ℤ) = (-1 : K) ^ m * q ^ (m * (m + 1) / 2) * invQPoch q (m : ℤ) := by
  rw [invQPoch_natCast, invQPoch_natCast, qPochhammer_inv_self hq0 m, mul_inv, mul_inv, inv_inv,
    show ((-1 : K) ^ m)⁻¹ = (-1 : K) ^ m by rw [← inv_pow, inv_neg, inv_one]]

private lemma one_sub_inv_pow_succ_ne_zero {K : Type*} [Field K] {q : K} (hq0 : q ≠ 0)
    (hq : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0) (m : ℕ) : 1 - (q⁻¹) ^ (m + 1) ≠ 0 := fun h ↦ by
  apply hq m
  have hm : (1 - (q⁻¹) ^ (m + 1)) * q ^ (m + 1) = 0 := by rw [h, zero_mul]
  rw [sub_mul, one_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hq0)] at hm
  linear_combination -hm

private lemma stepC_invert {K : Type*} [Field K] [CharZero K] {q : K} (hq0 : q ≠ 0)
    (hq : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0) (N : ℕ) :
    (∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        (legendreSym 3 (j + 1) : K) * q ^ (j ^ 2) * trinomialR N j q) =
      ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
        if 2 * m + 3 * n = N then
          q ^ (2 * m ^ 2 + 6 * m * n + 6 * n ^ 2) * qPochhammer q q N *
            invQPoch q m * invQPoch (q ^ 3) n
        else 0 := by
  have hB := congrArg (fun x ↦ q ^ (N ^ 2) * x) (stepB (one_sub_inv_pow_succ_ne_zero hq0 hq) N)
  rw [Finset.mul_sum, Finset.mul_sum] at hB
  have h3_ne : q ^ 3 ≠ 0 := pow_ne_zero 3 hq0
  have hlhs_congr :
      (∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        q ^ (N ^ 2) * ((legendreSym 3 (j + 1) : K) * trinomialT0 N j q⁻¹)) =
      ∑ j ∈ Finset.Icc (-(N : ℤ)) N,
        (legendreSym 3 (j + 1) : K) * q ^ (j ^ 2) * trinomialR N j q := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [trinomialT0, trinomialR, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hcond : 0 ≤ (k : ℤ) + j ∧ 0 ≤ (N : ℤ) - 2 * k - j
    · obtain ⟨b, hb⟩ : ∃ b : ℕ, (k : ℤ) + j = b :=
        ⟨((k : ℤ) + j).toNat, (Int.toNat_of_nonneg hcond.1).symm⟩
      obtain ⟨c, hc⟩ : ∃ c : ℕ, (N : ℤ) - 2 * k - j = c :=
        ⟨((N : ℤ) - 2 * k - j).toNat, (Int.toNat_of_nonneg hcond.2).symm⟩
      have hsign : (-1 : K) ^ N * (-1 : K) ^ k * (-1 : K) ^ b * (-1 : K) ^ c = 1 := by
        rw [← pow_add, ← pow_add, ← pow_add, show N + k + b + c = 2 * N by omega,
          pow_mul, neg_one_sq, one_pow]
      have hexp : ((N ^ 2 : ℕ) : ℤ) + -((k : ℤ) * b) + (-((N * (N + 1) / 2 : ℕ) : ℤ)) +
            ((k * (k + 1) / 2 : ℕ) : ℤ) + ((b * (b + 1) / 2 : ℕ) : ℤ) +
            ((c * (c + 1) / 2 : ℕ) : ℤ) =
          j ^ 2 + (((N : ℤ) - k - j) * ((N : ℤ) - k) + (k : ℤ) * b) := by
        apply Int.eq_of_mul_eq_mul_left (by decide : (2 : ℤ) ≠ 0)
        simp only [mul_add (2 : ℤ), mul_neg (2 : ℤ)]
        rw [two_mul_tri_div N, two_mul_tri_div k, two_mul_tri_div b, two_mul_tri_div c]
        push_cast
        rw [show j = (b : ℤ) - k by omega, show (N : ℤ) = k + b + c by omega]; ring
      have hqpow : q ^ (N ^ 2) * (q⁻¹) ^ ((k : ℤ) * b) * (q ^ (N * (N + 1) / 2))⁻¹ *
            q ^ (k * (k + 1) / 2) * q ^ (b * (b + 1) / 2) * q ^ (c * (c + 1) / 2) =
          q ^ (j ^ 2) * q ^ (((N : ℤ) - k - j) * ((N : ℤ) - k) + (k : ℤ) * b) := by
        rw [inv_zpow, ← zpow_neg, ← zpow_natCast q (N ^ 2), ← zpow_natCast q (N * (N + 1) / 2),
          ← zpow_neg, ← zpow_natCast q (k * (k + 1) / 2), ← zpow_natCast q (b * (b + 1) / 2),
          ← zpow_natCast q (c * (c + 1) / 2), ← zpow_add₀ hq0, ← zpow_add₀ hq0,
          ← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0, hexp, zpow_add₀ hq0]
      rw [hb, hc, qPochhammer_inv_self hq0 N, invQPoch_inv_self hq0 k,
        invQPoch_inv_self hq0 b, invQPoch_inv_self hq0 c]
      linear_combination
        (legendreSym 3 (j + 1) : K) * (qPochhammer q q N * invQPoch q k * invQPoch q b *
          invQPoch q c) * ((q ^ (N ^ 2) * (q⁻¹) ^ ((k : ℤ) * b) * (q ^ (N * (N + 1) / 2))⁻¹ *
            q ^ (k * (k + 1) / 2) * q ^ (b * (b + 1) / 2) * q ^ (c * (c + 1) / 2)) * hsign +
          hqpow)
    · rcases not_and_or.mp hcond with hlt | hlt <;> simp [invQPoch_of_neg _ (not_le.mp hlt)]
  have hrhs_congr :
      (∑ m ∈ Finset.range (N + 1), q ^ (N ^ 2) * ∑ n ∈ Finset.range (N + 1),
        if 2 * m + 3 * n = N then (-1 : K) ^ m * (q⁻¹) ^ (m * (m - 1) / 2) *
          qPochhammer q⁻¹ q⁻¹ N * invQPoch q⁻¹ m * invQPoch (q⁻¹ ^ 3) n else 0) =
      ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
        if 2 * m + 3 * n = N then q ^ (2 * m ^ 2 + 6 * m * n + 6 * n ^ 2) *
          qPochhammer q q N * invQPoch q m * invQPoch (q ^ 3) n else 0 := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs with hmn
    · have hsign : (-1 : K) ^ m * (-1 : K) ^ N * (-1 : K) ^ m * (-1 : K) ^ n = 1 := by
        rw [← pow_add, ← pow_add, ← pow_add, show m + N + m + n = 2 * (2 * m + 2 * n) by omega,
          pow_mul, neg_one_sq, one_pow]
      have hdivm1 : (2 : ℤ) * ((m * (m - 1) / 2 : ℕ) : ℤ) = ((m * (m - 1) : ℕ) : ℤ) := by
        exact_mod_cast Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self m))
      have hmm : (m : ℤ) * ((m : ℤ) - 1) = ((m * (m - 1) : ℕ) : ℤ) := by cases m <;> simp
      have hexp : ((N ^ 2 : ℕ) : ℤ) + (-((m * (m - 1) / 2 : ℕ) : ℤ)) +
            (-((N * (N + 1) / 2 : ℕ) : ℤ)) + ((m * (m + 1) / 2 : ℕ) : ℤ) +
            ((3 * (n * (n + 1) / 2) : ℕ) : ℤ) =
          ((2 * m ^ 2 + 6 * m * n + 6 * n ^ 2 : ℕ) : ℤ) := by
        apply Int.eq_of_mul_eq_mul_left (by decide : (2 : ℤ) ≠ 0)
        simp only [mul_add (2 : ℤ), mul_neg (2 : ℤ)]
        rw [two_mul_tri_div N, hdivm1, two_mul_tri_div m,
          show (2 : ℤ) * ((3 * (n * (n + 1) / 2) : ℕ) : ℤ) =
            3 * ((2 : ℤ) * ((n * (n + 1) / 2 : ℕ) : ℤ)) by push_cast; ring,
          two_mul_tri_div n, ← hmm]
        push_cast; rw [show (N : ℤ) = 2 * m + 3 * n by exact_mod_cast hmn.symm]; ring
      have hqpow : q ^ (N ^ 2) * (q⁻¹) ^ (m * (m - 1) / 2) * (q ^ (N * (N + 1) / 2))⁻¹ *
            q ^ (m * (m + 1) / 2) * (q ^ 3) ^ (n * (n + 1) / 2) =
          q ^ (2 * m ^ 2 + 6 * m * n + 6 * n ^ 2) := by
        rw [inv_pow, ← pow_mul q 3, ← zpow_natCast q (N ^ 2),
          ← zpow_natCast q (m * (m - 1) / 2), ← zpow_neg,
          ← zpow_natCast q (N * (N + 1) / 2), ← zpow_neg,
          ← zpow_natCast q (m * (m + 1) / 2), ← zpow_natCast q (3 * (n * (n + 1) / 2)),
          ← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0, ← zpow_add₀ hq0, hexp, zpow_natCast]
      rw [show (q⁻¹) ^ 3 = (q ^ 3)⁻¹ from inv_pow q 3, qPochhammer_inv_self hq0 N,
        invQPoch_inv_self hq0 m, invQPoch_inv_self h3_ne n]
      linear_combination
        (qPochhammer q q N * invQPoch q m * invQPoch (q ^ 3) n) *
          ((q ^ (N ^ 2) * (q⁻¹) ^ (m * (m - 1) / 2) * (q ^ (N * (N + 1) / 2))⁻¹ *
            q ^ (m * (m + 1) / 2) * (q ^ 3) ^ (n * (n + 1) / 2)) * hsign + hqpow)
    · rw [mul_zero]
  rw [← hlhs_congr, ← hrhs_congr, hB]

private lemma sum_range_subset_eq {M : Type*} [AddCommMonoid M] {a b : ℕ} (hab : a ≤ b)
    (f : ℕ → M) (hf : ∀ x, a ≤ x → f x = 0) :
    ∑ x ∈ Finset.range a, f x = ∑ x ∈ Finset.range b, f x :=
  Finset.sum_subset (Finset.range_mono hab) fun x _ hx ↦
    hf x (Nat.not_lt.mp (Finset.mem_range.not.mp hx))

/-- Finite Berkovich–Uncu Capparelli polynomial identity: for any field `K` of characteristic zero,
`q : K` with `1 - q ^ (m + 1) ≠ 0` for all `m : ℕ`, and `L : ℕ`,
$$\sum_{m, n \ge 0} \frac{q^{2m^2 + 6mn + 6n^2} (q; q)_L}{(q)_{L - 3n - 2m} (q)_m (q^3)_n} =
\sum_{j = -L}^L \left(\frac{j + 1}{3}\right) q^{j^2} \binom{2L}{L - j}_q.$$ -/
theorem berkovich_uncu_capparelli_finite {K : Type*} [Field K] [CharZero K] {q : K}
    (hq : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0) (L : ℕ) :
    ∑ m ∈ Finset.range (L + 1), ∑ n ∈ Finset.range (L + 1),
        q ^ (2 * m ^ 2 + 6 * m * n + 6 * n ^ 2) * TauCeti.qPochhammer q q L *
          QSeries.A2Bailey.invQPoch q ((L : ℤ) - 3 * n - 2 * m) *
          QSeries.A2Bailey.invQPoch q m * QSeries.A2Bailey.invQPoch (q ^ 3) n =
      ∑ j ∈ Finset.Icc (-(L : ℤ)) L,
        (legendreSym 3 (j + 1) : K) * q ^ (j ^ 2) *
          QAnalogue.zBinom q (2 * (L : ℤ)) ((L : ℤ) - j) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hlhs :
        (∑ m ∈ Finset.range (L + 1), ∑ n ∈ Finset.range (L + 1),
          (0 : K) ^ (2 * m ^ 2 + 6 * m * n + 6 * n ^ 2) * qPochhammer 0 0 L *
            invQPoch 0 ((L : ℤ) - 3 * n - 2 * m) * invQPoch 0 m * invQPoch ((0 : K) ^ 3) n) =
          1 := by
      rw [Finset.sum_eq_single 0 _ (fun h ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos L)) h),
        Finset.sum_eq_single 0 _ (fun h ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos L)) h)]
      · simp [qPochhammer_zero_right]
      · intro n _ hn; rw [zero_pow (by positivity), zero_mul, zero_mul, zero_mul, zero_mul]
      · intro m _ hm; exact Finset.sum_eq_zero fun n _ ↦ by
          rw [zero_pow (by positivity), zero_mul, zero_mul, zero_mul, zero_mul]
    have hrhs :
        (∑ j ∈ Finset.Icc (-(L : ℤ)) L,
          (legendreSym 3 (j + 1) : K) * (0 : K) ^ (j ^ 2) *
            zBinom 0 (2 * (L : ℤ)) ((L : ℤ) - j)) = 1 := by
      rw [Finset.sum_eq_single 0 _ (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h)]
      · simp [zBinom_zero_base, show (0 : ℤ) ≤ L ∧ (L : ℤ) ≤ 2 * (L : ℤ) by omega]
      · intro j _ hj; rw [zero_zpow _ (pow_ne_zero 2 hj), mul_zero, zero_mul]
    rw [hlhs, hrhs]
  · let rj : ℕ → ℤ → K := fun N j ↦ (legendreSym 3 (j + 1) : K) * q ^ (j ^ 2) * trinomialR N j q
    let gmn : ℕ → ℕ → ℕ → K := fun N m n ↦
      if 2 * m + 3 * n = N then q ^ (2 * m ^ 2 + 6 * m * n + 6 * n ^ 2) *
        qPochhammer q q N * invQPoch q m * invQPoch (q ^ 3) n else 0
    let lhsT : ℕ → ℕ → K := fun m n ↦ q ^ (2 * m ^ 2 + 6 * m * n + 6 * n ^ 2) *
      qPochhammer q q L * invQPoch q ((L : ℤ) - 3 * n - 2 * m) * invQPoch q m * invQPoch (q ^ 3) n
    have hsum_N :
        (∑ N ∈ Finset.range (L + 1), zBinom q (L : ℤ) N * ∑ j ∈ Finset.Icc (-(N : ℤ)) N, rj N j) =
        ∑ N ∈ Finset.range (L + 1), zBinom q (L : ℤ) N *
          ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1), gmn N m n :=
      Finset.sum_congr rfl fun N _ ↦ stepC_invert hq0 hq N ▸ rfl
    have hswap_rhs :
        (∑ N ∈ Finset.range (L + 1), zBinom q (L : ℤ) N * ∑ j ∈ Finset.Icc (-(N : ℤ)) N, rj N j) =
        ∑ j ∈ Finset.Icc (-(L : ℤ)) L,
          (legendreSym 3 (j + 1) : K) * q ^ (j ^ 2) * zBinom q (2 * (L : ℤ)) ((L : ℤ) - j) := by
      have hpad : ∀ N ∈ Finset.range (L + 1),
          zBinom q (L : ℤ) N * (∑ j ∈ Finset.Icc (-(N : ℤ)) N, rj N j) =
          ∑ j ∈ Finset.Icc (-(L : ℤ)) L, (legendreSym 3 (j + 1) : K) * q ^ (j ^ 2) *
            (zBinom q (L : ℤ) N * trinomialR N j q) := fun N hN ↦ by
        have hNL : N ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hN)
        rw [Finset.mul_sum]
        trans ∑ j ∈ Finset.Icc (-(N : ℤ)) N, (legendreSym 3 (j + 1) : K) * q ^ (j ^ 2) *
            (zBinom q (L : ℤ) N * trinomialR N j q)
        · exact Finset.sum_congr rfl fun j _ ↦ by dsimp [rj]; ring
        · refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega)) fun j _ hj ↦ ?_
          rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj
          have hz : trinomialR N j q = 0 := Finset.sum_eq_zero fun k hk ↦ by
            rw [Finset.mem_range] at hk
            rcases hj with hlt | hgt
            · simp [invQPoch_of_neg q (n := (k : ℤ) + j) (by omega)]
            · simp [invQPoch_of_neg q (n := (N : ℤ) - 2 * k - j) (by omega)]
          rw [hz, mul_zero, mul_zero]
      rw [Finset.sum_congr rfl hpad, Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [← Finset.mul_sum, ← zBinom_two_mul_eq_sum_trinomialR hq0 hq L j]
    have hswap_lhs :
        (∑ N ∈ Finset.range (L + 1), zBinom q (L : ℤ) N *
          ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1), gmn N m n) =
        ∑ m ∈ Finset.range (L + 1), ∑ n ∈ Finset.range (L + 1), lhsT m n := by
      have hterm : ∀ N ∈ Finset.range (L + 1),
          zBinom q (L : ℤ) N *
            (∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1), gmn N m n) =
          ∑ m ∈ Finset.range (L + 1), ∑ n ∈ Finset.range (L + 1),
            if 2 * m + 3 * n = N then lhsT m n else 0 := fun N hN ↦ by
        have hNL : N ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hN)
        rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
        trans ∑ m ∈ Finset.range (L + 1), ∑ n ∈ Finset.range (L + 1),
            zBinom q (L : ℤ) N * gmn N m n
        · rw [sum_range_subset_eq (b := L + 1) (by omega) _ fun m hm ↦
            Finset.sum_eq_zero fun n _ ↦ by
              dsimp [gmn]; rw [ite_eq_right_iff.mpr (by omega), mul_zero]]
          exact Finset.sum_congr rfl fun m _ ↦
            sum_range_subset_eq (b := L + 1) (by omega) _ fun n hn ↦ by
              dsimp [gmn]; rw [ite_eq_right_iff.mpr (by omega), mul_zero]
        · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
          dsimp [gmn, lhsT]
          split_ifs with hmn
          · rw [zBinom_natCast, qBinom_eq_qPochhammer_mul_invQPoch hq L N,
              show (L : ℤ) - N = (L : ℤ) - 3 * n - 2 * m by omega]
            linear_combination
              (q ^ (2 * m ^ 2 + 6 * m * n + 6 * n ^ 2) * qPochhammer q q L *
                invQPoch q ((L : ℤ) - 3 * n - 2 * m) * invQPoch q m * invQPoch (q ^ 3) n) *
                invQPoch_mul_qPochhammer hq N
          · rw [mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      by_cases hle : 2 * m + 3 * n ≤ L
      · rw [Finset.sum_eq_single (2 * m + 3 * n)
          (fun N _ hN ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hN)
          (fun hmem ↦ absurd (Finset.mem_range.mpr (by omega)) hmem),
          ite_eq_left_iff.mpr (by tauto)]
      · dsimp [lhsT]
        rw [Finset.sum_eq_zero fun N hN ↦ by
            rw [Finset.mem_range] at hN; exact ite_eq_right_iff.mpr fun h ↦ by omega,
          invQPoch_of_neg q (n := (L : ℤ) - 3 * n - 2 * m) (by omega)]
        ring
    exact hswap_lhs.symm.trans (hsum_N.symm.trans hswap_rhs)

end InversionAndFinish

end Theorem13

/-! ### Capparelli analytic identity -/

section CapparelliAnalytic

/-- Five-factor $q$-Pochhammer expansion of `QCalculus.quintupleProduct` matching
$Q(q, z) = (q, -z, -q/z; q)_\infty (q/z^2, z^2 q; q^2)_\infty$. -/
theorem quintupleProduct_capid_eq {𝕜 : Type*} [NormedField 𝕜] (q z : 𝕜) :
    QCalculus.quintupleProduct z q =
      TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf (-z) q *
        TauCeti.qPochhammerInf (-q / z) q * TauCeti.qPochhammerInf (q / z ^ 2) (q ^ 2) *
        TauCeti.qPochhammerInf (z ^ 2 * q) (q ^ 2) :=
  QCalculus.quintupleProduct_eq_prod_five z q

/-- Analytic Capparelli identity (Kanade–Russell / Kurşungöz double-sum form): for `‖q‖ < 1`
in `ℂ`,
$$\sum_{m, n \ge 0} \frac{q^{2m^2 + 6mn + 6n^2}}{(q; q)_m (q^3; q^3)_n} =
\frac{Q(q^6, -q)}{(q; q)_\infty}.$$ -/
theorem capparelli_analytic_identity {q : ℂ} (hq : ‖q‖ < 1) :
    ∑' p : ℕ × ℕ, q ^ (2 * p.1 ^ 2 + 6 * p.1 * p.2 + 6 * p.2 ^ 2) *
        (TauCeti.qPochhammer q q p.1)⁻¹ * (TauCeti.qPochhammer (q ^ 3) (q ^ 3) p.2)⁻¹ =
      QCalculus.quintupleProduct (-q) (q ^ 6) / TauCeti.qPochhammerInf q q := by
  by_cases hq0 : q = 0
  · subst hq0
    simp only [neg_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      QCalculus.quintupleProduct_zero_right, add_zero, TauCeti.qPochhammerInf_zero_right,
      sub_zero, div_one]
    rw [tsum_eq_single (0, 0)]
    · simp
    · rintro ⟨_ | m, _ | n⟩ hp
      · exact absurd rfl hp
      all_goals rw [zero_pow (by positivity), zero_mul, zero_mul]
  · have hq_sub := QSeries.WarnaarSums.one_sub_pow_succ_ne_zero hq
    have hPochInf_ne := TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq hq
    have hq3 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq three_ne_zero
    have hq6 : ‖q ^ 6‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
    obtain ⟨C1, _, _, _, hC1, _⟩ := QSeries.WarnaarSums.exists_qPoch_qBinom_bounds hq
    obtain ⟨C3, _, _, _, hC3, _⟩ := QSeries.WarnaarSums.exists_qPoch_qBinom_bounds hq3
    obtain ⟨B, _, hB⟩ := QAnalogue.exists_norm_zBinom_le hq
    let E : ℝ := Real.exp (‖q‖ / (1 - ‖q‖))
    have hgeom1 : Summable fun n : ℕ ↦ ‖q‖ ^ n := summable_geometric_of_lt_one (norm_nonneg q) hq
    have hgeom_pair : Summable fun p : ℕ × ℕ ↦ ‖q‖ ^ p.1 * ‖q‖ ^ p.2 :=
      hgeom1.mul_of_nonneg hgeom1 (fun _ ↦ pow_nonneg (norm_nonneg q) _)
        (fun _ ↦ pow_nonneg (norm_nonneg q) _)
    let lhsInf : ℕ × ℕ → ℂ := fun p ↦ q ^ (2 * p.1 ^ 2 + 6 * p.1 * p.2 + 6 * p.2 ^ 2) *
      (TauCeti.qPochhammer q q p.1)⁻¹ * (TauCeti.qPochhammer (q ^ 3) (q ^ 3) p.2)⁻¹
    let lhsTerm : ℕ → ℕ × ℕ → ℂ := fun L p ↦ if p.1 ≤ L ∧ p.2 ≤ L then
      q ^ (2 * p.1 ^ 2 + 6 * p.1 * p.2 + 6 * p.2 ^ 2) * TauCeti.qPochhammer q q L *
        QSeries.A2Bailey.invQPoch q ((L : ℤ) - 3 * p.2 - 2 * p.1) *
        QSeries.A2Bailey.invQPoch q p.1 * QSeries.A2Bailey.invQPoch (q ^ 3) p.2 else 0
    let lhsFin : ℕ → ℂ := fun L ↦ ∑ m ∈ Finset.range (L + 1), ∑ n ∈ Finset.range (L + 1),
      q ^ (2 * m ^ 2 + 6 * m * n + 6 * n ^ 2) * TauCeti.qPochhammer q q L *
        QSeries.A2Bailey.invQPoch q ((L : ℤ) - 3 * n - 2 * m) *
        QSeries.A2Bailey.invQPoch q m * QSeries.A2Bailey.invQPoch (q ^ 3) n
    have hlhs_sum (L : ℕ) : (∑' p : ℕ × ℕ, lhsTerm L p) = lhsFin L := by
      rw [tsum_eq_sum (s := Finset.range (L + 1) ×ˢ Finset.range (L + 1)) fun p hp ↦ by
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
          exact ite_eq_right_iff.mpr fun hle ↦ absurd (by omega) hp, Finset.sum_product]
      refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Finset.mem_range] at hm hn
      exact ite_eq_left_iff.mpr fun hle ↦
        absurd ⟨Nat.lt_succ_iff.mp hm, Nat.lt_succ_iff.mp hn⟩ hle
    have hlhs_lim : Filter.Tendsto lhsFin Filter.atTop (nhds (∑' p : ℕ × ℕ, lhsInf p)) := by
      rw [show lhsFin = fun L ↦ ∑' p : ℕ × ℕ, lhsTerm L p from funext fun L ↦ (hlhs_sum L).symm]
      refine tendsto_tsum_of_dominated_convergence (f := lhsTerm) (g := lhsInf)
        (hgeom_pair.mul_left (E * C1 * C1 * C3)) (fun p ↦ ?_)
        (Filter.Eventually.of_forall fun L p ↦ ?_)
      · have hprod := ((TauCeti.tendsto_qPochhammer hq q).mul
          (((TauCeti.tendsto_qPochhammer hq q).inv₀ hPochInf_ne).comp
            (Filter.tendsto_sub_atTop_nat (3 * p.2 + 2 * p.1)))).mul
          (tendsto_const_nhds (x := lhsInf p))
        rw [mul_inv_cancel₀ hPochInf_ne, one_mul] at hprod
        refine hprod.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (3 * p.2 + 2 * p.1)] with L hL
        dsimp only [lhsTerm, lhsInf, Function.comp_apply]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, by omega⟩ h,
          show (L : ℤ) - 3 * p.2 - 2 * p.1 = ((L - (3 * p.2 + 2 * p.1) : ℕ) : ℤ) by omega,
          QSeries.A2Bailey.invQPoch_natCast, QSeries.A2Bailey.invQPoch_natCast,
          QSeries.A2Bailey.invQPoch_natCast]; ring
      · have hbd_nn : 0 ≤ (E * C1 * C1 * C3) * (‖q‖ ^ p.1 * ‖q‖ ^ p.2) :=
          mul_nonneg (by positivity)
            (mul_nonneg (pow_nonneg (norm_nonneg q) _) (pow_nonneg (norm_nonneg q) _))
        dsimp only [lhsTerm]
        by_cases hp : p.1 ≤ L ∧ p.2 ≤ L
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]
          by_cases hsub : 0 ≤ (L : ℤ) - 3 * p.2 - 2 * p.1
          · rw [QSeries.A2Bailey.invQPoch_of_nonneg q hsub, QSeries.A2Bailey.invQPoch_natCast,
              QSeries.A2Bailey.invQPoch_natCast]
            simp only [norm_mul, norm_pow]
            have hqpow : ‖q‖ ^ (2 * p.1 ^ 2 + 6 * p.1 * p.2 + 6 * p.2 ^ 2) ≤
                ‖q‖ ^ p.1 * ‖q‖ ^ p.2 := by
              rw [← pow_add]
              exact pow_le_pow_of_le_one (norm_nonneg q) hq.le
                (by nlinarith [Nat.zero_le p.1, Nat.zero_le p.2])
            have hE := QCalculus.norm_qPochhammer_le_exp q hq L
            have hsub_b := hC1 ((L : ℤ) - 3 * p.2 - 2 * p.1).toNat
            have hm_b := hC1 p.1; have hn_b := hC3 p.2
            calc ‖q‖ ^ (2 * p.1 ^ 2 + 6 * p.1 * p.2 + 6 * p.2 ^ 2) *
                  ‖TauCeti.qPochhammer q q L‖ *
                  ‖(TauCeti.qPochhammer q q ((L : ℤ) - 3 * p.2 - 2 * p.1).toNat)⁻¹‖ *
                  ‖(TauCeti.qPochhammer q q p.1)⁻¹‖ *
                  ‖(TauCeti.qPochhammer (q ^ 3) (q ^ 3) p.2)⁻¹‖
              _ ≤ (‖q‖ ^ p.1 * ‖q‖ ^ p.2) * E * C1 * C1 * C3 := by gcongr
              _ = (E * C1 * C1 * C3) * (‖q‖ ^ p.1 * ‖q‖ ^ p.2) := by ring
          · rwa [QSeries.A2Bailey.invQPoch_of_neg q (not_le.mp hsub), mul_zero, zero_mul,
              zero_mul, norm_zero]
        · rwa [ite_eq_right_iff.mpr fun h ↦ absurd h hp, norm_zero]
    let rhsTerm : ℕ → ℤ → ℂ := fun L j ↦
      (legendreSym 3 (j + 1) : ℂ) * q ^ (j ^ 2) * QAnalogue.zBinom q (2 * (L : ℤ)) ((L : ℤ) - j)
    let rhsFin : ℕ → ℂ := fun L ↦ ∑ j ∈ Finset.Icc (-(L : ℤ)) L, rhsTerm L j
    have hrhs_sum (L : ℕ) : (∑' j : ℤ, rhsTerm L j) = rhsFin L :=
      tsum_eq_sum (s := Finset.Icc (-(L : ℤ)) L) fun j hj ↦ by
        dsimp only [rhsTerm]
        have hz := QAnalogue.zBinom_add_sub_eq_zero_of_not_mem_Icc q L 0 (by simpa using hj)
        simp only [Nat.cast_zero, add_zero] at hz; rw [hz, mul_zero]
    have hsum_f : Summable fun j : ℤ ↦ q ^ (j ^ 2) := by
      simpa using QCalculus.summable_sq_mul_zpow hq (by norm_num : (1 : ℂ) ≠ 0)
    have hrhs_lim : Filter.Tendsto rhsFin Filter.atTop
        (nhds (∑' j : ℤ,
          (legendreSym 3 (j + 1) : ℂ) * q ^ (j ^ 2) * (TauCeti.qPochhammerInf q q)⁻¹)) := by
      rw [show rhsFin = fun L ↦ ∑' j : ℤ, rhsTerm L j from funext fun L ↦ (hrhs_sum L).symm]
      refine tendsto_tsum_of_dominated_convergence (f := rhsTerm)
        (g := fun j ↦ (legendreSym 3 (j + 1) : ℂ) * q ^ (j ^ 2) * (TauCeti.qPochhammerInf q q)⁻¹)
        (hsum_f.norm.mul_left B)
        (fun j ↦ tendsto_const_nhds.mul (QAnalogue.tendsto_zBinom_two_mul_add_sub hq 0 j))
        (Filter.Eventually.of_forall fun L j ↦ ?_)
      have hleg_norm : ‖(legendreSym 3 (j + 1) : ℂ)‖ ≤ 1 := by
        rw [ZMod.legendreSym_three_eq_ite]; split_ifs <;> norm_num
      dsimp only [rhsTerm]; rw [norm_mul, norm_mul]
      calc ‖(legendreSym 3 (j + 1) : ℂ)‖ * ‖q ^ (j ^ 2)‖ *
            ‖QAnalogue.zBinom q (2 * (L : ℤ)) ((L : ℤ) - j)‖
        _ ≤ 1 * ‖q ^ (j ^ 2)‖ * B := by gcongr; exact hB _ _
        _ = B * ‖q ^ (j ^ 2)‖ := by ring
    have hlim_eq := tendsto_nhds_unique hlhs_lim
      ((funext (berkovich_uncu_capparelli_finite hq_sub) : lhsFin = rhsFin) ▸ hrhs_lim)
    rw [tsum_mul_right, ← div_eq_mul_inv] at hlim_eq
    let e : ℤ ≃ ℤ :=
      ⟨fun k ↦ -1 - k, fun k ↦ -1 - k, fun k ↦ by dsimp; omega, fun k ↦ by dsimp; omega⟩
    have h1_sum : Summable fun k : ℤ ↦ q ^ ((3 * k) ^ 2) :=
      hsum_f.comp_injective fun (a b : ℤ) (h : 3 * a = 3 * b) ↦ by omega
    have h2_sum : Summable fun k : ℤ ↦ q ^ ((3 * k + 1) ^ 2) :=
      hsum_f.comp_injective fun (a b : ℤ) (h : 3 * a + 1 = 3 * b + 1) ↦ by omega
    have hshift : (∑' k : ℤ, q ^ ((-3 * k - 1 - 1) ^ 2)) = ∑' k : ℤ, q ^ ((3 * k + 1) ^ 2) := by
      rw [← e.tsum_eq]
      exact tsum_congr fun k ↦ by
        change q ^ ((-3 * (-1 - k) - 1 - 1) ^ 2) = q ^ ((3 * k + 1) ^ 2); congr 2; ring
    have hqprod := QCalculus.tsum_quintuple_product_one_add (x := -q) hq6 (neg_ne_zero.mpr hq0)
    have hqprod_congr :
        (∑' k : ℤ, (-1 : ℂ) ^ k * (q ^ 6) ^ (k * (3 * k - 1) / 2) * (-q) ^ (3 * k) *
          (1 + -q * (q ^ 6) ^ k)) = ∑' k : ℤ, (q ^ ((3 * k) ^ 2) - q ^ ((3 * k + 1) ^ 2)) := by
      refine tsum_congr fun k ↦ ?_
      obtain ⟨m, hm⟩ : 2 ∣ k * (3 * k - 1) := by
        rw [show k * (3 * k - 1) = k * (k - 1) + 2 * k ^ 2 by ring]
        exact dvd_add (Int.even_mul_pred_self k).two_dvd (dvd_mul_right 2 _)
      have hq6pow : (q ^ 6) ^ (k * (3 * k - 1) / 2) = q ^ (9 * k ^ 2 - 3 * k) := by
        rw [← zpow_natCast q 6, ← zpow_mul, show k * (3 * k - 1) / 2 = m by omega, Nat.cast_ofNat,
          show 6 * m = 3 * (2 * m) by ring, ← hm]; congr 2; ring
      have hnegq : (-1 : ℂ) ^ k * (-q) ^ (3 * k) = q ^ (3 * k) := by
        rw [show (-q : ℂ) = (-1 : ℂ) * q by ring, mul_zpow, ← mul_assoc,
          ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show k + 3 * k = 2 * (2 * k) by ring,
          zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul]
      have h6k : (q ^ 6) ^ k = q ^ (6 * k) := by
        rw [← zpow_natCast q 6, ← zpow_mul, Nat.cast_ofNat]
      calc (-1 : ℂ) ^ k * (q ^ 6) ^ (k * (3 * k - 1) / 2) * (-q) ^ (3 * k) *
            (1 + -q * (q ^ 6) ^ k)
        _ = (q ^ (9 * k ^ 2 - 3 * k) * q ^ (3 * k)) * (1 - q * q ^ (6 * k)) := by
            rw [hq6pow, mul_right_comm _ _ ((-q) ^ (3 * k)), hnegq, h6k]; ring
        _ = q ^ ((3 * k) ^ 2) * (1 - q ^ (6 * k + 1)) := by
            rw [← zpow_add₀ hq0, show 9 * k ^ 2 - 3 * k + 3 * k = (3 * k) ^ 2 by ring,
              mul_comm q, zpow_add_one₀ hq0]
        _ = q ^ ((3 * k) ^ 2) - q ^ ((3 * k + 1) ^ 2) := by
            rw [mul_sub, mul_one, ← zpow_add₀ hq0,
              show (3 * k) ^ 2 + (6 * k + 1) = (3 * k + 1) ^ 2 by ring]
    have hnum : (∑' j : ℤ, (legendreSym 3 (j + 1) : ℂ) * q ^ (j ^ 2)) =
        QCalculus.quintupleProduct (-q) (q ^ 6) := by
      rw [QCalculus.tsum_legendreSym_three_mul hsum_f 1,
        show (fun k : ℤ ↦ q ^ (3 * k + 1 - 1) ^ 2) = fun k : ℤ ↦ q ^ ((3 * k) ^ 2) by
          funext k; congr 2; ring,
        hshift, ← h1_sum.tsum_sub h2_sum, ← hqprod_congr, hqprod]
    simpa only [lhsInf] using hlim_eq.trans (congrArg (· / TauCeti.qPochhammerInf q q) hnum)

end CapparelliAnalytic

/-! ### Section 1 named background results -/

section NamedBackground

/-- Watson's quintuple product identity: for `‖q‖ < 1` in a complete normed field `𝕜` and `z ≠ 0`,
$\sum_{k \in \mathbb{Z}} (-1)^k q^{k(3k-1)/2} z^{3k} (1 + z q^k) = Q(q, z)$
(this holds for all `‖q‖ < 1`, generalizing the `0 < ‖q‖ < 1` domain stated in the source). -/
theorem quintuple_product_identity {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q z : 𝕜} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    (∑' k : ℤ, (-1 : 𝕜) ^ k * q ^ (k * (3 * k - 1) / 2) * z ^ (3 * k) * (1 + z * q ^ k)) =
      QCalculus.quintupleProduct z q :=
  QCalculus.tsum_quintuple_product_one_add hq hz

/-- Polynomial analogue of the Jacobi triple product identity: for any field `K`, `q, x : K` with
`x ≠ 0`, and `n, m : ℕ`,
$\sum_{i = -n}^m q^{i^2} x^i \binom{n+m}{n+i}_{q^2} = (-q/x; q^2)_n (-qx; q^2)_m$. -/
theorem polynomial_jacobi_triple_product {K : Type*} [Field K] (q : K) {x : K} (hx : x ≠ 0)
    (n m : ℕ) :
    ∑ i ∈ Finset.Icc (-(n : ℤ)) m,
        q ^ (i ^ 2) * x ^ i * QAnalogue.zBinom (q ^ 2) ((n + m : ℕ) : ℤ) ((n : ℤ) + i) =
      TauCeti.qPochhammer (-q / x) (q ^ 2) n * TauCeti.qPochhammer (-q * x) (q ^ 2) m :=
  QAnalogue.sum_zBinom_sq_mul_zpow_eq_qPochhammer q hx n m

/-- Finite $q$-binomial expansion over any commutative ring `R`: for `L : ℕ`,
$\sum_{i=0}^L q^{i^2} x^i \binom{L}{i}_{q^2} = (-x q; q^2)_L$. -/
theorem finite_q_binomial_sq {R : Type*} [CommRing R] (q x : R) (L : ℕ) :
    ∑ i ∈ Finset.range (L + 1), q ^ (i ^ 2) * x ^ i * QAnalogue.qBinom (q ^ 2) L i =
      TauCeti.qPochhammer (-x * q) (q ^ 2) L :=
  (QAnalogue.qPochhammer_neg_mul_eq_sum_qBinom q x L).symm

/-- Jacobi triple product identity for $\sum_{i \in \mathbb{Z}} q^{i^2} x^i$: for `‖q‖ < 1` in a
complete normed field `𝕜` and `x ≠ 0`,
$\sum_{i \in \mathbb{Z}} q^{i^2} x^i = (-q/x, -qx, q^2; q^2)_\infty$. -/
theorem jacobi_triple_product_sq {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {q x : 𝕜} (hq : ‖q‖ < 1) (hx : x ≠ 0) :
    (∑' i : ℤ, q ^ (i ^ 2) * x ^ i) =
      TauCeti.qPochhammerInf (-q / x) (q ^ 2) * TauCeti.qPochhammerInf (-q * x) (q ^ 2) *
        TauCeti.qPochhammerInf (q ^ 2) (q ^ 2) :=
  QCalculus.tsum_sq_mul_zpow_eq_qPochhammerInf hq hx

/-- Eisenstein's sine product formula for the Legendre symbol modulo an odd prime `p`. -/
theorem eisenstein_odd_prime_formula {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (j : ℤ) :
    (legendreSym p j : ℝ) =
      ∏ n ∈ Finset.Icc 1 ((p - 1) / 2),
        Real.sin (2 * Real.pi * n * j / p) / Real.sin (2 * Real.pi * n / p) :=
  ZMod.legendreSym_eq_prod_sin_Icc hp2 j

/-- Eisenstein's modulo-$3$ trigonometric and cyclotomic formulas with $w = \exp(2\pi i / 3)$ and
$\bar w = w^{-1}$. -/
theorem eisenstein_mod_three_formula (j : ℤ) :
    let w : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    (legendreSym 3 j : ℝ) = Real.sin (2 * Real.pi * j / 3) / Real.sin (2 * Real.pi / 3) ∧
      (legendreSym 3 j : ℂ) =
        (w ^ j - (starRingEnd ℂ w) ^ j) / (w - starRingEnd ℂ w) ∧
      starRingEnd ℂ w = w⁻¹ := by
  intro w
  refine ⟨ZMod.legendreSym_three_eq_sin_div_sin j, ZMod.legendreSym_three_eq_exp_sub_star j, ?_⟩
  dsimp [w]
  rw [← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- Special case of the bilateral Bailey lemma: for `a ∈ {0, 1}` and any bilateral Bailey pair
`(α, F)` of shift `a` over a field `K` with `1 - q ^ (m + 1) ≠ 0` for all `m : ℕ`,
$\sum_{r = 0}^L \frac{q^{r^2 + ar} (q; q)_{2L+a}}{(q)_{L-r} (q)_{2r+a}} F(r) =
\sum_{j = -L-a}^L \alpha(j) q^{j^2 + aj} \binom{2L+a}{L-j}_q$. -/
theorem special_bailey_lemma {K : Type*} [Field K] {q : K}
    (hq : ∀ m : ℕ, 1 - q ^ (m + 1) ≠ 0) {a : ℕ} (ha : a = 0 ∨ a = 1)
    {α : ℤ → K} {F : ℕ → K} (h : QCalculus.IsBilateralBaileyPair q a α F) (L : ℕ) :
    ∑ r ∈ Finset.range (L + 1),
        q ^ (r ^ 2 + a * r) * TauCeti.qPochhammer q q (2 * L + a) *
          QSeries.A2Bailey.invQPoch q ((L : ℤ) - r) *
          QSeries.A2Bailey.invQPoch q (2 * r + a) * F r =
      ∑ j ∈ Finset.Icc (-(L : ℤ) - a) L,
        α j * q ^ (j ^ 2 + (a : ℤ) * j) *
          QAnalogue.zBinom q (2 * (L : ℤ) + a) ((L : ℤ) - j) := by
  rcases ha with rfl | rfl <;>
    simpa only [QCalculus.bilateralBaileyBetaStep_apply] using
      QCalculus.bilateral_bailey_step_apply hq (by decide) h L

end NamedBackground

end Papers.arxiv_2302_06017

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. C. Andrade, J. MacMillan, "A Note on
   Twisted Moments of Dirichlet $L$-functions", arXiv:2306.08493 (v1),
   https://arxiv.org/abs/2306.08493v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2306_08493.PrimeReciprocity

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.FinCases

/-!
# Prime-Modulus Reciprocity Laws for Twisted Second Moments over $\mathbb{F}_q[T]$

Exact reciprocity laws under standard Lean axioms for prime-modulus single-twist and two-twist
central second moments of polynomial Dirichlet $L$-functions over $\mathbb{F}_q[T]$, together with
joint hypothesis verification on distinct monic irreducible polynomials over $\mathbb{F}_3[T]$:

1. **Djanković's single-twist prime reciprocity law**: exact reciprocity relating
   $\mathcal{S}(P, H)$ and $\mathcal{S}(H, -P)$ for distinct monic irreducible polynomials
   $P, H \in \mathbb{F}_q[T]$ with $\deg(H) \le \deg(P)$.
2. **Djanković–Đokić–Lelas odd and even triple reciprocity laws**: exact triple reciprocity
   identities relating $\mathcal{S}^-(Q; H, K)$, $\mathcal{S}^-(H; K, -Q)$, and
   $\mathcal{S}^-(K; H, -Q)$ (over odd-order finite fields) and relating
   $\mathcal{S}^+(Q; H, K)$, $\mathcal{S}^+(H; K, Q)$, and $\mathcal{S}^+(K; H, Q)$ for pairwise
   distinct monic irreducible polynomials $H, K, Q \in \mathbb{F}_q[T]$ satisfying
   $\deg(H) + \deg(K) \le \deg(Q)$.

## Main declarations

* `Papers.arxiv_2306_08493.djankovic_prime_reciprocity`,
  `Papers.arxiv_2306_08493.djankovic_prime_reciprocity_re`: Djanković's single-twist prime
  reciprocity law for $\mathcal{S}(P, H)$ and $\mathcal{S}(H, -P)$, and its real-part
  specialization.
* `Papers.arxiv_2306_08493.ddl_odd_triple_reciprocity`: Djanković–Đokić–Lelas odd triple
  reciprocity formula for $\mathcal{S}^-(Q; H, K)$ when $\mathrm{Odd}(\#\mathbb{F}_q)$ and
  $\deg(H) + \deg(K) \le \deg(Q)$.
* `Papers.arxiv_2306_08493.ddl_even_triple_reciprocity`: Djanković–Đokić–Lelas even triple
  reciprocity formula for $\mathcal{S}^+(Q; H, K)$ when $\deg(H) + \deg(K) \le \deg(Q)$.
* `Papers.arxiv_2306_08493.zmod3_prime_reciprocity_instantiation`: intended-domain joint
  satisfiability and simultaneous instantiation of all three reciprocity laws over
  $\mathbb{F}_3[T]$ on $(H, K, Q) = (X, X - 1, X^2 + 1)$.

## Source correspondence

* `main.tex`, Section 1 (lines 119–148):
  * Theorem 1.4 (Djanković, lines 119–128): `djankovic_prime_reciprocity`,
    `djankovic_prime_reciprocity_re`.
  * Theorem 1.5 `\label{Ch9primetwotwist}` (Djanković–Đokić–Lelas, lines 136–148):
    `ddl_odd_triple_reciprocity`, `ddl_even_triple_reciprocity`.

## Formalization Notes

None in the prime-modulus reciprocity theorems formalized in this module (in the introductory
statement of Theorem 1.4 on line 120, $P$ and $H$ denote monic irreducible polynomials, matching
line 150 and Definition 2.1).
-/

@[expose] public section

namespace Papers.arxiv_2306_08493

open Polynomial

/-! ### 1. Congruence-Moment Symmetries and Rational Prime-Factor Identities -/

section Helpers

variable {Fq : Type*} [Field Fq]

private theorem isCoprime_of_monic_irreducible_ne {P Q : Fq[X]} (hPm : P.Monic)
    (hPi : Irreducible P) (hQm : Q.Monic) (hQi : Irreducible Q) (hne : P ≠ Q) :
    IsCoprime P Q := by
  refine (Irreducible.coprime_iff_not_dvd hPi).mpr fun hdvd ↦ hne ?_
  exact Polynomial.eq_of_monic_of_associated hPm hQm (hPi.associated_of_dvd hQi hdvd)

private theorem isCoprime_neg_right_of_isCoprime {P Q : Fq[X]} (h : IsCoprime P Q) :
    IsCoprime P (-Q) := by
  obtain ⟨u, v, huv⟩ := h
  exact ⟨u, -v, by linear_combination huv⟩

private theorem polyNorm_rpow_half_sq (P : Fq[X]) :
    ((Polynomial.polyNorm P : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = (Polynomial.polyNorm P : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num

private theorem polyNorm_rpow_neg_half (P : Fq[X]) :
    (Polynomial.polyNorm P : ℝ) ^ (-(1 : ℝ) / 2) =
      ((Polynomial.polyNorm P : ℝ) ^ ((1 : ℝ) / 2))⁻¹ := by
  rw [neg_div, Real.rpow_neg (Nat.cast_nonneg _)]

variable [Finite Fq]

private theorem congruenceMoment_one_left (H K : Fq[X]) (c : Fqˣ) :
    congruenceMoment (1 : Fq[X]) H K c = 0 := by
  classical
  rw [congruenceMoment_def, natDegree_one, monicPolysLt_zero]
  simp

private theorem congruenceMoment_neg_right (Q H K : Fq[X]) (c : Fqˣ) :
    congruenceMoment Q H (-K) c = congruenceMoment Q H K (-c) := by
  classical
  rw [congruenceMoment_def, congruenceMoment_def]
  congr 1
  refine Finset.sum_congr (Finset.filter_congr fun p _ ↦ ?_) fun _ _ ↦ rfl
  have heq : p.1 * H - C (c : Fq) * (p.2 * (-K)) = p.1 * H - C ((-c : Fqˣ) : Fq) * (p.2 * K) := by
    rw [Units.val_neg, C_neg]; ring
  rw [heq]

private theorem congruenceMoment_swap (Q H K : Fq[X]) (c : Fqˣ) :
    congruenceMoment Q H K c = congruenceMoment Q K H c⁻¹ := by
  classical
  rw [congruenceMoment_def, congruenceMoment_def]
  congr 1
  refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1) ?_ ?_
  · rintro ⟨A, B⟩ hp
    obtain ⟨hAB, hdvd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hA, hB⟩ := Finset.mem_product.mp hAB
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hB, hA⟩, ?_⟩
    have heq : B * K - C ((c⁻¹ : Fqˣ) : Fq) * (A * H) =
        C (-((c⁻¹ : Fqˣ) : Fq)) * (A * H - C (c : Fq) * (B * K)) := by
      have hcinv : ((c⁻¹ : Fqˣ) : Fq) * (c : Fq) = 1 := Units.inv_mul c
      rw [C_neg]; calc B * K - C ((c⁻¹ : Fqˣ) : Fq) * (A * H)
        _ = C (((c⁻¹ : Fqˣ) : Fq) * (c : Fq)) * (B * K) - C ((c⁻¹ : Fqˣ) : Fq) * (A * H) := by
            rw [hcinv, C_1, one_mul]
        _ = _ := by rw [C_mul]; ring
    rw [heq]; exact dvd_mul_of_dvd_right hdvd _
  · rintro ⟨B, A⟩ hp
    obtain ⟨hBA, hdvd⟩ := Finset.mem_filter.mp hp
    obtain ⟨hB, hA⟩ := Finset.mem_product.mp hBA
    refine ⟨(A, B), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hA, hB⟩, ?_⟩, rfl⟩
    have heq : A * H - C (c : Fq) * (B * K) =
        C (-(c : Fq)) * (B * K - C ((c⁻¹ : Fqˣ) : Fq) * (A * H)) := by
      have hcinv : (c : Fq) * ((c⁻¹ : Fqˣ) : Fq) = 1 := Units.mul_inv c
      rw [C_neg]; calc A * H - C (c : Fq) * (B * K)
        _ = C ((c : Fq) * ((c⁻¹ : Fqˣ) : Fq)) * (A * H) - C (c : Fq) * (B * K) := by
            rw [hcinv, C_1, one_mul]
        _ = _ := by rw [C_mul]; ring
    rw [heq]; exact dvd_mul_of_dvd_right hdvd _
  · rintro ⟨A, B⟩ _; dsimp only; rw [mul_comm A B]

private theorem congruenceMoment_neg_mid_one (H P : Fq[X]) :
    congruenceMoment H (-P) 1 1 = congruenceMoment H 1 P (-1) := by
  rw [congruenceMoment_swap, inv_one, congruenceMoment_neg_right]

private theorem sum_fqUnitsFinset_inv (f : Fqˣ → ℝ) :
    ∑ c ∈ fqUnitsFinset Fq, f c⁻¹ = ∑ c ∈ fqUnitsFinset Fq, f c :=
  Finset.sum_bij (fun c _ ↦ c⁻¹) (fun _ _ ↦ mem_fqUnitsFinset _)
    (fun _ _ _ _ h ↦ inv_inj.mp h) (fun c _ ↦ ⟨c⁻¹, mem_fqUnitsFinset _, inv_inv c⟩)
    (fun _ _ ↦ rfl)

private theorem sum_fqUnitsFinset_neg (f : Fqˣ → ℝ) :
    ∑ c ∈ fqUnitsFinset Fq, f (-c) = ∑ c ∈ fqUnitsFinset Fq, f c :=
  Finset.sum_bij (fun c _ ↦ -c) (fun _ _ ↦ mem_fqUnitsFinset _)
    (fun _ _ _ _ h ↦ neg_inj.mp h) (fun c _ ↦ ⟨-c, mem_fqUnitsFinset _, neg_neg c⟩)
    (fun _ _ ↦ rfl)

private theorem sum_fqUnitsFinset_neg_inv (f : Fqˣ → ℝ) :
    ∑ c ∈ fqUnitsFinset Fq, f (-c⁻¹) = ∑ c ∈ fqUnitsFinset Fq, f c := by
  rw [← sum_fqUnitsFinset_inv f]
  exact sum_fqUnitsFinset_neg (fun c ↦ f c⁻¹)

private theorem sum_fqUnitsFinset_congruence_reciprocity {Q H K : Fq[X]} (hQm : Q.Monic)
    (hHm : H.Monic) (hKm : K.Monic) (hHK : IsCoprime H K)
    (hd : H.natDegree + K.natDegree ≤ Q.natDegree) :
    (∑ c ∈ fqUnitsFinset Fq, congruenceMoment Q H K c) -
      (∑ c ∈ fqUnitsFinset Fq, congruenceMoment H K Q (-c⁻¹)) -
      (∑ c ∈ fqUnitsFinset Fq, congruenceMoment K H Q (-c)) =
      ((Polynomial.polyNorm Q : ℝ) ^ ((1 : ℝ) / 2) /
          (Polynomial.polyNorm (H * K) : ℝ) ^ ((1 : ℝ) / 2)) *
        ((Q.natDegree : ℝ) - (H.natDegree : ℝ) - (K.natDegree : ℝ)) +
      ((Nat.card Fq : ℝ) - 1) *
        (-zetaHalf Fq ^ 2 *
            ((Polynomial.polyNorm Q : ℝ) ^ ((1 : ℝ) / 2) /
              (Polynomial.polyNorm (H * K) : ℝ) ^ ((1 : ℝ) / 2)) +
          zetaHalf Fq ^ 2 *
            ((Polynomial.polyNorm Q : ℝ) ^ ((1 : ℝ) / 2) -
              (Polynomial.polyNorm H : ℝ) ^ ((1 : ℝ) / 2) -
              (Polynomial.polyNorm K : ℝ) ^ ((1 : ℝ) / 2) + 2)) := by
  classical
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have hcongr : ∀ c ∈ fqUnitsFinset Fq,
      congruenceMoment Q H K c - congruenceMoment H K Q (-c⁻¹) - congruenceMoment K H Q (-c) =
        (if c = 1 then
          ((Polynomial.polyNorm Q : ℝ) ^ ((1 : ℝ) / 2) /
              (Polynomial.polyNorm (H * K) : ℝ) ^ ((1 : ℝ) / 2)) *
            ((Q.natDegree : ℝ) - (H.natDegree : ℝ) - (K.natDegree : ℝ))
        else 0) +
        (-zetaHalf Fq ^ 2 *
            ((Polynomial.polyNorm Q : ℝ) ^ ((1 : ℝ) / 2) /
              (Polynomial.polyNorm (H * K) : ℝ) ^ ((1 : ℝ) / 2)) +
          zetaHalf Fq ^ 2 *
            ((Polynomial.polyNorm Q : ℝ) ^ ((1 : ℝ) / 2) -
              (Polynomial.polyNorm H : ℝ) ^ ((1 : ℝ) / 2) -
              (Polynomial.polyNorm K : ℝ) ^ ((1 : ℝ) / 2) + 2)) := fun c _ ↦ by
    rw [master_congruence_reciprocity hQm hHm hKm hHK hd c]; ring
  have hq2 : 2 ≤ Nat.card Fq := Finite.one_lt_card
  rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_ite_eq',
    ite_eq_left (mem_fqUnitsFinset 1), Finset.sum_const, card_fqUnitsFinset, nsmul_eq_mul,
    Nat.cast_sub (by omega : 1 ≤ Nat.card Fq), Nat.cast_one]

private theorem polyTotient_real_of_irreducible {P : Fq[X]} (hPi : Irreducible P) :
    (Polynomial.polyTotient P : ℝ) = ((Polynomial.polyNorm P : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 - 1 := by
  have h2 := Polynomial.two_le_polyNorm_of_natDegree_pos hPi.natDegree_pos
  rw [Polynomial.polyTotient_irreducible hPi,
    Nat.cast_sub (by omega : 1 ≤ Polynomial.polyNorm P), Nat.cast_one, polyNorm_rpow_half_sq]

private theorem polyNorm_rpow_half_pos {P : Fq[X]} (hPi : Irreducible P) :
    0 < (Polynomial.polyNorm P : ℝ) ^ ((1 : ℝ) / 2) :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Polynomial.polyNorm_pos_iff.mpr hPi.ne_zero)) _

private theorem polyTotient_real_ne_zero {P : Fq[X]} (hPi : Irreducible P) :
    (Polynomial.polyTotient P : ℝ) ≠ 0 := by
  have h2 := Polynomial.two_le_polyNorm_of_natDegree_pos hPi.natDegree_pos
  rw [Polynomial.polyTotient_irreducible hPi]
  exact Nat.cast_ne_zero.mpr (by omega)

private theorem djankovic_prime_term {P : Fq[X]} (hPi : Irreducible P) :
    (Polynomial.polyNorm P : ℝ) ^ ((1 : ℝ) / 2) -
      ((Polynomial.polyNorm P : ℝ) ^ ((1 : ℝ) / 2) / (Polynomial.polyTotient P : ℝ)) *
        ((Polynomial.polyNorm P : ℝ) ^ ((1 : ℝ) / 2) - 1) ^ 2 =
    2 - 2 * ((Polynomial.polyNorm P : ℝ) ^ ((1 : ℝ) / 2) / (Polynomial.polyTotient P : ℝ) *
      (1 - (Polynomial.polyNorm P : ℝ) ^ (-(1 : ℝ) / 2))) := by
  have hu0 : (Polynomial.polyNorm P : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 := (polyNorm_rpow_half_pos hPi).ne'
  have htot0 : (Polynomial.polyTotient P : ℝ) ≠ 0 := polyTotient_real_ne_zero hPi
  have htot_eq := polyTotient_real_of_irreducible hPi
  have hden : ((Polynomial.polyNorm P : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 - 1 ≠ 0 := htot_eq ▸ htot0
  rw [polyNorm_rpow_neg_half, htot_eq]
  field_simp [hu0, hden]; ring

private theorem ddl_even_prime_term {P : Fq[X]} (hPi : Irreducible P) :
    ((Nat.card Fq : ℝ) - 1) * (Polynomial.polyNorm P : ℝ) ^ ((1 : ℝ) / 2) -
      ((Polynomial.polyNorm P : ℝ) ^ ((1 : ℝ) / 2) / (evenCharCount P : ℝ)) *
        ((Polynomial.polyNorm P : ℝ) ^ ((1 : ℝ) / 2) - 1) ^ 2 =
    2 * ((Nat.card Fq : ℝ) - 1) -
      2 * (((Polynomial.polyNorm P : ℝ) ^ ((1 : ℝ) / 2) - 1) / (evenCharCount P : ℝ)) := by
  have hm := mul_evenCharCount_eq_polyTotient hPi.natDegree_pos
  have h2 := Polynomial.two_le_polyNorm_of_natDegree_pos hPi.natDegree_pos
  have he_pos : 0 < evenCharCount P := by
    rw [Polynomial.polyTotient_irreducible hPi] at hm
    by_contra h0; push Not at h0
    have hz : evenCharCount P = 0 := by omega
    rw [hz, mul_zero] at hm; omega
  have he0 : (evenCharCount P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr he_pos.ne'
  have hq2 : 2 ≤ Nat.card Fq := Finite.one_lt_card
  have hqe : ((Nat.card Fq : ℝ) - 1) * (evenCharCount P : ℝ) =
      ((Polynomial.polyNorm P : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 - 1 := by
    rw [← polyTotient_real_of_irreducible hPi, ← hm, Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ Nat.card Fq), Nat.cast_one]
  have hq_sub : (Nat.card Fq : ℝ) - 1 =
      (((Polynomial.polyNorm P : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 - 1) / (evenCharCount P : ℝ) := by
    rw [← hqe, mul_div_cancel_right₀ _ he0]
  rw [hq_sub]
  field_simp [he0]; ring

end Helpers

/-! ### 2. Djanković Single-Twist and Djanković–Đokić–Lelas Triple Reciprocity Laws -/

section ReciprocityLaws

variable {Fq : Type*} [Field Fq] [Finite Fq]

/-- **Djanković's single-twist prime reciprocity law**: for distinct monic irreducible polynomials
`P, H : Fq[X]` with `H.natDegree ≤ P.natDegree`, relates the normalized single-twist central second
moments `primeTwistedMoment P H` and `primeTwistedMoment H (-P)`. -/
theorem djankovic_prime_reciprocity {P H : Fq[X]} (hPm : P.Monic) (hPi : Irreducible P)
    (hHm : H.Monic) (hHi : Irreducible H) (hHP : H ≠ P) (hdeg : H.natDegree ≤ P.natDegree) :
    (((Polynomial.polyNorm P : ℝ) ^ ((1 : ℝ) / 2) / (Polynomial.polyTotient P : ℝ) : ℝ) : ℂ) *
        primeTwistedMoment P H -
      (((Polynomial.polyNorm H : ℝ) ^ ((1 : ℝ) / 2) / (Polynomial.polyTotient H : ℝ) : ℝ) : ℂ) *
        primeTwistedMoment H (-P) =
      (((Polynomial.polyNorm P : ℝ) ^ ((1 : ℝ) / 2) /
          (Polynomial.polyNorm H : ℝ) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
        ((P.natDegree : ℂ) - (H.natDegree : ℂ) - zetaPoly Fq (1 / 2 : ℂ) ^ 2) +
      zetaPoly Fq (1 / 2 : ℂ) ^ 2 *
        (1 - 2 * (((Polynomial.polyNorm P : ℝ) ^ ((1 : ℝ) / 2) /
              (Polynomial.polyTotient P : ℝ) *
            (1 - (Polynomial.polyNorm P : ℝ) ^ (-(1 : ℝ) / 2)) : ℝ) : ℂ) +
          2 * (((Polynomial.polyNorm H : ℝ) ^ ((1 : ℝ) / 2) /
              (Polynomial.polyTotient H : ℝ) *
            (1 - (Polynomial.polyNorm H : ℝ) ^ (-(1 : ℝ) / 2)) : ℝ) : ℂ)) := by
  classical
  have hcopPH : IsCoprime P H := isCoprime_of_monic_irreducible_ne hPm hPi hHm hHi hHP.symm
  have hcopHP : IsCoprime H (-P) :=
    isCoprime_neg_right_of_isCoprime (isCoprime_of_monic_irreducible_ne hHm hHi hPm hPi hHP)
  have h1 := primeTwistedMoment_eq_congruenceMoment hPm hPi hcopPH
  have h2 := primeTwistedMoment_eq_congruenceMoment hHm hHi hcopHP
  have hm := master_congruence_reciprocity hPm hHm monic_one isCoprime_one_right
    (by simpa only [natDegree_one, add_zero] using hdeg) 1
  rw [ite_eq_left rfl, inv_one, congruenceMoment_one_left, sub_zero, mul_one, natDegree_one,
    Nat.cast_zero, sub_zero, ← congruenceMoment_neg_mid_one] at hm
  have hnorm1 : (Polynomial.polyNorm (1 : Fq[X]) : ℝ) ^ ((1 : ℝ) / 2) = 1 := by
    rw [monic_one.polyNorm, natDegree_one, pow_zero, Nat.cast_one, Real.one_rpow]
  rw [hnorm1] at hm
  have htermP := djankovic_prime_term hPi
  have htermH := djankovic_prime_term hHi
  rw [h1, h2, ← ofReal_zetaHalf Fq]
  have hreal :
      congruenceMoment P H 1 1 -
        ((Polynomial.polyNorm P : ℝ) ^ ((1 : ℝ) / 2) / (Polynomial.polyTotient P : ℝ)) *
          zetaHalf Fq ^ 2 * ((Polynomial.polyNorm P : ℝ) ^ ((1 : ℝ) / 2) - 1) ^ 2 -
      (congruenceMoment H (-P) 1 1 -
        ((Polynomial.polyNorm H : ℝ) ^ ((1 : ℝ) / 2) / (Polynomial.polyTotient H : ℝ)) *
          zetaHalf Fq ^ 2 * ((Polynomial.polyNorm H : ℝ) ^ ((1 : ℝ) / 2) - 1) ^ 2) =
      ((Polynomial.polyNorm P : ℝ) ^ ((1 : ℝ) / 2) /
          (Polynomial.polyNorm H : ℝ) ^ ((1 : ℝ) / 2)) *
        ((P.natDegree : ℝ) - (H.natDegree : ℝ) - zetaHalf Fq ^ 2) +
      zetaHalf Fq ^ 2 *
        (1 - 2 * ((Polynomial.polyNorm P : ℝ) ^ ((1 : ℝ) / 2) /
              (Polynomial.polyTotient P : ℝ) *
            (1 - (Polynomial.polyNorm P : ℝ) ^ (-(1 : ℝ) / 2))) +
          2 * ((Polynomial.polyNorm H : ℝ) ^ ((1 : ℝ) / 2) /
              (Polynomial.polyTotient H : ℝ) *
            (1 - (Polynomial.polyNorm H : ℝ) ^ (-(1 : ℝ) / 2)))) := by
    linear_combination hm + zetaHalf Fq ^ 2 * htermP - zetaHalf Fq ^ 2 * htermH
  exact_mod_cast hreal

/-- Real-part specialization of `djankovic_prime_reciprocity`. -/
theorem djankovic_prime_reciprocity_re {P H : Fq[X]} (hPm : P.Monic) (hPi : Irreducible P)
    (hHm : H.Monic) (hHi : Irreducible H) (hHP : H ≠ P) (hdeg : H.natDegree ≤ P.natDegree) :
    ((Polynomial.polyNorm P : ℝ) ^ ((1 : ℝ) / 2) / (Polynomial.polyTotient P : ℝ)) *
        (primeTwistedMoment P H).re -
      ((Polynomial.polyNorm H : ℝ) ^ ((1 : ℝ) / 2) / (Polynomial.polyTotient H : ℝ)) *
        (primeTwistedMoment H (-P)).re =
      ((Polynomial.polyNorm P : ℝ) ^ ((1 : ℝ) / 2) /
          (Polynomial.polyNorm H : ℝ) ^ ((1 : ℝ) / 2)) *
        ((P.natDegree : ℝ) - (H.natDegree : ℝ) - zetaHalf Fq ^ 2) +
      zetaHalf Fq ^ 2 *
        (1 - 2 * ((Polynomial.polyNorm P : ℝ) ^ ((1 : ℝ) / 2) /
              (Polynomial.polyTotient P : ℝ) *
            (1 - (Polynomial.polyNorm P : ℝ) ^ (-(1 : ℝ) / 2))) +
          2 * ((Polynomial.polyNorm H : ℝ) ^ ((1 : ℝ) / 2) /
              (Polynomial.polyTotient H : ℝ) *
            (1 - (Polynomial.polyNorm H : ℝ) ^ (-(1 : ℝ) / 2)))) := by
  have h := congrArg Complex.re (djankovic_prime_reciprocity hPm hPi hHm hHi hHP hdeg)
  rw [← ofReal_zetaHalf Fq] at h
  simpa only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, mul_zero, sub_zero, add_zero, Complex.one_re, Complex.one_im, Complex.natCast_re,
    Complex.natCast_im, ← Complex.ofReal_pow, ← Complex.ofReal_ofNat] using h

/-- **Djanković–Đokić–Lelas odd triple reciprocity law**: over a finite field `Fq` of odd
cardinality, for pairwise distinct monic irreducible polynomials `H, K, Q : Fq[X]` with
`H.natDegree + K.natDegree ≤ Q.natDegree`, relates `primeOddTwistedMoment Q H K`,
`primeOddTwistedMoment H K (-Q)`, and `primeOddTwistedMoment K H (-Q)`. -/
theorem ddl_odd_triple_reciprocity (hodd : Odd (Nat.card Fq)) {H K Q : Fq[X]}
    (hHm : H.Monic) (hHi : Irreducible H) (hKm : K.Monic) (hKi : Irreducible K)
    (hQm : Q.Monic) (hQi : Irreducible Q) (hHK : H ≠ K) (hHQ : H ≠ Q) (hKQ : K ≠ Q)
    (hd : H.natDegree + K.natDegree ≤ Q.natDegree) :
    primeOddTwistedMoment Q H K =
      primeOddTwistedMoment H K (-Q) + primeOddTwistedMoment K H (-Q) +
        (((Polynomial.polyNorm Q : ℝ) ^ ((1 : ℝ) / 2) /
            (Polynomial.polyNorm (H * K) : ℝ) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
          ((Q.natDegree : ℂ) - (H.natDegree : ℂ) - (K.natDegree : ℂ)) := by
  classical
  have hq2 : 2 ≤ Nat.card Fq := Finite.one_lt_card
  have hq3 : 2 < Nat.card Fq := by
    obtain ⟨k, hk⟩ := hodd; omega
  have hq2_ne : (Nat.card Fq : ℝ) - 2 ≠ 0 := by
    have : (2 : ℝ) < (Nat.card Fq : ℝ) := by exact_mod_cast hq3
    linarith
  have hcopHK := isCoprime_of_monic_irreducible_ne hHm hHi hKm hKi hHK
  have hcopQH := isCoprime_of_monic_irreducible_ne hQm hQi hHm hHi hHQ.symm
  have hcopQK := isCoprime_of_monic_irreducible_ne hQm hQi hKm hKi hKQ.symm
  have hcopHQn := isCoprime_neg_right_of_isCoprime
    (isCoprime_of_monic_irreducible_ne hHm hHi hQm hQi hHQ)
  have hcopKQn := isCoprime_neg_right_of_isCoprime
    (isCoprime_of_monic_irreducible_ne hKm hKi hQm hQi hKQ)
  rw [primeOddTwistedMoment_eq_congruenceMoment hQi hcopQH hcopQK hq3,
    primeOddTwistedMoment_eq_congruenceMoment hHi hcopHK hcopHQn hq3,
    primeOddTwistedMoment_eq_congruenceMoment hKi hcopHK.symm hcopKQn hq3]
  have hcH1 : congruenceMoment H K (-Q) 1 = congruenceMoment H K Q (-1⁻¹) := by
    rw [congruenceMoment_neg_right, inv_one]
  have hcK1 : congruenceMoment K H (-Q) 1 = congruenceMoment K H Q (-1) :=
    congruenceMoment_neg_right K H Q 1
  have hsumH : (∑ c ∈ fqUnitsFinset Fq, congruenceMoment H K (-Q) c) =
      ∑ c ∈ fqUnitsFinset Fq, congruenceMoment H K Q (-c⁻¹) := by
    simp_rw [congruenceMoment_neg_right]
    rw [← sum_fqUnitsFinset_inv (fun c ↦ congruenceMoment H K Q (-c))]
  have hsumK : (∑ c ∈ fqUnitsFinset Fq, congruenceMoment K H (-Q) c) =
      ∑ c ∈ fqUnitsFinset Fq, congruenceMoment K H Q (-c) := by
    simp_rw [congruenceMoment_neg_right]
  rw [hcH1, hcK1, hsumH, hsumK]
  have hm1 := master_congruence_reciprocity hQm hHm hKm hcopHK hd 1
  rw [ite_eq_left rfl] at hm1
  have hsum_all := sum_fqUnitsFinset_congruence_reciprocity hQm hHm hKm hcopHK hd
  have hreal :
      (((Nat.card Fq : ℝ) - 1) * congruenceMoment Q H K 1 -
          ∑ c ∈ fqUnitsFinset Fq, congruenceMoment Q H K c) / ((Nat.card Fq : ℝ) - 2) =
      (((Nat.card Fq : ℝ) - 1) * congruenceMoment H K Q (-1⁻¹) -
          ∑ c ∈ fqUnitsFinset Fq, congruenceMoment H K Q (-c⁻¹)) / ((Nat.card Fq : ℝ) - 2) +
      (((Nat.card Fq : ℝ) - 1) * congruenceMoment K H Q (-1) -
          ∑ c ∈ fqUnitsFinset Fq, congruenceMoment K H Q (-c)) / ((Nat.card Fq : ℝ) - 2) +
      ((Polynomial.polyNorm Q : ℝ) ^ ((1 : ℝ) / 2) /
          (Polynomial.polyNorm (H * K) : ℝ) ^ ((1 : ℝ) / 2)) *
        ((Q.natDegree : ℝ) - (H.natDegree : ℝ) - (K.natDegree : ℝ)) := by
    field_simp [hq2_ne]
    linear_combination ((Nat.card Fq : ℝ) - 1) * hm1 - hsum_all
  exact_mod_cast hreal

/-- **Djanković–Đokić–Lelas even triple reciprocity law**: for pairwise distinct monic irreducible
polynomials `H, K, Q : Fq[X]` with `H.natDegree + K.natDegree ≤ Q.natDegree`, relates
`primeEvenTwistedMoment Q H K`, `primeEvenTwistedMoment H K Q`, and
`primeEvenTwistedMoment K H Q`. -/
theorem ddl_even_triple_reciprocity {H K Q : Fq[X]}
    (hHm : H.Monic) (hHi : Irreducible H) (hKm : K.Monic) (hKi : Irreducible K)
    (hQm : Q.Monic) (hQi : Irreducible Q) (hHK : H ≠ K) (hHQ : H ≠ Q) (hKQ : K ≠ Q)
    (hd : H.natDegree + K.natDegree ≤ Q.natDegree) :
    primeEvenTwistedMoment Q H K =
      primeEvenTwistedMoment H K Q + primeEvenTwistedMoment K H Q +
        (((Polynomial.polyNorm Q : ℝ) ^ ((1 : ℝ) / 2) /
            (Polynomial.polyNorm (H * K) : ℝ) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
          ((Q.natDegree : ℂ) - (H.natDegree : ℂ) - (K.natDegree : ℂ) -
            zetaPoly Fq (1 / 2 : ℂ) ^ 2 * ((Nat.card Fq : ℂ) - 1)) -
        2 * zetaPoly Fq (1 / 2 : ℂ) ^ 2 *
          ((((Polynomial.polyNorm Q : ℝ) ^ ((1 : ℝ) / 2) - 1) / (evenCharCount Q : ℝ) -
            ((Polynomial.polyNorm H : ℝ) ^ ((1 : ℝ) / 2) - 1) / (evenCharCount H : ℝ) -
            ((Polynomial.polyNorm K : ℝ) ^ ((1 : ℝ) / 2) - 1) /
              (evenCharCount K : ℝ) : ℝ) : ℂ) := by
  have hcopHK := isCoprime_of_monic_irreducible_ne hHm hHi hKm hKi hHK
  have hcopQH := isCoprime_of_monic_irreducible_ne hQm hQi hHm hHi hHQ.symm
  have hcopQK := isCoprime_of_monic_irreducible_ne hQm hQi hKm hKi hKQ.symm
  rw [primeEvenTwistedMoment_eq_congruenceMoment hQm hQi hcopQH hcopQK,
    primeEvenTwistedMoment_eq_congruenceMoment hHm hHi hcopHK hcopQH.symm,
    primeEvenTwistedMoment_eq_congruenceMoment hKm hKi hcopHK.symm hcopQK.symm,
    ← ofReal_zetaHalf Fq]
  have hsumH : (∑ c ∈ fqUnitsFinset Fq, congruenceMoment H K Q c) =
      ∑ c ∈ fqUnitsFinset Fq, congruenceMoment H K Q (-c⁻¹) :=
    (sum_fqUnitsFinset_neg_inv (congruenceMoment H K Q)).symm
  have hsumK : (∑ c ∈ fqUnitsFinset Fq, congruenceMoment K H Q c) =
      ∑ c ∈ fqUnitsFinset Fq, congruenceMoment K H Q (-c) :=
    (sum_fqUnitsFinset_neg (congruenceMoment K H Q)).symm
  rw [hsumH, hsumK]
  have hsum_all := sum_fqUnitsFinset_congruence_reciprocity hQm hHm hKm hcopHK hd
  have htermQ := ddl_even_prime_term hQi
  have htermH := ddl_even_prime_term hHi
  have htermK := ddl_even_prime_term hKi
  have hreal :
      (∑ c ∈ fqUnitsFinset Fq, congruenceMoment Q H K c) -
        ((Polynomial.polyNorm Q : ℝ) ^ ((1 : ℝ) / 2) / (evenCharCount Q : ℝ)) *
          zetaHalf Fq ^ 2 * ((Polynomial.polyNorm Q : ℝ) ^ ((1 : ℝ) / 2) - 1) ^ 2 =
      ((∑ c ∈ fqUnitsFinset Fq, congruenceMoment H K Q (-c⁻¹)) -
        ((Polynomial.polyNorm H : ℝ) ^ ((1 : ℝ) / 2) / (evenCharCount H : ℝ)) *
          zetaHalf Fq ^ 2 * ((Polynomial.polyNorm H : ℝ) ^ ((1 : ℝ) / 2) - 1) ^ 2) +
      ((∑ c ∈ fqUnitsFinset Fq, congruenceMoment K H Q (-c)) -
        ((Polynomial.polyNorm K : ℝ) ^ ((1 : ℝ) / 2) / (evenCharCount K : ℝ)) *
          zetaHalf Fq ^ 2 * ((Polynomial.polyNorm K : ℝ) ^ ((1 : ℝ) / 2) - 1) ^ 2) +
      ((Polynomial.polyNorm Q : ℝ) ^ ((1 : ℝ) / 2) /
          (Polynomial.polyNorm (H * K) : ℝ) ^ ((1 : ℝ) / 2)) *
        ((Q.natDegree : ℝ) - (H.natDegree : ℝ) - (K.natDegree : ℝ) -
          zetaHalf Fq ^ 2 * ((Nat.card Fq : ℝ) - 1)) -
      2 * zetaHalf Fq ^ 2 *
        (((Polynomial.polyNorm Q : ℝ) ^ ((1 : ℝ) / 2) - 1) / (evenCharCount Q : ℝ) -
          ((Polynomial.polyNorm H : ℝ) ^ ((1 : ℝ) / 2) - 1) / (evenCharCount H : ℝ) -
          ((Polynomial.polyNorm K : ℝ) ^ ((1 : ℝ) / 2) - 1) / (evenCharCount K : ℝ)) := by
    linear_combination hsum_all +
      zetaHalf Fq ^ 2 * htermQ - zetaHalf Fq ^ 2 * htermH - zetaHalf Fq ^ 2 * htermK
  exact_mod_cast hreal

end ReciprocityLaws

/-! ### 3. Intended-Domain Joint Satisfiability and Instantiation over $\mathbb{F}_3[T]$ -/

section IntendedDomainWitness

private theorem monic_X_sq_add_one_zmod3 : (X ^ 2 + 1 : (ZMod 3)[X]).Monic :=
  (monic_X_pow 2).add_of_left (by rw [degree_one, degree_X_pow]; decide)

private theorem natDegree_X_sq_add_one_zmod3 : (X ^ 2 + 1 : (ZMod 3)[X]).natDegree = 2 := by
  have hlt : (1 : (ZMod 3)[X]).degree < (X ^ 2 : (ZMod 3)[X]).degree := by
    rw [degree_one, degree_X_pow]; decide
  rw [natDegree_eq_of_degree_eq (degree_add_eq_left_of_degree_lt hlt), natDegree_X_pow]

private theorem irreducible_X_sq_add_one_zmod3 : Irreducible (X ^ 2 + 1 : (ZMod 3)[X]) := by
  have hQm := monic_X_sq_add_one_zmod3
  have hQd := natDegree_X_sq_add_one_zmod3
  have hnoroot : ∀ x : ZMod 3, eval x (X ^ 2 + 1 : (ZMod 3)[X]) ≠ 0 := by
    intro x; rw [eval_add, eval_pow, eval_X, eval_one]; fin_cases x <;> decide
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, ?_⟩
  intro a b hab
  by_contra hnot
  push Not at hnot
  obtain ⟨hna, hnb⟩ := hnot
  have ha0 : a ≠ 0 := fun h0 ↦ hQm.ne_zero (by rw [h0, zero_mul] at hab; exact hab)
  have hb0 : b ≠ 0 := fun h0 ↦ hQm.ne_zero (by rw [h0, mul_zero] at hab; exact hab)
  have had_pos : 0 < a.natDegree := by
    by_contra h0; push Not at h0
    have ha_deg0 : a.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero ha_deg0] at ha0 hna
    exact hna ((IsUnit.mk0 _ (C_ne_zero.mp ha0)).map C)
  have hbd_pos : 0 < b.natDegree := by
    by_contra h0; push Not at h0
    have hb_deg0 : b.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hb_deg0] at hb0 hnb
    exact hnb ((IsUnit.mk0 _ (C_ne_zero.mp hb0)).map C)
  have hsum_deg : a.natDegree + b.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hQd]
  have had1 : a.natDegree = 1 := by omega
  have hlc0 : a.coeff 1 ≠ 0 := by rw [← had1]; exact leadingCoeff_ne_zero.mpr ha0
  let r : ZMod 3 := (a.coeff 1)⁻¹ * (-a.coeff 0)
  have hr_eval : eval r a = 0 := by
    rw [Polynomial.eq_X_add_C_of_natDegree_le_one had1.le, eval_add, eval_mul, eval_C, eval_X,
      eval_C]
    dsimp only [r]
    rw [← mul_assoc, mul_inv_cancel₀ hlc0, one_mul, neg_add_cancel]
  have hQ_eval : eval r (X ^ 2 + 1 : (ZMod 3)[X]) = 0 := by
    rw [hab, eval_mul, hr_eval, zero_mul]
  exact hnoroot r hQ_eval

/-- Concrete intended-domain witness over `ZMod 3`: the polynomials `H = X`, `K = X - 1`, and
`Q = X ^ 2 + 1` in `(ZMod 3)[X]` jointly satisfy `Odd (Nat.card (ZMod 3))`, monicity,
irreducibility, pairwise distinctness, and `H.natDegree + K.natDegree ≤ Q.natDegree`,
simultaneously instantiating `djankovic_prime_reciprocity`, `ddl_odd_triple_reciprocity`, and
`ddl_even_triple_reciprocity`. -/
theorem zmod3_prime_reciprocity_instantiation :
    let H : (ZMod 3)[X] := X
    let K : (ZMod 3)[X] := X - 1
    let Q : (ZMod 3)[X] := X ^ 2 + 1
    Odd (Nat.card (ZMod 3)) ∧
      H.Monic ∧ Irreducible H ∧ K.Monic ∧ Irreducible K ∧ Q.Monic ∧ Irreducible Q ∧
      H ≠ K ∧ H ≠ Q ∧ K ≠ Q ∧ H.natDegree + K.natDegree ≤ Q.natDegree ∧
      (((Polynomial.polyNorm Q : ℝ) ^ ((1 : ℝ) / 2) / (Polynomial.polyTotient Q : ℝ) : ℝ) : ℂ) *
          primeTwistedMoment Q H -
        (((Polynomial.polyNorm H : ℝ) ^ ((1 : ℝ) / 2) / (Polynomial.polyTotient H : ℝ) : ℝ) : ℂ) *
          primeTwistedMoment H (-Q) =
        (((Polynomial.polyNorm Q : ℝ) ^ ((1 : ℝ) / 2) /
            (Polynomial.polyNorm H : ℝ) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
          ((Q.natDegree : ℂ) - (H.natDegree : ℂ) - zetaPoly (ZMod 3) (1 / 2 : ℂ) ^ 2) +
        zetaPoly (ZMod 3) (1 / 2 : ℂ) ^ 2 *
          (1 - 2 * (((Polynomial.polyNorm Q : ℝ) ^ ((1 : ℝ) / 2) /
                (Polynomial.polyTotient Q : ℝ) *
              (1 - (Polynomial.polyNorm Q : ℝ) ^ (-(1 : ℝ) / 2)) : ℝ) : ℂ) +
            2 * (((Polynomial.polyNorm H : ℝ) ^ ((1 : ℝ) / 2) /
                (Polynomial.polyTotient H : ℝ) *
              (1 - (Polynomial.polyNorm H : ℝ) ^ (-(1 : ℝ) / 2)) : ℝ) : ℂ)) ∧
      primeOddTwistedMoment Q H K =
        primeOddTwistedMoment H K (-Q) + primeOddTwistedMoment K H (-Q) +
          (((Polynomial.polyNorm Q : ℝ) ^ ((1 : ℝ) / 2) /
              (Polynomial.polyNorm (H * K) : ℝ) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
            ((Q.natDegree : ℂ) - (H.natDegree : ℂ) - (K.natDegree : ℂ)) ∧
      primeEvenTwistedMoment Q H K =
        primeEvenTwistedMoment H K Q + primeEvenTwistedMoment K H Q +
          (((Polynomial.polyNorm Q : ℝ) ^ ((1 : ℝ) / 2) /
              (Polynomial.polyNorm (H * K) : ℝ) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
            ((Q.natDegree : ℂ) - (H.natDegree : ℂ) - (K.natDegree : ℂ) -
              zetaPoly (ZMod 3) (1 / 2 : ℂ) ^ 2 * ((Nat.card (ZMod 3) : ℂ) - 1)) -
          2 * zetaPoly (ZMod 3) (1 / 2 : ℂ) ^ 2 *
            ((((Polynomial.polyNorm Q : ℝ) ^ ((1 : ℝ) / 2) - 1) / (evenCharCount Q : ℝ) -
              ((Polynomial.polyNorm H : ℝ) ^ ((1 : ℝ) / 2) - 1) / (evenCharCount H : ℝ) -
              ((Polynomial.polyNorm K : ℝ) ^ ((1 : ℝ) / 2) - 1) /
                (evenCharCount K : ℝ) : ℝ) : ℂ) := by
  dsimp only
  have hodd : Odd (Nat.card (ZMod 3)) := by rw [Nat.card_zmod]; exact ⟨1, rfl⟩
  have hHm : (X : (ZMod 3)[X]).Monic := monic_X
  have hHi : Irreducible (X : (ZMod 3)[X]) := Polynomial.irreducible_X
  have hKm : (X - 1 : (ZMod 3)[X]).Monic := by simpa only [C_1] using monic_X_sub_C (1 : ZMod 3)
  have hKi : Irreducible (X - 1 : (ZMod 3)[X]) := by
    refine Polynomial.irreducible_of_degree_eq_one ?_
    simpa only [C_1] using Polynomial.degree_X_sub_C (1 : ZMod 3)
  have hQm : (X ^ 2 + 1 : (ZMod 3)[X]).Monic := monic_X_sq_add_one_zmod3
  have hQi : Irreducible (X ^ 2 + 1 : (ZMod 3)[X]) := irreducible_X_sq_add_one_zmod3
  have hKd : (X - 1 : (ZMod 3)[X]).natDegree = 1 := by
    simpa only [C_1] using Polynomial.natDegree_X_sub_C (1 : ZMod 3)
  have hQd : (X ^ 2 + 1 : (ZMod 3)[X]).natDegree = 2 := natDegree_X_sq_add_one_zmod3
  have hHK : (X : (ZMod 3)[X]) ≠ X - 1 := fun h ↦ by
    have hev := congrArg (eval (0 : ZMod 3)) h
    rw [eval_sub, eval_X, eval_one] at hev
    revert hev; decide
  have hHQ : (X : (ZMod 3)[X]) ≠ X ^ 2 + 1 := fun h ↦ by
    have hd := congrArg natDegree h; rw [natDegree_X, hQd] at hd; omega
  have hKQ : (X - 1 : (ZMod 3)[X]) ≠ X ^ 2 + 1 := fun h ↦ by
    have hd := congrArg natDegree h; rw [hKd, hQd] at hd; omega
  have hdegHQ : (X : (ZMod 3)[X]).natDegree ≤ (X ^ 2 + 1 : (ZMod 3)[X]).natDegree := by
    rw [natDegree_X, hQd]; omega
  have hdegHKQ : (X : (ZMod 3)[X]).natDegree + (X - 1 : (ZMod 3)[X]).natDegree ≤
      (X ^ 2 + 1 : (ZMod 3)[X]).natDegree := by
    rw [natDegree_X, hKd, hQd]
  exact ⟨hodd, hHm, hHi, hKm, hKi, hQm, hQi, hHK, hHQ, hKQ, hdegHKQ,
    djankovic_prime_reciprocity hQm hQi hHm hHi hHQ hdegHQ,
    ddl_odd_triple_reciprocity hodd hHm hHi hKm hKi hQm hQi hHK hHQ hKQ hdegHKQ,
    ddl_even_triple_reciprocity hHm hHi hKm hKi hQm hQi hHK hHQ hKQ hdegHKQ⟩

end IntendedDomainWitness

end Papers.arxiv_2306_08493

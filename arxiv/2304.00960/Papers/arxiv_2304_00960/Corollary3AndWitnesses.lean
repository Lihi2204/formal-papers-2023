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

public import Papers.arxiv_2304_00960.Theorem4AndMain
public import Papers.arxiv_2304_00960.PadicGammaRatio

import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-!
# Corollary 4.3, the Wang--Li--Tang Integrality Assertion `(1.8)`, and Witnesses

Final deductions and concrete non-vacuity witnesses for He and Wang (`arXiv:2304.00960`),
*Two curious $q$-supercongruences and their extensions*.

## Main declarations

* `Papers.arxiv_2304_00960.corollary_three_i`, `corollary_three_ii`: $p$-adic Gamma
  supercongruences modulo $p^2$ deduced from Theorem 4.1 and Theorem 4.2.
* `Papers.arxiv_2304_00960.assertion_wang_li_tang`: integrality of the normalized hypergeometric
  sum deduced by $q \to 1$ specialization of `theorem_wang_li_tang`.
* `Papers.arxiv_2304_00960.theorem_one_two_witness`, `theorem_three_four_witness`,
  `assertion_wang_li_tang_witness`, `corollary_three_witness`: concrete non-vacuity witnesses.

## Source correspondence

* `main.tex`:
  - Corollary 4.3(i)--(ii) (, `main.tex:466-480`): `corollary_three_i`,
    `corollary_three_ii`.
  - Wang--Li--Tang assertion `(1.8)` (, `main.tex:160-164`):
    `assertion_wang_li_tang`.

## Formalization notes

Corollary 4.3 itself already includes $\gcd(d, r) = 1$, unlike `main.tex:481-486` (see `README.md`
`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2304_00960

open PaperLib

/-! ### Corollary 4.3(i) and Corollary 4.3(ii) -/

section CorollaryThree

private lemma not_dvd_mul_den {p : ℕ} (hp : p.Prime) {x y : ℚ}
    (hx : ¬ p ∣ x.den) (hy : ¬ p ∣ y.den) : ¬ p ∣ (x * y).den := by
  have hmi : ∀ q : ℚ, Rat.IsModIntegral p q ↔ ¬ p ∣ q.den := fun q ↦ by
    rw [Rat.isModIntegral_iff, Nat.coprime_comm, hp.coprime_iff_not_dvd]
  exact (hmi _).mp (((hmi x).mpr hx).mul ((hmi y).mpr hy))

private lemma neg_one_pow_sub_eq {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hmp : m < p) :
    (-1 : ℚ) ^ (p - 1 - m) = (-1 : ℚ) ^ m := by
  have h2 : (-1 : ℚ) ^ m * (-1 : ℚ) ^ m = 1 := by
    rw [← sq, ← pow_mul, mul_comm, pow_mul]; norm_num
  have hev : Even (p - 1) := by
    obtain ⟨k, hk⟩ := hp.eq_two_or_odd'.resolve_left hp2
    exact ⟨k, by omega⟩
  have hsum : (-1 : ℚ) ^ (p - 1 - m) * (-1 : ℚ) ^ m = 1 := by
    rw [← pow_add, Nat.sub_add_cancel (by omega : m ≤ p - 1), hev.neg_one_pow]
  linear_combination (-1 : ℚ) ^ m * hsum - (-1 : ℚ) ^ (p - 1 - m) * h2

private lemma padic_sq_dvd_of_rat_qModEq_factorial {p d r : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hr : 1 ≤ r) (hdr : r < d) (hcop : d.Coprime r) (hmod : (p : ℤ) ≡ -(r : ℤ) [ZMOD d])
    {L C : ℚ} (hC : ¬ p ∣ C.den) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (hrat : Rat.QModEq (p ^ 2) L
      (C * (((p - 1 - (p + r) / d).factorial : ℚ) /
        ((((p + r) / d).factorial : ℚ) ^ (d - 1) *
          ((s : ℚ) * ((-1 : ℚ) ^ (p - 1 - (p + r) / d))))))) :
    (p : ℤ_[p]) ^ 2 ∣
      PadicInt.ofRat p L -
        (-(s : ℤ_[p]) * PadicInt.ofRat p C *
          PadicInt.moritaGamma (PadicInt.ofRat p (-(r : ℚ) / d)) ^ d) := by
  have hp : p.Prime := Fact.out
  let m := (p + r) / d
  let F : ℚ := ((p - 1 - m).factorial : ℚ) / (m.factorial : ℚ) ^ (d - 1)
  obtain ⟨⟨_, hmp⟩, hgam⟩ := factorial_div_pow_modEq_moritaGamma hp2 hr hdr hcop hmod
  have hpad1 := padic_sq_dvd_ofRat_sub_of_qModEq hrat
  have hm_sq_q : (-1 : ℚ) ^ m * (-1 : ℚ) ^ m = 1 := by
    rw [← sq, ← pow_mul, mul_comm, pow_mul]; norm_num
  have hm_sq_p : (-1 : ℤ_[p]) ^ m * (-1 : ℤ_[p]) ^ m = 1 := by
    rw [← sq, ← pow_mul, mul_comm, pow_mul]; norm_num
  have hs_sq_q : ((s : ℚ) * (-1 : ℚ) ^ m) * ((s : ℚ) * (-1 : ℚ) ^ m) = 1 := by
    rcases hs with rfl | rfl <;> simpa using hm_sq_q
  have hrhs_eq : C * (((p - 1 - m).factorial : ℚ) /
      ((m.factorial : ℚ) ^ (d - 1) * ((s : ℚ) * (-1 : ℚ) ^ (p - 1 - m)))) =
      C * (((s : ℚ) * (-1 : ℚ) ^ m) * F) := by
    rw [neg_one_pow_sub_eq hp hp2 hmp]
    dsimp only [F]
    have hinv : ((s : ℚ) * (-1 : ℚ) ^ m)⁻¹ = (s : ℚ) * (-1 : ℚ) ^ m :=
      inv_eq_of_mul_eq_one_right hs_sq_q
    rw [div_mul_eq_div_div, div_eq_mul_inv _ ((s : ℚ) * (-1 : ℚ) ^ m), hinv]; ring
  have hm_ndvd : ¬ p ∣ m.factorial := by
    have haux : ∀ k : ℕ, k < p → ¬ p ∣ k.factorial := fun k ↦ by
      induction k with
      | zero => exact fun _ ↦ hp.not_dvd_one
      | succ j ih =>
        intro hj h
        exact (hp.dvd_mul.mp (Nat.factorial_succ j ▸ h)).elim
          (Nat.not_dvd_of_pos_of_lt j.succ_pos hj) (ih (by omega))
    exact haux m hmp
  have hF_den : ¬ p ∣ F.den := by
    simpa only [F, Int.cast_natCast, Nat.cast_pow] using
      not_dvd_int_div_natCast_den hp (mt hp.dvd_of_dvd_pow hm_ndvd) ((p - 1 - m).factorial : ℤ)
  have hs_cast : (s : ℚ) * (-1 : ℚ) ^ m = ((s * (-1 : ℤ) ^ m : ℤ) : ℚ) := by push_cast; rfl
  have hs_den : ¬ p ∣ ((s : ℚ) * (-1 : ℚ) ^ m).den := by
    rw [hs_cast, Rat.den_intCast]; exact hp.not_dvd_one
  have hsF_den : ¬ p ∣ (((s : ℚ) * (-1 : ℚ) ^ m) * F).den := not_dvd_mul_den hp hs_den hF_den
  have hofRat_rhs : PadicInt.ofRat p (C * (((s : ℚ) * (-1 : ℚ) ^ m) * F)) =
      PadicInt.ofRat p C * ((s : ℤ_[p]) * (-1 : ℤ_[p]) ^ m) * PadicInt.ofRat p F := by
    rw [PadicInt.ofRat_mul hC hsF_den, PadicInt.ofRat_mul hs_den hF_den, hs_cast,
      PadicInt.ofRat_intCast, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]; ring
  rw [hrhs_eq, hofRat_rhs] at hpad1
  have hgam' := dvd_mul_of_dvd_right hgam (PadicInt.ofRat p C * ((s : ℤ_[p]) * (-1 : ℤ_[p]) ^ m))
  have hcomb := dvd_add hpad1 hgam'
  have halg :
      PadicInt.ofRat p L -
          PadicInt.ofRat p C * ((s : ℤ_[p]) * (-1 : ℤ_[p]) ^ m) * PadicInt.ofRat p F +
        PadicInt.ofRat p C * ((s : ℤ_[p]) * (-1 : ℤ_[p]) ^ m) *
          (PadicInt.ofRat p F -
            -((-1 : ℤ_[p]) ^ m) *
              PadicInt.moritaGamma (PadicInt.ofRat p (-(r : ℚ) / d)) ^ d) =
      PadicInt.ofRat p L -
        (-(s : ℤ_[p]) * PadicInt.ofRat p C *
          PadicInt.moritaGamma (PadicInt.ofRat p (-(r : ℚ) / d)) ^ d) := by
    linear_combination (s : ℤ_[p]) * PadicInt.ofRat p C *
      PadicInt.moritaGamma (PadicInt.ofRat p (-(r : ℚ) / d)) ^ d * hm_sq_p
  rwa [halg] at hcomb

/-- For positive integers $d, r$ with $d \ge 3 + r$ and $\gcd(d, r) = 1$, and any prime
$p \ge 2d - r$ with $p \equiv -r \pmod d$,
$\sum_{k=0}^{p-1} \frac{(\frac{d+r}{d})_k^{d-r} (\frac{r}{d})_k^{r-1} (\frac{r-d}{d})_k}{k!^d}
\equiv \frac{d-r}{d} (\frac{r}{d})^r \Gamma_p(-\frac{r}{d})^d \pmod{p^2}$. -/
theorem corollary_three_i {d r : ℕ} (hr : 1 ≤ r) (hdr : 3 + r ≤ d) (hcop : d.Coprime r)
    {p : ℕ} [Fact p.Prime] (hp_ge : 2 * d - r ≤ p) (hmod : (p : ℤ) ≡ -(r : ℤ) [ZMOD d]) :
    (p : ℤ_[p]) ^ 2 ∣
      PadicInt.ofRat p
          (∑ k ∈ Finset.range p,
            (NumberTheory.ratPochhammer (((d + r : ℕ) : ℚ) / d) k ^ (d - r) *
              NumberTheory.ratPochhammer ((r : ℚ) / d) k ^ (r - 1) *
              NumberTheory.ratPochhammer (((r : ℤ) - d : ℚ) / d) k) /
            (k.factorial : ℚ) ^ d) -
        PadicInt.ofRat p (((d - r : ℚ) / d) * ((r : ℚ) / d) ^ r) *
          PadicInt.moritaGamma (PadicInt.ofRat p (-(r : ℚ) / d)) ^ d := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hpd := not_prime_dvd_of_coprime_modeq hp hcop hmod
  have hrat := thm4_rat_qModEq_of_qModEq hr (by omega : r < d) hcop hp hmod
    (theorem_four hr hdr hcop hmod hp_ge)
  have hC1 : ¬ p ∣ (((d - r : ℚ) / d)).den := by
    simpa only [Int.cast_sub, Int.cast_natCast] using
      not_dvd_int_div_natCast_den hp hpd ((d : ℤ) - (r : ℤ))
  have hC2 : ¬ p ∣ (((r : ℚ) / d) ^ r).den :=
    not_dvd_pow_den hp (by simpa only [Int.cast_natCast] using
      not_dvd_int_div_natCast_den hp hpd (r : ℤ)) r
  have hres := padic_sq_dvd_of_rat_qModEq_factorial hp2 hr (by omega : r < d) hcop hmod
    (not_dvd_mul_den hp hC1 hC2) (-1) (Or.inr rfl) (by
      simpa only [Int.cast_neg, Int.cast_one, neg_one_mul] using hrat)
  simpa only [Int.cast_neg, Int.cast_one, neg_neg, one_mul] using hres

/-- For positive integers $d > r$ with $\gcd(d, r) = 1$ and any prime $p \ge 5$ with
$p \equiv -r \pmod d$,
$\sum_{k=0}^{p-1} \frac{(\frac{d+r}{d})_k^{d-r-1} (\frac{r}{d})_k^{r+1}}{k!^d}
\equiv -(\frac{r}{d})^{r+1} \Gamma_p(-\frac{r}{d})^d \pmod{p^2}$. -/
theorem corollary_three_ii {d r : ℕ} (hr : 1 ≤ r) (hdr : r < d) (hcop : d.Coprime r)
    {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (hmod : (p : ℤ) ≡ -(r : ℤ) [ZMOD d]) :
    (p : ℤ_[p]) ^ 2 ∣
      PadicInt.ofRat p
          (∑ k ∈ Finset.range p,
            (NumberTheory.ratPochhammer (((d + r : ℕ) : ℚ) / d) k ^ (d - r - 1) *
              NumberTheory.ratPochhammer ((r : ℚ) / d) k ^ (r + 1)) /
            (k.factorial : ℚ) ^ d) -
        (-(PadicInt.ofRat p (((r : ℚ) / d) ^ (r + 1))) *
          PadicInt.moritaGamma (PadicInt.ofRat p (-(r : ℚ) / d)) ^ d) := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hpd := not_prime_dvd_of_coprime_modeq hp hcop hmod
  have hrat := thm3_rat_qModEq_of_qModEq hr hdr hcop hp hmod
    (theorem_three hr hdr hcop (by omega : 1 < p) hmod)
  have hC : ¬ p ∣ (((r : ℚ) / d) ^ (r + 1)).den :=
    not_dvd_pow_den hp (by simpa only [Int.cast_natCast] using
      not_dvd_int_div_natCast_den hp hpd (r : ℤ)) (r + 1)
  have hres := padic_sq_dvd_of_rat_qModEq_factorial hp2 hr hdr hcop hmod hC 1 (Or.inl rfl)
    (by simpa only [Int.cast_one, one_mul] using hrat)
  simpa only [Int.cast_one, neg_one_mul] using hres

end CorollaryThree

/-! ### Wang--Li--Tang Integrality Assertion `(1.8)` -/

section WangLiTangIntegrality

/-- Integrality of the normalized truncated hypergeometric sum: for any integers $d \ge 2$ and
$n \ge 2d - 1$ with $n \equiv -1 \pmod d$,
$\frac{(n-1)!^d d^{dn-d}}{n^2} \sum_{k=0}^{n-1}
\frac{(\frac{d+1}{d})_k^{d-2} (\frac{1}{d})_k (\frac{1-d}{d})_k}{(1)_k^d} \in \mathbb{Z}$. -/
theorem assertion_wang_li_tang {d n : ℕ} (hd : 2 ≤ d) (hn_ge : 2 * d - 1 ≤ n)
    (hmod : (n : ℤ) ≡ -(1 : ℤ) [ZMOD d]) :
    ∃ z : ℤ,
      (((n - 1).factorial : ℚ) ^ d * (d : ℚ) ^ (d * n - d) / (n : ℚ) ^ 2) *
        (∑ k ∈ Finset.range n,
          (NumberTheory.ratPochhammer (((d + 1 : ℕ) : ℚ) / d) k ^ (d - 2) *
            NumberTheory.ratPochhammer ((1 : ℚ) / d) k *
            NumberTheory.ratPochhammer (((1 : ℤ) - d : ℚ) / d) k) /
          NumberTheory.ratPochhammer 1 k ^ d) = (z : ℚ) := by
  let ι := Int.castRingHom ℚ
  let φ := algebraMap (Polynomial ℚ) (RatFunc ℚ)
  let q : RatFunc ℚ := RatFunc.X
  let Q : RatFunc ℚ := q ^ (d : ℤ)
  have hd0 : d ≠ 0 := by omega
  have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
  have hn_pos : 0 < n := by omega
  have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have h1q : 1 - q ≠ 0 := by
    simpa only [q, zpow_one] using one_sub_ratFunc_X_zpow_ne_zero (z := 1) one_ne_zero
  have hdnd : (n - 1) * d = d * n - d := by rw [Nat.sub_mul, one_mul, mul_comm]
  let tailBase : ℕ → Polynomial ℤ := fun k ↦
    ∏ j ∈ Finset.Ico k (n - 1), QAnalogue.polyQInt ℤ (d + d * j)
  have hsplit : ∀ k ∈ Finset.range n,
      polyQPochhammerStep d d (n - 1) = polyQPochhammerStep d d k * tailBase k := fun k hk ↦ by
    rw [polyQPochhammerStep_def, polyQPochhammerStep_def]
    exact (Finset.prod_range_mul_prod_Ico (fun j ↦ QAnalogue.polyQInt ℤ (d + d * j))
      (by have := Finset.mem_range.mp hk; omega : k ≤ n - 1)).symm
  let N_k : ℕ → Polynomial ℤ := fun k ↦
    polyQPochhammerStep (d + 1) d k ^ (d - 2) * polyQPochhammerStep 1 d k *
      (polyQPochhammerNegStep 1 d k * Polynomial.X ^ (if k = 0 then 0 else d * k - (d - 1))) *
      tailBase k ^ d
  let A : Polynomial ℤ := ∑ k ∈ Finset.range n, N_k k
  have hneg_rf : ∀ k : ℕ,
      TauCeti.qPochhammer (q ^ ((1 : ℤ) - (d : ℤ))) Q k * Q ^ k =
        (1 - q) ^ k * φ ((polyQPochhammerNegStep 1 d k *
          Polynomial.X ^ (if k = 0 then 0 else d * k - (d - 1))).map ι) := fun k ↦ by
    rcases k with _ | m
    · dsimp only [q, Q, φ, ι]
      rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl,
        qPochhammer_neg_eq_zpow_mul_one_sub_pow_mul_polyQPochhammerNegStep (by omega : 1 < d) 0]
      simp
    · dsimp only [q, Q]
      rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl,
        qPochhammer_neg_eq_zpow_mul_one_sub_pow_mul_polyQPochhammerNegStep
          (by omega : 1 < d) (m + 1)]
      have hx : (RatFunc.X : RatFunc ℚ) ^ (-((d - 1 : ℕ) : ℤ)) *
          ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) ^ (m + 1) =
          (RatFunc.X : RatFunc ℚ) ^ (d * (m + 1) - (d - 1)) := by
        rw [← zpow_natCast _ (m + 1), ← zpow_mul, ← zpow_add₀ RatFunc.X_ne_zero, ← zpow_natCast]
        congr 1
        zify [le_trans (Nat.sub_le d 1) (Nat.le_mul_of_pos_right d m.succ_pos)]; ring
      dsimp only [φ]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow, RatFunc.algebraMap_X]
      linear_combination (1 - (RatFunc.X : RatFunc ℚ)) ^ (m + 1) *
        algebraMap (Polynomial ℚ) (RatFunc ℚ)
          ((polyQPochhammerNegStep 1 d (m + 1)).map ι) * hx
  have hstep_ne : ∀ k : ℕ, φ ((polyQPochhammerStep d d k).map ι) ≠ 0 := fun k h0 ↦ by
    have hZ : polyQPochhammerStep d d k = 0 :=
      Polynomial.map_injective ι Int.cast_injective <|
        (RatFunc.algebraMap_injective ℚ) (by simpa [φ] using h0)
    have hev := polyQPochhammerStep_base_eval_one hd0 k
    rw [hZ, Polynomial.eval_zero, Int.cast_zero] at hev
    exact mul_ne_zero (pow_ne_zero k hdq)
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)) hev.symm
  have hLHS_rf :
      (TauCeti.qPochhammer Q Q (n - 1) ^ d / (1 - q) ^ (d * n - d)) *
        ∑ k ∈ Finset.range n,
          (TauCeti.qPochhammer (q ^ ((d + 1 : ℕ) : ℤ)) Q k ^ (d - 2) *
            TauCeti.qPochhammer q Q k *
            TauCeti.qPochhammer (q ^ ((1 : ℤ) - (d : ℤ))) Q k * Q ^ k) /
          TauCeti.qPochhammer Q Q k ^ d =
      φ (A.map ι) / φ ((1 : Polynomial ℤ).map ι) := by
    have hpref : TauCeti.qPochhammer Q Q (n - 1) ^ d / (1 - q) ^ (d * n - d) =
        φ ((polyQPochhammerStep d d (n - 1)).map ι) ^ d := by
      dsimp only [Q, q, φ]
      rw [qPochhammer_eq_one_sub_pow_mul_polyQPochhammerStep d d (n - 1), mul_pow, ← pow_mul,
        hdnd, mul_div_cancel_left₀ _ (pow_ne_zero _ h1q)]
    rw [hpref, Finset.mul_sum, Polynomial.map_one, map_one, div_one]
    simp only [A, Polynomial.map_sum, map_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hsp : φ ((polyQPochhammerStep d d (n - 1)).map ι) ^ d =
        φ ((polyQPochhammerStep d d k).map ι) ^ d * φ ((tailBase k).map ι) ^ d := by
      rw [hsplit k hk, Polynomial.map_mul, map_mul, mul_pow]
    have h1q_pow : (1 - q) ^ (k * (d - 2)) * (1 - q) ^ k * (1 - q) ^ k = (1 - q) ^ (k * d) := by
      rw [← pow_add, ← pow_add]; congr 1
      have : k * (d - 2) + k + k = k * ((d - 2) + 2) := by ring
      rw [this, Nat.sub_add_cancel hd]
    rw [hsp, show TauCeti.qPochhammer q Q k = TauCeti.qPochhammer (q ^ ((1 : ℕ) : ℤ)) Q k by
        simp,
      qPochhammer_eq_one_sub_pow_mul_polyQPochhammerStep (d + 1) d k,
      qPochhammer_eq_one_sub_pow_mul_polyQPochhammerStep 1 d k,
      qPochhammer_eq_one_sub_pow_mul_polyQPochhammerStep d d k,
      mul_assoc _ _ (Q ^ k), hneg_rf k]
    simp only [N_k, Polynomial.map_mul, Polynomial.map_pow, map_mul, map_pow, mul_pow, ← pow_mul]
    have hsk := hstep_ne k
    dsimp only [ι, q, φ] at h1q h1q_pow hsk ⊢
    rw [← h1q_pow]
    field_simp [h1q, hsk]
  let P : Polynomial ℤ := QAnalogue.polyQInt ℤ n ^ 2
  have hP_map : P.map ι = QAnalogue.polyQInt ℚ n ^ 2 := by
    simp only [P, Polynomial.map_pow, QAnalogue.map_polyQInt]
  have hP_eval : P.eval (1 : ℤ) = (n : ℤ) ^ 2 := by
    simp only [P, Polynomial.eval_pow, polyQInt_eval_one]
  have hP_abs : (P.eval (1 : ℤ)).natAbs = n ^ 2 := by rw [hP_eval]; norm_cast
  have hqmod : RatFunc.QModEq (P.map ι) (φ (A.map ι) / φ ((1 : Polynomial ℤ).map ι)) 0 := by
    rw [hP_map, ← hLHS_rf]; exact theorem_wang_li_tang hd hn_ge hmod
  have hrat := rat_qModEq_of_poly_qModEq
    ((QAnalogue.monic_polyQInt ℤ hn_pos).pow 2) one_ne_zero (by simp)
    (by simp [isCoprime_one_right]) (by simp) hqmod
  rw [hP_abs, Polynomial.eval_one, Int.cast_one, div_one] at hrat
  have hmodZ : A.eval (1 : ℤ) ≡ 0 [ZMOD ((n ^ 2 : ℕ) : ℤ)] :=
    Rat.qModEq_intCast_iff.mp (by simpa using hrat)
  obtain ⟨z, hz⟩ := Int.modEq_zero_iff_dvd.mp hmodZ
  have hA_eval : ((A.eval (1 : ℤ) : ℤ) : ℚ) =
      ((n - 1).factorial : ℚ) ^ d * (d : ℚ) ^ (d * n - d) *
        ∑ k ∈ Finset.range n,
          (NumberTheory.ratPochhammer (((d + 1 : ℕ) : ℚ) / d) k ^ (d - 2) *
            NumberTheory.ratPochhammer ((1 : ℚ) / d) k *
            NumberTheory.ratPochhammer (((1 : ℤ) - d : ℚ) / d) k) /
          NumberTheory.ratPochhammer 1 k ^ d := by
    rw [Finset.mul_sum]
    simp only [A, ← Polynomial.coe_evalRingHom (1 : ℤ), map_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have htail : (((tailBase k).eval (1 : ℤ) : ℤ) : ℚ) =
        ((d : ℚ) ^ (n - 1) * ((n - 1).factorial : ℚ)) / ((d : ℚ) ^ k * (k.factorial : ℚ)) := by
      have hsp := congrArg (fun p : Polynomial ℤ ↦ ((p.eval (1 : ℤ) : ℤ) : ℚ)) (hsplit k hk)
      simp only [Polynomial.eval_mul, Int.cast_mul] at hsp
      rw [polyQPochhammerStep_base_eval_one hd0 (n - 1),
        polyQPochhammerStep_base_eval_one hd0 k] at hsp
      exact (eq_div_iff
        (mul_ne_zero (pow_ne_zero k hdq) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))).mpr
        (by linarith)
    have hd_pow : (d : ℚ) ^ (k * (d - 2)) * (d : ℚ) ^ k * (d : ℚ) ^ k = (d : ℚ) ^ (k * d) := by
      rw [← pow_add, ← pow_add]; congr 1
      have : k * (d - 2) + k + k = k * ((d - 2) + 2) := by ring
      rw [this, Nat.sub_add_cancel hd]
    simp only [N_k, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, one_pow, mul_one, Int.cast_mul, Int.cast_pow]
    rw [polyQPochhammerStep_eval_one (d + 1) hd0 k, polyQPochhammerStep_eval_one 1 hd0 k,
      polyQPochhammerNegStep_eval_one (by omega : 1 < d) k, htail,
      NumberTheory.ratPochhammer_one, Nat.cast_one, Int.cast_one, Int.cast_natCast,
      mul_pow, div_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, hdnd, ← hd_pow]
    field_simp [hdq, Nat.factorial_ne_zero k]
    push_cast; rfl
  refine ⟨z, ?_⟩
  have hzQ : ((A.eval (1 : ℤ) : ℤ) : ℚ) = (n : ℚ) ^ 2 * (z : ℚ) := by
    have := congrArg (Int.cast : ℤ → ℚ) hz; push_cast at this; exact this
  rw [hA_eval] at hzQ
  rw [div_mul_eq_mul_div, hzQ, mul_div_cancel_left₀ _ (pow_ne_zero 2 hnq)]

end WangLiTangIntegrality

/-! ### Concrete Non-Vacuity Witnesses -/

section Witnesses

local instance instFactPrimeFiveWitness : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance instFactPrimeSevenWitness : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Non-vacuity witness instantiating `theorem_two` at `(d, n) = (4, 7)` and `theorem_one` at
`(d, n) = (3, 5)`. -/
theorem theorem_one_two_witness :
    RatFunc.QModEq (Polynomial.cyclotomic 7 ℚ ^ 2)
        (∑ k ∈ Finset.range 7,
          (TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ ((4 + 1 : ℕ) : ℤ))
              ((RatFunc.X : RatFunc ℚ) ^ (4 : ℤ)) k ^ (4 - 1) *
            TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ ((1 : ℤ) - (4 : ℤ)))
              ((RatFunc.X : RatFunc ℚ) ^ (4 : ℤ)) k *
            ((RatFunc.X : RatFunc ℚ) ^ (4 : ℤ)) ^ k) /
          TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (4 : ℤ))
            ((RatFunc.X : RatFunc ℚ) ^ (4 : ℤ)) k ^ 4)
        ((1 - (RatFunc.X : RatFunc ℚ)) *
          (1 - (RatFunc.X : RatFunc ℚ) ^ ((4 - 1 : ℕ) : ℤ)) *
          TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (4 : ℤ))
            ((RatFunc.X : RatFunc ℚ) ^ (4 : ℤ)) (7 - 1 - (7 + 1) / 4) *
          (RatFunc.X : RatFunc ℚ) ^
            (((4 : ℤ) * (4 + 7) * (7 + 1) - ((7 + 1 : ℕ) : ℤ) ^ 2) / (2 * (4 : ℤ)) - 1) /
          (-(-1 : RatFunc ℚ) ^ ((7 + 1) / 4) *
            TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (4 : ℤ))
              ((RatFunc.X : RatFunc ℚ) ^ (4 : ℤ)) ((7 + 1) / 4) ^ (4 - 1))) ∧
      RatFunc.QModEq (Polynomial.cyclotomic 5 ℚ ^ 2)
        (∑ k ∈ Finset.range 5,
          (TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ ((3 + 1 : ℕ) : ℤ))
              ((RatFunc.X : RatFunc ℚ) ^ (3 : ℤ)) k ^ (3 - 2) *
            TauCeti.qPochhammer (RatFunc.X : RatFunc ℚ)
              ((RatFunc.X : RatFunc ℚ) ^ (3 : ℤ)) k ^ 2 *
            ((RatFunc.X : RatFunc ℚ) ^ (3 : ℤ)) ^ k) /
          TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (3 : ℤ))
            ((RatFunc.X : RatFunc ℚ) ^ (3 : ℤ)) k ^ 3)
        ((1 - (RatFunc.X : RatFunc ℚ)) ^ 2 *
          TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (3 : ℤ))
            ((RatFunc.X : RatFunc ℚ) ^ (3 : ℤ)) (5 - 1 - (5 + 1) / 3) *
          (RatFunc.X : RatFunc ℚ) ^
            (((3 : ℤ) * (3 + 5) * (5 + 1) - ((5 + 1 : ℕ) : ℤ) ^ 2) / (2 * (3 : ℤ)) - 2) /
          TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (3 : ℤ))
            ((RatFunc.X : RatFunc ℚ) ^ (3 : ℤ)) ((5 + 1) / 3) ^ (3 - 1)) :=
  ⟨theorem_two (d := 4) (n := 7) le_rfl ⟨2, rfl⟩ (by decide) (by decide),
    theorem_one (d := 3) (n := 5) le_rfl ⟨1, rfl⟩ (by decide) (by decide)⟩

/-- Non-vacuity witness instantiating `theorem_three` and `theorem_four` at
`(d, r, n) = (4, 1, 7)`. -/
theorem theorem_three_four_witness :
    RatFunc.QModEq (Polynomial.cyclotomic 7 ℚ ^ 2)
        (∑ k ∈ Finset.range 7,
          (TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ ((4 + 1 : ℕ) : ℤ))
              ((RatFunc.X : RatFunc ℚ) ^ (4 : ℤ)) k ^ (4 - 1 - 1) *
            TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (1 : ℤ))
              ((RatFunc.X : RatFunc ℚ) ^ (4 : ℤ)) k ^ (1 + 1) *
            ((RatFunc.X : RatFunc ℚ) ^ (4 : ℤ)) ^ k) /
          TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (4 : ℤ))
            ((RatFunc.X : RatFunc ℚ) ^ (4 : ℤ)) k ^ 4)
        ((1 - (RatFunc.X : RatFunc ℚ) ^ (1 : ℤ)) ^ (1 + 1) *
          TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (4 : ℤ))
            ((RatFunc.X : RatFunc ℚ) ^ (4 : ℤ)) (7 - 1 - (7 + 1) / 4) *
          (RatFunc.X : RatFunc ℚ) ^ (expA 4 7 1 - 1) /
          ((-1 : RatFunc ℚ) ^ (7 - 1 - (7 + 1) / 4) *
            TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (4 : ℤ))
              ((RatFunc.X : RatFunc ℚ) ^ (4 : ℤ)) ((7 + 1) / 4) ^ (4 - 1))) ∧
      RatFunc.QModEq (Polynomial.cyclotomic 7 ℚ ^ 2)
        (∑ k ∈ Finset.range 7,
          (TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ ((4 + 1 : ℕ) : ℤ))
              ((RatFunc.X : RatFunc ℚ) ^ (4 : ℤ)) k ^ (4 - 1) *
            TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (1 : ℤ))
              ((RatFunc.X : RatFunc ℚ) ^ (4 : ℤ)) k ^ (1 - 1) *
            TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ ((1 : ℤ) - (4 : ℤ)))
              ((RatFunc.X : RatFunc ℚ) ^ (4 : ℤ)) k *
            ((RatFunc.X : RatFunc ℚ) ^ (4 : ℤ)) ^ k) /
          TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (4 : ℤ))
            ((RatFunc.X : RatFunc ℚ) ^ (4 : ℤ)) k ^ 4)
        ((1 - (RatFunc.X : RatFunc ℚ) ^ (1 : ℤ)) ^ 1 *
          (1 - (RatFunc.X : RatFunc ℚ) ^ ((4 - 1 : ℕ) : ℤ)) *
          TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (4 : ℤ))
            ((RatFunc.X : RatFunc ℚ) ^ (4 : ℤ)) (7 - 1 - (7 + 1) / 4) *
          (RatFunc.X : RatFunc ℚ) ^ (expA 4 7 1) /
          (-(-1 : RatFunc ℚ) ^ (7 - 1 - (7 + 1) / 4) *
            TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (4 : ℤ))
              ((RatFunc.X : RatFunc ℚ) ^ (4 : ℤ)) ((7 + 1) / 4) ^ (4 - 1))) :=
  ⟨theorem_three (d := 4) (r := 1) (n := 7) le_rfl (by decide) (by decide)
      (by decide) (by decide),
    theorem_four (d := 4) (r := 1) (n := 7) le_rfl (by decide) (by decide)
      (by decide) (by decide)⟩

/-- Explicit non-vacuity witness for `assertion_wang_li_tang` at `(d, n) = (2, 3)`: the
Wang--Li--Tang quantity equals the nonzero integer `5`. -/
theorem assertion_wang_li_tang_witness :
    (((3 - 1).factorial : ℚ) ^ 2 * (2 : ℚ) ^ (2 * 3 - 2) / (3 : ℚ) ^ 2) *
        (∑ k ∈ Finset.range 3,
          (NumberTheory.ratPochhammer (((2 + 1 : ℕ) : ℚ) / 2) k ^ (2 - 2) *
            NumberTheory.ratPochhammer ((1 : ℚ) / 2) k *
            NumberTheory.ratPochhammer (((1 : ℤ) - 2 : ℚ) / 2) k) /
          NumberTheory.ratPochhammer 1 k ^ 2) = ((5 : ℤ) : ℚ) ∧
      ∃ z : ℤ, z = 5 ∧
        (((3 - 1).factorial : ℚ) ^ 2 * (2 : ℚ) ^ (2 * 3 - 2) / (3 : ℚ) ^ 2) *
          (∑ k ∈ Finset.range 3,
            (NumberTheory.ratPochhammer (((2 + 1 : ℕ) : ℚ) / 2) k ^ (2 - 2) *
              NumberTheory.ratPochhammer ((1 : ℚ) / 2) k *
              NumberTheory.ratPochhammer (((1 : ℤ) - 2 : ℚ) / 2) k) /
            NumberTheory.ratPochhammer 1 k ^ 2) = (z : ℚ) := by
  have hval :
      (((3 - 1).factorial : ℚ) ^ 2 * (2 : ℚ) ^ (2 * 3 - 2) / (3 : ℚ) ^ 2) *
        (∑ k ∈ Finset.range 3,
          (NumberTheory.ratPochhammer (((2 + 1 : ℕ) : ℚ) / 2) k ^ (2 - 2) *
            NumberTheory.ratPochhammer ((1 : ℚ) / 2) k *
            NumberTheory.ratPochhammer (((1 : ℤ) - 2 : ℚ) / 2) k) /
          NumberTheory.ratPochhammer 1 k ^ 2) = ((5 : ℤ) : ℚ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      NumberTheory.ratPochhammer_succ, NumberTheory.ratPochhammer_zero, Nat.factorial]
    norm_num
  obtain ⟨z, hz⟩ := assertion_wang_li_tang (d := 2) (n := 3) le_rfl (by decide) (by decide)
  exact ⟨hval, z, by exact_mod_cast hz.symm.trans hval, hz⟩

/-- Non-vacuity witness for `corollary_three_i` at `(d, r, p) = (4, 1, 7)` and
`corollary_three_ii` at `(d, r, p) = (2, 1, 5)`, together with non-vanishing modulo `p` showing
that both $p^2$-divisibility assertions are nontrivial. -/
theorem corollary_three_witness :
    ((7 : ℤ_[7]) ^ 2 ∣
        PadicInt.ofRat 7
            (∑ k ∈ Finset.range 7,
              (NumberTheory.ratPochhammer (((4 + 1 : ℕ) : ℚ) / 4) k ^ (4 - 1) *
                NumberTheory.ratPochhammer ((1 : ℚ) / 4) k ^ (1 - 1) *
                NumberTheory.ratPochhammer (((1 : ℤ) - 4 : ℚ) / 4) k) /
              (k.factorial : ℚ) ^ 4) -
          PadicInt.ofRat 7 (((4 - 1 : ℚ) / 4) * ((1 : ℚ) / 4) ^ 1) *
            PadicInt.moritaGamma (PadicInt.ofRat 7 (-(1 : ℚ) / 4)) ^ 4) ∧
      ((5 : ℤ_[5]) ^ 2 ∣
        PadicInt.ofRat 5
            (∑ k ∈ Finset.range 5,
              (NumberTheory.ratPochhammer (((2 + 1 : ℕ) : ℚ) / 2) k ^ (2 - 1 - 1) *
                NumberTheory.ratPochhammer ((1 : ℚ) / 2) k ^ (1 + 1)) /
              (k.factorial : ℚ) ^ 2) -
          (-(PadicInt.ofRat 5 (((1 : ℚ) / 2) ^ (1 + 1))) *
            PadicInt.moritaGamma (PadicInt.ofRat 5 (-(1 : ℚ) / 2)) ^ 2)) ∧
      ¬ ((7 : ℤ_[7]) ∣
        PadicInt.ofRat 7 (((4 - 1 : ℚ) / 4) * ((1 : ℚ) / 4) ^ 1) *
          PadicInt.moritaGamma (PadicInt.ofRat 7 (-(1 : ℚ) / 4)) ^ 4) ∧
      ¬ ((5 : ℤ_[5]) ∣
        PadicInt.ofRat 5
          (∑ k ∈ Finset.range 5,
            (NumberTheory.ratPochhammer (((2 + 1 : ℕ) : ℚ) / 2) k ^ (2 - 1 - 1) *
              NumberTheory.ratPochhammer ((1 : ℚ) / 2) k ^ (1 + 1)) /
            (k.factorial : ℚ) ^ 2)) := by
  refine ⟨corollary_three_i (d := 4) (r := 1) (p := 7) le_rfl (by decide) (by decide)
      (by decide) (by decide),
    corollary_three_ii (d := 2) (r := 1) (p := 5) le_rfl (by decide) (by decide)
      (by decide) (by decide), fun hdvd7 ↦ ?_, fun hdvd5 ↦ ?_⟩
  · have hq : (((4 - 1 : ℚ) / 4) * ((1 : ℚ) / 4) ^ 1) = (3 : ℚ) / 16 := by norm_num
    rw [hq] at hdvd7
    have hu7 : IsUnit (PadicInt.ofRat 7 ((3 : ℚ) / 16) *
        PadicInt.moritaGamma (PadicInt.ofRat 7 (-(1 : ℚ) / 4)) ^ 4) :=
      (PadicInt.isUnit_ofRat (by norm_num) (by norm_num)).mul
        ((PadicInt.isUnit_moritaGamma _).pow 4)
    have h7u : IsUnit ((7 : ℕ) : ℤ_[7]) := by
      simpa only [Nat.cast_ofNat] using isUnit_of_dvd_unit hdvd7 hu7
    have h7norm := PadicInt.isUnit_iff.mp h7u
    rw [PadicInt.norm_p] at h7norm
    norm_num at h7norm
  · have hsum :
        ∑ k ∈ Finset.range 5,
          (NumberTheory.ratPochhammer (((2 + 1 : ℕ) : ℚ) / 2) k ^ (2 - 1 - 1) *
            NumberTheory.ratPochhammer ((1 : ℚ) / 2) k ^ (1 + 1)) /
          (k.factorial : ℚ) ^ 2 = (25609 : ℚ) / 16384 := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        NumberTheory.ratPochhammer_succ, NumberTheory.ratPochhammer_zero, Nat.factorial]
      norm_num
    rw [hsum] at hdvd5
    have hu5 : IsUnit (PadicInt.ofRat 5 ((25609 : ℚ) / 16384)) :=
      PadicInt.isUnit_ofRat (by norm_num) (by norm_num)
    have h5u : IsUnit ((5 : ℕ) : ℤ_[5]) := by
      simpa only [Nat.cast_ofNat] using isUnit_of_dvd_unit hdvd5 hu5
    have h5norm := PadicInt.isUnit_iff.mp h5u
    rw [PadicInt.norm_p] at h5norm
    norm_num at h5norm

end Witnesses

end Papers.arxiv_2304_00960

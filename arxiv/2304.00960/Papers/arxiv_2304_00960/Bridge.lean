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

public import Papers.arxiv_2304_00960.Basic
public import PaperLib.NumberTheory.Supercongruence.PadicCongruence

import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Creative Microscoping, $q \to 1$ Specialization, and Sum Relations

Analytic-algebraic bridges for the formalization of He and Wang (`arXiv:2304.00960`),
*Two curious $q$-supercongruences and their extensions*:

1. **Creative microscoping bridge**: vanishing at $a = q^n$ and $a = q^{-n}$ for polynomial
   numerators over $\mathbb{Q}(q)$ with $\Phi_n(q)$-coprime denominators yields congruence
   modulo $\Phi_n(q)^2$ upon specialization $a = 1$, together with a fraction-sum wrapper
   and Laurent-pair encoding `qZPochhammerPair`.
2. **Parametric creative microscoping congruence**: `RatFunc.QModEq` over $\mathbb{Q}(q)(a)$
   modulo $(1 - a q^n)(a - q^n)$ via root vanishing at $a = q^n$ and $a = q^{-n}$.
3. **Rational specialization at $q = 1$**: passing from $q$-congruences modulo $\Phi_p(q)^2$
   or $[n]_q^2$ over $\mathbb{Z}[q]$ to `Rat.QModEq (p ^ 2)` on rational evaluations.
4. **Unified sum identity**: the linear relation linking the sums of Lemma 2.1, Theorem 4.2,
   and Theorem 4.1.

## Main declarations

* `Papers.arxiv_2304_00960.qModEq_cyclotomic_sq_of_roots`: creative microscoping roots theorem.
* `Papers.arxiv_2304_00960.qModEq_cyclotomic_sq_of_sum_frac_roots`: fraction-sum specialization.
* `Papers.arxiv_2304_00960.qZPochhammerPair`, `qZPochhammerPair_eval₂`, `qZPochhammerPair_eval`:
  polynomial numerator/denominator pair for $(a^s c; Q)_k$.
* `Papers.arxiv_2304_00960.paramQModEq_of_sum_frac_roots`: parametric rational
  `RatFunc.QModEq` congruence modulo $(1 - a q^n)(a - q^n)$ over $\mathbb{Q}(q)(a)$.
* `Papers.arxiv_2304_00960.qModEq_cyclotomic_prime_sq_eval_one`: $q \to 1$ bridge at $n = p$.
* `Papers.arxiv_2304_00960.sum_lemma1_thm3_thm4_rel`: unified sum identity.

## Source correspondence

* `main.tex`:
  - Creative microscoping (`main.tex:272, 383, 447`): `qModEq_cyclotomic_sq_of_roots`,
    `paramQModEq_of_sum_frac_roots`.
  - Relation `(2.9)` (`\eqref{23}`, `main.tex:281-290`) and unnumbered Section 4 relation
    (`main.tex:452-459`): `sum_lemma1_thm3_thm4_rel`.
-/

public section

namespace Papers.arxiv_2304_00960

open PaperLib

/-! ### Creative microscoping polynomial bridge -/

section CreativeMicroscoping

private lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff R k) f s

private lemma eval_finset_sum {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → Polynomial R) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

/-- If `N : Polynomial (RatFunc ℚ)` has all coefficient denominators coprime to `cyclotomic n ℚ`
(`1 ≤ n`) and vanishes at both $a = q^n$ and $a = q^{-n}$, then `N.eval 1` is congruent to `0`
modulo `cyclotomic n ℚ ^ 2`. -/
theorem qModEq_cyclotomic_sq_of_roots {n : ℕ} (hn : 1 ≤ n) (N : Polynomial (RatFunc ℚ))
    (hden : CoeffDenomCoprime (Polynomial.cyclotomic n ℚ) N)
    (hpos : N.eval ((RatFunc.X : RatFunc ℚ) ^ (n : ℤ)) = 0)
    (hneg : N.eval ((RatFunc.X : RatFunc ℚ) ^ (-(n : ℤ))) = 0) :
    RatFunc.QModEq (Polynomial.cyclotomic n ℚ ^ 2) (N.eval 1) 0 := by
  classical
  set D : Polynomial ℚ := ∏ i ∈ N.support, (N.coeff i).denom
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ RatFunc.denom_ne_zero _
  have hD_cop : IsCoprime (Polynomial.cyclotomic n ℚ) D :=
    IsCoprime.prod_right fun i _ ↦ (RatFunc.isQLocalAt_iff_isCoprime_denom.mp (hden i)).symm
  set P : Polynomial (Polynomial ℚ) :=
    ∑ i ∈ N.support, Polynomial.monomial i
      ((N.coeff i).num * ∏ j ∈ N.support.erase i, (N.coeff j).denom)
  have hmap : P.map (algebraMap (Polynomial ℚ) (RatFunc ℚ)) =
      Polynomial.C (algebraMap (Polynomial ℚ) (RatFunc ℚ) D) * N := by
    ext k
    simp only [Polynomial.coeff_map, Polynomial.coeff_C_mul, P, coeff_finset_sum,
      Polynomial.coeff_monomial_apply]
    by_cases hk : k ∈ N.support
    · rw [Finset.sum_eq_single k
        (fun b _ hbk ↦ by simp only [hbk, ite_false])
        (fun hk' ↦ absurd hk hk')]
      simp only [ite_true, map_mul, map_prod]
      have hdenk : algebraMap (Polynomial ℚ) (RatFunc ℚ) (N.coeff k).denom ≠ 0 :=
        RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _)
      apply mul_right_cancel₀ hdenk
      have hmulD : (∏ j ∈ N.support.erase k,
            algebraMap (Polynomial ℚ) (RatFunc ℚ) (N.coeff j).denom) *
          algebraMap (Polynomial ℚ) (RatFunc ℚ) (N.coeff k).denom =
          algebraMap (Polynomial ℚ) (RatFunc ℚ) D := by
        rw [← map_prod, ← map_mul, mul_comm,
          Finset.mul_prod_erase N.support (fun j ↦ (N.coeff j).denom) hk]
      have hmul_num : N.coeff k * algebraMap (Polynomial ℚ) (RatFunc ℚ) (N.coeff k).denom =
          algebraMap (Polynomial ℚ) (RatFunc ℚ) (N.coeff k).num := by
        have hdiv := div_mul_cancel₀
          (algebraMap (Polynomial ℚ) (RatFunc ℚ) (N.coeff k).num) hdenk
        rwa [RatFunc.num_div_denom (N.coeff k)] at hdiv
      rw [mul_assoc, hmulD, mul_assoc, hmul_num, mul_comm]
    · rw [Finset.sum_eq_zero fun b hb ↦ by
        have hbk : b ≠ k := fun h ↦ hk (h ▸ hb)
        simp only [hbk, ite_false]]
      have hk0 : N.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
      simp [hk0]
  have hmap_eval : ∀ (Q : Polynomial (Polynomial ℚ)) (x : Polynomial ℚ),
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (Q.eval x) =
        (Q.map (algebraMap (Polynomial ℚ) (RatFunc ℚ))).eval
          (algebraMap (Polynomial ℚ) (RatFunc ℚ) x) := by
    intro Q x
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range,
      Polynomial.natDegree_map_eq_of_injective (RatFunc.algebraMap_injective ℚ), map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Polynomial.coeff_map, map_mul, map_pow]
  have hPpos : P.eval (Polynomial.X ^ n) = 0 := by
    apply RatFunc.algebraMap_injective ℚ
    rw [hmap_eval P (Polynomial.X ^ n), hmap, map_pow, RatFunc.algebraMap_X, ← zpow_natCast,
      Polynomial.eval_mul, Polynomial.eval_C, hpos, mul_zero, map_zero]
  have hPneg : (P.map (algebraMap (Polynomial ℚ) (RatFunc ℚ))).eval
      ((RatFunc.X : RatFunc ℚ) ^ (-(n : ℤ))) = 0 := by
    rw [hmap, Polynomial.eval_mul, Polynomial.eval_C, hneg, mul_zero]
  obtain ⟨H, hPH⟩ := Polynomial.dvd_iff_isRoot.mpr hPpos
  have hq_ne : (RatFunc.X : RatFunc ℚ) ^ (-(n : ℤ)) - (RatFunc.X : RatFunc ℚ) ^ (n : ℤ) ≠ 0 := by
    intro heq
    have h1 : (RatFunc.X : RatFunc ℚ) ^ ((2 * n : ℕ) : ℤ) = 1 := by
      have heq' := sub_eq_zero.mp heq
      calc
        (RatFunc.X : RatFunc ℚ) ^ ((2 * n : ℕ) : ℤ)
            = (RatFunc.X : RatFunc ℚ) ^ (n : ℤ) * (RatFunc.X : RatFunc ℚ) ^ (n : ℤ) := by
              push_cast; rw [two_mul, zpow_add₀ RatFunc.X_ne_zero]
        _ = (RatFunc.X : RatFunc ℚ) ^ (-(n : ℤ)) * (RatFunc.X : RatFunc ℚ) ^ (n : ℤ) := by
              rw [heq']
        _ = 1 := by rw [zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ RatFunc.X_ne_zero)]
    have hn0 : (2 * n : ℤ) = 0 := (ratFunc_X_zpow_eq_one_iff (2 * n : ℕ)).mp h1
    omega
  have hHneg : (H.map (algebraMap (Polynomial ℚ) (RatFunc ℚ))).eval
      ((RatFunc.X : RatFunc ℚ) ^ (-(n : ℤ))) = 0 := by
    rw [hPH, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      map_pow, RatFunc.algebraMap_X, ← zpow_natCast] at hPneg
    exact (mul_eq_zero.mp hPneg).resolve_left hq_ne
  set M := H.natDegree
  have hH_sum : ∑ i ∈ Finset.range (M + 1), H.coeff i * Polynomial.X ^ (n * (M - i)) = 0 := by
    apply RatFunc.algebraMap_injective ℚ
    have hev : algebraMap (Polynomial ℚ) (RatFunc ℚ)
        (∑ i ∈ Finset.range (M + 1), H.coeff i * Polynomial.X ^ (n * (M - i))) =
        (RatFunc.X : RatFunc ℚ) ^ (n * M) *
          (H.map (algebraMap (Polynomial ℚ) (RatFunc ℚ))).eval
            ((RatFunc.X : RatFunc ℚ) ^ (-(n : ℤ))) := by
      rw [Polynomial.eval_eq_sum_range,
        Polynomial.natDegree_map_eq_of_injective (RatFunc.algebraMap_injective ℚ),
        Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hiM : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp only [Polynomial.coeff_map, map_mul, map_pow, RatFunc.algebraMap_X]
      have hcast : ((n * (M - i) : ℕ) : ℤ) = (n * M : ℤ) + -(n : ℤ) * (i : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_sub hiM]; ring
      rw [mul_left_comm, ← zpow_natCast (RatFunc.X : RatFunc ℚ) (n * (M - i)), hcast,
        zpow_add₀ RatFunc.X_ne_zero, ← zpow_natCast (RatFunc.X : RatFunc ℚ) (n * M), Nat.cast_mul,
        ← zpow_natCast ((RatFunc.X : RatFunc ℚ) ^ (-(n : ℤ))) i,
        ← zpow_mul (RatFunc.X : RatFunc ℚ) (-(n : ℤ)) (i : ℤ)]
    rw [hev, hHneg, mul_zero, map_zero]
  have hdvd_H : (1 - Polynomial.X ^ n) ∣ H.eval 1 := by
    have hev : H.eval 1 =
        ∑ i ∈ Finset.range (M + 1), H.coeff i * (1 - Polynomial.X ^ (n * (M - i))) := by
      rw [Polynomial.eval_eq_sum_range]
      simp only [one_pow, mul_one]
      rw [← sub_zero (∑ i ∈ Finset.range (M + 1), H.coeff i), ← hH_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hev]
    refine Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_right ?_ _
    have hqint : (1 - Polynomial.X ^ n) * QAnalogue.qInt (Polynomial.X ^ n : Polynomial ℚ) (M - i) =
        1 - Polynomial.X ^ (n * (M - i)) := by
      rw [QAnalogue.one_sub_mul_qInt, ← pow_mul]
    exact ⟨QAnalogue.qInt (Polynomial.X ^ n : Polynomial ℚ) (M - i), hqint.symm⟩
  have hdvd_P : (Polynomial.cyclotomic n ℚ) ^ 2 ∣ P.eval 1 := by
    have hcyc : Polynomial.cyclotomic n ℚ ∣ 1 - Polynomial.X ^ n := by
      simpa only [neg_sub] using (Polynomial.cyclotomic.dvd_X_pow_sub_one n ℚ).neg_right
    have hp1 : P.eval 1 = (1 - Polynomial.X ^ n) * H.eval 1 := by
      rw [hPH, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [hp1, sq]
    exact mul_dvd_mul hcyc (hcyc.trans hdvd_H)
  have heq : N.eval 1 - 0 = algebraMap (Polynomial ℚ) (RatFunc ℚ) (P.eval 1) /
      algebraMap (Polynomial ℚ) (RatFunc ℚ) D := by
    rw [sub_zero]
    have hD_rat : algebraMap (Polynomial ℚ) (RatFunc ℚ) D ≠ 0 := RatFunc.algebraMap_ne_zero hD_ne
    apply eq_div_of_mul_eq hD_rat
    have hev : algebraMap (Polynomial ℚ) (RatFunc ℚ) (P.eval 1) =
        (P.map (algebraMap (Polynomial ℚ) (RatFunc ℚ))).eval 1 := by
      simpa only [map_one] using hmap_eval P 1
    rw [hev, hmap, Polynomial.eval_mul, Polynomial.eval_C, mul_comm]
  exact qModEq_of_eq_div hD_ne hdvd_P hD_cop.pow_left heq

/-- Fraction-sum wrapper for `qModEq_cyclotomic_sq_of_roots`: a finite sum of rational functions
`num i / denom i` whose cleared numerator satisfies `CoeffDenomCoprime` and vanishes at $a = q^n$
and $a = q^{-n}$ satisfies `RatFunc.QModEq (cyclotomic n ℚ ^ 2) _ 0` at $a = 1$, provided each
`denom i` at $a = 1$ has both numerator and denominator coprime to `cyclotomic n ℚ`. -/
theorem qModEq_cyclotomic_sq_of_sum_frac_roots {ι : Type*} {n : ℕ} (hn : 1 ≤ n)
    (s : Finset ι) (num denom : ι → Polynomial (RatFunc ℚ))
    (hnum : ∀ i ∈ s, CoeffDenomCoprime (Polynomial.cyclotomic n ℚ) (num i))
    (hden : ∀ i ∈ s, CoeffDenomCoprime (Polynomial.cyclotomic n ℚ) (denom i))
    (hpos_nz : ∀ i ∈ s, (denom i).eval ((RatFunc.X : RatFunc ℚ) ^ (n : ℤ)) ≠ 0)
    (hneg_nz : ∀ i ∈ s, (denom i).eval ((RatFunc.X : RatFunc ℚ) ^ (-(n : ℤ))) ≠ 0)
    (hone_cop : ∀ i ∈ s, IsCoprime (Polynomial.cyclotomic n ℚ) ((denom i).eval 1).num ∧
      IsCoprime (Polynomial.cyclotomic n ℚ) ((denom i).eval 1).denom)
    (hone_nz : ∀ i ∈ s, (denom i).eval 1 ≠ 0)
    (hpos_sum : ∑ i ∈ s, (num i).eval ((RatFunc.X : RatFunc ℚ) ^ (n : ℤ)) /
        (denom i).eval ((RatFunc.X : RatFunc ℚ) ^ (n : ℤ)) = 0)
    (hneg_sum : ∑ i ∈ s, (num i).eval ((RatFunc.X : RatFunc ℚ) ^ (-(n : ℤ))) /
        (denom i).eval ((RatFunc.X : RatFunc ℚ) ^ (-(n : ℤ))) = 0) :
    RatFunc.QModEq (Polynomial.cyclotomic n ℚ ^ 2)
      (∑ i ∈ s, (num i).eval 1 / (denom i).eval 1) 0 := by
  classical
  set Dpoly : Polynomial (RatFunc ℚ) := ∏ i ∈ s, denom i
  set Npoly : Polynomial (RatFunc ℚ) := ∑ i ∈ s, num i * ∏ j ∈ s.erase i, denom j
  have hN_cop : CoeffDenomCoprime (Polynomial.cyclotomic n ℚ) Npoly := by
    refine coeffDenomCoprime_sum s _ fun i hi ↦ ?_
    refine (hnum i hi).mul (coeffDenomCoprime_prod (s.erase i) _ fun j hj ↦ ?_)
    exact hden j (Finset.erase_subset i s hj)
  have heval_rel : ∀ (a₀ : RatFunc ℚ), (∀ i ∈ s, (denom i).eval a₀ ≠ 0) →
      Npoly.eval a₀ = Dpoly.eval a₀ * ∑ i ∈ s, (num i).eval a₀ / (denom i).eval a₀ := by
    intro a₀ ha₀
    rw [Finset.mul_sum]
    simp only [Npoly, Dpoly, eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_prod]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Finset.mul_prod_erase s (fun j ↦ (denom j).eval a₀) hi]
    have hdi : (denom i).eval a₀ ≠ 0 := ha₀ i hi
    field_simp [hdi]
  have hN_pos : Npoly.eval ((RatFunc.X : RatFunc ℚ) ^ (n : ℤ)) = 0 := by
    rw [heval_rel _ hpos_nz, hpos_sum, mul_zero]
  have hN_neg : Npoly.eval ((RatFunc.X : RatFunc ℚ) ^ (-(n : ℤ))) = 0 := by
    rw [heval_rel _ hneg_nz, hneg_sum, mul_zero]
  have hqN : RatFunc.QModEq (Polynomial.cyclotomic n ℚ ^ 2) (Npoly.eval 1) 0 :=
    qModEq_cyclotomic_sq_of_roots hn Npoly hN_cop hN_pos hN_neg
  have hD_eval : Dpoly.eval 1 = ∏ i ∈ s, (denom i).eval 1 := by
    simp [Dpoly, Polynomial.eval_prod]
  have hD_cop := isCoprime_num_denom_prod s (fun i ↦ (denom i).eval 1) hone_cop
  rw [← hD_eval] at hD_cop
  rw [heval_rel 1 hone_nz] at hqN
  have hq0 : RatFunc.QModEq (Polynomial.cyclotomic n ℚ ^ 2)
      (Dpoly.eval 1 * ∑ i ∈ s, (num i).eval 1 / (denom i).eval 1)
      (Dpoly.eval 1 * 0) := by
    simpa only [mul_zero] using hqN
  exact qModEq_cancel_left hD_cop.1.pow_left hq0

/-- Polynomial numerator/denominator pair representing the integer-indexed $q$-shifted factorial
$(a^s c; Q)_k$ in the parameter `a`, avoiding negative powers of `a` inside `Polynomial`. -/
@[expose] noncomputable def qZPochhammerPair (c : RatFunc ℚ) (s : ℤ) (Q : RatFunc ℚ) (k : ℤ) :
    Polynomial (RatFunc ℚ) × Polynomial (RatFunc ℚ) :=
  match k with
  | Int.ofNat n =>
    match s with
    | Int.ofNat m =>
      (∏ j ∈ Finset.range n, (1 - Polynomial.C (c * Q ^ j) * Polynomial.X ^ m), 1)
    | Int.negSucc m =>
      (∏ j ∈ Finset.range n, (Polynomial.X ^ (m + 1) - Polynomial.C (c * Q ^ j)),
        Polynomial.X ^ ((m + 1) * n))
  | Int.negSucc n =>
    match s with
    | Int.ofNat m =>
      (1, ∏ j ∈ Finset.range (n + 1), (1 - Polynomial.C (c * (Q ^ (j + 1))⁻¹) * Polynomial.X ^ m))
    | Int.negSucc m =>
      (Polynomial.X ^ ((m + 1) * (n + 1)),
        ∏ j ∈ Finset.range (n + 1),
          (Polynomial.X ^ (m + 1) - Polynomial.C (c * (Q ^ (j + 1))⁻¹)))

private lemma eval₂_prod {R S ι : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (x : S) (s : Finset ι) (g : ι → Polynomial R) :
    (∏ i ∈ s, g i).eval₂ f x = ∏ i ∈ s, (g i).eval₂ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Polynomial.eval₂_mul, ih]

private lemma qPochhammerZ_negSucc {L : Type*} [Field L] (x q : L) (n : ℕ) :
    QCalculus.qPochhammerZ x q (Int.negSucc n) =
      (∏ j ∈ Finset.range (n + 1), (1 - x * (q ^ (j + 1))⁻¹))⁻¹ := by
  rw [QCalculus.qPochhammerZ_def]
  dsimp only
  congr 1
  rw [TauCeti.qPochhammer_def,
    ← Finset.prod_range_reflect (fun j ↦ 1 - x * (q ^ (j + 1))⁻¹) (n + 1)]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  by_cases hq : q = 0
  · subst hq
    rw [zero_zpow _ (by omega), mul_zero, zero_mul, zero_pow (by omega), inv_zero, mul_zero]
  · have hexp : q ^ (-(n + 1 : ℤ)) * q ^ j = (q ^ (n + 1 - 1 - j + 1))⁻¹ := by
      have hz : -(n + 1 : ℤ) + (j : ℤ) = -((n + 1 - 1 - j + 1 : ℕ) : ℤ) := by omega
      rw [← zpow_natCast q j, ← zpow_add₀ hq, hz, zpow_neg, zpow_natCast]
    rw [mul_assoc, hexp]

/-- Evaluation of `qZPochhammerPair` along a ring homomorphism `f : RatFunc ℚ →+* L` at any
nonzero `a : L` equals `QCalculus.qPochhammerZ (a ^ s * f c) (f Q) k`. -/
theorem qZPochhammerPair_eval₂ {L : Type*} [Field L] (f : RatFunc ℚ →+* L)
    {c Q : RatFunc ℚ} (s k : ℤ) {a : L} (ha : a ≠ 0) :
    (qZPochhammerPair c s Q k).1.eval₂ f a / (qZPochhammerPair c s Q k).2.eval₂ f a =
      QCalculus.qPochhammerZ (a ^ s * f c) (f Q) k := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, QCalculus.qPochhammerZ_natCast, TauCeti.qPochhammer_def]
    cases s with
    | ofNat m =>
      simp only [qZPochhammerPair, eval₂_prod, Polynomial.eval₂_sub, Polynomial.eval₂_one,
        Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X, div_one,
        Int.ofNat_eq_natCast, zpow_natCast, map_mul, map_pow]
      exact Finset.prod_congr rfl fun j _ ↦ by ring
    | negSucc m =>
      simp only [qZPochhammerPair, eval₂_prod, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_C, Int.negSucc_eq, ← Nat.cast_succ, zpow_neg,
        zpow_natCast]
      simp only [map_mul, map_pow]
      have ham : a ^ (m + 1) ≠ 0 := pow_ne_zero _ ha
      have hprod : a ^ ((m + 1) * n) = ∏ _j ∈ Finset.range n, a ^ (m + 1) := by
        rw [Finset.prod_const, Finset.card_range, ← pow_mul]
      rw [hprod, ← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ by field_simp [ham]
  | negSucc n =>
    rw [qPochhammerZ_negSucc]
    cases s with
    | ofNat m =>
      simp only [qZPochhammerPair, Polynomial.eval₂_one, eval₂_prod, Polynomial.eval₂_sub,
        Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Int.ofNat_eq_natCast, zpow_natCast, one_div, map_mul, map_inv₀, map_pow]
      congr 1
      exact Finset.prod_congr rfl fun j _ ↦ by ring
    | negSucc m =>
      simp only [qZPochhammerPair, Polynomial.eval₂_pow, Polynomial.eval₂_X, eval₂_prod,
        Polynomial.eval₂_sub, Polynomial.eval₂_C, Int.negSucc_eq, ← Nat.cast_succ, zpow_neg]
      simp only [map_mul, map_inv₀, map_pow]
      have ham : a ^ (m + 1) ≠ 0 := pow_ne_zero _ ha
      have hprod : a ^ ((m + 1) * (n + 1)) = ∏ _j ∈ Finset.range (n + 1), a ^ (m + 1) := by
        rw [Finset.prod_const, Finset.card_range, ← pow_mul]
      rw [hprod, ← Finset.prod_div_distrib, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [zpow_natCast]
      by_cases h0 : a ^ (m + 1) - f c * (f Q ^ (j + 1))⁻¹ = 0
      · have h0' : 1 - (a ^ (m + 1))⁻¹ * f c * (f Q ^ (j + 1))⁻¹ = 0 := by
          have : a ^ (m + 1) = f c * (f Q ^ (j + 1))⁻¹ := sub_eq_zero.mp h0
          rw [this, mul_assoc, inv_mul_cancel₀ (this ▸ ham), sub_self]
        rw [h0, h0', div_zero, inv_zero]
      · field_simp [ham, h0]

/-- Evaluation of `qZPochhammerPair` at any nonzero `a : RatFunc ℚ` equals
`QCalculus.qPochhammerZ (a ^ s * c) Q k`. -/
theorem qZPochhammerPair_eval {c Q : RatFunc ℚ} (s k : ℤ) {a : RatFunc ℚ} (ha : a ≠ 0) :
    (qZPochhammerPair c s Q k).1.eval a / (qZPochhammerPair c s Q k).2.eval a =
      QCalculus.qPochhammerZ (a ^ s * c) Q k := by
  simpa only [Polynomial.eval₂_id, RingHom.id_apply] using
    qZPochhammerPair_eval₂ (RingHom.id (RatFunc ℚ)) s k ha

private lemma isCoprime_denom_mul {P : Polynomial ℚ} {x y : RatFunc ℚ}
    (hx : IsCoprime P x.denom) (hy : IsCoprime P y.denom) :
    IsCoprime P (x * y).denom :=
  (hx.mul_right hy).of_isCoprime_of_dvd_right (RatFunc.denom_mul_dvd x y)

/-- `CoeffDenomCoprime` for both components of `qZPochhammerPair` when coefficients of `c` and `Q`
have denominators coprime to `P`. -/
theorem qZPochhammerPair_coeffDenomCoprime {P : Polynomial ℚ} {c Q : RatFunc ℚ}
    (hc : IsCoprime P c.denom) (hQ : IsCoprime P Q.denom)
    (hQnum : ∀ k : ℕ, IsCoprime P (Q ^ k).num) (s k : ℤ) :
    CoeffDenomCoprime P (qZPochhammerPair c s Q k).1 ∧
      CoeffDenomCoprime P (qZPochhammerPair c s Q k).2 := by
  have hQpow : ∀ j : ℕ, IsCoprime P (Q ^ j).denom := fun j ↦ by
    induction j with
    | zero => simp only [pow_zero, RatFunc.denom_one]; exact isCoprime_one_right
    | succ j ih => rw [pow_succ]; exact isCoprime_denom_mul ih hQ
  have hQinv : ∀ j : ℕ, IsCoprime P ((Q ^ (j + 1))⁻¹).denom := fun j ↦ by
    by_cases hq0 : Q ^ (j + 1) = 0
    · simp only [hq0, inv_zero, RatFunc.denom_zero]; exact isCoprime_one_right
    · exact (hQnum (j + 1)).of_isCoprime_of_dvd_right (RatFunc.denom_inv_dvd (Q ^ (j + 1)))
  cases k with
  | ofNat n =>
    cases s with
    | ofNat m =>
      dsimp only [qZPochhammerPair]
      refine ⟨coeffDenomCoprime_prod _ _ fun j _ ↦ ?_, coeffDenomCoprime_one P⟩
      exact (coeffDenomCoprime_one P).sub
        ((coeffDenomCoprime_C (isCoprime_denom_mul hc (hQpow j))).mul
          (coeffDenomCoprime_X_pow P m))
    | negSucc m =>
      dsimp only [qZPochhammerPair]
      refine ⟨coeffDenomCoprime_prod _ _ fun j _ ↦ ?_, coeffDenomCoprime_X_pow P _⟩
      exact (coeffDenomCoprime_X_pow P (m + 1)).sub
        (coeffDenomCoprime_C (isCoprime_denom_mul hc (hQpow j)))
  | negSucc n =>
    cases s with
    | ofNat m =>
      dsimp only [qZPochhammerPair]
      refine ⟨coeffDenomCoprime_one P, coeffDenomCoprime_prod _ _ fun j _ ↦ ?_⟩
      exact (coeffDenomCoprime_one P).sub
        ((coeffDenomCoprime_C (isCoprime_denom_mul hc (hQinv j))).mul
          (coeffDenomCoprime_X_pow P m))
    | negSucc m =>
      dsimp only [qZPochhammerPair]
      refine ⟨coeffDenomCoprime_X_pow P _, coeffDenomCoprime_prod _ _ fun j _ ↦ ?_⟩
      exact (coeffDenomCoprime_X_pow P (m + 1)).sub
        (coeffDenomCoprime_C (isCoprime_denom_mul hc (hQinv j)))

end CreativeMicroscoping

/-! ### Parametric congruence `RatFunc.QModEq` over $\mathbb{Q}(q)(a)$ -/

section ParametricCongruence

/-- Fraction-sum root criterion for `RatFunc.QModEq` modulo `(1 - a q^n)(a - q^n)`. -/
theorem paramQModEq_of_sum_frac_roots {ι : Type*} {n : ℕ} (hn : 1 ≤ n) (s : Finset ι)
    (num denom : ι → Polynomial (RatFunc ℚ))
    (hpos_nz : ∀ i ∈ s, (denom i).eval ((RatFunc.X : RatFunc ℚ) ^ (n : ℤ)) ≠ 0)
    (hneg_nz : ∀ i ∈ s, (denom i).eval ((RatFunc.X : RatFunc ℚ) ^ (-(n : ℤ))) ≠ 0)
    (hpos_sum : ∑ i ∈ s, (num i).eval ((RatFunc.X : RatFunc ℚ) ^ (n : ℤ)) /
        (denom i).eval ((RatFunc.X : RatFunc ℚ) ^ (n : ℤ)) = 0)
    (hneg_sum : ∑ i ∈ s, (num i).eval ((RatFunc.X : RatFunc ℚ) ^ (-(n : ℤ))) /
        (denom i).eval ((RatFunc.X : RatFunc ℚ) ^ (-(n : ℤ))) = 0) :
    RatFunc.QModEq
      ((1 - Polynomial.X * Polynomial.C ((RatFunc.X : RatFunc ℚ) ^ (n : ℤ))) *
        (Polynomial.X - Polynomial.C ((RatFunc.X : RatFunc ℚ) ^ (n : ℤ))))
      (∑ i ∈ s, algebraMap (Polynomial (RatFunc ℚ)) (RatFunc (RatFunc ℚ)) (num i) /
        algebraMap (Polynomial (RatFunc ℚ)) (RatFunc (RatFunc ℚ)) (denom i)) 0 := by
  classical
  set q : RatFunc ℚ := RatFunc.X
  set Dpoly : Polynomial (RatFunc ℚ) := ∏ i ∈ s, denom i
  set Npoly : Polynomial (RatFunc ℚ) := ∑ i ∈ s, num i * ∏ j ∈ s.erase i, denom j
  have hq0 : q ≠ 0 := RatFunc.X_ne_zero; have hqn0 : q ^ (n : ℤ) ≠ 0 := zpow_ne_zero _ hq0
  have heval_rel : ∀ a₀, (∀ i ∈ s, (denom i).eval a₀ ≠ 0) →
      Npoly.eval a₀ = Dpoly.eval a₀ * ∑ i ∈ s, (num i).eval a₀ / (denom i).eval a₀ := by
    intro a₀ ha₀; rw [Finset.mul_sum]; dsimp only [Npoly, Dpoly]
    rw [show (∑ i ∈ s, num i * ∏ j ∈ s.erase i, denom j).eval a₀ =
        ∑ i ∈ s, (num i * ∏ j ∈ s.erase i, denom j).eval a₀ from
      map_sum (Polynomial.evalRingHom a₀) _ s]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Polynomial.eval_mul, Polynomial.eval_prod]
    rw [← Finset.mul_prod_erase s (fun j ↦ (denom j).eval a₀) hi]; field_simp [ha₀ i hi]
  have hD_nz : ∀ {z : ℤ}, (∀ i ∈ s, (denom i).eval (q ^ z) ≠ 0) → Dpoly.eval (q ^ z) ≠ 0 :=
    fun hz ↦ by simpa [Dpoly, Polynomial.eval_prod] using Finset.prod_ne_zero_iff.mpr hz
  have hD_ne : Dpoly ≠ 0 := fun h0 ↦ hD_nz hpos_nz (by simp [h0])
  set L₁ : Polynomial (RatFunc ℚ) := Polynomial.X - Polynomial.C (q ^ (-(n : ℤ)))
  set P₁ : Polynomial (RatFunc ℚ) := 1 - Polynomial.X * Polynomial.C (q ^ (n : ℤ))
  set P₂ : Polynomial (RatFunc ℚ) := Polynomial.X - Polynomial.C (q ^ (n : ℤ))
  have hP₁_eq : P₁ = Polynomial.C (-(q ^ (n : ℤ))) * L₁ := by
    have hqq : q ^ (n : ℤ) * q ^ (-(n : ℤ)) = 1 := by
      rw [← zpow_add₀ hq0, add_neg_cancel, zpow_zero]
    simp only [P₁, L₁, mul_sub]; rw [← map_mul, neg_mul, hqq, map_neg, map_neg, map_one]; ring
  obtain ⟨u, hu⟩ : IsUnit (Polynomial.C (-(q ^ (n : ℤ)))) :=
    (Ne.isUnit (neg_ne_zero.mpr hqn0)).map Polynomial.C
  have hcop_u : ∀ Q, IsCoprime (Polynomial.C (-(q ^ (n : ℤ)))) Q := fun _ ↦
    ⟨↑u⁻¹, 0, by rw [← hu, Units.inv_mul, zero_mul, add_zero]⟩
  have hq_diff : q ^ (n : ℤ) - q ^ (-(n : ℤ)) ≠ 0 := fun h0 ↦ by
    have h1 : q ^ ((2 * n : ℕ) : ℤ) = 1 := by
      rw [Nat.cast_mul, Nat.cast_ofNat, two_mul, zpow_add₀ hq0]
      nth_rw 2 [sub_eq_zero.mp h0]; rw [zpow_neg, mul_inv_cancel₀ hqn0]
    have hn0 := (ratFunc_X_zpow_eq_one_iff (2 * n : ℕ)).mp h1; omega
  have hcop_L : IsCoprime L₁ P₂ := (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
    fun h ↦ hq_diff (sub_eq_zero.mpr
      (sub_eq_zero.mp (by simpa [P₂] using Polynomial.dvd_iff_isRoot.mp h)).symm)
  have hdiv_P₁ : P₁ ∣ Npoly := by
    obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr
      (show Npoly.eval (q ^ (-(n : ℤ))) = 0 by rw [heval_rel _ hneg_nz, hneg_sum, mul_zero])
    refine ⟨↑u⁻¹ * Q, ?_⟩
    rw [hP₁_eq, ← hu, hQ, show ↑u * L₁ * (↑u⁻¹ * Q) = (↑u * ↑u⁻¹) * (L₁ * Q) by ring,
      Units.mul_inv, one_mul]
  have hcop_D : IsCoprime (P₁ * P₂) Dpoly :=
    (hP₁_eq ▸ (hcop_u Dpoly).mul_left ((Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
      fun h ↦ hD_nz hneg_nz (Polynomial.dvd_iff_isRoot.mp h))).mul_left
      ((Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr fun h ↦
        hD_nz hpos_nz (Polynomial.dvd_iff_isRoot.mp h))
  have heq_sum : (∑ i ∈ s, algebraMap (Polynomial (RatFunc ℚ)) (RatFunc (RatFunc ℚ)) (num i) /
        algebraMap (Polynomial (RatFunc ℚ)) (RatFunc (RatFunc ℚ)) (denom i)) - 0 =
      algebraMap (Polynomial (RatFunc ℚ)) (RatFunc (RatFunc ℚ)) Npoly /
        algebraMap (Polynomial (RatFunc ℚ)) (RatFunc (RatFunc ℚ)) Dpoly := by
    rw [sub_zero, eq_div_iff (RatFunc.algebraMap_ne_zero hD_ne), Finset.sum_mul]
    simp only [Npoly, Dpoly, map_sum, map_mul, map_prod]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hdi : algebraMap (Polynomial (RatFunc ℚ)) (RatFunc (RatFunc ℚ)) (denom i) ≠ 0 :=
      RatFunc.algebraMap_ne_zero fun h0 ↦ hpos_nz i hi (by simp [h0])
    rw [← Finset.mul_prod_erase s (fun j ↦ algebraMap _ (RatFunc (RatFunc ℚ)) (denom j)) hi]
    field_simp [hdi]
  have hdiv : P₁ * P₂ ∣ Npoly := (hP₁_eq ▸ (hcop_u P₂).mul_left hcop_L).mul_dvd hdiv_P₁
    (Polynomial.dvd_iff_isRoot.mpr (show Npoly.eval (q ^ (n : ℤ)) = 0 by
      rw [heval_rel _ hpos_nz, hpos_sum, mul_zero]))
  exact qModEq_of_eq_div hD_ne hdiv hcop_D heq_sum

end ParametricCongruence

/-! ### Rational specialization at $q = 1$ -/

section EvalOneBridge

/-- If a monic polynomial `P : Polynomial ℤ` divides `A` after casting to `ℚ[X]`, then `P ∣ A`
already holds in `ℤ[X]`. -/
theorem int_dvd_of_map_rat_dvd {P A : Polynomial ℤ} (hP : P.Monic)
    (hdvd : P.map (Int.castRingHom ℚ) ∣ A.map (Int.castRingHom ℚ)) : P ∣ A := by
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hP]
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [Polynomial.map_modByMonic (Int.castRingHom ℚ) hP, Polynomial.map_zero,
    Polynomial.modByMonic_eq_zero_iff_dvd (hP.map (Int.castRingHom ℚ))]
  exact hdvd

/-- Passing a congruence modulo a monic integer polynomial `P : Polynomial ℤ` from `RatFunc ℚ`
to `Rat.QModEq ((P.eval 1).natAbs)` on the evaluation `(A.eval 1 : ℚ) / (B.eval 1 : ℚ)` at
$q = 1$. -/
theorem rat_qModEq_of_poly_qModEq {P A B : Polynomial ℤ} (hP : P.Monic) (hB : B ≠ 0)
    (hB_eval : B.eval 1 ≠ 0)
    (hcop_rat : IsCoprime (P.map (Int.castRingHom ℚ)) (B.map (Int.castRingHom ℚ)))
    (hcop_eval : (B.eval 1).natAbs.Coprime (P.eval 1).natAbs)
    (hq : RatFunc.QModEq (P.map (Int.castRingHom ℚ))
      (algebraMap (Polynomial ℚ) (RatFunc ℚ) (A.map (Int.castRingHom ℚ)) /
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (B.map (Int.castRingHom ℚ))) 0) :
    Rat.QModEq (P.eval (1 : ℤ)).natAbs
      (((Polynomial.eval (1 : ℤ) A : ℤ) : ℚ) / ((Polynomial.eval (1 : ℤ) B : ℤ) : ℚ)) 0 := by
  set Pq := P.map (Int.castRingHom ℚ)
  set Aq := A.map (Int.castRingHom ℚ)
  set Bq := B.map (Int.castRingHom ℚ)
  have hBq0 : Bq ≠ 0 := by
    intro h0
    apply hB
    exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa [Bq] using h0)
  set f := algebraMap (Polynomial ℚ) (RatFunc ℚ) Aq / algebraMap (Polynomial ℚ) (RatFunc ℚ) Bq
  have hnum_mul : f.num * Bq = Aq * f.denom :=
    (RatFunc.num_mul_eq_mul_denom_iff hBq0).mpr rfl
  have hdvd_Pq : Pq ∣ Aq := by
    have hq1 : Pq ∣ f.num := by
      simpa only [f, sub_zero] using (RatFunc.qModEq_iff_isCoprime_denom_and_dvd_num.mp hq).2
    have hmul : Pq ∣ Aq * f.denom := hnum_mul ▸ dvd_mul_of_dvd_left hq1 Bq
    have hfden_dvd : f.denom ∣ Bq := RatFunc.denom_div_dvd Aq Bq
    exact (hcop_rat.of_isCoprime_of_dvd_right hfden_dvd).dvd_of_dvd_mul_right hmul
  obtain ⟨Q, hQ⟩ := int_dvd_of_map_rat_dvd hP hdvd_Pq
  have hdivZ : (P.eval (1 : ℤ)) ∣ (A.eval (1 : ℤ)) := by
    have hev := congrArg (Polynomial.eval (1 : ℤ)) hQ
    rw [Polynomial.eval_mul] at hev
    exact ⟨Q.eval 1, hev⟩
  have hMdiv : ((P.eval (1 : ℤ)).natAbs : ℤ) ∣ A.eval (1 : ℤ) :=
    Int.natAbs_dvd.mpr hdivZ
  have heq_rat : ((Polynomial.eval (1 : ℤ) A : ℤ) : ℚ) / ((Polynomial.eval (1 : ℤ) B : ℤ) : ℚ) =
      ((if 0 ≤ B.eval (1 : ℤ) then A.eval (1 : ℤ) else -A.eval (1 : ℤ) : ℤ) : ℚ) /
        ((B.eval (1 : ℤ)).natAbs : ℚ) := by
    split_ifs with hb
    · have hZ : ((B.eval (1 : ℤ)).natAbs : ℤ) = B.eval (1 : ℤ) := Int.natAbs_of_nonneg hb
      rw [← Int.cast_natCast (B.eval (1 : ℤ)).natAbs, hZ]
    · have hb' : B.eval (1 : ℤ) < 0 := not_le.mp hb
      have hZ : ((B.eval (1 : ℤ)).natAbs : ℤ) = -B.eval (1 : ℤ) :=
        Int.ofNat_natAbs_of_nonpos hb'.le
      rw [← Int.cast_natCast (B.eval (1 : ℤ)).natAbs, hZ]
      push_cast
      ring
  have hdvd_signed : ((P.eval (1 : ℤ)).natAbs : ℤ) ∣
      (if 0 ≤ B.eval (1 : ℤ) then A.eval (1 : ℤ) else -A.eval (1 : ℤ)) := by
    split_ifs
    · exact hMdiv
    · exact dvd_neg.mpr hMdiv
  have hbabs_ne : (B.eval (1 : ℤ)).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hB_eval
  have hres := Rat.isModIntegral_and_dvd_num_of_eq_div hbabs_ne hcop_eval heq_rat
  rw [Rat.qModEq_iff, sub_zero]
  exact ⟨hres.1, hres.2 hdvd_signed⟩

/-- Specialization of `rat_qModEq_of_poly_qModEq` to `P = Polynomial.cyclotomic p ℤ ^ 2` for a
prime `p` (`P.eval 1 = p ^ 2`). -/
theorem qModEq_cyclotomic_prime_sq_eval_one {p : ℕ} (hp : p.Prime) {A B : Polynomial ℤ}
    (hB : B ≠ 0) (hB_eval : B.eval 1 ≠ 0)
    (hcop_rat : IsCoprime (Polynomial.cyclotomic p ℚ) (B.map (Int.castRingHom ℚ)))
    (hcop_eval : (B.eval 1).natAbs.Coprime p)
    (hq : RatFunc.QModEq (Polynomial.cyclotomic p ℚ ^ 2)
      (algebraMap (Polynomial ℚ) (RatFunc ℚ) (A.map (Int.castRingHom ℚ)) /
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (B.map (Int.castRingHom ℚ))) 0) :
    Rat.QModEq (p ^ 2)
      (((Polynomial.eval (1 : ℤ) A : ℤ) : ℚ) / ((Polynomial.eval (1 : ℤ) B : ℤ) : ℚ)) 0 := by
  have hmonic : (Polynomial.cyclotomic p ℤ ^ 2).Monic := (Polynomial.cyclotomic.monic p ℤ).pow 2
  have heval1 : (Polynomial.cyclotomic p ℤ ^ 2).eval (1 : ℤ) = (p ^ 2 : ℤ) := by
    have : Fact p.Prime := ⟨hp⟩
    rw [Polynomial.eval_pow, Polynomial.cyclotomic_prime, eval_finset_sum]
    simp
  have hMabs : ((Polynomial.cyclotomic p ℤ ^ 2).eval (1 : ℤ)).natAbs = p ^ 2 := by
    rw [heval1]
    norm_cast
  have hmapP : (Polynomial.cyclotomic p ℤ ^ 2).map (Int.castRingHom ℚ) =
      Polynomial.cyclotomic p ℚ ^ 2 := by
    rw [Polynomial.map_pow, Polynomial.map_cyclotomic_int]
  have hcop_rat' : IsCoprime ((Polynomial.cyclotomic p ℤ ^ 2).map (Int.castRingHom ℚ))
      (B.map (Int.castRingHom ℚ)) := by
    rw [hmapP]
    exact hcop_rat.pow_left
  have hcop_eval' :
      (B.eval (1 : ℤ)).natAbs.Coprime ((Polynomial.cyclotomic p ℤ ^ 2).eval (1 : ℤ)).natAbs := by
    rw [hMabs]
    exact hcop_eval.pow_right 2
  rw [← hmapP] at hq
  have hres := rat_qModEq_of_poly_qModEq hmonic hB hB_eval hcop_rat' hcop_eval' hq
  rwa [hMabs] at hres

end EvalOneBridge

/-! ### Unified sum relation between $q$-supercongruence series -/

section SumRelation

/-- Per-term identity relating `(q^{d+r}; q^d)_k (q^{r-d}; q^d)_k` to `(q^r; q^d)_k`, rearranged
without denominators for all $k \ge 0$ when `q ≠ 0`, `1 - q ≠ 0`, `1 - q^r ≠ 0`, and
`1 - q^{dj+r} ≠ 0` for all `j : ℕ`. -/
theorem qPochhammer_pair_rel {K : Type*} [Field K] {q : K} (hq0 : q ≠ 0) (hq1 : 1 - q ≠ 0)
    (d r : ℕ) (hdr : r < d)
    (hqr : 1 - q ^ r ≠ 0) (hqdr : ∀ j : ℕ, 1 - q ^ ((d * j + r : ℕ) : ℤ) ≠ 0) (k : ℕ) :
    TauCeti.qPochhammer (q ^ ((d + r : ℕ) : ℤ)) (q ^ (d : ℤ)) k *
        TauCeti.qPochhammer (q ^ ((r : ℤ) - (d : ℤ))) (q ^ (d : ℤ)) k =
      (QAnalogue.qInt q d / QAnalogue.qInt q r) *
          TauCeti.qPochhammer (q ^ (r : ℤ)) (q ^ (d : ℤ)) k *
          TauCeti.qPochhammer (q ^ ((r : ℤ) - (d : ℤ))) (q ^ (d : ℤ)) k -
        q ^ r * (QAnalogue.qInt q (d - r) / QAnalogue.qInt q r) *
          TauCeti.qPochhammer (q ^ (r : ℤ)) (q ^ (d : ℤ)) k ^ 2 := by
  have hqr_int : QAnalogue.qInt q r ≠ 0 := by
    intro h0
    have := QAnalogue.one_sub_mul_qInt q r
    rw [h0, mul_zero] at this
    exact hqr this.symm
  have h_qd : q ^ (d : ℤ) = q ^ d := zpow_natCast q d
  have h_qr : q ^ (r : ℤ) = q ^ r := zpow_natCast q r
  have h_qdr : q ^ ((d + r : ℕ) : ℤ) = q ^ (d + r) := zpow_natCast q (d + r)
  have hqdr_nat : ∀ j : ℕ, 1 - q ^ (d * j + r) ≠ 0 := fun j ↦ by
    simpa only [zpow_natCast] using hqdr j
  rcases k with _ | k
  · simp only [TauCeti.qPochhammer_zero, mul_one, one_pow]
    have hqint_id : QAnalogue.qInt q d - q ^ r * QAnalogue.qInt q (d - r) =
        QAnalogue.qInt q r := by
      apply mul_left_cancel₀ hq1
      rw [mul_sub, QAnalogue.one_sub_mul_qInt, mul_left_comm, QAnalogue.one_sub_mul_qInt,
        QAnalogue.one_sub_mul_qInt]
      have hpow : q ^ r * q ^ (d - r) = q ^ d := by
        rw [← pow_add, Nat.add_sub_cancel' hdr.le]
      linear_combination hpow
    field_simp [hqr_int]
    linear_combination -hqint_id
  · have hshift1 : TauCeti.qPochhammer (q ^ (d + r)) (q ^ d) (k + 1) * (1 - q ^ r) =
        TauCeti.qPochhammer (q ^ r) (q ^ d) (k + 1) * (1 - q ^ (d * (k + 1) + r)) := by
      have hL : (1 - q ^ r) * TauCeti.qPochhammer (q ^ (d + r)) (q ^ d) (k + 1) =
          TauCeti.qPochhammer (q ^ r) (q ^ d) (k + 2) := by
        rw [TauCeti.qPochhammer_succ_left (q ^ r) (q ^ d) (k + 1), pow_add,
          mul_comm (q ^ d) (q ^ r)]
      have hR : TauCeti.qPochhammer (q ^ r) (q ^ d) (k + 2) =
          TauCeti.qPochhammer (q ^ r) (q ^ d) (k + 1) * (1 - q ^ (d * (k + 1) + r)) := by
        rw [TauCeti.qPochhammer_succ, ← pow_mul, ← pow_add, add_comm r (d * (k + 1))]
      rw [mul_comm _ (1 - q ^ r), hL, hR]
    have hshift2 : TauCeti.qPochhammer (q ^ ((r : ℤ) - (d : ℤ))) (q ^ d) (k + 1) *
        (1 - q ^ (d * k + r)) =
        (1 - q ^ ((r : ℤ) - (d : ℤ))) * TauCeti.qPochhammer (q ^ r) (q ^ d) (k + 1) := by
      have hL : TauCeti.qPochhammer (q ^ ((r : ℤ) - (d : ℤ))) (q ^ d) (k + 1) =
          (1 - q ^ ((r : ℤ) - (d : ℤ))) * TauCeti.qPochhammer (q ^ r) (q ^ d) k := by
        rw [TauCeti.qPochhammer_succ_left]
        have hmul : q ^ ((r : ℤ) - (d : ℤ)) * q ^ d = q ^ r := by
          rw [← zpow_natCast q d, ← zpow_add₀ hq0, sub_add_cancel, zpow_natCast]
        rw [hmul]
      have hR : TauCeti.qPochhammer (q ^ r) (q ^ d) k * (1 - q ^ (d * k + r)) =
          TauCeti.qPochhammer (q ^ r) (q ^ d) (k + 1) := by
        rw [TauCeti.qPochhammer_succ, ← pow_mul, ← pow_add, add_comm r (d * k)]
      rw [hL, mul_assoc, hR]
    have hneg_fac : q ^ d * (1 - q ^ ((r : ℤ) - (d : ℤ))) = q ^ d - q ^ r := by
      rw [mul_sub, mul_one, ← zpow_natCast q d, ← zpow_add₀ hq0, add_sub_cancel, h_qr]
    have hdiff_fac : q ^ d - q ^ (d * (k + 1) + r) = q ^ d * (1 - q ^ (d * k + r)) := by
      have hp1 : d * (k + 1) + r = d + (d * k + r) := by ring
      rw [hp1, pow_add]
      ring
    have h_qdr' : 1 - q ^ (d * k + r) ≠ 0 := hqdr_nat k
    have hS1 : TauCeti.qPochhammer (q ^ (d + r)) (q ^ d) (k + 1) =
        TauCeti.qPochhammer (q ^ r) (q ^ d) (k + 1) * (1 - q ^ (d * (k + 1) + r)) /
          (1 - q ^ r) :=
      eq_div_of_mul_eq hqr hshift1
    have hS2 : TauCeti.qPochhammer (q ^ ((r : ℤ) - (d : ℤ))) (q ^ d) (k + 1) =
        (1 - q ^ ((r : ℤ) - (d : ℤ))) * TauCeti.qPochhammer (q ^ r) (q ^ d) (k + 1) /
          (1 - q ^ (d * k + r)) :=
      eq_div_of_mul_eq h_qdr' hshift2
    rw [h_qd, h_qr, h_qdr, hS1, hS2]
    have hq_d_ratio : QAnalogue.qInt q d / QAnalogue.qInt q r = (1 - q ^ d) / (1 - q ^ r) := by
      rw [div_eq_div_iff hqr_int hqr]
      apply mul_left_cancel₀ hq1
      linear_combination (1 - q ^ r) * QAnalogue.one_sub_mul_qInt q d -
        (1 - q ^ d) * QAnalogue.one_sub_mul_qInt q r
    have hq_dr_ratio : QAnalogue.qInt q (d - r) / QAnalogue.qInt q r =
        (1 - q ^ (d - r)) / (1 - q ^ r) := by
      rw [div_eq_div_iff hqr_int hqr]
      apply mul_left_cancel₀ hq1
      linear_combination (1 - q ^ r) * QAnalogue.one_sub_mul_qInt q (d - r) -
        (1 - q ^ (d - r)) * QAnalogue.one_sub_mul_qInt q r
    have hpow_dr : q ^ r * q ^ (d - r) = q ^ d := by
      rw [← pow_add, Nat.add_sub_cancel' hdr.le]
    have hnum_id : (1 - q ^ (d * (k + 1) + r)) * (1 - q ^ ((r : ℤ) - (d : ℤ))) =
        (1 - q ^ d) * (1 - q ^ ((r : ℤ) - (d : ℤ))) -
          q ^ r * (1 - q ^ (d - r)) * (1 - q ^ (d * k + r)) := by
      calc
        (1 - q ^ (d * (k + 1) + r)) * (1 - q ^ ((r : ℤ) - (d : ℤ)))
            = (1 - q ^ d) * (1 - q ^ ((r : ℤ) - (d : ℤ))) +
                (q ^ d - q ^ (d * (k + 1) + r)) * (1 - q ^ ((r : ℤ) - (d : ℤ))) := by ring
        _ = (1 - q ^ d) * (1 - q ^ ((r : ℤ) - (d : ℤ))) +
              (q ^ d * (1 - q ^ ((r : ℤ) - (d : ℤ)))) * (1 - q ^ (d * k + r)) := by
            rw [hdiff_fac]; ring
        _ = (1 - q ^ d) * (1 - q ^ ((r : ℤ) - (d : ℤ))) -
              q ^ r * (1 - q ^ (d - r)) * (1 - q ^ (d * k + r)) := by
            rw [hneg_fac]; linear_combination -hpow_dr * (1 - q ^ (d * k + r))
    rw [hq_d_ratio, hq_dr_ratio]
    field_simp [hqr, h_qdr']
    linear_combination (TauCeti.qPochhammer (q ^ r) (q ^ d) (k + 1)) ^ 2 * hnum_id

/-- Unified finite-sum identity expressing the `(q^{d+r}; q^d)_k^{d-r} (q^r; q^d)_k^{r-1}
(q^{r-d}; q^d)_k` sum as a linear combination of the `(q^{d+r}; q^d)_k^{d-r-1} (q^r; q^d)_k^r
(q^{r-d}; q^d)_k` and `(q^{d+r}; q^d)_k^{d-r-1} (q^r; q^d)_k^{r+1}` sums. -/
theorem sum_lemma1_thm3_thm4_rel {K : Type*} [Field K] {q : K} (hq0 : q ≠ 0) (hq1 : 1 - q ≠ 0)
    (d r n : ℕ) (hdr : r < d) (hr0 : 0 < r)
    (hqr : 1 - q ^ r ≠ 0) (hqdr : ∀ j : ℕ, 1 - q ^ ((d * j + r : ℕ) : ℤ) ≠ 0) :
    ∑ k ∈ Finset.range n,
        (TauCeti.qPochhammer (q ^ ((d + r : ℕ) : ℤ)) (q ^ (d : ℤ)) k ^ (d - r) *
          TauCeti.qPochhammer (q ^ (r : ℤ)) (q ^ (d : ℤ)) k ^ (r - 1) *
          TauCeti.qPochhammer (q ^ ((r : ℤ) - (d : ℤ))) (q ^ (d : ℤ)) k *
          (q ^ (d : ℤ)) ^ k) /
          TauCeti.qPochhammer (q ^ (d : ℤ)) (q ^ (d : ℤ)) k ^ d =
      (QAnalogue.qInt q d / QAnalogue.qInt q r) *
          ∑ k ∈ Finset.range n,
            (TauCeti.qPochhammer (q ^ ((d + r : ℕ) : ℤ)) (q ^ (d : ℤ)) k ^ (d - r - 1) *
              TauCeti.qPochhammer (q ^ (r : ℤ)) (q ^ (d : ℤ)) k ^ r *
              TauCeti.qPochhammer (q ^ ((r : ℤ) - (d : ℤ))) (q ^ (d : ℤ)) k *
              (q ^ (d : ℤ)) ^ k) /
              TauCeti.qPochhammer (q ^ (d : ℤ)) (q ^ (d : ℤ)) k ^ d -
        q ^ r * (QAnalogue.qInt q (d - r) / QAnalogue.qInt q r) *
          ∑ k ∈ Finset.range n,
            (TauCeti.qPochhammer (q ^ ((d + r : ℕ) : ℤ)) (q ^ (d : ℤ)) k ^ (d - r - 1) *
              TauCeti.qPochhammer (q ^ (r : ℤ)) (q ^ (d : ℤ)) k ^ (r + 1) *
              (q ^ (d : ℤ)) ^ k) /
              TauCeti.qPochhammer (q ^ (d : ℤ)) (q ^ (d : ℤ)) k ^ d := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hrel := qPochhammer_pair_rel hq0 hq1 d r hdr hqr hqdr k
  set A := TauCeti.qPochhammer (q ^ ((d + r : ℕ) : ℤ)) (q ^ (d : ℤ)) k
  set B := TauCeti.qPochhammer (q ^ (r : ℤ)) (q ^ (d : ℤ)) k
  set C := TauCeti.qPochhammer (q ^ ((r : ℤ) - (d : ℤ))) (q ^ (d : ℤ)) k
  set D := TauCeti.qPochhammer (q ^ (d : ℤ)) (q ^ (d : ℤ)) k ^ d
  have hdmr : A ^ (d - r) = A ^ (d - r - 1) * A := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.sub_pos_of_lt hdr)]
  have hBr : B ^ r = B ^ (r - 1) * B := by
    rw [← pow_succ, Nat.sub_add_cancel hr0]
  have hBr1 : B ^ (r + 1) = B ^ (r - 1) * B ^ 2 := by
    rw [← pow_add, show r - 1 + 2 = r + 1 by omega]
  rw [hdmr, hBr, hBr1]
  have hfac := congrArg (fun t ↦ A ^ (d - r - 1) * B ^ (r - 1) * (q ^ (d : ℤ)) ^ k / D * t) hrel
  linear_combination hfac

end SumRelation

end Papers.arxiv_2304_00960

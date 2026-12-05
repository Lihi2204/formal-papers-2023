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

public import Papers.arxiv_2304_00960.Lemma1
public import Papers.arxiv_2304_00960.Theorem3
public import Papers.arxiv_2304_00960.GuoLemmas

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Congruence `(2.11)`, Theorem 4.1, Companion `(1.4)`, Theorem 1.1, and Wang--Li--Tang

Formalization of Sections 1, 2, and 4 of He and Wang (`arXiv:2304.00960`), *Two curious
$q$-supercongruences and their extensions*.

## Main declarations

* `Papers.arxiv_2304_00960.cong_two_five`: vanishing modulo $\Phi_n(q)^2$ for $d = 3$ and
  $n \ge 5$ with $n \equiv -1 \pmod 3$.
* `Papers.arxiv_2304_00960.theorem_four`, `theorem_four_d_eq_two`,
  `theorem_four_d_eq_three`, `theorem_four_all`: Theorem 4.1 for $d \ge 3 + r$, the
  $d \in \{2, 3\}, r = 1$ companion cases, and the unified disjunction.
* `Papers.arxiv_2304_00960.eq_odd`: companion congruence `(1.4)` for odd $d \ge 3$ unifying
  $d = 3$ and odd $d \ge 5$.
* `Papers.arxiv_2304_00960.theorem_two`: Theorem 1.1 for even $d \ge 4$ and $n \ge 2d - 1$.
* `Papers.arxiv_2304_00960.theorem_wang_li_tang`: Theorem 1.3 modulo $[n]_q^2$ proved by
  cyclotomic splitting over divisors $1 < m \mid n$.

## Source correspondence

* `main.tex`:
  - `(1.4)` (`\eqref{odd}`, `main.tex:125-129`): `eq_odd`.
  - Theorem 1.1 (, `(1.6)` / `\eqref{eq:conjecture 5.2}`, `main.tex:142-149`):
    `theorem_two`.
  - Theorem 1.3 (, `main.tex:166-172`) and `(2.14)` (`\eqref{n}`,
    `main.tex:323-325`): `theorem_wang_li_tang`.
  - `(2.11)` (`\eqref{33}`, `main.tex:301-303`) and `(2.13)` (`\eqref{232}`, `main.tex:314-319`):
    `cong_two_five`.
  - Theorem 4.1 (, `(4.1)`, `main.tex:388-395`): `theorem_four`,
    `theorem_four_d_eq_two`, `theorem_four_d_eq_three`, `theorem_four_all`.

## Formalization notes

* Proof of Theorem 1.3 (`main.tex:324`): when reducing modulo $\Phi_m(q)^2$ for proper divisors
  $1 < m \mid n$, `main.tex:324` factors $\Phi_m(q)^2$ out of $(q^d; q^d)_{n-1}^d / (1-q)^{dn-d}$
  without explicitly checking that summand denominators $(q^d; q^d)_k^d$ introduce no
  $\Phi_m(q)$-poles when $k \ge m$; `theorem_wang_li_tang` supplies this denominator-coprimality
  verification via $\gcd(d, m) = 1$ (see `README.md` `## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2304_00960

open PaperLib

/-! ### Shared arithmetic, $q$-integer, and denominator-coprimality helpers -/

section Helpers

private lemma modeq_div_mul_add {d r n : ℕ} (hmod : (n : ℤ) ≡ -(r : ℤ) [ZMOD d]) :
    d * ((n + r) / d) = n + r :=
  Nat.mul_div_cancel' <| Int.natCast_dvd_natCast.mp <| by
    simpa [sub_neg_eq_add] using Int.modEq_iff_dvd.mp hmod.symm

private lemma coprime_of_neg_modeq {d r n : ℕ} (hcop : d.Coprime r)
    (hmod : (n : ℤ) ≡ -(r : ℤ) [ZMOD d]) : d.Coprime n :=
  Nat.coprime_of_dvd fun _ hp hpd hpn ↦ hp.not_dvd_one <| hcop ▸ Nat.dvd_gcd hpd
    ((Nat.dvd_add_right hpn).mp (hpd.trans ⟨(n + r) / d, (modeq_div_mul_add hmod).symm⟩))

private lemma q_zpow_add (a b : ℤ) :
    (RatFunc.X : RatFunc ℚ) ^ a * (RatFunc.X : RatFunc ℚ) ^ b =
      (RatFunc.X : RatFunc ℚ) ^ (a + b) :=
  (zpow_add₀ RatFunc.X_ne_zero a b).symm

private lemma q_zpow_pow (a : ℤ) (k : ℕ) :
    ((RatFunc.X : RatFunc ℚ) ^ a) ^ k = (RatFunc.X : RatFunc ℚ) ^ (a * (k : ℤ)) := by
  rw [← zpow_natCast ((RatFunc.X : RatFunc ℚ) ^ a) k, ← zpow_mul]

private lemma neg_one_pow_eq_of_mod_two {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : RatFunc ℚ) ^ a = (-1 : RatFunc ℚ) ^ b := by
  rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, pow_add, pow_add, pow_mul, pow_mul, h]
  norm_num

private lemma isQLocalAt_one_sub_X_zpow (n : ℕ) (z : ℤ) :
    RatFunc.IsQLocalAt (Polynomial.cyclotomic n ℚ) (1 - (RatFunc.X : RatFunc ℚ) ^ z) :=
  (RatFunc.isQLocalAt_one _).sub
    (RatFunc.isQLocalAt_iff_isCoprime_denom.mpr (isCoprime_cyclotomic_X_zpow n z).2.symm)

private lemma qInt_ratFunc_X_eq_algebraMap (m : ℕ) :
    QAnalogue.qInt (RatFunc.X : RatFunc ℚ) m =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (QAnalogue.polyQInt ℚ m) := by
  rw [QAnalogue.qInt_def, QAnalogue.polyQInt_def, QAnalogue.qInt_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_pow, RatFunc.algebraMap_X]

private lemma qInt_ratFunc_X_div_eq {a b : ℕ} (hb : 0 < b) :
    QAnalogue.qInt (RatFunc.X : RatFunc ℚ) a / QAnalogue.qInt (RatFunc.X : RatFunc ℚ) b =
      (1 - (RatFunc.X : RatFunc ℚ) ^ a) / (1 - (RatFunc.X : RatFunc ℚ) ^ b) := by
  have h1q : 1 - (RatFunc.X : RatFunc ℚ) ≠ 0 := by
    simpa only [zpow_one] using one_sub_ratFunc_X_zpow_ne_zero one_ne_zero
  have hqb : 1 - (RatFunc.X : RatFunc ℚ) ^ b ≠ 0 := by
    simpa only [zpow_natCast] using
      one_sub_ratFunc_X_zpow_ne_zero (Int.natCast_ne_zero.mpr hb.ne')
  have hqint_b : QAnalogue.qInt (RatFunc.X : RatFunc ℚ) b ≠ 0 := fun h0 ↦
    hqb ((QAnalogue.one_sub_mul_qInt (RatFunc.X : RatFunc ℚ) b).symm.trans (by rw [h0, mul_zero]))
  rw [div_eq_div_iff hqint_b hqb]
  apply mul_left_cancel₀ h1q
  have hqa := QAnalogue.one_sub_mul_qInt (RatFunc.X : RatFunc ℚ) a
  have hqb' := QAnalogue.one_sub_mul_qInt (RatFunc.X : RatFunc ℚ) b
  linear_combination (1 - (RatFunc.X : RatFunc ℚ) ^ b) * hqa -
    (1 - (RatFunc.X : RatFunc ℚ) ^ a) * hqb'

private lemma isCoprime_qInt_div_denom {n a b : ℕ} (hnb : ¬ n ∣ b) :
    IsCoprime (Polynomial.cyclotomic n ℚ)
      (QAnalogue.qInt (RatFunc.X : RatFunc ℚ) a /
        QAnalogue.qInt (RatFunc.X : RatFunc ℚ) b).denom := by
  rw [qInt_ratFunc_X_eq_algebraMap a, qInt_ratFunc_X_eq_algebraMap b]
  exact (isCoprime_cyclotomic_polyQInt hnb).of_isCoprime_of_dvd_right (RatFunc.denom_div_dvd _ _)

end Helpers

/-! ### Congruence `(2.11)`, Theorem 4.1, Companion `(1.4)`, and Theorem 1.1 -/

section TheoremFourAndTwo

/-- For $n \ge 5$ with $n \equiv -1 \pmod 3$,
$\sum_{k=0}^{n-1} \frac{(q^4, q, q^{-2}; q^3)_k q^{3k}}{(q^3; q^3)_k^3}
\equiv 0 \pmod{\Phi_n(q)^2}$. -/
theorem cong_two_five {n : ℕ} (hn : 5 ≤ n) (hmod : (n : ℤ) ≡ -(1 : ℤ) [ZMOD 3]) :
    RatFunc.QModEq (Polynomial.cyclotomic n ℚ ^ 2)
      (∑ k ∈ Finset.range n,
        (TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (4 : ℤ))
            ((RatFunc.X : RatFunc ℚ) ^ (3 : ℤ)) k *
          TauCeti.qPochhammer (RatFunc.X : RatFunc ℚ)
            ((RatFunc.X : RatFunc ℚ) ^ (3 : ℤ)) k *
          TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (-2 : ℤ))
            ((RatFunc.X : RatFunc ℚ) ^ (3 : ℤ)) k *
          ((RatFunc.X : RatFunc ℚ) ^ (3 : ℤ)) ^ k) /
        TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (3 : ℤ))
          ((RatFunc.X : RatFunc ℚ) ^ (3 : ℤ)) k ^ 3)
      0 := by
  let q : RatFunc ℚ := RatFunc.X
  have h1q_ne : 1 - q ≠ 0 := by
    simpa only [zpow_one] using one_sub_ratFunc_X_zpow_ne_zero one_ne_zero
  have hrel := sum_lemma1_thm3_thm4_rel (K := RatFunc ℚ) (q := q) RatFunc.X_ne_zero h1q_ne
    3 1 n (by decide) (by decide) (by simpa using h1q_ne)
    (fun j ↦ one_sub_ratFunc_X_zpow_ne_zero (z := ((3 * j + 1 : ℕ) : ℤ)) (by omega))
  have hq2 : QAnalogue.qInt q 2 = 1 + q := by
    rw [QAnalogue.qInt_succ, QAnalogue.qInt_succ, QAnalogue.qInt_zero, zero_add, pow_zero,
      pow_one]
  simp only [Nat.reduceAdd, Nat.reduceSub, pow_one, pow_zero, mul_one,
    hq2, QAnalogue.qInt_one_right, div_one, Nat.cast_ofNat, Nat.cast_one] at hrel
  rw [show (1 : ℤ) - 3 = -2 by norm_num, zpow_one] at hrel
  have hq_loc : RatFunc.IsQLocalAt (Polynomial.cyclotomic n ℚ ^ 2) (q * (1 + q)) :=
    (RatFunc.isQLocalAt_X _).mul ((RatFunc.isQLocalAt_one _).add (RatFunc.isQLocalAt_X _))
  have hthm1 := theorem_one (d := 3) (n := n) (le_refl 3) ⟨1, rfl⟩ (by omega) hmod
  simp only [Nat.reduceAdd, Nat.reduceSub, pow_one, Nat.cast_ofNat,
    show (2 : ℤ) * 3 = 6 by norm_num] at hthm1
  have hsum_mod := (guo_odd_d3 hn hmod).add (hthm1.mul_left hq_loc)
  set E : ℤ := ((3 : ℤ) * (3 + n) * (n + 1) - ((n + 1 : ℕ) : ℤ) ^ 2) / 6
  have hpow_q : q * q ^ (E - 2) = q ^ (E - 1) := by
    dsimp only [q]
    rw [show E - 1 = 1 + (E - 2) by ring, zpow_add₀ RatFunc.X_ne_zero, zpow_one]
  have hfac : (1 + q) * (1 - q) ^ 2 = (1 - q) * (1 - q ^ (2 : ℤ)) := by rw [zpow_two]; ring
  have hrhs_zero :
      (1 - q) * (1 - q ^ (2 : ℤ)) *
          TauCeti.qPochhammer (q ^ (3 : ℤ)) (q ^ (3 : ℤ)) (n - 1 - (n + 1) / 3) *
          q ^ (E - 1) / (-TauCeti.qPochhammer (q ^ (3 : ℤ)) (q ^ (3 : ℤ)) ((n + 1) / 3) ^ 2) +
        q * (1 + q) * ((1 - q) ^ 2 *
          TauCeti.qPochhammer (q ^ (3 : ℤ)) (q ^ (3 : ℤ)) (n - 1 - (n + 1) / 3) * q ^ (E - 2) /
          TauCeti.qPochhammer (q ^ (3 : ℤ)) (q ^ (3 : ℤ)) ((n + 1) / 3) ^ 2) = 0 := by
    rw [div_neg]
    set P := TauCeti.qPochhammer (q ^ (3 : ℤ)) (q ^ (3 : ℤ)) (n - 1 - (n + 1) / 3)
    set D := TauCeti.qPochhammer (q ^ (3 : ℤ)) (q ^ (3 : ℤ)) ((n + 1) / 3) ^ 2
    linear_combination (P / D) * (q * q ^ (E - 2) * hfac + (1 - q) * (1 - q ^ (2 : ℤ)) * hpow_q)
  have hcop3 : IsCoprime (Polynomial.cyclotomic n ℚ ^ 2) (QAnalogue.polyQInt ℚ 3) :=
    (isCoprime_cyclotomic_polyQInt fun h ↦ by
      have := Nat.le_of_dvd (by decide) h; omega).pow_left
  have hq3_cop := isCoprime_num_denom_div one_ne_zero hcop3 isCoprime_one_right
    (show QAnalogue.qInt q 3 = algebraMap (Polynomial ℚ) (RatFunc ℚ) (QAnalogue.polyQInt ℚ 3) /
        algebraMap (Polynomial ℚ) (RatFunc ℚ) 1 by
      rw [map_one, div_one]; exact qInt_ratFunc_X_eq_algebraMap 3)
  dsimp only [q] at hrel hq3_cop
  exact qModEq_cancel_left hq3_cop.1
    ((hsum_mod.congr (add_eq_of_eq_sub hrel) hrhs_zero).congr rfl
      (mul_zero (QAnalogue.qInt RatFunc.X 3)).symm)

/-- For positive integers $d, r$ with $d \ge 3 + r$ and $\gcd(d, r) = 1$, and any integer
$n \ge 2d - r$ with $n \equiv -r \pmod d$,
$\sum_{k=0}^{n-1} \frac{(q^{d+r}; q^d)_k^{d-r} (q^r; q^d)_k^{r-1} (q^{r-d}; q^d)_k q^{dk}}
{(q^d; q^d)_k^d} \equiv \frac{(1-q^r)^r (1-q^{d-r}) (q^d; q^d)_{n-1-(n+r)/d}}
{-(-1)^{n-1-(n+r)/d} (q^d; q^d)_{(n+r)/d}^{d-1}} q^{A(d,n,r)} \pmod{\Phi_n(q)^2}$. -/
theorem theorem_four {d r n : ℕ} (hr : 1 ≤ r) (hdr : 3 + r ≤ d) (hcop : d.Coprime r)
    (hn_mod : (n : ℤ) ≡ -(r : ℤ) [ZMOD d]) (hn_ge : 2 * d - r ≤ n) :
    RatFunc.QModEq (Polynomial.cyclotomic n ℚ ^ 2)
      (∑ k ∈ Finset.range n,
        (TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ ((d + r : ℕ) : ℤ))
            ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k ^ (d - r) *
          TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (r : ℤ))
            ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k ^ (r - 1) *
          TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ ((r : ℤ) - (d : ℤ)))
            ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k *
          ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) ^ k) /
        TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ))
          ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k ^ d)
      ((1 - (RatFunc.X : RatFunc ℚ) ^ (r : ℤ)) ^ r *
        (1 - (RatFunc.X : RatFunc ℚ) ^ ((d - r : ℕ) : ℤ)) *
        TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ))
          ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) (n - 1 - (n + r) / d) *
        (RatFunc.X : RatFunc ℚ) ^ (expA d n r) /
        (-(-1 : RatFunc ℚ) ^ (n - 1 - (n + r) / d) *
          TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ))
            ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) ((n + r) / d) ^ (d - 1))) := by
  let q : RatFunc ℚ := RatFunc.X
  have h1q_ne : 1 - q ≠ 0 := by
    simpa only [zpow_one] using one_sub_ratFunc_X_zpow_ne_zero one_ne_zero
  have hqr_ne : 1 - q ^ r ≠ 0 := by
    simpa only [zpow_natCast] using one_sub_ratFunc_X_zpow_ne_zero (by omega : (r : ℤ) ≠ 0)
  have hrel := sum_lemma1_thm3_thm4_rel (K := RatFunc ℚ) (q := q) RatFunc.X_ne_zero h1q_ne
    d r n (by omega) hr hqr_ne
    (fun j ↦ one_sub_ratFunc_X_zpow_ne_zero (z := ((d * j + r : ℕ) : ℤ)) (by omega))
  have hlem1 := lemma_one hr hdr hcop hn_mod hn_ge
  have hthm3 := theorem_three hr (by omega : r < d) hcop (by omega : 1 < n) hn_mod
  have hnr : ¬ n ∣ r := fun h ↦ by have := Nat.le_of_dvd hr h; omega
  have hc1_loc : RatFunc.IsQLocalAt (Polynomial.cyclotomic n ℚ ^ 2)
      (QAnalogue.qInt q d / QAnalogue.qInt q r) :=
    RatFunc.isQLocalAt_iff_isCoprime_denom.mpr (isCoprime_qInt_div_denom hnr).pow_left.symm
  have hc2_loc : RatFunc.IsQLocalAt (Polynomial.cyclotomic n ℚ ^ 2)
      (q ^ r * (QAnalogue.qInt q (d - r) / QAnalogue.qInt q r)) :=
    ((RatFunc.isQLocalAt_X _).pow r).mul
      (RatFunc.isQLocalAt_iff_isCoprime_denom.mpr (isCoprime_qInt_div_denom hnr).pow_left.symm)
  have hcomb := (hlem1.mul_left hc1_loc).sub (hthm3.mul_left hc2_loc)
  have hrhs_eq :
      (QAnalogue.qInt q d / QAnalogue.qInt q r) * 0 -
        q ^ r * (QAnalogue.qInt q (d - r) / QAnalogue.qInt q r) *
          ((1 - q ^ (r : ℤ)) ^ (r + 1) *
            TauCeti.qPochhammer (q ^ (d : ℤ)) (q ^ (d : ℤ)) (n - 1 - (n + r) / d) *
            q ^ (expA d n r - r) /
            ((-1 : RatFunc ℚ) ^ (n - 1 - (n + r) / d) *
              TauCeti.qPochhammer (q ^ (d : ℤ)) (q ^ (d : ℤ)) ((n + r) / d) ^ (d - 1))) =
      (1 - q ^ (r : ℤ)) ^ r * (1 - q ^ ((d - r : ℕ) : ℤ)) *
        TauCeti.qPochhammer (q ^ (d : ℤ)) (q ^ (d : ℤ)) (n - 1 - (n + r) / d) *
        q ^ expA d n r /
        (-(-1 : RatFunc ℚ) ^ (n - 1 - (n + r) / d) *
          TauCeti.qPochhammer (q ^ (d : ℤ)) (q ^ (d : ℤ)) ((n + r) / d) ^ (d - 1)) := by
    have hqr_z : 1 - q ^ (r : ℤ) ≠ 0 := by simpa only [zpow_natCast] using hqr_ne
    have hq_exp : q ^ (r : ℤ) * q ^ (expA d n r - r) = q ^ expA d n r := by
      dsimp only [q]; rw [q_zpow_add, add_sub_cancel]
    rw [mul_zero, zero_sub, qInt_ratFunc_X_div_eq hr, ← zpow_natCast q r,
      ← zpow_natCast q (d - r), mul_div_assoc', ← div_neg, neg_mul]
    congr 1
    field_simp [hqr_z]
    rw [pow_succ (1 - q ^ (r : ℤ)) r]
    linear_combination ((1 - q ^ ((d - r : ℕ) : ℤ)) *
      TauCeti.qPochhammer (q ^ (d : ℤ)) (q ^ (d : ℤ)) (n - 1 - (n + r) / d) *
      ((1 - q ^ (r : ℤ)) ^ r * (1 - q ^ (r : ℤ)))) * hq_exp
  exact hcomb.congr hrel.symm hrhs_eq

/-- For $n \ge 3$ with $n \equiv -1 \pmod 2$,
$\sum_{k=0}^{n-1} \frac{(q^3; q^2)_k (q^{-1}; q^2)_k q^{2k}}{(q^2; q^2)_k^2}
\equiv \frac{(1-q)^2 (q^2; q^2)_{n-1-(n+1)/2}}{-(-1)^{n-1-(n+1)/2} (q^2; q^2)_{(n+1)/2}}
q^{A(2,n,1)} \pmod{\Phi_n(q)^2}$. -/
theorem theorem_four_d_eq_two {n : ℕ} (hn : 3 ≤ n) (hmod : (n : ℤ) ≡ -(1 : ℤ) [ZMOD 2]) :
    RatFunc.QModEq (Polynomial.cyclotomic n ℚ ^ 2)
      (∑ k ∈ Finset.range n,
        (TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (3 : ℤ))
            ((RatFunc.X : RatFunc ℚ) ^ (2 : ℤ)) k *
          TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (-1 : ℤ))
            ((RatFunc.X : RatFunc ℚ) ^ (2 : ℤ)) k * ((RatFunc.X : RatFunc ℚ) ^ (2 : ℤ)) ^ k) /
        TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (2 : ℤ))
          ((RatFunc.X : RatFunc ℚ) ^ (2 : ℤ)) k ^ 2)
      ((1 - (RatFunc.X : RatFunc ℚ)) ^ 2 *
        TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (2 : ℤ))
          ((RatFunc.X : RatFunc ℚ) ^ (2 : ℤ)) (n - 1 - (n + 1) / 2) *
        (RatFunc.X : RatFunc ℚ) ^ (expA 2 n 1) /
        (-(-1 : RatFunc ℚ) ^ (n - 1 - (n + 1) / 2) *
          TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (2 : ℤ))
            ((RatFunc.X : RatFunc ℚ) ^ (2 : ℤ)) ((n + 1) / 2))) := by
  let q : RatFunc ℚ := RatFunc.X; let Q : RatFunc ℚ := q ^ (2 : ℤ)
  let m : ℕ := (n + 1) / 2
  have hm2 : 2 * m = n + 1 := modeq_div_mul_add hmod
  have hm_ge : 2 ≤ m := by omega
  have hsign : (-1 : RatFunc ℚ) ^ (n - 1 - m) = (-1 : RatFunc ℚ) ^ m := by
    conv_rhs => rw [show m = (n - 1 - m) + 2 by omega, pow_add]
    norm_num
  have hsplit : TauCeti.qPochhammer Q Q m =
      TauCeti.qPochhammer Q Q (n - 1 - m) * (1 - q ^ (n - 1)) * (1 - q ^ (n + 1)) := by
    conv_lhs => rw [show m = (n - 1 - m) + 1 + 1 by omega,
      TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ]
    have hp1 : Q * Q ^ (n - 1 - m) = q ^ (n - 1) := by
      dsimp only [Q, q]; rw [q_zpow_pow, q_zpow_add, ← zpow_natCast RatFunc.X (n - 1)]
      congr 1; omega
    have hp2 : Q * Q ^ (n - 1 - m + 1) = q ^ (n + 1) := by
      dsimp only [Q, q]; rw [q_zpow_pow, q_zpow_add, ← zpow_natCast RatFunc.X (n + 1)]
      congr 1; omega
    rw [hp1, hp2]
  have hpoch_nz : TauCeti.qPochhammer Q Q (n - 1 - m) ≠ 0 :=
    qPochhammer_X_zpow_ne_zero fun j _ ↦ (Int.add_pos_of_pos_of_nonneg (by norm_num)
      (mul_nonneg (by norm_num) (Int.natCast_nonneg j))).ne'
  let e : ℕ := (n ^ 2 + 3) / 4
  have he : 1 ≤ e := Nat.div_pos (by nlinarith) (by decide)
  have hexp : expA 2 n 1 = (e : ℤ) + ((n - 1 : ℕ) : ℤ) := by
    have ha := expA_eq_of_add_eq_mul (d := 2) (n := n) (r := 1) (m := m) (by decide) (by omega)
    have htri : (2 : ℤ) * ((m * (m + 1) / 2 : ℕ) : ℤ) = m * (m + 1) := by
      exact_mod_cast Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
    rw [show ((2 : ℕ) : ℤ) * (((2 : ℕ) : ℤ) - 1) = 2 by norm_num, htri] at ha
    have hm2_le : m ≤ m ^ 2 := by nlinarith
    have h4 : n ^ 2 + 3 = 4 * (m ^ 2 - m + 1) := by
      zify [hm2_le]; rw [show (n : ℤ) = 2 * m - 1 by omega]; ring
    have hdiv4 : (e : ℤ) = (m : ℤ) ^ 2 - m + 1 := by
      dsimp only [e]; rw [h4, Nat.mul_div_right _ (by decide)]; zify [hm2_le]
    rw [ha, hdiv4, show ((n - 1 : ℕ) : ℤ) = 2 * m - 2 by omega]; norm_num; ring
  let N : Polynomial ℚ := -Polynomial.X ^ e * (1 - Polynomial.X ^ n) ^ 2
  let D : Polynomial ℚ :=
    -(-1 : Polynomial ℚ) ^ m * (1 - Polynomial.X ^ (n - 1)) * (1 - Polynomial.X ^ (n + 1))
  have hD_ne : D ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (by norm_num))) ?_) ?_
    · exact sub_ne_zero.mpr (Ne.symm fun h ↦ by
        have hd := congrArg Polynomial.natDegree h; simp at hd; omega)
    · exact sub_ne_zero.mpr (Ne.symm fun h ↦ by
        have hd := congrArg Polynomial.natDegree h; simp at hd)
  have hdvd_N : Polynomial.cyclotomic n ℚ ^ 2 ∣ N :=
    dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (by
      simpa only [neg_sub] using (Polynomial.cyclotomic.dvd_X_pow_sub_one n ℚ).neg_right) 2) _
  have hcop_D : IsCoprime (Polynomial.cyclotomic n ℚ ^ 2) D := IsCoprime.pow_left <| by
    have hc1 : IsCoprime (Polynomial.cyclotomic n ℚ) (1 - Polynomial.X ^ (n - 1)) := by
      simpa only [neg_sub] using (isCoprime_cyclotomic_X_pow_sub_one
        (fun h ↦ by have := Nat.le_of_dvd (by omega) h; omega)).neg_right
    have hc2 : IsCoprime (Polynomial.cyclotomic n ℚ) (1 - Polynomial.X ^ (n + 1)) := by
      simpa only [neg_sub] using (isCoprime_cyclotomic_X_pow_sub_one fun ⟨t, ht⟩ ↦ by
        rcases Nat.lt_or_ge t 2 with ht2 | ht2
        · rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;> omega
        · nlinarith).neg_right
    have hcu : IsCoprime (Polynomial.cyclotomic n ℚ) (-(-1 : Polynomial ℚ) ^ m) := by
      rcases Nat.even_or_odd m with hm_ev | hm_odd
      · rw [hm_ev.neg_one_pow]; exact isCoprime_one_right.neg_right
      · rw [hm_odd.neg_one_pow, neg_neg]; exact isCoprime_one_right
    exact (hcu.mul_right hc1).mul_right hc2
  have heq :
      (-1 : RatFunc ℚ) ^ m * q ^ (e : ℤ) -
        ((1 - q) ^ 2 * TauCeti.qPochhammer Q Q (n - 1 - m) * q ^ (expA 2 n 1) /
          (-(-1 : RatFunc ℚ) ^ (n - 1 - m) * TauCeti.qPochhammer Q Q m)) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) N /
        algebraMap (Polynomial ℚ) (RatFunc ℚ) D := by
    have hD_val : algebraMap (Polynomial ℚ) (RatFunc ℚ) D =
        -(-1 : RatFunc ℚ) ^ m * (1 - q ^ (n - 1)) * (1 - q ^ (n + 1)) := by
      dsimp only [D, q]
      simp only [map_mul, map_neg, map_pow, map_one, map_sub, RatFunc.algebraMap_X]
    have hN_val : algebraMap (Polynomial ℚ) (RatFunc ℚ) N = -q ^ e * (1 - q ^ n) ^ 2 := by
      dsimp only [N, q]
      simp only [map_mul, map_neg, map_pow, map_sub, map_one, RatFunc.algebraMap_X]
    have he1 : q ^ e = q ^ (e - 1) * q := by rw [← pow_succ, Nat.sub_add_cancel he]
    have hexp_q : q ^ expA 2 n 1 = q ^ (e - 1) * q ^ n := by
      rw [hexp]; dsimp only [q] at he1 ⊢
      rw [← q_zpow_add, zpow_natCast, zpow_natCast, he1, mul_assoc, ← pow_succ',
        Nat.sub_add_cancel (by omega)]
    have hqn1 : q ^ n = q * q ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hqn2 : q ^ (n + 1) = q ^ 2 * q ^ (n - 1) := by rw [pow_succ, hqn1]; ring
    have h1n1 : 1 - q ^ (n - 1) ≠ 0 := by
      simpa only [zpow_natCast] using
        one_sub_ratFunc_X_zpow_ne_zero (by omega : ((n - 1 : ℕ) : ℤ) ≠ 0)
    have h1np1 : 1 - q ^ (n + 1) ≠ 0 := by
      simpa only [zpow_natCast] using
        one_sub_ratFunc_X_zpow_ne_zero (by omega : ((n + 1 : ℕ) : ℤ) ≠ 0)
    have hs2 : (-1 : RatFunc ℚ) ^ (m * 2) = 1 := by rw [mul_comm, pow_mul]; norm_num
    rw [hsign, hsplit, hexp_q, hN_val, hD_val, zpow_natCast]
    field_simp [hpoch_nz, h1n1, h1np1, pow_ne_zero m (by norm_num : (-1 : RatFunc ℚ) ≠ 0)]
    rw [he1, hqn1, hqn2]; ring_nf; rw [hs2]; ring
  exact (guo_p9_d2 hn hmod).trans (qModEq_of_eq_div hD_ne hdvd_N hcop_D heq)

/-- For $n \ge 5$ with $n \equiv -1 \pmod 3$,
$\sum_{k=0}^{n-1} \frac{(q^4; q^3)_k^2 (q^{-2}; q^3)_k q^{3k}}{(q^3; q^3)_k^3}
\equiv \frac{(1-q)(1-q^2)(q^3; q^3)_{n-1-(n+1)/3}}{-(-1)^{n-1-(n+1)/3}(q^3; q^3)_{(n+1)/3}^2}
q^{A(3,n,1)} \pmod{\Phi_n(q)^2}$. -/
theorem theorem_four_d_eq_three {n : ℕ} (hn : 5 ≤ n) (hmod : (n : ℤ) ≡ -(1 : ℤ) [ZMOD 3]) :
    RatFunc.QModEq (Polynomial.cyclotomic n ℚ ^ 2)
      (∑ k ∈ Finset.range n,
        (TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (4 : ℤ))
            ((RatFunc.X : RatFunc ℚ) ^ (3 : ℤ)) k ^ 2 *
          TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (-2 : ℤ))
            ((RatFunc.X : RatFunc ℚ) ^ (3 : ℤ)) k * ((RatFunc.X : RatFunc ℚ) ^ (3 : ℤ)) ^ k) /
        TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (3 : ℤ))
          ((RatFunc.X : RatFunc ℚ) ^ (3 : ℤ)) k ^ 3)
      ((1 - (RatFunc.X : RatFunc ℚ)) * (1 - (RatFunc.X : RatFunc ℚ) ^ (2 : ℤ)) *
        TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (3 : ℤ))
          ((RatFunc.X : RatFunc ℚ) ^ (3 : ℤ)) (n - 1 - (n + 1) / 3) *
        (RatFunc.X : RatFunc ℚ) ^ (expA 3 n 1) /
        (-(-1 : RatFunc ℚ) ^ (n - 1 - (n + 1) / 3) *
          TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (3 : ℤ))
            ((RatFunc.X : RatFunc ℚ) ^ (3 : ℤ)) ((n + 1) / 3) ^ 2)) := by
  have hm3 : 3 * ((n + 1) / 3) = n + 1 := modeq_div_mul_add hmod
  have hev : Even (n - 1 - (n + 1) / 3) := by rw [Nat.even_iff]; omega
  have hexp : expA 3 n 1 =
      ((3 : ℤ) * (3 + n) * (n + 1) - ((n + 1 : ℕ) : ℤ) ^ 2) / 6 - 1 := by
    have h := expA_one_sub_one 3 n
    rw [show ((3 : ℕ) : ℤ) = 3 from rfl, show (2 : ℤ) * 3 = 6 by norm_num] at h
    linarith
  simpa only [hev.neg_one_pow, neg_one_mul, hexp] using guo_odd_d3 hn hmod

/-- Unified congruence covering both $d \ge 3 + r$ and the sporadic cases $r = 1$,
$d \in \{2, 3\}$ for $1 \le r$, $\gcd(d, r) = 1$, and $n \ge 2d - r$ with $n \equiv -r \pmod d$. -/
theorem theorem_four_all {d r n : ℕ} (hr : 1 ≤ r)
    (hdr : 3 + r ≤ d ∨ (r = 1 ∧ (d = 2 ∨ d = 3))) (hcop : d.Coprime r)
    (hn_mod : (n : ℤ) ≡ -(r : ℤ) [ZMOD d]) (hn_ge : 2 * d - r ≤ n) :
    RatFunc.QModEq (Polynomial.cyclotomic n ℚ ^ 2)
      (∑ k ∈ Finset.range n,
        (TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ ((d + r : ℕ) : ℤ))
            ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k ^ (d - r) *
          TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (r : ℤ))
            ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k ^ (r - 1) *
          TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ ((r : ℤ) - (d : ℤ)))
            ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k *
          ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) ^ k) /
        TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ))
          ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k ^ d)
      ((1 - (RatFunc.X : RatFunc ℚ) ^ (r : ℤ)) ^ r *
        (1 - (RatFunc.X : RatFunc ℚ) ^ ((d - r : ℕ) : ℤ)) *
        TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ))
          ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) (n - 1 - (n + r) / d) *
        (RatFunc.X : RatFunc ℚ) ^ (expA d n r) /
        (-(-1 : RatFunc ℚ) ^ (n - 1 - (n + r) / d) *
          TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ))
            ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) ((n + r) / d) ^ (d - 1))) := by
  rcases hdr with hdr' | ⟨rfl, rfl | rfl⟩
  · exact theorem_four hr hdr' hcop hn_mod hn_ge
  · simpa only [Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_one, pow_zero,
      mul_one, zpow_one, show (1 : ℤ) - 2 = -1 by norm_num, ← sq] using
      theorem_four_d_eq_two (by omega) hn_mod
  · simpa only [Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one, Nat.reduceSub, pow_one, pow_zero,
      mul_one, zpow_one, show (1 : ℤ) - 3 = -2 by norm_num] using
      theorem_four_d_eq_three (by omega) hn_mod

/-- For an odd integer $d \ge 3$ and an integer $n \ge 2d - 1$ with $n \equiv -1 \pmod d$,
$\sum_{k=0}^{n-1} \frac{(q^{d+1}; q^d)_k^{d-1} (q^{1-d}; q^d)_k q^{dk}}{(q^d; q^d)_k^d}
\equiv \frac{(1-q)(1-q^{d-1}) (q^d; q^d)_{n-1-(n+1)/d}}{-(q^d; q^d)_{(n+1)/d}^{d-1}}
q^{(d(d+n)(n+1)-(n+1)^2)/(2d)-1} \pmod{\Phi_n(q)^2}$. -/
theorem eq_odd {d n : ℕ} (hd : 3 ≤ d) (hd_odd : Odd d) (hn_ge : 2 * d - 1 ≤ n)
    (hmod : (n : ℤ) ≡ -(1 : ℤ) [ZMOD d]) :
    RatFunc.QModEq (Polynomial.cyclotomic n ℚ ^ 2)
      (∑ k ∈ Finset.range n,
        (TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ ((d + 1 : ℕ) : ℤ))
            ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k ^ (d - 1) *
          TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ ((1 : ℤ) - (d : ℤ)))
            ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k * ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) ^ k) /
        TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ))
          ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k ^ d)
      ((1 - (RatFunc.X : RatFunc ℚ)) *
        (1 - (RatFunc.X : RatFunc ℚ) ^ ((d - 1 : ℕ) : ℤ)) *
        TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ))
          ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) (n - 1 - (n + 1) / d) *
        (RatFunc.X : RatFunc ℚ) ^
          (((d : ℤ) * (d + n) * (n + 1) - ((n + 1 : ℕ) : ℤ) ^ 2) / (2 * (d : ℤ)) - 1) /
        (-(TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ))
          ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) ((n + 1) / d) ^ (d - 1)))) := by
  have hdr : 3 + 1 ≤ d ∨ (1 = 1 ∧ (d = 2 ∨ d = 3)) := by
    by_cases h3 : d = 3
    · exact Or.inr ⟨rfl, Or.inr h3⟩
    · exact Or.inl (by omega)
  have hmul : d * ((n + 1) / d) = n + 1 := modeq_div_mul_add hmod
  obtain ⟨u, hu⟩ := hd_odd
  have hd_mod2 : d % 2 = 1 := by omega
  have hm_par : (n + 1) % 2 = ((n + 1) / d) % 2 := by
    conv_lhs => rw [← hmul]
    rw [Nat.mul_mod, hd_mod2, one_mul, Nat.mod_mod]
  have h3 : 3 * ((n + 1) / d) ≤ d * ((n + 1) / d) := Nat.mul_le_mul_right _ hd
  have hev : Even (n - 1 - (n + 1) / d) := by
    rw [Nat.even_iff]
    omega
  have hexp : expA d n 1 =
      ((d : ℤ) * (d + n) * (n + 1) - ((n + 1 : ℕ) : ℤ) ^ 2) / (2 * (d : ℤ)) - 1 := by
    linarith [expA_one_sub_one d n]
  simpa only [Nat.cast_one, zpow_one, Nat.sub_self, pow_zero, mul_one, pow_one,
    hev.neg_one_pow, neg_one_mul, hexp] using
    theorem_four_all le_rfl hdr (Nat.coprime_one_right d) hmod hn_ge

/-- For an even integer $d \ge 4$ and an integer $n \ge 2d - 1$ with $n \equiv -1 \pmod d$,
$\sum_{k=0}^{n-1} \frac{(q^{d+1}; q^d)_k^{d-1} (q^{1-d}; q^d)_k q^{dk}}{(q^d; q^d)_k^d}
\equiv \frac{(1-q)(1-q^{d-1}) (q^d; q^d)_{n-1-(n+1)/d}}
{-(-1)^{(n+1)/d} (q^d; q^d)_{(n+1)/d}^{d-1}} q^{(d(d+n)(n+1)-(n+1)^2)/(2d)-1}
\pmod{\Phi_n(q)^2}$. -/
theorem theorem_two {d n : ℕ} (hd : 4 ≤ d) (hd_even : Even d) (hn_ge : 2 * d - 1 ≤ n)
    (hmod : (n : ℤ) ≡ -(1 : ℤ) [ZMOD d]) :
    RatFunc.QModEq (Polynomial.cyclotomic n ℚ ^ 2)
      (∑ k ∈ Finset.range n,
        (TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ ((d + 1 : ℕ) : ℤ))
            ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k ^ (d - 1) *
          TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ ((1 : ℤ) - (d : ℤ)))
            ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k * ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) ^ k) /
        TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ))
          ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k ^ d)
      ((1 - (RatFunc.X : RatFunc ℚ)) *
        (1 - (RatFunc.X : RatFunc ℚ) ^ ((d - 1 : ℕ) : ℤ)) *
        TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ))
          ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) (n - 1 - (n + 1) / d) *
        (RatFunc.X : RatFunc ℚ) ^
          (((d : ℤ) * (d + n) * (n + 1) - ((n + 1 : ℕ) : ℤ) ^ 2) / (2 * (d : ℤ)) - 1) /
        (-(-1 : RatFunc ℚ) ^ ((n + 1) / d) *
          TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ))
            ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) ((n + 1) / d) ^ (d - 1))) := by
  have h4 := theorem_four le_rfl hd (Nat.coprime_one_right d) hmod hn_ge
  have hmul : d * ((n + 1) / d) = n + 1 := modeq_div_mul_add hmod
  obtain ⟨u, rfl⟩ := hd_even
  have hn_even : (n + 1) % 2 = 0 := by
    rw [← hmul, show u + u = 2 * u by ring, mul_assoc, Nat.mul_mod_right]
  have hmn : (n + 1) / (u + u) ≤ n - 1 := by
    have h1 : 2 ≤ (n + 1) / (u + u) := by
      by_contra h
      have := Nat.mul_le_mul_left (u + u) (show (n + 1) / (u + u) ≤ 1 by omega)
      omega
    have hmul_z : ((u + u : ℕ) : ℤ) * (((n + 1) / (u + u) : ℕ) : ℤ) = (n : ℤ) + 1 := by
      exact_mod_cast hmul
    zify [show 1 ≤ n by omega]
    nlinarith [show (4 : ℤ) ≤ ((u + u : ℕ) : ℤ) by exact_mod_cast hd,
      show (2 : ℤ) ≤ (((n + 1) / (u + u) : ℕ) : ℤ) by exact_mod_cast h1]
  have hpow := neg_one_pow_eq_of_mod_two (by omega : (n - 1 - (n + 1) / (u + u)) % 2 =
    ((n + 1) / (u + u)) % 2)
  have hexp : expA (u + u) n 1 =
      (((u + u : ℕ) : ℤ) * ((u + u : ℕ) + n) * (n + 1) - ((n + 1 : ℕ) : ℤ) ^ 2) /
        (2 * ((u + u : ℕ) : ℤ)) - 1 := by linarith [expA_one_sub_one (u + u) n]
  simpa only [Nat.cast_one, zpow_one, Nat.sub_self, pow_zero, mul_one, pow_one,
    hpow, hexp] using h4

end TheoremFourAndTwo

/-! ### Cyclotomic Coprimality for $q$-Pochhammer Ratios and `theorem_wang_li_tang` -/

section WangLiTang

private lemma isCoprime_cyclotomic_qInt_X_pow (m c : ℕ) (hc : 0 < c) :
    IsCoprime (Polynomial.cyclotomic m ℚ) (QAnalogue.qInt (Polynomial.X ^ m : Polynomial ℚ) c) ∧
      QAnalogue.qInt (Polynomial.X ^ m : Polynomial ℚ) c ≠ 0 := by
  let P : Polynomial ℚ := Polynomial.cyclotomic m ℚ
  let Q : Polynomial ℚ := QAnalogue.qInt (Polynomial.X ^ m : Polynomial ℚ) c
  have hne : Q ≠ 0 := fun h0 ↦ by
    have hev := congrArg (Polynomial.eval (1 : ℚ)) h0
    have hq1 : Q.eval (1 : ℚ) = (c : ℚ) := by
      dsimp only [Q]
      rw [QAnalogue.qInt_def, ← Polynomial.coe_evalRingHom, map_sum]; simp
    rw [hq1, Polynomial.eval_zero] at hev
    exact Nat.cast_ne_zero.mpr hc.ne' hev
  have hdvd : P ∣ Q - Polynomial.C (c : ℚ) := by
    have hc_sum : Polynomial.C (c : ℚ) = ∑ _i ∈ Finset.range c, (1 : Polynomial ℚ) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [show Q = ∑ i ∈ Finset.range c, (Polynomial.X ^ m : Polynomial ℚ) ^ i from
        QAnalogue.qInt_def _ _, hc_sum, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i _ ↦ (Polynomial.cyclotomic.dvd_X_pow_sub_one m ℚ).trans
      ⟨QAnalogue.qInt (Polynomial.X ^ m : Polynomial ℚ) i, by
        rw [mul_comm]
        exact (QAnalogue.qInt_mul_sub_one (Polynomial.X ^ m : Polynomial ℚ) i).symm⟩
  obtain ⟨R, hR⟩ := hdvd
  have hc0 : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  refine ⟨⟨-Polynomial.C (c : ℚ)⁻¹ * R, Polynomial.C (c : ℚ)⁻¹, ?_⟩, hne⟩
  calc (-Polynomial.C (c : ℚ)⁻¹ * R) * P + Polynomial.C (c : ℚ)⁻¹ * Q
      = Polynomial.C (c : ℚ)⁻¹ * (Q - P * R) := by ring
    _ = Polynomial.C (c : ℚ)⁻¹ * Polynomial.C (c : ℚ) := by rw [← hR]; ring
    _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hc0, map_one]

private lemma isCoprime_cyclotomic_one_sub_X_zpow_div {m u : ℕ} {v : ℤ}
    (hm : 1 < m) (hu0 : 0 < u) (hmu : m ∣ u) (hv0 : v ≠ 0) (hmv : (m : ℤ) ∣ v) :
    IsCoprime (Polynomial.cyclotomic m ℚ)
      ((1 - (RatFunc.X : RatFunc ℚ) ^ v) / (1 - (RatFunc.X : RatFunc ℚ) ^ (u : ℤ))).denom := by
  let q : RatFunc ℚ := RatFunc.X; let c₁ : ℕ := u / m; let c₂ : ℕ := v.natAbs / m
  have hmc1 : m * c₁ = u := Nat.mul_div_cancel' hmu
  have hc1 : 0 < c₁ := Nat.pos_of_ne_zero fun h ↦ by rw [h, mul_zero] at hmc1; omega
  have hmc2 : m * c₂ = v.natAbs := Nat.mul_div_cancel' (Int.natCast_dvd.mp hmv)
  have hc2 : 0 < c₂ := Nat.pos_of_ne_zero fun h ↦ by
    rw [h, mul_zero] at hmc2; exact hv0 (Int.natAbs_eq_zero.mp hmc2.symm)
  obtain ⟨hcop1, hne1⟩ := isCoprime_cyclotomic_qInt_X_pow m c₁ hc1
  let Q₁ : Polynomial ℚ := QAnalogue.qInt (Polynomial.X ^ m : Polynomial ℚ) c₁
  let Q₂ : Polynomial ℚ := QAnalogue.qInt (Polynomial.X ^ m : Polynomial ℚ) c₂
  have hqm_ne : 1 - q ^ m ≠ 0 := by
    simpa only [zpow_natCast] using one_sub_ratFunc_X_zpow_ne_zero (by omega : (m : ℤ) ≠ 0)
  have hmap_q : ∀ c : ℕ, algebraMap (Polynomial ℚ) (RatFunc ℚ)
      (QAnalogue.qInt (Polynomial.X ^ m : Polynomial ℚ) c) =
      QAnalogue.qInt (q ^ m) c := fun c ↦ by
    rw [QAnalogue.map_qInt, map_pow, RatFunc.algebraMap_X]
  have hu_eq : 1 - q ^ (u : ℤ) = (1 - q ^ m) * algebraMap (Polynomial ℚ) (RatFunc ℚ) Q₁ := by
    rw [zpow_natCast, ← hmc1, pow_mul, hmap_q c₁, QAnalogue.one_sub_mul_qInt]
  have hv_abs : 1 - q ^ (v.natAbs : ℤ) =
      (1 - q ^ m) * algebraMap (Polynomial ℚ) (RatFunc ℚ) Q₂ := by
    rw [zpow_natCast, ← hmc2, pow_mul, hmap_q c₂, QAnalogue.one_sub_mul_qInt]
  by_cases hv_nonneg : 0 ≤ v
  · have hv_eq : 1 - q ^ v = (1 - q ^ m) * algebraMap (Polynomial ℚ) (RatFunc ℚ) Q₂ := by
      simpa only [Int.ofNat_natAbs_of_nonneg hv_nonneg] using hv_abs
    rw [hv_eq, hu_eq, mul_div_mul_left _ _ hqm_ne]
    exact hcop1.of_isCoprime_of_dvd_right (RatFunc.denom_div_dvd Q₂ Q₁)
  · have hv_neg : v = -(v.natAbs : ℤ) := by omega
    have hqmc2_ne : q ^ (m * c₂) ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
    have hv_eq : 1 - q ^ v =
        -(q ^ (m * c₂))⁻¹ * (1 - q ^ m) * algebraMap (Polynomial ℚ) (RatFunc ℚ) Q₂ := by
      rw [hv_neg, zpow_neg, zpow_natCast, ← hmc2,
        show 1 - (q ^ (m * c₂))⁻¹ = -(q ^ (m * c₂))⁻¹ * (1 - q ^ (m * c₂)) by
          field_simp [hqmc2_ne]; ring,
        ← zpow_natCast q (m * c₂), hmc2, hv_abs]
      ring
    have hdiv_eq : (1 - q ^ v) / (1 - q ^ (u : ℤ)) =
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (-Q₂) /
          algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ (m * c₂) * Q₁) := by
      dsimp only [q] at hu_eq hv_eq hqm_ne hqmc2_ne ⊢
      rw [hv_eq, hu_eq, map_neg, map_mul, map_pow, RatFunc.algebraMap_X]
      field_simp [hqm_ne, hqmc2_ne, RatFunc.algebraMap_ne_zero hne1]
    rw [hdiv_eq]
    exact ((isCoprime_cyclotomic_X_pow m (m * c₂)).mul_right hcop1).of_isCoprime_of_dvd_right
      (RatFunc.denom_div_dvd _ _)

private lemma exists_residue_mod {m d : ℕ} (hm : 1 < m) (hcop : d.Coprime m) (a : ℤ) :
    ∃ r₀ : ℕ, r₀ < m ∧ (m : ℤ) ∣ a + (d : ℤ) * (r₀ : ℤ) := by
  let r₀ : ℕ := ((-a * Nat.gcdA d m) % (m : ℤ)).toNat
  have hm_pos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast (by omega : 0 < m)
  have hr₀_eq : (r₀ : ℤ) = (-a * Nat.gcdA d m) % (m : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hm_pos.ne')
  have hr₀_lt : r₀ < m := by have := Int.emod_lt_of_pos (-a * Nat.gcdA d m) hm_pos; omega
  have hgcd : (1 : ℤ) = (d : ℤ) * Nat.gcdA d m + (m : ℤ) * Nat.gcdB d m := by
    have hg := Nat.gcd_eq_gcd_ab d m; rwa [hcop, Nat.cast_one] at hg
  rw [Int.emod_def] at hr₀_eq
  refine ⟨r₀, hr₀_lt, ⟨a * Nat.gcdB d m - (d : ℤ) * ((-a * Nat.gcdA d m) / (m : ℤ)), ?_⟩⟩
  linear_combination a * hgcd + (d : ℤ) * hr₀_eq

private lemma isQLocalAt_cyclotomic_qPochhammer_ratio {m d k : ℕ} {a : ℤ}
    (hm : 1 < m) (hd : 0 < d) (hcop : d.Coprime m)
    (ha : ∀ j < k, a + (d : ℤ) * (j : ℤ) ≠ 0) :
    RatFunc.IsQLocalAt (Polynomial.cyclotomic m ℚ)
      (TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ a) ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k /
        TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ))
          ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k) := by
  let q : RatFunc ℚ := RatFunc.X
  obtain ⟨r₀, hr₀_lt, hr₀_dvd⟩ := exists_residue_mod hm hcop a
  let σ : ℕ → ℕ := fun j ↦ m * (j / m) + r₀
  let I_den : Finset ℕ := (Finset.range k).filter (fun j ↦ m ∣ j + 1)
  let I_img : Finset ℕ := I_den.image σ
  have h_iden_repr : ∀ j ∈ I_den, j = m * (j / m) + (m - 1) := fun j hj ↦ by
    obtain ⟨t, ht⟩ := (Finset.mem_filter.mp hj).2
    have ht1 : 1 ≤ t := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at ht; omega
    have hj_eq : j = m * (t - 1) + (m - 1) := by
      zify [ht1, show 1 ≤ m by omega]; zify at ht; linarith
    have hj_div : j / m = t - 1 := by
      rw [hj_eq, Nat.mul_add_div (by omega : 0 < m), Nat.div_eq_of_lt (by omega), add_zero]
    rw [hj_div, ← hj_eq]
  have hσ_lt : ∀ j ∈ I_den, σ j < k := fun j hj ↦ by
    have hjk := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have := h_iden_repr j hj; dsimp only [σ]; omega
  have hσ_inj : ∀ j₁ ∈ I_den, ∀ j₂ ∈ I_den, σ j₁ = σ j₂ → j₁ = j₂ := fun j₁ h1 j₂ h2 h ↦ by
    dsimp only [σ] at h
    have hdiv : j₁ / m = j₂ / m := mul_left_cancel₀ (by omega : m ≠ 0) (by omega)
    rw [h_iden_repr j₁ h1, h_iden_repr j₂ h2, hdiv]
  have hI_sub : I_img ⊆ Finset.range k := fun i hi ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi; exact Finset.mem_range.mpr (hσ_lt j hj)
  let f_num : ℕ → RatFunc ℚ := fun j ↦ 1 - q ^ (a + (d : ℤ) * (j : ℤ))
  let f_den : ℕ → RatFunc ℚ := fun j ↦ 1 - q ^ ((d * (j + 1) : ℕ) : ℤ)
  have hnum_fac : ∀ j, 1 - q ^ a * (q ^ (d : ℤ)) ^ j = f_num j := fun j ↦ by
    dsimp only [q, f_num]; rw [q_zpow_pow, q_zpow_add]
  have hden_fac : ∀ j, 1 - q ^ (d : ℤ) * (q ^ (d : ℤ)) ^ j = f_den j := fun j ↦ by
    dsimp only [q, f_den]; rw [q_zpow_pow, q_zpow_add]; congr 2; push_cast; ring
  have hnum_eq : TauCeti.qPochhammer (q ^ a) (q ^ (d : ℤ)) k =
      (∏ j ∈ I_den, f_num (σ j)) * ∏ i ∈ Finset.range k \ I_img, f_num i := by
    rw [TauCeti.qPochhammer_def, ← Finset.prod_sdiff hI_sub, mul_comm]
    congr 1
    · rw [Finset.prod_image (fun j₁ h1 j₂ h2 h ↦ hσ_inj j₁ h1 j₂ h2 h)]
      exact Finset.prod_congr rfl fun j _ ↦ hnum_fac (σ j)
    · exact Finset.prod_congr rfl fun j _ ↦ hnum_fac j
  have hden_eq : TauCeti.qPochhammer (q ^ (d : ℤ)) (q ^ (d : ℤ)) k =
      (∏ j ∈ I_den, f_den j) * ∏ j ∈ Finset.range k \ I_den, f_den j := by
    rw [TauCeti.qPochhammer_def,
      ← Finset.prod_sdiff (Finset.filter_subset (fun j ↦ m ∣ j + 1) _), mul_comm]
    congr 1
    · exact Finset.prod_congr rfl fun j _ ↦ hden_fac j
    · exact Finset.prod_congr rfl fun j _ ↦ hden_fac j
  rw [show TauCeti.qPochhammer (q ^ a) (q ^ (d : ℤ)) k /
        TauCeti.qPochhammer (q ^ (d : ℤ)) (q ^ (d : ℤ)) k =
      (∏ j ∈ I_den, (f_num (σ j) / f_den j)) * (∏ i ∈ Finset.range k \ I_img, f_num i) *
        ∏ j ∈ Finset.range k \ I_den, (f_den j)⁻¹ by
    rw [hnum_eq, hden_eq, Finset.prod_div_distrib, Finset.prod_inv_distrib]
    simp only [div_eq_mul_inv, mul_inv]; ring]
  refine ((RatFunc.IsQLocalAt.prod I_den fun j hj ↦ ?_).mul
    (RatFunc.IsQLocalAt.prod _ fun i _ ↦ isQLocalAt_one_sub_X_zpow m _)).mul
    (RatFunc.IsQLocalAt.prod _ fun j hj ↦ ?_)
  · have hσ_dvd : (m : ℤ) ∣ a + (d : ℤ) * (σ j : ℤ) := by
      rw [show a + (d : ℤ) * (σ j : ℤ) =
          (a + (d : ℤ) * (r₀ : ℤ)) + (m : ℤ) * ((d : ℤ) * ((j / m : ℕ) : ℤ)) by
        dsimp only [σ]; push_cast; ring]
      exact dvd_add hr₀_dvd (dvd_mul_right _ _)
    exact RatFunc.isQLocalAt_iff_isCoprime_denom.mpr
      (isCoprime_cyclotomic_one_sub_X_zpow_div hm (Nat.mul_pos hd (Nat.succ_pos j))
        (dvd_mul_of_dvd_right (Finset.mem_filter.mp hj).2 d)
        (ha (σ j) (hσ_lt j hj)) hσ_dvd).symm
  · have hnot : ¬ m ∣ j + 1 := fun hdvd ↦ (Finset.mem_sdiff.mp hj).2
      (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hj).1, hdvd⟩)
    have hnd : ¬ (m : ℤ) ∣ ((d * (j + 1) : ℕ) : ℤ) := fun hdvd ↦
      hnot (hcop.symm.dvd_of_dvd_mul_left (Int.natCast_dvd_natCast.mp hdvd))
    exact RatFunc.IsQLocalAt.inv
      (RatFunc.num_ne_zero (one_sub_ratFunc_X_zpow_ne_zero
        (Int.natCast_ne_zero.mpr (Nat.mul_pos hd (Nat.succ_pos j)).ne')))
      (isCoprime_cyclotomic_one_sub_X_zpow hnd).1.symm

/-- For integers $d \ge 2$ and $n \ge 2d - 1$ with $n \equiv -1 \pmod d$,
$\frac{(q^d; q^d)_{n-1}^d}{(1-q)^{dn-d}} \sum_{k=0}^{n-1}
\frac{(q^{d+1}; q^d)_k^{d-2} (q, q^{1-d}; q^d)_k q^{dk}}{(q^d; q^d)_k^d}
\equiv 0 \pmod{[n]_q^2}$. -/
theorem theorem_wang_li_tang {d n : ℕ} (hd : 2 ≤ d) (hn_ge : 2 * d - 1 ≤ n)
    (hmod : (n : ℤ) ≡ -(1 : ℤ) [ZMOD d]) :
    RatFunc.QModEq (QAnalogue.polyQInt ℚ n ^ 2)
      ((TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ))
          ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) (n - 1) ^ d /
        (1 - (RatFunc.X : RatFunc ℚ)) ^ (d * n - d)) *
        ∑ k ∈ Finset.range n,
          (TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ ((d + 1 : ℕ) : ℤ))
              ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k ^ (d - 2) *
            TauCeti.qPochhammer (RatFunc.X : RatFunc ℚ)
              ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k *
            TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ ((1 : ℤ) - (d : ℤ)))
              ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k * ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) ^ k) /
          TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ))
            ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) k ^ d)
      0 := by
  let q : RatFunc ℚ := RatFunc.X; let Q : RatFunc ℚ := q ^ (d : ℤ)
  have hn_pos : 0 < n := by omega
  have h1q_ne : 1 - q ≠ 0 := by
    simpa only [zpow_one] using one_sub_ratFunc_X_zpow_ne_zero one_ne_zero
  let prefactorPoly : Polynomial ℚ :=
    (∏ j ∈ Finset.range (n - 1), QAnalogue.polyQInt ℚ (d * (j + 1))) ^ d
  have hpref_eq : TauCeti.qPochhammer Q Q (n - 1) ^ d / (1 - q) ^ (d * n - d) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) prefactorPoly := by
    have hpoch : TauCeti.qPochhammer Q Q (n - 1) = (1 - q) ^ (n - 1) *
        algebraMap (Polynomial ℚ) (RatFunc ℚ)
          (∏ j ∈ Finset.range (n - 1), QAnalogue.polyQInt ℚ (d * (j + 1))) := by
      rw [TauCeti.qPochhammer_def, map_prod,
        show (1 - q) ^ (n - 1) = ∏ _j ∈ Finset.range (n - 1), (1 - q) by
          rw [Finset.prod_const, Finset.card_range],
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      dsimp only [Q, q]
      rw [← qInt_ratFunc_X_eq_algebraMap, QAnalogue.one_sub_mul_qInt, q_zpow_pow,
        q_zpow_add, show (d : ℤ) + (d : ℤ) * (j : ℤ) = ((d * (j + 1) : ℕ) : ℤ) by
          push_cast; ring, zpow_natCast]
    rw [hpoch, mul_pow, ← pow_mul, show (n - 1) * d = d * n - d by
        rw [Nat.sub_mul, one_mul, mul_comm],
      map_pow, mul_div_cancel_left₀ _ (pow_ne_zero _ h1q_ne)]
  rw [QAnalogue.polyQInt_eq_prod_cyclotomic ℚ hn_pos, ← Finset.prod_pow]
  refine RatFunc.qModEq_prod_of_pairwise_isCoprime (n.divisors.erase 1)
    (fun m ↦ Polynomial.cyclotomic m ℚ ^ 2)
    (fun i _ j _ hij ↦ (Polynomial.cyclotomic.isCoprime_rat hij).pow_left.pow_right)
    fun m hm ↦ ?_
  have hm_mem := Finset.mem_erase.mp hm
  have hm_ne1 : m ≠ 1 := hm_mem.1
  have hm_dvd : m ∣ n := Nat.dvd_of_mem_divisors hm_mem.2
  have hm_gt1 : 1 < m := Nat.lt_of_le_of_ne (Nat.pos_of_dvd_of_pos hm_dvd hn_pos) hm_ne1.symm
  rcases eq_or_lt_of_le (Nat.divisor_le hm_mem.2) with rfl | hm_lt
  · have hsum_mod : RatFunc.QModEq (Polynomial.cyclotomic m ℚ ^ 2)
        (∑ k ∈ Finset.range m,
          (TauCeti.qPochhammer (q ^ ((d + 1 : ℕ) : ℤ)) Q k ^ (d - 2) *
            TauCeti.qPochhammer q Q k *
            TauCeti.qPochhammer (q ^ ((1 : ℤ) - (d : ℤ))) Q k * Q ^ k) /
          TauCeti.qPochhammer Q Q k ^ d) 0 := by
      dsimp only [q, Q]
      rcases (by omega : d = 2 ∨ d = 3 ∨ 4 ≤ d) with rfl | rfl | hd4
      · simpa only [Nat.reduceSub, pow_zero, one_mul, Nat.cast_ofNat,
          show (1 : ℤ) - 2 = -1 by norm_num] using cong_two_four hn_ge hmod
      · simpa only [Nat.reduceSub, pow_one, Nat.reduceAdd, Nat.cast_ofNat,
          show (1 : ℤ) - 3 = -2 by norm_num] using cong_two_five hn_ge hmod
      · exact lemma_one_r_one hd4 hmod hn_ge
    have hpref_loc : RatFunc.IsQLocalAt (Polynomial.cyclotomic m ℚ ^ 2)
        (TauCeti.qPochhammer Q Q (m - 1) ^ d / (1 - q) ^ (d * m - d)) := by
      rw [hpref_eq]; exact RatFunc.isQLocalAt_algebraMap _ _
    simpa only [mul_zero] using hsum_mod.mul_left hpref_loc
  · have hdvd_pref : Polynomial.cyclotomic m ℚ ^ 2 ∣ prefactorPoly :=
      (pow_dvd_pow _ hd).trans <| pow_dvd_pow_of_dvd
        ((QAnalogue.cyclotomic_dvd_polyQInt ℚ (dvd_mul_left m d) hm_ne1).trans
          (by rw [show d * m = d * ((m - 1) + 1) by rw [Nat.sub_add_cancel hm_gt1.le]]
              exact Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (by omega)))) d
    have hpref_mod : RatFunc.QModEq (Polynomial.cyclotomic m ℚ ^ 2)
        (TauCeti.qPochhammer Q Q (n - 1) ^ d / (1 - q) ^ (d * n - d)) 0 := by
      rw [hpref_eq]
      exact qModEq_of_eq_div one_ne_zero hdvd_pref isCoprime_one_right
        (by rw [sub_zero, map_one, div_one])
    have hcop_dm : d.Coprime m :=
      (coprime_of_neg_modeq (Nat.coprime_one_right d) hmod).coprime_dvd_right hm_dvd
    have hsum_loc : RatFunc.IsQLocalAt (Polynomial.cyclotomic m ℚ ^ 2)
        (∑ k ∈ Finset.range n,
          (TauCeti.qPochhammer (q ^ ((d + 1 : ℕ) : ℤ)) Q k ^ (d - 2) *
            TauCeti.qPochhammer q Q k *
            TauCeti.qPochhammer (q ^ ((1 : ℤ) - (d : ℤ))) Q k * Q ^ k) /
          TauCeti.qPochhammer Q Q k ^ d) := by
      refine (RatFunc.isQLocalAt_pow_iff (by decide : 1 ≤ 2)).mpr
        (RatFunc.IsQLocalAt.sum (Finset.range n) fun k _ ↦ ?_)
      rw [show (TauCeti.qPochhammer (q ^ ((d + 1 : ℕ) : ℤ)) Q k ^ (d - 2) *
            TauCeti.qPochhammer q Q k *
            TauCeti.qPochhammer (q ^ ((1 : ℤ) - (d : ℤ))) Q k * Q ^ k) /
            TauCeti.qPochhammer Q Q k ^ d =
          (TauCeti.qPochhammer (q ^ ((d + 1 : ℕ) : ℤ)) Q k /
              TauCeti.qPochhammer Q Q k) ^ (d - 2) *
            (TauCeti.qPochhammer (q ^ (1 : ℤ)) Q k / TauCeti.qPochhammer Q Q k) *
            (TauCeti.qPochhammer (q ^ ((1 : ℤ) - (d : ℤ))) Q k /
              TauCeti.qPochhammer Q Q k) * Q ^ k by
        rw [div_pow, show TauCeti.qPochhammer Q Q k ^ d =
          TauCeti.qPochhammer Q Q k ^ (d - 2) * TauCeti.qPochhammer Q Q k *
            TauCeti.qPochhammer Q Q k by
          rw [← pow_succ, ← pow_succ, show d - 2 + 1 + 1 = d by omega], zpow_one]
        simp only [div_eq_mul_inv, mul_inv]; ring]
      have hd0 : 0 < d := by omega
      have hr1 := isQLocalAt_cyclotomic_qPochhammer_ratio (a := ((d + 1 : ℕ) : ℤ)) (k := k)
        hm_gt1 hd0 hcop_dm fun j _ ↦ by
          have := mul_nonneg (Int.natCast_nonneg d) (Int.natCast_nonneg j); omega
      have hr2 := isQLocalAt_cyclotomic_qPochhammer_ratio (a := (1 : ℤ)) (k := k)
        hm_gt1 hd0 hcop_dm fun j _ ↦ by
          have := mul_nonneg (Int.natCast_nonneg d) (Int.natCast_nonneg j); omega
      have hr3 := isQLocalAt_cyclotomic_qPochhammer_ratio (a := (1 : ℤ) - (d : ℤ)) (k := k)
        hm_gt1 hd0 hcop_dm fun j _ ↦ by
          rcases j with _ | j
          · simp; omega
          · have := mul_nonneg (Int.natCast_nonneg d) (Int.natCast_nonneg j)
            push_cast; nlinarith [show (2 : ℤ) ≤ d by exact_mod_cast hd]
      have hqk : RatFunc.IsQLocalAt (Polynomial.cyclotomic m ℚ) (Q ^ k) := by
        dsimp only [Q, q]; rw [q_zpow_pow]
        exact RatFunc.isQLocalAt_iff_isCoprime_denom.mpr (isCoprime_cyclotomic_X_zpow m _).2.symm
      exact (((hr1.pow _).mul hr2).mul hr3).mul hqk
    simpa only [zero_mul] using hpref_mod.mul_right hsum_loc

end WangLiTang

end Papers.arxiv_2304_00960

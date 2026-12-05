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

public import Papers.arxiv_2304_00960.Bridge
import PaperLib.Analysis.QCalculus.KarlssonMinton

import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Auxiliary $q$-Supercongruences for $d = 2$ and $d = 3$ (`arXiv:2304.00960`)

Formalization of the $d = 2$ and $d = 3$ $q$-supercongruence inputs used in Section 2 of He and
Wang (`arXiv:2304.00960`), *Two curious $q$-supercongruences and their extensions*.

## Main declarations

* `Papers.arxiv_2304_00960.guo_p9_d2`: quadratic-modulus $q$-supercongruence for
  $(q^3, q^{-1}; q^2)_k / (q^2; q^2)_k^2$.
* `Papers.arxiv_2304_00960.guo_1_1_d2`: $d = 2$ case of the $(q; q^2)_k^2 / (q^2; q^2)_k^2$
  $q$-supercongruence.
* `Papers.arxiv_2304_00960.cong_two_four`: vanishing modulo $\Phi_n(q)^2$ for
  $(q, q^{-1}; q^2)_k q^{2k} / (q^2; q^2)_k^2$.
* `Papers.arxiv_2304_00960.guo_odd_d3`: $d = 3$ case of the odd-$d$ congruence modulo
  $\Phi_n(q)^2$.

## Source correspondence

* `main.tex`:
  - Cited congruence from Guo (`\cite[p. 9]{Guoqdrrama2022}`, used in `(2.12)` / `\eqref{231}`,
    `main.tex:308`): `guo_p9_d2`.
  - `d = 2` case of `(1.3)` (`\eqref{aa}`, `main.tex:116-117, 308`): `guo_1_1_d2`.
  - Congruence `(2.10)` (`\eqref{22}`, `main.tex:298-300`, deduced via `(2.12)` for
    Theorem 1.3 ): `cong_two_four`.
  - `d = 3` case of `(1.4)` (`\eqref{odd}`, `main.tex:126-128`, used in `(2.13)` / `\eqref{232}`
    at `main.tex:318`): `guo_odd_d3`.
-/

public section

namespace Papers.arxiv_2304_00960

open PaperLib

/-! ### Shared arithmetic, coprimality, and Karlsson--Minton helpers -/

section Helpers

private lemma q_zpow_add (a b : ℤ) :
    (RatFunc.X : RatFunc ℚ) ^ a * (RatFunc.X : RatFunc ℚ) ^ b =
      (RatFunc.X : RatFunc ℚ) ^ (a + b) := (zpow_add₀ RatFunc.X_ne_zero a b).symm

private lemma q_zpow_pow (a : ℤ) (k : ℕ) :
    ((RatFunc.X : RatFunc ℚ) ^ a) ^ k = (RatFunc.X : RatFunc ℚ) ^ (a * (k : ℤ)) := by
  rw [← zpow_natCast ((RatFunc.X : RatFunc ℚ) ^ a) k, ← zpow_mul]

private lemma two_mul_choose_two_int (k : ℕ) :
    (2 : ℤ) * ((k.choose 2 : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
  rw [Nat.choose_two_right]
  have h := Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
  rcases k with _ | k; · simp
  simp only [Nat.add_sub_cancel] at h ⊢
  have h' : (2 : ℤ) * (((k + 1) * k / 2 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) * (k : ℤ) := by
    exact_mod_cast h
  rw [h']; push_cast; ring

private lemma q2_km_factor (K : ℕ) :
    ((RatFunc.X : RatFunc ℚ) ^ (2 : ℤ)) ^ K * ((RatFunc.X : RatFunc ℚ) ^ (2 : ℤ)) ^ K.choose 2 =
      (RatFunc.X : RatFunc ℚ) ^ ((K : ℤ) * ((K : ℤ) + 1)) := by
  rw [q_zpow_pow, q_zpow_pow, q_zpow_add]; congr 1; linarith [two_mul_choose_two_int K]

private lemma dvd_succ_and_coprime_of_modeq {d n : ℕ} (hp : d.Prime)
    (hmod : (n : ℤ) ≡ -(1 : ℤ) [ZMOD d]) : d ∣ n + 1 ∧ d.Coprime n := by
  have hdvd : d ∣ n + 1 :=
    Int.natCast_dvd_natCast.mp (by simpa [sub_neg_eq_add] using hmod.symm.dvd)
  exact ⟨hdvd, Nat.coprime_of_dvd fun p hpp hpd hpn ↦ by
    rw [(Nat.dvd_prime hp).mp hpd |>.resolve_left hpp.ne_one] at hpn
    exact hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right hpn).mp hdvd))⟩

private lemma qPochhammer_base_ne_zero {d : ℕ} (hd : 0 < d) (len : ℕ) :
    TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ))
      ((RatFunc.X : RatFunc ℚ) ^ (d : ℤ)) len ≠ 0 :=
  qPochhammer_X_zpow_ne_zero fun i _ ↦ (Int.add_pos_of_pos_of_nonneg (Int.natCast_pos.mpr hd)
    (mul_nonneg (Int.natCast_nonneg d) (Int.natCast_nonneg i))).ne'

private lemma isCoprime_num_denom_pow {P : Polynomial ℚ} {x : RatFunc ℚ}
    (hnum : IsCoprime P x.num) (hden : IsCoprime P x.denom) :
    ∀ m : ℕ, IsCoprime P (x ^ m).num ∧ IsCoprime P (x ^ m).denom
  | 0 => by simp [isCoprime_one_right]
  | m + 1 => by
    rw [pow_succ]; have ih := isCoprime_num_denom_pow hnum hden m
    exact isCoprime_num_denom_mul ih.1 ih.2 hnum hden

private lemma isCoprime_denom_mul {P : Polynomial ℚ} {x y : RatFunc ℚ}
    (hx : IsCoprime P x.denom) (hy : IsCoprime P y.denom) :
    IsCoprime P (x * y).denom :=
  (RatFunc.isQLocalAt_iff_isCoprime_denom.mp
    ((RatFunc.isQLocalAt_iff_isCoprime_denom.mpr hx.symm).mul
      (RatFunc.isQLocalAt_iff_isCoprime_denom.mpr hy.symm))).symm

private lemma neg_one_pow_denom_coprime (P : Polynomial ℚ) (k : ℕ) :
    IsCoprime P ((-1 : RatFunc ℚ) ^ k).denom :=
  (RatFunc.isQLocalAt_iff_isCoprime_denom.mp ((RatFunc.isQLocalAt_one P).neg.pow k)).symm

private lemma km_one_block {K : Type*} [Field K] {Q : K} (hQ0 : Q ≠ 0) {N n : ℕ}
    (hNn : N < n) (hqN : TauCeti.qPochhammer Q Q N ≠ 0) :
    (∑ k ∈ Finset.range n,
      (TauCeti.qPochhammer (Q * Q ^ N) Q k * TauCeti.qPochhammer ((Q ^ N)⁻¹) Q k * Q ^ k) /
        TauCeti.qPochhammer Q Q k ^ 2) = (-1 : K) ^ N * Q ^ N * Q ^ (N.choose 2) := by
  have htrunc : (∑ k ∈ Finset.range n,
      (TauCeti.qPochhammer (Q * Q ^ N) Q k * TauCeti.qPochhammer ((Q ^ N)⁻¹) Q k * Q ^ k) /
        TauCeti.qPochhammer Q Q k ^ 2) = ∑ k ∈ Finset.range (N + 1),
      TauCeti.qPochhammer ((Q ^ N)⁻¹) Q k * (∏ _i : Fin 1, TauCeti.qPochhammer (Q * Q ^ N) Q k) /
        (TauCeti.qPochhammer Q Q k * ∏ _i : Fin 1, TauCeti.qPochhammer Q Q k) * Q ^ k := by
    rw [← Finset.sum_subset (Finset.range_mono (by omega : N + 1 ≤ n))]
    · exact Finset.sum_congr rfl fun k _ ↦ by simp only [Fin.prod_univ_one]; ring
    · intro k hk hkn; simp only [Finset.mem_range, not_lt] at hk hkn
      rw [TauCeti.qPochhammer_eq_zero_iff.mpr ⟨N, hkn, inv_mul_cancel₀ (pow_ne_zero N hQ0)⟩,
        mul_zero, zero_mul, zero_div]
  rw [htrunc, QCalculus.karlssonMinton_sum hQ0 (fun _ : Fin 1 ↦ Q) (fun _ : Fin 1 ↦ N)
    (by simp) hqN (fun _ ↦ hqN)]
  simp only [Fin.prod_univ_one, Fin.sum_univ_one]; field_simp [hqN]

end Helpers

/-! ### Auxiliary congruences for $d = 2$: `guo_p9_d2`, `guo_1_1_d2`, and `cong_two_four` -/

section DegreeTwo

private noncomputable def d2Sum (c₁ c₂ : RatFunc ℚ) (n : ℕ) (a : RatFunc ℚ) : RatFunc ℚ :=
  let Q : RatFunc ℚ := RatFunc.X ^ (2 : ℤ)
  ∑ k ∈ Finset.range n,
    (TauCeti.qPochhammer (a * c₁) Q k * TauCeti.qPochhammer (a⁻¹ * c₂) Q k * Q ^ k) /
      TauCeti.qPochhammer Q Q k ^ 2

private lemma d2Sum_eq_km {c₁ c₂ a : RatFunc ℚ} {n K : ℕ} (hKn : K < n)
    (h : (a * c₁ = (RatFunc.X ^ (2 : ℤ)) * (RatFunc.X ^ (2 : ℤ)) ^ K ∧
          a⁻¹ * c₂ = ((RatFunc.X ^ (2 : ℤ)) ^ K)⁻¹) ∨
         (a * c₁ = ((RatFunc.X ^ (2 : ℤ)) ^ K)⁻¹ ∧
          a⁻¹ * c₂ = (RatFunc.X ^ (2 : ℤ)) * (RatFunc.X ^ (2 : ℤ)) ^ K)) :
    d2Sum c₁ c₂ n a =
      (-1 : RatFunc ℚ) ^ K * (RatFunc.X : RatFunc ℚ) ^ ((K : ℤ) * ((K : ℤ) + 1)) := by
  have hqK : TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (2 : ℤ))
      ((RatFunc.X : RatFunc ℚ) ^ (2 : ℤ)) K ≠ 0 := qPochhammer_base_ne_zero (d := 2) (by decide) K
  dsimp only [d2Sum]; rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [h1, h2]
    rw [km_one_block (zpow_ne_zero 2 RatFunc.X_ne_zero) hKn hqK, mul_assoc, q2_km_factor]
  · simp only [h1, h2, mul_comm (TauCeti.qPochhammer (((RatFunc.X ^ (2 : ℤ)) ^ K)⁻¹) _ _)]
    rw [km_one_block (zpow_ne_zero 2 RatFunc.X_ne_zero) hKn hqK, mul_assoc, q2_km_factor]

private noncomputable def twoFactorSumPoly (c₁ c₂ Q : RatFunc ℚ) (n : ℕ) :
    Polynomial (RatFunc ℚ) :=
  ∑ k ∈ Finset.range n, Polynomial.C (Q ^ k / TauCeti.qPochhammer Q Q k ^ 2) *
    (∏ j ∈ Finset.range k, (1 - Polynomial.C (c₁ * Q ^ j) * Polynomial.X) *
      (Polynomial.X - Polynomial.C (c₂ * Q ^ j))) * Polynomial.X ^ (n - 1 - k)

private lemma twoFactorSumPoly_eval {c₁ c₂ Q : RatFunc ℚ} {n : ℕ} (hn : 1 ≤ n)
    {a : RatFunc ℚ} (ha : a ≠ 0) :
    (twoFactorSumPoly c₁ c₂ Q n).eval a = a ^ (n - 1) * ∑ k ∈ Finset.range n,
      (TauCeti.qPochhammer (a * c₁) Q k * TauCeti.qPochhammer (a⁻¹ * c₂) Q k * Q ^ k) /
        TauCeti.qPochhammer Q Q k ^ 2 := by
  have hev : ∀ s : Finset ℕ, ∀ f : ℕ → Polynomial (RatFunc ℚ), (∑ k ∈ s, f k).eval a =
      ∑ k ∈ s, (f k).eval a := fun s f ↦ map_sum (Polynomial.evalRingHom a) f s
  rw [twoFactorSumPoly, hev, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k < n := Finset.mem_range.mp hk
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_pow, Finset.prod_mul_distrib]
  have h1 : (∏ j ∈ Finset.range k, (1 - c₁ * Q ^ j * a)) = TauCeti.qPochhammer (a * c₁) Q k := by
    rw [TauCeti.qPochhammer_def]; exact Finset.prod_congr rfl fun j _ ↦ by ring
  have h2 : (∏ j ∈ Finset.range k, (a - c₂ * Q ^ j)) =
      a ^ k * TauCeti.qPochhammer (a⁻¹ * c₂) Q k := by
    rw [show a ^ k * TauCeti.qPochhammer (a⁻¹ * c₂) Q k =
          (∏ _j ∈ Finset.range k, a) * ∏ j ∈ Finset.range k, (1 - a⁻¹ * c₂ * Q ^ j) by
        rw [Finset.prod_const, Finset.card_range, TauCeti.qPochhammer_def],
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by field_simp [ha]
  rw [h1, h2, ← show a ^ k * a ^ (n - 1 - k) = a ^ (n - 1) by
    rw [← pow_add, show k + (n - 1 - k) = n - 1 by omega]]; ring

private lemma twoFactorSumPoly_coeffDenomCoprime {n : ℕ} (hcop : Nat.Coprime 2 n)
    {c₁ c₂ : RatFunc ℚ} (hc₁ : IsCoprime (Polynomial.cyclotomic n ℚ) c₁.denom)
    (hc₂ : IsCoprime (Polynomial.cyclotomic n ℚ) c₂.denom) :
    CoeffDenomCoprime (Polynomial.cyclotomic n ℚ)
      (twoFactorSumPoly c₁ c₂ ((RatFunc.X : RatFunc ℚ) ^ (2 : ℤ)) n) := by
  let P := Polynomial.cyclotomic n ℚ; let Q : RatFunc ℚ := (RatFunc.X : RatFunc ℚ) ^ (2 : ℤ)
  have hQ_pow : ∀ j : ℕ, IsCoprime P (Q ^ j).denom := fun j ↦ by
    rw [show Q ^ j = (RatFunc.X : RatFunc ℚ) ^ ((2 : ℤ) * (j : ℤ)) from q_zpow_pow 2 j]
    exact (isCoprime_cyclotomic_X_zpow n _).2
  refine coeffDenomCoprime_sum _ _ fun k hk ↦ ?_
  have hb := isCoprime_cyclotomic_qPochhammer_base hcop (Finset.mem_range.mp hk)
  have hinv : IsCoprime P ((TauCeti.qPochhammer Q Q k ^ 2)⁻¹).denom :=
    (isCoprime_num_denom_pow hb.1 hb.2 2).1.of_isCoprime_of_dvd_right
      (RatFunc.denom_inv_dvd (TauCeti.qPochhammer Q Q k ^ 2))
  have hcoef : IsCoprime P (Q ^ k / TauCeti.qPochhammer Q Q k ^ 2).denom := by
    rw [div_eq_mul_inv]; exact isCoprime_denom_mul (hQ_pow k) hinv
  refine ((coeffDenomCoprime_C hcoef).mul (coeffDenomCoprime_prod _ _ fun j _ ↦ ?_)).mul
    (coeffDenomCoprime_X_pow P _)
  exact ((coeffDenomCoprime_one P).sub ((coeffDenomCoprime_C
      (isCoprime_denom_mul hc₁ (hQ_pow j))).mul (coeffDenomCoprime_X P))).mul
    ((coeffDenomCoprime_X P).sub (coeffDenomCoprime_C (isCoprime_denom_mul hc₂ (hQ_pow j))))

private lemma qModEq_d2_twoFactor {n : ℕ} (hn : 3 ≤ n) (hmod : (n : ℤ) ≡ -(1 : ℤ) [ZMOD 2])
    {c₁ c₂ c : RatFunc ℚ} (p : ℕ)
    (hc₁ : IsCoprime (Polynomial.cyclotomic n ℚ) c₁.denom)
    (hc₂ : IsCoprime (Polynomial.cyclotomic n ℚ) c₂.denom)
    (hc : IsCoprime (Polynomial.cyclotomic n ℚ) c.denom)
    (hpos : d2Sum c₁ c₂ n (RatFunc.X ^ (n : ℤ)) = c * (RatFunc.X ^ (n : ℤ)) ^ p)
    (hneg : d2Sum c₁ c₂ n (RatFunc.X ^ (-(n : ℤ))) = c * (RatFunc.X ^ (-(n : ℤ))) ^ p) :
    RatFunc.QModEq (Polynomial.cyclotomic n ℚ ^ 2) (d2Sum c₁ c₂ n 1) c := by
  let F : Polynomial (RatFunc ℚ) :=
    twoFactorSumPoly c₁ c₂ (RatFunc.X ^ (2 : ℤ)) n - Polynomial.C c * Polynomial.X ^ (n - 1 + p)
  have hcop : CoeffDenomCoprime (Polynomial.cyclotomic n ℚ) F :=
    (twoFactorSumPoly_coeffDenomCoprime
        (dvd_succ_and_coprime_of_modeq Nat.prime_two hmod).2 hc₁ hc₂).sub
      ((coeffDenomCoprime_C hc).mul (coeffDenomCoprime_X_pow _ _))
  have hev_z (z : ℤ) (hz : d2Sum c₁ c₂ n ((RatFunc.X : RatFunc ℚ) ^ z) =
      c * ((RatFunc.X : RatFunc ℚ) ^ z) ^ p) : F.eval ((RatFunc.X : RatFunc ℚ) ^ z) = 0 := by
    dsimp only [d2Sum] at hz
    simp only [F, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X,
      twoFactorSumPoly_eval (by omega : 1 ≤ n) (zpow_ne_zero z RatFunc.X_ne_zero), hz]
    rw [pow_add]; ring
  have hres := qModEq_cyclotomic_sq_of_roots (by omega : 1 ≤ n) F hcop
    (hev_z n hpos) (hev_z (-n) hneg)
  have hev1 : F.eval 1 = d2Sum c₁ c₂ n 1 - c := by
    simp only [F, d2Sum, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one,
      twoFactorSumPoly_eval (by omega : 1 ≤ n) one_ne_zero, inv_one, one_mul]
  rw [hev1, RatFunc.qModEq_iff_isCoprime_denom_and_dvd_num, sub_zero] at hres
  exact RatFunc.qModEq_iff_isCoprime_denom_and_dvd_num.mpr hres

/-- Quadratic-modulus $q$-supercongruence modulo $\Phi_n(q)^2$: for every integer $n \ge 3$ with
$n \equiv -1 \pmod 2$,
$\sum_{k=0}^{n-1} \frac{(q^3, q^{-1}; q^2)_k q^{2k}}{(q^2; q^2)_k^2}
\equiv (-1)^{(n+1)/2} q^{(n^2+3)/4} \pmod{\Phi_n(q)^2}$. -/
theorem guo_p9_d2 {n : ℕ} (hn : 3 ≤ n) (hmod : (n : ℤ) ≡ -(1 : ℤ) [ZMOD 2]) :
    RatFunc.QModEq (Polynomial.cyclotomic n ℚ ^ 2)
      (∑ k ∈ Finset.range n,
        (TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (3 : ℤ))
            ((RatFunc.X : RatFunc ℚ) ^ (2 : ℤ)) k *
          TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (-1 : ℤ))
            ((RatFunc.X : RatFunc ℚ) ^ (2 : ℤ)) k * ((RatFunc.X : RatFunc ℚ) ^ (2 : ℤ)) ^ k) /
        TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (2 : ℤ))
          ((RatFunc.X : RatFunc ℚ) ^ (2 : ℤ)) k ^ 2)
      ((-1 : RatFunc ℚ) ^ ((n + 1) / 2) *
        (RatFunc.X : RatFunc ℚ) ^ (((n ^ 2 + 3) / 4 : ℕ) : ℤ)) := by
  let q : RatFunc ℚ := RatFunc.X; let N := (n + 1) / 2
  have hn1 : n + 1 = 2 * N :=
    (Nat.mul_div_cancel' (dvd_succ_and_coprime_of_modeq Nat.prime_two hmod).1).symm
  have hnz : (n : ℤ) = 2 * (N : ℤ) - 1 := by omega
  have hdiv4 : (((n ^ 2 + 3) / 4 : ℕ) : ℤ) = (N : ℤ) ^ 2 - (N : ℤ) + 1 := by
    have h4 : n ^ 2 + 3 = 4 * (N ^ 2 - N + 1) := by
      zify [show N ≤ N ^ 2 by nlinarith, show 1 ≤ 2 * N by omega]; rw [hnz]; ring
    rw [h4, Nat.mul_div_right _ (by decide)]; zify [show N ≤ N ^ 2 by nlinarith]
  have hres := qModEq_d2_twoFactor hn hmod (c₁ := q ^ (3 : ℤ)) (c₂ := q ^ (-1 : ℤ))
    (c := (-1 : RatFunc ℚ) ^ N * q ^ (((n ^ 2 + 3) / 4 : ℕ) : ℤ)) 1
    (isCoprime_cyclotomic_X_zpow n 3).2 (isCoprime_cyclotomic_X_zpow n (-1)).2
    (isCoprime_denom_mul (neg_one_pow_denom_coprime _ N) (isCoprime_cyclotomic_X_zpow n _).2)
    ?_ ?_
  · simpa only [d2Sum, inv_one, one_mul] using hres
  · rw [d2Sum_eq_km (by omega : N < n) (.inl ⟨?_, ?_⟩), pow_one,
      mul_assoc ((-1 : RatFunc ℚ) ^ N), show q = RatFunc.X from rfl, q_zpow_add]
    · congr 2; rw [hdiv4, hnz]; ring
    · rw [q_zpow_pow, q_zpow_add, q_zpow_add]; congr 1; omega
    · rw [← zpow_neg, q_zpow_pow, ← zpow_neg, q_zpow_add]; congr 1; omega
  · let N' := (n - 3) / 2
    rw [d2Sum_eq_km (by omega : N' < n) (.inr ⟨?_, ?_⟩), pow_one,
      show (-1 : RatFunc ℚ) ^ N' = (-1 : RatFunc ℚ) ^ N by
        rw [show N = N' + 2 by omega, pow_add]; norm_num,
      mul_assoc ((-1 : RatFunc ℚ) ^ N), show q = RatFunc.X from rfl, q_zpow_add]
    · congr 2; rw [hdiv4, show (N' : ℤ) = (N : ℤ) - 2 by omega, hnz]; ring
    · rw [q_zpow_pow, ← zpow_neg, q_zpow_add]; congr 1; omega
    · rw [← zpow_neg, neg_neg, q_zpow_pow, q_zpow_add, q_zpow_add]; congr 1; omega

/-- Base-`q^2` quadratic $q$-supercongruence modulo $\Phi_n(q)^2$: for every integer $n \ge 3$
with $n \equiv -1 \pmod 2$,
$\sum_{k=0}^{n-1} \frac{(q; q^2)_k^2 q^{2k}}{(q^2; q^2)_k^2}
\equiv (-1)^{(n-1)/2} q^{(n^2-1)/4} \pmod{\Phi_n(q)^2}$. -/
theorem guo_1_1_d2 {n : ℕ} (hn : 3 ≤ n) (hmod : (n : ℤ) ≡ -(1 : ℤ) [ZMOD 2]) :
    RatFunc.QModEq (Polynomial.cyclotomic n ℚ ^ 2)
      (∑ k ∈ Finset.range n,
        (TauCeti.qPochhammer (RatFunc.X : RatFunc ℚ) ((RatFunc.X : RatFunc ℚ) ^ (2 : ℤ)) k ^ 2 *
          ((RatFunc.X : RatFunc ℚ) ^ (2 : ℤ)) ^ k) /
        TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (2 : ℤ))
          ((RatFunc.X : RatFunc ℚ) ^ (2 : ℤ)) k ^ 2)
      ((-1 : RatFunc ℚ) ^ ((n - 1) / 2) *
        (RatFunc.X : RatFunc ℚ) ^ (((n ^ 2 - 1) / 4 : ℕ) : ℤ)) := by
  let q : RatFunc ℚ := RatFunc.X
  have hq1 : q = (RatFunc.X : RatFunc ℚ) ^ (1 : ℤ) := (zpow_one _).symm
  have hdvd := (dvd_succ_and_coprime_of_modeq Nat.prime_two hmod).1
  let M := (n - 1) / 2; have hn1 : n = 2 * M + 1 := by omega
  have hdiv4 : (((n ^ 2 - 1) / 4 : ℕ) : ℤ) = (M : ℤ) * ((M : ℤ) + 1) := by
    have h4 : n ^ 2 - 1 = 4 * (M * (M + 1)) := by rw [hn1]; ring_nf; omega
    rw [h4, Nat.mul_div_right _ (by decide)]; push_cast; ring
  have hres := qModEq_d2_twoFactor hn hmod (c₁ := q) (c₂ := q)
    (c := (-1 : RatFunc ℚ) ^ M * q ^ (((n ^ 2 - 1) / 4 : ℕ) : ℤ)) 0
    (by simpa only [zpow_one] using (isCoprime_cyclotomic_X_zpow n 1).2)
    (by simpa only [zpow_one] using (isCoprime_cyclotomic_X_zpow n 1).2)
    (isCoprime_denom_mul (neg_one_pow_denom_coprime _ M) (isCoprime_cyclotomic_X_zpow n _).2)
    ?_ ?_
  · simpa only [d2Sum, inv_one, one_mul, sq] using hres
  · rw [d2Sum_eq_km (by omega : M < n) (.inl ⟨?_, ?_⟩), pow_zero, mul_one, hdiv4]
    · rw [hq1, q_zpow_pow, q_zpow_add, q_zpow_add]; congr 1; omega
    · rw [hq1, ← zpow_neg, q_zpow_pow, ← zpow_neg, q_zpow_add]; congr 1; omega
  · rw [d2Sum_eq_km (by omega : M < n) (.inr ⟨?_, ?_⟩), pow_zero, mul_one, hdiv4]
    · rw [hq1, q_zpow_pow, ← zpow_neg, q_zpow_add]; congr 1; omega
    · rw [hq1, ← zpow_neg, neg_neg, q_zpow_pow, q_zpow_add, q_zpow_add]; congr 1; omega

/-- Vanishing $q$-supercongruence modulo $\Phi_n(q)^2$ for base $q^2$: for every integer
$n \ge 3$ with $n \equiv -1 \pmod 2$,
$\sum_{k=0}^{n-1} \frac{(q, q^{-1}; q^2)_k q^{2k}}{(q^2; q^2)_k^2}
\equiv 0 \pmod{\Phi_n(q)^2}$. -/
theorem cong_two_four {n : ℕ} (hn : 3 ≤ n) (hmod : (n : ℤ) ≡ -(1 : ℤ) [ZMOD 2]) :
    RatFunc.QModEq (Polynomial.cyclotomic n ℚ ^ 2)
      (∑ k ∈ Finset.range n,
        (TauCeti.qPochhammer (RatFunc.X : RatFunc ℚ) ((RatFunc.X : RatFunc ℚ) ^ (2 : ℤ)) k *
          TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (-1 : ℤ))
            ((RatFunc.X : RatFunc ℚ) ^ (2 : ℤ)) k * ((RatFunc.X : RatFunc ℚ) ^ (2 : ℤ)) ^ k) /
        TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (2 : ℤ))
          ((RatFunc.X : RatFunc ℚ) ^ (2 : ℤ)) k ^ 2) 0 := by
  let q : RatFunc ℚ := RatFunc.X
  have h1q_ne : 1 - q ≠ 0 := by
    simpa only [zpow_one] using one_sub_ratFunc_X_zpow_ne_zero one_ne_zero
  have hrel := sum_lemma1_thm3_thm4_rel (K := RatFunc ℚ) (q := q) RatFunc.X_ne_zero h1q_ne 2 1 n
    (by decide) (by decide) (by simpa using h1q_ne)
    (fun j ↦ one_sub_ratFunc_X_zpow_ne_zero (z := ((2 * j + 1 : ℕ) : ℤ)) (by omega))
  have hq2 : QAnalogue.qInt q 2 = 1 + q := by rw [QAnalogue.qInt_succ,
    QAnalogue.qInt_succ, QAnalogue.qInt_zero, zero_add, pow_zero, pow_one]
  simp only [Nat.reduceAdd, Nat.reduceSub, pow_one, pow_zero, one_mul, mul_one,
    hq2, QAnalogue.qInt_one_right, div_one, Nat.cast_ofNat, Nat.cast_one] at hrel
  rw [show (1 : ℤ) - 2 = -1 by norm_num, zpow_one] at hrel
  have hsum_mod :=
    (guo_p9_d2 hn hmod).add ((guo_1_1_d2 hn hmod).mul_left (RatFunc.isQLocalAt_X _))
  have hrhs_zero : (-1 : RatFunc ℚ) ^ ((n + 1) / 2) * q ^ (((n ^ 2 + 3) / 4 : ℕ) : ℤ) +
      q * ((-1 : RatFunc ℚ) ^ ((n - 1) / 2) * q ^ (((n ^ 2 - 1) / 4 : ℕ) : ℤ)) = 0 := by
    obtain ⟨m, hm⟩ := (dvd_succ_and_coprime_of_modeq Nat.prime_two hmod).1
    rcases m with _ | m; · omega
    have hn1 : n = 2 * m + 1 := by omega
    have hsq : n ^ 2 - 1 = 4 * (m * (m + 1)) := by rw [hn1]; ring_nf; omega
    have hsq2 : n ^ 2 + 3 = 4 * (m * (m + 1) + 1) := by rw [hn1]; ring
    have hexp : (((n ^ 2 + 3) / 4 : ℕ) : ℤ) = 1 + (((n ^ 2 - 1) / 4 : ℕ) : ℤ) := by
      rw [hsq, hsq2, Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide)]
      push_cast; ring
    rw [show (n + 1) / 2 = (n - 1) / 2 + 1 by omega, pow_succ, hexp, ← q_zpow_add, zpow_one]; ring
  have h1q_cop : IsCoprime (Polynomial.cyclotomic n ℚ ^ 2) (1 + q).num ∧
      IsCoprime (Polynomial.cyclotomic n ℚ ^ 2) (1 + q).denom := by
    have heq : 1 + q = algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.cyclotomic 2 ℚ) /
        algebraMap (Polynomial ℚ) (RatFunc ℚ) 1 := by
      rw [Polynomial.cyclotomic_two, map_add, map_one, RatFunc.algebraMap_X, div_one, add_comm]
    exact isCoprime_num_denom_div one_ne_zero
      ((Polynomial.cyclotomic.isCoprime_rat (by omega : n ≠ 2)).pow_left) isCoprime_one_right heq
  exact qModEq_cancel_left h1q_cop.1
    ((hsum_mod.congr (by rw [hrel]; ring) hrhs_zero).congr rfl (mul_zero (1 + q)).symm)

end DegreeTwo

/-! ### Auxiliary $d = 3$ congruence: `guo_odd_d3` -/

section DegreeThree

private lemma d3_modeq_split {n : ℕ} (hmod : (n : ℤ) ≡ -(1 : ℤ) [ZMOD 3]) :
    n + 1 = 3 * ((n + 1) / 3) ∧ (n : ℤ) = 3 * (((n + 1) / 3 : ℕ) : ℤ) - 1 :=
  let h := (Nat.mul_div_cancel' (dvd_succ_and_coprime_of_modeq Nat.prime_three hmod).1).symm
  ⟨h, by omega⟩

private lemma d3_denom_ne_zero {n : ℕ} (hmod : (n : ℤ) ≡ -(1 : ℤ) [ZMOD 3])
    {z : ℤ} (hz : z = n ∨ z = -(n : ℤ)) {k : ℕ} :
    TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ z * (RatFunc.X : RatFunc ℚ) ^ (3 : ℤ))
      ((RatFunc.X : RatFunc ℚ) ^ (3 : ℤ)) k ≠ 0 := by
  rw [q_zpow_add]; refine qPochhammer_X_zpow_ne_zero fun j _ h0 ↦ ?_
  have hdvd : (3 : ℤ) ∣ (n : ℤ) + 1 := by simpa [sub_neg_eq_add] using hmod.symm.dvd
  obtain ⟨m, hm⟩ := hdvd; push_cast at h0; rcases hz with rfl | rfl <;> omega

private lemma km_two_block {K : Type*} [Field K] {Q : K} (hQ0 : Q ≠ 0) {N n n₁ n₂ : ℕ}
    (hNn : N < n) (hsum : n₁ + n₂ = N) {b₁ b₂ : K}
    (hqN : TauCeti.qPochhammer Q Q N ≠ 0)
    (hb₁ : TauCeti.qPochhammer b₁ Q N ≠ 0) (hb₂ : TauCeti.qPochhammer b₂ Q N ≠ 0) :
    (∑ k ∈ Finset.range n,
      (TauCeti.qPochhammer ((Q ^ N)⁻¹) Q k * TauCeti.qPochhammer (b₁ * Q ^ n₁) Q k *
        TauCeti.qPochhammer (b₂ * Q ^ n₂) Q k * Q ^ k) /
      (TauCeti.qPochhammer Q Q k * TauCeti.qPochhammer b₁ Q k * TauCeti.qPochhammer b₂ Q k)) =
      (-1 : K) ^ N * (TauCeti.qPochhammer Q Q N * (b₁ ^ n₁ * b₂ ^ n₂)) /
        (TauCeti.qPochhammer b₁ Q n₁ * TauCeti.qPochhammer b₂ Q n₂) *
        Q ^ (n₁.choose 2 + n₂.choose 2) := by
  let b : Fin 2 → K := ![b₁, b₂]; let nv : Fin 2 → ℕ := ![n₁, n₂]
  have htrunc : (∑ k ∈ Finset.range n,
      (TauCeti.qPochhammer ((Q ^ N)⁻¹) Q k * TauCeti.qPochhammer (b₁ * Q ^ n₁) Q k *
        TauCeti.qPochhammer (b₂ * Q ^ n₂) Q k * Q ^ k) /
      (TauCeti.qPochhammer Q Q k * TauCeti.qPochhammer b₁ Q k * TauCeti.qPochhammer b₂ Q k)) =
      ∑ k ∈ Finset.range (N + 1), TauCeti.qPochhammer ((Q ^ N)⁻¹) Q k *
        (∏ i : Fin 2, TauCeti.qPochhammer (b i * Q ^ nv i) Q k) /
        (TauCeti.qPochhammer Q Q k * ∏ i : Fin 2, TauCeti.qPochhammer (b i) Q k) * Q ^ k := by
    rw [← Finset.sum_subset (Finset.range_mono (by omega : N + 1 ≤ n))]
    · exact Finset.sum_congr rfl fun k _ ↦ by
        simp only [Fin.prod_univ_two, b, nv, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    · intro k hk hkn; simp only [Finset.mem_range, not_lt] at hk hkn
      rw [TauCeti.qPochhammer_eq_zero_iff.mpr ⟨N, hkn, inv_mul_cancel₀ (pow_ne_zero N hQ0)⟩,
        zero_mul, zero_mul, zero_mul, zero_div]
  rw [htrunc, QCalculus.karlssonMinton_sum hQ0 b nv (by simpa [nv, Fin.sum_univ_two] using hsum)
    hqN fun i ↦ by fin_cases i <;> simpa [b] using ‹_›]
  simp only [Fin.prod_univ_two, Fin.sum_univ_two, b, nv, Matrix.cons_val_zero,
    Matrix.cons_val_one]

private noncomputable def d3Sum (n : ℕ) (a : RatFunc ℚ) : RatFunc ℚ :=
  let q : RatFunc ℚ := RatFunc.X; let Q := q ^ (3 : ℤ)
  ∑ k ∈ Finset.range n,
    (TauCeti.qPochhammer (a ^ (2 : ℤ) * q ^ (-2 : ℤ)) Q k *
      TauCeti.qPochhammer (a ^ (-2 : ℤ) * q ^ (4 : ℤ)) Q k *
      TauCeti.qPochhammer (q ^ (4 : ℤ)) Q k * Q ^ k) /
    (TauCeti.qPochhammer Q Q k * TauCeti.qPochhammer (a * Q) Q k *
      TauCeti.qPochhammer (a⁻¹ * Q) Q k)

private noncomputable def d3Tail (n : ℕ) (a : RatFunc ℚ) : RatFunc ℚ :=
  let q : RatFunc ℚ := RatFunc.X; let Q := q ^ (3 : ℤ); let m := (n + 1) / 3
  (q - a ^ (-2 : ℤ)) * (1 - q ^ (2 : ℤ) * a ^ (-2 : ℤ)) * TauCeti.qPochhammer Q Q (n - 1 - m) *
    q ^ (3 * (m : ℤ) ^ 2 + 3 * (m : ℤ) - 1) /
    (TauCeti.qPochhammer (a * Q) Q m * TauCeti.qPochhammer (a⁻¹ * Q) Q m)

private noncomputable def d3FracNum (n : ℕ) : Option (Fin n) → Polynomial (RatFunc ℚ)
  | some i => let q : RatFunc ℚ := RatFunc.X; let Q := q ^ (3 : ℤ)
    (qZPochhammerPair (q ^ (-2 : ℤ)) 2 Q i.1).1 * (qZPochhammerPair (q ^ (4 : ℤ)) (-2) Q i.1).1 *
      (qZPochhammerPair Q 1 Q i.1).2 * (qZPochhammerPair Q (-1) Q i.1).2 *
      Polynomial.C (TauCeti.qPochhammer (q ^ (4 : ℤ)) Q i.1 * Q ^ i.1)
  | none => let q : RatFunc ℚ := RatFunc.X; let Q := q ^ (3 : ℤ); let m := (n + 1) / 3
    (-((Polynomial.C q * Polynomial.X ^ 2 - 1) *
        (Polynomial.X ^ 2 - Polynomial.C (q ^ (2 : ℤ))))) * (qZPochhammerPair Q 1 Q m).2 *
      (qZPochhammerPair Q (-1) Q m).2 *
      Polynomial.C (TauCeti.qPochhammer Q Q (n - 1 - m) * q ^ (3 * (m : ℤ) ^ 2 + 3 * (m : ℤ) - 1))

private noncomputable def d3FracDen (n : ℕ) : Option (Fin n) → Polynomial (RatFunc ℚ)
  | some i => let q : RatFunc ℚ := RatFunc.X; let Q := q ^ (3 : ℤ)
    (qZPochhammerPair (q ^ (-2 : ℤ)) 2 Q i.1).2 * (qZPochhammerPair (q ^ (4 : ℤ)) (-2) Q i.1).2 *
      (qZPochhammerPair Q 1 Q i.1).1 * (qZPochhammerPair Q (-1) Q i.1).1 *
      Polynomial.C (TauCeti.qPochhammer Q Q i.1)
  | none => let q : RatFunc ℚ := RatFunc.X; let Q := q ^ (3 : ℤ); let m := (n + 1) / 3
    Polynomial.X ^ 4 * (qZPochhammerPair Q 1 Q m).1 * (qZPochhammerPair Q (-1) Q m).1

private lemma d3Frac_eval_div (n : ℕ) {a : RatFunc ℚ} (ha : a ≠ 0) :
    (∑ x : Option (Fin n), (d3FracNum n x).eval a / (d3FracDen n x).eval a) =
      d3Sum n a - d3Tail n a := by
  let q : RatFunc ℚ := RatFunc.X; let Q : RatFunc ℚ := q ^ (3 : ℤ); let m : ℕ := (n + 1) / 3
  have hsome : ∀ i : Fin n, (d3FracNum n (some i)).eval a / (d3FracDen n (some i)).eval a =
      (TauCeti.qPochhammer (a ^ (2 : ℤ) * q ^ (-2 : ℤ)) Q i.1 *
        TauCeti.qPochhammer (a ^ (-2 : ℤ) * q ^ (4 : ℤ)) Q i.1 *
        TauCeti.qPochhammer (q ^ (4 : ℤ)) Q i.1 * Q ^ i.1) /
      (TauCeti.qPochhammer Q Q i.1 * TauCeti.qPochhammer (a * Q) Q i.1 *
        TauCeti.qPochhammer (a⁻¹ * Q) Q i.1) := fun i ↦ by
    simp only [d3FracNum, d3FracDen, Polynomial.eval_mul, Polynomial.eval_C]
    have h1 := qZPochhammerPair_eval (c := q ^ (-2 : ℤ)) (Q := Q) 2 (i.1 : ℤ) ha
    have h2 := qZPochhammerPair_eval (c := q ^ (4 : ℤ)) (Q := Q) (-2) (i.1 : ℤ) ha
    have h3 := qZPochhammerPair_eval (c := Q) (Q := Q) 1 (i.1 : ℤ) ha
    have h4 := qZPochhammerPair_eval (c := Q) (Q := Q) (-1) (i.1 : ℤ) ha
    rw [QCalculus.qPochhammerZ_natCast] at h1 h2
    rw [QCalculus.qPochhammerZ_natCast, zpow_one] at h3
    rw [QCalculus.qPochhammerZ_natCast, zpow_neg, zpow_one] at h4
    rw [show ∀ a₁ a₂ a₃ a₄ a₅ b₁ b₂ b₃ b₄ b₅ : RatFunc ℚ, (a₁ * a₂ * a₃ * a₄ * a₅) /
        (b₁ * b₂ * b₃ * b₄ * b₅) = (a₁ / b₁) * (a₂ / b₂) * (b₃ / a₃)⁻¹ * (b₄ / a₄)⁻¹ * (a₅ / b₅)
      from fun _ _ _ _ _ _ _ _ _ _ ↦ by rw [inv_div, inv_div]; ring, h1, h2, h3, h4]; ring
  have hnone : (d3FracNum n none).eval a / (d3FracDen n none).eval a = -d3Tail n a := by
    simp only [d3FracNum, d3FracDen, d3Tail, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X]
    have h3 := qZPochhammerPair_eval (c := Q) (Q := Q) 1 (m : ℤ) ha
    have h4 := qZPochhammerPair_eval (c := Q) (Q := Q) (-1) (m : ℤ) ha
    rw [QCalculus.qPochhammerZ_natCast, zpow_one] at h3
    rw [QCalculus.qPochhammerZ_natCast, zpow_neg, zpow_one] at h4
    have hfac : ((-((Polynomial.C q * Polynomial.X ^ 2 - 1) *
        (Polynomial.X ^ 2 - Polynomial.C (q ^ (2 : ℤ))))).eval a) / a ^ 4 =
        -((q - a ^ (-2 : ℤ)) * (1 - q ^ (2 : ℤ) * a ^ (-2 : ℤ))) := by
      simp only [Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
      rw [show a ^ (-2 : ℤ) = (a ^ 2)⁻¹ by rw [zpow_neg, zpow_two, sq]]
      field_simp [pow_ne_zero 2 ha, pow_ne_zero 4 ha]
    rw [show ∀ p₁ d₁ d₂ c p₄ b₁ b₂ : RatFunc ℚ, (p₁ * d₁ * d₂ * c) / (p₄ * b₁ * b₂) =
        (p₁ / p₄) * (b₁ / d₁)⁻¹ * (b₂ / d₂)⁻¹ * c from fun _ _ _ _ _ _ _ ↦ by
        rw [inv_div, inv_div]; ring, hfac, h3, h4]; simp only [Polynomial.eval_C]; ring
  dsimp only [d3Sum]
  rw [Fintype.sum_option, hnone, Finset.sum_congr rfl fun i _ ↦ hsome i,
    ← Fin.sum_univ_eq_sum_range _ n]; ring

private lemma d3Frac_coeffDenomCoprime {n : ℕ} (hn : 5 ≤ n)
    (hmod : (n : ℤ) ≡ -(1 : ℤ) [ZMOD 3]) (x : Option (Fin n)) :
    CoeffDenomCoprime (Polynomial.cyclotomic n ℚ) (d3FracNum n x) ∧
      CoeffDenomCoprime (Polynomial.cyclotomic n ℚ) (d3FracDen n x) := by
  let P := Polynomial.cyclotomic n ℚ; let q : RatFunc ℚ := RatFunc.X; let Q := q ^ (3 : ℤ)
  have hQ : IsCoprime P Q.denom := (isCoprime_cyclotomic_X_zpow n 3).2
  have hQnum : ∀ j : ℕ, IsCoprime P (Q ^ j).num := fun j ↦ by
    rw [show Q ^ j = q ^ ((3 : ℤ) * (j : ℤ)) from q_zpow_pow 3 j]
    exact (isCoprime_cyclotomic_X_zpow n _).1
  have ⟨hdvd, hcop3n⟩ := dvd_succ_and_coprime_of_modeq Nat.prime_three hmod
  cases x with
  | some i =>
    have hp1 := qZPochhammerPair_coeffDenomCoprime (isCoprime_cyclotomic_X_zpow n (-2)).2
      hQ hQnum 2 (i.1 : ℤ)
    have hp2 := qZPochhammerPair_coeffDenomCoprime (isCoprime_cyclotomic_X_zpow n 4).2
      hQ hQnum (-2) (i.1 : ℤ)
    have hd1 := qZPochhammerPair_coeffDenomCoprime hQ hQ hQnum 1 (i.1 : ℤ)
    have hd2 := qZPochhammerPair_coeffDenomCoprime hQ hQ hQnum (-1) (i.1 : ℤ)
    have hc1 : IsCoprime P (TauCeti.qPochhammer (q ^ (4 : ℤ)) Q i.1 * Q ^ i.1).denom := by
      refine (RatFunc.isQLocalAt_iff_isCoprime_denom.mp (.mul ?_ ?_)).symm
      · rw [TauCeti.qPochhammer_def]
        refine RatFunc.IsQLocalAt.prod _ fun j _ ↦ ?_
        rw [q_zpow_pow, q_zpow_add]
        exact (RatFunc.isQLocalAt_one P).sub
          (RatFunc.isQLocalAt_iff_isCoprime_denom.mpr (isCoprime_cyclotomic_X_zpow n _).2.symm)
      · rw [q_zpow_pow]
        exact RatFunc.isQLocalAt_iff_isCoprime_denom.mpr (isCoprime_cyclotomic_X_zpow n _).2.symm
    exact ⟨(((hp1.1.mul hp2.1).mul hd1.2).mul hd2.2).mul (coeffDenomCoprime_C hc1),
      (((hp1.2.mul hp2.2).mul hd1.1).mul hd2.1).mul
        (coeffDenomCoprime_C (isCoprime_cyclotomic_qPochhammer_base hcop3n i.2).2)⟩
  | none =>
    let m := (n + 1) / 3
    have hd1 := qZPochhammerPair_coeffDenomCoprime hQ hQ hQnum 1 (m : ℤ)
    have hd2 := qZPochhammerPair_coeffDenomCoprime hQ hQ hQnum (-1) (m : ℤ)
    have hq_den : IsCoprime P q.denom := by
      simpa only [zpow_one] using (isCoprime_cyclotomic_X_zpow n 1).2
    have hpre : CoeffDenomCoprime P (-((Polynomial.C q * Polynomial.X ^ 2 - 1) *
        (Polynomial.X ^ 2 - Polynomial.C (q ^ (2 : ℤ))))) :=
      (((coeffDenomCoprime_C hq_den).mul (coeffDenomCoprime_X_pow P 2)).sub
          (coeffDenomCoprime_one P)).mul ((coeffDenomCoprime_X_pow P 2).sub
          (coeffDenomCoprime_C (isCoprime_cyclotomic_X_zpow n 2).2)) |>.neg
    have hc : IsCoprime P (TauCeti.qPochhammer Q Q (n - 1 - m) *
        q ^ (3 * (m : ℤ) ^ 2 + 3 * (m : ℤ) - 1)).denom :=
      isCoprime_denom_mul (isCoprime_cyclotomic_qPochhammer_base hcop3n (by omega)).2
        (isCoprime_cyclotomic_X_zpow n _).2
    exact ⟨((hpre.mul hd1.2).mul hd2.2).mul (coeffDenomCoprime_C hc),
      ((coeffDenomCoprime_X_pow P 4).mul hd1.1).mul hd2.1⟩

private lemma d3FracDen_eval_nz_zpow {n : ℕ} (hmod : (n : ℤ) ≡ -(1 : ℤ) [ZMOD 3])
    {z : ℤ} (hz : z = n ∨ z = -(n : ℤ)) (x : Option (Fin n)) :
    (d3FracDen n x).eval ((RatFunc.X : RatFunc ℚ) ^ z) ≠ 0 := by
  let q : RatFunc ℚ := RatFunc.X; let Q : RatFunc ℚ := q ^ (3 : ℤ); let a : RatFunc ℚ := q ^ z
  have ha : a ≠ 0 := zpow_ne_zero z RatFunc.X_ne_zero
  have hd1_nz : ∀ k : ℕ, (qZPochhammerPair Q 1 Q k).1.eval a ≠ 0 := fun k h0 ↦ by
    have hev := qZPochhammerPair_eval (c := Q) (Q := Q) 1 (k : ℤ) ha
    rw [h0, zero_div, QCalculus.qPochhammerZ_natCast, zpow_one] at hev
    exact d3_denom_ne_zero hmod hz (k := k) hev.symm
  have hd2_nz : ∀ k : ℕ, (qZPochhammerPair Q (-1) Q k).1.eval a ≠ 0 := fun k h0 ↦ by
    have hev := qZPochhammerPair_eval (c := Q) (Q := Q) (-1) (k : ℤ) ha
    rw [h0, zero_div, QCalculus.qPochhammerZ_natCast, zpow_neg, zpow_one] at hev
    have hz' : -z = n ∨ -z = -(n : ℤ) := by rcases hz with rfl | rfl <;> simp
    exact d3_denom_ne_zero hmod hz' (k := k) (by simpa only [a, ← zpow_neg] using hev.symm)
  cases x with
  | some i =>
    simp only [d3FracDen, Polynomial.eval_mul, Polynomial.eval_C]
    have hp1 : (qZPochhammerPair (q ^ (-2 : ℤ)) 2 Q i.1).2.eval a ≠ 0 := by
      change (1 : Polynomial (RatFunc ℚ)).eval a ≠ 0; simp
    have hp2 : (qZPochhammerPair (q ^ (4 : ℤ)) (-2) Q i.1).2.eval a ≠ 0 := by
      change (Polynomial.X ^ (2 * i.1) : Polynomial (RatFunc ℚ)).eval a ≠ 0
      simp [pow_ne_zero _ ha]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hp1 hp2) (hd1_nz i.1))
      (hd2_nz i.1)) (qPochhammer_base_ne_zero (by decide) i.1)
  | none =>
    simp only [d3FracDen, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 4 ha) (hd1_nz _)) (hd2_nz _)

private lemma d3FracDen_eval_one_cop_nz {n : ℕ} (hn : 5 ≤ n)
    (hmod : (n : ℤ) ≡ -(1 : ℤ) [ZMOD 3]) (x : Option (Fin n)) :
    (IsCoprime (Polynomial.cyclotomic n ℚ) ((d3FracDen n x).eval 1).num ∧
        IsCoprime (Polynomial.cyclotomic n ℚ) ((d3FracDen n x).eval 1).denom) ∧
      (d3FracDen n x).eval 1 ≠ 0 := by
  let q : RatFunc ℚ := RatFunc.X; let Q : RatFunc ℚ := q ^ (3 : ℤ)
  have ⟨hdvd, hcop3n⟩ := dvd_succ_and_coprime_of_modeq Nat.prime_three hmod
  have hd_1 (s : ℤ) (hs : s = 1 ∨ s = -1) (k : ℕ) :
      (qZPochhammerPair Q s Q k).1.eval 1 = TauCeti.qPochhammer Q Q k := by
    have h := qZPochhammerPair_eval (c := Q) (Q := Q) s (k : ℤ) one_ne_zero
    have hsnd : (qZPochhammerPair Q s Q k).2.eval 1 = 1 := by
      rcases hs with rfl | rfl
      · change (1 : Polynomial (RatFunc ℚ)).eval 1 = 1; simp
      · change (Polynomial.X ^ (1 * k) : Polynomial (RatFunc ℚ)).eval 1 = 1; simp
    rwa [hsnd, div_one, one_zpow, one_mul, QCalculus.qPochhammerZ_natCast] at h
  cases x with
  | some i =>
    have hp1 : (qZPochhammerPair (q ^ (-2 : ℤ)) 2 Q i.1).2.eval 1 = 1 := by
      change (1 : Polynomial (RatFunc ℚ)).eval 1 = 1; simp
    have hp2 : (qZPochhammerPair (q ^ (4 : ℤ)) (-2) Q i.1).2.eval 1 = 1 := by
      change (Polynomial.X ^ (2 * i.1) : Polynomial (RatFunc ℚ)).eval 1 = 1; simp
    have hev : (d3FracDen n (some i)).eval 1 = TauCeti.qPochhammer Q Q i.1 ^ 3 := by
      simp only [d3FracDen, Polynomial.eval_mul, Polynomial.eval_C]
      rw [hp1, hp2, hd_1 1 (.inl rfl), hd_1 (-1) (.inr rfl)]; ring
    have hb := isCoprime_cyclotomic_qPochhammer_base hcop3n i.2
    rw [hev]; exact ⟨isCoprime_num_denom_pow hb.1 hb.2 3,
      pow_ne_zero 3 (qPochhammer_base_ne_zero (by decide) i.1)⟩
  | none =>
    have hev : (d3FracDen n none).eval 1 = TauCeti.qPochhammer Q Q ((n + 1) / 3) ^ 2 := by
      simp only [d3FracDen, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        one_pow, one_mul]
      rw [hd_1 1 (.inl rfl), hd_1 (-1) (.inr rfl), sq]
    have hb := isCoprime_cyclotomic_qPochhammer_base hcop3n (by omega : (n + 1) / 3 < n)
    rw [hev]; exact ⟨isCoprime_num_denom_pow hb.1 hb.2 2,
      pow_ne_zero 2 (qPochhammer_base_ne_zero (by decide) ((n + 1) / 3))⟩

private lemma d3_eval_pos {n : ℕ} (hn : 5 ≤ n) (hmod : (n : ℤ) ≡ -(1 : ℤ) [ZMOD 3]) :
    (∑ x : Option (Fin n), (d3FracNum n x).eval ((RatFunc.X : RatFunc ℚ) ^ (n : ℤ)) /
      (d3FracDen n x).eval ((RatFunc.X : RatFunc ℚ) ^ (n : ℤ))) = 0 := by
  let q : RatFunc ℚ := RatFunc.X; let Q : RatFunc ℚ := q ^ (3 : ℤ)
  let a : RatFunc ℚ := q ^ (n : ℤ); let m : ℕ := (n + 1) / 3
  have ha0 : a ≠ 0 := zpow_ne_zero n RatFunc.X_ne_zero
  have hq0 : q ≠ 0 := RatFunc.X_ne_zero
  obtain ⟨hm3, hnz⟩ := d3_modeq_split hmod
  let N := 2 * m - 2; let b₁ : RatFunc ℚ := a * Q; let b₂ : RatFunc ℚ := a⁻¹ * Q
  have hb₁_eq : b₁ = q ^ ((3 : ℤ) + n) := by dsimp [b₁, a, Q]; rw [q_zpow_add]; congr 1; ring
  have hb₂_eq : b₂ = q ^ ((3 : ℤ) - n) := by
    dsimp [b₂, a, Q]; rw [← zpow_neg, q_zpow_add]; congr 1; ring
  have hN_pow : a ^ (-2 : ℤ) * q ^ (4 : ℤ) = (Q ^ N)⁻¹ := by
    dsimp [a, Q]; rw [q_zpow_pow, ← zpow_neg, ← zpow_mul, q_zpow_add]; congr 1
    rw [show (N : ℤ) = 2 * (m : ℤ) - 2 by dsimp [N]; omega, hnz]; ring
  have hb₁_pow : a ^ (2 : ℤ) * q ^ (-2 : ℤ) = b₁ * Q ^ (m - 2) := by
    rw [hb₁_eq]; dsimp [a, Q]; rw [q_zpow_pow, ← zpow_mul, q_zpow_add, q_zpow_add]; congr 1
    rw [show ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 by omega, hnz]; ring
  have hb₂_pow : q ^ (4 : ℤ) = b₂ * Q ^ m := by
    rw [hb₂_eq]; dsimp [Q]; rw [q_zpow_pow, q_zpow_add]; congr 1; omega
  have hb₂_def' : b₂ = q ^ (-(n : ℤ)) * Q := by dsimp [b₂, a]; rw [← zpow_neg]
  have hb₁_nz : TauCeti.qPochhammer b₁ Q N ≠ 0 := d3_denom_ne_zero hmod (.inl rfl)
  have hb₂_nz : TauCeti.qPochhammer b₂ Q N ≠ 0 := hb₂_def' ▸ d3_denom_ne_zero hmod (.inr rfl)
  have hb₁_m_nz : TauCeti.qPochhammer b₁ Q m ≠ 0 := d3_denom_ne_zero hmod (.inl rfl)
  have hb₂_m_nz : TauCeti.qPochhammer b₂ Q m ≠ 0 := hb₂_def' ▸ d3_denom_ne_zero hmod (.inr rfl)
  have hkm := km_two_block (zpow_ne_zero 3 RatFunc.X_ne_zero) (by omega : N < n)
    (show (m - 2) + m = N by dsimp [N]; omega) (show TauCeti.qPochhammer Q Q N ≠ 0 from
      qPochhammer_base_ne_zero (d := 3) (by decide) N) hb₁_nz hb₂_nz
  have hsign : (-1 : RatFunc ℚ) ^ N = 1 := by
    rw [show N = 2 * (m - 1) by dsimp [N]; omega, pow_mul]; norm_num
  have hb₁_split : TauCeti.qPochhammer b₁ Q m = TauCeti.qPochhammer b₁ Q (m - 2) *
      (1 - a ^ (2 : ℤ) * q ^ (-2 : ℤ)) * (1 - a ^ (2 : ℤ) * q) := by
    conv_lhs => rw [show m = (m - 2) + 1 + 1 by omega, TauCeti.qPochhammer_succ,
      TauCeti.qPochhammer_succ, pow_succ]
    rw [← mul_assoc b₁, ← hb₁_pow, mul_assoc (a ^ (2 : ℤ)), show q ^ (-2 : ℤ) * Q = q by
      dsimp [Q]; rw [q_zpow_add, show (-2 : ℤ) + 3 = 1 by rfl, zpow_one]]
  have hbm2_nz : TauCeti.qPochhammer b₁ Q (m - 2) ≠ 0 := by
    rw [hb₁_split] at hb₁_m_nz; exact left_ne_zero_of_mul (left_ne_zero_of_mul hb₁_m_nz)
  have hfac_prod : (1 - a ^ (2 : ℤ) * q ^ (-2 : ℤ)) * (1 - a ^ (2 : ℤ) * q) = a ^ (4 : ℤ) *
      q ^ (-2 : ℤ) * ((q - a ^ (-2 : ℤ)) * (1 - q ^ (2 : ℤ) * a ^ (-2 : ℤ))) := by
    rw [zpow_neg, zpow_neg, show a ^ (4 : ℤ) = a ^ 4 from zpow_natCast a 4,
      show a ^ (2 : ℤ) = a ^ 2 from zpow_natCast a 2,
      show q ^ (2 : ℤ) = q ^ 2 from zpow_natCast q 2]; field_simp [ha0, hq0]; ring
  have hq_exp : b₁ ^ (m - 2) * b₂ ^ m * Q ^ ((m - 2).choose 2 + m.choose 2) *
      (a ^ (4 : ℤ) * q ^ (-2 : ℤ)) = q ^ (3 * (m : ℤ) ^ 2 + 3 * (m : ℤ) - 1) := by
    rw [hb₁_eq, hb₂_eq]; dsimp only [a, Q]; rw [q_zpow_pow, q_zpow_pow, q_zpow_pow, ← zpow_mul,
      q_zpow_add, q_zpow_add, q_zpow_add, q_zpow_add]
    congr 1; have hc1 := two_mul_choose_two_int (m - 2); have hc2 := two_mul_choose_two_int m
    rw [show ((m - 2 : ℕ) : ℤ) = (m : ℤ) - 2 by omega] at hc1 ⊢; rw [Nat.cast_add]; linarith
  rw [d3Frac_eval_div n ha0]; dsimp only [d3Sum, d3Tail]
  rw [show (RatFunc.X : RatFunc ℚ) ^ (3 : ℤ) = Q from rfl,
    show (RatFunc.X : RatFunc ℚ) = q from rfl, show (n + 1) / 3 = m from rfl,
    show a * Q = b₁ from rfl, show a⁻¹ * Q = b₂ from rfl,
    Finset.sum_congr rfl fun k _ ↦ by
      rw [hN_pow, hb₁_pow, hb₂_pow, mul_comm (TauCeti.qPochhammer (b₁ * Q ^ (m - 2)) Q k)],
    hkm, hsign, one_mul, show N = n - 1 - m by dsimp [N]; omega, sub_eq_zero, div_mul_eq_mul_div,
    div_eq_div_iff (mul_ne_zero hbm2_nz hb₂_m_nz) (mul_ne_zero hb₁_m_nz hb₂_m_nz),
    hb₁_split, mul_assoc (TauCeti.qPochhammer b₁ Q (m - 2)), hfac_prod, ← hq_exp]; ring

private lemma d3_eval_neg {n : ℕ} (hn : 5 ≤ n) (hmod : (n : ℤ) ≡ -(1 : ℤ) [ZMOD 3]) :
    (∑ x : Option (Fin n), (d3FracNum n x).eval ((RatFunc.X : RatFunc ℚ) ^ (-(n : ℤ))) /
      (d3FracDen n x).eval ((RatFunc.X : RatFunc ℚ) ^ (-(n : ℤ)))) = 0 := by
  let q : RatFunc ℚ := RatFunc.X; let Q : RatFunc ℚ := q ^ (3 : ℤ)
  let a : RatFunc ℚ := q ^ (-(n : ℤ)); let m : ℕ := (n + 1) / 3
  have ha0 : a ≠ 0 := zpow_ne_zero (-n) RatFunc.X_ne_zero
  obtain ⟨hm3, hnz⟩ := d3_modeq_split hmod
  let N := 2 * m; let b₁ : RatFunc ℚ := a * Q; let b₂ : RatFunc ℚ := a⁻¹ * Q
  have hb₁_eq : b₁ = q ^ ((3 : ℤ) - n) := by dsimp [b₁, a, Q]; rw [q_zpow_add]; congr 1; ring
  have hb₂_eq : b₂ = q ^ ((3 : ℤ) + n) := by
    dsimp [b₂, a, Q]; rw [← zpow_neg, neg_neg, q_zpow_add]; congr 1; ring
  have hN_pow : a ^ (2 : ℤ) * q ^ (-2 : ℤ) = (Q ^ N)⁻¹ := by
    dsimp [a, Q]; rw [q_zpow_pow, ← zpow_neg, ← zpow_mul, q_zpow_add]; congr 1
    push_cast [N]; rw [hnz]; ring
  have hb₁_pow : q ^ (4 : ℤ) = b₁ * Q ^ m := by
    rw [hb₁_eq]; dsimp [Q]; rw [q_zpow_pow, q_zpow_add]; congr 1; omega
  have hb₂_pow : a ^ (-2 : ℤ) * q ^ (4 : ℤ) = b₂ * Q ^ m := by
    rw [hb₂_eq]; dsimp [a, Q]; rw [q_zpow_pow, ← zpow_mul, q_zpow_add, q_zpow_add]; congr 1; omega
  have hb₁_nz : TauCeti.qPochhammer b₁ Q N ≠ 0 := d3_denom_ne_zero hmod (.inr rfl)
  have hb₂_nz : TauCeti.qPochhammer b₂ Q N ≠ 0 :=
    (show b₂ = q ^ (n : ℤ) * Q by dsimp [b₂, a]; rw [← zpow_neg, neg_neg]) ▸
      d3_denom_ne_zero hmod (.inl rfl)
  have hkm := km_two_block (zpow_ne_zero 3 RatFunc.X_ne_zero) (by omega : N < n)
    (show m + m = N by dsimp [N]; omega) (show TauCeti.qPochhammer Q Q N ≠ 0 from
      qPochhammer_base_ne_zero (d := 3) (by decide) N) hb₁_nz hb₂_nz
  have hsign : (-1 : RatFunc ℚ) ^ N = 1 := by rw [show N = 2 * m by rfl, pow_mul]; norm_num
  have hQ_split : TauCeti.qPochhammer Q Q N =
      TauCeti.qPochhammer Q Q (n - 1 - m) * (1 - Q ^ (2 * m - 1)) * (1 - Q ^ (2 * m)) := by
    conv_lhs => rw [show N = (n - 1 - m) + 1 + 1 by dsimp [N]; omega,
      TauCeti.qPochhammer_succ, TauCeti.qPochhammer_succ, ← pow_succ', ← pow_succ']
    congr 2 <;> congr 2 <;> omega
  have hfac_prod : (1 - Q ^ (2 * m - 1)) * (1 - Q ^ (2 * m)) =
      q ^ (-1 : ℤ) * ((q - a ^ (-2 : ℤ)) * (1 - q ^ (2 : ℤ) * a ^ (-2 : ℤ))) := by
    have hf1 : Q ^ (2 * m - 1) = q ^ (-1 : ℤ) * a ^ (-2 : ℤ) := by
      dsimp [Q, a]; rw [q_zpow_pow, ← zpow_mul, q_zpow_add]; congr 1
      rw [show ((2 * m - 1 : ℕ) : ℤ) = 2 * (m : ℤ) - 1 by omega, hnz]; ring
    have hf2 : Q ^ (2 * m) = q ^ (2 : ℤ) * a ^ (-2 : ℤ) := by
      dsimp [Q, a]; rw [q_zpow_pow, ← zpow_mul, q_zpow_add]; congr 1; push_cast; rw [hnz]; ring
    have hq1 : q ^ (-1 : ℤ) * q = 1 := by rw [zpow_neg_one, inv_mul_cancel₀ RatFunc.X_ne_zero]
    rw [hf1, hf2]; linear_combination -(1 - q ^ (2 : ℤ) * a ^ (-2 : ℤ)) * hq1
  have hq_exp : b₁ ^ m * b₂ ^ m * Q ^ (m.choose 2 + m.choose 2) * q ^ (-1 : ℤ) =
      q ^ (3 * (m : ℤ) ^ 2 + 3 * (m : ℤ) - 1) := by
    rw [hb₁_eq, hb₂_eq]; dsimp only [Q]
    rw [q_zpow_pow, q_zpow_pow, q_zpow_pow, q_zpow_add, q_zpow_add, q_zpow_add]
    congr 1; have hc := two_mul_choose_two_int m; rw [Nat.cast_add]; linarith
  rw [d3Frac_eval_div n ha0]; dsimp only [d3Sum, d3Tail]
  rw [show (RatFunc.X : RatFunc ℚ) ^ (3 : ℤ) = Q from rfl,
    show (RatFunc.X : RatFunc ℚ) = q from rfl, show (n + 1) / 3 = m from rfl,
    show a * Q = b₁ from rfl, show a⁻¹ * Q = b₂ from rfl,
    Finset.sum_congr rfl fun k _ ↦ by
      rw [hN_pow, hb₂_pow, hb₁_pow, mul_right_comm (TauCeti.qPochhammer (Q ^ N)⁻¹ Q k)],
    hkm, hsign, one_mul, hQ_split, mul_assoc (TauCeti.qPochhammer Q Q (n - 1 - m)), hfac_prod,
    sub_eq_zero, div_mul_eq_mul_div, ← hq_exp]; ring

/-- Base-`q^3` $q$-supercongruence modulo $\Phi_n(q)^2$: for every integer $n \ge 5$ with
$n \equiv -1 \pmod 3$,
$\sum_{k=0}^{n-1} \frac{(q^4; q^3)_k^2 (q^{-2}; q^3)_k q^{3k}}{(q^3; q^3)_k^3}
\equiv \frac{(1-q)(1-q^2)(q^3; q^3)_{n-1-(n+1)/3}}{-(q^3; q^3)_{(n+1)/3}^2}
q^{(3(3+n)(n+1)-(n+1)^2)/6 - 1} \pmod{\Phi_n(q)^2}$. -/
theorem guo_odd_d3 {n : ℕ} (hn : 5 ≤ n) (hmod : (n : ℤ) ≡ -(1 : ℤ) [ZMOD 3]) :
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
        (RatFunc.X : RatFunc ℚ) ^
          (((3 : ℤ) * (3 + n) * (n + 1) - ((n + 1 : ℕ) : ℤ) ^ 2) / 6 - 1) /
        (-TauCeti.qPochhammer ((RatFunc.X : RatFunc ℚ) ^ (3 : ℤ))
          ((RatFunc.X : RatFunc ℚ) ^ (3 : ℤ)) ((n + 1) / 3) ^ 2)) := by
  let q : RatFunc ℚ := RatFunc.X; let Q : RatFunc ℚ := q ^ (3 : ℤ); let m : ℕ := (n + 1) / 3
  obtain ⟨hm3, hnz⟩ := d3_modeq_split hmod
  have hexp : ((3 : ℤ) * (3 + n) * (n + 1) - ((n + 1 : ℕ) : ℤ) ^ 2) / 6 - 1 =
      3 * (m : ℤ) ^ 2 + 3 * (m : ℤ) - 1 := by
    rw [show (3 : ℤ) * (3 + n) * (n + 1) - ((n + 1 : ℕ) : ℤ) ^ 2 =
        6 * (3 * (m : ℤ) ^ 2 + 3 * (m : ℤ)) by
      rw [show (n + 1 : ℕ) = 3 * m from hm3]; push_cast; rw [hnz]; ring,
      Int.mul_ediv_cancel_left _ (by norm_num)]
  have hmod_res := qModEq_cyclotomic_sq_of_sum_frac_roots (by omega : 1 ≤ n)
    (Finset.univ : Finset (Option (Fin n))) (d3FracNum n) (d3FracDen n)
    (fun x _ ↦ (d3Frac_coeffDenomCoprime hn hmod x).1)
    (fun x _ ↦ (d3Frac_coeffDenomCoprime hn hmod x).2)
    (fun x _ ↦ d3FracDen_eval_nz_zpow hmod (.inl rfl) x)
    (fun x _ ↦ d3FracDen_eval_nz_zpow hmod (.inr rfl) x)
    (fun x _ ↦ (d3FracDen_eval_one_cop_nz hn hmod x).1)
    (fun x _ ↦ (d3FracDen_eval_one_cop_nz hn hmod x).2)
    (d3_eval_pos hn hmod) (d3_eval_neg hn hmod)
  have hsub : d3Sum n 1 - d3Tail n 1 =
      (∑ k ∈ Finset.range n, (TauCeti.qPochhammer (q ^ (4 : ℤ)) Q k ^ 2 *
          TauCeti.qPochhammer (q ^ (-2 : ℤ)) Q k * Q ^ k) / TauCeti.qPochhammer Q Q k ^ 3) -
      (1 - q) * (1 - q ^ (2 : ℤ)) * TauCeti.qPochhammer Q Q (n - 1 - m) *
          q ^ (((3 : ℤ) * (3 + n) * (n + 1) - ((n + 1 : ℕ) : ℤ) ^ 2) / 6 - 1) /
        (-TauCeti.qPochhammer Q Q m ^ 2) := by
    dsimp only [d3Sum, d3Tail]; simp only [one_zpow, one_mul, mul_one, inv_one]
    rw [show (n + 1) / 3 = m from rfl, ← hexp]; congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by ring
    · rw [← sq, show (RatFunc.X : RatFunc ℚ) - 1 = -(1 - RatFunc.X) by ring]; ring
  rw [d3Frac_eval_div n (a := 1) one_ne_zero, hsub] at hmod_res
  rw [RatFunc.qModEq_iff_isCoprime_denom_and_dvd_num, sub_zero] at hmod_res
  exact RatFunc.qModEq_iff_isCoprime_denom_and_dvd_num.mpr hmod_res

end DegreeThree

end Papers.arxiv_2304_00960

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Krattenthaler, Thomas W. Müller,
   "The congruence properties of Romik's sequence of Taylor coefficients of Jacobi's theta
   function $\theta_3$", arXiv:2304.11471, https://arxiv.org/abs/2304.11471. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.Chain
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2304_11471.Defs
import Mathlib.Data.Nat.Choose.Lucas

/-!
# Congruences for $u(n)$ Modulo Odd Prime Powers

Section 4 of Krattenthaler and Müller (`arXiv:2304.11471`): prime-power divisibility and congruence
properties of Romik's sequence $(u(n))_{n \ge 0}$ and $(u_{f, g}(n))_{n \ge 0}$ modulo odd prime
powers under standard Lean axioms.

## Main declarations

* `genU_klein_first`, `genU_klein_second`, `genU_klein_zero`, `romikU_klein_first`,
  `romikU_klein_second`, `romikU_klein_zero`: small-index vanishing modulo odd primes.
* `genU_dvd_prime_sq`, `romikU_dvd_prime_sq`, `genU_dvd_prime_pow_of_mod_four_eq_three`,
  `romikU_dvd_prime_pow_of_mod_four_eq_three`: $p^e \mid u(n)$ for $p \equiv 3 \pmod{4}$, $e \ge 2$.
* `genU_odd_mul_prime_sub_one_div_two_modEq`, `romikU_odd_mul_prime_sub_one_div_two_modEq`,
  `uDecreasingChains`, `uChainTerm`, `genU_odd_mul_prime_sub_one_div_two_chain_modEq`,
  `romikU_odd_mul_prime_sub_one_div_two_chain_modEq`: congruences for $u((e p - 1) / 2) \pmod{p^e}$.
* `genU_dvd_prime_pow_of_mod_four_eq_one`, `romikU_dvd_prime_pow_of_mod_four_eq_one`,
  `isSquare_romikU_half_prime_sub_one_zmod`, `coprime_romikU_half_prime_sub_one`: $p^e \mid u(n)$
  for $n \ge \lceil e p / 2 \rceil$ and square/coprimality of $u((p - 1) / 2) \pmod{p}$ when
  $p \equiv 1 \pmod{4}$.

## Source correspondence

* `main.tex` (`arXiv:2304.11471`, Section 4 `\label{sec:2}`):
  * Lemma `\ref{lem:u-klein}` (`\eqref{eq:u-klein1}`, `\eqref{eq:u-klein2}`): `genU_klein_first`,
    `genU_klein_second`, `genU_klein_zero`, `romikU_klein_first`, `romikU_klein_first_modEq`,
    `romikU_klein_second`, `romikU_klein_second_modEq`, `romikU_klein_zero`,
    `romikU_klein_zero_modEq`.
  * Proposition `\ref{prop:u-p^2}`, Theorem `\ref{thm:1}`, Remark `\ref{rem:1}`:
    `genU_dvd_prime_sq`, `romikU_dvd_prime_sq`, `romikU_modEq_zero_prime_sq`,
    `genU_dvd_prime_pow_of_mod_four_eq_three`, `romikU_dvd_prime_pow_of_mod_four_eq_three`,
    `romikU_modEq_zero_prime_pow_of_mod_four_eq_three`,
    `exists_genU_not_dvd_prime_sq_without_half_dvd`.
  * Lemmas `\ref{lem:u1}` (`\eqref{eq:Rek-p^e1}`) and `\ref{lem:u2}` (`\eqref{eq:Rek-p^e2}`):
    `genU_odd_mul_prime_sub_one_div_two_modEq`, `romikU_odd_mul_prime_sub_one_div_two_modEq`,
    `uDecreasingChains`, `uDecreasingChains_zero`, `mem_uDecreasingChains_iff`, `uChainTerm`,
    `uChainTerm_singleton`, `uChainTerm_eq`, `genU_odd_mul_prime_sub_one_div_two_chain_modEq`,
    `romikU_odd_mul_prime_sub_one_div_two_chain_modEq`.
  * Theorem `\ref{thm:1A}`, Remark `\ref{rem:2}`: `genU_dvd_prime_pow_of_mod_four_eq_one`,
    `romikU_dvd_prime_pow_of_mod_four_eq_one`, `romikU_modEq_zero_prime_pow_of_mod_four_eq_one`,
    `isSquare_genU_half_prime_sub_one_zmod`, `coprime_genU_half_prime_sub_one`,
    `isSquare_romikU_half_prime_sub_one_zmod`, `romikU_half_prime_sub_one_zmod_ne_zero`,
    `coprime_romikU_half_prime_sub_one`, `exists_genU_not_dvd_prime_without_shift_modEq`.

## Formalization Notes

* Remark `\ref{rem:1}` (`main.tex`, lines 1105--1110) omits $p \mid f((p - 1) / 2)$, used at lines
  876--880 and 904--906; see `exists_genU_not_dvd_prime_sq_without_half_dvd` ($p = 3$, $n = 5$) and
  `genU_dvd_prime_sq` / `genU_dvd_prime_pow_of_mod_four_eq_three`.
* Remark `\ref{rem:2}` (`main.tex`, lines 1395--1404) states coprimality of $f(n)$ to $p$ without
  restricting to $n = (p - 1) / 2$ and omits $g(0) = 1$ and the multiplicative tail congruences
  modulo $p^{2k+1}$ used in Task 4 (`\eqref{eq:Aufsp}`, lines 1373--1380); see
  `exists_genU_not_dvd_prime_without_shift_modEq` ($p = 5$, $e = 1$, $n = 3$) and
  `genU_dvd_prime_pow_of_mod_four_eq_one`.
-/

public section
open scoped Finset Nat
namespace Papers.arxiv_2304_11471

section Helpers
private abbrev ValBound (p : ℕ) (h : ℕ → ℤ) : Prop := ∀ N, ((p ^ (2 * (N / p)) : ℕ) : ℤ) ∣ h N
private abbrev ValBoundAdd (p : ℕ) (g : ℕ → ℤ) : Prop :=
  ∀ N, ((p ^ (2 * ((N + 3 * (p - 1) / 4) / p)) : ℕ) : ℤ) ∣ g N

private lemma prime_dvd_choose_of_mod_lt {p k N K : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hKN : K ≤ N)
    (hlt : N % p ^ k < K % p ^ k) : (p : ℤ) ∣ (N.choose K : ℤ) := by
  have hfac : 1 ≤ (N.choose K).factorization p := (by
    rw [Nat.factorization_choose_eq_padicCarries hp hKN]
    exact Nat.one_le_padicCarries_of_mod_lt hp.one_lt hk (by rwa [Nat.add_sub_cancel' hKN]))
  have hp1 : p ∣ p ^ (N.choose K).factorization p := by
    simpa only [pow_one] using pow_dvd_pow p hfac
  exact Int.natCast_dvd_natCast.mpr (hp1.trans (Nat.ordProj_dvd (N.choose K) p))

private lemma le_div_and_mod_of_not_prime_dvd_choose {p A B K : ℕ} (hp : p.Prime) (hB : B < p)
    (hndvd : ¬ ((p : ℤ) ∣ ((A * p + B).choose K : ℤ))) : K / p ≤ A ∧ K % p ≤ B := by
  have : Fact p.Prime := ⟨hp⟩
  have hmod := Choose.choose_modEq_choose_mod_mul_choose_div (n := A * p + B) (k := K) (p := p)
  have hdiv : (A * p + B) / p = A :=
    (by rw [add_comm, Nat.add_mul_div_right _ _ hp.pos, Nat.div_eq_of_lt hB, zero_add])
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hB, hdiv] at hmod; by_contra h
  have hzero : B.choose (K % p) * A.choose (K / p) = 0 := by
    rcases not_and_or.mp h with h1 | h2
    · rw [Nat.choose_eq_zero_of_lt (not_le.mp h1), mul_zero]
    · rw [Nat.choose_eq_zero_of_lt (not_le.mp h2), zero_mul]
  rw [← Nat.cast_mul, hzero, Nat.cast_zero] at hmod; exact hndvd (Int.modEq_zero_iff_dvd.mp hmod)

private lemma choose_mul_add_modEq_choose_mul {p a b r : ℕ} (hp : p.Prime) (hr : r < p) :
    ((a * p + r).choose (b * p) : ℤ) ≡ ((a * p).choose (b * p) : ℤ) [ZMOD (p : ℤ)] := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 := Choose.choose_modEq_choose_mod_mul_choose_div (n := a * p + r) (k := b * p) (p := p)
  have h2 := Choose.choose_modEq_choose_mod_mul_choose_div (n := a * p) (k := b * p) (p := p)
  have hdiv : (a * p + r) / p = a :=
    (by rw [add_comm, Nat.add_mul_div_right _ _ hp.pos, Nat.div_eq_of_lt hr, zero_add])
  simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr, Nat.mul_mod_left,
    Nat.choose_zero_right, Nat.cast_one, one_mul, hdiv, Nat.mul_div_cancel _ hp.pos] at h1 h2
  exact h1.trans h2.symm

private lemma pow_dvd_mul_three {p e e₁ e₂ e₃ : ℕ} {x y z : ℤ} (he : e ≤ e₁ + e₂ + e₃)
    (hx : ((p ^ e₁ : ℕ) : ℤ) ∣ x) (hy : ((p ^ e₂ : ℕ) : ℤ) ∣ y)
    (hz : ((p ^ e₃ : ℕ) : ℤ) ∣ z) : ((p ^ e : ℕ) : ℤ) ∣ x * y * z :=
  (Int.natCast_dvd_natCast.mpr (pow_dvd_pow p he)).trans <| by
    rw [pow_add, pow_add, Nat.cast_mul, Nat.cast_mul]; exact mul_dvd_mul (mul_dvd_mul hx hy) hz

private lemma modEq_mul_left_of_dvd {p k d e : ℕ} {c a b : ℤ} (he : e ≤ k + d)
    (hc : ((p ^ k : ℕ) : ℤ) ∣ c) (hab : a ≡ b [ZMOD (p ^ d : ℤ)]) :
    c * a ≡ c * b [ZMOD (p ^ e : ℤ)] := by
  rw [Int.modEq_iff_dvd] at hab ⊢; rw [← mul_sub]
  have hmul : ((p ^ (k + d) : ℕ) : ℤ) ∣ c * (b - a) :=
    (by rw [pow_add, Nat.cast_mul]; exact mul_dvd_mul hc (by simpa only [Nat.cast_pow] using hab))
  exact (by simpa only [Nat.cast_pow] using Int.natCast_dvd_natCast.mpr (pow_dvd_pow p he) :
    ((p : ℤ) ^ e) ∣ ((p ^ (k + d) : ℕ) : ℤ)).trans hmul

private lemma pow_dvd_of_mul_le {p k e N : ℕ} {h : ℕ → ℤ} (hp0 : 0 < p) (he : e ≤ 2 * k)
    (hkN : k * p ≤ N) (hh : ValBound p h) : ((p ^ e : ℕ) : ℤ) ∣ h N := by
  have hdiv : e ≤ 2 * (N / p) := (by have := (Nat.le_div_iff_mul_le hp0).mpr hkN; omega)
  exact (Int.natCast_dvd_natCast.mpr (pow_dvd_pow p hdiv)).trans (hh N)

private lemma dvd_of_prime_le {p N : ℕ} {h : ℕ → ℤ} (hpN : p ≤ N) (hp0 : 0 < p)
    (hh : ValBound p h) : (p : ℤ) ∣ h N := by
  simpa only [pow_one, Nat.cast_pow] using
    pow_dvd_of_mul_le hp0 (k := 1) (e := 1) (by decide) (by omega) hh

private lemma pow_dvd_sq_bound {p d N : ℕ} {h : ℕ → ℤ} (hp3 : 3 ≤ p) (hd : 2 ≤ d)
    (hh : ValBound p h) (hN : ((d - 1) * p ^ 2) / 2 ≤ N) : ((p ^ d : ℕ) : ℤ) ∣ h N := by
  have hp2_ge : 3 * p ≤ p ^ 2 := by nlinarith
  have h2N : (d - 1) * p ^ 2 ≤ 2 * N + 1 := (by generalize (d - 1) * p ^ 2 = X at hN ⊢; omega)
  have hdiv : d ≤ 2 * (N / p) := by
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩; rcases eq_or_ne m 0 with rfl | hm0
    · have := Nat.div_pos (show p ≤ N by nlinarith) (by omega); omega
    · rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hle : (2 * k + 1) * (3 * p) ≤ (k + k + 2 - 1) * p ^ 2 :=
          (by rw [show k + k + 2 - 1 = 2 * k + 1 by omega]; exact Nat.mul_le_mul_left _ hp2_ge)
        have := (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr (show (k + 1) * p ≤ N by nlinarith)
        omega
      · have hle : (2 * k + 2) * (3 * p) ≤ (2 * k + 1 + 2 - 1) * p ^ 2 :=
          (by rw [show 2 * k + 1 + 2 - 1 = 2 * k + 2 by omega]; exact Nat.mul_le_mul_left _ hp2_ge)
        have := (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr (show (k + 2) * p ≤ N by nlinarith)
        omega
  exact (Int.natCast_dvd_natCast.mpr (pow_dvd_pow p hdiv)).trans (hh N)

private lemma pow_dvd_pi3_add_mod2 {p d N : ℕ} {g : ℕ → ℤ} (hp1 : p % 4 = 1)
    (hg1 : ValBoundAdd p g) (hN : (d * p + 1) / 2 ≤ N) : ((p ^ (d + d % 2) : ℕ) : ℤ) ∣ g N := by
  have hdiv : d + d % 2 ≤ 2 * ((N + 3 * (p - 1) / 4) / p) := by
    obtain ⟨k, hk⟩ : ∃ k, p = 4 * k + 1 := ⟨p / 4, by omega⟩
    rw [show 3 * (p - 1) / 4 = 3 * k by omega]
    rcases Nat.even_or_odd d with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have h2 : (r + r) * p ≤ 2 * N := (by generalize (r + r) * p = X at hN ⊢; omega)
      have := (Nat.le_div_iff_mul_le (by omega)).mpr (show r * p ≤ N + 3 * k by nlinarith); omega
    · have h2 : (2 * r + 1) * p ≤ 2 * N := (by generalize (2 * r + 1) * p = X at hN ⊢; omega)
      have := (Nat.le_div_iff_mul_le (by omega)).mpr (show (r + 1) * p ≤ N + 3 * k by nlinarith)
      omega
  exact (Int.natCast_dvd_natCast.mpr (pow_dvd_pow p hdiv)).trans (hg1 N)

private lemma pow_dvd_pi3_add {p d N : ℕ} {g : ℕ → ℤ} (hp1 : p % 4 = 1) (hg1 : ValBoundAdd p g)
    (hN : (d * p + 1) / 2 ≤ N) : ((p ^ d : ℕ) : ℤ) ∣ g N :=
  (Int.natCast_dvd_natCast.mpr (pow_dvd_pow p (Nat.le_add_right d _))).trans
    (pow_dvd_pi3_add_mod2 hp1 hg1 hN)

private lemma sum_Icc_one_eq_sum_range (M : ℕ) (F : ℕ → ℤ) :
    ∑ j ∈ Finset.Icc 1 M, F j = ∑ i ∈ Finset.range M, F (M - i) :=
  (Finset.sum_nbij (fun i ↦ M - i)
    (fun _ hi ↦ Finset.mem_Icc.mpr ⟨by rw [Finset.mem_range] at hi; omega, by omega⟩)
    (fun _ hi₁ _ hi₂ h ↦ by rw [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂; dsimp at h; omega)
    (fun j hj ↦ ⟨M - j, Finset.mem_coe.mpr (Finset.mem_range.mpr
      (by rw [Finset.mem_coe, Finset.mem_Icc] at hj; omega)),
      by rw [Finset.mem_coe, Finset.mem_Icc] at hj; dsimp; omega⟩) fun _ _ ↦ rfl).symm

private lemma pi1_dvd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ValBound p (fun N ↦ (pi1 N : ℤ)) :=
  fun N ↦ Int.natCast_dvd_natCast.mpr (pow_two_mul_div_dvd_pi1 hp hp2 N)
private lemma pi3_dvd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : ValBound p (fun N ↦ (pi3 N : ℤ)) :=
  fun N ↦ Int.natCast_dvd_natCast.mpr (pow_two_mul_div_dvd_pi3 hp hp2 N)
private lemma pi3_add_dvd {p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) :
    ValBoundAdd p (fun N ↦ (pi3 N : ℤ)) :=
  fun N ↦ Int.natCast_dvd_natCast.mpr (pow_two_mul_div_add_dvd_pi3 hp hp1 N)
private lemma pi1_half_dvd {p : ℕ} (hp3 : p % 4 = 3) : (p : ℤ) ∣ (pi1 ((p - 1) / 2) : ℤ) :=
  Int.natCast_dvd_natCast.mpr
    ((dvd_pow_self p (by decide : 2 ≠ 0)).trans (sq_dvd_pi1_half_prime_sub_one hp3))
end Helpers

section OddPrimesAndModThree
private lemma klein_lucas_step {f g : ℕ → ℤ} {p u n m A B : ℕ} (hp : p.Prime) (hu : p = 2 * u + 1)
    (hg : ValBound p g) (h2n1 : 2 * n + 1 = A * p + B) (hB : B < p) (hA : A ≤ 2 * u)
    (hzero_case : m = u → (p : ℤ) ∣ g (n - m) * genU f g m)
    (h_even_le : ∀ c' d', c' + c' ≤ A → d' + d' + 1 ≤ B → c' ≤ d' → p + (c' * p + d') ≤ n)
    (h_odd_le : ∀ c' d', 2 * c' + 1 ≤ A → 2 * d' + 2 ≤ B → c' ≤ d' →
      p + (c' * p + u + (d' + 1)) ≤ n)
    (ih1 : ∀ c' d', 1 ≤ c' → c' ≤ u → d' + 1 ≤ c' → m = c' * p + d' → (p : ℤ) ∣ genU f g m)
    (ih2 : ∀ c' d', 1 ≤ c' → c' ≤ u → d' ≤ c' → m = c' * p + u + d' → (p : ℤ) ∣ genU f g m) :
    (p : ℤ) ∣ ((2 * n + 1).choose (2 * m + 1) : ℤ) * g (n - m) * genU f g m := by
  by_cases hch : (p : ℤ) ∣ ((2 * n + 1).choose (2 * m + 1) : ℤ)
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hch _) _
  rw [h2n1] at hch; obtain ⟨hc, hr⟩ := le_div_and_mod_of_not_prime_dvd_choose hp hB hch
  set c := (2 * m + 1) / p; set r := (2 * m + 1) % p
  have hdiv : c * p + r = 2 * m + 1 :=
    (by simpa only [mul_comm p] using Nat.div_add_mod (2 * m + 1) p)
  rcases eq_or_ne r 0 with hr0 | hr0
  · rcases Nat.even_or_odd c with ⟨c', hc'⟩ | ⟨a', ha'⟩
    · exact absurd (show 2 * m + 1 = 2 * (c' * p) by rw [← hdiv, hr0, hc']; ring) (by omega)
    · have hm_eq : m = a' * p + u :=
        (by have : 2 * m + 1 = 2 * (a' * p + u) + 1 := (by rw [← hdiv, hr0, ha', hu]; ring); omega)
      rcases eq_or_ne a' 0 with rfl | ha'0
      · rw [zero_mul, zero_add] at hm_eq
        simpa only [mul_assoc] using dvd_mul_of_dvd_right (hzero_case hm_eq) _
      · exact dvd_mul_of_dvd_right (ih2 a' 0 (by omega) (by omega) (by omega) (by omega)) _
  · rcases Nat.even_or_odd c with ⟨c', hc'⟩ | ⟨c', hc'⟩ <;>
      rcases Nat.even_or_odd (r - 1) with ⟨d', hd'⟩ | ⟨d', hd'⟩
    · have hr1 : r = d' + d' + 1 := by omega
      have hm_eq : m = c' * p + d' :=
        (by have : 2 * m + 1 = 2 * (c' * p + d') + 1 := (by rw [← hdiv, hc', hr1]; ring); omega)
      rcases lt_or_ge d' c' with hdc | hcd
      · exact dvd_mul_of_dvd_right (ih1 c' d' (by omega) (by omega) (by omega) hm_eq) _
      · have hp_nm : p ≤ n - m := (by have := h_even_le c' d' (hc' ▸ hc) (hr1 ▸ hr) hcd; omega)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_of_prime_le hp_nm hp.pos hg) _) _
    · have hr1 : r = 2 * d' + 2 := by omega
      exact absurd (show 2 * m + 1 = 2 * (c' * p + d' + 1) by rw [← hdiv, hc', hr1]; ring)
        (by omega)
    · have hr1 : r = d' + d' + 1 := by omega
      exact absurd (show 2 * m + 1 = 2 * (c' * p + u + d' + 1) by rw [← hdiv, hc', hr1, hu]; ring)
        (by omega)
    · have hr1 : r = 2 * d' + 2 := by omega
      have hm_eq : m = c' * p + u + (d' + 1) := (by
        have : 2 * m + 1 = 2 * (c' * p + u + (d' + 1)) + 1 := (by rw [← hdiv, hc', hr1, hu]; ring)
        omega)
      rcases lt_or_ge d' c' with hdc | hcd
      · exact dvd_mul_of_dvd_right (ih2 c' (d' + 1) (by omega) (by omega) (by omega) hm_eq) _
      · have hp_nm : p ≤ n - m := (by have := h_odd_le c' d' (hc' ▸ hc) (hr1 ▸ hr) hcd; omega)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_of_prime_le hp_nm hp.pos hg) _) _

private lemma genU_klein_aux {f g : ℕ → ℤ} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hf : ValBound p f) (hg : ValBound p g)
    (hfg0 : (p : ℤ) ∣ f ((p - 1) / 2) ∨ ∀ N, (p + 1) / 2 ≤ N → (p : ℤ) ∣ g N) (n : ℕ) :
    ((∃ a b, 1 ≤ a ∧ a ≤ (p - 1) / 2 ∧ b + 1 ≤ a ∧ n = a * p + b) → (p : ℤ) ∣ genU f g n) ∧
      ((∃ a b, 1 ≤ a ∧ a ≤ (p - 1) / 2 ∧ b ≤ a ∧ n = a * p + (p - 1) / 2 + b) →
        (p : ℤ) ∣ genU f g n) := by
  obtain ⟨u, hu⟩ := hp.eq_two_or_odd'.resolve_left hp2; have hpu : (p - 1) / 2 = u := by omega
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    refine ⟨?_, ?_⟩
    · rintro ⟨a, b, ha1, ha2, hba, rfl⟩; rw [genU_eq f g (by nlinarith)]
      refine dvd_sub (dvd_of_prime_le (by nlinarith) hp.pos hf) (Finset.dvd_sum fun m hm ↦ ?_)
      rw [Finset.mem_range] at hm
      refine klein_lucas_step hp hu hg
        (show 2 * (a * p + b) + 1 = (2 * a) * p + (2 * b + 1) by ring) (by omega) (by omega)
        (fun hmu ↦ ?_) (fun _ _ _ _ _ ↦ by nlinarith) (fun _ _ _ _ _ ↦ by nlinarith)
        (fun c' d' h1 h2 h3 heq ↦ (ih m hm).1 ⟨c', d', h1, hpu ▸ h2, h3, heq⟩)
        (fun c' d' h1 h2 h3 heq ↦ (ih m hm).2 ⟨c', d', h1, hpu ▸ h2, h3, hpu.symm ▸ heq⟩)
      rw [hmu, ← hpu]; rcases hfg0 with hf0 | hg0
      · exact dvd_mul_of_dvd_right
          ((genU_half_prime_sub_one_modEq f g hp hp2).symm.dvd_iff.mp hf0) _
      · have hge : (p + 1) / 2 ≤ a * p + b - (p - 1) / 2 := (by
          rw [hpu, show (p + 1) / 2 = u + 1 by omega]
          have : u + (u + 1) ≤ a * p + b := (by nlinarith); omega)
        exact dvd_mul_of_dvd_left (hg0 _ hge) _
    · rintro ⟨a, b, ha1, ha2, hba, rfl⟩; rw [genU_eq f g (by nlinarith)]
      refine dvd_sub (dvd_of_prime_le (by nlinarith) hp.pos hf) (Finset.dvd_sum fun m hm ↦ ?_)
      rw [Finset.mem_range] at hm
      have h2n1 : 2 * (a * p + (p - 1) / 2 + b) + 1 = (2 * a + 1) * p + 2 * b :=
        (by rw [hpu, hu]; ring)
      rcases eq_or_lt_of_le ha2 with rfl | ha_lt
      · have hp_sq : (2 * ((p - 1) / 2) + 1) * p + 2 * b = p ^ 2 + 2 * b := by rw [hpu, hu]; ring
        rcases le_or_gt (2 * m + 1) (2 * b) with hmb | hbm
        · have hp_nm : p ≤ ((p - 1) / 2) * p + (p - 1) / 2 + b - m :=
            (by rw [hpu]; have : p + m ≤ u * p + u + b := (by nlinarith); omega)
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_of_prime_le hp_nm hp.pos hg) _) _
        · rcases lt_or_ge (2 * m + 1) (p ^ 2) with hmp2 | hp2m
          · have hch : (p : ℤ) ∣ ((2 * (((p - 1) / 2) * p + (p - 1) / 2 + b) + 1).choose
                (2 * m + 1) : ℤ) := by
              rw [h2n1, hp_sq]; refine prime_dvd_choose_of_mod_lt hp (k := 2) (by omega)
                (by rw [hpu] at hm; nlinarith) ?_
              have h2b_lt : 2 * b < p ^ 2 := (by rw [hpu] at hba; nlinarith)
              rw [add_comm (p ^ 2), Nat.add_mod_right, Nat.mod_eq_of_lt h2b_lt,
                Nat.mod_eq_of_lt hmp2]; exact hbm
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hch _) _
          · have hp2_odd : p ^ 2 = 2 * (2 * u ^ 2 + 2 * u) + 1 := by rw [hu]; ring
            set b' := m - (2 * u ^ 2 + 2 * u)
            have hm_eq : m = ((p - 1) / 2) * p + (p - 1) / 2 + b' :=
              (by rw [hpu]; have : u * p + u = 2 * u ^ 2 + 2 * u := (by rw [hu]; ring); omega)
            exact dvd_mul_of_dvd_right
              ((ih m hm).2 ⟨(p - 1) / 2, b', ha1, le_rfl, by rw [hm_eq] at hm; omega, hm_eq⟩) _
      · refine klein_lucas_step hp hu hg h2n1 (by omega) (by omega) (fun hmu ↦ ?_)
          (fun _ _ _ _ _ ↦ by rw [hpu]; nlinarith) (fun _ _ _ _ _ ↦ by rw [hpu]; nlinarith)
          (fun c' d' h1 h2 h3 heq ↦ (ih m hm).1 ⟨c', d', h1, hpu ▸ h2, h3, heq⟩)
          (fun c' d' h1 h2 h3 heq ↦ (ih m hm).2 ⟨c', d', h1, hpu ▸ h2, h3, by rw [hpu]; exact heq⟩)
        have hp_nm : p ≤ a * p + (p - 1) / 2 + b - m :=
          (by rw [hmu, hpu]; have : p ≤ a * p := (by nlinarith); omega)
        exact dvd_mul_of_dvd_left (dvd_of_prime_le hp_nm hp.pos hg) _

/-- First small-index divisibility property for `genU` modulo an odd prime $p$. -/
theorem genU_klein_first {f g : ℕ → ℤ} {p a b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hf : ∀ N, ((p ^ (2 * (N / p)) : ℕ) : ℤ) ∣ f N)
    (hg : ∀ N, ((p ^ (2 * (N / p)) : ℕ) : ℤ) ∣ g N)
    (hfg0 : (p : ℤ) ∣ f ((p - 1) / 2) ∨ ∀ N, (p + 1) / 2 ≤ N → (p : ℤ) ∣ g N)
    (ha1 : 1 ≤ a) (ha2 : a ≤ (p - 1) / 2) (hba : b + 1 ≤ a) : (p : ℤ) ∣ genU f g (a * p + b) :=
  (genU_klein_aux hp hp2 hf hg hfg0 (a * p + b)).1 ⟨a, b, ha1, ha2, hba, rfl⟩

/-- Second small-index divisibility property for `genU` modulo an odd prime $p$. -/
theorem genU_klein_second {f g : ℕ → ℤ} {p a b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hf : ∀ N, ((p ^ (2 * (N / p)) : ℕ) : ℤ) ∣ f N)
    (hg : ∀ N, ((p ^ (2 * (N / p)) : ℕ) : ℤ) ∣ g N)
    (hfg0 : (p : ℤ) ∣ f ((p - 1) / 2) ∨ ∀ N, (p + 1) / 2 ≤ N → (p : ℤ) ∣ g N)
    (ha1 : 1 ≤ a) (ha2 : a ≤ (p - 1) / 2) (hba : b ≤ a) :
    (p : ℤ) ∣ genU f g (a * p + (p - 1) / 2 + b) :=
  (genU_klein_aux hp hp2 hf hg hfg0 (a * p + (p - 1) / 2 + b)).2 ⟨a, b, ha1, ha2, hba, rfl⟩

/-- Vanishing of $u_{f, g}((p - 1) / 2)$ modulo an odd prime $p$ when $p \mid f((p - 1) / 2)$. -/
theorem genU_klein_zero {f g : ℕ → ℤ} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hf0 : (p : ℤ) ∣ f ((p - 1) / 2)) : (p : ℤ) ∣ genU f g ((p - 1) / 2) :=
  (genU_half_prime_sub_one_modEq f g hp hp2).symm.dvd_iff.mp hf0

private lemma romikU_hfg0 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (p : ℤ) ∣ (pi1 ((p - 1) / 2) : ℤ) ∨ ∀ N, (p + 1) / 2 ≤ N → (p : ℤ) ∣ (pi3 N : ℤ) := by
  obtain ⟨u, hu⟩ := hp.eq_two_or_odd'.resolve_left hp2
  rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h1 | h3
  · refine Or.inr fun N hN ↦ ?_
    simpa only [pow_one, Nat.cast_pow] using
      pow_dvd_pi3_add (d := 1) h1 (pi3_add_dvd hp h1) (by simpa only [one_mul] using hN)
  · exact Or.inl (pi1_half_dvd h3)

/-- For every odd prime $p$, $1 \le a \le (p - 1) / 2$, and $b \le a - 1$, $p \mid u(a p + b)$. -/
theorem romikU_klein_first {p a b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha1 : 1 ≤ a)
    (ha2 : a ≤ (p - 1) / 2) (hba : b + 1 ≤ a) : (p : ℤ) ∣ romikU (a * p + b) := by
  rw [romikU_def]; exact genU_klein_first hp hp2 (pi1_dvd hp hp2) (pi3_dvd hp hp2)
    (romikU_hfg0 hp hp2) ha1 ha2 hba

/-- Congruence form of `romikU_klein_first`: $u(a p + b) \equiv 0 \pmod{p}$. -/
theorem romikU_klein_first_modEq {p a b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha1 : 1 ≤ a)
    (ha2 : a ≤ (p - 1) / 2) (hba : b + 1 ≤ a) : romikU (a * p + b) ≡ 0 [ZMOD (p : ℤ)] :=
  Int.modEq_zero_iff_dvd.mpr (romikU_klein_first hp hp2 ha1 ha2 hba)

/-- For every odd prime $p$, $1 \le a \le (p - 1) / 2$, and $b \le a$,
$p \mid u(a p + (p - 1) / 2 + b)$. -/
theorem romikU_klein_second {p a b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha1 : 1 ≤ a)
    (ha2 : a ≤ (p - 1) / 2) (hba : b ≤ a) : (p : ℤ) ∣ romikU (a * p + (p - 1) / 2 + b) := by
  rw [romikU_def]; exact genU_klein_second hp hp2 (pi1_dvd hp hp2) (pi3_dvd hp hp2)
    (romikU_hfg0 hp hp2) ha1 ha2 hba

/-- Congruence form of `romikU_klein_second`: $u(a p + (p - 1) / 2 + b) \equiv 0 \pmod{p}$. -/
theorem romikU_klein_second_modEq {p a b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha1 : 1 ≤ a)
    (ha2 : a ≤ (p - 1) / 2) (hba : b ≤ a) :
    romikU (a * p + (p - 1) / 2 + b) ≡ 0 [ZMOD (p : ℤ)] :=
  Int.modEq_zero_iff_dvd.mpr (romikU_klein_second hp hp2 ha1 ha2 hba)

/-- For every prime $p \equiv 3 \pmod{4}$, $p$ divides $u((p - 1) / 2)$. -/
theorem romikU_klein_zero {p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3) :
    (p : ℤ) ∣ romikU ((p - 1) / 2) := by
  rw [romikU_def]; exact genU_klein_zero hp (by omega) (pi1_half_dvd hp3)

/-- Congruence form of `romikU_klein_zero`: $u((p - 1) / 2) \equiv 0 \pmod{p}$. -/
theorem romikU_klein_zero_modEq {p : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3) :
    romikU ((p - 1) / 2) ≡ 0 [ZMOD (p : ℤ)] :=
  Int.modEq_zero_iff_dvd.mpr (romikU_klein_zero hp hp3)

/-- Prime-square divisibility of `genU` for an odd prime $p$ when $p \mid f((p - 1) / 2)$. -/
theorem genU_dvd_prime_sq {f g : ℕ → ℤ} {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hf : ∀ N, ((p ^ (2 * (N / p)) : ℕ) : ℤ) ∣ f N)
    (hg : ∀ N, ((p ^ (2 * (N / p)) : ℕ) : ℤ) ∣ g N)
    (hf0 : (p : ℤ) ∣ f ((p - 1) / 2)) (hn : p ^ 2 / 2 ≤ n) :
    ((p ^ 2 : ℕ) : ℤ) ∣ genU f g n := by
  have hp3 : 3 ≤ p := lt_of_le_of_ne hp.two_le hp2.symm
  obtain ⟨u, hu⟩ := hp.eq_two_or_odd'.resolve_left hp2; have hpu : (p - 1) / 2 = u := by omega
  have hp2_odd : 2 * (p ^ 2 / 2) + 1 = p ^ 2 :=
    (by have : p ^ 2 = 2 * (2 * u ^ 2 + 2 * u) + 1 := (by rw [hu]; ring); omega)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [genU_eq f g (by nlinarith)]; refine dvd_sub
      (pow_dvd_of_mul_le hp.pos (k := 1) le_rfl (by nlinarith) hf) (Finset.dvd_sum fun m hm ↦ ?_)
    rw [Finset.mem_range] at hm; rcases le_or_gt (p ^ 2 / 2) m with hmp2 | hmp2
    · exact dvd_mul_of_dvd_right (ih m hm hmp2) _
    rcases le_or_gt p (n - m) with hpnm | hpnm
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (pow_dvd_of_mul_le hp.pos (k := 1) le_rfl (by omega) hg) _) _
    set A := 2 * m + 1; set B := 2 * (n - m)
    have hAB : A + B = 2 * n + 1 := by omega
    have hA_lt : A < p ^ 2 := by omega
    have hB_lt : B < p ^ 2 := (by have : 2 * p ≤ p ^ 2 := (by nlinarith); omega)
    rcases le_or_gt p (A % p + B % p) with hcarry1 | hno1
    · have hlog : 2 < Nat.log p (A + B) + 1 :=
        Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.one_lt (by omega))
      have hsub : ({1, 2} : Finset ℕ) ⊆
          {i ∈ Finset.Ico 1 (Nat.log p (A + B) + 1) | p ^ i ≤ A % p ^ i + B % p ^ i} :=
        fun i hi ↦ by
          rcases Finset.mem_insert.mp hi with rfl | hi2
          · exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩,
              by simpa only [pow_one] using hcarry1⟩
          · rw [Finset.mem_singleton.mp hi2]; exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
              ⟨by omega, hlog⟩, by rw [Nat.mod_eq_of_lt hA_lt, Nat.mod_eq_of_lt hB_lt]; omega⟩
      have hfac : 2 ≤ ((2 * n + 1).choose (2 * m + 1)).factorization p := (by
        rw [Nat.factorization_choose_eq_padicCarries hp (by omega),
          show 2 * n + 1 - (2 * m + 1) = B by omega, Nat.padicCarries_def]
        exact le_trans (by decide : 2 ≤ ({1, 2} : Finset ℕ).card) (Finset.card_le_card hsub))
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (Int.natCast_dvd_natCast.mpr ((pow_dvd_pow p hfac).trans (Nat.ordProj_dvd _ p))) _) _
    · have hch_dvd : (p : ℤ) ∣ ((2 * n + 1).choose (2 * m + 1) : ℤ) := (by
        refine prime_dvd_choose_of_mod_lt hp (k := 2) (by omega) (by omega) ?_
        rw [← hAB, show A + B = (A + B - p ^ 2) + p ^ 2 by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hA_lt]; omega)
      have hAp : A / p ≤ p - 1 :=
        (by have := Nat.div_lt_of_lt_mul (show A < p * p by nlinarith); omega)
      have hBp : B / p ≤ 1 := (by have := Nat.div_lt_of_lt_mul (show B < p * 2 by omega); omega)
      have hAp_eq : A / p = p - 1 := by
        have hdivA := Nat.div_add_mod A p; have hdivB := Nat.div_add_mod B p
        have := Nat.lt_of_mul_lt_mul_left (show p * p < p * (A / p + B / p + 1) by nlinarith)
        omega
      have hA_decomp : 2 * m + 1 = 2 * (u * p) + A % p := (by
        have h := Nat.div_add_mod A p; rw [hAp_eq, show p - 1 = 2 * u by omega] at h
        linarith [show A = 2 * m + 1 from rfl, show p * (2 * u) = 2 * (u * p) by ring])
      obtain ⟨b', hb'⟩ : Odd (A % p) :=
        (Nat.even_or_odd (A % p)).resolve_left fun ⟨w, hw⟩ ↦ by omega
      have hm_eq : m = ((p - 1) / 2) * p + b' := by rw [hpu]; omega
      have hb'_le : b' + 1 ≤ (p - 1) / 2 :=
        (by rw [hpu]; have : p ^ 2 = 2 * (u * p) + 2 * u + 1 := (by rw [hu]; ring); omega)
      have hum : (p : ℤ) ∣ genU f g m :=
        (by rw [hm_eq]; exact genU_klein_first hp hp2 hf hg (Or.inl hf0) (by omega) le_rfl hb'_le)
      exact pow_dvd_mul_three (e₁ := 1) (e₂ := 0) (e₃ := 1) (by omega)
        (by simpa only [pow_one] using hch_dvd) (by simp) (by simpa only [pow_one] using hum)

/-- For every prime $p \equiv 3 \pmod{4}$ and $n \ge \lfloor p^2 / 2 \rfloor$, $p^2 \mid u(n)$. -/
theorem romikU_dvd_prime_sq {p n : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3) (hn : p ^ 2 / 2 ≤ n) :
    ((p ^ 2 : ℕ) : ℤ) ∣ romikU n := by
  have hp2 : p ≠ 2 := by omega
  rw [romikU_def]; exact genU_dvd_prime_sq hp hp2 (pi1_dvd hp hp2) (pi3_dvd hp hp2)
    (pi1_half_dvd hp3) hn

/-- Congruence form of `romikU_dvd_prime_sq`: $u(n) \equiv 0 \pmod{p^2}$. -/
theorem romikU_modEq_zero_prime_sq {p n : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3)
    (hn : p ^ 2 / 2 ≤ n) : romikU n ≡ 0 [ZMOD (p ^ 2 : ℤ)] :=
  Int.modEq_zero_iff_dvd.mpr (by simpa only [Nat.cast_pow] using romikU_dvd_prime_sq hp hp3 hn)

/-- Prime-power divisibility of `genU` for an odd prime $p$ and $e \ge 2$ when
$p \mid f((p - 1) / 2)$. -/
theorem genU_dvd_prime_pow_of_mod_four_eq_three {f g : ℕ → ℤ} {p e n : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hf : ∀ N, ((p ^ (2 * (N / p)) : ℕ) : ℤ) ∣ f N)
    (hg : ∀ N, ((p ^ (2 * (N / p)) : ℕ) : ℤ) ∣ g N)
    (hf0 : (p : ℤ) ∣ f ((p - 1) / 2)) (he : 2 ≤ e) (hn : ((e - 1) * p ^ 2) / 2 ≤ n) :
    ((p ^ e : ℕ) : ℤ) ∣ genU f g n := by
  have hp3 : 3 ≤ p := lt_of_le_of_ne hp.two_le hp2.symm
  obtain ⟨u, hu⟩ := hp.eq_two_or_odd'.resolve_left hp2
  have hp2_odd : 2 * (p ^ 2 / 2) + 1 = p ^ 2 :=
    (by have : p ^ 2 = 2 * (2 * u ^ 2 + 2 * u) + 1 := (by rw [hu]; ring); omega)
  induction e using Nat.strong_induction_on generalizing n with
  | ind e ih_e =>
    rcases eq_or_lt_of_le he with rfl | he3
    · exact genU_dvd_prime_sq hp hp2 hf hg hf0 (by simpa using hn)
    induction n using Nat.strong_induction_on with
    | ind n ih_n =>
      have h2n1_ge : (e - 1) * p ^ 2 ≤ 2 * n + 1 :=
        (by generalize (e - 1) * p ^ 2 = X at hn ⊢; omega)
      have hn_pos : 0 < n := by
        have : 1 ≤ e - 1 := by omega
        have : 9 ≤ (e - 1) * p ^ 2 := by nlinarith
        omega
      rw [genU_eq f g hn_pos]
      refine dvd_sub (pow_dvd_sq_bound hp3 he hf hn) (Finset.dvd_sum fun m hm ↦ ?_)
      rw [Finset.mem_range] at hm; rcases le_or_gt (((e - 1) * p ^ 2) / 2) m with hme | hme
      · exact dvd_mul_of_dvd_right (ih_n m hm hme) _
      rcases le_or_gt (((e - 1) * p ^ 2) / 2) (n - m) with hnme | hnme
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_sq_bound hp3 he hg hnme) _) _
      have hm_ub : 2 * m + 2 ≤ (e - 1) * p ^ 2 :=
        (by generalize (e - 1) * p ^ 2 = X at hme ⊢; omega)
      have hnm_ub : 2 * (n - m) + 2 ≤ (e - 1) * p ^ 2 :=
        (by generalize (e - 1) * p ^ 2 = X at hnme ⊢; omega)
      have he1_split : (e - 1) * p ^ 2 = (e - 2) * p ^ 2 + p ^ 2 :=
        (by conv_lhs => rw [show e - 1 = (e - 2) + 1 by omega, add_one_mul])
      rcases lt_or_ge m (p ^ 2 / 2) with hmp2 | hmp2
      · have hnm_ge : (((e - 1 - 1) * p ^ 2) / 2) ≤ n - m := (by
          rw [show e - 1 - 1 = e - 2 by omega]; have : (e - 2) * p ^ 2 ≤ 2 * (n - m) := by omega
          generalize (e - 2) * p ^ 2 = X at this ⊢; omega)
        have hch : (p : ℤ) ∣ ((2 * n + 1).choose (2 * m + 1) : ℤ) := (by
          refine prime_dvd_choose_of_mod_lt hp (k := 2) (by omega) (by omega) ?_
          rw [show 2 * n + 1 = (2 * n + 1 - (e - 1) * p ^ 2) + (e - 1) * p ^ 2 by omega,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega)
        exact pow_dvd_mul_three (e₁ := 1) (e₂ := e - 1) (e₃ := 0) (by omega)
          (by simpa only [pow_one] using hch) (pow_dvd_sq_bound hp3 (by omega) hg hnm_ge) (by simp)
      · set q := (2 * m + 1) / p ^ 2; set d := q + 1
        have hqp2 : q * p ^ 2 ≤ 2 * m + 1 :=
          (by simpa only [mul_comm (p ^ 2)] using Nat.div_mul_le_self (2 * m + 1) (p ^ 2))
        have hlt_dp2 : 2 * m + 1 < d * p ^ 2 := (by
          have h := Nat.div_add_mod (2 * m + 1) (p ^ 2)
          have hmod := Nat.mod_lt (2 * m + 1) (pow_pos hp.pos 2); dsimp only [d, q] at *; nlinarith)
        have hq_ge : 1 ≤ q := Nat.div_pos (by omega) (pow_pos hp.pos 2)
        have hq_lt : q < e - 1 := Nat.div_lt_of_lt_mul
          (by linarith [mul_comm (e - 1) (p ^ 2)] : 2 * m + 1 < p ^ 2 * (e - 1))
        have hd_le : d ≤ e - 1 := hq_lt
        have hum : ((p ^ d : ℕ) : ℤ) ∣ genU f g m := ih_e d (by omega) (by omega)
          (by rw [show d - 1 = q by omega]; generalize q * p ^ 2 = X at hqp2 ⊢; omega)
        rcases lt_or_eq_of_le hd_le with hd_lt | hd_eq
        · have hnm_ge : (((e - d - 1) * p ^ 2) / 2) ≤ n - m := (by
            have : (e - 1) * p ^ 2 = (e - d - 1) * p ^ 2 + d * p ^ 2 :=
              (by rw [← add_mul]; congr 1; omega)
            have : (e - d - 1) * p ^ 2 ≤ 2 * (n - m) + 1 := by omega
            generalize (e - d - 1) * p ^ 2 = X at this ⊢; omega)
          exact pow_dvd_mul_three (e₁ := 0) (e₂ := e - d) (e₃ := d) (by omega) (by simp)
            (pow_dvd_sq_bound hp3 (by omega) hg hnm_ge) hum
        · rw [hd_eq] at hum; rcases le_or_gt p (n - m) with hpnm | hpnm
          · exact pow_dvd_mul_three (e₁ := 0) (e₂ := 1) (e₃ := e - 1) (by omega) (by simp)
              (by simpa only [pow_one] using dvd_of_prime_le hpnm hp.pos hg) hum
          · have hch : (p : ℤ) ∣ ((2 * n + 1).choose (2 * m + 1) : ℤ) := (by
              refine prime_dvd_choose_of_mod_lt hp (k := 2) (by omega) (by omega) ?_
              rw [show q = e - 2 by omega] at hqp2
              have hB_lt : 2 * (n - m) < p ^ 2 := (by have : 2 * p ≤ p ^ 2 := (by nlinarith); omega)
              rw [show 2 * n + 1 = (2 * n + 1 - (e - 1) * p ^ 2) + (e - 1) * p ^ 2 by omega,
                Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega),
                show 2 * m + 1 = (2 * m + 1 - (e - 2) * p ^ 2) + (e - 2) * p ^ 2 by omega,
                Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega)
            exact pow_dvd_mul_three (e₁ := 1) (e₂ := 0) (e₃ := e - 1) (by omega)
              (by simpa only [pow_one] using hch) (by simp) hum

/-- For every prime $p \equiv 3 \pmod{4}$, $e \ge 2$, and $n \ge \lfloor (e - 1) p^2 / 2 \rfloor$,
$p^e$ divides $u(n)$. -/
theorem romikU_dvd_prime_pow_of_mod_four_eq_three {p e n : ℕ} (hp : p.Prime) (hp3 : p % 4 = 3)
    (he : 2 ≤ e) (hn : ((e - 1) * p ^ 2) / 2 ≤ n) : ((p ^ e : ℕ) : ℤ) ∣ romikU n := by
  have hp2 : p ≠ 2 := by omega
  rw [romikU_def]; exact genU_dvd_prime_pow_of_mod_four_eq_three hp hp2 (pi1_dvd hp hp2)
    (pi3_dvd hp hp2) (pi1_half_dvd hp3) he hn

/-- Congruence form of `romikU_dvd_prime_pow_of_mod_four_eq_three`: $u(n) \equiv 0 \pmod{p^e}$. -/
theorem romikU_modEq_zero_prime_pow_of_mod_four_eq_three {p e n : ℕ} (hp : p.Prime)
    (hp3 : p % 4 = 3) (he : 2 ≤ e) (hn : ((e - 1) * p ^ 2) / 2 ≤ n) :
    romikU n ≡ 0 [ZMOD (p ^ e : ℤ)] :=
  Int.modEq_zero_iff_dvd.mpr
    (by simpa only [Nat.cast_pow] using romikU_dvd_prime_pow_of_mod_four_eq_three hp hp3 he hn)

/-- Counterexample showing that $p^{2 \lfloor N / p \rfloor} \mid f(N), g(N)$ alone does not imply
$p^2 \mid u_{f, g}(n)$ for $n \ge \lfloor p^2 / 2 \rfloor$ when $p \nmid f((p - 1) / 2)$. -/
theorem exists_genU_not_dvd_prime_sq_without_half_dvd :
    ∃ f g : ℕ → ℤ, (∀ N, ((3 ^ (2 * (N / 3)) : ℕ) : ℤ) ∣ f N) ∧
      (∀ N, ((3 ^ (2 * (N / 3)) : ℕ) : ℤ) ∣ g N) ∧
      3 ^ 2 / 2 ≤ 5 ∧ ¬ (((3 ^ 2 : ℕ) : ℤ) ∣ genU f g 5) := by
  let f : ℕ → ℤ := fun N ↦ ((3 ^ (2 * (N / 3)) : ℕ) : ℤ)
  refine ⟨f, f, fun _ ↦ dvd_rfl, fun _ ↦ dvd_rfl, by decide, ?_⟩
  simp only [genU_eq f f (by decide : 0 < 5), Finset.sum_range_succ, Finset.sum_range_zero,
    genU_eq f f (by decide : 0 < 4), genU_eq f f (by decide : 0 < 3),
    genU_eq f f (by decide : 0 < 2), genU_eq f f (by decide : 0 < 1), genU_zero, f]; decide
end OddPrimesAndModThree

section ModFourEqOne
private lemma dvd_summand_of_not_odd_mul_prime {f g : ℕ → ℤ} {p e n m : ℕ} (hp : p.Prime)
    (hp1 : p % 4 = 1) (hg1 : ValBoundAdd p g)
    (h_ind : ∀ h < e, 1 ≤ h → ∀ k, (h * p + 1) / 2 ≤ k → ((p ^ h : ℕ) : ℤ) ∣ genU f g k)
    (hmn : m < n) (hme : 2 * m < e * p) (hne : e * p ≤ 2 * n + 1)
    (hn_upper : 2 * n + 1 ≤ (e + 1) * p) (hnot_odd_mul : Even e ∨ ∀ i, m ≠ (p - 1) / 2 + i * p) :
    ((p ^ e : ℕ) : ℤ) ∣ ((2 * n + 1).choose (2 * m + 1) : ℤ) * g (n - m) * genU f g m := by
  obtain ⟨u, hu⟩ : ∃ u, p = 2 * u + 1 := ⟨p / 2, by omega⟩; set q := (2 * m) / p; set d := q + 1
  have hqp : q * p ≤ 2 * m := by simpa only [mul_comm p] using Nat.div_mul_le_self (2 * m) p
  have hlt_dp : 2 * m < d * p := (by
    have h := Nat.div_add_mod (2 * m) p; have hmod := Nat.mod_lt (2 * m) hp.pos
    dsimp only [d, q] at *; nlinarith)
  have hq_lt : q < e := Nat.div_lt_of_lt_mul (by linarith [mul_comm e p] : 2 * m < p * e)
  have hd_le : d ≤ e := hq_lt
  have hum : ((p ^ q : ℕ) : ℤ) ∣ genU f g m := by
    rcases eq_or_ne q 0 with hq0 | hq0
    · rw [hq0]; simp
    · exact h_ind q hq_lt (Nat.pos_of_ne_zero hq0) m (by generalize q * p = X at hqp ⊢; omega)
  have hnm_ceil : ((e - d) * p + 1) / 2 ≤ n - m := by
    have : (e - d) * p + d * p = e * p := by rw [← add_mul]; congr 1; omega
    have : (e - d) * p ≤ 2 * (n - m) := by omega
    generalize (e - d) * p = X at this ⊢
    omega
  rcases eq_or_lt_of_le (show 2 * m + 1 ≤ d * p by omega) with h2m1_eq | h2m1_lt
  · obtain ⟨i, hi⟩ : Odd d := (Nat.even_or_odd d).resolve_left fun ⟨w, hw⟩ ↦
      (by have : 2 * m + 1 = 2 * (w * p) := (by rw [h2m1_eq, hw]; ring); omega)
    rcases hnot_odd_mul with ⟨w, rfl⟩ | hno
    · exact pow_dvd_mul_three (e₁ := 0) (e₂ := w + w - d + 1) (e₃ := q) (by omega) (by simp)
        (by rw [show w + w - d + 1 = (w + w - d) + (w + w - d) % 2 by omega]
            exact pow_dvd_pi3_add_mod2 hp1 hg1 hnm_ceil) hum
    · refine False.elim (hno i ?_); rw [show (p - 1) / 2 = u by omega]
      have : 2 * m + 1 = 2 * (u + i * p) + 1 := (by rw [h2m1_eq, hi, hu]; ring); omega
  · have h2m1_lt' : 2 * m + 1 - q * p < p := (by have := add_one_mul q p; dsimp [d] at *; omega)
    have h2m1_mod : (2 * m + 1) % p = 2 * m + 1 - q * p := (by
      conv_lhs => rw [show 2 * m + 1 = (2 * m + 1 - q * p) + q * p by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2m1_lt'])
    rcases lt_or_ge ((2 * n + 1) % p) ((2 * m + 1) % p) with hmod_lt | hmod_ge
    · have hch : (p : ℤ) ∣ ((2 * n + 1).choose (2 * m + 1) : ℤ) :=
        prime_dvd_choose_of_mod_lt hp le_rfl (by omega) (by simpa only [pow_one] using hmod_lt)
      exact pow_dvd_mul_three (e₁ := 1) (e₂ := e - d) (e₃ := q) (by omega)
        (by simpa only [pow_one] using hch) (pow_dvd_pi3_add hp1 hg1 hnm_ceil) hum
    · have h2n1_lt : 2 * n + 1 < (e + 1) * p := (eq_or_lt_of_le hn_upper).resolve_left fun heq ↦
        (by rw [heq, Nat.mul_mod_left, h2m1_mod] at hmod_ge; omega)
      have h2n1_lt' : 2 * n + 1 - e * p < p := (by have := add_one_mul e p; omega)
      have h2n1_mod : (2 * n + 1) % p = 2 * n + 1 - e * p := (by
        conv_lhs => rw [show 2 * n + 1 = (2 * n + 1 - e * p) + e * p by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2n1_lt'])
      have hnm_ceil' : ((e - d + 1) * p + 1) / 2 ≤ n - m := (by
        have : (e - d + 1) * p + q * p = e * p := (by rw [← add_mul]; congr 1; omega)
        have : (e - d + 1) * p ≤ 2 * (n - m) := by omega
        generalize (e - d + 1) * p = X at this ⊢; omega)
      exact pow_dvd_mul_three (e₁ := 0) (e₂ := e - d + 1) (e₃ := q) (by omega) (by simp)
        (pow_dvd_pi3_add hp1 hg1 hnm_ceil') hum

private lemma genU_odd_exp_modEq_sum {f g : ℕ → ℤ} {p M n K : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1)
    (hg1 : ValBoundAdd p g)
    (h_ind : ∀ h < 2 * M + 1, 1 ≤ h → ∀ m, (h * p + 1) / 2 ≤ m → ((p ^ h : ℕ) : ℤ) ∣ genU f g m)
    (ih_n : ∀ m < n, ((2 * M + 1) * p + 1) / 2 ≤ m → ((p ^ (2 * M + 1) : ℕ) : ℤ) ∣ genU f g m)
    (hn_pos : 0 < n) (hne : (2 * M + 1) * p ≤ 2 * n + 1) (hn_upper : 2 * n + 1 ≤ (2 * M + 2) * p)
    (hK_sub : ∀ i < K, (p - 1) / 2 + i * p < n)
    (hK_cov : ∀ i, (p - 1) / 2 + i * p < n → (p - 1) / 2 + i * p < ((2 * M + 1) * p + 1) / 2 →
      i < K) :
    genU f g n ≡ f n - ∑ i ∈ Finset.range K,
      ((2 * n + 1).choose ((2 * i + 1) * p) : ℤ) * g (n - ((p - 1) / 2 + i * p)) *
        genU f g ((p - 1) / 2 + i * p) [ZMOD (p ^ (2 * M + 1) : ℤ)] := by
  obtain ⟨u, hu⟩ : ∃ u, p = 2 * u + 1 := ⟨p / 2, by omega⟩; have hpu : (p - 1) / 2 = u := by omega
  rw [genU_eq f g hn_pos]
  let term : ℕ → ℤ := fun m ↦ ((2 * n + 1).choose (2 * m + 1) : ℤ) * g (n - m) * genU f g m
  let ψ : ℕ → ℕ := fun i ↦ (p - 1) / 2 + i * p
  have hinj : Set.InjOn ψ ↑(Finset.range K) := fun _ _ _ _ h ↦
    Nat.mul_right_cancel hp.pos (Nat.add_left_cancel h)
  have hsub : (Finset.range K).image ψ ⊆ Finset.range n := fun m hm ↦ by
    rcases Finset.mem_image.mp hm with ⟨i, hi, rfl⟩
    exact Finset.mem_range.mpr (hK_sub i (Finset.mem_range.mp hi))
  have hdvd_sdiff : ((p ^ (2 * M + 1) : ℕ) : ℤ) ∣
      ∑ m ∈ Finset.range n \ (Finset.range K).image ψ, term m := by
    refine Finset.dvd_sum fun m hm ↦ ?_; rw [Finset.mem_sdiff, Finset.mem_range] at hm
    rcases le_or_gt (((2 * M + 1) * p + 1) / 2) m with hme | hme
    · exact dvd_mul_of_dvd_right (ih_n m hm.1 hme) _
    · have h2m : 2 * m < (2 * M + 1) * p := (by generalize (2 * M + 1) * p = X at hme ⊢; omega)
      exact dvd_summand_of_not_odd_mul_prime hp hp1 hg1 h_ind hm.1 h2m hne hn_upper
        (Or.inr fun i hi ↦ hm.2 (Finset.mem_image.mpr
          ⟨i, Finset.mem_range.mpr (hK_cov i (hi ▸ hm.1) (hi ▸ hme)), hi.symm⟩))
  have hsum_split : ∑ m ∈ Finset.range n, term m = ∑ i ∈ Finset.range K, term (ψ i) +
      ∑ m ∈ Finset.range n \ (Finset.range K).image ψ, term m :=
    (by rw [add_comm, ← Finset.sum_image hinj, Finset.sum_sdiff hsub])
  have h2psi : ∀ i, 2 * ψ i + 1 = (2 * i + 1) * p := fun i ↦ by dsimp only [ψ]; rw [hpu, hu]; ring
  change f n - ∑ m ∈ Finset.range n, term m ≡ _ [ZMOD ((p : ℤ) ^ (2 * M + 1))]
  rw [hsum_split, Int.modEq_iff_dvd]
  have hrew : ∑ i ∈ Finset.range K,
      ((2 * n + 1).choose ((2 * i + 1) * p) : ℤ) * g (n - ψ i) * genU f g (ψ i) =
      ∑ i ∈ Finset.range K, term (ψ i) :=
    Finset.sum_congr rfl fun i _ ↦ by dsimp only [term]; rw [h2psi i]
  rw [hrew, show (f n - ∑ i ∈ Finset.range K, term (ψ i)) - (f n - (∑ i ∈ Finset.range K, term (ψ i)
    + ∑ m ∈ Finset.range n \ (Finset.range K).image ψ, term m)) =
    ∑ m ∈ Finset.range n \ (Finset.range K).image ψ, term m by ring]
  simpa only [Nat.cast_pow] using hdvd_sdiff

/-- Recursive congruence for $u_{f, g}((e p - 1) / 2)$ modulo $p^e$ when $p \equiv 1 \pmod{4}$ is
prime and $e$ is odd. -/
theorem genU_odd_mul_prime_sub_one_div_two_modEq {f g : ℕ → ℤ} {p e : ℕ} (hp : p.Prime)
    (hp1 : p % 4 = 1) (hg1 : ∀ N, ((p ^ (2 * ((N + 3 * (p - 1) / 4) / p)) : ℕ) : ℤ) ∣ g N)
    (he : Odd e)
    (h_ind : ∀ h < e, 1 ≤ h → ∀ m, (h * p + 1) / 2 ≤ m → ((p ^ h : ℕ) : ℤ) ∣ genU f g m) :
    genU f g ((e * p - 1) / 2) ≡
      f ((e * p - 1) / 2) - ∑ i ∈ Finset.Icc 1 ((e - 1) / 2),
        ((e * p).choose (2 * i * p) : ℤ) * g (i * p) * genU f g ((e * p - 1) / 2 - i * p)
        [ZMOD (p ^ e : ℤ)] := by
  obtain ⟨u, hu⟩ : ∃ u, p = 2 * u + 1 := ⟨p / 2, by omega⟩; have hpu : (p - 1) / 2 = u := by omega
  obtain ⟨M, rfl⟩ := he; set n := ((2 * M + 1) * p - 1) / 2
  have hn_eq : n = u + M * p :=
    (by dsimp only [n]; have : (2 * M + 1) * p = 2 * (u + M * p) + 1 := (by rw [hu]; ring); omega)
  have h2n1 : 2 * n + 1 = (2 * M + 1) * p := by rw [hn_eq, hu]; ring
  have hbase := genU_odd_exp_modEq_sum (f := f) (g := g) (M := M) (n := n) (K := M) hp hp1 hg1
    h_ind (fun m hm hme ↦ absurd hme (by rw [← h2n1]; omega))
    (by have := hp.two_le; rw [hn_eq]; omega) (by omega)
    (by rw [h2n1]; exact Nat.mul_le_mul_right p (by omega))
    (fun i hi ↦ by rw [hpu, hn_eq]; nlinarith) (fun i hi _ ↦ by rw [hpu, hn_eq] at hi; nlinarith)
  rw [show (2 * M + 1 - 1) / 2 = M by omega, sum_Icc_one_eq_sum_range]; refine hbase.trans ?_
  suffices hsum : ∑ i ∈ Finset.range M,
        ((2 * n + 1).choose ((2 * i + 1) * p) : ℤ) * g (n - ((p - 1) / 2 + i * p)) *
          genU f g ((p - 1) / 2 + i * p) =
      ∑ i ∈ Finset.range M, (((2 * M + 1) * p).choose (2 * (M - i) * p) : ℤ) * g ((M - i) * p) *
        genU f g (n - (M - i) * p) by rw [hsum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_range] at hi
  have hmp : (M - i) * p + i * p = M * p := by rw [← add_mul]; congr 1; omega
  have hch : (2 * n + 1).choose ((2 * i + 1) * p) = ((2 * M + 1) * p).choose (2 * (M - i) * p) :=
    (by rw [h2n1, ← Nat.choose_symm (Nat.mul_le_mul_right p (by omega))]; congr 1
        have : 2 * (M - i) * p + (2 * i + 1) * p = (2 * M + 1) * p :=
          (by rw [← add_mul]; congr 1; omega)
        omega)
  rw [hch, show n - ((p - 1) / 2 + i * p) = (M - i) * p by rw [hn_eq, hpu]; omega,
    show (p - 1) / 2 + i * p = n - (M - i) * p by rw [hn_eq, hpu]; omega]

/-- For a prime $p \equiv 1 \pmod{4}$ and odd $e \ge 1$, if $p^h \mid u(m)$ for all $1 \le h < e$
and $m \ge \lceil h p / 2 \rceil$, then $u((e p - 1) / 2) \equiv \Pi_1((e p - 1) / 2) -
\sum_{i=1}^{(e-1)/2} \binom{e p}{2 i p} \Pi_3(i p) u((e p - 1) / 2 - i p) \pmod{p^e}$. -/
theorem romikU_odd_mul_prime_sub_one_div_two_modEq {p e : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1)
    (he : Odd e)
    (h_ind : ∀ h < e, 1 ≤ h → ∀ m, (h * p + 1) / 2 ≤ m → ((p ^ h : ℕ) : ℤ) ∣ romikU m) :
    romikU ((e * p - 1) / 2) ≡ (pi1 ((e * p - 1) / 2) : ℤ) - ∑ i ∈ Finset.Icc 1 ((e - 1) / 2),
      ((e * p).choose (2 * i * p) : ℤ) * (pi3 (i * p) : ℤ) * romikU ((e * p - 1) / 2 - i * p)
      [ZMOD (p ^ e : ℤ)] := by
  simp only [romikU_def] at h_ind ⊢
  exact genU_odd_mul_prime_sub_one_div_two_modEq hp hp1 (pi3_add_dvd hp hp1) he h_ind

/-- Finite set of strictly decreasing chains $M = \alpha_0 > \dots > \alpha_k \ge 0$ in `ℕ`. -/
def uDecreasingChains : ℕ → Finset (List ℕ)
  | M => insert [M] <| (Finset.range M).attach.biUnion fun ⟨m, _⟩ ↦
      (uDecreasingChains m).map ⟨fun β ↦ M :: β, List.cons_injective⟩
termination_by M => M
decreasing_by exact Finset.mem_range.mp ‹_›

private lemma uDecreasingChains_eq_insert (M : ℕ) : uDecreasingChains M =
    insert [M] ((Finset.range M).biUnion fun m ↦
      (uDecreasingChains m).map ⟨fun β ↦ M :: β, List.cons_injective⟩) := by
  rw [uDecreasingChains]; congr 1; ext α; simp

/-- At $M = 0$, the only decreasing chain is `[0]`. -/
theorem uDecreasingChains_zero : uDecreasingChains 0 = {[0]} := by
  rw [uDecreasingChains_eq_insert]; simp

/-- Characterization of `uDecreasingChains M` by head entry and strict decrease. -/
@[simp]
theorem mem_uDecreasingChains_iff {M : ℕ} {α : List ℕ} :
    α ∈ uDecreasingChains M ↔ α.head? = some M ∧ α.IsChain (· > ·) := by
  induction M using Nat.strong_induction_on generalizing α with
  | ind M ih =>
    rw [uDecreasingChains_eq_insert]
    simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨m, hmM, β, hβ, rfl⟩)
      · exact ⟨rfl, List.isChain_singleton M⟩
      · obtain ⟨hhead, hchain⟩ := (ih m hmM).mp hβ; cases β with
        | nil => simp at hhead
        | cons b γ =>
          simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
          exact ⟨rfl, List.isChain_cons_cons.mpr ⟨hmM, hchain⟩⟩
    · rintro ⟨hhead, hchain⟩; cases α with
      | nil => simp at hhead
      | cons a β =>
        simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead; cases β with
        | nil => exact Or.inl rfl
        | cons m γ =>
          obtain ⟨hmM, hchain'⟩ := List.isChain_cons_cons.mp hchain
          exact Or.inr ⟨m, hmM, m :: γ, (ih m hmM).mpr ⟨rfl, hchain'⟩, rfl⟩

private lemma sum_uDecreasingChains (M : ℕ) (F : List ℕ → ℤ) :
    ∑ α ∈ uDecreasingChains M, F α =
      F [M] + ∑ m ∈ Finset.range M, ∑ β ∈ uDecreasingChains m, F (M :: β) := by
  let emb : List ℕ ↪ List ℕ := ⟨fun β ↦ M :: β, List.cons_injective⟩
  rw [uDecreasingChains_eq_insert, Finset.sum_insert]
  · congr 1; rw [Finset.sum_biUnion (fun m₁ _ m₂ _ hne s hs₁ hs₂ α hα ↦ ?_)]
    · exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_map _ emb F
    · have h1 := hs₁ hα; have h2 := hs₂ hα
      simp only [Finset.mem_map, mem_uDecreasingChains_iff] at h1 h2
      rcases h1 with ⟨β₁, ⟨hh₁, _⟩, rfl⟩; rcases h2 with ⟨β₂, ⟨hh₂, _⟩, hcons⟩
      rw [← (List.cons.inj hcons).2, hh₂, Option.some.injEq] at hh₁; exact False.elim (hne hh₁.symm)
  · simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_map, mem_uDecreasingChains_iff,
      not_exists, not_and]
    rintro m _ β ⟨hhead, _⟩ hcons; rw [(List.cons.inj hcons).2] at hhead; simp at hhead

/-- Signed binomial-product weight attached to a decreasing chain $\alpha$. -/
def uChainTerm (f g : ℕ → ℤ) (p : ℕ) : List ℕ → ℤ
  | [] => 0
  | [a] => f ((p - 1) / 2 + a * p)
  | a :: b :: rest => - (((2 * a + 1) * p).choose ((2 * b + 1) * p) : ℤ) * g ((a - b) * p) *
      uChainTerm f g p (b :: rest)

/-- Evaluation of `uChainTerm` on a singleton chain `[a]`. -/
@[simp]
theorem uChainTerm_singleton (f g : ℕ → ℤ) (p a : ℕ) :
    uChainTerm f g p [a] = f ((p - 1) / 2 + a * p) := by rw [uChainTerm]

/-- Explicit product formula for `uChainTerm` on any nonempty chain $\alpha$. -/
theorem uChainTerm_eq (f g : ℕ → ℤ) (p : ℕ) {α : List ℕ} (hα : α ≠ []) :
    uChainTerm f g p α = (-1 : ℤ) ^ (α.length - 1) * f ((p - 1) / 2 + α.getLast hα * p) *
      ∏ j ∈ Finset.range (α.length - 1),
        (((2 * α.getD j 0 + 1) * p).choose ((2 * α.getD (j + 1) 0 + 1) * p) : ℤ) *
          g ((α.getD j 0 - α.getD (j + 1) 0) * p) := by
  induction α with
  | nil => exact absurd rfl hα
  | cons a rest ih =>
    cases rest with
    | nil => simp [uChainTerm]
    | cons b γ =>
      have hne : b :: γ ≠ [] := List.cons_ne_nil b γ
      rw [uChainTerm, ih hne, show (a :: b :: γ).length - 1 = ((b :: γ).length - 1) + 1 by simp,
        show (a :: b :: γ).getLast hα = (b :: γ).getLast hne from rfl, Finset.prod_range_succ']
      simp only [List.getD_cons_zero, List.getD_cons_succ, pow_succ]; ring

private lemma uChainTerm_cons_of_mem (f g : ℕ → ℤ) (p M m : ℕ) {β : List ℕ}
    (hβ : β ∈ uDecreasingChains m) : uChainTerm f g p (M :: β) =
      - (((2 * M + 1) * p).choose ((2 * m + 1) * p) : ℤ) * g ((M - m) * p) *
        uChainTerm f g p β := by
  obtain ⟨hhead, _⟩ := mem_uDecreasingChains_iff.mp hβ; cases β with
  | nil => simp at hhead
  | cons b γ =>
    simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead; rw [uChainTerm]

private lemma sum_uDecreasingChains_uChainTerm (f g : ℕ → ℤ) (p M : ℕ) :
    ∑ α ∈ uDecreasingChains M, uChainTerm f g p α = f ((p - 1) / 2 + M * p) -
      ∑ m ∈ Finset.range M, (((2 * M + 1) * p).choose ((2 * m + 1) * p) : ℤ) * g ((M - m) * p) *
        (∑ β ∈ uDecreasingChains m, uChainTerm f g p β) := by
  rw [sum_uDecreasingChains, uChainTerm_singleton, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun β hβ ↦ by rw [uChainTerm_cons_of_mem f g p M m hβ]; ring

private lemma dvd_uChainTerm {f g : ℕ → ℤ} {p i : ℕ} (hp : 0 < p) (hf : ValBound p f)
    (hg : ValBound p g) (hp_odd : (p - 1) / 2 < p) {α : List ℕ} (hα : α ∈ uDecreasingChains i) :
    ((p ^ (2 * i) : ℕ) : ℤ) ∣ uChainTerm f g p α := by
  induction i using Nat.strong_induction_on generalizing α with
  | ind i ih =>
    obtain ⟨hhead, hchain⟩ := mem_uDecreasingChains_iff.mp hα; cases α with
    | nil => simp at hhead
    | cons a β =>
      simp only [List.head?_cons, Option.some.injEq] at hhead; cases β with
      | nil =>
        rw [hhead, uChainTerm_singleton]
        have hdiv : ((p - 1) / 2 + i * p) / p = i :=
          (by rw [Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hp_odd, zero_add])
        simpa only [hdiv] using hf ((p - 1) / 2 + i * p)
      | cons m γ =>
        rw [hhead] at hchain ⊢; obtain ⟨hmi, hchain'⟩ := List.isChain_cons_cons.mp hchain
        have hβ : m :: γ ∈ uDecreasingChains m := mem_uDecreasingChains_iff.mpr ⟨rfl, hchain'⟩
        rw [uChainTerm_cons_of_mem f g p i m hβ]
        have hg_dvd : ((p ^ (2 * (i - m)) : ℕ) : ℤ) ∣ g ((i - m) * p) :=
          (by simpa only [Nat.mul_div_cancel _ hp] using hg ((i - m) * p))
        exact pow_dvd_mul_three (e₁ := 0) (e₂ := 2 * (i - m)) (e₃ := 2 * m) (by omega)
          (by simp) hg_dvd (ih m hmi hβ)

/-- Non-recursive decreasing-chain congruence for $u_{f, g}((e p - 1) / 2)$ modulo $p^e$ when
$p \equiv 1 \pmod{4}$ is prime and $e$ is odd. -/
theorem genU_odd_mul_prime_sub_one_div_two_chain_modEq {f g : ℕ → ℤ} {p e : ℕ} (hp : p.Prime)
    (hp1 : p % 4 = 1) (hg : ∀ N, ((p ^ (2 * (N / p)) : ℕ) : ℤ) ∣ g N)
    (hg1 : ∀ N, ((p ^ (2 * ((N + 3 * (p - 1) / 4) / p)) : ℕ) : ℤ) ∣ g N) (he : Odd e)
    (h_ind : ∀ h < e, 1 ≤ h → ∀ m, (h * p + 1) / 2 ≤ m → ((p ^ h : ℕ) : ℤ) ∣ genU f g m) :
    genU f g ((e * p - 1) / 2) ≡
      ∑ α ∈ uDecreasingChains ((e - 1) / 2), uChainTerm f g p α [ZMOD (p ^ e : ℤ)] := by
  obtain ⟨u, hu⟩ : ∃ u, p = 2 * u + 1 := ⟨p / 2, by omega⟩; have hpu : (p - 1) / 2 = u := by omega
  obtain ⟨M, rfl⟩ := he
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    have hstep := genU_odd_mul_prime_sub_one_div_two_modEq hp hp1 hg1 ⟨M, rfl⟩ h_ind
    have hM_half : (2 * M + 1 - 1) / 2 = M := by omega
    have hn_eq : ((2 * M + 1) * p - 1) / 2 = (p - 1) / 2 + M * p :=
      (by rw [hpu]; have : (2 * M + 1) * p = 2 * (u + M * p) + 1 := (by rw [hu]; ring); omega)
    rw [hM_half] at hstep ⊢; rw [sum_uDecreasingChains_uChainTerm, ← hn_eq]
    refine hstep.trans (Int.ModEq.sub_left _ ?_)
    rw [sum_Icc_one_eq_sum_range, Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun m hm ↦ ?_; rw [Finset.mem_range] at hm
    have harg : ((2 * M + 1) * p - 1) / 2 - (M - m) * p = ((2 * m + 1) * p - 1) / 2 := (by
      have h1 : (2 * m + 1) * p = 2 * (u + m * p) + 1 := by rw [hu]; ring
      have h2 : M * p = m * p + (M - m) * p := (by rw [← add_mul]; congr 1; omega)
      rw [hn_eq, hpu]; omega)
    have hch : ((2 * M + 1) * p).choose (2 * (M - m) * p) =
        ((2 * M + 1) * p).choose ((2 * m + 1) * p) := (by
      rw [← Nat.choose_symm (Nat.mul_le_mul_right p (by omega))]; congr 1
      have : (2 * m + 1) * p + 2 * (M - m) * p = (2 * M + 1) * p :=
        (by rw [← add_mul]; congr 1; omega)
      omega)
    rw [harg, hch]; have hih := ih m hm (fun h hh h1 k hk ↦ h_ind h (by omega) h1 k hk)
    rw [show (2 * m + 1 - 1) / 2 = m by omega] at hih
    have hg_dvd : ((p ^ (2 * (M - m)) : ℕ) : ℤ) ∣
        (((2 * M + 1) * p).choose ((2 * m + 1) * p) : ℤ) * g ((M - m) * p) :=
      dvd_mul_of_dvd_right (by simpa only [Nat.mul_div_cancel _ hp.pos] using hg ((M - m) * p)) _
    exact Int.modEq_iff_dvd.mp (modEq_mul_left_of_dvd (e := 2 * M + 1) (by omega) hg_dvd hih)

/-- Non-recursive decreasing-chain congruence for $u((e p - 1) / 2)$ modulo $p^e$ when
$p \equiv 1 \pmod{4}$ is prime and $e$ is odd. -/
theorem romikU_odd_mul_prime_sub_one_div_two_chain_modEq {p e : ℕ} (hp : p.Prime)
    (hp1 : p % 4 = 1) (he : Odd e)
    (h_ind : ∀ h < e, 1 ≤ h → ∀ m, (h * p + 1) / 2 ≤ m → ((p ^ h : ℕ) : ℤ) ∣ romikU m) :
    romikU ((e * p - 1) / 2) ≡ ∑ α ∈ uDecreasingChains ((e - 1) / 2),
      uChainTerm (fun j ↦ (pi1 j : ℤ)) (fun j ↦ (pi3 j : ℤ)) p α [ZMOD (p ^ e : ℤ)] := by
  simp only [romikU_def] at h_ind ⊢
  exact genU_odd_mul_prime_sub_one_div_two_chain_modEq hp hp1 (pi3_dvd hp (by omega))
    (pi3_add_dvd hp hp1) he h_ind

private lemma modEq_triple_mul {p M i : ℕ} {r x₁ x₂ y₁ y₂ z₁ z₂ : ℤ} (hi : i ≤ M)
    (hx : x₁ ≡ x₂ [ZMOD (p : ℤ)]) (hy₁ : ((p ^ (2 * (M - i)) : ℕ) : ℤ) ∣ y₁)
    (hz₁ : ((p ^ (2 * i) : ℕ) : ℤ) ∣ z₁) (hz : z₁ ≡ z₂ [ZMOD (p ^ (2 * i + 1) : ℤ)])
    (hy : y₁ ≡ y₂ * r [ZMOD (p ^ (2 * (M - i) + 1) : ℤ)])
    (hz₂ : ((p ^ (2 * i) : ℕ) : ℤ) ∣ z₂) :
    ((p : ℤ) ^ (2 * M + 1)) ∣ r * (x₂ * y₂ * z₂) - x₁ * y₁ * z₁ := by
  rw [show r * (x₂ * y₂ * z₂) - x₁ * y₁ * z₁ =
    (x₂ - x₁) * y₁ * z₁ + x₂ * y₁ * (z₂ - z₁) + x₂ * (y₂ * r - y₁) * z₂ by ring]
  have ht1 := pow_dvd_mul_three (e := 2 * M + 1) (e₁ := 1) (e₂ := 2 * (M - i)) (e₃ := 2 * i)
    (by omega) (by simpa only [pow_one, Nat.cast_pow] using Int.modEq_iff_dvd.mp hx) hy₁ hz₁
  have ht2 := pow_dvd_mul_three (e := 2 * M + 1) (e₁ := 0) (e₂ := 2 * (M - i)) (e₃ := 2 * i + 1)
    (x := x₂) (by omega) (by simp) hy₁ (by simpa only [Nat.cast_pow] using Int.modEq_iff_dvd.mp hz)
  have ht3 := pow_dvd_mul_three (e := 2 * M + 1) (e₁ := 0) (e₂ := 2 * (M - i) + 1) (e₃ := 2 * i)
    (x := x₂) (by omega) (by simp) (by simpa only [Nat.cast_pow] using Int.modEq_iff_dvd.mp hy) hz₂
  simpa only [Nat.cast_pow] using dvd_add (dvd_add ht1 ht2) ht3

/-- Prime-power divisibility of `genU` for $p \equiv 1 \pmod{4}$ under the valuation bounds and
multiplicative tail congruences modulo $p^{2k+1}$. -/
theorem genU_dvd_prime_pow_of_mod_four_eq_one {f g : ℕ → ℤ} {p e n : ℕ} (hp : p.Prime)
    (hp1 : p % 4 = 1) (hf : ∀ N, ((p ^ (2 * (N / p)) : ℕ) : ℤ) ∣ f N)
    (hg : ∀ N, ((p ^ (2 * (N / p)) : ℕ) : ℤ) ∣ g N)
    (hg1 : ∀ N, ((p ^ (2 * ((N + 3 * (p - 1) / 4) / p)) : ℕ) : ℤ) ∣ g N) (hg0 : g 0 = 1)
    (hg_shift : ∀ k r, r < p → g (k * p + r) ≡ g (k * p) * g r [ZMOD (p ^ (2 * k + 1) : ℤ)])
    (hf_shift : ∀ k r, r < p →
      f ((p - 1) / 2 + k * p + r) ≡ f ((p - 1) / 2 + k * p) * g r [ZMOD (p ^ (2 * k + 1) : ℤ)])
    (hn : (e * p + 1) / 2 ≤ n) : ((p ^ e : ℕ) : ℤ) ∣ genU f g n := by
  obtain ⟨u, hu⟩ : ∃ u, p = 2 * u + 1 := ⟨p / 2, by omega⟩; have hpu : (p - 1) / 2 = u := by omega
  induction e using Nat.strong_induction_on generalizing n with
  | ind e ih_e =>
    rcases eq_or_ne e 0 with rfl | he0
    · simp
    induction n using Nat.strong_induction_on with
    | ind n ih_n =>
      have h2n_ge : e * p ≤ 2 * n := (by generalize e * p = X at hn ⊢; omega)
      have hn_pos : 0 < n := (by have := hp.pos; have : 1 ≤ e := (by omega); nlinarith)
      rcases le_or_gt (((e + 1) * p + 1) / 2) n with hn_big | hn_mid
      · rw [genU_eq f g hn_pos]
        have h2n_big : (e + 1) * p ≤ 2 * n := (by generalize (e + 1) * p = X at hn_big ⊢; omega)
        have hfn : ((p ^ e : ℕ) : ℤ) ∣ f n := by
          rcases Nat.even_or_odd (e + 1) with ⟨k, hk⟩ | ⟨k, hk⟩ <;>
            exact pow_dvd_of_mul_le hp.pos (k := k) (by omega) (by rw [hk] at h2n_big; nlinarith) hf
        refine dvd_sub hfn (Finset.dvd_sum fun m hm ↦ ?_); rw [Finset.mem_range] at hm
        rcases le_or_gt ((e * p + 1) / 2) m with hme | hme
        · exact dvd_mul_of_dvd_right (ih_n m hm hme) _
        · have h2m_lt : 2 * m < e * p := (by generalize e * p = X at hme ⊢; omega)
          set q := (2 * m) / p
          have hlt_dp : 2 * m < (q + 1) * p := (by
            have h := Nat.div_add_mod (2 * m) p; have hmod := Nat.mod_lt (2 * m) hp.pos
            dsimp only [q] at *; nlinarith)
          have hq_lt : q < e := Nat.div_lt_of_lt_mul (by linarith [mul_comm e p] : 2 * m < p * e)
          have hqp : q * p ≤ 2 * m := by simpa only [mul_comm p] using Nat.div_mul_le_self (2 * m) p
          have hnm_ceil : ((e - q) * p + 1) / 2 ≤ n - m := (by
            have : (e - q) * p + (q + 1) * p = (e + 1) * p := (by rw [← add_mul]; congr 1; omega)
            have : (e - q) * p ≤ 2 * (n - m) := by omega
            generalize (e - q) * p = X at this ⊢; omega)
          exact pow_dvd_mul_three (e₁ := 0) (e₂ := e - q) (e₃ := q) (by omega) (by simp)
            (pow_dvd_pi3_add hp1 hg1 hnm_ceil)
            (ih_e q hq_lt (by generalize q * p = X at hqp ⊢; omega))
      · have h2n_lt : 2 * n < (e + 1) * p := (by generalize (e + 1) * p = X at hn_mid ⊢; omega)
        rcases Nat.even_or_odd e with ⟨k, rfl⟩ | ⟨M, rfl⟩
        · rw [genU_eq f g hn_pos]
          refine dvd_sub (pow_dvd_of_mul_le hp.pos (k := k) (by omega)
              (by rw [add_mul] at h2n_ge; omega) hf) (Finset.dvd_sum fun m hm ↦ ?_)
          rw [Finset.mem_range] at hm; rcases le_or_gt (((k + k) * p + 1) / 2) m with hme | hme
          · exact dvd_mul_of_dvd_right (ih_n m hm hme) _
          · have h2m_lt : 2 * m < (k + k) * p := (by generalize (k + k) * p = X at hme ⊢; omega)
            exact dvd_summand_of_not_odd_mul_prime hp hp1 hg1 (fun h hh _ _ hl ↦ ih_e h hh hl)
              hm h2m_lt (by omega) (by omega) (Or.inl ⟨k, rfl⟩)
        · set n₀ := ((2 * M + 1) * p - 1) / 2
          have hn₀_eq : n₀ = u + M * p := (by
            dsimp only [n₀]; have : (2 * M + 1) * p = 2 * (u + M * p) + 1 := (by rw [hu]; ring)
            omega)
          have hn₀_lt : n₀ < n :=
            (by have : (2 * M + 1) * p = 2 * n₀ + 1 := (by rw [hn₀_eq, hu]; ring); omega)
          set r := n - n₀
          have h2r_lt : 2 * r < p := (by
            have : 2 * n < 2 * (M * p) + 2 * p :=
              (by simpa only [show (2 * M + 1 + 1) * p = 2 * (M * p) + 2 * p by ring] using h2n_lt)
            omega)
          have hr_lt : r < p := by omega
          have hn_decomp : n = (p - 1) / 2 + M * p + r := by rw [hpu, ← hn₀_eq]; omega
          have hmod_u10 := genU_odd_exp_modEq_sum (f := f) (g := g) (M := M) (n := n) (K := M + 1)
            hp hp1 hg1 (fun h hh _ _ hl ↦ ih_e h hh hl) ih_n hn_pos (by omega)
            (Nat.succ_le_of_lt h2n_lt) (fun i hi ↦ by rw [hn_decomp]; nlinarith) fun i _ hme ↦ by
              have h2m : 2 * ((p - 1) / 2 + i * p) < (2 * M + 1) * p :=
                (by generalize (2 * M + 1) * p = X at hme ⊢; omega)
              rw [hpu] at h2m; nlinarith
          have hsum_mod : ∑ i ∈ Finset.range (M + 1),
              ((2 * n + 1).choose ((2 * i + 1) * p) : ℤ) * g (n - ((p - 1) / 2 + i * p)) *
                genU f g ((p - 1) / 2 + i * p) ≡
              g r * f ((p - 1) / 2 + M * p) [ZMOD (p ^ (2 * M + 1) : ℤ)] := by
            have htel : ∑ i ∈ Finset.range (M + 1),
                (((2 * M + 1) * p).choose ((2 * i + 1) * p) : ℤ) * g ((M - i) * p) *
                  (∑ α ∈ uDecreasingChains i, uChainTerm f g p α) = f ((p - 1) / 2 + M * p) := by
              rw [Finset.sum_range_succ, Nat.sub_self, zero_mul, hg0, Nat.choose_self, Nat.cast_one,
                one_mul, one_mul, sum_uDecreasingChains_uChainTerm, add_sub_cancel]
            rw [← htel, Finset.mul_sum, Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
            refine Finset.dvd_sum fun i hi ↦ ?_; rw [Finset.mem_range] at hi
            have hn_sub : n - ((p - 1) / 2 + i * p) = (M - i) * p + r := by
              rw [hn_decomp]
              have : (M - i) * p + i * p = M * p := by rw [← add_mul]; congr 1; omega
              omega
            rw [hn_sub]
            have hch_mod : ((2 * n + 1).choose ((2 * i + 1) * p) : ℤ) ≡
                (((2 * M + 1) * p).choose ((2 * i + 1) * p) : ℤ) [ZMOD (p : ℤ)] := by
              rw [show 2 * n + 1 = (2 * M + 1) * p + 2 * r by rw [hn_decomp, hpu, hu]; ring]
              exact choose_mul_add_modEq_choose_mul hp h2r_lt
            have hg_dvd : ((p ^ (2 * (M - i)) : ℕ) : ℤ) ∣ g ((M - i) * p + r) := by
              have hdiv : ((M - i) * p + r) / p = M - i := by
                rw [add_comm, Nat.add_mul_div_right _ _ hp.pos, Nat.div_eq_of_lt hr_lt, zero_add]
              simpa only [hdiv] using hg ((M - i) * p + r)
            have hu_dvd : ((p ^ (2 * i) : ℕ) : ℤ) ∣ genU f g ((p - 1) / 2 + i * p) :=
              ih_e (2 * i) (by omega) (by
                have : (2 * i) * p ≤ 2 * ((p - 1) / 2 + i * p) := (by rw [hpu]; nlinarith)
                generalize (2 * i) * p = X at this ⊢; omega)
            have hchain := genU_odd_mul_prime_sub_one_div_two_chain_modEq hp hp1 hg hg1 ⟨i, rfl⟩
              (fun h hh _ _ hl ↦ ih_e h (by omega) hl)
            have hi_arg : ((2 * i + 1) * p - 1) / 2 = (p - 1) / 2 + i * p := (by
              rw [hpu]; have : (2 * i + 1) * p = 2 * (u + i * p) + 1 := (by rw [hu]; ring); omega)
            rw [hi_arg, show (2 * i + 1 - 1) / 2 = i by omega] at hchain
            exact modEq_triple_mul (by omega) hch_mod hg_dvd hu_dvd hchain
              (hg_shift (M - i) r hr_lt)
              (Finset.dvd_sum fun α hα ↦ dvd_uChainTerm hp.pos hf hg (by omega) hα)
          have hf_mod : f n ≡ g r * f ((p - 1) / 2 + M * p) [ZMOD (p ^ (2 * M + 1) : ℤ)] := by
            rw [hn_decomp, mul_comm (g r)]; exact hf_shift M r hr_lt
          simpa only [Nat.cast_pow] using Int.modEq_zero_iff_dvd.mp
            (by simpa only [sub_self] using hmod_u10.trans (hf_mod.sub hsum_mod))

private lemma prod_sq_shift_modEq {p k N r c : ℕ}
    (hdvd : ((p ^ (2 * k) : ℕ) : ℤ) ∣ ∏ j ∈ Finset.Icc 1 N, ((4 * j - c : ℕ) ^ 2 : ℤ))
    (hcong : ∀ j ∈ Finset.Icc 1 r, ∃ t, 4 * (N + j) - c = t * p + (4 * j - 3)) :
    (∏ j ∈ Finset.Icc 1 (N + r), ((4 * j - c : ℕ) ^ 2 : ℤ)) ≡
      (∏ j ∈ Finset.Icc 1 N, ((4 * j - c : ℕ) ^ 2 : ℤ)) * (pi3 r : ℤ)
      [ZMOD (p ^ (2 * k + 1) : ℤ)] := by
  have hsplit : ∀ m, (∏ j ∈ Finset.Icc 1 (N + m), ((4 * j - c : ℕ) ^ 2 : ℤ)) =
      (∏ j ∈ Finset.Icc 1 N, ((4 * j - c : ℕ) ^ 2 : ℤ)) *
        ∏ j ∈ Finset.Icc 1 m, ((4 * (N + j) - c : ℕ) ^ 2 : ℤ) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← add_assoc, Finset.prod_Icc_succ_top (by omega), ih, Finset.prod_Icc_succ_top (by omega),
        add_assoc N m 1, mul_assoc]
  have hprod : ∏ j ∈ Finset.Icc 1 r, ((4 * (N + j) - c : ℕ) ^ 2 : ℤ) ≡
      ∏ j ∈ Finset.Icc 1 r, ((4 * j - 3 : ℕ) ^ 2 : ℤ) [ZMOD (p ^ 1 : ℤ)] := by
    rw [pow_one, ← ZMod.intCast_eq_intCast_iff]; push_cast
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    obtain ⟨t, ht⟩ := hcong j hj; rw [ht]; push_cast; simp
  rw [hsplit r]; simpa only [pi3_def, Nat.cast_prod, Nat.cast_pow] using
    modEq_mul_left_of_dvd (e := 2 * k + 1) le_rfl hdvd hprod

/-- For every prime $p \equiv 1 \pmod{4}$, $e \ge 0$, and $n \ge \lceil e p / 2 \rceil$, $p^e$
divides $u(n)$. -/
theorem romikU_dvd_prime_pow_of_mod_four_eq_one {p e n : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1)
    (hn : (e * p + 1) / 2 ≤ n) : ((p ^ e : ℕ) : ℤ) ∣ romikU n := by
  have hp2 : p ≠ 2 := by omega
  obtain ⟨u, hu⟩ := hp.eq_two_or_odd'.resolve_left hp2; rw [romikU_def]
  refine genU_dvd_prime_pow_of_mod_four_eq_one hp hp1 (pi1_dvd hp hp2) (pi3_dvd hp hp2)
    (pi3_add_dvd hp hp1) (by simp) (fun k r _ ↦ ?_) (fun k r _ ↦ ?_) hn
  · have hd : ((p ^ (2 * k) : ℕ) : ℤ) ∣ (pi3 (k * p) : ℤ) :=
      (by simpa only [Nat.mul_div_cancel _ hp.pos] using pi3_dvd hp hp2 (k * p))
    rw [pi3_def] at hd; simpa only [pi3_def, Nat.cast_prod, Nat.cast_pow] using prod_sq_shift_modEq
      (by simpa only [Nat.cast_prod, Nat.cast_pow] using hd) fun j hj ↦ ⟨4 * k, by
        rw [Finset.mem_Icc] at hj; have : 4 * (k * p + j) = 4 * k * p + 4 * j := (by ring); omega⟩
  · have hd : ((p ^ (2 * k) : ℕ) : ℤ) ∣ (pi1 ((p - 1) / 2 + k * p) : ℤ) := (by
      have hdiv : ((p - 1) / 2 + k * p) / p = k :=
        (by rw [Nat.add_mul_div_right _ _ hp.pos, Nat.div_eq_of_lt (by omega), zero_add])
      simpa only [hdiv] using pi1_dvd hp hp2 ((p - 1) / 2 + k * p))
    rw [pi1_def] at hd; simpa only [pi1_def, Nat.cast_prod, Nat.cast_pow] using prod_sq_shift_modEq
      (by simpa only [Nat.cast_prod, Nat.cast_pow] using hd) fun j hj ↦ ⟨4 * k + 2, by
        rw [Finset.mem_Icc] at hj; rw [show (p - 1) / 2 = u by omega]
        have : 4 * (u + k * p + j) + 2 = (4 * k + 2) * p + 4 * j := (by rw [hu]; ring); omega⟩

/-- Congruence form of `romikU_dvd_prime_pow_of_mod_four_eq_one`: $u(n) \equiv 0 \pmod{p^e}$. -/
theorem romikU_modEq_zero_prime_pow_of_mod_four_eq_one {p e n : ℕ} (hp : p.Prime)
    (hp1 : p % 4 = 1) (hn : (e * p + 1) / 2 ≤ n) : romikU n ≡ 0 [ZMOD (p ^ e : ℤ)] :=
  Int.modEq_zero_iff_dvd.mpr
    (by simpa only [Nat.cast_pow] using romikU_dvd_prime_pow_of_mod_four_eq_one hp hp1 hn)

/-- If $f((p - 1) / 2)$ is a square modulo an odd prime $p$, so is $u_{f, g}((p - 1) / 2)$. -/
theorem isSquare_genU_half_prime_sub_one_zmod {f g : ℕ → ℤ} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hsq : IsSquare (f ((p - 1) / 2) : ZMod p)) :
    IsSquare (genU f g ((p - 1) / 2) : ZMod p) := by
  rwa [(ZMod.intCast_eq_intCast_iff _ _ p).mpr (genU_half_prime_sub_one_modEq f g hp hp2)]

/-- If $f((p - 1) / 2)$ is coprime to an odd prime $p$, so is $u_{f, g}((p - 1) / 2)$. -/
theorem coprime_genU_half_prime_sub_one {f g : ℕ → ℤ} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hcop : IsCoprime (f ((p - 1) / 2)) (p : ℤ)) :
    IsCoprime (genU f g ((p - 1) / 2)) (p : ℤ) := by
  obtain ⟨k, hk⟩ := (genU_half_prime_sub_one_modEq f g hp hp2).symm.dvd
  rcases hcop with ⟨a, b, hab⟩; exact ⟨a, b - a * k, by linear_combination hab + a * hk⟩

/-- For every prime $p \equiv 1 \pmod{4}$, $u((p - 1) / 2)$ is a square in `ZMod p`. -/
theorem isSquare_romikU_half_prime_sub_one_zmod {p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) :
    IsSquare (romikU ((p - 1) / 2) : ZMod p) := by
  rw [romikU_def]; refine isSquare_genU_half_prime_sub_one_zmod hp (by omega) ?_
  have hpi : pi1 ((p - 1) / 2) = (∏ j ∈ Finset.Icc 1 ((p - 1) / 2), (4 * j - 1)) ^ 2 :=
    (by rw [pi1_def, Finset.prod_pow])
  rw [hpi]
  exact ⟨((∏ j ∈ Finset.Icc 1 ((p - 1) / 2), (4 * j - 1) : ℕ) : ZMod p), by push_cast; rw [sq]⟩

/-- For every prime $p \equiv 1 \pmod{4}$, $u((p - 1) / 2)$ is nonzero modulo $p$. -/
theorem romikU_half_prime_sub_one_zmod_ne_zero {p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) :
    (romikU ((p - 1) / 2) : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact fun hdvd ↦ not_dvd_pi1_half_prime_sub_one hp hp1
    (Int.natCast_dvd_natCast.mp ((romikU_half_prime_sub_one_modEq hp (by omega)).dvd_iff.mp hdvd))

/-- For every prime $p \equiv 1 \pmod{4}$, $u((p - 1) / 2)$ is coprime to $p$. -/
theorem coprime_romikU_half_prime_sub_one {p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) :
    IsCoprime (romikU ((p - 1) / 2)) (p : ℤ) := by
  rw [romikU_def]; exact coprime_genU_half_prime_sub_one hp (by omega)
    (hp.coprime_iff_not_dvd.mpr (not_dvd_pi1_half_prime_sub_one hp hp1)).symm.cast

/-- Counterexample showing that the valuation bounds and quadratic-residue coprimality of
$f((p - 1) / 2)$ do not imply $p^e \mid u_{f, g}(n)$ for $n \ge \lceil e p / 2 \rceil$ without the
multiplicative tail congruences. -/
theorem exists_genU_not_dvd_prime_without_shift_modEq :
    ∃ f g : ℕ → ℤ, (∀ N, ((5 ^ (2 * (N / 5)) : ℕ) : ℤ) ∣ f N) ∧
      (∀ N, ((5 ^ (2 * (N / 5)) : ℕ) : ℤ) ∣ g N) ∧
      (∀ N, ((5 ^ (2 * ((N + 3 * (5 - 1) / 4) / 5)) : ℕ) : ℤ) ∣ g N) ∧
      g 0 = 1 ∧ IsSquare (f ((5 - 1) / 2) : ZMod 5) ∧ IsCoprime (f ((5 - 1) / 2)) (5 : ℤ) ∧
      (1 * 5 + 1) / 2 ≤ 3 ∧ ¬ ((5 : ℤ) ∣ genU f g 3) := by
  let f : ℕ → ℤ := fun N ↦ ((5 ^ (2 * (N / 5)) : ℕ) : ℤ)
  let g : ℕ → ℤ := fun N ↦ if N = 0 then 1 else 4 * ((5 ^ (2 * ((N + 3) / 5)) : ℕ) : ℤ)
  refine ⟨f, g, fun _ ↦ dvd_rfl, ?_, ?_, rfl, ⟨1, by decide⟩, ⟨1, 0, by decide⟩, by decide, ?_⟩
  · intro N; dsimp only [g]; split_ifs with h0
    · subst h0; simp
    · refine dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (pow_dvd_pow 5 ?_)) 4
      have := Nat.div_le_div_right (c := 5) (Nat.le_add_right N 3); omega
  · intro N; dsimp only [g]; split_ifs with h0 <;> simp [h0]
  · simp only [genU_eq f g (by decide : 0 < 3), Finset.sum_range_succ, Finset.sum_range_zero,
      genU_eq f g (by decide : 0 < 2), genU_eq f g (by decide : 0 < 1), genU_zero, f, g]; decide
end ModFourEqOne

end Papers.arxiv_2304_11471
end

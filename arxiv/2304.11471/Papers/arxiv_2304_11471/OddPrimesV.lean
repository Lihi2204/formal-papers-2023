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

public import Papers.arxiv_2304_11471.Defs

/-!
# Congruences for $v(n)$ Modulo Odd Prime Powers

This module formalizes Section 5 of Krattenthaler and Müller (`arXiv:2304.11471`), establishing
prime-power divisibility and congruence properties for the generalized recurrence sequence
$v_g(n)$ (`genRecV`) and Romik's auxiliary sequence $v(n)$ (`romikV`) modulo powers $p^e$ of odd
primes $p$, under standard Lean axioms.

Because $2$ is invertible modulo $p^e$ for every odd prime $p$, the integral recurrence
$2 v_g(n) = 2^n g(n) - \sum_{m=1}^{n-1} \binom{2n}{2m} v_g(m) v_g(n - m)$ transfers all
$p$-adic divisibility bounds directly from $g$ to $v_g(n)$ without extra parity conditions,
proving Remarks 3 and 4 first and specializing immediately to $v(n)$ via $g = \Pi_3$.

## Main declarations

* `genRecV_klein_first`, `genRecV_klein_second`, `romikV_klein_first`, `romikV_klein_second`
  (and `_modEq` variants): vanishing modulo an odd prime $p$ at indices $ap + b$ and
  $ap + (p + 1) / 2 + b$ for $1 \le a \le (p - 1) / 2$ and $0 \le b \le a - 1$.
* `genRecV_dvd_prime_sq`, `romikV_dvd_prime_sq`, `romikV_modEq_zero_prime_sq`: divisibility of
  $v_g(n)$ and $v(n)$ by $p^2$ for $n \ge \lceil p^2 / 2 \rceil$.
* `genRecV_dvd_prime_pow`, `genRecV_modEq_zero_prime_pow`, `romikV_dvd_prime_pow`,
  `romikV_modEq_zero_prime_pow`: divisibility of $v_g(n)$ and $v(n)$ by $p^e$ for odd primes $p$,
  $e \ge 2$, and $n \ge \lceil (e - 1) p^2 / 2 \rceil$.
* `genRecV_dvd_prime_pow_of_mod_four_eq_one`,
  `genRecV_modEq_zero_prime_pow_of_mod_four_eq_one`,
  `romikV_dvd_prime_pow_of_mod_four_eq_one`,
  `romikV_modEq_zero_prime_pow_of_mod_four_eq_one`: strengthened divisibility of $v_g(n)$ and
  $v(n)$ by $p^e$ for primes $p \equiv 1 \pmod{4}$ and $n \ge \lceil e p / 2 \rceil$.

## Source correspondence

* `main.tex` (`arXiv:2304.11471`, Section 5 `\label{sec:3}`):
  * Lemma `\ref{lem:v-klein}`, `\eqref{eq:v-klein1}`, `\eqref{eq:v-klein2}`:
    `genRecV_klein_first`, `genRecV_klein_first_modEq`, `genRecV_klein_second`,
    `genRecV_klein_second_modEq`, `romikV_klein_first`, `romikV_klein_first_modEq`,
    `romikV_klein_second`, `romikV_klein_second_modEq`.
  * Proposition `\ref{prop:v-p^2}`: `genRecV_dvd_prime_sq`, `romikV_dvd_prime_sq`,
    `romikV_modEq_zero_prime_sq`.
  * Theorem `\ref{thm:2}`, Remark `\ref{rem:3}`: `genRecV_dvd_prime_pow`,
    `genRecV_modEq_zero_prime_pow`, `romikV_dvd_prime_pow`, `romikV_modEq_zero_prime_pow`.
  * Theorem `\ref{thm:2A}`, Remark `\ref{rem:4}`:
    `genRecV_dvd_prime_pow_of_mod_four_eq_one`,
    `genRecV_modEq_zero_prime_pow_of_mod_four_eq_one`,
    `romikV_dvd_prime_pow_of_mod_four_eq_one`,
    `romikV_modEq_zero_prime_pow_of_mod_four_eq_one`.

## Formalization Notes

None.
-/

public section

open scoped Finset Nat

namespace Papers.arxiv_2304_11471

section Helpers

private lemma prime_pow_dvd_of_dvd_two_mul {p e : ℕ} {x : ℤ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : ((p ^ e : ℕ) : ℤ) ∣ 2 * x) : ((p ^ e : ℕ) : ℤ) ∣ x := by
  have hcop_p : Nat.Coprime p 2 :=
    hp.coprime_iff_not_dvd.mpr fun hdvd ↦
      hp2 ((Nat.le_of_dvd (by decide) hdvd).antisymm hp.two_le)
  have hcop : IsCoprime ((p ^ e : ℕ) : ℤ) (2 : ℤ) := by
    simpa using (hcop_p.pow_left e).isCoprime
  exact hcop.dvd_of_dvd_mul_left h

private lemma dvd_genRecV_of_terms (g : ℕ → ℤ) {p e n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hn : 0 < n) (hg : ((p ^ e : ℕ) : ℤ) ∣ g n)
    (hsum : ∀ m ∈ Finset.Ico 1 n,
      ((p ^ e : ℕ) : ℤ) ∣
        ((2 * n).choose (2 * m) : ℤ) * genRecV g m * genRecV g (n - m)) :
    ((p ^ e : ℕ) : ℤ) ∣ genRecV g n := by
  refine prime_pow_dvd_of_dvd_two_mul hp hp2 ?_
  rw [two_mul_genRecV g hn]
  exact dvd_sub (dvd_mul_of_dvd_right hg _) (Finset.dvd_sum hsum)

private lemma pow_dvd_mul_three {p e a b c : ℕ} {x y z : ℤ} (he : e ≤ a + b + c)
    (hx : ((p ^ a : ℕ) : ℤ) ∣ x) (hy : ((p ^ b : ℕ) : ℤ) ∣ y)
    (hz : ((p ^ c : ℕ) : ℤ) ∣ z) : ((p ^ e : ℕ) : ℤ) ∣ x * y * z := by
  have hmul : ((p ^ (a + b + c) : ℕ) : ℤ) ∣ x * y * z := by
    rw [pow_add, pow_add, Nat.cast_mul, Nat.cast_mul]
    exact mul_dvd_mul (mul_dvd_mul hx hy) hz
  exact (Int.natCast_dvd_natCast.mpr (pow_dvd_pow p he)).trans hmul

private lemma pow_dvd_choose_of_le_carries {p k N K : ℕ} (hp : p.Prime) (hKN : K ≤ N)
    (hk : k ≤ Nat.padicCarries p K (N - K)) : ((p ^ k : ℕ) : ℤ) ∣ (N.choose K : ℤ) := by
  have hfac : k ≤ (N.choose K).factorization p := by
    rwa [Nat.factorization_choose_eq_padicCarries hp hKN]
  exact Int.natCast_dvd_natCast.mpr
    ((pow_dvd_pow p hfac).trans (Nat.ordProj_dvd (N.choose K) p))

private lemma mem_carries_filter_of_pow_le {p i A B : ℕ} (hp : 1 < p) (hi : 1 ≤ i)
    (hcarry : p ^ i ≤ A % p ^ i + B % p ^ i) :
    i ∈ {j ∈ Finset.Ico 1 (Nat.log p (A + B) + 1) | p ^ j ≤ A % p ^ j + B % p ^ j} := by
  have hsum : p ^ i ≤ A + B :=
    hcarry.trans (Nat.add_le_add (Nat.mod_le A _) (Nat.mod_le B _))
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨hi, Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp hsum)⟩, hcarry⟩

private lemma dvd_choose_of_pow_le_mod_add {p i N K : ℕ} (hp : p.Prime) (hi : 1 ≤ i)
    (hKN : K ≤ N) (hcarry : p ^ i ≤ K % p ^ i + (N - K) % p ^ i) :
    (p : ℤ) ∣ (N.choose K : ℤ) := by
  have h1 : 1 ≤ Nat.padicCarries p K (N - K) := by
    rw [Nat.padicCarries_def]
    exact Finset.card_pos.mpr ⟨i, mem_carries_filter_of_pow_le hp.one_lt hi hcarry⟩
  simpa only [pow_one] using pow_dvd_choose_of_le_carries hp hKN h1

private lemma dvd_choose_of_mod_lt {p i N K : ℕ} (hp : p.Prime) (hi : 1 ≤ i) (hKN : K ≤ N)
    (hlt : N % p ^ i < K % p ^ i) : (p : ℤ) ∣ (N.choose K : ℤ) := by
  have hlt' : (K + (N - K)) % p ^ i < K % p ^ i := by rwa [Nat.add_sub_of_le hKN]
  have h1 := Nat.one_le_padicCarries_of_mod_lt hp.one_lt hi hlt'
  simpa only [pow_one] using pow_dvd_choose_of_le_carries hp hKN h1

private lemma sq_dvd_choose_of_carries_one_two {p N K : ℕ} (hp : p.Prime) (hKN : K ≤ N)
    (hc1 : p ≤ K % p + (N - K) % p) (hc2 : p ^ 2 ≤ K % p ^ 2 + (N - K) % p ^ 2) :
    ((p ^ 2 : ℕ) : ℤ) ∣ (N.choose K : ℤ) := by
  have hsub : ({1, 2} : Finset ℕ) ⊆
      {j ∈ Finset.Ico 1 (Nat.log p (K + (N - K)) + 1) |
        p ^ j ≤ K % p ^ j + (N - K) % p ^ j} := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact mem_carries_filter_of_pow_le hp.one_lt (le_refl 1) (by simpa only [pow_one] using hc1)
    · exact mem_carries_filter_of_pow_le hp.one_lt (by decide) hc2
  have h2 : 2 ≤ Nat.padicCarries p K (N - K) := by
    rw [Nat.padicCarries_def]
    exact le_trans (by decide : 2 ≤ ({1, 2} : Finset ℕ).card) (Finset.card_le_card hsub)
  exact pow_dvd_choose_of_le_carries hp hKN h2

private lemma div_le_of_lt_mul_add {x p K R : ℕ} (h : x < K * p + R) (hR : R < p) :
    x / p ≤ K := by
  by_contra! hlt
  have hmul : (K + 1) * p ≤ (x / p) * p := Nat.mul_le_mul_right p hlt
  have hdiv : (x / p) * p ≤ x := Nat.div_mul_le_self x p
  rw [add_mul, one_mul] at hmul
  omega

private lemma modEq_zero_of_pow_dvd {p e : ℕ} {x : ℤ} (h : ((p ^ e : ℕ) : ℤ) ∣ x) :
    x ≡ 0 [ZMOD (p ^ e : ℤ)] := by
  rw [Int.modEq_zero_iff_dvd]
  simpa only [Nat.cast_pow] using h

end Helpers

section KleinLemma

private lemma genRecV_klein_step_first (g : ℕ → ℤ) {p N a b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hgp : (p : ℤ) ∣ g N)
    (ih1 : ∀ a' b', a' * p + b' < N → 1 ≤ a' → a' ≤ (p - 1) / 2 → b' ≤ a' - 1 →
      (p : ℤ) ∣ genRecV g (a' * p + b'))
    (ih2 : ∀ a' b', a' * p + (p + 1) / 2 + b' < N → 1 ≤ a' → a' ≤ (p - 1) / 2 →
      b' ≤ a' - 1 → (p : ℤ) ∣ genRecV g (a' * p + (p + 1) / 2 + b'))
    (ha1 : 1 ≤ a) (ha2 : a ≤ (p - 1) / 2) (hb : b ≤ a - 1) (hN : a * p + b = N) :
    (p : ℤ) ∣ genRecV g N := by
  obtain ⟨u, hu⟩ := hp.eq_two_or_odd'.resolve_left hp2
  have hap : p ≤ a * p := Nat.le_mul_of_pos_left p ha1
  rw [← pow_one p] at hgp ⊢
  refine dvd_genRecV_of_terms g hp hp2 (by omega) hgp fun m hm ↦ ?_
  rw [pow_one]
  rw [Finset.mem_Ico] at hm
  have h2m_le : 2 * m ≤ 2 * N := by omega
  obtain ⟨c, hc_eq⟩ : ∃ c, (2 * m) / p = c := ⟨_, rfl⟩
  obtain ⟨d, hd_eq⟩ : ∃ d, (2 * m) % p = d := ⟨_, rfl⟩
  have hcd : c * p + d = 2 * m := by
    rw [← hc_eq, ← hd_eq, mul_comm]
    exact Nat.div_add_mod (2 * m) p
  have hd_lt : d < p := hd_eq ▸ Nat.mod_lt (2 * m) hp.pos
  have h2N : 2 * N = (2 * a) * p + 2 * b := by rw [← hN]; ring
  have h2b_lt : 2 * b < p := by omega
  have hc_le : c ≤ 2 * a := hc_eq ▸ div_le_of_lt_mul_add (by omega) h2b_lt
  rcases lt_or_ge (2 * b) d with hbd | hdb
  · have hmodN : (2 * N) % p ^ 1 = 2 * b := by
      rw [pow_one, h2N, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h2b_lt]
    have hch := dvd_choose_of_mod_lt hp (le_refl 1) h2m_le
      (by rw [hmodN, pow_one, hd_eq]; exact hbd)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hch _) _
  · rcases Nat.even_or_odd c with ⟨c₀, hc₀⟩ | ⟨c₀, hc₀⟩
    · have hc₀_mul : c * p = 2 * (c₀ * p) := by rw [hc₀]; ring
      let d₀ := d / 2
      have hm_eq : m = c₀ * p + d₀ := by omega
      rcases lt_or_ge d₀ c₀ with hdc | hcd₀
      · refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ?_ _) _
        rw [hm_eq]
        exact ih1 c₀ d₀ (by omega) (by omega) (by omega) (by omega)
      · have hc₀_le_a : c₀ ≤ a := by omega
        have hsub_mul : (a - c₀) * p + c₀ * p = a * p := by
          rw [← add_mul, Nat.sub_add_cancel hc₀_le_a]
        have hNm_eq : N - m = (a - c₀) * p + (b - d₀) := by omega
        refine dvd_mul_of_dvd_right ?_ _
        rw [hNm_eq]
        exact ih1 (a - c₀) (b - d₀) (by omega) (by omega) (by omega) (by omega)
    · have hc₀_mul : c * p = 2 * (c₀ * p) + p := by rw [hc₀]; ring
      let d₀ := d / 2
      have hm_eq : m = c₀ * p + (p + 1) / 2 + d₀ := by omega
      rcases lt_or_ge d₀ c₀ with hdc | hcd₀
      · refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ?_ _) _
        rw [hm_eq]
        exact ih2 c₀ d₀ (by omega) (by omega) (by omega) (by omega)
      · have hc₀1_le_a : c₀ + 1 ≤ a := by omega
        have hsub_mul : (a - (c₀ + 1)) * p + c₀ * p + p = a * p := by
          have h1 : (a - (c₀ + 1) + (c₀ + 1)) * p = a * p := by
            rw [Nat.sub_add_cancel hc₀1_le_a]
          linarith
        have hNm_eq : N - m = (a - (c₀ + 1)) * p + (p + 1) / 2 + (b - (d₀ + 1)) := by omega
        refine dvd_mul_of_dvd_right ?_ _
        rw [hNm_eq]
        exact ih2 (a - (c₀ + 1)) (b - (d₀ + 1)) (by omega) (by omega) (by omega) (by omega)

private lemma genRecV_klein_step_second (g : ℕ → ℤ) {p N a b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hgp : (p : ℤ) ∣ g N)
    (ih1 : ∀ a' b', a' * p + b' < N → 1 ≤ a' → a' ≤ (p - 1) / 2 → b' ≤ a' - 1 →
      (p : ℤ) ∣ genRecV g (a' * p + b'))
    (ih2 : ∀ a' b', a' * p + (p + 1) / 2 + b' < N → 1 ≤ a' → a' ≤ (p - 1) / 2 →
      b' ≤ a' - 1 → (p : ℤ) ∣ genRecV g (a' * p + (p + 1) / 2 + b'))
    (ha1 : 1 ≤ a) (ha2 : a ≤ (p - 1) / 2) (hb : b ≤ a - 1)
    (hN : a * p + (p + 1) / 2 + b = N) :
    (p : ℤ) ∣ genRecV g N := by
  obtain ⟨u, hu⟩ := hp.eq_two_or_odd'.resolve_left hp2
  have hap : p ≤ a * p := Nat.le_mul_of_pos_left p ha1
  rw [← pow_one p] at hgp ⊢
  refine dvd_genRecV_of_terms g hp hp2 (by omega) hgp fun m hm ↦ ?_
  rw [pow_one]
  rw [Finset.mem_Ico] at hm
  have h2m_le : 2 * m ≤ 2 * N := by omega
  have h2half : 2 * ((p + 1) / 2) = p + 1 := by omega
  have h2N : 2 * N = (2 * a + 1) * p + (2 * b + 1) := by
    have hlin : 2 * (a * p + (p + 1) / 2 + b) = 2 * a * p + 2 * ((p + 1) / 2) + 2 * b := by ring
    rw [← hN, hlin, h2half]
    ring
  have h2b1_lt : 2 * b + 1 < p := by omega
  rcases eq_or_lt_of_le ha2 with rfl | ha_lt
  · have h2a1 : 2 * ((p - 1) / 2) + 1 = p := by omega
    have h2N_sq : 2 * N = p ^ 2 + (2 * b + 1) := by rw [h2N, h2a1]; ring
    rcases le_or_gt m b with hmb | hbm
    · have hNm_eq : N - m = ((p - 1) / 2) * p + (p + 1) / 2 + (b - m) := by omega
      refine dvd_mul_of_dvd_right ?_ _
      rw [hNm_eq]
      exact ih2 ((p - 1) / 2) (b - m) (by omega) ha1 (le_refl _) (by omega)
    · rcases lt_or_ge (2 * m) (p ^ 2) with h2m_sq | hsq_2m
      · have hsq_gt : 2 * b + 1 < p ^ 2 := by
          have hp_le_sq : p ≤ p ^ 2 := Nat.le_self_pow (by decide) _
          omega
        have hmodN : (2 * N) % p ^ 2 = 2 * b + 1 := by
          rw [h2N_sq, Nat.add_mod_left, Nat.mod_eq_of_lt hsq_gt]
        have hmodm : (2 * m) % p ^ 2 = 2 * m := Nat.mod_eq_of_lt h2m_sq
        have hch := dvd_choose_of_mod_lt hp (by decide : 1 ≤ 2) h2m_le (by omega)
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hch _) _
      · obtain ⟨w, hw⟩ := Odd.pow (n := 2) ⟨u, hu⟩
        have hm_eq : m = ((p - 1) / 2) * p + (p + 1) / 2 + (b - (N - m)) := by omega
        refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ?_ _) _
        rw [hm_eq]
        exact ih2 ((p - 1) / 2) (b - (N - m)) (by omega) ha1 (le_refl _) (by omega)
  · obtain ⟨c, hc_eq⟩ : ∃ c, (2 * m) / p = c := ⟨_, rfl⟩
    obtain ⟨d, hd_eq⟩ : ∃ d, (2 * m) % p = d := ⟨_, rfl⟩
    have hcd : c * p + d = 2 * m := by
      rw [← hc_eq, ← hd_eq, mul_comm]
      exact Nat.div_add_mod (2 * m) p
    have hd_lt : d < p := hd_eq ▸ Nat.mod_lt (2 * m) hp.pos
    have hc_le : c ≤ 2 * a + 1 := hc_eq ▸ div_le_of_lt_mul_add (by omega) h2b1_lt
    rcases lt_or_ge (2 * b + 1) d with hbd | hdb
    · have hmodN : (2 * N) % p ^ 1 = 2 * b + 1 := by
        rw [pow_one, h2N, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h2b1_lt]
      have hch := dvd_choose_of_mod_lt hp (le_refl 1) h2m_le
        (by rw [hmodN, pow_one, hd_eq]; exact hbd)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hch _) _
    · rcases Nat.even_or_odd c with ⟨c₀, hc₀⟩ | ⟨c₀, hc₀⟩
      · have hc₀_mul : c * p = 2 * (c₀ * p) := by rw [hc₀]; ring
        let d₀ := d / 2
        have hm_eq : m = c₀ * p + d₀ := by omega
        rcases lt_or_ge d₀ c₀ with hdc | hcd₀
        · refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ?_ _) _
          rw [hm_eq]
          exact ih1 c₀ d₀ (by omega) (by omega) (by omega) (by omega)
        · have hc₀_le_a : c₀ ≤ a := by omega
          have hsub_mul : (a - c₀) * p + c₀ * p = a * p := by
            rw [← add_mul, Nat.sub_add_cancel hc₀_le_a]
          have hNm_eq : N - m = (a - c₀) * p + (p + 1) / 2 + (b - d₀) := by omega
          refine dvd_mul_of_dvd_right ?_ _
          rw [hNm_eq]
          exact ih2 (a - c₀) (b - d₀) (by omega) (by omega) (by omega) (by omega)
      · have hc₀_mul : c * p = 2 * (c₀ * p) + p := by rw [hc₀]; ring
        let d₀ := d / 2
        have hm_eq : m = c₀ * p + (p + 1) / 2 + d₀ := by omega
        rcases lt_or_ge d₀ c₀ with hdc | hcd₀
        · refine dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ?_ _) _
          rw [hm_eq]
          exact ih2 c₀ d₀ (by omega) (by omega) (by omega) (by omega)
        · have hc₀_le_a : c₀ ≤ a := by omega
          have hsub_mul : (a - c₀) * p + c₀ * p = a * p := by
            rw [← add_mul, Nat.sub_add_cancel hc₀_le_a]
          have hNm_eq : N - m = (a - c₀) * p + (b - d₀) := by omega
          refine dvd_mul_of_dvd_right ?_ _
          rw [hNm_eq]
          exact ih1 (a - c₀) (b - d₀) (by omega) (by omega) (by omega) (by omega)

private lemma genRecV_klein_aux (g : ℕ → ℤ) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hg : ∀ N, ((p ^ (2 * (N / p)) : ℕ) : ℤ) ∣ g N) (N : ℕ) :
    (∀ a b : ℕ, 1 ≤ a → a ≤ (p - 1) / 2 → b ≤ a - 1 → a * p + b = N →
      (p : ℤ) ∣ genRecV g N) ∧
    (∀ a b : ℕ, 1 ≤ a → a ≤ (p - 1) / 2 → b ≤ a - 1 → a * p + (p + 1) / 2 + b = N →
      (p : ℤ) ∣ genRecV g N) := by
  have hg_dvd : ∀ M, p ≤ M → (p : ℤ) ∣ g M := fun M hM ↦ by
    have hdiv : 1 ≤ M / p := Nat.div_pos hM hp.pos
    have hpow : p ^ 1 ∣ p ^ (2 * (M / p)) := pow_dvd_pow p (by omega)
    simpa only [pow_one] using (Int.natCast_dvd_natCast.mpr hpow).trans (hg M)
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    have ih1 : ∀ a' b', a' * p + b' < N → 1 ≤ a' → a' ≤ (p - 1) / 2 → b' ≤ a' - 1 →
        (p : ℤ) ∣ genRecV g (a' * p + b') :=
      fun a' b' hlt ha1' ha2' hb' ↦ (ih _ hlt).1 a' b' ha1' ha2' hb' rfl
    have ih2 : ∀ a' b', a' * p + (p + 1) / 2 + b' < N → 1 ≤ a' → a' ≤ (p - 1) / 2 →
        b' ≤ a' - 1 → (p : ℤ) ∣ genRecV g (a' * p + (p + 1) / 2 + b') :=
      fun a' b' hlt ha1' ha2' hb' ↦ (ih _ hlt).2 a' b' ha1' ha2' hb' rfl
    refine ⟨fun a b ha1 ha2 hb hN ↦ ?_, fun a b ha1 ha2 hb hN ↦ ?_⟩
    · have hap : p ≤ a * p := Nat.le_mul_of_pos_left p ha1
      exact genRecV_klein_step_first g hp hp2 (hg_dvd N (by omega)) ih1 ih2 ha1 ha2 hb hN
    · have hap : p ≤ a * p := Nat.le_mul_of_pos_left p ha1
      exact genRecV_klein_step_second g hp hp2 (hg_dvd N (by omega)) ih1 ih2 ha1 ha2 hb hN

/-- For an odd prime $p$ and any sequence $g$ satisfying $p^{2 \lfloor N / p \rfloor} \mid g(N)$
for all $N$, the generalized sequence $v_g$ is divisible by $p$ at $a p + b$ whenever
$1 \le a \le (p - 1) / 2$ and $0 \le b \le a - 1$. -/
theorem genRecV_klein_first (g : ℕ → ℤ) {p a b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hg : ∀ N, ((p ^ (2 * (N / p)) : ℕ) : ℤ) ∣ g N)
    (ha1 : 1 ≤ a) (ha2 : a ≤ (p - 1) / 2) (hb : b ≤ a - 1) :
    (p : ℤ) ∣ genRecV g (a * p + b) :=
  (genRecV_klein_aux g hp hp2 hg (a * p + b)).1 a b ha1 ha2 hb rfl

/-- Modular congruence form of `genRecV_klein_first`: $v_g(a p + b) \equiv 0 \pmod{p}$ for
$1 \le a \le (p - 1) / 2$ and $0 \le b \le a - 1$. -/
theorem genRecV_klein_first_modEq (g : ℕ → ℤ) {p a b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hg : ∀ N, ((p ^ (2 * (N / p)) : ℕ) : ℤ) ∣ g N)
    (ha1 : 1 ≤ a) (ha2 : a ≤ (p - 1) / 2) (hb : b ≤ a - 1) :
    genRecV g (a * p + b) ≡ 0 [ZMOD (p : ℤ)] :=
  Int.modEq_zero_iff_dvd.mpr (genRecV_klein_first g hp hp2 hg ha1 ha2 hb)

/-- For an odd prime $p$ and any sequence $g$ satisfying $p^{2 \lfloor N / p \rfloor} \mid g(N)$
for all $N$, the generalized sequence $v_g$ is divisible by $p$ at $a p + (p + 1) / 2 + b$
whenever $1 \le a \le (p - 1) / 2$ and $0 \le b \le a - 1$. -/
theorem genRecV_klein_second (g : ℕ → ℤ) {p a b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hg : ∀ N, ((p ^ (2 * (N / p)) : ℕ) : ℤ) ∣ g N)
    (ha1 : 1 ≤ a) (ha2 : a ≤ (p - 1) / 2) (hb : b ≤ a - 1) :
    (p : ℤ) ∣ genRecV g (a * p + (p + 1) / 2 + b) :=
  (genRecV_klein_aux g hp hp2 hg (a * p + (p + 1) / 2 + b)).2 a b ha1 ha2 hb rfl

/-- Modular congruence form of `genRecV_klein_second`:
$v_g(a p + (p + 1) / 2 + b) \equiv 0 \pmod{p}$ for $1 \le a \le (p - 1) / 2$ and
$0 \le b \le a - 1$. -/
theorem genRecV_klein_second_modEq (g : ℕ → ℤ) {p a b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hg : ∀ N, ((p ^ (2 * (N / p)) : ℕ) : ℤ) ∣ g N)
    (ha1 : 1 ≤ a) (ha2 : a ≤ (p - 1) / 2) (hb : b ≤ a - 1) :
    genRecV g (a * p + (p + 1) / 2 + b) ≡ 0 [ZMOD (p : ℤ)] :=
  Int.modEq_zero_iff_dvd.mpr (genRecV_klein_second g hp hp2 hg ha1 ha2 hb)

/-- For every odd prime $p$, $p \mid v(a p + b)$ whenever $1 \le a \le (p - 1) / 2$ and
$0 \le b \le a - 1$. -/
theorem romikV_klein_first {p a b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha1 : 1 ≤ a) (ha2 : a ≤ (p - 1) / 2) (hb : b ≤ a - 1) :
    (p : ℤ) ∣ romikV (a * p + b) := by
  rw [romikV_def]
  exact genRecV_klein_first _ hp hp2
    (fun N ↦ Int.natCast_dvd_natCast.mpr (pow_two_mul_div_dvd_pi3 hp hp2 N)) ha1 ha2 hb

/-- For every odd prime $p$, $v(a p + b) \equiv 0 \pmod{p}$ whenever $1 \le a \le (p - 1) / 2$ and
$0 \le b \le a - 1$. -/
theorem romikV_klein_first_modEq {p a b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha1 : 1 ≤ a) (ha2 : a ≤ (p - 1) / 2) (hb : b ≤ a - 1) :
    romikV (a * p + b) ≡ 0 [ZMOD (p : ℤ)] :=
  Int.modEq_zero_iff_dvd.mpr (romikV_klein_first hp hp2 ha1 ha2 hb)

/-- For every odd prime $p$, $p \mid v(a p + (p + 1) / 2 + b)$ whenever
$1 \le a \le (p - 1) / 2$ and $0 \le b \le a - 1$. -/
theorem romikV_klein_second {p a b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha1 : 1 ≤ a) (ha2 : a ≤ (p - 1) / 2) (hb : b ≤ a - 1) :
    (p : ℤ) ∣ romikV (a * p + (p + 1) / 2 + b) := by
  rw [romikV_def]
  exact genRecV_klein_second _ hp hp2
    (fun N ↦ Int.natCast_dvd_natCast.mpr (pow_two_mul_div_dvd_pi3 hp hp2 N)) ha1 ha2 hb

/-- For every odd prime $p$, $v(a p + (p + 1) / 2 + b) \equiv 0 \pmod{p}$ whenever
$1 \le a \le (p - 1) / 2$ and $0 \le b \le a - 1$. -/
theorem romikV_klein_second_modEq {p a b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha1 : 1 ≤ a) (ha2 : a ≤ (p - 1) / 2) (hb : b ≤ a - 1) :
    romikV (a * p + (p + 1) / 2 + b) ≡ 0 [ZMOD (p : ℤ)] :=
  Int.modEq_zero_iff_dvd.mpr (romikV_klein_second hp hp2 ha1 ha2 hb)

end KleinLemma

section PrimeSquareAndPowers

private lemma genRecV_dvd_of_two_mul_eq (g : ℕ → ℤ) {p k c d : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hg : ∀ N, ((p ^ (2 * (N / p)) : ℕ) : ℤ) ∣ g N)
    (hk : 2 * k = c * p + d) (hdc : d < c) (hc : c ≤ p - 1) :
    (p : ℤ) ∣ genRecV g k := by
  obtain ⟨u, hu⟩ := hp.eq_two_or_odd'.resolve_left hp2
  rcases Nat.even_or_odd c with ⟨a, ha⟩ | ⟨a, ha⟩
  · have hcp : c * p = 2 * (a * p) := by rw [ha]; ring
    let b := d / 2
    have hkeq : k = a * p + b := by omega
    rw [hkeq]
    exact genRecV_klein_first g hp hp2 hg (by omega) (by omega) (by omega)
  · have hcp : c * p = 2 * (a * p) + p := by rw [ha]; ring
    let b := d / 2
    have hkeq : k = a * p + (p + 1) / 2 + b := by omega
    rw [hkeq]
    exact genRecV_klein_second g hp hp2 hg (by omega) (by omega) (by omega)

/-- For an odd prime $p$ and any sequence $g$ satisfying $p^{2 \lfloor N / p \rfloor} \mid g(N)$
for all $N$, the generalized sequence $v_g(n)$ is divisible by $p^2$ for all
$n \ge \lceil p^2 / 2 \rceil = (p^2 + 1) / 2$. -/
theorem genRecV_dvd_prime_sq (g : ℕ → ℤ) {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hg : ∀ N, ((p ^ (2 * (N / p)) : ℕ) : ℤ) ∣ g N) (hn : (p ^ 2 + 1) / 2 ≤ n) :
    ((p ^ 2 : ℕ) : ℤ) ∣ genRecV g n := by
  obtain ⟨u, hu⟩ := hp.eq_two_or_odd'.resolve_left hp2
  have hp3 : 3 ≤ p := lt_of_le_of_ne hp.two_le hp2.symm
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hp_le_n : p ≤ n := by
      have h2p : 2 * p ≤ p ^ 2 + 1 := by nlinarith
      omega
    have hg_n : ((p ^ 2 : ℕ) : ℤ) ∣ g n := by
      have hdiv : 1 ≤ n / p := Nat.div_pos hp_le_n hp.pos
      exact (Int.natCast_dvd_natCast.mpr (pow_dvd_pow p (by omega))).trans (hg n)
    refine dvd_genRecV_of_terms g hp hp2 (by omega) hg_n fun m hm ↦ ?_
    rw [Finset.mem_Ico] at hm
    rcases le_or_gt ((p ^ 2 + 1) / 2) m with hm_ge | hm_lt
    · exact pow_dvd_mul_three (a := 0) (b := 2) (c := 0) (by omega) (by simp)
        (ih m hm.2 hm_ge) (by simp)
    rcases le_or_gt ((p ^ 2 + 1) / 2) (n - m) with hnm_ge | hnm_lt
    · exact pow_dvd_mul_three (a := 0) (b := 0) (c := 2) (by omega) (by simp) (by simp)
        (ih (n - m) (by omega) hnm_ge)
    have h2m_lt : 2 * m < p ^ 2 := by omega
    have h2nm_lt : 2 * (n - m) < p ^ 2 := by omega
    have h2n_ge : p ^ 2 + 1 ≤ 2 * n := by
      obtain ⟨w, hw⟩ := Odd.pow (n := 2) ⟨u, hu⟩
      omega
    have h2m_le : 2 * m ≤ 2 * n := by omega
    have hc2 : p ^ 2 ≤ (2 * m) % p ^ 2 + (2 * n - 2 * m) % p ^ 2 := by
      rw [show 2 * n - 2 * m = 2 * (n - m) by omega,
        Nat.mod_eq_of_lt h2m_lt, Nat.mod_eq_of_lt h2nm_lt]
      omega
    obtain ⟨c₁, hc₁⟩ : ∃ c₁, (2 * m) / p = c₁ := ⟨_, rfl⟩
    obtain ⟨d₁, hd₁⟩ : ∃ d₁, (2 * m) % p = d₁ := ⟨_, rfl⟩
    obtain ⟨c₂, hc₂⟩ : ∃ c₂, (2 * (n - m)) / p = c₂ := ⟨_, rfl⟩
    obtain ⟨d₂, hd₂⟩ : ∃ d₂, (2 * (n - m)) % p = d₂ := ⟨_, rfl⟩
    rcases le_or_gt p (d₁ + d₂) with hc1 | hnc1
    · have hc1' : p ≤ (2 * m) % p + (2 * n - 2 * m) % p := by
        rwa [show 2 * n - 2 * m = 2 * (n - m) by omega, hd₁, hd₂]
      exact pow_dvd_mul_three (a := 2) (b := 0) (c := 0) (by omega)
        (sq_dvd_choose_of_carries_one_two hp h2m_le hc1' hc2) (by simp) (by simp)
    · have hch : (p : ℤ) ∣ ((2 * n).choose (2 * m) : ℤ) :=
        dvd_choose_of_pow_le_mod_add hp (by decide : 1 ≤ 2) h2m_le hc2
      have hcd1 : c₁ * p + d₁ = 2 * m := by
        rw [← hc₁, ← hd₁, mul_comm]
        exact Nat.div_add_mod (2 * m) p
      have hcd2 : c₂ * p + d₂ = 2 * (n - m) := by
        rw [← hc₂, ← hd₂, mul_comm]
        exact Nat.div_add_mod (2 * (n - m)) p
      have hc1_lt : c₁ < p := hc₁ ▸ Nat.div_lt_of_lt_mul (by rwa [← sq])
      have hc2_lt : c₂ < p := hc₂ ▸ Nat.div_lt_of_lt_mul (by rwa [← sq])
      rcases lt_or_ge d₁ c₁ with hd1_lt | hcd1_le
      · have hv := genRecV_dvd_of_two_mul_eq g hp hp2 hg hcd1.symm hd1_lt (by omega)
        exact pow_dvd_mul_three (a := 1) (b := 1) (c := 0) (by omega)
          (by simpa only [pow_one] using hch) (by simpa only [pow_one] using hv) (by simp)
      · have hd2_lt : d₂ < c₂ := by
          by_contra! hcd2_le
          have hsum_le : c₁ + c₂ ≤ p - 1 := by omega
          have hmul_le : (c₁ + c₂) * p ≤ (p - 1) * p := Nat.mul_le_mul_right p hsum_le
          have hp_sq : (p - 1) * p + p = p ^ 2 := by
            rw [← add_one_mul, Nat.sub_add_cancel hp.one_le, sq]
          have hsum_eq : (c₁ + c₂) * p + (d₁ + d₂) = 2 * n := by
            rw [add_mul]
            omega
          omega
        have hv := genRecV_dvd_of_two_mul_eq g hp hp2 hg hcd2.symm hd2_lt (by omega)
        exact pow_dvd_mul_three (a := 1) (b := 0) (c := 1) (by omega)
          (by simpa only [pow_one] using hch) (by simp) (by simpa only [pow_one] using hv)

/-- For every odd prime $p$ and $n \ge (p^2 + 1) / 2$, $p^2 \mid v(n)$. -/
theorem romikV_dvd_prime_sq {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hn : (p ^ 2 + 1) / 2 ≤ n) :
    ((p ^ 2 : ℕ) : ℤ) ∣ romikV n := by
  rw [romikV_def]
  exact genRecV_dvd_prime_sq _ hp hp2
    (fun N ↦ Int.natCast_dvd_natCast.mpr (pow_two_mul_div_dvd_pi3 hp hp2 N)) hn

/-- For every odd prime $p$ and $n \ge (p^2 + 1) / 2$, $v(n) \equiv 0 \pmod{p^2}$. -/
theorem romikV_modEq_zero_prime_sq {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hn : (p ^ 2 + 1) / 2 ≤ n) :
    romikV n ≡ 0 [ZMOD (p ^ 2 : ℤ)] :=
  modEq_zero_of_pow_dvd (romikV_dvd_prime_sq hp hp2 hn)

/-- For an odd prime $p$, $e \ge 2$, and any sequence $g$ satisfying
$p^{2 \lfloor N / p \rfloor} \mid g(N)$ for all $N$, the generalized sequence $v_g(n)$ is
divisible by $p^e$ for all $n \ge \lceil (e - 1) p^2 / 2 \rceil = ((e - 1) p^2 + 1) / 2$. -/
theorem genRecV_dvd_prime_pow (g : ℕ → ℤ) {p e n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hg : ∀ N, ((p ^ (2 * (N / p)) : ℕ) : ℤ) ∣ g N) (he : 2 ≤ e)
    (hn : ((e - 1) * p ^ 2 + 1) / 2 ≤ n) :
    ((p ^ e : ℕ) : ℤ) ∣ genRecV g n := by
  have hp3 : 3 ≤ p := lt_of_le_of_ne hp.two_le hp2.symm
  induction e using Nat.strong_induction_on generalizing n with
  | ind e ihe =>
    rcases eq_or_lt_of_le he with rfl | he3
    · exact genRecV_dvd_prime_sq g hp hp2 hg (by simpa using hn)
    · induction n using Nat.strong_induction_on with
      | ind n ihn =>
        have h2n_ge : (e - 1) * p ^ 2 ≤ 2 * n := by omega
        have hp_pos : 0 < p ^ 2 := pow_pos hp.pos 2
        have hmul_le : (e - 1) * p ≤ n := by
          have h2p : (e - 1) * (2 * p) ≤ (e - 1) * p ^ 2 :=
            Nat.mul_le_mul_left (e - 1) (by nlinarith)
          linarith
        have hp_le_n : p ≤ n := le_trans (Nat.le_mul_of_pos_left p (by omega)) hmul_le
        have hg_n : ((p ^ e : ℕ) : ℤ) ∣ g n := by
          have hdiv_ge : e - 1 ≤ n / p := (Nat.le_div_iff_mul_le hp.pos).mpr hmul_le
          exact (Int.natCast_dvd_natCast.mpr (pow_dvd_pow p (by omega))).trans (hg n)
        refine dvd_genRecV_of_terms g hp hp2 (by omega) hg_n fun m hm ↦ ?_
        rw [Finset.mem_Ico] at hm
        rcases le_or_gt (((e - 1) * p ^ 2 + 1) / 2) m with hm_ge | hm_lt
        · exact pow_dvd_mul_three (a := 0) (b := e) (c := 0) (by omega) (by simp)
            (ihn m hm.2 hm_ge) (by simp)
        rcases le_or_gt (((e - 1) * p ^ 2 + 1) / 2) (n - m) with hnm_ge | hnm_lt
        · exact pow_dvd_mul_three (a := 0) (b := 0) (c := e) (by omega) (by simp) (by simp)
            (ihn (n - m) (by omega) hnm_ge)
        have h2m_lt : 2 * m < (e - 1) * p ^ 2 := by omega
        have h2nm_lt : 2 * (n - m) < (e - 1) * p ^ 2 := by omega
        have h2m_le : 2 * m ≤ 2 * n := by omega
        obtain ⟨a, ha_eq⟩ : ∃ a, (2 * m) / p ^ 2 = a := ⟨_, rfl⟩
        obtain ⟨r, hr_eq⟩ : ∃ r, (2 * m) % p ^ 2 = r := ⟨_, rfl⟩
        have ha_div : a * p ^ 2 + r = 2 * m := by
          rw [← ha_eq, ← hr_eq, mul_comm]
          exact Nat.div_add_mod (2 * m) (p ^ 2)
        have hrem_m : r < p ^ 2 := hr_eq ▸ Nat.mod_lt (2 * m) hp_pos
        have ha_lt : a < e - 1 :=
          ha_eq ▸ Nat.div_lt_of_lt_mul (by rw [mul_comm (p ^ 2)]; exact h2m_lt)
        rcases eq_or_ne a 0 with ha0 | ha_pos
        · have h2m_sq : 2 * m < p ^ 2 := by
            rw [ha0, zero_mul, zero_add] at ha_div
            omega
          have hsplit : (e - 2) * p ^ 2 + p ^ 2 = (e - 1) * p ^ 2 := by
            rw [← add_one_mul, show e - 2 + 1 = e - 1 by omega]
          have h2nm_ge : (e - 2) * p ^ 2 ≤ 2 * (n - m) := by omega
          have hv_nm : ((p ^ (e - 1) : ℕ) : ℤ) ∣ genRecV g (n - m) :=
            ihe (e - 1) (by omega) (by omega)
              (by rw [show e - 1 - 1 = e - 2 by omega]; omega)
          have hmod_nm : (2 * (n - m)) % p ^ 2 = 2 * (n - m) - (e - 2) * p ^ 2 := by
            have hlt : 2 * (n - m) - (e - 2) * p ^ 2 < p ^ 2 := by omega
            conv_lhs =>
              rw [show 2 * (n - m) = (2 * (n - m) - (e - 2) * p ^ 2) + (e - 2) * p ^ 2 by omega]
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
          have hc2 : p ^ 2 ≤ (2 * m) % p ^ 2 + (2 * n - 2 * m) % p ^ 2 := by
            rw [show 2 * n - 2 * m = 2 * (n - m) by omega, Nat.mod_eq_of_lt h2m_sq, hmod_nm]
            omega
          have hch := dvd_choose_of_pow_le_mod_add hp (by decide : 1 ≤ 2) h2m_le hc2
          exact pow_dvd_mul_three (a := 1) (b := 0) (c := e - 1) (by omega)
            (by simpa only [pow_one] using hch) (by simp) hv_nm
        · rcases eq_or_lt_of_le (by omega : a ≤ e - 2) with ha_top | ha_mid
          · have h2m_ge : (e - 2) * p ^ 2 ≤ 2 * m := by
              rw [ha_top] at ha_div
              omega
            have hv_m : ((p ^ (e - 1) : ℕ) : ℤ) ∣ genRecV g m :=
              ihe (e - 1) (by omega) (by omega)
                (by rw [show e - 1 - 1 = e - 2 by omega]; omega)
            rcases le_or_gt (p ^ 2) (2 * (n - m)) with h2nm_sq | h2nm_sq
            · have hv_nm : ((p ^ 2 : ℕ) : ℤ) ∣ genRecV g (n - m) :=
                genRecV_dvd_prime_sq g hp hp2 hg (by omega)
              exact pow_dvd_mul_three (a := 0) (b := e - 1) (c := 2) (by omega) (by simp)
                hv_m hv_nm
            · have hmod_m : (2 * m) % p ^ 2 = 2 * m - (e - 2) * p ^ 2 := by
                rw [hr_eq]
                rw [ha_top] at ha_div
                omega
              have hc2 : p ^ 2 ≤ (2 * m) % p ^ 2 + (2 * n - 2 * m) % p ^ 2 := by
                rw [show 2 * n - 2 * m = 2 * (n - m) by omega, hmod_m,
                  Nat.mod_eq_of_lt h2nm_sq]
                have hsplit : (e - 2) * p ^ 2 + p ^ 2 = (e - 1) * p ^ 2 := by
                  rw [← add_one_mul, show e - 2 + 1 = e - 1 by omega]
                omega
              have hch := dvd_choose_of_pow_le_mod_add hp (by decide : 1 ≤ 2) h2m_le hc2
              exact pow_dvd_mul_three (a := 1) (b := e - 1) (c := 0) (by omega)
                (by simpa only [pow_one] using hch) hv_m (by simp)
          · obtain ⟨f, hf_eq⟩ : ∃ f, f = a + 1 := ⟨_, rfl⟩
            have h2m_ge : (f - 1) * p ^ 2 ≤ 2 * m := by
              rw [show f - 1 = a by omega]
              omega
            have h2m_ub : 2 * m < f * p ^ 2 := by
              rw [hf_eq, add_one_mul]
              omega
            have hsplit : (e - f - 1) * p ^ 2 + f * p ^ 2 = (e - 1) * p ^ 2 := by
              rw [← add_mul, show e - f - 1 + f = e - 1 by omega]
            have h2nm_ge : (e - f - 1) * p ^ 2 ≤ 2 * (n - m) := by omega
            have hv_m : ((p ^ f : ℕ) : ℤ) ∣ genRecV g m :=
              ihe f (by omega) (by omega) (by omega)
            have hv_nm : ((p ^ (e - f) : ℕ) : ℤ) ∣ genRecV g (n - m) :=
              ihe (e - f) (by omega) (by omega) (by omega)
            exact pow_dvd_mul_three (a := 0) (b := f) (c := e - f) (by omega) (by simp)
              hv_m hv_nm

/-- Modular congruence form of `genRecV_dvd_prime_pow`: for an odd prime $p$, $e \ge 2$, and
$n \ge ((e - 1) p^2 + 1) / 2$, $v_g(n) \equiv 0 \pmod{p^e}$. -/
theorem genRecV_modEq_zero_prime_pow (g : ℕ → ℤ) {p e n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hg : ∀ N, ((p ^ (2 * (N / p)) : ℕ) : ℤ) ∣ g N) (he : 2 ≤ e)
    (hn : ((e - 1) * p ^ 2 + 1) / 2 ≤ n) :
    genRecV g n ≡ 0 [ZMOD (p ^ e : ℤ)] :=
  modEq_zero_of_pow_dvd (genRecV_dvd_prime_pow g hp hp2 hg he hn)

/-- For every odd prime $p$, $e \ge 2$, and $n \ge \lceil (e - 1) p^2 / 2 \rceil =
((e - 1) p^2 + 1) / 2$, $p^e \mid v(n)$. -/
theorem romikV_dvd_prime_pow {p e n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : 2 ≤ e)
    (hn : ((e - 1) * p ^ 2 + 1) / 2 ≤ n) :
    ((p ^ e : ℕ) : ℤ) ∣ romikV n := by
  rw [romikV_def]
  exact genRecV_dvd_prime_pow _ hp hp2
    (fun N ↦ Int.natCast_dvd_natCast.mpr (pow_two_mul_div_dvd_pi3 hp hp2 N)) he hn

/-- For every odd prime $p$, $e \ge 2$, and $n \ge \lceil (e - 1) p^2 / 2 \rceil =
((e - 1) p^2 + 1) / 2$, $v(n) \equiv 0 \pmod{p^e}$. -/
theorem romikV_modEq_zero_prime_pow {p e n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : 2 ≤ e)
    (hn : ((e - 1) * p ^ 2 + 1) / 2 ≤ n) :
    romikV n ≡ 0 [ZMOD (p ^ e : ℤ)] :=
  modEq_zero_of_pow_dvd (romikV_dvd_prime_pow hp hp2 he hn)

end PrimeSquareAndPowers

section ModFourEqOne

/-- For a prime $p \equiv 1 \pmod{4}$ and any sequence $g$ satisfying
$p^{2 \lfloor (N + 3(p - 1)/4) / p \rfloor} \mid g(N)$ for all $N$, the generalized sequence
$v_g(n)$ is divisible by $p^e$ for all $e \ge 0$ and $n \ge \lceil e p / 2 \rceil =
(e p + 1) / 2$. -/
theorem genRecV_dvd_prime_pow_of_mod_four_eq_one (g : ℕ → ℤ) {p e n : ℕ} (hp : p.Prime)
    (hp1 : p % 4 = 1)
    (hg : ∀ N, ((p ^ (2 * ((N + 3 * (p - 1) / 4) / p)) : ℕ) : ℤ) ∣ g N)
    (hn : (e * p + 1) / 2 ≤ n) :
    ((p ^ e : ℕ) : ℤ) ∣ genRecV g n := by
  have hp2 : p ≠ 2 := by omega
  have hp5 : 5 ≤ p := by
    have hp_ge2 := hp.two_le
    omega
  induction e using Nat.strong_induction_on generalizing n with
  | ind e ihe =>
    rcases Nat.eq_zero_or_pos e with rfl | he_pos
    · simp
    · induction n using Nat.strong_induction_on with
      | ind n ihn =>
        have h2n_ge : e * p ≤ 2 * n := by omega
        have hn_pos : 0 < n := by nlinarith
        have hg_n : ((p ^ e : ℕ) : ℤ) ∣ g n := by
          let q := (p - 1) / 4
          have hpq : p = 4 * q + 1 := by omega
          have h3q : 3 * (p - 1) / 4 = 3 * q := by omega
          have he_le : e ≤ 2 * ((n + 3 * (p - 1) / 4) / p) := by
            rw [h3q]
            rcases Nat.even_or_odd e with ⟨k, rfl⟩ | ⟨k, rfl⟩
            · have hkp : k * p ≤ n + 3 * q := by
                have h2kp : (k + k) * p = 2 * (k * p) := by ring
                omega
              have hdiv : k ≤ (n + 3 * q) / p := (Nat.le_div_iff_mul_le hp.pos).mpr hkp
              omega
            · have h2kp : (2 * k + 1) * p = 2 * (k * p) + 4 * q + 1 := by
                rw [hpq]
                ring
              have hkp1 : (k + 1) * p ≤ n + 3 * q := by
                have h2kp1 : 2 * ((k + 1) * p) = 2 * (k * p) + 8 * q + 2 := by
                  rw [hpq]
                  ring
                omega
              have hdiv : k + 1 ≤ (n + 3 * q) / p := (Nat.le_div_iff_mul_le hp.pos).mpr hkp1
              omega
          exact (Int.natCast_dvd_natCast.mpr (pow_dvd_pow p he_le)).trans (hg n)
        refine dvd_genRecV_of_terms g hp hp2 hn_pos hg_n fun m hm ↦ ?_
        rw [Finset.mem_Ico] at hm
        rcases le_or_gt ((e * p + 1) / 2) m with hm_ge | hm_lt
        · exact pow_dvd_mul_three (a := 0) (b := e) (c := 0) (by omega) (by simp)
            (ihn m hm.2 hm_ge) (by simp)
        rcases le_or_gt ((e * p + 1) / 2) (n - m) with hnm_ge | hnm_lt
        · exact pow_dvd_mul_three (a := 0) (b := 0) (c := e) (by omega) (by simp) (by simp)
            (ihn (n - m) (by omega) hnm_ge)
        have h2m_lt : 2 * m < e * p := by omega
        have h2nm_lt : 2 * (n - m) < e * p := by omega
        have h2m_le : 2 * m ≤ 2 * n := by omega
        obtain ⟨f, hf_eq⟩ : ∃ f, (2 * m) / p = f := ⟨_, rfl⟩
        obtain ⟨r, hr_eq⟩ : ∃ r, (2 * m) % p = r := ⟨_, rfl⟩
        have hf_div : f * p + r = 2 * m := by
          rw [← hf_eq, ← hr_eq, mul_comm]
          exact Nat.div_add_mod (2 * m) p
        have hrem_m : r < p := hr_eq ▸ Nat.mod_lt (2 * m) hp.pos
        have hf_lt : f < e :=
          hf_eq ▸ Nat.div_lt_of_lt_mul (by rw [mul_comm p]; exact h2m_lt)
        have hv_m : ((p ^ f : ℕ) : ℤ) ∣ genRecV g m :=
          ihe f hf_lt (by omega)
        have h2m_ub : 2 * m < (f + 1) * p := by
          rw [add_one_mul]
          omega
        have hsplit1 : (e - f - 1) * p + (f + 1) * p = e * p := by
          rw [← add_mul, show e - f - 1 + (f + 1) = e by omega]
        have h2nm_ge : (e - f - 1) * p ≤ 2 * (n - m) := by omega
        rcases le_or_gt ((e - f) * p) (2 * (n - m)) with h2nm_hi | h2nm_lo
        · have hf_pos : 1 ≤ f := by
            by_contra! hf0
            have hf_eq0 : f = 0 := by omega
            rw [hf_eq0, Nat.sub_zero] at h2nm_hi
            omega
          have hv_nm : ((p ^ (e - f) : ℕ) : ℤ) ∣ genRecV g (n - m) :=
            ihe (e - f) (by omega) (by omega)
          exact pow_dvd_mul_three (a := 0) (b := f) (c := e - f) (by omega) (by simp) hv_m hv_nm
        · have hv_nm : ((p ^ (e - f - 1) : ℕ) : ℤ) ∣ genRecV g (n - m) :=
            ihe (e - f - 1) (by omega) (by omega)
          have hsplit2 : (e - f - 1) * p + p = (e - f) * p := by
            rw [← add_one_mul, show e - f - 1 + 1 = e - f by omega]
          have hmod_nm : (2 * (n - m)) % p = 2 * (n - m) - (e - f - 1) * p := by
            have hlt : 2 * (n - m) - (e - f - 1) * p < p := by omega
            conv_lhs =>
              rw [show 2 * (n - m) = (2 * (n - m) - (e - f - 1) * p) + (e - f - 1) * p by omega]
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
          have hc1 : p ^ 1 ≤ (2 * m) % p ^ 1 + (2 * n - 2 * m) % p ^ 1 := by
            rw [pow_one, hr_eq, show 2 * n - 2 * m = 2 * (n - m) by omega, hmod_nm]
            have hsplit3 : f * p + (e - f - 1) * p + p = e * p := by
              rw [← add_mul, ← add_one_mul, show f + (e - f - 1) + 1 = e by omega]
            omega
          have hch := dvd_choose_of_pow_le_mod_add hp (le_refl 1) h2m_le hc1
          exact pow_dvd_mul_three (a := 1) (b := f) (c := e - f - 1) (by omega)
            (by simpa only [pow_one] using hch) hv_m hv_nm

/-- Modular congruence form of `genRecV_dvd_prime_pow_of_mod_four_eq_one`: for a prime
$p \equiv 1 \pmod{4}$ and $n \ge (e p + 1) / 2$, $v_g(n) \equiv 0 \pmod{p^e}$. -/
theorem genRecV_modEq_zero_prime_pow_of_mod_four_eq_one (g : ℕ → ℤ) {p e n : ℕ} (hp : p.Prime)
    (hp1 : p % 4 = 1)
    (hg : ∀ N, ((p ^ (2 * ((N + 3 * (p - 1) / 4) / p)) : ℕ) : ℤ) ∣ g N)
    (hn : (e * p + 1) / 2 ≤ n) :
    genRecV g n ≡ 0 [ZMOD (p ^ e : ℤ)] :=
  modEq_zero_of_pow_dvd (genRecV_dvd_prime_pow_of_mod_four_eq_one g hp hp1 hg hn)

/-- For every prime $p \equiv 1 \pmod{4}$, $e \ge 0$, and $n \ge \lceil e p / 2 \rceil =
(e p + 1) / 2$, $p^e \mid v(n)$. -/
theorem romikV_dvd_prime_pow_of_mod_four_eq_one {p e n : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1)
    (hn : (e * p + 1) / 2 ≤ n) :
    ((p ^ e : ℕ) : ℤ) ∣ romikV n := by
  rw [romikV_def]
  exact genRecV_dvd_prime_pow_of_mod_four_eq_one _ hp hp1
    (fun N ↦ Int.natCast_dvd_natCast.mpr (pow_two_mul_div_add_dvd_pi3 hp hp1 N)) hn

/-- For every prime $p \equiv 1 \pmod{4}$, $e \ge 0$, and $n \ge \lceil e p / 2 \rceil =
(e p + 1) / 2$, $v(n) \equiv 0 \pmod{p^e}$. -/
theorem romikV_modEq_zero_prime_pow_of_mod_four_eq_one {p e n : ℕ} (hp : p.Prime)
    (hp1 : p % 4 = 1) (hn : (e * p + 1) / 2 ≤ n) :
    romikV n ≡ 0 [ZMOD (p ^ e : ℤ)] :=
  modEq_zero_of_pow_dvd (romikV_dvd_prime_pow_of_mod_four_eq_one hp hp1 hn)

end ModFourEqOne

end Papers.arxiv_2304_11471

end

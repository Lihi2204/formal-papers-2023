module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Goodman, "On Power Sums and the
   Kummer Congruences", arXiv:2305.05522, https://arxiv.org/abs/2305.05522v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05522.Preliminaries

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Polynomial Valuations (`arXiv:2305.05522`)

Derivative $p$-adic valuations (Lemma 4) and shared factorial/derivative evaluation helpers for
Samuel Goodman, *"On Power Sums and the Kummer Congruences"* (`arXiv:2305.05522`).

## Main declarations

* `Papers.arxiv_2305_05522.goodmanPoly_iterate_derivative_eval`,
  `Papers.arxiv_2305_05522.two_mul_padicValNat_factorial_add_one_le`:
  iterated derivative formula for `goodmanPoly` and Legendre factorial valuation bound.
* `Papers.arxiv_2305_05522.lemma4_deriv_pow_dvd`,
  `Papers.arxiv_2305_05522.lemma4_deriv1_pow_dvd`,
  `Papers.arxiv_2305_05522.lemma4_deriv1_padicValInt_of_lt`,
  `Papers.arxiv_2305_05522.lemma4_deriv2_padicValInt_of_eq`,
  `Papers.arxiv_2305_05522.lemma4_deriv2_pow_dvd_of_lt`,
  `Papers.arxiv_2305_05522.lemma4_deriv3_padicValInt_of_eq_ne_three`,
  `Papers.arxiv_2305_05522.lemma4_deriv3_pow_dvd_of_eq_three`,
  `Papers.arxiv_2305_05522.lemma4_deriv3_pow_dvd_of_lt`,
  `Papers.arxiv_2305_05522.lemma4_deriv_valuation`:
  $p$-adic valuation bounds and exact formulas for higher derivatives of `goodmanPoly p a t k`
  at integers coprime to $p$.

## Source correspondence

* `main.tex`:
  - Section "The proof of the congruences", Lemma 4: `lemma4_deriv_pow_dvd`,
    `lemma4_deriv1_pow_dvd`, `lemma4_deriv1_padicValInt_of_lt`,
    `lemma4_deriv2_padicValInt_of_eq`, `lemma4_deriv2_pow_dvd_of_lt`,
    `lemma4_deriv3_padicValInt_of_eq_ne_three`, `lemma4_deriv3_pow_dvd_of_eq_three`,
    `lemma4_deriv3_pow_dvd_of_lt`, `lemma4_deriv_valuation`.
-/

public section

open Finset Nat Polynomial

namespace Papers.arxiv_2305_05522

/-! ### Helper Lemmas for Derivatives, Factorials, and Valuations -/

/-- Iterated derivative of a monomial $X^e$ over a commutative ring. -/
private lemma iterate_derivative_X_pow {R : Type*} [CommRing R] (e m : ℕ) :
    (Polynomial.derivative^[m]) ((Polynomial.X : Polynomial R) ^ e) =
      Polynomial.C (Nat.descFactorial e m : R) * Polynomial.X ^ (e - m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, derivative_C_mul]
    rcases le_or_gt e m with hem | hme
    · have h0 : e - m = 0 := Nat.sub_eq_zero_of_le hem
      rw [h0, pow_zero, derivative_one, mul_zero,
        Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, C_0, zero_mul]
    · rw [derivative_X_pow, ← mul_assoc, ← C_mul, ← Nat.cast_mul,
        mul_comm (e.descFactorial m) (e - m), ← Nat.descFactorial_succ,
        show e - m - 1 = e - (m + 1) by omega]

/-- Evaluation of the $m$-th iterated derivative of `goodmanPoly p a t k` at an integer $n$. -/
theorem goodmanPoly_iterate_derivative_eval (p a t k m : ℕ) (n : ℤ) :
    (Polynomial.derivative^[m] (goodmanPoly p a t k)).eval n =
      (Nat.descFactorial ((k + p ^ a * (p - 1)) * p ^ t) m : ℤ) *
          n ^ ((k + p ^ a * (p - 1)) * p ^ t - m) +
        (Nat.descFactorial ((k - p ^ a * (p - 1)) * p ^ t) m : ℤ) *
          n ^ ((k - p ^ a * (p - 1)) * p ^ t - m) := by
  have hlin : Polynomial.derivative^[m] (goodmanPoly p a t k) =
      Polynomial.derivative^[m] (Polynomial.X ^ ((k + p ^ a * (p - 1)) * p ^ t)) +
        Polynomial.derivative^[m] (Polynomial.X ^ ((k - p ^ a * (p - 1)) * p ^ t)) := by
    induction m with
    | zero => rfl
    | succ m ih => simp only [Function.iterate_succ_apply', ih, derivative_add]
  rw [hlin, eval_add, iterate_derivative_X_pow, iterate_derivative_X_pow]
  simp

/-- Exact $p$-adic valuation of an integer from divisibility by $p^E$ and non-divisibility by
$p^{E+1}$. -/
private lemma padicValInt_eq_of_pow_dvd_of_not_pow_dvd {p E : ℕ} (hp : p.Prime) {x : ℤ}
    (hdvd : ((p : ℤ) ^ E) ∣ x) (hndvd : ¬ ((p : ℤ) ^ (E + 1)) ∣ x) :
    padicValInt p x = E := by
  have hx0 : x ≠ 0 := fun h ↦ hndvd (h ▸ dvd_zero _)
  have : Fact p.Prime := ⟨hp⟩
  have hle : E ≤ padicValInt p x :=
    (padicValInt_dvd_iff E x).mp hdvd |>.resolve_left hx0
  have hlt : ¬ (E + 1 ≤ padicValInt p x) := fun h ↦
    hndvd ((padicValInt_dvd_iff (E + 1) x).mpr (Or.inr h))
  omega

/-- Congruence transfer for exact $p$-adic valuation modulo $p^{E+1}$. -/
private lemma padicValInt_eq_of_modEq {p E : ℕ} (hp : p.Prime) {x y : ℤ}
    (hmod : ((p : ℤ) ^ (E + 1)) ∣ x - y)
    (hdvd : ((p : ℤ) ^ E) ∣ y) (hndvd : ¬ ((p : ℤ) ^ (E + 1)) ∣ y) :
    padicValInt p x = E := by
  have hE : ((p : ℤ) ^ E) ∣ x - y := dvd_trans (pow_dvd_pow (p : ℤ) (Nat.le_succ E)) hmod
  refine padicValInt_eq_of_pow_dvd_of_not_pow_dvd hp (by simpa using dvd_add hdvd hE) ?_
  intro hx
  exact hndvd (by simpa using _root_.dvd_sub hx hmod)

/-- For an odd prime $p$ and $E \ge 1$, if $p^E \le m$ then $p^E \mid m!$. -/
private lemma pow_dvd_factorial_of_pow_le {p E m : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hE : 1 ≤ E) (hm : p ^ E ≤ m) :
    p ^ E ∣ m ! := by
  have hp3 : 3 ≤ p := by obtain ⟨q, rfl⟩ := hp_odd; have := hp.two_le; omega
  have : Fact p.Prime := ⟨hp⟩
  have hEp : E ≤ p ^ (E - 1) := by
    clear hm; induction E with
    | zero => omega
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · calc k + 1 ≤ 3 * k := by omega
          _ ≤ p * k := Nat.mul_le_mul_right k hp3
          _ ≤ p * p ^ (k - 1) := Nat.mul_le_mul_left p (ih (by omega))
          _ = p ^ k := by rw [← _root_.pow_succ', Nat.sub_add_cancel (by omega)]
  have hdiv : p ^ (E - 1) ≤ m / p := by
    rw [Nat.le_div_iff_mul_le hp.pos, ← _root_.pow_succ, Nat.sub_add_cancel hE]; exact hm
  have hlog : E ≤ Nat.log p m := Nat.le_log_of_pow_le hp.one_lt hm
  have hsingle : m / p ^ 1 ≤ multiplicity p (m !) := by
    rw [multiplicity_factorial (Nat.lt_succ_self (Nat.log p m))]
    exact Finset.single_le_sum (f := fun i ↦ m / p ^ i) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
  rw [pow_one] at hsingle
  exact (multiplicity_dvd_iff_le (Nat.factorial_ne_zero m)).mpr
    (le_trans hEp (le_trans hdiv hsingle))

/-- For an odd prime $p$ and $n \ge 1$, $2 v_p(n!) + 1 \le n$. -/
theorem two_mul_padicValNat_factorial_add_one_le {p n : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hn : 1 ≤ n) :
    2 * padicValNat p (n !) + 1 ≤ n := by
  have hp3 : 3 ≤ p := by obtain ⟨q, rfl⟩ := hp_odd; have := hp.two_le; omega
  have : Fact p.Prime := ⟨hp⟩
  have hlt := sub_one_mul_multiplicity_factorial_lt_of_ne_zero p (by omega : n ≠ 0)
  have h2 : 2 * multiplicity p (n !) ≤ (p - 1) * multiplicity p (n !) :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.padicValNat_def]; omega

/-- Euler's theorem congruence $n^{e_1} \equiv n^{e_2} \pmod{p^{a+t+1}}$ when $p \nmid n$ and
$e_1 = e_2 + 2 p^{a+t}(p-1)$. -/
private lemma euler_pow_sub_modEq {p a t e₁ e₂ : ℕ} (hp : p.Prime)
    (he : e₁ = e₂ + 2 * (p ^ (a + t) * (p - 1))) (n : ℤ) (hn : ¬ (p : ℤ) ∣ n) :
    ((p : ℤ) ^ (a + t + 1)) ∣ n ^ e₁ - n ^ e₂ := by
  have hpos : 1 ≤ a + t + 1 := by omega
  have : NeZero (p ^ (a + t + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨u, hu⟩ := (isUnit_intCast_zmod_prime_pow_iff hp hpos n).mpr hn
  have hcard : Fintype.card (ZMod (p ^ (a + t + 1)))ˣ = p ^ (a + t) * (p - 1) := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow hp hpos, Nat.add_sub_cancel]
  have hpow1 : u ^ (p ^ (a + t) * (p - 1)) = 1 := by rw [← hcard]; exact pow_card_eq_one
  have hzmod : (n : ZMod (p ^ (a + t + 1))) ^ e₁ = (n : ZMod (p ^ (a + t + 1))) ^ e₂ := by
    set x : ZMod (p ^ (a + t + 1)) := (n : ZMod (p ^ (a + t + 1)))
    have hmul : x ^ (2 * (p ^ (a + t) * (p - 1))) = (x ^ (p ^ (a + t) * (p - 1))) ^ 2 := by
      rw [mul_comm, pow_mul]
    rw [he, pow_add x, hmul, ← hu, ← Units.val_pow_eq_pow_val u (p ^ (a + t) * (p - 1)),
      hpow1, Units.val_one, one_pow, mul_one]
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow,
    Int.cast_pow, sub_eq_zero]
  exact hzmod

/-- Descending factorial as an `Ico 1 m` product when $1 \le m \le e$. -/
private lemma descFactorial_eq_prod_Ico {e m : ℕ} (hm : 1 ≤ m) (hme : m ≤ e) :
    (Nat.descFactorial e m : ℤ) =
      (e : ℤ) * ∏ i ∈ Finset.Ico 1 m, ((e : ℤ) - (i : ℤ)) := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have ihk := ih (by omega) (by omega)
      rw [Nat.descFactorial_succ, Nat.cast_mul, ihk,
        Finset.prod_Ico_succ_top (by omega : 1 ≤ k)]
      rw [Int.ofNat_sub (by omega)]
      ring

/-- Non-divisibility of $n^r (c (p - 1)^2)$ by $p$ when $p \nmid n$ and $p \nmid c$. -/
private lemma not_dvd_pow_mul_const_mul_pred_sq {p r : ℕ} (hp : p.Prime)
    {n c : ℤ} (hn : ¬ (p : ℤ) ∣ n) (hc : ¬ (p : ℤ) ∣ c) :
    ¬ (p : ℤ) ∣ n ^ r * (c * ((p - 1 : ℕ) : ℤ) ^ 2) := by
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  intro hdiv
  rcases hp_int.dvd_or_dvd hdiv with hn_div | hrest
  · exact hn (hp_int.dvd_of_dvd_pow hn_div)
  · rcases hp_int.dvd_or_dvd hrest with hc_div | hp1
    · exact hc hc_div
    · have hp1' : (p : ℤ) ∣ (p : ℤ) - 1 := by
        simpa [Int.ofNat_sub hp.pos] using hp_int.dvd_of_dvd_pow hp1
      exact hp_int.not_dvd_one (by simpa using _root_.dvd_sub (dvd_refl (p : ℤ)) hp1')

/-- When $a = 0$, $t = 0$, $p \mid k$, $k > 0$, and $k - (p - 1) < 3$, we have $k = p$. -/
private lemma eq_prime_of_e2_lt_three {p k : ℕ} (hp : p.Prime)
    (hk_pos : 0 < k) (hk_dvd : p ^ (2 * 0 + 1) ∣ k)
    (he2 : (k - p ^ 0 * (p - 1)) * p ^ 0 < 3) :
    k = p := by
  have hp2 : 2 ≤ p := hp.two_le
  rw [mul_zero, zero_add, pow_one] at hk_dvd; rw [pow_zero, one_mul, mul_one] at he2
  obtain ⟨q, rfl⟩ := hk_dvd
  rcases eq_or_ne q 0 with rfl | hq0
  · simp at hk_pos
  rcases eq_or_ne q 1 with rfl | hq1
  · exact mul_one p
  · have : 2 * p ≤ p * q := by rw [mul_comm]; exact Nat.mul_le_mul_left p (by omega)
    omega

/-- Non-divisibility of $2p - j$ by $p$ when $p \nmid j$. -/
private lemma not_dvd_two_mul_prime_sub {p j : ℕ} (hj : ¬ (p : ℤ) ∣ (j : ℤ)) :
    ¬ (p : ℤ) ∣ 2 * (p : ℤ) - (j : ℤ) := by
  intro h
  have h1 := dvd_sub (dvd_mul_left (p : ℤ) 2) h
  rw [show 2 * (p : ℤ) - (2 * (p : ℤ) - (j : ℤ)) = (j : ℤ) by ring] at h1
  exact hj h1

/-! ### Lemma 4: $p$-adic Valuations of Higher Derivatives of $f$ -/

/-- Shared error-term divisibility $p^{2a+t+v+1} \mid (e_1)_m (n^{e_1-m} - n^{e_2-m})$. -/
private lemma goodmanPoly_deriv_err_dvd {p a t k m : ℕ} (hp : p.Prime)
    (hk_pos : 0 < k) (hk_dvd : p ^ (2 * a + 1) ∣ k) (n : ℤ) (hn : ¬ (p : ℤ) ∣ n)
    (hm1 : 1 ≤ m) (hm_e2 : m ≤ (k - p ^ a * (p - 1)) * p ^ t) :
    ((p : ℤ) ^ (2 * a + t + vParam p a t k + 1)) ∣
      (Nat.descFactorial ((k + p ^ a * (p - 1)) * p ^ t) m : ℤ) *
        (n ^ ((k + p ^ a * (p - 1)) * p ^ t - m) -
          n ^ ((k - p ^ a * (p - 1)) * p ^ t - m)) := by
  set D := p ^ a * (p - 1)
  set e₁ := (k + D) * p ^ t
  set e₂ := (k - D) * p ^ t
  have hDk : D < k := pow_mul_pred_lt_of_pow_dvd hp hk_pos hk_dvd
  have hvk := pow_two_mul_add_one_add_vParam_dvd (t := t) hp hk_pos hk_dvd
  have hvt : vParam p a t k ≤ t := vParam_le_right p a t k
  have he₂_le_e₁ : e₂ ≤ e₁ := Nat.mul_le_mul_right _ (by omega)
  have he_diff : e₁ - m = (e₂ - m) + 2 * (p ^ (a + t) * (p - 1)) := by
    have he12 : e₁ = e₂ + 2 * (p ^ (a + t) * (p - 1)) := by
      have hDk' : p ^ a * (p - 1) ≤ k := hDk.le
      dsimp only [e₁, e₂, D]; zify [hDk', hp.pos]; rw [pow_add]; ring
    omega
  have heuler := euler_pow_sub_modEq hp he_diff n hn
  have he₁_dvd : ((p : ℤ) ^ (a + t)) ∣ (Nat.descFactorial e₁ m : ℤ) := by
    rw [descFactorial_eq_prod_Ico hm1 (by omega)]
    have hpa_k : p ^ a ∣ k := dvd_trans (pow_dvd_pow p (by omega)) hvk.2
    have hpat_e1 : p ^ (a + t) ∣ e₁ := by
      rw [pow_add]; exact mul_dvd_mul (dvd_add hpa_k (dvd_mul_right _ _)) dvd_rfl
    exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hpat_e1) _
  have hmul := mul_dvd_mul he₁_dvd heuler
  rw [← pow_add] at hmul
  exact dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) hmul

/-- Congruence $\prod_{i=1}^{m-1} (X - i) \equiv \prod_{i=1}^{m-1} (-i) \pmod{p^E}$ when
$p^E \mid X$. -/
private lemma prod_Ico_sub_dvd {p E m : ℕ} {X : ℤ} (hX : ((p : ℤ) ^ E) ∣ X) :
    ((p : ℤ) ^ E) ∣
      (∏ i ∈ Finset.Ico 1 m, (X - (i : ℤ))) - (∏ i ∈ Finset.Ico 1 m, (-(i : ℤ))) := by
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
  push_cast
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd X (p ^ E)).mpr (by simpa using hX), zero_sub]

/-- **Lemma 4 (General Lower Bound)**: For any odd prime $p$, nonnegative integers $a, t$,
positive integer $k$ with $p^{2a+1} \mid k$, integer $m \ge 1$, and integer $n$ coprime to $p$,
$$p^{2a + t + v} \mid f^{(m)}(n).$$ -/
theorem lemma4_deriv_pow_dvd {p a t k m : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hk_pos : 0 < k) (hk_dvd : p ^ (2 * a + 1) ∣ k) (hm : 1 ≤ m)
    (n : ℤ) (hn : ¬ (p : ℤ) ∣ n) :
    ((p : ℤ) ^ (2 * a + t + vParam p a t k)) ∣
      (Polynomial.derivative^[m] (goodmanPoly p a t k)).eval n := by
  rw [goodmanPoly_iterate_derivative_eval]
  set v := vParam p a t k
  set D : ℕ := p ^ a * (p - 1)
  set e₁ : ℕ := (k + D) * p ^ t
  set e₂ : ℕ := (k - D) * p ^ t
  have hDk : D < k := pow_mul_pred_lt_of_pow_dvd hp hk_pos hk_dvd
  have hvk := pow_two_mul_add_one_add_vParam_dvd (t := t) hp hk_pos hk_dvd
  have hvt : v ≤ t := vParam_le_right p a t k
  have hk_pow : p ^ (2 * a + 1 + v) ≤ k := Nat.le_of_dvd hk_pos hvk.2
  have he₂_ge : p ^ (2 * a + t + v) ≤ e₂ := by
    have hD_mul : D ≤ p ^ (2 * a + v) * (p - 1) :=
      Nat.mul_le_mul_right (p - 1) (Nat.pow_le_pow_right hp.pos (by omega))
    have hD_eq : p ^ (2 * a + v) * (p - 1) + p ^ (2 * a + v) = p ^ (2 * a + 1 + v) := by
      zify [hp.pos]; rw [show 2 * a + 1 + v = (2 * a + v) + 1 by omega, pow_succ]; ring
    calc p ^ (2 * a + t + v) = p ^ (2 * a + v) * p ^ t := by rw [← pow_add, add_right_comm]
      _ ≤ (k - D) * p ^ t := Nat.mul_le_mul_right _ (by omega)
  rcases lt_or_ge e₂ m with he₂_lt | he₂_ge_m
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr he₂_lt, Nat.cast_zero, zero_mul, add_zero]
    rcases eq_or_ne (2 * a + t + v) 0 with hE0 | hE0
    · rw [hE0, pow_zero]; exact one_dvd _
    · have hfact := pow_dvd_factorial_of_pow_le hp hp_odd (by omega) (le_trans he₂_ge he₂_lt.le)
      exact dvd_mul_of_dvd_left
        (Int.natCast_dvd_natCast.mpr (dvd_trans hfact (Nat.factorial_dvd_descFactorial e₁ m))) _
  · have he₂_le_e₁ : e₂ ≤ e₁ := Nat.mul_le_mul_right _ (by omega)
    have herr_dvd : ((p : ℤ) ^ (2 * a + t + v)) ∣
        (Nat.descFactorial e₁ m : ℤ) * (n ^ (e₁ - m) - n ^ (e₂ - m)) :=
      dvd_trans (pow_dvd_pow (p : ℤ) (Nat.le_succ _))
        (goodmanPoly_deriv_err_dvd hp hk_pos hk_dvd n hn hm he₂_ge_m)
    have hsplit : (Nat.descFactorial e₁ m : ℤ) * n ^ (e₁ - m) +
          (Nat.descFactorial e₂ m : ℤ) * n ^ (e₂ - m) =
        n ^ (e₂ - m) * ((Nat.descFactorial e₁ m : ℤ) + (Nat.descFactorial e₂ m : ℤ)) +
          (Nat.descFactorial e₁ m : ℤ) * (n ^ (e₁ - m) - n ^ (e₂ - m)) := by ring
    rw [hsplit]
    refine dvd_add (dvd_mul_of_dvd_right ?_ _) herr_dvd
    rw [descFactorial_eq_prod_Ico hm (by omega), descFactorial_eq_prod_Ico hm he₂_ge_m]
    set K : ℤ := (k : ℤ) * (p : ℤ) ^ t
    set DZ : ℤ := (D : ℤ) * (p : ℤ) ^ t
    have he1_z : (e₁ : ℤ) = K + DZ := by dsimp only [e₁, K, DZ]; push_cast; ring
    have he2_z : (e₂ : ℤ) = K - DZ := by dsimp only [e₂, K, DZ]; push_cast [hDk.le]; ring
    rw [he1_z, he2_z]
    set P₁ : ℤ := ∏ i ∈ Finset.Ico 1 m, (K + DZ - (i : ℤ))
    set P₂ : ℤ := ∏ i ∈ Finset.Ico 1 m, (K - DZ - (i : ℤ))
    set F : ℤ := ∏ i ∈ Finset.Ico 1 m, (-(i : ℤ))
    rw [show (K + DZ) * P₁ + (K - DZ) * P₂ =
      (K + DZ) * (P₁ - F) + (K - DZ) * (P₂ - F) + 2 * K * F by ring]
    have hK_dvd : ((p : ℤ) ^ (2 * a + 1 + t + v)) ∣ K := by
      rw [show 2 * a + 1 + t + v = (2 * a + 1 + v) + t by omega, pow_add]
      exact mul_dvd_mul (Int.natCast_dvd_natCast.mpr hvk.2) dvd_rfl
    have hDZ_dvd : ((p : ℤ) ^ (a + t)) ∣ DZ := by
      dsimp only [DZ, D]; push_cast [hp.pos]; rw [pow_add]; exact ⟨(p : ℤ) - 1, by ring⟩
    have hKD1_at : ((p : ℤ) ^ (a + t)) ∣ K + DZ :=
      dvd_add (dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) hK_dvd) hDZ_dvd
    have hKD2_at : ((p : ℤ) ^ (a + t)) ∣ K - DZ :=
      dvd_sub (dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) hK_dvd) hDZ_dvd
    have hterm1 : ((p : ℤ) ^ (2 * a + t + v)) ∣ (K + DZ) * (P₁ - F) := by
      rw [show 2 * a + t + v = (a + t) + (a + v) by omega, pow_add]
      exact mul_dvd_mul hKD1_at
        (prod_Ico_sub_dvd (dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) hKD1_at))
    have hterm2 : ((p : ℤ) ^ (2 * a + t + v)) ∣ (K - DZ) * (P₂ - F) := by
      rw [show 2 * a + t + v = (a + t) + (a + v) by omega, pow_add]
      exact mul_dvd_mul hKD2_at
        (prod_Ico_sub_dvd (dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) hKD2_at))
    have hterm3 : ((p : ℤ) ^ (2 * a + t + v)) ∣ 2 * K * F :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) hK_dvd) 2) F
    exact dvd_add (dvd_add hterm1 hterm2) hterm3

/-- First-derivative congruence $f'(n) \equiv 2 k p^t n^{e_2 - 1} \pmod{p^{2a + 2t + 1}}$. -/
private lemma goodmanPoly_deriv1_decomp {p a t k : ℕ} (hp : p.Prime)
    (hk_pos : 0 < k) (hk_dvd : p ^ (2 * a + 1) ∣ k) (n : ℤ) (hn : ¬ (p : ℤ) ∣ n) :
    ((p : ℤ) ^ (2 * a + 2 * t + 1)) ∣
      (goodmanPoly p a t k).derivative.eval n -
        n ^ ((k - p ^ a * (p - 1)) * p ^ t - 1) * (2 * (k : ℤ) * (p : ℤ) ^ t) := by
  have hderiv : (goodmanPoly p a t k).derivative.eval n =
      (Polynomial.derivative^[1] (goodmanPoly p a t k)).eval n := rfl
  rw [hderiv, goodmanPoly_iterate_derivative_eval]
  set D : ℕ := p ^ a * (p - 1)
  set e₁ : ℕ := (k + D) * p ^ t
  set e₂ : ℕ := (k - D) * p ^ t
  have hDk : D < k := pow_mul_pred_lt_of_pow_dvd hp hk_pos hk_dvd
  have he₂_pos : 1 ≤ e₂ := Nat.mul_pos (by omega) (pow_pos hp.pos t)
  have he_diff : e₁ - 1 = (e₂ - 1) + 2 * (p ^ (a + t) * (p - 1)) := by
    have he12 : e₁ = e₂ + 2 * (p ^ (a + t) * (p - 1)) := by
      have hDk' : p ^ a * (p - 1) ≤ k := hDk.le
      dsimp only [e₁, e₂, D]; zify [hDk', hp.pos]; rw [pow_add]; ring
    omega
  have heuler : ((p : ℤ) ^ (a + t + 1)) ∣ n ^ (e₁ - 1) - n ^ (e₂ - 1) :=
    euler_pow_sub_modEq hp he_diff n hn
  have hpa_k : p ^ a ∣ k := dvd_trans (pow_dvd_pow p (by omega : a ≤ 2 * a + 1)) hk_dvd
  have hpa_D : p ^ a ∣ D := dvd_mul_right (p ^ a) (p - 1)
  have he₁_dvd : ((p : ℤ) ^ (a + t)) ∣ (Nat.descFactorial e₁ 1 : ℤ) := by
    rw [Nat.descFactorial_one, pow_add]
    exact Int.natCast_dvd_natCast.mpr (mul_dvd_mul (dvd_add hpa_k hpa_D) dvd_rfl)
  have hsum_desc : (Nat.descFactorial e₁ 1 : ℤ) + (Nat.descFactorial e₂ 1 : ℤ) =
      2 * (k : ℤ) * (p : ℤ) ^ t := by
    rw [Nat.descFactorial_one, Nat.descFactorial_one]
    dsimp only [e₁, e₂]; push_cast [hDk.le]; ring
  have hrew : (Nat.descFactorial e₁ 1 : ℤ) * n ^ (e₁ - 1) +
        (Nat.descFactorial e₂ 1 : ℤ) * n ^ (e₂ - 1) -
        n ^ (e₂ - 1) * (2 * (k : ℤ) * (p : ℤ) ^ t) =
      (Nat.descFactorial e₁ 1 : ℤ) * (n ^ (e₁ - 1) - n ^ (e₂ - 1)) := by
    rw [← hsum_desc]; ring
  rw [hrew]
  have hmul := mul_dvd_mul he₁_dvd heuler
  rwa [← pow_add, show a + t + (a + t + 1) = 2 * a + 2 * t + 1 by omega] at hmul

/-- **Lemma 4 ($m = 1$ Divisibility)**: Under the hypotheses of Lemma 4,
$p^{2a + t + 1 + v} \mid f'(n)$. -/
theorem lemma4_deriv1_pow_dvd {p a t k : ℕ} (hp : p.Prime)
    (hk_pos : 0 < k) (hk_dvd : p ^ (2 * a + 1) ∣ k)
    (n : ℤ) (hn : ¬ (p : ℤ) ∣ n) :
    ((p : ℤ) ^ (2 * a + t + 1 + vParam p a t k)) ∣
      (goodmanPoly p a t k).derivative.eval n := by
  have hdecomp := goodmanPoly_deriv1_decomp (t := t) hp hk_pos hk_dvd n hn
  have hvk := pow_two_mul_add_one_add_vParam_dvd (t := t) hp hk_pos hk_dvd
  have hvt : vParam p a t k ≤ t := vParam_le_right p a t k
  have hk_z : ((p : ℤ) ^ (2 * a + 1 + vParam p a t k)) ∣ (k : ℤ) := by exact_mod_cast hvk.2
  have hmain : ((p : ℤ) ^ (2 * a + t + 1 + vParam p a t k)) ∣
      n ^ ((k - p ^ a * (p - 1)) * p ^ t - 1) * (2 * (k : ℤ) * (p : ℤ) ^ t) := by
    rw [show 2 * a + t + 1 + vParam p a t k = (2 * a + 1 + vParam p a t k) + t by omega,
      pow_add, mul_assoc 2 (k : ℤ) ((p : ℤ) ^ t)]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (mul_dvd_mul hk_z dvd_rfl) 2) _
  have hmod := dvd_trans (pow_dvd_pow (p : ℤ)
    (by omega : 2 * a + t + 1 + vParam p a t k ≤ 2 * a + 2 * t + 1)) hdecomp
  have hres := dvd_add hmain hmod
  rwa [add_sub_cancel] at hres

/-- **Lemma 4 ($m = 1$ Exact Valuation when $v < t$)**: Under the hypotheses of Lemma 4, if
$v < t$ then $v_p(f'(n)) = 2a + t + 1 + v$. -/
theorem lemma4_deriv1_padicValInt_of_lt {p a t k : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hk_pos : 0 < k) (hk_dvd : p ^ (2 * a + 1) ∣ k) (hvt : vParam p a t k < t)
    (n : ℤ) (hn : ¬ (p : ℤ) ∣ n) :
    padicValInt p ((goodmanPoly p a t k).derivative.eval n) = 2 * a + t + 1 + vParam p a t k := by
  set v := vParam p a t k
  have hdecomp := goodmanPoly_deriv1_decomp (t := t) hp hk_pos hk_dvd n hn
  have hmod := dvd_trans (pow_dvd_pow (p : ℤ)
    (by omega : 2 * a + t + 1 + v + 1 ≤ 2 * a + 2 * t + 1)) hdecomp
  have hvk := pow_two_mul_add_one_add_vParam_dvd (t := t) hp hk_pos hk_dvd
  set e₂ : ℕ := (k - p ^ a * (p - 1)) * p ^ t
  set main : ℤ := n ^ (e₂ - 1) * (2 * (k : ℤ) * (p : ℤ) ^ t)
  have hk_z : ((p : ℤ) ^ (2 * a + 1 + v)) ∣ (k : ℤ) := by exact_mod_cast hvk.2
  have hdvd : ((p : ℤ) ^ (2 * a + t + 1 + v)) ∣ main := by
    dsimp only [main]
    rw [show 2 * a + t + 1 + v = (2 * a + 1 + v) + t by omega,
      pow_add, mul_assoc 2 (k : ℤ) ((p : ℤ) ^ t)]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (mul_dvd_mul hk_z dvd_rfl) 2) _
  have hndvd : ¬ ((p : ℤ) ^ (2 * a + t + 1 + v + 1)) ∣ main := by
    intro hdiv
    have hvk_eq : padicValNat p k = 2 * a + 1 + v := by
      have hmin : min (padicValNat p k - (2 * a + 1)) t = v := rfl
      omega
    have : Fact p.Prime := ⟨hp⟩
    have hk_not_dvd : ¬ p ^ (2 * a + 1 + v + 1) ∣ k := by
      rw [← hvk_eq, Nat.padicValNat_def]; exact pow_succ_multiplicity_not_dvd hk_pos.ne'
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hcop_n : IsCoprime ((p : ℤ) ^ (2 * a + t + 1 + v + 1)) (n ^ (e₂ - 1)) :=
      (hp_int.coprime_iff_not_dvd.mpr hn).pow_left.pow_right
    have h1 := hcop_n.dvd_of_dvd_mul_left hdiv
    have h2_ndvd : ¬ (p : ℤ) ∣ 2 := by
      have hp3 : 3 ≤ p := by obtain ⟨q, rfl⟩ := hp_odd; have := hp.two_le; omega
      intro hp2; have := Nat.le_of_dvd (by decide : 0 < 2) (Int.natCast_dvd_natCast.mp hp2); omega
    have hcop_2 : IsCoprime ((p : ℤ) ^ (2 * a + t + 1 + v + 1)) 2 :=
      (hp_int.coprime_iff_not_dvd.mpr h2_ndvd).pow_left
    have h2 : ((p : ℤ) ^ (2 * a + t + 1 + v + 1)) ∣ (k : ℤ) * (p : ℤ) ^ t := by
      rw [mul_assoc 2 (k : ℤ) ((p : ℤ) ^ t), mul_comm 2 ((k : ℤ) * (p : ℤ) ^ t)] at h1
      exact hcop_2.dvd_of_dvd_mul_right h1
    rw [show 2 * a + t + 1 + v + 1 = (2 * a + 1 + v + 1) + t by omega, pow_add] at h2
    have hp_t_ne : ((p : ℤ) ^ t) ≠ 0 := pow_ne_zero t (Int.natCast_ne_zero.mpr hp.ne_zero)
    exact hk_not_dvd (Int.natCast_dvd_natCast.mp ((mul_dvd_mul_iff_right hp_t_ne).mp h2))
  exact padicValInt_eq_of_modEq hp hmod hdvd hndvd

/-- Helper for $m = 2$ and $m = 3$ derivatives modulo $p^{2a + t + v + 1}$ when $e_2 \ge m$. -/
private lemma goodmanPoly_deriv_two_three_aux {p a t k : ℕ} (hp : p.Prime)
    (hk_pos : 0 < k) (hk_dvd : p ^ (2 * a + 1) ∣ k) (n : ℤ) (hn : ¬ (p : ℤ) ∣ n) :
    let v := vParam p a t k
    let e₂ := (k - p ^ a * (p - 1)) * p ^ t
    (2 ≤ e₂ → ((p : ℤ) ^ (2 * a + t + v + 1)) ∣
      (Polynomial.derivative^[2] (goodmanPoly p a t k)).eval n -
        n ^ (e₂ - 2) * (2 * ((p - 1 : ℕ) : ℤ) ^ 2 * (p : ℤ) ^ (2 * a + 2 * t))) ∧
    (3 ≤ e₂ → ((p : ℤ) ^ (2 * a + t + v + 1)) ∣
      (Polynomial.derivative^[3] (goodmanPoly p a t k)).eval n -
        n ^ (e₂ - 3) * (-6 * ((p - 1 : ℕ) : ℤ) ^ 2 * (p : ℤ) ^ (2 * a + 2 * t))) := by
  dsimp only
  set v := vParam p a t k
  set D : ℕ := p ^ a * (p - 1)
  set e₁ : ℕ := (k + D) * p ^ t
  set e₂ : ℕ := (k - D) * p ^ t
  have hDk : D < k := pow_mul_pred_lt_of_pow_dvd hp hk_pos hk_dvd
  have hvk := pow_two_mul_add_one_add_vParam_dvd (t := t) hp hk_pos hk_dvd
  set K : ℤ := (k : ℤ) * (p : ℤ) ^ t
  set DZ : ℤ := (D : ℤ) * (p : ℤ) ^ t
  have he1_z : (e₁ : ℤ) = K + DZ := by dsimp only [e₁, K, DZ]; push_cast; ring
  have he2_z : (e₂ : ℤ) = K - DZ := by dsimp only [e₂, K, DZ]; push_cast [hDk.le]; ring
  have hK_dvd : ((p : ℤ) ^ (2 * a + t + v + 1)) ∣ K := by
    rw [show 2 * a + t + v + 1 = (2 * a + 1 + v) + t by omega, pow_add]
    exact mul_dvd_mul (Int.natCast_dvd_natCast.mpr hvk.2) dvd_rfl
  have hDZ_sq : 2 * DZ ^ 2 = 2 * ((p - 1 : ℕ) : ℤ) ^ 2 * (p : ℤ) ^ (2 * a + 2 * t) := by
    dsimp only [DZ, D]; push_cast
    rw [show 2 * a + 2 * t = (a + t) + (a + t) by omega, pow_add]; ring
  constructor
  · intro he₂_ge
    rw [goodmanPoly_iterate_derivative_eval]
    have herr := goodmanPoly_deriv_err_dvd hp hk_pos hk_dvd n hn (by decide : 1 ≤ 2) he₂_ge
    have hdesc_sum : (Nat.descFactorial e₁ 2 : ℤ) + (Nat.descFactorial e₂ 2 : ℤ) =
        2 * K ^ 2 - 2 * K + 2 * DZ ^ 2 := by
      have he₁_ge : 2 ≤ e₁ := le_trans he₂_ge (Nat.mul_le_mul_right _ (by omega))
      rw [descFactorial_eq_prod_Ico (by omega) he₁_ge,
        descFactorial_eq_prod_Ico (by omega) he₂_ge,
        show Finset.Ico 1 2 = {1} from rfl, Finset.prod_singleton, Finset.prod_singleton,
        he1_z, he2_z]
      push_cast; ring
    have hdecomp :
        (Nat.descFactorial e₁ 2 : ℤ) * n ^ (e₁ - 2) +
          (Nat.descFactorial e₂ 2 : ℤ) * n ^ (e₂ - 2) -
          n ^ (e₂ - 2) * (2 * ((p - 1 : ℕ) : ℤ) ^ 2 * (p : ℤ) ^ (2 * a + 2 * t)) =
        n ^ (e₂ - 2) * (2 * K * (K - 1)) +
          (Nat.descFactorial e₁ 2 : ℤ) * (n ^ (e₁ - 2) - n ^ (e₂ - 2)) := by
      have h1 : (Nat.descFactorial e₁ 2 : ℤ) + (Nat.descFactorial e₂ 2 : ℤ) -
          2 * ((p - 1 : ℕ) : ℤ) ^ 2 * (p : ℤ) ^ (2 * a + 2 * t) = 2 * K * (K - 1) := by
        rw [hdesc_sum, hDZ_sq]; ring
      linear_combination n ^ (e₂ - 2) * h1
    rw [hdecomp]
    exact dvd_add
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hK_dvd 2) (K - 1)) _) herr
  · intro he₃_ge
    rw [goodmanPoly_iterate_derivative_eval]
    have herr := goodmanPoly_deriv_err_dvd hp hk_pos hk_dvd n hn (by decide : 1 ≤ 3) he₃_ge
    have hdesc_sum : (Nat.descFactorial e₁ 3 : ℤ) + (Nat.descFactorial e₂ 3 : ℤ) =
        -6 * DZ ^ 2 + 6 * K * DZ ^ 2 + 2 * K * (K - 1) * (K - 2) := by
      have he₁_ge : 3 ≤ e₁ := le_trans he₃_ge (Nat.mul_le_mul_right _ (by omega))
      rw [descFactorial_eq_prod_Ico (by omega) he₁_ge,
        descFactorial_eq_prod_Ico (by omega) he₃_ge,
        show Finset.Ico 1 3 = {1, 2} from by decide, Finset.prod_pair (by decide),
        Finset.prod_pair (by decide), he1_z, he2_z]
      push_cast; ring
    have hdecomp :
        (Nat.descFactorial e₁ 3 : ℤ) * n ^ (e₁ - 3) +
          (Nat.descFactorial e₂ 3 : ℤ) * n ^ (e₂ - 3) -
          n ^ (e₂ - 3) * (-6 * ((p - 1 : ℕ) : ℤ) ^ 2 * (p : ℤ) ^ (2 * a + 2 * t)) =
        n ^ (e₂ - 3) * (6 * K * DZ ^ 2 + 2 * K * (K - 1) * (K - 2)) +
          (Nat.descFactorial e₁ 3 : ℤ) * (n ^ (e₁ - 3) - n ^ (e₂ - 3)) := by
      have hDZ3 : -6 * DZ ^ 2 = -6 * ((p - 1 : ℕ) : ℤ) ^ 2 * (p : ℤ) ^ (2 * a + 2 * t) := by
        linear_combination -3 * hDZ_sq
      have h1 : (Nat.descFactorial e₁ 3 : ℤ) + (Nat.descFactorial e₂ 3 : ℤ) -
          (-6 * ((p - 1 : ℕ) : ℤ) ^ 2 * (p : ℤ) ^ (2 * a + 2 * t)) =
          6 * K * DZ ^ 2 + 2 * K * (K - 1) * (K - 2) := by
        rw [hdesc_sum, hDZ3]; ring
      linear_combination n ^ (e₂ - 3) * h1
    rw [hdecomp]
    have h1 : ((p : ℤ) ^ (2 * a + t + v + 1)) ∣ 6 * K * DZ ^ 2 :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hK_dvd 6) (DZ ^ 2)
    have h2 : ((p : ℤ) ^ (2 * a + t + v + 1)) ∣ 2 * K * (K - 1) * (K - 2) :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hK_dvd 2) _) _
    exact dvd_add (dvd_mul_of_dvd_right (dvd_add h1 h2) _) herr

/-- Lower bound $e_2 \ge 3$ whenever $a \ge 1$ or $t \ge 1$. -/
private lemma three_le_e2_of_pos {p a t k : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hk_pos : 0 < k) (hk_dvd : p ^ (2 * a + 1) ∣ k) (hat : 1 ≤ a + t) :
    3 ≤ (k - p ^ a * (p - 1)) * p ^ t := by
  have hp3 : 3 ≤ p := by obtain ⟨q, rfl⟩ := hp_odd; have := hp.two_le; omega
  have hDk : p ^ a * (p - 1) < k := pow_mul_pred_lt_of_pow_dvd hp hk_pos hk_dvd
  rcases eq_or_ne t 0 with rfl | ht0
  · have ha1 : 1 ≤ a := by omega
    have hk_ge : p ^ (2 * a + 1) ≤ k := Nat.le_of_dvd hk_pos hk_dvd
    have hD_le : p ^ a * (p - 1) < p ^ (a + 1) := by
      rw [pow_succ]
      exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hp.pos zero_lt_one) (pow_pos hp.pos a)
    have hpa1 : p ^ (a + 1) ≤ p ^ (2 * a) := Nat.pow_le_pow_right hp.pos (by omega)
    have hp2a : p ^ (2 * a) + 3 ≤ p ^ (2 * a + 1) := by
      rw [pow_succ]
      have h1 : 3 ≤ p ^ (2 * a) := le_trans hp3 (Nat.le_self_pow (by omega : 2 * a ≠ 0) p)
      nlinarith
    rw [pow_zero, mul_one]; omega
  · exact le_trans (le_trans hp3 (Nat.le_self_pow ht0 p))
      (Nat.le_mul_of_pos_left (p ^ t) (by omega))

/-- Non-divisibility of $n^r (c (p - 1)^2 p^E)$ by $p^{E+1}$ when $p \nmid n$ and $p \nmid c$. -/
private lemma not_dvd_pow_mul_const_mul_pred_sq_pow {p r E : ℕ} (hp : p.Prime)
    {n c : ℤ} (hn : ¬ (p : ℤ) ∣ n) (hc : ¬ (p : ℤ) ∣ c) :
    ¬ ((p : ℤ) ^ (E + 1)) ∣ n ^ r * (c * ((p - 1 : ℕ) : ℤ) ^ 2 * (p : ℤ) ^ E) := by
  intro hdiv
  have hp_ne : ((p : ℤ) ^ E) ≠ 0 := pow_ne_zero E (Int.natCast_ne_zero.mpr hp.ne_zero)
  rw [pow_succ] at hdiv
  have hdiv' : (p : ℤ) ∣ n ^ r * (c * ((p - 1 : ℕ) : ℤ) ^ 2) := by
    have hrew : n ^ r * (c * ((p - 1 : ℕ) : ℤ) ^ 2 * (p : ℤ) ^ E) =
        (p : ℤ) ^ E * (n ^ r * (c * ((p - 1 : ℕ) : ℤ) ^ 2)) := by ring
    rw [hrew] at hdiv
    exact (mul_dvd_mul_iff_left hp_ne).mp hdiv
  exact not_dvd_pow_mul_const_mul_pred_sq hp hn hc hdiv'

/-- Shared exact valuation proof for $m = 2$ and $m = 3$ when $v = t$. -/
private lemma lemma4_deriv_two_three_padicValInt {p a t k m : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hm3 : m ≤ 3) (hk_pos : 0 < k) (hk_dvd : p ^ (2 * a + 1) ∣ k)
    (hvt : vParam p a t k = t) (n : ℤ) (hn : ¬ (p : ℤ) ∣ n)
    {c : ℤ} (hc : ¬ (p : ℤ) ∣ c)
    (haux : ∀ t' : ℕ, p ^ (2 * a + 1) ∣ k → vParam p a t' k = t' →
      m ≤ (k - p ^ a * (p - 1)) * p ^ t' →
      ((p : ℤ) ^ (2 * a + t' + t' + 1)) ∣
        (Polynomial.derivative^[m] (goodmanPoly p a t' k)).eval n -
          n ^ ((k - p ^ a * (p - 1)) * p ^ t' - m) *
            (c * ((p - 1 : ℕ) : ℤ) ^ 2 * (p : ℤ) ^ (2 * a + 2 * t')))
    (hsmall : a = 0 → t = 0 → (k - p ^ 0 * (p - 1)) * p ^ 0 < m →
      ¬ (p : ℤ) ∣ (Nat.descFactorial ((k + p ^ 0 * (p - 1)) * p ^ 0) m : ℤ)) :
    padicValInt p ((Polynomial.derivative^[m] (goodmanPoly p a t k)).eval n) =
      2 * a + 2 * t := by
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases eq_or_ne (a + t) 0 with hat0 | hat0
  · have ha0 : a = 0 := by omega
    have ht0 : t = 0 := by omega
    subst ha0 ht0; rw [mul_zero, add_zero]
    set e₂ := (k - p ^ 0 * (p - 1)) * p ^ 0
    rcases lt_or_ge e₂ m with he₂_lt | he₂_ge
    · rw [goodmanPoly_iterate_derivative_eval, Nat.descFactorial_eq_zero_iff_lt.mpr he₂_lt,
        Nat.cast_zero, zero_mul, add_zero]
      refine padicValInt_eq_of_pow_dvd_of_not_pow_dvd hp (by simp) ?_
      rw [pow_one]
      exact fun hdiv ↦ hsmall rfl rfl he₂_lt
        ((hp_int.coprime_iff_not_dvd.mpr hn).pow_right.dvd_of_dvd_mul_right hdiv)
    · have ha := haux 0 hk_dvd hvt he₂_ge
      simp only [mul_zero, add_zero, pow_zero, mul_one] at ha
      have hndvd := not_dvd_pow_mul_const_mul_pred_sq (r := k - 1 * (p - 1) - m) hp hn hc
      rw [← pow_one (p : ℤ)] at hndvd
      exact padicValInt_eq_of_modEq hp ha (by simp) hndvd
  · have he₃_ge := three_le_e2_of_pos hp hp_odd hk_pos hk_dvd (Nat.pos_of_ne_zero hat0)
    have ha := haux t hk_dvd hvt (by omega)
    rw [show 2 * a + t + t + 1 = 2 * a + 2 * t + 1 by omega] at ha
    exact padicValInt_eq_of_modEq hp ha
      (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
      (not_dvd_pow_mul_const_mul_pred_sq_pow hp hn hc)

/-- **Lemma 4 ($m = 2$ Exact Valuation when $v = t$)**: Under the hypotheses of Lemma 4, if
$v = t$ then $v_p(f''(n)) = 2a + 2t$. -/
theorem lemma4_deriv2_padicValInt_of_eq {p a t k : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hk_pos : 0 < k) (hk_dvd : p ^ (2 * a + 1) ∣ k) (hvt : vParam p a t k = t)
    (n : ℤ) (hn : ¬ (p : ℤ) ∣ n) :
    padicValInt p ((Polynomial.derivative^[2] (goodmanPoly p a t k)).eval n) =
      2 * a + 2 * t := by
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hndvd_2 : ¬ (p : ℤ) ∣ 2 := by
    have hp3 : 3 ≤ p := by obtain ⟨q, rfl⟩ := hp_odd; have := hp.two_le; omega
    intro h; have := Nat.le_of_dvd (by decide : 0 < 2) (Int.natCast_dvd_natCast.mp h); omega
  refine lemma4_deriv_two_three_padicValInt hp hp_odd (by omega) hk_pos hk_dvd hvt n hn hndvd_2
    (fun t' hkd hvt' hm ↦ by
      have h := (goodmanPoly_deriv_two_three_aux (t := t') hp hk_pos hkd n hn).1 hm
      rwa [hvt'] at h)
    (fun ha0 ht0 he₂_lt hdiv ↦ ?_)
  subst ha0 ht0
  have hk_p : k = p := eq_prime_of_e2_lt_three hp hk_pos hk_dvd (by omega)
  have he₁_ge : 2 ≤ (k + p ^ 0 * (p - 1)) * p ^ 0 := by
    have := hp.two_le; rw [pow_zero, one_mul, mul_one]; omega
  rw [descFactorial_eq_prod_Ico (by omega) he₁_ge,
    show Finset.Ico 1 2 = {1} from rfl, Finset.prod_singleton,
    show (((k + p ^ 0 * (p - 1)) * p ^ 0 : ℕ) : ℤ) = 2 * (p : ℤ) - 1 by
      rw [hk_p]; push_cast [hp.pos]; ring] at hdiv
  rcases hp_int.dvd_or_dvd hdiv with ha | hb
  · exact not_dvd_two_mul_prime_sub (by simpa using hp_int.not_dvd_one) ha
  · exact not_dvd_two_mul_prime_sub hndvd_2 (by convert hb using 1; ring)

/-- **Lemma 4 ($m = 2$ Divisibility when $v < t$)**: Under the hypotheses of Lemma 4, if
$v < t$ then $p^{2a + t + v + 1} \mid f''(n)$. -/
theorem lemma4_deriv2_pow_dvd_of_lt {p a t k : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hk_pos : 0 < k) (hk_dvd : p ^ (2 * a + 1) ∣ k) (hvt : vParam p a t k < t)
    (n : ℤ) (hn : ¬ (p : ℤ) ∣ n) :
    ((p : ℤ) ^ (2 * a + t + vParam p a t k + 1)) ∣
      (Polynomial.derivative^[2] (goodmanPoly p a t k)).eval n := by
  have hat1 : 1 ≤ a + t := by omega
  have he₃_ge := three_le_e2_of_pos hp hp_odd hk_pos hk_dvd hat1
  have haux := (goodmanPoly_deriv_two_three_aux (t := t) hp hk_pos hk_dvd n hn).1 (by omega)
  have hle : 2 * a + t + vParam p a t k + 1 ≤ 2 * a + 2 * t := by omega
  have hdvd_main := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (pow_dvd_pow (p : ℤ) hle)
    (2 * ((p - 1 : ℕ) : ℤ) ^ 2)) (n ^ ((k - p ^ a * (p - 1)) * p ^ t - 2))
  simpa [add_sub_cancel] using dvd_add hdvd_main haux

/-- **Lemma 4 ($m = 3$ Exact Valuation when $v = t$ and $p \ne 3$)**: Under the hypotheses of
Lemma 4, if $v = t$ and $p \ne 3$ then $v_p(f'''(n)) = 2a + 2t$. -/
theorem lemma4_deriv3_padicValInt_of_eq_ne_three {p a t k : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hp3 : p ≠ 3) (hk_pos : 0 < k) (hk_dvd : p ^ (2 * a + 1) ∣ k) (hvt : vParam p a t k = t)
    (n : ℤ) (hn : ¬ (p : ℤ) ∣ n) :
    padicValInt p ((Polynomial.derivative^[3] (goodmanPoly p a t k)).eval n) =
      2 * a + 2 * t := by
  have hp5 : 5 ≤ p := by obtain ⟨q, rfl⟩ := hp_odd; have := hp.two_le; omega
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hndvd_neg6 : ¬ (p : ℤ) ∣ -6 := fun h ↦ by
    have h6 : p ∣ 6 := Int.natCast_dvd_natCast.mp (dvd_neg.mp h)
    have hle := Nat.le_of_dvd (by decide : 0 < 6) h6
    have hne5 : p ≠ 5 := fun h5 ↦ by subst h5; exact absurd h6 (by decide)
    have hne6 : p ≠ 6 := fun h6' ↦ by subst h6'; exact absurd hp (by decide)
    omega
  refine lemma4_deriv_two_three_padicValInt hp hp_odd le_rfl hk_pos hk_dvd hvt n hn hndvd_neg6
    (fun t' hkd hvt' hm ↦ by
      have h := (goodmanPoly_deriv_two_three_aux (t := t') hp hk_pos hkd n hn).2 hm
      rwa [hvt'] at h)
    (fun ha0 ht0 he₂_lt hdiv ↦ ?_)
  subst ha0 ht0
  have hk_p : k = p := eq_prime_of_e2_lt_three hp hk_pos hk_dvd he₂_lt
  have he₁_ge : 3 ≤ (k + p ^ 0 * (p - 1)) * p ^ 0 := by rw [pow_zero, one_mul, mul_one]; omega
  rw [descFactorial_eq_prod_Ico (by omega) he₁_ge,
    show Finset.Ico 1 3 = {1, 2} from by decide, Finset.prod_pair (by decide),
    show (((k + p ^ 0 * (p - 1)) * p ^ 0 : ℕ) : ℤ) = 2 * (p : ℤ) - 1 by
      rw [hk_p]; push_cast [hp.pos]; ring] at hdiv
  have hndvd_2 : ¬ (p : ℤ) ∣ (2 : ℕ) := fun h ↦ by
    have := Nat.le_of_dvd (by decide : 0 < 2) (Int.natCast_dvd_natCast.mp h); omega
  have hndvd_3 : ¬ (p : ℤ) ∣ (3 : ℕ) := fun h ↦ by
    have := Nat.le_of_dvd (by decide : 0 < 3) (Int.natCast_dvd_natCast.mp h); omega
  rcases hp_int.dvd_or_dvd hdiv with ha | hbc
  · exact not_dvd_two_mul_prime_sub (by simpa using hp_int.not_dvd_one) ha
  · rcases hp_int.dvd_or_dvd hbc with hb | hc
    · exact not_dvd_two_mul_prime_sub hndvd_2 (by convert hb using 1; ring)
    · exact not_dvd_two_mul_prime_sub hndvd_3 (by convert hc using 1; ring)

/-- **Lemma 4 ($m = 3$ Divisibility when $v = t$ and $p = 3$)**: Under the hypotheses of Lemma 4,
if $v = t$ and $p = 3$ then $p^{2a + 2t + 1} \mid f'''(n)$. -/
theorem lemma4_deriv3_pow_dvd_of_eq_three {p a t k : ℕ} (hp : p.Prime)
    (hp3 : p = 3) (hk_pos : 0 < k) (hk_dvd : p ^ (2 * a + 1) ∣ k) (hvt : vParam p a t k = t)
    (n : ℤ) (hn : ¬ (p : ℤ) ∣ n) :
    ((p : ℤ) ^ (2 * a + 2 * t + 1)) ∣
      (Polynomial.derivative^[3] (goodmanPoly p a t k)).eval n := by
  subst hp3
  rcases eq_or_ne (a + t) 0 with hat0 | hat0
  · have ha0 : a = 0 := by omega
    have ht0 : t = 0 := by omega
    subst ha0 ht0
    rw [mul_zero, add_zero, zero_add, pow_one, goodmanPoly_iterate_derivative_eval]
    have h3_e1 : (3 : ℤ) ∣ (Nat.descFactorial ((k + 3 ^ 0 * (3 - 1)) * 3 ^ 0) 3 : ℤ) :=
      dvd_trans ⟨2, by decide⟩ (Int.natCast_dvd_natCast.mpr (Nat.factorial_dvd_descFactorial _ 3))
    have h3_e2 : (3 : ℤ) ∣ (Nat.descFactorial ((k - 3 ^ 0 * (3 - 1)) * 3 ^ 0) 3 : ℤ) :=
      dvd_trans ⟨2, by decide⟩ (Int.natCast_dvd_natCast.mpr (Nat.factorial_dvd_descFactorial _ 3))
    exact dvd_add (dvd_mul_of_dvd_left h3_e1 _) (dvd_mul_of_dvd_left h3_e2 _)
  · have he₃_ge := three_le_e2_of_pos hp ⟨1, rfl⟩ hk_pos hk_dvd (Nat.pos_of_ne_zero hat0)
    have haux := (goodmanPoly_deriv_two_three_aux (t := t) hp hk_pos hk_dvd n hn).2 he₃_ge
    rw [hvt, show 2 * a + t + t + 1 = 2 * a + 2 * t + 1 by omega] at haux
    set e₂ := (k - 3 ^ a * (3 - 1)) * 3 ^ t
    have h6 : (((3 : ℕ) : ℤ) ^ (2 * a + 2 * t + 1)) ∣
        n ^ (e₂ - 3) * (-6 * ((3 - 1 : ℕ) : ℤ) ^ 2 * ((3 : ℕ) : ℤ) ^ (2 * a + 2 * t)) :=
      dvd_mul_of_dvd_right ⟨-2 * ((3 - 1 : ℕ) : ℤ) ^ 2, by rw [pow_succ]; ring⟩ _
    simpa [add_sub_cancel] using dvd_add h6 haux

/-- **Lemma 4 ($m = 3$ Divisibility when $v < t$)**: Under the hypotheses of Lemma 4, if
$v < t$ then $p^{2a + t + v + 1} \mid f'''(n)$. -/
theorem lemma4_deriv3_pow_dvd_of_lt {p a t k : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hk_pos : 0 < k) (hk_dvd : p ^ (2 * a + 1) ∣ k) (hvt : vParam p a t k < t)
    (n : ℤ) (hn : ¬ (p : ℤ) ∣ n) :
    ((p : ℤ) ^ (2 * a + t + vParam p a t k + 1)) ∣
      (Polynomial.derivative^[3] (goodmanPoly p a t k)).eval n := by
  have hat1 : 1 ≤ a + t := by omega
  have he₃_ge := three_le_e2_of_pos hp hp_odd hk_pos hk_dvd hat1
  have haux := (goodmanPoly_deriv_two_three_aux (t := t) hp hk_pos hk_dvd n hn).2 he₃_ge
  have hle : 2 * a + t + vParam p a t k + 1 ≤ 2 * a + 2 * t := by omega
  have hdvd_main := dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (pow_dvd_pow (p : ℤ) hle)
    (-6 * ((p - 1 : ℕ) : ℤ) ^ 2)) (n ^ ((k - p ^ a * (p - 1)) * p ^ t - 3))
  simpa [add_sub_cancel] using dvd_add hdvd_main haux

/-- **Lemma 4 (Bundled Valuation Summary)**: Combines the general lower bound for all $m \ge 1$
and the sharp valuation/divisibility results for $m = 1, 2, 3$. -/
theorem lemma4_deriv_valuation {p a t k : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hk_pos : 0 < k) (hk_dvd : p ^ (2 * a + 1) ∣ k) (n : ℤ) (hn : ¬ (p : ℤ) ∣ n) :
    (∀ m : ℕ, 1 ≤ m → ((p : ℤ) ^ (2 * a + t + vParam p a t k)) ∣
      (Polynomial.derivative^[m] (goodmanPoly p a t k)).eval n) ∧
    (((p : ℤ) ^ (2 * a + t + 1 + vParam p a t k)) ∣
      (goodmanPoly p a t k).derivative.eval n) ∧
    (vParam p a t k < t →
      padicValInt p ((goodmanPoly p a t k).derivative.eval n) =
        2 * a + t + 1 + vParam p a t k) ∧
    (vParam p a t k = t →
      padicValInt p ((Polynomial.derivative^[2] (goodmanPoly p a t k)).eval n) = 2 * a + 2 * t) ∧
    (vParam p a t k < t →
      ((p : ℤ) ^ (2 * a + t + vParam p a t k + 1)) ∣
        (Polynomial.derivative^[2] (goodmanPoly p a t k)).eval n) ∧
    (vParam p a t k = t → p ≠ 3 →
      padicValInt p ((Polynomial.derivative^[3] (goodmanPoly p a t k)).eval n) = 2 * a + 2 * t) ∧
    (vParam p a t k = t → p = 3 →
      ((p : ℤ) ^ (2 * a + 2 * t + 1)) ∣
        (Polynomial.derivative^[3] (goodmanPoly p a t k)).eval n) ∧
    (vParam p a t k < t →
      ((p : ℤ) ^ (2 * a + t + vParam p a t k + 1)) ∣
        (Polynomial.derivative^[3] (goodmanPoly p a t k)).eval n) := by
  refine ⟨fun m hm ↦ lemma4_deriv_pow_dvd hp hp_odd hk_pos hk_dvd hm n hn,
    lemma4_deriv1_pow_dvd hp hk_pos hk_dvd n hn,
    fun hlt ↦ lemma4_deriv1_padicValInt_of_lt hp hp_odd hk_pos hk_dvd hlt n hn,
    fun heq ↦ lemma4_deriv2_padicValInt_of_eq hp hp_odd hk_pos hk_dvd heq n hn,
    fun hlt ↦ lemma4_deriv2_pow_dvd_of_lt hp hp_odd hk_pos hk_dvd hlt n hn,
    fun heq hp3 ↦ lemma4_deriv3_padicValInt_of_eq_ne_three hp hp_odd hp3 hk_pos hk_dvd heq n hn,
    fun heq hp3 ↦ lemma4_deriv3_pow_dvd_of_eq_three hp hp3 hk_pos hk_dvd heq n hn,
    fun hlt ↦ lemma4_deriv3_pow_dvd_of_lt hp hp_odd hk_pos hk_dvd hlt n hn⟩

end Papers.arxiv_2305_05522

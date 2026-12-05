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

import Papers.arxiv_2305_05522.PolynomialValuations
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Taylor Expansions and Hensel Lifting (`arXiv:2305.05522`)

First-order $p$-adic Taylor expansions (Corollary 3) and high-derivative root counting and unique
Hensel lifting (Lemma 5) for Samuel Goodman, *"On Power Sums and the Kummer Congruences"*
(`arXiv:2305.05522`).

## Main declarations

* `Papers.arxiv_2305_05522.corollary3_taylor`,
  `Papers.arxiv_2305_05522.corollary3_taylor_of_lt`:
  first-order $p$-adic Taylor expansions for `goodmanPoly p a t k` around integers coprime to $p$.
* `Papers.arxiv_2305_05522.lemma5_exists_unique_mod_pow`,
  `Papers.arxiv_2305_05522.lemma5_card_high_deriv`:
  unique Hensel lifting and counting of residues $u \pmod{p^{a+1}}$ with
  $v_p(f'(u)) \ge 2a + 2t + s + 1$ when $v = t$.

## Source correspondence

* `main.tex`:
  - Section "The proof of the congruences", Corollary 3: `corollary3_taylor`,
    `corollary3_taylor_of_lt`.
  - Section "The proof of the congruences", Lemma 5: `lemma5_exists_unique_mod_pow`,
    `lemma5_card_high_deriv`.
-/

public section

open Finset Nat Polynomial

namespace Papers.arxiv_2305_05522

/-! ### Taylor Expansion and Factorial Remainder Helpers -/

/-- Second-order Taylor remainder identity for any polynomial $g \in \mathbb{Z}[X]$:
$g(s + h) - (g(s) + g'(s) h) = \sum_{i < \deg g} (D_{i+2} g)(s) h^{i+2}$. -/
private lemma polynomial_taylor_second_order (g : Polynomial ℤ) (s h : ℤ) :
    g.eval (s + h) - (g.eval s + g.derivative.eval s * h) =
      ∑ i ∈ Finset.range g.natDegree, (hasseDeriv (i + 2) g).eval s * h ^ (i + 2) := by
  have hdeg : (taylor s g).natDegree < g.natDegree + 2 := by rw [natDegree_taylor]; omega
  have heval := (taylor s g).eval_eq_sum_range' hdeg h
  rw [taylor_eval, add_comm h s, Finset.sum_range_succ', Finset.sum_range_succ',
    taylor_coeff_zero, taylor_coeff_one, pow_zero, mul_one, pow_one] at heval
  have hsum :
      (∑ x ∈ Finset.range g.natDegree, (taylor s g).coeff (x + 2) * h ^ (x + 2)) =
      ∑ i ∈ Finset.range g.natDegree, (hasseDeriv (i + 2) g).eval s * h ^ (i + 2) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [taylor_coeff]
  linarith

/-- Divisibility transfer from $(g^{(n)})(s)$ to $(D_n g)(s) \cdot (p^m x)^n$. -/
private lemma pow_dvd_hasseDeriv_mul_pow {p m n A C : ℕ} (hp : p.Prime)
    (g : Polynomial ℤ) (s x : ℤ)
    (hderiv : ((p : ℤ) ^ A) ∣ (Polynomial.derivative^[n] g).eval s)
    (hv_le : padicValNat p (n !) ≤ m * n)
    (hC : C ≤ A + (m * n - padicValNat p (n !))) :
    ((p : ℤ) ^ C) ∣ (hasseDeriv n g).eval s * ((p : ℤ) ^ m * x) ^ n := by
  have : Fact p.Prime := ⟨hp⟩
  set v := padicValNat p (n !)
  have hfact_ne : n ! ≠ 0 := Nat.factorial_ne_zero n
  have hv_dvd : p ^ v ∣ n ! := by
    dsimp only [v]; rw [Nat.padicValNat_def]; exact pow_multiplicity_dvd p (n !)
  set q : ℕ := (n !) / p ^ v
  have hdecomp : p ^ v * q = n ! := Nat.mul_div_cancel' hv_dvd
  have hq_cop : q.Coprime p := by
    dsimp only [v, q]; rw [Nat.padicValNat_def, ← Nat.factorization_def (n !) hp]
    exact (Nat.coprime_ordCompl hp hfact_ne).symm
  have hhasse : (n ! : ℤ) * (hasseDeriv n g).eval s = (Polynomial.derivative^[n] g).eval s := by
    simpa [smul_eq_mul] using
      congrArg (eval s) (congrFun (factorial_smul_hasseDeriv (R := ℤ) n) g)
  have hmul_eq : (q : ℤ) * ((hasseDeriv n g).eval s * ((p : ℤ) ^ m * x) ^ n) =
      (Polynomial.derivative^[n] g).eval s * (p : ℤ) ^ (m * n - v) * x ^ n := by
    have hfact_z : (n ! : ℤ) = (p : ℤ) ^ v * (q : ℤ) := by exact_mod_cast hdecomp.symm
    have hpow_mn : (p : ℤ) ^ (m * n) = (p : ℤ) ^ v * (p : ℤ) ^ (m * n - v) := by
      rw [← pow_add, Nat.add_sub_of_le hv_le]
    rw [mul_pow, ← pow_mul, hpow_mn]
    calc (q : ℤ) * ((hasseDeriv n g).eval s * ((p : ℤ) ^ v * (p : ℤ) ^ (m * n - v) * x ^ n))
        = ((p : ℤ) ^ v * (q : ℤ) * (hasseDeriv n g).eval s) *
            (p : ℤ) ^ (m * n - v) * x ^ n := by ring
      _ = (Polynomial.derivative^[n] g).eval s * (p : ℤ) ^ (m * n - v) * x ^ n := by
            rw [← hfact_z, hhasse]
  have hdvd_prod : ((p : ℤ) ^ C) ∣
      (q : ℤ) * ((hasseDeriv n g).eval s * ((p : ℤ) ^ m * x) ^ n) := by
    rw [hmul_eq]
    exact dvd_trans (pow_dvd_pow (p : ℤ) hC)
      (dvd_mul_of_dvd_left (by rw [pow_add]; exact mul_dvd_mul hderiv dvd_rfl) _)
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hnq : ¬ (p : ℤ) ∣ (q : ℤ) := by
    rw [Int.natCast_dvd]; exact hp.coprime_iff_not_dvd.mp hq_cop.symm
  exact (hp_int.coprime_iff_not_dvd.mpr hnq).pow_left.dvd_of_dvd_mul_left hdvd_prod

/-- Factorial valuation arithmetic bound for Taylor remainder exponents. -/
private lemma factorial_padicVal_sub_le (p m n d r : ℕ) (hp : p.Prime) (hp_odd : Odd p)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hd : d ≤ n) (hdr : d + r ≤ n - padicValNat p (n !)) :
    padicValNat p (n !) ≤ m * n ∧ d * m + r ≤ m * n - padicValNat p (n !) := by
  have hv_lt := two_mul_padicValNat_factorial_add_one_le hp hp_odd hn
  have hv_le : padicValNat p (n !) ≤ m * n := le_trans (by omega) (Nat.le_mul_of_pos_left n hm)
  refine ⟨hv_le, ?_⟩
  have hmn : m * n = (m - 1) * n + n := by
    cases m with
    | zero => omega
    | succ m' => simp [Nat.succ_mul, add_comm]
  have hge : d * (m - 1) ≤ (m - 1) * n := by
    rw [mul_comm]; exact Nat.mul_le_mul_left (m - 1) hd
  have hdm : d * m = d * (m - 1) + d := by
    calc d * m = d * ((m - 1) + 1) := by rw [Nat.sub_add_cancel hm]
      _ = d * (m - 1) + d := by ring
  calc d * m + r = d * (m - 1) + (d + r) := by rw [hdm, add_assoc]
    _ ≤ (m - 1) * n + (n - padicValNat p (n !)) := Nat.add_le_add hge hdr
    _ = (m - 1) * n + n - padicValNat p (n !) := (Nat.add_sub_assoc (by omega) _).symm
    _ = m * n - padicValNat p (n !) := by rw [← hmn]

/-- For an odd prime $p$ and $n \ge 2$, $2 \le n - v_p(n!)$. -/
private lemma two_le_sub_padicValNat_factorial {p n : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hn : 2 ≤ n) :
    2 ≤ n - padicValNat p (n !) := by
  have hp3 : 3 ≤ p := by obtain ⟨q, rfl⟩ := hp_odd; have := hp.two_le; omega
  have : Fact p.Prime := ⟨hp⟩
  rcases eq_or_ne n 2 with rfl | hn2
  · have hv2 : padicValNat p (2 !) = 0 := by
      rw [Nat.factorial_two, Nat.padicValNat_def]
      exact multiplicity_eq_zero_of_not_dvd fun hd ↦ by
        have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega
    omega
  · have := two_mul_padicValNat_factorial_add_one_le hp hp_odd (by omega : 1 ≤ n)
    omega

/-! ### Corollary 3: First-Order $p$-adic Taylor Expansions -/

/-- **Corollary 3 (General Congruence)**: For any odd prime $p$, nonnegative integers $a, t$,
positive integer $k$ with $p^{2a+1} \mid k$, $m \ge 1$, and integers $s, x$ with $p \nmid s$,
$$f(s + p^m x) \equiv f(s) + f'(s) p^m x \pmod{p^{2a + t + v + 2m}}.$$ -/
theorem corollary3_taylor {p a t k m : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hk_pos : 0 < k) (hk_dvd : p ^ (2 * a + 1) ∣ k) (hm : 1 ≤ m)
    (s x : ℤ) (hs : ¬ (p : ℤ) ∣ s) :
    ((p : ℤ) ^ (2 * a + t + vParam p a t k + 2 * m)) ∣
      (goodmanPoly p a t k).eval (s + (p : ℤ) ^ m * x) -
        ((goodmanPoly p a t k).eval s +
          (goodmanPoly p a t k).derivative.eval s * ((p : ℤ) ^ m * x)) := by
  rw [polynomial_taylor_second_order]
  refine Finset.dvd_sum fun i _ ↦ ?_
  set n : ℕ := i + 2
  have hderiv := lemma4_deriv_pow_dvd (t := t) hp hp_odd hk_pos hk_dvd (by omega : 1 ≤ n) s hs
  have hsub := two_le_sub_padicValNat_factorial hp hp_odd (by omega : 2 ≤ n)
  obtain ⟨hv_le, hC⟩ := factorial_padicVal_sub_le p m n 2 0 hp hp_odd hm (by omega)
    (by omega) (by omega)
  exact pow_dvd_hasseDeriv_mul_pow hp (goodmanPoly p a t k) s x hderiv hv_le (by omega)

/-- **Corollary 3 (Stronger Congruence when $v < t$)**: Under the hypotheses of Corollary 3,
if $v < t$ then
$$f(s + p^m x) \equiv f(s) + f'(s) p^m x \pmod{p^{2a + t + v + 2m + 1}}.$$ -/
theorem corollary3_taylor_of_lt {p a t k m : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hk_pos : 0 < k) (hk_dvd : p ^ (2 * a + 1) ∣ k) (hm : 1 ≤ m)
    (hvt : vParam p a t k < t) (s x : ℤ) (hs : ¬ (p : ℤ) ∣ s) :
    ((p : ℤ) ^ (2 * a + t + vParam p a t k + 2 * m + 1)) ∣
      (goodmanPoly p a t k).eval (s + (p : ℤ) ^ m * x) -
        ((goodmanPoly p a t k).eval s +
          (goodmanPoly p a t k).derivative.eval s * ((p : ℤ) ^ m * x)) := by
  rw [polynomial_taylor_second_order]
  refine Finset.dvd_sum fun i _ ↦ ?_
  set n : ℕ := i + 2
  rcases eq_or_ne n 2 with hn2 | hn2
  · rw [hn2]
    have hderiv := lemma4_deriv2_pow_dvd_of_lt hp hp_odd hk_pos hk_dvd hvt s hs
    have hsub := two_le_sub_padicValNat_factorial hp hp_odd le_rfl
    exact pow_dvd_hasseDeriv_mul_pow hp (goodmanPoly p a t k) s x hderiv (by omega) (by omega)
  rcases eq_or_ne n 3 with hn3 | hn3
  · rw [hn3]
    have hderiv := lemma4_deriv3_pow_dvd_of_lt hp hp_odd hk_pos hk_dvd hvt s hs
    have hsub := two_le_sub_padicValNat_factorial hp hp_odd (by decide : 2 ≤ 3)
    exact pow_dvd_hasseDeriv_mul_pow hp (goodmanPoly p a t k) s x hderiv (by omega) (by omega)
  · have hderiv := lemma4_deriv_pow_dvd (t := t) hp hp_odd hk_pos hk_dvd (by omega : 1 ≤ n) s hs
    have hv_lt := two_mul_padicValNat_factorial_add_one_le hp hp_odd (by omega : 1 ≤ n)
    obtain ⟨hv_le, hC⟩ := factorial_padicVal_sub_le p m n 2 1 hp hp_odd hm (by omega)
      (by omega) (by omega)
    exact pow_dvd_hasseDeriv_mul_pow hp (goodmanPoly p a t k) s x hderiv hv_le (by omega)

/-! ### Lemma 5: High-Derivative Root Counting and Unique Lifting -/

/-- First-order Taylor remainder identity for any polynomial $g \in \mathbb{Z}[X]$. -/
private lemma polynomial_taylor_first_order (g : Polynomial ℤ) (s h : ℤ) :
    g.eval (s + h) - g.eval s =
      ∑ i ∈ Finset.range g.natDegree, (hasseDeriv (i + 1) g).eval s * h ^ (i + 1) := by
  have hdeg : (taylor s g).natDegree < g.natDegree + 1 := by rw [natDegree_taylor]; omega
  have heval := (taylor s g).eval_eq_sum_range' hdeg h
  rw [taylor_eval, add_comm h s, Finset.sum_range_succ',
    taylor_coeff_zero, pow_zero, mul_one] at heval
  have hsum :
      (∑ x ∈ Finset.range g.natDegree, (taylor s g).coeff (x + 1) * h ^ (x + 1)) =
      ∑ i ∈ Finset.range g.natDegree, (hasseDeriv (i + 1) g).eval s * h ^ (i + 1) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [taylor_coeff]
  linarith

/-- Helper for Lemma 4 lower bound when $v = t$. -/
private lemma lemma4_deriv_pow_dvd_of_eq {p a t k m : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hk_pos : 0 < k) (hk_dvd : p ^ (2 * a + 1) ∣ k) (hvt : vParam p a t k = t)
    (hm : 1 ≤ m) (n : ℤ) (hn : ¬ (p : ℤ) ∣ n) :
    ((p : ℤ) ^ (2 * a + 2 * t)) ∣
      (Polynomial.derivative^[m] (goodmanPoly p a t k)).eval n := by
  have h := lemma4_deriv_pow_dvd (t := t) hp hp_odd hk_pos hk_dvd hm n hn
  rwa [hvt, show 2 * a + t + t = 2 * a + 2 * t by omega] at h

/-- Congruence of $f'(u)$ modulo $p^{2a + 2t + s + 1}$ for $u$ modulo $p^{s+1}$ when $v = t$. -/
private lemma deriv_goodmanPoly_modEq_of_modEq {p a t k s : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hk_pos : 0 < k) (hk_dvd : p ^ (2 * a + 1) ∣ k) (hvt : vParam p a t k = t)
    {u₁ u₂ : ℤ} (hu₁ : ¬ (p : ℤ) ∣ u₁) (hmod : ((p : ℤ) ^ (s + 1)) ∣ u₂ - u₁) :
    ((p : ℤ) ^ (2 * a + 2 * t + s + 1)) ∣
      (goodmanPoly p a t k).derivative.eval u₂ -
        (goodmanPoly p a t k).derivative.eval u₁ := by
  obtain ⟨x, hx⟩ := hmod
  have hu₂ : u₂ = u₁ + (p : ℤ) ^ (s + 1) * x := by linarith
  rw [hu₂, polynomial_taylor_first_order]
  refine Finset.dvd_sum fun i _ ↦ ?_
  set n : ℕ := i + 1
  have hderiv : ((p : ℤ) ^ (2 * a + 2 * t)) ∣
      (Polynomial.derivative^[n] (goodmanPoly p a t k).derivative).eval u₁ := by
    rw [← Function.iterate_succ_apply]
    exact lemma4_deriv_pow_dvd_of_eq hp hp_odd hk_pos hk_dvd hvt (by omega) u₁ hu₁
  have hv_lt := two_mul_padicValNat_factorial_add_one_le hp hp_odd (by omega : 1 ≤ n)
  obtain ⟨hv_le, hC⟩ := factorial_padicVal_sub_le p (s + 1) n 1 0 hp hp_odd
    (by omega) (by omega) (by omega) (by omega)
  exact pow_dvd_hasseDeriv_mul_pow hp (goodmanPoly p a t k).derivative u₁ x hderiv hv_le
    (by omega)

/-- First-order Taylor expansion of $f'$ at $u' + p^s x$ modulo $p^{2a + 2t + s + 1}$
for $s \ge 1$. -/
private lemma deriv_goodmanPoly_taylor_of_pos {p a t k s : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hk_pos : 0 < k) (hk_dvd : p ^ (2 * a + 1) ∣ k) (hvt : vParam p a t k = t)
    (hs : 1 ≤ s) (u' x : ℤ) (hu' : ¬ (p : ℤ) ∣ u') :
    ((p : ℤ) ^ (2 * a + 2 * t + s + 1)) ∣
      (goodmanPoly p a t k).derivative.eval (u' + (p : ℤ) ^ s * x) -
        ((goodmanPoly p a t k).derivative.eval u' +
          (Polynomial.derivative^[2] (goodmanPoly p a t k)).eval u' * ((p : ℤ) ^ s * x)) := by
  have h2eq : (goodmanPoly p a t k).derivative.derivative.eval u' =
      (Polynomial.derivative^[2] (goodmanPoly p a t k)).eval u' := rfl
  rw [← h2eq, polynomial_taylor_second_order]
  refine Finset.dvd_sum fun i _ ↦ ?_
  set n : ℕ := i + 2
  have hderiv : ((p : ℤ) ^ (2 * a + 2 * t)) ∣
      (Polynomial.derivative^[n] (goodmanPoly p a t k).derivative).eval u' := by
    rw [← Function.iterate_succ_apply]
    exact lemma4_deriv_pow_dvd_of_eq hp hp_odd hk_pos hk_dvd hvt (by omega) u' hu'
  have hsub := two_le_sub_padicValNat_factorial hp hp_odd (by omega : 2 ≤ n)
  obtain ⟨hv_le, hC⟩ := factorial_padicVal_sub_le p s n 1 1 hp hp_odd hs
    (by omega) (by omega) (by omega)
  exact pow_dvd_hasseDeriv_mul_pow hp (goodmanPoly p a t k).derivative u' x hderiv hv_le
    (by omega)

/-- Nonvanishing of $f''(u)$ at every nonzero integer $u$. -/
private lemma deriv2_goodmanPoly_ne_zero {p a t k : ℕ} (hp : p.Prime)
    (hk_pos : 0 < k) (hk_dvd : p ^ (2 * a + 1) ∣ k) (u : ℤ) (hu : u ≠ 0) :
    (Polynomial.derivative^[2] (goodmanPoly p a t k)).eval u ≠ 0 := by
  rw [goodmanPoly_iterate_derivative_eval]
  set D := p ^ a * (p - 1)
  set e₁ := (k + D) * p ^ t
  set e₂ := (k - D) * p ^ t
  have hDk : D < k := pow_mul_pred_lt_of_pow_dvd hp hk_pos hk_dvd
  have hp2 := hp.two_le
  have he₁ : 2 ≤ e₁ := by
    have h1 : 1 ≤ p ^ t := Nat.one_le_pow t p hp.pos
    have h2 : 2 ≤ k + D := by
      have : 1 ≤ D := Nat.mul_pos (pow_pos hp.pos a) (by omega); omega
    exact le_trans h2 (Nat.le_mul_of_pos_right _ h1)
  have hdesc1_pos : (0 : ℤ) < (Nat.descFactorial e₁ 2 : ℤ) := by
    exact_mod_cast Nat.descFactorial_pos.mpr he₁
  rcases lt_or_ge e₂ 2 with he₂ | he₂
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr he₂, Nat.cast_zero, zero_mul, add_zero]
    exact mul_ne_zero hdesc1_pos.ne' (pow_ne_zero _ hu)
  · have he₁₂ : e₁ - 2 = (e₂ - 2) + 2 * (p ^ (a + t) * (p - 1)) := by
      have h1 : p ^ a * (p - 1) ≤ k := hDk.le
      dsimp only [e₁, e₂, D] at he₁ he₂ ⊢
      zify [he₁, he₂, h1, hp.pos]
      rw [pow_add]
      ring
    set m := p ^ (a + t) * (p - 1)
    have hrew : (Nat.descFactorial e₁ 2 : ℤ) * u ^ (e₁ - 2) +
          (Nat.descFactorial e₂ 2 : ℤ) * u ^ (e₂ - 2) =
        u ^ (e₂ - 2) * ((Nat.descFactorial e₁ 2 : ℤ) * (u ^ m) ^ 2 +
          (Nat.descFactorial e₂ 2 : ℤ)) := by
      rw [he₁₂, pow_add, mul_comm 2 m, pow_mul]; ring
    rw [hrew]
    have hmul_pos : (0 : ℤ) < (Nat.descFactorial e₁ 2 : ℤ) * (u ^ m) ^ 2 :=
      mul_pos hdesc1_pos (sq_pos_of_ne_zero (pow_ne_zero m hu))
    have hdesc2_nn : (0 : ℤ) ≤ (Nat.descFactorial e₂ 2 : ℤ) := Nat.cast_nonneg _
    exact mul_ne_zero (pow_ne_zero _ hu) (by linarith)

/-- Single-step Hensel lift from level $s$ to $s + 1$ ($s \ge 1$) when $v = t$. -/
private lemma lemma5_step_lift {p a t k s : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hk_pos : 0 < k) (hk_dvd : p ^ (2 * a + 1) ∣ k) (hvt : vParam p a t k = t)
    (hs : 1 ≤ s) (u' : ℤ) (hu'_ndvd : ¬ (p : ℤ) ∣ u')
    (hu'_dvd : ((p : ℤ) ^ (2 * a + 2 * t + s)) ∣
      (goodmanPoly p a t k).derivative.eval u') :
    ∃! x ∈ Finset.range p,
      ((p : ℤ) ^ (2 * a + 2 * t + s + 1)) ∣
        (goodmanPoly p a t k).derivative.eval (u' + (p : ℤ) ^ s * (x : ℤ)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hu'_ne : u' ≠ 0 := fun h ↦ hu'_ndvd (h ▸ dvd_zero _)
  have hne2 := deriv2_goodmanPoly_ne_zero (a := a) (t := t) hp hk_pos hk_dvd u' hu'_ne
  have hval2 := lemma4_deriv2_padicValInt_of_eq hp hp_odd hk_pos hk_dvd hvt u' hu'_ndvd
  obtain ⟨B, hB⟩ : ((p : ℤ) ^ (2 * a + 2 * t)) ∣
      (Polynomial.derivative^[2] (goodmanPoly p a t k)).eval u' := by
    rw [← hval2]; exact padicValInt_dvd _
  have hB_ndvd : ¬ (p : ℤ) ∣ B := fun ⟨q, hq⟩ ↦ by
    have hd : ((p : ℤ) ^ (2 * a + 2 * t + 1)) ∣
        (Polynomial.derivative^[2] (goodmanPoly p a t k)).eval u' :=
      ⟨q, by rw [hB, hq, _root_.pow_succ]; ring⟩
    have hle := (padicValInt_dvd_iff (2 * a + 2 * t + 1) _).mp hd |>.resolve_left hne2
    omega
  obtain ⟨A, hA⟩ := hu'_dvd
  set E := 2 * a + 2 * t + s
  have hpE_ne : ((p : ℤ) ^ E) ≠ 0 := pow_ne_zero E (Int.natCast_ne_zero.mpr hp.ne_zero)
  have hiff : ∀ x : ℤ,
      ((p : ℤ) ^ (E + 1)) ∣ (goodmanPoly p a t k).derivative.eval (u' + (p : ℤ) ^ s * x) ↔
        ((x : ZMod p) = -(A : ZMod p) / (B : ZMod p)) := by
    intro x
    have htay := deriv_goodmanPoly_taylor_of_pos hp hp_odd hk_pos hk_dvd hvt hs u' x hu'_ndvd
    have hlin : (goodmanPoly p a t k).derivative.eval u' +
          (Polynomial.derivative^[2] (goodmanPoly p a t k)).eval u' * ((p : ℤ) ^ s * x) =
        (p : ℤ) ^ E * (A + B * x) := by
      rw [hA, hB]; dsimp only [E]
      rw [show 2 * a + 2 * t + s = (2 * a + 2 * t) + s by omega, pow_add]; ring
    have hdvd_iff :
        ((p : ℤ) ^ (E + 1)) ∣ (goodmanPoly p a t k).derivative.eval (u' + (p : ℤ) ^ s * x) ↔
          (p : ℤ) ∣ A + B * x := by
      constructor
      · intro h
        have h1 := _root_.dvd_sub h htay
        rw [sub_sub_cancel, hlin, _root_.pow_succ] at h1
        exact (mul_dvd_mul_iff_left hpE_ne).mp h1
      · intro h
        have h1 : ((p : ℤ) ^ (E + 1)) ∣ (p : ℤ) ^ E * (A + B * x) := by
          rw [_root_.pow_succ]; exact mul_dvd_mul_left _ h
        rw [← hlin] at h1
        have h2 := dvd_add htay h1
        rwa [sub_add_cancel] at h2
    rw [hdvd_iff, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_mul]
    have hB0 : (B : ZMod p) ≠ 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd B p).not.mpr hB_ndvd
    exact ⟨fun h0 ↦ eq_div_of_mul_eq hB0 (by linear_combination h0),
      fun hx ↦ by rw [hx, mul_div_cancel₀ _ hB0, add_neg_cancel]⟩
  set z₀ : ZMod p := -(A : ZMod p) / (B : ZMod p)
  refine ⟨z₀.val, ⟨Finset.mem_range.mpr (ZMod.val_lt z₀), by rw [hiff]; simp [z₀]⟩, ?_⟩
  rintro y ⟨hy_range, hy_dvd⟩
  rw [Finset.mem_range] at hy_range
  rw [hiff, Int.cast_natCast] at hy_dvd
  have hval : ((y : ℕ) : ZMod p).val = z₀.val := congrArg ZMod.val hy_dvd
  rwa [ZMod.val_natCast_of_lt hy_range] at hval

/-- Helper for `(z - 1) % P + 1 ≡ z [MOD p]` when `p ∣ P` and `1 ≤ z`. -/
private lemma pred_mod_add_one_modEq_self {p P z : ℕ} (hpP : p ∣ P) (hz : 1 ≤ z) :
    (z - 1) % P + 1 ≡ z [MOD p] := by
  have h1 := ((Nat.mod_modEq (z - 1) P).of_dvd hpP).add_right 1
  rwa [Nat.sub_add_cancel hz] at h1

/-- Helper for `(z - 1) % P + 1 ≡ u₀ [MOD p]` when `p ∣ P` and `(z - 1) % p + 1 = u₀`. -/
private lemma pred_mod_add_one_modEq {p P z u₀ : ℕ}
    (hpP : p ∣ P) (hu₀ : (z - 1) % p + 1 = u₀) :
    (z - 1) % P + 1 ≡ u₀ [MOD p] := by
  obtain ⟨q, hq⟩ := hpP
  have h1 : ((P : ℤ) * ((z - 1) / P : ℕ) + ((z - 1) % P : ℕ)) = ((z - 1 : ℕ) : ℤ) := by
    exact_mod_cast Nat.div_add_mod (z - 1) P
  have h2 : ((p : ℤ) * ((z - 1) / p : ℕ) + ((z - 1) % p : ℕ)) = ((z - 1 : ℕ) : ℤ) := by
    exact_mod_cast Nat.div_add_mod (z - 1) p
  rw [Nat.modEq_iff_dvd]
  refine ⟨(q : ℤ) * ((z - 1) / P : ℕ) - ((z - 1) / p : ℕ), ?_⟩
  have hu0_z : (u₀ : ℤ) = ((z - 1) % p : ℕ) + 1 := by exact_mod_cast hu₀.symm
  have hP_z : (P : ℤ) = (p : ℤ) * (q : ℤ) := by exact_mod_cast hq
  rw [hu0_z, Nat.cast_add, Nat.cast_one]
  linear_combination -h1 + h2 + (((z - 1) / P : ℕ) : ℤ) * hP_z

/-- Non-divisibility transfer across `Nat.ModEq`. -/
private lemma not_dvd_of_modEq {p a b : ℕ} (h : a ≡ b [MOD p]) (hb : ¬ p ∣ b) : ¬ p ∣ a :=
  fun ha ↦ hb ((h.dvd_iff (dvd_refl p)).mp ha)

/-- **Lemma 5 (Unique Lifting Modulo $p^{s+1}$)**: Suppose $v = t$. For every $s \in \mathbb{N}$
and every $u_0 \in \mathbb{N}$ coprime to $p$, there exists a unique $u \in \{1, \dots, p^{s+1}\}$
such that $u \equiv u_0 \pmod p$ and $p^{2a + 2t + s + 1} \mid f'(u)$. -/
theorem lemma5_exists_unique_mod_pow {p a t k : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hk_pos : 0 < k) (hk_dvd : p ^ (2 * a + 1) ∣ k) (hvt : vParam p a t k = t)
    (s : ℕ) (u₀ : ℕ) (hu₀ : ¬ p ∣ u₀) :
    ∃! u ∈ Finset.Icc 1 (p ^ (s + 1)),
      u ≡ u₀ [MOD p] ∧
      ((p : ℤ) ^ (2 * a + 2 * t + s + 1)) ∣
        (goodmanPoly p a t k).derivative.eval (u : ℤ) := by
  have hu₀_pos : 1 ≤ u₀ := Nat.pos_of_ne_zero fun h ↦ hu₀ (h ▸ dvd_zero p)
  induction s with
  | zero =>
    set u := (u₀ - 1) % p + 1
    have hu_lt : (u₀ - 1) % p < p := Nat.mod_lt _ hp.pos
    have hu_mem : u ∈ Finset.Icc 1 (p ^ (0 + 1)) := by
      rw [zero_add, pow_one, Finset.mem_Icc]; exact ⟨by omega, by omega⟩
    have hu_mod : u ≡ u₀ [MOD p] := pred_mod_add_one_modEq_self (dvd_refl p) hu₀_pos
    have hu_ndvd : ¬ (p : ℤ) ∣ (u : ℤ) := by
      rw [Int.natCast_dvd]; exact not_dvd_of_modEq hu_mod hu₀
    have hu_dvd : ((p : ℤ) ^ (2 * a + 2 * t + 0 + 1)) ∣
        (goodmanPoly p a t k).derivative.eval (u : ℤ) := by
      have h1 := lemma4_deriv1_pow_dvd (t := t) hp hk_pos hk_dvd (u : ℤ) hu_ndvd
      rwa [hvt, show 2 * a + t + 1 + t = 2 * a + 2 * t + 0 + 1 by omega] at h1
    refine ⟨u, ⟨hu_mem, hu_mod, hu_dvd⟩, ?_⟩
    rintro w ⟨hw_mem, hw_mod, _⟩
    rw [zero_add, pow_one, Finset.mem_Icc] at hw_mem
    have hwu : w ≡ u [MOD p] := hw_mod.trans hu_mod.symm
    have hsub : w - 1 ≡ u - 1 [MOD p] := by
      have : NeZero p := ⟨hp.ne_zero⟩
      rw [← ZMod.natCast_eq_natCast_iff] at hwu ⊢
      rw [Nat.cast_sub hw_mem.1, Nat.cast_sub (by omega : 1 ≤ u), hwu]
    have heq1 := Nat.ModEq.eq_of_lt_of_lt hsub (by omega) (by omega)
    omega
  | succ s ih =>
    obtain ⟨u', ⟨hu'_mem, hu'_mod, hu'_dvd⟩, hu'_uniq⟩ := ih
    rw [Finset.mem_Icc] at hu'_mem
    have hu'_ndvd : ¬ (p : ℤ) ∣ (u' : ℤ) := by
      rw [Int.natCast_dvd]; exact not_dvd_of_modEq hu'_mod hu₀
    obtain ⟨x, ⟨hx_range, hx_dvd⟩, hx_uniq⟩ :=
      lemma5_step_lift hp hp_odd hk_pos hk_dvd hvt (Nat.succ_pos s) (u' : ℤ) hu'_ndvd hu'_dvd
    rw [Finset.mem_range] at hx_range
    set u := u' + p ^ (s + 1) * x
    have hu_mem : u ∈ Finset.Icc 1 (p ^ (s + 1 + 1)) := by
      rw [Finset.mem_Icc]
      have h1 : p ^ (s + 1) * x ≤ p ^ (s + 1) * (p - 1) := Nat.mul_le_mul_left _ (by omega)
      have h2 : p ^ (s + 1) + p ^ (s + 1) * (p - 1) = p ^ (s + 1 + 1) := by
        rw [pow_succ]; zify [hp.pos]; ring
      exact ⟨by omega, by omega⟩
    have hu_mod : u ≡ u₀ [MOD p] :=
      (Nat.modEq_iff_dvd.mpr ⟨-(x : ℤ) * (p : ℤ) ^ s, by
        dsimp only [u]; push_cast; rw [_root_.pow_succ' (p : ℤ) s]; ring⟩).trans hu'_mod
    have hu_dvd : ((p : ℤ) ^ (2 * a + 2 * t + (s + 1) + 1)) ∣
        (goodmanPoly p a t k).derivative.eval (u : ℤ) := by
      have hcast : ((u' : ℤ) + (p : ℤ) ^ (s + 1) * (x : ℤ)) = (u : ℤ) := by
        dsimp only [u]; push_cast; rfl
      rwa [← hcast]
    refine ⟨u, ⟨hu_mem, hu_mod, hu_dvd⟩, ?_⟩
    rintro w ⟨hw_mem, hw_mod, hw_dvd⟩
    rw [Finset.mem_Icc] at hw_mem
    set P := p ^ (s + 1)
    have hP_pos : 0 < P := pow_pos hp.pos (s + 1)
    set w' := (w - 1) % P + 1
    set y := (w - 1) / P
    have hw_eq : w = w' + P * y := by
      have hdiv := Nat.div_add_mod (w - 1) P
      have hw1 : 1 ≤ w := hw_mem.1
      dsimp only [w', y]; omega
    have hw'_mem : w' ∈ Finset.Icc 1 P :=
      Finset.mem_Icc.mpr ⟨by omega, Nat.lt_of_lt_of_le (Nat.mod_lt _ hP_pos) le_rfl⟩
    have hy_lt : y < p := by
      have hmul : P * y ≤ w - 1 := Nat.mul_div_le (w - 1) P
      have hp_eq : P * p = p ^ (s + 1 + 1) := (pow_succ p (s + 1)).symm
      have hmul_lt : P * y < P * p := by
        rw [hp_eq]; exact lt_of_le_of_lt hmul (by omega)
      exact (Nat.mul_lt_mul_left hP_pos).mp hmul_lt
    have hw'_le : w' ≤ w := hw_eq ▸ Nat.le_add_right w' (P * y)
    have hsub_w : (w : ℤ) - (w' : ℤ) = (P : ℤ) * (y : ℤ) := by
      have hsub_nat : w - w' = P * y := by omega
      rw [← Int.ofNat_sub hw'_le]
      exact_mod_cast hsub_nat
    have hw'_mod : w' ≡ u₀ [MOD p] :=
      (Nat.modEq_iff_dvd.mpr ⟨(p : ℤ) ^ s * (y : ℤ), by
        rw [hsub_w]; dsimp only [P]; push_cast; rw [_root_.pow_succ' (p : ℤ) s]; ring⟩).trans
        hw_mod
    have hw'_ndvd : ¬ (p : ℤ) ∣ (w' : ℤ) := by
      rw [Int.natCast_dvd]; exact not_dvd_of_modEq hw'_mod hu₀
    have hw'_dvd : ((p : ℤ) ^ (2 * a + 2 * t + s + 1)) ∣
        (goodmanPoly p a t k).derivative.eval (w' : ℤ) := by
      have hdiff := deriv_goodmanPoly_modEq_of_modEq (s := s) hp hp_odd hk_pos hk_dvd hvt
        hw'_ndvd ⟨(y : ℤ), hsub_w⟩
      have hsub := _root_.dvd_sub (dvd_trans (pow_dvd_pow (p : ℤ) (by omega)) hw_dvd) hdiff
      rwa [sub_sub_cancel] at hsub
    have hw'_eq : w' = u' := hu'_uniq w' ⟨hw'_mem, hw'_mod, hw'_dvd⟩
    have hy_eq : y = x := by
      refine hx_uniq y ⟨Finset.mem_range.mpr hy_lt, ?_⟩
      have hcast_eq : ((u' : ℤ) + (p : ℤ) ^ (s + 1) * (y : ℤ)) = (w : ℤ) := by
        rw [← hw'_eq]; exact_mod_cast hw_eq.symm
      rwa [hcast_eq]
    rw [hw_eq, hw'_eq, hy_eq]

/-- Positivity of $f'(u)$ at every positive integer $u$. -/
private lemma deriv_goodmanPoly_pos {p a t k u : ℕ} (hp : p.Prime)
    (hk_pos : 0 < k) (hk_dvd : p ^ (2 * a + 1) ∣ k) (hu : 1 ≤ u) :
    0 < (goodmanPoly p a t k).derivative.eval (u : ℤ) := by
  have hderiv : (goodmanPoly p a t k).derivative.eval (u : ℤ) =
      (Polynomial.derivative^[1] (goodmanPoly p a t k)).eval (u : ℤ) := rfl
  rw [hderiv, goodmanPoly_iterate_derivative_eval]
  have hDk : p ^ a * (p - 1) < k := pow_mul_pred_lt_of_pow_dvd hp hk_pos hk_dvd
  have he₁ : 1 ≤ (k + p ^ a * (p - 1)) * p ^ t := Nat.mul_pos (by omega) (pow_pos hp.pos t)
  have he₂ : 1 ≤ (k - p ^ a * (p - 1)) * p ^ t := Nat.mul_pos (by omega) (pow_pos hp.pos t)
  rw [Nat.descFactorial_one, Nat.descFactorial_one]
  have hu_pos : (0 : ℤ) < (u : ℤ) := by exact_mod_cast hu
  positivity

/-- Helper: two positive integers with the same mod-$p$ residue and $p^{2a+2t+s+1} \mid f'(z)$
have the same $(z - 1) \bmod p^{s+1}$. -/
private lemma lemma5_pred_mod_pow_eq {p a t k s u w : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hk_pos : 0 < k) (hk_dvd : p ^ (2 * a + 1) ∣ k) (hvt : vParam p a t k = t)
    (hu1 : 1 ≤ u) (hw1 : 1 ≤ w) (hnpu : ¬ p ∣ u)
    (hu₀_eq : (u - 1) % p + 1 = (w - 1) % p + 1)
    (hu_dvd : ((p : ℤ) ^ (2 * a + 2 * t + s + 1)) ∣
      (goodmanPoly p a t k).derivative.eval (u : ℤ))
    (hw_dvd : ((p : ℤ) ^ (2 * a + 2 * t + s + 1)) ∣
      (goodmanPoly p a t k).derivative.eval (w : ℤ)) :
    (u - 1) % p ^ (s + 1) = (w - 1) % p ^ (s + 1) := by
  set u₀ := (u - 1) % p + 1
  have hnpu₀ : ¬ p ∣ u₀ :=
    not_dvd_of_modEq (pred_mod_add_one_modEq_self (dvd_refl p) hu1) hnpu
  obtain ⟨_, _, huniq⟩ := lemma5_exists_unique_mod_pow hp hp_odd hk_pos hk_dvd hvt s u₀ hnpu₀
  set P := p ^ (s + 1)
  have hP_pos : 0 < P := pow_pos hp.pos (s + 1)
  have hlift : ∀ z : ℕ, 1 ≤ z → (z - 1) % p + 1 = u₀ →
      ((p : ℤ) ^ (2 * a + 2 * t + s + 1)) ∣ (goodmanPoly p a t k).derivative.eval (z : ℤ) →
      (z - 1) % P + 1 ∈ Finset.Icc 1 P ∧ (z - 1) % P + 1 ≡ u₀ [MOD p] ∧
        ((p : ℤ) ^ (2 * a + 2 * t + s + 1)) ∣
          (goodmanPoly p a t k).derivative.eval (((z - 1) % P + 1 : ℕ) : ℤ) := by
    intro z hz1 hz_u0 hz_dvd
    set z' := (z - 1) % P + 1
    have hz'_mod : z' ≡ u₀ [MOD p] :=
      pred_mod_add_one_modEq (dvd_pow_self p (Nat.succ_ne_zero s)) hz_u0
    have hz'_ndvd : ¬ (p : ℤ) ∣ (z' : ℤ) := by
      rw [Int.natCast_dvd]; exact not_dvd_of_modEq hz'_mod hnpu₀
    have hdiv := Nat.div_add_mod (z - 1) P
    have hz'_le : z' ≤ z := by omega
    have hsub_nat : z - z' = P * ((z - 1) / P) := by omega
    have hmod_zz' : ((P : ℤ)) ∣ (z : ℤ) - (z' : ℤ) :=
      ⟨((z - 1) / P : ℕ), by rw [← Int.ofNat_sub hz'_le]; exact_mod_cast hsub_nat⟩
    have hdiff := deriv_goodmanPoly_modEq_of_modEq (s := s) hp hp_odd hk_pos hk_dvd hvt
      hz'_ndvd hmod_zz'
    have hz'_dvd := _root_.dvd_sub hz_dvd hdiff
    rw [sub_sub_cancel] at hz'_dvd
    exact ⟨Finset.mem_Icc.mpr ⟨by omega, Nat.lt_of_lt_of_le (Nat.mod_lt _ hP_pos) le_rfl⟩,
      hz'_mod, hz'_dvd⟩
  have h1 := huniq ((u - 1) % P + 1) (hlift u hu1 rfl hu_dvd)
  have h2 := huniq ((w - 1) % P + 1) (hlift w hw1 hu₀_eq.symm hw_dvd)
  omega

/-- **Lemma 5 (Exact Root Count)**: Suppose $v = t$. For each integer $s$ with $0 \le s \le a$,
there exist exactly $p^{a - s}(p - 1)$ positive integers $u \le p^{a+1}$ with $u$ coprime to $p$
and $v_p(f'(u)) \ge 2a + 2t + s + 1$. -/
theorem lemma5_card_high_deriv {p a t k s : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hk_pos : 0 < k) (hk_dvd : p ^ (2 * a + 1) ∣ k) (hvt : vParam p a t k = t)
    (hsa : s ≤ a) :
    ((Finset.Icc 1 (p ^ (a + 1))).filter fun (u : ℕ) ↦
      u.Coprime p ∧
        2 * a + 2 * t + s + 1 ≤
          padicValInt p ((goodmanPoly p a t k).derivative.eval (u : ℤ))).card =
      p ^ (a - s) * (p - 1) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  set S_lhs := (Finset.Icc 1 (p ^ (a + 1))).filter fun (u : ℕ) ↦
    u.Coprime p ∧
      2 * a + 2 * t + s + 1 ≤
        padicValInt p ((goodmanPoly p a t k).derivative.eval (u : ℤ))
  set S_rhs := (Finset.Icc 1 (p - 1)) ×ˢ (Finset.range (p ^ (a - s)))
  have hcard_rhs : S_rhs.card = p ^ (a - s) * (p - 1) := by
    rw [Finset.card_product, Nat.card_Icc, Finset.card_range,
      show p - 1 + 1 - 1 = p - 1 by have := hp.two_le; omega, mul_comm]
  rw [← hcard_rhs]
  refine Finset.card_bij (fun (u : ℕ) _ ↦ ((u - 1) % p + 1, (u - 1) / p ^ (s + 1))) ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter, Finset.mem_Icc] at hu
    obtain ⟨⟨hu1, hu_le⟩, hu_cop, _⟩ := hu
    have hpow_eq : p ^ (a + 1) = p ^ (a - s) * p ^ (s + 1) := by
      rw [← pow_add, show a - s + (s + 1) = a + 1 by omega]
    have hlt_pow : u - 1 < p ^ (a - s) * p ^ (s + 1) := by rw [← hpow_eq]; omega
    have hdiv_lt : (u - 1) / p ^ (s + 1) < p ^ (a - s) :=
      (Nat.div_lt_iff_lt_mul (pow_pos hp.pos (s + 1))).mpr hlt_pow
    have hnpu : ¬ p ∣ u := hp.coprime_iff_not_dvd.mp hu_cop.symm
    have hmod_u := pred_mod_add_one_modEq_self (dvd_refl p) hu1
    have hne_p : (u - 1) % p + 1 ≠ p := fun h ↦
      hnpu ((hmod_u.dvd_iff (dvd_refl p)).mp (by rw [h]))
    have hmod_lt : (u - 1) % p < p := Nat.mod_lt _ hp.pos
    exact Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_range.mpr hdiv_lt⟩
  · intro u hu w hw heq
    rw [Finset.mem_filter, Finset.mem_Icc] at hu hw
    obtain ⟨⟨hu1, _⟩, hu_cop, hu_val⟩ := hu
    obtain ⟨⟨hw1, _⟩, _, hw_val⟩ := hw
    have hu_dvd : ((p : ℤ) ^ (2 * a + 2 * t + s + 1)) ∣
        (goodmanPoly p a t k).derivative.eval (u : ℤ) :=
      (padicValInt_dvd_iff _ _).mpr (Or.inr hu_val)
    have hw_dvd : ((p : ℤ) ^ (2 * a + 2 * t + s + 1)) ∣
        (goodmanPoly p a t k).derivative.eval (w : ℤ) :=
      (padicValInt_dvd_iff _ _).mpr (Or.inr hw_val)
    have hmod_P := lemma5_pred_mod_pow_eq hp hp_odd hk_pos hk_dvd hvt hu1 hw1
      (hp.coprime_iff_not_dvd.mp hu_cop.symm) (Prod.ext_iff.mp heq).1 hu_dvd hw_dvd
    have hq_eq : (u - 1) / p ^ (s + 1) = (w - 1) / p ^ (s + 1) := (Prod.ext_iff.mp heq).2
    have hsub_uw : u - 1 = w - 1 := by
      rw [← Nat.div_add_mod (u - 1) (p ^ (s + 1)),
        ← Nat.div_add_mod (w - 1) (p ^ (s + 1)), hq_eq, hmod_P]
    omega
  · rintro ⟨u₀, q⟩ hmem
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hmem
    obtain ⟨⟨hu₀1, hu₀_le⟩, hq_lt⟩ := hmem
    have hnpu₀ : ¬ p ∣ u₀ := fun h ↦ by have := Nat.le_of_dvd hu₀1 h; omega
    obtain ⟨u₁, ⟨hu₁_mem, hu₁_mod, hu₁_dvd⟩, _⟩ :=
      lemma5_exists_unique_mod_pow hp hp_odd hk_pos hk_dvd hvt s u₀ hnpu₀
    rw [Finset.mem_Icc] at hu₁_mem
    set P := p ^ (s + 1)
    set u := u₁ + P * q
    have hu_mod : u ≡ u₀ [MOD p] := by
      have : NeZero p := ⟨hp.ne_zero⟩
      rw [← ZMod.natCast_eq_natCast_iff]
      dsimp only [u, P]
      push_cast
      rw [_root_.pow_succ' (p : ZMod p) s, mul_assoc, ZMod.natCast_self, zero_mul, add_zero]
      exact (ZMod.natCast_eq_natCast_iff u₁ u₀ p).mpr hu₁_mod
    have hu_mem : u ∈ S_lhs := by
      rw [Finset.mem_filter, Finset.mem_Icc]
      have hpow_eq : p ^ (a + 1) = P * p ^ (a - s) := by
        dsimp only [P]; rw [← pow_add, show s + 1 + (a - s) = a + 1 by omega]
      have h1 : P * q ≤ P * (p ^ (a - s) - 1) := Nat.mul_le_mul_left P (by omega)
      have h2 : P + P * (p ^ (a - s) - 1) = p ^ (a + 1) := by
        rw [hpow_eq]; have hpos : 1 ≤ p ^ (a - s) := Nat.one_le_pow _ p hp.pos; zify [hpos]; ring
      have hu_cop : u.Coprime p :=
        (hp.coprime_iff_not_dvd.mpr (not_dvd_of_modEq hu_mod hnpu₀)).symm
      have hu₁_ndvd : ¬ (p : ℤ) ∣ (u₁ : ℤ) := by
        rw [Int.natCast_dvd]; exact not_dvd_of_modEq hu₁_mod hnpu₀
      have hmod_u : ((P : ℤ)) ∣ (u : ℤ) - (u₁ : ℤ) :=
        ⟨(q : ℤ), by dsimp only [u]; push_cast; ring⟩
      have hdiff := deriv_goodmanPoly_modEq_of_modEq (s := s) hp hp_odd hk_pos hk_dvd hvt
        hu₁_ndvd hmod_u
      have hu_dvd := dvd_add hdiff hu₁_dvd
      rw [sub_add_cancel] at hu_dvd
      have hu_pos_eval := deriv_goodmanPoly_pos (t := t) hp hk_pos hk_dvd (by omega : 1 ≤ u)
      have hu_val : 2 * a + 2 * t + s + 1 ≤
          padicValInt p ((goodmanPoly p a t k).derivative.eval (u : ℤ)) :=
        (padicValInt_dvd_iff _ _).mp hu_dvd |>.resolve_left hu_pos_eval.ne'
      exact ⟨⟨by omega, by omega⟩, hu_cop, hu_val⟩
    refine ⟨u, hu_mem, Prod.ext ?_ ?_⟩
    · have hsub : (u - 1) % p ≡ u₀ - 1 [MOD p] := by
        have : NeZero p := ⟨hp.ne_zero⟩
        rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_mod,
          Nat.cast_sub (by omega : 1 ≤ u), Nat.cast_sub hu₀1, Nat.cast_one,
          (ZMod.natCast_eq_natCast_iff u u₀ p).mpr hu_mod]
      have heq1 := Nat.ModEq.eq_of_lt_of_lt hsub (Nat.mod_lt _ hp.pos) (by omega)
      omega
    · have hu_sub : u - 1 = (u₁ - 1) + P * q := by omega
      rw [hu_sub, Nat.add_mul_div_left _ _ (pow_pos hp.pos (s + 1)),
        Nat.div_eq_of_lt (by omega : u₁ - 1 < P), zero_add]

end Papers.arxiv_2305_05522

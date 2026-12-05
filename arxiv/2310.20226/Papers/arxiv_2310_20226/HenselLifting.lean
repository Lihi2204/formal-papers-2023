module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shikui Shang, "Value sets of
   non-permutation polynomials over the residue class rings of integers", arXiv:2310.20226,
   https://arxiv.org/abs/2310.20226. Original paper copyright (c) 2023 Shikui Shang, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.PermutationPolynomial

import Mathlib.RingTheory.Int.Basic

/-!
# Hensel Lifting and Permutation Polynomial Criteria Modulo Prime Powers

This module formalizes the congruence, Taylor expansion, permutation-polynomial, and generalized
Hensel lifting preliminaries for univariate integral polynomials `f : ℤ[X]` modulo prime powers
$p^r$, covering Section 2 of Shikui Shang, *Value sets of non-permutation polynomials over the
residue class rings of integers* (`arXiv:2310.20226`).

## Main declarations

- `Polynomial.eval_modEq_of_modEq`, `Polynomial.eval_add_eq_sum_hasseDeriv`,
  `Polynomial.factorial_mul_eval_hasseDeriv`, `Polynomial.eval_add_sub_eval_sub_deriv_dvd_sq`:
  polynomial congruence preservation, Taylor expansion via Hasse derivatives, factorial relation to
  iterated formal derivatives, and quadratic Taylor remainder divisibility.
- `Polynomial.isPermutation_zmod_prime_pow_iff`,
  `Polynomial.isPermutation_zmod_prime_pow_iff_zmod`,
  `Polynomial.isPermutation_zmod_prime_pow_iff_sq`: Hensel criterion characterizing when
  $f \in \mathbb{Z}[X]$ induces a permutation of $\mathbb{Z}/p^r\mathbb{Z}$ ($r \ge 2$) in terms
  of permutation modulo $p$ and nonvanishing of $f'$ modulo $p$, and equivalence to permuting
  $\mathbb{Z}/p^2\mathbb{Z}$.
- `Polynomial.isPermutation_zmod_two_pow_iff`: Rivest's linear $\mathbb{Z}/2\mathbb{Z}$-coefficient
  criterion for $f \in \mathbb{Z}[X]$ to permute $\mathbb{Z}/2^r\mathbb{Z}$ ($r \ge 2$).
- `Polynomial.eval_modEq_of_modEq_of_le`, `Polynomial.eval_modEq_of_modEq_of_emultiplicity_eq`,
  `Polynomial.modEq_iff_eval_modEq_of_base`,
  `Polynomial.modEq_iff_eval_modEq_of_base_of_emultiplicity_eq`,
  `Polynomial.modEq_iff_eval_modEq_of_emultiplicity_eq_zero`: generalized Hensel congruence
  lifting using `emultiplicity (p : ℤ) (f.derivative.eval a)`.
- `Polynomial.exists_counterexample_hensel_base`: explicit counterexample
  $X^2 + p(p - 1)X$ showing the necessity of the base equivalence hypothesis in generalized lifting.

## Source correspondence

- `main.tex` (Section 2, lines 88–175):
  - Lines 90–102 (congruence, formal derivatives, Taylor expansion):
    `Polynomial.eval_modEq_of_modEq`, `Polynomial.eval_add_eq_sum_hasseDeriv`,
    `Polynomial.factorial_mul_eval_hasseDeriv`, `Polynomial.eval_add_sub_eval_sub_deriv_dvd_sq`.
  - `\label{thm:2.1}` (lines 105–110): `Polynomial.isPermutation_zmod_prime_pow_iff`,
    `Polynomial.isPermutation_zmod_prime_pow_iff_zmod`.
  - `\label{cor:2.1}` (line 112): `Polynomial.isPermutation_zmod_prime_pow_iff_sq`.
  - Remark (lines 116–122, Rivest's $p = 2$ criterion): `Polynomial.isPermutation_zmod_two_pow_iff`.
  - `\label{lem:2.1}` (lines 130–140): `Polynomial.eval_modEq_of_modEq_of_le`,
    `Polynomial.eval_modEq_of_modEq_of_emultiplicity_eq`,
    `Polynomial.modEq_iff_eval_modEq_of_base`,
    `Polynomial.modEq_iff_eval_modEq_of_base_of_emultiplicity_eq`,
    `Polynomial.modEq_iff_eval_modEq_of_emultiplicity_eq_zero`.
  - Remark (1) (lines 171–172): `Polynomial.exists_counterexample_hensel_base`.
-/

@[expose] public section

open _root_.Polynomial

namespace Papers.arxiv_2310_20226

namespace Polynomial

section CongruenceAndTaylor

/-- Evaluating an integral polynomial `f : ℤ[X]` preserves integer congruences modulo any
`m : ℕ`. -/
theorem eval_modEq_of_modEq (f : ℤ[X]) {m : ℕ} {a b : ℤ} (h : a ≡ b [ZMOD m]) :
    f.eval a ≡ f.eval b [ZMOD m] :=
  Int.modEq_of_dvd (h.dvd.trans (sub_dvd_eval_sub b a f))

/-- Taylor expansion of an integral polynomial `f : ℤ[X]` at `a + y` in terms of its Hasse
derivatives evaluated at `a`. -/
theorem eval_add_eq_sum_hasseDeriv (f : ℤ[X]) (a y : ℤ) :
    f.eval (a + y) =
      ∑ i ∈ Finset.range (f.natDegree + 1), (f.hasseDeriv i).eval a * y ^ i := by
  rw [add_comm, ← taylor_eval,
    eval_eq_sum_range' (n := f.natDegree + 1) (by rw [natDegree_taylor]; omega)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [taylor_coeff]

/-- Clearing the factorial denominator in the Taylor expansion: `i!` times the `i`-th Hasse
derivative of `f` evaluated at `a` equals the `i`-th iterated formal derivative evaluated at `a`.
-/
theorem factorial_mul_eval_hasseDeriv (f : ℤ[X]) (i : ℕ) (a : ℤ) :
    (i.factorial : ℤ) * (f.hasseDeriv i).eval a = (Polynomial.derivative^[i] f).eval a := by
  have h := congrArg (eval a) (congrFun (factorial_smul_hasseDeriv (R := ℤ) i) f)
  rw [LinearMap.smul_apply, nsmul_eq_mul, eval_mul, eval_natCast] at h
  exact h

/-- The quadratic Taylor remainder `f(a + y) - f(a) - f'(a) * y` is divisible by `y ^ 2` in
`ℤ`. -/
theorem eval_add_sub_eval_sub_deriv_dvd_sq (f : ℤ[X]) (a y : ℤ) :
    y ^ 2 ∣ f.eval (a + y) - f.eval a - f.derivative.eval a * y := by
  obtain ⟨k, hk⟩ := f.binomExpansion a y
  exact ⟨k, by rw [hk]; ring⟩

end CongruenceAndTaylor

section HenselHelpers

private lemma eval_modEq_of_modEq_of_pow_dvd (f : ℤ[X]) {p s r : ℕ} {a b : ℤ}
    (hs : (p : ℤ) ^ s ∣ f.derivative.eval a) (hr : 2 * s ≤ r)
    (hab : a ≡ b [ZMOD p ^ (r - s)]) : f.eval a ≡ f.eval b [ZMOD p ^ r] := by
  rw [Int.modEq_iff_dvd] at hab ⊢
  obtain ⟨k, hk⟩ := eval_add_sub_eval_sub_deriv_dvd_sq f a (b - a)
  rw [add_sub_cancel] at hk
  have hp_sub : (p : ℤ) ^ (r - s) ∣ b - a := by exact_mod_cast hab
  have hp_sq : (p : ℤ) ^ r ∣ (b - a) ^ 2 := by
    have hpow : (p : ℤ) ^ r ∣ (p : ℤ) ^ (2 * (r - s)) := pow_dvd_pow (p : ℤ) (by omega)
    rw [two_mul, pow_add, ← sq] at hpow
    exact hpow.trans (pow_dvd_pow_of_dvd hp_sub 2)
  have hp_lin : (p : ℤ) ^ r ∣ f.derivative.eval a * (b - a) := by
    have hsr : s + (r - s) = r := by omega
    simpa only [← pow_add, hsr] using mul_dvd_mul hs hp_sub
  have hdvd : (p : ℤ) ^ r ∣ f.eval b - f.eval a := by
    have heq : f.eval b - f.eval a =
        (b - a) ^ 2 * k + f.derivative.eval a * (b - a) := by
      rw [← hk]
      ring
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_left hp_sq k) hp_lin
  exact_mod_cast hdvd

private lemma modEq_succ_sub_of_eval_modEq_succ {p : ℕ} (hp : p.Prime) (f : ℤ[X])
    {a b : ℤ} {s r : ℕ} (hs1 : (p : ℤ) ^ s ∣ f.derivative.eval a)
    (hs2 : ¬ (p : ℤ) ^ (s + 1) ∣ f.derivative.eval a) (hr : 2 * s + 1 ≤ r)
    (hab : a ≡ b [ZMOD p ^ (r - s)]) (heval : f.eval a ≡ f.eval b [ZMOD p ^ (r + 1)]) :
    a ≡ b [ZMOD p ^ (r + 1 - s)] := by
  rw [Int.modEq_iff_dvd] at hab heval ⊢
  have hp_sub : (p : ℤ) ^ (r - s) ∣ b - a := by exact_mod_cast hab
  obtain ⟨l, hl⟩ := hp_sub
  have hp_sq : (p : ℤ) ^ (r + 1) ∣ (b - a) ^ 2 := by
    have hpow : (p : ℤ) ^ (r + 1) ∣ (p : ℤ) ^ (2 * (r - s)) := pow_dvd_pow (p : ℤ) (by omega)
    rw [two_mul, pow_add (p : ℤ) (r - s) (r - s), ← sq] at hpow
    exact hpow.trans (pow_dvd_pow_of_dvd ⟨l, hl⟩ 2)
  have hp_diff : (p : ℤ) ^ (r + 1) ∣ f.eval b - f.eval a := by exact_mod_cast heval
  obtain ⟨k, hk⟩ := eval_add_sub_eval_sub_deriv_dvd_sq f a (b - a)
  rw [add_sub_cancel] at hk
  have hp_lin : (p : ℤ) ^ (r + 1) ∣ f.derivative.eval a * (b - a) := by
    have heq : f.derivative.eval a * (b - a) =
        (f.eval b - f.eval a) - (b - a) ^ 2 * k := by
      rw [← hk]
      ring
    rw [heq]
    exact dvd_sub hp_diff (dvd_mul_of_dvd_left hp_sq k)
  obtain ⟨c, hc⟩ := hs1
  have hnc : ¬ (p : ℤ) ∣ c := by
    rintro ⟨t, rfl⟩
    exact hs2 ⟨t, by rw [hc, pow_succ]; ring⟩
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hps_ne : (p : ℤ) ^ s ≠ 0 := pow_ne_zero s hp0
  have hprs_ne : (p : ℤ) ^ (r - s) ≠ 0 := pow_ne_zero (r - s) hp0
  have hmul_dvd : (p : ℤ) ^ (r + 1) ∣ (p : ℤ) ^ s * c * ((p : ℤ) ^ (r - s) * l) := by
    simpa [hc, hl] using hp_lin
  have hmul_eq : (p : ℤ) ^ s * c * ((p : ℤ) ^ (r - s) * l) =
      (c * l) * ((p : ℤ) ^ s * (p : ℤ) ^ (r - s)) := by
    ring
  have hsplit : (p : ℤ) ^ (r + 1) = (p : ℤ) * ((p : ℤ) ^ s * (p : ℤ) ^ (r - s)) := by
    have hsr : r + 1 = 1 + (s + (r - s)) := by omega
    rw [hsr, pow_add, pow_add, pow_one]
  rw [hsplit, hmul_eq] at hmul_dvd
  have hp_cl : (p : ℤ) ∣ c * l :=
    (mul_dvd_mul_iff_right (mul_ne_zero hps_ne hprs_ne)).mp hmul_dvd
  have hp_prime : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hp_l : (p : ℤ) ∣ l := (hp_prime.dvd_or_dvd hp_cl).resolve_left hnc
  have hdvd_succ : (p : ℤ) ^ (r + 1 - s) ∣ b - a := by
    have hsr : r + 1 - s = (r - s) + 1 := by omega
    rw [hsr, pow_succ, hl]
    exact mul_dvd_mul_left _ hp_l
  exact_mod_cast hdvd_succ

private lemma modEq_iff_eval_modEq_of_base_aux {p : ℕ} (hp : p.Prime) (f : ℤ[X])
    {a b : ℤ} {s r₀ : ℕ} (hs1 : (p : ℤ) ^ s ∣ f.derivative.eval a)
    (hs2 : ¬ (p : ℤ) ^ (s + 1) ∣ f.derivative.eval a) (hr₀ : 2 * s + 1 ≤ r₀)
    (hbase : a ≡ b [ZMOD p ^ (r₀ - s)] ↔ f.eval a ≡ f.eval b [ZMOD p ^ r₀]) :
    ∀ r ≥ r₀, (a ≡ b [ZMOD p ^ (r - s)] ↔ f.eval a ≡ f.eval b [ZMOD p ^ r]) := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => exact hbase
  | succ r hr ih =>
    refine ⟨fun hab ↦ eval_modEq_of_modEq_of_pow_dvd f hs1 (by omega) hab, fun heval ↦ ?_⟩
    have heval_r : f.eval a ≡ f.eval b [ZMOD p ^ r] :=
      heval.of_dvd (by exact_mod_cast pow_dvd_pow p (Nat.le_succ r))
    exact modEq_succ_sub_of_eval_modEq_succ hp f hs1 hs2 (by omega) (ih.mpr heval_r) heval

end HenselHelpers

section PermutationCriterion

private lemma isPermutation_map_zmod_iff {m : ℕ} [NeZero m] {f : ℤ[X]} :
    (f.map (Int.castRingHom (ZMod m))).IsPermutation ↔
      ∀ a b : ℤ, f.eval a ≡ f.eval b [ZMOD m] → a ≡ b [ZMOD m] := by
  rw [isPermutation_iff_injective]
  constructor
  · intro hinj a b hab
    rw [← ZMod.intCast_eq_intCast_iff] at hab ⊢
    apply hinj
    simpa [eval_map_apply] using hab
  · intro hcong x y hxy
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨b, rfl⟩ := ZMod.intCast_surjective y
    rw [ZMod.intCast_eq_intCast_iff]
    apply hcong
    rw [← ZMod.intCast_eq_intCast_iff]
    simpa [eval_map_apply] using hxy

/-- **Permutation criterion modulo prime powers**: for a prime `p` and `r ≥ 2`, an integral
polynomial `f : ℤ[X]` permutes `ZMod (p ^ r)` if and only if its reduction modulo `p` permutes
`ZMod p` and `p` does not divide `f.derivative.eval a` for any `a : ℤ`. -/
theorem isPermutation_zmod_prime_pow_iff {p r : ℕ} (hp : p.Prime) (hr : 2 ≤ r) (f : ℤ[X]) :
    (f.map (Int.castRingHom (ZMod (p ^ r)))).IsPermutation ↔
      (f.map (Int.castRingHom (ZMod p))).IsPermutation ∧
        ∀ a : ℤ, ¬ ((p : ℤ) ∣ f.derivative.eval a) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  constructor
  · intro hpr
    refine ⟨?_, fun a hpa ↦ ?_⟩
    · rw [isPermutation_iff_surjective]
      intro y
      obtain ⟨b, rfl⟩ := ZMod.intCast_surjective y
      obtain ⟨x, hx⟩ := (isPermutation_iff_surjective.mp hpr) (b : ZMod (p ^ r))
      obtain ⟨a, rfl⟩ := ZMod.intCast_surjective x
      refine ⟨(a : ZMod p), ?_⟩
      have heval_pr : f.eval a ≡ b [ZMOD ↑(p ^ r)] := by
        rw [← ZMod.intCast_eq_intCast_iff]
        simpa [eval_map_apply] using hx
      have heval_p : f.eval a ≡ b [ZMOD p] :=
        heval_pr.of_dvd (by exact_mod_cast dvd_pow_self p (by omega))
      rw [← ZMod.intCast_eq_intCast_iff] at heval_p
      simpa [eval_map_apply] using heval_p
    · let b : ℤ := a + (p : ℤ) ^ (r - 1)
      have heval : f.eval a ≡ f.eval b [ZMOD p ^ r] := by
        rw [Int.modEq_iff_dvd]
        obtain ⟨k, hk⟩ := eval_add_sub_eval_sub_deriv_dvd_sq f a ((p : ℤ) ^ (r - 1))
        have hsq : ((p : ℤ) ^ r) ∣ ((p : ℤ) ^ (r - 1)) ^ 2 := by
          rw [← pow_mul]
          exact pow_dvd_pow (p : ℤ) (by omega)
        have hlin : ((p : ℤ) ^ r) ∣ f.derivative.eval a * (p : ℤ) ^ (r - 1) := by
          have hr1 : r = 1 + (r - 1) := by omega
          conv_lhs => rw [hr1, pow_add, pow_one]
          exact mul_dvd_mul_right hpa _
        have hdvd : (p : ℤ) ^ r ∣ f.eval b - f.eval a := by
          have hsub : f.eval b - f.eval a =
              ((p : ℤ) ^ (r - 1)) ^ 2 * k + f.derivative.eval a * (p : ℤ) ^ (r - 1) := by
            dsimp [b]
            rw [← hk]
            ring
          rw [hsub]
          exact dvd_add (dvd_mul_of_dvd_left hsq k) hlin
        exact_mod_cast hdvd
      have hab : a ≡ b [ZMOD p ^ r] := (isPermutation_map_zmod_iff.mp hpr) a b heval
      rw [Int.modEq_iff_dvd] at hab
      have hdiv_nat : p ^ r ∣ p ^ (r - 1) := by
        have : ((p ^ r : ℕ) : ℤ) ∣ ((p ^ (r - 1) : ℕ) : ℤ) := by
          simpa [b, add_sub_cancel_left] using hab
        exact_mod_cast this
      have hle : p ^ r ≤ p ^ (r - 1) := Nat.le_of_dvd (pow_pos hp.pos _) hdiv_nat
      have hlt : p ^ (r - 1) < p ^ r := Nat.pow_lt_pow_right hp.one_lt (by omega)
      omega
  · rintro ⟨hp_perm, hderiv⟩
    rw [isPermutation_map_zmod_iff]
    intro a b heval
    have heval_p : f.eval a ≡ f.eval b [ZMOD p] :=
      heval.of_dvd (by exact_mod_cast dvd_pow_self p (by omega))
    have hab_p : a ≡ b [ZMOD p] := (isPermutation_map_zmod_iff.mp hp_perm) a b heval_p
    have hbase : a ≡ b [ZMOD p ^ (1 - 0)] ↔ f.eval a ≡ f.eval b [ZMOD p ^ 1] := by
      simp only [Nat.sub_zero, pow_one]
      exact ⟨fun _ ↦ eval_modEq_of_modEq f hab_p, fun _ ↦ hab_p⟩
    have hlifted := modEq_iff_eval_modEq_of_base_aux hp f (s := 0) (r₀ := 1)
      (by simp) (by simpa using hderiv a) le_rfl hbase r (by omega)
    simpa using hlifted.mpr heval

/-- Variant of `Polynomial.isPermutation_zmod_prime_pow_iff` expressing the derivative condition
directly over `ZMod p`. -/
theorem isPermutation_zmod_prime_pow_iff_zmod {p r : ℕ} (hp : p.Prime) (hr : 2 ≤ r)
    (f : ℤ[X]) :
    (f.map (Int.castRingHom (ZMod (p ^ r)))).IsPermutation ↔
      (f.map (Int.castRingHom (ZMod p))).IsPermutation ∧
        ∀ a : ZMod p, (f.derivative.map (Int.castRingHom (ZMod p))).eval a ≠ 0 := by
  rw [isPermutation_zmod_prime_pow_iff hp hr f]
  refine and_congr_right fun _ ↦ ⟨fun h a ↦ ?_, fun h a hdvd ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := ZMod.intCast_surjective a
    intro h0
    apply h z
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [eval_map_apply] using h0
  · apply h (a : ZMod p)
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdvd
    simpa [eval_map_apply] using hdvd

/-- **Mod-$p^2$ reduction criterion**: for a prime `p` and `r ≥ 2`, `f : ℤ[X]` permutes
`ZMod (p ^ r)` if and only if it permutes `ZMod (p ^ 2)`. -/
theorem isPermutation_zmod_prime_pow_iff_sq {p r : ℕ} (hp : p.Prime) (hr : 2 ≤ r) (f : ℤ[X]) :
    (f.map (Int.castRingHom (ZMod (p ^ r)))).IsPermutation ↔
      (f.map (Int.castRingHom (ZMod (p ^ 2)))).IsPermutation := by
  rw [isPermutation_zmod_prime_pow_iff hp hr f, isPermutation_zmod_prime_pow_iff hp le_rfl f]

end PermutationCriterion

section RivestCriterion

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x
  decide

private lemma isPermutation_zmod_two_iff {g : (ZMod 2)[X]} :
    g.IsPermutation ↔ g.eval 0 ≠ g.eval 1 := by
  rw [isPermutation_iff_injective]
  refine ⟨fun h heq ↦ absurd (h heq) (by decide), fun hne x y hxy ↦ ?_⟩
  rcases zmod_two_eq_zero_or_one x with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one y with rfl | rfl
  · rfl
  · exact absurd hxy hne
  · exact absurd hxy.symm hne
  · rfl

private lemma sum_range_two_mul_add_two {M : Type*} [AddCommMonoid M] (c : ℕ → M) (m : ℕ) :
    ∑ k ∈ Finset.range (2 * m + 2), c k =
      (∑ i ∈ Finset.range (m + 1), c (2 * i)) +
        (∑ i ∈ Finset.range (m + 1), c (2 * i + 1)) := by
  induction m with
  | zero =>
    simp [Finset.sum_range_succ]
  | succ m ih =>
    rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 1 + 1 by omega]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    rw [Finset.sum_range_succ (n := m + 1), Finset.sum_range_succ (n := m + 1)]
    have h1 : 2 * m + 2 = 2 * (m + 1) := by omega
    have h2 : 2 * m + 2 + 1 = 2 * (m + 1) + 1 := by omega
    rw [h1, h2]
    abel

/-- **Rivest's permutation criterion modulo powers of `2`**: for `r ≥ 2`, an integral polynomial
`f : ℤ[X]` permutes `ZMod (2 ^ r)` if and only if `a₁ ≡ 1 (mod 2)`,
`a₂ + a₄ + ⋯ ≡ 0 (mod 2)`, and `a₃ + a₅ + ⋯ ≡ 0 (mod 2)`. -/
theorem isPermutation_zmod_two_pow_iff {r : ℕ} (hr : 2 ≤ r) (f : ℤ[X]) :
    (f.map (Int.castRingHom (ZMod (2 ^ r)))).IsPermutation ↔
      (f.coeff 1 : ZMod 2) = 1 ∧
        (∑ i ∈ Finset.Icc 1 (f.natDegree / 2), (f.coeff (2 * i) : ZMod 2)) = 0 ∧
        (∑ i ∈ Finset.Icc 1 ((f.natDegree - 1) / 2), (f.coeff (2 * i + 1) : ZMod 2)) = 0 := by
  rw [isPermutation_zmod_prime_pow_iff_zmod Nat.prime_two hr f, isPermutation_zmod_two_iff]
  set S_even : ZMod 2 := ∑ i ∈ Finset.Icc 1 (f.natDegree / 2), (f.coeff (2 * i) : ZMod 2)
  set S_odd : ZMod 2 := ∑ i ∈ Finset.Icc 1 ((f.natDegree - 1) / 2), (f.coeff (2 * i + 1) : ZMod 2)
  have hsplit : Finset.range (f.natDegree + 1) = insert 0 (Finset.Icc 1 f.natDegree) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have heven_sum : ∑ i ∈ Finset.range (f.natDegree + 1), (f.coeff (2 * i) : ZMod 2) =
      (f.coeff 0 : ZMod 2) + S_even := by
    rw [hsplit, Finset.sum_insert (by simp), mul_zero]
    congr 1
    symm
    refine Finset.sum_subset (fun i hi ↦ ?_) (fun i hi hni ↦ ?_)
    · simp only [Finset.mem_Icc] at hi ⊢
      exact ⟨hi.1, hi.2.trans (Nat.div_le_self _ _)⟩
    · simp only [Finset.mem_Icc, not_and, not_le] at hi hni
      have hgt : f.natDegree < 2 * i := by
        have := hni hi.1
        omega
      simp [coeff_eq_zero_of_natDegree_lt hgt]
  have hodd_sum : ∑ i ∈ Finset.range (f.natDegree + 1), (f.coeff (2 * i + 1) : ZMod 2) =
      (f.coeff 1 : ZMod 2) + S_odd := by
    rw [hsplit, Finset.sum_insert (by simp), mul_zero, zero_add]
    congr 1
    symm
    refine Finset.sum_subset (fun i hi ↦ ?_) (fun i hi hni ↦ ?_)
    · simp only [Finset.mem_Icc] at hi ⊢
      exact ⟨hi.1, hi.2.trans ((Nat.div_le_self (f.natDegree - 1) 2).trans (Nat.sub_le _ 1))⟩
    · simp only [Finset.mem_Icc, not_and, not_le] at hi hni
      have hgt : f.natDegree < 2 * i + 1 := by
        have := hni hi.1
        omega
      simp [coeff_eq_zero_of_natDegree_lt hgt]
  have heval0 : (f.map (Int.castRingHom (ZMod 2))).eval 0 = (f.coeff 0 : ZMod 2) := by
    rw [eval_zero_map, ← coeff_zero_eq_eval_zero, eq_intCast]
  have heval1 : (f.map (Int.castRingHom (ZMod 2))).eval 1 =
      (f.coeff 0 : ZMod 2) + S_even + ((f.coeff 1 : ZMod 2) + S_odd) := by
    rw [show (1 : ZMod 2) = Int.castRingHom (ZMod 2) 1 from rfl, eval_map_apply, eq_intCast,
      eval_eq_sum_range' (n := 2 * f.natDegree + 2) (by omega)]
    simp only [one_pow, mul_one, Int.cast_sum]
    rw [sum_range_two_mul_add_two (fun k ↦ (f.coeff k : ZMod 2)) f.natDegree,
      heven_sum, hodd_sum]
  have hderiv0 : (f.derivative.map (Int.castRingHom (ZMod 2))).eval 0 = (f.coeff 1 : ZMod 2) := by
    rw [eval_zero_map, ← coeff_zero_eq_eval_zero, coeff_derivative]
    simp
  have hderiv1 : (f.derivative.map (Int.castRingHom (ZMod 2))).eval 1 =
      (f.coeff 1 : ZMod 2) + S_odd := by
    have hdeg_d : f.derivative.natDegree < 2 * f.natDegree + 2 :=
      (natDegree_derivative_le f).trans_lt (by omega)
    rw [show (1 : ZMod 2) = Int.castRingHom (ZMod 2) 1 from rfl, eval_map_apply, eq_intCast,
      eval_eq_sum_range' hdeg_d]
    simp only [one_pow, mul_one, coeff_derivative, Int.cast_sum, Int.cast_mul, Int.cast_add,
      Int.cast_natCast, Int.cast_one]
    rw [sum_range_two_mul_add_two
      (fun k ↦ (f.coeff (k + 1) : ZMod 2) * ((k : ZMod 2) + 1)) f.natDegree]
    have h_even_idx : ∀ i : ℕ, ((2 * i : ℕ) : ZMod 2) + 1 = 1 := fun i ↦ by
      rw [Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from by decide, zero_mul, zero_add]
    have h_odd_idx : ∀ i : ℕ, ((2 * i + 1 : ℕ) : ZMod 2) + 1 = 0 := fun i ↦ by
      rw [Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from by decide,
        zero_mul, zero_add, Nat.cast_one]
      decide
    simp only [h_even_idx, mul_one, h_odd_idx, mul_zero, Finset.sum_const_zero, add_zero]
    exact hodd_sum
  have hderiv_iff : (∀ a : ZMod 2, (f.derivative.map (Int.castRingHom (ZMod 2))).eval a ≠ 0) ↔
      (f.coeff 1 : ZMod 2) = 1 ∧ (f.coeff 1 : ZMod 2) + S_odd = 1 := by
    constructor
    · intro h
      have h0 : (f.coeff 1 : ZMod 2) ≠ 0 := by simpa [hderiv0] using h 0
      have h1 : (f.coeff 1 : ZMod 2) + S_odd ≠ 0 := by simpa [hderiv1] using h 1
      rcases zmod_two_eq_zero_or_one (f.coeff 1 : ZMod 2) with ha | ha <;>
        rcases zmod_two_eq_zero_or_one ((f.coeff 1 : ZMod 2) + S_odd) with hb | hb
      all_goals simp_all
    · rintro ⟨h0, h1⟩ a
      rcases zmod_two_eq_zero_or_one a with rfl | rfl
      · simp [hderiv0, h0]
      · simp [hderiv1, h1]
  rw [heval0, heval1, hderiv_iff]
  constructor
  · rintro ⟨hne, h1, h1o⟩
    have ho : S_odd = 0 := by
      rcases zmod_two_eq_zero_or_one S_odd with ho0 | ho1
      · exact ho0
      · exfalso
        rw [h1, ho1] at h1o
        exact (by decide : (1 : ZMod 2) + 1 ≠ 1) h1o
    have he : S_even = 0 := by
      rcases zmod_two_eq_zero_or_one S_even with he0 | he1
      · exact he0
      · exfalso
        apply hne
        rw [h1, he1, ho, add_zero, add_assoc]
        have h2 : (1 : ZMod 2) + 1 = 0 := by decide
        rw [h2, add_zero]
    exact ⟨h1, he, ho⟩
  · rintro ⟨h1, he, ho⟩
    refine ⟨?_, h1, ?_⟩
    · rw [h1, he, ho, add_zero, add_zero]
      intro h
      have h' := congrArg (fun x ↦ x - (f.coeff 0 : ZMod 2)) h
      simp only [sub_self, add_sub_cancel_left] at h'
      exact (by decide : (0 : ZMod 2) ≠ 1) h'
    · rw [h1, ho, add_zero]

end RivestCriterion

section GeneralizedHensel

/-- **Generalized Hensel forward congruence** (explicit valuation `s`): if
`emultiplicity p (f'(a)) = s` and `2 * s ≤ r`, then `a ≡ b [ZMOD p ^ (r - s)]` implies
`f(a) ≡ f(b) [ZMOD p ^ r]`. -/
theorem eval_modEq_of_modEq_of_emultiplicity_eq {p : ℕ} (hp : p.Prime) (f : ℤ[X])
    {a b : ℤ} {s r : ℕ} (hs : emultiplicity (p : ℤ) (f.derivative.eval a) = s) (hr : 2 * s ≤ r)
    (hab : a ≡ b [ZMOD p ^ (r - s)]) : f.eval a ≡ f.eval b [ZMOD p ^ r] := by
  have hp_prime : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  rw [Int.modEq_iff_dvd] at hab ⊢
  have hab_em : ((r - s : ℕ) : ℕ∞) ≤ emultiplicity (p : ℤ) (b - a) :=
    pow_dvd_iff_le_emultiplicity.mp (by exact_mod_cast hab)
  obtain ⟨k, hk⟩ := eval_add_sub_eval_sub_deriv_dvd_sq f a (b - a)
  rw [add_sub_cancel] at hk
  have heq : f.eval b - f.eval a = f.derivative.eval a * (b - a) + (b - a) ^ 2 * k := by
    rw [← hk]
    ring
  have h1 : (r : ℕ∞) ≤ emultiplicity (p : ℤ) (f.derivative.eval a * (b - a)) := by
    rw [emultiplicity_mul hp_prime, hs]
    have hsr : (r : ℕ∞) ≤ (s : ℕ∞) + ((r - s : ℕ) : ℕ∞) := by
      norm_cast
      omega
    exact hsr.trans (add_le_add le_rfl hab_em)
  have h2 : (r : ℕ∞) ≤ emultiplicity (p : ℤ) ((b - a) ^ 2 * k) := by
    rw [emultiplicity_mul hp_prime, emultiplicity_pow hp_prime]
    have hr2 : (r : ℕ∞) ≤ 2 * ((r - s : ℕ) : ℕ∞) := by
      norm_cast
      omega
    have hmul : (2 : ℕ∞) * ((r - s : ℕ) : ℕ∞) ≤ 2 * emultiplicity (p : ℤ) (b - a) :=
      mul_le_mul_right hab_em 2
    exact (hr2.trans hmul).trans le_self_add
  have hdvd : (p : ℤ) ^ r ∣ f.eval b - f.eval a :=
    pow_dvd_iff_le_emultiplicity.mpr (heq ▸ (le_min h1 h2).trans min_le_emultiplicity_add)
  exact_mod_cast hdvd

/-- **Generalized Hensel forward congruence** (`ℕ∞` form): if `2 * emultiplicity p (f'(a)) ≤ r`,
then `a ≡ b [ZMOD p ^ (r - (emultiplicity p (f'(a))).toNat)]` implies
`f(a) ≡ f(b) [ZMOD p ^ r]`. -/
theorem eval_modEq_of_modEq_of_le {p : ℕ} (hp : p.Prime) (f : ℤ[X]) {a b : ℤ} {r : ℕ}
    (hr : 2 * emultiplicity (p : ℤ) (f.derivative.eval a) ≤ r)
    (hab : a ≡ b [ZMOD p ^ (r - (emultiplicity (p : ℤ) (f.derivative.eval a)).toNat)]) :
    f.eval a ≡ f.eval b [ZMOD p ^ r] := by
  cases hs : emultiplicity (p : ℤ) (f.derivative.eval a) with
  | top =>
    simp [hs] at hr
  | coe s =>
    simp only [hs, ENat.toNat_natCast] at hab
    have hr' : 2 * s ≤ r := by
      rw [hs] at hr
      exact_mod_cast hr
    exact eval_modEq_of_modEq_of_emultiplicity_eq hp f hs hr' hab

/-- **Generalized Hensel congruence lifting** (explicit valuation `s`): if
`emultiplicity p (f'(a)) = s`, `2 * s + 1 ≤ r₀`, and the congruence equivalence holds at `r₀`,
then `a ≡ b [ZMOD p ^ (r - s)] ↔ f(a) ≡ f(b) [ZMOD p ^ r]` holds for all `r ≥ r₀`. -/
theorem modEq_iff_eval_modEq_of_base_of_emultiplicity_eq {p : ℕ} (hp : p.Prime) (f : ℤ[X])
    {a b : ℤ} {s r₀ : ℕ} (hs : emultiplicity (p : ℤ) (f.derivative.eval a) = s)
    (hr₀ : 2 * s + 1 ≤ r₀)
    (hbase : a ≡ b [ZMOD p ^ (r₀ - s)] ↔ f.eval a ≡ f.eval b [ZMOD p ^ r₀]) :
    ∀ r ≥ r₀, (a ≡ b [ZMOD p ^ (r - s)] ↔ f.eval a ≡ f.eval b [ZMOD p ^ r]) :=
  have ⟨hs1, hs2⟩ := emultiplicity_eq_coe.mp hs
  modEq_iff_eval_modEq_of_base_aux hp f hs1 hs2 hr₀ hbase

/-- **Generalized Hensel congruence lifting** (`ℕ∞` form): if `2 * emultiplicity p (f'(a)) + 1 ≤ r₀`
and the congruence equivalence holds at `r₀`, then it propagates to all `r ≥ r₀`. -/
theorem modEq_iff_eval_modEq_of_base {p : ℕ} (hp : p.Prime) (f : ℤ[X]) {a b : ℤ} {r₀ : ℕ}
    (hr₀ : 2 * emultiplicity (p : ℤ) (f.derivative.eval a) + 1 ≤ r₀)
    (hbase : a ≡ b [ZMOD p ^ (r₀ - (emultiplicity (p : ℤ) (f.derivative.eval a)).toNat)] ↔
      f.eval a ≡ f.eval b [ZMOD p ^ r₀]) :
    ∀ r ≥ r₀,
      (a ≡ b [ZMOD p ^ (r - (emultiplicity (p : ℤ) (f.derivative.eval a)).toNat)] ↔
        f.eval a ≡ f.eval b [ZMOD p ^ r]) := by
  cases hs : emultiplicity (p : ℤ) (f.derivative.eval a) with
  | top =>
    simp [hs] at hr₀
  | coe s =>
    simp only [hs, ENat.toNat_natCast] at hbase ⊢
    have hr₀' : 2 * s + 1 ≤ r₀ := by
      rw [hs] at hr₀
      exact_mod_cast hr₀
    exact modEq_iff_eval_modEq_of_base_of_emultiplicity_eq hp f hs hr₀' hbase

/-- **Simple-root congruence lifting**: if `emultiplicity p (f'(a)) = 0` and `a ≡ b [ZMOD p]`,
then `a ≡ b [ZMOD p ^ r] ↔ f(a) ≡ f(b) [ZMOD p ^ r]` for all `r ≥ 1`. -/
theorem modEq_iff_eval_modEq_of_emultiplicity_eq_zero {p : ℕ} (hp : p.Prime) (f : ℤ[X])
    {a b : ℤ} (hs : emultiplicity (p : ℤ) (f.derivative.eval a) = 0) (hab : a ≡ b [ZMOD p]) :
    ∀ r ≥ 1, (a ≡ b [ZMOD p ^ r] ↔ f.eval a ≡ f.eval b [ZMOD p ^ r]) := by
  have hs0 : emultiplicity (p : ℤ) (f.derivative.eval a) = (0 : ℕ) := by simpa using hs
  have hbase : a ≡ b [ZMOD p ^ (1 - 0)] ↔ f.eval a ≡ f.eval b [ZMOD p ^ 1] := by
    simp only [Nat.sub_zero, pow_one]
    exact ⟨fun _ ↦ eval_modEq_of_modEq f hab, fun _ ↦ hab⟩
  simpa only [Nat.sub_zero] using
    modEq_iff_eval_modEq_of_base_of_emultiplicity_eq hp f hs0 le_rfl hbase

/-- **Necessity of the lifting base condition**: for every prime `p`, the polynomial
`f(X) = X^2 + p(p - 1)X` satisfies `emultiplicity p (f'(0)) = 1` and `f(p) ≡ f(0) [ZMOD p ^ 3]`,
yet `p ≢ 0 [ZMOD p ^ 2]`. -/
theorem exists_counterexample_hensel_base {p : ℕ} (hp : p.Prime) :
    ∃ f : ℤ[X],
      f = X ^ 2 + C ((p : ℤ) * ((p : ℤ) - 1)) * X ∧
        emultiplicity (p : ℤ) (f.derivative.eval 0) = 1 ∧
        f.eval (p : ℤ) ≡ f.eval 0 [ZMOD p ^ 3] ∧
        ¬ ((p : ℤ) ≡ 0 [ZMOD p ^ 2]) := by
  refine ⟨X ^ 2 + C ((p : ℤ) * ((p : ℤ) - 1)) * X, rfl, ?_, ?_, ?_⟩
  · have hderiv : (X ^ 2 + C ((p : ℤ) * ((p : ℤ) - 1)) * X : ℤ[X]).derivative.eval 0 =
        (p : ℤ) * ((p : ℤ) - 1) := by
      simp
    rw [hderiv, ← ENat.natCast_one, emultiplicity_eq_coe, pow_one]
    refine ⟨dvd_mul_right _ _, ?_⟩
    rintro ⟨k, hk⟩
    have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hdiv : (p : ℤ) ∣ (p : ℤ) - 1 := by
      refine ⟨k, mul_left_cancel₀ hp0 ?_⟩
      rw [show (p : ℤ) ^ (1 + 1) * k = (p : ℤ) * ((p : ℤ) * k) by ring] at hk
      exact hk
    have h1 : (p : ℤ) ∣ 1 := by
      simpa using dvd_sub (dvd_refl (p : ℤ)) hdiv
    have hle : (p : ℤ) ≤ 1 := Int.le_of_dvd one_pos h1
    have h2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    omega
  · rw [Int.modEq_iff_dvd]
    have heval : (X ^ 2 + C ((p : ℤ) * ((p : ℤ) - 1)) * X : ℤ[X]).eval 0 -
        (X ^ 2 + C ((p : ℤ) * ((p : ℤ) - 1)) * X : ℤ[X]).eval (p : ℤ) = -((p : ℤ) ^ 3) := by
      simp
      ring
    rw [heval]
    exact ⟨-1, by ring⟩
  · rw [Int.modEq_zero_iff_dvd]
    intro h
    have hnat : p ^ 2 ∣ p := by exact_mod_cast h
    have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hnat
    have h2 : 2 ≤ p := hp.two_le
    nlinarith

end GeneralizedHensel

end Polynomial

end Papers.arxiv_2310_20226

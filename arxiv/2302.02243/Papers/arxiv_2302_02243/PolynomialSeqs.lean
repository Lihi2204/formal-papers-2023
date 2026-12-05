module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel B. Shapiro, "Divisibility Properties
   of Integer Sequences", arXiv:2302.02243, https://arxiv.org/abs/2302.02243. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_02243.Defs
public import Papers.arxiv_2302_02243.BinomidTriangle
public import PaperLib.RingTheory.Polynomial.IntValued
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial Binomid Sequences and Counterexample to Degree-2 Classification

Formalization of Subsection 4.3 of Daniel B. Shapiro's *Divisibility Properties for Integer
Sequences* (`arXiv:2302.02243`, `main.tex:1130-1166`), proved under standard Lean axioms:

* Equivalence between complex polynomials taking integer values on $\mathbb{Z}^+$ and elements of
  the canonical integer-valued polynomial ring `Polynomial.intValued ℤ ℚ`.
* Divisibility rigidity: an integer-valued polynomial $p$ of degree $d$ satisfying
  $p(n) \mid p(2n)$ for infinitely many $n \ge 1$ is a monomial $b x^d$ with $b \in \mathbb{Z}$.
* Binomidity of the Pascal column polynomials $C_m(x) = \binom{x + m - 1}{m}$ and Hoggatt
  polynomials $H_m(x) = \binom{m x}{m}$.
* Refutation of the claimed classification of degree $\le 2$ binomid polynomials with $f(1) = 1$
  (`main.tex:1159-1161`), witnessed by the degree-$2$ binomid polynomial $f(x) = -2x^2 + 3x$.
-/

public section

namespace Papers.arxiv_2302_02243

open Finset

/-! ### Integer-valued polynomials on positive integers -/

/-- A complex polynomial is integer-valued on positive integers if $p(n) \in \mathbb{Z}$ for
every $n \ge 1$. -/
def intValuedAtPos (p : Polynomial ℂ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ z : ℤ, p.eval (n : ℂ) = (z : ℂ)

/-- Unfolding equality for `intValuedAtPos`. -/
theorem intValuedAtPos_def (p : Polynomial ℂ) :
    intValuedAtPos p = ∀ n : ℕ, 1 ≤ n → ∃ z : ℤ, p.eval (n : ℂ) = (z : ℂ) := by rfl

/-- Unfolding equivalence for `intValuedAtPos`. -/
@[simp, grind =]
theorem intValuedAtPos_iff {p : Polynomial ℂ} :
    intValuedAtPos p ↔ ∀ n : ℕ, 1 ≤ n → ∃ z : ℤ, p.eval (n : ℂ) = (z : ℂ) := by rfl

/-- Integer sequence obtained by evaluating an integer-valued rational polynomial at `n : ℕ`. -/
noncomputable def polyEvalInt (p : Polynomial.intValued ℤ ℚ) (n : ℕ) : ℤ :=
  Polynomial.intValuedEvalAlgHom Int.cast_injective (n : ℤ) p

/-- Unfolding equality for `polyEvalInt`. -/
theorem polyEvalInt_def (p : Polynomial.intValued ℤ ℚ) (n : ℕ) :
    polyEvalInt p n = Polynomial.intValuedEvalAlgHom Int.cast_injective (n : ℤ) p := by rfl

/-- Rational cast of `polyEvalInt p n` agrees with polynomial evaluation at `(n : ℚ)`. -/
@[simp]
theorem cast_polyEvalInt (p : Polynomial.intValued ℤ ℚ) (n : ℕ) :
    (polyEvalInt p n : ℚ) = (p : Polynomial ℚ).eval (n : ℚ) := by
  rw [polyEvalInt_def]
  simpa using Polynomial.algebraMap_intValuedEvalAlgHom Int.cast_injective (n : ℤ) p

/-- Characterization of `polyEvalInt p n = z` via rational polynomial evaluation. -/
theorem polyEvalInt_eq_iff (p : Polynomial.intValued ℤ ℚ) (n : ℕ) (z : ℤ) :
    polyEvalInt p n = z ↔ (p : Polynomial ℚ).eval (n : ℚ) = (z : ℚ) :=
  ⟨fun h ↦ by rw [← cast_polyEvalInt, h],
   fun h ↦ Int.cast_injective (α := ℚ) (by rw [cast_polyEvalInt, h])⟩

private lemma descPochhammer_smeval_X {K : Type*} [CommRing K] (m : ℕ) :
    (descPochhammer ℤ m).smeval (Polynomial.X : Polynomial K) = descPochhammer K m := by
  rw [← Polynomial.eval₂_smulOneHom_eq_smeval, RingHom.eq_intCast' RingHom.smulOneHom]
  have hX : (Polynomial.X : Polynomial K) =
      (Polynomial.mapRingHom (Int.castRingHom K)) Polynomial.X := by simp
  conv_lhs => arg 2; rw [hX]
  rw [Polynomial.eval₂_intCastRingHom_X]
  simp [descPochhammer_map]

/-- Every complex polynomial taking integer values at all positive integers arises from an
integer-valued rational polynomial in `Polynomial.intValued ℤ ℚ`. -/
theorem exists_intValued_of_intValuedAtPos {p : Polynomial ℂ} (hp : intValuedAtPos p) :
    ∃ q : Polynomial.intValued ℤ ℚ, (q : Polynomial ℚ).map (algebraMap ℚ ℂ) = p := by
  let p₁ : Polynomial ℂ := p.comp (Polynomial.X + 1)
  have hp₁_nat : ∀ m : ℕ, ∃ z : ℤ, p₁.eval (m : ℂ) = (z : ℂ) := fun m ↦ by
    obtain ⟨z, hz⟩ := (intValuedAtPos_iff.mp hp) (m + 1) (by omega)
    exact ⟨z, by simp only [p₁, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one]; simpa [Nat.cast_add, Nat.cast_one] using hz⟩
  choose g hg using hp₁_nat
  let c : ℕ → ℤ := fun k ↦ ∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - j) * k.choose j * g j
  have hc : ∀ k : ℕ, ((Polynomial.stepFwdDiff ℂ 1)^[k] p₁).eval 0 = (c k : ℂ) := fun k ↦ by
    rw [Polynomial.eval_zero_iterate_stepFwdDiff_one]
    simp only [c, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast, zsmul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hg j]
  let q₁ : Polynomial ℚ :=
    ∑ k ∈ Finset.range (p₁.natDegree + 1), (c k : ℚ) • Ring.choose (Polynomial.X : Polynomial ℚ) k
  have hq₁_mem : q₁ ∈ Polynomial.intValued ℤ ℚ := by
    refine Subalgebra.sum_mem _ fun k _ ↦ ?_
    rw [show (c k : ℚ) • Ring.choose (Polynomial.X : Polynomial ℚ) k =
        c k • Ring.choose (Polynomial.X : Polynomial ℚ) k by
      simp [zsmul_eq_mul, Polynomial.smul_eq_C_mul]]
    exact Subalgebra.zsmul_mem _ (Polynomial.ringChoose_X_mem_intValued_int ℚ k) (c k)
  have hq₁_map : q₁.map (algebraMap ℚ ℂ) = p₁ := by
    rw [Polynomial.eq_sum_range_natDegree_ringChoose_X ℂ p₁]
    simp only [q₁, Polynomial.map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hc k, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, Polynomial.map_mul,
      Polynomial.map_C, map_intCast]
    congr 1
    apply mul_left_cancel₀
      (Polynomial.C_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))
    have hL : Polynomial.C (k.factorial : ℂ) *
        (Ring.choose (Polynomial.X : Polynomial ℚ) k).map (algebraMap ℚ ℂ) =
        descPochhammer ℂ k := by
      have h1 := Ring.descPochhammer_eq_factorial_smul_choose (Polynomial.X : Polynomial ℚ) k
      rw [descPochhammer_smeval_X, nsmul_eq_mul, ← Polynomial.C_eq_natCast] at h1
      have h2 := congr_arg (Polynomial.map (algebraMap ℚ ℂ)) h1
      rw [Polynomial.map_mul, Polynomial.map_C, map_natCast, descPochhammer_map] at h2
      exact h2.symm
    rw [hL, ← Polynomial.smul_eq_C_mul, TauCeti.factorial_smul_ringChoose_X_eq_descPochhammer ℂ k]
  let q : Polynomial ℚ := q₁.comp (Polynomial.X - 1)
  have hq_mem : q ∈ Polynomial.intValued ℤ ℚ := by
    rw [show q = q₁.comp (Polynomial.X + Polynomial.C (algebraMap ℤ ℚ (-1))) by
      simp [q, sub_eq_add_neg]]
    exact Polynomial.comp_X_add_C_algebraMap_mem_intValued hq₁_mem (-1)
  refine ⟨⟨q, hq_mem⟩, ?_⟩
  change q.map (algebraMap ℚ ℂ) = p
  rw [show q = q₁.comp (Polynomial.X - 1) from rfl, Polynomial.map_comp, hq₁_map]
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one, p₁, Polynomial.comp_assoc]
  rw [show (Polynomial.X + 1 : Polynomial ℂ).comp (Polynomial.X - 1) = Polynomial.X by simp,
    Polynomial.comp_X]

/-! ### Divisibility rigidity for integer-valued polynomials -/

private lemma coeff_comp_C_mul_X {R : Type*} [CommSemiring R] (p : Polynomial R) (a : R) (i : ℕ) :
    (p.comp (Polynomial.C a * Polynomial.X)).coeff i = a ^ i * p.coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.add_comp, Polynomial.coeff_add, hp, hq, mul_add]
  | monomial n c =>
    rw [Polynomial.monomial_comp, mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_monomial]
    by_cases h : i = n <;> simp [h, mul_comm]

private lemma abs_eval_le_sum_coeff_mul_pow (p : Polynomial ℚ) {d : ℕ}
    (hd : ∀ i, d ≤ i → p.coeff i = 0) {n : ℕ} (hn : 1 ≤ n) :
    |p.eval (n : ℚ)| ≤ (∑ i ∈ Finset.range d, |p.coeff i|) * (n : ℚ) ^ (d - 1) := by
  by_cases hp0 : p = 0
  · subst hp0; simp
  have hdeg : p.natDegree < d := by
    by_contra hle
    exact Polynomial.leadingCoeff_ne_zero.mpr hp0 (hd p.natDegree (not_lt.mp hle))
  rw [Polynomial.eval_eq_sum_range' hdeg]
  calc
    |∑ i ∈ Finset.range d, p.coeff i * (n : ℚ) ^ i|
        ≤ ∑ i ∈ Finset.range d, |p.coeff i * (n : ℚ) ^ i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range d, |p.coeff i| * (n : ℚ) ^ (d - 1) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ (n : ℚ) ^ i)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by exact_mod_cast hn : (1 : ℚ) ≤ n) (by omega)) (abs_nonneg _)
    _ = (∑ i ∈ Finset.range d, |p.coeff i|) * (n : ℚ) ^ (d - 1) := (Finset.sum_mul ..).symm

/-- If an integer-valued rational polynomial $p$ of degree $d$ satisfies $p(n) \mid p(2n)$ for
infinitely many positive integers $n$, then $p(x) = b x^d$ for some $b \in \mathbb{Z}$. -/
theorem eq_C_mul_X_pow_of_dvd_two_mul_infinite {p : Polynomial.intValued ℤ ℚ} {d : ℕ}
    (hd : (p : Polynomial ℚ).natDegree = d)
    (hinf : {n : ℕ | 1 ≤ n ∧ polyEvalInt p n ∣ polyEvalInt p (2 * n)}.Infinite) :
    ∃ b : ℤ, (p : Polynomial ℚ) = Polynomial.C (b : ℚ) * Polynomial.X ^ d := by
  set P : Polynomial ℚ := (p : Polynomial ℚ)
  by_cases hP0 : P = 0
  · exact ⟨0, by simp [hP0]⟩
  by_cases hd0 : d = 0
  · subst hd0
    have hPeq : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd
    refine ⟨polyEvalInt p 1, ?_⟩
    have h1 : (polyEvalInt p 1 : ℚ) = P.coeff 0 := by
      rw [cast_polyEvalInt]; change P.eval (1 : ℚ) = P.coeff 0; rw [hPeq]; simp
    rw [h1, pow_zero, mul_one]; exact hPeq
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
  let a : ℚ := P.coeff d
  have ha0 : a ≠ 0 := by simpa [a, ← hd] using Polynomial.leadingCoeff_ne_zero.mpr hP0
  have ha_pos : 0 < |a| := abs_pos.mpr ha0
  let R : Polynomial ℚ := P - Polynomial.C a * Polynomial.X ^ d
  have hR_coeff : ∀ i, d ≤ i → R.coeff i = 0 := fun i hi ↦ by
    simp only [R, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rcases eq_or_lt_of_le hi with rfl | hlt
    · simp [a]
    · simp [ne_of_gt hlt, Polynomial.coeff_eq_zero_of_natDegree_lt (hd.symm ▸ hlt)]
  let Q : Polynomial ℚ := P.comp (Polynomial.C 2 * Polynomial.X) - Polynomial.C (2 ^ d : ℚ) * P
  have hQ_coeff : ∀ i, Q.coeff i = ((2 : ℚ) ^ i - (2 : ℚ) ^ d) * P.coeff i := fun i ↦ by
    simp only [Q, Polynomial.coeff_sub, coeff_comp_C_mul_X, Polynomial.coeff_C_mul]; ring
  have hQ_hi : ∀ i, d ≤ i → Q.coeff i = 0 := fun i hi ↦ by
    rw [hQ_coeff]
    rcases eq_or_lt_of_le hi with rfl | hlt
    · ring
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hd.symm ▸ hlt), mul_zero]
  let MR : ℚ := ∑ i ∈ Finset.range d, |R.coeff i|
  let MQ : ℚ := ∑ i ∈ Finset.range d, |Q.coeff i|
  have hQ_root : ∀ n : ℕ, 1 ≤ n → polyEvalInt p n ∣ polyEvalInt p (2 * n) →
      MR + MQ < |a| * (n : ℚ) → Q.IsRoot (n : ℚ) := fun n hn hdvd hbig ↦ by
    have hR_le : |R.eval (n : ℚ)| ≤ MR * (n : ℚ) ^ (d - 1) :=
      abs_eval_le_sum_coeff_mul_pow R hR_coeff hn
    have hQ_le : |Q.eval (n : ℚ)| ≤ MQ * (n : ℚ) ^ (d - 1) :=
      abs_eval_le_sum_coeff_mul_pow Q hQ_hi hn
    have hP_split : P.eval (n : ℚ) = a * (n : ℚ) ^ d + R.eval (n : ℚ) := by
      simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]; ring
    have hpow_d : (n : ℚ) ^ d = (n : ℚ) * (n : ℚ) ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
    have hpow_pos : (0 : ℚ) < (n : ℚ) ^ (d - 1) := by positivity
    have hP_ge : (|a| * (n : ℚ) - MR) * (n : ℚ) ^ (d - 1) ≤ |P.eval (n : ℚ)| := by
      have htri := abs_sub_abs_le_abs_sub (a * (n : ℚ) ^ d) (-R.eval (n : ℚ))
      rw [sub_neg_eq_add, abs_neg, ← hP_split, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℚ) ≤ (n : ℚ) ^ d), hpow_d] at htri
      nlinarith
    have hQ_lt_P : |Q.eval (n : ℚ)| < |P.eval (n : ℚ)| := by nlinarith
    have hP_pos : 0 < |P.eval (n : ℚ)| := lt_of_le_of_lt (abs_nonneg _) hQ_lt_P
    obtain ⟨k, hk⟩ := hdvd
    have hQ_eq : Q.eval (n : ℚ) = ((k - (2 : ℤ) ^ d : ℤ) : ℚ) * P.eval (n : ℚ) := by
      have h1 : P.eval (2 * (n : ℚ)) = (k : ℚ) * P.eval (n : ℚ) := by
        have h2n : P.eval ((2 * n : ℕ) : ℚ) = (polyEvalInt p (2 * n) : ℚ) :=
          (cast_polyEvalInt p (2 * n)).symm
        have hn' : P.eval (n : ℚ) = (polyEvalInt p n : ℚ) := (cast_polyEvalInt p n).symm
        rw [Nat.cast_mul, Nat.cast_ofNat] at h2n; rw [h2n, hk, Int.cast_mul, mul_comm, hn']
      simp only [Q, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, Int.cast_sub, Int.cast_pow, Int.cast_ofNat]
      rw [h1]; ring
    rw [hQ_eq, abs_mul] at hQ_lt_P
    have habs_lt : |((k - (2 : ℤ) ^ d : ℤ) : ℚ)| < 1 := by nlinarith
    have hkd0 : k - (2 : ℤ) ^ d = 0 := by
      have ⟨h1, h2⟩ := abs_lt.mp (by exact_mod_cast habs_lt : |k - (2 : ℤ) ^ d| < 1); omega
    rw [Polynomial.IsRoot, hQ_eq, hkd0, Int.cast_zero, zero_mul]
  have hQ0 : Q = 0 := by
    by_contra hQne
    obtain ⟨N, hN⟩ := exists_nat_gt ((MR + MQ) / |a|)
    let S := {n : ℕ | 1 ≤ n ∧ polyEvalInt p n ∣ polyEvalInt p (2 * n)}
    have hroots_inf : (Set.image (fun n : ℕ ↦ (n : ℚ)) (S \ {n : ℕ | n ≤ N})).Infinite :=
      (hinf.sdiff (Set.finite_le_nat N)).image (Nat.cast_injective.injOn)
    have hroots_sub :
        Set.image (fun n : ℕ ↦ (n : ℚ)) (S \ {n : ℕ | n ≤ N}) ⊆ {x : ℚ | Q.IsRoot x} := by
      rintro x ⟨n, ⟨⟨hn1, hdvd⟩, hnN⟩, rfl⟩
      have hdiv : (MR + MQ) / |a| < (n : ℚ) :=
        lt_trans hN (Nat.cast_lt.mpr (Nat.lt_of_not_le hnN))
      exact hQ_root n hn1 hdvd (by have := (div_lt_iff₀ ha_pos).mp hdiv; linarith)
    have hroots_fin : {x : ℚ | Q.IsRoot x}.Finite :=
      (Q.roots.toFinset.finite_toSet).subset fun x hx ↦ by
        simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQne]; exact hx
    exact hroots_inf (hroots_fin.subset hroots_sub)
  have hP_eq : P = Polynomial.C a * Polynomial.X ^ d := by
    ext i
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hi : i = d
    · subst hi; simp [a]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hi h).elim, mul_zero]
      rcases lt_or_gt_of_ne hi with hlt | hgt
      · have h0 := congr_arg (fun f : Polynomial ℚ ↦ f.coeff i) hQ0
        rw [hQ_coeff, Polynomial.coeff_zero] at h0
        have h2ne : (2 : ℚ) ^ i - (2 : ℚ) ^ d ≠ 0 := by
          have : (2 : ℚ) ^ i < (2 : ℚ) ^ d := pow_lt_pow_right₀ (by norm_num) hlt; linarith
        exact (mul_eq_zero.mp h0).resolve_left h2ne
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (hd.symm ▸ hgt)
  refine ⟨polyEvalInt p 1, ?_⟩
  have h1 : (polyEvalInt p 1 : ℚ) = a := by
    rw [cast_polyEvalInt]; change P.eval (1 : ℚ) = a; rw [hP_eq]; simp
  rw [h1]; exact hP_eq

/-- Complex polynomial version of divisibility rigidity: if $p \in \mathbb{C}[x]$ is
integer-valued on positive integers with $\deg p = d$ and $p(n) \mid p(2n)$ in $\mathbb{Z}$ for
infinitely many $n \ge 1$, then $p(x) = b x^d$ for some $b \in \mathbb{Z}$. -/
theorem eq_C_mul_X_pow_of_dvd_two_mul_infinite_complex {p : Polynomial ℂ} {d : ℕ}
    (hp : intValuedAtPos p) (hd : p.natDegree = d)
    (hinf : {n : ℕ | 1 ≤ n ∧ ∃ a b : ℤ,
      p.eval (n : ℂ) = (a : ℂ) ∧ p.eval ((2 * n : ℕ) : ℂ) = (b : ℂ) ∧ a ∣ b}.Infinite) :
    ∃ b : ℤ, p = Polynomial.C (b : ℂ) * Polynomial.X ^ d := by
  obtain ⟨q, hq⟩ := exists_intValued_of_intValuedAtPos hp
  have hdeg : (q : Polynomial ℚ).natDegree = d := by
    rw [← hd, ← hq, Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective]
  have hinfQ : {n : ℕ | 1 ≤ n ∧ polyEvalInt q n ∣ polyEvalInt q (2 * n)}.Infinite := by
    refine hinf.mono ?_
    rintro n ⟨hn, a, b, ha, hb, hdvd⟩
    have heval : ∀ m : ℕ, ∀ z : ℤ, p.eval (m : ℂ) = (z : ℂ) → polyEvalInt q m = z :=
      fun m z hm ↦ Int.cast_injective (α := ℂ) (by
        have hm' : (m : ℂ) = algebraMap ℚ ℂ (m : ℚ) := by simp
        rw [← hm, ← hq, hm', Polynomial.eval_map, Polynomial.eval₂_at_apply, ← cast_polyEvalInt,
          map_intCast])
    exact ⟨hn, by rw [heval n a ha, heval (2 * n) b hb]; exact hdvd⟩
  obtain ⟨b, hb⟩ := eq_C_mul_X_pow_of_dvd_two_mul_infinite hdeg hinfQ
  exact ⟨b, by rw [← hq, hb]; simp⟩

/-! ### Pascal column polynomials `C_m(x)` and Hoggatt polynomials `H_m(x)` -/

/-- The $m$-th Pascal column polynomial $C_m(x) = \binom{x + m - 1}{m} \in \mathbb{Q}[x]$. -/
noncomputable def pascalColPoly (m : ℕ) : Polynomial ℚ :=
  Ring.choose (Polynomial.X + Polynomial.C ((m : ℚ) - 1)) m

/-- Unfolding equality for `pascalColPoly`. -/
theorem pascalColPoly_def (m : ℕ) :
    pascalColPoly m = Ring.choose (Polynomial.X + Polynomial.C ((m : ℚ) - 1)) m := by rfl

private lemma ringChoose_comp_eq (f : Polynomial ℚ) (m : ℕ) :
    (Ring.choose (Polynomial.X : Polynomial ℚ) m).comp f = Ring.choose f m := by
  simpa using Ring.map_choose (Polynomial.compRingHom f) (Polynomial.X : Polynomial ℚ) m

private lemma natDegree_ringChoose_X_rat (m : ℕ) :
    (Ring.choose (Polynomial.X : Polynomial ℚ) m).natDegree = m := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose (Polynomial.X : Polynomial ℚ) m
  rw [descPochhammer_smeval_X, nsmul_eq_mul, ← Polynomial.C_eq_natCast] at h1
  have hdeg := congr_arg Polynomial.natDegree h1.symm
  rw [Polynomial.natDegree_C_mul (by positivity), descPochhammer_natDegree] at hdeg
  exact hdeg

/-- Every Pascal column polynomial $C_m(x)$ belongs to `Polynomial.intValued ℤ ℚ`. -/
theorem pascalColPoly_mem_intValued (m : ℕ) : pascalColPoly m ∈ Polynomial.intValued ℤ ℚ := by
  rw [pascalColPoly_def, ← ringChoose_comp_eq,
    show Polynomial.X + Polynomial.C ((m : ℚ) - 1) =
      Polynomial.X + Polynomial.C (algebraMap ℤ ℚ ((m : ℤ) - 1)) by simp]
  exact Polynomial.comp_X_add_C_algebraMap_mem_intValued
    (Polynomial.ringChoose_X_mem_intValued_int ℚ m) ((m : ℤ) - 1)

/-- The degree of $C_m(x) = \binom{x + m - 1}{m}$ is $m$. -/
theorem natDegree_pascalColPoly (m : ℕ) : (pascalColPoly m).natDegree = m := by
  rw [pascalColPoly_def, ← ringChoose_comp_eq, Polynomial.natDegree_comp,
    natDegree_ringChoose_X_rat m, Polynomial.natDegree_X_add_C, mul_one]

/-- Evaluation of $C_m(x)$ at any positive integer $n \ge 1$ agrees with `pascalCol m n`. -/
theorem eval_nat_pascalColPoly (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (pascalColPoly m).eval (n : ℚ) = (pascalCol m n : ℚ) := by
  rw [pascalColPoly_def]
  have hev : (Ring.choose (Polynomial.X + Polynomial.C ((m : ℚ) - 1)) m).eval (n : ℚ) =
      Ring.choose ((n : ℚ) + ((m : ℚ) - 1)) m := by
    have h := Ring.map_choose (Polynomial.evalRingHom (n : ℚ))
      (Polynomial.X + Polynomial.C ((m : ℚ) - 1)) m
    simpa [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] using h
  rw [hev, pascalCol_apply,
    show (n : ℚ) + ((m : ℚ) - 1) = ((n + m - 1 : ℕ) : ℚ) by
      rw [Nat.cast_sub (by omega : 1 ≤ n + m), Nat.cast_add, Nat.cast_one]; ring,
    Ring.choose_natCast]
  norm_cast

/-- Normalization $C_m(1) = 1$. -/
theorem eval_one_pascalColPoly (m : ℕ) : (pascalColPoly m).eval 1 = 1 := by
  have h := eval_nat_pascalColPoly m le_rfl
  rw [Nat.cast_one, pascalCol_apply, show 1 + m - 1 = m by omega, Nat.choose_self] at h
  simpa using h

/-- Every Pascal column polynomial $C_m(x)$ defines a binomid integer sequence. -/
theorem isBinomid_pascalColPoly (m : ℕ) :
    IsBinomid (polyEvalInt ⟨pascalColPoly m, pascalColPoly_mem_intValued m⟩) := by
  let p : Polynomial.intValued ℤ ℚ := ⟨pascalColPoly m, pascalColPoly_mem_intValued m⟩
  have hval : ∀ n, 1 ≤ n → polyEvalInt p n = pascalCol m n := fun n hn ↦
    (polyEvalInt_eq_iff p n (pascalCol m n)).mpr (eval_nat_pascalColPoly m hn)
  have hfac : ∀ n, binomidFactorial (polyEvalInt p) n = binomidFactorial (pascalCol m) n :=
    fun n ↦ by
      rw [binomidFactorial_eq_prod_Icc, binomidFactorial_eq_prod_Icc]
      exact Finset.prod_congr rfl fun j hj ↦ hval j (Finset.mem_Icc.mp hj).1
  rw [isBinomid_iff_factorial_dvd]
  have hbin := isBinomid_iff_factorial_dvd.mp (isBinomid_pascalCol m)
  exact ⟨isNeverZero_iff.mpr fun n hn ↦ by rw [hval n hn]; exact hbin.1.ne_zero hn,
    fun n k hk ↦ by rw [hfac, hfac, hfac]; exact hbin.2 n k hk⟩

/-- The $m$-th Hoggatt polynomial $H_m(x) = \binom{m x}{m} \in \mathbb{Q}[x]$. -/
noncomputable def hoggattPoly (m : ℕ) : Polynomial ℚ :=
  Ring.choose ((m : ℚ) • Polynomial.X) m

/-- Unfolding equality for `hoggattPoly`. -/
theorem hoggattPoly_def (m : ℕ) :
    hoggattPoly m = Ring.choose ((m : ℚ) • Polynomial.X) m := by rfl

/-- Every Hoggatt polynomial $H_m(x)$ belongs to `Polynomial.intValued ℤ ℚ`. -/
theorem hoggattPoly_mem_intValued (m : ℕ) : hoggattPoly m ∈ Polynomial.intValued ℤ ℚ := by
  rw [hoggattPoly_def, ← ringChoose_comp_eq]
  have hmX : (m : ℚ) • Polynomial.X ∈ Polynomial.intValued ℤ ℚ := by
    rw [Polynomial.smul_eq_C_mul, show (m : ℚ) = algebraMap ℤ ℚ (m : ℤ) by simp]
    exact Subalgebra.mul_mem _ (Polynomial.C_algebraMap_mem_intValued (m : ℤ))
      Polynomial.X_mem_intValued
  exact Polynomial.comp_mem_intValued (Polynomial.ringChoose_X_mem_intValued_int ℚ m) hmX

/-- The degree of $H_m(x) = \binom{m x}{m}$ is $m$. -/
theorem natDegree_hoggattPoly (m : ℕ) : (hoggattPoly m).natDegree = m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [hoggattPoly_def]
  · rw [hoggattPoly_def, ← ringChoose_comp_eq, Polynomial.natDegree_comp,
      natDegree_ringChoose_X_rat m, Polynomial.smul_eq_C_mul,
      Polynomial.natDegree_C_mul (Nat.cast_ne_zero.mpr hm0), Polynomial.natDegree_X, mul_one]

/-- Evaluation of $H_m(x)$ at any natural number $n$ is $\binom{m n}{m}$. -/
theorem eval_nat_hoggattPoly (m n : ℕ) :
    (hoggattPoly m).eval (n : ℚ) = (Nat.choose (m * n) m : ℚ) := by
  rw [hoggattPoly_def]
  have hev : (Ring.choose ((m : ℚ) • Polynomial.X) m).eval (n : ℚ) =
      Ring.choose ((m : ℚ) * (n : ℚ)) m := by
    simpa [Polynomial.smul_eq_C_mul] using
      Ring.map_choose (Polynomial.evalRingHom (n : ℚ)) ((m : ℚ) • Polynomial.X) m
  rw [hev, ← Nat.cast_mul, Ring.choose_natCast]

/-- Normalization $H_m(1) = 1$. -/
theorem eval_one_hoggattPoly (m : ℕ) : (hoggattPoly m).eval 1 = 1 := by
  simpa using eval_nat_hoggattPoly m 1

private lemma binomidFactorial_hoggattPoly_mul (m n : ℕ) :
    binomidFactorial (polyEvalInt ⟨hoggattPoly m, hoggattPoly_mem_intValued m⟩) n *
      ((Nat.factorial m : ℤ) ^ n) = (Nat.factorial (m * n) : ℤ) := by
  let p : Polynomial.intValued ℤ ℚ := ⟨hoggattPoly m, hoggattPoly_mem_intValued m⟩
  have hval : ∀ k : ℕ, polyEvalInt p k = (Nat.choose (m * k) m : ℤ) := fun k ↦
    (polyEvalInt_eq_iff p k _).mpr (by simpa using eval_nat_hoggattPoly m k)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [binomidFactorial_succ, pow_succ, hval (n + 1)]
    have hmul : (Nat.choose (m * (n + 1)) m : ℤ) * (Nat.factorial m : ℤ) *
        (Nat.factorial (m * n) : ℤ) = (Nat.factorial (m * (n + 1)) : ℤ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial (show m ≤ m * (n + 1) by nlinarith)
      rw [show m * (n + 1) - m = m * n by rw [Nat.mul_add, mul_one, Nat.add_sub_cancel]] at hnat
      exact_mod_cast hnat
    calc
      binomidFactorial (polyEvalInt p) n * (Nat.choose (m * (n + 1)) m : ℤ) *
          ((Nat.factorial m : ℤ) ^ n * (Nat.factorial m : ℤ))
          = (Nat.choose (m * (n + 1)) m : ℤ) * (Nat.factorial m : ℤ) *
              (binomidFactorial (polyEvalInt p) n * (Nat.factorial m : ℤ) ^ n) := by ring
      _ = (Nat.choose (m * (n + 1)) m : ℤ) * (Nat.factorial m : ℤ) *
            (Nat.factorial (m * n) : ℤ) := by rw [ih]
      _ = (Nat.factorial (m * (n + 1)) : ℤ) := hmul

/-- Generalized factorial of the Hoggatt polynomial:
$\langle n \rangle_{H_m}! = (m n)! / (m!)^n$. -/
theorem binomidFactorial_hoggattPoly (m n : ℕ) :
    binomidFactorial (polyEvalInt ⟨hoggattPoly m, hoggattPoly_mem_intValued m⟩) n =
      (Nat.factorial (m * n) : ℤ) / ((Nat.factorial m : ℤ) ^ n) := by
  have hden : ((Nat.factorial m : ℤ) ^ n) ≠ 0 :=
    pow_ne_zero n (Int.natCast_ne_zero.mpr (Nat.factorial_ne_zero m))
  rw [← binomidFactorial_hoggattPoly_mul m n, Int.mul_ediv_cancel _ hden]

/-- Generalized binomial coefficients of the Hoggatt polynomial:
$\binom{n}{k}_{H_m} = \binom{m n}{m k}$ for $k \le n$. -/
theorem binomidCoeff_hoggattPoly (m : ℕ) {n k : ℕ} (hk : k ≤ n) :
    binomidCoeff (polyEvalInt ⟨hoggattPoly m, hoggattPoly_mem_intValued m⟩) n k =
      (Nat.choose (m * n) (m * k) : ℚ) := by
  let f := polyEvalInt ⟨hoggattPoly m, hoggattPoly_mem_intValued m⟩
  have hmul : ∀ r : ℕ, (binomidFactorial f r : ℚ) =
      (Nat.factorial (m * r) : ℚ) / ((Nat.factorial m : ℚ) ^ r) := fun r ↦
    eq_div_of_mul_eq (by positivity) (by exact_mod_cast binomidFactorial_hoggattPoly_mul m r)
  have hchoose : (Nat.choose (m * n) (m * k) : ℚ) * (Nat.factorial (m * k) : ℚ) *
      (Nat.factorial (m * (n - k)) : ℚ) = (Nat.factorial (m * n) : ℚ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.mul_le_mul_left m hk)
    rw [← Nat.mul_sub] at hnat; exact_mod_cast hnat
  have hpow : (Nat.factorial m : ℚ) ^ k * (Nat.factorial m : ℚ) ^ (n - k) =
      (Nat.factorial m : ℚ) ^ n := by rw [← pow_add, Nat.add_sub_of_le hk]
  rw [binomidCoeff_of_le hk, hmul n, hmul k, hmul (n - k), ← hchoose]
  have hne : ∀ t : ℕ, (Nat.factorial t : ℚ) ≠ 0 := fun _ ↦ by positivity
  have hpn : ∀ r : ℕ, (Nat.factorial m : ℚ) ^ r ≠ 0 := fun _ ↦ by positivity
  field_simp [hne (m * k), hne (m * (n - k)), hpn n, hpn k, hpn (n - k)]
  rw [mul_assoc, hpow]

/-- Every Hoggatt polynomial $H_m(x) = \binom{m x}{m}$ defines a binomid integer sequence. -/
theorem isBinomid_hoggattPoly (m : ℕ) :
    IsBinomid (polyEvalInt ⟨hoggattPoly m, hoggattPoly_mem_intValued m⟩) := by
  let p : Polynomial.intValued ℤ ℚ := ⟨hoggattPoly m, hoggattPoly_mem_intValued m⟩
  rw [isBinomid_iff]
  refine ⟨isNeverZero_iff.mpr fun n hn ↦ ?_, fun n k hk ↦
    ⟨(Nat.choose (m * n) (m * k) : ℤ), by rw [binomidCoeff_hoggattPoly m hk]; norm_cast⟩⟩
  have hval : polyEvalInt p n = (Nat.choose (m * n) m : ℤ) :=
    (polyEvalInt_eq_iff p n _).mpr (by simpa using eval_nat_hoggattPoly m n)
  rw [hval, Int.natCast_ne_zero]
  exact Nat.ne_of_gt (Nat.choose_pos (Nat.le_mul_of_pos_right m hn))

/-! ### Case-2 Refutation of the Degree-2 Classification Claim -/

/-- Counterexample polynomial $f(x) = -2 x^2 + 3 x = x(3 - 2x) \in \mathrm{Int}(\mathbb{Z})$
refuting the claimed classification of degree $\le 2$ binomid polynomials with $f(1) = 1$. -/
noncomputable def binomidPolyCounterexample : Polynomial.intValued ℤ ℚ :=
  ⟨-2 * Polynomial.X ^ 2 + 3 * Polynomial.X, by
    rw [show (-2 * Polynomial.X ^ 2 + 3 * Polynomial.X : Polynomial ℚ) =
        Polynomial.C (algebraMap ℤ ℚ (-2)) * Polynomial.X ^ 2 +
          Polynomial.C (algebraMap ℤ ℚ 3) * Polynomial.X by simp [Polynomial.C_ofNat]]
    exact Subalgebra.add_mem _
      (Subalgebra.mul_mem _ (Polynomial.C_algebraMap_mem_intValued (-2))
        (Subalgebra.pow_mem _ Polynomial.X_mem_intValued 2))
      (Subalgebra.mul_mem _ (Polynomial.C_algebraMap_mem_intValued 3)
        Polynomial.X_mem_intValued)⟩

/-- Underlying rational polynomial of `binomidPolyCounterexample`. -/
theorem coe_binomidPolyCounterexample :
    (binomidPolyCounterexample : Polynomial ℚ) = -2 * Polynomial.X ^ 2 + 3 * Polynomial.X := by
  rfl

/-- Evaluation of `binomidPolyCounterexample` at any `n : ℕ`. -/
@[simp]
theorem polyEvalInt_binomidPolyCounterexample (n : ℕ) :
    polyEvalInt binomidPolyCounterexample n = -2 * (n : ℤ) ^ 2 + 3 * (n : ℤ) := by
  rw [polyEvalInt_eq_iff, coe_binomidPolyCounterexample]; simp

/-- The counterexample polynomial has degree $2$. -/
theorem natDegree_binomidPolyCounterexample :
    (binomidPolyCounterexample : Polynomial ℚ).natDegree = 2 := by
  rw [coe_binomidPolyCounterexample,
    show (-2 * Polynomial.X ^ 2 + 3 * Polynomial.X : Polynomial ℚ) =
      Polynomial.C (-2 : ℚ) * Polynomial.X ^ 2 + Polynomial.C (3 : ℚ) * Polynomial.X by
      simp [Polynomial.C_ofNat],
    Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · rw [Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X_pow]
  · rw [Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X,
      Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X_pow]; omega

/-- The counterexample polynomial satisfies $f(1) = 1$. -/
theorem eval_one_binomidPolyCounterexample :
    (binomidPolyCounterexample : Polynomial ℚ).eval 1 = 1 := by
  rw [coe_binomidPolyCounterexample]; norm_num

/-- The counterexample polynomial is never zero on positive integers. -/
theorem isNeverZero_binomidPolyCounterexample :
    IsNeverZero (polyEvalInt binomidPolyCounterexample) := by
  rw [isNeverZero_iff]; intro n hn
  rw [polyEvalInt_binomidPolyCounterexample,
    show -2 * (n : ℤ) ^ 2 + 3 * (n : ℤ) = (n : ℤ) * (3 - 2 * (n : ℤ)) by ring]
  exact mul_ne_zero (by omega) (by omega)

private lemma nat_two_mul_factorial {m : ℕ} (hm : 1 ≤ m) :
    2 * m * (2 * m - 1) * Nat.factorial (2 * m - 2) = Nat.factorial (2 * m) := by
  have h1 : 2 * m = (2 * m - 1) + 1 := by omega
  have h2 : 2 * m - 1 = (2 * m - 2) + 1 := by omega
  conv_rhs => rw [h1, Nat.factorial_succ, ← h1]
  conv_rhs => arg 2; rw [h2, Nat.factorial_succ, ← h2]
  ring

/-- Closed factorial identity for $f(x) = -2x^2 + 3x$:
$\langle m \rangle_f! \cdot 2^{m - 1} = (-1)^{m - 1} m (2m - 2)!$ for all $m \ge 1$. -/
theorem binomidFactorial_binomidPolyCounterexample {m : ℕ} (hm : 1 ≤ m) :
    binomidFactorial (polyEvalInt binomidPolyCounterexample) m * (2 : ℤ) ^ (m - 1) =
      (-1 : ℤ) ^ (m - 1) * (m : ℤ) * (Nat.factorial (2 * m - 2) : ℤ) := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [binomidFactorial_succ, polyEvalInt_binomidPolyCounterexample]
    have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hfac2 : (Nat.factorial (2 * (k + 1) - 2) : ℤ) =
        (2 * k : ℤ) * (2 * k - 1 : ℤ) * (Nat.factorial (2 * k - 2) : ℤ) := by
      have hcast : (Nat.factorial (2 * k) : ℤ) =
          ((2 * k : ℕ) : ℤ) * ((2 * k - 1 : ℕ) : ℤ) * (Nat.factorial (2 * k - 2) : ℤ) := by
        exact_mod_cast (nat_two_mul_factorial hk1).symm
      rw [show 2 * (k + 1) - 2 = 2 * k by omega, hcast,
        Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have hpow2 : (2 : ℤ) ^ (k + 1 - 1) = (2 : ℤ) ^ (k - 1) * 2 := by
      rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ]
    have hpow1 : (-1 : ℤ) ^ (k + 1 - 1) = (-1 : ℤ) ^ (k - 1) * (-1) := by
      rw [show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ]
    rw [binomidFactorial_succ, polyEvalInt_binomidPolyCounterexample, hpow2, hpow1, hfac2]
    have hstep : binomidFactorial (polyEvalInt binomidPolyCounterexample) k *
          (-2 * ((k + 1 : ℕ) : ℤ) ^ 2 + 3 * ((k + 1 : ℕ) : ℤ)) * ((2 : ℤ) ^ (k - 1) * 2) =
        (binomidFactorial (polyEvalInt binomidPolyCounterexample) k * (2 : ℤ) ^ (k - 1)) *
          (2 * (-2 * ((k + 1 : ℕ) : ℤ) ^ 2 + 3 * ((k + 1 : ℕ) : ℤ))) := by ring
    rw [hstep, ih hk1]; push_cast; ring

private lemma nat_binom_counterexample_identity {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    2 * a * b * Nat.factorial (2 * a - 2) * Nat.factorial (2 * b - 2) *
        ((2 * a - 1) * Nat.choose (2 * a + 2 * b - 2) (2 * a) +
          (2 * b - 1) * Nat.choose (2 * a + 2 * b - 2) (2 * b)) =
      (a + b) * Nat.factorial (2 * a + 2 * b - 2) := by
  have hterm : ∀ x y : ℕ, 1 ≤ x → 1 ≤ y →
      2 * x * y * Nat.factorial (2 * x - 2) * Nat.factorial (2 * y - 2) *
          ((2 * x - 1) * Nat.choose (2 * x + 2 * y - 2) (2 * x)) =
        y * Nat.factorial (2 * x + 2 * y - 2) := fun x y hx hy ↦ by
    have hch := Nat.choose_mul_factorial_mul_factorial (show 2 * x ≤ 2 * x + 2 * y - 2 by omega)
    rw [show 2 * x + 2 * y - 2 - 2 * x = 2 * y - 2 by omega] at hch
    calc
      _ = y * (Nat.choose (2 * x + 2 * y - 2) (2 * x) *
            (2 * x * (2 * x - 1) * Nat.factorial (2 * x - 2)) * Nat.factorial (2 * y - 2)) := by
          ring
      _ = y * Nat.factorial (2 * x + 2 * y - 2) := by rw [nat_two_mul_factorial hx, hch]
  rw [mul_add, hterm a b ha hb]
  have hsym := hterm b a hb ha
  rw [show 2 * b + 2 * a - 2 = 2 * a + 2 * b - 2 by omega] at hsym
  have h2 : 2 * a * b * Nat.factorial (2 * a - 2) * Nat.factorial (2 * b - 2) *
      ((2 * b - 1) * Nat.choose (2 * a + 2 * b - 2) (2 * b)) =
      a * Nat.factorial (2 * a + 2 * b - 2) := by
    rw [← hsym]; ring
  rw [h2]; ring

/-- Explicit integer formula for interior nomid coefficients of $f(x) = -2x^2 + 3x$ when
$a, b \ge 1$. -/
theorem binomidCoeff_binomidPolyCounterexample {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    binomidCoeff (polyEvalInt binomidPolyCounterexample) (a + b) a =
      -((((2 * a - 1) * Nat.choose (2 * a + 2 * b - 2) (2 * a) +
        (2 * b - 1) * Nat.choose (2 * a + 2 * b - 2) (2 * b) : ℕ) : ℤ) : ℚ) := by
  let f := polyEvalInt binomidPolyCounterexample
  let C : ℕ := (2 * a - 1) * Nat.choose (2 * a + 2 * b - 2) (2 * a) +
    (2 * b - 1) * Nat.choose (2 * a + 2 * b - 2) (2 * b)
  have hFa := binomidFactorial_binomidPolyCounterexample ha
  have hFb := binomidFactorial_binomidPolyCounterexample hb
  have hFab := binomidFactorial_binomidPolyCounterexample (show 1 ≤ a + b by omega)
  have hpow2 : (2 : ℤ) ^ (a + b - 1) = 2 * (2 : ℤ) ^ (a - 1) * (2 : ℤ) ^ (b - 1) := by
    rw [← pow_succ', ← pow_add, show a - 1 + 1 + (b - 1) = a + b - 1 by omega]
  have hpow1 : (-1 : ℤ) ^ (a + b - 1) = -((-1 : ℤ) ^ (a - 1) * (-1 : ℤ) ^ (b - 1)) := by
    rw [← pow_add, show a + b - 1 = (a - 1 + (b - 1)) + 1 by omega, pow_succ]; ring
  have hnatZ : (2 : ℤ) * (a : ℤ) * (b : ℤ) * (Nat.factorial (2 * a - 2) : ℤ) *
      (Nat.factorial (2 * b - 2) : ℤ) * (C : ℤ) =
      ((a : ℤ) + (b : ℤ)) * (Nat.factorial (2 * (a + b) - 2) : ℤ) := by
    rw [show 2 * (a + b) - 2 = 2 * a + 2 * b - 2 by omega]
    exact_mod_cast nat_binom_counterexample_identity ha hb
  have hint_mul : binomidFactorial f (a + b) * (2 : ℤ) ^ (a + b - 1) =
      binomidFactorial f a * binomidFactorial f b * (-(C : ℤ)) * (2 : ℤ) ^ (a + b - 1) := by
    calc
      binomidFactorial f (a + b) * (2 : ℤ) ^ (a + b - 1)
          = (-1 : ℤ) ^ (a + b - 1) * ((a + b : ℕ) : ℤ) *
              (Nat.factorial (2 * (a + b) - 2) : ℤ) := hFab
      _ = -((-1 : ℤ) ^ (a - 1) * (-1 : ℤ) ^ (b - 1)) *
            (((a : ℤ) + (b : ℤ)) * (Nat.factorial (2 * (a + b) - 2) : ℤ)) := by
          rw [hpow1]; push_cast; ring
      _ = 2 * ((-1 : ℤ) ^ (a - 1) * (a : ℤ) * (Nat.factorial (2 * a - 2) : ℤ)) *
            ((-1 : ℤ) ^ (b - 1) * (b : ℤ) * (Nat.factorial (2 * b - 2) : ℤ)) * (-(C : ℤ)) := by
          rw [← hnatZ]; ring
      _ = binomidFactorial f a * binomidFactorial f b * (-(C : ℤ)) *
            (2 * (2 : ℤ) ^ (a - 1) * (2 : ℤ) ^ (b - 1)) := by rw [← hFa, ← hFb]; ring
      _ = binomidFactorial f a * binomidFactorial f b * (-(C : ℤ)) * (2 : ℤ) ^ (a + b - 1) := by
          rw [← hpow2]
  have hint :
      binomidFactorial f (a + b) = binomidFactorial f a * binomidFactorial f b * (-(C : ℤ)) :=
    mul_right_cancel₀ (pow_ne_zero _ (by norm_num)) hint_mul
  have hden : (binomidFactorial f a : ℚ) * (binomidFactorial f b : ℚ) ≠ 0 :=
    mul_ne_zero
      (Int.cast_ne_zero.mpr (isNeverZero_binomidPolyCounterexample.binomidFactorial_ne_zero a))
      (Int.cast_ne_zero.mpr (isNeverZero_binomidPolyCounterexample.binomidFactorial_ne_zero b))
  rw [binomidCoeff_of_le (Nat.le_add_right a b), Nat.add_sub_cancel_left,
    show (binomidFactorial f (a + b) : ℚ) =
      ((binomidFactorial f a : ℚ) * (binomidFactorial f b : ℚ)) * (-(C : ℚ)) by
        exact_mod_cast hint,
    mul_div_cancel_left₀ _ hden]
  norm_cast

/-- The degree-$2$ polynomial $f(x) = -2x^2 + 3x$ defines a binomid integer sequence. -/
theorem isBinomid_binomidPolyCounterexample :
    IsBinomid (polyEvalInt binomidPolyCounterexample) := by
  rw [isBinomid_iff]
  refine ⟨isNeverZero_binomidPolyCounterexample, fun n k hk ↦ ?_⟩
  rcases eq_or_ne k 0 with rfl | hk0
  · exact ⟨1, by
      rw [binomidCoeff_zero_right (isNeverZero_binomidPolyCounterexample.upTo n)]; norm_cast⟩
  rcases eq_or_ne k n with rfl | hkn
  · exact ⟨1, by rw [binomidCoeff_self (isNeverZero_binomidPolyCounterexample.upTo k)]; norm_cast⟩
  refine ⟨-(((2 * k - 1) * Nat.choose (2 * k + 2 * (n - k) - 2) (2 * k) +
      (2 * (n - k) - 1) * Nat.choose (2 * k + 2 * (n - k) - 2) (2 * (n - k)) : ℕ) : ℤ), ?_⟩
  conv_lhs => rw [← Nat.add_sub_of_le hk]
  simpa using binomidCoeff_binomidPolyCounterexample (Nat.one_le_iff_ne_zero.mpr hk0) (by omega)

private lemma binomidPolyCounterexample_notMem_list :
    (binomidPolyCounterexample : Polynomial ℚ) ∉
      ({1, Polynomial.X, pascalColPoly 2, Polynomial.X ^ 2, hoggattPoly 2} :
        Set (Polynomial ℚ)) := by
  intro hmem
  have hev2 : (binomidPolyCounterexample : Polynomial ℚ).eval 2 = -2 := by
    rw [coe_binomidPolyCounterexample]; norm_num
  have hC2 : (pascalColPoly 2).eval 2 = 3 := by
    have h := eval_nat_pascalColPoly 2 (n := 2) (by omega)
    rw [pascalCol_apply] at h; norm_num [Nat.choose] at h ⊢; exact h
  have hH2 : (hoggattPoly 2).eval 2 = 6 := by
    have h := eval_nat_hoggattPoly 2 2; norm_num [Nat.choose] at h ⊢; exact h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h | h | h | h | h <;>
    have h2 := congr_arg (Polynomial.eval (2 : ℚ)) h <;>
    rw [hev2] at h2 <;> norm_num [hC2, hH2] at h2

/-- Disproof over `Polynomial.intValued ℤ ℚ` of the claimed classification of degree $\le 2$
binomid polynomials with $f(1) = 1$: the polynomial $f(x) = -2x^2 + 3x$ satisfies all hypotheses
yet is not among $1, x, \binom{x+1}{2}, x^2, \binom{2x}{2}$. -/
theorem not_deg_le_two_binomid_classification :
    ¬ (∀ p : Polynomial.intValued ℤ ℚ,
      (p : Polynomial ℚ).eval 1 = 1 →
      (p : Polynomial ℚ).natDegree ≤ 2 →
      IsBinomid (polyEvalInt p) →
      (p : Polynomial ℚ) ∈
        ({1, Polynomial.X, pascalColPoly 2, Polynomial.X ^ 2, hoggattPoly 2} :
          Set (Polynomial ℚ))) := fun hclass ↦
  binomidPolyCounterexample_notMem_list
    (hclass binomidPolyCounterexample eval_one_binomidPolyCounterexample
      (le_of_eq natDegree_binomidPolyCounterexample) isBinomid_binomidPolyCounterexample)

/-- Disproof over `Polynomial ℂ` of the claimed classification of degree $\le 2$ binomid
polynomials with $f(1) = 1$, retaining `intValuedAtPos`, normalization, degree bound, and
binomidity (including `IsNeverZero`). -/
theorem not_deg_le_two_binomid_classification_complex :
    ¬ (∀ p : Polynomial ℂ, ∀ f : ℕ → ℤ,
      intValuedAtPos p →
      (∀ n : ℕ, 1 ≤ n → p.eval (n : ℂ) = (f n : ℂ)) →
      p.eval 1 = 1 →
      p.natDegree ≤ 2 →
      IsBinomid f →
      p ∈ ({1, Polynomial.X, Polynomial.C ((1 : ℂ) / 2) * Polynomial.X * (Polynomial.X + 1),
        Polynomial.X ^ 2, Polynomial.X * (2 * Polynomial.X - 1)} : Set (Polynomial ℂ))) := by
  intro hclass
  let pC : Polynomial ℂ := -2 * Polynomial.X ^ 2 + 3 * Polynomial.X
  let f : ℕ → ℤ := polyEvalInt binomidPolyCounterexample
  have hp_eq : pC = (binomidPolyCounterexample : Polynomial ℚ).map (algebraMap ℚ ℂ) := by
    rw [coe_binomidPolyCounterexample]; simp [pC]
  have hf_eval : ∀ n : ℕ, 1 ≤ n → pC.eval (n : ℂ) = (f n : ℂ) := fun n _ ↦ by
    simp only [pC, f, polyEvalInt_binomidPolyCounterexample, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_ofNat, Polynomial.eval_pow,
      Polynomial.eval_X]
    push_cast; ring
  have hp_deg : pC.natDegree ≤ 2 := by
    rw [hp_eq, Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective]
    exact le_of_eq natDegree_binomidPolyCounterexample
  have hmem := hclass pC f (intValuedAtPos_iff.mpr fun n hn ↦ ⟨f n, hf_eval n hn⟩) hf_eval
    (by simp [pC]; norm_num) hp_deg isBinomid_binomidPolyCounterexample
  have hev2 : pC.eval (2 : ℂ) = -2 := by simp [pC]; norm_num
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h | h | h | h | h <;>
    have h2 := congr_arg (Polynomial.eval (2 : ℂ)) h <;>
    rw [hev2] at h2 <;> norm_num at h2

/-- Non-vacuity witness for the degree $\le 2$ binomid polynomial classification hypotheses: both
$x^2$ (inside the claimed list) and $-2x^2 + 3x$ (outside the claimed list) satisfy all standing
and local hypotheses (`eval 1 = 1`, `natDegree ≤ 2`, `IsNeverZero`, and `IsBinomid`). -/
theorem nonvacuity_deg_le_two_binomid_poly :
    ∃ p q : Polynomial.intValued ℤ ℚ,
      (p : Polynomial ℚ).eval 1 = 1 ∧ (p : Polynomial ℚ).natDegree ≤ 2 ∧
        IsNeverZero (polyEvalInt p) ∧ IsBinomid (polyEvalInt p) ∧
        (p : Polynomial ℚ) ∈ ({1, Polynomial.X, pascalColPoly 2, Polynomial.X ^ 2,
          hoggattPoly 2} : Set (Polynomial ℚ)) ∧
      (q : Polynomial ℚ).eval 1 = 1 ∧ (q : Polynomial ℚ).natDegree ≤ 2 ∧
        IsNeverZero (polyEvalInt q) ∧ IsBinomid (polyEvalInt q) ∧
        (q : Polynomial ℚ) ∉ ({1, Polynomial.X, pascalColPoly 2, Polynomial.X ^ 2,
          hoggattPoly 2} : Set (Polynomial ℚ)) := by
  let p : Polynomial.intValued ℤ ℚ :=
    ⟨Polynomial.X ^ 2, Subalgebra.pow_mem _ Polynomial.X_mem_intValued 2⟩
  have hp_eval : polyEvalInt p = fun n : ℕ ↦ (n : ℤ) * (n : ℤ) := by
    funext n; rw [polyEvalInt_eq_iff]; simp [p, sq]
  have hp_bin : IsBinomid (polyEvalInt p) := by rw [hp_eval]; exact isBinomid_id.mul isBinomid_id
  exact ⟨p, binomidPolyCounterexample, by simp [p], by simp [p], (isBinomid_iff.mp hp_bin).1,
    hp_bin, by simp [p], eval_one_binomidPolyCounterexample,
    le_of_eq natDegree_binomidPolyCounterexample, isNeverZero_binomidPolyCounterexample,
    isBinomid_binomidPolyCounterexample, binomidPolyCounterexample_notMem_list⟩

end Papers.arxiv_2302_02243

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jitender Singh, Sanjeev Kumar,
   "Irreducibility via location of zeros", arXiv:2309.08502, https://arxiv.org/abs/2309.08502.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Factorization and Prime-Divisibility Lemmas for Integer Polynomials

This module formalizes under standard Lean axioms the polynomial factorization and prime-power
divisibility lemmas of Section 2 of Jitender Singh and Sanjeev Kumar, *Irreducibility via location
of zeros* (`arXiv:2309.08502v1`), together with the reciprocal-polynomial equivalence between the
Singh–Kumar divisibility criteria and the leading-coefficient criterion of Bonciocat, Bugeaud,
Cipu, and Mignotte, as well as a concrete counterexample showing sharpness of the full prime-power
divisibility hypothesis on intermediate coefficients.

## Main declarations

* `Papers.«arxiv-2309.08502».dvd_coeff_of_dvd_eval_zero_mul`: if `f = f₁ * f₂` in `ℤ[X]` with
  nonconstant factors `f₁, f₂`, `p` is prime, `2 ≤ k`, `ℓ ≤ f.natDegree` with `k` coprime to `ℓ`,
  `p ^ k` divides `f.coeff i` for all `i < ℓ`, `p ^ (k + 1)` does not divide `f.coeff 0`, and `p`
  divides both `f₁.eval 0` and `f₂.eval 0`, then `p` divides `f.coeff ℓ`.
* `Papers.«arxiv-2309.08502».dvd_gcd_range_coeff_iff` and
  `Papers.«arxiv-2309.08502».dvd_coeff_of_dvd_gcd_coeff_mul`: `Finset.gcd` reformulation of the
  lower-coefficient divisibility condition over `Finset.range ℓ`.
* `Papers.«arxiv-2309.08502».dvd_coeff_sub_of_dvd_leadingCoeff_mul` and
  `Papers.«arxiv-2309.08502».dvd_coeff_sub_of_dvd_gcd_coeff_mul`: dual upper-coefficient prime
  divisibility criteria for `f.coeff (f.natDegree - ℓ)` when `p` divides `f₁.leadingCoeff` and
  `f₂.leadingCoeff`.
* `Papers.«arxiv-2309.08502».dvd_leadingCoeff_of_add_prime_pow_mul_eq_mul`: if
  `f + C ((p : ℤ) ^ k) * g = f₁ * f₂` with `g.natDegree = n`, `f.natDegree = n - d`, `1 ≤ d ≤ n`,
  `p` dividing neither `f.leadingCoeff` nor `g.leadingCoeff`, `1 ≤ k` coprime to `d`, and
  `f₁, f₂` nonconstant, then `p ^ k` divides `f₁.leadingCoeff` or `f₂.leadingCoeff`.
* `Papers.«arxiv-2309.08502».reflect_eq_add_prime_pow_mul_of_not_dvd_coeff` and
  `Papers.«arxiv-2309.08502».dvd_coeff_of_dvd_eval_zero_mul_via_bonciocat`: explicit reciprocal
  decomposition `F + C ((p : ℤ) ^ k) * G = reflect f.natDegree f` and recovery of the constant-term
  divisibility lemma directly from `dvd_leadingCoeff_of_add_prime_pow_mul_eq_mul`.
* `Papers.«arxiv-2309.08502».exists_mul_not_dvd_coeff_of_weakened_dvd`: sharpness witness
  `(3 + X) * (9 + X) = 27 + 12 * X + X ^ 2` (`p = 3`, `k = 3`, `ℓ = 2`) showing that weakening
  `p ^ k ∣ f.coeff i` to `p ∣ f.coeff i` for `0 < i < ℓ` invalidates the conclusion `p ∣ f.coeff ℓ`.

## Source correspondence

* `JSSK2023v4.tex`, Section 2, Lemma A (`\label{L1}`): `dvd_coeff_of_dvd_eval_zero_mul` and
  `dvd_coeff_of_dvd_gcd_coeff_mul`.
* `JSSK2023v4.tex`, Section 2, Lemma B (`\label{L2}`):
  `dvd_leadingCoeff_of_add_prime_pow_mul_eq_mul`.
* `JSSK2023v4.tex`, Section 2, Lemma C (`\label{L3}`):
  `dvd_coeff_sub_of_dvd_leadingCoeff_mul` and `dvd_coeff_sub_of_dvd_gcd_coeff_mul`.
* `JSSK2023v4.tex`, Section 2, Remark (equivalence of Lemmas A, B, and C via reciprocal
  polynomials): `reflect_eq_add_prime_pow_mul_of_not_dvd_coeff` and
  `dvd_coeff_of_dvd_eval_zero_mul_via_bonciocat`.
-/

public section

open Polynomial

namespace Papers.arxiv_2309_08502

/-! ### Ostrowski linear-functional core -/

private noncomputable def ostrowskiWeight (p ℓ k : ℕ) (g : ℤ[X]) (i : ℕ) : ℕ :=
  ℓ * padicValInt p (g.coeff i) + k * i

private lemma exists_max_min_ostrowskiWeight (p ℓ k : ℕ) {g : ℤ[X]} (hg : g ≠ 0) :
    ∃ M i₀, g.coeff i₀ ≠ 0 ∧ ostrowskiWeight p ℓ k g i₀ = M ∧
      (∀ a, g.coeff a ≠ 0 → M ≤ ostrowskiWeight p ℓ k g a) ∧
      (∀ a, g.coeff a ≠ 0 → i₀ < a → M < ostrowskiWeight p ℓ k g a) := by
  classical
  have hsupp : g.support.Nonempty := Polynomial.support_nonempty.mpr hg
  let M := (g.support.image (ostrowskiWeight p ℓ k g)).min' (hsupp.image _)
  have hM_mem : M ∈ g.support.image (ostrowskiWeight p ℓ k g) := Finset.min'_mem _ _
  let S := {i ∈ g.support | ostrowskiWeight p ℓ k g i = M}
  have hS : S.Nonempty := by
    rcases Finset.mem_image.mp hM_mem with ⟨i, hi, hiM⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hiM⟩⟩
  let i₀ := S.max' hS
  obtain ⟨hi₀_supp, hi₀_eq⟩ := Finset.mem_filter.mp (Finset.max'_mem S hS)
  refine ⟨M, i₀, Polynomial.mem_support_iff.mp hi₀_supp, hi₀_eq, fun a ha ↦ ?_, fun a ha hlt ↦ ?_⟩
  · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Polynomial.mem_support_iff.mpr ha))
  · have hle : M ≤ ostrowskiWeight p ℓ k g a :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Polynomial.mem_support_iff.mpr ha))
    refine lt_of_le_of_ne hle fun heq ↦ not_le.mpr hlt (Finset.le_max' S a ?_)
    exact Finset.mem_filter.mpr ⟨Polynomial.mem_support_iff.mpr ha, heq.symm⟩

private lemma coeff_mul_ostrowskiWeight_eq_add {p ℓ k : ℕ} [Fact p.Prime] {f₁ f₂ : ℤ[X]}
    {M₁ i₁ M₂ i₂ : ℕ}
    (hi₁_ne : f₁.coeff i₁ ≠ 0) (hi₁_eq : ostrowskiWeight p ℓ k f₁ i₁ = M₁)
    (hM₁_le : ∀ a, f₁.coeff a ≠ 0 → M₁ ≤ ostrowskiWeight p ℓ k f₁ a)
    (hM₁_lt : ∀ a, f₁.coeff a ≠ 0 → i₁ < a → M₁ < ostrowskiWeight p ℓ k f₁ a)
    (hi₂_ne : f₂.coeff i₂ ≠ 0) (hi₂_eq : ostrowskiWeight p ℓ k f₂ i₂ = M₂)
    (hM₂_le : ∀ a, f₂.coeff a ≠ 0 → M₂ ≤ ostrowskiWeight p ℓ k f₂ a)
    (hM₂_lt : ∀ a, f₂.coeff a ≠ 0 → i₂ < a → M₂ < ostrowskiWeight p ℓ k f₂ a) :
    (f₁ * f₂).coeff (i₁ + i₂) ≠ 0 ∧
      ostrowskiWeight p ℓ k (f₁ * f₂) (i₁ + i₂) = M₁ + M₂ := by
  let v := padicValInt p (f₁.coeff i₁) + padicValInt p (f₂.coeff i₂)
  have ht₀_val : padicValInt p (f₁.coeff i₁ * f₂.coeff i₂) = v := padicValInt.mul hi₁_ne hi₂_ne
  have ht₀_dvd : ((p : ℤ) ^ v) ∣ f₁.coeff i₁ * f₂.coeff i₂ :=
    ht₀_val ▸ padicValInt_dvd (f₁.coeff i₁ * f₂.coeff i₂)
  have ht₀_ndvd : ¬ ((p : ℤ) ^ (v + 1)) ∣ f₁.coeff i₁ * f₂.coeff i₂ := by
    rw [padicValInt_dvd_iff, ht₀_val]
    push Not
    exact ⟨mul_ne_zero hi₁_ne hi₂_ne, by omega⟩
  have hrest_dvd :
      ((p : ℤ) ^ (v + 1)) ∣
        ∑ ij ∈ (Finset.antidiagonal (i₁ + i₂)).erase (i₁, i₂), f₁.coeff ij.1 * f₂.coeff ij.2 := by
    refine Finset.dvd_sum fun ij hij ↦ ?_
    obtain ⟨hij_ne, hij_anti⟩ := Finset.mem_erase.mp hij
    have hij_sum : ij.1 + ij.2 = i₁ + i₂ := Finset.mem_antidiagonal.mp hij_anti
    by_cases ha0 : f₁.coeff ij.1 = 0
    · simp [ha0]
    by_cases hb0 : f₂.coeff ij.2 = 0
    · simp [hb0]
    have hab_strict : M₁ + M₂ < ostrowskiWeight p ℓ k f₁ ij.1 + ostrowskiWeight p ℓ k f₂ ij.2 := by
      rcases lt_or_gt_of_ne (fun h1 : ij.1 = i₁ ↦ hij_ne (Prod.ext h1 (by omega))) with h1 | h1
      · have := hM₁_le ij.1 ha0; have := hM₂_lt ij.2 hb0 (by omega); omega
      · have := hM₁_lt ij.1 ha0 h1; have := hM₂_le ij.2 hb0; omega
    have hv_lt : v + 1 ≤ padicValInt p (f₁.coeff ij.1 * f₂.coeff ij.2) := by
      rw [padicValInt.mul ha0 hb0]
      dsimp [ostrowskiWeight, v] at hi₁_eq hi₂_eq hab_strict ⊢
      have hk_eq : k * ij.1 + k * ij.2 = k * i₁ + k * i₂ := by rw [← mul_add, ← mul_add, hij_sum]
      have hmul_lt :
          ℓ * (padicValInt p (f₁.coeff i₁) + padicValInt p (f₂.coeff i₂)) <
            ℓ * (padicValInt p (f₁.coeff ij.1) + padicValInt p (f₂.coeff ij.2)) := by
        rw [mul_add, mul_add]; omega
      exact Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left hmul_lt)
    exact (padicValInt_dvd_iff (v + 1) _).mpr (Or.inr hv_lt)
  have hsum_eq :
      (f₁ * f₂).coeff (i₁ + i₂) =
        f₁.coeff i₁ * f₂.coeff i₂ +
          ∑ ij ∈ (Finset.antidiagonal (i₁ + i₂)).erase (i₁, i₂), f₁.coeff ij.1 * f₂.coeff ij.2 := by
    rw [Polynomial.coeff_mul]
    exact (Finset.add_sum_erase _ (fun ij : ℕ × ℕ ↦ f₁.coeff ij.1 * f₂.coeff ij.2)
      (a := (i₁, i₂)) (Finset.mem_antidiagonal.mpr rfl)).symm
  have hfi₁₂_dvd : ((p : ℤ) ^ v) ∣ (f₁ * f₂).coeff (i₁ + i₂) :=
    hsum_eq ▸ dvd_add ht₀_dvd ((pow_dvd_pow (p : ℤ) (Nat.le_succ v)).trans hrest_dvd)
  have hfi₁₂_ndvd : ¬ ((p : ℤ) ^ (v + 1)) ∣ (f₁ * f₂).coeff (i₁ + i₂) :=
    fun hd ↦ ht₀_ndvd ((dvd_add_left hrest_dvd).mp (hsum_eq ▸ hd))
  have hfi₁₂_ne : (f₁ * f₂).coeff (i₁ + i₂) ≠ 0 := fun h0 ↦ hfi₁₂_ndvd (h0 ▸ dvd_zero _)
  have hfi₁₂_val : padicValInt p ((f₁ * f₂).coeff (i₁ + i₂)) = v := by
    have hle := ((padicValInt_dvd_iff v _).mp hfi₁₂_dvd).resolve_left hfi₁₂_ne
    have hlt : ¬ v + 1 ≤ padicValInt p ((f₁ * f₂).coeff (i₁ + i₂)) :=
      fun h ↦ hfi₁₂_ndvd ((padicValInt_dvd_iff (v + 1) _).mpr (Or.inr h))
    omega
  refine ⟨hfi₁₂_ne, ?_⟩
  dsimp [ostrowskiWeight, v] at hi₁_eq hi₂_eq hfi₁₂_val ⊢
  rw [hfi₁₂_val, mul_add, mul_add]
  omega

private theorem dvd_coeff_of_dvd_eval_zero_mul_aux {f f₁ f₂ : ℤ[X]} (hmul : f = f₁ * f₂)
    {p k ℓ : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (hcop : k.Coprime ℓ)
    (hdvd : ∀ i < ℓ, ((p : ℤ) ^ k) ∣ f.coeff i)
    (hndvd0 : ¬ ((p : ℤ) ^ (k + 1)) ∣ f.coeff 0)
    (hp₁ : (p : ℤ) ∣ f₁.eval 0) (hp₂ : (p : ℤ) ∣ f₂.eval 0) :
    (p : ℤ) ∣ f.coeff ℓ := by
  have : Fact p.Prime := ⟨hp⟩
  have hℓ1 : 1 ≤ ℓ := by
    rcases eq_or_ne ℓ 0 with rfl | hℓ0
    · simp at hcop; omega
    · omega
  by_contra hndvdℓ
  have hf0_ne : f.coeff 0 ≠ 0 := fun h0 ↦ hndvd0 (h0 ▸ dvd_zero _)
  have hmul0 : f.coeff 0 = f₁.coeff 0 * f₂.coeff 0 := by rw [hmul, Polynomial.mul_coeff_zero]
  have hf₁0_ne : f₁.coeff 0 ≠ 0 := fun h ↦ hf0_ne (by simp [hmul0, h])
  have hf₂0_ne : f₂.coeff 0 ≠ 0 := fun h ↦ hf0_ne (by simp [hmul0, h])
  have hval_f0 : padicValInt p (f.coeff 0) = k := by
    have hk_le := ((padicValInt_dvd_iff k (f.coeff 0)).mp (hdvd 0 (by omega))).resolve_left hf0_ne
    have hk_lt : ¬ k + 1 ≤ padicValInt p (f.coeff 0) :=
      fun hle ↦ hndvd0 ((padicValInt_dvd_iff (k + 1) (f.coeff 0)).mpr (Or.inr hle))
    omega
  have hval_sum0 : padicValInt p (f₁.coeff 0) + padicValInt p (f₂.coeff 0) = k := by
    rw [← padicValInt.mul hf₁0_ne hf₂0_ne, ← hmul0, hval_f0]
  have hv₁_pos : 1 ≤ padicValInt p (f₁.coeff 0) := by
    rw [Polynomial.coeff_zero_eq_eval_zero] at hf₁0_ne ⊢
    exact ((padicValInt_dvd_iff 1 (f₁.eval 0)).mp (by simpa using hp₁)).resolve_left hf₁0_ne
  have hv₂_pos : 1 ≤ padicValInt p (f₂.coeff 0) := by
    rw [Polynomial.coeff_zero_eq_eval_zero] at hf₂0_ne ⊢
    exact ((padicValInt_dvd_iff 1 (f₂.eval 0)).mp (by simpa using hp₂)).resolve_left hf₂0_ne
  obtain ⟨M₁, i₁, hi₁_ne, hi₁_eq, hM₁_le, hM₁_lt⟩ :=
    exists_max_min_ostrowskiWeight p ℓ k (fun h : f₁ = 0 ↦ hf₁0_ne (by simp [h]))
  obtain ⟨M₂, i₂, hi₂_ne, hi₂_eq, hM₂_le, hM₂_lt⟩ :=
    exists_max_min_ostrowskiWeight p ℓ k (fun h : f₂ = 0 ↦ hf₂0_ne (by simp [h]))
  obtain ⟨hfi₁₂_ne, hw_sum⟩ := coeff_mul_ostrowskiWeight_eq_add
    hi₁_ne hi₁_eq hM₁_le hM₁_lt hi₂_ne hi₂_eq hM₂_le hM₂_lt
  rw [← hmul] at hfi₁₂_ne hw_sum
  have hw_f_lb : ℓ * k ≤ ostrowskiWeight p ℓ k f (i₁ + i₂) ∧
      (ostrowskiWeight p ℓ k f (i₁ + i₂) = ℓ * k → i₁ + i₂ = 0 ∨ i₁ + i₂ = ℓ) := by
    set r := i₁ + i₂
    rcases eq_or_ne r 0 with hr0 | hr0
    · simp [ostrowskiWeight, hr0, hval_f0]
    rcases lt_trichotomy r ℓ with hr_lt | hr_eq | hr_gt
    · have hk_r := ((padicValInt_dvd_iff k (f.coeff r)).mp (hdvd r hr_lt)).resolve_left hfi₁₂_ne
      have := Nat.mul_pos (by omega : 0 < k) (Nat.pos_of_ne_zero hr0)
      have := Nat.mul_le_mul_left ℓ hk_r
      dsimp [ostrowskiWeight]; omega
    · dsimp [ostrowskiWeight]
      rw [padicValInt.eq_zero_of_not_dvd (hr_eq ▸ hndvdℓ), hr_eq, mul_comm k ℓ]
      exact ⟨by omega, fun _ ↦ Or.inr rfl⟩
    · dsimp [ostrowskiWeight]
      have := Nat.mul_lt_mul_of_pos_left hr_gt (by omega : 0 < k)
      rw [mul_comm ℓ k]; omega
  have hM₁_ub : M₁ ≤ ℓ * padicValInt p (f₁.coeff 0) := by
    simpa [ostrowskiWeight] using hM₁_le 0 hf₁0_ne
  have hM₂_ub : M₂ ≤ ℓ * padicValInt p (f₂.coeff 0) := by
    simpa [ostrowskiWeight] using hM₂_le 0 hf₂0_ne
  have hℓ_sum0 : ℓ * padicValInt p (f₁.coeff 0) + ℓ * padicValInt p (f₂.coeff 0) = ℓ * k := by
    rw [← mul_add, hval_sum0]
  have hM_sum_eq : M₁ + M₂ = ℓ * k := by omega
  have hM₁_eq0 : M₁ = ℓ * padicValInt p (f₁.coeff 0) := by omega
  have hM₂_eq0 : M₂ = ℓ * padicValInt p (f₂.coeff 0) := by omega
  have hi_sum_ne_zero : i₁ + i₂ ≠ 0 := by
    intro h0
    refine hndvdℓ ?_
    rw [hmul, Polynomial.coeff_mul]
    refine Finset.dvd_sum fun ij hij ↦ ?_
    have hij_sum : ij.1 + ij.2 = ℓ := Finset.mem_antidiagonal.mp hij
    by_cases ha0 : f₁.coeff ij.1 = 0
    · simp [ha0]
    by_cases hb0 : f₂.coeff ij.2 = 0
    · simp [hb0]
    have hab_strict : ℓ * k < ostrowskiWeight p ℓ k f₁ ij.1 + ostrowskiWeight p ℓ k f₂ ij.2 := by
      rw [← hM_sum_eq]
      rcases eq_or_ne ij.1 0 with h1 | h1
      · have := hM₁_le ij.1 ha0; have := hM₂_lt ij.2 hb0 (by omega); omega
      · have := hM₁_lt ij.1 ha0 (by omega); have := hM₂_le ij.2 hb0; omega
    have hv_pos : 1 ≤ padicValInt p (f₁.coeff ij.1 * f₂.coeff ij.2) := by
      rw [padicValInt.mul ha0 hb0]
      dsimp [ostrowskiWeight] at hab_strict
      have hk_eq : k * ij.1 + k * ij.2 = ℓ * k := by rw [← mul_add, hij_sum, mul_comm]
      have hmul_pos : 0 < ℓ * (padicValInt p (f₁.coeff ij.1) + padicValInt p (f₂.coeff ij.2)) := by
        rw [mul_add]; omega
      exact Nat.succ_le_of_lt (Nat.pos_of_mul_pos_left hmul_pos)
    simpa using (padicValInt_dvd_iff 1 (f₁.coeff ij.1 * f₂.coeff ij.2)).mpr (Or.inr hv_pos)
  have hi_sum_ℓ : i₁ + i₂ = ℓ := (hw_f_lb.2 (by omega)).resolve_left hi_sum_ne_zero
  have hℓ_dvd_ki₁ : ℓ ∣ k * i₁ := by
    dsimp [ostrowskiWeight] at hi₁_eq
    refine ⟨padicValInt p (f₁.coeff 0) - padicValInt p (f₁.coeff i₁), ?_⟩
    rw [Nat.mul_sub_left_distrib]; omega
  rcases hcop.symm.dvd_of_dvd_mul_left hℓ_dvd_ki₁ with ⟨q, hq⟩
  rcases eq_or_ne q 0 with rfl | hq0
  · have hi₂ℓ : i₂ = ℓ := by simp at hq; omega
    dsimp [ostrowskiWeight] at hi₂_eq
    rw [hi₂ℓ, hM₂_eq0, mul_comm k ℓ] at hi₂_eq
    have := Nat.le_of_mul_le_mul_left (by omega : ℓ * k ≤ ℓ * padicValInt p (f₂.coeff 0)) (by omega)
    omega
  · have hℓ_le_i₁ : ℓ ≤ i₁ := by
      calc ℓ = ℓ * 1 := (mul_one ℓ).symm
        _ ≤ ℓ * q := Nat.mul_le_mul_left ℓ (Nat.pos_of_ne_zero hq0)
        _ = i₁ := hq.symm
    have hi₁ℓ : i₁ = ℓ := by omega
    dsimp [ostrowskiWeight] at hi₁_eq
    rw [hi₁ℓ, hM₁_eq0, mul_comm k ℓ] at hi₁_eq
    have := Nat.le_of_mul_le_mul_left (by omega : ℓ * k ≤ ℓ * padicValInt p (f₁.coeff 0)) (by omega)
    omega

/-! ### Reciprocal polynomial helpers -/

private lemma natDegree_reflect_eq_of_eval_zero_ne_zero {g : ℤ[X]} (hg0 : g.eval 0 ≠ 0) :
    (reflect g.natDegree g).natDegree = g.natDegree := by
  change g.reverse.natDegree = g.natDegree
  rw [Polynomial.reverse_natDegree]
  have hc0 : g.coeff 0 ≠ 0 := by rwa [Polynomial.coeff_zero_eq_eval_zero]
  have htrail := Nat.eq_zero_of_le_zero (Polynomial.natTrailingDegree_le_of_ne_zero hc0)
  omega

private lemma leadingCoeff_reflect_eq_eval_zero {g : ℤ[X]} (hg0 : g.eval 0 ≠ 0) :
    (reflect g.natDegree g).leadingCoeff = g.eval 0 := by
  rw [Polynomial.leadingCoeff, natDegree_reflect_eq_of_eval_zero_ne_zero hg0,
    Polynomial.coeff_reflect, Polynomial.revAt_le le_rfl, Nat.sub_self,
    Polynomial.coeff_zero_eq_eval_zero]

/-! ### Dual upper-coefficient and constant-term divisibility lemmas -/

/-- If an integer polynomial `f` factors into two nonconstant polynomials `f₁ * f₂` whose leading
coefficients are both divisible by a prime `p`, while `p ^ k` (`2 ≤ k`) divides the top `ℓ`
coefficients `f.coeff (f.natDegree - ℓ + 1), …, f.coeff f.natDegree` for `ℓ ≤ f.natDegree` coprime
to `k`, and `p ^ (k + 1)` does not divide `f.leadingCoeff`, then `p` divides
`f.coeff (f.natDegree - ℓ)`. -/
theorem dvd_coeff_sub_of_dvd_leadingCoeff_mul {f f₁ f₂ : ℤ[X]}
    (hf₁ : 0 < f₁.natDegree) (hf₂ : 0 < f₂.natDegree) (hmul : f = f₁ * f₂)
    {p k ℓ : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (hℓ : ℓ ≤ f.natDegree) (hcop : k.Coprime ℓ)
    (hdvd : ∀ i, f.natDegree - ℓ < i → i ≤ f.natDegree → ((p : ℤ) ^ k) ∣ f.coeff i)
    (hndvd : ¬ ((p : ℤ) ^ (k + 1)) ∣ f.leadingCoeff)
    (hp₁ : (p : ℤ) ∣ f₁.leadingCoeff) (hp₂ : (p : ℤ) ∣ f₂.leadingCoeff) :
    (p : ℤ) ∣ f.coeff (f.natDegree - ℓ) := by
  have hdeg : f.natDegree = f₁.natDegree + f₂.natDegree := by
    rw [hmul, Polynomial.natDegree_mul (Polynomial.ne_zero_of_natDegree_gt hf₁)
      (Polynomial.ne_zero_of_natDegree_gt hf₂)]
  have hrefl_mul :
      reflect f.natDegree f = reflect f₁.natDegree f₁ * reflect f₂.natDegree f₂ := by
    rw [hdeg, hmul, Polynomial.reflect_mul f₁ f₂ le_rfl le_rfl]
  have hres := dvd_coeff_of_dvd_eval_zero_mul_aux hrefl_mul hp hk hcop
    (fun i hi ↦ by
      rw [Polynomial.coeff_reflect, Polynomial.revAt_le (hi.le.trans hℓ)]
      exact hdvd (f.natDegree - i) (by omega) (Nat.sub_le _ _))
    (by rwa [Polynomial.coeff_reflect, Polynomial.revAt_zero, ← Polynomial.leadingCoeff])
    (by rwa [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_reflect, Polynomial.revAt_zero,
      ← Polynomial.leadingCoeff])
    (by rwa [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_reflect, Polynomial.revAt_zero,
      ← Polynomial.leadingCoeff])
  rwa [Polynomial.coeff_reflect, Polynomial.revAt_le hℓ] at hres

/-- Greatest-common-divisor formulation of `dvd_coeff_sub_of_dvd_leadingCoeff_mul` over the index
interval `Finset.Ioc (f.natDegree - ℓ) f.natDegree`. -/
theorem dvd_coeff_sub_of_dvd_gcd_coeff_mul {f f₁ f₂ : ℤ[X]}
    (hf₁ : 0 < f₁.natDegree) (hf₂ : 0 < f₂.natDegree) (hmul : f = f₁ * f₂)
    {p k ℓ : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (hℓ : ℓ ≤ f.natDegree) (hcop : k.Coprime ℓ)
    (hdvd : ((p : ℤ) ^ k) ∣ (Finset.Ioc (f.natDegree - ℓ) f.natDegree).gcd f.coeff)
    (hndvd : ¬ ((p : ℤ) ^ (k + 1)) ∣ f.leadingCoeff)
    (hp₁ : (p : ℤ) ∣ f₁.leadingCoeff) (hp₂ : (p : ℤ) ∣ f₂.leadingCoeff) :
    (p : ℤ) ∣ f.coeff (f.natDegree - ℓ) :=
  dvd_coeff_sub_of_dvd_leadingCoeff_mul hf₁ hf₂ hmul hp hk hℓ hcop
    (fun i hi₁ hi₂ ↦ (Finset.dvd_gcd_iff.mp hdvd) i (Finset.mem_Ioc.mpr ⟨hi₁, hi₂⟩))
    hndvd hp₁ hp₂

/-- If an integer polynomial `f` factors into two nonconstant polynomials `f₁ * f₂` whose constant
terms `f₁.eval 0` and `f₂.eval 0` are both divisible by a prime `p`, while `p ^ k` (`2 ≤ k`)
divides `f.coeff i` for all `i < ℓ` with `ℓ ≤ f.natDegree` coprime to `k`, and `p ^ (k + 1)` does
not divide `f.coeff 0`, then `p` divides `f.coeff ℓ`. -/
theorem dvd_coeff_of_dvd_eval_zero_mul {f f₁ f₂ : ℤ[X]}
    (hf₁ : 0 < f₁.natDegree) (hf₂ : 0 < f₂.natDegree) (hmul : f = f₁ * f₂)
    {p k ℓ : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (hℓ : ℓ ≤ f.natDegree) (hcop : k.Coprime ℓ)
    (hdvd : ∀ i < ℓ, ((p : ℤ) ^ k) ∣ f.coeff i)
    (hndvd0 : ¬ ((p : ℤ) ^ (k + 1)) ∣ f.coeff 0)
    (hp₁ : (p : ℤ) ∣ f₁.eval 0) (hp₂ : (p : ℤ) ∣ f₂.eval 0) :
    (p : ℤ) ∣ f.coeff ℓ := by
  have hf0_ne : f.eval 0 ≠ 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero]; exact fun h0 ↦ hndvd0 (h0 ▸ dvd_zero _)
  have heval_mul : f.eval 0 = f₁.eval 0 * f₂.eval 0 := by rw [hmul, Polynomial.eval_mul]
  have hf₁0_ne : f₁.eval 0 ≠ 0 := fun h ↦ hf0_ne (by simp [heval_mul, h])
  have hf₂0_ne : f₂.eval 0 ≠ 0 := fun h ↦ hf0_ne (by simp [heval_mul, h])
  have hdeg_f : (reflect f.natDegree f).natDegree = f.natDegree :=
    natDegree_reflect_eq_of_eval_zero_ne_zero hf0_ne
  have hdeg_f₁ : 0 < (reflect f₁.natDegree f₁).natDegree := by
    rwa [natDegree_reflect_eq_of_eval_zero_ne_zero hf₁0_ne]
  have hdeg_f₂ : 0 < (reflect f₂.natDegree f₂).natDegree := by
    rwa [natDegree_reflect_eq_of_eval_zero_ne_zero hf₂0_ne]
  have hdeg_sum : f.natDegree = f₁.natDegree + f₂.natDegree := by
    rw [hmul, Polynomial.natDegree_mul (Polynomial.ne_zero_of_natDegree_gt hf₁)
      (Polynomial.ne_zero_of_natDegree_gt hf₂)]
  have hrefl_mul :
      reflect f.natDegree f = reflect f₁.natDegree f₁ * reflect f₂.natDegree f₂ := by
    rw [hdeg_sum, hmul, Polynomial.reflect_mul f₁ f₂ le_rfl le_rfl]
  have hres := dvd_coeff_sub_of_dvd_leadingCoeff_mul hdeg_f₁ hdeg_f₂ hrefl_mul hp hk
    (hdeg_f.symm ▸ hℓ) hcop
    (fun i hi₁ hi₂ ↦ by
      rw [hdeg_f] at hi₁ hi₂
      rw [Polynomial.coeff_reflect, Polynomial.revAt_le hi₂]
      exact hdvd (f.natDegree - i) (by omega))
    (by rwa [leadingCoeff_reflect_eq_eval_zero hf0_ne, ← Polynomial.coeff_zero_eq_eval_zero])
    (by rwa [leadingCoeff_reflect_eq_eval_zero hf₁0_ne])
    (by rwa [leadingCoeff_reflect_eq_eval_zero hf₂0_ne])
  rwa [hdeg_f, Polynomial.coeff_reflect, Polynomial.revAt_le (Nat.sub_le _ _),
    Nat.sub_sub_self hℓ] at hres

/-- Divisibility of `f.coeff i` for every `i < ℓ` is equivalent to divisibility of the greatest
common divisor `(Finset.range ℓ).gcd f.coeff`. -/
theorem dvd_gcd_range_coeff_iff (f : ℤ[X]) (d : ℤ) (ℓ : ℕ) :
    d ∣ (Finset.range ℓ).gcd f.coeff ↔ ∀ i < ℓ, d ∣ f.coeff i := by
  simp [Finset.dvd_gcd_iff]

/-- Greatest-common-divisor formulation of `dvd_coeff_of_dvd_eval_zero_mul`: if `p ^ k` divides
`(Finset.range ℓ).gcd f.coeff` and all other hypotheses hold, then `p` divides `f.coeff ℓ`. -/
theorem dvd_coeff_of_dvd_gcd_coeff_mul {f f₁ f₂ : ℤ[X]}
    (hf₁ : 0 < f₁.natDegree) (hf₂ : 0 < f₂.natDegree) (hmul : f = f₁ * f₂)
    {p k ℓ : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (hℓ : ℓ ≤ f.natDegree) (hcop : k.Coprime ℓ)
    (hdvd : ((p : ℤ) ^ k) ∣ (Finset.range ℓ).gcd f.coeff)
    (hndvd0 : ¬ ((p : ℤ) ^ (k + 1)) ∣ f.coeff 0)
    (hp₁ : (p : ℤ) ∣ f₁.eval 0) (hp₂ : (p : ℤ) ∣ f₂.eval 0) :
    (p : ℤ) ∣ f.coeff ℓ :=
  dvd_coeff_of_dvd_eval_zero_mul hf₁ hf₂ hmul hp hk hℓ hcop
    ((dvd_gcd_range_coeff_iff f ((p : ℤ) ^ k) ℓ).mp hdvd) hndvd0 hp₁ hp₂

/-! ### Leading-coefficient criterion for `f + p^k g` (Bonciocat et al.) -/

private lemma pow_dvd_of_prime_not_dvd_mul {p : ℤ} (hp : Prime p) {a b : ℤ}
    (hpa : ¬ p ∣ a) : ∀ {k : ℕ}, p ^ k ∣ a * b → p ^ k ∣ b
  | 0, _ => by simp
  | k + 1, h => by
    have hp_ab : p ∣ a * b := (dvd_pow_self p (Nat.succ_ne_zero k)).trans h
    rcases (hp.dvd_or_dvd hp_ab).resolve_left hpa with ⟨b', rfl⟩
    have h' : p ^ k * p ∣ (a * b') * p := (pow_succ p k ▸ h).trans ⟨1, by ring⟩
    rw [pow_succ']
    exact mul_dvd_mul_left p
      (pow_dvd_of_prime_not_dvd_mul hp hpa ((mul_dvd_mul_iff_right hp.ne_zero).mp h'))

/-- If `f, g : ℤ[X]` satisfy `g.natDegree = n` and `f.natDegree = n - d` with `1 ≤ d ≤ n`, `p` is
a prime dividing neither `f.leadingCoeff` nor `g.leadingCoeff`, `k ≥ 1` is coprime to `d`, and
`f + C ((p : ℤ) ^ k) * g = f₁ * f₂` for nonconstant polynomials `f₁, f₂ : ℤ[X]`, then `(p : ℤ) ^ k`
divides `f₁.leadingCoeff` or `f₂.leadingCoeff`. -/
theorem dvd_leadingCoeff_of_add_prime_pow_mul_eq_mul {f g f₁ f₂ : ℤ[X]} {n d k p : ℕ}
    (hd : 1 ≤ d) (hdn : d ≤ n) (hg : g.natDegree = n) (hf : f.natDegree = n - d)
    (hp : p.Prime) (hpf : ¬ (p : ℤ) ∣ f.leadingCoeff) (hpg : ¬ (p : ℤ) ∣ g.leadingCoeff)
    (hk : 1 ≤ k) (hcop : k.Coprime d)
    (hf₁ : 0 < f₁.natDegree) (hf₂ : 0 < f₂.natDegree)
    (hmul : f + C ((p : ℤ) ^ k) * g = f₁ * f₂) :
    ((p : ℤ) ^ k) ∣ f₁.leadingCoeff ∨ ((p : ℤ) ^ k) ∣ f₂.leadingCoeff := by
  set H := f + C ((p : ℤ) ^ k) * g
  have hpk_ne : ((p : ℤ) ^ k) ≠ 0 := pow_ne_zero k (Int.natCast_ne_zero.mpr hp.ne_zero)
  have hCg_deg : (C ((p : ℤ) ^ k) * g).natDegree = n := by
    rw [Polynomial.natDegree_C_mul hpk_ne, hg]
  have hdeg_lt : f.natDegree < (C ((p : ℤ) ^ k) * g).natDegree := by
    rw [hf, hCg_deg]; exact Nat.sub_lt_self hd hdn
  have hH_deg : H.natDegree = n := by
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt hdeg_lt, hCg_deg]
  have hH_lc : H.leadingCoeff = ((p : ℤ) ^ k) * g.leadingCoeff := by
    rw [Polynomial.leadingCoeff, hH_deg]
    simp only [H, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hf ▸ Nat.sub_lt_self hd hdn), zero_add,
      ← hg, Polynomial.coeff_natDegree]
  have hlc_mul : f₁.leadingCoeff * f₂.leadingCoeff = ((p : ℤ) ^ k) * g.leadingCoeff := by
    rw [← Polynomial.leadingCoeff_mul, ← hmul, hH_lc]
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  by_cases hp₁ : (p : ℤ) ∣ f₁.leadingCoeff
  · by_cases hp₂ : (p : ℤ) ∣ f₂.leadingCoeff
    · rcases eq_or_lt_of_le hk with rfl | hk2
      · exact Or.inl (by simpa using hp₁)
      · exfalso
        have hdvd_H : ∀ i, H.natDegree - d < i → i ≤ H.natDegree → ((p : ℤ) ^ k) ∣ H.coeff i := by
          intro i hi₁ _
          rw [hH_deg] at hi₁
          have hf_i : f.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (hf ▸ hi₁)
          simp only [H, Polynomial.coeff_add, Polynomial.coeff_C_mul, hf_i, zero_add]
          exact dvd_mul_right _ _
        have hndvd_H : ¬ ((p : ℤ) ^ (k + 1)) ∣ H.leadingCoeff := by
          rw [hH_lc, pow_succ]
          exact fun hdvd_lc ↦ hpg ((mul_dvd_mul_iff_left hpk_ne).mp hdvd_lc)
        have hp_coeff := dvd_coeff_sub_of_dvd_leadingCoeff_mul hf₁ hf₂ hmul hp hk2
          (hH_deg ▸ hdn) hcop hdvd_H hndvd_H hp₁ hp₂
        rw [hH_deg] at hp_coeff
        have hH_nd : H.coeff (n - d) = f.leadingCoeff + ((p : ℤ) ^ k) * g.coeff (n - d) := by
          simp only [H, Polynomial.coeff_add, Polynomial.coeff_C_mul]
          rw [← hf, Polynomial.coeff_natDegree]
        have hp_pk : (p : ℤ) ∣ ((p : ℤ) ^ k) * g.coeff (n - d) :=
          (dvd_pow_self (p : ℤ) (by omega)).trans (dvd_mul_right _ _)
        exact hpf ((dvd_add_left hp_pk).mp (hH_nd ▸ hp_coeff))
    · exact Or.inl (pow_dvd_of_prime_not_dvd_mul hp_int hp₂
        ⟨g.leadingCoeff, by rw [mul_comm, hlc_mul]⟩)
  · exact Or.inr (pow_dvd_of_prime_not_dvd_mul hp_int hp₁ ⟨g.leadingCoeff, hlc_mul⟩)

/-! ### Reciprocal equivalence and hypothesis sharpness -/

/-- Under the lower-coefficient prime-power divisibility assumptions at indices `< ℓ` and the
assumption `¬ (p : ℤ) ∣ f.coeff ℓ`, the reciprocal polynomial `reflect f.natDegree f` decomposes as
`F + C ((p : ℤ) ^ k) * G` with `G.natDegree = f.natDegree`, `F.natDegree = f.natDegree - ℓ`, and
neither `F.leadingCoeff` nor `G.leadingCoeff` divisible by `p`. -/
theorem reflect_eq_add_prime_pow_mul_of_not_dvd_coeff {f : ℤ[X]} {p k ℓ : ℕ}
    (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ f.natDegree)
    (hdvd : ∀ i < ℓ, ((p : ℤ) ^ k) ∣ f.coeff i)
    (hndvd0 : ¬ ((p : ℤ) ^ (k + 1)) ∣ f.coeff 0)
    (hndvdℓ : ¬ (p : ℤ) ∣ f.coeff ℓ) :
    ∃ F G : ℤ[X],
      F + C ((p : ℤ) ^ k) * G = reflect f.natDegree f ∧
      G.natDegree = f.natDegree ∧
      F.natDegree = f.natDegree - ℓ ∧
      ¬ (p : ℤ) ∣ F.leadingCoeff ∧
      ¬ (p : ℤ) ∣ G.leadingCoeff := by
  let m := f.natDegree
  let F : ℤ[X] :=
    ∑ i ∈ Finset.range (m - ℓ + 1), Polynomial.monomial i ((reflect m f).coeff i)
  let G : ℤ[X] :=
    ∑ i ∈ Finset.Icc (m - ℓ + 1) m,
      Polynomial.monomial i (((reflect m f).coeff i) / ((p : ℤ) ^ k))
  have hF_coeff : ∀ i, F.coeff i = if i ≤ m - ℓ then (reflect m f).coeff i else 0 := by
    intro i
    have hF_sum : F.coeff i = ∑ c ∈ Finset.range (m - ℓ + 1),
        (Polynomial.monomial c ((reflect m f).coeff c)).coeff i :=
      map_sum (Polynomial.lcoeff ℤ i) _ _
    rw [hF_sum]
    simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_range, Nat.lt_succ_iff]
  have hG_coeff :
      ∀ i, G.coeff i =
        if m - ℓ < i ∧ i ≤ m then ((reflect m f).coeff i) / ((p : ℤ) ^ k) else 0 := by
    intro i
    have hG_sum : G.coeff i = ∑ c ∈ Finset.Icc (m - ℓ + 1) m,
        (Polynomial.monomial c (((reflect m f).coeff c) / ((p : ℤ) ^ k))).coeff i :=
      map_sum (Polynomial.lcoeff ℤ i) _ _
    rw [hG_sum]
    simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_Icc, Nat.succ_le_iff]
  have hFG_eq : F + C ((p : ℤ) ^ k) * G = reflect m f := by
    ext i
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, hF_coeff, hG_coeff]
    rcases le_or_gt i (m - ℓ) with hi | hi
    · rw [ite_eq_left hi, ite_eq_right (fun h ↦ by omega), mul_zero, add_zero]
    · rcases le_or_gt i m with him | him
      · rw [ite_eq_right (fun h ↦ by omega), zero_add, ite_eq_left ⟨hi, him⟩,
          Polynomial.coeff_reflect, Polynomial.revAt_le him]
        exact Int.mul_ediv_cancel' (hdvd (m - i) (by omega))
      · rw [ite_eq_right (fun h ↦ by omega), ite_eq_right (fun h ↦ by omega), mul_zero, add_zero,
          Polynomial.coeff_reflect, Polynomial.revAt_eq_self_of_lt him,
          Polynomial.coeff_eq_zero_of_natDegree_lt him]
  have hF_top : F.coeff (m - ℓ) = f.coeff ℓ := by
    rw [hF_coeff, ite_eq_left le_rfl, Polynomial.coeff_reflect,
      Polynomial.revAt_le (Nat.sub_le m ℓ), Nat.sub_sub_self hℓ]
  have hF_deg : F.natDegree = m - ℓ := by
    refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_)
      (Polynomial.le_natDegree_of_ne_zero fun h0 ↦ hndvdℓ (hF_top ▸ h0 ▸ dvd_zero _))
    rw [hF_coeff, ite_eq_right (not_le.mpr hi)]
  have hG_top : G.coeff m = f.coeff 0 / ((p : ℤ) ^ k) := by
    rw [hG_coeff, ite_eq_left ⟨Nat.sub_lt (by omega) hℓ1, le_rfl⟩, Polynomial.coeff_reflect,
      Polynomial.revAt_le le_rfl, Nat.sub_self]
  have hG_top_ndvd : ¬ (p : ℤ) ∣ G.coeff m := by
    intro hpG
    refine hndvd0 ?_
    rw [pow_succ, ← Int.mul_ediv_cancel' (hdvd 0 (by omega)), ← hG_top]
    exact mul_dvd_mul_left ((p : ℤ) ^ k) hpG
  have hG_deg : G.natDegree = m := by
    refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_)
      (Polynomial.le_natDegree_of_ne_zero fun h0 ↦ hG_top_ndvd (h0 ▸ dvd_zero _))
    rw [hG_coeff, ite_eq_right (fun h ↦ by omega)]
  refine ⟨F, G, hFG_eq, hG_deg, hF_deg, ?_, ?_⟩
  · rwa [Polynomial.leadingCoeff, hF_deg, hF_top]
  · rwa [Polynomial.leadingCoeff, hG_deg]

/-- Alternative derivation of the constant-term divisibility lemma directly from the reciprocal
decomposition `reflect_eq_add_prime_pow_mul_of_not_dvd_coeff` and
`dvd_leadingCoeff_of_add_prime_pow_mul_eq_mul`. -/
theorem dvd_coeff_of_dvd_eval_zero_mul_via_bonciocat {f f₁ f₂ : ℤ[X]}
    (hf₁ : 0 < f₁.natDegree) (hf₂ : 0 < f₂.natDegree) (hmul : f = f₁ * f₂)
    {p k ℓ : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (hℓ : ℓ ≤ f.natDegree) (hcop : k.Coprime ℓ)
    (hdvd : ∀ i < ℓ, ((p : ℤ) ^ k) ∣ f.coeff i)
    (hndvd0 : ¬ ((p : ℤ) ^ (k + 1)) ∣ f.coeff 0)
    (hp₁ : (p : ℤ) ∣ f₁.eval 0) (hp₂ : (p : ℤ) ∣ f₂.eval 0) :
    (p : ℤ) ∣ f.coeff ℓ := by
  have hℓ1 : 1 ≤ ℓ := by
    rcases eq_or_ne ℓ 0 with rfl | hℓ0
    · simp at hcop; omega
    · omega
  by_contra hndvdℓ
  obtain ⟨F, G, hFG, hG_deg, hF_deg, hpF, hpG⟩ :=
    reflect_eq_add_prime_pow_mul_of_not_dvd_coeff hℓ1 hℓ hdvd hndvd0 hndvdℓ
  have hf0_ne : f.eval 0 ≠ 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero]; exact fun h0 ↦ hndvd0 (h0 ▸ dvd_zero _)
  have heval_mul : f.eval 0 = f₁.eval 0 * f₂.eval 0 := by rw [hmul, Polynomial.eval_mul]
  have hf₁0_ne : f₁.eval 0 ≠ 0 := fun h ↦ hf0_ne (by simp [heval_mul, h])
  have hf₂0_ne : f₂.eval 0 ≠ 0 := fun h ↦ hf0_ne (by simp [heval_mul, h])
  have hdeg_f₁ : 0 < (reflect f₁.natDegree f₁).natDegree := by
    rwa [natDegree_reflect_eq_of_eval_zero_ne_zero hf₁0_ne]
  have hdeg_f₂ : 0 < (reflect f₂.natDegree f₂).natDegree := by
    rwa [natDegree_reflect_eq_of_eval_zero_ne_zero hf₂0_ne]
  have hdeg_sum : f.natDegree = f₁.natDegree + f₂.natDegree := by
    rw [hmul, Polynomial.natDegree_mul (Polynomial.ne_zero_of_natDegree_gt hf₁)
      (Polynomial.ne_zero_of_natDegree_gt hf₂)]
  have hFG_mul :
      F + C ((p : ℤ) ^ k) * G = reflect f₁.natDegree f₁ * reflect f₂.natDegree f₂ := by
    rw [hFG, hdeg_sum, hmul, Polynomial.reflect_mul f₁ f₂ le_rfl le_rfl]
  have hbon := dvd_leadingCoeff_of_add_prime_pow_mul_eq_mul hℓ1 hℓ hG_deg hF_deg hp hpF hpG
    (by omega) hcop hdeg_f₁ hdeg_f₂ hFG_mul
  rw [leadingCoeff_reflect_eq_eval_zero hf₁0_ne, leadingCoeff_reflect_eq_eval_zero hf₂0_ne] at hbon
  have hcoeff0 : f.coeff 0 = f₁.eval 0 * f₂.eval 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, heval_mul]
  rcases hbon with hpk₁ | hpk₂
  · exact hndvd0 (hcoeff0 ▸ pow_succ (p : ℤ) k ▸ mul_dvd_mul hpk₁ hp₂)
  · exact hndvd0 (hcoeff0 ▸ pow_succ' (p : ℤ) k ▸ mul_dvd_mul hp₁ hpk₂)

/-- Sharpness of the full prime-power divisibility condition `∀ i < ℓ, (p : ℤ) ^ k ∣ f.coeff i` in
`dvd_coeff_of_dvd_eval_zero_mul`: for `(3 + X) * (9 + X) = 27 + 12 * X + X ^ 2` with `p = 3`,
`k = 3`, and `ℓ = 2`, `p ^ k` divides `f.coeff 0` and `p` divides `f.coeff i` for every `i < ℓ`,
yet `p` does not divide `f.coeff ℓ = 1`. -/
theorem exists_mul_not_dvd_coeff_of_weakened_dvd :
    ∃ (f f₁ f₂ : ℤ[X]) (p k ℓ : ℕ),
      0 < f₁.natDegree ∧ 0 < f₂.natDegree ∧ f = f₁ * f₂ ∧
      p.Prime ∧ 2 ≤ k ∧ ℓ ≤ f.natDegree ∧ k.Coprime ℓ ∧
      ((p : ℤ) ^ k) ∣ f.coeff 0 ∧
      (∀ i < ℓ, (p : ℤ) ∣ f.coeff i) ∧
      ¬ ((p : ℤ) ^ (k + 1)) ∣ f.coeff 0 ∧
      (p : ℤ) ∣ f₁.eval 0 ∧ (p : ℤ) ∣ f₂.eval 0 ∧
      ¬ (p : ℤ) ∣ f.coeff ℓ := by
  let f : ℤ[X] := 27 + 12 * X + X ^ 2
  have hc0 : f.coeff 0 = 27 := by simp [f]
  have hc1 : f.coeff 1 = 12 := by simp [f]
  have hc2 : f.coeff 2 = 1 := by simp [f, Polynomial.coeff_X]
  have he₁ : (3 + X : ℤ[X]).eval 0 = 3 := by simp
  have he₂ : (9 + X : ℤ[X]).eval 0 = 9 := by simp
  refine ⟨f, 3 + X, 9 + X, 3, 3, 2,
    Polynomial.le_natDegree_of_ne_zero (n := 1) (by simp),
    Polynomial.le_natDegree_of_ne_zero (n := 1) (by simp),
    by dsimp [f]; ring, by decide, by decide,
    Polynomial.le_natDegree_of_ne_zero (n := 2) (by rw [hc2]; exact one_ne_zero),
    by decide, by rw [hc0]; decide, ?_, by rw [hc0]; decide,
    by rw [he₁]; decide, by rw [he₂]; decide, by rw [hc2]; decide⟩
  intro i hi
  interval_cases i <;> [rw [hc0]; rw [hc1]] <;> decide

end Papers.arxiv_2309_08502

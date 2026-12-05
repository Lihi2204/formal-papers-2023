module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Dastbasteh, Josu Etxezarreta Martinez,
   Andrew Nemec, Antonio deMarti iOlius, Pedro Crespo Bofill, "An infinite class of quantum
   codes derived from duadic constacyclic codes", arXiv:2312.06504 (v2),
   https://arxiv.org/abs/2312.06504. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_06504.Defs
public import PaperLib.InformationTheory.Coding.BCHBound
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases

/-!
# Constacyclic Roots and Factorization of `X ^ n - a` over `𝔽₄`

This module formalizes the root-theoretic foundation of quaternary constacyclic codes from
Section 2.1 of `arXiv:2312.06504v2`:

* Orders of units in `𝔽₄ˣ` (`gf4_unit_cases`, `gf4_orderOf_unit_dvd_three`,
  `gf4_orderOf_unit_eq_one_or_three`) and arithmetic properties of `Ω_a = {k * t + 1 : 0 ≤ k < n}`
  (`mem_omegaSet_iff`, `card_omegaSet`, `four_mul_mem_omegaSet`, `cyclotomicCoset4_subset_omegaSet`,
  `neg_two_mul_mem_omegaSet`).
* Root correspondence between `Ω_a` and roots of `X ^ n - C (a : GF4)` in an extension field
  `K / 𝔽₄` equipped with `IsConstacyclicRoot n a α` (`aeval_pow_X_pow_sub_C_eq_zero`,
  `eq_pow_omegaSet_of_aeval_X_pow_sub_C_eq_zero`, `pow_val_injOn_omegaSet`,
  `map_X_pow_sub_C_eq_prod_omegaSet`).
* Existence of a finite field extension `K / 𝔽₄` with a constacyclic root `α` for every odd `n`
  and `a ∈ 𝔽₄ˣ` (`isPrimitiveRoot_constacyclic_exists`).

## Main declarations

* `Papers.arxiv_2312_06504.gf4_unit_cases`, `gf4_orderOf_unit_dvd_three`,
  `gf4_orderOf_unit_eq_one_or_three`
* `Papers.arxiv_2312_06504.coprime_four_orderOf_mul`, `neZero_orderOf_mul`
* `Papers.arxiv_2312_06504.mem_omegaSet_iff`, `card_omegaSet`, `four_mul_mem_omegaSet`,
  `cyclotomicCoset4_subset_omegaSet`, `neg_two_mul_mem_omegaSet`
* `Papers.arxiv_2312_06504.aeval_pow_X_pow_sub_C_eq_zero`,
  `eq_pow_omegaSet_of_aeval_X_pow_sub_C_eq_zero`, `pow_val_injOn_omegaSet`,
  `map_X_pow_sub_C_eq_prod_omegaSet`
* `Papers.arxiv_2312_06504.isPrimitiveRoot_constacyclic_exists`

## Source correspondence

* Section 2.1: Structure of `Ω_a`, `4`-cyclotomic cosets, and roots of `X^n - a` over `𝔽₄`.
-/

public section

namespace Papers.arxiv_2312_06504

open Polynomial TauCeti

/-! ### Order of units in `𝔽₄ˣ` and basic properties of `Ω_a` -/

/-- Every unit `a ∈ 𝔽₄ˣ` satisfies `a = 1 ∨ a = omegaUnit ∨ a = omegaUnit ^ 2`. -/
theorem gf4_unit_cases (a : GF4ˣ) :
    a = 1 ∨ a = omegaUnit ∨ a = omegaUnit ^ 2 := by
  rcases gf4_eq_cases (a : GF4) with h | h | h | h
  · exact False.elim (a.ne_zero h)
  · left; exact Units.ext h
  · right; left; exact Units.ext h
  · right; right; exact Units.ext (by simpa using h)

/-- Every unit `a ∈ 𝔽₄ˣ` has multiplicative order dividing `3` (`1` or `3`). -/
theorem gf4_orderOf_unit_dvd_three (a : GF4ˣ) : orderOf a ∣ 3 := by
  rcases gf4_unit_cases a with rfl | rfl | rfl
  · simp
  · simp
  · have hpow : orderOf (omegaUnit ^ 2) = 3 := by
      rw [orderOf_pow' omegaUnit (by decide), orderOf_omegaUnit]
      decide
    rw [hpow]

/-- The order of `a ∈ 𝔽₄ˣ` is `1` (iff `a = 1`) or `3` (iff `a ≠ 1`). -/
theorem gf4_orderOf_unit_eq_one_or_three (a : GF4ˣ) :
    orderOf a = 1 ∨ orderOf a = 3 := by
  rcases gf4_unit_cases a with rfl | rfl | rfl
  · left; simp
  · right; simp
  · right
    rw [orderOf_pow' omegaUnit (by decide), orderOf_omegaUnit]
    decide

/-- For any `a ∈ 𝔽₄ˣ`, `4` is coprime to `orderOf a * n` whenever `Odd n`. -/
theorem coprime_four_orderOf_mul {n : ℕ} (hn : Odd n) (a : GF4ˣ) :
    Nat.Coprime 4 (orderOf a * n) := by
  have h2n : ¬ 2 ∣ n := fun h ↦ by obtain ⟨k, rfl⟩ := hn; omega
  have h4n : Nat.Coprime 4 n := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.coprime_pow_left_iff (by norm_num)]
    exact Nat.prime_two.coprime_iff_not_dvd.mpr h2n
  rcases gf4_orderOf_unit_eq_one_or_three a with ht | ht
  · simpa [ht] using h4n
  · rw [ht]
    exact Nat.Coprime.mul_right (by decide) h4n

/-- For any `a ∈ 𝔽₄ˣ` and `n > 0`, `NeZero (orderOf a * n)`. -/
theorem neZero_orderOf_mul {n : ℕ} (hn : 0 < n) (a : GF4ˣ) :
    NeZero (orderOf a * n) := by
  refine ⟨?_⟩
  rcases gf4_orderOf_unit_eq_one_or_three a with ht | ht <;> rw [ht] <;> omega

/-- For `t = orderOf a` (`1` or `3`) and `0 < n`, `s ∈ omegaSet n t` iff `s.val % t = 1 % t`. -/
theorem mem_omegaSet_iff {n : ℕ} (hn : 0 < n) (a : GF4ˣ) (s : ZMod (orderOf a * n)) :
    s ∈ omegaSet n (orderOf a) ↔ s.val % orderOf a = 1 % orderOf a := by
  have : NeZero (orderOf a * n) := neZero_orderOf_mul hn a
  rw [omegaSet_def, Finset.mem_image]
  rcases gf4_orderOf_unit_eq_one_or_three a with ht | ht
  · have hmod1 : ∀ x : ℕ, x % orderOf a = 1 % orderOf a := by
      intro x; rw [ht, Nat.mod_one, Nat.mod_one]
    simp only [hmod1, iff_true]
    have hlt : s.val < n := by
      have h1 : s.val < orderOf a * n := s.val_lt
      have h2 : orderOf a * n = n := by rw [ht, one_mul]
      omega
    have hmul_eq : ∀ k : ℕ, k * orderOf a + 1 = k + 1 := fun k ↦ by
      rw [congrArg (k * ·) ht, mul_one]
    have hden_eq : orderOf a * n = n := by rw [ht, one_mul]
    rcases Nat.eq_zero_or_pos s.val with hs0 | hspos
    · refine ⟨n - 1, Finset.mem_range.mpr (by omega), ?_⟩
      apply ZMod.val_injective
      rw [ZMod.val_natCast, hs0, hmul_eq (n - 1), hden_eq,
        show n - 1 + 1 = n by omega, Nat.mod_self]
    · refine ⟨s.val - 1, Finset.mem_range.mpr (by omega), ?_⟩
      apply ZMod.val_injective
      rw [ZMod.val_natCast, hmul_eq (s.val - 1), show s.val - 1 + 1 = s.val by omega,
        Nat.mod_eq_of_lt s.val_lt]
  · constructor
    · rintro ⟨k, hk, rfl⟩
      rw [Finset.mem_range] at hk
      have hlt : k * orderOf a + 1 < orderOf a * n := by rw [ht]; omega
      have hval : ((k * orderOf a + 1 : ℕ) : ZMod (orderOf a * n)).val = k * orderOf a + 1 := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      rw [hval, ht]
      omega
    · intro hs
      have hlt : s.val < 3 * n := by
        have h1 : s.val < orderOf a * n := s.val_lt
        have h2 : orderOf a * n = 3 * n := congrArg (· * n) ht
        omega
      have hs3 : s.val % 3 = 1 :=
        (congrArg (fun t ↦ s.val % t) ht).symm.trans (hs.trans (by rw [ht]))
      obtain ⟨sv, hsv⟩ : ∃ sv : ℕ, sv = s.val := ⟨s.val, rfl⟩
      rw [← hsv] at hlt hs3
      refine ⟨sv / 3, Finset.mem_range.mpr (by omega), ?_⟩
      apply ZMod.val_injective
      have hlt' : sv / 3 * orderOf a + 1 < orderOf a * n := by
        have hmul : sv / 3 * orderOf a = sv / 3 * 3 := congrArg (sv / 3 * ·) ht
        have hrhs : orderOf a * n = 3 * n := congrArg (· * n) ht
        omega
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt', ← hsv]
      have heq3 : sv / 3 * 3 + 1 = sv := by omega
      calc sv / 3 * orderOf a + 1 = sv / 3 * 3 + 1 := by rw [congrArg (sv / 3 * ·) ht]
        _ = sv := heq3

/-- Cardinality of `omegaSet n (orderOf a)` is `n`. -/
@[simp]
theorem card_omegaSet {n : ℕ} (hn : 0 < n) (a : GF4ˣ) :
    (omegaSet n (orderOf a)).card = n := by
  have : NeZero (orderOf a * n) := neZero_orderOf_mul hn a
  rw [omegaSet_def, Finset.card_image_of_injOn]
  · exact Finset.card_range n
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
    have hval := congrArg ZMod.val heq
    rcases gf4_orderOf_unit_eq_one_or_three a with ht | ht
    · rw [ZMod.val_natCast, ZMod.val_natCast, ht, one_mul, mul_one, mul_one] at hval
      have h1 : k₁ + 1 < n ∨ k₁ + 1 = n := by omega
      have h2 : k₂ + 1 < n ∨ k₂ + 1 = n := by omega
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval; omega
      · rw [Nat.mod_eq_of_lt h1, h2, Nat.mod_self] at hval; omega
      · rw [h1, Nat.mod_self, Nat.mod_eq_of_lt h2] at hval; omega
      · omega
    · rw [ZMod.val_natCast, ZMod.val_natCast, ht] at hval
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
      omega

private lemma mul_val_mod_eq_one_of_orderOf_three {n : ℕ} (hn : 0 < n) {a : GF4ˣ}
    (ht : orderOf a = 3) (c : ZMod (orderOf a * n))
    (hc : ZMod.castHom ⟨n, by rw [ht]⟩ (ZMod 3) c = 1)
    {s : ZMod (orderOf a * n)} (hs : s.val % orderOf a = 1 % orderOf a) :
    (c * s).val % orderOf a = 1 % orderOf a := by
  have : NeZero (orderOf a * n) := neZero_orderOf_mul hn a
  have hs3 : s.val % 3 = 1 :=
    (congrArg (fun t ↦ s.val % t) ht).symm.trans (hs.trans (by rw [ht]))
  have h3 : (3 : ℕ) ∣ orderOf a * n := ⟨n, by rw [ht]⟩
  have hval1 : ZMod.castHom h3 (ZMod 3) s = 1 := by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ← ZMod.natCast_mod, hs3, Nat.cast_one]
  have hval2 : ZMod.castHom h3 (ZMod 3) (c * s) = 1 := by
    rw [map_mul, hc, hval1, mul_one]
  have hcast : ((c * s).val : ZMod 3) = 1 := by
    calc ((c * s).val : ZMod 3) = ((c * s).cast : ZMod 3) := by rw [ZMod.cast_eq_val]
      _ = ZMod.castHom h3 (ZMod 3) (c * s) := (ZMod.castHom_apply _).symm
      _ = 1 := hval2
  have hm := congrArg ZMod.val hcast
  rw [ZMod.val_natCast, ZMod.val_one] at hm
  exact (congrArg (fun t ↦ (c * s).val % t) ht).trans (hm.trans (by rw [ht]))

/-- `omegaSet n (orderOf a)` is closed under multiplication by `4`. -/
theorem four_mul_mem_omegaSet {n : ℕ} (hn : 0 < n) (a : GF4ˣ) {s : ZMod (orderOf a * n)}
    (hs : s ∈ omegaSet n (orderOf a)) :
    (4 : ZMod (orderOf a * n)) * s ∈ omegaSet n (orderOf a) := by
  have : NeZero (orderOf a * n) := neZero_orderOf_mul hn a
  rw [mem_omegaSet_iff hn a] at hs ⊢
  rcases gf4_orderOf_unit_eq_one_or_three a with ht | ht
  · have hmod1 : ∀ x : ℕ, x % orderOf a = 1 % orderOf a := by
      intro x; rw [ht, Nat.mod_one, Nat.mod_one]
    exact hmod1 _
  · exact mul_val_mod_eq_one_of_orderOf_three hn ht 4 (by rw [map_ofNat]; decide) hs

/-- Every `4`-cyclotomic coset of `s ∈ omegaSet n (orderOf a)` lies in `omegaSet n (orderOf a)`. -/
theorem cyclotomicCoset4_subset_omegaSet {n : ℕ} (hn : 0 < n) (a : GF4ˣ)
    {s : ZMod (orderOf a * n)} (hs : s ∈ omegaSet n (orderOf a)) :
    cyclotomicCoset4 (orderOf a * n) s ⊆ omegaSet n (orderOf a) := by
  have : NeZero (orderOf a * n) := neZero_orderOf_mul hn a
  intro x hx
  rw [cyclotomicCoset4_def, ZMod.mem_cyclotomicCoset] at hx
  rcases hx with ⟨k, rfl⟩
  induction k with
  | zero => simpa using hs
  | succ k ih =>
    have hstep : s * ((4 : ℕ) : ZMod (orderOf a * n)) ^ (k + 1) =
        (4 : ZMod (orderOf a * n)) * (s * ((4 : ℕ) : ZMod (orderOf a * n)) ^ k) := by ring
    rw [hstep]
    exact four_mul_mem_omegaSet hn a ih

/-- In `omegaSet n (orderOf a)`, `μ_{-2}(s) = -2 * s` again belongs to `omegaSet n (orderOf a)`. -/
theorem neg_two_mul_mem_omegaSet {n : ℕ} (hn : 0 < n) (a : GF4ˣ) {s : ZMod (orderOf a * n)}
    (hs : s ∈ omegaSet n (orderOf a)) :
    (-2 : ZMod (orderOf a * n)) * s ∈ omegaSet n (orderOf a) := by
  have : NeZero (orderOf a * n) := neZero_orderOf_mul hn a
  rw [mem_omegaSet_iff hn a] at hs ⊢
  rcases gf4_orderOf_unit_eq_one_or_three a with ht | ht
  · have hmod1 : ∀ x : ℕ, x % orderOf a = 1 % orderOf a := by
      intro x; rw [ht, Nat.mod_one, Nat.mod_one]
    exact hmod1 _
  · exact mul_val_mod_eq_one_of_orderOf_three hn ht (-2)
      (by rw [map_neg, map_ofNat]; decide) hs

/-! ### Constacyclic roots and polynomial factorization of `X^n - a` -/

section ConstacyclicRoots

variable {K : Type*} [Field K] [Algebra GF4 K]

/-- In `𝔽₄`, every unit satisfies `a ^ 3 = 1`. -/
theorem gf4_unit_pow_three (a : GF4ˣ) : (a : GF4) ^ 3 = 1 := by
  rcases gf4_unit_cases a with rfl | rfl | rfl
  · simp
  · simp
  · rw [Units.val_pow_eq_pow_val, coe_omegaUnit, ← pow_mul, mul_comm 2 3, pow_mul,
      omega_pow_three, one_pow]

/-- Over `GF4` (`0 < n`), if `IsConstacyclicRoot n a α`, then `α ^ s.val` is a root
of `X ^ n - C (a : GF4)` for every `s ∈ omegaSet n (orderOf a)`. -/
theorem aeval_pow_X_pow_sub_C_eq_zero {n : ℕ} (hn : 0 < n) {a : GF4ˣ} {α : K}
    (hα : IsConstacyclicRoot n a α) {s : ZMod (orderOf a * n)}
    (hs : s ∈ omegaSet n (orderOf a)) :
    Polynomial.aeval (α ^ s.val) (X ^ n - C (a : GF4)) = 0 := by
  rw [mem_omegaSet_iff hn a] at hs
  simp only [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero]
  rw [← pow_mul, mul_comm s.val n]
  rcases gf4_orderOf_unit_eq_one_or_three a with ht | ht
  · have ha1 : a = 1 := orderOf_eq_one_iff.mp ht
    have haK : algebraMap GF4 K (a : GF4) = 1 := by rw [ha1, Units.val_one, map_one]
    rw [pow_mul, hα.2, haK, one_pow]
  · have hs3 : s.val % 3 = 1 :=
      (congrArg (fun t ↦ s.val % t) ht).symm.trans (hs.trans (by rw [ht]))
    have hs_eq : s.val = 1 + 3 * (s.val / 3) := by omega
    rw [hs_eq, mul_add, mul_one, pow_add,
      show n * (3 * (s.val / 3)) = 3 * (n * (s.val / 3)) by ring]
    calc
      α ^ n * α ^ (3 * (n * (s.val / 3)))
          = algebraMap GF4 K (a : GF4) * (α ^ n) ^ (3 * (s.val / 3)) := by
            rw [show 3 * (n * (s.val / 3)) = n * (3 * (s.val / 3)) by ring, pow_mul α n, hα.2]
      _ = algebraMap GF4 K (a : GF4) * (algebraMap GF4 K (a : GF4) ^ 3) ^ (s.val / 3) := by
            rw [hα.2, ← pow_mul (algebraMap GF4 K (a : GF4)) 3]
      _ = algebraMap GF4 K (a : GF4) := by
            rw [← map_pow, gf4_unit_pow_three, map_one, one_pow, mul_one]

/-- Every root of `X ^ n - C (a : GF4)` in `K` is of the form `α ^ s.val` for a unique
`s ∈ omegaSet n (orderOf a)`, when `IsConstacyclicRoot n a α` and `0 < n`. -/
theorem eq_pow_omegaSet_of_aeval_X_pow_sub_C_eq_zero {n : ℕ} (hn : 0 < n) {a : GF4ˣ} {α : K}
    (hα : IsConstacyclicRoot n a α) {β : K}
    (hβ : Polynomial.aeval β (X ^ n - C (a : GF4)) = 0) :
    ∃ s ∈ omegaSet n (orderOf a), α ^ s.val = β := by
  have : NeZero (orderOf a * n) := neZero_orderOf_mul hn a
  have hβn : β ^ n = algebraMap GF4 K (a : GF4) := by
    simpa [sub_eq_zero] using hβ
  have haK_ne : algebraMap GF4 K (a : GF4) ≠ 0 :=
    (map_ne_zero (algebraMap GF4 K)).mpr a.ne_zero
  have hquot : (β * α⁻¹) ^ n = 1 := by
    rw [mul_pow, inv_pow, hβn, hα.2, mul_inv_cancel₀ haK_ne]
  have hq_ord : (β * α⁻¹) ^ (orderOf a * n) = 1 := by
    rw [mul_comm (orderOf a) n, pow_mul, hquot, one_pow]
  obtain ⟨m, hm_lt, hm_eq⟩ := hα.1.eq_pow_of_pow_eq_one hq_ord
  have hmn : (α ^ m) ^ n = 1 := by rw [hm_eq, hquot]
  have h_dvd : (orderOf a * n) ∣ (m * n) := by
    rw [← hα.1.pow_eq_one_iff_dvd, pow_mul, hmn]
  have hdvd_a : orderOf a ∣ m := Nat.dvd_of_mul_dvd_mul_right hn (by simpa [mul_comm] using h_dvd)
  obtain ⟨k, rfl⟩ := hdvd_a
  have hk_lt : k < n := by
    have ht_pos : 0 < orderOf a := by
      rcases gf4_orderOf_unit_eq_one_or_three a with ht | ht <;> rw [ht] <;> decide
    exact (Nat.mul_lt_mul_left ht_pos).mp hm_lt
  set s : ZMod (orderOf a * n) := ((k * orderOf a + 1 : ℕ) : ZMod (orderOf a * n))
  have hs_mem : s ∈ omegaSet n (orderOf a) :=
    Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk_lt, rfl⟩
  refine ⟨s, hs_mem, ?_⟩
  have hpow_mod : α ^ s.val = α ^ (k * orderOf a + 1) := by
    have hdiv := Nat.div_add_mod (k * orderOf a + 1) (orderOf a * n)
    have hmod : s.val = (k * orderOf a + 1) % (orderOf a * n) :=
      ZMod.val_natCast _ (k * orderOf a + 1)
    calc
      α ^ s.val = α ^ ((k * orderOf a + 1) % (orderOf a * n)) := by rw [hmod]
      _ = α ^ ((k * orderOf a + 1) % (orderOf a * n)) *
            (α ^ (orderOf a * n)) ^ ((k * orderOf a + 1) / (orderOf a * n)) := by
            rw [hα.1.pow_eq_one, one_pow, mul_one]
      _ = α ^ ((k * orderOf a + 1) % (orderOf a * n) +
            (orderOf a * n) * ((k * orderOf a + 1) / (orderOf a * n))) := by
            rw [← pow_mul, ← pow_add]
      _ = α ^ (k * orderOf a + 1) := by rw [add_comm, hdiv]
  have hα_ne : α ≠ 0 := hα.1.ne_zero (NeZero.ne (orderOf a * n))
  rw [hpow_mod, mul_comm k (orderOf a), pow_add, pow_one, hm_eq, mul_assoc, inv_mul_cancel₀ hα_ne,
    mul_one]

/-- Roots `α ^ s.val` for `s ∈ omegaSet n (orderOf a)` are pairwise distinct. -/
theorem pow_val_injOn_omegaSet {n : ℕ} (hn : 0 < n) (a : GF4ˣ) {α : K}
    (hα : IsConstacyclicRoot n a α) :
    Set.InjOn (fun s : ZMod (orderOf a * n) ↦ α ^ s.val) (omegaSet n (orderOf a)) := by
  have : NeZero (orderOf a * n) := neZero_orderOf_mul hn a
  intro s _ t _ hst
  exact ZMod.pow_val_injective hα.1 hst

/-- Complete factorization of `X ^ n - C (a : GF4)` into linear factors over `K` at the
roots `α ^ s.val` (`s ∈ omegaSet n (orderOf a)`). -/
theorem map_X_pow_sub_C_eq_prod_omegaSet {n : ℕ} (hn : 0 < n) {a : GF4ˣ} {α : K}
    (hα : IsConstacyclicRoot n a α) :
    (X ^ n - C (a : GF4)).map (algebraMap GF4 K) =
      ∏ s ∈ omegaSet n (orderOf a), (X - C (α ^ s.val)) := by
  classical
  have : NeZero (orderOf a * n) := neZero_orderOf_mul hn a
  set P : K[X] := (X ^ n - C (a : GF4)).map (algebraMap GF4 K)
  set Q : K[X] := ∏ s ∈ omegaSet n (orderOf a), (X - C (α ^ s.val))
  have hP_eq : P = X ^ n - C (algebraMap GF4 K (a : GF4)) := by simp [P]
  have hP_monic : P.Monic := hP_eq ▸ monic_X_pow_sub_C _ hn.ne'
  have hP_ne : P ≠ 0 := hP_monic.ne_zero
  have hQ_monic : Q.Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hQ_dvd : Q ∣ P := by
    have hprod_eq : Q =
        (Multiset.map (fun b : K ↦ X - C b)
          ((omegaSet n (orderOf a)).val.map (fun s : ZMod (orderOf a * n) ↦ α ^ s.val))).prod := by
      dsimp [Q]
      rw [Finset.prod_eq_multiset_prod, Multiset.map_map]
      rfl
    rw [hprod_eq, Multiset.prod_X_sub_C_dvd_iff_le_roots hP_ne]
    have hnodup : (Multiset.map (fun s : ZMod (orderOf a * n) ↦ α ^ s.val)
        (omegaSet n (orderOf a)).val).Nodup := by
      refine Multiset.Nodup.map_on ?_ (omegaSet n (orderOf a)).nodup
      intro s _ t _ hst
      exact ZMod.pow_val_injective hα.1 hst
    refine (Multiset.le_iff_subset hnodup).mpr fun β hβ ↦ ?_
    obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.mp hβ
    rw [mem_roots hP_ne, IsRoot.def, eval_map, ← aeval_def]
    exact aeval_pow_X_pow_sub_C_eq_zero hn hα hs
  have hdeg_P : P.natDegree = n := by rw [hP_eq, natDegree_X_pow_sub_C]
  have hdeg_Q : Q.natDegree = n := by
    rw [natDegree_prod _ _ fun _ _ ↦ X_sub_C_ne_zero _]
    have hsum : ∑ s ∈ omegaSet n (orderOf a), (X - C (α ^ s.val)).natDegree =
        ∑ _ ∈ omegaSet n (orderOf a), 1 :=
      Finset.sum_congr rfl fun _ _ ↦ natDegree_X_sub_C _
    rw [hsum, Finset.sum_const, smul_eq_mul, mul_one, card_omegaSet hn a]
  obtain ⟨r, hr⟩ := hQ_dvd
  have hr_ne : r ≠ 0 := fun hr0 ↦ hP_ne (by rw [hr, hr0, mul_zero])
  have hr_deg : r.natDegree = 0 := by
    have hsum := natDegree_mul hQ_monic.ne_zero hr_ne
    rw [← hr, hdeg_P, hdeg_Q] at hsum
    omega
  have hrC := eq_C_of_natDegree_eq_zero hr_deg
  rw [hrC] at hr
  have hc_one : r.coeff 0 = 1 := by
    have hlead := congrArg Polynomial.leadingCoeff hr
    rw [hP_monic.leadingCoeff, leadingCoeff_mul, hQ_monic.leadingCoeff, one_mul,
      leadingCoeff_C] at hlead
    exact hlead.symm
  rw [hr, hc_one, map_one, mul_one]

end ConstacyclicRoots

/-- When `Odd n` (`0 < n`), there exists a finite field extension `K / 𝔽₄` equipped with a
constacyclic root `α` (`IsConstacyclicRoot n a α`). -/
theorem isPrimitiveRoot_constacyclic_exists (n : ℕ) (hn : Odd n) (a : GF4ˣ) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra GF4 K) (_ : Finite K) (α : K),
      IsConstacyclicRoot n a α := by
  classical
  have hn_pos : 0 < n := hn.pos
  have ht_pos : 0 < orderOf a := by
    rcases gf4_orderOf_unit_eq_one_or_three a with ht | ht <;> rw [ht] <;> decide
  have hm_pos : 0 < orderOf a * n := Nat.mul_pos ht_pos hn_pos
  have : NeZero (orderOf a * n) := neZero_orderOf_mul hn_pos a
  let f : GF4[X] := X ^ (orderOf a * n) - 1
  let K := f.SplittingField
  have : FiniteDimensional GF4 K := Polynomial.IsSplittingField.finiteDimensional K f
  have : Finite K := Module.finite_of_finite GF4
  have hsplits : (X ^ (orderOf a * n) - (1 : K[X])).Splits := by
    have hs := Polynomial.SplittingField.splits f
    have hmap : f.map (algebraMap GF4 K) = X ^ (orderOf a * n) - 1 := by simp [f]
    rwa [hmap] at hs
  have hcop : Nat.Coprime (orderOf a * n) 2 := by
    have h2n : Nat.Coprime n 2 := hn.coprime_two_right
    rcases gf4_orderOf_unit_eq_one_or_three a with ht | ht
    · simpa [ht] using h2n
    · rw [ht]; exact Nat.Coprime.mul_left (by decide) h2n
  have hsep : (X ^ (orderOf a * n) - (1 : K[X])).Separable := by
    have hne0 : ((orderOf a * n : ℕ) : K) ≠ 0 := by
      have hchar4 : CharP GF4 2 := inferInstance
      have hcharK : CharP K 2 := charP_of_injective_algebraMap (algebraMap GF4 K).injective 2
      intro h0
      have hdvd : 2 ∣ orderOf a * n := (CharP.cast_eq_zero_iff K 2 (orderOf a * n)).mp h0
      have h1 : 2 ∣ Nat.gcd (orderOf a * n) 2 := Nat.dvd_gcd hdvd dvd_rfl
      rw [hcop.gcd_eq_one] at h1
      omega
    simpa using Polynomial.separable_X_pow_sub_C (1 : K) hne0 one_ne_zero
  have hroots_card : (X ^ (orderOf a * n) - (1 : K[X])).roots.card = orderOf a * n := by
    rw [← hsplits.natDegree_eq_card_roots, ← C_1, natDegree_X_pow_sub_C]
  have hroots_nodup : (X ^ (orderOf a * n) - (1 : K[X])).roots.Nodup :=
    Polynomial.nodup_roots hsep
  have hcard_roots : Nat.card (rootsOfUnity (orderOf a * n) K) = orderOf a * n := by
    let ι : (X ^ (orderOf a * n) - (1 : K[X])).roots.toFinset → rootsOfUnity (orderOf a * n) K :=
      fun ⟨x, hx⟩ ↦
        have hxroot : x ^ (orderOf a * n) = 1 := by
          have hm := Multiset.mem_toFinset.mp hx
          rw [← C_1, mem_roots (X_pow_sub_C_ne_zero hm_pos 1), IsRoot.def] at hm
          simpa [sub_eq_zero] using hm
        have hxne : x ≠ 0 := fun h0 ↦ by
          rw [h0, zero_pow hm_pos.ne'] at hxroot; exact zero_ne_one hxroot
        ⟨Units.mk0 x hxne, (mem_rootsOfUnity (orderOf a * n) _).mpr (Units.ext hxroot)⟩
    have hsurj : Function.Surjective ι := by
      rintro ⟨u, hu⟩
      have hu1 : (u : K) ^ (orderOf a * n) = 1 :=
        Units.ext_iff.mp ((mem_rootsOfUnity (orderOf a * n) u).mp hu)
      have humem : (u : K) ∈ (X ^ (orderOf a * n) - (1 : K[X])).roots.toFinset := by
        rw [Multiset.mem_toFinset, ← C_1, mem_roots (X_pow_sub_C_ne_zero hm_pos 1), IsRoot.def]
        simp [hu1]
      exact ⟨⟨(u : K), humem⟩, Subtype.ext (Units.ext rfl)⟩
    have hinj : Function.Injective ι := by
      intro ⟨x₁, _⟩ ⟨x₂, _⟩ heq
      exact Subtype.ext (congrArg (fun z : rootsOfUnity (orderOf a * n) K ↦ ((z : Kˣ) : K)) heq)
    have : Fintype (rootsOfUnity (orderOf a * n) K) := Fintype.ofFinite _
    have h1 := Fintype.card_of_bijective ⟨hinj, hsurj⟩
    rw [Nat.card_eq_fintype_card, ← h1, Fintype.card_coe,
      Multiset.toFinset_card_of_nodup hroots_nodup, hroots_card]
  have hc : IsCyclic (rootsOfUnity (orderOf a * n) K) := rootsOfUnity.isCyclic K (orderOf a * n)
  obtain ⟨ζ₀, hζ₀⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hc
  rw [hcard_roots] at hζ₀
  have hζ₀_prim : IsPrimitiveRoot ((ζ₀ : Kˣ) : K) (orderOf a * n) := by
    rw [IsPrimitiveRoot.iff_orderOf]
    exact orderOf_units.trans ((Subgroup.orderOf_coe ζ₀).trans hζ₀)
  set ζ : K := ((ζ₀ : Kˣ) : K)
  rcases gf4_orderOf_unit_eq_one_or_three a with ht | ht
  · have ha1 : a = 1 := orderOf_eq_one_iff.mp ht
    refine ⟨K, inferInstance, inferInstance, inferInstance, ζ, hζ₀_prim, ?_⟩
    rw [ha1, Units.val_one, map_one]
    have h1 := hζ₀_prim.pow_eq_one
    rwa [ht, one_mul] at h1
  · have : NeZero (orderOf a) := ⟨ht_pos.ne'⟩
    have hβ_prim : IsPrimitiveRoot (ζ ^ n) (orderOf a) := by
      have h := hζ₀_prim.pow_of_dvd hn_pos.ne' (dvd_mul_left n (orderOf a))
      simpa [Nat.mul_div_cancel _ hn_pos] using h
    have ha_ord : (algebraMap GF4 K (a : GF4)) ^ orderOf a = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one, map_one]
    obtain ⟨k, hk_lt, hk_pow⟩ := hβ_prim.eq_pow_of_pow_eq_one ha_ord
    have hk_cop : Nat.Coprime k (orderOf a) := by
      have ha_ne1 : algebraMap GF4 K (a : GF4) ≠ 1 := by
        intro h1
        have ha1 : a = 1 := Units.ext ((algebraMap GF4 K).injective (by simpa using h1))
        rw [ha1, orderOf_one] at ht
        omega
      rw [ht] at hk_lt ⊢
      have hk0 : k ≠ 0 := fun hk0 ↦ by rw [hk0, pow_zero] at hk_pow; exact ha_ne1 hk_pow.symm
      interval_cases k
      · exact False.elim (hk0 rfl)
      · decide
      · decide
    let m₁ := n / 3 ^ (n.factorization 3)
    have hpow_dvd : 3 ^ (n.factorization 3) ∣ n := Nat.ordProj_dvd n 3
    have hm₁_cop3 : Nat.Coprime 3 m₁ :=
      (Nat.prime_three.coprime_iff_not_dvd).mpr
        (Nat.not_dvd_ordCompl Nat.prime_three hn_pos.ne')
    have hm₁_pos : 0 < m₁ := Nat.div_pos (Nat.le_of_dvd hn_pos hpow_dvd) (pow_pos (by decide) _)
    have : NeZero (3 * m₁) := ⟨by omega⟩
    let r_zmod := (ZMod.chineseRemainder hm₁_cop3).symm ((k : ZMod 3), (1 : ZMod m₁))
    let e : ℕ := r_zmod.val
    have he_cast : (e : ZMod (3 * m₁)) = r_zmod := ZMod.natCast_zmod_val r_zmod
    have he3 : (e : ZMod 3) = (k : ZMod 3) := by
      have hfst : ((ZMod.chineseRemainder hm₁_cop3) r_zmod).1 = (k : ZMod 3) :=
        congrArg Prod.fst ((ZMod.chineseRemainder hm₁_cop3).apply_symm_apply
          ((k : ZMod 3), (1 : ZMod m₁)))
      rw [← he_cast] at hfst
      simpa using hfst
    have hem₁ : (e : ZMod m₁) = (1 : ZMod m₁) := by
      have hsnd : ((ZMod.chineseRemainder hm₁_cop3) r_zmod).2 = (1 : ZMod m₁) :=
        congrArg Prod.snd ((ZMod.chineseRemainder hm₁_cop3).apply_symm_apply
          ((k : ZMod 3), (1 : ZMod m₁)))
      rw [← he_cast] at hsnd
      simpa using hsnd
    have he_cop3 : Nat.Coprime e 3 := by
      rw [Nat.coprime_comm, Nat.prime_three.coprime_iff_not_dvd]
      intro hd
      have h0 : (e : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff e 3).mpr hd
      rw [he3] at h0
      have hk3 : 3 ∣ k := (ZMod.natCast_eq_zero_iff k 3).mp h0
      have h1 : 3 ∣ Nat.gcd k (orderOf a) := Nat.dvd_gcd hk3 (by rw [ht])
      rw [hk_cop.gcd_eq_one] at h1
      omega
    have he_cop_m₁ : Nat.Coprime e m₁ := by
      by_cases hm₁1 : m₁ = 1
      · rw [hm₁1]; exact Nat.coprime_one_right e
      · have : Fact (1 < m₁) := ⟨by omega⟩
        have hunit : IsUnit (e : ZMod m₁) := by rw [hem₁]; exact isUnit_one
        exact (ZMod.isUnit_iff_coprime e m₁).mp hunit
    have he_cop_pow : Nat.Coprime e (3 ^ (n.factorization 3)) :=
      Nat.Coprime.pow_right _ he_cop3
    have he_cop_n : Nat.Coprime e n := by
      rw [← Nat.mul_div_cancel' hpow_dvd]
      exact Nat.Coprime.mul_right he_cop_pow he_cop_m₁
    have he_cop_tn : Nat.Coprime e (orderOf a * n) := by
      rw [ht]
      exact Nat.Coprime.mul_right he_cop3 he_cop_n
    refine ⟨K, inferInstance, inferInstance, inferInstance, ζ ^ e,
      hζ₀_prim.pow_of_coprime e he_cop_tn, ?_⟩
    rw [← pow_mul, mul_comm e n, pow_mul]
    have he_mod3 : k ≡ e [MOD 3] := (ZMod.natCast_eq_natCast_iff k e 3).mp he3.symm
    obtain ⟨q₁, q₂, hq⟩ : ∃ q₁ q₂ : ℕ, e + 3 * q₁ = k + 3 * q₂ := by
      rcases le_or_gt e k with hle | hlt
      · obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hle).mp he_mod3.symm
        exact ⟨q, 0, by omega⟩
      · obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hlt.le).mp he_mod3
        exact ⟨0, q, by omega⟩
    have hβ3 : (ζ ^ n) ^ 3 = 1 := ht ▸ hβ_prim.pow_eq_one
    calc
      (ζ ^ n) ^ e = (ζ ^ n) ^ e * ((ζ ^ n) ^ 3) ^ q₁ := by rw [hβ3, one_pow, mul_one]
      _ = (ζ ^ n) ^ e * (ζ ^ n) ^ (3 * q₁) := by rw [← pow_mul (ζ ^ n)]
      _ = (ζ ^ n) ^ (e + 3 * q₁) := by rw [← pow_add (ζ ^ n)]
      _ = (ζ ^ n) ^ (k + 3 * q₂) := by rw [hq]
      _ = (ζ ^ n) ^ k * (ζ ^ n) ^ (3 * q₂) := by rw [pow_add (ζ ^ n)]
      _ = (ζ ^ n) ^ k * ((ζ ^ n) ^ 3) ^ q₂ := by rw [pow_mul (ζ ^ n)]
      _ = algebraMap GF4 K (a : GF4) := by rw [hβ3, one_pow, mul_one, hk_pow]

end Papers.arxiv_2312_06504

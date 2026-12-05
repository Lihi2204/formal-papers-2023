module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinsong Xu, Wenjie Liu, Wenbin Yu, "Quantum
   forgery attacks on COPA,AES-COPA and marble authenticated encryption algorithms",
   arXiv:2309.14368, https://arxiv.org/abs/2309.14368, DOI:
   https://doi.org/10.1007/s11128-021-03036-w. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Irreducibility of the $\mathrm{GF}(2^{128})$ Defining Polynomial

This module defines the canonical 128-bit Galois field modulus
`gf128Poly := X ^ 128 + X ^ 7 + X ^ 2 + X + 1` over `ZMod 2` (`arXiv:2309.14368`, Section 2.1,
Table 1) and proves `irreducible_gf128Poly` unconditionally under standard Lean axioms via Rabin's
irreducibility criterion for degree $2^7 = 128$ (without `native_decide`).

## Main definitions

* `Papers.arxiv_2309_14368.gf128Poly`: $X^{128} + X^7 + X^2 + X + 1 \in \mathbb{F}_2[X]$.

## Main results

* `Papers.arxiv_2309_14368.natDegree_gf128Poly`: `gf128Poly.natDegree = 128`.
* `Papers.arxiv_2309_14368.monic_gf128Poly`: `gf128Poly.Monic`.
* `Papers.arxiv_2309_14368.irreducible_gf128Poly`: `Irreducible gf128Poly`.
-/

public section

namespace Papers.arxiv_2309_14368

open Polynomial Finset

/-- The defining modulus polynomial $X^{128} + X^7 + X^2 + X + 1 \in \mathbb{F}_2[X]$ of
$\mathrm{GF}(2^{128})$ (`arXiv:2309.14368`, Table 1). -/
noncomputable def gf128Poly : (ZMod 2)[X] :=
  X ^ 128 + X ^ 7 + X ^ 2 + X + 1

/-- `gf128Poly` has degree $128$. -/
theorem natDegree_gf128Poly : gf128Poly.natDegree = 128 := by
  have h1 : (X + 1 : (ZMod 2)[X]).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le (by simp) (by simp)
  have h2 : (X ^ 2 + (X + 1) : (ZMod 2)[X]).natDegree ≤ 2 :=
    natDegree_add_le_of_degree_le (by simp) (le_trans (by exact_mod_cast h1) (by decide))
  have h7 : (X ^ 7 + (X ^ 2 + (X + 1)) : (ZMod 2)[X]).natDegree ≤ 7 :=
    natDegree_add_le_of_degree_le (by simp) (le_trans (by exact_mod_cast h2) (by decide))
  have hlt : (X ^ 7 + (X ^ 2 + (X + 1)) : (ZMod 2)[X]).natDegree <
      (X ^ 128 : (ZMod 2)[X]).natDegree := by
    rw [natDegree_X_pow]
    omega
  have heq : gf128Poly = X ^ 128 + (X ^ 7 + (X ^ 2 + (X + 1))) := by
    unfold gf128Poly
    ring
  rw [heq, natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_X_pow]

/-- `gf128Poly` is monic. -/
theorem monic_gf128Poly : gf128Poly.Monic := by
  rw [Monic, leadingCoeff, natDegree_gf128Poly, gf128Poly]
  simp [coeff_X_pow, coeff_X, coeff_one]

private theorem gf128Poly_ne_zero : gf128Poly ≠ 0 := monic_gf128Poly.ne_zero

/-! ### Balanced-Tree Bit-Polynomial Arithmetic for Rabin Irreducibility -/

private noncomputable def polyOfPow2 : ℕ → ℕ → (ZMod 2)[X]
  | 0, a => C ((a % 2 : ℕ) : ZMod 2)
  | k + 1, a =>
    polyOfPow2 k (a % 2 ^ 2 ^ k) + X ^ (2 ^ k) * polyOfPow2 k (a / 2 ^ 2 ^ k)

private def xorPow2 : ℕ → ℕ → ℕ → ℕ
  | 0, a, b => (a + b) % 2
  | k + 1, a, b =>
    xorPow2 k (a % 2 ^ 2 ^ k) (b % 2 ^ 2 ^ k) +
      2 ^ 2 ^ k * xorPow2 k (a / 2 ^ 2 ^ k) (b / 2 ^ 2 ^ k)

private def spreadPow2 : ℕ → ℕ → ℕ
  | 0, a => a % 2
  | k + 1, a =>
    spreadPow2 k (a % 2 ^ 2 ^ k) +
      2 ^ 2 ^ (k + 1) * spreadPow2 k (a / 2 ^ 2 ^ k)

private def mulP0 (h : ℕ) : ℕ :=
  xorPow2 8 h (xorPow2 8 (h * 2) (xorPow2 8 (h * 4) (h * 128)))

private def redOnce (x : ℕ) : ℕ :=
  xorPow2 8 (x % 2 ^ 128) (mulP0 (x / 2 ^ 128))

private def red128 (x : ℕ) : ℕ := redOnce (redOnce x)

private def sqMod128 (x : ℕ) : ℕ := red128 (spreadPow2 7 x)

private def mulX128 (a : ℕ) : ℕ :=
  let s := (a * 2) % (2 ^ 128)
  if a / (2 ^ 127) % 2 == 1 then xorPow2 7 s 0x87 else s

private def mulStep (st : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let (a, b, acc) := st
  let acc' := if b % 2 == 1 then xorPow2 7 acc a else acc
  (mulX128 a, b / 2, acc')

private lemma xorPow2_lt (k a b : ℕ) : xorPow2 k a b < 2 ^ 2 ^ k := by
  induction k generalizing a b with
  | zero => exact Nat.mod_lt _ (by omega)
  | succ k ih =>
    have h1 := ih (a % 2 ^ 2 ^ k) (b % 2 ^ 2 ^ k)
    have h2 := ih (a / 2 ^ 2 ^ k) (b / 2 ^ 2 ^ k)
    have hpow : 2 ^ 2 ^ (k + 1) = 2 ^ 2 ^ k * 2 ^ 2 ^ k := by
      rw [pow_succ, mul_two, pow_add]
    rw [xorPow2, hpow]
    nlinarith

private lemma xorPow2_lt_pow : ∀ (m d : ℕ), d ≤ 2 ^ m → ∀ u v, u < 2 ^ d → v < 2 ^ d →
    xorPow2 m u v < 2 ^ d
  | 0, d, hd, u, v, hu, hv => by
    rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
    · have : u = 0 := by omega
      have : v = 0 := by omega
      subst_vars; decide
    · exact Nat.mod_lt _ (by omega)
  | m + 1, d, hd, u, v, hu, hv => by
    by_cases hdm : d ≤ 2 ^ m
    · have hu' : u < 2 ^ 2 ^ m := lt_of_lt_of_le hu (Nat.pow_le_pow_right (by omega) hdm)
      have hv' : v < 2 ^ 2 ^ m := lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) hdm)
      rw [xorPow2, Nat.mod_eq_of_lt hu', Nat.mod_eq_of_lt hv',
        Nat.div_eq_of_lt hu', Nat.div_eq_of_lt hv']
      have hz : xorPow2 m 0 0 = 0 := by
        have := xorPow2_lt_pow m 0 (Nat.zero_le _) 0 0 (by omega) (by omega)
        omega
      rw [hz, mul_zero, add_zero]
      exact xorPow2_lt_pow m d hdm u v hu hv
    · have hq1 : u / 2 ^ 2 ^ m < 2 ^ (d - 2 ^ m) := by
        refine Nat.div_lt_of_lt_mul ?_
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        exact hu
      have hq2 : v / 2 ^ 2 ^ m < 2 ^ (d - 2 ^ m) := by
        refine Nat.div_lt_of_lt_mul ?_
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        exact hv
      have hr := xorPow2_lt m (u % 2 ^ 2 ^ m) (v % 2 ^ 2 ^ m)
      have hq := xorPow2_lt_pow m (d - 2 ^ m) (by rw [pow_succ, mul_two] at hd; omega) _ _ hq1 hq2
      rw [xorPow2]
      have hpow : 2 ^ d = 2 ^ 2 ^ m * 2 ^ (d - 2 ^ m) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      rw [hpow]
      nlinarith

private lemma spreadPow2_lt (k a : ℕ) : spreadPow2 k a < 2 ^ 2 ^ (k + 1) := by
  induction k generalizing a with
  | zero =>
    have : a % 2 < 2 := Nat.mod_lt _ (by omega)
    simp only [spreadPow2]
    omega
  | succ k ih =>
    have h1 := ih (a % 2 ^ 2 ^ k)
    have h2 := ih (a / 2 ^ 2 ^ k)
    have hpow : 2 ^ 2 ^ (k + 2) = 2 ^ 2 ^ (k + 1) * 2 ^ 2 ^ (k + 1) := by
      rw [pow_succ 2 (k + 1), mul_two, pow_add]
    rw [spreadPow2, hpow]
    nlinarith

private lemma mod_two_pow_div_mod_two {a i n : ℕ} (hi : i < n) :
    (a % 2 ^ n) / 2 ^ i % 2 = (a / 2 ^ i) % 2 := by
  have hdvd : 2 ^ (i + 1) ∣ 2 ^ n := Nat.pow_dvd_pow 2 (by omega)
  obtain ⟨t, ht⟩ := hdvd
  have h1 : a = 2 ^ i * (2 * t * (a / 2 ^ n)) + a % 2 ^ n := by
    have hm : 2 ^ i * (2 * t * (a / 2 ^ n)) = 2 ^ n * (a / 2 ^ n) := by
      rw [ht, pow_succ]
      ring
    rw [hm]
    exact (Nat.div_add_mod a (2 ^ n)).symm
  have hdiv : a / 2 ^ i = 2 * t * (a / 2 ^ n) + (a % 2 ^ n) / 2 ^ i := by
    conv_lhs => rw [h1]
    exact Nat.mul_add_div (by positivity) _ _
  rw [hdiv, mul_assoc, Nat.mul_add_mod]

private lemma polyOfPow2_xorPow2 (k a b : ℕ) :
    polyOfPow2 k (xorPow2 k a b) = polyOfPow2 k a + polyOfPow2 k b := by
  induction k generalizing a b with
  | zero =>
    simp only [polyOfPow2, xorPow2, ← map_add]
    congr 1
    rw [Nat.add_mod]
    rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with ha | ha <;>
      rcases (by omega : b % 2 = 0 ∨ b % 2 = 1) with hb | hb <;>
      rw [ha, hb] <;> decide
  | succ k ih =>
    set m := 2 ^ 2 ^ k
    have hm : 0 < m := by positivity
    have hlt := xorPow2_lt k (a % m) (b % m)
    have hmod : (xorPow2 k (a % m) (b % m) + m * xorPow2 k (a / m) (b / m)) % m =
        xorPow2 k (a % m) (b % m) := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    have hdiv : (xorPow2 k (a % m) (b % m) + m * xorPow2 k (a / m) (b / m)) / m =
        xorPow2 k (a / m) (b / m) := by
      rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hlt, zero_add]
    simp only [polyOfPow2, xorPow2]
    rw [hmod, hdiv, ih, ih]
    ring

private lemma polyOfPow2_spreadPow2 (k a : ℕ) :
    polyOfPow2 (k + 1) (spreadPow2 k a) = (polyOfPow2 k a) ^ 2 := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    have : (2 : ZMod 2) = 0 := rfl
    rw [← map_ofNat C 2, this, map_zero]
  induction k generalizing a with
  | zero =>
    have h20 : 2 ^ 2 ^ 0 = 2 := rfl
    have hlt : a % 2 < 2 := Nat.mod_lt _ (by omega)
    simp only [polyOfPow2, spreadPow2, h20]
    rw [Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt]
    simp only [Nat.zero_mod, Nat.cast_zero, map_zero, mul_zero, add_zero]
    rcases (by omega : a % 2 = 0 ∨ a % 2 = 1) with h | h <;> simp [h]
  | succ k ih =>
    set m := 2 ^ 2 ^ (k + 1)
    have hm : 0 < m := by positivity
    have hlt := spreadPow2_lt k (a % 2 ^ 2 ^ k)
    have hmod : (spreadPow2 k (a % 2 ^ 2 ^ k) + m * spreadPow2 k (a / 2 ^ 2 ^ k)) % m =
        spreadPow2 k (a % 2 ^ 2 ^ k) := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    have hdiv : (spreadPow2 k (a % 2 ^ 2 ^ k) + m * spreadPow2 k (a / 2 ^ 2 ^ k)) / m =
        spreadPow2 k (a / 2 ^ 2 ^ k) := by
      rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hlt, zero_add]
    change polyOfPow2 (k + 1)
        ((spreadPow2 k (a % 2 ^ 2 ^ k) + m * spreadPow2 k (a / 2 ^ 2 ^ k)) % m) +
      X ^ (2 ^ (k + 1)) * polyOfPow2 (k + 1)
        ((spreadPow2 k (a % 2 ^ 2 ^ k) + m * spreadPow2 k (a / 2 ^ 2 ^ k)) / m) = _
    rw [hmod, hdiv, ih, ih]
    simp only [polyOfPow2]
    have hpow : X ^ (2 ^ (k + 1)) = (X ^ (2 ^ k) : (ZMod 2)[X]) ^ 2 := by
      rw [pow_succ, mul_two, pow_add, sq]
    rw [hpow]
    calc
      polyOfPow2 k (a % 2 ^ 2 ^ k) ^ 2 +
          (X ^ 2 ^ k) ^ 2 * polyOfPow2 k (a / 2 ^ 2 ^ k) ^ 2 =
        (polyOfPow2 k (a % 2 ^ 2 ^ k) + X ^ 2 ^ k * polyOfPow2 k (a / 2 ^ 2 ^ k)) ^ 2 -
          2 * (polyOfPow2 k (a % 2 ^ 2 ^ k) * (X ^ 2 ^ k * polyOfPow2 k (a / 2 ^ 2 ^ k))) := by
        ring
      _ = (polyOfPow2 k (a % 2 ^ 2 ^ k) + X ^ 2 ^ k * polyOfPow2 k (a / 2 ^ 2 ^ k)) ^ 2 := by
        rw [h2, zero_mul, sub_zero]

private lemma polyOfPow2_eq_sum (k a : ℕ) :
    polyOfPow2 k a = ∑ i ∈ Finset.range (2 ^ k),
      C (((a / 2 ^ i) % 2 : ℕ) : ZMod 2) * X ^ i := by
  induction k generalizing a with
  | zero => simp [polyOfPow2]
  | succ k ih =>
    rw [polyOfPow2, ih, ih]
    have hrange : Finset.range (2 ^ (k + 1)) =
        Finset.range (2 ^ k) ∪ (Finset.range (2 ^ k)).map (addLeftEmbedding (2 ^ k)) := by
      ext j
      simp only [mem_range, mem_union, mem_map, addLeftEmbedding_apply]
      constructor
      · intro hj
        by_cases h : j < 2 ^ k
        · exact Or.inl h
        · exact Or.inr ⟨j - 2 ^ k, by rw [pow_succ, mul_two] at hj; omega, by omega⟩
      · rintro (h | ⟨i, hi, rfl⟩)
        · exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (Nat.le_succ k))
        · rw [pow_succ, mul_two]; omega
    have hdisj : Disjoint (Finset.range (2 ^ k))
        ((Finset.range (2 ^ k)).map (addLeftEmbedding (2 ^ k))) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [mem_range, mem_map, addLeftEmbedding_apply] at hj1 hj2
      obtain ⟨i, _, rfl⟩ := hj2
      omega
    rw [hrange, sum_union hdisj, sum_map, mul_sum]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      rw [mod_two_pow_div_mod_two (mem_range.mp hi)]
    · refine sum_congr rfl fun i _ => ?_
      simp only [addLeftEmbedding_apply, pow_add, Nat.div_div_eq_div_mul]
      ring

private lemma polyOfPow2_zero (k : ℕ) : polyOfPow2 k 0 = 0 := by
  rw [polyOfPow2_eq_sum]
  simp

private lemma polyOfPow2_mul_two_pow (k d a : ℕ) (ha : a < 2 ^ (2 ^ k - d)) (hd : d ≤ 2 ^ k) :
    polyOfPow2 k (a * 2 ^ d) = X ^ d * polyOfPow2 k a := by
  rw [polyOfPow2_eq_sum, polyOfPow2_eq_sum, mul_sum]
  have hzero1 : ∑ i ∈ Finset.range d,
      C (((a * 2 ^ d / 2 ^ i) % 2 : ℕ) : ZMod 2) * X ^ i = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have hi' : i < d := mem_range.mp hi
    have hpow : 2 ^ d = 2 ^ (d - i) * 2 ^ i := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hi')]
    have hdiv : a * 2 ^ d / 2 ^ i = a * 2 ^ (d - i) := by
      rw [hpow, ← mul_assoc, Nat.mul_div_cancel _ (by positivity)]
    have heven : 2 ∣ a * 2 ^ (d - i) :=
      dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) a
    rw [hdiv, Nat.mod_eq_zero_of_dvd heven, Nat.cast_zero, map_zero, zero_mul]
  have hzero2 : ∑ i ∈ Finset.Ico (2 ^ k - d) (2 ^ k),
      X ^ d * (C (((a / 2 ^ i) % 2 : ℕ) : ZMod 2) * X ^ i) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    have hi' : 2 ^ k - d ≤ i := (mem_Ico.mp hi).1
    have hlt : a < 2 ^ i := lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) hi')
    rw [Nat.div_eq_of_lt hlt, Nat.zero_mod, Nat.cast_zero, map_zero, zero_mul, mul_zero]
  have hsplit1 : Finset.range (2 ^ k) =
      Finset.range d ∪ (Finset.range (2 ^ k - d)).map (addLeftEmbedding d) := by
    ext j
    simp only [mem_range, mem_union, mem_map, addLeftEmbedding_apply]
    constructor
    · intro hj
      by_cases h : j < d
      · exact Or.inl h
      · exact Or.inr ⟨j - d, by omega, by omega⟩
    · rintro (h | ⟨i, hi, rfl⟩) <;> omega
  have hdisj1 :
      Disjoint (Finset.range d) ((Finset.range (2 ^ k - d)).map (addLeftEmbedding d)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [mem_range, mem_map, addLeftEmbedding_apply] at hj1 hj2
    obtain ⟨i, _, rfl⟩ := hj2
    omega
  have hsplit2 :
      Finset.range (2 ^ k) = Finset.range (2 ^ k - d) ∪ Finset.Ico (2 ^ k - d) (2 ^ k) := by
    ext j
    simp only [mem_range, mem_union, mem_Ico]
    omega
  have hdisj2 : Disjoint (Finset.range (2 ^ k - d)) (Finset.Ico (2 ^ k - d) (2 ^ k)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [mem_range, mem_Ico] at hj1 hj2
    omega
  conv_lhs => rw [hsplit1, sum_union hdisj1, hzero1, zero_add, sum_map]
  conv_rhs => rw [hsplit2, sum_union hdisj2, hzero2, add_zero]
  refine sum_congr rfl fun i _ => ?_
  simp only [addLeftEmbedding_apply, pow_add]
  have hdiv : a * 2 ^ d / (2 ^ d * 2 ^ i) = a / 2 ^ i := by
    rw [← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (by positivity)]
  rw [hdiv]
  ring

private lemma mk_X_pow_128 :
    AdjoinRoot.mk gf128Poly (X ^ 128) = AdjoinRoot.mk gf128Poly (X ^ 7 + X ^ 2 + X + 1) := by
  have hsplit : gf128Poly = X ^ 128 + (X ^ 7 + X ^ 2 + X + 1) := by
    unfold gf128Poly
    ring
  have h0 : AdjoinRoot.mk gf128Poly (X ^ 128) +
      AdjoinRoot.mk gf128Poly (X ^ 7 + X ^ 2 + X + 1) = 0 := by
    rw [← map_add, ← hsplit, AdjoinRoot.mk_self]
  have hchar : ∀ z : AdjoinRoot gf128Poly, z + z = 0 := by
    intro z
    rw [← two_mul]
    have h2 : (2 : AdjoinRoot gf128Poly) = 0 := by
      have : (2 : ZMod 2) = 0 := rfl
      rw [← map_ofNat (AdjoinRoot.of gf128Poly) 2, this, map_zero]
    rw [h2, zero_mul]
  calc
    AdjoinRoot.mk gf128Poly (X ^ 128) =
        (AdjoinRoot.mk gf128Poly (X ^ 128) + AdjoinRoot.mk gf128Poly (X ^ 7 + X ^ 2 + X + 1)) +
          AdjoinRoot.mk gf128Poly (X ^ 7 + X ^ 2 + X + 1) := by
      rw [add_assoc, hchar, add_zero]
    _ = AdjoinRoot.mk gf128Poly (X ^ 7 + X ^ 2 + X + 1) := by rw [h0, zero_add]

private lemma polyOfPow2_mulP0 {h : ℕ} (hh : h < 2 ^ 135) :
    polyOfPow2 8 (mulP0 h) = (X ^ 7 + X ^ 2 + X + 1) * polyOfPow2 8 h := by
  unfold mulP0
  rw [polyOfPow2_xorPow2, polyOfPow2_xorPow2, polyOfPow2_xorPow2]
  have h1 : h * 2 = h * 2 ^ 1 := rfl
  have h2 : h * 4 = h * 2 ^ 2 := rfl
  have h7 : h * 128 = h * 2 ^ 7 := rfl
  rw [h1, h2, h7,
    polyOfPow2_mul_two_pow 8 1 h (lt_of_lt_of_le hh (Nat.pow_le_pow_right (by omega) (by omega)))
      (by omega),
    polyOfPow2_mul_two_pow 8 2 h (lt_of_lt_of_le hh (Nat.pow_le_pow_right (by omega) (by omega)))
      (by omega),
    polyOfPow2_mul_two_pow 8 7 h (lt_of_lt_of_le hh (Nat.pow_le_pow_right (by omega) (by omega)))
      (by omega)]
  ring

private lemma mk_polyOfPow2_redOnce {x : ℕ} (hx : x < 2 ^ 256) :
    AdjoinRoot.mk gf128Poly (polyOfPow2 8 (redOnce x)) =
      AdjoinRoot.mk gf128Poly (polyOfPow2 8 x) := by
  have hh : x / 2 ^ 128 < 2 ^ 135 := by
    have h128 : x / 2 ^ 128 < 2 ^ 128 := Nat.div_lt_of_lt_mul (by simpa using hx)
    exact lt_of_lt_of_le h128 (Nat.pow_le_pow_right (by omega) (by omega))
  unfold redOnce
  rw [polyOfPow2_xorPow2, polyOfPow2_mulP0 hh, map_add, map_mul, ← mk_X_pow_128, ← map_mul,
    ← map_add]
  have hlo : polyOfPow2 8 (x % 2 ^ 128) = polyOfPow2 7 (x % 2 ^ 128) := by
    change polyOfPow2 7 ((x % 2 ^ 128) % 2 ^ 128) +
        X ^ 128 * polyOfPow2 7 ((x % 2 ^ 128) / 2 ^ 128) = _
    rw [Nat.mod_eq_of_lt (Nat.mod_lt _ (by positivity)),
      Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)), polyOfPow2_zero, mul_zero, add_zero]
  have hhi : polyOfPow2 8 (x / 2 ^ 128) = polyOfPow2 7 (x / 2 ^ 128) := by
    have h128 : x / 2 ^ 128 < 2 ^ 128 := Nat.div_lt_of_lt_mul (by simpa using hx)
    change polyOfPow2 7 ((x / 2 ^ 128) % 2 ^ 128) +
        X ^ 128 * polyOfPow2 7 ((x / 2 ^ 128) / 2 ^ 128) = _
    rw [Nat.mod_eq_of_lt h128, Nat.div_eq_of_lt h128, polyOfPow2_zero, mul_zero, add_zero]
  rw [hlo, hhi]
  rfl

private lemma mk_polyOfPow2_sqMod128 (a : ℕ) :
    AdjoinRoot.mk gf128Poly (polyOfPow2 7 (sqMod128 a)) =
      (AdjoinRoot.mk gf128Poly (polyOfPow2 7 a)) ^ 2 := by
  have hlt1 : spreadPow2 7 a < 2 ^ 256 := spreadPow2_lt 7 a
  have hlt2 : redOnce (spreadPow2 7 a) < 2 ^ 256 := xorPow2_lt 8 _ _
  have hlt3 : sqMod128 a < 2 ^ 128 := by
    have hhi1 : spreadPow2 7 a / 2 ^ 128 < 2 ^ 128 := Nat.div_lt_of_lt_mul (by simpa using hlt1)
    have hm1 : mulP0 (spreadPow2 7 a / 2 ^ 128) < 2 ^ 135 := by
      unfold mulP0
      refine xorPow2_lt_pow 8 135 (by omega) _ _
        (lt_of_lt_of_le hhi1 (Nat.pow_le_pow_right (by omega) (by omega))) ?_
      refine xorPow2_lt_pow 8 135 (by omega) _ _ (by omega) ?_
      exact xorPow2_lt_pow 8 135 (by omega) _ _ (by omega) (by omega)
    have hr1 : redOnce (spreadPow2 7 a) < 2 ^ 135 :=
      xorPow2_lt_pow 8 135 (by omega) _ _
        (lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by omega) (by omega)))
        hm1
    have hhi2 : redOnce (spreadPow2 7 a) / 2 ^ 128 < 2 ^ 7 :=
      Nat.div_lt_of_lt_mul (by simpa using hr1)
    have hm2 : mulP0 (redOnce (spreadPow2 7 a) / 2 ^ 128) < 2 ^ 14 := by
      unfold mulP0
      refine xorPow2_lt_pow 8 14 (by omega) _ _ (by omega) ?_
      refine xorPow2_lt_pow 8 14 (by omega) _ _ (by omega) ?_
      exact xorPow2_lt_pow 8 14 (by omega) _ _ (by omega) (by omega)
    exact xorPow2_lt_pow 8 128 (by omega) _ _ (Nat.mod_lt _ (by positivity))
      (lt_of_lt_of_le hm2 (Nat.pow_le_pow_right (by omega) (by omega)))
  have h8to7 : polyOfPow2 8 (sqMod128 a) = polyOfPow2 7 (sqMod128 a) := by
    change polyOfPow2 7 (sqMod128 a % 2 ^ 128) + X ^ 128 * polyOfPow2 7 (sqMod128 a / 2 ^ 128) = _
    rw [Nat.mod_eq_of_lt hlt3, Nat.div_eq_of_lt hlt3, polyOfPow2_zero, mul_zero, add_zero]
  rw [← h8to7, sqMod128, red128, mk_polyOfPow2_redOnce hlt2, mk_polyOfPow2_redOnce hlt1,
    polyOfPow2_spreadPow2, map_pow]

private lemma sum_range_eq_small {n k : ℕ} (hk : k ≤ n) (f : ℕ → (ZMod 2)[X])
    (hzero : ∀ i, k ≤ i → i < n → f i = 0) :
    ∑ i ∈ Finset.range n, f i = ∑ i ∈ Finset.range k, f i := by
  have hsplit : Finset.range n = Finset.range k ∪ Finset.Ico k n := by
    ext i; simp only [mem_range, mem_union, mem_Ico]; omega
  have hdisj : Disjoint (Finset.range k) (Finset.Ico k n) := by
    rw [Finset.disjoint_left]; intro i h1 h2; simp only [mem_range, mem_Ico] at h1 h2; omega
  have hz : ∑ i ∈ Finset.Ico k n, f i = 0 :=
    sum_eq_zero fun i hi => hzero i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2
  rw [hsplit, sum_union hdisj, hz, add_zero]

private lemma polyOfPow2_0x87 : polyOfPow2 7 0x87 = X ^ 7 + X ^ 2 + X + 1 := by
  rw [polyOfPow2_eq_sum]
  rw [sum_range_eq_small (k := 8) (by norm_num)]
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    have h0 : ((0x87 / 2 ^ 0 % 2 : ℕ) : ZMod 2) = 1 := rfl
    have h1 : ((0x87 / 2 ^ 1 % 2 : ℕ) : ZMod 2) = 1 := rfl
    have h2 : ((0x87 / 2 ^ 2 % 2 : ℕ) : ZMod 2) = 1 := rfl
    have h3 : ((0x87 / 2 ^ 3 % 2 : ℕ) : ZMod 2) = 0 := rfl
    have h4 : ((0x87 / 2 ^ 4 % 2 : ℕ) : ZMod 2) = 0 := rfl
    have h5 : ((0x87 / 2 ^ 5 % 2 : ℕ) : ZMod 2) = 0 := rfl
    have h6 : ((0x87 / 2 ^ 6 % 2 : ℕ) : ZMod 2) = 0 := rfl
    have h7 : ((0x87 / 2 ^ 7 % 2 : ℕ) : ZMod 2) = 1 := rfl
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
    simp only [map_zero, map_one, zero_mul, one_mul, pow_zero, pow_one, zero_add, add_zero]
    ring
  · intro i hi _
    have hlt : 0x87 < 2 ^ i := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by omega) hi)
    rw [Nat.div_eq_of_lt hlt, Nat.zero_mod, Nat.cast_zero, map_zero, zero_mul]

private lemma polyOfPow2_two : polyOfPow2 7 2 = X := by
  rw [polyOfPow2_eq_sum]
  rw [sum_range_eq_small (k := 2) (by norm_num)]
  · simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    have h0 : ((2 / 2 ^ 0 % 2 : ℕ) : ZMod 2) = 0 := rfl
    have h1 : ((2 / 2 ^ 1 % 2 : ℕ) : ZMod 2) = 1 := rfl
    rw [h0, h1]
    simp only [map_zero, map_one, zero_mul, one_mul, pow_one, zero_add]
  · intro i hi _
    have hlt : 2 < 2 ^ i := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by omega) hi)
    rw [Nat.div_eq_of_lt hlt, Nat.zero_mod, Nat.cast_zero, map_zero, zero_mul]

private lemma polyOfPow2_one : polyOfPow2 7 1 = 1 := by
  rw [polyOfPow2_eq_sum]
  rw [sum_range_eq_small (k := 1) (by norm_num)]
  · simp
  · intro i hi _
    have hlt : 1 < 2 ^ i := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by omega) hi)
    rw [Nat.div_eq_of_lt hlt, Nat.zero_mod, Nat.cast_zero, map_zero, zero_mul]

private lemma sum_polyOfPow2_split_top (m a : ℕ) :
    ∑ i ∈ Finset.range (m + 1), C (((a / 2 ^ i) % 2 : ℕ) : ZMod 2) * X ^ i =
      (∑ i ∈ Finset.range (m + 1), C ((((a % 2 ^ m) / 2 ^ i) % 2 : ℕ) : ZMod 2) * X ^ i) +
        C (((a / 2 ^ m) % 2 : ℕ) : ZMod 2) * X ^ m := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have htop0 : C ((((a % 2 ^ m) / 2 ^ m) % 2 : ℕ) : ZMod 2) * X ^ m = 0 := by
    rw [Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)), Nat.zero_mod, Nat.cast_zero,
      map_zero, zero_mul]
  rw [htop0, add_zero]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [mod_two_pow_div_mod_two (mem_range.mp hi)]

private lemma sum_polyOfPow2_bit0_div2 (m b : ℕ) :
    ∑ i ∈ Finset.range (m + 1), C (((b / 2 ^ i) % 2 : ℕ) : ZMod 2) * X ^ i =
      C ((b % 2 : ℕ) : ZMod 2) +
        X * ∑ i ∈ Finset.range (m + 1),
          C ((((b / 2 % 2 ^ m) / 2 ^ i) % 2 : ℕ) : ZMod 2) * X ^ i := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ, mul_add]
  have hlast : X * (C ((((b / 2 % 2 ^ m) / 2 ^ m) % 2 : ℕ) : ZMod 2) * X ^ m) = 0 := by
    rw [Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)), Nat.zero_mod, Nat.cast_zero, map_zero,
      zero_mul, mul_zero]
  rw [hlast, add_zero, add_comm _ (C _ * X ^ 0), mul_sum]
  congr 1
  · simp
  · refine sum_congr rfl fun i hi => ?_
    have hdiv : b / 2 % 2 ^ m / 2 ^ i % 2 = b / 2 ^ (i + 1) % 2 := by
      rw [mod_two_pow_div_mod_two (mem_range.mp hi), Nat.div_div_eq_div_mul, mul_comm 2, ← pow_succ]
    rw [hdiv, pow_succ']
    ring

private lemma mk_polyOfPow2_mulX128 (a : ℕ) :
    AdjoinRoot.mk gf128Poly (polyOfPow2 7 (mulX128 a)) =
      AdjoinRoot.root gf128Poly * AdjoinRoot.mk gf128Poly (polyOfPow2 7 a) := by
  have hsplit_a : polyOfPow2 7 a =
      polyOfPow2 7 (a % 2 ^ 127) + C (((a / 2 ^ 127) % 2 : ℕ) : ZMod 2) * X ^ 127 := by
    rw [polyOfPow2_eq_sum, polyOfPow2_eq_sum]
    have h128 : (2 ^ 7 : ℕ) = 127 + 1 := rfl
    rw [h128]
    exact sum_polyOfPow2_split_top 127 a
  have hlow_zero : (a % 2 ^ 127) * 2 = (a * 2) % 2 ^ 128 := by
    have h1 : a = 2 ^ 127 * (a / 2 ^ 127) + a % 2 ^ 127 := (Nat.div_add_mod a (2 ^ 127)).symm
    conv_rhs => rw [h1, add_mul, mul_assoc, mul_comm (a / 2 ^ 127) 2, ← mul_assoc]
    rw [show 2 ^ 127 * 2 = 2 ^ 128 by norm_num, Nat.mul_add_mod]
    exact (Nat.mod_eq_of_lt (by have := Nat.mod_lt a (by positivity : 0 < 2 ^ 127); omega)).symm
  have hshift : polyOfPow2 7 ((a * 2) % 2 ^ 128) = X * polyOfPow2 7 (a % 2 ^ 127) := by
    rw [← hlow_zero]
    have h := polyOfPow2_mul_two_pow 7 1 (a % 2 ^ 127) (Nat.mod_lt _ (by positivity)) (by omega)
    simpa using h
  unfold mulX128
  rcases (by omega : a / 2 ^ 127 % 2 = 0 ∨ a / 2 ^ 127 % 2 = 1) with hbit | hbit
  · simp only [hbit, beq_iff_eq, zero_ne_one, ↓reduceIte, hshift]
    rw [hsplit_a, hbit, Nat.cast_zero, map_zero, zero_mul, add_zero, map_mul, AdjoinRoot.mk_X]
  · simp only [hbit, beq_self_eq_true, ↓reduceIte, polyOfPow2_xorPow2, hshift, polyOfPow2_0x87,
      map_add]
    rw [hsplit_a, hbit, Nat.cast_one, Polynomial.C_1, one_mul, map_add, mul_add, ← AdjoinRoot.mk_X,
      ← map_mul, ← map_mul, show X * X ^ 127 = (X ^ 128 : (ZMod 2)[X]) by ring, mk_X_pow_128]
    simp only [map_add, map_one]

private lemma polyOfPow2_bit0_div2 (b : ℕ) :
    polyOfPow2 7 b = C ((b % 2 : ℕ) : ZMod 2) + X * polyOfPow2 7 (b / 2 % 2 ^ 127) := by
  rw [polyOfPow2_eq_sum, polyOfPow2_eq_sum]
  have h128 : (2 ^ 7 : ℕ) = 127 + 1 := rfl
  rw [h128]
  exact sum_polyOfPow2_bit0_div2 127 b

private lemma mulStep_inv {a b acc : ℕ} (hb : b < 2 ^ 128) :
    let st' := mulStep (a, b, acc)
    st'.2.1 < 2 ^ 128 ∧
      AdjoinRoot.mk gf128Poly (polyOfPow2 7 st'.2.2) +
        AdjoinRoot.mk gf128Poly (polyOfPow2 7 st'.1) *
          AdjoinRoot.mk gf128Poly (polyOfPow2 7 st'.2.1) =
      AdjoinRoot.mk gf128Poly (polyOfPow2 7 acc) +
        AdjoinRoot.mk gf128Poly (polyOfPow2 7 a) *
          AdjoinRoot.mk gf128Poly (polyOfPow2 7 b) := by
  have hb2 : b / 2 < 2 ^ 127 := Nat.div_lt_of_lt_mul (by simpa using hb)
  refine ⟨lt_of_lt_of_le hb2 (Nat.pow_le_pow_right (by omega) (by omega)), ?_⟩
  simp only [mulStep]
  rw [mk_polyOfPow2_mulX128]
  have hmod : b / 2 % 2 ^ 127 = b / 2 := Nat.mod_eq_of_lt hb2
  have hdecomp := polyOfPow2_bit0_div2 b
  rw [hmod] at hdecomp
  rw [hdecomp, map_add, map_mul, AdjoinRoot.mk_X]
  rcases (by omega : b % 2 = 0 ∨ b % 2 = 1) with hbit | hbit
  · simp only [hbit, beq_iff_eq, zero_ne_one, ↓reduceIte, Nat.cast_zero, map_zero]
    ring
  · simp only [hbit, beq_self_eq_true, ↓reduceIte, polyOfPow2_xorPow2, map_add, Nat.cast_one,
      map_one]
    ring

/-! ### Checked Squaring and Bézout Chains (Zero `native_decide`) -/

private def checkSqChain : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => if sqMod128 a == b then checkSqChain (b :: rest) else false

private lemma sqChain_sound : ∀ (l : List ℕ) (a b : ℕ),
    checkSqChain (a :: l) = true → (a :: l).getLast (List.cons_ne_nil _ _) = b →
    AdjoinRoot.mk gf128Poly (polyOfPow2 7 b) =
      (AdjoinRoot.mk gf128Poly (polyOfPow2 7 a)) ^ (2 ^ l.length)
  | [], a, b, _, hlast => by
    simp only [List.getLast_singleton] at hlast
    subst hlast
    simp
  | c :: rest, a, b, hchk, hlast => by
    simp only [checkSqChain, beq_iff_eq] at hchk
    split at hchk
    · rename_i hstep
      have ih := sqChain_sound rest c b hchk (by simpa using hlast)
      rw [ih, ← hstep, mk_polyOfPow2_sqMod128, ← pow_mul, List.length_cons, pow_succ']
    · cases hchk

private def checkMul2 : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | [_] => true
  | s1 :: s2 :: rest => if mulStep (mulStep s1) == s2 then checkMul2 (s2 :: rest) else false

private lemma mul2_sound : ∀ (l : List (ℕ × ℕ × ℕ)) (s0 sf : ℕ × ℕ × ℕ),
    s0.2.1 < 2 ^ 128 →
    checkMul2 (s0 :: l) = true →
    (s0 :: l).getLast (List.cons_ne_nil _ _) = sf →
    sf.2.1 < 2 ^ 128 ∧
      AdjoinRoot.mk gf128Poly (polyOfPow2 7 sf.2.2) +
        AdjoinRoot.mk gf128Poly (polyOfPow2 7 sf.1) *
          AdjoinRoot.mk gf128Poly (polyOfPow2 7 sf.2.1) =
      AdjoinRoot.mk gf128Poly (polyOfPow2 7 s0.2.2) +
        AdjoinRoot.mk gf128Poly (polyOfPow2 7 s0.1) *
          AdjoinRoot.mk gf128Poly (polyOfPow2 7 s0.2.1)
  | [], s0, sf, hb0, _, hlast => by
    simp only [List.getLast_singleton] at hlast
    subst hlast
    exact ⟨hb0, rfl⟩
  | s1 :: rest, s0, sf, hb0, hchk, hlast => by
    simp only [checkMul2, beq_iff_eq] at hchk
    split at hchk
    · rename_i hstep
      rcases s0 with ⟨a0, b0, acc0⟩
      have h1 := mulStep_inv (a := a0) (b := b0) (acc := acc0) hb0
      set st1 := mulStep (a0, b0, acc0)
      rcases hst1 : st1 with ⟨a1, b1, acc1⟩
      have hb1 : b1 < 2 ^ 128 := by simpa [hst1] using h1.1
      have h2 := mulStep_inv (a := a1) (b := b1) (acc := acc1) hb1
      have hstep' : mulStep (a1, b1, acc1) = s1 := by rw [← hst1]; exact hstep
      rw [hstep'] at h2
      have h1eq : AdjoinRoot.mk gf128Poly (polyOfPow2 7 acc1) +
            AdjoinRoot.mk gf128Poly (polyOfPow2 7 a1) *
              AdjoinRoot.mk gf128Poly (polyOfPow2 7 b1) =
          AdjoinRoot.mk gf128Poly (polyOfPow2 7 acc0) +
            AdjoinRoot.mk gf128Poly (polyOfPow2 7 a0) *
              AdjoinRoot.mk gf128Poly (polyOfPow2 7 b0) := by
        simpa [hst1] using h1.2
      have ih := mul2_sound rest s1 sf h2.1 hchk (by simpa using hlast)
      exact ⟨ih.1, ih.2.trans (h2.2.trans h1eq)⟩
    · cases hchk

private def sqChain0 : List ℕ := [
  0x2, 0x4,
  0x10, 0x100,
  0x10000, 0x100000000,
  0x10000000000000000, 0x87,
  0x4015, 0x10000111,
  0x100000000010101, 0x10000000000000000000100010001,
  0x87000000010000000100000001, 0x21caea0000000000000086,
  0x21cae93f7cfc8, 0x4015044544105551550555040,
  0x1001001111110961118fe6196978ef70, 0x860140d2541486c693c692c775187987,
  0x8b69509b312d6501ea618e11df04ea1e, 0xb715594eb7756558cad0352d30b311b4,
  0x1afdeffd35e5fde54e1a6f865fe82b9, 0x11b4a30358935542218289f09c0659ed,
  0x83a513579eda579397b14587eebe264d, 0x83ad91f69582bddf38d15180f9de45ad,
  0xc7f8a41756ad614d1a97936b620f481d, 0xbb844bf6957599a6e94bf5687ccf4c39,
  0x2c3bd83d0661350d5aadb3837634c244, 0x24f6fc2353c7f2321f726995c3f33829,
  0x150e344316f35f82a5b7efc52c5e9c53, 0xcbe66ebbc72d228a891738c79d5ad319,
  0xd331a77342cf2867fbb824714f38f6c2, 0x60dcdee4d2f1fc9262609e6968de22b0,
  0x782d0a995dd3b01821777af80695052a
]

private def sqChain1 : List ℕ := [
  0x782d0a995dd3b01821777af80695052a, 0xcec3202236b9330fde0a74a95b11a7b2,
  0xcad1b2dd09125a5f800a7b44dd8e7a70, 0xd3f537e04c700e277016c540c190dd74,
  0x20b022e1c1d1bc0809bbaa007aff17a4, 0x1c621e475a73acaea5ea62f173a564de,
  0xeaab3a58b8a02fe2c1d3ada9e183a6f8, 0xdffeae5cfc8592a22ee29c077314ee0d,
  0x1854548bb6f4de8e1794c9c6116bca12, 0xa7ddbe68af10b36c5046371c4cc9eaa8,
  0xc7c20e0075b34cb3e77bd7620dd51099, 0xeed7a7597ab9140ee385088258930c85,
  0xd3807dd9d6a39649d9bf3b428f207eec, 0x64fb855fc75b066a7d1adaba58301148,
  0x710a093e99bb9946aba3d15b0b675aaa, 0xafc267d97044a1c866216c6f770b3b1e,
  0xe316b61772920218fe1d7816d9eb81fd, 0xfbcf8c1e442c8cf5b87c1159421de6c0,
  0x4d328e5ae8b1bde5687634c0bd8f66a6, 0x4d758c29eeb484f7c8b21bf16608e4db,
  0x97da6d2e8f7686d939b53119c4b7496, 0x60488351c7403436ccbb31a458da0423,
  0x3c5814a4c792b3beaba321469362905f, 0xf6fd92c58b52c44dfbcf513b18b860f7,
  0x740252435434bd93e213b075ac781973, 0xb7740311b0146782bb228613735755a8,
  0x14a4e774428f86a14e059e6f77db9735, 0x9f07d44ae7b5f72d6728ba4f8b5ad996,
  0x783e0e827a3c43a2e68d429870a86444, 0x9ed6f0fd3b898356dddef6f866a8cb3a,
  0x3dd46c137e3f5775ac6ea52692d6e84f, 0xf64e2b2e01a1818581aae137a9a1f2ac,
  0x61651fea6b5832b944e598a795a299f6
]

private def sqChain2 : List ℕ := [
  0x61651fea6b5832b944e598a795a299f6, 0x7c9d30e6ed40cbc30e4292c6d87e2a65,
  0xc2c57e31da2ff653d47f657d9736a3bc, 0xe325ada8d4bf8eff55cb32146561a494,
  0xbf884491f010fcf92b42640baf97546a, 0x744ff1cc6c4147e96f55c63e138b0f6a,
  0xf72d4a117bba9cee44bd30ca7a959c35, 0x31f9706e56dcd7c9dd3c39ec2fcb97ec,
  0xcafd0f1dee4b13f4f9104edc7cd7c419, 0xc6b603373b7fff4c92f4024ed5a0366e,
  0xfb4b047c029d81bde9408400053759bb, 0x5c12435b486ac2b0022c6b03d1e52223,
  0xdeb4814466d6d45600cb1be4b63b5b3d, 0x1c8f0314c1ca2c6a235138002e3dec62,
  0xaa94fa2a07db8f59b4fa968f61ea5bd8, 0xbaed1a1f49ca7f891ec3403efa66966e,
  0x79a3d532b4dca977042a87c2811ee47a, 0xca74daf67fe0c93b13581fc7a95df199,
  0x92d3f21915a271738441bd78c444ed45, 0x52525b16c4db307dfc4ce06bfdce9ed,
  0x59a044e544805b9900ed08440dda5eba, 0xd6648859781bb4ef7800914cc52e273b,
  0x28266451a0c9c61d9ad1a02c574e9631, 0x7c8647672078f3f4cd3c813afb78aa38,
  0x92c0cf343ae063ad494fdfab6df42306, 0x5574a07cca7cd737aca6f91a6abde544,
  0xbbada747894bc3dd879287c869f885c3, 0x386db41096f62a8af50e0632f2a35f5b,
  0xefdb4540536482251843656b2ea8f397, 0x864204566cee644df1c52011971b40b3,
  0x9f65220d0c78fc67048e86e374780c55, 0x6c3124a15e087d323caadfab02ea679d,
  0x40e2dfc1450698cadca8758ed620dd7b
]

private def sqChain3 : List ℕ := [
  0x40e2dfc1450698cadca8758ed620dd7b, 0x217bea750913f0db29e30e4d37b882a1,
  0x18cc9c758f82f3a62452c0f06b2d5154, 0xa2f988953ebab6d6ff4fc66638b9c77c,
  0x8b621a33b1f55be1b5cf3dbe01503955, 0xa6403e49a18fdcec5bad32ffd131adf1,
  0xc7213453b5a004318da7ee035acac1d8, 0xfab85890c72cf5bd42908c445873de98,
  0x18fb3bc896b15739aba9209e72802626, 0xe2ae4c18bc72d0b5584b1b8ff9fdbe53,
  0xbf7fe7e158f5e6b627fbbc64727757a3, 0x74349545e390b89fc3ef36c9b75a0400,
  0xb377c7044aeb289debaf56677af1691d, 0xdd4a597abff1c6d46b3da5829a07e0f,
  0x390a7a5685925c88fb31442bbbee4562, 0xef0226d7d8c4f9088d931140ce80f4ca,
  0xc77a431b17442dc246bdf85b5f5764d5, 0xaaf58d8527dbb51e9cb66967210ef752,
  0xbea766c2fd57dce012c3142c06e2acc1, 0x718b86e46755b667022ba9c65acbed68,
  0xeba2e73f8e06f46e77a7af910537779d, 0x9a6d9a22e2bcf10bebbd0f52366f13ac,
  0x30930047648b0f33ab2b66ce2a82776c, 0xdf6441de141c2ab56015a35f3e3c8cc5,
  0x821656934ab0df98a24abe27faf17b9, 0x6186189d20b819418606bb0e28094f06,
  0x2cb2ca78e3a46e6118637a81b61a75a5, 0x34d34d3086928aeaebacd53e52b72998,
  0xc71c71c308249e75db490028e7b6cf92, 0xebaebefbebaeb6db75d751453cf3b6ac,
  0x9a69a69a618618618a28a28a1451455a, 0x24924924924924926db6db6db6db6da4,
  0x2
]

private def mulChain0 : List (ℕ × ℕ × ℕ) := [
  (0x9e4af928ddbc838a41a8cafd2c95b018, 0x61651fea6b5832b944e598a795a299f4, 0x0),
  (0x792be4a376f20e2906a32bf4b256c16e, 0x185947fa9ad60cae51396629e568a67d, 0x0),
  (0xe4af928ddbc838a41a8cafd2c95b053f,
    0x61651fea6b5832b944e598a795a299f, 0x792be4a376f20e2906a32bf4b256c16e),
  (0x92be4a376f20e2906a32bf4b256c1575,
    0x185947fa9ad60cae51396629e568a67, 0x54db53351aaa47c52936db83e9bbcea8),
  (0x4af928ddbc838a41a8cafd2c95b054da,
    0x61651fea6b5832b944e598a795a299, 0xe3198d6cabcb607597611a5e860ff1b0),
  (0x2be4a376f20e2906a32bf4b256c153ef,
    0x185947fa9ad60cae51396629e568a6, 0xa9e0a5b11748ea343fabe77213bfa56a),
  (0xaf928ddbc838a41a8cafd2c95b054fbc,
    0x61651fea6b5832b944e598a795a29, 0xfe29e35cf354b83979fc0e16be3d02b4),
  (0xbe4a376f20e2906a32bf4b256c153ffe,
    0x185947fa9ad60cae51396629e568a, 0x51bb6e873b6c1c23f553dcdfe5384d08),
  (0xf928ddbc838a41a8cafd2c95b054fef6,
    0x61651fea6b5832b944e598a795a2, 0x2d2f00597aa93cf7902d4a953d123273),
  (0xe4a376f20e2906a32bf4b256c153fa51,
    0x185947fa9ad60cae51396629e568, 0xdf7ebb207dbdbfa605d713be5dbbcf18),
  (0x928ddbc838a41a8cafd2c95b054fe8cd,
    0x61651fea6b5832b944e598a795a, 0xdf7ebb207dbdbfa605d713be5dbbcf18),
  (0x4a376f20e2906a32bf4b256c153fa23a,
    0x185947fa9ad60cae51396629e56, 0xfa650cb00cf58abf5a72810857241e05),
  (0x28ddbc838a41a8cafd2c95b054fe886f,
    0x61651fea6b5832b944e598a795, 0x6e0bd2f1c9d55eda24e4cbd07d5b5a71),
  (0xa376f20e2906a32bf4b256c153fa21bc,
    0x185947fa9ad60cae51396629e5, 0x46d66e724394f610d9c85e6029a5d21e),
  (0x8ddbc838a41a8cafd2c95b054fe887fe,
    0x61651fea6b5832b944e598a79, 0xe5a09c7c6a92553b2d7a08a17a5ff3a2),
  (0x376f20e2906a32bf4b256c153fa21ef6,
    0x185947fa9ad60cae51396629e, 0x687b5444ce88d994ffb353a435b7745c),
  (0xddbc838a41a8cafd2c95b054fe887bd8,
    0x61651fea6b5832b944e598a7, 0x6a51581ee5cbcea69f98b8e4af349b0),
  (0x76f20e2906a32bf4b256c153fa21eee9,
    0x185947fa9ad60cae51396629, 0x6060911f2ca5e3ed1c475b73496bc55f),
  (0xdbc838a41a8cafd2c95b054fe887bb23,
    0x61651fea6b5832b944e598a, 0x16929f362a06c819ae119a20b34a2bb6),
  (0x6f20e2906a32bf4b256c153fa21eed05,
    0x185947fa9ad60cae5139662, 0xa102ee7e1f1f97bc3ca790bf62455d77),
  (0xbc838a41a8cafd2c95b054fe887bb493,
    0x61651fea6b5832b944e598, 0x7f432b5ecb7ae92a767fbac02678877d),
  (0xf20e2906a32bf4b256c153fa21eed342,
    0x185947fa9ad60cae513966, 0x7f432b5ecb7ae92a767fbac02678877d),
  (0xc838a41a8cafd2c95b054fe887bb4c81, 0x61651fea6b5832b944e59, 0x9b5f79538d2d004edbfd1d3465a5217e),
  (0x20e2906a32bf4b256c153fa21eed338d, 0x185947fa9ad60cae51396, 0x5367dd490182d28780f852dce21e6dff),
  (0x838a41a8cafd2c95b054fe887bb4ce34, 0x61651fea6b5832b944e5, 0x12a2fd9d64fc44cd58d22d98dfc40ae5),
  (0xe2906a32bf4b256c153fa21eed339de, 0x185947fa9ad60cae5139, 0x9128bc35ae016858e886d310a470c4d1),
  (0x38a41a8cafd2c95b054fe887bb4ce778, 0x61651fea6b5832b944e, 0x9f01ba9685f5da0e29d529314aa3fd0f),
  (0xe2906a32bf4b256c153fa21eed339de0, 0x185947fa9ad60cae513, 0xee498f8fda5048b8234af83e3c3a33ff),
  (0x8a41a8cafd2c95b054fe887bb4ce7609, 0x61651fea6b5832b944, 0xc9f931d81b8d270c1c0a1e1d0b6e9558),
  (0x2906a32bf4b256c153fa21eed339d92a, 0x185947fa9ad60cae51, 0xc9f931d81b8d270c1c0a1e1d0b6e9558),
  (0xa41a8cafd2c95b054fe887bb4ce764a8, 0x61651fea6b5832b94, 0xe0ff92f3ef3f71cd4ff03ff3d8574c72),
  (0x906a32bf4b256c153fa21eed339d93ae, 0x185947fa9ad60cae5, 0xe0ff92f3ef3f71cd4ff03ff3d8574c72),
  (0x41a8cafd2c95b054fe887bb4ce764fb6, 0x61651fea6b5832b9, 0x7095a04ca41a1dd87052211eebcadfdc)
]

private def mulChain1 : List (ℕ × ℕ × ℕ) := [
  (0x41a8cafd2c95b054fe887bb4ce764fb6, 0x61651fea6b5832b9, 0x7095a04ca41a1dd87052211eebcadfdc),
  (0x6a32bf4b256c153fa21eed339d93e5f, 0x185947fa9ad60cae, 0x313d6ab1888fad8c8eda5aaa25bc906a),
  (0x1a8cafd2c95b054fe887bb4ce764f97c, 0x61651fea6b5832b, 0x3c7b3d58ec222f2b7a99870c560eecd4),
  (0x6a32bf4b256c153fa21eed339d93e5f0, 0x185947fa9ad60ca, 0x13eecd2fb7cf20fb43114ad97fa3e750),
  (0xa8cafd2c95b054fe887bb4ce764f9747, 0x61651fea6b5832, 0xc78bb3b9fd170a84072c90be44842cb0),
  (0xa32bf4b256c153fa21eed339d93e5c12, 0x185947fa9ad60c, 0x961e49e0d677a37917dbf922a81b02b9),
  (0x8cafd2c95b054fe887bb4ce764f97146, 0x61651fea6b583, 0x961e49e0d677a37917dbf922a81b02b9),
  (0x32bf4b256c153fa21eed339d93e5c416, 0x185947fa9ad60, 0x3ee3ebb3b7873409f162c0b051091f4),
  (0xcafd2c95b054fe887bb4ce764f971058, 0x61651fea6b58, 0x3ee3ebb3b7873409f162c0b051091f4),
  (0x2bf4b256c153fa21eed339d93e5c40e9, 0x185947fa9ad6, 0x3ee3ebb3b7873409f162c0b051091f4),
  (0xafd2c95b054fe887bb4ce764f97103a4, 0x61651fea6b5, 0x54075a16b9df870342b05fb979a81026),
  (0xbf4b256c153fa21eed339d93e5c40f9e, 0x185947fa9ad, 0xfbd5934dbc906f84f9fcb8dd80d91382),
  (0xfd2c95b054fe887bb4ce764f97103f76, 0x61651fea6b, 0x449eb621a9afcd9a14cf254e651d1c1c),
  (0xf4b256c153fa21eed339d93e5c40fc51, 0x185947fa9a, 0x43eb08f154ac5516c99dbf9edc2d5d01),
  (0xd2c95b054fe887bb4ce764f97103f0cd, 0x61651fea6, 0xaa8fa573f35816cb6fee0de264aca524),
  (0x4b256c153fa21eed339d93e5c40fc2bd, 0x185947fa9, 0xf1d13796c8919bdf620c41086ab4439),
  (0x2c95b054fe887bb4ce764f97103f0a73, 0x61651fea, 0x44387f6c532b0750c5bd57f542a48684),
  (0xb256c153fa21eed339d93e5c40fc29cc, 0x185947fa, 0x1d131fc5ae3bf0395951c8db62da9262),
  (0xc95b054fe887bb4ce764f97103f0a63e, 0x61651fe, 0x79be9d625a782d9f2ae3b463e322c17d),
  (0x256c153fa21eed339d93e5c40fc29971, 0x185947f, 0xeb0897fd8b775b06e42a4681e4c38d86),
  (0x95b054fe887bb4ce764f97103f0a65c4, 0x61651f, 0x84bca8bd6d546c52429e68cdf4842615),
  (0x56c153fa21eed339d93e5c40fc29961e, 0x185947, 0x3a6c55bef5d8b100d84ed1fdb59a88de),
  (0x5b054fe887bb4ce764f97103f0a658ff, 0x61651, 0xc12fa1b097ebc44ab30c353cb1e032fc),
  (0x6c153fa21eed339d93e5c40fc299637b, 0x18594, 0x9a2aee58105088add7f5443f41466a03),
  (0xb054fe887bb4ce764f97103f0a658d6b, 0x6165, 0x9a2aee58105088add7f5443f41466a03),
  (0xc153fa21eed339d93e5c40fc299634a2, 0x1859, 0x2a7e10d06be446db986254004b23e768),
  (0x54fe887bb4ce764f97103f0a658d301, 0x616, 0xeb2deaf185377f02a63e14fc62b5d3ca),
  (0x153fa21eed339d93e5c40fc299634c04, 0x185, 0xe1b23bfef3aeb1cb54dc131d2e0475c8),
  (0x54fe887bb4ce764f97103f0a658d3010, 0x61, 0xf48d99e01e9d2c58b1181cdfb76739cc),
  (0x53fa21eed339d93e5c40fc299634c0c7, 0x18, 0xa073119baa535a17260823d5d2ea09dc),
  (0x4fe887bb4ce764f97103f0a658d3039b, 0x6, 0xa073119baa535a17260823d5d2ea09dc),
  (0x3fa21eed339d93e5c40fc299634c0eeb, 0x1, 0x3fa21eed339d93e5c40fc299634c0eea),
  (0xfe887bb4ce764f97103f0a658d303bac, 0x0, 0x1)
]

private lemma cert_sq0 : checkSqChain sqChain0 = true := by rfl
private lemma cert_sq1 : checkSqChain sqChain1 = true := by rfl
private lemma cert_sq2 : checkSqChain sqChain2 = true := by rfl
private lemma cert_sq3 : checkSqChain sqChain3 = true := by rfl
private lemma cert_mul0 : checkMul2 mulChain0 = true := by rfl
private lemma cert_mul1 : checkMul2 mulChain1 = true := by rfl

private lemma root_pow_2_64 :
    (AdjoinRoot.root gf128Poly) ^ (2 ^ 64) =
      AdjoinRoot.mk gf128Poly (polyOfPow2 7 0x61651fea6b5832b944e598a795a299f6) := by
  have h0 := sqChain_sound sqChain0.tail 0x2 0x782d0a995dd3b01821777af80695052a cert_sq0 (by rfl)
  have h1 := sqChain_sound sqChain1.tail 0x782d0a995dd3b01821777af80695052a
    0x61651fea6b5832b944e598a795a299f6 cert_sq1 (by rfl)
  have hlen0 : sqChain0.tail.length = 32 := by rfl
  have hlen1 : sqChain1.tail.length = 32 := by rfl
  rw [hlen0, polyOfPow2_two, AdjoinRoot.mk_X] at h0
  rw [hlen1, h0, ← pow_mul] at h1
  have h64 : 2 ^ 32 * 2 ^ 32 = 2 ^ 64 := by norm_num
  rw [h64] at h1
  exact h1.symm

private lemma root_pow_2_128 :
    (AdjoinRoot.root gf128Poly) ^ (2 ^ 128) = AdjoinRoot.root gf128Poly := by
  have h2 := sqChain_sound sqChain2.tail 0x61651fea6b5832b944e598a795a299f6
    0x40e2dfc1450698cadca8758ed620dd7b cert_sq2 (by rfl)
  have h3 := sqChain_sound sqChain3.tail 0x40e2dfc1450698cadca8758ed620dd7b 0x2 cert_sq3 (by rfl)
  have hlen2 : sqChain2.tail.length = 32 := by rfl
  have hlen3 : sqChain3.tail.length = 32 := by rfl
  rw [hlen2] at h2
  rw [hlen3, polyOfPow2_two, AdjoinRoot.mk_X, h2, ← pow_mul, ← root_pow_2_64, ← pow_mul] at h3
  have h128 : 2 ^ 64 * (2 ^ 32 * 2 ^ 32) = 2 ^ 128 := by norm_num
  rw [h128] at h3
  exact h3.symm

private lemma root_x64_add_root_isUnit :
    AdjoinRoot.mk gf128Poly (polyOfPow2 7 0x9e4af928ddbc838a41a8cafd2c95b018) *
      ((AdjoinRoot.root gf128Poly) ^ (2 ^ 64) + AdjoinRoot.root gf128Poly) = 1 := by
  have hxor : xorPow2 7 0x61651fea6b5832b944e598a795a299f6 2 =
      0x61651fea6b5832b944e598a795a299f4 := by rfl
  have hm0 := mul2_sound mulChain0.tail
    (0x9e4af928ddbc838a41a8cafd2c95b018, 0x61651fea6b5832b944e598a795a299f4, 0x0)
    (0x41a8cafd2c95b054fe887bb4ce764fb6, 0x61651fea6b5832b9, 0x7095a04ca41a1dd87052211eebcadfdc)
    (by norm_num) cert_mul0 (by rfl)
  have hm1 := mul2_sound mulChain1.tail
    (0x41a8cafd2c95b054fe887bb4ce764fb6, 0x61651fea6b5832b9, 0x7095a04ca41a1dd87052211eebcadfdc)
    (0xfe887bb4ce764f97103f0a658d303bac, 0x0, 0x1)
    hm0.1 cert_mul1 (by rfl)
  have hcomb := hm1.2.trans hm0.2
  simp only [polyOfPow2_zero, polyOfPow2_one, map_zero, map_one, mul_zero, add_zero, zero_add]
    at hcomb
  rw [root_pow_2_64, ← AdjoinRoot.mk_X, ← polyOfPow2_two, ← map_add, ← polyOfPow2_xorPow2, hxor]
  exact hcomb.symm

/-! ### Rabin Irreducibility Criterion for Degree $2^7$ over $\mathbb{F}_2$ -/

private lemma nat_mul_sub_one_add {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    a * (b - 1) + (a - 1) = a * b - 1 := by
  rw [Nat.mul_sub_left_distrib, mul_one]
  have hab : a ≤ a * b := Nat.le_mul_of_pos_right a (by omega)
  omega

private lemma dvd_of_pow_sub_one_dvd {m n : ℕ} (hm : 0 < m)
    (hdvd : 2 ^ m - 1 ∣ 2 ^ n - 1) : m ∣ n := by
  have hmod : 2 ^ (n % m) - 1 < 2 ^ m - 1 := by
    have hlt : 2 ^ (n % m) < 2 ^ m := Nat.pow_lt_pow_right (by omega) (Nat.mod_lt n hm)
    have h1 : 1 ≤ 2 ^ (n % m) := Nat.one_le_two_pow
    omega
  have hdiv : 2 ^ m - 1 ∣ 2 ^ (n % m) - 1 := by
    have hq : n = m * (n / m) + n % m := (Nat.div_add_mod n m).symm
    have hstep : ∀ k : ℕ, 2 ^ m - 1 ∣ 2 ^ (m * k) - 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hdecomp : 2 ^ (m * (k + 1)) - 1 =
            2 ^ m * (2 ^ (m * k) - 1) + (2 ^ m - 1) := by
          rw [mul_add, mul_one, pow_add, mul_comm (2 ^ (m * k))]
          exact (nat_mul_sub_one_add Nat.one_le_two_pow Nat.one_le_two_pow).symm
        rw [hdecomp]
        exact dvd_add (dvd_mul_of_dvd_right ih _) (dvd_refl _)
    have hdecomp2 : 2 ^ n - 1 =
        2 ^ (n % m) * (2 ^ (m * (n / m)) - 1) + (2 ^ (n % m) - 1) := by
      have hmul : 2 ^ n = 2 ^ (n % m) * 2 ^ (m * (n / m)) := by
        conv_lhs => rw [hq, pow_add, mul_comm]
      rw [hmul]
      exact (nat_mul_sub_one_add Nat.one_le_two_pow Nat.one_le_two_pow).symm
    have h1 := dvd_mul_of_dvd_right (hstep (n / m)) (2 ^ (n % m))
    rw [hdecomp2] at hdvd
    exact (Nat.dvd_add_right h1).mp hdvd
  have hzero : 2 ^ (n % m) - 1 = 0 := Nat.eq_zero_of_dvd_of_lt hdiv hmod
  have hle : 2 ^ (n % m) ≤ 1 := by omega
  have hnm : n % m = 0 := by
    by_contra hne
    have hpos : 1 ≤ n % m := Nat.pos_of_ne_zero hne
    have h2 : 2 ≤ 2 ^ (n % m) := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < 2) hpos
    omega
  exact Nat.dvd_of_mod_eq_zero hnm

private lemma pow_two_pow_eq_self_of_dvd {K : Type*} [CommRing K] {a : K} {m n : ℕ}
    (ha : a ^ (2 ^ m) = a) (hmn : m ∣ n) : a ^ (2 ^ n) = a := by
  obtain ⟨k, rfl⟩ := hmn
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mul_add, mul_one, pow_add, pow_mul, ih, ha]

private lemma monic_of_irreducible_zmod2 {q : (ZMod 2)[X]} (hq : Irreducible q) : q.Monic := by
  have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq.ne_zero
  have h1 : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
  exact h1 _ hlc

private lemma card_adjoinRoot_zmod2 {q : (ZMod 2)[X]} (hq : Irreducible q) :
    Nat.card (AdjoinRoot q) = 2 ^ q.natDegree := by
  let pb := AdjoinRoot.powerBasis' (monic_of_irreducible_zmod2 hq)
  have hcard : Nat.card (AdjoinRoot q) = Nat.card (Fin q.natDegree → ZMod 2) := by
    simpa [pb, AdjoinRoot.powerBasis'] using Nat.card_congr pb.basis.equivFun.toEquiv
  rw [hcard, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The defining polynomial $X^{128} + X^7 + X^2 + X + 1 \in \mathbb{F}_2[X]$ is irreducible
(`arXiv:2309.14368`, Section 2.1, Table 1). -/
theorem irreducible_gf128Poly : Irreducible gf128Poly := by
  by_contra hnot
  have hnu : ¬ IsUnit gf128Poly := by
    intro hu
    have hd := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_gf128Poly] at hd
    omega
  have hfac : ∃ q : (ZMod 2)[X], Irreducible q ∧ q ∣ gf128Poly ∧ q.natDegree ≤ 64 := by
    have hred : ∃ a b, gf128Poly = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
      rw [irreducible_iff] at hnot
      push Not at hnot
      exact hnot hnu
    obtain ⟨a, b, hab, hau, hbu⟩ := hred
    have ha0 : a ≠ 0 := fun h => gf128Poly_ne_zero (by simp [hab, h])
    have hb0 : b ≠ 0 := fun h => gf128Poly_ne_zero (by simp [hab, h])
    have hdeg : a.natDegree + b.natDegree = 128 := by
      rw [← natDegree_mul ha0 hb0, ← hab, natDegree_gf128Poly]
    have hmin : ∃ c, c ∣ gf128Poly ∧ ¬ IsUnit c ∧ c ≠ 0 ∧ c.natDegree ≤ 64 := by
      by_cases ha : a.natDegree ≤ 64
      · exact ⟨a, ⟨b, hab⟩, hau, ha0, ha⟩
      · exact ⟨b, ⟨a, by rw [mul_comm, hab]⟩, hbu, hb0, by omega⟩
    obtain ⟨c, hcP, hcu, hc0, hcdeg⟩ := hmin
    obtain ⟨q, hqir, hqc⟩ := WfDvdMonoid.exists_irreducible_factor hcu hc0
    exact ⟨q, hqir, dvd_trans hqc hcP, le_trans (natDegree_le_of_dvd hqc hc0) hcdeg⟩
  obtain ⟨q, hqir, hqP, hqdeg⟩ := hfac
  let _ : Fact (Irreducible q) := ⟨hqir⟩
  let pb := AdjoinRoot.powerBasis' (monic_of_irreducible_zmod2 hqir)
  let _ : Fintype (AdjoinRoot q) := Fintype.ofEquiv (Fin q.natDegree → ZMod 2)
    pb.basis.equivFun.toEquiv.symm
  have hqpos : 0 < q.natDegree := by
    by_contra h0
    have hdeg0 : q.natDegree = 0 := by omega
    have hu : IsUnit q := by
      rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree hqir.ne_zero, hdeg0]
      rfl
    exact hqir.not_isUnit hu
  set φ : AdjoinRoot gf128Poly →ₐ[ZMod 2] AdjoinRoot q :=
    AdjoinRoot.algHomOfDvd (ZMod 2) gf128Poly q hqP
  have hφ_root : φ (AdjoinRoot.root gf128Poly) = AdjoinRoot.root q :=
    AdjoinRoot.algHomOfDvd_root gf128Poly q hqP
  set α : AdjoinRoot q := AdjoinRoot.root q
  have hα128 : α ^ (2 ^ 128) = α := by
    have := congrArg φ root_pow_2_128
    simpa [map_pow, hφ_root] using this
  let _ : CharP (AdjoinRoot q) 2 := charP_of_injective_algebraMap
    (algebraMap (ZMod 2) (AdjoinRoot q)).injective 2
  let frob : AdjoinRoot q →+* AdjoinRoot q := iterateFrobenius (AdjoinRoot q) 2 128
  have hfrob_eq : frob = RingHom.id (AdjoinRoot q) := by
    apply AdjoinRoot.ringHom_ext
    · ext x
      simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply, frob,
        iterateFrobenius_def]
      have hx2 : x ^ 2 = x := by
        have : ∀ y : ZMod 2, y ^ 2 = y := by decide
        exact this x
      have hx : x ^ (2 ^ 128) = x :=
        pow_two_pow_eq_self_of_dvd (m := 1) (by simp [hx2]) (one_dvd 128)
      rw [← map_pow, hx]
    · simpa [frob, iterateFrobenius_def] using hα128
  have hall : ∀ z : AdjoinRoot q, z ^ (2 ^ 128) = z := fun z => by
    have := RingHom.congr_fun hfrob_eq z
    simpa [frob, iterateFrobenius_def] using this
  have hcard : Fintype.card (AdjoinRoot q) = 2 ^ q.natDegree := by
    rw [← Nat.card_eq_fintype_card]
    exact card_adjoinRoot_zmod2 hqir
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (AdjoinRoot q)ˣ)
  have hord : orderOf g = 2 ^ q.natDegree - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      Fintype.card_units, hcard]
  have hgpow : g ^ (2 ^ 128 - 1) = 1 := by
    apply Units.ext
    have h1 : (g : AdjoinRoot q) ^ (2 ^ 128) = (g : AdjoinRoot q) := hall g
    have h2 : (g : AdjoinRoot q) ^ (2 ^ 128 - 1) * (g : AdjoinRoot q) =
        1 * (g : AdjoinRoot q) := by
      rw [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow, one_mul, h1]
    exact mul_right_cancel₀ g.ne_zero (by simpa using h2)
  have hdvd_ord : 2 ^ q.natDegree - 1 ∣ 2 ^ 128 - 1 := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hgpow
  have hmdvd128 : q.natDegree ∣ 128 := dvd_of_pow_sub_one_dvd hqpos hdvd_ord
  have hmdvd64 : q.natDegree ∣ 64 := by
    have hpow : q.natDegree ∣ 2 ^ 7 := by simpa using hmdvd128
    obtain ⟨j, hjle, hjeq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hpow
    have hj6 : j ≤ 6 := by
      by_contra h7
      have hj7 : j = 7 := by omega
      rw [hj7] at hjeq
      norm_num at hjeq
      omega
    rw [hjeq]
    exact Nat.pow_dvd_pow 2 hj6
  have hαm : α ^ (2 ^ q.natDegree) = α := by
    rw [← hcard]
    exact FiniteField.pow_card α
  have hα64 : α ^ (2 ^ 64) = α := pow_two_pow_eq_self_of_dvd hαm hmdvd64
  have hα64_zero : α ^ (2 ^ 64) + α = 0 := by
    rw [hα64]
    exact CharTwo.add_self_eq_zero α
  have h1 : φ (AdjoinRoot.mk gf128Poly (polyOfPow2 7 0x9e4af928ddbc838a41a8cafd2c95b018)) *
      (α ^ (2 ^ 64) + α) = 1 := by
    have := congrArg φ root_x64_add_root_isUnit
    simpa [map_mul, map_add, map_pow, map_one, hφ_root] using this
  rw [hα64_zero, mul_zero] at h1
  exact zero_ne_one h1

end Papers.arxiv_2309_14368

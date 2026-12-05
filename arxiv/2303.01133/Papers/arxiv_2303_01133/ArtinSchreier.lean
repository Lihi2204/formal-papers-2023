module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saikat Panja, "Acceptability of classical
   groups in non-zero characteristic", arXiv:2303.01133, https://arxiv.org/abs/2303.01133, DOI:
   https://doi.org/10.1016/j.laa.2023.03.025. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Positive-Characteristic Artin–Schreier Involution Theorem

This module proves the positive-characteristic Artin–Schreier theorem: every involutive ring
automorphism of an algebraically closed field of prime characteristic is the identity. All proofs
use only standard Lean axioms.

## Main declarations

- `ringEquiv_eq_refl_of_involutive_charP`: every involutive ring automorphism of an algebraically
  closed field of prime characteristic is the identity.
-/

public section

namespace Papers.arxiv_2303_01133

universe u

section ArtinSchreier

open Polynomial

private theorem exists_sq_eq_of_isAlgClosed {K : Type u} [Field K] [IsAlgClosed K] (c : K) :
    ∃ r : K, r ^ 2 = c := by
  let f : K[X] := X ^ 2 - C c
  have hlt : (C c : K[X]).degree < (X ^ 2 : K[X]).degree := by
    rw [degree_X_pow]
    exact lt_of_le_of_lt degree_C_le (by decide)
  have hdeg : f.degree = 2 := by
    change (X ^ 2 - C c : K[X]).degree = 2
    rw [degree_sub_eq_left_of_degree_lt hlt, degree_X_pow]
    rfl
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root f (by rw [hdeg]; decide)
  refine ⟨r, ?_⟩
  have h0 : r ^ 2 - c = 0 := by simpa [f, IsRoot] using hr
  exact sub_eq_zero.mp h0

private theorem exists_artinSchreier_root {K : Type u} [Field K] [IsAlgClosed K] (c : K) :
    ∃ y : K, y ^ 2 + y = c := by
  let f : K[X] := X ^ 2 + (X - C c)
  have hle1 : (X - C c : K[X]).degree ≤ 1 := by
    calc
      (X - C c : K[X]).degree ≤ max (X : K[X]).degree (C c : K[X]).degree := degree_sub_le _ _
      _ ≤ 1 := max_le (by simp) (le_trans degree_C_le (by decide))
  have hlt : (X - C c : K[X]).degree < (X ^ 2 : K[X]).degree := by
    rw [degree_X_pow]
    exact lt_of_le_of_lt hle1 (by decide)
  have hdeg : f.degree = 2 := by
    change (X ^ 2 + (X - C c) : K[X]).degree = 2
    rw [degree_add_eq_left_of_degree_lt hlt, degree_X_pow]
    rfl
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root f (by rw [hdeg]; decide)
  refine ⟨y, ?_⟩
  have h0 : y ^ 2 + (y - c) = 0 := by simpa [f, IsRoot] using hy
  linear_combination h0

private theorem charP_two_eq_zero_iff {K : Type u} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p] :
    (2 : K) = 0 ↔ p = 2 := by
  have hcast : ((2 : ℕ) : K) = 0 ↔ p ∣ 2 := CharP.cast_eq_zero_iff K p 2
  rw [Nat.cast_ofNat] at hcast
  rw [hcast]
  constructor
  · intro hdvd
    exact (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp hdvd
  · rintro rfl
    exact dvd_refl 2

private theorem ringEquiv_eq_refl_charTwo {K : Type u} [Field K] [IsAlgClosed K]
    (h2 : (2 : K) = 0) (σ : K ≃+* K) (hσ : ∀ x : K, σ (σ x) = x) :
    σ = RingEquiv.refl K := by
  by_contra hne
  have hex : ∃ x₀ : K, σ x₀ ≠ x₀ := by
    by_contra hall
    push Not at hall
    exact hne (RingEquiv.ext hall)
  obtain ⟨x₀, hx₀⟩ := hex
  have hadd_self : ∀ z : K, z + z = 0 := fun z ↦ by
    calc
      z + z = (2 : K) * z := by ring
      _ = 0 := by rw [h2, zero_mul]
  have hsq_add : ∀ a b : K, (a + b) ^ 2 = a ^ 2 + b ^ 2 := fun a b ↦ by
    calc
      (a + b) ^ 2 = a ^ 2 + (2 : K) * (a * b) + b ^ 2 := by ring
      _ = a ^ 2 + b ^ 2 := by rw [h2, zero_mul, add_zero]
  set t : K := x₀ + σ x₀
  have ht0 : t ≠ 0 := by
    intro htz
    apply hx₀
    calc
      σ x₀ = (x₀ + x₀) + σ x₀ := by rw [hadd_self, zero_add]
      _ = x₀ + t := by simp only [t]; ring
      _ = x₀ := by rw [htz, add_zero]
  have hσt : σ t = t := by
    simp only [t, map_add, hσ, add_comm]
  set α : K := x₀ / t
  have hσα : σ α = α + 1 := by
    have hnum : σ x₀ = x₀ + t := by
      calc
        σ x₀ = (x₀ + x₀) + σ x₀ := by rw [hadd_self, zero_add]
        _ = x₀ + t := by simp only [t]; ring
    simp only [α, map_div₀, hσt, hnum, add_div, div_self ht0]
  have hσα_ne : σ α ≠ α := by
    intro h
    rw [hσα] at h
    have h10 : (1 : K) = 0 := by linear_combination h
    exact one_ne_zero h10
  set c : K := α ^ 2 + α
  have hσc : σ c = c := by
    simp only [c, map_add, map_pow, hσα, hsq_add, one_pow]
    calc
      α ^ 2 + 1 + (α + 1) = α ^ 2 + α + (1 + 1) := by ring
      _ = α ^ 2 + α := by rw [hadd_self, add_zero]
  obtain ⟨y, hy⟩ := exists_artinSchreier_root (c * α)
  set v : K := y + σ y
  have hσv : σ v = v := by
    simp only [v, map_add, hσ, add_comm]
  have hv_eq : v ^ 2 + v = c := by
    have hσy : σ y ^ 2 + σ y = c * (α + 1) := by
      have := congrArg σ hy
      simpa only [map_add, map_pow, map_mul, hσc, hσα] using this
    calc
      v ^ 2 + v = (y ^ 2 + y) + (σ y ^ 2 + σ y) := by rw [hsq_add]; ring
      _ = c * α + c * (α + 1) := by rw [hy, hσy]
      _ = (c * α + c * α) + c := by ring
      _ = c := by rw [hadd_self, zero_add]
  have hquad : (α + v) * (α + v + 1) = 0 := by
    calc
      (α + v) * (α + v + 1) = (α + v) ^ 2 + (α + v) := by ring
      _ = (α ^ 2 + α) + (v ^ 2 + v) := by rw [hsq_add]; ring
      _ = c + c := by rw [hv_eq]
      _ = 0 := hadd_self c
  rcases mul_eq_zero.mp hquad with h0 | h1
  · have hαv : α = v := by
      calc
        α = α + (v + v) := by rw [hadd_self, add_zero]
        _ = (α + v) + v := by ring
        _ = v := by rw [h0, zero_add]
    exact hσα_ne (by rw [hαv, hσv])
  · have hαv : α = v + 1 := by
      calc
        α = α + ((v + 1) + (v + 1)) := by rw [hadd_self, add_zero]
        _ = (α + v + 1) + (v + 1) := by ring
        _ = v + 1 := by rw [h1, zero_add]
    exact hσα_ne (by rw [hαv, map_add, hσv, map_one])

private theorem ringEquiv_eq_refl_oddChar {K : Type u} [Field K] [IsAlgClosed K]
    {p : ℕ} [Fact p.Prime] [CharP K p] (h2 : (2 : K) ≠ 0)
    (σ : K ≃+* K) (hσ : ∀ x : K, σ (σ x) = x) :
    σ = RingEquiv.refl K := by
  by_contra hne
  have hex : ∃ x₀ : K, σ x₀ ≠ x₀ := by
    by_contra hall
    push Not at hall
    exact hne (RingEquiv.ext hall)
  obtain ⟨x₀, hx₀⟩ := hex
  set δ : K := x₀ - σ x₀
  have hδ0 : δ ≠ 0 := sub_ne_zero.mpr hx₀.symm
  have hσδ : σ δ = -δ := by
    simp only [δ, map_sub, hσ]
    ring
  set d : K := δ ^ 2
  have hd0 : d ≠ 0 := pow_ne_zero 2 hδ0
  have hσd : σ d = d := by
    simp only [d, map_pow, hσδ, neg_sq]
  obtain ⟨r, hr⟩ := exists_sq_eq_of_isAlgClosed δ
  set u : K := (r + σ r) / 2
  set v : K := (r - σ r) / (2 * δ)
  have hσu : σ u = u := by
    simp only [u, map_div₀, map_add, map_ofNat, hσ, add_comm]
  have hσv : σ v = v := by
    simp only [v, map_div₀, map_sub, map_mul, map_ofNat, hσ, hσδ]
    field_simp [h2, hδ0]
    ring
  have hr_eq : r = u + v * δ := by
    simp only [u, v]
    field_simp [h2, hδ0]
    ring
  have hsq1 : δ = (u ^ 2 + v ^ 2 * d) + (2 * u * v) * δ := by
    calc
      δ = r ^ 2 := hr.symm
      _ = (u + v * δ) ^ 2 := by rw [hr_eq]
      _ = (u ^ 2 + v ^ 2 * d) + (2 * u * v) * δ := by simp only [d]; ring
  have hsq2 : -δ = (u ^ 2 + v ^ 2 * d) - (2 * u * v) * δ := by
    have := congrArg σ hsq1
    simp only [map_add, map_mul, map_pow, map_ofNat, hσδ, hσu, hσv, hσd] at this
    linear_combination this
  have huv_sum : u ^ 2 + v ^ 2 * d = 0 := by
    have hsum : (2 : K) * (u ^ 2 + v ^ 2 * d) = 0 := by linear_combination -(hsq1 + hsq2)
    exact (mul_eq_zero.mp hsum).resolve_left h2
  have huv_prod : 2 * u * v = 1 := by
    have hdiff : (2 : K) * δ * (2 * u * v - 1) = 0 := by linear_combination -(hsq1 - hsq2)
    have h2δ : (2 : K) * δ ≠ 0 := mul_ne_zero h2 hδ0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left h2δ)
  have hu0 : u ≠ 0 := by
    intro hu
    rw [hu, mul_zero, zero_mul] at huv_prod
    exact zero_ne_one huv_prod
  have hv0 : v ≠ 0 := by
    intro hv
    rw [hv, mul_zero] at huv_prod
    exact zero_ne_one huv_prod
  set q : K := u / v
  have hσq : σ q = q := by
    simp only [q, map_div₀, hσu, hσv]
  have hq_sq : q ^ 2 = -d := by
    simp only [q, div_pow]
    rw [div_eq_iff (pow_ne_zero 2 hv0)]
    linear_combination huv_sum
  set i : K := δ / q
  have hi_sq : i ^ 2 = -1 := by
    simp only [i, div_pow, hq_sq]
    change d / -d = -1
    field_simp [hd0]
  have hi0 : i ≠ 0 := by
    intro hi
    rw [hi, zero_pow (by decide : 2 ≠ 0)] at hi_sq
    exact one_ne_zero (neg_eq_zero.mp hi_sq.symm)
  have hσi : σ i = -i := by
    simp only [i, map_div₀, hσδ, hσq, neg_div]
  have hsum_sq : ∀ a b : K, σ a = a → σ b = b → ∃ w : K, σ w = w ∧ w ^ 2 = a ^ 2 + b ^ 2 := by
    intro a b ha hb
    obtain ⟨z, hz⟩ := exists_sq_eq_of_isAlgClosed (a + b * i)
    set s : K := (z + σ z) / 2
    set t : K := (z - σ z) / (2 * i)
    have hσs : σ s = s := by
      simp only [s, map_div₀, map_add, map_ofNat, hσ, add_comm]
    have hσt : σ t = t := by
      simp only [t, map_div₀, map_sub, map_mul, map_ofNat, hσ, hσi]
      field_simp [h2, hi0]
      ring
    have hz_eq : z = s + t * i := by
      simp only [s, t]
      field_simp [h2, hi0]
      ring
    have h1 : a + b * i = (s ^ 2 - t ^ 2) + (2 * s * t) * i := by
      calc
        a + b * i = z ^ 2 := hz.symm
        _ = (s + t * i) ^ 2 := by rw [hz_eq]
        _ = s ^ 2 + t ^ 2 * i ^ 2 + (2 * s * t) * i := by ring
        _ = (s ^ 2 - t ^ 2) + (2 * s * t) * i := by rw [hi_sq]; ring
    have h2' : a - b * i = (s ^ 2 - t ^ 2) - (2 * s * t) * i := by
      have := congrArg σ h1
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, ha, hb, hσi, hσs, hσt] at this
      linear_combination this
    have ha_eq : a = s ^ 2 - t ^ 2 := by
      have hsum : (2 : K) * (a - (s ^ 2 - t ^ 2)) = 0 := by linear_combination h1 + h2'
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_left h2)
    have hb_eq : b = 2 * s * t := by
      have hdiff : (2 : K) * i * (b - 2 * s * t) = 0 := by linear_combination h1 - h2'
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero h2 hi0))
    refine ⟨s ^ 2 + t ^ 2, ?_, ?_⟩
    · simp only [map_add, map_pow, hσs, hσt]
    · rw [ha_eq, hb_eq]
      ring
  have hnat_sq : ∀ k : ℕ, ∃ w : K, σ w = w ∧ w ^ 2 = (k : K) := by
    intro k
    induction k with
    | zero => exact ⟨0, map_zero σ, by simp⟩
    | succ k ih =>
      obtain ⟨w, hwσ, hw2⟩ := ih
      obtain ⟨w', hw'σ, hw'2⟩ := hsum_sq w 1 hwσ (map_one σ)
      refine ⟨w', hw'σ, ?_⟩
      rw [hw'2, hw2, one_pow, Nat.cast_succ]
  have hp_pos : 1 ≤ p := (Fact.out : p.Prime).one_le
  obtain ⟨w, hwσ, hw2⟩ := hnat_sq (p - 1)
  have hneg1 : ((p - 1 : ℕ) : K) = -1 := by
    have hpK : (p : K) = 0 := CharP.cast_eq_zero K p
    rw [Nat.cast_sub hp_pos, hpK, Nat.cast_one, zero_sub]
  rw [hneg1] at hw2
  have hprod : (w - i) * (w + i) = 0 := by
    calc
      (w - i) * (w + i) = w ^ 2 - i ^ 2 := by ring
      _ = 0 := by rw [hw2, hi_sq, sub_self]
  rcases mul_eq_zero.mp hprod with hwi | hwi
  · have hEq : w = i := sub_eq_zero.mp hwi
    have h2i : (2 : K) * i = 0 := by
      have hfix : σ i = i := by rw [← hEq, hwσ]
      linear_combination hσi - hfix
    exact mul_ne_zero h2 hi0 h2i
  · have hEq : w = -i := eq_neg_of_add_eq_zero_left hwi
    have h2i : (2 : K) * i = 0 := by
      have hfix : σ (-i) = -i := by rw [← hEq, hwσ]
      rw [map_neg, hσi, neg_neg] at hfix
      linear_combination hfix
    exact mul_ne_zero h2 hi0 h2i

/-- Positive-characteristic Artin–Schreier theorem: every involutive ring automorphism of an
algebraically closed field of prime characteristic is the identity. -/
theorem ringEquiv_eq_refl_of_involutive_charP
    {K : Type u} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (σ : K ≃+* K) (hσ : ∀ x : K, σ (σ x) = x) :
    σ = RingEquiv.refl K := by
  by_cases h2 : (2 : K) = 0
  · exact ringEquiv_eq_refl_charTwo h2 σ hσ
  · exact ringEquiv_eq_refl_oddChar h2 σ hσ

end ArtinSchreier

end Papers.arxiv_2303_01133

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James A. Davis, Sophie Huczynska, Laura
   Johnson, John Polhill, "Denniston partial difference sets exist in the odd prime case",
   arXiv:2311.00512, https://arxiv.org/abs/2311.00512. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.DifferenceSet.DennistonOddFibers
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cyclotomy and Primitive Elements in Finite Fields

This module formalizes the cyclotomy preliminaries from Section 3 (and Remark 2.5) of Davis,
Huczynska, Johnson, and Polhill (arXiv:2311.00512v1):

1. **Primitive elements (`IsPrimitiveElement`)**: existence in every finite field
   (`exists_isPrimitiveElement`), unit-order and discrete-log characterizations
   (`IsPrimitiveElement.pow_eq_one_iff`, `IsPrimitiveElement.pow_injOn_range`,
   `IsPrimitiveElement.pow_surj_lt`), proved under standard Lean axioms.
2. **Cyclotomic classes (`cyclotomicClass`, `main.tex:189-195`, `\label{cycldef}`)**:
   `C_i^{e, n} = α^i ⟨α^e⟩`, periodicity (`cyclotomicClass_add_mul`, `cyclotomicClass_mod`),
   coset translation (`cyclotomicClass_eq_image_mul_zero`, `cyclotomicClass_image_mul`,
   `cyclotomicClass_image_inv_pow`), modular index membership (`mem_cyclotomicClass_iff_mod_eq`),
   uniform cardinality `(q - 1) / e` (`card_cyclotomicClass`), pairwise disjointness
   (`pairwiseDisjoint_cyclotomicClass`), and partition of `E \ {0}`
   (`biUnion_cyclotomicClass_eq_erase_zero`).
3. **Subdivision and prime-subfield identification (`main.tex:182, 222, 236-237`)**:
   subdivision of `C_j^{e, n}` into `C_{j + t * e}^{e', n}` when `e ∣ e' ∣ q - 1`
   (`cyclotomicClass_sub_union`, `pairwiseDisjoint_cyclotomicClass_sub`), and identification
   `C_0^{e, m} = 𝔽_pˣ` inside `𝔽_{p^m}` for `e = (p^m - 1) / (p - 1)`
   (`primeSubfield_erase_zero_eq_cyclotomicClass_zero`).
-/

public section

namespace Papers.arxiv_2311_00512

open Finset

/-! ### 1. Primitive Elements in Finite Fields -/

section PrimitiveElement

/-- An element `α` of a field `E` is *primitive* if `α ≠ 0` and every nonzero element of `E`
is a nonnegative power `α ^ t`. -/
def IsPrimitiveElement {E : Type*} [Field E] (α : E) : Prop :=
  α ≠ 0 ∧ ∀ y : E, y ≠ 0 → ∃ t : ℕ, α ^ t = y

/-- Definitional unfolding of `IsPrimitiveElement`. -/
lemma isPrimitiveElement_def {E : Type*} [Field E] :
    (IsPrimitiveElement (E := E)) =
      fun α ↦ α ≠ 0 ∧ ∀ y : E, y ≠ 0 → ∃ t : ℕ, α ^ t = y := by
  rfl

/-- Characterization of `IsPrimitiveElement`. -/
@[simp, grind =]
lemma isPrimitiveElement_iff {E : Type*} [Field E] (α : E) :
    IsPrimitiveElement α ↔ α ≠ 0 ∧ ∀ y : E, y ≠ 0 → ∃ t : ℕ, α ^ t = y := by
  rw [isPrimitiveElement_def]

/-- A primitive element of a field is nonzero. -/
lemma IsPrimitiveElement.ne_zero {E : Type*} [Field E] {α : E}
    (hα : IsPrimitiveElement α) : α ≠ 0 := by
  exact ((isPrimitiveElement_iff α).mp hα).1

/-- Every nonzero element of a field is a power of a given primitive element. -/
lemma IsPrimitiveElement.exists_pow_eq {E : Type*} [Field E] {α : E}
    (hα : IsPrimitiveElement α) {y : E} (hy : y ≠ 0) : ∃ t : ℕ, α ^ t = y := by
  exact ((isPrimitiveElement_iff α).mp hα).2 y hy

/-- Every finite field admits a primitive element. -/
theorem exists_isPrimitiveElement (E : Type*) [Field E] [Finite E] :
    ∃ α : E, IsPrimitiveElement α := by
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := Eˣ)
  refine ⟨(u : E), (isPrimitiveElement_iff (u : E)).mpr ⟨u.ne_zero, fun y hy ↦ ?_⟩⟩
  have hmem : Units.mk0 y hy ∈ Subgroup.zpowers u := hu (Units.mk0 y hy)
  rw [← mem_powers_iff_mem_zpowers] at hmem
  obtain ⟨t, ht⟩ := hmem
  exact ⟨t, by simpa [Units.ext_iff] using ht⟩

/-- As a unit of `E`, a primitive element `α` has multiplicative order `Fintype.card E - 1`. -/
theorem IsPrimitiveElement.orderOf_units_eq {E : Type*} [Field E] [Fintype E] {α : E}
    (hα : IsPrimitiveElement α) :
    orderOf (Units.mk0 α hα.ne_zero) = Fintype.card E - 1 := by
  classical
  have hgen : ∀ y : Eˣ, y ∈ Subgroup.zpowers (Units.mk0 α hα.ne_zero) := by
    intro y
    obtain ⟨t, ht⟩ := hα.exists_pow_eq y.ne_zero
    exact mem_powers_iff_mem_zpowers.mp ⟨t, Units.ext (by simpa using ht)⟩
  rw [orderOf_eq_card_of_forall_mem_zpowers hgen, Nat.card_eq_fintype_card, Fintype.card_units]

/-- A primitive element `α` of `E` has multiplicative order `Fintype.card E - 1`. -/
theorem IsPrimitiveElement.orderOf_eq {E : Type*} [Field E] [Fintype E] {α : E}
    (hα : IsPrimitiveElement α) :
    orderOf α = Fintype.card E - 1 := by
  have hu : ((Units.mk0 α hα.ne_zero : Eˣ) : E) = α := rfl
  rw [← hu, orderOf_units]
  exact hα.orderOf_units_eq

/-- For a primitive element `α` of `E`, `α ^ (Fintype.card E - 1) = 1`. -/
theorem IsPrimitiveElement.pow_card_sub_one {E : Type*} [Field E] [Fintype E] {α : E}
    (hα : IsPrimitiveElement α) :
    α ^ (Fintype.card E - 1) = 1 :=
  FiniteField.pow_card_sub_one_eq_one α hα.ne_zero

/-- For a primitive element `α` of `E`, `α ^ k = 1 ↔ Fintype.card E - 1 ∣ k`. -/
theorem IsPrimitiveElement.pow_eq_one_iff {E : Type*} [Field E] [Fintype E] {α : E}
    (hα : IsPrimitiveElement α) (k : ℕ) :
    α ^ k = 1 ↔ Fintype.card E - 1 ∣ k := by
  rw [← hα.orderOf_eq, orderOf_dvd_iff_pow_eq_one]

/-- Reducing an exponent modulo `Fintype.card E - 1` preserves powers of a primitive element. -/
theorem IsPrimitiveElement.pow_mod_card_sub_one {E : Type*} [Field E] [Fintype E] {α : E}
    (hα : IsPrimitiveElement α) (k : ℕ) :
    α ^ (k % (Fintype.card E - 1)) = α ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k (Fintype.card E - 1)]
  rw [pow_add, pow_mul, hα.pow_card_sub_one, one_pow, one_mul]

/-- Two powers of a primitive element coincide iff their exponents are congruent modulo
`Fintype.card E - 1`. -/
theorem IsPrimitiveElement.pow_eq_pow_iff_modEq {E : Type*} [Field E] [Fintype E] {α : E}
    (hα : IsPrimitiveElement α) {a b : ℕ} :
    α ^ a = α ^ b ↔ a ≡ b [MOD Fintype.card E - 1] := by
  have hu : (Units.mk0 α hα.ne_zero) ^ a = (Units.mk0 α hα.ne_zero) ^ b ↔ α ^ a = α ^ b := by
    simp [Units.ext_iff]
  rw [← hu, ← hα.orderOf_units_eq]
  exact _root_.pow_eq_pow_iff_modEq

/-- The map `t ↦ α ^ t` is injective on `Finset.range (Fintype.card E - 1)` when `α` is
primitive. -/
theorem IsPrimitiveElement.pow_injOn_range {E : Type*} [Field E] [Fintype E] {α : E}
    (hα : IsPrimitiveElement α) :
    Set.InjOn (fun t : ℕ ↦ α ^ t) (Finset.range (Fintype.card E - 1)) := by
  intro a ha b hb hab
  rw [Finset.coe_range, Set.mem_Iio] at ha hb
  have hmod := hα.pow_eq_pow_iff_modEq.mp hab
  rwa [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod

/-- Every nonzero element of `E` is `α ^ t` for some `t < Fintype.card E - 1`. -/
theorem IsPrimitiveElement.pow_surj_lt {E : Type*} [Field E] [Fintype E] {α : E}
    (hα : IsPrimitiveElement α) {y : E} (hy : y ≠ 0) :
    ∃ t < Fintype.card E - 1, α ^ t = y := by
  obtain ⟨k, hk⟩ := hα.exists_pow_eq hy
  have hpos : 0 < Fintype.card E - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  exact ⟨k % (Fintype.card E - 1), Nat.mod_lt k hpos,
    (hα.pow_mod_card_sub_one k).trans hk⟩

/-- Every nonzero element of `E` has a unique discrete logarithm in
`{t | t < Fintype.card E - 1}` with respect to a primitive element `α`. -/
theorem IsPrimitiveElement.existsUnique_pow_lt {E : Type*} [Field E] [Fintype E] {α : E}
    (hα : IsPrimitiveElement α) {y : E} (hy : y ≠ 0) :
    ∃! t : ℕ, t < Fintype.card E - 1 ∧ α ^ t = y := by
  obtain ⟨t, ht, hyt⟩ := hα.pow_surj_lt hy
  refine ⟨t, ⟨ht, hyt⟩, fun s ⟨hs, hys⟩ ↦ ?_⟩
  exact hα.pow_injOn_range (Finset.mem_coe.mpr (Finset.mem_range.mpr hs))
    (Finset.mem_coe.mpr (Finset.mem_range.mpr ht)) (hys.trans hyt.symm)

end PrimitiveElement

/-! ### 2. Cyclotomic Classes -/

section CyclotomicClasses

/-- The `i`-th cyclotomic class `C_i^{e, n} = α^i ⟨α^e⟩` of order `e` in `E` with respect to
`α` (Definition `\label{cycldef}`). -/
noncomputable def cyclotomicClass {E : Type*} [Field E] [Fintype E]
    (α : E) (e i : ℕ) : Finset E :=
  @Finset.filter E (fun x ↦ ∃ t : ℕ, x = α ^ i * (α ^ e) ^ t)
    (fun _ ↦ Classical.propDecidable _) Finset.univ

/-- Definitional unfolding of `cyclotomicClass`. -/
lemma cyclotomicClass_def {E : Type*} [Field E] [Fintype E] (α : E) (e i : ℕ) :
    cyclotomicClass α e i =
      @Finset.filter E (fun x ↦ ∃ t : ℕ, x = α ^ i * (α ^ e) ^ t)
        (fun _ ↦ Classical.propDecidable _) Finset.univ := by
  rfl

/-- Membership characterization for `cyclotomicClass`. -/
@[simp, grind =]
lemma mem_cyclotomicClass_iff {E : Type*} [Field E] [Fintype E]
    {α : E} {e i : ℕ} {x : E} :
    x ∈ cyclotomicClass α e i ↔ ∃ t : ℕ, x = α ^ i * (α ^ e) ^ t := by
  classical
  rw [cyclotomicClass_def, Finset.mem_filter, and_iff_right (Finset.mem_univ x)]

/-- Zero does not belong to `cyclotomicClass α e i` when `α ≠ 0`. -/
theorem zero_notMem_cyclotomicClass {E : Type*} [Field E] [Fintype E]
    {α : E} (hα : α ≠ 0) (e i : ℕ) :
    (0 : E) ∉ cyclotomicClass α e i := by
  rw [mem_cyclotomicClass_iff]
  rintro ⟨t, ht⟩
  exact mul_ne_zero (pow_ne_zero i hα) (pow_ne_zero t (pow_ne_zero e hα)) ht.symm

private lemma pos_of_dvd_card_sub_one {E : Type*} [Field E] [Fintype E] {d : ℕ}
    (hd : d ∣ Fintype.card E - 1) : 0 < d := by
  have hq : 0 < Fintype.card E - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  exact Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_dvd_iff] at hd; exact hq.ne' hd

/-- Shifting the index of `cyclotomicClass α e i` by a multiple of `e` leaves the class
unchanged whenever `α ≠ 0` and `e ∣ Fintype.card E - 1`. -/
theorem cyclotomicClass_add_mul {E : Type*} [Field E] [Fintype E]
    {α : E} (hα : α ≠ 0) {e : ℕ} (hdvd : e ∣ Fintype.card E - 1) (i k : ℕ) :
    cyclotomicClass α e (i + k * e) = cyclotomicClass α e i := by
  obtain ⟨f, hf⟩ := hdvd
  have hf_pos : 0 < f := pos_of_dvd_card_sub_one ⟨e, by rw [mul_comm, hf]⟩
  have hα_ef : (α ^ e) ^ f = 1 := by
    rw [← pow_mul, ← hf]; exact FiniteField.pow_card_sub_one_eq_one α hα
  ext x
  simp only [mem_cyclotomicClass_iff]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨k + t, by rw [pow_add, mul_assoc, pow_add, mul_comm k e, pow_mul]⟩
  · rintro ⟨t, rfl⟩
    refine ⟨t + k * (f - 1), ?_⟩
    have hk_eq : k + (t + k * (f - 1)) = t + k * f := by
      have h1 : 1 ≤ f := hf_pos
      calc
        k + (t + k * (f - 1)) = t + k * (1 + (f - 1)) := by ring
        _ = t + k * f := by rw [Nat.add_sub_cancel' h1]
    calc
      α ^ i * (α ^ e) ^ t = α ^ i * ((α ^ e) ^ t * ((α ^ e) ^ f) ^ k) := by
        rw [hα_ef, one_pow, mul_one]
      _ = α ^ i * (α ^ e) ^ (k + (t + k * (f - 1))) := by
        rw [← pow_mul (α ^ e) f k, ← pow_add (α ^ e) t (f * k), mul_comm f k, hk_eq]
      _ = α ^ (i + k * e) * (α ^ e) ^ (t + k * (f - 1)) := by
        rw [pow_add (α ^ e) k (t + k * (f - 1)), ← mul_assoc, ← pow_mul α e k,
          mul_comm e k, ← pow_add α i (k * e)]

/-- `cyclotomicClass α e i` depends only on `i % e` when `α ≠ 0` and
`e ∣ Fintype.card E - 1`. -/
theorem cyclotomicClass_mod {E : Type*} [Field E] [Fintype E]
    {α : E} (hα : α ≠ 0) {e : ℕ} (hdvd : e ∣ Fintype.card E - 1) (i : ℕ) :
    cyclotomicClass α e (i % e) = cyclotomicClass α e i := by
  have h := cyclotomicClass_add_mul hα hdvd (i % e) (i / e)
  rw [mul_comm (i / e) e, Nat.mod_add_div i e] at h
  exact h.symm

/-- Cyclotomic classes with congruent indices modulo `e` coincide. -/
theorem cyclotomicClass_eq_of_modEq {E : Type*} [Field E] [Fintype E]
    {α : E} (hα : α ≠ 0) {e : ℕ} (hdvd : e ∣ Fintype.card E - 1) {i j : ℕ}
    (hij : i ≡ j [MOD e]) :
    cyclotomicClass α e i = cyclotomicClass α e j := by
  rw [← cyclotomicClass_mod hα hdvd i, ← cyclotomicClass_mod hα hdvd j, hij]

/-- Every cyclotomic class is a coset `α ^ i * C_0^{e, n}` (`main.tex:199`). -/
theorem cyclotomicClass_eq_image_mul_zero {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (α : E) (e i : ℕ) :
    cyclotomicClass α e i = (cyclotomicClass α e 0).image (α ^ i * ·) := by
  ext x
  simp only [mem_cyclotomicClass_iff, Finset.mem_image]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨(α ^ e) ^ t, ⟨t, by simp⟩, rfl⟩
  · rintro ⟨y, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, by simp⟩

/-- Multiplying `cyclotomicClass α e i` by `α ^ j` produces `cyclotomicClass α e (j + i)`. -/
theorem cyclotomicClass_image_mul {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    (α : E) (e i j : ℕ) :
    (cyclotomicClass α e i).image (α ^ j * ·) = cyclotomicClass α e (j + i) := by
  ext x
  simp only [Finset.mem_image, mem_cyclotomicClass_iff]
  constructor
  · rintro ⟨y, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, by rw [pow_add, mul_assoc]⟩
  · rintro ⟨t, rfl⟩
    exact ⟨α ^ i * (α ^ e) ^ t, ⟨t, rfl⟩, by rw [pow_add, mul_assoc]⟩

/-- Multiplying `cyclotomicClass α e i` by `(α ^ k)⁻¹` shifts the index by `k * (e - 1)`. -/
theorem cyclotomicClass_image_inv_pow {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {α : E} (hα : α ≠ 0) {e : ℕ} (hdvd : e ∣ Fintype.card E - 1) (he : 0 < e) (i k : ℕ) :
    (cyclotomicClass α e i).image ((α ^ k)⁻¹ * ·) =
      cyclotomicClass α e (i + k * (e - 1)) := by
  rw [← cyclotomicClass_add_mul hα hdvd i k]
  ext x
  simp only [Finset.mem_image, mem_cyclotomicClass_iff]
  have hk0 : α ^ k ≠ 0 := pow_ne_zero k hα
  have hexp : i + k * e = k + (i + k * (e - 1)) := by
    obtain ⟨e', rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    simp [Nat.mul_succ]; ring
  constructor
  · rintro ⟨y, ⟨t, rfl⟩, rfl⟩
    refine ⟨t, ?_⟩
    rw [hexp, pow_add, mul_assoc, ← mul_assoc (α ^ k)⁻¹ (α ^ k), inv_mul_cancel₀ hk0, one_mul]
  · rintro ⟨t, rfl⟩
    refine ⟨α ^ (i + k * e) * (α ^ e) ^ t, ⟨t, rfl⟩, ?_⟩
    rw [hexp, pow_add, mul_assoc, ← mul_assoc (α ^ k)⁻¹ (α ^ k), inv_mul_cancel₀ hk0, one_mul]

/-- When `α` is primitive and `e ∣ Fintype.card E - 1`, `x ∈ cyclotomicClass α e i`
iff `x = α ^ m` for some `m < Fintype.card E - 1` with `m % e = i % e`. -/
theorem mem_cyclotomicClass_iff_mod_eq {E : Type*} [Field E] [Fintype E]
    {α : E} (hα : IsPrimitiveElement α) {e : ℕ} (hdvd : e ∣ Fintype.card E - 1)
    (i : ℕ) (x : E) :
    x ∈ cyclotomicClass α e i ↔
      ∃ m < Fintype.card E - 1, m % e = i % e ∧ x = α ^ m := by
  constructor
  · intro hx
    rw [mem_cyclotomicClass_iff] at hx
    rcases hx with ⟨t, rfl⟩
    have hpos : 0 < Fintype.card E - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
    refine ⟨(i + e * t) % (Fintype.card E - 1), Nat.mod_lt _ hpos, ?_, ?_⟩
    · rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mul_mod_self_left]
    · rw [hα.pow_mod_card_sub_one, pow_add, pow_mul]
  · rintro ⟨m, _, hmod, rfl⟩
    have hm : α ^ m ∈ cyclotomicClass α e m := mem_cyclotomicClass_iff.mpr ⟨0, by simp⟩
    rwa [← cyclotomicClass_mod hα.ne_zero hdvd m, hmod,
      cyclotomicClass_mod hα.ne_zero hdvd i] at hm

/-- Every cyclotomic class of order `e ∣ Fintype.card E - 1` has cardinality
`(Fintype.card E - 1) / e` (`main.tex:194`). -/
theorem card_cyclotomicClass {E : Type*} [Field E] [Fintype E]
    {α : E} (hα : IsPrimitiveElement α) {e : ℕ} (hdvd : e ∣ Fintype.card E - 1) (he : 0 < e)
    (i : ℕ) :
    #(cyclotomicClass α e i) = (Fintype.card E - 1) / e := by
  set f := (Fintype.card E - 1) / e
  have hf_mul : f * e = Fintype.card E - 1 := by rw [mul_comm]; exact Nat.mul_div_cancel' hdvd
  have hlt_card : ∀ t < f, i % e + t * e < Fintype.card E - 1 := fun t ht ↦ by
    have hstep : e + t * e ≤ f * e := by
      simpa [add_mul, one_mul, add_comm] using Nat.mul_le_mul_right e ht
    exact lt_of_lt_of_le (Nat.add_lt_add_right (Nat.mod_lt i he) _) (hstep.trans_eq hf_mul)
  rw [← Finset.card_range f]
  refine (Finset.card_bij (fun t _ ↦ α ^ (i % e + t * e)) ?_ ?_ ?_).symm
  · intro t _
    rw [← cyclotomicClass_mod hα.ne_zero hdvd i, mem_cyclotomicClass_iff]
    exact ⟨t, by rw [pow_add, mul_comm t e, pow_mul]⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    rw [Finset.mem_range] at ht₁ ht₂
    have hinj := hα.pow_injOn_range
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (hlt_card t₁ ht₁)))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (hlt_card t₂ ht₂))) heq
    exact Nat.eq_of_mul_eq_mul_right he (Nat.add_left_cancel hinj)
  · intro x hx
    obtain ⟨m, hm, hmod, rfl⟩ := (mem_cyclotomicClass_iff_mod_eq hα hdvd i x).mp hx
    have hm_lt : m < f * e := by rwa [hf_mul]
    refine ⟨m / e, Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rwa [mul_comm])), ?_⟩
    rw [← hmod, mul_comm (m / e) e, Nat.mod_add_div m e]

/-- Distinct cyclotomic classes of order `e ∣ Fintype.card E - 1` (`0 ≤ i < e`) are
pairwise disjoint. -/
theorem pairwiseDisjoint_cyclotomicClass {E : Type*} [Field E] [Fintype E]
    {α : E} (hα : IsPrimitiveElement α) {e : ℕ} (hdvd : e ∣ Fintype.card E - 1) :
    (Finset.range e : Set ℕ).PairwiseDisjoint (cyclotomicClass α e) := by
  intro i hi j hj hij
  rw [Finset.mem_coe, Finset.mem_range] at hi hj
  change Disjoint (cyclotomicClass α e i) (cyclotomicClass α e j)
  rw [Finset.disjoint_left]
  intro x hxi hxj
  obtain ⟨m₁, hm₁, hmod₁, rfl⟩ :=
    (mem_cyclotomicClass_iff_mod_eq hα hdvd i x).mp hxi
  obtain ⟨m₂, hm₂, hmod₂, hm_eq⟩ :=
    (mem_cyclotomicClass_iff_mod_eq hα hdvd j _).mp hxj
  have hm12 : m₁ = m₂ := hα.pow_injOn_range
    (Finset.mem_coe.mpr (Finset.mem_range.mpr hm₁))
    (Finset.mem_coe.mpr (Finset.mem_range.mpr hm₂)) hm_eq
  rw [hm12] at hmod₁
  have hmod_ij : i % e = j % e := hmod₁.symm.trans hmod₂
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod_ij
  exact hij hmod_ij

/-- The cyclotomic classes of order `e ∣ Fintype.card E - 1` cover `E \ {0}`. -/
theorem biUnion_cyclotomicClass_eq_erase_zero {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {α : E} (hα : IsPrimitiveElement α) {e : ℕ} (hdvd : e ∣ Fintype.card E - 1) (he : 0 < e) :
    (Finset.range e).biUnion (cyclotomicClass α e) = Finset.univ.erase 0 := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨i, _, hxi⟩ h0
    subst h0
    exact zero_notMem_cyclotomicClass hα.ne_zero e i hxi
  · intro hx
    obtain ⟨m, hm, rfl⟩ := hα.pow_surj_lt hx
    refine ⟨m % e, Nat.mod_lt m he, ?_⟩
    exact (mem_cyclotomicClass_iff_mod_eq hα hdvd (m % e) _).mpr
      ⟨m, hm, (Nat.mod_mod m e).symm, rfl⟩

end CyclotomicClasses

/-! ### 3. Subdivision and Prime-Subfield Identification -/

section SubdivisionAndPrimeSubfield

/-- **Subdivision of cyclotomic classes (`main.tex:236-237`)**: when `0 < e`, `e ∣ e'`, and
`e' ∣ Fintype.card E - 1`, each cyclotomic class `C_j^{e, n}` is the union of the `e' / e`
cyclotomic classes `C_{j + t * e}^{e', n}` for `0 ≤ t < e' / e`. -/
theorem cyclotomicClass_sub_union {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {α : E} (hα : IsPrimitiveElement α) {e e' : ℕ} (he : 0 < e) (hee' : e ∣ e')
    (hdvd' : e' ∣ Fintype.card E - 1) (j : ℕ) :
    cyclotomicClass α e j =
      (Finset.range (e' / e)).biUnion fun t ↦ cyclotomicClass α e' (j + t * e) := by
  have hdvd : e ∣ Fintype.card E - 1 := hee'.trans hdvd'
  have he'_pos : 0 < e' := pos_of_dvd_card_sub_one hdvd'
  set q' := e' / e
  have hmul_e : e * q' = e' := Nat.mul_div_cancel' hee'
  have hq'_pos : 0 < q' := Nat.div_pos (Nat.le_of_dvd he'_pos hee') he
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_range]
  constructor
  · intro hx
    obtain ⟨m, hm, hmod, rfl⟩ := (mem_cyclotomicClass_iff_mod_eq hα hdvd j x).mp hx
    have hmod_e : (j % e') % e = (m % e') % e := by
      rw [Nat.mod_mod_of_dvd _ hee', Nat.mod_mod_of_dvd _ hee', hmod.symm]
    let a := (j % e') / e
    let b := (m % e') / e
    have ha_lt : a < q' := Nat.div_lt_of_lt_mul (hmul_e.symm ▸ Nat.mod_lt j he'_pos)
    have hb_lt : b < q' := Nat.div_lt_of_lt_mul (hmul_e.symm ▸ Nat.mod_lt m he'_pos)
    let t := (q' + b - a) % q'
    have ht_lt : t < q' := Nat.mod_lt _ hq'_pos
    have hat_mod : (a + t) % q' = b := by
      have ha_le : a ≤ q' + b := le_trans ha_lt.le (Nat.le_add_right q' b)
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_sub_cancel' ha_le,
        Nat.add_mod_left, Nat.mod_eq_of_lt hb_lt]
    have hmod_e' : m % e' = (j + t * e) % e' := by
      have hj_dec : j % e' = (j % e') % e + e * a := (Nat.mod_add_div (j % e') e).symm
      have hm_dec : m % e' = (m % e') % e + e * b := (Nat.mod_add_div (m % e') e).symm
      have h1 : (j + t * e) % e' = (j % e' + t * e) % e' := by
        rw [Nat.add_mod]
        conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
      have h2 : j % e' + t * e = (m % e') % e + e * (a + t) := by rw [hj_dec, hmod_e]; ring
      have h3 : (m % e') % e + e * (a + t) = m % e' + e' * ((a + t) / q') := by
        calc
          (m % e') % e + e * (a + t)
              = (m % e') % e + e * (q' * ((a + t) / q') + (a + t) % q') := by rw [Nat.div_add_mod]
          _ = ((m % e') % e + e * b) + (e * q') * ((a + t) / q') := by rw [hat_mod]; ring
          _ = m % e' + e' * ((a + t) / q') := by rw [← hm_dec, hmul_e]
      rw [h1, h2, h3, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.mod_lt m he'_pos)]
    exact ⟨t, ht_lt, (mem_cyclotomicClass_iff_mod_eq hα hdvd' (j + t * e) _).mpr
      ⟨m, hm, hmod_e', rfl⟩⟩
  · rintro ⟨t, _, hx⟩
    rw [mem_cyclotomicClass_iff] at hx ⊢
    rcases hx with ⟨s, rfl⟩
    refine ⟨t + q' * s, ?_⟩
    calc
      α ^ (j + t * e) * (α ^ e') ^ s
          = α ^ j * (α ^ e) ^ t * ((α ^ e) ^ q') ^ s := by
              rw [pow_add, mul_comm t e, pow_mul α e t, ← hmul_e, pow_mul α e q']
      _ = α ^ j * (α ^ e) ^ (t + q' * s) := by rw [mul_assoc, ← pow_mul (α ^ e) q' s, ← pow_add]

/-- The pieces `cyclotomicClass α e' (j + t * e)` for `0 ≤ t < e' / e` in the subdivision
`cyclotomicClass_sub_union` are pairwise disjoint. -/
theorem pairwiseDisjoint_cyclotomicClass_sub {E : Type*} [Field E] [Fintype E]
    {α : E} (hα : IsPrimitiveElement α) {e e' : ℕ} (he : 0 < e) (hee' : e ∣ e')
    (hdvd' : e' ∣ Fintype.card E - 1) (j : ℕ) :
    (Finset.range (e' / e) : Set ℕ).PairwiseDisjoint
      fun t ↦ cyclotomicClass α e' (j + t * e) := by
  have he'_pos : 0 < e' := pos_of_dvd_card_sub_one hdvd'
  set q' := e' / e
  have hmul_e : q' * e = e' := by rw [mul_comm]; exact Nat.mul_div_cancel' hee'
  intro t₁ ht₁ t₂ ht₂ ht_ne
  rw [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
  change Disjoint (cyclotomicClass α e' (j + t₁ * e)) (cyclotomicClass α e' (j + t₂ * e))
  rw [← cyclotomicClass_mod hα.ne_zero hdvd' (j + t₁ * e),
    ← cyclotomicClass_mod hα.ne_zero hdvd' (j + t₂ * e)]
  refine pairwiseDisjoint_cyclotomicClass hα hdvd'
    (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ he'_pos)))
    (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.mod_lt _ he'_pos))) ?_
  intro hmod
  have hmodZ : ((j : ℤ) + t₁ * e) % (e' : ℤ) = ((j : ℤ) + t₂ * e) % (e' : ℤ) := by
    exact_mod_cast hmod
  have hdvdZ : (e' : ℤ) ∣ ((t₁ : ℤ) - t₂) * e := by
    have hmod0 : (((j : ℤ) + t₁ * e) - ((j : ℤ) + t₂ * e)) % (e' : ℤ) = 0 := by
      rw [Int.sub_emod, hmodZ, sub_self, Int.zero_emod]
    rw [show ((t₁ : ℤ) - t₂) * e = ((j : ℤ) + t₁ * e) - ((j : ℤ) + t₂ * e) by ring]
    exact Int.dvd_of_emod_eq_zero hmod0
  rw [← hmul_e, Nat.cast_mul] at hdvdZ
  obtain ⟨c, hc⟩ := Int.dvd_of_mul_dvd_mul_right (by exact_mod_cast he : (0 : ℤ) < e).ne' hdvdZ
  have hbound : -(q' : ℤ) < (q' : ℤ) * c ∧ (q' : ℤ) * c < q' := by rw [← hc]; omega
  have hc0 : c = 0 := by nlinarith
  have hsub0 : (t₁ : ℤ) - t₂ = 0 := by rw [hc, hc0, mul_zero]
  exact ht_ne (by omega)

/-- Inside `F` of cardinality `p ^ m` (`p` prime), the `0`-th cyclotomic class of order
`e = (p ^ m - 1) / (p - 1)` coincides with the multiplicative group `𝔽_pˣ` of the prime
subfield (`main.tex:182`, `main.tex:222`). -/
theorem primeSubfield_erase_zero_eq_cyclotomicClass_zero
    (p : ℕ) [hp : Fact p.Prime] {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F p]
    {ω : F} (hω : IsPrimitiveElement ω) {m e : ℕ}
    (hm : Fintype.card F = p ^ m) (he : e = (p ^ m - 1) / (p - 1)) :
    cyclotomicClass ω e 0 = (Finset.primeSubfieldFinset F p).erase 0 := by
  have hp1 : 1 < p := hp.out.one_lt
  have hp_sub_pos : 0 < p - 1 := Nat.sub_pos_of_lt hp1
  have hdvd_pm : p - 1 ∣ p ^ m - 1 := by
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow p 1 m
  have he_mul : (p - 1) * e = Fintype.card F - 1 := by
    rw [he, hm]; exact Nat.mul_div_cancel' hdvd_pm
  have hmem_pow : ∀ u : F, u ≠ 0 →
      (u ∈ (Finset.primeSubfieldFinset F p).erase 0 ↔ u ^ (p - 1) = 1) := by
    intro u hu
    rw [Finset.mem_erase, and_iff_right hu, Finset.mem_primeSubfieldFinset_iff,
      Finset.memPrimeSubfield_iff_pow_eq]
    constructor
    · intro h
      exact mul_left_cancel₀ hu (by rw [← pow_succ', Nat.sub_add_cancel hp1.le, mul_one, h])
    · intro h
      rw [← Nat.sub_add_cancel hp1.le, pow_succ', h, mul_one]
  ext x
  constructor
  · intro hx
    rw [mem_cyclotomicClass_iff] at hx
    rcases hx with ⟨t, rfl⟩
    have hx0 : ω ^ 0 * (ω ^ e) ^ t ≠ 0 :=
      mul_ne_zero (pow_ne_zero 0 hω.ne_zero) (pow_ne_zero t (pow_ne_zero e hω.ne_zero))
    refine (hmem_pow _ hx0).mpr ?_
    calc
      (ω ^ 0 * (ω ^ e) ^ t) ^ (p - 1)
          = ((ω ^ e) ^ (p - 1)) ^ t := by
              rw [pow_zero, one_mul, ← pow_mul (ω ^ e), mul_comm t (p - 1), pow_mul (ω ^ e)]
      _ = (ω ^ (Fintype.card F - 1)) ^ t := by
            rw [← pow_mul ω e (p - 1), mul_comm e (p - 1), he_mul]
      _ = 1 := by rw [hω.pow_card_sub_one, one_pow]
  · intro hx
    have hx0 : x ≠ 0 := Finset.ne_of_mem_erase hx
    have hpow1 : x ^ (p - 1) = 1 := (hmem_pow x hx0).mp hx
    obtain ⟨k, rfl⟩ := hω.exists_pow_eq hx0
    rw [← pow_mul] at hpow1
    have hdvd_card : Fintype.card F - 1 ∣ k * (p - 1) := (hω.pow_eq_one_iff _).mp hpow1
    rw [← he_mul, mul_comm (p - 1) e] at hdvd_card
    rcases Nat.dvd_of_mul_dvd_mul_right hp_sub_pos hdvd_card with ⟨t, rfl⟩
    exact mem_cyclotomicClass_iff.mpr ⟨t, by rw [pow_zero, one_mul, pow_mul]⟩

/-- Variant of `primeSubfield_erase_zero_eq_cyclotomicClass_zero` with
`e = (Fintype.card F - 1) / (p - 1)` directly. -/
theorem cyclotomicClass_zero_eq_primeSubfield_erase_zero
    (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F p]
    {ω : F} (hω : IsPrimitiveElement ω) :
    cyclotomicClass ω ((Fintype.card F - 1) / (p - 1)) 0 =
      (Finset.primeSubfieldFinset F p).erase 0 := by
  obtain ⟨m, _, hm⟩ := Finset.exists_card_eq_prime_pow p (F := F)
  exact primeSubfield_erase_zero_eq_cyclotomicClass_zero p hω hm (by rw [hm])

end SubdivisionAndPrimeSubfield

end Papers.arxiv_2311_00512

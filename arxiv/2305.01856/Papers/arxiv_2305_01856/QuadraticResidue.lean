module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhawesh Mishra, "Prime Power Residue and
   Linear Coverings of Vector Space over $\mathbb{F}_{q}$", arXiv:2305.01856,
   https://arxiv.org/abs/2305.01856, DOI: https://doi.org/10.1016/j.ffa.2023.102199. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2305_01856.Defs

import Mathlib.Tactic.Linarith
import Papers.arxiv_2305_01856.Skalba

/-!
# Quadratic Power-Residue Sets (`q = 2` Specialization of Skalba's Criterion)

This module deduces the classical Fried / Filaseta–Richman characterization of finite sets of
nonzero integers containing a quadratic residue modulo almost every prime (`q = 2`) from Skalba's
three-way characterization.

## Main declarations

* `Papers.arxiv_2305_01856.skalbaSeqCondition_two_iff`,
  `Papers.arxiv_2305_01856.skalbaCondition_two_iff`: equivalence of `skalbaSeqCondition 2` and
  `skalbaCondition 2` with existence of an odd-cardinality subset whose product is a perfect square
  in `ℤ`.
* `Papers.arxiv_2305_01856.quadratic_residue_seq_tfae`,
  `Papers.arxiv_2305_01856.containsPowModAlmostAllPrimes_two_image_iff_forall_odd`,
  `Papers.arxiv_2305_01856.containsPowModAlmostAllPrimes_two_image_iff_exists_odd_isPower`,
  `Papers.arxiv_2305_01856.forall_odd_image_iff_exists_odd_isPower`: indexed three-way
  quadratic-residue equivalences.
* `Papers.arxiv_2305_01856.quadratic_residue_tfae`,
  `Papers.arxiv_2305_01856.containsPowModAlmostAllPrimes_two_iff_forall_odd`,
  `Papers.arxiv_2305_01856.containsPowModAlmostAllPrimes_two_iff_exists_odd_isPower`,
  `Papers.arxiv_2305_01856.forall_odd_iff_exists_odd_isPower`,
  `Papers.arxiv_2305_01856.almostEveryPrime_two_iff_exists_odd_isPower`: finite-set
  quadratic-residue equivalences for `A : Finset ℤ`.

## Source correspondence

* `elsarticle-template-num.tex`:
  - Section 1.1 (`\label{prop1}`, lines 154–166 and 186): `skalbaSeqCondition_two_iff`,
    `skalbaCondition_two_iff`, `quadratic_residue_seq_tfae`, `quadratic_residue_tfae`, and their
    pairwise equivalences.

## Formalization Notes

None.
-/

public section

open PaperLib

namespace Papers.arxiv_2305_01856

/-! ### Specialization to `q = 2` and quadratic-residue sets -/

/-- At `q = 2`, `skalbaSeqCondition 2 a` for a finite family `a : ι → ℤ` of nonzero integers is
equivalent to the existence of an odd-cardinality subset `T : Finset ι` whose product
`∏ j ∈ T, a j` is a perfect square in `ℤ`. -/
theorem skalbaSeqCondition_two_iff {ι : Type*} [Fintype ι] {a : ι → ℤ} (ha : ∀ j, a j ≠ 0) :
    skalbaSeqCondition 2 a ↔
      ∃ T : Finset ι, Odd T.card ∧ Monoid.IsPower 2 (∏ j ∈ T, a j) := by
  classical
  constructor
  · intro hsk
    rcases skalbaSeqCondition_iff.mp hsk (fun _ ↦ 1) with ⟨f, hf_sum, d, hd⟩
    simp only [one_mul] at hd
    let T : Finset ι := Finset.univ.filter fun j ↦ (f j : ZMod 2) ≠ 0
    have hf_zmod : ∀ j : ι, (f j : ZMod 2) = if j ∈ T then 1 else 0 := by
      intro j
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases eq_or_ne (f j : ZMod 2) 0 with h0 | h1
      · simp [h0]
      · have hval : (f j : ZMod 2) = 1 := by
          apply ZMod.val_injective 2
          have hlt : (f j : ZMod 2).val < 2 := ZMod.val_lt _
          have hne0 : (f j : ZMod 2).val ≠ 0 :=
            fun hv0 ↦ h1 (ZMod.val_injective 2 (by simpa using hv0))
          change (f j : ZMod 2).val = 1
          omega
        simp [hval]
    have hT_card_zmod : (T.card : ZMod 2) ≠ 0 := by
      have hsum_eq : (∑ j : ι, (f j : ZMod 2)) = (T.card : ZMod 2) := by
        simp [hf_zmod]
      rwa [← hsum_eq]
    have hT_odd : Odd T.card := by
      rw [Nat.odd_iff]
      by_contra hnot
      have h0 : T.card % 2 = 0 := by omega
      exact hT_card_zmod ((ZMod.natCast_eq_zero_iff T.card 2).mpr (Nat.dvd_of_mod_eq_zero h0))
    let u : ℚ := ∏ j : ι, (a j : ℚ) ^ (f j / 2)
    have hu_ne : u ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ zpow_ne_zero _ (Int.cast_ne_zero.mpr (ha j))
    have hprod_eq : (d : ℚ) ^ 2 = (∏ j ∈ T, (a j : ℚ)) * u ^ 2 := by
      rw [← hd]
      have hsplit : (∏ j : ι, (a j : ℚ) ^ f j) =
          ∏ j : ι, ((if j ∈ T then (a j : ℚ) else 1) * ((a j : ℚ) ^ (f j / 2)) ^ 2) := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have haj_q : (a j : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (ha j)
        by_cases hj : j ∈ T
        · have hfj_mod : f j % 2 = 1 := by
            have hne : ¬ ((2 : ℕ) : ℤ) ∣ f j := by
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
              exact (Finset.mem_filter.mp hj).2
            omega
          have hfj_eq : f j = 1 + (f j / 2) * 2 := by
            linarith [Int.emod_add_mul_ediv (f j) 2]
          simp only [hj, ↓reduceIte]
          conv_lhs => rw [hfj_eq]
          rw [zpow_add₀ haj_q, zpow_one, zpow_mul, zpow_ofNat]
        · have hfj_dvd : ((2 : ℕ) : ℤ) ∣ f j := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            simpa [T] using hj
          have hfj_eq : f j = (f j / 2) * 2 := (Int.ediv_mul_cancel hfj_dvd).symm
          simp only [hj, ↓reduceIte, one_mul]
          conv_lhs => rw [hfj_eq]
          rw [zpow_mul, zpow_ofNat]
      rw [hsplit, Finset.prod_mul_distrib, ← Finset.prod_pow, Finset.prod_ite,
        Finset.prod_const_one, mul_one]
      have hfilt : (Finset.univ.filter fun j ↦ j ∈ T) = T := by
        ext j
        simp
      rw [hfilt]
    let s : ℚ := (d : ℚ) / u
    have hs_sq : s ^ 2 = ((∏ j ∈ T, a j : ℤ) : ℚ) := by
      dsimp [s]
      rw [div_pow, hprod_eq, mul_div_cancel_right₀ _ (pow_ne_zero 2 hu_ne)]
      push_cast
      rfl
    have hs_den : s.den ^ 2 = 1 := by
      rw [← Rat.den_pow, hs_sq, Rat.den_intCast]
    have hs_one : s.den = 1 := (pow_eq_one_iff.mp hs_den).resolve_right (by decide)
    refine ⟨T, hT_odd, ?_⟩
    rw [Monoid.isPower_iff]
    refine ⟨s.num, ?_⟩
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_pow, Rat.intCast_num_of_den_eq_one hs_one, hs_sq]
  · rintro ⟨T, hT_odd, hT_sq⟩
    rcases Monoid.isPower_iff.mp hT_sq with ⟨d₀, hd₀⟩
    rw [skalbaSeqCondition_iff_exists_rat_pow (by decide) ha]
    intro c
    by_cases heven : ∃ j₀ : ι, (2 : ℤ) ∣ c j₀
    · rcases heven with ⟨j₀, k, hk⟩
      refine ⟨fun j ↦ if j = j₀ then 1 else 0, ?_, (a j₀ : ℚ) ^ k, ?_⟩
      · simp
      · have hprod : (∏ j : ι, (a j : ℚ) ^ (c j * (if j = j₀ then (1 : ℤ) else 0))) =
            (a j₀ : ℚ) ^ c j₀ := by
          rw [Finset.prod_eq_single j₀]
          · simp
          · intro j _ hj
            simp [hj]
          · intro hj₀
            exact False.elim (hj₀ (Finset.mem_univ j₀))
        rw [hprod, hk, mul_comm, zpow_mul, zpow_ofNat]
    · push Not at heven
      refine ⟨fun j ↦ if j ∈ T then 1 else 0, ?_,
        (d₀ : ℚ) * ∏ j ∈ T, (a j : ℚ) ^ (c j / 2), ?_⟩
      · have hT_card_zmod : (T.card : ZMod 2) ≠ 0 := by
          intro h0
          have hdvd : 2 ∣ T.card := (ZMod.natCast_eq_zero_iff T.card 2).mp h0
          rcases hT_odd with ⟨m, hm⟩
          omega
        simpa using hT_card_zmod
      · rw [mul_pow, ← Finset.prod_pow]
        have hd₀_q : ((d₀ : ℚ) ^ 2) = ∏ j ∈ T, (a j : ℚ) := by
          have := congrArg (Int.cast (R := ℚ)) hd₀.symm
          simpa using this
        rw [hd₀_q, ← Finset.prod_mul_distrib]
        have hprod_T : (∏ j : ι, (a j : ℚ) ^ (c j * (if j ∈ T then (1 : ℤ) else 0))) =
            ∏ j ∈ T, (a j : ℚ) ^ c j := by
          have hite : ∀ j : ι, (a j : ℚ) ^ (c j * (if j ∈ T then (1 : ℤ) else 0)) =
              if j ∈ T then (a j : ℚ) ^ c j else 1 := by
            intro j
            split_ifs <;> simp
          simp_rw [hite]
          have hfilt : (Finset.univ.filter fun j ↦ j ∈ T) = T := by
            ext j
            simp
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, hfilt]
        rw [hprod_T]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have haj_q : (a j : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (ha j)
        have hcj_mod : c j % 2 = 1 := by
          have := heven j
          omega
        have hcj_eq : c j = 1 + (c j / 2) * 2 := by
          linarith [Int.emod_add_mul_ediv (c j) 2]
        conv_lhs => rw [hcj_eq]
        rw [zpow_add₀ haj_q, zpow_one, zpow_mul, zpow_ofNat]

/-- At `q = 2`, `skalbaCondition 2 A` for a finite set `A : Finset ℤ` of nonzero integers is
equivalent to the existence of an odd-cardinality subset `T ⊆ A` whose product `∏ a ∈ T, a` is a
perfect square in `ℤ`. -/
theorem skalbaCondition_two_iff {A : Finset ℤ} (hA : ∀ a ∈ A, a ≠ 0) :
    skalbaCondition 2 A ↔
      ∃ T ⊆ A, Odd T.card ∧ Monoid.IsPower 2 (∏ a ∈ T, a) := by
  classical
  have hcond : skalbaCondition 2 A ↔ skalbaSeqCondition 2 (Subtype.val : A → ℤ) := by
    rw [skalbaCondition_iff, skalbaSeqCondition_iff]
  rw [hcond, skalbaSeqCondition_two_iff (a := (Subtype.val : A → ℤ)) fun x ↦ hA x.1 x.2]
  constructor
  · rintro ⟨S, hS_odd, hS_sq⟩
    refine ⟨S.map ⟨Subtype.val, Subtype.val_injective⟩, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩
      exact y.2
    · simpa using hS_odd
    · simpa using hS_sq
  · rintro ⟨T, hTA, hT_odd, hT_sq⟩
    let S : Finset A := A.attach.filter fun x ↦ (x : ℤ) ∈ T
    have hmap : S.map ⟨Subtype.val, Subtype.val_injective⟩ = T := by
      ext x
      simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, hTA hx⟩, hx, rfl⟩⟩
    refine ⟨S, ?_, ?_⟩
    · rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hmap]
      exact hT_odd
    · have hprod : (∏ x ∈ S, (x : ℤ)) = ∏ a ∈ T, a := by
        rw [← hmap, Finset.prod_map]
        rfl
      rwa [hprod]

/-- Three-way characterization of quadratic-residue sets for an indexed family `a : ι → ℤ` of
nonzero integers: containing a square modulo almost every prime, containing a square modulo every
odd prime not dividing `∏ j, a j`, and admitting an odd-cardinality index subset `T : Finset ι`
with square product are equivalent. -/
theorem quadratic_residue_seq_tfae {ι : Type*} [Fintype ι] {a : ι → ℤ} (ha : ∀ j, a j ≠ 0) :
    [ContainsPowModAlmostAllPrimes 2 (Finset.univ.image a),
      ∀ p : ℕ, p.Prime → Odd p → ¬ (p : ℤ) ∣ ∏ j : ι, a j →
        ContainsPowModPrime 2 (Finset.univ.image a) p,
      ∃ T : Finset ι, Odd T.card ∧ Monoid.IsPower 2 (∏ j ∈ T, a j)].TFAE := by
  have htfae := skalba_seq_tfae Nat.prime_two ha
  have hodd_iff :
      (∀ p : ℕ, p.Prime → Odd p → ¬ (p : ℤ) ∣ ∏ j : ι, a j →
        ContainsPowModPrime 2 (Finset.univ.image a) p) ↔
      (∀ p : ℕ, p.Prime → p ≠ 2 → ¬ (p : ℤ) ∣ ∏ j : ι, a j →
        ContainsPowModPrime 2 (Finset.univ.image a) p) := by
    refine forall_congr' fun p ↦ imp_congr_right fun hp ↦ ?_
    have h2 : Odd p ↔ p ≠ 2 := ⟨by rintro ⟨k, rfl⟩; omega, hp.odd_of_ne_two⟩
    rw [h2]
  tfae_have 1 ↔ 2 := (htfae.out 1 2).trans hodd_iff.symm
  tfae_have 1 ↔ 3 := (htfae.out 1 3).trans (skalbaSeqCondition_two_iff ha)
  tfae_finish

/-- For a finite family `a : ι → ℤ` of nonzero integers, `Finset.univ.image a` contains a square
modulo almost every prime if and only if it contains a square modulo every odd prime not dividing
`∏ j, a j`. -/
theorem containsPowModAlmostAllPrimes_two_image_iff_forall_odd {ι : Type*} [Fintype ι]
    {a : ι → ℤ} (ha : ∀ j, a j ≠ 0) :
    ContainsPowModAlmostAllPrimes 2 (Finset.univ.image a) ↔
      ∀ p : ℕ, p.Prime → Odd p → ¬ (p : ℤ) ∣ ∏ j : ι, a j →
        ContainsPowModPrime 2 (Finset.univ.image a) p :=
  (quadratic_residue_seq_tfae ha).out 1 2

/-- For a finite family `a : ι → ℤ` of nonzero integers, `Finset.univ.image a` contains a square
modulo almost every prime if and only if some odd-cardinality index subset `T : Finset ι` has
square product `∏ j ∈ T, a j`. -/
theorem containsPowModAlmostAllPrimes_two_image_iff_exists_odd_isPower {ι : Type*}
    [Fintype ι] {a : ι → ℤ} (ha : ∀ j, a j ≠ 0) :
    ContainsPowModAlmostAllPrimes 2 (Finset.univ.image a) ↔
      ∃ T : Finset ι, Odd T.card ∧ Monoid.IsPower 2 (∏ j ∈ T, a j) :=
  (quadratic_residue_seq_tfae ha).out 1 3

/-- For a finite family `a : ι → ℤ` of nonzero integers, `Finset.univ.image a` contains a square
modulo every odd prime not dividing `∏ j, a j` if and only if some odd-cardinality index subset
`T : Finset ι` has square product `∏ j ∈ T, a j`. -/
theorem forall_odd_image_iff_exists_odd_isPower {ι : Type*} [Fintype ι]
    {a : ι → ℤ} (ha : ∀ j, a j ≠ 0) :
    (∀ p : ℕ, p.Prime → Odd p → ¬ (p : ℤ) ∣ ∏ j : ι, a j →
      ContainsPowModPrime 2 (Finset.univ.image a) p) ↔
      ∃ T : Finset ι, Odd T.card ∧ Monoid.IsPower 2 (∏ j ∈ T, a j) :=
  (quadratic_residue_seq_tfae ha).out 2 3

/-- Three-way characterization of quadratic-residue sets for a finite set `A : Finset ℤ` of nonzero
integers: containing a square modulo almost every prime, containing a square modulo every odd prime
not dividing `∏ a ∈ A, a`, and admitting an odd-cardinality subset `T ⊆ A` with square product are
equivalent. -/
theorem quadratic_residue_tfae {A : Finset ℤ} (hA : ∀ a ∈ A, a ≠ 0) :
    [ContainsPowModAlmostAllPrimes 2 A,
      ∀ p : ℕ, p.Prime → Odd p → ¬ (p : ℤ) ∣ ∏ a ∈ A, a → ContainsPowModPrime 2 A p,
      ∃ T ⊆ A, Odd T.card ∧ Monoid.IsPower 2 (∏ a ∈ T, a)].TFAE := by
  have htfae := skalba_tfae Nat.prime_two hA
  have hodd_iff :
      (∀ p : ℕ, p.Prime → Odd p → ¬ (p : ℤ) ∣ ∏ a ∈ A, a → ContainsPowModPrime 2 A p) ↔
      (∀ p : ℕ, p.Prime → p ≠ 2 → ¬ (p : ℤ) ∣ ∏ a ∈ A, a → ContainsPowModPrime 2 A p) := by
    refine forall_congr' fun p ↦ imp_congr_right fun hp ↦ ?_
    have h2 : Odd p ↔ p ≠ 2 := ⟨by rintro ⟨k, rfl⟩; omega, hp.odd_of_ne_two⟩
    rw [h2]
  tfae_have 1 ↔ 2 := (htfae.out 1 2).trans hodd_iff.symm
  tfae_have 1 ↔ 3 := (htfae.out 1 3).trans (skalbaCondition_two_iff hA)
  tfae_finish

/-- For a finite set `A : Finset ℤ` of nonzero integers, `A` contains a square modulo almost every
prime if and only if `A` contains a square modulo every odd prime not dividing `∏ a ∈ A, a`. -/
theorem containsPowModAlmostAllPrimes_two_iff_forall_odd {A : Finset ℤ}
    (hA : ∀ a ∈ A, a ≠ 0) :
    ContainsPowModAlmostAllPrimes 2 A ↔
      ∀ p : ℕ, p.Prime → Odd p → ¬ (p : ℤ) ∣ ∏ a ∈ A, a → ContainsPowModPrime 2 A p :=
  (quadratic_residue_tfae hA).out 1 2

/-- For a finite set `A : Finset ℤ` of nonzero integers, `A` contains a square modulo almost every
prime if and only if some odd-cardinality subset `T ⊆ A` has square product `∏ a ∈ T, a`. -/
theorem containsPowModAlmostAllPrimes_two_iff_exists_odd_isPower {A : Finset ℤ}
    (hA : ∀ a ∈ A, a ≠ 0) :
    ContainsPowModAlmostAllPrimes 2 A ↔
      ∃ T ⊆ A, Odd T.card ∧ Monoid.IsPower 2 (∏ a ∈ T, a) :=
  (quadratic_residue_tfae hA).out 1 3

/-- For a finite set `A : Finset ℤ` of nonzero integers, `A` contains a square modulo every odd
prime not dividing `∏ a ∈ A, a` if and only if some odd-cardinality subset `T ⊆ A` has square
product `∏ a ∈ T, a`. -/
theorem forall_odd_iff_exists_odd_isPower {A : Finset ℤ} (hA : ∀ a ∈ A, a ≠ 0) :
    (∀ p : ℕ, p.Prime → Odd p → ¬ (p : ℤ) ∣ ∏ a ∈ A, a → ContainsPowModPrime 2 A p) ↔
      ∃ T ⊆ A, Odd T.card ∧ Monoid.IsPower 2 (∏ a ∈ T, a) :=
  (quadratic_residue_tfae hA).out 2 3

/-- For a finite set `A : Finset ℤ` of nonzero integers, `Nat.ContainsPowerResidueAlmostEveryPrime 2
(A : Set ℤ)` holds if and only if some odd-cardinality subset `T ⊆ A` has square product
`∏ a ∈ T, a`. -/
theorem almostEveryPrime_two_iff_exists_odd_isPower {A : Finset ℤ} (hA : ∀ a ∈ A, a ≠ 0) :
    Nat.ContainsPowerResidueAlmostEveryPrime 2 (A : Set ℤ) ↔
      ∃ T ⊆ A, Odd T.card ∧ Monoid.IsPower 2 (∏ a ∈ T, a) :=
  (containsPowModAlmostAllPrimes_iff_almostEveryPrime Nat.prime_two hA).symm.trans
    (containsPowModAlmostAllPrimes_two_iff_exists_odd_isPower hA)

end Papers.arxiv_2305_01856

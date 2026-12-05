module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shoichi Kamada, "On the construction of a family of sets of positive integers closed under taking
subsets", arXiv:2306.10895v2, https://arxiv.org/abs/2306.10895. Original paper copyright (c) 2023
Shoichi Kamada, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2306_10895.GeneralInverse

import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Nat.PrimeFin

/-!
# Coprime Sets and the Sieve of Eratosthenes

This module formalizes Subsection 5.4 (A Family of Coprime Sets) of Shoichi Kamada, *On the
construction of a family of sets of positive integers closed under taking subsets*
(`arXiv:2306.10895v2`), together with the Cantor-space corollary from Section 4.

## Main declarations

- `Papers.arxiv_2306_10895.IsPairwiseCoprime`, `Papers.arxiv_2306_10895.isPairwiseCoprime_def`,
  `Papers.arxiv_2306_10895.isPairwiseCoprime_iff`: pairwise coprimality of a subset `A : Set ℕ+`.
- `Papers.arxiv_2306_10895.primeFactorsSet`, `Papers.arxiv_2306_10895.primeFactorsSet_def`,
  `Papers.arxiv_2306_10895.mem_primeFactorsSet_iff`,
  `Papers.arxiv_2306_10895.primeFactorsSet_empty`,
  `Papers.arxiv_2306_10895.primeFactorsSet_mono`,
  `Papers.arxiv_2306_10895.primeFactorsSet_finite_of_finite`: the set `PF(A)` of positive prime
  factors of elements of `A`.
- `Papers.arxiv_2306_10895.coprimeOp`, `Papers.arxiv_2306_10895.coprimeOp_def`,
  `Papers.arxiv_2306_10895.mem_coprimeOp_iff`, `Papers.arxiv_2306_10895.coprimeOp_empty`,
  `Papers.arxiv_2306_10895.coprimeOp_mono`,
  `Papers.arxiv_2306_10895.coInfiniteOnFinset_coprimeOp`: the coprime forbidden operator `𝒥(A)`
  of multiples of primes in `PF(A)`.
- `Papers.arxiv_2306_10895.forbFamily_coprimeOp_eq`,
  `Papers.arxiv_2306_10895.isLowerSet_pairwiseCoprime`,
  `Papers.arxiv_2306_10895.perfect_pairwiseCoprime`: identification of `forbFamily coprimeOp`
  with the family of pairwise coprime sets, proving Condition (I) and perfection.
- `Papers.arxiv_2306_10895.coprimeHomeomorph`, `Papers.arxiv_2306_10895.coprimeHomeomorph_def`,
  `Papers.arxiv_2306_10895.coprimeHomeomorph_apply`,
  `Papers.arxiv_2306_10895.coprimeHomeomorph_symm_apply`,
  `Papers.arxiv_2306_10895.isCantorSpace_pairwiseCoprime`: homeomorphism
  `(ℕ+ → Fin 2) ≃ₜ {A : Set ℕ+ | IsPairwiseCoprime A}` and proof that the family of pairwise
  coprime subsets of `ℕ+` is a Cantor space.
- `Papers.arxiv_2306_10895.primesPosSet`, `Papers.arxiv_2306_10895.primesPosSet_def`,
  `Papers.arxiv_2306_10895.mem_primesPosSet_iff`,
  `Papers.arxiv_2306_10895.infinite_primesPosSet`,
  `Papers.arxiv_2306_10895.isPairwiseCoprime_primesPosSet`,
  `Papers.arxiv_2306_10895.isPairwiseCoprime_insert_one_primesPosSet`,
  `Papers.arxiv_2306_10895.zeroConsOnes`, `Papers.arxiv_2306_10895.allOnes`: the set of prime
  numbers `𝒫` and the binary sequences `0 ‖ 1_∞` and `1_∞`.
- `Papers.arxiv_2306_10895.greedyG_coprimeOp_primesPosSet`,
  `Papers.arxiv_2306_10895.greedyG_coprimeOp_insert_one_primesPosSet`,
  `Papers.arxiv_2306_10895.greedyF_coprimeOp_zeroConsOnes`,
  `Papers.arxiv_2306_10895.greedyF_coprimeOp_allOnes`: Sieve of Eratosthenes identities
  `ℱ(0 ‖ 1_∞) = 𝒫` and `ℱ(1_∞) = {1} ∪ 𝒫`.

## Source correspondence

- `Construction2025.tex`:
  - Section 4 (`\label{sec:GenFramework}`, line 665) and Subsection 5.4 (`\label{subsec:coprime}`,
    lines 1052–1077): `Papers.arxiv_2306_10895.IsPairwiseCoprime`,
    `Papers.arxiv_2306_10895.primeFactorsSet`, `Papers.arxiv_2306_10895.coprimeOp`,
    `Papers.arxiv_2306_10895.coprimeHomeomorph`,
    `Papers.arxiv_2306_10895.isCantorSpace_pairwiseCoprime`,
    `Papers.arxiv_2306_10895.primesPosSet`,
    `Papers.arxiv_2306_10895.isPairwiseCoprime_primesPosSet`,
    `Papers.arxiv_2306_10895.greedyF_coprimeOp_zeroConsOnes`,
    `Papers.arxiv_2306_10895.greedyF_coprimeOp_allOnes`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_10895

open Filter PaperLib Set Topology

private theorem finite_Iic_pnat (n : ℕ+) : (Set.Iic n).Finite :=
  (Set.finite_Iic (n : ℕ)).preimage PNat.coe_injective.injOn

/-! ### 1. Pairwise Coprime Sets, `PF(A)`, and the Coprime Operator `𝒥` -/

/-- A subset `A : Set ℕ+` is pairwise coprime if any two distinct elements of `A` have greatest
common divisor `1`. -/
def IsPairwiseCoprime (A : Set ℕ+) : Prop :=
  A.Pairwise fun a b ↦ Nat.Coprime (a : ℕ) (b : ℕ)

/-- Definitional equality for `Papers.arxiv_2306_10895.IsPairwiseCoprime`. -/
theorem isPairwiseCoprime_def (A : Set ℕ+) :
    IsPairwiseCoprime A ↔ A.Pairwise fun a b ↦ Nat.Coprime (a : ℕ) (b : ℕ) :=
  Iff.rfl

/-- Characterization of `Papers.arxiv_2306_10895.IsPairwiseCoprime`. -/
theorem isPairwiseCoprime_iff (A : Set ℕ+) :
    IsPairwiseCoprime A ↔ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → Nat.Coprime (a : ℕ) (b : ℕ) :=
  Iff.rfl

/-- The set `PF(A)` of positive prime factors dividing at least one element of `A : Set ℕ+`. -/
def primeFactorsSet (A : Set ℕ+) : Set ℕ+ :=
  {p : ℕ+ | Nat.Prime (p : ℕ) ∧ ∃ a ∈ A, (p : ℕ) ∣ (a : ℕ)}

/-- Definitional equality for `Papers.arxiv_2306_10895.primeFactorsSet`. -/
theorem primeFactorsSet_def (A : Set ℕ+) :
    primeFactorsSet A = {p : ℕ+ | Nat.Prime (p : ℕ) ∧ ∃ a ∈ A, (p : ℕ) ∣ (a : ℕ)} :=
  rfl

@[simp]
theorem mem_primeFactorsSet_iff {A : Set ℕ+} {p : ℕ+} :
    p ∈ primeFactorsSet A ↔ Nat.Prime (p : ℕ) ∧ ∃ a ∈ A, (p : ℕ) ∣ (a : ℕ) :=
  Iff.rfl

@[simp]
theorem primeFactorsSet_empty : primeFactorsSet ∅ = ∅ := by
  ext p
  simp

/-- Monotonicity of `Papers.arxiv_2306_10895.primeFactorsSet` under set inclusion. -/
theorem primeFactorsSet_mono : Monotone primeFactorsSet := by
  intro A B hAB p hp
  rw [mem_primeFactorsSet_iff] at hp ⊢
  obtain ⟨hp_prime, a, haA, hpa⟩ := hp
  exact ⟨hp_prime, a, hAB haA, hpa⟩

/-- The set of prime factors of a finite set `A : Set ℕ+` is finite. -/
theorem primeFactorsSet_finite_of_finite {A : Set ℕ+} (hA : A.Finite) :
    (primeFactorsSet A).Finite := by
  refine (hA.biUnion fun a _ ↦ finite_Iic_pnat a).subset fun p hp ↦ ?_
  obtain ⟨_, a, haA, hpa⟩ := mem_primeFactorsSet_iff.mp hp
  exact Set.mem_biUnion haA (Nat.le_of_dvd a.2 hpa)

/-- The coprime forbidden operator `𝒥(A)` consisting of positive multiples of primes in
`PF(A)`. -/
def coprimeOp (A : Set ℕ+) : Set ℕ+ :=
  {a : ℕ+ | ∃ p ∈ primeFactorsSet A, (p : ℕ) ∣ (a : ℕ)}

/-- Definitional equality for `Papers.arxiv_2306_10895.coprimeOp`. -/
theorem coprimeOp_def (A : Set ℕ+) :
    coprimeOp A = {a : ℕ+ | ∃ p ∈ primeFactorsSet A, (p : ℕ) ∣ (a : ℕ)} :=
  rfl

@[simp]
theorem mem_coprimeOp_iff {A : Set ℕ+} {a : ℕ+} :
    a ∈ coprimeOp A ↔ ∃ p ∈ primeFactorsSet A, (p : ℕ) ∣ (a : ℕ) :=
  Iff.rfl

@[simp]
theorem coprimeOp_empty : coprimeOp ∅ = ∅ := by
  ext a
  simp

/-- Monotonicity of `Papers.arxiv_2306_10895.coprimeOp` under set inclusion. -/
theorem coprimeOp_mono : Monotone coprimeOp := by
  intro A B hAB a ha
  rw [mem_coprimeOp_iff] at ha ⊢
  obtain ⟨p, hp, hpa⟩ := ha
  exact ⟨p, primeFactorsSet_mono hAB hp, hpa⟩

/-- The coprime operator `coprimeOp` is co-infinite on every finite set `S : Finset ℕ+`. -/
theorem coInfiniteOnFinset_coprimeOp : CoInfiniteOnFinset coprimeOp := by
  rw [coInfiniteOnFinset_def]
  intro S
  classical
  have hpf : (primeFactorsSet (S : Set ℕ+)).Finite :=
    primeFactorsSet_finite_of_finite S.finite_toSet
  let pf : Finset ℕ+ := hpf.toFinset
  let prodPf : ℕ := ∏ p ∈ pf, (p : ℕ)
  have hprod_pos : 0 < prodPf := Finset.prod_pos fun p _ ↦ p.2
  let f : ℕ → ℕ+ := fun k ↦ ⟨k * prodPf + 1, Nat.succ_pos _⟩
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ h
    have hcoe : (f k₁ : ℕ) = (f k₂ : ℕ) := congrArg (fun x : ℕ+ ↦ (x : ℕ)) h
    change k₁ * prodPf + 1 = k₂ * prodPf + 1 at hcoe
    have hmul : k₁ * prodPf = k₂ * prodPf := Nat.succ.inj hcoe
    exact Nat.eq_of_mul_eq_mul_right hprod_pos hmul
  refine (Set.infinite_range_of_injective hf_inj).mono ?_
  rintro x ⟨k, rfl⟩ hx
  rw [mem_coprimeOp_iff] at hx
  obtain ⟨p, hp, hpdvd⟩ := hx
  have hp_prime : Nat.Prime (p : ℕ) := (mem_primeFactorsSet_iff.mp hp).1
  have hp_pf : p ∈ pf := hpf.mem_toFinset.mpr hp
  have hp_prod : (p : ℕ) ∣ prodPf := Finset.dvd_prod_of_mem (fun q : ℕ+ ↦ (q : ℕ)) hp_pf
  have hp_mul : (p : ℕ) ∣ k * prodPf := dvd_mul_of_dvd_right hp_prod k
  have hp_one : (p : ℕ) ∣ 1 := (Nat.dvd_add_right hp_mul).mp hpdvd
  exact hp_prime.not_dvd_one hp_one

/-! ### 2. Forbidden-Structure Family, Condition `(I)`, and Homeomorphism -/

/-- `forbFamily coprimeOp` coincides with the family of all pairwise coprime subsets of `ℕ+`. -/
theorem forbFamily_coprimeOp_eq :
    forbFamily coprimeOp = {A : Set ℕ+ | IsPairwiseCoprime A} := by
  ext A
  rw [mem_forbFamily_iff]
  change (∀ x ∈ A, x ∉ coprimeOp (A ∩ Set.Iio x)) ↔ IsPairwiseCoprime A
  rw [isPairwiseCoprime_iff]
  constructor
  · intro h a ha b hb hab
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · by_contra hnc
      obtain ⟨p, hp, hpa, hpb⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
      let p' : ℕ+ := ⟨p, hp.pos⟩
      apply h b hb
      rw [mem_coprimeOp_iff]
      refine ⟨p', ?_, hpb⟩
      rw [mem_primeFactorsSet_iff]
      exact ⟨hp, a, ⟨ha, hlt⟩, hpa⟩
    · by_contra hnc
      rw [Nat.coprime_comm] at hnc
      obtain ⟨p, hp, hpb, hpa⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
      let p' : ℕ+ := ⟨p, hp.pos⟩
      apply h a ha
      rw [mem_coprimeOp_iff]
      refine ⟨p', ?_, hpa⟩
      rw [mem_primeFactorsSet_iff]
      exact ⟨hp, b, ⟨hb, hlt⟩, hpb⟩
  · intro h x hx hmem
    rw [mem_coprimeOp_iff] at hmem
    obtain ⟨p, hp, hpx⟩ := hmem
    rw [mem_primeFactorsSet_iff] at hp
    obtain ⟨hp_prime, y, ⟨hyA, hyx⟩, hpy⟩ := hp
    have hcop : Nat.Coprime (y : ℕ) (x : ℕ) := h y hyA x hx (ne_of_lt hyx)
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨(p : ℕ), hp_prime, hpy, hpx⟩ hcop

/-- The family of pairwise coprime subsets of `ℕ+` satisfies Condition (I) (is a lower set,
closed under taking subsets). -/
theorem isLowerSet_pairwiseCoprime :
    IsLowerSet {A : Set ℕ+ | IsPairwiseCoprime A} := by
  rw [← forbFamily_coprimeOp_eq]
  exact isLowerSet_forbFamily coprimeOp_mono

/-- The family of pairwise coprime subsets of `ℕ+` is perfect in `(Set ℕ+, ρ)`. -/
theorem perfect_pairwiseCoprime :
    Perfect {A : Set ℕ+ | IsPairwiseCoprime A} := by
  rw [← forbFamily_coprimeOp_eq]
  exact perfect_forbFamily coprimeOp_mono coInfiniteOnFinset_coprimeOp

/-- Canonical homeomorphism between `(ℕ+ → Fin 2)` and the family of pairwise coprime subsets
of `ℕ+`. -/
noncomputable def coprimeHomeomorph :
    (ℕ+ → Fin 2) ≃ₜ {A : Set ℕ+ | IsPairwiseCoprime A} :=
  (forbFamilyHomeomorph coprimeOp_empty coprimeOp_mono coInfiniteOnFinset_coprimeOp).trans
    (Homeomorph.setCongr forbFamily_coprimeOp_eq)

/-- Definitional equality for `Papers.arxiv_2306_10895.coprimeHomeomorph`. -/
theorem coprimeHomeomorph_def :
    coprimeHomeomorph =
      (forbFamilyHomeomorph coprimeOp_empty coprimeOp_mono
        coInfiniteOnFinset_coprimeOp).trans
        (Homeomorph.setCongr forbFamily_coprimeOp_eq) :=
  rfl

@[simp]
theorem coprimeHomeomorph_apply (σ : ℕ+ → Fin 2) :
    (coprimeHomeomorph σ : Set ℕ+) = greedyF coprimeOp σ :=
  rfl

@[simp]
theorem coprimeHomeomorph_symm_apply (A : {A : Set ℕ+ | IsPairwiseCoprime A}) :
    coprimeHomeomorph.symm A = greedyG coprimeOp A.1 :=
  rfl

/-- The family of pairwise coprime subsets of `ℕ+` is a Cantor space. -/
theorem isCantorSpace_pairwiseCoprime :
    IsCantorSpace {A : Set ℕ+ | IsPairwiseCoprime A} :=
  IsCantorSpace.of_homeomorph (toNatHomeomorph.symm.trans coprimeHomeomorph)

/-! ### 3. Primes, Binary Sequences, and the Sieve of Eratosthenes -/

/-- The set `𝒫` of prime numbers regarded as a subset of `ℕ+`. -/
def primesPosSet : Set ℕ+ :=
  {p : ℕ+ | Nat.Prime (p : ℕ)}

/-- Definitional equality for `Papers.arxiv_2306_10895.primesPosSet`. -/
theorem primesPosSet_def : primesPosSet = {p : ℕ+ | Nat.Prime (p : ℕ)} :=
  rfl

@[simp]
theorem mem_primesPosSet_iff {p : ℕ+} : p ∈ primesPosSet ↔ Nat.Prime (p : ℕ) :=
  Iff.rfl

/-- There are infinitely many primes in `ℕ+`. -/
theorem infinite_primesPosSet : primesPosSet.Infinite := by
  intro hfin
  have himg : (fun p : ℕ+ ↦ (p : ℕ)) '' primesPosSet = {p : ℕ | Nat.Prime p} := by
    ext p
    simp only [Set.mem_image, mem_primesPosSet_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨q, hq, hqp⟩ ↦ hqp ▸ hq, fun hp ↦ ⟨⟨p, hp.pos⟩, hp, rfl⟩⟩
  exact Nat.infinite_setOfPred_prime (himg ▸ hfin.image _)

/-- The set of all prime numbers is pairwise coprime. -/
theorem isPairwiseCoprime_primesPosSet : IsPairwiseCoprime primesPosSet := by
  rw [isPairwiseCoprime_iff]
  intro p hp q hq hpq
  rw [mem_primesPosSet_iff] at hp hq
  exact (Nat.coprime_primes hp hq).mpr fun h ↦ hpq (PNat.coe_injective h)

/-- The set `{1} ∪ 𝒫` is pairwise coprime. -/
theorem isPairwiseCoprime_insert_one_primesPosSet :
    IsPairwiseCoprime (insert 1 primesPosSet) := by
  rw [isPairwiseCoprime_iff]
  intro a ha b hb hab
  rcases Set.mem_insert_iff.mp ha with rfl | ha' <;>
    rcases Set.mem_insert_iff.mp hb with rfl | hb'
  · exact (hab rfl).elim
  · simp
  · simp
  · exact (isPairwiseCoprime_iff primesPosSet).mp isPairwiseCoprime_primesPosSet a ha' b hb' hab

/-- The binary sequence `0 ‖ 1_∞` taking `1` to `0` and all `n ≥ 2` to `1`. -/
def zeroConsOnes : ℕ+ → Fin 2 :=
  fun n ↦ if n = 1 then 0 else 1

/-- Definitional formula for `Papers.arxiv_2306_10895.zeroConsOnes`. -/
theorem zeroConsOnes_def (n : ℕ+) : zeroConsOnes n = if n = 1 then 0 else 1 :=
  rfl

@[simp]
theorem zeroConsOnes_one : zeroConsOnes 1 = 0 :=
  rfl

@[simp]
theorem zeroConsOnes_of_ne_one {n : ℕ+} (hn : n ≠ 1) : zeroConsOnes n = 1 :=
  ite_eq_right hn

@[simp]
theorem zeroConsOnes_eq_one_iff (n : ℕ+) : zeroConsOnes n = 1 ↔ n ≠ 1 := by
  rw [zeroConsOnes_def]
  by_cases hn : n = 1 <;> simp [hn]

@[simp]
theorem zeroConsOnes_eq_zero_iff (n : ℕ+) : zeroConsOnes n = 0 ↔ n = 1 := by
  rw [zeroConsOnes_def]
  by_cases hn : n = 1 <;> simp [hn]

/-- The constant all-ones binary sequence `1_∞ : ℕ+ → Fin 2`. -/
def allOnes : ℕ+ → Fin 2 :=
  fun _ ↦ 1

/-- Definitional equality for `Papers.arxiv_2306_10895.allOnes`. -/
theorem allOnes_def : allOnes = fun _ ↦ 1 :=
  rfl

@[simp]
theorem allOnes_apply (n : ℕ+) : allOnes n = 1 :=
  rfl

private theorem mem_coprimeOp_primes_Iio {A : Set ℕ+} (hsub : primesPosSet ⊆ A) {a : ℕ+}
    (ha1 : a ≠ 1) (ha_not_prime : ¬Nat.Prime (a : ℕ)) :
    a ∈ coprimeOp (A ∩ Set.Iio a) := by
  have h1a : (1 : ℕ+) < a := lt_of_le_of_ne a.2 ha1.symm
  have ha2 : 2 ≤ (a : ℕ) := h1a
  let p : ℕ := (a : ℕ).minFac
  have hp_prime : Nat.Prime p := Nat.minFac_prime (ne_of_gt h1a)
  have hp_dvd : p ∣ (a : ℕ) := Nat.minFac_dvd (a : ℕ)
  have hp_lt : p < (a : ℕ) := (Nat.not_prime_iff_minFac_lt ha2).mp ha_not_prime
  let p' : ℕ+ := ⟨p, hp_prime.pos⟩
  rw [mem_coprimeOp_iff]
  refine ⟨p', ?_, hp_dvd⟩
  rw [mem_primeFactorsSet_iff]
  exact ⟨hp_prime, p', ⟨hsub hp_prime, hp_lt⟩, dvd_rfl⟩

private theorem nonStarSet_coprimeOp_primesPosSet :
    nonStarSet coprimeOp primesPosSet = insert 1 primesPosSet := by
  ext a
  rw [mem_nonStarSet_iff, mem_iUnion_prefixOp_iff_of_empty coprimeOp_empty]
  rcases eq_or_ne a 1 with rfl | ha1
  · simp only [Set.mem_insert_iff, true_or, iff_true]
    right
    rintro ⟨_, hcop⟩
    rw [mem_coprimeOp_iff] at hcop
    obtain ⟨p, hp, hp1⟩ := hcop
    exact (mem_primeFactorsSet_iff.mp hp).1.not_dvd_one hp1
  · by_cases hp : Nat.Prime (a : ℕ)
    · have haP : a ∈ primesPosSet := hp
      simp [haP]
    · have hnotP : a ∉ primesPosSet := hp
      have hcop : a ∈ coprimeOp (primesPosSet ∩ Set.Iio a) :=
        mem_coprimeOp_primes_Iio Subset.rfl ha1 hp
      simp [ha1, hnotP, hcop]

private theorem nonStarSet_coprimeOp_insert_one_primesPosSet :
    nonStarSet coprimeOp (insert 1 primesPosSet) = insert 1 primesPosSet := by
  ext a
  rw [mem_nonStarSet_iff, mem_iUnion_prefixOp_iff_of_empty coprimeOp_empty]
  by_cases ha : a ∈ insert (1 : ℕ+) primesPosSet
  · exact iff_of_true (Or.inl ha) ha
  · refine iff_of_false (fun h ↦ ?_) ha
    rcases h with ha' | hnot
    · exact ha ha'
    · have ha1 : a ≠ 1 := fun h1 ↦ ha (h1 ▸ Set.mem_insert 1 primesPosSet)
      have ha_np : ¬Nat.Prime (a : ℕ) := fun hp ↦ ha (Set.mem_insert_of_mem 1 hp)
      exact hnot ⟨ha, mem_coprimeOp_primes_Iio (Set.subset_insert 1 _) ha1 ha_np⟩

/-- Under `coprimeOp`, the inverse mapping `𝒢` sends the set of primes `𝒫` to `0 ‖ 1_∞`. -/
theorem greedyG_coprimeOp_primesPosSet :
    greedyG coprimeOp primesPosSet = zeroConsOnes := by
  have hinf : (nonStarSet coprimeOp primesPosSet).Infinite := by
    rw [nonStarSet_coprimeOp_primesPosSet]
    exact infinite_primesPosSet.mono (Set.subset_insert 1 _)
  have h1_mem : (1 : ℕ+) ∈ nonStarSet coprimeOp primesPosSet := by
    rw [nonStarSet_coprimeOp_primesPosSet]
    exact Set.mem_insert 1 _
  obtain ⟨k, hk⟩ := (mem_iff_exists_nthPos hinf).mp h1_mem
  have hk_le : k ≤ 1 := hk ▸ le_nthPos hinf k
  have hk1 : k = 1 := le_antisymm hk_le k.2
  have hnth1 : nthPos (nonStarSet coprimeOp primesPosSet) 1 = 1 := hk1 ▸ hk
  funext n
  rcases eq_or_ne n 1 with rfl | hn1
  · rw [zeroConsOnes_one, greedyG_eq_zero_iff, hnth1, mem_primesPosSet_iff]
    exact Nat.not_prime_one
  · rw [zeroConsOnes_of_ne_one hn1, greedyG_eq_one_iff]
    have h1n : (1 : ℕ+) < n := lt_of_le_of_ne n.2 hn1.symm
    have hlt : 1 < nthPos (nonStarSet coprimeOp primesPosSet) n :=
      hnth1 ▸ (strictMono_nthPos hinf h1n)
    have hmem : nthPos (nonStarSet coprimeOp primesPosSet) n ∈ insert 1 primesPosSet := by
      rw [← nonStarSet_coprimeOp_primesPosSet]
      exact nthPos_mem hinf n
    exact (Set.mem_insert_iff.mp hmem).resolve_left (ne_of_gt hlt)

/-- Under `coprimeOp`, the inverse mapping `𝒢` sends `{1} ∪ 𝒫` to `1_∞`. -/
theorem greedyG_coprimeOp_insert_one_primesPosSet :
    greedyG coprimeOp (insert 1 primesPosSet) = allOnes := by
  have hinf : (nonStarSet coprimeOp (insert 1 primesPosSet)).Infinite := by
    rw [nonStarSet_coprimeOp_insert_one_primesPosSet]
    exact infinite_primesPosSet.mono (Set.subset_insert 1 _)
  funext n
  rw [allOnes_apply, greedyG_eq_one_iff]
  exact (Set.ext_iff.mp nonStarSet_coprimeOp_insert_one_primesPosSet _).mp (nthPos_mem hinf n)

/-- Sieve of Eratosthenes: `ℱ(0 ‖ 1_∞) = 𝒫`. -/
theorem greedyF_coprimeOp_zeroConsOnes :
    greedyF coprimeOp zeroConsOnes = primesPosSet := by
  have hmem : primesPosSet ∈ forbFamily coprimeOp := by
    rw [forbFamily_coprimeOp_eq]
    exact isPairwiseCoprime_primesPosSet
  rw [← greedyG_coprimeOp_primesPosSet]
  exact greedyF_greedyG coprimeOp_empty coprimeOp_mono coInfiniteOnFinset_coprimeOp hmem

/-- Sieve of Eratosthenes with `1` included: `ℱ(1_∞) = {1} ∪ 𝒫`. -/
theorem greedyF_coprimeOp_allOnes :
    greedyF coprimeOp allOnes = insert 1 primesPosSet := by
  have hmem : insert 1 primesPosSet ∈ forbFamily coprimeOp := by
    rw [forbFamily_coprimeOp_eq]
    exact isPairwiseCoprime_insert_one_primesPosSet
  rw [← greedyG_coprimeOp_insert_one_primesPosSet]
  exact greedyF_greedyG coprimeOp_empty coprimeOp_mono coInfiniteOnFinset_coprimeOp hmem

end Papers.arxiv_2306_10895

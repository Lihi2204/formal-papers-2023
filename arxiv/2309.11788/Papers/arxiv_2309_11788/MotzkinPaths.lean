module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Selig, Haoyue Zhu, "New
   combinatorial perspectives on MVP parking functions and their outcome map", arXiv:2309.11788,
   https://arxiv.org/abs/2309.11788. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ParkingFunction.Basic
public import PaperLib.Combinatorics.ParkingFunction.Excess
public import PaperLib.Combinatorics.ParkingFunction.MvpOutcome
public import PaperLib.Combinatorics.LatticePath.Motzkin
public import PaperLib.Combinatorics.LatticePath.ExcursionArea
public import PaperLib.Combinatorics.Enumerative.Motzkin
public import Papers.arxiv_2309_11788.Defs
public import Papers.arxiv_2309_11788.NonCrossing
public import Papers.arxiv_2309_11788.NonCrossingBijection

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Motzkin Parking Functions and Motzkin Paths

This module formalizes Section 3.1 of Selig and Zhu on Motzkin parking functions and their
bijective correspondence with Motzkin paths:

* the step-sequence map `motzkinStepOfPref` (`Φ`) sending a preference vector to `.up`/`.level`/
  `.down` steps according to slot preference multiplicities `≥ 2`, `= 1`, `= 0`, together with the
  prefix-sum characterization `isMotzkinStepSeq_iff` of valid `0 → 0` Motzkin step sequences;
* the predicate `IsMotzkinParkingFunction` and finset `motzkinParkingFunctions n`;
* the characterization `isMotzkinParkingFunction_iff_isMotzkinStepSeq` (Theorem 3.2) and the path
  map `phiPath`, plus the `n = 8` witness `example_pf_motz` (Example 3.3);
* the car-permutation equivalence `motzkinPFSetoid`, its explicit bijection `phiQuotEquivMotzkin`
  with Motzkin paths via the nondecreasing inverse algorithm `prefOfMotzkinPath`, and Motzkin
  enumeration `card_quotient_motzkinPFSetoid` (Theorem 3.4);
* the decreasing-fibre specialization (Theorem 3.5 / Harris et al. Theorem 4.2): compatibility of
  `motzkinStepOfPref` with `subToPF (Combinatorics.decPerm n)` and `nonCrossingEquivMotzkinPath`,
  containment of `mvpFibre (decPerm n)` in `motzkinParkingFunctions n`, the unique representative in
  each `motzkinPFSetoid` class, and the step-preserving bijection `mvpFibreDecEquivMotzkin`.

## Source correspondence

* Thomas Selig and Haoyue Zhu, *New combinatorial perspectives on MVP parking functions and their
  outcome map*, `arXiv:2309.11788` (`MVP_article.tex`):
  Section 3.1 (`\label{subsec:Motz_general}`, `\eqref{eq:PF_Motz}`, Definition 3.1).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_11788

/-! ### Step sequence map `Φ` and valid Motzkin step sequences -/

/-- The Motzkin step assigned to spot `j` under a preference vector `p`: `.up` if at least `2`
cars prefer `j`, `.level` if exactly `1` car prefers `j`, and `.down` if `0` cars prefer `j`. -/
def motzkinStepOfPref {n : ℕ} (p : Fin n → Fin n) (j : Fin n) : Combinatorics.MotzkinStep :=
  if 2 ≤ Combinatorics.prefCount p j then .up
  else if Combinatorics.prefCount p j = 1 then .level
  else .down

/-- Definitional unfolding of `motzkinStepOfPref`. -/
theorem motzkinStepOfPref_def {n : ℕ} (p : Fin n → Fin n) (j : Fin n) :
    motzkinStepOfPref p j =
      (if 2 ≤ Combinatorics.prefCount p j then .up
      else if Combinatorics.prefCount p j = 1 then .level
      else .down) := by
  rfl

/-- Evaluation of `motzkinStepOfPref` when at least `2` cars prefer spot `j`. -/
@[simp]
theorem motzkinStepOfPref_of_ge_two {n : ℕ} {p : Fin n → Fin n} {j : Fin n}
    (h : 2 ≤ Combinatorics.prefCount p j) :
    motzkinStepOfPref p j = .up := by
  rw [motzkinStepOfPref_def, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]

/-- Evaluation of `motzkinStepOfPref` when exactly `1` car prefers spot `j`. -/
@[simp]
theorem motzkinStepOfPref_of_eq_one {n : ℕ} {p : Fin n → Fin n} {j : Fin n}
    (h : Combinatorics.prefCount p j = 1) :
    motzkinStepOfPref p j = .level := by
  rw [motzkinStepOfPref_def, ite_eq_right_iff.mpr (fun h2 ↦ by omega),
    ite_eq_left_iff.mpr (fun hn ↦ absurd h hn)]

/-- Evaluation of `motzkinStepOfPref` when no car prefers spot `j`. -/
@[simp]
theorem motzkinStepOfPref_of_eq_zero {n : ℕ} {p : Fin n → Fin n} {j : Fin n}
    (h : Combinatorics.prefCount p j = 0) :
    motzkinStepOfPref p j = .down := by
  rw [motzkinStepOfPref_def, ite_eq_right_iff.mpr (fun h2 ↦ by omega),
    ite_eq_right_iff.mpr (fun h1 ↦ by omega)]

/-- Characterization of `motzkinStepOfPref p j = .up`. -/
@[simp]
theorem motzkinStepOfPref_eq_up_iff {n : ℕ} {p : Fin n → Fin n} {j : Fin n} :
    motzkinStepOfPref p j = .up ↔ 2 ≤ Combinatorics.prefCount p j := by
  rw [motzkinStepOfPref_def]
  split_ifs with h1 h2 <;> simp <;> omega

/-- Characterization of `motzkinStepOfPref p j = .level`. -/
@[simp]
theorem motzkinStepOfPref_eq_level_iff {n : ℕ} {p : Fin n → Fin n} {j : Fin n} :
    motzkinStepOfPref p j = .level ↔ Combinatorics.prefCount p j = 1 := by
  rw [motzkinStepOfPref_def]
  split_ifs with h1 h2 <;> simp <;> omega

/-- Characterization of `motzkinStepOfPref p j = .down`. -/
@[simp]
theorem motzkinStepOfPref_eq_down_iff {n : ℕ} {p : Fin n → Fin n} {j : Fin n} :
    motzkinStepOfPref p j = .down ↔ Combinatorics.prefCount p j = 0 := by
  rw [motzkinStepOfPref_def]
  split_ifs with h1 h2 <;> simp <;> omega

/-- Permuting the car indices leaves `motzkinStepOfPref` unchanged. -/
@[simp]
theorem motzkinStepOfPref_comp_perm {n : ℕ} (p : Fin n → Fin n) (σ : Equiv.Perm (Fin n)) :
    motzkinStepOfPref (p ∘ σ) = motzkinStepOfPref p := by
  funext j
  simp only [motzkinStepOfPref_def, Combinatorics.prefCount_comp_perm]

private def toHorizonStepSeq {n : ℕ} (f : Fin n → Combinatorics.MotzkinStep)
    (h1 : ∀ j : Fin n,
      0 ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < j), (f k).delta)
    (h2 : ∑ k : Fin n, (f k).delta = 0) :
    Combinatorics.MotzkinStepSeq n :=
  ⟨fun k ↦ (f k).delta, fun k ↦ (f k).delta_mem_values, h2, fun m hm ↦ by
    by_cases hm_lt : m < n
    · simpa [Fin.lt_def] using h1 ⟨m, hm_lt⟩
    · have hm_eq : m = n := Nat.le_antisymm hm (Nat.le_of_not_lt hm_lt)
      subst m
      have hfilt : (Finset.univ.filter fun i : Fin n ↦ i.1 < n) = Finset.univ := by
        ext i; simp
      rw [hfilt, h2]⟩

/-- Predicate asserting that `f : Fin n → Combinatorics.MotzkinStep` is the step sequence of a
Motzkin path of length `n` starting and ending at height `0`. -/
def IsMotzkinStepSeq {n : ℕ} (f : Fin n → Combinatorics.MotzkinStep) : Prop :=
  ∃ ω : Combinatorics.MotzkinPath n 0 0, ω.step = f

/-- Definitional unfolding of `IsMotzkinStepSeq`. -/
theorem isMotzkinStepSeq_def {n : ℕ} (f : Fin n → Combinatorics.MotzkinStep) :
    IsMotzkinStepSeq f = (∃ ω : Combinatorics.MotzkinPath n 0 0, ω.step = f) := by
  rfl

/-- The step sequence of any `Combinatorics.MotzkinPath n 0 0` satisfies `IsMotzkinStepSeq`. -/
@[simp]
theorem isMotzkinStepSeq_step {n : ℕ} (ω : Combinatorics.MotzkinPath n 0 0) :
    IsMotzkinStepSeq ω.step :=
  ⟨ω, rfl⟩

/-- Prefix-sum characterization of `IsMotzkinStepSeq`: all partial sums of
`Combinatorics.MotzkinStep.delta ∘ f` over `k < j` are non-negative and the total sum over
`Fin n` is `0`. -/
theorem isMotzkinStepSeq_iff {n : ℕ} {f : Fin n → Combinatorics.MotzkinStep} :
    IsMotzkinStepSeq f ↔
      (∀ j : Fin n,
        0 ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < j), (f k).delta) ∧
      ∑ k : Fin n, (f k).delta = 0 := by
  constructor
  · rintro ⟨ω, rfl⟩
    refine ⟨fun j ↦ ?_, by simpa using ω.sum_delta_eq_sub⟩
    have h := ω.height_eq_add_sum_delta j.castSucc
    simp only [CharP.cast_eq_zero, zero_add, Fin.val_castSucc] at h
    have hfilt :
        Finset.univ.filter (fun k : Fin n ↦ k < j) =
          Finset.univ.filter (fun k : Fin n ↦ k.1 < j.1) := rfl
    rw [hfilt, ← h]
    exact Nat.cast_nonneg _
  · rintro ⟨h1, h2⟩
    refine ⟨Combinatorics.MotzkinPath.ofStepSeq (toHorizonStepSeq f h1 h2), funext fun i ↦ ?_⟩
    exact Combinatorics.MotzkinStep.delta_injective
      (Combinatorics.MotzkinPath.delta_step_ofStepSeq _ i)

/-! ### Definition 3.1: Motzkin parking functions -/

/-- A preference vector `p : Fin n → Fin n` is a *Motzkin parking function* if it is a parking
function and every spot `j : Fin n` is preferred by at most `2` cars. -/
def IsMotzkinParkingFunction {n : ℕ} (p : Fin n → Fin n) : Prop :=
  Combinatorics.IsParkingFunction p ∧ ∀ j : Fin n, Combinatorics.prefCount p j ≤ 2

/-- Definitional unfolding of `IsMotzkinParkingFunction`. -/
theorem isMotzkinParkingFunction_def {n : ℕ} (p : Fin n → Fin n) :
    IsMotzkinParkingFunction p =
      (Combinatorics.IsParkingFunction p ∧ ∀ j : Fin n, Combinatorics.prefCount p j ≤ 2) := by
  rfl

/-- Characterization of `IsMotzkinParkingFunction`. -/
@[simp]
theorem isMotzkinParkingFunction_iff {n : ℕ} {p : Fin n → Fin n} :
    IsMotzkinParkingFunction p ↔
      Combinatorics.IsParkingFunction p ∧ ∀ j : Fin n, Combinatorics.prefCount p j ≤ 2 := by
  rfl

instance instDecidablePredIsMotzkinParkingFunction {n : ℕ} :
    DecidablePred (@IsMotzkinParkingFunction n) := fun p ↦
  @decidable_of_iff _ _ isMotzkinParkingFunction_iff.symm
    (@instDecidableAnd _ _ (Combinatorics.instDecidableIsParkingFunction p) inferInstance)

/-- Motzkin parking functions are invariant under permuting the car indices. -/
theorem isMotzkinParkingFunction_comp_perm {n : ℕ} (p : Fin n → Fin n)
    (σ : Equiv.Perm (Fin n)) :
    IsMotzkinParkingFunction (p ∘ σ) ↔ IsMotzkinParkingFunction p := by
  simp only [isMotzkinParkingFunction_iff, Combinatorics.isParkingFunction_comp_equiv,
    Combinatorics.prefCount_comp_perm]

/-- The finset `MotzPF_n` of all Motzkin parking functions of length `n`. -/
def motzkinParkingFunctions (n : ℕ) : Finset (Fin n → Fin n) :=
  (Combinatorics.parkingFunctions n).filter IsMotzkinParkingFunction

/-- Definitional unfolding of `motzkinParkingFunctions`. -/
theorem motzkinParkingFunctions_def (n : ℕ) :
    motzkinParkingFunctions n =
      (Combinatorics.parkingFunctions n).filter IsMotzkinParkingFunction := by
  rfl

/-- Membership characterization for `motzkinParkingFunctions`. -/
@[simp]
theorem mem_motzkinParkingFunctions {n : ℕ} {p : Fin n → Fin n} :
    p ∈ motzkinParkingFunctions n ↔ IsMotzkinParkingFunction p := by
  simp only [motzkinParkingFunctions, Finset.mem_filter, Combinatorics.mem_parkingFunctions]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- Every Motzkin parking function is a parking function. -/
theorem motzkinParkingFunctions_subset_parkingFunctions (n : ℕ) :
    motzkinParkingFunctions n ⊆ Combinatorics.parkingFunctions n :=
  Finset.filter_subset _ _

/-! ### Theorem 3.2: Characterization via Motzkin paths and `Example 3.3` -/

private theorem one_add_delta_le_prefCount {n : ℕ} (p : Fin n → Fin n) (k : Fin n) :
    1 + (motzkinStepOfPref p k).delta ≤ (Combinatorics.prefCount p k : ℤ) := by
  rw [motzkinStepOfPref_def]
  split_ifs with h1 h2
  · rw [Combinatorics.MotzkinStep.delta_up]; omega
  · rw [Combinatorics.MotzkinStep.delta_level, h2]; omega
  · rw [Combinatorics.MotzkinStep.delta_down]; omega

private theorem one_add_delta_eq_prefCount_iff {n : ℕ} (p : Fin n → Fin n) (k : Fin n) :
    1 + (motzkinStepOfPref p k).delta = (Combinatorics.prefCount p k : ℤ) ↔
      Combinatorics.prefCount p k ≤ 2 := by
  rw [motzkinStepOfPref_def]
  split_ifs with h1 h2
  · rw [Combinatorics.MotzkinStep.delta_up]; omega
  · rw [Combinatorics.MotzkinStep.delta_level, h2]; omega
  · rw [Combinatorics.MotzkinStep.delta_down]; omega

/-- **Theorem 3.2**: an arbitrary parking preference `p : Fin n → Fin n` is a Motzkin parking
function if and only if `motzkinStepOfPref p` is a valid Motzkin step sequence. -/
theorem isMotzkinParkingFunction_iff_isMotzkinStepSeq {n : ℕ} (p : Fin n → Fin n) :
    IsMotzkinParkingFunction p ↔ IsMotzkinStepSeq (motzkinStepOfPref p) := by
  rw [isMotzkinParkingFunction_iff, isMotzkinStepSeq_iff]
  constructor
  · rintro ⟨hp, hle⟩
    have heq : ∀ k : Fin n,
        (Combinatorics.prefCount p k : ℤ) = 1 + (motzkinStepOfPref p k).delta :=
      fun k ↦ ((one_add_delta_eq_prefCount_iff p k).mpr (hle k)).symm
    refine ⟨fun j ↦ ?_, ?_⟩
    · have hex : Combinatorics.excess p j ≤ 0 :=
        (Combinatorics.isParkingFunction_iff_excess_le_zero p).mp hp j
      rw [Combinatorics.excess_eq_sub_sum_prefCount_lt] at hex
      have hsum :
          ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < j),
            (Combinatorics.prefCount p k : ℤ) =
          (j : ℤ) + ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < j),
            (motzkinStepOfPref p k).delta := by
        calc
          ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < j),
              (Combinatorics.prefCount p k : ℤ)
              = ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < j),
                  (1 + (motzkinStepOfPref p k).delta) := by
                refine Finset.sum_congr rfl fun k _ ↦ heq k
          _ = (∑ _k ∈ Finset.univ.filter (fun k : Fin n ↦ k < j), (1 : ℤ)) +
                ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < j),
                  (motzkinStepOfPref p k).delta := Finset.sum_add_distrib
          _ = (j : ℤ) + ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < j),
                (motzkinStepOfPref p k).delta := by
            congr 1
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            norm_cast
            have hcard :
                (Finset.univ.filter (fun k : Fin n ↦ k < j)).card =
                  (Finset.range j.1).card := by
              refine Finset.card_bij (fun k _ ↦ k.1)
                (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
                (fun _ _ _ _ h ↦ Fin.ext h)
                fun m hm ↦ ⟨⟨m, (Finset.mem_range.mp hm).trans j.2⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩
            rwa [Finset.card_range] at hcard
      linarith
    · have htot : (∑ k : Fin n, (Combinatorics.prefCount p k : ℤ)) = n := by
        exact_mod_cast Combinatorics.sum_prefCount p
      have hsum :
          ∑ k : Fin n, (Combinatorics.prefCount p k : ℤ) =
            (n : ℤ) + ∑ k : Fin n, (motzkinStepOfPref p k).delta := by
        calc
          ∑ k : Fin n, (Combinatorics.prefCount p k : ℤ)
              = ∑ k : Fin n, (1 + (motzkinStepOfPref p k).delta) := by
                refine Finset.sum_congr rfl fun k _ ↦ heq k
          _ = (∑ _k : Fin n, (1 : ℤ)) + ∑ k : Fin n, (motzkinStepOfPref p k).delta :=
                Finset.sum_add_distrib
          _ = (n : ℤ) + ∑ k : Fin n, (motzkinStepOfPref p k).delta := by
                simp
      linarith
  · rintro ⟨hnonneg, hzero⟩
    have hdiff_zero :
        ∑ k : Fin n, ((Combinatorics.prefCount p k : ℤ) -
          (1 + (motzkinStepOfPref p k).delta)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have htot : (∑ k : Fin n, (Combinatorics.prefCount p k : ℤ)) = n := by
        exact_mod_cast Combinatorics.sum_prefCount p
      simp [htot, hzero]
    have hdiff_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        0 ≤ (Combinatorics.prefCount p k : ℤ) - (1 + (motzkinStepOfPref p k).delta) :=
      fun k _ ↦ sub_nonneg.mpr (one_add_delta_le_prefCount p k)
    have hterm := Finset.sum_eq_zero_iff_of_nonneg hdiff_nonneg |>.mp hdiff_zero
    have hle : ∀ k : Fin n, Combinatorics.prefCount p k ≤ 2 := fun k ↦ by
      have hk := hterm k (Finset.mem_univ k)
      rw [sub_eq_zero] at hk
      exact (one_add_delta_eq_prefCount_iff p k).mp hk.symm
    refine ⟨(Combinatorics.isParkingFunction_iff_excess_le_zero p).mpr fun j ↦ ?_, hle⟩
    rw [Combinatorics.excess_eq_sub_sum_prefCount_lt]
    have hle_sum :
        (j : ℤ) + ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < j),
          (motzkinStepOfPref p k).delta ≤
        ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < j),
          (Combinatorics.prefCount p k : ℤ) := by
      calc
        (j : ℤ) + ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < j),
            (motzkinStepOfPref p k).delta
            = (∑ _k ∈ Finset.univ.filter (fun k : Fin n ↦ k < j), (1 : ℤ)) +
                ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < j),
                  (motzkinStepOfPref p k).delta := by
              congr 1
              rw [Finset.sum_const, nsmul_eq_mul, mul_one]
              norm_cast
              have hcard :
                  (Finset.univ.filter (fun k : Fin n ↦ k < j)).card =
                    (Finset.range j.1).card := by
                refine Finset.card_bij (fun k _ ↦ k.1)
                  (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
                  (fun _ _ _ _ h ↦ Fin.ext h)
                  fun m hm ↦ ⟨⟨m, (Finset.mem_range.mp hm).trans j.2⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩
              rw [Finset.card_range] at hcard
              rw [hcard]
        _ = ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < j),
              (1 + (motzkinStepOfPref p k).delta) := Finset.sum_add_distrib.symm
        _ ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ k < j),
              (Combinatorics.prefCount p k : ℤ) := by
            refine Finset.sum_le_sum fun k _ ↦ one_add_delta_le_prefCount p k
    have hj := hnonneg j
    linarith

/-- The Motzkin path `Φ(p)` associated with a Motzkin parking function `p`. -/
def phiPath {n : ℕ} (p : motzkinParkingFunctions n) : Combinatorics.MotzkinPath n 0 0 :=
  let hseq := isMotzkinStepSeq_iff.mp
    ((isMotzkinParkingFunction_iff_isMotzkinStepSeq p.1).mp
      (mem_motzkinParkingFunctions.mp p.2))
  Combinatorics.MotzkinPath.ofStepSeq (toHorizonStepSeq (motzkinStepOfPref p.1) hseq.1 hseq.2)

/-- The step sequence of `phiPath p` equals `motzkinStepOfPref p.1`. -/
@[simp]
theorem phiPath_step {n : ℕ} (p : motzkinParkingFunctions n) :
    (phiPath p).step = motzkinStepOfPref p.1 :=
  funext fun i ↦ Combinatorics.MotzkinStep.delta_injective
    (Combinatorics.MotzkinPath.delta_step_ofStepSeq _ i)

/-- Equality characterization for `phiPath`. -/
theorem phiPath_eq_iff {n : ℕ} {p : motzkinParkingFunctions n}
    {ω : Combinatorics.MotzkinPath n 0 0} :
    phiPath p = ω ↔ ω.step = motzkinStepOfPref p.1 := by
  constructor
  · rintro rfl
    rw [phiPath_step]
  · intro h
    exact Combinatorics.MotzkinPath.step_injective ((phiPath_step p).trans h.symm)

/-- **Example 3.3**: `p = ![1, 1, 0, 3, 2, 5, 3, 5]` (1-indexed `(2, 2, 1, 4, 3, 6, 4, 6)`) is a
Motzkin parking function of length `8` with step sequence `HUHUDUDD`. -/
theorem example_pf_motz :
    let p : Fin 8 → Fin 8 := ![1, 1, 0, 3, 2, 5, 3, 5]
    IsMotzkinParkingFunction p ∧
    motzkinStepOfPref p = ![.level, .up, .level, .up, .down, .up, .down, .down] := by
  intro p
  refine ⟨by decide, ?_⟩
  funext j
  fin_cases j <;> decide

/-! ### Permutation equivalence and Theorem 3.4 -/

private theorem exists_perm_of_prefCount_eq {n : ℕ} {p q : Fin n → Fin n}
    (hpq : ∀ j : Fin n, Combinatorics.prefCount p j = Combinatorics.prefCount q j) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, p i = q (σ i) := by
  have heq : ∀ j : Fin n,
      Nonempty ({i : Fin n // p i = j} ≃ {i : Fin n // q i = j}) := fun j ↦ by
    refine Fintype.card_eq.mp ?_
    simpa only [Fintype.card_subtype, ← Combinatorics.prefCount_def] using hpq j
  let f : ∀ j : Fin n, {i : Fin n // p i = j} ≃ {i : Fin n // q i = j} := fun j ↦ (heq j).some
  let τ : Fin n ≃ Fin n :=
    ((Equiv.sigmaFiberEquiv p).symm.trans (Equiv.sigmaCongrRight f)).trans
      (Equiv.sigmaFiberEquiv q)
  refine ⟨τ, fun i ↦ ?_⟩
  exact (f (p i) ⟨i, rfl⟩).2.symm

/-- Equivalence relation `~` on `motzkinParkingFunctions n` identifying preference vectors that
differ by permuting the car indices. -/
def motzkinPFSetoid (n : ℕ) : Setoid (motzkinParkingFunctions n) where
  r p p' := ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, p'.1 i = p.1 (σ i)
  iseqv :=
    { refl := fun _ ↦ ⟨1, fun _ ↦ rfl⟩
      symm := by
        rintro p p' ⟨σ, h⟩
        refine ⟨σ.symm, fun i ↦ ?_⟩
        rw [h (σ.symm i), σ.apply_symm_apply]
      trans := by
        rintro p p' p'' ⟨σ₁, h₁⟩ ⟨σ₂, h₂⟩
        refine ⟨σ₁ * σ₂, fun i ↦ ?_⟩
        rw [h₂ i, h₁ (σ₂ i)]
        rfl }

/-- Definitional characterization of `(motzkinPFSetoid n).r`. -/
@[simp]
theorem motzkinPFSetoid_iff {n : ℕ} {p p' : motzkinParkingFunctions n} :
    (motzkinPFSetoid n).r p p' ↔ ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, p'.1 i = p.1 (σ i) := by
  rfl

/-- Two Motzkin parking functions are equivalent under `motzkinPFSetoid n` iff they have the same
preference multiplicities at every spot. -/
theorem motzkinPFSetoid_iff_prefCount {n : ℕ} {p p' : motzkinParkingFunctions n} :
    (motzkinPFSetoid n).r p p' ↔
      ∀ j : Fin n, Combinatorics.prefCount p'.1 j = Combinatorics.prefCount p.1 j := by
  constructor
  · rintro ⟨σ, h⟩ j
    have hcomp : p'.1 = p.1 ∘ σ := funext h
    rw [hcomp, Combinatorics.prefCount_comp_perm]
  · exact exists_perm_of_prefCount_eq

instance instDecidableRelMotzkinPFSetoid (n : ℕ) :
    DecidableRel (motzkinPFSetoid n).r := fun p p' ↦
  decidable_of_iff
    (∀ j : Fin n, Combinatorics.prefCount p'.1 j = Combinatorics.prefCount p.1 j)
    motzkinPFSetoid_iff_prefCount.symm

/-- Two Motzkin parking functions determine the same Motzkin path under `phiPath` iff they are
permutation-equivalent. -/
theorem phiPath_eq_phiPath_iff {n : ℕ} {p p' : motzkinParkingFunctions n} :
    phiPath p = phiPath p' ↔ (motzkinPFSetoid n).r p p' := by
  rw [phiPath_eq_iff, phiPath_step, motzkinPFSetoid_iff_prefCount]
  constructor
  · intro h j
    have hj := congrFun h j
    have hp := (mem_motzkinParkingFunctions.mp p.2).2 j
    have hp' := (mem_motzkinParkingFunctions.mp p'.2).2 j
    cases hstep : motzkinStepOfPref p.1 j with
    | up =>
      have h1 := motzkinStepOfPref_eq_up_iff.mp hstep
      have h2 := motzkinStepOfPref_eq_up_iff.mp (hj.trans hstep)
      omega
    | level =>
      have h1 := motzkinStepOfPref_eq_level_iff.mp hstep
      have h2 := motzkinStepOfPref_eq_level_iff.mp (hj.trans hstep)
      omega
    | down =>
      have h1 := motzkinStepOfPref_eq_down_iff.mp hstep
      have h2 := motzkinStepOfPref_eq_down_iff.mp (hj.trans hstep)
      omega
  · intro h
    funext j
    simp only [motzkinStepOfPref_def, h j]

private def stepEmit {n : ℕ} (k : Fin n) : Combinatorics.MotzkinStep → List (Fin n)
  | .up => [k, k]
  | .level => [k]
  | .down => []

private def stepPrefList {n : ℕ} (f : Fin n → Combinatorics.MotzkinStep) : List (Fin n) :=
  (List.finRange n).flatMap fun k ↦ stepEmit k (f k)

private theorem list_sum_map_finRange {M : Type*} [AddCommMonoid M] :
    ∀ {n : ℕ} (g : Fin n → M), ((List.finRange n).map g).sum = ∑ k : Fin n, g k
  | 0, _ => by simp
  | n + 1, g => by
    rw [List.finRange_succ, List.map_cons, List.sum_cons, Fin.sum_univ_succ,
      List.map_map, Function.comp_def, list_sum_map_finRange]

private theorem stepPrefList_length {n : ℕ} {f : Fin n → Combinatorics.MotzkinStep}
    (hsum : ∑ k : Fin n, (f k).delta = 0) :
    (stepPrefList f).length = n := by
  have hlen : ((stepPrefList f).length : ℤ) = (n : ℤ) := by
    rw [stepPrefList, List.length_flatMap, Nat.cast_list_sum, List.map_map]
    have hmap :
        (List.finRange n).map (fun x ↦ ((stepEmit x (f x)).length : ℤ)) =
          (List.finRange n).map (fun x ↦ 1 + (f x).delta) := by
      refine List.map_congr_left fun k _ ↦ ?_
      cases f k <;> simp [stepEmit]
    simp only [Function.comp_def]
    change ((List.finRange n).map (fun x ↦ ((stepEmit x (f x)).length : ℤ))).sum = n
    rw [hmap, list_sum_map_finRange, Finset.sum_add_distrib]
    simp [hsum]
  exact_mod_cast hlen

private theorem count_stepPrefList {n : ℕ} (f : Fin n → Combinatorics.MotzkinStep) (j : Fin n) :
    (stepPrefList f).count j = (stepEmit j (f j)).length := by
  rw [stepPrefList, List.count_flatMap]
  change ((List.finRange n).map (fun k ↦ (stepEmit k (f k)).count j)).sum = _
  rw [list_sum_map_finRange, Finset.sum_eq_single j]
  · cases f j <;> simp [stepEmit]
  · intro k _ hkj
    cases f k <;> simp [stepEmit, hkj]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private theorem card_filter_list_get_eq_aux {α : Type*} [DecidableEq α] :
    ∀ (l : List α) (j : α), (Finset.univ.filter fun i : Fin l.length ↦ l[i.1] = j).card =
      l.count j
  | [], _ => by simp
  | a :: t, j => by
    rw [Finset.card_filter]
    simp only [List.length_cons, Fin.sum_univ_succ, List.count_cons, Fin.val_zero, Fin.val_succ,
      List.getElem_cons_zero, List.getElem_cons_succ]
    have htail := card_filter_list_get_eq_aux t j
    rw [Finset.card_filter] at htail
    rw [htail]
    by_cases h : a = j <;> simp [h, Nat.add_comm]

private theorem card_filter_list_get_eq {α : Type*} [DecidableEq α]
    (l : List α) {n : ℕ} (hl : l.length = n) (j : α) :
    (Finset.univ.filter fun i : Fin n ↦ l[i.1]'(hl ▸ i.2) = j).card = l.count j := by
  subst hl
  exact card_filter_list_get_eq_aux l j

private theorem stepPrefList_pairwise {n : ℕ} (f : Fin n → Combinatorics.MotzkinStep) :
    (stepPrefList f).Pairwise (· ≤ ·) := by
  rw [stepPrefList, List.pairwise_flatMap]
  refine ⟨fun k _ ↦ ?_, ?_⟩
  · cases f k <;> simp [stepEmit]
  · have hlt : (List.finRange n).Pairwise (· < ·) := by
      rw [List.pairwise_iff_get]
      intro i j hij
      simpa using hij
    refine hlt.imp ?_
    intro a b hab x hx y hy
    have hxa : x = a := by
      cases hfa : f a <;> rw [hfa] at hx <;> simp_all [stepEmit]
    have hyb : y = b := by
      cases hfb : f b <;> rw [hfb] at hy <;> simp_all [stepEmit]
    subst hxa hyb
    exact le_of_lt hab

/-- The canonical nondecreasing parking preference vector reconstructed from a Motzkin path `ω`
by emitting spot `k` twice on `.up`, once on `.level`, and zero times on `.down`. -/
def prefOfMotzkinPath {n : ℕ} (ω : Combinatorics.MotzkinPath n 0 0) : Fin n → Fin n :=
  let hsum := (isMotzkinStepSeq_iff.mp (isMotzkinStepSeq_step ω)).2
  fun i ↦ (stepPrefList ω.step)[i.1]'(by rw [stepPrefList_length hsum]; exact i.2)

/-- The preference multiplicity of `prefOfMotzkinPath ω` at spot `j` equals `2`, `1`, or `0`
according to `ω.step j`. -/
theorem prefCount_prefOfMotzkinPath {n : ℕ} (ω : Combinatorics.MotzkinPath n 0 0) (j : Fin n) :
    Combinatorics.prefCount (prefOfMotzkinPath ω) j =
      match ω.step j with | .up => 2 | .level => 1 | .down => 0 := by
  have hsum := (isMotzkinStepSeq_iff.mp (isMotzkinStepSeq_step ω)).2
  rw [Combinatorics.prefCount_def]
  change (Finset.univ.filter fun i : Fin n ↦
    (stepPrefList ω.step)[i.1]'(by rw [stepPrefList_length hsum]; exact i.2) = j).card = _
  rw [card_filter_list_get_eq (stepPrefList ω.step) (stepPrefList_length hsum) j,
    count_stepPrefList]
  cases ω.step j <;> rfl

/-- `prefOfMotzkinPath ω` is nondecreasing. -/
theorem monotone_prefOfMotzkinPath {n : ℕ} (ω : Combinatorics.MotzkinPath n 0 0) :
    Monotone (prefOfMotzkinPath ω) := by
  intro i₁ i₂ hi
  have hsum := (isMotzkinStepSeq_iff.mp (isMotzkinStepSeq_step ω)).2
  have hlen : (stepPrefList ω.step).length = n := stepPrefList_length hsum
  have hget := (stepPrefList_pairwise ω.step).rel_get_of_le
    (Fin.le_def.mpr hi : Fin.cast hlen.symm i₁ ≤ Fin.cast hlen.symm i₂)
  simpa only [prefOfMotzkinPath, List.get_eq_getElem, Fin.val_cast] using hget

/-- `motzkinStepOfPref` recovers `ω.step` from `prefOfMotzkinPath ω`. -/
@[simp]
theorem motzkinStepOfPref_prefOfMotzkinPath {n : ℕ} (ω : Combinatorics.MotzkinPath n 0 0) :
    motzkinStepOfPref (prefOfMotzkinPath ω) = ω.step := by
  funext j
  have hcnt := prefCount_prefOfMotzkinPath ω j
  cases h : ω.step j <;> rw [h] at hcnt <;> dsimp only at hcnt
  · exact motzkinStepOfPref_of_ge_two (by omega)
  · exact motzkinStepOfPref_of_eq_one hcnt
  · exact motzkinStepOfPref_of_eq_zero hcnt

/-- `prefOfMotzkinPath ω` is always a Motzkin parking function. -/
theorem isMotzkinParkingFunction_prefOfMotzkinPath {n : ℕ}
    (ω : Combinatorics.MotzkinPath n 0 0) :
    IsMotzkinParkingFunction (prefOfMotzkinPath ω) := by
  rw [isMotzkinParkingFunction_iff_isMotzkinStepSeq, motzkinStepOfPref_prefOfMotzkinPath]
  exact isMotzkinStepSeq_step ω

/-- `prefOfMotzkinPath ω` satisfies the parking inequality `prefOfMotzkinPath ω i ≤ i`. -/
theorem prefOfMotzkinPath_le {n : ℕ} (ω : Combinatorics.MotzkinPath n 0 0) (i : Fin n) :
    prefOfMotzkinPath ω i ≤ i := by
  have hpf : Combinatorics.IsParkingFunction (prefOfMotzkinPath ω) :=
    (isMotzkinParkingFunction_prefOfMotzkinPath ω).1
  rw [Combinatorics.isParkingFunction_iff] at hpf
  have hmono := monotone_prefOfMotzkinPath ω
  by_contra hnot
  have hlt : i < prefOfMotzkinPath ω i := lt_of_not_ge hnot
  have hsub : (Finset.univ.filter fun k : Fin n ↦ prefOfMotzkinPath ω k ≤ i) ⊆
      Finset.univ.filter fun k : Fin n ↦ k < i := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    by_contra hkge
    exact not_lt_of_ge ((hmono (le_of_not_gt hkge)).trans hk) hlt
  have hcard := (hpf i).trans (Finset.card_le_card hsub)
  have hlt_card : (Finset.univ.filter fun k : Fin n ↦ k < i).card = i.1 := by
    rw [← Finset.card_range i.1]
    refine Finset.card_bij (fun k _ ↦ k.1)
      (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      fun m hm ↦ ⟨⟨m, (Finset.mem_range.mp hm).trans i.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩
  omega

/-- **Theorem 3.4**: explicit bijection between car-permutation equivalence classes of Motzkin
parking functions `Quotient (motzkinPFSetoid n)` and Motzkin paths
`Combinatorics.MotzkinPath n 0 0`. -/
def phiQuotEquivMotzkin (n : ℕ) :
    Quotient (motzkinPFSetoid n) ≃ Combinatorics.MotzkinPath n 0 0 where
  toFun := Quotient.lift phiPath fun _ _ h ↦ phiPath_eq_phiPath_iff.mpr h
  invFun ω := Quotient.mk (motzkinPFSetoid n)
    ⟨prefOfMotzkinPath ω, mem_motzkinParkingFunctions.mpr
      (isMotzkinParkingFunction_prefOfMotzkinPath ω)⟩
  left_inv q := Quotient.inductionOn q fun p ↦
    Quotient.sound (phiPath_eq_phiPath_iff.mp (by
      rw [Quotient.lift_mk, phiPath_eq_iff, motzkinStepOfPref_prefOfMotzkinPath]))
  right_inv ω := by
    dsimp only
    rw [Quotient.lift_mk, phiPath_eq_iff, motzkinStepOfPref_prefOfMotzkinPath]

/-- Action of `phiQuotEquivMotzkin` on a quotient representative. -/
@[simp]
theorem phiQuotEquivMotzkin_mk (n : ℕ) (p : motzkinParkingFunctions n) :
    phiQuotEquivMotzkin n (Quotient.mk (motzkinPFSetoid n) p) = phiPath p := by
  rfl

/-- Action of `(phiQuotEquivMotzkin n).symm` on a Motzkin path `ω`. -/
@[simp]
theorem phiQuotEquivMotzkin_symm_apply (n : ℕ) (ω : Combinatorics.MotzkinPath n 0 0) :
    (phiQuotEquivMotzkin n).symm ω =
      Quotient.mk (motzkinPFSetoid n)
        ⟨prefOfMotzkinPath ω, mem_motzkinParkingFunctions.mpr
          (isMotzkinParkingFunction_prefOfMotzkinPath ω)⟩ := by
  rfl

/-- The number of equivalence classes of Motzkin parking functions of length `n` is the `n`-th
Motzkin number. -/
theorem card_quotient_motzkinPFSetoid (n : ℕ) :
    Fintype.card (Quotient (motzkinPFSetoid n)) = Nat.motzkin n := by
  rw [Fintype.card_congr ((phiQuotEquivMotzkin n).trans (nonCrossingEquivMotzkinPath n).symm),
    Fintype.card_coe, card_nonCrossingMatchings]

/-! ### Theorem 3.5: Decreasing permutation fibre and Harris et al. Theorem 4.2 -/

/-- For any non-crossing matching `Δ : nonCrossingMatchings n`, the step sequence of
`subToPF (Combinatorics.decPerm n) Δ.1` matches `(nonCrossingEquivMotzkinPath n Δ).step`. -/
theorem motzkinStepOfPref_subToPF_decPerm {n : ℕ} (Δ : nonCrossingMatchings n) :
    motzkinStepOfPref (subToPF (Combinatorics.decPerm n) Δ.1) =
      (nonCrossingEquivMotzkinPath n Δ).step := by
  have hΔ : IsNonCrossingMatching Δ.1 := mem_nonCrossingMatchings.mp Δ.2
  have h1 : IsOneSubgraph (Combinatorics.decPerm n) Δ.1 := hΔ.isOneSubgraph_decPerm
  rw [isNonCrossingMatching_iff] at hΔ
  set π := Combinatorics.decPerm n
  set p := subToPF π Δ.1
  funext j
  rw [nonCrossingEquivMotzkinPath_step n Δ j, nonCrossingStep_def]
  have hcnt : Combinatorics.prefCount p j =
      (Finset.univ.filter fun i : Fin n ↦ p (π i) = j).card := by
    rw [← Combinatorics.prefCount_comp_perm p π j, Combinatorics.prefCount_def]
    rfl
  by_cases hup : ∃ k : Fin n, (j, k) ∈ Δ.1
  · obtain ⟨k, hjk⟩ := hup
    have hne_jk : j ≠ k := ne_of_lt (hΔ.1 (j, k) hjk)
    have hno_left : ∀ u : Fin n, (u, j) ∉ Δ.1 := fun u huj ↦ by
      have hne : (u, j) ≠ (j, k) := fun h ↦ ne_of_lt (hΔ.1 (u, j) huj) (congrArg Prod.fst h)
      exact (hΔ.2.1 (u, j) huj (j, k) hjk hne).2.2.1 rfl
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ p (π i) = j) = {j, k} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hi
        have hle : j ≤ i := hi ▸ subToPF_apply_le h1 i
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact Or.inl rfl
        · right
          have hji : (j, i) ∈ Δ.1 := (subToPF_apply_eq_iff h1 hlt).mp hi
          by_contra hik
          have hne : (j, i) ≠ (j, k) := fun h ↦ hik (congrArg Prod.snd h)
          exact (hΔ.2.1 (j, i) hji (j, k) hjk hne).1 rfl
      · rintro (rfl | rfl)
        · exact subToPF_apply_of_not_mem hno_left
        · exact subToPF_apply_of_mem h1 hjk
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨k, hjk⟩ hn)]
    apply motzkinStepOfPref_of_ge_two
    rw [hcnt, hfilt, Finset.card_pair hne_jk]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hup)]
    by_cases hdn : ∃ u : Fin n, (u, j) ∈ Δ.1
    · obtain ⟨u, huj⟩ := hdn
      have hfilt : (Finset.univ.filter fun i : Fin n ↦ p (π i) = j) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro i hi
        have hpi : p (π i) = j := (Finset.mem_filter.mp hi).2
        have hle : j ≤ i := hpi ▸ subToPF_apply_le h1 i
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact (subToPF_apply_eq_self_iff h1 j).mp hpi u huj
        · have hji : (j, i) ∈ Δ.1 := (subToPF_apply_eq_iff h1 hlt).mp hpi
          have hne : (u, j) ≠ (j, i) := fun h ↦
            ne_of_lt (hΔ.1 (u, j) huj) (congrArg Prod.fst h)
          exact (hΔ.2.1 (u, j) huj (j, i) hji hne).2.2.1 rfl
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨u, huj⟩ hn)]
      apply motzkinStepOfPref_of_eq_zero
      rw [hcnt, hfilt, Finset.card_empty]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hdn)]
      have hfilt : (Finset.univ.filter fun i : Fin n ↦ p (π i) = j) = {j} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hi
          have hle : j ≤ i := hi ▸ subToPF_apply_le h1 i
          rcases eq_or_lt_of_le hle with rfl | hlt
          · rfl
          · exact absurd ⟨i, (subToPF_apply_eq_iff h1 hlt).mp hi⟩ hup
        · rintro rfl
          exact subToPF_apply_of_not_mem fun u hu ↦ hdn ⟨u, hu⟩
      apply motzkinStepOfPref_of_eq_one
      rw [hcnt, hfilt, Finset.card_singleton]

/-- Every parking function in the decreasing MVP outcome fibre `Combinatorics.mvpFibre
(Combinatorics.decPerm n)` is a Motzkin parking function. -/
theorem isMotzkinParkingFunction_of_mem_mvpFibre_decPerm {n : ℕ} {p : Fin n → Fin n}
    (hp : p ∈ Combinatorics.mvpFibre (Combinatorics.decPerm n)) :
    IsMotzkinParkingFunction p := by
  let Δ := (nonCrossingEquivMvpFibreDec n).symm ⟨p, hp⟩
  have hp_eq : p = subToPF (Combinatorics.decPerm n) Δ.1 := by
    have h := congrArg Subtype.val ((nonCrossingEquivMvpFibreDec n).apply_symm_apply ⟨p, hp⟩)
    rw [nonCrossingEquivMvpFibreDec_apply] at h
    exact h.symm
  rw [isMotzkinParkingFunction_iff_isMotzkinStepSeq, hp_eq, motzkinStepOfPref_subToPF_decPerm]
  exact isMotzkinStepSeq_step _

/-- **Theorem 3.5** (bijection part, Harris et al. Theorem 4.2): explicit bijection between the
decreasing MVP outcome fibre and Motzkin paths of length `n`, given by `Φ`. -/
def mvpFibreDecEquivMotzkin (n : ℕ) :
    Combinatorics.mvpFibre (Combinatorics.decPerm n) ≃ Combinatorics.MotzkinPath n 0 0 :=
  ((nonCrossingEquivMvpFibreDec n).symm).trans (nonCrossingEquivMotzkinPath n)

/-- `mvpFibreDecEquivMotzkin` is induced by `motzkinStepOfPref` (`Φ`). -/
@[simp]
theorem mvpFibreDecEquivMotzkin_step (n : ℕ)
    (p : Combinatorics.mvpFibre (Combinatorics.decPerm n)) :
    (mvpFibreDecEquivMotzkin n p).step = motzkinStepOfPref p.1 := by
  let Δ := (nonCrossingEquivMvpFibreDec n).symm p
  have hp_eq : p.1 = subToPF (Combinatorics.decPerm n) Δ.1 := by
    have h := congrArg Subtype.val ((nonCrossingEquivMvpFibreDec n).apply_symm_apply p)
    rw [nonCrossingEquivMvpFibreDec_apply] at h
    exact h.symm
  simp only [mvpFibreDecEquivMotzkin, Equiv.trans_apply, hp_eq,
    motzkinStepOfPref_subToPF_decPerm]
  rfl

/-- `mvpFibreDecEquivMotzkin n p` agrees with `phiPath` on `p`. -/
theorem mvpFibreDecEquivMotzkin_eq_phiPath (n : ℕ)
    (p : Combinatorics.mvpFibre (Combinatorics.decPerm n)) :
    mvpFibreDecEquivMotzkin n p =
      phiPath ⟨p.1, mem_motzkinParkingFunctions.mpr
        (isMotzkinParkingFunction_of_mem_mvpFibre_decPerm p.2)⟩ := by
  rw [eq_comm, phiPath_eq_iff, mvpFibreDecEquivMotzkin_step]

/-- **Theorem 3.5** (unique representative part, Harris et al. Theorem 4.2): every Motzkin
parking function `p` is permutation-equivalent to a unique Motzkin parking function `p'` with
MVP outcome `Combinatorics.decPerm n`. -/
theorem existsUnique_mvpFibre_decPerm_equiv {n : ℕ} (p : motzkinParkingFunctions n) :
    ∃! p' : motzkinParkingFunctions n,
      (motzkinPFSetoid n).r p p' ∧ p'.1 ∈ Combinatorics.mvpFibre (Combinatorics.decPerm n) := by
  let q := (mvpFibreDecEquivMotzkin n).symm (phiPath p)
  let p' : motzkinParkingFunctions n :=
    ⟨q.1, mem_motzkinParkingFunctions.mpr (isMotzkinParkingFunction_of_mem_mvpFibre_decPerm q.2)⟩
  refine ⟨p', ⟨?_, q.2⟩, ?_⟩
  · rw [← phiPath_eq_phiPath_iff, phiPath_eq_iff, phiPath_step]
    change motzkinStepOfPref q.1 = motzkinStepOfPref p.1
    rw [← mvpFibreDecEquivMotzkin_step n q, Equiv.apply_symm_apply, phiPath_step]
  · rintro r ⟨hr_equiv, hr_mem⟩
    have hr_fib :
        (⟨r.1, hr_mem⟩ : Combinatorics.mvpFibre (Combinatorics.decPerm n)) = q := by
      apply (mvpFibreDecEquivMotzkin n).injective
      apply Combinatorics.MotzkinPath.step_injective
      rw [Equiv.apply_symm_apply, mvpFibreDecEquivMotzkin_step]
      have hstep :=
        congrArg Combinatorics.MotzkinPath.step (phiPath_eq_phiPath_iff.mpr hr_equiv)
      simpa [phiPath_step] using hstep.symm
    have hval : r.1 = q.1 :=
      congrArg (fun x : Combinatorics.mvpFibre (Combinatorics.decPerm n) ↦ x.1) hr_fib
    exact Subtype.ext hval

end Papers.arxiv_2309_11788

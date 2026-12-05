module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Elder, Pamela E. Harris, Jan
   Kretschmann, J. Carlos Mart\'inez Mori, "Parking functions, Fubini rankings, and Boolean
   intervals in the weak order of $\mathfrak{S}_n$", arXiv:2306.14734 (v2),
   https://arxiv.org/abs/2306.14734v2 (DOI: https://doi.org/10.4310/JOC.241216213152). Original
   paper copyright (c) 2023-2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14734.FiberFibonacci
public import Papers.arxiv_2306_14734.UnitFubiniDelta

import Mathlib.Tactic.FinCases

/-!
# Outcome Map Bijection Between Unit Fubini Rankings and Weak-Order Boolean Intervals

Formalizes the properties of the parking-outcome map $\mathcal{O} : \mathrm{UFR}_n \to
\mathfrak{S}_n$ and its fibers $\mathcal{O}^{-1}(\pi)$ (defined in
`Papers.arxiv_2306_14734.Defs`), the characterization of every fiber via the tie-forming
operators $\delta_I(\pi^{-1})$ indexed by nonconsecutive subsets $I \subseteq \mathrm{Asc}(\pi)$,
the rank-preserving bijection between unit Fubini rankings with $n - k$ distinct ranks and
Boolean intervals of rank $k$ in the right weak order $W(\mathfrak{S}_n)$, and the
`412356` and `S_6` witnesses from Elder, Harris, Kretschmann, and Martínez Mori (*Parking
functions, Fubini rankings, and Boolean intervals in the weak order of $\mathfrak{S}_n$*,
`arxiv_v2.tex`, Sections 1 and 4).

## Main declarations

* **Outcome map and fibers**: `ufrOutcome_apply_eq_iff`, `ufrOutcome_symm_apply`, `mem_ufrFiber`,
  `mem_ufrFiber_of_isUnitFubiniRanking`, `isUnitFubiniRanking_of_mem_ufrFiber`,
  `parkingOutcome_eq_symm_of_mem_ufrFiber`, `apply_parkingOutcome_of_mem_ufrFiber`,
  `parkingOutcome_apply_perm_of_mem_ufrFiber`.
* **Inverse permutation and ascent-tie lemmas**: `parkingOutcome_coe_perm_inv`,
  `coe_perm_inv_mem_ufrFiber`, `coe_perm_mem_ufrFiber_iff`, `ufrFiber_apply_strandSucc_eq`,
  `mem_ascentSet_of_ufrFiber_apply_eq_strand`, `mem_ascentSet_of_prefCount_eq_two`.
* **Fiber characterization and `412356` witness**: `ufrDeltaSet_coe_perm_inv_mem_ufrFiber`,
  `mem_ufrFiber_iff_exists_isNonconsecutive`, `ufrFiberEquivNonconsecutive`,
  `ufrFiberEquivNonconsecutive_symm_apply`, `ufrFiber_eq_image_nonconsecutive`,
  `ufrDeltaSet_perm412356_eq`, `card_ufrFiber_perm412356`.
* **Main rank-preserving bijection and `S_6` witness**:
  `ufrFiberEquivWeakBooleanIntervalsFrom`, `ufrFiberEquivWeakBooleanIntervalsFrom_symm_apply`,
  `isWeakBooleanIntervalOfRank_ufrFiberEquiv`, `ufrEquivWeakBooleanInterval`,
  `ufrRankEquivWeakBooleanInterval`, `ufrDistinctRanksEquivWeakBooleanInterval`,
  `card_ufrRank_eq_card_weakBooleanIntervalsOfRank`,
  `card_ufrDistinctRanks_eq_card_weakBooleanIntervalsOfRank`, `figure1_witness_s6`.

## Source correspondence

* `arxiv_v2.tex`:
  - Section 4 (`\label{rem:OutWellDef}`, Lemma lines 667–670, Example lines 694–713):
    `ufrOutcome_apply_eq_iff`, `ufrOutcome_symm_apply`, `mem_ufrFiber`,
    `parkingOutcome_coe_perm_inv`, `coe_perm_inv_mem_ufrFiber`, `coe_perm_mem_ufrFiber_iff`,
    `ufrFiber_apply_strandSucc_eq` (strictly sharpens Lemma lines 667–670 by omitting the
    redundant ascent assumption), `mem_ascentSet_of_ufrFiber_apply_eq_strand`,
    `mem_ascentSet_of_prefCount_eq_two`, `mem_ufrFiber_iff_exists_isNonconsecutive`,
    `ufrDeltaSet_perm412356_eq`, `card_ufrFiber_perm412356`.
  - Section 1 (`\label{thm:nkThm}` lines 141–145, `\label{fig: s6}` lines 99–109) and Section 4
    (lines 748–785): `ufrFiberEquivWeakBooleanIntervalsFrom`, `ufrEquivWeakBooleanInterval`,
    `ufrRankEquivWeakBooleanInterval`, `ufrDistinctRanksEquivWeakBooleanInterval`,
    `card_ufrRank_eq_card_weakBooleanIntervalsOfRank`,
    `card_ufrDistinctRanks_eq_card_weakBooleanIntervalsOfRank`, `figure1_witness_s6`.
-/

public section

namespace Papers.arxiv_2306_14734

open Combinatorics TauCeti TauCeti.BraidGroup

/-! ### Outcome map on unit Fubini rankings and fibers -/

section OutcomeFiber

/-- `ufrOutcome n α j = i` if and only if car `i` parks in spot `j`. -/
theorem ufrOutcome_apply_eq_iff {n : ℕ} (α : unitFubiniRankings n) (i j : Fin n)
    (hpf : IsParkingFunction α.1 :=
      (mem_unitFubiniRankings.mp α.2).isUnitIntervalParkingFunction.isParkingFunction) :
    ufrOutcome n α j = i ↔ parkingOutcome hpf i = j := by
  rw [ufrOutcome_def, ufrParkingOutcome_def]
  exact Equiv.Perm.inv_eq_iff_eq.trans eq_comm

/-- The inverse of `ufrOutcome n α` maps each car `i` to its unique parked spot. -/
theorem ufrOutcome_symm_apply {n : ℕ} (α : unitFubiniRankings n) (i : Fin n)
    (hpf : IsParkingFunction α.1 :=
      (mem_unitFubiniRankings.mp α.2).isUnitIntervalParkingFunction.isParkingFunction) :
    (ufrOutcome n α)⁻¹ i = parkingOutcome hpf i := by
  rw [ufrOutcome_def, ufrParkingOutcome_def, inv_inv]

/-- Membership in `ufrFiber π`. -/
@[simp, grind =]
theorem mem_ufrFiber {n : ℕ} {π : Equiv.Perm (Fin n)} {α : Fin n → Fin n} :
    α ∈ ufrFiber π ↔ ∃ h : IsUnitFubiniRanking α, ufrParkingOutcome h = π := by
  rw [ufrFiber_def, Finset.mem_filter, mem_unitFubiniRankings]
  exact ⟨fun ⟨h, hd⟩ ↦ ⟨h, by rwa [dite_eq_left h] at hd⟩,
    fun ⟨h, hd⟩ ↦ ⟨h, by rwa [dite_eq_left h]⟩⟩

/-- Characterization of `α ∈ ufrFiber π` given `hα : IsUnitFubiniRanking α`. -/
theorem mem_ufrFiber_of_isUnitFubiniRanking {n : ℕ} {π : Equiv.Perm (Fin n)}
    {α : Fin n → Fin n} (hα : IsUnitFubiniRanking α) :
    α ∈ ufrFiber π ↔ ufrParkingOutcome hα = π := by
  rw [mem_ufrFiber]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hα, h⟩⟩

/-- Underlying `IsUnitFubiniRanking` property of elements in `ufrFiber π`. -/
theorem isUnitFubiniRanking_of_mem_ufrFiber {n : ℕ} {π : Equiv.Perm (Fin n)}
    {α : Fin n → Fin n} (hα : α ∈ ufrFiber π) : IsUnitFubiniRanking α :=
  (mem_ufrFiber.mp hα).1

/-- Car-to-spot formula for elements in `ufrFiber π`: `parkingOutcome hpf i = π⁻¹ i`. -/
theorem parkingOutcome_eq_symm_of_mem_ufrFiber {n : ℕ} {π : Equiv.Perm (Fin n)}
    {α : Fin n → Fin n} (hα : α ∈ ufrFiber π) (i : Fin n)
    (hpf : IsParkingFunction α :=
      (isUnitFubiniRanking_of_mem_ufrFiber hα).isUnitIntervalParkingFunction.isParkingFunction) :
    parkingOutcome hpf i = π⁻¹ i := by
  obtain ⟨h, hout⟩ := mem_ufrFiber.mp hα
  rw [ufrParkingOutcome_def] at hout
  have hinv : parkingOutcome h.isUnitIntervalParkingFunction.isParkingFunction = π⁻¹ := by
    rw [← hout, inv_inv]
  exact congrArg (fun f : Equiv.Perm (Fin n) ↦ f i) hinv

/-- Applying `π` to `parkingOutcome hpf i` recovers `i` when `α ∈ ufrFiber π`. -/
theorem apply_parkingOutcome_of_mem_ufrFiber {n : ℕ} {π : Equiv.Perm (Fin n)}
    {α : Fin n → Fin n} (hα : α ∈ ufrFiber π) (i : Fin n)
    (hpf : IsParkingFunction α :=
      (isUnitFubiniRanking_of_mem_ufrFiber hα).isUnitIntervalParkingFunction.isParkingFunction) :
    π (parkingOutcome hpf i) = i := by
  rw [parkingOutcome_eq_symm_of_mem_ufrFiber hα]; simp

/-- For `α ∈ ufrFiber π`, car `π j` parks in spot `j`. -/
@[simp]
theorem parkingOutcome_apply_perm_of_mem_ufrFiber {n : ℕ} {π : Equiv.Perm (Fin n)}
    {α : Fin n → Fin n} (hα : α ∈ ufrFiber π) (j : Fin n)
    (hpf : IsParkingFunction α :=
      (isUnitFubiniRanking_of_mem_ufrFiber hα).isUnitIntervalParkingFunction.isParkingFunction) :
    parkingOutcome hpf (π j) = j := by
  rw [parkingOutcome_eq_symm_of_mem_ufrFiber hα]; simp

/-- The permutation `π⁻¹` has parking outcome `π`. -/
@[simp]
theorem parkingOutcome_coe_perm_inv {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ufrParkingOutcome (isUnitFubiniRanking_perm π⁻¹) = π := by
  rw [ufrParkingOutcome_def, parkingOutcome_coe_perm π⁻¹, inv_inv]

/-- The permutation `π⁻¹` always lies in `ufrFiber π`. -/
theorem coe_perm_inv_mem_ufrFiber {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (⇑(π⁻¹) : Fin n → Fin n) ∈ ufrFiber π :=
  (mem_ufrFiber_of_isUnitFubiniRanking (isUnitFubiniRanking_perm π⁻¹)).mpr
    (parkingOutcome_coe_perm_inv π)

/-- A permutation `σ` lies in `ufrFiber π` if and only if `σ = π⁻¹`. -/
theorem coe_perm_mem_ufrFiber_iff {n : ℕ} (σ π : Equiv.Perm (Fin n)) :
    (⇑σ : Fin n → Fin n) ∈ ufrFiber π ↔ σ = π⁻¹ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ coe_perm_inv_mem_ufrFiber π⟩
  have hout := (mem_ufrFiber_of_isUnitFubiniRanking (isUnitFubiniRanking_perm σ)).mp h
  rw [ufrParkingOutcome_def, parkingOutcome_coe_perm σ] at hout
  exact inv_eq_iff_eq_inv.mp hout

end OutcomeFiber

/-! ### Ascent constraints and tie repetitions in `O⁻¹(π)` -/

section AscentTieLemmas

/-- Any `α ∈ ufrFiber π` assigns to car `π (strandSucc j)` either preference `strand j` or
`strandSucc j`. -/
theorem ufrFiber_apply_strandSucc_eq {n : ℕ} {π : Equiv.Perm (Fin n)} {α : Fin n → Fin n}
    (hα : α ∈ ufrFiber π) (j : Fin (n - 1)) :
    α (π (strandSucc j)) = strand j ∨ α (π (strandSucc j)) = strandSucc j := by
  have hufr := isUnitFubiniRanking_of_mem_ufrFiber hα
  have hpf := hufr.isUnitIntervalParkingFunction.isParkingFunction
  have hspot := parkingOutcome_apply_perm_of_mem_ufrFiber hα (strandSucc j) hpf
  have hle := Fin.le_def.mp (le_parkingOutcome hpf (π (strandSucc j)))
  have hunit := IsUnitIntervalParkingFunction.parkingOutcome_le_add_one
    hufr.isUnitIntervalParkingFunction (π (strandSucc j))
  rw [hspot, val_strandSucc] at hle hunit
  rcases (by omega : (α (π (strandSucc j)) : ℕ) = j.1 ∨
      (α (π (strandSucc j)) : ℕ) = j.1 + 1) with h1 | h2
  · left; exact Fin.ext (by rw [val_strand]; exact h1)
  · right; exact Fin.ext (by rw [val_strandSucc]; exact h2)

/-- If `α ∈ ufrFiber π` and car `π (strandSucc j)` prefers `strand j`, then `j ∈ ascentSet π`. -/
theorem mem_ascentSet_of_ufrFiber_apply_eq_strand {n : ℕ} {π : Equiv.Perm (Fin n)}
    {α : Fin n → Fin n} (hα : α ∈ ufrFiber π) {j : Fin (n - 1)}
    (heq : α (π (strandSucc j)) = strand j) :
    j ∈ ascentSet π := by
  have hufr := isUnitFubiniRanking_of_mem_ufrFiber hα
  have hpf := hufr.isUnitIntervalParkingFunction.isParkingFunction
  have hspot := parkingOutcome_apply_perm_of_mem_ufrFiber hα (strandSucc j) hpf
  have hlt : strand j < parkingOutcome hpf (π (strandSucc j)) := by
    rw [hspot, Fin.lt_def, val_strand, val_strandSucc]; omega
  have hsymm := parkingOutcome_symm_lt_of_lt hpf heq.le hlt
  rw [← parkingOutcome_apply_perm_of_mem_ufrFiber hα (strand j) hpf,
    Equiv.symm_apply_apply] at hsymm
  exact mem_ascentSet.mpr hsymm

/-- If `β ∈ ufrFiber π` repeats rank `strand i` twice, then `π (strand i) < π (strandSucc i)`,
`i ∈ ascentSet π`, and `β` assigns `strand i` to both `π (strand i)` and `π (strandSucc i)`. -/
theorem mem_ascentSet_of_prefCount_eq_two {n : ℕ} {π : Equiv.Perm (Fin n)} {β : Fin n → Fin n}
    (hβ : β ∈ ufrFiber π) {i : Fin (n - 1)} (hi : prefCount β (strand i) = 2) :
    π (strand i) < π (strandSucc i) ∧ i ∈ ascentSet π ∧
      β (π (strand i)) = strand i ∧ β (π (strandSucc i)) = strand i := by
  have hufr := isUnitFubiniRanking_of_mem_ufrFiber hβ
  have hpf := hufr.isUnitIntervalParkingFunction.isParkingFunction
  have hcard : (Finset.univ.filter fun c : Fin n ↦ β c = strand i).card = 2 := by
    rwa [← prefCount_def]
  obtain ⟨a, ha_mem, b, hb_mem, hab⟩ := Finset.one_lt_card.mp (by omega : 1 <
    (Finset.univ.filter fun c : Fin n ↦ β c = strand i).card)
  have ha : β a = strand i := (Finset.mem_filter.mp ha_mem).2
  have hb : β b = strand i := (Finset.mem_filter.mp hb_mem).2
  wlog hlt : a < b generalizing a b
  · exact this b hb_mem a ha_mem hab.symm hb ha (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
  have hbd : ∀ c : Fin n, β c = strand i →
      parkingOutcome hpf c = strand i ∨ parkingOutcome hpf c = strandSucc i := fun c hc ↦ by
    have h1 := Fin.le_def.mp (le_parkingOutcome hpf c)
    have h2 :=
      IsUnitIntervalParkingFunction.parkingOutcome_le_add_one hufr.isUnitIntervalParkingFunction c
    rw [hc, val_strand] at h1 h2
    rcases (by omega : (parkingOutcome hpf c : ℕ) = i.1 ∨
        (parkingOutcome hpf c : ℕ) = i.1 + 1) with hp1 | hp2
    · left; exact Fin.ext (by rw [val_strand]; exact hp1)
    · right; exact Fin.ext (by rw [val_strandSucc]; exact hp2)
  have hpb_ne : parkingOutcome hpf b ≠ parkingOutcome hpf a :=
    (parkingOutcome hpf).injective.ne hlt.ne'
  have hpa : parkingOutcome hpf a = strand i := by
    rcases hbd a ha with h1 | h2
    · exact h1
    · exfalso
      have hlt_a : strand i < parkingOutcome hpf a := by
        rw [h2, Fin.lt_def, val_strand, val_strandSucc]; omega
      have hsymm := parkingOutcome_symm_lt_of_lt hpf ha.le hlt_a
      rcases hbd b hb with hb1 | hb2
      · rw [← hb1, Equiv.symm_apply_apply] at hsymm
        exact absurd hsymm (not_lt_of_gt hlt)
      · exact hpb_ne (hb2.trans h2.symm)
  have hpb : parkingOutcome hpf b = strandSucc i :=
    (hbd b hb).resolve_left fun hb1 ↦ hpb_ne (hb1.trans hpa.symm)
  have hpa' : π (strand i) = a := by rw [← hpa, apply_parkingOutcome_of_mem_ufrFiber hβ]
  have hpb' : π (strandSucc i) = b := by rw [← hpb, apply_parkingOutcome_of_mem_ufrFiber hβ]
  rw [← hpa'] at hlt ha; rw [← hpb'] at hlt hb
  exact ⟨hlt, mem_ascentSet.mpr hlt, ha, hb⟩

end AscentTieLemmas

/-! ### Characterization of the fiber `O⁻¹(π)` via `δ_I(π⁻¹)` -/

section FiberCharacterization

private theorem parkingOutcome_ufrDeltaSet_perm_inv {n : ℕ} {π : Equiv.Perm (Fin n)}
    {I : Finset (Fin (n - 1))} (hsub : I ⊆ ascentSet π) (hnc : IsNonconsecutive I) :
    parkingOutcome (mem_unitFubiniRankings.mp
      (ufrDeltaSet_mem_unitFubiniRankings I π⁻¹)).isUnitIntervalParkingFunction.isParkingFunction =
      π⁻¹ := by
  rw [parkingOutcome_eq_iff]
  refine ⟨fun i ↦ ?_, fun i s his hs ↦ ?_⟩
  · by_cases hi : ∃ j ∈ I, π⁻¹ i = strandSucc j
    · obtain ⟨j, hj, hjs⟩ := hi
      rw [ufrDeltaSet_perm_apply_of_mem_strandSucc hnc π⁻¹ hj hjs, hjs, Fin.le_def,
        val_strand, val_strandSucc]
      exact Nat.le_succ _
    · push Not at hi
      rw [ufrDeltaSet_perm_apply_of_not_adj hnc π⁻¹ hi]
  · by_cases hi : ∃ j ∈ I, π⁻¹ i = strandSucc j
    · obtain ⟨j, hj, hjs⟩ := hi
      rw [ufrDeltaSet_perm_apply_of_mem_strandSucc hnc π⁻¹ hj hjs] at his
      rw [hjs] at hs
      have hs_eq : s = strand j := Fin.ext (by
        have h1 := Fin.le_def.mp his
        have h2 := Fin.lt_def.mp hs
        rw [val_strand] at h1 ⊢
        rw [val_strandSucc] at h2
        omega)
      have hi_eq : π (strandSucc j) = i := by rw [← hjs]; simp
      rw [hs_eq, show (π⁻¹).symm (strand j) = π (strand j) from rfl, ← hi_eq]
      exact mem_ascentSet.mp (hsub hj)
    · push Not at hi
      rw [ufrDeltaSet_perm_apply_of_not_adj hnc π⁻¹ hi] at his
      exact absurd (lt_of_le_of_lt his hs) (lt_irrefl _)

/-- For nonconsecutive `I ⊆ ascentSet π`, `ufrDeltaSet I ⇑(π⁻¹)` lies in `ufrFiber π`. -/
theorem ufrDeltaSet_coe_perm_inv_mem_ufrFiber {n : ℕ} {π : Equiv.Perm (Fin n)}
    {I : Finset (Fin (n - 1))} (hsub : I ⊆ ascentSet π) (hnc : IsNonconsecutive I) :
    ufrDeltaSet I ⇑(π⁻¹) ∈ ufrFiber π := by
  have hufr : IsUnitFubiniRanking (ufrDeltaSet I ⇑(π⁻¹)) :=
    mem_unitFubiniRankings.mp (ufrDeltaSet_mem_unitFubiniRankings I π⁻¹)
  refine (mem_ufrFiber_of_isUnitFubiniRanking hufr).mpr ?_
  rw [ufrParkingOutcome_def, parkingOutcome_ufrDeltaSet_perm_inv hsub hnc, inv_inv]

private theorem ufrFiber_eq_ufrDeltaSet_filter {n : ℕ} {π : Equiv.Perm (Fin n)}
    {β : Fin n → Fin n} (hβ : β ∈ ufrFiber π) :
    let I := Finset.univ.filter fun i : Fin (n - 1) ↦ prefCount β (strand i) = 2
    I ⊆ ascentSet π ∧ IsNonconsecutive I ∧ ufrDeltaSet I ⇑(π⁻¹) = β := by
  intro I
  have hufr := isUnitFubiniRanking_of_mem_ufrFiber hβ
  have hpf := hufr.isUnitIntervalParkingFunction.isParkingFunction
  have hsub : I ⊆ ascentSet π := fun i hi ↦
    (mem_ascentSet_of_prefCount_eq_two hβ (Finset.mem_filter.mp hi).2).2.1
  have hnc : IsNonconsecutive I := by
    refine isNonconsecutive_iff.mpr fun i j hi hj hij ↦ ?_
    have hi2 : prefCount β (strand i) = 2 := (Finset.mem_filter.mp hi).2
    have hj2 : prefCount β (strand j) = 2 := (Finset.mem_filter.mp hj).2
    refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
    · have h0 := (hufr.prefCount_eq_zero_iff (strand j)).mpr
        ⟨strand i, by simpa [val_strand] using h1, hi2⟩
      omega
    · have h0 := (hufr.prefCount_eq_zero_iff (strand i)).mpr
        ⟨strand j, by simpa [val_strand] using h2, hj2⟩
      omega
  refine ⟨hsub, hnc, funext fun k ↦ ?_⟩
  let s : Fin n := π⁻¹ k
  have hsk : π s = k := π.apply_symm_apply k
  by_cases h1 : ∃ i ∈ I, s = strand i
  · obtain ⟨i, hi, his⟩ := h1
    rw [ufrDeltaSet_perm_apply_of_mem_strand hnc π⁻¹ hi (by simp [s, his])]
    have hasc := (mem_ascentSet_of_prefCount_eq_two hβ (Finset.mem_filter.mp hi).2).2.2.1
    have hk_eq : π (strand i) = k := by rw [← his, hsk]
    rw [hk_eq] at hasc
    exact hasc.symm
  · by_cases h2 : ∃ i ∈ I, s = strandSucc i
    · obtain ⟨i, hi, his⟩ := h2
      rw [ufrDeltaSet_perm_apply_of_mem_strandSucc hnc π⁻¹ hi (by simp [s, his])]
      have hasc := (mem_ascentSet_of_prefCount_eq_two hβ (Finset.mem_filter.mp hi).2).2.2.2
      have hk_eq : π (strandSucc i) = k := by rw [← his, hsk]
      rw [hk_eq] at hasc
      exact hasc.symm
    · push Not at h1 h2
      rw [ufrDeltaSet_perm_apply_of_not_adj hnc π⁻¹ h2]
      have hspot : parkingOutcome hpf k = s := parkingOutcome_eq_symm_of_mem_ufrFiber hβ k hpf
      have hle := Fin.le_def.mp (le_parkingOutcome hpf k)
      have hunit :=
        IsUnitIntervalParkingFunction.parkingOutcome_le_add_one hufr.isUnitIntervalParkingFunction k
      rw [hspot] at hle hunit
      rcases hle.eq_or_lt with heq | hlt
      · exact (Fin.ext heq).symm
      · exfalso
        have hi_lt : (β k : ℕ) < n - 1 := by omega
        let i : Fin (n - 1) := ⟨(β k : ℕ), hi_lt⟩
        have hβk_eq : β k = strand i := Fin.ext (by rw [val_strand])
        have hs_eq : s = strandSucc i := Fin.ext (by rw [val_strandSucc]; simp [i]; omega)
        have hlt_spot : β k < parkingOutcome hpf k := by rw [hspot]; exact Fin.lt_def.mpr hlt
        let j : Fin n := (parkingOutcome hpf).symm (β k)
        have hjk : j < k := parkingOutcome_symm_lt_of_lt hpf le_rfl hlt_spot
        have hjs : parkingOutcome hpf j = β k := (parkingOutcome hpf).apply_symm_apply (β k)
        have hlt_cnt : (Finset.univ.filter fun c : Fin n ↦ (β c : ℕ) < i.1).card = i.1 := by
          have h := (isFubiniRanking_iff.mp hufr.isFubiniRanking k).symm
          rwa [show (Finset.univ.filter fun c : Fin n ↦ β c < β k) =
            Finset.univ.filter fun c : Fin n ↦ (β c : ℕ) < i.1 from
              Finset.filter_congr fun c _ ↦ Fin.lt_def] at h
        have hnot_lt : ¬ (β j : ℕ) < i.1 := by
          rw [← parkingOutcome_lt_iff_of_card_lt_eq hpf hlt_cnt j, hjs, hβk_eq, val_strand]
          exact Nat.lt_irrefl i.1
        have hβj_le : (β j : ℕ) ≤ i.1 := by
          have := Fin.le_def.mp (le_parkingOutcome hpf j)
          rwa [hjs, hβk_eq, val_strand] at this
        have hβj_eq : β j = strand i := Fin.ext (by rw [val_strand]; omega)
        have htwo : 2 ≤ prefCount β (strand i) := by
          rw [prefCount_def]
          refine (Finset.card_pair hjk.ne).symm.trans_le (Finset.card_le_card fun c hc ↦ ?_)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc
          rcases hc with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβj_eq⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβk_eq⟩
        have hi_mem : i ∈ I :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm (hufr.prefCount_le_two _) htwo⟩
        exact h2 i hi_mem hs_eq

/-- Characterization of `ufrFiber π`: `α ∈ ufrFiber π` iff `α = ufrDeltaSet I ⇑(π⁻¹)` for
some nonconsecutive `I ⊆ ascentSet π`. -/
theorem mem_ufrFiber_iff_exists_isNonconsecutive {n : ℕ} {π : Equiv.Perm (Fin n)}
    {α : Fin n → Fin n} :
    α ∈ ufrFiber π ↔
      ∃ I : Finset (Fin (n - 1)),
        I ⊆ ascentSet π ∧ IsNonconsecutive I ∧ α = ufrDeltaSet I ⇑(π⁻¹) := by
  constructor
  · intro hα
    obtain ⟨hsub, hnc, heq⟩ := ufrFiber_eq_ufrDeltaSet_filter hα
    exact ⟨_, hsub, hnc, heq.symm⟩
  · rintro ⟨I, hsub, hnc, rfl⟩
    exact ufrDeltaSet_coe_perm_inv_mem_ufrFiber hsub hnc

/-- Explicit bijection between `ufrFiber π` and nonconsecutive subsets of `ascentSet π`. -/
def ufrFiberEquivNonconsecutive {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ufrFiber π ≃ {I : Finset (Fin (n - 1)) // I ⊆ ascentSet π ∧ IsNonconsecutive I} where
  toFun α :=
    ⟨Finset.univ.filter fun i : Fin (n - 1) ↦ prefCount α.1 (strand i) = 2,
      (ufrFiber_eq_ufrDeltaSet_filter α.2).1, (ufrFiber_eq_ufrDeltaSet_filter α.2).2.1⟩
  invFun I := ⟨ufrDeltaSet I.1 ⇑(π⁻¹), ufrDeltaSet_coe_perm_inv_mem_ufrFiber I.2.1 I.2.2⟩
  left_inv α := Subtype.ext (ufrFiber_eq_ufrDeltaSet_filter α.2).2.2
  right_inv I := Subtype.ext (filter_prefCount_eq_two_ufrDeltaSet_perm I.2.2 π⁻¹)

/-- Evaluation of `(ufrFiberEquivNonconsecutive π).symm`. -/
@[simp]
theorem ufrFiberEquivNonconsecutive_symm_apply {n : ℕ} (π : Equiv.Perm (Fin n))
    (I : {I : Finset (Fin (n - 1)) // I ⊆ ascentSet π ∧ IsNonconsecutive I}) :
    ((ufrFiberEquivNonconsecutive π).symm I : Fin n → Fin n) = ufrDeltaSet I.1 ⇑(π⁻¹) := (rfl)

/-- Image description `O⁻¹(π) = {δ_I(π⁻¹) | I ⊆ Asc(π) nonconsecutive}`. -/
theorem ufrFiber_eq_image_nonconsecutive {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (ufrFiber π : Set (Fin n → Fin n)) =
      (fun I ↦ ufrDeltaSet I ⇑(π⁻¹)) ''
        {I : Finset (Fin (n - 1)) | I ⊆ ascentSet π ∧ IsNonconsecutive I} := by
  ext α
  simp only [Finset.mem_coe, Set.mem_image, Set.mem_ofPred_eq,
    mem_ufrFiber_iff_exists_isNonconsecutive]
  exact ⟨fun ⟨I, h1, h2, h3⟩ ↦ ⟨I, ⟨h1, h2⟩, h3.symm⟩,
    fun ⟨I, ⟨h1, h2⟩, h3⟩ ↦ ⟨I, h1, h2, h3.symm⟩⟩

private theorem perm412356_inv_eval :
    ⇑(perm412356⁻¹) = (![1, 2, 3, 0, 4, 5] : Fin 6 → Fin 6) := by
  funext x
  have hvals : (⇑perm412356 : Fin 6 → Fin 6) = ![3, 0, 1, 2, 4, 5] := by
    funext j
    simp only [perm412356_def, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    fin_cases j <;> simp
  have h1 : perm412356 (perm412356⁻¹ x) = x := perm412356.apply_symm_apply x
  have h2 : perm412356 (![1, 2, 3, 0, 4, 5] x) = x := by
    rw [hvals]; fin_cases x <;> decide
  exact perm412356.injective (h1.trans h2.symm)

private theorem ufrDeltaSet_perm412356_helper {I : Finset (Fin 5)} (hI : IsNonconsecutive I)
    (out : Fin 6 → Fin 6)
    (hout : ∀ k : Fin 6,
      (∃ i ∈ I, ((![1, 2, 3, 0, 4, 5] : Fin 6 → Fin 6) k : ℕ) = i.1 + 1 ∧
        (out k : ℕ) = i.1) ∨
      ((∀ i ∈ I, ((![1, 2, 3, 0, 4, 5] : Fin 6 → Fin 6) k : ℕ) ≠ i.1 + 1) ∧
        out k = (![1, 2, 3, 0, 4, 5] : Fin 6 → Fin 6) k)) :
    ufrDeltaSet I ⇑(perm412356⁻¹) = out := by
  funext k
  rcases hout k with ⟨i, hi, hss_k, hout_k⟩ | ⟨hno, hout_k⟩
  · rw [ufrDeltaSet_perm_apply_of_mem_strandSucc hI perm412356⁻¹ hi
        (by rw [perm412356_inv_eval]; exact Fin.ext (by rw [val_strandSucc]; exact hss_k))]
    exact Fin.ext (by rw [val_strand]; exact hout_k.symm)
  · rw [ufrDeltaSet_perm_apply_of_not_adj hI perm412356⁻¹
        (fun i hi heq ↦ hno i hi (by
          rw [perm412356_inv_eval] at heq
          exact (congrArg Fin.val heq).trans (val_strandSucc i))),
      hout_k, perm412356_inv_eval]

/-- Concrete verification of all 8 elements in the fiber `O⁻¹(412356)`. -/
theorem ufrDeltaSet_perm412356_eq :
    ufrDeltaSet (∅ : Finset (Fin 5)) ⇑(perm412356⁻¹) = ![1, 2, 3, 0, 4, 5] ∧
      ufrDeltaSet ({1} : Finset (Fin 5)) ⇑(perm412356⁻¹) = ![1, 1, 3, 0, 4, 5] ∧
      ufrDeltaSet ({2} : Finset (Fin 5)) ⇑(perm412356⁻¹) = ![1, 2, 2, 0, 4, 5] ∧
      ufrDeltaSet ({3} : Finset (Fin 5)) ⇑(perm412356⁻¹) = ![1, 2, 3, 0, 3, 5] ∧
      ufrDeltaSet ({4} : Finset (Fin 5)) ⇑(perm412356⁻¹) = ![1, 2, 3, 0, 4, 4] ∧
      ufrDeltaSet ({1, 3} : Finset (Fin 5)) ⇑(perm412356⁻¹) = ![1, 1, 3, 0, 3, 5] ∧
      ufrDeltaSet ({1, 4} : Finset (Fin 5)) ⇑(perm412356⁻¹) = ![1, 1, 3, 0, 4, 4] ∧
      ufrDeltaSet ({2, 4} : Finset (Fin 5)) ⇑(perm412356⁻¹) = ![1, 2, 2, 0, 4, 4] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact ufrDeltaSet_perm412356_helper (by decide) _ (fun k ↦ by fin_cases k <;> decide)

/-- The fiber `O⁻¹(412356)` has cardinality `8`. -/
theorem card_ufrFiber_perm412356 : (ufrFiber perm412356).card = 8 := by
  have h1 := Fintype.card_congr (ufrFiberEquivNonconsecutive perm412356)
  have h2 := Fintype.card_congr (weakBooleanIntervalsFromEquivNonconsecutive perm412356)
  rw [Fintype.card_coe] at h1 h2
  rw [h1, ← h2, card_weakBooleanIntervalsFrom_perm412356]

end FiberCharacterization

/-! ### Main bijection `UFR_n ≃ B_n` and rank-preserving equivalence -/

section MainBijection

/-- Explicit fiberwise bijection `φ_π : O⁻¹(π) ≃ B_n(π)` between unit Fubini rankings with outcome
`π` and Boolean intervals `[π, w]_R` with minimal element `π`. -/
def ufrFiberEquivWeakBooleanIntervalsFrom {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ufrFiber π ≃ weakBooleanIntervalsFrom π :=
  (ufrFiberEquivNonconsecutive π).trans (weakBooleanIntervalsFromEquivNonconsecutive π).symm

/-- Evaluation of `(ufrFiberEquivWeakBooleanIntervalsFrom π).symm` at `π * simpleSetProd I`. -/
@[simp]
theorem ufrFiberEquivWeakBooleanIntervalsFrom_symm_apply {n : ℕ} (π : Equiv.Perm (Fin n))
    (I : {I : Finset (Fin (n - 1)) // I ⊆ ascentSet π ∧ IsNonconsecutive I}) :
    ((ufrFiberEquivWeakBooleanIntervalsFrom π).symm
        ⟨π * simpleSetProd I.1,
          mem_weakBooleanIntervalsFrom.mpr
            (isWeakBooleanInterval_iff.mpr ⟨I.1, I.2.1, I.2.2, rfl⟩)⟩ :
        Fin n → Fin n) =
      ufrDeltaSet I.1 ⇑(π⁻¹) := by
  change ((ufrFiberEquivNonconsecutive π).symm
    (weakBooleanIntervalsFromEquivNonconsecutive π ⟨π * simpleSetProd I.1, _⟩)).1 = _
  rw [weakBooleanIntervalsFromEquivNonconsecutive_apply_mul, ufrFiberEquivNonconsecutive_symm_apply]

/-- Rank-preserving property of `ufrFiberEquivWeakBooleanIntervalsFrom π`: if `α ∈ ufrFiber π` has
`c` distinct ranks with `c + k = n`, then `[π, φ_π(α)]_R` has rank `k`. -/
theorem isWeakBooleanIntervalOfRank_ufrFiberEquiv {n : ℕ} (π : Equiv.Perm (Fin n))
    (α : ufrFiber π) {k : ℕ} (hk : (Finset.univ.image α.1).card + k = n) :
    IsWeakBooleanIntervalOfRank k π (ufrFiberEquivWeakBooleanIntervalsFrom π α).1 := by
  let I := ufrFiberEquivNonconsecutive π α
  have hα : α.1 = ufrDeltaSet I.1 ⇑(π⁻¹) :=
    (congrArg Subtype.val ((ufrFiberEquivNonconsecutive π).symm_apply_apply α)).symm
  have hsum : (Finset.univ.image α.1).card + I.1.card = n := by
    rw [hα]; exact card_image_ufrDeltaSet_perm_add I.2.2 π⁻¹
  have hcard : I.1.card = k := by omega
  have hw : (ufrFiberEquivWeakBooleanIntervalsFrom π α).1 = π * simpleSetProd I.1 :=
    weakBooleanIntervalsFromEquivNonconsecutive_symm_apply π I
  rw [hw, isWeakBooleanIntervalOfRank_iff]
  exact ⟨I.1, I.2.1, I.2.2, hcard, rfl⟩

private theorem ufrFiberEquivWeakBooleanIntervalsFrom_apply_symm_eq {n : ℕ}
    {v π' w : Equiv.Perm (Fin n)} (hπ' : π' = v) (hw : w ∈ weakBooleanIntervalsFrom v)
    (hmem : ((ufrFiberEquivWeakBooleanIntervalsFrom v).symm ⟨w, hw⟩).1 ∈ ufrFiber π') :
    (ufrFiberEquivWeakBooleanIntervalsFrom π'
      ⟨((ufrFiberEquivWeakBooleanIntervalsFrom v).symm ⟨w, hw⟩).1, hmem⟩).1 = w := by
  rcases hπ' with rfl
  exact congrArg Subtype.val ((ufrFiberEquivWeakBooleanIntervalsFrom π').apply_symm_apply ⟨w, hw⟩)

private theorem mem_ufrFiber_ufrOutcome {n : ℕ} (α : unitFubiniRankings n) :
    α.1 ∈ ufrFiber (ufrOutcome n α) :=
  (mem_ufrFiber_of_isUnitFubiniRanking (mem_unitFubiniRankings.mp α.2)).mpr
    (ufrOutcome_def n α).symm

private theorem ufrOutcome_of_mem_ufrFiber {n : ℕ} {v : Equiv.Perm (Fin n)} {α : Fin n → Fin n}
    (hα : α ∈ ufrFiber v) :
    ufrOutcome n ⟨α, mem_unitFubiniRankings.mpr (isUnitFubiniRanking_of_mem_ufrFiber hα)⟩ = v :=
  (ufrOutcome_def n _).trans
    ((mem_ufrFiber_of_isUnitFubiniRanking (isUnitFubiniRanking_of_mem_ufrFiber hα)).mp hα)

/-- Explicit global bijection `ϕ : UFR_n ≃ B_n` between all unit Fubini rankings of length `n`
and all Boolean intervals `[v, w]_R` in the right weak order on `Equiv.Perm (Fin n)`. -/
noncomputable def ufrEquivWeakBooleanInterval (n : ℕ) :
    unitFubiniRankings n ≃ weakBooleanIntervals n where
  toFun α :=
    let w := ufrFiberEquivWeakBooleanIntervalsFrom (ufrOutcome n α)
      ⟨α.1, mem_ufrFiber_ufrOutcome α⟩
    ⟨(ufrOutcome n α, w.1), mem_weakBooleanIntervals.mpr (mem_weakBooleanIntervalsFrom.mp w.2)⟩
  invFun p :=
    have hp : p.1.2 ∈ weakBooleanIntervalsFrom p.1.1 :=
      mem_weakBooleanIntervalsFrom.mpr (mem_weakBooleanIntervals.mp p.2)
    let α := (ufrFiberEquivWeakBooleanIntervalsFrom p.1.1).symm ⟨p.1.2, hp⟩
    ⟨α.1, mem_unitFubiniRankings.mpr (isUnitFubiniRanking_of_mem_ufrFiber α.2)⟩
  left_inv α := by
    apply Subtype.ext
    dsimp only
    exact congrArg Subtype.val
      ((ufrFiberEquivWeakBooleanIntervalsFrom (ufrOutcome n α)).symm_apply_apply
        ⟨α.1, mem_ufrFiber_ufrOutcome α⟩)
  right_inv p := by
    rcases p with ⟨⟨v, w⟩, hp⟩
    apply Subtype.ext
    dsimp only
    have hw : w ∈ weakBooleanIntervalsFrom v :=
      mem_weakBooleanIntervalsFrom.mpr (mem_weakBooleanIntervals.mp hp)
    let α := (ufrFiberEquivWeakBooleanIntervalsFrom v).symm ⟨w, hw⟩
    have hv := ufrOutcome_of_mem_ufrFiber α.2
    exact Prod.ext hv (ufrFiberEquivWeakBooleanIntervalsFrom_apply_symm_eq hv hw _)

private theorem image_card_eq_of_isWeakBooleanIntervalOfRank {n k : ℕ}
    {v w : Equiv.Perm (Fin n)} (hvw : IsWeakBooleanIntervalOfRank k v w) :
    let hw : w ∈ weakBooleanIntervalsFrom v :=
      mem_weakBooleanIntervalsFrom.mpr
        (isWeakBooleanInterval_iff.mpr
          (let ⟨I, h1, h2, _, h4⟩ := isWeakBooleanIntervalOfRank_iff.mp hvw; ⟨I, h1, h2, h4⟩))
    (Finset.univ.image
      ((ufrFiberEquivWeakBooleanIntervalsFrom v).symm ⟨w, hw⟩).1).card + k = n := by
  intro hw
  obtain ⟨I, hsub, hnc, hcard, rfl⟩ := isWeakBooleanIntervalOfRank_iff.mp hvw
  have hsymm : ((ufrFiberEquivWeakBooleanIntervalsFrom v).symm ⟨v * simpleSetProd I, hw⟩).1 =
      ufrDeltaSet I ⇑(v⁻¹) :=
    ufrFiberEquivWeakBooleanIntervalsFrom_symm_apply v ⟨I, hsub, hnc⟩
  rw [hsymm, ← hcard]
  exact card_image_ufrDeltaSet_perm_add hnc v⁻¹

/-- Rank-preserving bijection (addition form valid for all `n, k : ℕ`): unit Fubini rankings
of length `n` whose distinct-rank count satisfies `(Finset.univ.image α).card + k = n` are in
bijection with Boolean intervals of rank `k` in `W(S_n)`. -/
noncomputable def ufrRankEquivWeakBooleanInterval (n k : ℕ) :
    {α : Fin n → Fin n // α ∈ unitFubiniRankings n ∧ (Finset.univ.image α).card + k = n} ≃
      weakBooleanIntervalsOfRank n k where
  toFun α :=
    let π := ufrOutcome n ⟨α.1, α.2.1⟩
    let hα := mem_ufrFiber_ufrOutcome ⟨α.1, α.2.1⟩
    let w := ufrFiberEquivWeakBooleanIntervalsFrom π ⟨α.1, hα⟩
    ⟨(π, w.1), mem_weakBooleanIntervalsOfRank.mpr
      (isWeakBooleanIntervalOfRank_ufrFiberEquiv π ⟨α.1, hα⟩ α.2.2)⟩
  invFun p :=
    have hp : IsWeakBooleanIntervalOfRank k p.1.1 p.1.2 := mem_weakBooleanIntervalsOfRank.mp p.2
    have hw : p.1.2 ∈ weakBooleanIntervalsFrom p.1.1 :=
      mem_weakBooleanIntervalsFrom.mpr (isWeakBooleanInterval_iff.mpr
        (let ⟨I, h1, h2, _, h4⟩ := isWeakBooleanIntervalOfRank_iff.mp hp; ⟨I, h1, h2, h4⟩))
    let α := (ufrFiberEquivWeakBooleanIntervalsFrom p.1.1).symm ⟨p.1.2, hw⟩
    ⟨α.1, mem_unitFubiniRankings.mpr (isUnitFubiniRanking_of_mem_ufrFiber α.2),
      image_card_eq_of_isWeakBooleanIntervalOfRank hp⟩
  left_inv α := by
    apply Subtype.ext
    dsimp only
    exact congrArg Subtype.val
      ((ufrFiberEquivWeakBooleanIntervalsFrom (ufrOutcome n ⟨α.1, α.2.1⟩)).symm_apply_apply
        ⟨α.1, mem_ufrFiber_ufrOutcome ⟨α.1, α.2.1⟩⟩)
  right_inv p := by
    rcases p with ⟨⟨v, w⟩, hp⟩
    apply Subtype.ext
    dsimp only
    have hp' : IsWeakBooleanIntervalOfRank k v w := mem_weakBooleanIntervalsOfRank.mp hp
    have hw : w ∈ weakBooleanIntervalsFrom v :=
      mem_weakBooleanIntervalsFrom.mpr (isWeakBooleanInterval_iff.mpr
        (let ⟨I, h1, h2, _, h4⟩ := isWeakBooleanIntervalOfRank_iff.mp hp'; ⟨I, h1, h2, h4⟩))
    let α := (ufrFiberEquivWeakBooleanIntervalsFrom v).symm ⟨w, hw⟩
    have hv := ufrOutcome_of_mem_ufrFiber α.2
    exact Prod.ext hv (ufrFiberEquivWeakBooleanIntervalsFrom_apply_symm_eq hv hw _)

/-- Exact `n - k` distinct-rank bijection for `0 < n`: unit Fubini rankings of length `n` with
`n - k` distinct ranks are in bijection with Boolean intervals of rank `k` in `W(S_n)`. -/
noncomputable def ufrDistinctRanksEquivWeakBooleanInterval {n k : ℕ} (hn : 0 < n) :
    {α : Fin n → Fin n // α ∈ unitFubiniRankings n ∧ (Finset.univ.image α).card = n - k} ≃
      weakBooleanIntervalsOfRank n k :=
  have hiff : ∀ α : Fin n → Fin n,
      (Finset.univ.image α).card = n - k ↔ (Finset.univ.image α).card + k = n := fun α ↦ by
    have hpos : 0 < (Finset.univ.image α).card :=
      Finset.card_pos.mpr ⟨α ⟨0, hn⟩, Finset.mem_image_of_mem α (Finset.mem_univ _)⟩
    omega
  (Equiv.subtypeEquivRight fun α ↦ and_congr_right fun _ ↦ hiff α).trans
    (ufrRankEquivWeakBooleanInterval n k)

/-- The number of unit Fubini rankings of length `n` with `(Finset.univ.image α).card + k = n`
equals the number of Boolean intervals of rank `k` in `W(S_n)` (for all `n, k : ℕ`). -/
theorem card_ufrRank_eq_card_weakBooleanIntervalsOfRank (n k : ℕ) :
    ((unitFubiniRankings n).filter fun α ↦ (Finset.univ.image α).card + k = n).card =
      (weakBooleanIntervalsOfRank n k).card := by
  have h1 :
      ((unitFubiniRankings n).filter fun α ↦ (Finset.univ.image α).card + k = n).card =
        Fintype.card {α : Fin n → Fin n //
          α ∈ unitFubiniRankings n ∧ (Finset.univ.image α).card + k = n} := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_filter)
  have h2 := Fintype.card_congr (ufrRankEquivWeakBooleanInterval n k)
  rw [Fintype.card_coe] at h2
  exact h1.trans h2

/-- For `0 < n`, the number of unit Fubini rankings of length `n` with `n - k` distinct ranks
equals the number of Boolean intervals of rank `k` in `W(S_n)`. -/
theorem card_ufrDistinctRanks_eq_card_weakBooleanIntervalsOfRank {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ((unitFubiniRankings n).filter fun α ↦ (Finset.univ.image α).card = n - k).card =
      (weakBooleanIntervalsOfRank n k).card := by
  have h1 :
      ((unitFubiniRankings n).filter fun α ↦ (Finset.univ.image α).card = n - k).card =
        Fintype.card {α : Fin n → Fin n //
          α ∈ unitFubiniRankings n ∧ (Finset.univ.image α).card = n - k} := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_filter)
  have h2 := Fintype.card_congr (ufrDistinctRanksEquivWeakBooleanInterval (k := k) hn)
  rw [Fintype.card_coe] at h2
  exact h1.trans h2

/-- Concrete witness in `W(S_6)`: the rank-3 Boolean interval `[451623, 546132]` corresponds
under the inverse bijection to `(3, 5, 5, 1, 1, 3)` (`![2, 4, 4, 0, 0, 2]`), while the minimal
trivial subinterval `[451623, 451623]` corresponds to `451623⁻¹ = (3, 5, 6, 1, 2, 4)`
(`![2, 4, 5, 0, 1, 3]`). -/
theorem figure1_witness_s6 :
    let p451623 : Equiv.Perm (Fin 6) :=
      { toFun := ![3, 4, 0, 5, 1, 2]
        invFun := ![2, 4, 5, 0, 1, 3]
        left_inv := by decide
        right_inv := by decide }
    let p546132 : Equiv.Perm (Fin 6) :=
      { toFun := ![4, 3, 5, 0, 2, 1]
        invFun := ![3, 5, 4, 1, 0, 2]
        left_inv := by decide
        right_inv := by decide }
    IsWeakBooleanIntervalOfRank 3 p451623 p546132 ∧
      IsWeakBooleanIntervalOfRank 0 p451623 p451623 ∧
      ((ufrDistinctRanksEquivWeakBooleanInterval (n := 6) (k := 0) (by decide)).symm
          ⟨(p451623, p451623), mem_weakBooleanIntervalsOfRank.mpr
            (isWeakBooleanIntervalOfRank_zero_self p451623)⟩).1 =
        (![2, 4, 5, 0, 1, 3] : Fin 6 → Fin 6) ∧
      (∀ h3 : IsWeakBooleanIntervalOfRank 3 p451623 p546132,
        ((ufrDistinctRanksEquivWeakBooleanInterval (n := 6) (k := 3) (by decide)).symm
            ⟨(p451623, p546132), mem_weakBooleanIntervalsOfRank.mpr h3⟩).1 =
          (![2, 4, 4, 0, 0, 2] : Fin 6 → Fin 6)) := by
  extract_lets p451623 p546132
  have hs : ∀ t : Fin 5, (strand t : Fin 6) = ⟨t.1, Nat.lt_succ_of_lt t.isLt⟩ :=
    fun t ↦ Fin.ext (by simp [val_strand])
  have hss : ∀ t : Fin 5, (strandSucc t : Fin 6) = ⟨t.1 + 1, Nat.succ_lt_succ t.isLt⟩ :=
    fun t ↦ Fin.ext (by simp [val_strandSucc])
  let I : Finset (Fin 5) := {0, 2, 4}
  have hasc : I ⊆ ascentSet p451623 := fun j hj ↦ by
    rw [mem_ascentSet, Fin.lt_def]
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> rw [hs, hss] <;> decide
  have hnc : IsNonconsecutive I := by decide
  have hmul : p451623 * simpleSetProd I = p546132 := by
    have hprod : simpleSetProd (n := 6) I =
        transposition (n := 6) 0 * (transposition (n := 6) 2 * transposition (n := 6) 4) := by
      have hnc24 : IsNonconsecutive ({2, 4} : Finset (Fin 5)) := by decide
      change simpleSetProd (n := 6) ({0, 2, 4} : Finset (Fin 5)) = _
      rw [show ({0, 2, 4} : Finset (Fin 5)) = insert 0 {2, 4} from rfl,
        simpleSetProd_insert_of_isNonconsecutive (by decide) hnc,
        show ({2, 4} : Finset (Fin 5)) = insert 2 {4} from rfl,
        simpleSetProd_insert_of_isNonconsecutive (by decide) hnc24,
        simpleSetProd_singleton]
    refine Equiv.ext fun x ↦ ?_
    simp only [hprod, Equiv.Perm.mul_apply, transposition_eq_swap, Equiv.swap_apply_def, hs, hss]
    fin_cases x <;> decide
  have hbool3 : IsWeakBooleanIntervalOfRank 3 p451623 p546132 :=
    isWeakBooleanIntervalOfRank_iff.mpr ⟨I, hasc, hnc, by decide, hmul.symm⟩
  have hsymm_eq : ∀ {k : ℕ} {w : Equiv.Perm (Fin 6)} {I' : Finset (Fin 5)}
      (hsub : I' ⊆ ascentSet p451623) (hnc' : IsNonconsecutive I')
      (hw : p451623 * simpleSetProd I' = w) (hk : IsWeakBooleanIntervalOfRank k p451623 w),
      ((ufrDistinctRanksEquivWeakBooleanInterval (n := 6) (k := k) (by decide)).symm
          ⟨(p451623, w), mem_weakBooleanIntervalsOfRank.mpr hk⟩).1 =
        ufrDeltaSet I' ⇑(p451623⁻¹) := by
    intro k w I' hsub hnc' hw _
    have heq := ufrFiberEquivWeakBooleanIntervalsFrom_symm_apply p451623 ⟨I', hsub, hnc'⟩
    have hsub_pt : (⟨w, mem_weakBooleanIntervalsFrom.mpr
          (isWeakBooleanInterval_iff.mpr ⟨I', hsub, hnc', hw.symm⟩)⟩ :
          weakBooleanIntervalsFrom p451623) =
        ⟨p451623 * simpleSetProd I', mem_weakBooleanIntervalsFrom.mpr
          (isWeakBooleanInterval_iff.mpr ⟨I', hsub, hnc', rfl⟩)⟩ := Subtype.ext hw.symm
    change ((ufrFiberEquivWeakBooleanIntervalsFrom p451623).symm ⟨w, _⟩).1 = _
    exact (congrArg (fun x ↦
      ((ufrFiberEquivWeakBooleanIntervalsFrom p451623).symm x).1) hsub_pt).trans heq
  refine ⟨hbool3, isWeakBooleanIntervalOfRank_zero_self p451623, ?_, fun _ ↦ ?_⟩
  · rw [hsymm_eq (Finset.empty_subset _) (isNonconsecutive_empty _)
        (by rw [simpleSetProd_empty, mul_one]) (isWeakBooleanIntervalOfRank_zero_self _),
      ufrDeltaSet_empty]
    rfl
  · have hp_inv : ∀ x : Fin 6, p451623⁻¹ x = (![2, 4, 5, 0, 1, 3] : Fin 6 → Fin 6) x := fun x ↦
      Equiv.Perm.inv_eq_iff_eq.mpr (by fin_cases x <;> rfl)
    have hI_mem : ∀ i : Fin 5, i ∈ I → i = 0 ∨ i = 2 ∨ i = 4 := by decide
    have hnot : ∀ k ∈ ({0, 1, 3} : Finset (Fin 6)),
        ∀ i ∈ I, p451623⁻¹ k ≠ strandSucc i := fun k hk i hi ↦ by
      rw [hp_inv, hss]
      fin_cases hk <;> rcases hI_mem i hi with rfl | rfl | rfl <;> decide
    rw [hsymm_eq hasc hnc hmul hbool3]
    funext k
    fin_cases k
    · exact ufrDeltaSet_perm_apply_of_not_adj hnc p451623⁻¹ (hnot 0 (by decide))
    · exact ufrDeltaSet_perm_apply_of_not_adj hnc p451623⁻¹ (hnot 1 (by decide))
    · rw [ufrDeltaSet_perm_apply_of_mem_strandSucc hnc p451623⁻¹ (i := 4) (by decide)
        (by rw [hp_inv, hss]; rfl), hs]; rfl
    · exact ufrDeltaSet_perm_apply_of_not_adj hnc p451623⁻¹ (hnot 3 (by decide))
    · rw [ufrDeltaSet_perm_apply_of_mem_strandSucc hnc p451623⁻¹ (i := 0) (by decide)
        (by rw [hp_inv, hss]; rfl), hs]; rfl
    · rw [ufrDeltaSet_perm_apply_of_mem_strandSucc hnc p451623⁻¹ (i := 2) (by decide)
        (by rw [hp_inv, hss]; rfl), hs]; rfl

end MainBijection

end Papers.arxiv_2306_14734

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel McGinnis, "Ehrhart positivity for a
   certain class of panhandle matroids", arXiv:2303.04113, https://arxiv.org/abs/2303.04113.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04113.PanhandleCombSets
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort

/-!
# Cycle Splitting, Merging, and Explicit Ordered-Cycle Constructors

This module provides constructive cycle-surgery operations on permutations `Equiv.Perm (Fin n)` and
`CycleOrderedWeightedPerm n` used in the injective proof of Theorem 4.3
of Daniel McGinnis, *Ehrhart positivity for a certain class of panhandle matroids*
(`arXiv:2303.04113`).

## Main declarations

- `Papers.arxiv_2303_04113.Combinatorics.panhandleCycleCap_one`:
  simplified capacity `#C - 1` vs `#C` when `cInit = fun _ ↦ 1`.
- `Papers.arxiv_2303_04113.Combinatorics.mkCOWPOfOrderedCycles`:
  explicit constructor of `CycleOrderedWeightedPerm n` from an ordered cycle tuple.
- `Papers.arxiv_2303_04113.Combinatorics.orderRankInFinset`,
  `Papers.arxiv_2303_04113.Combinatorics.nthSmallestInFinset`:
  order rank and `(d + 1)`-th smallest element inside a `Finset (Fin n)`.
- `Papers.arxiv_2303_04113.Combinatorics.splitCyclePerm`:
  involutive cycle-splitting / cycle-merging operation `σ * Equiv.swap a b` together with exact
  orbit decomposition lemmas (`permCycleOfElem_splitCyclePerm_left`,
  `permCycleOfElem_splitCyclePerm_right`, `permCycles_splitCyclePerm`).

## Source correspondence

In `main.tex` (Section 4):

- Theorem 4.3 (`\label{thm:positivity}`, lines 502–567):
  `Combinatorics.panhandleCycleCap_one`, `Combinatorics.nonempty_panhandleS1_zero`,
  `Combinatorics.nonempty_panhandleS1_one`, `Combinatorics.splitCyclePerm`.

## Formalization Notes

None (the Theorem 4.3 `k = n - 1, m = 2` erratum is repaired in
`Papers.arxiv_2303_04113.EhrhartPositivity`).
-/

@[expose] public section

namespace Papers.arxiv_2303_04113

open Finset

namespace Combinatorics

/-- Simplified capacity formula `panhandleCycleCap` when `cInit = fun _ ↦ 1`: equals `#C - 1` if
`C` contains both `elemPrev n hn` and `elemLast n hn`, and `#C` otherwise. -/
lemma panhandleCycleCap_one {n : ℕ} (hn : 2 ≤ n) (C : Finset (Fin n)) :
    panhandleCycleCap hn (fun _ ↦ 1) C =
      if elemPrev n hn ∈ C ∧ elemLast n hn ∈ C then #C - 1 else #C := by
  let Cinit := C.filter (fun j : Fin n ↦ j.val < n - 2)
  let Ctail := C.filter (fun j : Fin n ↦ ¬ j.val < n - 2)
  have hpart : #Cinit + #Ctail = #C := by
    change #(C.filter (fun j : Fin n ↦ j.val < n - 2)) +
      #(C.filter (fun j : Fin n ↦ ¬ j.val < n - 2)) = #C
    exact Finset.card_filter_add_card_filter_not _
  have hsum : ∑ j ∈ C, cInitOnFin (fun _ ↦ 1) j = #Cinit := by
    calc ∑ j ∈ C, cInitOnFin (fun _ ↦ 1) j
        = ∑ j ∈ C, if j.val < n - 2 then 1 else 0 :=
          Finset.sum_congr rfl fun j _ ↦ by simp [cInitOnFin_def]
      _ = #Cinit := by simp [Cinit, Finset.sum_boole]
  have htail_eq : Ctail = C ∩ {elemPrev n hn, elemLast n hn} := by
    ext j
    have := j.isLt
    have : 2 ≤ n := hn
    simp only [Ctail, Finset.mem_filter, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
      Fin.ext_iff, elemPrev_def, elemLast_def]
    exact ⟨fun ⟨hj, h⟩ ↦ ⟨hj, by omega⟩, fun ⟨hj, h⟩ ↦ ⟨hj, by omega⟩⟩
  rw [panhandleCycleCap_def, hsum]
  by_cases hp : elemPrev n hn ∈ C
  · by_cases hl : elemLast n hn ∈ C
    · have hpair : C ∩ {elemPrev n hn, elemLast n hn} = {elemPrev n hn, elemLast n hn} := by
        ext j; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
      have hct : #Ctail = 2 := by
        rw [htail_eq, hpair, Finset.card_pair (elemPrev_ne_elemLast hn)]
      simp only [hp, hl, true_or, and_self, ite_true]
      omega
    · have hsing : C ∩ {elemPrev n hn, elemLast n hn} = {elemPrev n hn} := by
        ext j; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hjC, h⟩ ↦ h.elim id (fun hjl ↦ absurd (hjl ▸ hjC) hl),
          fun h ↦ ⟨h ▸ hp, Or.inl h⟩⟩
      have hct : #Ctail = 1 := by rw [htail_eq, hsing, Finset.card_singleton]
      simp only [hp, hl, true_or, and_false, ite_true, ite_false]
      omega
  · by_cases hl : elemLast n hn ∈ C
    · have hsing : C ∩ {elemPrev n hn, elemLast n hn} = {elemLast n hn} := by
        ext j; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hjC, h⟩ ↦ h.elim (fun hjp ↦ absurd (hjp ▸ hjC) hp) id,
          fun h ↦ ⟨h ▸ hl, Or.inr h⟩⟩
      have hct : #Ctail = 1 := by rw [htail_eq, hsing, Finset.card_singleton]
      simp only [hp, hl, or_true, false_and, ite_true, ite_false]
      omega
    · have hemp : C ∩ {elemPrev n hn, elemLast n hn} = ∅ := by
        ext j; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        intro hjC h; rcases h with rfl | rfl <;> contradiction
      have hct : #Ctail = 0 := by rw [htail_eq, hemp, Finset.card_empty]
      simp only [hp, hl, or_self, and_self, ite_false]
      omega

/-- Constructs a `CycleOrderedWeightedPerm n` from a permutation `σ`, an explicit injective
enumeration `cyc : Fin m → Finset (Fin n)` of its cycles whose last entry `cyc (m - 1)` is the
cycle of `0`, and a cycle weight function `w` (automatically zeroed outside `permCycles σ`). -/
noncomputable def mkCOWPOfOrderedCycles {n m : ℕ} (hn0 : 0 < n) (hm0 : 0 < m)
    (σ : Equiv.Perm (Fin n))
    (cyc : Fin m → Finset (Fin n))
    (hmem : ∀ j, cyc j ∈ permCycles σ)
    (hinj : Function.Injective cyc)
    (hcard : #(permCycles σ) = m)
    (hlast : cyc ⟨m - 1, Nat.sub_lt hm0 Nat.one_pos⟩ = permCycleOfElem σ ⟨0, hn0⟩)
    (w : Finset (Fin n) → ℕ) : CycleOrderedWeightedPerm n :=
  let e : Fin m ≃ permCycles σ :=
    Equiv.ofBijective (fun j ↦ ⟨cyc j, hmem j⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun a b h ↦ hinj (congr_arg Subtype.val h),
          by rw [Fintype.card_fin, Fintype.card_coe]; exact hcard.symm⟩)
  let eCard : Fin #(permCycles σ) ≃ Fin m := finCongr hcard
  let p : Equiv.Perm (Fin #(permCycles σ)) :=
    eCard.trans (e.trans (permSortedCycleEquiv σ).symm)
  { perm := σ
    orderPerm := p
    last_eq_zero := fun hpos ↦ by
      apply permSortedCycle_injective σ
      have h1 : permSortedCycle σ (p ⟨#(permCycles σ) - 1, Nat.sub_lt hpos Nat.one_pos⟩) =
          cyc ⟨m - 1, Nat.sub_lt hm0 Nat.one_pos⟩ := by
        dsimp [p, e, eCard]
        have hsub :
            (⟨cyc ⟨#(permCycles σ) - 1, by rw [← hcard]; exact Nat.sub_lt hpos Nat.one_pos⟩,
              hmem _⟩ : permCycles σ) =
            ⟨cyc ⟨m - 1, Nat.sub_lt hm0 Nat.one_pos⟩, hmem _⟩ := by
          ext1; congr 1; simp [hcard]
        rw [hsub]
        exact congr_arg Subtype.val ((permSortedCycleEquiv σ).apply_symm_apply _)
      rw [h1, hlast, permSortedCycle_zero_eq_permCycleOfElem_zero σ hn0 hpos]
    weight := fun C ↦ if C ∈ permCycles σ then w C else 0
    weight_eq_zero_of_notMem := fun C hC ↦ ite_eq_right hC }

@[simp]
theorem perm_mkCOWPOfOrderedCycles {n m : ℕ} (hn0 : 0 < n) (hm0 : 0 < m)
    (σ : Equiv.Perm (Fin n)) (cyc : Fin m → Finset (Fin n))
    (hmem : ∀ j, cyc j ∈ permCycles σ) (hinj : Function.Injective cyc)
    (hcard : #(permCycles σ) = m)
    (hlast : cyc ⟨m - 1, Nat.sub_lt hm0 Nat.one_pos⟩ = permCycleOfElem σ ⟨0, hn0⟩)
    (w : Finset (Fin n) → ℕ) :
    (mkCOWPOfOrderedCycles hn0 hm0 σ cyc hmem hinj hcard hlast w).perm = σ := rfl

@[simp]
theorem weight_mkCOWPOfOrderedCycles {n m : ℕ} (hn0 : 0 < n) (hm0 : 0 < m)
    (σ : Equiv.Perm (Fin n)) (cyc : Fin m → Finset (Fin n))
    (hmem : ∀ j, cyc j ∈ permCycles σ) (hinj : Function.Injective cyc)
    (hcard : #(permCycles σ) = m)
    (hlast : cyc ⟨m - 1, Nat.sub_lt hm0 Nat.one_pos⟩ = permCycleOfElem σ ⟨0, hn0⟩)
    (w : Finset (Fin n) → ℕ) (C : Finset (Fin n)) :
    (mkCOWPOfOrderedCycles hn0 hm0 σ cyc hmem hinj hcard hlast w).weight C =
      if C ∈ permCycles σ then w C else 0 := rfl

lemma orderedCycle_mkCOWPOfOrderedCycles {n m : ℕ} (hn0 : 0 < n) (hm0 : 0 < m)
    (σ : Equiv.Perm (Fin n)) (cyc : Fin m → Finset (Fin n))
    (hmem : ∀ j, cyc j ∈ permCycles σ) (hinj : Function.Injective cyc)
    (hcard : #(permCycles σ) = m)
    (hlast : cyc ⟨m - 1, Nat.sub_lt hm0 Nat.one_pos⟩ = permCycleOfElem σ ⟨0, hn0⟩)
    (w : Finset (Fin n) → ℕ) (j : Fin #(permCycles σ)) :
    (mkCOWPOfOrderedCycles hn0 hm0 σ cyc hmem hinj hcard hlast w).orderedCycle j =
      cyc (finCongr hcard j) :=
  congr_arg Subtype.val ((permSortedCycleEquiv σ).apply_symm_apply _)

lemma totalWeight_mkCOWPOfOrderedCycles {n m : ℕ} (hn0 : 0 < n) (hm0 : 0 < m)
    (σ : Equiv.Perm (Fin n)) (cyc : Fin m → Finset (Fin n))
    (hmem : ∀ j, cyc j ∈ permCycles σ) (hinj : Function.Injective cyc)
    (hcard : #(permCycles σ) = m)
    (hlast : cyc ⟨m - 1, Nat.sub_lt hm0 Nat.one_pos⟩ = permCycleOfElem σ ⟨0, hn0⟩)
    (w : Finset (Fin n) → ℕ) :
    (mkCOWPOfOrderedCycles hn0 hm0 σ cyc hmem hinj hcard hlast w).totalWeight =
      ∑ j : Fin m, w (cyc j) := by
  let x := mkCOWPOfOrderedCycles hn0 hm0 σ cyc hmem hinj hcard hlast w
  rw [CycleOrderedWeightedPerm.totalWeight_def, ← x.sum_orderedCycle]
  have hsum : ∑ j : Fin #(permCycles σ), x.weight (x.orderedCycle j) =
      ∑ j : Fin #(permCycles σ), w (cyc (finCongr hcard j)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [orderedCycle_mkCOWPOfOrderedCycles]
    dsimp [x, mkCOWPOfOrderedCycles]
    rw [ite_eq_left (hmem _)]
  exact hsum.trans (Equiv.sum_comp (finCongr hcard) (fun j ↦ w (cyc j)))

section
attribute [local instance] Equiv.Perm.instDecidablePredIsDescentAt

/-- Descent count of `x : CycleOrderedWeightedPerm n` expressed directly as the number of adjacent
decreases in `x.orderedCycleMin`. -/
lemma descentCount_eq_card_orderedCycleMin {n : ℕ} (x : CycleOrderedWeightedPerm n) :
    x.descentCount =
      #{i : Fin (#(permCycles x.perm) - 1) |
        x.orderedCycleMin ⟨i.val + 1, by omega⟩ < x.orderedCycleMin ⟨i.val, by omega⟩} := by
  rw [CycleOrderedWeightedPerm.descentCount_def, Equiv.Perm.descentCount_def,
    Equiv.Perm.descentSet_def]
  refine Finset.card_bij
    (fun j hj ↦
      (⟨j.val, by
        obtain ⟨hlt, _⟩ := (x.isDescentAt_orderPerm_iff j).mp (Finset.mem_filter.mp hj).2
        omega⟩ : Fin (#(permCycles x.perm) - 1)))
    (fun j hj ↦ by
      obtain ⟨_, hdec⟩ := (x.isDescentAt_orderPerm_iff j).mp (Finset.mem_filter.mp hj).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hdec)
    (fun a _ b _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun i hi ↦ by
      have hdec := (Finset.mem_filter.mp hi).2
      have hi_lt := i.isLt
      have hlt_card : i.val + 1 < #(permCycles x.perm) := by omega
      refine ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
      exact (x.isDescentAt_orderPerm_iff ⟨i.val, by omega⟩).mpr ⟨hlt_card, hdec⟩)

end

lemma descentCount_mkCOWPOfOrderedCycles {n m : ℕ} (hn0 : 0 < n) (hm0 : 0 < m)
    (σ : Equiv.Perm (Fin n)) (cyc : Fin m → Finset (Fin n))
    (hmem : ∀ j, cyc j ∈ permCycles σ) (hinj : Function.Injective cyc)
    (hcard : #(permCycles σ) = m)
    (hlast : cyc ⟨m - 1, Nat.sub_lt hm0 Nat.one_pos⟩ = permCycleOfElem σ ⟨0, hn0⟩)
    (w : Finset (Fin n) → ℕ) :
    (mkCOWPOfOrderedCycles hn0 hm0 σ cyc hmem hinj hcard hlast w).descentCount =
      #{i : Fin (m - 1) |
        (cyc ⟨i.val + 1, by omega⟩).min' (nonempty_of_mem_permCycles (hmem _)) <
          (cyc ⟨i.val, by omega⟩).min' (nonempty_of_mem_permCycles (hmem _))} := by
  let x := mkCOWPOfOrderedCycles hn0 hm0 σ cyc hmem hinj hcard hlast w
  have hcard_x : #(permCycles x.perm) = m := hcard
  rw [descentCount_eq_card_orderedCycleMin x]
  refine Finset.card_bij
    (fun (i : Fin (#(permCycles x.perm) - 1)) _ ↦
      (⟨i.val, by have := i.isLt; omega⟩ : Fin (m - 1)))
    (fun i hi ↦ by
      have hdec := (Finset.mem_filter.mp hi).2
      have h1 : x.orderedCycle ⟨i.val + 1, by omega⟩ = cyc ⟨i.val + 1, by omega⟩ :=
        orderedCycle_mkCOWPOfOrderedCycles hn0 hm0 σ cyc hmem hinj hcard hlast w _
      have h2 : x.orderedCycle ⟨i.val, by omega⟩ = cyc ⟨i.val, by omega⟩ :=
        orderedCycle_mkCOWPOfOrderedCycles hn0 hm0 σ cyc hmem hinj hcard hlast w _
      simp only [← x.min'_orderedCycle, h1, h2] at hdec
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hdec)
    (fun a _ b _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun i hi ↦ by
      have hdec := (Finset.mem_filter.mp hi).2
      refine ⟨⟨i.val, by have := i.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
      have h1 : x.orderedCycle ⟨i.val + 1, by omega⟩ = cyc ⟨i.val + 1, by omega⟩ :=
        orderedCycle_mkCOWPOfOrderedCycles hn0 hm0 σ cyc hmem hinj hcard hlast w _
      have h2 : x.orderedCycle ⟨i.val, by omega⟩ = cyc ⟨i.val, by omega⟩ :=
        orderedCycle_mkCOWPOfOrderedCycles hn0 hm0 σ cyc hmem hinj hcard hlast w _
      simp only [← x.min'_orderedCycle, h1, h2]
      exact hdec)

/-- Standard full cycle `(0 1 … n - 1)` on `Fin n` (`0 < n`). -/
def finCyclePerm (n : ℕ) (hn0 : 0 < n) : Equiv.Perm (Fin n) where
  toFun i := ⟨(i.val + 1) % n, Nat.mod_lt _ hn0⟩
  invFun i := ⟨(i.val + (n - 1)) % n, Nat.mod_lt _ hn0⟩
  left_inv i := Fin.ext (by
    dsimp only
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show i.val + 1 + (n - 1) = i.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])
  right_inv i := Fin.ext (by
    dsimp only
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show i.val + (n - 1) + 1 = i.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])

lemma finCyclePerm_pow_zero {n : ℕ} (hn0 : 0 < n) (s : ℕ) (hs : s < n) :
    (finCyclePerm n hn0 ^ s) ⟨0, hn0⟩ = ⟨s, hs⟩ := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have hs' : s < n := by omega
    rw [pow_succ', Equiv.Perm.mul_apply, ih hs']
    ext; dsimp [finCyclePerm]; exact Nat.mod_eq_of_lt hs

lemma permCycleOfElem_finCyclePerm_zero {n : ℕ} (hn0 : 0 < n) :
    permCycleOfElem (finCyclePerm n hn0) ⟨0, hn0⟩ = Finset.univ := by
  ext y; simp only [mem_permCycleOfElem_iff, Finset.mem_univ, iff_true]
  exact ⟨(y.val : ℤ), by
    rw [zpow_natCast, finCyclePerm_pow_zero hn0 y.val y.isLt]⟩

lemma permCycles_finCyclePerm {n : ℕ} (hn0 : 0 < n) :
    permCycles (finCyclePerm n hn0) = {Finset.univ} := by
  ext C; simp only [mem_permCycles_iff, Finset.mem_singleton]
  refine ⟨?_, fun h ↦ ⟨⟨0, hn0⟩, (permCycleOfElem_finCyclePerm_zero hn0).trans h.symm⟩⟩
  rintro ⟨x, rfl⟩
  have h0x : (finCyclePerm n hn0).SameCycle ⟨0, hn0⟩ x :=
    (mem_permCycleOfElem_iff _).mp
      (by rw [permCycleOfElem_finCyclePerm_zero]; exact Finset.mem_univ x)
  exact ((permCycleOfElem_eq_iff _).mpr h0x.symm).trans (permCycleOfElem_finCyclePerm_zero hn0)

/-- Two-cycle permutation `(0 1 … n - 2)(n - 1)` on `Fin n` (`3 ≤ n`). -/
def twoBlockCyclePerm (n : ℕ) (hn : 3 ≤ n) : Equiv.Perm (Fin n) where
  toFun i :=
    if h : i.val < n - 1 then
      ⟨(i.val + 1) % (n - 1), by have := Nat.mod_lt (i.val + 1) (by omega : 0 < n - 1); omega⟩
    else i
  invFun i :=
    if h : i.val < n - 1 then
      ⟨(i.val + (n - 2)) % (n - 1), by
        have := Nat.mod_lt (i.val + (n - 2)) (by omega : 0 < n - 1); omega⟩
    else i
  left_inv i := by
    dsimp only
    split_ifs with h1 h2
    · ext; dsimp only
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show i.val + 1 + (n - 2) = i.val + (n - 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt h1]
    · exfalso; apply h2; dsimp only; exact (Nat.mod_lt _ (by omega : 0 < n - 1))
    · rfl
  right_inv i := by
    dsimp only
    split_ifs with h1 h2
    · ext; dsimp only
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show i.val + (n - 2) + 1 = i.val + (n - 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt h1]
    · exfalso; apply h2; dsimp only; exact (Nat.mod_lt _ (by omega : 0 < n - 1))
    · rfl

lemma twoBlockCyclePerm_pow_zero {n : ℕ} (hn : 3 ≤ n) (s : ℕ) (hs : s < n - 1) :
    (twoBlockCyclePerm n hn ^ s) ⟨0, by omega⟩ = ⟨s, by omega⟩ := by
  induction s with
  | zero => rfl
  | succ s ih =>
    have hs' : s < n - 1 := by omega
    rw [pow_succ', Equiv.Perm.mul_apply, ih hs']
    ext; dsimp [twoBlockCyclePerm]; rw [dite_eq_left hs']; dsimp only; exact Nat.mod_eq_of_lt hs

lemma permCycleOfElem_twoBlockCyclePerm_zero {n : ℕ} (hn : 3 ≤ n) :
    permCycleOfElem (twoBlockCyclePerm n hn) ⟨0, by omega⟩ =
      Finset.univ.erase (elemLast n (by omega)) := by
  ext y
  simp only [mem_permCycleOfElem_iff, Finset.mem_erase, Finset.mem_univ, and_true, elemLast_def]
  refine ⟨?_, fun hy ↦ ⟨(y.val : ℤ), by
    have hne : y.val ≠ n - 1 := fun h ↦ hy (Fin.ext h)
    have hlt : y.val < n - 1 := by have := y.isLt; omega
    rw [zpow_natCast, twoBlockCyclePerm_pow_zero hn y.val hlt]⟩⟩
  rintro ⟨k, hk⟩ hy_eq
  have hstep : ∀ z : Fin n, z.val < n - 1 → (twoBlockCyclePerm n hn z).val < n - 1 := by
    intro z hz; dsimp [twoBlockCyclePerm]; rw [dite_eq_left hz]; dsimp only
    exact Nat.mod_lt _ (by omega : 0 < n - 1)
  have hstep_inv : ∀ z : Fin n, z.val < n - 1 → ((twoBlockCyclePerm n hn)⁻¹ z).val < n - 1 := by
    intro z hz; dsimp [twoBlockCyclePerm, Equiv.Perm.inv_def]; rw [dite_eq_left hz]; dsimp only
    exact Nat.mod_lt _ (by omega : 0 < n - 1)
  have hfix : ∀ r : ℤ, ((twoBlockCyclePerm n hn ^ r) ⟨0, by omega⟩).val < n - 1 := by
    intro r
    induction r using Int.induction_on with
    | zero => simp; omega
    | succ r ih =>
      rw [add_comm (r : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]; exact hstep _ ih
    | pred r ih =>
      rw [show -(r : ℤ) - 1 = -1 + -(r : ℤ) by omega, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
      exact hstep_inv _ ih
  have hlt := hfix k
  rw [hk, hy_eq] at hlt; dsimp at hlt; omega

lemma permCycleOfElem_twoBlockCyclePerm_last {n : ℕ} (hn : 3 ≤ n) :
    permCycleOfElem (twoBlockCyclePerm n hn) (elemLast n (by omega)) =
      {elemLast n (by omega)} := by
  ext y
  simp only [mem_permCycleOfElem_iff, Finset.mem_singleton]
  refine ⟨?_, fun h ↦ h ▸ Equiv.Perm.SameCycle.refl _ _⟩
  rintro ⟨k, hk⟩
  have hne_lt : ¬ (elemLast n (by omega)).val < n - 1 := by simp [elemLast_def]
  have hstep : twoBlockCyclePerm n hn (elemLast n (by omega)) = elemLast n (by omega) := by
    dsimp [twoBlockCyclePerm]; rw [dite_eq_right hne_lt]
  have hstep_inv : (twoBlockCyclePerm n hn)⁻¹ (elemLast n (by omega)) = elemLast n (by omega) := by
    dsimp [twoBlockCyclePerm, Equiv.Perm.inv_def]; rw [dite_eq_right hne_lt]
  have hfix : ∀ r : ℤ, (twoBlockCyclePerm n hn ^ r) (elemLast n (by omega)) =
      elemLast n (by omega) := by
    intro r
    induction r using Int.induction_on with
    | zero => rfl
    | succ r ih =>
      rw [add_comm (r : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih, hstep]
    | pred r ih =>
      rw [show -(r : ℤ) - 1 = -1 + -(r : ℤ) by omega, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
        ih, hstep_inv]
  exact hk.symm.trans (hfix k)

lemma permCycles_twoBlockCyclePerm {n : ℕ} (hn : 3 ≤ n) :
    permCycles (twoBlockCyclePerm n hn) =
      {Finset.univ.erase (elemLast n (by omega)), {elemLast n (by omega)}} := by
  ext C; simp only [mem_permCycles_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩
    by_cases hx : x = elemLast n (by omega)
    · subst hx; exact Or.inr (permCycleOfElem_twoBlockCyclePerm_last hn)
    · left
      have h0x : (twoBlockCyclePerm n hn).SameCycle ⟨0, by omega⟩ x :=
        (mem_permCycleOfElem_iff _).mp (by
          rw [permCycleOfElem_twoBlockCyclePerm_zero hn]
          exact Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩)
      exact ((permCycleOfElem_eq_iff _).mpr h0x.symm).trans
        (permCycleOfElem_twoBlockCyclePerm_zero hn)
  · rintro (rfl | rfl)
    · exact ⟨⟨0, by omega⟩, permCycleOfElem_twoBlockCyclePerm_zero hn⟩
    · exact ⟨elemLast n (by omega), permCycleOfElem_twoBlockCyclePerm_last hn⟩

/-- For `m ≤ 1`, the panhandle combinatorial set `panhandleS3 k hn cInit m` is empty. -/
lemma panhandleS3_eq_empty_of_le_one (k : ℕ) {n m : ℕ} (hn : 2 ≤ n)
    (cInit : Fin (n - 2) → ℕ) (hm : m ≤ 1) :
    panhandleS3 k hn cInit m = ∅ := by
  rw [panhandleS3_def, Finset.filter_eq_empty_iff]
  intro x hx hcond
  obtain ⟨hcyc, _⟩ := mem_cowpOfTypeFinset_iff.mp hx
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hpos : 0 < #(permCycles x.perm) := permCycles_pos x.perm
  have hm1 : m = 1 := by omega
  have hcard1 : #(permCycles x.perm) = 1 := hcyc.trans hm1
  obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp hcard1
  have hp_eq : permCycleOfElem x.perm (elemPrev n hn) = c₀ :=
    Finset.mem_singleton.mp (hc₀ ▸ permCycleOfElem_mem_permCycles _ _)
  have hl_eq : permCycleOfElem x.perm (elemLast n hn) = c₀ :=
    Finset.mem_singleton.mp (hc₀ ▸ permCycleOfElem_mem_permCycles _ _)
  exact hcond.2.1 (hp_eq.trans hl_eq.symm)

/-- For `m ≤ 1`, the panhandle combinatorial set `panhandleS4 k hn cInit m` is empty. -/
lemma panhandleS4_eq_empty_of_le_one (k : ℕ) {n m : ℕ} (hn : 2 ≤ n)
    (cInit : Fin (n - 2) → ℕ) (hm : m ≤ 1) :
    panhandleS4 k hn cInit m = ∅ := by
  simp [panhandleS4_def, show ¬ (1 < m) by omega]

/-- Nonemptiness of `S₁` at `m = 0` for all `2 ≤ n` and `k < n`. -/
lemma nonempty_panhandleS1_zero {k n : ℕ} (hn : 2 ≤ n) (hkn : k < n) :
    (panhandleS1 k hn (fun _ ↦ 1) 0).Nonempty := by
  let σ := finCyclePerm n (by omega)
  have hcycs := permCycles_finCyclePerm (n := n) (by omega)
  let cyc0 : Fin 1 → Finset (Fin n) := fun _ ↦ Finset.univ
  have hinj0 : Function.Injective cyc0 := fun a b _ ↦ Subsingleton.elim a b
  let x := mkCOWPOfOrderedCycles (by omega : 0 < n) Nat.one_pos σ
    cyc0
    (fun _ ↦ by dsimp [cyc0]; rw [hcycs]; exact Finset.mem_singleton_self _)
    hinj0
    (by rw [hcycs, Finset.card_singleton])
    (show cyc0 ⟨0, Nat.one_pos⟩ = permCycleOfElem σ ⟨0, by omega⟩ from
      (permCycleOfElem_finCyclePerm_zero (by omega)).symm)
    (fun _ ↦ k)
  refine ⟨x, ?_⟩
  have hperm : x.perm = σ := rfl
  have hmem : x ∈ cowpOfTypeFinset n 1 k := by
    rw [mem_cowpOfTypeFinset_iff]
    refine ⟨by rw [hperm, hcycs, Finset.card_singleton], ?_⟩
    dsimp [x]
    rw [totalWeight_mkCOWPOfOrderedCycles, descentCount_mkCOWPOfOrderedCycles]
    simp [Finset.sum_const]
  by_cases hcase : k < n - 1 ∨ 0 < (0 : ℕ)
  · simp only [panhandleS1_def, ite_eq_left hcase, Finset.mem_filter]
    refine ⟨hmem, fun C hcC ↦ ?_⟩
    rw [hperm, hcycs, Finset.mem_singleton] at hcC; subst hcC
    rw [isProperlyPanhandleWeighted_def, panhandleCycleCap_one]
    have hwt : x.weight Finset.univ = k := by
      dsimp [x]
      rw [ite_eq_left (by rw [hcycs]; exact Finset.mem_singleton_self _)]
    simp only [Finset.mem_univ, and_self, ite_true, Finset.card_univ, Fintype.card_fin, hwt]
    omega
  · simp only [panhandleS1_def, ite_eq_right hcase]
    exact hmem

/-- Nonemptiness of `S₁` at `m = 1` for all `3 ≤ n` and `1 ≤ k < n`. -/
lemma nonempty_panhandleS1_one {k n : ℕ} (hn : 3 ≤ n) (hk0 : 0 < k) (hkn : k < n) :
    (panhandleS1 k (by omega : 2 ≤ n) (fun _ ↦ 1) 1).Nonempty := by
  let hn2 : 2 ≤ n := by omega
  let σ := twoBlockCyclePerm n hn
  let C₀ := Finset.univ.erase (elemLast n hn2)
  let C₁ := ({elemLast n hn2} : Finset (Fin n))
  have hneC : C₀ ≠ C₁ := fun h ↦ by
    have : elemLast n hn2 ∈ C₀ := h ▸ Finset.mem_singleton_self _
    exact (Finset.mem_erase.mp this).1 rfl
  have hcycs := permCycles_twoBlockCyclePerm hn
  let cyc : Fin 2 → Finset (Fin n) := fun j ↦ if j.val = 0 then C₁ else C₀
  have hmem_cyc : ∀ j : Fin 2, cyc j ∈ permCycles σ := fun j ↦ by
    rw [hcycs]
    fin_cases j <;> simp [cyc, C₀, C₁]
  have hinj_cyc : Function.Injective cyc := fun a b h ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [cyc, hneC.symm]
  let x := mkCOWPOfOrderedCycles (by omega : 0 < n) (by omega : 0 < 2) σ cyc
    hmem_cyc hinj_cyc
    (by rw [hcycs, Finset.card_pair hneC])
    (show cyc 1 = permCycleOfElem σ ⟨0, by omega⟩ from
      (permCycleOfElem_twoBlockCyclePerm_zero hn).symm)
    (fun C ↦ if C = C₀ then k - 1 else 0)
  refine ⟨x, ?_⟩
  have hperm : x.perm = σ := rfl
  have hdes : x.descentCount = 1 := by
    dsimp [x]
    rw [descentCount_mkCOWPOfOrderedCycles]
    have heq : (Finset.univ.filter fun i : Fin 1 ↦
        (cyc ⟨i.val + 1, by omega⟩).min' (nonempty_of_mem_permCycles (hmem_cyc _)) <
        (cyc ⟨i.val, by omega⟩).min' (nonempty_of_mem_permCycles (hmem_cyc _))) =
        Finset.univ := by
      ext i; fin_cases i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hmin1 : (cyc 1).min' (nonempty_of_mem_permCycles (hmem_cyc 1)) = ⟨0, by omega⟩ := by
        dsimp only [cyc, C₀]
        rw [Finset.min'_eq_iff]
        exact ⟨Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff, elemLast_def]; omega, Finset.mem_univ _⟩,
          fun y _ ↦ Fin.le_def.mpr (Nat.zero_le y.val)⟩
      have hmin0 : (cyc 0).min' (nonempty_of_mem_permCycles (hmem_cyc 0)) = elemLast n hn2 := by
        dsimp only [cyc, C₁]
        exact Finset.min'_singleton _
      change (cyc 1).min' (nonempty_of_mem_permCycles (hmem_cyc 1)) <
        (cyc 0).min' (nonempty_of_mem_permCycles (hmem_cyc 0))
      rw [hmin1, hmin0, Fin.lt_def]; simp [elemLast_def]; omega
    rw [heq, Finset.card_univ, Fintype.card_fin]
  have hwt_tot : x.totalWeight = k - 1 := by
    dsimp [x]
    rw [totalWeight_mkCOWPOfOrderedCycles, Fin.sum_univ_two]
    dsimp [cyc]
    simp [hneC.symm]
  have hmem : x ∈ cowpOfTypeFinset n 2 k := by
    rw [mem_cowpOfTypeFinset_iff]
    exact ⟨by rw [hperm, hcycs, Finset.card_pair hneC], by omega⟩
  simp only [panhandleS1_def, ite_eq_left (Or.inr Nat.one_pos), Finset.mem_filter]
  refine ⟨hmem, fun C hcC ↦ ?_⟩
  rw [hperm, hcycs, Finset.mem_insert, Finset.mem_singleton] at hcC
  rcases hcC with rfl | rfl
  · rw [isProperlyPanhandleWeighted_def, panhandleCycleCap_one]
    have hwt0 : x.weight C₀ = k - 1 := by
      dsimp [x]
      rw [ite_eq_left (by rw [hcycs]; exact Finset.mem_insert_self _ _)]
      simp
    have hcard0 : #C₀ = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hnl : elemLast n (by omega) ∉ C₀ := fun h ↦ (Finset.mem_erase.mp h).1 rfl
    rw [ite_eq_right (fun h ↦ hnl h.2), hwt0, hcard0]
    omega
  · rw [isProperlyPanhandleWeighted_def, panhandleCycleCap_one]
    have hwt1 : x.weight C₁ = 0 := by
      dsimp [x]
      rw [ite_eq_left (by rw [hcycs]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
      simp [hneC.symm]
    have hcard1 : #C₁ = 1 := Finset.card_singleton _
    have hnp : elemPrev n (by omega) ∉ C₁ := by
      simp [C₁, elemPrev_ne_elemLast (by omega : 2 ≤ n)]
    rw [ite_eq_right (fun h ↦ hnp h.1), hwt1, hcard1]
    omega

/-- Number of elements of `A : Finset (Fin n)` strictly less than `a : Fin n`. -/
def orderRankInFinset {n : ℕ} (A : Finset (Fin n)) (a : Fin n) : ℕ :=
  #{z ∈ A | z < a}

/-- The `(d + 1)`-th smallest element (`0`-indexed `d < #A`) of `A : Finset (Fin n)`. -/
def nthSmallestInFinset {n : ℕ} (A : Finset (Fin n)) (d : ℕ) (hd : d < #A) : Fin n :=
  (A.orderIsoOfFin rfl ⟨d, hd⟩).1

lemma nthSmallestInFinset_mem {n : ℕ} (A : Finset (Fin n)) (d : ℕ) (hd : d < #A) :
    nthSmallestInFinset A d hd ∈ A :=
  (A.orderIsoOfFin rfl ⟨d, hd⟩).2

lemma orderRankInFinset_nthSmallestInFinset {n : ℕ} (A : Finset (Fin n)) (d : ℕ)
    (hd : d < #A) :
    orderRankInFinset A (nthSmallestInFinset A d hd) = d := by
  let f := A.orderIsoOfFin rfl
  let a := f ⟨d, hd⟩
  have hfilt : A.filter (· < a.1) =
      (Finset.univ : Finset (Fin d)).image (fun i ↦ (f ⟨i.val, by omega⟩).1) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨hzA, hlt⟩ ↦ ?_, ?_⟩
    · let j := f.symm ⟨z, hzA⟩
      have hj_eq : f j = ⟨z, hzA⟩ := f.apply_symm_apply _
      have hj_lt : j < ⟨d, hd⟩ :=
        f.lt_iff_lt.mp (by rw [hj_eq]; exact Subtype.mk_lt_mk.mpr hlt)
      exact ⟨⟨j.val, hj_lt⟩, congr_arg Subtype.val hj_eq⟩
    · rintro ⟨i, rfl⟩
      refine ⟨(f ⟨i.val, by omega⟩).2, ?_⟩
      have hilt : (⟨i.val, by omega⟩ : Fin #A) < ⟨d, hd⟩ := i.isLt
      exact f.lt_iff_lt.mpr hilt
  rw [orderRankInFinset, nthSmallestInFinset, hfilt, Finset.card_image_of_injective]
  · simp
  · intro i₁ i₂ h
    have hsub : f ⟨i₁.val, by omega⟩ = f ⟨i₂.val, by omega⟩ := Subtype.ext h
    exact Fin.ext (Fin.mk.inj (f.injective hsub))

lemma orderRankInFinset_lt_card {n : ℕ} {A : Finset (Fin n)} {a : Fin n} (ha : a ∈ A) :
    orderRankInFinset A a < #A := by
  let f := A.orderIsoOfFin rfl
  let j := f.symm ⟨a, ha⟩
  have ha_eq : nthSmallestInFinset A j.val j.isLt = a :=
    congr_arg Subtype.val (f.apply_symm_apply ⟨a, ha⟩)
  rw [← ha_eq, orderRankInFinset_nthSmallestInFinset]
  exact j.isLt

lemma nthSmallestInFinset_orderRankInFinset {n : ℕ} {A : Finset (Fin n)} {a : Fin n}
    (ha : a ∈ A) :
    nthSmallestInFinset A (orderRankInFinset A a) (orderRankInFinset_lt_card ha) = a := by
  let f := A.orderIsoOfFin rfl
  let j := f.symm ⟨a, ha⟩
  have ha_eq : nthSmallestInFinset A j.val j.isLt = a :=
    congr_arg Subtype.val (f.apply_symm_apply ⟨a, ha⟩)
  have hrank : orderRankInFinset A a = j.val := by
    rw [← ha_eq, orderRankInFinset_nthSmallestInFinset]
  simp only [hrank, ha_eq]

lemma exists_pos_pow_apply_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (b : Fin n) :
    ∃ d : ℕ, 0 < d ∧ (σ ^ d) b = b := by
  have hsub : (Finset.range (n + 1)).image (fun t ↦ (σ ^ t) b) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hlt : #((Finset.range (n + 1)).image (fun t ↦ (σ ^ t) b)) < #(Finset.range (n + 1)) := by
    calc #((Finset.range (n + 1)).image (fun t ↦ (σ ^ t) b))
        ≤ #(Finset.univ : Finset (Fin n)) := Finset.card_le_card hsub
      _ = n := Fintype.card_fin n
      _ < n + 1 := Nat.lt_succ_self n
      _ = #(Finset.range (n + 1)) := (Finset.card_range (n + 1)).symm
  obtain ⟨t₁, ht₁, t₂, ht₂, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_image_lt hlt
  rcases lt_or_gt_of_ne hne with h12 | h21
  · refine ⟨t₂ - t₁, by omega, ?_⟩
    apply (σ ^ t₁).injective
    rw [← Equiv.Perm.mul_apply, ← pow_add, show t₁ + (t₂ - t₁) = t₂ by omega, heq]
  · refine ⟨t₁ - t₂, by omega, ?_⟩
    apply (σ ^ t₂).injective
    rw [← Equiv.Perm.mul_apply, ← pow_add, show t₂ + (t₁ - t₂) = t₁ by omega, heq.symm]

/-- Minimal positive period of `b : Fin n` under `σ : Equiv.Perm (Fin n)`. -/
def cyclePeriod {n : ℕ} (σ : Equiv.Perm (Fin n)) (b : Fin n) : ℕ :=
  Nat.find (exists_pos_pow_apply_eq σ b)

lemma cyclePeriod_pos {n : ℕ} (σ : Equiv.Perm (Fin n)) (b : Fin n) :
    0 < cyclePeriod σ b :=
  (Nat.find_spec (exists_pos_pow_apply_eq σ b)).1

lemma pow_cyclePeriod {n : ℕ} (σ : Equiv.Perm (Fin n)) (b : Fin n) :
    (σ ^ cyclePeriod σ b) b = b :=
  (Nat.find_spec (exists_pos_pow_apply_eq σ b)).2

lemma pow_apply_injOn_range_cyclePeriod {n : ℕ} (σ : Equiv.Perm (Fin n)) (b : Fin n) :
    Set.InjOn (fun t ↦ (σ ^ t) b) (Finset.range (cyclePeriod σ b)) := by
  intro t₁ ht₁ t₂ ht₂ heq
  rw [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
  dsimp only at heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with h12 | h21
  · have hper : (σ ^ (t₂ - t₁)) b = b := by
      apply (σ ^ t₁).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, show t₁ + (t₂ - t₁) = t₂ by omega, heq]
    exact Nat.find_min (exists_pos_pow_apply_eq σ b) (by omega : t₂ - t₁ < cyclePeriod σ b)
      ⟨by omega, hper⟩
  · have hper : (σ ^ (t₁ - t₂)) b = b := by
      apply (σ ^ t₂).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, show t₂ + (t₁ - t₂) = t₁ by omega, heq.symm]
    exact Nat.find_min (exists_pos_pow_apply_eq σ b) (by omega : t₁ - t₂ < cyclePeriod σ b)
      ⟨by omega, hper⟩

lemma zpow_mul_cyclePeriod {n : ℕ} (σ : Equiv.Perm (Fin n)) (b : Fin n) (q : ℤ) :
    (σ ^ ((cyclePeriod σ b : ℤ) * q)) b = b := by
  have hneg : (σ ^ (-(cyclePeriod σ b : ℤ))) b = b := by
    apply (σ ^ (cyclePeriod σ b : ℤ)).injective
    rw [← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Equiv.Perm.coe_one, id_eq,
      zpow_natCast, pow_cyclePeriod]
  induction q using Int.induction_on with
  | zero => simp
  | succ q ih =>
    rw [mul_add, mul_one, zpow_add, Equiv.Perm.mul_apply, zpow_natCast, pow_cyclePeriod, ih]
  | pred q ih =>
    rw [mul_sub, mul_one, sub_eq_add_neg, zpow_add, Equiv.Perm.mul_apply, hneg, ih]

lemma zpow_apply_eq_pow_natMod {n : ℕ} (σ : Equiv.Perm (Fin n)) (b : Fin n) (k : ℤ) :
    (σ ^ k) b = (σ ^ (k.natMod (cyclePeriod σ b))) b := by
  have hp : (cyclePeriod σ b : ℤ) ≠ 0 :=
    Int.natCast_ne_zero.mpr (Nat.ne_of_gt (cyclePeriod_pos σ b))
  have hdiv : (cyclePeriod σ b : ℤ) * (k / (cyclePeriod σ b : ℤ)) +
      (k.natMod (cyclePeriod σ b) : ℤ) = k := by
    rw [Int.natMod, Int.toNat_of_nonneg (Int.emod_nonneg k hp)]
    exact Int.mul_ediv_add_emod k _
  have hstep : ∀ (q : ℤ),
      (σ ^ ((cyclePeriod σ b : ℤ) * q)) ((σ ^ (k.natMod (cyclePeriod σ b))) b) =
        (σ ^ (k.natMod (cyclePeriod σ b))) b := by
    intro q
    rw [← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add, add_comm, zpow_add,
      Equiv.Perm.mul_apply, zpow_mul_cyclePeriod]
  calc (σ ^ k) b
      = (σ ^ ((cyclePeriod σ b : ℤ) * (k / (cyclePeriod σ b : ℤ)) +
          (k.natMod (cyclePeriod σ b) : ℤ))) b := by rw [hdiv]
    _ = (σ ^ ((cyclePeriod σ b : ℤ) * (k / (cyclePeriod σ b : ℤ))))
          ((σ ^ (k.natMod (cyclePeriod σ b))) b) := by
        rw [zpow_add, Equiv.Perm.mul_apply, zpow_natCast]
    _ = (σ ^ (k.natMod (cyclePeriod σ b))) b :=
        hstep (k / (cyclePeriod σ b : ℤ))

lemma permCycleOfElem_eq_image_range {n : ℕ} (σ : Equiv.Perm (Fin n)) (b : Fin n) :
    permCycleOfElem σ b = (Finset.range (cyclePeriod σ b)).image (fun t ↦ (σ ^ t) b) := by
  ext y
  simp only [mem_permCycleOfElem_iff, Finset.mem_image, Finset.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, rfl⟩
    refine ⟨k.natMod (cyclePeriod σ b), ?_, (zpow_apply_eq_pow_natMod σ b k).symm⟩
    exact Int.natMod_lt (Nat.ne_of_gt (cyclePeriod_pos σ b))
  · rintro ⟨t, _, rfl⟩
    exact ⟨(t : ℤ), by rw [zpow_natCast]⟩

lemma cyclePeriod_eq_card {n : ℕ} (σ : Equiv.Perm (Fin n)) (b : Fin n) :
    cyclePeriod σ b = #(permCycleOfElem σ b) := by
  rw [permCycleOfElem_eq_image_range,
    Finset.card_image_of_injOn (pow_apply_injOn_range_cyclePeriod σ b), Finset.card_range]

lemma pow_apply_eq_self_iff_card_dvd {n : ℕ} (σ : Equiv.Perm (Fin n)) (b : Fin n) (t : ℕ) :
    (σ ^ t) b = b ↔ #(permCycleOfElem σ b) ∣ t := by
  rw [← cyclePeriod_eq_card]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hmod : (σ ^ (t % cyclePeriod σ b)) b = b := by
      have hz := zpow_apply_eq_pow_natMod σ b (t : ℤ)
      have hnm : (t : ℤ).natMod (cyclePeriod σ b) = t % cyclePeriod σ b := by
        rw [Int.natMod, ← Int.natCast_emod, Int.toNat_natCast]
      rw [zpow_natCast, hnm] at hz
      rw [← hz, h]
    have hlt : t % cyclePeriod σ b < cyclePeriod σ b := Nat.mod_lt _ (cyclePeriod_pos σ b)
    have heq0 : t % cyclePeriod σ b = 0 := by
      by_contra hne
      exact Nat.find_min (exists_pos_pow_apply_eq σ b) hlt ⟨Nat.pos_of_ne_zero hne, hmod⟩
    exact Nat.dvd_of_mod_eq_zero heq0
  · rintro ⟨q, rfl⟩
    have hz := zpow_mul_cyclePeriod σ b (q : ℤ)
    rwa [← Nat.cast_mul, zpow_natCast] at hz

lemma exists_unique_pow_eq_of_mem_ne {n : ℕ} {σ : Equiv.Perm (Fin n)} {a b : Fin n}
    (ha : a ∈ permCycleOfElem σ b) (hne : a ≠ b) :
    ∃! r : ℕ, 1 ≤ r ∧ r < #(permCycleOfElem σ b) ∧ (σ ^ r) b = a := by
  rw [permCycleOfElem_eq_image_range, Finset.mem_image] at ha
  obtain ⟨r, hr_mem, rfl⟩ := ha
  have hr_lt : r < cyclePeriod σ b := Finset.mem_range.mp hr_mem
  rw [← cyclePeriod_eq_card]
  have hr1 : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with rfl | hpos
    · exact absurd rfl hne
    · exact hpos
  refine ⟨r, ⟨hr1, hr_lt, rfl⟩, fun r' ⟨_, hr'_lt, heq⟩ ↦ ?_⟩
  exact pow_apply_injOn_range_cyclePeriod σ b
    (Finset.mem_range.mpr hr'_lt) (Finset.mem_range.mpr hr_lt) heq

/-- Splits the cycle of `b` in `σ` at `a` via right multiplication by `Equiv.swap a b`. -/
def splitCyclePerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (a b : Fin n) : Equiv.Perm (Fin n) :=
  σ * Equiv.swap a b

lemma splitCyclePerm_involutive {n : ℕ} (σ : Equiv.Perm (Fin n)) (a b : Fin n) :
    splitCyclePerm (splitCyclePerm σ a b) a b = σ := by
  simp [splitCyclePerm, mul_assoc]

lemma splitCyclePerm_pow_succ_b {n : ℕ} (σ : Equiv.Perm (Fin n)) {a b : Fin n}
    {r : ℕ} (hrL : r < #(permCycleOfElem σ b)) (hra : (σ ^ r) b = a) :
    ∀ t : ℕ, 1 ≤ t → t ≤ r → ((splitCyclePerm σ a b) ^ (t - 1)) (σ b) = (σ ^ t) b := by
  intro t ht1 htr
  induction t with
  | zero => omega
  | succ t ih =>
    rcases eq_or_lt_of_le ht1 with h1 | hgt1
    · have ht0 : t = 0 := by omega
      subst ht0; simp
    · have ht_prev : 1 ≤ t := by omega
      have htr_prev : t < r := by omega
      rw [show t + 1 - 1 = (t - 1) + 1 by omega, pow_succ', Equiv.Perm.mul_apply,
        ih ht_prev (le_of_lt htr_prev)]
      have hne_a : (σ ^ t) b ≠ a := by
        rw [← hra]
        intro heq
        have hlt1 : t < cyclePeriod σ b := by rw [cyclePeriod_eq_card]; omega
        have hlt2 : r < cyclePeriod σ b := by rw [cyclePeriod_eq_card]; omega
        have := pow_apply_injOn_range_cyclePeriod σ b
          (Finset.mem_range.mpr hlt1) (Finset.mem_range.mpr hlt2) heq
        omega
      have hne_b : (σ ^ t) b ≠ b := by
        intro heq
        have hlt1 : t < cyclePeriod σ b := by rw [cyclePeriod_eq_card]; omega
        have := pow_apply_injOn_range_cyclePeriod σ b
          (Finset.mem_range.mpr hlt1)
          (Finset.mem_range.mpr (cyclePeriod_pos σ b))
          (heq.trans (by simp : (σ ^ 0) b = b))
        omega
      simp [splitCyclePerm, Equiv.swap_apply_of_ne_of_ne hne_a hne_b,
        pow_succ', Equiv.Perm.mul_apply]

lemma splitCyclePerm_pow_b {n : ℕ} (σ : Equiv.Perm (Fin n)) {a b : Fin n}
    {r : ℕ} (hrL : r < #(permCycleOfElem σ b)) (hra : (σ ^ r) b = a) :
    ∀ t : ℕ, 1 ≤ t → t < #(permCycleOfElem σ b) - r →
      ((splitCyclePerm σ a b) ^ t) b = (σ ^ (r + t)) b := by
  intro t ht1 htr
  induction t with
  | zero => omega
  | succ t ih =>
    rcases eq_or_lt_of_le ht1 with h1 | hgt1
    · have ht0 : t = 0 := by omega
      subst ht0
      simp [splitCyclePerm, hra, pow_succ', Equiv.Perm.mul_apply]
    · have ht_prev : 1 ≤ t := by omega
      have htr_prev : t < #(permCycleOfElem σ b) - r := by omega
      rw [pow_succ', Equiv.Perm.mul_apply, ih ht_prev htr_prev]
      have hne_a : (σ ^ (r + t)) b ≠ a := by
        rw [← hra]
        intro heq
        have hlt1 : r + t < cyclePeriod σ b := by rw [cyclePeriod_eq_card]; omega
        have hlt2 : r < cyclePeriod σ b := by rw [cyclePeriod_eq_card]; omega
        have := pow_apply_injOn_range_cyclePeriod σ b
          (Finset.mem_range.mpr hlt1) (Finset.mem_range.mpr hlt2) heq
        omega
      have hne_b : (σ ^ (r + t)) b ≠ b := by
        intro heq
        have hlt1 : r + t < cyclePeriod σ b := by rw [cyclePeriod_eq_card]; omega
        have := pow_apply_injOn_range_cyclePeriod σ b
          (Finset.mem_range.mpr hlt1)
          (Finset.mem_range.mpr (cyclePeriod_pos σ b))
          (heq.trans (by simp : (σ ^ 0) b = b))
        omega
      have hstep : splitCyclePerm σ a b ((σ ^ (r + t)) b) = σ ((σ ^ (r + t)) b) := by
        simp [splitCyclePerm, Equiv.Perm.coe_mul, Equiv.swap_apply_of_ne_of_ne hne_a hne_b]
      rw [hstep, ← Nat.add_assoc, pow_succ', Equiv.Perm.mul_apply]

lemma permCycleOfElem_splitCyclePerm_left {n : ℕ} {σ : Equiv.Perm (Fin n)} {a b : Fin n}
    (ha : a ∈ permCycleOfElem σ b) (hne : a ≠ b) :
    ∃ r : ℕ, 1 ≤ r ∧ r < #(permCycleOfElem σ b) ∧ (σ ^ r) b = a ∧
      permCycleOfElem (splitCyclePerm σ a b) a =
        (Finset.Icc 1 r).image (fun t ↦ (σ ^ t) b) ∧
      #(permCycleOfElem (splitCyclePerm σ a b) a) = r := by
  obtain ⟨r, ⟨hr1, hrL, hra⟩, _⟩ := exists_unique_pow_eq_of_mem_ne ha hne
  let σ' := splitCyclePerm σ a b
  have hper_le : cyclePeriod σ' a ≤ r := by
    have hpow_r : (σ' ^ r) a = a := by
      rw [show r = (r - 1) + 1 by omega, pow_succ, Equiv.Perm.mul_apply]
      have ha' : σ' a = σ b := by simp [σ', splitCyclePerm]
      rw [ha', splitCyclePerm_pow_succ_b σ hrL hra r hr1 le_rfl, hra]
    exact Nat.find_min' (exists_pos_pow_apply_eq σ' a) ⟨by omega, hpow_r⟩
  have hsub : (Finset.Icc 1 r).image (fun t ↦ (σ ^ t) b) ⊆ permCycleOfElem σ' a := by
    intro y hy
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨ht1, htr⟩ := Finset.mem_Icc.mp ht
    rw [mem_permCycleOfElem_iff]
    have h1 : σ'.SameCycle a (σ b) := ⟨1, by simp [σ', splitCyclePerm]⟩
    have h2 : σ'.SameCycle (σ b) ((σ ^ t) b) :=
      ⟨((t - 1 : ℕ) : ℤ), by
        rw [zpow_natCast, splitCyclePerm_pow_succ_b σ hrL hra t ht1 htr]⟩
    exact h1.trans h2
  have hinj : Set.InjOn (fun t ↦ (σ ^ t) b) (Finset.Icc 1 r) := by
    intro t₁ ht₁ t₂ ht₂ heq
    obtain ⟨_, h1r⟩ := Finset.mem_Icc.mp ht₁
    obtain ⟨_, h2r⟩ := Finset.mem_Icc.mp ht₂
    have hlt1 : t₁ < cyclePeriod σ b := by rw [cyclePeriod_eq_card]; omega
    have hlt2 : t₂ < cyclePeriod σ b := by rw [cyclePeriod_eq_card]; omega
    exact pow_apply_injOn_range_cyclePeriod σ b
      (Finset.mem_range.mpr hlt1) (Finset.mem_range.mpr hlt2) heq
  have hcard_ge : r ≤ #(permCycleOfElem σ' a) := by
    calc r = #(Finset.Icc 1 r) := by simp
      _ = #((Finset.Icc 1 r).image (fun t ↦ (σ ^ t) b)) :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ #(permCycleOfElem σ' a) := Finset.card_le_card hsub
  have hcard_eq : #(permCycleOfElem σ' a) = r := by
    rw [← cyclePeriod_eq_card] at hcard_ge ⊢; omega
  have heq_set : permCycleOfElem σ' a = (Finset.Icc 1 r).image (fun t ↦ (σ ^ t) b) :=
    (Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]; omega)).symm
  exact ⟨r, hr1, hrL, hra, heq_set, hcard_eq⟩

lemma permCycleOfElem_splitCyclePerm_right {n : ℕ} {σ : Equiv.Perm (Fin n)} {a b : Fin n}
    (ha : a ∈ permCycleOfElem σ b) (hne : a ≠ b) :
    ∃ r : ℕ, 1 ≤ r ∧ r < #(permCycleOfElem σ b) ∧ (σ ^ r) b = a ∧
      permCycleOfElem (splitCyclePerm σ a b) b =
        insert b ((Finset.Ico (r + 1) #(permCycleOfElem σ b)).image (fun t ↦ (σ ^ t) b)) ∧
      #(permCycleOfElem (splitCyclePerm σ a b) b) = #(permCycleOfElem σ b) - r := by
  obtain ⟨r, ⟨hr1, hrL, hra⟩, _⟩ := exists_unique_pow_eq_of_mem_ne ha hne
  let L := #(permCycleOfElem σ b)
  let σ' := splitCyclePerm σ a b
  have hper_le : cyclePeriod σ' b ≤ L - r := by
    have hpow_Lr : (σ' ^ (L - r)) b = b := by
      rcases eq_or_lt_of_le (show r + 1 ≤ L by omega) with hlast | hlt
      · have h1 : L - r = 1 := by omega
        rw [h1, pow_one]
        have hL : (σ ^ L) b = b := by
          dsimp only [L]; rw [← cyclePeriod_eq_card]; exact pow_cyclePeriod σ b
        have hraL : (σ ^ (L - 1)) b = a := by
          rw [show L - 1 = r by omega]; exact hra
        have hb' : σ' b = σ a := by simp [σ', splitCyclePerm]
        rw [hb', ← hraL, ← Equiv.Perm.mul_apply, ← pow_succ', show L - 1 + 1 = L by omega, hL]
      · rw [show L - r = (L - r - 1) + 1 by omega, pow_succ', Equiv.Perm.mul_apply,
          splitCyclePerm_pow_b σ hrL hra (L - r - 1) (by omega) (by omega)]
        have hidx : r + (L - r - 1) = L - 1 := by omega
        rw [hidx]
        have hne_a : (σ ^ (L - 1)) b ≠ a := by
          rw [← hra]; intro heq
          have h1 : L - 1 < cyclePeriod σ b := by rw [cyclePeriod_eq_card]; omega
          have h2 : r < cyclePeriod σ b := by rw [cyclePeriod_eq_card]; omega
          have := pow_apply_injOn_range_cyclePeriod σ b
            (Finset.mem_range.mpr h1) (Finset.mem_range.mpr h2) heq
          omega
        have hne_b : (σ ^ (L - 1)) b ≠ b := by
          intro heq
          have h1 : L - 1 < cyclePeriod σ b := by rw [cyclePeriod_eq_card]; omega
          have := pow_apply_injOn_range_cyclePeriod σ b
            (Finset.mem_range.mpr h1) (Finset.mem_range.mpr (cyclePeriod_pos σ b))
            (heq.trans (by simp : (σ ^ 0) b = b))
          omega
        have hL : (σ ^ L) b = b := by
          dsimp only [L]; rw [← cyclePeriod_eq_card]; exact pow_cyclePeriod σ b
        have hstep : σ' ((σ ^ (L - 1)) b) = σ ((σ ^ (L - 1)) b) := by
          simp [σ', splitCyclePerm, Equiv.Perm.coe_mul, Equiv.swap_apply_of_ne_of_ne hne_a hne_b]
        rw [hstep, ← Equiv.Perm.mul_apply, ← pow_succ', show L - 1 + 1 = L by omega, hL]
    exact Nat.find_min' (exists_pos_pow_apply_eq σ' b) ⟨by omega, hpow_Lr⟩
  let S := insert b ((Finset.Ico (r + 1) L).image (fun t ↦ (σ ^ t) b))
  have hsub : S ⊆ permCycleOfElem σ' b := by
    intro y hy
    rcases Finset.mem_insert.mp hy with hy_eq | hy'
    · rw [hy_eq]; exact self_mem_permCycleOfElem σ' b
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy'
      obtain ⟨ht1, htL⟩ := Finset.mem_Ico.mp ht
      rw [mem_permCycleOfElem_iff]
      refine ⟨((t - r : ℕ) : ℤ), ?_⟩
      rw [zpow_natCast, splitCyclePerm_pow_b σ hrL hra (t - r) (by omega) (by omega),
        show r + (t - r) = t by omega]
  have hinj : Set.InjOn (fun t ↦ (σ ^ t) b) (Finset.Ico (r + 1) L) := by
    intro t₁ ht₁ t₂ ht₂ heq
    obtain ⟨_, h1L⟩ := Finset.mem_Ico.mp ht₁
    obtain ⟨_, h2L⟩ := Finset.mem_Ico.mp ht₂
    have hlt1 : t₁ < cyclePeriod σ b := by rw [cyclePeriod_eq_card]; omega
    have hlt2 : t₂ < cyclePeriod σ b := by rw [cyclePeriod_eq_card]; omega
    exact pow_apply_injOn_range_cyclePeriod σ b
      (Finset.mem_range.mpr hlt1) (Finset.mem_range.mpr hlt2) heq
  have hb_notMem : b ∉ (Finset.Ico (r + 1) L).image (fun t ↦ (σ ^ t) b) := by
    intro hb
    obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hb
    obtain ⟨ht1, htL⟩ := Finset.mem_Ico.mp ht
    have hlt1 : t < cyclePeriod σ b := by rw [cyclePeriod_eq_card]; omega
    have := pow_apply_injOn_range_cyclePeriod σ b
      (Finset.mem_range.mpr hlt1) (Finset.mem_range.mpr (cyclePeriod_pos σ b))
      (heq.trans (by simp : (σ ^ 0) b = b))
    omega
  have hcardS : #S = L - r := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem hb_notMem, Finset.card_image_of_injOn hinj, Nat.card_Ico]
    omega
  have hcard_ge : L - r ≤ #(permCycleOfElem σ' b) :=
    hcardS ▸ Finset.card_le_card hsub
  have hcard_eq : #(permCycleOfElem σ' b) = L - r := by
    rw [← cyclePeriod_eq_card] at hcard_ge ⊢; omega
  have heq_set : permCycleOfElem σ' b = S :=
    (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  exact ⟨r, hr1, hrL, hra, heq_set, hcard_eq⟩

lemma permCycleOfElem_splitCyclePerm_union {n : ℕ} {σ : Equiv.Perm (Fin n)} {a b : Fin n}
    (ha : a ∈ permCycleOfElem σ b) (hne : a ≠ b) :
    Disjoint (permCycleOfElem (splitCyclePerm σ a b) a)
      (permCycleOfElem (splitCyclePerm σ a b) b) ∧
    permCycleOfElem (splitCyclePerm σ a b) a ∪ permCycleOfElem (splitCyclePerm σ a b) b =
      permCycleOfElem σ b := by
  obtain ⟨r₁, hr1, hrL, hra, hleft, _⟩ := permCycleOfElem_splitCyclePerm_left ha hne
  obtain ⟨r₂, _, _, hra₂, hright, _⟩ := permCycleOfElem_splitCyclePerm_right ha hne
  have hr_eq : r₁ = r₂ := by
    have hlt1 : r₁ < cyclePeriod σ b := by rw [cyclePeriod_eq_card]; omega
    have hlt2 : r₂ < cyclePeriod σ b := by rw [cyclePeriod_eq_card]; omega
    exact pow_apply_injOn_range_cyclePeriod σ b
      (Finset.mem_range.mpr hlt1) (Finset.mem_range.mpr hlt2) (hra.trans hra₂.symm)
  subst hr_eq
  let L := #(permCycleOfElem σ b)
  refine ⟨?_, ?_⟩
  · rw [hleft, hright, Finset.disjoint_insert_right]
    refine ⟨?_, Finset.disjoint_left.mpr fun y hy1 hy2 ↦ ?_⟩
    · intro hb
      obtain ⟨t, ht, heq⟩ := Finset.mem_image.mp hb
      obtain ⟨ht1, htr⟩ := Finset.mem_Icc.mp ht
      have hlt : t < cyclePeriod σ b := by rw [cyclePeriod_eq_card]; omega
      have := pow_apply_injOn_range_cyclePeriod σ b
        (Finset.mem_range.mpr hlt) (Finset.mem_range.mpr (cyclePeriod_pos σ b))
        (heq.trans (by simp : (σ ^ 0) b = b))
      omega
    · obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp hy1
      obtain ⟨t₂, ht₂, heq⟩ := Finset.mem_image.mp hy2
      obtain ⟨_, h1r⟩ := Finset.mem_Icc.mp ht₁
      obtain ⟨h2r, h2L⟩ := Finset.mem_Ico.mp ht₂
      have hlt1 : t₁ < cyclePeriod σ b := by rw [cyclePeriod_eq_card]; omega
      have hlt2 : t₂ < cyclePeriod σ b := by rw [cyclePeriod_eq_card]; omega
      have := pow_apply_injOn_range_cyclePeriod σ b
        (Finset.mem_range.mpr hlt1) (Finset.mem_range.mpr hlt2) heq.symm
      omega
  · rw [hleft, hright, ← cyclePeriod_eq_card, permCycleOfElem_eq_image_range]
    ext y
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_image, Finset.mem_Icc,
      Finset.mem_Ico, Finset.mem_range]
    refine ⟨?_, ?_⟩
    · rintro (⟨t, ⟨_, htr⟩, hy_eq⟩ | hy_eq | ⟨t, ⟨_, htL⟩, hy_eq⟩)
      · exact ⟨t, by rw [cyclePeriod_eq_card]; omega, hy_eq⟩
      · exact ⟨0, by
          rw [cyclePeriod_eq_card]
          exact Finset.card_pos.mpr ⟨b, self_mem_permCycleOfElem σ b⟩, hy_eq.symm⟩
      · exact ⟨t, htL, hy_eq⟩
    · rintro ⟨t, htL, hy_eq⟩
      rcases Nat.eq_zero_or_pos t with rfl | ht0
      · exact Or.inr (Or.inl hy_eq.symm)
      · by_cases htr : t ≤ r₁
        · exact Or.inl ⟨t, ⟨ht0, htr⟩, hy_eq⟩
        · exact Or.inr (Or.inr ⟨t, ⟨by omega, htL⟩, hy_eq⟩)

lemma permCycleOfElem_splitCyclePerm_of_not_mem {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {a b z : Fin n} (ha : a ∈ permCycleOfElem σ b) (hz : z ∉ permCycleOfElem σ b) :
    permCycleOfElem (splitCyclePerm σ a b) z = permCycleOfElem σ z := by
  have hz_all : ∀ k : ℤ, (σ ^ k) z ≠ a ∧ (σ ^ k) z ≠ b := by
    intro k
    have hmem : (σ ^ k) z ∈ permCycleOfElem σ z :=
      (mem_permCycleOfElem_iff σ).mpr ⟨k, rfl⟩
    refine ⟨fun h ↦ hz ?_, fun h ↦ hz ?_⟩
    · have : σ.SameCycle z a := ⟨k, h⟩
      exact (mem_permCycleOfElem_iff σ).mpr
        (((mem_permCycleOfElem_iff σ).mp ha).trans this.symm)
    · have : σ.SameCycle z b := ⟨k, h⟩
      exact (mem_permCycleOfElem_iff σ).mpr this.symm
  have hpow : ∀ k : ℤ, ((splitCyclePerm σ a b) ^ k) z = (σ ^ k) z := by
    intro k
    induction k using Int.induction_on with
    | zero => rfl
    | succ k ih =>
      rw [add_comm (k : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih]
      obtain ⟨hne_a, hne_b⟩ := hz_all (k : ℤ)
      have hstep : splitCyclePerm σ a b ((σ ^ (k : ℤ)) z) = σ ((σ ^ (k : ℤ)) z) := by
        change σ (Equiv.swap a b ((σ ^ (k : ℤ)) z)) = σ ((σ ^ (k : ℤ)) z)
        rw [Equiv.swap_apply_of_ne_of_ne hne_a hne_b]
      rw [hstep, ← Equiv.Perm.mul_apply, ← zpow_one_add, add_comm]
    | pred k ih =>
      rw [show -(k : ℤ) - 1 = -1 + -(k : ℤ) by omega, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
        ih]
      have hne_a : (σ ^ (-(k : ℤ) - 1)) z ≠ a := (hz_all (-(k : ℤ) - 1)).1
      have hne_b : (σ ^ (-(k : ℤ) - 1)) z ≠ b := (hz_all (-(k : ℤ) - 1)).2
      have h1 : splitCyclePerm σ a b ((σ ^ (-(k : ℤ) - 1)) z) = (σ ^ (-(k : ℤ))) z := by
        have hstep : splitCyclePerm σ a b ((σ ^ (-(k : ℤ) - 1)) z) =
            σ ((σ ^ (-(k : ℤ) - 1)) z) := by
          change σ (Equiv.swap a b ((σ ^ (-(k : ℤ) - 1)) z)) = σ ((σ ^ (-(k : ℤ) - 1)) z)
          rw [Equiv.swap_apply_of_ne_of_ne hne_a hne_b]
        rw [hstep, ← Equiv.Perm.mul_apply, ← zpow_one_add,
          show 1 + (-(k : ℤ) - 1) = -(k : ℤ) by omega]
      apply (splitCyclePerm σ a b).injective
      change ((splitCyclePerm σ a b) * (splitCyclePerm σ a b)⁻¹) ((σ ^ (-(k : ℤ))) z) =
        (splitCyclePerm σ a b) ((σ ^ (-1 + -(k : ℤ))) z)
      rw [mul_inv_cancel, Equiv.Perm.coe_one, id_eq, show -1 + -(k : ℤ) = -(k : ℤ) - 1 by omega, h1]
  ext y; simp only [mem_permCycleOfElem_iff]
  exact exists_congr fun k ↦ by rw [hpow k]

lemma permCycles_splitCyclePerm {n : ℕ} {σ : Equiv.Perm (Fin n)} {a b : Fin n}
    (ha : a ∈ permCycleOfElem σ b) (hne : a ≠ b) :
    permCycles (splitCyclePerm σ a b) =
      insert (permCycleOfElem (splitCyclePerm σ a b) a)
        (insert (permCycleOfElem (splitCyclePerm σ a b) b)
          ((permCycles σ).erase (permCycleOfElem σ b))) ∧
    #(permCycles (splitCyclePerm σ a b)) = #(permCycles σ) + 1 := by
  let σ' := splitCyclePerm σ a b
  let A := permCycleOfElem σ' a
  let B := permCycleOfElem σ' b
  let C₀ := permCycleOfElem σ b
  obtain ⟨hdj, hun⟩ := permCycleOfElem_splitCyclePerm_union ha hne
  have hneAB : A ≠ B := fun h ↦ by
    have : a ∈ B := h ▸ self_mem_permCycleOfElem σ' a
    exact Finset.disjoint_left.mp hdj (self_mem_permCycleOfElem σ' a) this
  have hnotA : A ∉ (permCycles σ).erase C₀ := by
    intro hmem
    obtain ⟨hneC₀, hAcyc⟩ := Finset.mem_erase.mp hmem
    have haA : a ∈ A := self_mem_permCycleOfElem σ' a
    have haC₀ : a ∈ C₀ := ha
    exact Finset.disjoint_left.mp
      (disjoint_of_mem_permCycles hAcyc (permCycleOfElem_mem_permCycles σ b) hneC₀) haA haC₀
  have hnotB : B ∉ (permCycles σ).erase C₀ := by
    intro hmem
    obtain ⟨hneC₀, hBcyc⟩ := Finset.mem_erase.mp hmem
    have hbB : b ∈ B := self_mem_permCycleOfElem σ' b
    have hbC₀ : b ∈ C₀ := self_mem_permCycleOfElem σ b
    exact Finset.disjoint_left.mp
      (disjoint_of_mem_permCycles hBcyc (permCycleOfElem_mem_permCycles σ b) hneC₀) hbB hbC₀
  have heq_cycs : permCycles σ' = insert A (insert B ((permCycles σ).erase C₀)) := by
    ext C
    simp only [mem_permCycles_iff, Finset.mem_insert, Finset.mem_erase]
    refine ⟨?_, ?_⟩
    · rintro ⟨z, rfl⟩
      by_cases hz : z ∈ C₀
      · have hzAB : z ∈ A ∪ B := hun.symm ▸ hz
        rcases Finset.mem_union.mp hzAB with hzA | hzB
        · exact Or.inl
            ((eq_permCycleOfElem_of_mem (permCycleOfElem_mem_permCycles σ' a) hzA).symm)
        · exact Or.inr (Or.inl
            ((eq_permCycleOfElem_of_mem (permCycleOfElem_mem_permCycles σ' b) hzB).symm))
      · refine Or.inr (Or.inr ⟨?_, z, (permCycleOfElem_splitCyclePerm_of_not_mem ha hz).symm⟩)
        intro hEq
        have hzC : z ∈ permCycleOfElem σ' z := self_mem_permCycleOfElem σ' z
        rw [hEq] at hzC
        exact hz hzC
    · rintro (rfl | rfl | ⟨_, z, rfl⟩)
      · exact ⟨a, rfl⟩
      · exact ⟨b, rfl⟩
      · have hz : z ∉ C₀ := fun hzC₀ ↦
          ‹permCycleOfElem σ z ≠ C₀›
            (eq_permCycleOfElem_of_mem (permCycleOfElem_mem_permCycles σ b) hzC₀).symm
        exact ⟨z, permCycleOfElem_splitCyclePerm_of_not_mem ha hz⟩
  refine ⟨heq_cycs, ?_⟩
  rw [heq_cycs, Finset.card_insert_of_notMem (by simp [hneAB, hnotA]),
    Finset.card_insert_of_notMem hnotB,
    Finset.card_erase_of_mem (permCycleOfElem_mem_permCycles σ b)]
  have hpos : 0 < #(permCycles σ) := Finset.card_pos.mpr ⟨C₀, permCycleOfElem_mem_permCycles σ b⟩
  omega

end Combinatorics

end Papers.arxiv_2303_04113

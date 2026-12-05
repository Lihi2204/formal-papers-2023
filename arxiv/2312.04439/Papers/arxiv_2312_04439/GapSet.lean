module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Salvatore Tringali, Weihao Yan, "On power
   monoids and their automorphisms", arXiv:2312.04439, https://arxiv.org/abs/2312.04439, DOI:
   https://doi.org/10.1016/j.jcta.2024.105961. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.ENat.Lattice
public import Papers.arxiv_2312_04439.Characterization

import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith

/-!
# Gap Sets and Automorphism Invariance of `maxGap` (`arXiv:2312.04439`)

This module formalizes the gap-set definitions, Eq. `equ:11-05-23-1926`, and Lemma
`lem:max-delta-preserving` (`sect_2.tex:199–218`) of Salvatore Tringali and Weihao Yan,
*On Power Monoids and their Automorphisms* (`arXiv:2312.04439`), on `ReducedFinAddPowerMonoid ℕ`:

1. **Gap sets and maximum gap (`intGapSet`, `intMaxGap`, `natGapSet`, `natMaxGap`)**:
   the gap set `Δ(X)` for `X ⊆ ℤ` and its supremum `maxGap(X)`, exact boundedness and membership
   API on `ReducedFinAddPowerMonoid ℕ`, and the interval-inclusion criterion Eq. `equ:11-05-23-1926`
   (`X + ⟦0, h⟧ ⊊ ⟦0, max X + h⟧ ↔ h ≤ maxGap(X) - 2`).
2. **Automorphism invariance of `maxGap` (`lem:max-delta-preserving`, `natMaxGap_aut`)**:
   proved via `h = d - 1` (`d = maxGap(f(X)) ≥ 2`), matching `sect_2.tex:208–218`.

## Main declarations

* `Papers.«arxiv-2312.04439».intGapSet`, `Papers.«arxiv-2312.04439».intMaxGap`,
  `Papers.«arxiv-2312.04439».natGapSet`, `Papers.«arxiv-2312.04439».natMaxGap`
* `Papers.«arxiv-2312.04439».pair_le_add_natIcc`,
  `Papers.«arxiv-2312.04439».add_natIcc_le_natIcc`,
  `Papers.«arxiv-2312.04439».add_natIcc_lt_natIcc_iff`,
  `Papers.«arxiv-2312.04439».add_natIcc_lt_natIcc_iff_int`
* `Papers.«arxiv-2312.04439».natMaxGap_aut`

## Source correspondence (`arXiv:2312.04439v2`)

* `sect_2.tex:199–206` (`\label{equ:11-05-23-1926}`): `intGapSet`, `intMaxGap`, `natGapSet`,
  `natMaxGap`, `pair_le_add_natIcc`, `add_natIcc_le_natIcc`, `add_natIcc_lt_natIcc_iff`,
  `add_natIcc_lt_natIcc_iff_int`.
* `sect_2.tex:208–218` (`\label{lem:max-delta-preserving}`): `natMaxGap_aut`.
-/

@[expose] public section

namespace Papers.arxiv_2312_04439

open ReducedFinAddPowerMonoid
open scoped Pointwise

/-! ### 1. Gap sets, maximum gap, and Eq. `equ:11-05-23-1926` -/

section GapSet

/-- The gap set `Δ(X)` of `X ⊆ ℤ`: all positive integers `d` such that
`{x, x + d} = X ∩ ⟦x, x + d⟧` for some `x ∈ ℤ` (`sect_2.tex:199`). -/
def intGapSet (X : Set ℤ) : Set ℕ :=
  {d : ℕ | 0 < d ∧ ∃ x : ℤ, ({x, x + (d : ℤ)} : Set ℤ) = X ∩ Set.Icc x (x + d)}

/-- Definitional unfolding of `intGapSet`. -/
lemma intGapSet_def (X : Set ℤ) :
    intGapSet X =
      {d : ℕ | 0 < d ∧ ∃ x : ℤ, ({x, x + (d : ℤ)} : Set ℤ) = X ∩ Set.Icc x (x + d)} := rfl

@[simp, grind =]
lemma mem_intGapSet {X : Set ℤ} {d : ℕ} :
    d ∈ intGapSet X ↔ 0 < d ∧ ∃ x : ℤ, ({x, x + (d : ℤ)} : Set ℤ) = X ∩ Set.Icc x (x + d) :=
  Iff.rfl

/-- The maximum gap `maxGap(X) ∈ ℕ∞` of `X ⊆ ℤ` (`sSup ∅ = 0`). -/
noncomputable def intMaxGap (X : Set ℤ) : ℕ∞ :=
  sSup ((Nat.cast : ℕ → ℕ∞) '' intGapSet X)

/-- Definitional unfolding of `intMaxGap`. -/
lemma intMaxGap_def (X : Set ℤ) :
    intMaxGap X = sSup ((Nat.cast : ℕ → ℕ∞) '' intGapSet X) := rfl

@[simp, grind =]
lemma intMaxGap_empty : intMaxGap (∅ : Set ℤ) = 0 := by
  have hemp : intGapSet (∅ : Set ℤ) = ∅ := by
    ext d
    simp only [mem_intGapSet, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
    intro _ x h
    have hx : x ∈ (∅ : Set ℤ) := (h ▸ Set.mem_insert x _).1
    exact hx
  rw [intMaxGap_def, hemp, Set.image_empty, sSup_empty]
  rfl

/-- The gap set `Δ(X)` of an element `X : ReducedFinAddPowerMonoid ℕ`, embedded in `ℤ`. -/
def natGapSet (X : ReducedFinAddPowerMonoid ℕ) : Set ℕ :=
  intGapSet ((Nat.cast : ℕ → ℤ) '' (X : Set ℕ))

/-- Definitional unfolding of `natGapSet`. -/
lemma natGapSet_def (X : ReducedFinAddPowerMonoid ℕ) :
    natGapSet X = intGapSet ((Nat.cast : ℕ → ℤ) '' (X : Set ℕ)) := rfl

lemma mem_natGapSet_iff {X : ReducedFinAddPowerMonoid ℕ} {d : ℕ} :
    d ∈ natGapSet X ↔
      0 < d ∧ ∃ x ∈ X, x + d ∈ X ∧ ∀ z ∈ X, x < z → z < x + d → False := by
  rw [natGapSet_def, mem_intGapSet]
  constructor
  · rintro ⟨hd, y, hyEq⟩
    have hy_in : y ∈ ((Nat.cast : ℕ → ℤ) '' (X : Set ℕ)) ∩ Set.Icc y (y + d) := by
      rw [← hyEq]; exact Set.mem_insert y _
    have hyd_in : y + d ∈ ((Nat.cast : ℕ → ℤ) '' (X : Set ℕ)) ∩ Set.Icc y (y + d) := by
      rw [← hyEq]; exact Set.mem_insert_of_mem y rfl
    obtain ⟨x, hx, rfl⟩ := hy_in.1
    obtain ⟨x', hx', hx'Eq⟩ := hyd_in.1
    have hx'val : x' = x + d := by omega
    refine ⟨hd, x, hx, hx'val ▸ hx', fun z hz hxz hzx ↦ ?_⟩
    have hz_in : (z : ℤ) ∈ ({(x : ℤ), (x : ℤ) + (d : ℤ)} : Set ℤ) := by
      rw [hyEq]
      exact ⟨⟨z, hz, rfl⟩, ⟨by omega, by omega⟩⟩
    rcases Set.mem_insert_iff.mp hz_in with h1 | h2
    · omega
    · rw [Set.mem_singleton_iff] at h2; omega
  · rintro ⟨hd, x, hx, hxd, hno⟩
    refine ⟨hd, (x : ℤ), Set.Subset.antisymm ?_ ?_⟩
    · rintro y hy
      rcases Set.mem_insert_iff.mp hy with rfl | hy'
      · exact ⟨⟨x, hx, rfl⟩, ⟨le_rfl, by omega⟩⟩
      · rw [Set.mem_singleton_iff] at hy'
        subst hy'
        exact ⟨⟨x + d, hxd, by push_cast; rfl⟩, ⟨by omega, le_rfl⟩⟩
    · rintro y ⟨⟨z, hz, rfl⟩, hlo, hhi⟩
      have hzx : x ≤ z := by omega
      have hzd : z ≤ x + d := by omega
      by_cases h1 : z = x
      · subst h1; exact Set.mem_insert _ _
      · by_cases h2 : z = x + d
        · subst h2; exact Set.mem_insert_of_mem _ (by push_cast; rfl)
        · exact False.elim (hno z hz (lt_of_le_of_ne hzx (Ne.symm h1)) (lt_of_le_of_ne hzd h2))

lemma le_natMax_of_mem_natGapSet {X : ReducedFinAddPowerMonoid ℕ} {d : ℕ}
    (hd : d ∈ natGapSet X) : d ≤ natMax X := by
  obtain ⟨_, x, _, hxd, _⟩ := mem_natGapSet_iff.mp hd
  have hle := le_natMax hxd
  omega

lemma bddAbove_natGapSet (X : ReducedFinAddPowerMonoid ℕ) : BddAbove (natGapSet X) :=
  ⟨natMax X, fun _ hd ↦ le_natMax_of_mem_natGapSet hd⟩

/-- The natural-valued maximum gap `maxGap(X) : ℕ` of `X : ReducedFinAddPowerMonoid ℕ`. -/
noncomputable def natMaxGap (X : ReducedFinAddPowerMonoid ℕ) : ℕ :=
  sSup (natGapSet X)

/-- Definitional unfolding of `natMaxGap`. -/
lemma natMaxGap_def (X : ReducedFinAddPowerMonoid ℕ) :
    natMaxGap X = sSup (natGapSet X) := rfl

lemma coe_natMaxGap (X : ReducedFinAddPowerMonoid ℕ) :
    (natMaxGap X : ℕ∞) = intMaxGap ((Nat.cast : ℕ → ℤ) '' (X : Set ℕ)) := by
  by_cases hemp : (natGapSet X).Nonempty
  · have hmem : natMaxGap X ∈ natGapSet X := Nat.sSup_mem hemp (bddAbove_natGapSet X)
    rw [natMaxGap_def, intMaxGap_def, ← natGapSet_def]
    apply le_antisymm
    · rw [← natMaxGap_def]
      exact le_sSup (Set.mem_image_of_mem Nat.cast hmem)
    · refine sSup_le ?_
      rintro _ ⟨d, hd, rfl⟩
      exact Nat.cast_le.mpr (le_csSup (bddAbove_natGapSet X) hd)
  · rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 : natMaxGap X = 0 := by rw [natMaxGap_def, hemp, csSup_empty]; rfl
    rw [h0, Nat.cast_zero, intMaxGap_def, ← natGapSet_def, hemp, Set.image_empty, sSup_empty]
    rfl

lemma le_natMaxGap_of_mem {X : ReducedFinAddPowerMonoid ℕ} {d : ℕ} (hd : d ∈ natGapSet X) :
    d ≤ natMaxGap X :=
  le_csSup (bddAbove_natGapSet X) hd

lemma natMaxGap_mem_natGapSet {X : ReducedFinAddPowerMonoid ℕ} (hpos : 0 < natMaxGap X) :
    natMaxGap X ∈ natGapSet X := by
  have hne : (natGapSet X).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 : natMaxGap X = 0 := by rw [natMaxGap_def, hemp, csSup_empty]; rfl
    omega
  exact Nat.sSup_mem hne (bddAbove_natGapSet X)

@[simp, grind =]
lemma natMaxGap_zero : natMaxGap (0 : ReducedFinAddPowerMonoid ℕ) = 0 := by
  have hemp : natGapSet 0 = ∅ := by
    ext d
    simp only [mem_natGapSet_iff, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
    intro hd x hx hxd _
    simp only [mem_zero_iff] at hx hxd
    omega
  rw [natMaxGap_def, hemp, csSup_empty]
  rfl

@[simp, grind =]
lemma natMaxGap_pair {a : ℕ} (ha : 0 < a) : natMaxGap (pair a) = a := by
  have hmem : a ∈ natGapSet (pair a) := mem_natGapSet_iff.mpr
    ⟨ha, 0, (pair a).zero_mem, by rw [zero_add]; exact mem_pair_iff.mpr (Or.inr rfl),
      fun z hz h0 hza ↦ by rcases mem_pair_iff.mp hz with rfl | rfl <;> omega⟩
  apply le_antisymm
  · exact (csSup_le_iff (bddAbove_natGapSet _) ⟨a, hmem⟩).mpr fun d hd ↦
      by simpa [natMax_pair] using le_natMax_of_mem_natGapSet hd
  · exact le_natMaxGap_of_mem hmem

/-- Equation `equ:11-05-23-1926` (lower inclusion): `{0, max X + h} ⊆ X + ⟦0, h⟧`
(`sect_2.tex:202`). -/
theorem pair_le_add_natIcc (X : ReducedFinAddPowerMonoid ℕ) (h : ℕ) :
    pair (natMax X + h) ≤ X + natIcc h := by
  intro z hz
  rcases mem_pair_iff.mp hz with rfl | rfl
  · exact (X + natIcc h).zero_mem
  · exact mem_add.mpr ⟨natMax X, natMax_mem X, h, mem_natIcc.mpr le_rfl, rfl⟩

/-- Equation `equ:11-05-23-1926` (upper inclusion): `X + ⟦0, h⟧ ⊆ ⟦0, max X + h⟧`
(`sect_2.tex:202`). -/
theorem add_natIcc_le_natIcc (X : ReducedFinAddPowerMonoid ℕ) (h : ℕ) :
    X + natIcc h ≤ natIcc (natMax X + h) := by
  intro z hz
  obtain ⟨x, hx, t, ht, rfl⟩ := mem_add.mp hz
  rw [mem_natIcc] at ht ⊢
  exact Nat.add_le_add (le_natMax hx) ht

/-- Equation `equ:11-05-23-1926` (strict-inclusion characterization):
`X + ⟦0, h⟧ ⊊ ⟦0, max X + h⟧ ↔ h + 2 ≤ maxGap(X)` (`sect_2.tex:202–206`). -/
theorem add_natIcc_lt_natIcc_iff (X : ReducedFinAddPowerMonoid ℕ) (h : ℕ) :
    X + natIcc h < natIcc (natMax X + h) ↔ h + 2 ≤ natMaxGap X := by
  rw [lt_iff_le_and_ne]
  simp only [add_natIcc_le_natIcc, true_and]
  constructor
  · intro hne
    have hex : ∃ z ∈ natIcc (natMax X + h), z ∉ X + natIcc h := by
      by_contra hall
      push Not at hall
      exact hne (le_antisymm (add_natIcc_le_natIcc X h) hall)
    obtain ⟨z, hzIcc, hzNot⟩ := hex
    rw [mem_natIcc] at hzIcc
    have hz_gt_h : h < z := by
      by_contra hzh
      exact hzNot (mem_add.mpr ⟨0, X.zero_mem, z, mem_natIcc.mpr (by omega), zero_add z⟩)
    have hz_lt_max : z < natMax X := by
      by_contra hzm
      exact hzNot (mem_add.mpr ⟨natMax X, natMax_mem X, z - natMax X,
        mem_natIcc.mpr (by omega), by omega⟩)
    let below := (toFinset X).filter (· < z - h)
    have hbelow_ne : below.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨zero_mem_toFinset X, by omega⟩⟩
    let above := (toFinset X).filter (z < ·)
    have habove_ne : above.Nonempty :=
      ⟨natMax X, Finset.mem_filter.mpr ⟨mem_toFinset.mpr (natMax_mem X), hz_lt_max⟩⟩
    set x := below.max' hbelow_ne
    set y := above.min' habove_ne
    have hx_filt := Finset.mem_filter.mp (below.max'_mem hbelow_ne)
    have hy_filt := Finset.mem_filter.mp (above.min'_mem habove_ne)
    have hxX : x ∈ X := mem_toFinset.mp hx_filt.1
    have hx_lt : x < z - h := hx_filt.2
    have hyX : y ∈ X := mem_toFinset.mp hy_filt.1
    have hy_gt : z < y := hy_filt.2
    have hd_pos : 0 < y - x := by omega
    have hgap : y - x ∈ natGapSet X := by
      refine mem_natGapSet_iff.mpr ⟨hd_pos, x, hxX, by rwa [Nat.add_sub_cancel' (by omega)], ?_⟩
      intro w hw hxw hwy
      by_cases hwl : w < z - h
      · have hw_b : w ∈ below := Finset.mem_filter.mpr ⟨mem_toFinset.mpr hw, hwl⟩
        have := below.le_max' w hw_b
        omega
      · by_cases hwa : z < w
        · have hw_a : w ∈ above := Finset.mem_filter.mpr ⟨mem_toFinset.mpr hw, hwa⟩
          have := above.min'_le w hw_a
          omega
        · have hw_mem : z ∈ X + natIcc h :=
            mem_add.mpr ⟨w, hw, z - w, mem_natIcc.mpr (by omega), by omega⟩
          exact hzNot hw_mem
    have hgap_le := le_natMaxGap_of_mem hgap
    omega
  · intro hle heq
    have hpos : 0 < natMaxGap X := by omega
    obtain ⟨_, x, _, hxd, hno⟩ := mem_natGapSet_iff.mp (natMaxGap_mem_natGapSet hpos)
    set z := x + natMaxGap X - 1
    have hzIcc : z ∈ natIcc (natMax X + h) := by
      rw [mem_natIcc]
      have hmax := le_natMax hxd
      omega
    have hz_add : z ∈ X + natIcc h := heq.symm ▸ hzIcc
    obtain ⟨w, hw, t, ht, hwt⟩ := mem_add.mp hz_add
    rw [mem_natIcc] at ht
    exact hno w hw (by omega) (by omega)

/-- Integer-cast variant matching `h ≤ (natMaxGap X : ℤ) - 2` in `sect_2.tex:206`. -/
theorem add_natIcc_lt_natIcc_iff_int (X : ReducedFinAddPowerMonoid ℕ) (h : ℕ) :
    X + natIcc h < natIcc (natMax X + h) ↔ (h : ℤ) ≤ (natMaxGap X : ℤ) - 2 := by
  rw [add_natIcc_lt_natIcc_iff]
  omega

lemma natMaxGap_le_one_iff (X : ReducedFinAddPowerMonoid ℕ) :
    natMaxGap X ≤ 1 ↔ X = natIcc (natMax X) := by
  have h0 := add_natIcc_lt_natIcc_iff X 0
  rw [natIcc_zero, add_zero, add_zero] at h0
  constructor
  · intro hle
    by_contra hne
    have hlt : X < natIcc (natMax X) := lt_of_le_of_ne (le_natIcc_natMax X) hne
    have := h0.mp hlt
    omega
  · intro heq
    by_contra hgt
    have hlt := h0.mpr (by omega)
    exact hlt.ne heq

lemma natMaxGap_eq_zero_iff (X : ReducedFinAddPowerMonoid ℕ) :
    natMaxGap X = 0 ↔ X = 0 := by
  constructor
  · intro h0
    by_contra hne
    have hpos : 0 < natMax X := natMax_pos_iff.mpr hne
    let Spos := (toFinset X).erase 0
    have hSpos_ne : Spos.Nonempty :=
      ⟨natMax X, Finset.mem_erase.mpr ⟨Nat.ne_of_gt hpos, mem_toFinset.mpr (natMax_mem X)⟩⟩
    set m := Spos.min' hSpos_ne
    have hm_mem := Finset.mem_erase.mp (Spos.min'_mem hSpos_ne)
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm_mem.1
    have hm_X : m ∈ X := mem_toFinset.mp hm_mem.2
    have hgap : m ∈ natGapSet X := by
      refine mem_natGapSet_iff.mpr ⟨hm_pos, 0, X.zero_mem, by simpa using hm_X, ?_⟩
      intro z hz hz0 hzm
      have hzS : z ∈ Spos := Finset.mem_erase.mpr ⟨Nat.ne_of_gt hz0, mem_toFinset.mpr hz⟩
      have hle := Spos.min'_le z hzS
      omega
    have := le_natMaxGap_of_mem hgap
    omega
  · rintro rfl
    exact natMaxGap_zero

end GapSet

/-! ### 2. Automorphism invariance of `maxGap` (`lem:max-delta-preserving`) -/

section MaxGapInvariance

private lemma natMaxGap_le_aut (f : AddAut (ReducedFinAddPowerMonoid ℕ))
    (X : ReducedFinAddPowerMonoid ℕ) : natMaxGap X ≤ natMaxGap (f X) := by
  by_contra hlt
  have hdt : natMaxGap (f X) < natMaxGap X := lt_of_not_ge hlt
  set d := natMaxGap (f X)
  by_cases hd0 : d = 0
  · have hfX0 : f X = 0 := (natMaxGap_eq_zero_iff (f X)).mp hd0
    have hX0 : X = 0 := f.injective (hfX0.trans (map_zero f).symm)
    rw [hX0, natMaxGap_zero] at hdt
    omega
  · by_cases hd1 : d = 1
    · have hfX_eq : f X = natIcc (natMax (f X)) := (natMaxGap_le_one_iff (f X)).mp (by omega)
      rw [natMax_aut, ← aut_natIcc f (natMax X)] at hfX_eq
      have hX_eq := f.injective hfX_eq
      have hX_le : natMaxGap X ≤ 1 := (natMaxGap_le_one_iff X).mpr hX_eq
      omega
    · have hd2 : 2 ≤ d := by omega
      set h := d - 1
      have hnot_lt : ¬ (h + 2 ≤ d) := by omega
      have hlt_X : h + 2 ≤ natMaxGap X := by omega
      have hfX_eq : f X + natIcc h = natIcc (natMax (f X) + h) := by
        have hle := add_natIcc_le_natIcc (f X) h
        by_contra hne
        have hstrict := (add_natIcc_lt_natIcc_iff (f X) h).mp (lt_of_le_of_ne hle hne)
        exact hnot_lt hstrict
      rw [natMax_aut, ← aut_natIcc f h, ← map_add, ← aut_natIcc f (natMax X + h)] at hfX_eq
      have hX_eq := f.injective hfX_eq
      exact ((add_natIcc_lt_natIcc_iff X h).mpr hlt_X).ne hX_eq

/-- **Lemma `lem:max-delta-preserving`**: every automorphism of `𝒫_{fin,0}(ℕ)` preserves
`maxGap` (`sect_2.tex:208–218`). -/
theorem natMaxGap_aut (f : AddAut (ReducedFinAddPowerMonoid ℕ))
    (X : ReducedFinAddPowerMonoid ℕ) : natMaxGap (f X) = natMaxGap X :=
  le_antisymm
    (by simpa [AddEquiv.symm_apply_apply] using natMaxGap_le_aut f.symm (f X))
    (natMaxGap_le_aut f X)

end MaxGapInvariance

end Papers.arxiv_2312_04439

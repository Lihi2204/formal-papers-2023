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

public import Papers.arxiv_2306_14734.FubiniRanking
public import Papers.arxiv_2306_14734.UnitParkingBlocks

import Mathlib.Tactic.FinCases

/-!
# Unit Fubini Rankings and Block, Multiplicity, and Inequality Characterizations

Formalizes permutation properties, block-length and preference-multiplicity characterizations,
and the inequality description on weakly increasing rearrangements for unit Fubini rankings
$\mathrm{UFR}_n = \mathrm{FR}_n \cap \mathrm{UPF}_n$ from Elder, Harris, Kretschmann, and
Martínez Mori (*Parking functions, Fubini rankings, and Boolean intervals in the weak order of
$\mathfrak{S}_n$*, `arxiv_v2.tex`, Sections 1 and 3).

## Main declarations

* **Permutation properties (`BasicUFR`)**:
  `prefCount_coe_perm`, `isParkingFunction_coe_perm`, `parkingOutcome_coe_perm`,
  `isUnitFubiniRanking_perm`.
* **Block, multiplicity, and inequality characterizations (`Characterizations`)**:
  `isUnitFubiniRanking_iff_forall_block_length_le_two`,
  `isUnitFubiniRanking_comp_perm`, `mem_unitFubiniRankings_comp_perm`,
  `IsUnitFubiniRanking.prefCount_le_two`,
  `isUnitFubiniRanking_iff_of_isUnitIntervalParkingFunction`,
  `isUnitFubiniRanking_iff_isFubiniRanking_and_prefCount_le_two`,
  `isUnitFubiniRanking_witness_4221`,
  `isFubiniRanking_and_not_isUnitFubiniRanking_4111`,
  `ufrLowerBound_ge_sub_one`, `ufrLowerBound_eq_of_add_two`,
  `isUnitFubiniRanking_iff_of_monotone`, `isUnitFubiniRanking_iff_comp_sort_bounds`,
  `IsUnitFubiniRanking.prefCount_eq_zero_iff`,
  `IsUnitFubiniRanking.prefCount_last_le_one`.

## Source correspondence

* `arxiv_v2.tex`:
  - Section 1 (lines 134–138) and Section 3 (`\label{thm: intersection}`, lines 396–502):
    `isUnitFubiniRanking_iff_forall_block_length_le_two`,
    `isUnitFubiniRanking_iff_of_isUnitIntervalParkingFunction`,
    `isUnitFubiniRanking_iff_isFubiniRanking_and_prefCount_le_two`,
    `isUnitFubiniRanking_iff_of_monotone`, `isUnitFubiniRanking_iff_comp_sort_bounds`.
-/

public section

namespace Papers.arxiv_2306_14734

open Combinatorics

/-! ### Permutation preferences and unit Fubini rankings -/

section BasicUFR

/-- In any permutation `π : Equiv.Perm (Fin n)`, every rank `v : Fin n` occurs once. -/
@[scoped simp]
theorem prefCount_coe_perm {n : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin n) :
    prefCount (⇑π) v = 1 := by
  rw [prefCount_def, Finset.card_eq_one]
  exact ⟨π⁻¹ v, by ext k; simp [Finset.mem_filter, Equiv.eq_symm_apply]⟩

/-- Every permutation `π : Equiv.Perm (Fin n)` defines a parking function. -/
theorem isParkingFunction_coe_perm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsParkingFunction ⇑π :=
  (isUnitIntervalParkingFunction_of_injective π.injective).isParkingFunction

/-- Under a permutation preference `⇑π`, every car parks at its preferred spot, so the parking
outcome equals `π`. -/
@[scoped simp]
theorem parkingOutcome_coe_perm {n : ℕ} (π : Equiv.Perm (Fin n))
    (hπ : IsParkingFunction ⇑π := isParkingFunction_coe_perm π) :
    parkingOutcome hπ = π :=
  (parkingOutcome_eq_iff hπ π).mpr ⟨fun _ ↦ le_rfl, fun _ _ h1 h2 ↦ absurd h1 (not_le_of_gt h2)⟩

/-- Every permutation `π : Equiv.Perm (Fin n)` defines a unit Fubini ranking. -/
theorem isUnitFubiniRanking_perm {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsUnitFubiniRanking ⇑π := by
  refine isUnitFubiniRanking_iff.mpr ⟨isFubiniRanking_iff.mpr fun i ↦ ?_,
    isUnitIntervalParkingFunction_of_injective π.injective⟩
  have hcard : (Finset.univ.filter fun j : Fin n ↦ π j < π i).card =
      (Finset.Iio (π i)).card :=
    Finset.card_equiv π fun j ↦ by simp [Finset.mem_Iio]
  rw [hcard, Fin.card_Iio]

end BasicUFR

/-! ### Block, multiplicity, and inequality characterizations of `UFR_n` -/

section Characterizations

private theorem count_ofFn {n : ℕ} {β : Type*} [DecidableEq β] (f : Fin n → β) (v : β) :
    (List.ofFn f).count v = (Finset.univ.filter fun i : Fin n ↦ f i = v).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ, List.count_cons, Fin.card_filter_univ_succ, ih, beq_iff_eq]
    split_ifs <;> omega

private theorem count_upfBlocks_flatten {n : ℕ} {α : Fin n → Fin n}
    (hα : IsParkingFunction α) (v : Fin n) :
    (upfBlocks α).flatten.count v = prefCount α v := by
  rw [upfBlocks_flatten hα, count_ofFn, prefCount_def]
  exact Finset.card_equiv (Tuple.sort α) fun i ↦ by simp

private theorem mem_upfBlocks_iff_head_eq_of_length_le_two {n : ℕ} {α : Fin n → Fin n}
    (hα : IsUnitIntervalParkingFunction α) (hlen : ∀ b ∈ upfBlocks α, b.length ≤ 2)
    {j : ℕ} (hj : j < (upfBlocks α).length) (v : Fin n) :
    v ∈ (upfBlocks α)[j] ↔
      v = (upfBreakIndices α)[j]'(by simpa [upfBlocks_length] using hj) := by
  have hpos := List.length_pos_of_ne_nil (ne_nil_of_mem_upfBlocks α (List.getElem_mem hj))
  have hle := hlen _ (List.getElem_mem hj)
  rcases (by omega : ((upfBlocks α)[j]).length = 1 ∨ ((upfBlocks α)[j]).length = 2)
    with h1 | h2
  · rw [upfBlocks_eq_singleton_of_length_eq_one hα hj h1, List.mem_singleton]
  · rw [upfBlocks_eq_pair_of_length_eq_two hα hj h2, List.mem_cons, List.mem_singleton, or_self]

private theorem count_upfBlocks_getElem_of_length_le_two {n : ℕ} {α : Fin n → Fin n}
    (hα : IsUnitIntervalParkingFunction α) (hlen : ∀ b ∈ upfBlocks α, b.length ≤ 2)
    {j : ℕ} (hj : j < (upfBlocks α).length) (v : Fin n) :
    ((upfBlocks α)[j]).count v =
      if v = (upfBreakIndices α)[j]'(by simpa [upfBlocks_length] using hj) then
        ((upfBlocks α)[j]).length
      else 0 := by
  have hpos := List.length_pos_of_ne_nil (ne_nil_of_mem_upfBlocks α (List.getElem_mem hj))
  have hle := hlen _ (List.getElem_mem hj)
  rcases (by omega : ((upfBlocks α)[j]).length = 1 ∨ ((upfBlocks α)[j]).length = 2)
    with h1 | h2
  · have hblk := upfBlocks_eq_singleton_of_length_eq_one hα hj h1
    rw [hblk, List.length_singleton]
    split_ifs with hv <;> simp [hv, eq_comm]
  · have hblk := upfBlocks_eq_pair_of_length_eq_two hα hj h2
    rw [hblk, List.length_cons, List.length_singleton]
    split_ifs with hv <;> simp [hv, eq_comm]

private theorem list_sum_count_blocks_eq {β : Type*} [DecidableEq β]
    (L : List (List β)) (v : β) :
    L.flatten.count v = ∑ j : Fin L.length, (L[j.1]).count v := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    rw [List.flatten_cons, List.count_append]
    simp only [List.length_cons, Fin.sum_univ_succ]
    simp [ih]

private theorem upfBreakIndices_getElem_inj {n : ℕ} (α : Fin n → Fin n)
    {j₁ j₂ : ℕ} (hj₁ : j₁ < (upfBreakIndices α).length)
    (hj₂ : j₂ < (upfBreakIndices α).length)
    (heq : (upfBreakIndices α)[j₁]'hj₁ = (upfBreakIndices α)[j₂]'hj₂) : j₁ = j₂ := by
  have hpair := List.pairwise_iff_getElem.mp (pairwise_lt_upfBreakIndices α)
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · exact absurd heq (ne_of_lt (hpair j₁ j₂ hj₁ hj₂ hlt))
  · rfl
  · exact absurd heq.symm (ne_of_lt (hpair j₂ j₁ hj₂ hj₁ hgt))

private theorem prefCount_eq_block_length_of_length_le_two {n : ℕ} {α : Fin n → Fin n}
    (hα : IsUnitIntervalParkingFunction α) (hlen : ∀ b ∈ upfBlocks α, b.length ≤ 2)
    {j : ℕ} (hj : j < (upfBlocks α).length) :
    prefCount α ((upfBreakIndices α)[j]'(by simpa [upfBlocks_length] using hj)) =
      ((upfBlocks α)[j]).length := by
  have hj' : j < (upfBreakIndices α).length := by simpa [upfBlocks_length] using hj
  rw [← count_upfBlocks_flatten hα.isParkingFunction, list_sum_count_blocks_eq]
  rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin (upfBlocks α).length)]
  · rw [count_upfBlocks_getElem_of_length_le_two hα hlen hj]; simp
  · intro j' _ hjne
    have hj'' : j'.1 < (upfBreakIndices α).length := by simpa [upfBlocks_length] using j'.isLt
    rw [count_upfBlocks_getElem_of_length_le_two hα hlen j'.isLt]
    split_ifs with heq
    · exact absurd (upfBreakIndices_getElem_inj α hj' hj'' heq)
        (fun h ↦ hjne (Fin.ext h.symm))
    · rfl
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

private theorem prefCount_eq_zero_of_length_le_two_of_ne {n : ℕ} {α : Fin n → Fin n}
    (hα : IsUnitIntervalParkingFunction α) (hlen : ∀ b ∈ upfBlocks α, b.length ≤ 2)
    {v : Fin n}
    (hv : ∀ j (hj : j < (upfBreakIndices α).length), v ≠ (upfBreakIndices α)[j]'hj) :
    prefCount α v = 0 := by
  rw [← count_upfBlocks_flatten hα.isParkingFunction, list_sum_count_blocks_eq]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hj' : j.1 < (upfBreakIndices α).length := by simpa [upfBlocks_length] using j.isLt
  rw [count_upfBlocks_getElem_of_length_le_two hα hlen j.isLt]
  exact ite_eq_right_iff.mpr fun heq ↦ absurd heq (hv j.1 hj')

private theorem break_val_eq_or_ge_succ {n : ℕ} {α : Fin n → Fin n} {j m : ℕ}
    (hj : j < (upfBlocks α).length) (hm : m < (upfBreakIndices α).length) (hjm : j < m) :
    ((upfBreakIndices α)[j]'(by simpa [upfBlocks_length] using hj) : ℕ) +
        ((upfBlocks α)[j]).length ≤
      ((upfBreakIndices α)[m]'hm : ℕ) := by
  have hj1 : j + 1 < (upfBlocks α).length := by
    have := (upfBlocks_length α).symm ▸ hm; omega
  have hj1' : j + 1 < (upfBreakIndices α).length := by simpa [upfBlocks_length] using hj1
  have hsucc := upfBreakIndices_succ_eq_add_length hj1
  have hpair := List.pairwise_iff_getElem.mp (pairwise_lt_upfBreakIndices α)
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hjm) with hme | hmlt
  · have hm_eq : m = j + 1 := by omega
    subst hm_eq; omega
  · have := Fin.lt_def.mp (hpair (j + 1) m hj1' hm hmlt); omega

/-- For a unit interval parking function `α`, `α` is a unit Fubini ranking if and only
if every block in its block structure has length at most `2`. -/
theorem isUnitFubiniRanking_iff_forall_block_length_le_two {n : ℕ} {α : Fin n → Fin n}
    (hα : IsUnitIntervalParkingFunction α) :
    IsUnitFubiniRanking α ↔ ∀ b ∈ upfBlocks α, b.length ≤ 2 := by
  rw [isUnitFubiniRanking_iff, and_iff_left hα]
  constructor
  · intro hfr b hb
    by_contra hnot
    have hge : 3 ≤ b.length := by omega
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
    have hj' : j < (upfBreakIndices α).length := by simpa [upfBlocks_length] using hj
    have hleq := upfBlocks_eq_of_three_le_length hα hj hge
    let i_j : Fin n := (upfBreakIndices α)[j]'hj'
    have hle_n := upfBreakIndices_add_length_le_n hj
    let w : Fin n := ⟨(i_j : ℕ) + 1, by omega⟩
    have hi_count : 2 ≤ ((upfBlocks α)[j]).count i_j := by
      have hpre : i_j :: i_j :: [] <+: (upfBlocks α)[j] := by
        rw [hleq]
        exact ⟨List.ofFn fun m : Fin (((upfBlocks α)[j]).length - 2) ↦
          ⟨(i_j : ℕ) + 1 + m.1, by omega⟩, rfl⟩
      calc 2 = (i_j :: i_j :: []).count i_j := by simp
        _ ≤ ((upfBlocks α)[j]).count i_j := hpre.sublist.count_le i_j
    have hw_count : 1 ≤ ((upfBlocks α)[j]).count w := by
      have hw_mem : w ∈ (upfBlocks α)[j] := by
        rw [hleq, List.mem_cons, List.mem_cons]
        right; right; rw [List.mem_ofFn]
        exact ⟨⟨0, by omega⟩, Fin.ext (by simp [w, i_j])⟩
      exact List.count_pos_iff.mpr hw_mem
    have hle_sub : ((upfBlocks α)[j]).Sublist (upfBlocks α).flatten :=
      List.sublist_flatten_of_mem (List.getElem_mem hj)
    have hi_pref : 2 ≤ prefCount α i_j := by
      rw [← count_upfBlocks_flatten hα.isParkingFunction]
      exact hi_count.trans (hle_sub.count_le i_j)
    have hw_pref : 1 ≤ prefCount α w := by
      rw [← count_upfBlocks_flatten hα.isParkingFunction]
      exact hw_count.trans (hle_sub.count_le w)
    have hdis := ((isFubiniRanking_iff_parking_and_disallowed α).mp hfr).2
    have hw0 := hdis i_j w (by simp [w]) (by change (i_j : ℕ) + 1 < _; omega)
    omega
  · intro hlen
    rw [isFubiniRanking_iff_parking_and_disallowed]
    refine ⟨hα.isParkingFunction, fun v w hvw hlt ↦ ?_⟩
    by_cases hv : ∃ (j : ℕ) (hj : j < (upfBreakIndices α).length),
        v = (upfBreakIndices α)[j]'hj
    · obtain ⟨j, hj', rfl⟩ := hv
      have hj : j < (upfBlocks α).length := by simpa [upfBlocks_length] using hj'
      have hcnt := prefCount_eq_block_length_of_length_le_two hα hlen hj
      have hpos := List.length_pos_of_ne_nil (ne_nil_of_mem_upfBlocks α (List.getElem_mem hj))
      have hle := hlen _ (List.getElem_mem hj)
      rcases (by omega : ((upfBlocks α)[j]).length = 1 ∨ ((upfBlocks α)[j]).length = 2)
        with h1 | h2
      · rw [hcnt, h1] at hlt; exact absurd hvw (by omega)
      · rw [hcnt, h2] at hlt
        have hw_val : (w : ℕ) = ((upfBreakIndices α)[j]'hj' : ℕ) + 1 := by omega
        refine prefCount_eq_zero_of_length_le_two_of_ne hα hlen fun m hm heq ↦ ?_
        have hpair := List.pairwise_iff_getElem.mp (pairwise_lt_upfBreakIndices α)
        rcases lt_trichotomy m j with hmj | rfl | hjm
        · have := Fin.lt_def.mp (hpair m j hm hj' hmj)
          have hweq := congrArg Fin.val heq; omega
        · have hweq := congrArg Fin.val heq; omega
        · have := break_val_eq_or_ge_succ hj hm hjm
          have hweq := congrArg Fin.val heq; omega
    · push Not at hv
      rw [prefCount_eq_zero_of_length_le_two_of_ne hα hlen hv] at hlt
      exact absurd hvw (by omega)

private theorem isUnitFubiniRanking_comp_perm_mp {n : ℕ} {α : Fin n → Fin n}
    (hα : IsUnitFubiniRanking α) (σ : Equiv.Perm (Fin n)) :
    IsUnitFubiniRanking (α ∘ σ) := by
  refine isUnitFubiniRanking_iff.mpr ⟨(isFubiniRanking_comp_perm α σ).mpr hα.isFubiniRanking, ?_⟩
  have hlen := (isUnitFubiniRanking_iff_forall_block_length_le_two
    hα.isUnitIntervalParkingFunction).mp hα
  refine (isUnitIntervalParkingFunction_rearrangement_iff_monotone_blocks
    hα.isUnitIntervalParkingFunction ⟨σ, rfl⟩).mpr fun b hb p q _ hp hq ↦ ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  rw [mem_upfBlocks_iff_head_eq_of_length_le_two hα.isUnitIntervalParkingFunction hlen hj] at hp hq
  rw [Function.comp_apply] at hp hq
  exact le_of_eq (hp.trans hq.symm)

/-- Unit Fubini rankings are invariant under permuting the competitors. -/
@[simp]
theorem isUnitFubiniRanking_comp_perm {n : ℕ} (α : Fin n → Fin n) (σ : Equiv.Perm (Fin n)) :
    IsUnitFubiniRanking (α ∘ σ) ↔ IsUnitFubiniRanking α :=
  ⟨fun h ↦ by
    have h' := isUnitFubiniRanking_comp_perm_mp h σ⁻¹
    rwa [show (α ∘ σ) ∘ ⇑σ⁻¹ = α from funext fun i ↦ by simp] at h',
   fun h ↦ isUnitFubiniRanking_comp_perm_mp h σ⟩

/-- Membership in `unitFubiniRankings` is invariant under permuting the competitors. -/
theorem mem_unitFubiniRankings_comp_perm {n : ℕ} (α : Fin n → Fin n)
    (σ : Equiv.Perm (Fin n)) :
    α ∘ σ ∈ unitFubiniRankings n ↔ α ∈ unitFubiniRankings n := by
  simp

/-- Any rank occurs at most twice in a unit Fubini ranking. -/
theorem IsUnitFubiniRanking.prefCount_le_two {n : ℕ} {α : Fin n → Fin n}
    (hα : IsUnitFubiniRanking α) (v : Fin n) : prefCount α v ≤ 2 :=
  prefCount_le_two_of_isUnitIntervalParkingFunction hα.isUnitIntervalParkingFunction v

/-- For a unit interval parking function `α`, `α` is a unit Fubini ranking if and only
if `α` is a Fubini ranking in which every rank occurs at most twice. -/
theorem isUnitFubiniRanking_iff_of_isUnitIntervalParkingFunction {n : ℕ} {α : Fin n → Fin n}
    (hα : IsUnitIntervalParkingFunction α) :
    IsUnitFubiniRanking α ↔ IsFubiniRanking α ∧ ∀ v : Fin n, prefCount α v ≤ 2 :=
  ⟨fun h ↦ ⟨h.isFubiniRanking, h.prefCount_le_two⟩,
   fun ⟨hfr, _⟩ ↦ isUnitFubiniRanking_iff.mpr ⟨hfr, hα⟩⟩

/-- A tuple `α : Fin n → Fin n` is a unit Fubini ranking if and only if it is a Fubini
ranking in which every rank occurs at most twice. -/
theorem isUnitFubiniRanking_iff_isFubiniRanking_and_prefCount_le_two {n : ℕ}
    (α : Fin n → Fin n) :
    IsUnitFubiniRanking α ↔ IsFubiniRanking α ∧ ∀ v : Fin n, prefCount α v ≤ 2 := by
  refine ⟨fun h ↦ ⟨h.isFubiniRanking, h.prefCount_le_two⟩, fun ⟨hfr, hle⟩ ↦ ?_⟩
  let α' := α ∘ Tuple.sort α
  have hfr' : IsFubiniRanking α' := (isFubiniRanking_comp_perm α (Tuple.sort α)).mpr hfr
  have hle' : ∀ v : Fin n, prefCount α' v ≤ 2 := fun v ↦ by
    rw [prefCount_comp_perm]; exact hle v
  have hpf' : IsParkingFunction α' :=
    (isFubiniRanking_iff_parking_and_disallowed α').mp hfr' |>.1
  have hmono' : Monotone α' := Tuple.monotone_sort α
  have hupf' : IsUnitIntervalParkingFunction α' := by
    rw [isUnitIntervalParkingFunction_iff_of_monotone hmono']
    refine fun i ↦ ⟨?_, ?_⟩
    · simpa [α', Tuple.sort_eq_refl_iff_monotone.mpr hmono'] using
        (isParkingFunction_iff_comp_sort_le α').mp hpf' i
    · have hsub : Finset.Iic i ⊆ (Finset.univ.filter fun j : Fin n ↦ α' j < α' i) ∪
          (Finset.univ.filter fun j : Fin n ↦ α' j = α' i) := fun j hj ↦ by
        rcases (hmono' (Finset.mem_Iic.mp hj)).lt_or_eq with hlt | heq
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩)
      have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [Fin.card_Iic, ← isFubiniRanking_iff.mp hfr' i, ← prefCount_def] at hcard
      have h2 := hle' (α' i)
      omega
  have hufr' : IsUnitFubiniRanking α' := isUnitFubiniRanking_iff.mpr ⟨hfr', hupf'⟩
  have hα_eq : α = α' ∘ ⇑((Tuple.sort α)⁻¹) := funext fun i ↦ by simp [α']
  rw [hα_eq, isUnitFubiniRanking_comp_perm]
  exact hufr'

/-- Positive unit Fubini ranking witness `(4, 2, 2, 1)` (0-indexed) on `Fin 4`. -/
theorem isUnitFubiniRanking_witness_4221 :
    IsUnitFubiniRanking (![3, 1, 1, 0] : Fin 4 → Fin 4) := by
  rw [isUnitFubiniRanking_iff_isFubiniRanking_and_prefCount_le_two, isFubiniRanking_iff]
  simp only [prefCount_def]
  decide

/-- Separating witness `(4, 1, 1, 1)` (0-indexed) on `Fin 4`: a Fubini ranking that is
not a unit Fubini ranking. -/
theorem isFubiniRanking_and_not_isUnitFubiniRanking_4111 :
    IsFubiniRanking (![3, 0, 0, 0] : Fin 4 → Fin 4) ∧
      ¬ IsUnitFubiniRanking (![3, 0, 0, 0] : Fin 4 → Fin 4) := by
  rw [isUnitFubiniRanking_iff_isFubiniRanking_and_prefCount_le_two, isFubiniRanking_iff]
  simp only [prefCount_def]
  decide

/-- Every value of `ufrLowerBound α' k` is at least `k - 1`. -/
theorem ufrLowerBound_ge_sub_one {n : ℕ} (α' : Fin n → Fin n) (k : Fin n) :
    k.1 - 1 ≤ ufrLowerBound α' k := by
  rw [ufrLowerBound_def]; split_ifs <;> omega

/-- When `k ≠ 0` and `α' (k - 1) + 2 = k`, `ufrLowerBound α' k = k`. -/
theorem ufrLowerBound_eq_of_add_two {n : ℕ} (α' : Fin n → Fin n) {k : Fin n}
    (hk : k.1 ≠ 0)
    (heq : (α' ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩ : ℕ) + 2 = k.1) :
    ufrLowerBound α' k = k.1 := by
  simp [ufrLowerBound_def, hk, heq]

/-- A weakly increasing tuple `α' : Fin n → Fin n` is a unit Fubini ranking if and only
if `ufrLowerBound α' k ≤ α' k ≤ k` for every `k : Fin n`. -/
theorem isUnitFubiniRanking_iff_of_monotone {n : ℕ} {α' : Fin n → Fin n}
    (hmono : Monotone α') :
    IsUnitFubiniRanking α' ↔
      ∀ k : Fin n, ufrLowerBound α' k ≤ (α' k : ℕ) ∧ (α' k : ℕ) ≤ k.1 := by
  constructor
  · intro h k
    have hupf :=
      (isUnitIntervalParkingFunction_iff_of_monotone hmono).mp h.isUnitIntervalParkingFunction k
    refine ⟨?_, Fin.le_def.mp hupf.1⟩
    rw [ufrLowerBound_def]
    split_ifs with hk0 heq
    · exact Nat.zero_le _
    · have hk2 : 2 ≤ k.1 := by omega
      let p : Fin n := ⟨k.1 - 1, by omega⟩
      let v : Fin n := ⟨k.1 - 2, by omega⟩
      have hvp : α' v = α' p := by
        refine le_antisymm (hmono (Fin.le_def.mpr (by simp [v, p]; omega))) ?_
        by_contra hlt
        have hlt' : α' v < α' p := lt_of_not_ge hlt
        have hsub : Finset.Iic v ⊆ Finset.univ.filter fun j : Fin n ↦ α' j < α' p :=
          fun j hj ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, lt_of_le_of_lt (hmono (Finset.mem_Iic.mp hj)) hlt'⟩
        have hcard := Finset.card_le_card hsub
        have hfr := isFubiniRanking_iff.mp h.isFubiniRanking p
        rw [Fin.card_Iic, ← hfr] at hcard
        have hp_lt : (α' p : ℕ) + 2 = k.1 := heq
        have hv_nat : (v : ℕ) = k.1 - 2 := rfl
        omega
      have hp_val : α' p = v := Fin.ext (by
        have : (α' p : ℕ) + 2 = k.1 := heq
        change (α' p : ℕ) = k.1 - 2; omega)
      have hcnt : 2 ≤ prefCount α' v := by
        rw [prefCount_def]
        have hsub : ({v, p} : Finset (Fin n)) ⊆
            Finset.univ.filter fun j : Fin n ↦ α' j = v := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvp.trans hp_val⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_val⟩
        have hne : v ≠ p := by simp [Fin.ext_iff, v, p]; omega
        exact (Finset.card_pair hne).symm.trans_le (Finset.card_le_card hsub)
      have hdis := ((isFubiniRanking_iff_parking_and_disallowed α').mp h.isFubiniRanking).2
      have hne_k1 : (α' k : ℕ) ≠ k.1 - 1 := by
        intro hkeq
        have hv_lt_p : (v : ℕ) < (p : ℕ) := by simp [v, p]; omega
        have hp_lt_sum : (p : ℕ) < (v : ℕ) + prefCount α' v := by
          have : (v : ℕ) = k.1 - 2 := rfl
          have : (p : ℕ) = k.1 - 1 := rfl
          omega
        have hw0 := hdis v p hv_lt_p hp_lt_sum
        rw [prefCount_def] at hw0
        have hk_mem : k ∈ Finset.univ.filter fun j : Fin n ↦ α' j = p :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ k, Fin.ext hkeq⟩
        rw [Finset.card_eq_zero.mp hw0] at hk_mem
        simp at hk_mem
      have hupf2 := hupf.2
      omega
    · have hupf2 := hupf.2; omega
  · intro hb
    have hupf : IsUnitIntervalParkingFunction α' := by
      refine (isUnitIntervalParkingFunction_iff_of_monotone hmono).mpr
        fun k ↦ ⟨Fin.le_def.mpr (hb k).2, ?_⟩
      have h1 := (ufrLowerBound_ge_sub_one α' k).trans (hb k).1
      omega
    refine (isUnitFubiniRanking_iff_forall_block_length_le_two hupf).mpr fun b hb_mem ↦ ?_
    by_contra hnot
    have hge : 3 ≤ b.length := by omega
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb_mem
    have hj' : j < (upfBreakIndices α').length := by simpa [upfBlocks_length] using hj
    have hle_n := upfBreakIndices_add_length_le_n hj
    let i_j : Fin n := (upfBreakIndices α')[j]'hj'
    let k1 : Fin n := ⟨(i_j : ℕ) + 1, by omega⟩
    let k2 : Fin n := ⟨(i_j : ℕ) + 2, by omega⟩
    have hsort : Tuple.sort α' = Equiv.refl _ := Tuple.sort_eq_refl_iff_monotone.mpr hmono
    have hnot_brk : ∀ m : Fin n, (i_j : ℕ) < m.1 →
        m.1 < (i_j : ℕ) + ((upfBlocks α')[j]).length → (α' m : ℕ) ≠ m.1 := by
      intro m hm1 hm2 heq
      have hmem_brk : m ∈ upfBreakIndices α' :=
        mem_upfBreakIndices.mpr (by simpa [hsort] using heq)
      obtain ⟨r, hr, hreq⟩ := List.mem_iff_getElem.mp hmem_brk
      have hpair := List.pairwise_iff_getElem.mp (pairwise_lt_upfBreakIndices α')
      have hm_val : ((upfBreakIndices α')[r]'hr : ℕ) = m.1 := congrArg Fin.val hreq
      rcases lt_trichotomy r j with hrj | rfl | hjr
      · have := Fin.lt_def.mp (hpair r j hr hj' hrj); omega
      · omega
      · have := break_val_eq_or_ge_succ hj hr hjr; omega
    have hk1_ne := hnot_brk k1 (by simp [k1]) (by simp [k1]; omega)
    have hk2_ne := hnot_brk k2 (by simp [k2]) (by simp [k2]; omega)
    have hk1_upf := (isUnitIntervalParkingFunction_iff_of_monotone hmono).mp hupf k1
    have hk2_upf := (isUnitIntervalParkingFunction_iff_of_monotone hmono).mp hupf k2
    have hk1_le : (α' k1 : ℕ) ≤ k1.1 := Fin.le_def.mp hk1_upf.1
    have hk2_le : (α' k2 : ℕ) ≤ k2.1 := Fin.le_def.mp hk2_upf.1
    have hk1_ge : k1.1 ≤ (α' k1 : ℕ) + 1 := hk1_upf.2
    have hk2_ge : k2.1 ≤ (α' k2 : ℕ) + 1 := hk2_upf.2
    have hk1_val : (α' k1 : ℕ) = (i_j : ℕ) := by
      simp only [k1] at hk1_ne hk1_le hk1_ge ⊢; omega
    have hk2_val : (α' k2 : ℕ) = (i_j : ℕ) + 1 := by
      simp only [k2] at hk2_ne hk2_le hk2_ge ⊢; omega
    have hlow2 := (hb k2).1
    have heq2 : (α' ⟨k2.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k2.isLt⟩ : ℕ) + 2 = k2.1 := by
      change (α' k1 : ℕ) + 2 = (i_j : ℕ) + 2; rw [hk1_val]
    rw [ufrLowerBound_eq_of_add_two α' (by simp [k2]) heq2] at hlow2
    change (i_j : ℕ) + 2 ≤ (α' k2 : ℕ) at hlow2
    omega

/-- A tuple `α : Fin n → Fin n` is a unit Fubini ranking if and only if its weakly
increasing rearrangement `α' = α ∘ Tuple.sort α` satisfies `ufrLowerBound α' k ≤ α' k ≤ k`
for all `k : Fin n`. -/
theorem isUnitFubiniRanking_iff_comp_sort_bounds {n : ℕ} (α : Fin n → Fin n) :
    IsUnitFubiniRanking α ↔
      ∀ k : Fin n,
        ufrLowerBound (α ∘ Tuple.sort α) k ≤ (α (Tuple.sort α k) : ℕ) ∧
          (α (Tuple.sort α k) : ℕ) ≤ k.1 := by
  have h1 : IsUnitFubiniRanking α ↔ IsUnitFubiniRanking (α ∘ Tuple.sort α) :=
    (isUnitFubiniRanking_comp_perm α (Tuple.sort α)).symm
  exact h1.trans (isUnitFubiniRanking_iff_of_monotone (Tuple.monotone_sort α))

/-- In a unit Fubini ranking `α : Fin n → Fin n`, a rank `w` is missing iff its predecessor
occurs twice. -/
theorem IsUnitFubiniRanking.prefCount_eq_zero_iff {n : ℕ} {α : Fin n → Fin n}
    (hα : IsUnitFubiniRanking α) (w : Fin n) :
    prefCount α w = 0 ↔ ∃ p : Fin n, p.1 + 1 = w.1 ∧ prefCount α p = 2 := by
  constructor
  · intro hw0
    let α' := α ∘ Tuple.sort α
    have hα' : IsUnitFubiniRanking α' := (isUnitFubiniRanking_comp_perm α (Tuple.sort α)).mpr hα
    have hmono' : Monotone α' := Tuple.monotone_sort α
    have hb := (isUnitFubiniRanking_iff_of_monotone hmono').mp hα'
    have hpw0 : prefCount α' w = 0 := by rw [prefCount_comp_perm]; exact hw0
    have hw_ne : α' w ≠ w := fun h ↦ by
      have hpos : 0 < prefCount α' w := by
        rw [prefCount_def]
        exact Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
      omega
    have hw_pos : 0 < w.1 := by
      rcases Nat.eq_zero_or_pos w.1 with hz | hp
      · exfalso; have h0 := (hb w).2; exact hw_ne (Fin.ext (by omega))
      · exact hp
    let p : Fin n := ⟨w.1 - 1, by omega⟩
    have hbw := hb w
    have hlow := ufrLowerBound_ge_sub_one α' w
    have hw_val : (α' w : ℕ) = w.1 - 1 := by
      have hne : (α' w : ℕ) ≠ w.1 := fun h ↦ hw_ne (Fin.ext h)
      omega
    have hne_two :
        (α' ⟨w.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) w.isLt⟩ : ℕ) + 2 ≠ w.1 := by
      intro heq
      have hlb := ufrLowerBound_eq_of_add_two α' hw_pos.ne' heq
      have hbw1 := hbw.1; omega
    have hbp := hb p
    have hlow_p := (ufrLowerBound_ge_sub_one α' p).trans hbp.1
    have hp_val : (α' p : ℕ) = w.1 - 1 := by
      have h1 : (α' p : ℕ) ≤ (α' w : ℕ) :=
        Fin.le_def.mp (hmono' (Fin.le_def.mpr (by simp [p])))
      have hp1 : p.1 = w.1 - 1 := rfl
      have hp2 : (α' p : ℕ) + 2 ≠ w.1 := hne_two
      have h3 : (α' p : ℕ) ≤ w.1 - 1 := hbp.2
      omega
    have hcnt2 : 2 ≤ prefCount α p := by
      rw [← prefCount_comp_perm α (Tuple.sort α) p, prefCount_def]
      have hsub : ({p, w} : Finset (Fin n)) ⊆
          Finset.univ.filter fun j : Fin n ↦ α' j = p := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext hp_val⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext hw_val⟩
      have hne_pw : p ≠ w := by simp [Fin.ext_iff, p]; omega
      exact (Finset.card_pair hne_pw).symm.trans_le (Finset.card_le_card hsub)
    refine ⟨p, by simp [p]; omega, le_antisymm (hα.prefCount_le_two p) hcnt2⟩
  · rintro ⟨p, hpw, hp2⟩
    have hdis := ((isFubiniRanking_iff_parking_and_disallowed α).mp hα.isFubiniRanking).2
    exact hdis p w (by omega) (by omega)

/-- The highest rank `n - 1` (0-indexed) occurs at most once in any unit Fubini ranking of
length `n`. -/
theorem IsUnitFubiniRanking.prefCount_last_le_one {n : ℕ} {α : Fin n → Fin n}
    (hα : IsUnitFubiniRanking α) {w : Fin n} (hw : w.1 + 1 = n) :
    prefCount α w ≤ 1 := by
  rcases Nat.eq_zero_or_pos (prefCount α w) with h0 | hpos
  · omega
  · have hadd := hα.isFubiniRanking.add_prefCount_le w hpos
    omega

end Characterizations

end Papers.arxiv_2306_14734

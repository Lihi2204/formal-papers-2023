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
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Nat.Choose.Multinomial

import PaperLib.Combinatorics.Enumerative.Twelvefold

/-!
# Bradt et al. Rearrangement Count and Hadaway--Harris Fubini Enumeration

This module proves the multinomial rearrangement enumeration for unit interval parking functions
(Bradt et al.) together with the Hadaway--Harris bijection and Fubini-number enumeration of unit
interval parking functions and Fubini rankings from Elder, Harris, Kretschmann, and Martínez Mori,
*Parking functions, Fubini rankings, and Boolean intervals in the weak order of $\mathfrak{S}_n$*
(`arxiv_v2.tex`, Sections 2.2 and 3).

## Main declarations

- **Bradt et al. rearrangement enumeration**:
  `Papers.arxiv_2306_14734.prod_factorial_mul_card_rearrangement`,
  `Papers.arxiv_2306_14734.card_filter_unitIntervalParkingFunctions_rearrangement`.
- **Hadaway--Harris bijection and Fubini-number enumeration**:
  `Papers.arxiv_2306_14734.unitIntervalParkingFunctionsEquivFubiniRankings`,
  `Papers.arxiv_2306_14734.card_unitIntervalParkingFunctions_eq_card_fubiniRankings`,
  `Papers.arxiv_2306_14734.card_fubiniRankings_eq_sum_Icc_stirlingSecond`,
  `Papers.arxiv_2306_14734.card_fubiniRankings_eq_sum_stirlingSecond`,
  `Papers.arxiv_2306_14734.card_unitIntervalParkingFunctions_eq_sum_Icc_stirlingSecond`,
  `Papers.arxiv_2306_14734.card_unitIntervalParkingFunctions_eq_sum_stirlingSecond`,
  `Papers.arxiv_2306_14734.card_unitIntervalParkingFunctions_fin3`.

## Source correspondence

* `arxiv_v2.tex`:
  - `\label{eq:fubini numbers}` (Section 2.2, lines 363–373):
    `unitIntervalParkingFunctionsEquivFubiniRankings`,
    `card_unitIntervalParkingFunctions_eq_card_fubiniRankings`,
    `card_fubiniRankings_eq_sum_Icc_stirlingSecond`,
    `card_fubiniRankings_eq_sum_stirlingSecond`,
    `card_unitIntervalParkingFunctions_eq_sum_Icc_stirlingSecond`,
    `card_unitIntervalParkingFunctions_eq_sum_stirlingSecond`.
  - `\label{thm:upf_rearrangement}` part 1, `\label{eq:rearrange count}` (Section 3,
    lines 429–433):
    `prod_factorial_mul_card_rearrangement`,
    `card_filter_unitIntervalParkingFunctions_rearrangement`.
-/

public section

namespace Papers.arxiv_2306_14734

open Combinatorics
open scoped Nat

private theorem sum_fin_list_length_eq {β : Type*} (L : List (List β)) :
    (∑ j : Fin L.length, (L[j.1]).length) = L.flatten.length := by
  induction L with
  | nil => simp
  | cons a rest ih => simp [Fin.sum_univ_succ, ih]

private theorem sigma_surj_ext {n : ℕ}
    {x y : Σ k : Finset.Icc 1 n, {f : Fin n → Fin k.1 // Function.Surjective f}}
    (hk : x.1.1 = y.1.1) (hf : ∀ i : Fin n, (x.2.1 i : ℕ) = (y.2.1 i : ℕ)) : x = y := by
  rcases x with ⟨⟨k₁, hk₁⟩, ⟨f₁, hf₁⟩⟩; rcases y with ⟨⟨k₂, hk₂⟩, ⟨f₂, hf₂⟩⟩
  dsimp only at hk hf; subst hk
  congr 1; apply Subtype.ext; funext i; exact Fin.ext (hf i)

private theorem sigma_mk_cast {ι : Type*} {β : ι → Type*} {j : ι} {p : Σ i, β i}
    (hp : p.1 = j) : (⟨j, cast (congrArg β hp) p.2⟩ : Σ i, β i) = p := by
  rcases p with ⟨i, x⟩; dsimp only at hp; subst hp; rfl

private theorem cast_snd_eq {ι : Type*} {β : ι → Type*} {j : ι} {q : Σ i, β i}
    {k : β j} (hq : q = ⟨j, k⟩) (hq1 : q.1 = j) :
    cast (congrArg β hq1) q.2 = k := by
  subst hq; rfl

/-! ### Canonical monotone unit interval parking function from block lengths -/

private def blockStart {m : ℕ} (L : Fin m → ℕ) (j : Fin m) : ℕ :=
  ∑ t ∈ Finset.Iio j, L t

private theorem blockStart_zero {m : ℕ} (L : Fin m → ℕ) (hm : 0 < m) :
    blockStart L ⟨0, hm⟩ = 0 := by
  rw [blockStart, Finset.sum_eq_zero]
  intro t ht; exact absurd (Fin.lt_def.mp (Finset.mem_Iio.mp ht)) (Nat.not_lt_zero _)

private theorem blockStart_add_le {m : ℕ} (L : Fin m → ℕ) (j : Fin m) :
    blockStart L j + L j ≤ ∑ t : Fin m, L t := by
  rw [blockStart, add_comm, ← Finset.sum_insert (Finset.mem_Iio.not.mpr (lt_irrefl j))]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private theorem blockStart_strictMono {m : ℕ} {L : Fin m → ℕ}
    (hL_pos : ∀ j : Fin m, 0 < L j) : StrictMono (blockStart L) := by
  intro j₁ j₂ hlt
  have hsub : insert j₁ (Finset.Iio j₁) ⊆ Finset.Iio j₂ := fun t ht ↦ by
    rcases Finset.mem_insert.mp ht with rfl | ht'
    · exact Finset.mem_Iio.mpr hlt
    · exact Finset.mem_Iio.mpr (lt_trans (Finset.mem_Iio.mp ht') hlt)
  have hle : L j₁ + blockStart L j₁ ≤ blockStart L j₂ := by
    rw [blockStart, blockStart, ← Finset.sum_insert (Finset.mem_Iio.not.mpr (lt_irrefl j₁))]
    exact Finset.sum_le_sum_of_subset hsub
  have hpos := hL_pos j₁; omega

private theorem blockStart_succ {m : ℕ} (L : Fin m → ℕ) {j : ℕ} (hj1 : j + 1 < m) :
    blockStart L ⟨j + 1, hj1⟩ = blockStart L ⟨j, Nat.lt_of_succ_lt hj1⟩ +
      L ⟨j, Nat.lt_of_succ_lt hj1⟩ := by
  have heq : Finset.Iio (⟨j + 1, hj1⟩ : Fin m) =
      insert ⟨j, Nat.lt_of_succ_lt hj1⟩ (Finset.Iio ⟨j, Nat.lt_of_succ_lt hj1⟩) := by
    ext t; simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff]; omega
  rw [blockStart, blockStart, heq,
    Finset.sum_insert (Finset.mem_Iio.not.mpr (lt_irrefl _)), add_comm]

private theorem blockStart_last_add {m : ℕ} (L : Fin m → ℕ) {j : ℕ} (hj : j < m)
    (hlast : j + 1 = m) :
    blockStart L ⟨j, hj⟩ + L ⟨j, hj⟩ = ∑ t : Fin m, L t := by
  have huniv : insert (⟨j, hj⟩ : Fin m) (Finset.Iio (⟨j, hj⟩ : Fin m)) = Finset.univ := by
    ext t; simp only [Finset.mem_insert, Finset.mem_Iio, Finset.mem_univ, iff_true,
      Fin.ext_iff, Fin.lt_def]; omega
  rw [blockStart, add_comm, ← Finset.sum_insert (Finset.mem_Iio.not.mpr (lt_irrefl _)), huniv]

private def canonBlock {n m : ℕ} (L : Fin m → ℕ) (hL_sum : ∑ j : Fin m, L j = n)
    (i : Fin n) : Fin m :=
  have hm : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by
    subst hm0
    have hz : (∑ j : Fin 0, L j) = 0 := Finset.sum_empty
    exact absurd (hz.symm.trans hL_sum) (Fin.pos i).ne
  let S := Finset.univ.filter fun j : Fin m ↦ blockStart L j ≤ i.1
  have hS : S.Nonempty := ⟨⟨0, hm⟩, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by rw [blockStart_zero L hm]; exact Nat.zero_le _⟩⟩
  S.max' hS

private theorem canonBlock_blockStart {n m : ℕ} {L : Fin m → ℕ}
    (hL_pos : ∀ j : Fin m, 0 < L j) (hL_sum : ∑ j : Fin m, L j = n)
    (j : Fin m) (hj : blockStart L j < n) :
    canonBlock L hL_sum ⟨blockStart L j, hj⟩ = j := by
  let S := Finset.univ.filter fun t : Fin m ↦ blockStart L t ≤ blockStart L j
  have hS : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
  have hle : j ≤ S.max' hS := Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)
  have hge : S.max' hS ≤ j := by
    by_contra hgt
    have hlt := (blockStart_strictMono hL_pos) (lt_of_not_ge hgt)
    have hm' : blockStart L (S.max' hS) ≤ blockStart L j :=
      (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
    omega
  exact le_antisymm hge hle

private def canonMonoUPF {n m : ℕ} (L : Fin m → ℕ) (hL_sum : ∑ j : Fin m, L j = n)
    (i : Fin n) : Fin n :=
  ⟨if i.1 = blockStart L (canonBlock L hL_sum i) then i.1 else i.1 - 1, by
    split_ifs <;> omega⟩

private theorem monotone_canonMonoUPF {n m : ℕ} (L : Fin m → ℕ)
    (hL_sum : ∑ j : Fin m, L j = n) : Monotone (canonMonoUPF L hL_sum) := by
  intro i₁ i₂ hle; rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  · refine Fin.le_def.mpr ?_; dsimp only [canonMonoUPF]; split_ifs <;> omega

private theorem isUnitIntervalParkingFunction_canonMonoUPF {n m : ℕ} (L : Fin m → ℕ)
    (hL_sum : ∑ j : Fin m, L j = n) :
    IsUnitIntervalParkingFunction (canonMonoUPF L hL_sum) :=
  (isUnitIntervalParkingFunction_iff_of_monotone (monotone_canonMonoUPF L hL_sum)).mpr fun i ↦ by
    refine ⟨Fin.le_def.mpr ?_, ?_⟩ <;> · dsimp only [canonMonoUPF]; split_ifs <;> omega

private theorem upfBreakIndices_canonMonoUPF {n m : ℕ} {L : Fin m → ℕ}
    (hL_pos : ∀ j : Fin m, 0 < L j) (hL_sum : ∑ j : Fin m, L j = n) :
    upfBreakIndices (canonMonoUPF L hL_sum) =
      List.ofFn fun j : Fin m ↦
        ⟨blockStart L j, lt_of_lt_of_le (Nat.lt_add_of_pos_right (hL_pos j))
          ((blockStart_add_le L j).trans_eq hL_sum)⟩ := by
  let γ := canonMonoUPF L hL_sum
  let bs : List (Fin n) := List.ofFn fun j : Fin m ↦
    ⟨blockStart L j, lt_of_lt_of_le (Nat.lt_add_of_pos_right (hL_pos j))
      ((blockStart_add_le L j).trans_eq hL_sum)⟩
  have hmem_iff : ∀ k : Fin n, k ∈ upfBreakIndices γ ↔ k ∈ bs := fun k ↦ by
    rw [mem_upfBreakIndices, Tuple.sort_eq_refl_iff_monotone.mpr (monotone_canonMonoUPF L hL_sum),
      Equiv.refl_apply, List.mem_ofFn]
    constructor
    · intro hk; dsimp only [γ, canonMonoUPF] at hk
      by_cases heq : k.1 = blockStart L (canonBlock L hL_sum k)
      · exact ⟨canonBlock L hL_sum k, Fin.ext heq.symm⟩
      · simp only [heq, ↓reduceIte] at hk
        have hk0 : k.1 = 0 := by omega
        have hm : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by
          subst hm0
          have hz : (∑ j : Fin 0, L j) = 0 := Finset.sum_empty
          exact absurd (hz.symm.trans hL_sum) (Fin.pos k).ne
        exact ⟨⟨0, hm⟩, Fin.ext (by simp [blockStart_zero L hm, hk0])⟩
    · rintro ⟨j, rfl⟩; dsimp only [γ, canonMonoUPF]
      rw [canonBlock_blockStart hL_pos hL_sum j _]; simp
  have hpair_bs : bs.Pairwise (· < ·) :=
    List.pairwise_iff_getElem.mpr fun j₁ j₂ hj₁ hj₂ hlt ↦ by
      simp only [bs, List.getElem_ofFn]
      exact Fin.lt_def.mpr (blockStart_strictMono hL_pos (Fin.lt_def.mpr hlt))
  have hperm : List.Perm (upfBreakIndices γ) bs :=
    (List.perm_ext_iff_of_nodup (pairwise_lt_upfBreakIndices γ).nodup hpair_bs.nodup).mpr hmem_iff
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ absurd (lt_trans h1 h2) (lt_irrefl _))
    (pairwise_lt_upfBreakIndices γ) hpair_bs

private theorem upfBlocks_length_canonMonoUPF {n m : ℕ} {L : Fin m → ℕ}
    (hL_pos : ∀ j : Fin m, 0 < L j) (hL_sum : ∑ j : Fin m, L j = n) :
    (upfBlocks (canonMonoUPF L hL_sum)).length = m := by
  rw [upfBlocks_length, upfBreakIndices_canonMonoUPF hL_pos hL_sum, List.length_ofFn]

private theorem upfBlocks_getElem_length_canonMonoUPF {n m : ℕ} {L : Fin m → ℕ}
    (hL_pos : ∀ j : Fin m, 0 < L j) (hL_sum : ∑ j : Fin m, L j = n)
    (j : Fin (upfBlocks (canonMonoUPF L hL_sum)).length) :
    ((upfBlocks (canonMonoUPF L hL_sum))[j.1]).length =
      L ⟨j.1, Nat.lt_of_lt_of_eq j.isLt (upfBlocks_length_canonMonoUPF hL_pos hL_sum)⟩ := by
  have hj' : j.1 < m := Nat.lt_of_lt_of_eq j.isLt (upfBlocks_length_canonMonoUPF hL_pos hL_sum)
  have hbrk := upfBreakIndices_canonMonoUPF hL_pos hL_sum
  by_cases hj1 : j.1 + 1 < (upfBlocks (canonMonoUPF L hL_sum)).length
  · have hsuc := upfBreakIndices_succ_eq_add_length hj1
    have hj1' : j.1 + 1 < m := Nat.lt_of_lt_of_eq hj1 (upfBlocks_length_canonMonoUPF hL_pos hL_sum)
    simp only [hbrk, List.getElem_ofFn] at hsuc
    rw [blockStart_succ L hj1'] at hsuc; omega
  · have hlast : j.1 + 1 = (upfBlocks (canonMonoUPF L hL_sum)).length := by omega
    have hlast_eq := upfBreakIndices_last_add_length j.isLt hlast
    have hlast_m : j.1 + 1 = m := by
      have := upfBlocks_length_canonMonoUPF hL_pos hL_sum; omega
    simp only [hbrk, List.getElem_ofFn] at hlast_eq
    have hsum := blockStart_last_add L hj' hlast_m; omega

private theorem upfBreakIndices_getElem_eq_blockStart {n : ℕ} {α : Fin n → Fin n}
    (hα : IsUnitIntervalParkingFunction α) (hn : 0 < n)
    (j : ℕ) (hj : j < (upfBlocks α).length) :
    ((upfBreakIndices α)[j]'(by simpa [upfBlocks_length] using hj) : ℕ) =
      blockStart (fun t : Fin (upfBlocks α).length ↦ ((upfBlocks α)[t.1]).length) ⟨j, hj⟩ := by
  induction j with
  | zero =>
    have h0 := (upfBreakIndices_getElem_zero hα.isParkingFunction hn).2
      (by simpa [upfBlocks_length] using hj)
    rw [h0, blockStart_zero]
  | succ j ih =>
    have hj0 := Nat.lt_of_succ_lt hj
    rw [upfBreakIndices_succ_eq_add_length hj, ih hj0, blockStart_succ]

private theorem comp_sort_eq_canonMonoUPF {n : ℕ} {α : Fin n → Fin n}
    (hα : IsUnitIntervalParkingFunction α) (hn : 0 < n) :
    let L : Fin (upfBlocks α).length → ℕ := fun t ↦ ((upfBlocks α)[t.1]).length
    have hL_sum : ∑ t : Fin (upfBlocks α).length, L t = n := by
      rw [show (∑ t : Fin (upfBlocks α).length, L t) = (upfBlocks α).flatten.length from
        sum_fin_list_length_eq _, upfBlocks_flatten hα.isParkingFunction, List.length_ofFn]
    α ∘ Tuple.sort α = canonMonoUPF L hL_sum := by
  intro L hL_sum
  have hL_pos : ∀ t : Fin (upfBlocks α).length, 0 < L t := fun t ↦
    List.length_pos_of_ne_nil (ne_nil_of_mem_upfBlocks α (List.getElem_mem t.2))
  let β := α ∘ Tuple.sort α; let γ := canonMonoUPF L hL_sum
  have hβ_unit : IsUnitIntervalParkingFunction β := isUnitIntervalParkingFunction_comp_sort hα
  have hγ_unit : IsUnitIntervalParkingFunction γ :=
    isUnitIntervalParkingFunction_canonMonoUPF L hL_sum
  have hbrk_β : upfBreakIndices β = upfBreakIndices α := upfBreakIndices_comp_perm α (Tuple.sort α)
  have hbrk_αγ : upfBreakIndices α = upfBreakIndices γ := by
    rw [upfBreakIndices_canonMonoUPF hL_pos hL_sum]
    refine List.ext_getElem (by simp [upfBlocks_length]) fun j hj₁ hj₂ ↦ Fin.ext ?_
    simp only [List.getElem_ofFn]
    exact upfBreakIndices_getElem_eq_blockStart hα hn j (by simpa [upfBlocks_length] using hj₁)
  funext k; refine Fin.ext ?_
  have hbβ := comp_sort_bounds_of_isUnitIntervalParkingFunction hβ_unit k
  have hbγ := comp_sort_bounds_of_isUnitIntervalParkingFunction hγ_unit k
  rw [Tuple.sort_eq_refl_iff_monotone.mpr (Tuple.monotone_sort α), Equiv.refl_apply] at hbβ
  rw [Tuple.sort_eq_refl_iff_monotone.mpr (monotone_canonMonoUPF L hL_sum),
    Equiv.refl_apply] at hbγ
  have hk_iff : (β k : ℕ) = k.1 ↔ (γ k : ℕ) = k.1 := by
    have h1 : (β k : ℕ) = k.1 ↔ k ∈ upfBreakIndices β := by
      rw [mem_upfBreakIndices, Tuple.sort_eq_refl_iff_monotone.mpr (Tuple.monotone_sort α),
        Equiv.refl_apply]
    have h2 : (γ k : ℕ) = k.1 ↔ k ∈ upfBreakIndices γ := by
      rw [mem_upfBreakIndices, Tuple.sort_eq_refl_iff_monotone.mpr (monotone_canonMonoUPF L hL_sum),
        Equiv.refl_apply]
    rw [h1, h2, hbrk_β, hbrk_αγ]
  change k.1 ≤ (β k : ℕ) + 1 ∧ (β k : ℕ) ≤ k.1 at hbβ
  change k.1 ≤ (γ k : ℕ) + 1 ∧ (γ k : ℕ) ≤ k.1 at hbγ
  by_cases h : (β k : ℕ) = k.1
  · rw [h, hk_iff.mp h]
  · have h' : (γ k : ℕ) ≠ k.1 := fun hg ↦ h (hk_iff.mpr hg)
    dsimp only [β, γ] at hbβ hbγ h h'; omega

/-! ### Block-index and fiber reconstruction helpers -/

private theorem getElem_cast_eq {β : Type*} {L₁ L₂ : List β} (h : L₁ = L₂) (k : Fin L₁.length) :
    L₂[(Fin.cast (congrArg List.length h) k).1] = L₁[k.1] := by
  subst h; rfl

private theorem upfBlockIndex_val_eq_of_rearr {n : ℕ} {α γ : Fin n → Fin n}
    (hα : IsUnitIntervalParkingFunction α) (hγ : IsUnitIntervalParkingFunction γ)
    (hrearr : ∃ τ : Equiv.Perm (Fin n), α = γ ∘ τ) (x : Fin n)
    (hx : x ∈ (upfBlocks α)[(upfBlockIndex hα.isParkingFunction x).1]) :
    (upfBlockIndex hα.isParkingFunction x : ℕ) =
      (upfBlockIndex hγ.isParkingFunction x : ℕ) := by
  have hblk : upfBlocks α = upfBlocks γ := by
    obtain ⟨τ, rfl⟩ := hrearr; exact upfBlocks_comp_perm γ τ
  let j' : Fin (upfBlocks γ).length :=
    Fin.cast (congrArg List.length hblk) (upfBlockIndex hα.isParkingFunction x)
  have hx' : x ∈ (upfBlocks γ)[j'.1] :=
    (getElem_cast_eq hblk (upfBlockIndex hα.isParkingFunction x)).symm ▸ hx
  exact congrArg Fin.val (upfBlockIndex_eq_of_mem hγ hx').symm

private def reconstructFromFiber {n : ℕ} {α : Fin n → Fin n}
    (hα : IsUnitIntervalParkingFunction α) (f : Fin n → Fin (upfBlocks α).length)
    (hf : ∀ j : Fin (upfBlocks α).length,
      (Finset.univ.filter fun i : Fin n ↦ f i = j).card = ((upfBlocks α)[j.1]).length) :
    {σ : Fin n → Fin n // IsUnitIntervalParkingFunction σ ∧
      (∃ τ : Equiv.Perm (Fin n), σ = α ∘ τ) ∧
      ∀ i : Fin n, upfBlockIndex hα.isParkingFunction (σ i) = f i} :=
  ⟨_, reconstructFromFiber_spec hα f hf⟩

/-! ### Bradt et al. rearrangement count -/

private noncomputable def fiberEquivFin {n m : ℕ} {L : Fin m → ℕ} (f : Fin n → Fin m)
    (hf : ∀ j : Fin m, (Finset.univ.filter fun i : Fin n ↦ f i = j).card = L j)
    (j : Fin m) : {i : Fin n // f i = j} ≃ Fin (L j) :=
  let e1 : {i : Fin n // f i = j} ≃
      {i : Fin n // i ∈ Finset.univ.filter fun i : Fin n ↦ f i = j} :=
    { toFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ x.1, x.2⟩⟩
      invFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  e1.trans ((Finset.univ.filter fun i : Fin n ↦ f i = j).equivFinOfCardEq (hf j))

private noncomputable def sigmaFinEquivOfFiber {n m : ℕ} {L : Fin m → ℕ} (f : Fin n → Fin m)
    (hf : ∀ j : Fin m, (Finset.univ.filter fun i : Fin n ↦ f i = j).card = L j) :
    (Σ j : Fin m, Fin (L j)) ≃ Fin n :=
  (Equiv.sigmaCongrRight fun j ↦ (fiberEquivFin f hf j).symm).trans (Equiv.sigmaFiberEquiv f)

private theorem sigmaFinEquivOfFiber_symm_fst {n m : ℕ} {L : Fin m → ℕ} (f : Fin n → Fin m)
    (hf : ∀ j : Fin m, (Finset.univ.filter fun i : Fin n ↦ f i = j).card = L j) (i : Fin n) :
    ((sigmaFinEquivOfFiber f hf).symm i).1 = f i := by
  dsimp only [sigmaFinEquivOfFiber, Equiv.symm_trans_apply, Equiv.sigmaCongrRight_symm,
    Equiv.sigmaCongrRight_apply]
  have hsymm : (Equiv.sigmaFiberEquiv f).symm i = ⟨f i, ⟨i, rfl⟩⟩ :=
    (Equiv.symm_apply_eq _).mpr rfl
  rw [hsymm]
  rfl

private def sigmaPermEquiv {m : ℕ} (L : Fin m → ℕ) :
    (∀ j : Fin m, Equiv.Perm (Fin (L j))) ≃
      {h : Equiv.Perm (Σ j : Fin m, Fin (L j)) // ∀ j k, (h ⟨j, k⟩).1 = j} where
  toFun g := ⟨Equiv.sigmaCongrRight g, fun _ _ ↦ rfl⟩
  invFun h j :=
    have h2 : ∀ j' k', (h.1.symm ⟨j', k'⟩).1 = j' := fun j' k' ↦ by
      have happ := congrArg Sigma.fst (h.1.apply_symm_apply ⟨j', k'⟩)
      exact (h.2 (h.1.symm ⟨j', k'⟩).1 (h.1.symm ⟨j', k'⟩).2).symm.trans happ
    { toFun := fun k ↦ cast (congrArg (fun t ↦ Fin (L t)) (h.2 j k)) (h.1 ⟨j, k⟩).2
      invFun := fun k ↦ cast (congrArg (fun t ↦ Fin (L t)) (h2 j k)) (h.1.symm ⟨j, k⟩).2
      left_inv := fun k ↦ by
        dsimp only
        set y := h.1 ⟨j, k⟩
        have hy1 : y.1 = j := h.2 j k
        have hmk : (⟨j, cast (congrArg (fun t ↦ Fin (L t)) hy1) y.2⟩ :
            Σ t : Fin m, Fin (L t)) = y := sigma_mk_cast hy1
        have hsymm : h.1.symm ⟨j, cast (congrArg (fun t ↦ Fin (L t)) hy1) y.2⟩ =
            ⟨j, k⟩ := by rw [hmk]; exact h.1.symm_apply_apply ⟨j, k⟩
        exact cast_snd_eq hsymm (h2 j _)
      right_inv := fun k ↦ by
        dsimp only
        set y := h.1.symm ⟨j, k⟩
        have hy1 : y.1 = j := h2 j k
        have hmk : (⟨j, cast (congrArg (fun t ↦ Fin (L t)) hy1) y.2⟩ :
            Σ t : Fin m, Fin (L t)) = y := sigma_mk_cast hy1
        have happ : h.1 ⟨j, cast (congrArg (fun t ↦ Fin (L t)) hy1) y.2⟩ =
            ⟨j, k⟩ := by rw [hmk]; exact h.1.apply_symm_apply ⟨j, k⟩
        exact cast_snd_eq happ (h.2 j _) }
  left_inv g := by
    funext j; refine Equiv.ext fun k ↦ ?_
    exact cast_snd_eq (rfl : (⟨j, g j k⟩ : Σ t : Fin m, Fin (L t)) = ⟨j, g j k⟩) rfl
  right_inv h := by
    apply Subtype.ext; refine Equiv.ext fun ⟨j, k⟩ ↦ ?_
    exact sigma_mk_cast (h.2 j k)

private theorem fiberProdPerm_left_inv_helper {n m : ℕ} {L : Fin m → ℕ}
    (f f' : Fin n → Fin m)
    (hf : ∀ j : Fin m, (Finset.univ.filter fun i : Fin n ↦ f i = j).card = L j)
    (hf' : ∀ j : Fin m, (Finset.univ.filter fun i : Fin n ↦ f' i = j).card = L j)
    (hff' : f' = f) (g : ∀ j : Fin m, Equiv.Perm (Fin (L j)))
    (h1 : ∀ j k, (((Equiv.sigmaCongrRight g).trans (sigmaFinEquivOfFiber f hf)).trans
      (sigmaFinEquivOfFiber f' hf').symm ⟨j, k⟩).1 = j) :
    ((⟨f', hf'⟩ : {q : Fin n → Fin m // ∀ j, (Finset.univ.filter fun i ↦ q i = j).card = L j}),
      (sigmaPermEquiv L).symm ⟨((Equiv.sigmaCongrRight g).trans (sigmaFinEquivOfFiber f hf)).trans
        (sigmaFinEquivOfFiber f' hf').symm, h1⟩) = (⟨f, hf⟩, g) := by
  subst hff'
  have hpi : hf = hf' := Subsingleton.elim hf hf'
  subst hpi
  have heq : ((Equiv.sigmaCongrRight g).trans (sigmaFinEquivOfFiber f' hf)).trans
      (sigmaFinEquivOfFiber f' hf).symm = Equiv.sigmaCongrRight g :=
    Equiv.ext fun x ↦ by simp
  congr 1
  exact ((sigmaPermEquiv L).symm_apply_eq).mpr (Subtype.ext heq)

private theorem fiberProdPerm_inv_hf {n m : ℕ} {L : Fin m → ℕ}
    (e : (Σ j : Fin m, Fin (L j)) ≃ Fin n) (j : Fin m) :
    (Finset.univ.filter fun i : Fin n ↦ (e.symm i).1 = j).card = L j := by
  rw [← Fintype.card_fin (L j), ← Finset.card_univ]
  refine (Finset.card_bij (fun k _ ↦ e ⟨j, k⟩)
    (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
    (fun k₁ k₂ _ _ h ↦ ?_)
    (fun i hi ↦ ?_)).symm
  · have h' := congrArg e.symm h
    simp only [e.symm_apply_apply, Sigma.mk.inj_iff, heq_eq_eq, true_and] at h'
    exact h'
  · have hj' : (e.symm i).1 = j := (Finset.mem_filter.mp hi).2
    refine ⟨cast (congrArg (fun t ↦ Fin (L t)) hj') (e.symm i).2, Finset.mem_univ _, ?_⟩
    rw [sigma_mk_cast hj', e.apply_symm_apply]

private noncomputable def fiberProdPermEquivSigmaEquiv {n m : ℕ} (L : Fin m → ℕ) :
    {f : Fin n → Fin m // ∀ j : Fin m, (Finset.univ.filter fun i : Fin n ↦ f i = j).card = L j} ×
      (∀ j : Fin m, Equiv.Perm (Fin (L j))) ≃
      ((Σ j : Fin m, Fin (L j)) ≃ Fin n) where
  toFun p := (Equiv.sigmaCongrRight p.2).trans (sigmaFinEquivOfFiber p.1.1 p.1.2)
  invFun e :=
    let f : Fin n → Fin m := fun i ↦ (e.symm i).1
    have hf : ∀ j : Fin m, (Finset.univ.filter fun i : Fin n ↦ f i = j).card = L j :=
      fiberProdPerm_inv_hf e
    let h : Equiv.Perm (Σ j : Fin m, Fin (L j)) := e.trans (sigmaFinEquivOfFiber f hf).symm
    have h1 : ∀ j k, (h ⟨j, k⟩).1 = j := fun j k ↦ by
      dsimp only [h, Equiv.trans_apply]
      rw [sigmaFinEquivOfFiber_symm_fst]
      simp [f]
    (⟨f, hf⟩, (sigmaPermEquiv L).symm ⟨h, h1⟩)
  left_inv p := by
    rcases p with ⟨⟨f, hf⟩, g⟩
    dsimp only
    exact fiberProdPerm_left_inv_helper f _ hf _ (funext fun i ↦ by
      dsimp only [Equiv.symm_trans_apply, Equiv.sigmaCongrRight_symm, Equiv.sigmaCongrRight_apply]
      exact sigmaFinEquivOfFiber_symm_fst f hf i) g _
  right_inv e := by
    dsimp only
    let f : Fin n → Fin m := fun i ↦ (e.symm i).1
    have hf : ∀ j : Fin m, (Finset.univ.filter fun i : Fin n ↦ f i = j).card = L j :=
      fiberProdPerm_inv_hf e
    let h : Equiv.Perm (Σ j : Fin m, Fin (L j)) := e.trans (sigmaFinEquivOfFiber f hf).symm
    have h1 : ∀ j k, (h ⟨j, k⟩).1 = j := fun j k ↦ by
      dsimp only [h, Equiv.trans_apply]
      rw [sigmaFinEquivOfFiber_symm_fst]
      simp [f]
    have hsub : Equiv.sigmaCongrRight ((sigmaPermEquiv L).symm ⟨h, h1⟩) = h :=
      congrArg Subtype.val ((sigmaPermEquiv L).apply_symm_apply ⟨h, h1⟩)
    rw [hsub]
    refine Equiv.ext fun x ↦ ?_
    change (sigmaFinEquivOfFiber f hf) ((sigmaFinEquivOfFiber f hf).symm (e x)) = e x
    exact (sigmaFinEquivOfFiber f hf).apply_symm_apply (e x)

private noncomputable def rearrangementEquivFiber {n : ℕ} {α : Fin n → Fin n}
    (hα : IsUnitIntervalParkingFunction α) :
    {σ : Fin n → Fin n // σ ∈ (unitIntervalParkingFunctions n).filter
      fun σ : Fin n → Fin n ↦ ∃ τ : Equiv.Perm (Fin n), σ = α ∘ τ} ≃
      {f : Fin n → Fin (upfBlocks α).length //
        ∀ j : Fin (upfBlocks α).length,
          (Finset.univ.filter fun i : Fin n ↦ f i = j).card = ((upfBlocks α)[j.1]).length} where
  toFun p :=
    have hp := Finset.mem_filter.mp p.2
    ⟨fun i ↦ upfBlockIndex hα.isParkingFunction (p.1 i),
      card_filter_upfBlockIndex_eq hα hp.2⟩
  invFun q :=
    let res := reconstructFromFiber hα q.1 q.2
    ⟨res.1, Finset.mem_filter.mpr ⟨mem_unitIntervalParkingFunctions.mpr res.2.1, res.2.2.1⟩⟩
  left_inv p := by
    apply Subtype.ext
    have hp := Finset.mem_filter.mp p.2
    have hp_unit := mem_unitIntervalParkingFunctions.mp hp.1
    let f := fun i : Fin n ↦ upfBlockIndex hα.isParkingFunction (p.1 i)
    have hf := card_filter_upfBlockIndex_eq hα hp.2
    let res := reconstructFromFiber hα f hf
    exact eq_of_upfBlockIndex_eq_of_rearrangement hα res.2.1 res.2.2.1 hp_unit hp.2
      fun i ↦ res.2.2.2 i
  right_inv q := by
    apply Subtype.ext; funext i
    exact (reconstructFromFiber hα q.1 q.2).2.2.2 i

/-- Bradt et al. rearrangement factorial identity (`thm:upf_rearrangement`, part 1):
for any unit interval parking function `α` of length `n`, the product of the block-length
factorials times the number of unit interval parking rearrangements of `α` equals `n !`. -/
theorem prod_factorial_mul_card_rearrangement {n : ℕ} {α : Fin n → Fin n}
    (hα : IsUnitIntervalParkingFunction α) :
    (∏ j : Fin (upfBlocks α).length, ((upfBlocks α)[j.1]).length !) *
      (Finset.filter (fun σ : Fin n → Fin n ↦ ∃ τ : Equiv.Perm (Fin n), σ = α ∘ τ)
        (unitIntervalParkingFunctions n)).card = n ! := by
  let L : Fin (upfBlocks α).length → ℕ := fun j ↦ ((upfBlocks α)[j.1]).length
  have hL_sum : ∑ j : Fin (upfBlocks α).length, L j = n := by
    rw [sum_fin_list_length_eq, upfBlocks_flatten hα.isParkingFunction, List.length_ofFn]
  let e₀ : (Σ j : Fin (upfBlocks α).length, Fin (L j)) ≃ Fin n :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_sigma, Fintype.card_fin, hL_sum])
  let eSigmaPerm : ((Σ j : Fin (upfBlocks α).length, Fin (L j)) ≃ Fin n) ≃ Equiv.Perm (Fin n) :=
    { toFun := fun e ↦ e₀.symm.trans e
      invFun := fun π ↦ e₀.trans π
      left_inv := fun e ↦ by ext x; simp
      right_inv := fun π ↦ by ext x; simp }
  let eAll : {σ : Fin n → Fin n // σ ∈ (unitIntervalParkingFunctions n).filter
      fun σ : Fin n → Fin n ↦ ∃ τ : Equiv.Perm (Fin n), σ = α ∘ τ} ×
      (∀ j : Fin (upfBlocks α).length, Equiv.Perm (Fin (L j))) ≃ Equiv.Perm (Fin n) :=
    ((Equiv.prodCongrLeft fun _ ↦ rearrangementEquivFiber hα).trans
      (fiberProdPermEquivSigmaEquiv L)).trans eSigmaPerm
  have hcard := Fintype.card_congr eAll
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_pi, Fintype.card_perm,
    Fintype.card_fin] at hcard
  exact (mul_comm _ _).trans hcard

/-- Bradt et al. rearrangement count (`thm:upf_rearrangement`, part 1):
for any unit interval parking function `α` of length `n`, the number of rearrangements `σ` of `α`
that are unit interval parking functions equals the multinomial coefficient of the block lengths
of `upfBlocks α`. -/
theorem card_filter_unitIntervalParkingFunctions_rearrangement {n : ℕ} {α : Fin n → Fin n}
    (hα : IsUnitIntervalParkingFunction α) :
    (Finset.filter (fun σ : Fin n → Fin n ↦ ∃ τ : Equiv.Perm (Fin n), σ = α ∘ τ)
      (unitIntervalParkingFunctions n)).card =
      Nat.multinomial Finset.univ
        (fun j : Fin (upfBlocks α).length ↦ ((upfBlocks α)[j.1]).length) := by
  have hsum_L : (∑ j : Fin (upfBlocks α).length, ((upfBlocks α)[j.1]).length) = n := by
    rw [sum_fin_list_length_eq, upfBlocks_flatten hα.isParkingFunction, List.length_ofFn]
  have hspec := Nat.multinomial_spec (Finset.univ : Finset (Fin (upfBlocks α).length))
    (fun j ↦ ((upfBlocks α)[j.1]).length)
  rw [hsum_L, ← prod_factorial_mul_card_rearrangement hα] at hspec
  have hpos : 0 < ∏ j : Fin (upfBlocks α).length, ((upfBlocks α)[j.1]).length ! :=
    Finset.prod_pos fun j _ ↦ Nat.factorial_pos _
  exact (Nat.eq_of_mul_eq_mul_left hpos hspec).symm

/-! ### Hadaway--Harris bijection and Fubini numbers -/

private def upfToSurj {n : ℕ} (hn : 0 < n)
    (p : {α : Fin n → Fin n // α ∈ unitIntervalParkingFunctions n}) :
    Σ k : Finset.Icc 1 n, {f : Fin n → Fin k.1 // Function.Surjective f} :=
  let α := p.1
  have hα' := mem_unitIntervalParkingFunctions.mp p.2
  let m := (upfBlocks α).length
  have hm_pos : 0 < m := by
    rw [show m = (upfBreakIndices α).length from upfBlocks_length α]
    exact (upfBreakIndices_getElem_zero hα'.isParkingFunction hn).1
  have hsum_L : ∑ j : Fin m, ((upfBlocks α)[j.1]).length = n := by
    rw [sum_fin_list_length_eq, upfBlocks_flatten hα'.isParkingFunction, List.length_ofFn]
  have hm_le : m ≤ n := by
    calc m = ∑ _ : Fin m, 1 := by simp
      _ ≤ ∑ j : Fin m, ((upfBlocks α)[j.1]).length := Finset.sum_le_sum fun j _ ↦
          List.length_pos_of_ne_nil (ne_nil_of_mem_upfBlocks α (List.getElem_mem j.2))
      _ = n := hsum_L
  ⟨⟨m, Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩⟩,
    ⟨fun i ↦ upfBlockIndex hα'.isParkingFunction (α i), fun j ↦ by
      have hcard := card_filter_upfBlockIndex_eq hα' ⟨Equiv.refl _, rfl⟩ j
      have hpos : 0 < ((upfBlocks α)[j.1]).length :=
        List.length_pos_of_ne_nil (ne_nil_of_mem_upfBlocks α (List.getElem_mem j.2))
      rw [← hcard] at hpos
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
      exact ⟨i, (Finset.mem_filter.mp hi).2⟩⟩⟩

private def surjToUpf {n : ℕ}
    (q : Σ k : Finset.Icc 1 n, {f : Fin n → Fin k.1 // Function.Surjective f}) :
    {α : Fin n → Fin n // α ∈ unitIntervalParkingFunctions n} :=
  let m := q.1.1; let f := q.2.1; let hf_surj := q.2.2
  let L : Fin m → ℕ := fun j ↦ (Finset.univ.filter fun i : Fin n ↦ f i = j).card
  have hL_pos : ∀ j : Fin m, 0 < L j := fun j ↦ by
    obtain ⟨i, hi⟩ := hf_surj j
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hL_sum : ∑ j : Fin m, L j = n := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]; simp
  let γ := canonMonoUPF L hL_sum
  have hγ : IsUnitIntervalParkingFunction γ := isUnitIntervalParkingFunction_canonMonoUPF L hL_sum
  have hlen : (upfBlocks γ).length = m := upfBlocks_length_canonMonoUPF hL_pos hL_sum
  let f' : Fin n → Fin (upfBlocks γ).length := fun i ↦ Fin.cast hlen.symm (f i)
  have hf' : ∀ j : Fin (upfBlocks γ).length,
      (Finset.univ.filter fun i : Fin n ↦ f' i = j).card = ((upfBlocks γ)[j.1]).length := by
    intro j; rw [upfBlocks_getElem_length_canonMonoUPF hL_pos hL_sum j]
    have hflt : (Finset.univ.filter fun i : Fin n ↦ f' i = j) =
        Finset.univ.filter fun i : Fin n ↦ f i = Fin.cast hlen j := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f', Fin.ext_iff, Fin.val_cast]
    rw [hflt]; rfl
  let res := reconstructFromFiber hγ f' hf'
  ⟨res.1, mem_unitIntervalParkingFunctions.mpr res.2.1⟩

private theorem surjToUpf_upfToSurj {n : ℕ} (hn : 0 < n)
    (p : {α : Fin n → Fin n // α ∈ unitIntervalParkingFunctions n}) :
    surjToUpf (upfToSurj hn p) = p := by
  rcases p with ⟨α, hα⟩; apply Subtype.ext
  have hα' := mem_unitIntervalParkingFunctions.mp hα
  let q := upfToSurj hn ⟨α, hα⟩
  let m := q.1.1; let f := q.2.1; let hf_surj := q.2.2
  let L : Fin m → ℕ := fun j ↦ (Finset.univ.filter fun i : Fin n ↦ f i = j).card
  have hL_pos : ∀ j : Fin m, 0 < L j := fun j ↦ by
    obtain ⟨i, hi⟩ := hf_surj j
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hL_sum : ∑ j : Fin m, L j = n := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]; simp
  let γ := canonMonoUPF L hL_sum
  have hγ : IsUnitIntervalParkingFunction γ := isUnitIntervalParkingFunction_canonMonoUPF L hL_sum
  have hlen : (upfBlocks γ).length = m := upfBlocks_length_canonMonoUPF hL_pos hL_sum
  let f' : Fin n → Fin (upfBlocks γ).length := fun i ↦ Fin.cast hlen.symm (f i)
  have hf' : ∀ j : Fin (upfBlocks γ).length,
      (Finset.univ.filter fun i : Fin n ↦ f' i = j).card = ((upfBlocks γ)[j.1]).length := by
    intro j; rw [upfBlocks_getElem_length_canonMonoUPF hL_pos hL_sum j]
    have hflt : (Finset.univ.filter fun i : Fin n ↦ f' i = j) =
        Finset.univ.filter fun i : Fin n ↦ f i = Fin.cast hlen j := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f', Fin.ext_iff, Fin.val_cast]
    rw [hflt]; rfl
  let res := reconstructFromFiber hγ f' hf'
  have hL_eq : L = fun j : Fin (upfBlocks α).length ↦ ((upfBlocks α)[j.1]).length :=
    funext fun j ↦ card_filter_upfBlockIndex_eq hα' ⟨Equiv.refl _, rfl⟩ j
  have hsort : α ∘ Tuple.sort α = γ := by
    have h1 := comp_sort_eq_canonMonoUPF hα' hn
    refine h1.trans ?_; dsimp only [γ]; congr 1; exact hL_eq.symm
  have hrearr_α : ∃ τ : Equiv.Perm (Fin n), α = γ ∘ τ := ⟨(Tuple.sort α).symm, by
    rw [← hsort]; ext i; simp⟩
  refine eq_of_upfBlockIndex_eq_of_rearrangement hγ res.2.1 res.2.2.1 hα' hrearr_α fun i ↦ ?_
  change upfBlockIndex hγ.isParkingFunction (res.1 i) = upfBlockIndex hγ.isParkingFunction (α i)
  rw [res.2.2.2 i]; apply Fin.ext
  have hval := upfBlockIndex_val_eq_of_rearr hα' hγ hrearr_α (α i)
    (mem_upfBlocks_upfBlockIndex hα' ⟨Equiv.refl _, rfl⟩ i)
  change (f' i : ℕ) = (upfBlockIndex hγ.isParkingFunction (α i) : ℕ)
  change (upfBlockIndex hα'.isParkingFunction (α i) : ℕ) = _
  exact hval

private theorem upfToSurj_surjToUpf {n : ℕ} (hn : 0 < n)
    (q : Σ k : Finset.Icc 1 n, {f : Fin n → Fin k.1 // Function.Surjective f}) :
    upfToSurj hn (surjToUpf q) = q := by
  rcases q with ⟨⟨m, hm_Icc⟩, ⟨f, hf_surj⟩⟩
  let L : Fin m → ℕ := fun j ↦ (Finset.univ.filter fun i : Fin n ↦ f i = j).card
  have hL_pos : ∀ j : Fin m, 0 < L j := fun j ↦ by
    obtain ⟨i, hi⟩ := hf_surj j
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hL_sum : ∑ j : Fin m, L j = n := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]; simp
  let γ := canonMonoUPF L hL_sum
  have hγ : IsUnitIntervalParkingFunction γ := isUnitIntervalParkingFunction_canonMonoUPF L hL_sum
  have hlen : (upfBlocks γ).length = m := upfBlocks_length_canonMonoUPF hL_pos hL_sum
  let f' : Fin n → Fin (upfBlocks γ).length := fun i ↦ Fin.cast hlen.symm (f i)
  have hf' : ∀ j : Fin (upfBlocks γ).length,
      (Finset.univ.filter fun i : Fin n ↦ f' i = j).card = ((upfBlocks γ)[j.1]).length := by
    intro j; rw [upfBlocks_getElem_length_canonMonoUPF hL_pos hL_sum j]
    have hflt : (Finset.univ.filter fun i : Fin n ↦ f' i = j) =
        Finset.univ.filter fun i : Fin n ↦ f i = Fin.cast hlen j := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f', Fin.ext_iff, Fin.val_cast]
    rw [hflt]; rfl
  let res := reconstructFromFiber hγ f' hf'
  have hσ_unit := res.2.1
  have hrearr_σ : ∃ τ : Equiv.Perm (Fin n), res.1 = γ ∘ τ := res.2.2.1
  have hblk_eq : upfBlocks res.1 = upfBlocks γ := by
    obtain ⟨τ, hτ⟩ := hrearr_σ; rw [hτ, upfBlocks_comp_perm]
  refine sigma_surj_ext ((congrArg List.length hblk_eq).trans hlen) fun i ↦ ?_
  change (upfBlockIndex hσ_unit.isParkingFunction (res.1 i) : ℕ) = (f i : ℕ)
  have h1 := upfBlockIndex_val_eq_of_rearr hσ_unit hγ hrearr_σ (res.1 i)
    (mem_upfBlocks_upfBlockIndex hσ_unit ⟨Equiv.refl _, rfl⟩ i)
  exact h1.trans (congrArg Fin.val (res.2.2.2 i))

private noncomputable def unitIntervalParkingFunctionsEquivSigmaSurj {n : ℕ} (hn : 0 < n) :
    {α : Fin n → Fin n // α ∈ unitIntervalParkingFunctions n} ≃
      Σ k : Finset.Icc 1 n, {f : Fin n → Fin k.1 // Function.Surjective f} where
  toFun := upfToSurj hn
  invFun := surjToUpf
  left_inv := surjToUpf_upfToSurj hn
  right_inv := upfToSurj_surjToUpf hn

private noncomputable def fubiniRankingsEquivSigmaSurj {n : ℕ} (hn : 0 < n) :
    {r : Fin n → Fin n // r ∈ fubiniRankings n} ≃
      Σ k : Finset.Icc 1 n, {f : Fin n → Fin k.1 // Function.Surjective f} := by
  refine { toFun := ?_, invFun := ?_, left_inv := ?_, right_inv := ?_ }
  · rintro ⟨r, hr⟩
    let S := Finset.univ.image r
    have hS_ne : S.Nonempty := ⟨r ⟨0, hn⟩, Finset.mem_image_of_mem r (Finset.mem_univ _)⟩
    have hS_le : S.card ≤ n := (Finset.card_image_le).trans (by simp)
    let e := S.orderIsoOfFin rfl
    refine ⟨⟨S.card, Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr hS_ne, hS_le⟩⟩,
      ⟨fun i ↦ e.symm ⟨r i, Finset.mem_image_of_mem r (Finset.mem_univ i)⟩, fun t ↦ ?_⟩⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (e t).2
    refine ⟨i, ?_⟩; apply e.injective
    rw [e.apply_symm_apply]; exact Subtype.ext hi
  · rintro ⟨⟨m, hm_Icc⟩, ⟨f, hf_surj⟩⟩
    let L : Fin m → ℕ := fun t ↦ (Finset.univ.filter fun j : Fin n ↦ f j = t).card
    have hL_pos : ∀ t : Fin m, 0 < L t := fun t ↦ by
      obtain ⟨j, hj⟩ := hf_surj t
      exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    have hL_sum : ∑ t : Fin m, L t = n := by
      rw [Finset.sum_card_fiberwise_eq_card_filter]; simp
    have hlt_n : ∀ t : Fin m, blockStart L t < n := fun t ↦
      lt_of_lt_of_le (Nat.lt_add_of_pos_right (hL_pos t)) (hL_sum ▸ blockStart_add_le L t)
    let r : Fin n → Fin n := fun i ↦ ⟨blockStart L (f i), hlt_n (f i)⟩
    have hr_lt : ∀ j i : Fin n, r j < r i ↔ f j < f i := fun j i ↦ by
      dsimp only [r]; exact Fin.lt_def.trans (blockStart_strictMono hL_pos).lt_iff_lt
    refine ⟨r, mem_fubiniRankings.mpr (isFubiniRanking_iff.mpr fun i ↦ ?_)⟩
    rw [show (Finset.univ.filter fun j : Fin n ↦ r j < r i) =
      Finset.univ.filter fun j : Fin n ↦ f j < f i from by ext j; simp [hr_lt]]
    have hcard : (Finset.univ.filter fun j : Fin n ↦ f j < f i).card =
        ∑ t ∈ Finset.Iio (f i), L t := by
      rw [show (Finset.univ.filter fun j : Fin n ↦ f j < f i) =
          Finset.univ.filter fun j : Fin n ↦ f j ∈ Finset.Iio (f i) from by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]]
      exact (Finset.sum_card_fiberwise_eq_card_filter (s := Finset.univ)
        (t := Finset.Iio (f i)) (g := f)).symm
    change blockStart L (f i) = _
    rw [blockStart, hcard]
  · rintro ⟨r, hr⟩; apply Subtype.ext; funext i; apply Fin.ext
    have hr' := (isFubiniRanking_iff.mp (mem_fubiniRankings.mp hr)) i
    let S := Finset.univ.image r
    let e := S.orderIsoOfFin rfl
    have he_lt : ∀ j : Fin n,
        e.symm ⟨r j, Finset.mem_image_of_mem r (Finset.mem_univ j)⟩ <
          e.symm ⟨r i, Finset.mem_image_of_mem r (Finset.mem_univ i)⟩ ↔ r j < r i := fun j ↦ by
      rw [OrderIso.lt_iff_lt]; rfl
    change blockStart (fun t : Fin S.card ↦ (Finset.univ.filter fun j : Fin n ↦
      e.symm ⟨r j, _⟩ = t).card) (e.symm ⟨r i, _⟩) = (r i : ℕ)
    rw [blockStart, Finset.sum_card_fiberwise_eq_card_filter (s := Finset.univ)
      (t := Finset.Iio (e.symm ⟨r i, Finset.mem_image_of_mem r (Finset.mem_univ i)⟩))
      (g := fun j ↦ e.symm ⟨r j, Finset.mem_image_of_mem r (Finset.mem_univ j)⟩)]
    have hflt : (Finset.univ.filter fun j : Fin n ↦
        e.symm ⟨r j, Finset.mem_image_of_mem r (Finset.mem_univ j)⟩ ∈
          Finset.Iio (e.symm ⟨r i, Finset.mem_image_of_mem r (Finset.mem_univ i)⟩)) =
        Finset.univ.filter fun j : Fin n ↦ r j < r i := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, he_lt]
    rw [hflt, ← hr']
  · rintro ⟨⟨m, hm_Icc⟩, ⟨f, hf_surj⟩⟩
    let L : Fin m → ℕ := fun t ↦ (Finset.univ.filter fun j : Fin n ↦ f j = t).card
    have hL_pos : ∀ t : Fin m, 0 < L t := fun t ↦ by
      obtain ⟨j, hj⟩ := hf_surj t
      exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    have hL_sum : ∑ t : Fin m, L t = n := by
      rw [Finset.sum_card_fiberwise_eq_card_filter]; simp
    have hlt_n : ∀ t : Fin m, blockStart L t < n := fun t ↦
      lt_of_lt_of_le (Nat.lt_add_of_pos_right (hL_pos t)) (hL_sum ▸ blockStart_add_le L t)
    let r : Fin n → Fin n := fun i ↦ ⟨blockStart L (f i), hlt_n (f i)⟩
    let S := Finset.univ.image r
    have himg : S = Finset.univ.image (fun t : Fin m ↦ (⟨blockStart L t, hlt_n t⟩ : Fin n)) := by
      ext x; simp only [S, Finset.mem_image, Finset.mem_univ, true_and, r]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨f i, hi⟩, fun ⟨t, ht⟩ ↦
        let ⟨i, hi⟩ := hf_surj t; ⟨i, by rw [hi]; exact ht⟩⟩
    have hinj : Function.Injective (fun t : Fin m ↦ (⟨blockStart L t, hlt_n t⟩ : Fin n)) :=
      fun t₁ t₂ h ↦ (blockStart_strictMono hL_pos).injective (congrArg Fin.val h)
    have hcard_S : S.card = m := by
      rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    refine sigma_surj_ext hcard_S fun i ↦ ?_
    dsimp only
    let e := S.orderIsoOfFin rfl
    have he_val : ∀ y : S, (e.symm y : ℕ) = (S.filter (· < y.1)).card := fun y ↦ by
      rw [← Fin.card_Iio (e.symm y)]
      refine Finset.card_bij (fun x _ ↦ (e x).1) (fun x hx ↦ ?_)
        (fun a b _ _ h ↦ e.injective (Subtype.ext h)) (fun s hs ↦ ?_)
      · rw [Finset.mem_Iio] at hx
        refine Finset.mem_filter.mpr ⟨(e x).2, ?_⟩
        have hlt : e x < y := by
          rw [← e.apply_symm_apply y]; exact (OrderIso.lt_iff_lt e).mpr hx
        exact Subtype.mk_lt_mk.mp hlt
      · obtain ⟨hs1, hs2⟩ := Finset.mem_filter.mp hs
        refine ⟨e.symm ⟨s, hs1⟩, Finset.mem_Iio.mpr ?_, ?_⟩
        · have hlt : e (e.symm ⟨s, hs1⟩) < e (e.symm y) := by
            rw [e.apply_symm_apply, e.apply_symm_apply]; exact Subtype.mk_lt_mk.mpr hs2
          exact (OrderIso.lt_iff_lt e).mp hlt
        · simp
    rw [he_val ⟨r i, Finset.mem_image_of_mem r (Finset.mem_univ i)⟩]
    have hflt_img : (S.filter (· < r i)) =
        (Finset.Iio (f i)).image (fun t : Fin m ↦ (⟨blockStart L t, hlt_n t⟩ : Fin n)) := by
      ext x; simp only [Finset.mem_filter, himg, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_Iio, r]
      constructor
      · rintro ⟨⟨t, rfl⟩, hlt⟩
        exact ⟨t, (blockStart_strictMono hL_pos).lt_iff_lt.mp (Fin.lt_def.mp hlt), rfl⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨⟨t, rfl⟩, Fin.lt_def.mpr ((blockStart_strictMono hL_pos) ht)⟩
    rw [hflt_img, Finset.card_image_of_injective _ hinj, Fin.card_Iio]

/-- Hadaway--Harris bijection: unit interval parking functions of length `n` are
in explicit bijection with Fubini rankings of length `n`. -/
noncomputable def unitIntervalParkingFunctionsEquivFubiniRankings (n : ℕ) :
    {α : Fin n → Fin n // α ∈ unitIntervalParkingFunctions n} ≃
      {r : Fin n → Fin n // r ∈ fubiniRankings n} := by
  by_cases hn : n = 0
  · subst hn; exact
      { toFun := fun _ ↦ ⟨Fin.elim0, mem_fubiniRankings.mpr (isFubiniRanking_iff.mpr (Fin.elim0 ·))⟩
        invFun := fun _ ↦ ⟨Fin.elim0, mem_unitIntervalParkingFunctions.mpr
          ((isUnitIntervalParkingFunction_iff_of_monotone
            (fun a _ _ ↦ Fin.elim0 a)).mpr (Fin.elim0 ·))⟩
        left_inv := fun ⟨α, _⟩ ↦ Subtype.ext (funext (Fin.elim0 ·))
        right_inv := fun ⟨r, _⟩ ↦ Subtype.ext (funext (Fin.elim0 ·)) }
  · exact (unitIntervalParkingFunctionsEquivSigmaSurj (Nat.pos_of_ne_zero hn)).trans
      (fubiniRankingsEquivSigmaSurj (Nat.pos_of_ne_zero hn)).symm

/-- For every `n`, the number of unit interval parking functions of length `n`
equals the number of Fubini rankings of length `n`. -/
theorem card_unitIntervalParkingFunctions_eq_card_fubiniRankings (n : ℕ) :
    (unitIntervalParkingFunctions n).card = (fubiniRankings n).card := by
  simpa only [Fintype.card_coe] using
    Fintype.card_congr (unitIntervalParkingFunctionsEquivFubiniRankings n)

/-- For `0 < n`, the number of Fubini rankings of length `n` equals the `n`-th
Fubini (ordered Bell) number `∑ k ∈ Finset.Icc 1 n, k! * n.stirlingSecond k`. -/
theorem card_fubiniRankings_eq_sum_Icc_stirlingSecond {n : ℕ} (hn : 0 < n) :
    (fubiniRankings n).card =
      ∑ k ∈ Finset.Icc 1 n, k.factorial * n.stirlingSecond k := by
  rw [← Fintype.card_coe (fubiniRankings n), Fintype.card_congr (fubiniRankingsEquivSigmaSurj hn),
    Fintype.card_sigma, Finset.sum_coe_sort (Finset.Icc 1 n)
      fun k ↦ Fintype.card {f : Fin n → Fin k // Function.Surjective f}]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fintype.card_subtype, Finset.card_filter_surjective, Fintype.card_fin, Fintype.card_fin]

/-- For every `n`, the number of Fubini rankings of length `n` equals
`∑ k ∈ Finset.range (n + 1), k! * n.stirlingSecond k`. -/
theorem card_fubiniRankings_eq_sum_stirlingSecond (n : ℕ) :
    (fubiniRankings n).card =
      ∑ k ∈ Finset.range (n + 1), k.factorial * n.stirlingSecond k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have huniv : fubiniRankings 0 = Finset.univ := by
      ext r; simp only [mem_fubiniRankings, Finset.mem_univ, iff_true, isFubiniRanking_iff]
      intro i; exact Fin.elim0 i
    rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
    simp
  · rw [card_fubiniRankings_eq_sum_Icc_stirlingSecond hn]
    have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    simp [Nat.stirlingSecond_succ_zero]

/-- For `0 < n`, the number of unit interval parking functions of length `n`
equals the `n`-th Fubini (ordered Bell) number
`∑ k ∈ Finset.Icc 1 n, k! * n.stirlingSecond k`. -/
theorem card_unitIntervalParkingFunctions_eq_sum_Icc_stirlingSecond {n : ℕ} (hn : 0 < n) :
    (unitIntervalParkingFunctions n).card =
      ∑ k ∈ Finset.Icc 1 n, k.factorial * n.stirlingSecond k :=
  (card_unitIntervalParkingFunctions_eq_card_fubiniRankings n).trans
    (card_fubiniRankings_eq_sum_Icc_stirlingSecond hn)

/-- For every `n`, the number of unit interval parking functions of length `n`
equals `∑ k ∈ Finset.range (n + 1), k! * n.stirlingSecond k`. -/
theorem card_unitIntervalParkingFunctions_eq_sum_stirlingSecond (n : ℕ) :
    (unitIntervalParkingFunctions n).card =
      ∑ k ∈ Finset.range (n + 1), k.factorial * n.stirlingSecond k :=
  (card_unitIntervalParkingFunctions_eq_card_fubiniRankings n).trans
    (card_fubiniRankings_eq_sum_stirlingSecond n)

/-- Concrete non-vacuity witness on `Fin 3`: there are `13` unit interval
parking functions and `13` Fubini rankings of length `3`. -/
theorem card_unitIntervalParkingFunctions_fin3 :
    (unitIntervalParkingFunctions 3).card = 13 ∧ (fubiniRankings 3).card = 13 := by
  have hfr : (fubiniRankings 3).card = 13 := by
    rw [card_fubiniRankings_eq_sum_Icc_stirlingSecond (by decide : 0 < 3)]; decide
  exact ⟨(card_unitIntervalParkingFunctions_eq_card_fubiniRankings 3).trans hfr, hfr⟩

end Papers.arxiv_2306_14734

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Fernando Afra Brito, Marcelo Keese
   Albertini, Bruno Augusto Nassif Travençolo, Gonzalo Navarro, "Dynamic Compact Data Structure
   for Temporal Reachability with Unsorted Contact Insertions", arXiv:2308.11734,
   https://arxiv.org/abs/2308.11734. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2308_11734.BitVectorSpec
import Mathlib.Order.Interval.Finset.Nat

/-!
# Non-Nested Time Intervals and Two-Bit-Vector Encoding

This module formalizes non-nested time intervals (`TimeInterval`, `IsNonNested`,
`insertNonNested`) and their compact representation as a pair of bit-vectors `(D, A)` from
Sections 2.1 and 3.1–3.2 of Brito et al. (`arXiv:2308.11734`).

## Main definitions

- `TimeInterval`, `TimeInterval.SubInterval`, `IsNonNested`, `insertNonNested`: non-nested
  interval sets and minimal-containment insertion.
- `ValidBVIntervalPair`, `bvIntervalSet`: two-bit-vector representation `(D, A)` of a non-nested
  interval set.
- `bvFindPrev`, `bvFindNext`, `bvInsertPair`, `bvInsertPairFast`: exact bit-vector specifications
  of Algorithms 1, 2, 3, and the range-clearing fast insertion.

## Main results

- `IsNonNested.card_le_of_dep_bounds`: a non-nested interval set with departures in `[1, τ]` has
  at most `τ` elements.
- `bvFindPrev_eq_some_iff`, `bvFindNext_eq_some_iff`: exactness of Algorithms 1 and 2.
- `exists_subInterval_iff_bvFindNext`: reachability query reduction to one `find_next` call.
- `bvInsertPair_correct`: Algorithm 3 preserves `ValidBVIntervalPair` and realizes
  `insertNonNested`.
- `bvInsertPairFast_eq_bvInsertPair`: replacing the `d`-step loop with `bvUnsetOneRange` gives
  identical bit-vectors.
-/

public section

namespace Papers.arxiv_2308_11734

/-- A discrete closed time interval `[dep, arr]`. -/
@[ext]
structure TimeInterval where
  /-- Departure timestamp (`t⁻`). -/
  dep : ℕ
  /-- Arrival timestamp (`t⁺`). -/
  arr : ℕ
  deriving DecidableEq, Repr

namespace TimeInterval

/-- Inclusion of closed intervals: `I₁ ⊆ I₂` iff `I₂.dep ≤ I₁.dep ∧ I₁.arr ≤ I₂.arr`. -/
@[expose] def SubInterval (I₁ I₂ : TimeInterval) : Prop :=
  I₂.dep ≤ I₁.dep ∧ I₁.arr ≤ I₂.arr

instance (I₁ I₂ : TimeInterval) : Decidable (SubInterval I₁ I₂) :=
  inferInstanceAs (Decidable (I₂.dep ≤ I₁.dep ∧ I₁.arr ≤ I₂.arr))

theorem subInterval_iff (I₁ I₂ : TimeInterval) :
    SubInterval I₁ I₂ ↔ I₂.dep ≤ I₁.dep ∧ I₁.arr ≤ I₂.arr := Iff.rfl

theorem subInterval_refl (I : TimeInterval) : SubInterval I I :=
  ⟨le_rfl, le_rfl⟩

theorem subInterval_trans {I₁ I₂ I₃ : TimeInterval}
    (h12 : SubInterval I₁ I₂) (h23 : SubInterval I₂ I₃) : SubInterval I₁ I₃ :=
  ⟨h23.1.trans h12.1, h12.2.trans h23.2⟩

theorem subInterval_antisymm {I₁ I₂ : TimeInterval}
    (h12 : SubInterval I₁ I₂) (h21 : SubInterval I₂ I₁) : I₁ = I₂ :=
  TimeInterval.ext (le_antisymm h21.1 h12.1) (le_antisymm h12.2 h21.2)

end TimeInterval

/-- A set of time intervals is *non-nested* (an inclusion antichain) if no interval strictly
contains another. -/
@[expose] def IsNonNested (S : Finset TimeInterval) : Prop :=
  ∀ I₁ ∈ S, ∀ I₂ ∈ S, I₁.SubInterval I₂ → I₁ = I₂

/-- Two distinct intervals in a non-nested set have strictly co-monotonic endpoints. -/
theorem IsNonNested.dep_lt_iff_arr_lt {S : Finset TimeInterval} (hS : IsNonNested S)
    {I₁ I₂ : TimeInterval} (h1 : I₁ ∈ S) (h2 : I₂ ∈ S) :
    I₁.dep < I₂.dep ↔ I₁.arr < I₂.arr := by
  constructor
  · intro hlt
    by_contra hge
    push Not at hge
    have heq := hS I₂ h2 I₁ h1 ⟨hlt.le, hge⟩
    rw [heq] at hlt
    exact lt_irrefl _ hlt
  · intro hlt
    by_contra hge
    push Not at hge
    have heq := hS I₁ h1 I₂ h2 ⟨hge, hlt.le⟩
    rw [heq] at hlt
    exact lt_irrefl _ hlt

theorem IsNonNested.dep_inj {S : Finset TimeInterval} (hS : IsNonNested S)
    {I₁ I₂ : TimeInterval} (h1 : I₁ ∈ S) (h2 : I₂ ∈ S) (hd : I₁.dep = I₂.dep) :
    I₁ = I₂ := by
  rcases lt_trichotomy I₁.arr I₂.arr with hlt | heq | hgt
  · exact absurd ((hS.dep_lt_iff_arr_lt h1 h2).mpr hlt) (by omega)
  · exact TimeInterval.ext hd heq
  · exact absurd ((hS.dep_lt_iff_arr_lt h2 h1).mpr hgt) (by omega)

/-- A non-nested set of intervals with departures in `[1, τ]` has cardinality at most `τ`
(Section 2.1, `main.tex:316`). -/
theorem IsNonNested.card_le_of_dep_bounds {S : Finset TimeInterval} {τ : ℕ}
    (hS : IsNonNested S) (hb : ∀ I ∈ S, 1 ≤ I.dep ∧ I.dep ≤ τ) :
    S.card ≤ τ := by
  have hinj : Set.InjOn TimeInterval.dep (S : Set TimeInterval) :=
    fun I₁ h1 I₂ h2 hd => hS.dep_inj h1 h2 hd
  have hsub : S.image TimeInterval.dep ⊆ Finset.Icc 1 τ := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨I, hI, rfl⟩
    exact Finset.mem_Icc.mpr (hb I hI)
  calc S.card = (S.image TimeInterval.dep).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc 1 τ).card := Finset.card_le_card hsub
    _ = τ := by simp [Nat.card_Icc]

/-- Abstract insertion into a non-nested set `S`: if some `I' ∈ S` satisfies `I' ⊆ I`, keep `S`
unchanged; otherwise remove all `I'' ∈ S` with `I ⊆ I''` and insert `I`. -/
@[expose] def insertNonNested (S : Finset TimeInterval) (I : TimeInterval) :
    Finset TimeInterval :=
  if ∃ I' ∈ S, I'.SubInterval I then S
  else insert I (S.filter fun I'' => ¬ I.SubInterval I'')

theorem insertNonNested_of_exists {S : Finset TimeInterval} {I : TimeInterval}
    (h : ∃ I' ∈ S, I'.SubInterval I) :
    insertNonNested S I = S := by
  unfold insertNonNested; simp only [h, ↓reduceIte]

theorem insertNonNested_of_not_exists {S : Finset TimeInterval} {I : TimeInterval}
    (h : ¬ ∃ I' ∈ S, I'.SubInterval I) :
    insertNonNested S I = insert I (S.filter fun I'' => ¬ I.SubInterval I'') := by
  unfold insertNonNested; simp only [h, ↓reduceIte]

theorem mem_insertNonNested_of_ne {S : Finset TimeInterval} {I Ic : TimeInterval}
    (h : I ∈ insertNonNested S Ic) (hne : I ≠ Ic) : I ∈ S := by
  unfold insertNonNested at h
  split_ifs at h with hex
  · exact h
  · rw [Finset.mem_insert, Finset.mem_filter] at h
    rcases h with rfl | ⟨hmem, _⟩
    · exact absurd rfl hne
    · exact hmem

theorem insertNonNested_empty (I : TimeInterval) :
    insertNonNested ∅ I = {I} := by
  unfold insertNonNested; simp

theorem insertNonNested_isNonNested {S : Finset TimeInterval} (hS : IsNonNested S)
    (I : TimeInterval) : IsNonNested (insertNonNested S I) := by
  unfold insertNonNested
  split_ifs with hex
  · exact hS
  · intro A hA B hB hAB
    rw [Finset.mem_insert, Finset.mem_filter] at hA hB
    rcases hA with rfl | ⟨hA, hnotA⟩ <;> rcases hB with rfl | ⟨hB, hnotB⟩
    · rfl
    · exact absurd hAB hnotB
    · exact absurd ⟨A, hA, hAB⟩ hex
    · exact hS A hA B hB hAB

/-- Semantic preservation of reachability queries under `insertNonNested`. -/
theorem exists_subInterval_insertNonNested_iff {S : Finset TimeInterval}
    (I Q : TimeInterval) :
    (∃ J ∈ insertNonNested S I, J.SubInterval Q) ↔
      I.SubInterval Q ∨ ∃ J ∈ S, J.SubInterval Q := by
  unfold insertNonNested
  split_ifs with hex
  · constructor
    · intro h; exact Or.inr h
    · rintro (hIQ | hS)
      · rcases hex with ⟨I', hI', hI'I⟩
        exact ⟨I', hI', TimeInterval.subInterval_trans hI'I hIQ⟩
      · exact hS
  · constructor
    · rintro ⟨J, hJ, hJQ⟩
      rw [Finset.mem_insert, Finset.mem_filter] at hJ
      rcases hJ with rfl | ⟨hJS, _⟩
      · exact Or.inl hJQ
      · exact Or.inr ⟨J, hJS, hJQ⟩
    · rintro (hIQ | ⟨J, hJS, hJQ⟩)
      · exact ⟨I, Finset.mem_insert_self _ _, hIQ⟩
      · by_cases hIJ : I.SubInterval J
        · exact ⟨I, Finset.mem_insert_self _ _, TimeInterval.subInterval_trans hIJ hJQ⟩
        · exact ⟨J, Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hJS, hIJ⟩), hJQ⟩

/-- Validity of a pair of bit-vectors `(D, A)` encoding a set of non-nested intervals:
both have the same number of `1`-bits and each `j`-th departure is at most the `j`-th arrival. -/
structure ValidBVIntervalPair (D A : List Bool) : Prop where
  /-- Both bit-vectors contain the same number of `1`-bits (`fig:2bitvectors-example`). -/
  same_ones : bvOneCount D = bvOneCount A
  /-- Every encoded interval `[d_j, a_j]` satisfies `d_j ≤ a_j`. -/
  dep_le_arr : ∀ j, 1 ≤ j → j ≤ bvOneCount D → bvSelect1 D j ≤ bvSelect1 A j

/-- The list of intervals decoded from `(D, A)` in rank order `j = 1, ..., bvOneCount D`. -/
@[expose] def bvIntervalList (D A : List Bool) : List TimeInterval :=
  (List.range (bvOneCount D)).map fun idx =>
    ⟨bvSelect1 D (idx + 1), bvSelect1 A (idx + 1)⟩

/-- The finite set of intervals encoded by a pair of bit-vectors `(D, A)`. -/
@[expose] def bvIntervalSet (D A : List Bool) : Finset TimeInterval :=
  (bvIntervalList D A).toFinset

theorem mem_bvIntervalSet_iff {D A : List Bool} {I : TimeInterval} :
    I ∈ bvIntervalSet D A ↔
      ∃ j, 1 ≤ j ∧ j ≤ bvOneCount D ∧ I = ⟨bvSelect1 D j, bvSelect1 A j⟩ := by
  simp only [bvIntervalSet, bvIntervalList, List.mem_toFinset, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨idx, hlt, rfl⟩
    exact ⟨idx + 1, by omega, by omega, rfl⟩
  · rintro ⟨j, hj1, hj2, rfl⟩
    exact ⟨j - 1, by omega, by simp [Nat.sub_add_cancel hj1]⟩

theorem ValidBVIntervalPair.isNonNested {D A : List Bool} (h : ValidBVIntervalPair D A) :
    IsNonNested (bvIntervalSet D A) := by
  intro I₁ h1 I₂ h2 hsub
  rcases mem_bvIntervalSet_iff.mp h1 with ⟨j₁, hj₁1, hj₁2, rfl⟩
  rcases mem_bvIntervalSet_iff.mp h2 with ⟨j₂, hj₂1, hj₂2, rfl⟩
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · have hd := bvSelect1_strictMono hj₁1 hlt hj₂2
    exact absurd hsub.1 (by dsimp at *; omega)
  · rfl
  · have ha := bvSelect1_strictMono hj₂1 hgt (by rw [← h.same_ones]; exact hj₁2)
    exact absurd hsub.2 (by dsimp at *; omega)

theorem ValidBVIntervalPair.card_eq_oneCount {D A : List Bool} (_h : ValidBVIntervalPair D A) :
    (bvIntervalSet D A).card = bvOneCount D := by
  unfold bvIntervalSet bvIntervalList
  have hnd : ((List.range (bvOneCount D)).map fun idx =>
      (⟨bvSelect1 D (idx + 1), bvSelect1 A (idx + 1)⟩ : TimeInterval)).Nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro a ha b hb heq
    rw [List.mem_range] at ha hb
    have hdep : bvSelect1 D (a + 1) = bvSelect1 D (b + 1) := congrArg TimeInterval.dep heq
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact absurd hdep (bvSelect1_strictMono (by omega) (by omega) (by omega)).ne
    · rfl
    · exact absurd hdep.symm (bvSelect1_strictMono (by omega) (by omega) (by omega)).ne
  rw [List.toFinset_card_of_nodup hnd, List.length_map, List.length_range]

theorem ValidBVIntervalPair.card_le_len {D A : List Bool} (h : ValidBVIntervalPair D A) :
    (bvIntervalSet D A).card ≤ D.length := by
  rw [h.card_eq_oneCount]
  exact bvOneCount_le_length D

/-! ### Exact Specification of Algorithms 1, 2, and 3 on Bit-Vector Pairs -/

/-- Specification of Algorithm 1 (`find_prev((D, A), t)`): the latest interval `[t⁻, t⁺]` with
`t⁺ ≤ t`, or `none` if none exists. -/
@[expose] def bvFindPrev (D A : List Bool) (t : ℕ) : Option TimeInterval :=
  let j := bvRank1 A t
  if j = 0 then none
  else some ⟨bvSelect1 D j, bvSelect1 A j⟩

/-- Specification of Algorithm 2 (`find_next((D, A), t)`): the earliest interval `[t⁻, t⁺]` with
`t⁻ ≥ t`, or `none` if none exists. -/
@[expose] def bvFindNext (D A : List Bool) (t : ℕ) : Option TimeInterval :=
  let j := bvRank1 D (t - 1)
  if j = bvOneCount D then none
  else some ⟨bvSelect1 D (j + 1), bvSelect1 A (j + 1)⟩

theorem bvFindPrev_of_rank_zero {D A : List Bool} {t : ℕ} (h : bvRank1 A t = 0) :
    bvFindPrev D A t = none := by
  simp [bvFindPrev, h]

theorem bvFindPrev_of_rank_ne_zero {D A : List Bool} {t : ℕ} (h : bvRank1 A t ≠ 0) :
    bvFindPrev D A t = some ⟨bvSelect1 D (bvRank1 A t), bvSelect1 A (bvRank1 A t)⟩ := by
  simp [bvFindPrev, h]

theorem bvFindNext_of_rank_eq {D A : List Bool} {t : ℕ}
    (h : bvRank1 D (t - 1) = bvOneCount D) :
    bvFindNext D A t = none := by
  simp [bvFindNext, h]

theorem bvFindNext_of_rank_ne {D A : List Bool} {t : ℕ}
    (h : bvRank1 D (t - 1) ≠ bvOneCount D) :
    bvFindNext D A t =
      some ⟨bvSelect1 D (bvRank1 D (t - 1) + 1), bvSelect1 A (bvRank1 D (t - 1) + 1)⟩ := by
  simp [bvFindNext, h]

/-- Algorithm 1 returns `none` iff no encoded interval arrives at or before `t`. -/
theorem bvFindPrev_eq_none_iff {D A : List Bool} (h : ValidBVIntervalPair D A) (t : ℕ) :
    bvFindPrev D A t = none ↔ ∀ I ∈ bvIntervalSet D A, t < I.arr := by
  dsimp only [bvFindPrev]
  by_cases h0 : bvRank1 A t = 0
  · simp only [h0, ↓reduceIte, true_iff]
    intro I hI
    rcases mem_bvIntervalSet_iff.mp hI with ⟨j, hj1, hj2, rfl⟩
    rw [bvSelect1_gt_iff_bvRank1_lt hj1 (by rw [← h.same_ones]; exact hj2), h0]
    omega
  · simp only [h0, ↓reduceIte, reduceCtorEq, false_iff, not_forall, not_lt]
    set j := bvRank1 A t
    have hj1 : 1 ≤ j := by omega
    have hj2 : j ≤ bvOneCount A := bvRank1_le_oneCount A t
    refine ⟨⟨bvSelect1 D j, bvSelect1 A j⟩,
      mem_bvIntervalSet_iff.mpr ⟨j, hj1, by rw [h.same_ones]; exact hj2, rfl⟩, ?_⟩
    exact (bvSelect1_le_iff_le_bvRank1 hj1 hj2).mpr le_rfl

/-- Algorithm 1 returns `some I` iff `I` is the latest encoded interval with `I.arr ≤ t`. -/
theorem bvFindPrev_eq_some_iff {D A : List Bool} (h : ValidBVIntervalPair D A)
    (t : ℕ) (I : TimeInterval) :
    bvFindPrev D A t = some I ↔
      I ∈ bvIntervalSet D A ∧ I.arr ≤ t ∧
        ∀ J ∈ bvIntervalSet D A, J.arr ≤ t → J.dep ≤ I.dep ∧ J.arr ≤ I.arr := by
  dsimp only [bvFindPrev]
  by_cases h0 : bvRank1 A t = 0
  · simp only [h0, ↓reduceIte, reduceCtorEq, false_iff, not_and]
    intro hI hle _
    have hgt := (bvFindPrev_eq_none_iff h t).mp (by simp [bvFindPrev, h0]) I hI
    omega
  · simp only [h0, ↓reduceIte, Option.some.injEq]
    set j := bvRank1 A t
    have hj1 : 1 ≤ j := by omega
    have hj2A : j ≤ bvOneCount A := bvRank1_le_oneCount A t
    have hj2D : j ≤ bvOneCount D := by rw [h.same_ones]; exact hj2A
    constructor
    · rintro rfl
      refine ⟨mem_bvIntervalSet_iff.mpr ⟨j, hj1, hj2D, rfl⟩,
        (bvSelect1_le_iff_le_bvRank1 hj1 hj2A).mpr le_rfl, ?_⟩
      intro J hJ hJle
      rcases mem_bvIntervalSet_iff.mp hJ with ⟨k, hk1, hk2, rfl⟩
      have hk_le : k ≤ j :=
        (bvSelect1_le_iff_le_bvRank1 hk1 (by rw [← h.same_ones]; exact hk2)).mp hJle
      exact ⟨bvSelect1_mono hk1 hk_le hj2D, bvSelect1_mono hk1 hk_le hj2A⟩
    · rintro ⟨hI, hIarr, hmax⟩
      have hcand : (⟨bvSelect1 D j, bvSelect1 A j⟩ : TimeInterval) ∈ bvIntervalSet D A :=
        mem_bvIntervalSet_iff.mpr ⟨j, hj1, hj2D, rfl⟩
      have hcand_le : bvSelect1 A j ≤ t := (bvSelect1_le_iff_le_bvRank1 hj1 hj2A).mpr le_rfl
      have ⟨hd1, ha1⟩ := hmax _ hcand hcand_le
      rcases mem_bvIntervalSet_iff.mp hI with ⟨k, hk1, hk2, rfl⟩
      have hk_le : k ≤ j :=
        (bvSelect1_le_iff_le_bvRank1 hk1 (by rw [← h.same_ones]; exact hk2)).mp hIarr
      have hd2 : bvSelect1 D k ≤ bvSelect1 D j := bvSelect1_mono hk1 hk_le hj2D
      have ha2 : bvSelect1 A k ≤ bvSelect1 A j := bvSelect1_mono hk1 hk_le hj2A
      exact TimeInterval.ext (le_antisymm hd1 hd2) (le_antisymm ha1 ha2)

/-- Algorithm 2 returns `none` iff no encoded interval departs at or after `t`. -/
theorem bvFindNext_eq_none_iff {D A : List Bool} (_h : ValidBVIntervalPair D A) (t : ℕ) :
    bvFindNext D A t = none ↔ ∀ I ∈ bvIntervalSet D A, I.dep < t := by
  dsimp only [bvFindNext]
  by_cases heq : bvRank1 D (t - 1) = bvOneCount D
  · simp only [heq, ↓reduceIte, true_iff]
    intro I hI
    rcases mem_bvIntervalSet_iff.mp hI with ⟨j, hj1, hj2, rfl⟩
    rw [bvSelect1_lt_iff_le_bvRank1_pred hj1 hj2, heq]
    exact hj2
  · simp only [heq, ↓reduceIte, reduceCtorEq, false_iff, not_forall, not_lt]
    set j := bvRank1 D (t - 1)
    have hj_lt : j < bvOneCount D :=
      lt_of_le_of_ne (bvRank1_le_oneCount D (t - 1)) heq
    refine ⟨⟨bvSelect1 D (j + 1), bvSelect1 A (j + 1)⟩,
      mem_bvIntervalSet_iff.mpr ⟨j + 1, by omega, by omega, rfl⟩, ?_⟩
    rw [bvSelect1_ge_iff_bvRank1_pred_lt (by omega) (by omega)]
    omega

/-- Algorithm 2 returns `some I` iff `I` is the earliest encoded interval with `t ≤ I.dep`. -/
theorem bvFindNext_eq_some_iff {D A : List Bool} (h : ValidBVIntervalPair D A)
    (t : ℕ) (I : TimeInterval) :
    bvFindNext D A t = some I ↔
      I ∈ bvIntervalSet D A ∧ t ≤ I.dep ∧
        ∀ J ∈ bvIntervalSet D A, t ≤ J.dep → I.dep ≤ J.dep ∧ I.arr ≤ J.arr := by
  dsimp only [bvFindNext]
  by_cases heq : bvRank1 D (t - 1) = bvOneCount D
  · simp only [heq, ↓reduceIte, reduceCtorEq, false_iff, not_and]
    intro hI hle _
    have hlt := (bvFindNext_eq_none_iff h t).mp (by simp [bvFindNext, heq]) I hI
    omega
  · simp only [heq, ↓reduceIte, Option.some.injEq]
    set j := bvRank1 D (t - 1)
    have hj_lt : j < bvOneCount D :=
      lt_of_le_of_ne (bvRank1_le_oneCount D (t - 1)) heq
    have hj1D : j + 1 ≤ bvOneCount D := by omega
    have hj1A : j + 1 ≤ bvOneCount A := by rw [← h.same_ones]; exact hj1D
    constructor
    · rintro rfl
      refine ⟨mem_bvIntervalSet_iff.mpr ⟨j + 1, by omega, hj1D, rfl⟩,
        (bvSelect1_ge_iff_bvRank1_pred_lt (by omega) hj1D).mpr (by omega), ?_⟩
      intro J hJ hJge
      rcases mem_bvIntervalSet_iff.mp hJ with ⟨k, hk1, hk2, rfl⟩
      have hk_gt : j < k := (bvSelect1_ge_iff_bvRank1_pred_lt hk1 hk2).mp hJge
      exact ⟨bvSelect1_mono (by omega : 1 ≤ j + 1) (by omega : j + 1 ≤ k) hk2,
        bvSelect1_mono (by omega : 1 ≤ j + 1) (by omega : j + 1 ≤ k)
          (by rw [← h.same_ones]; exact hk2)⟩
    · rintro ⟨hI, hIdep, hmin⟩
      have hcand : (⟨bvSelect1 D (j + 1), bvSelect1 A (j + 1)⟩ : TimeInterval) ∈
          bvIntervalSet D A := mem_bvIntervalSet_iff.mpr ⟨j + 1, by omega, hj1D, rfl⟩
      have hcand_ge : t ≤ bvSelect1 D (j + 1) :=
        (bvSelect1_ge_iff_bvRank1_pred_lt (by omega) hj1D).mpr (by omega)
      have ⟨hd1, ha1⟩ := hmin _ hcand hcand_ge
      rcases mem_bvIntervalSet_iff.mp hI with ⟨k, hk1, hk2, rfl⟩
      have hk_gt : j < k := (bvSelect1_ge_iff_bvRank1_pred_lt hk1 hk2).mp hIdep
      have hd2 : bvSelect1 D (j + 1) ≤ bvSelect1 D k :=
        bvSelect1_mono (by omega) (by omega) hk2
      have ha2 : bvSelect1 A (j + 1) ≤ bvSelect1 A k :=
        bvSelect1_mono (by omega) (by omega) (by rw [← h.same_ones]; exact hk2)
      exact TimeInterval.ext (le_antisymm hd2 hd1) (le_antisymm ha2 ha1)

/-- Reachability test via `bvFindNext` (`can_reach`, Section 2.1, `main.tex:340-341`). -/
theorem exists_subInterval_iff_bvFindNext {D A : List Bool} (h : ValidBVIntervalPair D A)
    (t₁ t₂ : ℕ) :
    (∃ I ∈ bvIntervalSet D A, I.SubInterval ⟨t₁, t₂⟩) ↔
      ∃ I, bvFindNext D A t₁ = some I ∧ I.arr ≤ t₂ := by
  constructor
  · rintro ⟨I, hI, hdep, harr⟩
    cases hfn : bvFindNext D A t₁ with
    | none =>
      have hlt := (bvFindNext_eq_none_iff h t₁).mp hfn I hI
      dsimp at hdep
      omega
    | some J =>
      obtain ⟨_, _, hmin⟩ := (bvFindNext_eq_some_iff h t₁ J).mp hfn
      exact ⟨J, rfl, (hmin I hI hdep).2.trans harr⟩
  · rintro ⟨I, hfn, harr⟩
    obtain ⟨hI, hdep, _⟩ := (bvFindNext_eq_some_iff h t₁ I).mp hfn
    exact ⟨I, hI, hdep, harr⟩

/-- Exact algebraic characterization of Algorithm 3 (`alg:2bitvectors-1`) containment test. -/
theorem bvInsert_subInterval_exists_iff {D A : List Bool} (h : ValidBVIntervalPair D A)
    (t₁ t₂ : ℕ) :
    (∃ I ∈ bvIntervalSet D A, I.SubInterval ⟨t₁, t₂⟩) ↔
      bvRank1 D (t₁ - 1) < bvRank1 A (t₂ - 1) + if bvAccess A t₂ then 1 else 0 := by
  rw [← bvRank1_eq_bvRank1_pred_add_access A t₂]
  constructor
  · rintro ⟨I, hI, hdep, harr⟩
    rcases mem_bvIntervalSet_iff.mp hI with ⟨j, hj1, hj2, rfl⟩
    have h1 : bvRank1 D (t₁ - 1) < j := (bvSelect1_ge_iff_bvRank1_pred_lt hj1 hj2).mp hdep
    have h2 : j ≤ bvRank1 A t₂ :=
      (bvSelect1_le_iff_le_bvRank1 hj1 (by rw [← h.same_ones]; exact hj2)).mp harr
    omega
  · intro hlt
    set j := bvRank1 D (t₁ - 1) + 1
    have hj2A : j ≤ bvOneCount A :=
      (by omega : j ≤ bvRank1 A t₂).trans (bvRank1_le_oneCount A t₂)
    have hj2D : j ≤ bvOneCount D := by rw [h.same_ones]; exact hj2A
    refine ⟨⟨bvSelect1 D j, bvSelect1 A j⟩,
      mem_bvIntervalSet_iff.mpr ⟨j, by omega, hj2D, rfl⟩, ?_, ?_⟩
    · dsimp
      exact (bvSelect1_ge_iff_bvRank1_pred_lt (by omega) hj2D).mpr (by omega)
    · dsimp
      exact (bvSelect1_le_iff_le_bvRank1 (by omega) hj2A).mpr (by omega)

/-- Exact characterization of intervals enclosing `[t₁, t₂]` when Algorithm 3 proceeds. -/
theorem bvInsert_enclosing_rank_iff {D A : List Bool} (h : ValidBVIntervalPair D A)
    {t₁ t₂ j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ bvOneCount D) :
    (⟨t₁, t₂⟩ : TimeInterval).SubInterval ⟨bvSelect1 D j, bvSelect1 A j⟩ ↔
      bvRank1 A (t₂ - 1) < j ∧
        j ≤ bvRank1 D (t₁ - 1) + if bvAccess D t₁ then 1 else 0 := by
  rw [← bvRank1_eq_bvRank1_pred_add_access D t₁]
  have hj2A : j ≤ bvOneCount A := by rw [← h.same_ones]; exact hj2
  have h1 : bvSelect1 D j ≤ t₁ ↔ j ≤ bvRank1 D t₁ := bvSelect1_le_iff_le_bvRank1 hj1 hj2
  have h2 : t₂ ≤ bvSelect1 A j ↔ bvRank1 A (t₂ - 1) < j :=
    bvSelect1_ge_iff_bvRank1_pred_lt hj1 hj2A
  constructor
  · rintro ⟨hd, ha⟩; exact ⟨h2.mp ha, h1.mp hd⟩
  · rintro ⟨hgt, hle⟩; exact ⟨h1.mpr hle, h2.mpr hgt⟩

/-- Specification of Algorithm 3 (`alg:2bitvectors-1`) on raw `List Bool` bit-vectors. -/
@[expose] def bvInsertPair (D A : List Bool) (t₁ t₂ : ℕ) : List Bool × List Bool :=
  let rd := bvRank1 D (t₁ - 1)
  let bitd := if bvAccess D t₁ then 1 else 0
  let ra := bvRank1 A (t₂ - 1)
  let bita := if bvAccess A t₂ then 1 else 0
  if rd ≥ ra + bita then
    let d := rd + bitd - ra
    let D₁ := bvUnsetLoop D ra d
    let A₁ := bvUnsetLoop A ra d
    let D₂ := bvUpdate (bvEnsureCapacity D₁ t₁) t₁ true
    let A₂ := bvUpdate (bvEnsureCapacity A₁ t₂) t₂ true
    (D₂, A₂)
  else
    (D, A)

theorem bvInsertPair_of_ge {D A : List Bool} {t₁ t₂ : ℕ}
    (h : bvRank1 D (t₁ - 1) ≥
      bvRank1 A (t₂ - 1) + (if bvAccess A t₂ then 1 else 0)) :
    bvInsertPair D A t₁ t₂ =
      let d := bvRank1 D (t₁ - 1) + (if bvAccess D t₁ then 1 else 0) - bvRank1 A (t₂ - 1)
      (bvUpdate (bvEnsureCapacity (bvUnsetLoop D (bvRank1 A (t₂ - 1)) d) t₁) t₁ true,
       bvUpdate (bvEnsureCapacity (bvUnsetLoop A (bvRank1 A (t₂ - 1)) d) t₂) t₂ true) := by
  unfold bvInsertPair; dsimp only; simp only [h, ↓reduceIte]

theorem bvInsertPair_of_lt {D A : List Bool} {t₁ t₂ : ℕ}
    (h : ¬ (bvRank1 D (t₁ - 1) ≥
      bvRank1 A (t₂ - 1) + (if bvAccess A t₂ then 1 else 0))) :
    bvInsertPair D A t₁ t₂ = (D, A) := by
  unfold bvInsertPair; dsimp only; simp only [h, ↓reduceIte]

/-- Full correctness of Algorithm 3 (`alg:2bitvectors-1`): `bvInsertPair` preserves
`ValidBVIntervalPair` and realizes `insertNonNested` exactly. -/
theorem bvInsertPair_correct {D A : List Bool} (h : ValidBVIntervalPair D A)
    {t₁ t₂ : ℕ} (ht1 : 1 ≤ t₁) (hle : t₁ ≤ t₂) :
    let (D', A') := bvInsertPair D A t₁ t₂
    ValidBVIntervalPair D' A' ∧
      bvIntervalSet D' A' = insertNonNested (bvIntervalSet D A) ⟨t₁, t₂⟩ := by
  dsimp only [bvInsertPair]
  set rd := bvRank1 D (t₁ - 1)
  set bitd := if bvAccess D t₁ then 1 else 0
  set ra := bvRank1 A (t₂ - 1)
  set bita := if bvAccess A t₂ then 1 else 0
  have hsub_iff := bvInsert_subInterval_exists_iff h t₁ t₂
  by_cases hcond : rd ≥ ra + bita
  · simp only [hcond, ↓reduceIte]
    have hno_sub : ¬ ∃ I ∈ bvIntervalSet D A, I.SubInterval ⟨t₁, t₂⟩ := by
      rw [hsub_iff]; omega
    set d := rd + bitd - ra
    have hd_boundD : ra + d ≤ bvOneCount D := by
      have h1 : rd + bitd = bvRank1 D t₁ := (bvRank1_eq_bvRank1_pred_add_access D t₁).symm
      have h2 : bvRank1 D t₁ ≤ bvOneCount D := bvRank1_le_oneCount D t₁
      omega
    have hd_boundA : ra + d ≤ bvOneCount A := by rw [← h.same_ones]; exact hd_boundD
    set D₁ := bvUnsetLoop D ra d
    set A₁ := bvUnsetLoop A ra d
    have hcntD₁ : bvOneCount D₁ = bvOneCount D - d := bvOneCount_bvUnsetLoop hd_boundD
    have hcntA₁ : bvOneCount A₁ = bvOneCount A - d := bvOneCount_bvUnsetLoop hd_boundA
    have hD₁_bit : bvAccess D₁ t₁ = false := by
      rw [bvAccess_bvUnsetLoop hd_boundD]
      by_cases hd0 : d = 0
      · simp only [hd0, ↓reduceIte]
        by_contra htr
        have htr' : bvAccess D t₁ = true := by cases hx : bvAccess D t₁ <;> simp_all
        have : bitd = 1 := by simp [bitd, htr']
        omega
      · simp only [hd0, ↓reduceIte]
        by_cases htr : bvAccess D t₁ = true
        · have hbitd1 : bitd = 1 := by simp [bitd, htr]
          have hsel_eq : bvSelect1 D (ra + d) = t₁ := by
            have hidx : ra + d = rd + 1 := by omega
            rw [hidx]
            apply le_antisymm
            · rw [bvSelect1_le_iff_le_bvRank1 (by omega) (by omega),
                bvRank1_eq_bvRank1_pred_add_access, htr]
              simp [rd]
            · rw [bvSelect1_ge_iff_bvRank1_pred_lt (by omega) (by omega)]
              omega
          have hsel_le : bvSelect1 D (ra + 1) ≤ t₁ := by
            rw [← hsel_eq]
            exact bvSelect1_mono (by omega) (by omega) (by omega)
          have hmem : bvSelect1 D (ra + 1) ≤ t₁ ∧ t₁ ≤ bvSelect1 D (ra + d) :=
            ⟨hsel_le, hsel_eq.symm.le⟩
          simp [hmem]
        · have hf : bvAccess D t₁ = false := by cases hx : bvAccess D t₁ <;> simp_all
          simp [hf]
    have hA₁_bit : bvAccess A₁ t₂ = false := by
      rw [bvAccess_bvUnsetLoop hd_boundA]
      by_cases hd0 : d = 0
      · simp only [hd0, ↓reduceIte]
        by_contra htr
        have htr' : bvAccess A t₂ = true := by cases hx : bvAccess A t₂ <;> simp_all
        have : bita = 1 := by simp [bita, htr']
        omega
      · simp only [hd0, ↓reduceIte]
        by_cases htr : bvAccess A t₂ = true
        · have hbita1 : bita = 1 := by simp [bita, htr]
          have hsel_eq : bvSelect1 A (ra + 1) = t₂ := by
            apply le_antisymm
            · rw [bvSelect1_le_iff_le_bvRank1 (by omega) (by omega),
                bvRank1_eq_bvRank1_pred_add_access, htr]
              simp [ra]
            · rw [bvSelect1_ge_iff_bvRank1_pred_lt (by omega) (by omega)]
              omega
          have hsel_ge : t₂ ≤ bvSelect1 A (ra + d) := by
            rw [← hsel_eq]
            exact bvSelect1_mono (by omega) (by omega) (by omega)
          have hmem : bvSelect1 A (ra + 1) ≤ t₂ ∧ t₂ ≤ bvSelect1 A (ra + d) :=
            ⟨hsel_eq.le, hsel_ge⟩
          simp [hmem]
        · have hf : bvAccess A t₂ = false := by cases hx : bvAccess A t₂ <;> simp_all
          simp [hf]
    have hD₁_rank : bvRank1 D₁ (t₁ - 1) = ra := by
      apply le_antisymm
      · by_contra hgt
        push Not at hgt
        have hbound : ra + 1 ≤ bvOneCount D₁ :=
          (Nat.succ_le_of_lt hgt).trans (bvRank1_le_oneCount D₁ _)
        have hsel := (bvSelect1_le_iff_le_bvRank1 (by omega) hbound).mpr (Nat.succ_le_of_lt hgt)
        rw [bvSelect1_bvUnsetLoop hd_boundD (by omega) (by omega)] at hsel
        have hnot : ¬ ra + 1 ≤ ra := by omega
        simp only [hnot, ↓reduceIte] at hsel
        have hsel_gt : t₁ ≤ bvSelect1 D (ra + 1 + d) := by
          rw [bvSelect1_ge_iff_bvRank1_pred_lt (by omega) (by omega)]
          omega
        omega
      · rcases eq_or_ne ra 0 with hra0 | hra_ne
        · omega
        · rw [← bvSelect1_le_iff_le_bvRank1 (by omega) (by omega : ra ≤ bvOneCount D₁),
            bvSelect1_bvUnsetLoop hd_boundD (by omega) (by omega)]
          simp only [le_refl, ↓reduceIte]
          rw [bvSelect1_le_iff_le_bvRank1 (by omega) (by omega)]
          omega
    have hA₁_rank : bvRank1 A₁ (t₂ - 1) = ra := by
      apply le_antisymm
      · by_contra hgt
        push Not at hgt
        have hbound : ra + 1 ≤ bvOneCount A₁ :=
          (Nat.succ_le_of_lt hgt).trans (bvRank1_le_oneCount A₁ _)
        have hsel := (bvSelect1_le_iff_le_bvRank1 (by omega) hbound).mpr (Nat.succ_le_of_lt hgt)
        rw [bvSelect1_bvUnsetLoop hd_boundA (by omega) (by omega)] at hsel
        have hnot : ¬ ra + 1 ≤ ra := by omega
        simp only [hnot, ↓reduceIte] at hsel
        have hsel_gt : t₂ ≤ bvSelect1 A (ra + 1 + d) := by
          rw [bvSelect1_ge_iff_bvRank1_pred_lt (by omega) (by omega)]
          omega
        omega
      · rcases eq_or_ne ra 0 with hra0 | hra_ne
        · omega
        · rw [← bvSelect1_le_iff_le_bvRank1 (by omega) (by omega : ra ≤ bvOneCount A₁),
            bvSelect1_bvUnsetLoop hd_boundA (by omega) (by omega)]
          simp only [le_refl, ↓reduceIte]
          rw [bvSelect1_le_iff_le_bvRank1 (by omega) (by omega)]
    set D₁e := bvEnsureCapacity D₁ t₁
    set A₁e := bvEnsureCapacity A₁ t₂
    have hD₁e_len : t₁ ≤ D₁e.length := le_length_bvEnsureCapacity D₁ t₁
    have hA₁e_len : t₂ ≤ A₁e.length := le_length_bvEnsureCapacity A₁ t₂
    have hD₁e_bit : bvAccess D₁e t₁ = false := by rw [bvAccess_ensureCapacity]; exact hD₁_bit
    have hA₁e_bit : bvAccess A₁e t₂ = false := by rw [bvAccess_ensureCapacity]; exact hA₁_bit
    have hD₁e_rank : bvRank1 D₁e (t₁ - 1) = ra := by rw [bvRank1_ensureCapacity]; exact hD₁_rank
    have hA₁e_rank : bvRank1 A₁e (t₂ - 1) = ra := by rw [bvRank1_ensureCapacity]; exact hA₁_rank
    have hD₁e_cnt : bvOneCount D₁e = bvOneCount D - d := by
      rw [bvOneCount_ensureCapacity, hcntD₁]
    have hA₁e_cnt : bvOneCount A₁e = bvOneCount A - d := by
      rw [bvOneCount_ensureCapacity, hcntA₁]
    set D₂ := bvUpdate D₁e t₁ true
    set A₂ := bvUpdate A₁e t₂ true
    have hcntD₂ : bvOneCount D₂ = bvOneCount D - d + 1 := by
      rw [bvOneCount_bvUpdate_true ht1 hD₁e_len hD₁e_bit, hD₁e_cnt]
    have hcntA₂ : bvOneCount A₂ = bvOneCount A - d + 1 := by
      rw [bvOneCount_bvUpdate_true (by omega) hA₁e_len hA₁e_bit, hA₁e_cnt]
    have hselD₂ : ∀ j, 1 ≤ j → j ≤ bvOneCount D - d + 1 →
        bvSelect1 D₂ j =
          if j ≤ ra then bvSelect1 D j
          else if j = ra + 1 then t₁
          else bvSelect1 D (j - 1 + d) := by
      intro j hj1 hj2
      rw [bvSelect1_set_at ht1 hD₁e_len hD₁e_bit hD₁e_rank hj1 (by omega)]
      by_cases h1 : j ≤ ra
      · simp only [h1, ↓reduceIte]
        rw [bvSelect1_ensureCapacity hj1 (by omega),
          bvSelect1_bvUnsetLoop hd_boundD hj1 (by omega)]
        simp [h1]
      · by_cases h2 : j = ra + 1
        · subst h2; simp [h1]
        · simp only [h1, h2, ↓reduceIte]
          rw [bvSelect1_ensureCapacity (by omega) (by omega),
            bvSelect1_bvUnsetLoop hd_boundD (by omega) (by omega)]
          have hnot : ¬ j - 1 ≤ ra := by omega
          simp [hnot]
    have hselA₂ : ∀ j, 1 ≤ j → j ≤ bvOneCount D - d + 1 →
        bvSelect1 A₂ j =
          if j ≤ ra then bvSelect1 A j
          else if j = ra + 1 then t₂
          else bvSelect1 A (j - 1 + d) := by
      intro j hj1 hj2
      rw [bvSelect1_set_at (by omega) hA₁e_len hA₁e_bit hA₁e_rank hj1
        (by rw [hA₁e_cnt, ← h.same_ones]; omega)]
      by_cases h1 : j ≤ ra
      · simp only [h1, ↓reduceIte]
        rw [bvSelect1_ensureCapacity hj1 (by rw [hcntA₁, ← h.same_ones]; omega),
          bvSelect1_bvUnsetLoop hd_boundA hj1 (by rw [← h.same_ones]; omega)]
        simp [h1]
      · by_cases h2 : j = ra + 1
        · subst h2; simp [h1]
        · simp only [h1, h2, ↓reduceIte]
          rw [bvSelect1_ensureCapacity (by omega) (by rw [hcntA₁, ← h.same_ones]; omega),
            bvSelect1_bvUnsetLoop hd_boundA (by omega) (by rw [← h.same_ones]; omega)]
          have hnot : ¬ j - 1 ≤ ra := by omega
          simp [hnot]
    refine ⟨⟨by rw [hcntD₂, hcntA₂, h.same_ones], ?_⟩, ?_⟩
    · intro j hj1 hj2
      rw [hcntD₂] at hj2
      rw [hselD₂ j hj1 hj2, hselA₂ j hj1 hj2]
      split_ifs with h1 h2
      · exact h.dep_le_arr j hj1 (by omega)
      · exact hle
      · exact h.dep_le_arr (j - 1 + d) (by omega) (by omega)
    · ext I
      rw [mem_bvIntervalSet_iff, insertNonNested]
      split_ifs
      simp only [Finset.mem_insert, Finset.mem_filter, mem_bvIntervalSet_iff]
      constructor
      · rintro ⟨j, hj1, hj2, rfl⟩
        rw [hcntD₂] at hj2
        rw [hselD₂ j hj1 hj2, hselA₂ j hj1 hj2]
        split_ifs with h1 h2
        · right
          refine ⟨⟨j, hj1, by omega, rfl⟩, ?_⟩
          rw [bvInsert_enclosing_rank_iff h hj1 (by omega)]
          omega
        · left; rfl
        · right
          refine ⟨⟨j - 1 + d, by omega, by omega, rfl⟩, ?_⟩
          rw [bvInsert_enclosing_rank_iff h (by omega) (by omega)]
          omega
      · rintro (rfl | ⟨⟨k, hk1, hk2, rfl⟩, hnot_enc⟩)
        · refine ⟨ra + 1, by omega, by rw [hcntD₂]; omega, ?_⟩
          rw [hselD₂ (ra + 1) (by omega) (by omega), hselA₂ (ra + 1) (by omega) (by omega)]
          simp
        · rw [bvInsert_enclosing_rank_iff h hk1 hk2] at hnot_enc
          by_cases hkle : k ≤ ra
          · refine ⟨k, hk1, by rw [hcntD₂]; omega, ?_⟩
            rw [hselD₂ k hk1 (by omega), hselA₂ k hk1 (by omega)]
            simp [hkle]
          · have hkgt : rd + bitd < k := by omega
            refine ⟨k - d + 1, by omega, by rw [hcntD₂]; omega, ?_⟩
            rw [hselD₂ (k - d + 1) (by omega) (by omega),
              hselA₂ (k - d + 1) (by omega) (by omega)]
            have hnot1 : ¬ k - d + 1 ≤ ra := by omega
            have hnot2 : k - d + 1 ≠ ra + 1 := by omega
            simp only [hnot1, hnot2, ↓reduceIte]
            congr 2 <;> omega
  · simp only [hcond, ↓reduceIte]
    have hex_sub : ∃ I ∈ bvIntervalSet D A, I.SubInterval ⟨t₁, t₂⟩ := by
      rw [hsub_iff]; omega
    exact ⟨h, by simp [insertNonNested, hex_sub]⟩

/-- Fast sparse insertion spec replacing `bvUnsetLoop` with `bvUnsetOneRange` when `d ≥ 1`. -/
@[expose] def bvInsertPairFast (D A : List Bool) (t₁ t₂ : ℕ) : List Bool × List Bool :=
  let rd := bvRank1 D (t₁ - 1)
  let bitd := if bvAccess D t₁ then 1 else 0
  let ra := bvRank1 A (t₂ - 1)
  let bita := if bvAccess A t₂ then 1 else 0
  if rd ≥ ra + bita then
    let rdp := rd + bitd
    let (D₁, A₁) :=
      if rdp > ra then
        (bvUnsetOneRange D (ra + 1) rdp, bvUnsetOneRange A (ra + 1) rdp)
      else (D, A)
    let D₂ := bvUpdate (bvEnsureCapacity D₁ t₁) t₁ true
    let A₂ := bvUpdate (bvEnsureCapacity A₁ t₂) t₂ true
    (D₂, A₂)
  else
    (D, A)

theorem bvInsertPairFast_of_ge_gt {D A : List Bool} {t₁ t₂ : ℕ}
    (h1 : bvRank1 D (t₁ - 1) ≥
      bvRank1 A (t₂ - 1) + (if bvAccess A t₂ then 1 else 0))
    (h2 : bvRank1 D (t₁ - 1) + (if bvAccess D t₁ then 1 else 0) > bvRank1 A (t₂ - 1)) :
    bvInsertPairFast D A t₁ t₂ =
      let rdp := bvRank1 D (t₁ - 1) + (if bvAccess D t₁ then 1 else 0)
      (bvUpdate (bvEnsureCapacity (bvUnsetOneRange D (bvRank1 A (t₂ - 1) + 1) rdp) t₁) t₁ true,
       bvUpdate (bvEnsureCapacity (bvUnsetOneRange A (bvRank1 A (t₂ - 1) + 1) rdp) t₂)
         t₂ true) := by
  unfold bvInsertPairFast; dsimp only; simp only [h1, h2, ↓reduceIte]

theorem bvInsertPairFast_of_ge_le {D A : List Bool} {t₁ t₂ : ℕ}
    (h1 : bvRank1 D (t₁ - 1) ≥
      bvRank1 A (t₂ - 1) + (if bvAccess A t₂ then 1 else 0))
    (h2 : ¬ (bvRank1 D (t₁ - 1) + (if bvAccess D t₁ then 1 else 0) > bvRank1 A (t₂ - 1))) :
    bvInsertPairFast D A t₁ t₂ =
      (bvUpdate (bvEnsureCapacity D t₁) t₁ true,
       bvUpdate (bvEnsureCapacity A t₂) t₂ true) := by
  unfold bvInsertPairFast; dsimp only; simp only [h1, h2, ↓reduceIte]

/-- Replacing the `d`-step loop in Algorithm 3 with `bvUnsetOneRange` yields identical
bit-vectors. -/
theorem bvInsertPairFast_eq_bvInsertPair {D A : List Bool} (h : ValidBVIntervalPair D A)
    (t₁ t₂ : ℕ) :
    bvInsertPairFast D A t₁ t₂ = bvInsertPair D A t₁ t₂ := by
  dsimp only [bvInsertPairFast, bvInsertPair]
  set rd := bvRank1 D (t₁ - 1)
  set bitd := if bvAccess D t₁ then 1 else 0
  set ra := bvRank1 A (t₂ - 1)
  set bita := if bvAccess A t₂ then 1 else 0
  by_cases hcond : rd ≥ ra + bita
  · simp only [hcond, ↓reduceIte]
    have hboundD : rd + bitd ≤ bvOneCount D := by
      have h1 : rd + bitd = bvRank1 D t₁ := (bvRank1_eq_bvRank1_pred_add_access D t₁).symm
      rw [h1]; exact bvRank1_le_oneCount D t₁
    have hboundA : rd + bitd ≤ bvOneCount A := by rw [← h.same_ones]; exact hboundD
    by_cases hgt : rd + bitd > ra
    · simp only [hgt, ↓reduceIte]
      have hd1 : 1 ≤ rd + bitd - ra := by omega
      have hadd : ra + (rd + bitd - ra) = rd + bitd := by omega
      have hD : bvUnsetLoop D ra (rd + bitd - ra) = bvUnsetOneRange D (ra + 1) (rd + bitd) := by
        simpa [hadd] using bvUnsetLoop_eq_bvUnsetOneRange (bs := D) (r := ra) hd1 (by omega)
      have hA : bvUnsetLoop A ra (rd + bitd - ra) = bvUnsetOneRange A (ra + 1) (rd + bitd) := by
        simpa [hadd] using bvUnsetLoop_eq_bvUnsetOneRange (bs := A) (r := ra) hd1 (by omega)
      rw [hD, hA]
    · simp only [hgt, ↓reduceIte]
      have hd0 : rd + bitd - ra = 0 := by omega
      simp [hd0, bvUnsetLoop_zero]
  · simp only [hcond, ↓reduceIte]

end Papers.arxiv_2308_11734

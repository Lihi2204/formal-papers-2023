module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidija Stanovnik, Miha Moškon, Miha Mraz,
   "In search of maximum non-overlapping codes", arXiv:2307.12593 (v2),
   https://arxiv.org/abs/2307.12593, DOI: https://doi.org/10.1007/s10623-023-01344-z. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12593.PartitionUniqueness

import Mathlib.Data.Nat.Choose.Basic

/-!
# Integer Optimization Formulation SQN(q, n) and Basic Symmetries

This module formalizes Section 4.1 (`lines 546–626`) of Stanovnik, Moškon, and Mraz
(`arXiv:2307.12593v2`):

- **Proposition 7** (`\label{cor:basicoptproblem}`, `lines 550–568`): the integer optimization
  problem `SQN(q, n)` whose maximum objective equals `S(q, n)` and whose optimal solutions
  characterize maximum non-overlapping codes in $\mathcal{M}_{q,n}$.
- **Proposition 8** (`\label{proposition:nqn}`, `lines 574–586`): exact binomial product
  formula for `N(q, n)` as a sum over optimal solutions of `SQN(q, n)` whenever `q > 2`,
  `n` is odd, or no middle-level swap pair occurs.
- **Proposition 9** (`\label{proposition:symmetry}`, `lines 598–603`): optimality equivalence
  `(x, y) ↔ (y, x)`.
- **Proposition 10** (`\label{proposition:evenq}`, `lines 605–626`): optimality invariance under
  swapping `x` and `y` above any prefix `1..i` where `x_k = y_k` for all `k ≤ i`.

## Main declarations

- `Papers.arxiv_2307_12593.sqnObj`, `IsSQNFeasible`, `IsSQNOptimal`: the optimization problem
  `SQN(q, n)`.
- `Papers.arxiv_2307_12593.maxNonOverlappingSize_eq_sqnOpt` and
  `Papers.arxiv_2307_12593.isMaximumNonOverlappingCode_of_isSQNOptimal`: Proposition 7.
- `Papers.arxiv_2307_12593.numMaximumNonOverlappingCodes_eq_sum_sqnOptimal`: Proposition 8.
- `Papers.arxiv_2307_12593.isSQNOptimal_swap_iff`: Proposition 9.
- `Papers.arxiv_2307_12593.isSQNOptimal_swapTail_iff`: Proposition 10.

## Source correspondence

- `main.tex`:
  - Proposition 7 (`lines 550–568`) —
    `maxNonOverlappingSize_eq_sqnOpt`, `isMaximumNonOverlappingCode_of_isSQNOptimal`.
  - Proposition 8 (`lines 574–586`) —
    `numMaximumNonOverlappingCodes_eq_sum_sqnOptimal`.
  - Proposition 9 (`lines 598–603`) — `isSQNOptimal_swap_iff`.
  - Proposition 10 (`lines 605–626`) — `isSQNOptimal_swapTail_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_12593

open List (NonOverlappingWords nonOverlappingWords_def
  nonOverlappingWords_iff_no_proper_prefix_suffix nonOverlappingWords_self_iff_isBifixFree
  IsNonOverlappingCode isNonOverlappingCode_def IsMaximalNonOverlappingCode
  isMaximalNonOverlappingCode_def isMaximalNonOverlappingCode_iff_forall_insert
  IsMaximumNonOverlappingCode isMaximumNonOverlappingCode_def
  isMaximumNonOverlappingCode_iff_card_eq isMaximumNonOverlappingCode_iff_card_eq_of_fintype
  nonOverlappingCodes mem_nonOverlappingCodes_iff maxNonOverlappingSize maxNonOverlappingSize_def
  card_le_maxNonOverlappingSize card_le_maxNonOverlappingSize_of_fintype
  exists_isMaximumNonOverlappingCode numMaximumNonOverlappingCodes
  numMaximumNonOverlappingCodes_def mapCodeEquiv card_mapCodeEquiv
  isNonOverlappingCode_mapCodeEquiv_iff wordConcat wordConcat_def mem_wordConcat_iff
  card_wordConcat_of_length_eq wordSetPow wordSetPow_zero wordSetPow_succ
  card_wordSetPow_of_length_eq)

section SQNProblem

/-- Objective function `∑_{i=1}^{n-1} x_i y_{n-i}` of `SQN(q, n)`. -/
def sqnObj (n : ℕ) (x y : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 (n - 1), x i * y (n - i)

lemma sqnObj_def (n : ℕ) (x y : ℕ → ℕ) :
    sqnObj n x y = ∑ i ∈ Finset.Icc 1 (n - 1), x i * y (n - i) := rfl

/-- Feasibility predicate for `SQN(q, n)` (`lines 555–559` and `606`):
`x_1 + y_1 = q`, `x_1, y_1 > 0`, `x_i + y_i = ∑_{j=1}^{i-1} x_j y_{i-j}` for `2 ≤ i ≤ n - 1`,
and zero outside `1 ≤ i ≤ n - 1`. -/
def IsSQNFeasible (q n : ℕ) (x y : ℕ → ℕ) : Prop :=
  x 1 + y 1 = q ∧ 0 < x 1 ∧ 0 < y 1 ∧
  (∀ i ∈ Finset.Icc 2 (n - 1),
    x i + y i = ∑ j ∈ Finset.Icc 1 (i - 1), x j * y (i - j)) ∧
  (∀ i, i ∉ Finset.Icc 1 (n - 1) → x i = 0 ∧ y i = 0)

/-- Optimality predicate for `SQN(q, n)`: `(x, y)` is feasible and maximizes `sqnObj n`. -/
def IsSQNOptimal (q n : ℕ) (x y : ℕ → ℕ) : Prop :=
  IsSQNFeasible q n x y ∧ ∀ x' y', IsSQNFeasible q n x' y' → sqnObj n x' y' ≤ sqnObj n x y

/-- A Fimmel partition sequence `(L, R)` of order `n` whose levels have sizes `(x i, y i)`. -/
def IsFimmelPartitionSeqWithSizes {α : Type*} [Fintype α] [DecidableEq α]
    (n : ℕ) (x y : ℕ → ℕ) (L R : ℕ → Finset (List α)) : Prop :=
  IsFimmelPartitionSeq n L R ∧
  ∀ i ∈ Finset.Icc 1 (n - 1), (L i).card = x i ∧ (R i).card = y i

/-- Ambient candidate word set at level `i`: `wordsOfLength α 1` for `i = 1` and
`⋃_{j=1}^{i-1} (L_j R_{i-j})` for `i ≥ 2`. -/
def fimmelAmbient {α : Type*} [Fintype α] [DecidableEq α]
    (L R : ℕ → Finset (List α)) (i : ℕ) : Finset (List α) :=
  if i = 1 then List.wordsOfLength α 1
  else (Finset.Icc 1 (i - 1)).biUnion fun j ↦ wordConcat (L j) (R (i - j))

lemma fimmelAmbient_def {α : Type*} [Fintype α] [DecidableEq α]
    (L R : ℕ → Finset (List α)) (i : ℕ) :
    fimmelAmbient L R i =
      if i = 1 then List.wordsOfLength α 1
      else (Finset.Icc 1 (i - 1)).biUnion fun j ↦ wordConcat (L j) (R (i - j)) := rfl

/-- Cardinality of `fimmelAmbient L R i` when `(L, R)` agrees with a Fimmel partition sequence
up to `i - 1`. -/
lemma card_fimmelAmbient_of_lt {α : Type*} [Fintype α] [DecidableEq α]
    {L R : ℕ → Finset (List α)} {i : ℕ} (hi2 : 2 ≤ i)
    (h1 : L 1 ∪ R 1 = List.wordsOfLength α 1 ∧ Disjoint (L 1) (R 1) ∧
      (L 1).Nonempty ∧ (R 1).Nonempty)
    (hrec : ∀ k ∈ Finset.Icc 2 (i - 1),
      L k ∪ R k = (Finset.Icc 1 (k - 1)).biUnion (fun j ↦ wordConcat (L j) (R (k - j))) ∧
      Disjoint (L k) (R k)) :
    (fimmelAmbient L R i).card = ∑ j ∈ Finset.Icc 1 (i - 1), (L j).card * (R (i - j)).card := by
  simp only [fimmelAmbient, show i ≠ 1 by omega, ↓reduceIte]
  rcases eq_or_lt_of_le hi2 with rfl | hi3
  · simp [card_wordConcat_of_length_eq (fun w hw ↦ by
      have hw1 : w ∈ List.wordsOfLength α 1 := h1.1 ▸ Finset.mem_union_left _ hw
      exact List.mem_wordsOfLength.mp hw1)]
  · let L' := fun k ↦ if k ∈ Finset.Icc 1 (i - 1) then L k else ∅
    let R' := fun k ↦ if k ∈ Finset.Icc 1 (i - 1) then R k else ∅
    have hLR' : IsFimmelPartitionSeq i L' R' := by
      refine ⟨hi3, ?_, ?_⟩
      · have h1mem : 1 ∈ Finset.Icc 1 (i - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
        dsimp only [L', R']
        simp only [h1mem, ↓reduceIte]
        exact h1
      · intro k hk
        rcases Finset.mem_Icc.mp hk with ⟨hk2, hki⟩
        have hkmem : k ∈ Finset.Icc 1 (i - 1) := Finset.mem_Icc.mpr ⟨by omega, hki⟩
        dsimp only [L', R']
        simp only [hkmem, ↓reduceIte]
        have hbi : (Finset.Icc 1 (k - 1)).biUnion (fun j ↦ wordConcat (L j) (R (k - j))) =
            (Finset.Icc 1 (k - 1)).biUnion
              (fun j ↦ wordConcat (if j ∈ Finset.Icc 1 (i - 1) then L j else ∅)
                (if k - j ∈ Finset.Icc 1 (i - 1) then R (k - j) else ∅)) := by
          refine Finset.biUnion_congr rfl fun j hj ↦ ?_
          rcases Finset.mem_Icc.mp hj with ⟨hj1, hjk⟩
          have hjmem : j ∈ Finset.Icc 1 (i - 1) := Finset.mem_Icc.mpr ⟨hj1, by omega⟩
          have hkjmem : k - j ∈ Finset.Icc 1 (i - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          simp [hjmem, hkjmem]
        rw [← hbi]
        exact hrec k (Finset.mem_Icc.mpr ⟨hk2, hki⟩)
    have hfimmel : (Finset.Icc 1 (i - 1)).biUnion (fun j ↦ wordConcat (L j) (R (i - j))) =
        fimmelCode i L' R' := by
      rw [fimmelCode_def]
      refine Finset.biUnion_congr rfl fun j hj ↦ ?_
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hji⟩
      have hjmem : j ∈ Finset.Icc 1 (i - 1) := Finset.mem_Icc.mpr ⟨hj1, hji⟩
      have hijmem : i - j ∈ Finset.Icc 1 (i - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      dsimp only [L', R']
      simp [hjmem, hijmem]
    rw [hfimmel, card_fimmelCode hLR']
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hji⟩
    have hjmem : j ∈ Finset.Icc 1 (i - 1) := Finset.mem_Icc.mpr ⟨hj1, hji⟩
    have hijmem : i - j ∈ Finset.Icc 1 (i - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    dsimp only [L', R']
    simp [hjmem, hijmem]

private noncomputable def buildFimmelLevel {α : Type*} [Fintype α] [DecidableEq α]
    (x : ℕ → ℕ) : ℕ → Finset (List α) × Finset (List α)
  | 0 => (∅, ∅)
  | i + 1 =>
      let amb : Finset (List α) :=
        if i = 0 then List.wordsOfLength α 1
        else (Finset.Icc 1 i).attach.biUnion fun ⟨j, hj⟩ ↦
          have : j < i + 1 := by simp only [Finset.mem_Icc] at hj; omega
          have : i + 1 - j < i + 1 := by simp only [Finset.mem_Icc] at hj; omega
          wordConcat (buildFimmelLevel x j).1 (buildFimmelLevel x (i + 1 - j)).2
      let Li := if h : x (i + 1) ≤ amb.card then (Finset.exists_subset_card_eq h).choose else ∅
      (Li, amb \ Li)

private lemma buildFimmelLevel_amb_eq {α : Type*} [Fintype α] [DecidableEq α]
    (x : ℕ → ℕ) (i : ℕ) :
    (if i = 0 then List.wordsOfLength α 1
     else (Finset.Icc 1 i).attach.biUnion fun ⟨j, hj⟩ ↦
       have : j < i + 1 := by simp only [Finset.mem_Icc] at hj; omega
       have : i + 1 - j < i + 1 := by simp only [Finset.mem_Icc] at hj; omega
       wordConcat (buildFimmelLevel x j).1 (buildFimmelLevel x (i + 1 - j)).2) =
    fimmelAmbient (fun j ↦ (buildFimmelLevel x j).1)
      (fun j ↦ (buildFimmelLevel x j).2) (i + 1) := by
  by_cases hi0 : i = 0
  · subst hi0; simp [fimmelAmbient]
  · simp only [hi0, ↓reduceIte, fimmelAmbient, show i + 1 ≠ 1 by omega, Nat.add_sub_cancel]
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists, exists_prop]

private lemma buildFimmelLevel_succ_eq {α : Type*} [Fintype α] [DecidableEq α]
    (x : ℕ → ℕ) (i : ℕ) :
    let amb := fimmelAmbient (fun j ↦ (buildFimmelLevel (α := α) x j).1)
      (fun j ↦ (buildFimmelLevel (α := α) x j).2) (i + 1)
    buildFimmelLevel (α := α) x (i + 1) =
      (if h : x (i + 1) ≤ amb.card then (Finset.exists_subset_card_eq h).choose else ∅,
       amb \ if h : x (i + 1) ≤ amb.card then (Finset.exists_subset_card_eq h).choose else ∅) := by
  dsimp only
  simp only [buildFimmelLevel, buildFimmelLevel_amb_eq]

private lemma buildFimmelLevel_spec {α : Type*} [Fintype α] [DecidableEq α]
    {q n : ℕ} (hq : Fintype.card α = q)
    {x y : ℕ → ℕ} (hfeas : IsSQNFeasible q n x y) :
    ∀ k ≤ n - 1, ∀ i ∈ Finset.Icc 1 k,
      let Li := (buildFimmelLevel (α := α) x i).1
      let Ri := (buildFimmelLevel (α := α) x i).2
      Li ∪ Ri = fimmelAmbient (fun j ↦ (buildFimmelLevel x j).1)
        (fun j ↦ (buildFimmelLevel x j).2) i ∧
      Disjoint Li Ri ∧ Li.card = x i ∧ Ri.card = y i := by
  intro k hkn
  induction k with
  | zero =>
      intro i hi
      simp at hi
  | succ k ih =>
      have hk_prev := ih (by omega)
      intro i hi
      rcases Finset.mem_Icc.mp hi with ⟨hi1, hik1⟩
      rcases lt_or_eq_of_le hik1 with hilt | rfl
      · exact hk_prev i (Finset.mem_Icc.mpr ⟨hi1, by omega⟩)
      · set L := fun j ↦ (buildFimmelLevel (α := α) x j).1
        set R := fun j ↦ (buildFimmelLevel (α := α) x j).2
        set amb := fimmelAmbient L R (k + 1)
        have hamb_card : amb.card = x (k + 1) + y (k + 1) := by
          by_cases hk0 : k = 0
          · subst hk0
            simp only [amb, fimmelAmbient, ↓reduceIte, List.card_wordsOfLength, pow_one, hq]
            exact hfeas.1.symm
          · have hk2 : k + 1 ∈ Finset.Icc 2 (n - 1) := Finset.mem_Icc.mpr ⟨by omega, hkn⟩
            have h1_prev := hk_prev 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
            have h1_ne : (L 1).Nonempty ∧ (R 1).Nonempty :=
              ⟨Finset.card_pos.mp (h1_prev.2.2.1 ▸ hfeas.2.1),
               Finset.card_pos.mp (h1_prev.2.2.2 ▸ hfeas.2.2.1)⟩
            have hamb_eq := card_fimmelAmbient_of_lt (L := L) (R := R) (i := k + 1) (by omega)
              ⟨by simpa [fimmelAmbient] using h1_prev.1, h1_prev.2.1, h1_ne⟩
              (fun m hm ↦ by
                rcases Finset.mem_Icc.mp hm with ⟨hm2, hmk⟩
                have hm_prev := hk_prev m (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
                refine ⟨?_, hm_prev.2.1⟩
                simpa [fimmelAmbient, show m ≠ 1 by omega] using hm_prev.1)
            rw [hamb_eq, hfeas.2.2.2.1 (k + 1) hk2]
            simp only [Nat.add_sub_cancel]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rcases Finset.mem_Icc.mp hj with ⟨hj1, hjk⟩
            have hj_spec := hk_prev j (Finset.mem_Icc.mpr ⟨hj1, hjk⟩)
            have hkj_spec := hk_prev (k + 1 - j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            rw [hj_spec.2.2.1, hkj_spec.2.2.2]
        have hle : x (k + 1) ≤ amb.card := by omega
        have hLi_def : (buildFimmelLevel (α := α) x (k + 1)).1 =
            (Finset.exists_subset_card_eq hle).choose := by
          rw [buildFimmelLevel_succ_eq]; dsimp only [amb]; rw [dite_eq_left hle]
        have hRi_def : (buildFimmelLevel (α := α) x (k + 1)).2 =
            amb \ (buildFimmelLevel (α := α) x (k + 1)).1 := by
          rw [buildFimmelLevel_succ_eq]
        obtain ⟨hsub, hcardL⟩ := (Finset.exists_subset_card_eq hle).choose_spec
        rw [← hLi_def] at hsub hcardL
        refine ⟨?_, ?_, hcardL, ?_⟩
        · rw [hRi_def]
          exact Finset.union_sdiff_of_subset hsub
        · rw [hRi_def]
          exact Finset.disjoint_sdiff
        · rw [hRi_def, Finset.card_sdiff_of_subset hsub, hamb_card, hcardL]
          omega

/-- Any feasible solution `(x, y)` of `SQN(q, n)` is realized by a Fimmel partition sequence
`(L, R)` over any alphabet `α` of cardinality `q`. -/
lemma exists_fimmelPartitionSeqWithSizes {α : Type*} [Fintype α] [DecidableEq α]
    {q n : ℕ} (hq : Fintype.card α = q) (hn : 3 ≤ n)
    {x y : ℕ → ℕ} (hfeas : IsSQNFeasible q n x y) :
    ∃ L R : ℕ → Finset (List α), IsFimmelPartitionSeqWithSizes n x y L R := by
  let L := fun i ↦ if i ∈ Finset.Icc 1 (n - 1) then (buildFimmelLevel (α := α) x i).1 else ∅
  let R := fun i ↦ if i ∈ Finset.Icc 1 (n - 1) then (buildFimmelLevel (α := α) x i).2 else ∅
  have hspec := buildFimmelLevel_spec (α := α) hq hfeas (n - 1) le_rfl
  refine ⟨L, R, ⟨hn, ?_, ?_⟩, ?_⟩
  · have h1mem : 1 ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have h1 := hspec 1 h1mem
    simp only [L, R, h1mem, ↓reduceIte]
    refine ⟨by simpa [fimmelAmbient] using h1.1, h1.2.1, ?_, ?_⟩
    · exact Finset.card_pos.mp (h1.2.2.1 ▸ hfeas.2.1)
    · exact Finset.card_pos.mp (h1.2.2.2 ▸ hfeas.2.2.1)
  · intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi2, hin⟩
    have himem : i ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨by omega, hin⟩
    have hi_sp := hspec i himem
    simp only [L, R, himem, ↓reduceIte]
    have hamb_eq : fimmelAmbient (fun j ↦ (buildFimmelLevel x j).1)
        (fun j ↦ (buildFimmelLevel x j).2) i =
        (Finset.Icc 1 (i - 1)).biUnion fun j ↦ wordConcat (L j) (R (i - j)) := by
      simp only [fimmelAmbient, show i ≠ 1 by omega, ↓reduceIte]
      refine Finset.biUnion_congr rfl fun j hj ↦ ?_
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hji⟩
      have hjmem : j ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨hj1, by omega⟩
      have hijmem : i - j ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      dsimp only [L, R]
      simp only [hjmem, hijmem, ↓reduceIte]
    rw [← hamb_eq]
    exact ⟨hi_sp.1, hi_sp.2.1⟩
  · intro i hi
    have hi_sp := hspec i hi
    simp only [L, R, hi, ↓reduceIte]
    exact ⟨hi_sp.2.2.1, hi_sp.2.2.2⟩

/-- Every Fimmel partition sequence `(L, R)` of order `n ≥ 3` over an alphabet of cardinality `q`
induces a feasible solution `(i ↦ |L_i|, i ↦ |R_i|)` of `SQN(q, n)` with
`sqnObj = |fimmelCode n L R|`. -/
lemma isSQNFeasible_card_of_isFimmelPartitionSeq {α : Type*} [Fintype α] [DecidableEq α]
    {q n : ℕ} (hq : Fintype.card α = q) {L R : ℕ → Finset (List α)}
    (hLR : IsFimmelPartitionSeq n L R) :
    IsSQNFeasible q n
      (fun i ↦ if i ∈ Finset.Icc 1 (n - 1) then (L i).card else 0)
      (fun i ↦ if i ∈ Finset.Icc 1 (n - 1) then (R i).card else 0) ∧
    sqnObj n
      (fun i ↦ if i ∈ Finset.Icc 1 (n - 1) then (L i).card else 0)
      (fun i ↦ if i ∈ Finset.Icc 1 (n - 1) then (R i).card else 0) =
      (fimmelCode n L R).card := by
  have hn3 := hLR.1
  have h1mem : 1 ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [h1mem, ↓reduceIte]
    rw [← Finset.card_union_of_disjoint hLR.2.1.2.1, hLR.2.1.1, List.card_wordsOfLength,
      pow_one, hq]
  · simp only [h1mem, ↓reduceIte]
    exact Finset.card_pos.mpr hLR.2.1.2.2.1
  · simp only [h1mem, ↓reduceIte]
    exact Finset.card_pos.mpr hLR.2.1.2.2.2
  · intro i hi
    rcases Finset.mem_Icc.mp hi with ⟨hi2, hin⟩
    have himem : i ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨by omega, hin⟩
    simp only [himem, ↓reduceIte]
    have hamb := card_fimmelAmbient_of_lt (L := L) (R := R) hi2
      ⟨hLR.2.1.1, hLR.2.1.2.1, hLR.2.1.2.2.1, hLR.2.1.2.2.2⟩
      (fun k hk ↦ hLR.2.2 k
        (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by have := (Finset.mem_Icc.mp hk).2; omega⟩))
    simp only [fimmelAmbient, show i ≠ 1 by omega, ↓reduceIte] at hamb
    rw [← Finset.card_union_of_disjoint (hLR.2.2 i hi).2, (hLR.2.2 i hi).1, hamb]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hji⟩
    have hjmem : j ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨hj1, by omega⟩
    have hijmem : i - j ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    simp [hjmem, hijmem]
  · intro i hi
    simp [hi]
  · rw [card_fimmelCode hLR, sqnObj]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hin⟩
    have himem : i ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨hi1, hin⟩
    have hnimem : n - i ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    simp [himem, hnimem]

/-- Proposition 7 (`\label{cor:basicoptproblem}`, Part 1): `S(q, n)` equals the maximum value of
`sqnObj n x y` over all feasible solutions `(x, y)` of `SQN(q, n)`. -/
theorem maxNonOverlappingSize_eq_sqnOpt {q n : ℕ} (hq : 2 ≤ q) (hn : 3 ≤ n) :
    (∀ x y, IsSQNFeasible q n x y → sqnObj n x y ≤ maxNonOverlappingSize q n) ∧
    (∃ x y, IsSQNOptimal q n x y ∧ maxNonOverlappingSize q n = sqnObj n x y) := by
  constructor
  · intro x y hfeas
    obtain ⟨L, R, hLR, hcards⟩ :=
      exists_fimmelPartitionSeqWithSizes (α := Fin q) (Fintype.card_fin q) hn hfeas
    have hcard_code : (fimmelCode n L R).card = sqnObj n x y := by
      rw [card_fimmelCode hLR, sqnObj]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rcases Finset.mem_Icc.mp hi with ⟨hi1, hin⟩
      rw [(hcards i hi).1, (hcards (n - i) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2]
    rw [← hcard_code]
    exact card_le_maxNonOverlappingSize (isNonOverlappingCode_fimmelCode hLR)
  · obtain ⟨C, hCmax⟩ := exists_isMaximumNonOverlappingCode q n
    obtain ⟨L, R, hLR, rfl⟩ :=
      IsMaximalNonOverlappingCode.inFimmelClass hn (by simpa using hq) hCmax.isMaximal
    obtain ⟨hfeas, hobj⟩ := isSQNFeasible_card_of_isFimmelPartitionSeq (Fintype.card_fin q) hLR
    refine ⟨_, _, ⟨hfeas, fun x' y' hfeas' ↦ ?_⟩, ?_⟩
    · rw [hobj]
      obtain ⟨L', R', hLR', hcards'⟩ :=
        exists_fimmelPartitionSeqWithSizes (α := Fin q) (Fintype.card_fin q) hn hfeas'
      have hcard' : (fimmelCode n L' R').card = sqnObj n x' y' := by
        rw [card_fimmelCode hLR', sqnObj]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rcases Finset.mem_Icc.mp hi with ⟨hi1, hin⟩
        rw [(hcards' i hi).1, (hcards' (n - i) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2]
      rw [← hcard']
      exact hCmax.2 _ (isNonOverlappingCode_fimmelCode hLR')
    · rw [hobj]
      exact ((isMaximumNonOverlappingCode_iff_card_eq hCmax.1).mp hCmax).symm

/-- Proposition 7 (`\label{cor:basicoptproblem}`, Part 2): if `(x*, y*)` is an optimal solution of
`SQN(q, n)` and `(L, R)` satisfies conditions (i) and (ii) with `|L_1| = x*_1` and `|L_i| = x*_i`,
then `C = ⋃_{i=1}^{n-1} (L_i R_{n-i})` is a maximum non-overlapping code. -/
theorem isMaximumNonOverlappingCode_of_isSQNOptimal {α : Type*} [Fintype α] [DecidableEq α]
    {q n : ℕ} (hq : Fintype.card α = q) (hn : 3 ≤ n)
    {xStar yStar : ℕ → ℕ} (hopt : IsSQNOptimal q n xStar yStar)
    {L R : ℕ → Finset (List α)}
    (h1 : L 1 ∪ R 1 = List.wordsOfLength α 1 ∧ Disjoint (L 1) (R 1) ∧ (L 1).card = xStar 1)
    (hrec : ∀ i ∈ Finset.Icc 2 (n - 1),
      L i ∪ R i = (Finset.Icc 1 (i - 1)).biUnion (fun j ↦ wordConcat (L j) (R (i - j))) ∧
      Disjoint (L i) (R i) ∧ (L i).card = xStar i) :
    IsMaximumNonOverlappingCode n (fimmelCode n L R) := by
  have h1_cards : (L 1).card = xStar 1 ∧ (R 1).card = yStar 1 := by
    have hunion : (L 1).card + (R 1).card = q := by
      rw [← Finset.card_union_of_disjoint h1.2.1, h1.1, List.card_wordsOfLength, pow_one, hq]
    have hfeas1 := hopt.1.1
    exact ⟨h1.2.2, by omega⟩
  have hLR : IsFimmelPartitionSeq n L R := by
    refine ⟨hn, ⟨h1.1, h1.2.1, ?_, ?_⟩, fun i hi ↦ ⟨(hrec i hi).1, (hrec i hi).2.1⟩⟩
    · exact Finset.card_pos.mp (h1_cards.1 ▸ hopt.1.2.1)
    · exact Finset.card_pos.mp (h1_cards.2 ▸ hopt.1.2.2.1)
  have hcards : ∀ i ∈ Finset.Icc 1 (n - 1), (L i).card = xStar i ∧ (R i).card = yStar i := by
    intro i hi
    induction i using Nat.strong_induction_on with
    | ind i ih =>
        rcases Finset.mem_Icc.mp hi with ⟨hi1, hin⟩
        rcases eq_or_lt_of_le hi1 with rfl | hi2
        · exact h1_cards
        · have hi_mem : i ∈ Finset.Icc 2 (n - 1) := Finset.mem_Icc.mpr ⟨hi2, hin⟩
          have hamb := card_fimmelAmbient_of_lt (L := L) (R := R) hi2
            ⟨h1.1, h1.2.1, hLR.2.1.2.2.1, hLR.2.1.2.2.2⟩
            (fun k hk ↦ ⟨(hrec k (Finset.mem_Icc.mpr
                ⟨(Finset.mem_Icc.mp hk).1, by have := (Finset.mem_Icc.mp hk).2; omega⟩)).1,
              (hrec k (Finset.mem_Icc.mpr
                ⟨(Finset.mem_Icc.mp hk).1, by have := (Finset.mem_Icc.mp hk).2; omega⟩)).2.1⟩)
          simp only [fimmelAmbient, show i ≠ 1 by omega, ↓reduceIte] at hamb
          have hunion : (L i).card + (R i).card =
              ∑ j ∈ Finset.Icc 1 (i - 1), xStar j * yStar (i - j) := by
            rw [← Finset.card_union_of_disjoint (hrec i hi_mem).2.1, (hrec i hi_mem).1, hamb]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rcases Finset.mem_Icc.mp hj with ⟨hj1, hji⟩
            have hjc := ih j (by omega) (Finset.mem_Icc.mpr ⟨hj1, by omega⟩)
            have hijc := ih (i - j) (by omega) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            rw [hjc.1, hijc.2]
          have hfeasi := hopt.1.2.2.2.1 i hi_mem
          have hLi := (hrec i hi_mem).2.2
          exact ⟨hLi, by omega⟩
  have hcode_card : (fimmelCode n L R).card = sqnObj n xStar yStar := by
    rw [card_fimmelCode hLR, sqnObj]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rcases Finset.mem_Icc.mp hi with ⟨hi1, hin⟩
    rw [(hcards i hi).1, (hcards (n - i) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2]
  have hq2 : 2 ≤ q := by
    have := hopt.1.1
    have := hopt.1.2.1
    have := hopt.1.2.2.1
    omega
  obtain ⟨_, x0, y0, hopt0, hS_eq⟩ := maxNonOverlappingSize_eq_sqnOpt hq2 hn
  have hobj_eq : sqnObj n xStar yStar = maxNonOverlappingSize q n := by
    rw [hS_eq]
    exact le_antisymm (hopt0.2 xStar yStar hopt.1) (hopt.2 x0 y0 hopt0.1)
  have e : α ≃ Fin q := Fintype.equivFinOfCardEq hq
  have hno_fin : IsNonOverlappingCode n (mapCodeEquiv e (fimmelCode n L R)) :=
    (isNonOverlappingCode_mapCodeEquiv_iff e).mpr (isNonOverlappingCode_fimmelCode hLR)
  have hmax_fin : IsMaximumNonOverlappingCode n (mapCodeEquiv e (fimmelCode n L R)) := by
    rw [isMaximumNonOverlappingCode_iff_card_eq hno_fin, card_mapCodeEquiv, hcode_card, hobj_eq]
  refine ⟨isNonOverlappingCode_fimmelCode hLR, fun Y hY ↦ ?_⟩
  have hY_fin : IsNonOverlappingCode n (mapCodeEquiv e Y) :=
    (isNonOverlappingCode_mapCodeEquiv_iff e).mpr hY
  have hle := hmax_fin.2 _ hY_fin
  rwa [card_mapCodeEquiv, card_mapCodeEquiv] at hle

end SQNProblem

section CountingOptimalCodes

/-- Binomial weight `C(q, x_1) * ∏_{i=2}^{n-1} C(∑_{j=1}^{i-1} x_j y_{i-j}, x_i)` of an `SQN(q, n)`
solution `(x, y)` (`Proposition 8`, `line 575`). -/
def sqnSolutionWeight (q n : ℕ) (x y : ℕ → ℕ) : ℕ :=
  Nat.choose q (x 1) *
    ∏ i ∈ Finset.Icc 2 (n - 1),
      Nat.choose (∑ j ∈ Finset.Icc 1 (i - 1), x j * y (i - j)) (x i)

lemma sqnSolutionWeight_def (q n : ℕ) (x y : ℕ → ℕ) :
    sqnSolutionWeight q n x y =
      Nat.choose q (x 1) *
        ∏ i ∈ Finset.Icc 2 (n - 1),
          Nat.choose (∑ j ∈ Finset.Icc 1 (i - 1), x j * y (i - j)) (x i) := rfl

/-- Convert a finite list `[(x_1, y_1), ..., (x_k, y_k)]` into zero-padded functions `ℕ → ℕ`. -/
def sqnListToFns (l : List (ℕ × ℕ)) : (ℕ → ℕ) × (ℕ → ℕ) :=
  (fun i ↦ if h : 1 ≤ i ∧ i ≤ l.length then (l[i - 1]'(by omega)).1 else 0,
   fun i ↦ if h : 1 ≤ i ∧ i ≤ l.length then (l[i - 1]'(by omega)).2 else 0)

/-- Constructively enumerate all feasible partial `(x, y)` sequences of length `k` for
`SQN(q, n)`. -/
def sqnExtendLists (q : ℕ) : ℕ → Finset (List (ℕ × ℕ))
  | 0 => {[]}
  | 1 => (Finset.Icc 1 (q - 1)).image fun a ↦ [(a, q - a)]
  | k + 1 =>
      (sqnExtendLists q k).biUnion fun l ↦
        let p := sqnListToFns l
        let s := ∑ j ∈ Finset.Icc 1 k, p.1 j * p.2 (k + 1 - j)
        (Finset.range (s + 1)).image fun a ↦ l ++ [(a, s - a)]

/-- All feasible solution lists of `SQN(q, n)`. -/
def sqnFeasibleLists (q n : ℕ) : Finset (List (ℕ × ℕ)) :=
  sqnExtendLists q (n - 1)

/-- Optimality predicate over `sqnFeasibleLists q n`. -/
def isSQNOptimalList (q n : ℕ) (l : List (ℕ × ℕ)) : Prop :=
  (sqnFeasibleLists q n).filter (fun l' ↦
    decide (sqnObj n (sqnListToFns l).1 (sqnListToFns l).2 <
      sqnObj n (sqnListToFns l').1 (sqnListToFns l').2)) = ∅

/-- All optimal solution lists of `SQN(q, n)`. -/
def sqnOptimalLists (q n : ℕ) : Finset (List (ℕ × ℕ)) :=
  (sqnFeasibleLists q n).filter (fun l ↦ decide ((sqnFeasibleLists q n).filter (fun l' ↦
    decide (sqnObj n (sqnListToFns l).1 (sqnListToFns l).2 <
      sqnObj n (sqnListToFns l').1 (sqnListToFns l').2)) = ∅))

lemma sqnOptimalLists_def (q n : ℕ) :
    sqnOptimalLists q n =
      (sqnFeasibleLists q n).filter (fun l ↦ decide ((sqnFeasibleLists q n).filter (fun l' ↦
        decide (sqnObj n (sqnListToFns l).1 (sqnListToFns l).2 <
          sqnObj n (sqnListToFns l').1 (sqnListToFns l').2)) = ∅)) := rfl

private lemma length_of_mem_sqnExtendLists {q k : ℕ} {l : List (ℕ × ℕ)}
    (hl : l ∈ sqnExtendLists q k) : l.length = k := by
  induction k generalizing l with
  | zero =>
      simp only [sqnExtendLists, Finset.mem_singleton] at hl
      subst hl; rfl
  | succ k ih =>
      cases k with
      | zero =>
          rw [sqnExtendLists.eq_2] at hl
          rcases Finset.mem_image.mp hl with ⟨a, _, rfl⟩
          rfl
      | succ k =>
          simp only [sqnExtendLists, Finset.mem_biUnion, Finset.mem_image] at hl
          rcases hl with ⟨l₀, hl₀, a, _, rfl⟩
          simp [ih hl₀]

private lemma sqnListToFns_append {l : List (ℕ × ℕ)} {ab : ℕ × ℕ} :
    sqnListToFns (l ++ [ab]) =
      (fun i ↦ if i = l.length + 1 then ab.1 else (sqnListToFns l).1 i,
       fun i ↦ if i = l.length + 1 then ab.2 else (sqnListToFns l).2 i) := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
  · by_cases hi : i = l.length + 1
    · subst hi
      simp [sqnListToFns]
    · by_cases hrange : 1 ≤ i ∧ i ≤ l.length
      · have hrange' : 1 ≤ i ∧ i ≤ (l ++ [ab]).length := by simp; omega
        simp only [sqnListToFns, hi, ↓reduceIte, dite_eq_left hrange, dite_eq_left hrange']
        rw [List.getElem_append_left (by omega : i - 1 < l.length)]
      · have hrange' : ¬ (1 ≤ i ∧ i ≤ (l ++ [ab]).length) := by simp; omega
        simp only [sqnListToFns, hi, ↓reduceIte, dite_eq_right hrange, dite_eq_right hrange']

private lemma mem_sqnExtendLists_iff {q k : ℕ} (hk : 1 ≤ k) {l : List (ℕ × ℕ)} :
    l ∈ sqnExtendLists q k ↔
      l.length = k ∧
      (sqnListToFns l).1 1 + (sqnListToFns l).2 1 = q ∧
      0 < (sqnListToFns l).1 1 ∧ 0 < (sqnListToFns l).2 1 ∧
      ∀ i ∈ Finset.Icc 2 k,
        (sqnListToFns l).1 i + (sqnListToFns l).2 i =
          ∑ j ∈ Finset.Icc 1 (i - 1), (sqnListToFns l).1 j * (sqnListToFns l).2 (i - j) := by
  induction k generalizing l with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero =>
          constructor
          · intro hl
            rw [sqnExtendLists.eq_2] at hl
            rcases Finset.mem_image.mp hl with ⟨a, ha, rfl⟩
            rcases Finset.mem_Icc.mp ha with ⟨ha1, haq⟩
            refine ⟨rfl, ?_, ?_, ?_, fun i hi ↦ by simp at hi⟩ <;>
              (simp [sqnListToFns]; omega)
          · rintro ⟨hlen, hsum, hx1, hy1, _⟩
            cases l with
            | nil => simp at hlen
            | cons p rest =>
                cases rest with
                | nil =>
                    simp only [sqnListToFns, List.length_singleton, le_rfl, and_self, ↓reduceDIte,
                      Nat.sub_self, List.getElem_cons_zero] at hsum hx1 hy1
                    rw [sqnExtendLists.eq_2]
                    refine Finset.mem_image.mpr ⟨p.1, Finset.mem_Icc.mpr ⟨hx1, by omega⟩, ?_⟩
                    ext; simp [← hsum]
                | cons _ _ => simp at hlen
      | succ k =>
          constructor
          · intro hl
            simp only [sqnExtendLists, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range] at hl
            rcases hl with ⟨l₀, hl₀, a, ha, rfl⟩
            obtain ⟨hlen₀, hsum₀, hx1₀, hy1₀, hrec₀⟩ := (ih (by omega)).mp hl₀
            rw [sqnListToFns_append, hlen₀]
            refine ⟨by simp [hlen₀], ?_, ?_, ?_, ?_⟩
            · simp [hsum₀]
            · simp [hx1₀]
            · simp [hy1₀]
            · intro i hi
              rcases Finset.mem_Icc.mp hi with ⟨hi2, hik⟩
              rcases lt_or_eq_of_le hik with hilt | rfl
              · simp only [show i ≠ k + 1 + 1 by omega, ↓reduceIte]
                rw [hrec₀ i (Finset.mem_Icc.mpr ⟨hi2, by omega⟩)]
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                rcases Finset.mem_Icc.mp hj with ⟨hj1, hji⟩
                simp [show j ≠ k + 1 + 1 by omega, show i - j ≠ k + 1 + 1 by omega]
              · simp only [↓reduceIte, Nat.add_sub_cancel]
                have hsum : a + ((∑ j ∈ Finset.Icc 1 (k + 1),
                    (sqnListToFns l₀).1 j * (sqnListToFns l₀).2 (k + 1 + 1 - j)) - a) =
                    ∑ j ∈ Finset.Icc 1 (k + 1),
                      (sqnListToFns l₀).1 j * (sqnListToFns l₀).2 (k + 1 + 1 - j) := by omega
                rw [hsum]
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                rcases Finset.mem_Icc.mp hj with ⟨hj1, hjk⟩
                simp [show j ≠ k + 1 + 1 by omega, show k + 1 + 1 - j ≠ k + 1 + 1 by omega]
          · rintro ⟨hlen, hsum, hx1, hy1, hrec⟩
            have hne : l ≠ [] := fun h ↦ by simp [h] at hlen
            obtain ⟨l₀, ab, rfl⟩ : ∃ l₀ ab, l = l₀ ++ [ab] :=
              ⟨l.dropLast, l.getLast hne, (List.dropLast_append_getLast hne).symm⟩
            have hlen₀ : l₀.length = k + 1 := by simp at hlen; omega
            have hfns := sqnListToFns_append (l := l₀) (ab := ab)
            rw [hfns, hlen₀] at hsum hx1 hy1 hrec
            have hl₀ : l₀ ∈ sqnExtendLists q (k + 1) := by
              rw [ih (by omega)]
              refine ⟨hlen₀, by simpa using hsum, by simpa using hx1, by simpa using hy1, ?_⟩
              intro i hi
              rcases Finset.mem_Icc.mp hi with ⟨hi2, hik⟩
              have h1 := hrec i (Finset.mem_Icc.mpr ⟨hi2, by omega⟩)
              simp only [show i ≠ k + 1 + 1 by omega, ↓reduceIte] at h1
              rw [h1]
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              rcases Finset.mem_Icc.mp hj with ⟨hj1, hji⟩
              simp [show j ≠ k + 1 + 1 by omega, show i - j ≠ k + 1 + 1 by omega]
            simp only [sqnExtendLists, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
            have hlast := hrec (k + 1 + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
            simp only [↓reduceIte, Nat.add_sub_cancel] at hlast
            have hlast' : ab.1 + ab.2 =
                ∑ j ∈ Finset.Icc 1 (k + 1),
                  (sqnListToFns l₀).1 j * (sqnListToFns l₀).2 (k + 1 + 1 - j) := by
              rw [hlast]
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              rcases Finset.mem_Icc.mp hj with ⟨hj1, hjk⟩
              simp [show j ≠ k + 1 + 1 by omega, show k + 1 + 1 - j ≠ k + 1 + 1 by omega]
            refine ⟨l₀, hl₀, ab.1, by omega, ?_⟩
            ext; simp [← hlast']

/-- Membership characterization for `sqnFeasibleLists q n`. -/
lemma mem_sqnFeasibleLists_iff {q n : ℕ} (hn : 3 ≤ n) {l : List (ℕ × ℕ)} :
    l ∈ sqnFeasibleLists q n ↔
      l.length = n - 1 ∧ IsSQNFeasible q n (sqnListToFns l).1 (sqnListToFns l).2 := by
  rw [sqnFeasibleLists, mem_sqnExtendLists_iff (by omega)]
  constructor
  · rintro ⟨hlen, h1, h2, h3, h4⟩
    refine ⟨hlen, h1, h2, h3, h4, fun i hi ↦ ?_⟩
    have hnot : ¬ (1 ≤ i ∧ i ≤ l.length) := fun ⟨h1', h2'⟩ ↦
      hi (Finset.mem_Icc.mpr ⟨h1', hlen ▸ h2'⟩)
    simp only [sqnListToFns, dite_eq_right hnot, and_self]
  · rintro ⟨hlen, h1, h2, h3, h4, _⟩
    exact ⟨hlen, h1, h2, h3, h4⟩

/-- Encode a pair of functions `(x, y)` on `1 .. n - 1` as a list of length `n - 1`. -/
def fnsToSQNList (n : ℕ) (x y : ℕ → ℕ) : List (ℕ × ℕ) :=
  (List.range (n - 1)).map fun j ↦ (x (j + 1), y (j + 1))

lemma length_fnsToSQNList (n : ℕ) (x y : ℕ → ℕ) :
    (fnsToSQNList n x y).length = n - 1 := by
  simp [fnsToSQNList]

/-- Round-trip property of `sqnListToFns ∘ fnsToSQNList` for zero-padded sequences. -/
lemma sqnListToFns_fnsToSQNList {n : ℕ} {x y : ℕ → ℕ}
    (hzero : ∀ i, i ∉ Finset.Icc 1 (n - 1) → x i = 0 ∧ y i = 0) :
    sqnListToFns (fnsToSQNList n x y) = (x, y) := by
  have hlen : (fnsToSQNList n x y).length = n - 1 := length_fnsToSQNList n x y
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · by_cases h : 1 ≤ i ∧ i ≤ (fnsToSQNList n x y).length
    · simp only [sqnListToFns, dite_eq_left h]
      simp [fnsToSQNList, show i - 1 + 1 = i by omega]
    · have hi : i ∉ Finset.Icc 1 (n - 1) := by simpa [hlen, Finset.mem_Icc] using h
      simp only [sqnListToFns, dite_eq_right h, (hzero i hi).1]
  · by_cases h : 1 ≤ i ∧ i ≤ (fnsToSQNList n x y).length
    · simp only [sqnListToFns, dite_eq_left h]
      simp [fnsToSQNList, show i - 1 + 1 = i by omega]
    · have hi : i ∉ Finset.Icc 1 (n - 1) := by simpa [hlen, Finset.mem_Icc] using h
      simp only [sqnListToFns, dite_eq_right h, (hzero i hi).2]

private lemma mem_sqnOptimalLists_iff {q n : ℕ} (hn : 3 ≤ n) {l : List (ℕ × ℕ)} :
    l ∈ sqnOptimalLists q n ↔
      l ∈ sqnFeasibleLists q n ∧ IsSQNOptimal q n (sqnListToFns l).1 (sqnListToFns l).2 := by
  simp only [sqnOptimalLists, Finset.mem_filter, decide_eq_true_eq, Finset.filter_eq_empty_iff,
    not_lt]
  constructor
  · rintro ⟨hl, hall⟩
    obtain ⟨_, hfeas⟩ := (mem_sqnFeasibleLists_iff hn).mp hl
    refine ⟨hl, hfeas, fun x' y' hfeas' ↦ ?_⟩
    have hl' : fnsToSQNList n x' y' ∈ sqnFeasibleLists q n := by
      rw [mem_sqnFeasibleLists_iff hn, sqnListToFns_fnsToSQNList hfeas'.2.2.2.2]
      exact ⟨by simp [fnsToSQNList], hfeas'⟩
    have hle := hall hl'
    rwa [sqnListToFns_fnsToSQNList hfeas'.2.2.2.2] at hle
  · rintro ⟨hl, _, hopt⟩
    refine ⟨hl, fun l' hl' ↦ ?_⟩
    obtain ⟨_, hfeas'⟩ := (mem_sqnFeasibleLists_iff hn).mp hl'
    exact hopt _ _ hfeas'

/-- Injectivity of `sqnListToFns` on lists of equal length. -/
lemma sqnListToFns_injective {l₁ l₂ : List (ℕ × ℕ)} (hlen : l₁.length = l₂.length)
    (heq : sqnListToFns l₁ = sqnListToFns l₂) : l₁ = l₂ := by
  refine List.ext_getElem hlen fun j hj₁ hj₂ ↦ ?_
  have hx := congrFun (congrArg Prod.fst heq) (j + 1)
  have hy := congrFun (congrArg Prod.snd heq) (j + 1)
  simp only [sqnListToFns, show 1 ≤ j + 1 ∧ j + 1 ≤ l₁.length by omega,
    show 1 ≤ j + 1 ∧ j + 1 ≤ l₂.length by omega, Nat.add_sub_cancel] at hx hy
  exact Prod.ext hx hy

private def revPartToFns {q : ℕ} (ps : List (Finset (List (Fin q)) × Finset (List (Fin q)))) :
    (ℕ → Finset (List (Fin q))) × (ℕ → Finset (List (Fin q))) :=
  (fun i ↦ if h : 1 ≤ i ∧ i ≤ ps.length then (ps[ps.length - i]'(by omega)).1 else ∅,
   fun i ↦ if h : 1 ≤ i ∧ i ≤ ps.length then (ps[ps.length - i]'(by omega)).2 else ∅)

private def realizeRevList (q : ℕ) :
    List (ℕ × ℕ) → Finset (List (Finset (List (Fin q)) × Finset (List (Fin q))))
  | [] => {[]}
  | (a, _) :: rest =>
      (realizeRevList q rest).biUnion fun ps ↦
        let LR := revPartToFns ps
        let amb := fimmelAmbient LR.1 LR.2 (rest.length + 1)
        (amb.powersetCard a).image fun Li ↦ (Li, amb \ Li) :: ps

private lemma revPartToFns_cons {q : ℕ} {pair : Finset (List (Fin q)) × Finset (List (Fin q))}
    {ps : List (Finset (List (Fin q)) × Finset (List (Fin q)))} :
    revPartToFns (pair :: ps) =
      (fun i ↦ if i = ps.length + 1 then pair.1 else (revPartToFns ps).1 i,
       fun i ↦ if i = ps.length + 1 then pair.2 else (revPartToFns ps).2 i) := by
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
  · by_cases hi : i = ps.length + 1
    · subst hi
      simp [revPartToFns]
    · by_cases hrange : 1 ≤ i ∧ i ≤ ps.length
      · have hrange' : 1 ≤ i ∧ i ≤ (pair :: ps).length := by simp; omega
        have hidx : (pair :: ps).length - i = ps.length - i + 1 := by simp; omega
        simp only [revPartToFns, hi, ↓reduceIte, dite_eq_left hrange, dite_eq_left hrange', hidx,
          List.getElem_cons_succ]
      · have hrange' : ¬ (1 ≤ i ∧ i ≤ (pair :: ps).length) := by simp; omega
        simp only [revPartToFns, hi, ↓reduceIte, dite_eq_right hrange, dite_eq_right hrange']

private lemma realizeRevList_spec {q : ℕ} :
    ∀ (l_rev : List (ℕ × ℕ)),
      l_rev.reverse ∈ sqnExtendLists q l_rev.length →
      (∀ ps ∈ realizeRevList q l_rev,
        ps.length = l_rev.length ∧
        let LR := revPartToFns ps
        let xy := sqnListToFns l_rev.reverse
        (∀ i ∈ Finset.Icc 1 l_rev.length,
          LR.1 i ∪ LR.2 i = fimmelAmbient LR.1 LR.2 i ∧
          Disjoint (LR.1 i) (LR.2 i) ∧
          (LR.1 i).card = xy.1 i ∧ (LR.2 i).card = xy.2 i)) ∧
      (∀ L R : ℕ → Finset (List (Fin q)),
        let xy := sqnListToFns l_rev.reverse
        (∀ i ∈ Finset.Icc 1 l_rev.length,
          L i ∪ R i = fimmelAmbient L R i ∧
          Disjoint (L i) (R i) ∧ (L i).card = xy.1 i ∧ (R i).card = xy.2 i) →
        ∃! ps ∈ realizeRevList q l_rev,
          ∀ i ∈ Finset.Icc 1 l_rev.length,
            (revPartToFns ps).1 i = L i ∧ (revPartToFns ps).2 i = R i) ∧
      (realizeRevList q l_rev).card =
        let xy := sqnListToFns l_rev.reverse
        if l_rev.length = 0 then 1
        else Nat.choose q (xy.1 1) *
          ∏ i ∈ Finset.Icc 2 l_rev.length,
            Nat.choose (∑ j ∈ Finset.Icc 1 (i - 1), xy.1 j * xy.2 (i - j)) (xy.1 i)
  | [], _ => by
      refine ⟨fun ps hps ↦ ?_, fun L R _ ↦ ?_, by simp [realizeRevList]⟩
      · simp only [realizeRevList, Finset.mem_singleton] at hps
        subst hps
        exact ⟨rfl, fun i hi ↦ by simp at hi⟩
      · refine ⟨[], ⟨by simp [realizeRevList], fun i hi ↦ by simp at hi⟩, fun ps ⟨hps, _⟩ ↦ ?_⟩
        simp only [realizeRevList, Finset.mem_singleton] at hps
        exact hps
  | (a, b) :: rest, hl => by
      have hfeas_full := (mem_sqnExtendLists_iff (by simp : 1 ≤ ((a, b) :: rest).length)).mp
        (by simpa only [List.length_reverse] using hl)
      simp only [List.reverse_cons] at hfeas_full
      have hl_rest : rest.reverse ∈ sqnExtendLists q rest.length := by
        cases rest with
        | nil => simp [sqnExtendLists]
        | cons r0 rs0 =>
            rw [mem_sqnExtendLists_iff (by simp)]
            refine ⟨by simp, ?_, ?_, ?_, ?_⟩
            · have h1 := hfeas_full.2.1
              rw [sqnListToFns_append] at h1
              simpa using h1
            · have h1 := hfeas_full.2.2.1
              rw [sqnListToFns_append] at h1
              simpa using h1
            · have h1 := hfeas_full.2.2.2.1
              rw [sqnListToFns_append] at h1
              simpa using h1
            · intro i hi
              rcases Finset.mem_Icc.mp hi with ⟨hi2, hir⟩
              have h1 := hfeas_full.2.2.2.2 i (Finset.mem_Icc.mpr ⟨hi2, by simp at hir ⊢; omega⟩)
              rw [sqnListToFns_append] at h1
              have hine : i ≠ (r0 :: rs0).reverse.length + 1 := by simp at hir ⊢; omega
              simp only [hine, ↓reduceIte] at h1
              rw [h1]
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              rcases Finset.mem_Icc.mp hj with ⟨hj1, hji⟩
              have hjne : j ≠ (r0 :: rs0).reverse.length + 1 := by simp at hir ⊢; omega
              have hijne : i - j ≠ (r0 :: rs0).reverse.length + 1 := by simp at hir ⊢; omega
              simp only [hjne, hijne, ↓reduceIte]
      obtain ⟨ih_mem, ih_uniq, ih_card⟩ := realizeRevList_spec rest hl_rest
      have hamb_card_lemma : ∀ ps ∈ realizeRevList q rest,
          (fimmelAmbient (revPartToFns ps).1 (revPartToFns ps).2
            (rest.length + 1)).card = a + b := by
        intro ps hps
        obtain ⟨hps_len, hps_sp⟩ := ih_mem ps hps
        cases rest with
        | nil =>
            simp only [List.length_nil, Nat.zero_add, fimmelAmbient, ↓reduceIte,
              List.card_wordsOfLength, pow_one, Fintype.card_fin]
            have h1 := hfeas_full.2.1
            simp only [List.reverse_nil, List.nil_append, sqnListToFns, List.length_singleton,
              le_rfl, and_self, ↓reduceDIte, Nat.sub_self, List.getElem_cons_zero] at h1
            exact h1.symm
        | cons r0 rs0 =>
            have hamb := card_fimmelAmbient_of_lt (L := (revPartToFns ps).1)
              (R := (revPartToFns ps).2) (i := (r0 :: rs0).length + 1) (by simp)
              ⟨by simpa [fimmelAmbient] using (hps_sp 1 (Finset.mem_Icc.mpr ⟨le_rfl, by simp⟩)).1,
               (hps_sp 1 (Finset.mem_Icc.mpr ⟨le_rfl, by simp⟩)).2.1,
               Finset.card_pos.mp ((hps_sp 1 (Finset.mem_Icc.mpr ⟨le_rfl, by simp⟩)).2.2.1 ▸
                 by have := hfeas_full.2.2.1; rw [sqnListToFns_append] at this; simpa using this),
               Finset.card_pos.mp ((hps_sp 1 (Finset.mem_Icc.mpr ⟨le_rfl, by simp⟩)).2.2.2 ▸
                 by have := hfeas_full.2.2.2.1; rw [sqnListToFns_append] at this; simpa using this)⟩
              (fun k hk ↦ by
                rcases Finset.mem_Icc.mp hk with ⟨hk2, hkr⟩
                have hk_sp := hps_sp k (Finset.mem_Icc.mpr ⟨by omega, by simp at hkr ⊢; omega⟩)
                refine ⟨?_, hk_sp.2.1⟩
                simpa [fimmelAmbient, show k ≠ 1 by omega] using hk_sp.1)
            rw [hamb]
            have hlast := hfeas_full.2.2.2.2 ((r0 :: rs0).length + 1)
              (Finset.mem_Icc.mpr ⟨by simp, by simp⟩)
            rw [sqnListToFns_append] at hlast
            simp only [List.length_reverse, List.length_cons, ↓reduceIte,
              Nat.add_sub_cancel] at hlast
            rw [hlast]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rcases Finset.mem_Icc.mp hj with ⟨hj1, hjr⟩
            have hj_sp := hps_sp j (Finset.mem_Icc.mpr ⟨hj1, hjr⟩)
            simp only [List.length_cons] at hjr hj_sp ⊢
            have hkj_sp := hps_sp (rs0.length + 1 + 1 - j)
              (Finset.mem_Icc.mpr ⟨by omega, by simp only [List.length_cons]; omega⟩)
            have hj_ne : j ≠ rs0.length + 1 + 1 := by omega
            have hkj_ne : rs0.length + 1 + 1 - j ≠ rs0.length + 1 + 1 := by omega
            rw [ite_eq_right hj_ne, ite_eq_right hkj_ne, hj_sp.2.2.1, hkj_sp.2.2.2]
      refine ⟨?_, ?_, ?_⟩
      · intro ps' hps'
        simp only [realizeRevList, Finset.mem_biUnion, Finset.mem_image,
          Finset.mem_powersetCard] at hps'
        rcases hps' with ⟨ps, hps, Li, ⟨hLi_sub, hLi_card⟩, rfl⟩
        obtain ⟨hps_len, hps_sp⟩ := ih_mem ps hps
        have hamb_card := hamb_card_lemma ps hps
        set amb := fimmelAmbient (revPartToFns ps).1 (revPartToFns ps).2 (rest.length + 1)
        refine ⟨by simp [hps_len], fun i hi ↦ ?_⟩
        rcases Finset.mem_Icc.mp hi with ⟨hi1, hil⟩
        simp only [List.length_cons] at hil
        rw [revPartToFns_cons, hps_len]
        simp only [List.reverse_cons, sqnListToFns_append, List.length_reverse]
        rcases lt_or_eq_of_le hil with hilt | rfl
        · have hi_sp := hps_sp i (Finset.mem_Icc.mpr ⟨hi1, by omega⟩)
          simp only [show i ≠ rest.length + 1 by omega, ↓reduceIte]
          have hamb_eq : fimmelAmbient
              (fun k ↦ if k = rest.length + 1 then Li else (revPartToFns ps).1 k)
              (fun k ↦ if k = rest.length + 1 then amb \ Li else (revPartToFns ps).2 k) i =
              fimmelAmbient (revPartToFns ps).1 (revPartToFns ps).2 i := by
            simp only [fimmelAmbient]
            split_ifs with hi1'
            · rfl
            · refine Finset.biUnion_congr rfl fun j hj ↦ ?_
              rcases Finset.mem_Icc.mp hj with ⟨hj1, hji⟩
              simp [show j ≠ rest.length + 1 by omega, show i - j ≠ rest.length + 1 by omega]
          rw [hamb_eq]
          exact hi_sp
        · simp only [↓reduceIte]
          have hamb_eq : fimmelAmbient
              (fun k ↦ if k = rest.length + 1 then Li else (revPartToFns ps).1 k)
              (fun k ↦ if k = rest.length + 1 then amb \ Li else (revPartToFns ps).2 k)
              (rest.length + 1) = amb := by
            by_cases hlen0 : rest.length = 0
            · simp [amb, fimmelAmbient, hlen0]
            · dsimp only [amb]
              simp only [fimmelAmbient, eq_false (by omega : rest.length + 1 ≠ 1), ↓reduceIte,
                Nat.add_sub_cancel]
              refine Finset.biUnion_congr rfl fun j hj ↦ ?_
              rcases Finset.mem_Icc.mp hj with ⟨hj1, hjr⟩
              simp [show j ≠ rest.length + 1 by omega,
                show rest.length + 1 - j ≠ rest.length + 1 by omega]
          rw [hamb_eq]
          refine ⟨Finset.union_sdiff_of_subset hLi_sub, Finset.disjoint_sdiff, hLi_card, ?_⟩
          rw [Finset.card_sdiff_of_subset hLi_sub, hamb_card, hLi_card]
          exact Nat.add_sub_cancel_left a b
      · intro L R xy hall
        have hall_rest : ∀ i ∈ Finset.Icc 1 rest.length,
            L i ∪ R i = fimmelAmbient L R i ∧ Disjoint (L i) (R i) ∧
            (L i).card = (sqnListToFns rest.reverse).1 i ∧
            (R i).card = (sqnListToFns rest.reverse).2 i := by
          intro i hi
          rcases Finset.mem_Icc.mp hi with ⟨hi1, hir⟩
          have h1 := hall i (Finset.mem_Icc.mpr ⟨hi1, by simp only [List.length_cons]; omega⟩)
          dsimp only [xy] at h1
          rw [List.reverse_cons, sqnListToFns_append] at h1
          simp only [List.length_reverse, show i ≠ rest.length + 1 by omega, ↓reduceIte] at h1
          exact h1
        obtain ⟨ps, ⟨hps_mem, hps_eq⟩, hps_uniq⟩ := ih_uniq L R hall_rest
        have hps_len := (ih_mem ps hps_mem).1
        have htop := hall (rest.length + 1)
          (Finset.mem_Icc.mpr ⟨by omega, by simp only [List.length_cons]; omega⟩)
        dsimp only [xy] at htop
        rw [List.reverse_cons, sqnListToFns_append] at htop
        simp only [List.length_reverse, ↓reduceIte] at htop
        have hamb_eq : fimmelAmbient L R (rest.length + 1) =
            fimmelAmbient (revPartToFns ps).1 (revPartToFns ps).2 (rest.length + 1) := by
          simp only [fimmelAmbient]
          split_ifs with h1
          · rfl
          · refine Finset.biUnion_congr rfl fun j hj ↦ ?_
            rcases Finset.mem_Icc.mp hj with ⟨hj1, hjr⟩
            have hjc := hps_eq j (Finset.mem_Icc.mpr ⟨hj1, hjr⟩)
            have hijc := hps_eq (rest.length + 1 - j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
            rw [hjc.1, hijc.2]
        have hL_sub : L (rest.length + 1) ⊆
            fimmelAmbient (revPartToFns ps).1 (revPartToFns ps).2 (rest.length + 1) := by
          rw [← hamb_eq, ← htop.1]
          exact Finset.subset_union_left
        have hR_eq : R (rest.length + 1) =
            fimmelAmbient (revPartToFns ps).1 (revPartToFns ps).2 (rest.length + 1) \
              L (rest.length + 1) := by
          rw [← hamb_eq, ← htop.1, Finset.union_sdiff_cancel_left htop.2.1]
        refine ⟨(L (rest.length + 1), R (rest.length + 1)) :: ps, ⟨?_, ?_⟩, ?_⟩
        · simp only [realizeRevList, Finset.mem_biUnion, Finset.mem_image,
            Finset.mem_powersetCard]
          exact ⟨ps, hps_mem, L (rest.length + 1), ⟨hL_sub, htop.2.2.1⟩, by rw [← hR_eq]⟩
        · intro i hi
          rcases Finset.mem_Icc.mp hi with ⟨hi1, hil⟩
          simp only [List.length_cons] at hil
          rw [revPartToFns_cons, hps_len]
          rcases lt_or_eq_of_le hil with hilt | rfl
          · simp only [show i ≠ rest.length + 1 by omega, ↓reduceIte]
            exact hps_eq i (Finset.mem_Icc.mpr ⟨hi1, by omega⟩)
          · simp
        · intro ps' ⟨hps'_mem, hps'_eq⟩
          simp only [realizeRevList, Finset.mem_biUnion, Finset.mem_image,
            Finset.mem_powersetCard] at hps'_mem
          rcases hps'_mem with ⟨ps₀, hps₀_mem, Li, ⟨hLi_sub', hLi_card'⟩, rfl⟩
          have hps₀_len := (ih_mem ps₀ hps₀_mem).1
          have hps₀_eq : ps₀ = ps := hps_uniq ps₀ ⟨hps₀_mem, fun i hi ↦ by
            rcases Finset.mem_Icc.mp hi with ⟨hi1, hir⟩
            have h1 := hps'_eq i (Finset.mem_Icc.mpr ⟨hi1, by simp; omega⟩)
            rw [revPartToFns_cons, hps₀_len] at h1
            simpa [show i ≠ rest.length + 1 by omega] using h1⟩
          subst hps₀_eq
          have htop' := hps'_eq (rest.length + 1) (Finset.mem_Icc.mpr ⟨by omega, by simp⟩)
          rw [revPartToFns_cons, hps₀_len] at htop'
          simp only [↓reduceIte] at htop'
          rw [htop'.1, ← hR_eq]
      · simp only [realizeRevList]
        rw [Finset.card_biUnion]
        · have hsum_card : ∑ ps ∈ realizeRevList q rest,
              ((fimmelAmbient (revPartToFns ps).1 (revPartToFns ps).2
                (rest.length + 1)).powersetCard a |>.image fun Li ↦
                (Li, fimmelAmbient (revPartToFns ps).1 (revPartToFns ps).2
                  (rest.length + 1) \ Li) :: ps).card =
              ∑ _ps ∈ realizeRevList q rest, Nat.choose (a + b) a := by
            refine Finset.sum_congr rfl fun ps hps ↦ ?_
            rw [Finset.card_image_of_injective _
                  (fun L₁ L₂ h ↦ (Prod.mk.inj (List.cons.inj h).1).1),
              Finset.card_powersetCard, hamb_card_lemma ps hps]
          rw [hsum_card, Finset.sum_const, Nat.nsmul_eq_mul, ih_card]
          cases rest with
          | nil =>
              have h1 := hfeas_full.2.1
              simp only [List.reverse_nil, List.nil_append, sqnListToFns, List.length_singleton,
                le_rfl, and_self, ↓reduceDIte, Nat.sub_self, List.getElem_cons_zero] at h1
              simp [Finset.Icc_eq_empty_of_lt, sqnListToFns, h1]
          | cons r0 rs0 =>
              simp only [List.length_cons, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                ↓reduceIte, List.reverse_cons]
              have hIcc : Finset.Icc 2 (rs0.length + 1 + 1) =
                  insert (rs0.length + 1 + 1) (Finset.Icc 2 (rs0.length + 1)) := by
                ext x
                simp only [Finset.mem_Icc, Finset.mem_insert]
                omega
              have hprod : ∏ i ∈ Finset.Icc 2 (rs0.length + 1 + 1),
                  Nat.choose (∑ j ∈ Finset.Icc 1 (i - 1),
                    (sqnListToFns ((r0 :: rs0).reverse ++ [(a, b)])).1 j *
                    (sqnListToFns ((r0 :: rs0).reverse ++ [(a, b)])).2 (i - j))
                    ((sqnListToFns ((r0 :: rs0).reverse ++ [(a, b)])).1 i) =
                  (∏ i ∈ Finset.Icc 2 (rs0.length + 1),
                    Nat.choose (∑ j ∈ Finset.Icc 1 (i - 1),
                      (sqnListToFns (r0 :: rs0).reverse).1 j *
                      (sqnListToFns (r0 :: rs0).reverse).2 (i - j))
                      ((sqnListToFns (r0 :: rs0).reverse).1 i)) *
                  Nat.choose (a + b) a := by
                rw [hIcc, Finset.prod_insert (by simp), Nat.mul_comm]
                congr 1
                · refine Finset.prod_congr rfl fun i hi ↦ ?_
                  rcases Finset.mem_Icc.mp hi with ⟨hi2, hir⟩
                  rw [sqnListToFns_append]
                  simp only [List.length_reverse, List.length_cons,
                    show i ≠ rs0.length + 1 + 1 by omega, ↓reduceIte]
                  congr 1
                  refine Finset.sum_congr rfl fun j hj ↦ ?_
                  rcases Finset.mem_Icc.mp hj with ⟨hj1, hji⟩
                  simp [show j ≠ rs0.length + 1 + 1 by omega,
                    show i - j ≠ rs0.length + 1 + 1 by omega]
                · rw [sqnListToFns_append]
                  simp only [List.length_reverse, List.length_cons, ↓reduceIte,
                    Nat.add_sub_cancel]
                  have hlast := hfeas_full.2.2.2.2 (rs0.length + 1 + 1)
                    (Finset.mem_Icc.mpr ⟨by omega, by simp⟩)
                  rw [sqnListToFns_append] at hlast
                  simp only [List.length_reverse, List.length_cons, ↓reduceIte,
                    Nat.add_sub_cancel] at hlast
                  rw [hlast]
              simp only [List.reverse_cons] at hprod ⊢
              rw [hprod, sqnListToFns_append (l := rs0.reverse ++ [r0]) (ab := (a, b))]
              simp only [List.length_append, List.length_reverse, List.length_singleton]
              rw [ite_eq_right (by omega : 1 ≠ rs0.length + 1 + 1)]
              exact Nat.mul_assoc _ _ _
        · intro ps₁ hps₁ ps₂ hps₂ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro _ hm₁ hm₂
          rcases Finset.mem_image.mp hm₁ with ⟨L₁, _, rfl⟩
          rcases Finset.mem_image.mp hm₂ with ⟨L₂, _, heq⟩
          exact hne (List.cons.inj heq).2.symm

/-- Proposition 8 (`\label{proposition:nqn}`, `lines 574–586`): when `q > 2`, `n` is odd, or no
pair of optimal solutions swaps singleton `0` and `1` at `n / 2`, `N(q, n)` equals the sum of
binomial products over all optimal solutions `(x, y)` of `SQN(q, n)`. -/
theorem numMaximumNonOverlappingCodes_eq_sum_sqnOptimal {q n : ℕ} (hq : 2 ≤ q) (hn : 3 ≤ n)
    (hcond : 3 ≤ q ∨ Odd n ∨
      ∀ x y x' y', IsSQNOptimal q n x y → IsSQNOptimal q n x' y' →
        (∀ i ∈ Finset.Icc 1 (n - 1), 2 * i < n → x i = x' i) →
        ¬ (x (n / 2) = 0 ∧ y' (n / 2) = 0 ∧ x' (n / 2) = 1 ∧ y (n / 2) = 1)) :
    numMaximumNonOverlappingCodes q n =
      ∑ l ∈ sqnOptimalLists q n, sqnSolutionWeight q n (sqnListToFns l).1 (sqnListToFns l).2 := by
  let maxCodes := (nonOverlappingCodes q n).filter (IsMaximumNonOverlappingCode n)
  let totalPairs : Finset (List (ℕ × ℕ) × List (Finset (List (Fin q)) × Finset (List (Fin q)))) :=
    (sqnOptimalLists q n).biUnion fun l ↦ (realizeRevList q l.reverse).image fun ps ↦ (l, ps)
  have hcard_total : totalPairs.card =
      ∑ l ∈ sqnOptimalLists q n, sqnSolutionWeight q n (sqnListToFns l).1 (sqnListToFns l).2 := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
      obtain ⟨hl_feas, _⟩ := (mem_sqnOptimalLists_iff hn).mp hl
      obtain ⟨hlen, _⟩ := (mem_sqnFeasibleLists_iff hn).mp hl_feas
      dsimp only [sqnFeasibleLists] at hl_feas
      have hl_ext : l.reverse.reverse ∈ sqnExtendLists q l.reverse.length := by
        simpa [hlen] using hl_feas
      obtain ⟨_, _, hcard⟩ := realizeRevList_spec (q := q) l.reverse hl_ext
      rw [hcard]
      simp only [List.length_reverse, hlen, show n - 1 ≠ 0 by omega, ↓reduceIte,
        List.reverse_reverse, sqnSolutionWeight]
    · intro l₁ _ l₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro _ hm₁ hm₂
      rcases Finset.mem_image.mp hm₁ with ⟨ps₁, _, rfl⟩
      rcases Finset.mem_image.mp hm₂ with ⟨ps₂, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  rw [numMaximumNonOverlappingCodes_def, ← hcard_total]
  refine (Finset.card_bij (s := totalPairs) (t := maxCodes)
    (fun p _ ↦ fimmelCode n (revPartToFns p.snd).1 (revPartToFns p.snd).2) ?_ ?_ ?_).symm
  · intro p hp
    change p ∈ (sqnOptimalLists q n).biUnion _ at hp
    rcases Finset.mem_biUnion.mp hp with ⟨l, hl_opt_mem, hp_img⟩
    rcases Finset.mem_image.mp hp_img with ⟨ps, hps, rfl⟩
    obtain ⟨hl_feas, hl_opt⟩ := (mem_sqnOptimalLists_iff hn).mp hl_opt_mem
    obtain ⟨hlen, _⟩ := (mem_sqnFeasibleLists_iff hn).mp hl_feas
    dsimp only [sqnFeasibleLists] at hl_feas
    have hl_ext : l.reverse.reverse ∈ sqnExtendLists q l.reverse.length := by
      simpa [hlen] using hl_feas
    obtain ⟨_, hps_sp⟩ := (realizeRevList_spec (q := q) l.reverse hl_ext).1 ps hps
    simp only [List.length_reverse, hlen, List.reverse_reverse] at hps_sp
    have h1_sp := hps_sp 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    have hmax := isMaximumNonOverlappingCode_of_isSQNOptimal (Fintype.card_fin q) hn hl_opt
      ⟨by simpa [fimmelAmbient] using h1_sp.1, h1_sp.2.1, h1_sp.2.2.1⟩
      (fun i hi ↦ by
        rcases Finset.mem_Icc.mp hi with ⟨hi2, hin⟩
        have hi_sp := hps_sp i (Finset.mem_Icc.mpr ⟨by omega, hin⟩)
        exact ⟨by simpa [fimmelAmbient, show i ≠ 1 by omega] using hi_sp.1,
          hi_sp.2.1, hi_sp.2.2.1⟩)
    exact Finset.mem_filter.mpr ⟨mem_nonOverlappingCodes_iff.mpr hmax.1, hmax⟩
  · intro p₁ hp₁ p₂ hp₂ hcode_eq
    change p₁ ∈ (sqnOptimalLists q n).biUnion _ at hp₁
    change p₂ ∈ (sqnOptimalLists q n).biUnion _ at hp₂
    rcases Finset.mem_biUnion.mp hp₁ with ⟨l₁, hl₁_opt_mem, hp₁_img⟩
    rcases Finset.mem_image.mp hp₁_img with ⟨ps₁, hps₁, rfl⟩
    rcases Finset.mem_biUnion.mp hp₂ with ⟨l₂, hl₂_opt_mem, hp₂_img⟩
    rcases Finset.mem_image.mp hp₂_img with ⟨ps₂, hps₂, rfl⟩
    obtain ⟨hl₁_feas, hl₁_opt⟩ := (mem_sqnOptimalLists_iff hn).mp hl₁_opt_mem
    obtain ⟨hl₂_feas, hl₂_opt⟩ := (mem_sqnOptimalLists_iff hn).mp hl₂_opt_mem
    obtain ⟨hlen₁, _⟩ := (mem_sqnFeasibleLists_iff hn).mp hl₁_feas
    obtain ⟨hlen₂, _⟩ := (mem_sqnFeasibleLists_iff hn).mp hl₂_feas
    dsimp only [sqnFeasibleLists] at hl₁_feas hl₂_feas
    have hl₁_ext : l₁.reverse.reverse ∈ sqnExtendLists q l₁.reverse.length := by
      simpa [hlen₁] using hl₁_feas
    have hl₂_ext : l₂.reverse.reverse ∈ sqnExtendLists q l₂.reverse.length := by
      simpa [hlen₂] using hl₂_feas
    obtain ⟨hps₁_len, hps₁_sp⟩ := (realizeRevList_spec (q := q) l₁.reverse hl₁_ext).1 ps₁ hps₁
    obtain ⟨hps₂_len, hps₂_sp⟩ := (realizeRevList_spec (q := q) l₂.reverse hl₂_ext).1 ps₂ hps₂
    simp only [List.length_reverse, hlen₁, List.reverse_reverse] at hps₁_sp hps₁_len
    simp only [List.length_reverse, hlen₂, List.reverse_reverse] at hps₂_sp hps₂_len
    have hLR₁ : IsFimmelPartitionSeq n (revPartToFns ps₁).1 (revPartToFns ps₁).2 := by
      have h1 := hps₁_sp 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
      refine ⟨hn, ⟨by simpa [fimmelAmbient] using h1.1, h1.2.1,
        Finset.card_pos.mp (h1.2.2.1 ▸ hl₁_opt.1.2.1),
        Finset.card_pos.mp (h1.2.2.2 ▸ hl₁_opt.1.2.2.1)⟩,
        fun i hi ↦ ?_⟩
      rcases Finset.mem_Icc.mp hi with ⟨hi2, hin⟩
      have hisp := hps₁_sp i (Finset.mem_Icc.mpr ⟨by omega, hin⟩)
      exact ⟨by simpa [fimmelAmbient, show i ≠ 1 by omega] using hisp.1, hisp.2.1⟩
    have hLR₂ : IsFimmelPartitionSeq n (revPartToFns ps₂).1 (revPartToFns ps₂).2 := by
      have h1 := hps₂_sp 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
      refine ⟨hn, ⟨by simpa [fimmelAmbient] using h1.1, h1.2.1,
        Finset.card_pos.mp (h1.2.2.1 ▸ hl₂_opt.1.2.1),
        Finset.card_pos.mp (h1.2.2.2 ▸ hl₂_opt.1.2.2.1)⟩,
        fun i hi ↦ ?_⟩
      rcases Finset.mem_Icc.mp hi with ⟨hi2, hin⟩
      have hisp := hps₂_sp i (Finset.mem_Icc.mpr ⟨by omega, hin⟩)
      exact ⟨by simpa [fimmelAmbient, show i ≠ 1 by omega] using hisp.1, hisp.2.1⟩
    have hmax₁ := isMaximumNonOverlappingCode_of_isSQNOptimal (Fintype.card_fin q) hn hl₁_opt
      ⟨by simpa [fimmelAmbient] using (hps₁_sp 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).1,
       (hps₁_sp 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).2.1,
       (hps₁_sp 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).2.2.1⟩
      (fun i hi ↦ by
        rcases Finset.mem_Icc.mp hi with ⟨hi2, hin⟩
        have hisp := hps₁_sp i (Finset.mem_Icc.mpr ⟨by omega, hin⟩)
        exact ⟨by simpa [fimmelAmbient, show i ≠ 1 by omega] using hisp.1,
          hisp.2.1, hisp.2.2.1⟩)
    rcases fimmelPartitionSeq_eq_of_fimmelCode_eq hLR₁ hLR₂ hmax₁.isMaximal hcode_eq with
      ⟨hlt, hrest, -⟩
    have hall_eq : ∀ i ∈ Finset.Icc 1 (n - 1),
        (revPartToFns ps₁).1 i = (revPartToFns ps₂).1 i ∧
        (revPartToFns ps₁).2 i = (revPartToFns ps₂).2 i := by
      rcases hrest with hge | ⟨hq2, heven, hLRm, hL'0, hR0, hcard⟩ |
        ⟨hq2, heven, hL0, hR'0, hL'R, hcard⟩
      · intro i hi
        rcases lt_or_ge (2 * i) n with h1 | h2
        · exact hlt i hi h1
        · exact hge i hi h2
      · exfalso
        rcases hcond with hq3 | hodd | hnomid
        · simp at hq2; omega
        · exact Nat.not_even_iff_odd.mpr hodd heven
        · obtain ⟨m, rfl⟩ := heven
          have hm_div : (m + m) / 2 = m := by omega
          have hm_mem : m ∈ Finset.Icc 1 (m + m - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          rw [hm_div] at hLRm hL'0 hR0 hcard
          have hm_sp1 := hps₁_sp m hm_mem
          have hm_sp2 := hps₂_sp m hm_mem
          have hR'card : ((revPartToFns ps₂).2 m).card = 1 := by rw [← hLRm, hcard]
          have h_x : (sqnListToFns l₂).1 m = 0 := by
            rw [← hm_sp2.2.2.1, hL'0, Finset.card_empty]
          have h_y' : (sqnListToFns l₁).2 m = 0 := by
            rw [← hm_sp1.2.2.2, hR0, Finset.card_empty]
          have h_x' : (sqnListToFns l₁).1 m = 1 := by
            rw [← hm_sp1.2.2.1, hcard]
          have h_y : (sqnListToFns l₂).2 m = 1 := by
            rw [← hm_sp2.2.2.2, hR'card]
          exact hnomid _ _ _ _ hl₂_opt hl₁_opt
            (fun i hi hlt' ↦ by
              rw [← (hps₂_sp i hi).2.2.1, ← (hps₁_sp i hi).2.2.1, (hlt i hi hlt').1])
            (by rw [hm_div]; exact ⟨h_x, h_y', h_x', h_y⟩)
      · exfalso
        rcases hcond with hq3 | hodd | hnomid
        · simp at hq2; omega
        · exact Nat.not_even_iff_odd.mpr hodd heven
        · obtain ⟨m, rfl⟩ := heven
          have hm_div : (m + m) / 2 = m := by omega
          have hm_mem : m ∈ Finset.Icc 1 (m + m - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          rw [hm_div] at hL0 hR'0 hL'R hcard
          have hm_sp1 := hps₁_sp m hm_mem
          have hm_sp2 := hps₂_sp m hm_mem
          have hL'card : ((revPartToFns ps₂).1 m).card = 1 := by rw [hL'R, hcard]
          have h_x : (sqnListToFns l₁).1 m = 0 := by
            rw [← hm_sp1.2.2.1, hL0, Finset.card_empty]
          have h_y' : (sqnListToFns l₂).2 m = 0 := by
            rw [← hm_sp2.2.2.2, hR'0, Finset.card_empty]
          have h_x' : (sqnListToFns l₂).1 m = 1 := by
            rw [← hm_sp2.2.2.1, hL'card]
          have h_y : (sqnListToFns l₁).2 m = 1 := by
            rw [← hm_sp1.2.2.2, hcard]
          exact hnomid _ _ _ _ hl₁_opt hl₂_opt
            (fun i hi hlt' ↦ by
              rw [← (hps₁_sp i hi).2.2.1, ← (hps₂_sp i hi).2.2.1, (hlt i hi hlt').1])
            (by rw [hm_div]; exact ⟨h_x, h_y', h_x', h_y⟩)
    have hl_eq : l₁ = l₂ := by
      refine sqnListToFns_injective (hlen₁.trans hlen₂.symm) ?_
      refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
      · by_cases hi : i ∈ Finset.Icc 1 (n - 1)
        · rw [← (hps₁_sp i hi).2.2.1, ← (hps₂_sp i hi).2.2.1, (hall_eq i hi).1]
        · rw [(hl₁_opt.1.2.2.2.2 i hi).1, (hl₂_opt.1.2.2.2.2 i hi).1]
      · by_cases hi : i ∈ Finset.Icc 1 (n - 1)
        · rw [← (hps₁_sp i hi).2.2.2, ← (hps₂_sp i hi).2.2.2, (hall_eq i hi).2]
        · rw [(hl₁_opt.1.2.2.2.2 i hi).2, (hl₂_opt.1.2.2.2.2 i hi).2]
    subst hl_eq
    have hps_eq : ps₁ = ps₂ := by
      refine List.ext_getElem (hps₁_len.trans hps₂_len.symm) fun j hj₁ hj₂ ↦ ?_
      have hi : n - 1 - j ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have h1 := hall_eq (n - 1 - j) hi
      simp only [revPartToFns, hps₁_len, hps₂_len,
        show 1 ≤ n - 1 - j ∧ n - 1 - j ≤ n - 1 by omega,
        show n - 1 - (n - 1 - j) = j by omega] at h1
      exact Prod.ext h1.1 h1.2
    exact Prod.ext rfl hps_eq
  · intro C hC
    dsimp only [maxCodes] at hC
    rcases Finset.mem_filter.mp hC with ⟨hCno, hCmax⟩
    obtain ⟨L, R, hLR, rfl⟩ :=
      IsMaximalNonOverlappingCode.inFimmelClass hn (by simpa using hq) hCmax.isMaximal
    obtain ⟨hfeas, hobj⟩ := isSQNFeasible_card_of_isFimmelPartitionSeq (Fintype.card_fin q) hLR
    set x := fun i ↦ if i ∈ Finset.Icc 1 (n - 1) then (L i).card else 0
    set y := fun i ↦ if i ∈ Finset.Icc 1 (n - 1) then (R i).card else 0
    have hopt : IsSQNOptimal q n x y := by
      refine ⟨hfeas, fun x' y' hfeas' ↦ ?_⟩
      rw [hobj]
      obtain ⟨_, x0, y0, hopt0, hS_eq⟩ := maxNonOverlappingSize_eq_sqnOpt hq hn
      have hcard_eq := (isMaximumNonOverlappingCode_iff_card_eq hCmax.1).mp hCmax
      rw [hcard_eq, hS_eq]
      exact hopt0.2 x' y' hfeas'
    let l := fnsToSQNList n x y
    have hfns_l : sqnListToFns l = (x, y) := sqnListToFns_fnsToSQNList hfeas.2.2.2.2
    have hl_len : l.length = n - 1 := by simp [l, fnsToSQNList]
    have hl_feas : l ∈ sqnFeasibleLists q n := by
      rw [mem_sqnFeasibleLists_iff hn, hfns_l]
      exact ⟨hl_len, hfeas⟩
    have hl_opt : l ∈ sqnOptimalLists q n :=
      (mem_sqnOptimalLists_iff hn).mpr ⟨hl_feas, by rw [hfns_l]; exact hopt⟩
    dsimp only [sqnFeasibleLists] at hl_feas
    have hl_ext : l.reverse.reverse ∈ sqnExtendLists q l.reverse.length := by
      simpa [hl_len] using hl_feas
    obtain ⟨ps, ⟨hps_mem, hps_eq⟩, _⟩ :=
      (realizeRevList_spec (q := q) l.reverse hl_ext).2.1 L R (fun i hi ↦ by
        rw [List.length_reverse, hl_len] at hi
        rw [List.reverse_reverse, hfns_l]
        rcases Finset.mem_Icc.mp hi with ⟨hi1, hin⟩
        rcases eq_or_lt_of_le hi1 with rfl | hi2
        · refine ⟨?_, hLR.2.1.2.1, ?_, ?_⟩
          · simpa [fimmelAmbient] using hLR.2.1.1
          · simp only [x, hi, ↓reduceIte]
          · simp only [y, hi, ↓reduceIte]
        · refine ⟨?_, (hLR.2.2 i (Finset.mem_Icc.mpr ⟨hi2, hin⟩)).2, ?_, ?_⟩
          · simpa [fimmelAmbient, show i ≠ 1 by omega] using
              (hLR.2.2 i (Finset.mem_Icc.mpr ⟨hi2, hin⟩)).1
          · simp only [x, hi, ↓reduceIte]
          · simp only [y, hi, ↓reduceIte])
    refine ⟨(l, ps), ?_, ?_⟩
    · dsimp only [totalPairs]
      exact Finset.mem_biUnion.mpr ⟨l, hl_opt, Finset.mem_image.mpr ⟨ps, hps_mem, rfl⟩⟩
    · simp only [List.length_reverse, hl_len] at hps_eq
      rw [fimmelCode_def, fimmelCode_def]
      refine Finset.biUnion_congr rfl fun i hi ↦ ?_
      rcases Finset.mem_Icc.mp hi with ⟨hi1, hin⟩
      rw [(hps_eq i hi).1, (hps_eq (n - i) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2]

end CountingOptimalCodes

section SQNSymmetries

private lemma sum_Icc_reflect_mul (m : ℕ) (f g : ℕ → ℕ) :
    ∑ j ∈ Finset.Icc 1 m, f j * g (m + 1 - j) =
      ∑ j ∈ Finset.Icc 1 m, g j * f (m + 1 - j) := by
  refine Finset.sum_bij (fun j _ ↦ m + 1 - j)
    (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_) (fun j hj ↦ ?_) (fun j hj ↦ ?_)
  · rcases Finset.mem_Icc.mp hj with ⟨hj1, hjm⟩
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · rcases Finset.mem_Icc.mp hj₁ with ⟨_, hjm₁⟩
    rcases Finset.mem_Icc.mp hj₂ with ⟨_, hjm₂⟩
    omega
  · rcases Finset.mem_Icc.mp hj with ⟨hj1, hjm⟩
    exact ⟨m + 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · rcases Finset.mem_Icc.mp hj with ⟨hj1, hjm⟩
    rw [Nat.mul_comm, show m + 1 - (m + 1 - j) = j by omega]

/-- `(x, y)` is feasible for `SQN(q, n)` if and only if `(y, x)` is feasible. -/
lemma isSQNFeasible_swap_iff {q n : ℕ} {x y : ℕ → ℕ} :
    IsSQNFeasible q n x y ↔ IsSQNFeasible q n y x := by
  suffices h : ∀ a b : ℕ → ℕ, IsSQNFeasible q n a b → IsSQNFeasible q n b a from
    ⟨h x y, h y x⟩
  rintro a b ⟨hsum1, ha1, hb1, hrec, hzero⟩
  refine ⟨by omega, hb1, ha1, fun i hi ↦ ?_, fun i hi ↦ ⟨(hzero i hi).2, (hzero i hi).1⟩⟩
  rw [Nat.add_comm, hrec i hi]
  rcases Finset.mem_Icc.mp hi with ⟨hi2, _⟩
  simpa [show i - 1 + 1 = i by omega] using sum_Icc_reflect_mul (i - 1) a b

/-- Objective invariance `sqnObj n x y = sqnObj n y x`. -/
lemma sqnObj_swap {n : ℕ} (hn : 1 ≤ n) (x y : ℕ → ℕ) :
    sqnObj n x y = sqnObj n y x := by
  simpa [sqnObj, show n - 1 + 1 = n by omega] using sum_Icc_reflect_mul (n - 1) x y

/-- Proposition 9 (`\label{proposition:symmetry}`, `lines 598–603`): `(x, y)` is an optimal
solution of `SQN(q, n)` if and only if `(y, x)` is optimal. -/
theorem isSQNOptimal_swap_iff {q n : ℕ} (hn : 1 ≤ n) {x y : ℕ → ℕ} :
    IsSQNOptimal q n x y ↔ IsSQNOptimal q n y x := by
  simp only [IsSQNOptimal, isSQNFeasible_swap_iff, sqnObj_swap hn x y]

/-- Partial tail swap `((x_1, ..., x_i, y_{i+1}, ..., y_{n-1}), (y_1, ..., y_i, x_{i+1}, ...,
x_{n-1}))` from Proposition 10 (`line 609`). -/
def swapTail (i : ℕ) (x y : ℕ → ℕ) (k : ℕ) : ℕ :=
  if k ≤ i then x k else y k

private lemma swapTail_mul_eq {i : ℕ} {x y : ℕ → ℕ}
    (heq : ∀ k ∈ Finset.Icc 1 i, x k = y k) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    swapTail i x y a * swapTail i y x b = y a * x b := by
  simp only [swapTail]
  split_ifs with ha_le hb_le hb_le'
  · rw [heq a (Finset.mem_Icc.mpr ⟨ha, ha_le⟩), heq b (Finset.mem_Icc.mpr ⟨hb, hb_le⟩)]
  · rw [heq a (Finset.mem_Icc.mpr ⟨ha, ha_le⟩)]
  · rw [heq b (Finset.mem_Icc.mpr ⟨hb, hb_le'⟩)]
  · rfl

/-- Feasibility invariance under `swapTail` when `x_k = y_k` for `1 ≤ k ≤ i`. -/
lemma isSQNFeasible_swapTail {q n i : ℕ} (hi1 : 1 ≤ i) {x y : ℕ → ℕ}
    (hfeas : IsSQNFeasible q n x y) (heq : ∀ k ∈ Finset.Icc 1 i, x k = y k) :
    IsSQNFeasible q n (swapTail i x y) (swapTail i y x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [swapTail, hi1, hfeas.1]
  · simp [swapTail, hi1, hfeas.2.1]
  · simp [swapTail, hi1, hfeas.2.2.1]
  · intro m hm
    rcases Finset.mem_Icc.mp hm with ⟨hm2, hmn⟩
    have hsum_eq : ∑ j ∈ Finset.Icc 1 (m - 1), swapTail i x y j * swapTail i y x (m - j) =
        ∑ j ∈ Finset.Icc 1 (m - 1), x j * y (m - j) := by
      rw [show ∑ j ∈ Finset.Icc 1 (m - 1), x j * y (m - j) =
          ∑ j ∈ Finset.Icc 1 (m - 1), y j * x (m - j) by
        simpa [show m - 1 + 1 = m by omega] using sum_Icc_reflect_mul (m - 1) x y]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rcases Finset.mem_Icc.mp hj with ⟨hj1, hjm⟩
      exact swapTail_mul_eq heq hj1 (by omega)
    rw [hsum_eq, ← hfeas.2.2.2.1 m hm]
    simp only [swapTail]
    split_ifs <;> omega
  · intro m hm
    simp only [swapTail]
    split_ifs
    · exact hfeas.2.2.2.2 m hm
    · exact ⟨(hfeas.2.2.2.2 m hm).2, (hfeas.2.2.2.2 m hm).1⟩

/-- Objective invariance under `swapTail` when `x_k = y_k` for `1 ≤ k ≤ i` (`lines 615–625`). -/
lemma sqnObj_swapTail {n i : ℕ} (hn : 3 ≤ n) {x y : ℕ → ℕ}
    (heq : ∀ k ∈ Finset.Icc 1 i, x k = y k) :
    sqnObj n (swapTail i x y) (swapTail i y x) = sqnObj n x y := by
  rw [sqnObj_swap (by omega) x y, sqnObj, sqnObj]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hjn⟩
  exact swapTail_mul_eq heq hj1 (by omega)

/-- Proposition 10 (`\label{proposition:evenq}`, `lines 605–626`): if `(x, y)` is feasible for
`SQN(q, n)` and `x_k = y_k` for all `1 ≤ k ≤ i` (with `i > 1`), then `(x, y)` is optimal if and
only if `(swapTail i x y, swapTail i y x)` is optimal. -/
theorem isSQNOptimal_swapTail_iff {q n i : ℕ} (hn : 3 ≤ n) (hi : 2 ≤ i) {x y : ℕ → ℕ}
    (hfeas : IsSQNFeasible q n x y) (heq : ∀ k ∈ Finset.Icc 1 i, x k = y k) :
    IsSQNOptimal q n x y ↔ IsSQNOptimal q n (swapTail i x y) (swapTail i y x) := by
  have hfeas' := isSQNFeasible_swapTail (by omega) hfeas heq
  have hobj := sqnObj_swapTail hn heq
  constructor
  · intro hopt
    exact ⟨hfeas', fun x' y' hfeas'' ↦ hobj ▸ hopt.2 x' y' hfeas''⟩
  · intro hopt'
    exact ⟨hfeas, fun x' y' hfeas'' ↦ hobj.symm ▸ hopt'.2 x' y' hfeas''⟩

end SQNSymmetries

end Papers.arxiv_2307_12593

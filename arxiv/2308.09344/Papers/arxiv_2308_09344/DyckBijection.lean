module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Bao, Giulio Cerbai, Yunseo
   Choi, Katelyn Gan, Owen Zhang, "On a conjecture on pattern-avoiding machines",
   arXiv:2308.09344 (v2), https://arxiv.org/abs/2308.09344. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09344.GridDecomposition
public import Mathlib.Combinatorics.Enumerative.DyckWord

import Mathlib.Data.Finset.Sort

/-!
# Complement-Conjugated Rotem Bijection and `dudu`-Avoiding Dyck Words

Constructs the complement-conjugated Rotem bijection between `123`-avoiding permutations of
`Fin n` and Dyck words of semilength `n`, proves that occurrences of the bivincular mesh pattern
`132*` correspond under this bijection to contiguous `dudu` factors, and deduces the explicit
bijection and equinumerosity between `(132, 321)`-sortable permutations and `dudu`-avoiding Dyck
words, following Section 3.1 of Bao, Cerbai, Choi, Gan, and Zhang, *On a conjecture on
pattern-avoiding machines* (`arXiv:2308.09344v2`), under standard Lean axioms.

## Main declarations

- `rotemSeq`, `rotemSeq_zero`, `rotemSeq_succ`: complement-conjugated Rotem sequence
  `b : Fin n → ℕ` associated with `ω : Equiv.Perm (Fin n)`.
- `rotemDyckWord`, `ofRotemDyckWord`, `rotemDyckWordEquiv`: explicit bijection
  `{ω : Perm (Fin n) // ω.AvoidsPattern perm123} ≃ {p : DyckWord // p.semilength = n}`.
- `rotemSeq_and_dyckWord_example_eleven`: concrete verification of `rotemSeq` and `rotemDyckWord`
  on the `n = 11` example.
- `AvoidsDudu`, `avoidsDudu_def`, `avoidsDudu_iff`: predicate stating that a `DyckWord` avoids
  `[D, U, D, U]` as a contiguous infix.
- `rotemDyckWord_avoidsDudu_iff`: for `ω` avoiding `123`, `(rotemDyckWord ω).1` avoids `dudu` if
  and only if `ω` avoids `132*`.
- `sort132_321_equiv_dyckWord_avoidsDudu` and `card_sort132_321_eq_card_dyckWord_avoidsDudu`:
  explicit bijection and cardinality equality between `pairMachineSortable n perm132 perm321` and
  `dudu`-avoiding Dyck words of semilength `n`.

## Source correspondence

Corresponds to the Rotem-bijection and `dudu`-avoidance portion of Section 3.1 (`\label{Dyck}`,
lines 738–783) of `arXiv:2308.09344v2`:

- Reformulated complement-conjugated Rotem sequence and bar-diagram Dyck path bijection
  (`\label{Dyck}`, lines 738–752): `rotemSeq`, `rotemSeq_zero`, `rotemSeq_succ`, `rotemDyckWord`,
  `ofRotemDyckWord`, `rotemDyckWordEquiv`.
- Worked `n = 11` example (`\label{grid}`, Figure 4 and lines 745–752):
  `rotemSeq_and_dyckWord_example_eleven`.
- Correspondence between `dudu` factors and `132*` occurrences together with the bijection between
  `Sort_n(132, 321)` and `dudu`-avoiding Dyck paths (`\label{Dyck}`, `\label{dudu}`, Figure 5 and
  line 753): `AvoidsDudu`, `avoidsDudu_def`, `avoidsDudu_iff`, `rotemDyckWord_avoidsDudu_iff`,
  `sort132_321_equiv_dyckWord_avoidsDudu`, `card_sort132_321_eq_card_dyckWord_avoidsDudu`.
-/

public section

namespace Papers.arxiv_2308_09344

open Equiv (Perm)
open Equiv.Perm PatternPerm MeshPattern DyckStep Finset

private theorem avoids123_iff_avoidsPattern_perm123 {n : ℕ} (ω : Perm (Fin n)) :
    ω.Avoids123 ↔ ω.AvoidsPattern perm123 := by
  rw [avoids123_def, avoidsPattern_perm123_iff]
  exact ⟨fun h i j k hij hjk ⟨h1, h2⟩ ↦ h ⟨i, j, k, hij, hjk, h1, h2⟩,
    fun h ⟨i, j, k, hij, hjk, h1, h2⟩ ↦ h i j k hij hjk ⟨h1, h2⟩⟩

/-! ### Complement-conjugated Rotem bijection -/

section RotemBijection

private def rotemSeqAux {n : ℕ} (ω : Perm (Fin n)) : ℕ → ℕ
  | 0 => n
  | m + 1 =>
    if hm : m + 1 < n then
      if ω.IsLRMin ⟨m + 1, hm⟩ then rotemSeqAux ω m else (ω ⟨m + 1, hm⟩).val
    else 0

/-- Rotem's sequence `b_0, b_1, ..., b_{n-1}` associated with `ω : Equiv.Perm (Fin n)`:
`b 0 = n`, and for `i + 1 < n`, `b (i + 1) = b i` if `i + 1` is a left-to-right minimum of `ω`,
and `b (i + 1) = (ω (i + 1)).val` otherwise. -/
def rotemSeq {n : ℕ} (ω : Perm (Fin n)) (i : Fin n) : ℕ :=
  rotemSeqAux ω i.val

/-- Initial value `rotemSeq ω ⟨0, hn⟩ = n` of the complement-conjugated Rotem sequence. -/
theorem rotemSeq_zero {n : ℕ} (ω : Perm (Fin n)) (hn : 0 < n) :
    rotemSeq ω ⟨0, hn⟩ = n := by rfl

/-- Step recurrence of `rotemSeq` at `⟨i + 1, hi⟩` according to whether `i + 1` is a left-to-right
minimum index of `ω`. -/
theorem rotemSeq_succ {n : ℕ} (ω : Perm (Fin n)) {i : ℕ} (hi : i + 1 < n) :
    rotemSeq ω ⟨i + 1, hi⟩ =
      if ω.IsLRMin ⟨i + 1, hi⟩ then rotemSeq ω ⟨i, by omega⟩ else (ω ⟨i + 1, hi⟩).val := by
  simp [rotemSeq, rotemSeqAux, hi]

private theorem rotemSeq_le_n {n : ℕ} (ω : Perm (Fin n)) (i : Fin n) :
    rotemSeq ω i ≤ n := by
  have haux : ∀ (m : ℕ) (hm : m < n), rotemSeq ω ⟨m, hm⟩ ≤ n := fun m ↦ by
    induction m with
    | zero => intro hm; rw [rotemSeq_zero]
    | succ m ih =>
      intro hm
      rw [rotemSeq_succ ω hm]
      split_ifs
      · exact ih (by omega)
      · exact (ω ⟨m + 1, hm⟩).isLt.le
  exact haux i.val i.isLt

private theorem rotemSeq_eq_of_isLRMin_interval {n : ℕ} (ω : Perm (Fin n)) {r m : ℕ}
    (hrm : r ≤ m) (hm : m < n) (hlr : ∀ t (ht : t < n), r < t → t ≤ m → ω.IsLRMin ⟨t, ht⟩) :
    rotemSeq ω ⟨m, hm⟩ = rotemSeq ω ⟨r, by omega⟩ := by
  induction m with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0; rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hrm with rfl | hlt
    · rfl
    · rw [rotemSeq_succ ω hm]
      simp only [hlr (m + 1) hm (by omega) le_rfl, ↓reduceIte]
      exact ih (by omega) (by omega) fun t ht h1 h2 ↦ hlr t ht h1 (by omega)

private theorem rotemSeq_succ_lt_of_not_isLRMin {n : ℕ} {ω : Perm (Fin n)} (hw : ω.Avoids123)
    {i : ℕ} (hi : i + 1 < n) (hnot : ¬ ω.IsLRMin ⟨i + 1, hi⟩) :
    rotemSeq ω ⟨i + 1, hi⟩ < rotemSeq ω ⟨i, by omega⟩ := by
  rw [rotemSeq_succ ω hi]
  simp only [hnot, ↓reduceIte]
  by_cases hall : ∀ t (ht : t < n), t ≤ i → ω.IsLRMin ⟨t, ht⟩
  · rw [rotemSeq_eq_of_isLRMin_interval ω (Nat.zero_le i) (by omega)
      (fun t ht _ h2 ↦ hall t ht h2), rotemSeq_zero]
    exact (ω ⟨i + 1, hi⟩).isLt
  · push Not at hall
    let S := (Finset.range (i + 1)).filter fun t ↦ ∃ ht : t < n, ¬ ω.IsLRMin ⟨t, ht⟩
    have hSne : S.Nonempty := by
      rcases hall with ⟨t, ht, hti, hnt⟩
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ht, hnt⟩⟩
    set r := S.max' hSne
    have hrmem := Finset.mem_filter.mp (Finset.max'_mem S hSne)
    have hri : r ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hrmem.1)
    obtain ⟨hrn, hnot_r⟩ := hrmem.2
    have hinterval : ∀ t (ht : t < n), r < t → t ≤ i → ω.IsLRMin ⟨t, ht⟩ := fun t ht h1 h2 ↦ by
      by_contra hnt
      have hle := Finset.le_max' S t (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), ht, hnt⟩)
      omega
    rw [rotemSeq_eq_of_isLRMin_interval ω hri (by omega) hinterval]
    rcases Nat.eq_zero_or_pos r with hr0 | hrpos
    · have hr_fin : (⟨r, hrn⟩ : Fin n) = ⟨0, hr0 ▸ hrn⟩ := Fin.ext hr0
      exact absurd (hr_fin ▸ isLRMin_zero ω (hr0 ▸ hrn)) hnot_r
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hrpos.ne'
      have hkn : k + 1 < n := by omega
      have hr_fin : (⟨r, hrn⟩ : Fin n) = ⟨k + 1, hkn⟩ := Fin.ext hk
      have hnot_k1 : ¬ ω.IsLRMin ⟨k + 1, hkn⟩ := hr_fin ▸ hnot_r
      rw [hr_fin, rotemSeq_succ ω hkn]
      simp only [hnot_k1, ↓reduceIte]
      have hanti := (avoids123_iff_strictAntiOn_compl_lrMinFinset ω).mp hw
      exact hanti (by simp [hnot_k1]) (by simp [hnot]) (Fin.lt_def.mpr (by dsimp; omega))

private theorem rotemSeq_succ_le {n : ℕ} {ω : Perm (Fin n)} (hw : ω.Avoids123)
    {i : ℕ} (hi : i + 1 < n) :
    rotemSeq ω ⟨i + 1, hi⟩ ≤ rotemSeq ω ⟨i, by omega⟩ := by
  by_cases hlr : ω.IsLRMin ⟨i + 1, hi⟩
  · rw [rotemSeq_succ ω hi]; simp only [hlr, ↓reduceIte, le_rfl]
  · exact (rotemSeq_succ_lt_of_not_isLRMin hw hi hlr).le

private theorem isLRMin_succ_iff_rotemSeq_eq {n : ℕ} {ω : Perm (Fin n)} (hw : ω.Avoids123)
    {i : ℕ} (hi : i + 1 < n) :
    ω.IsLRMin ⟨i + 1, hi⟩ ↔ rotemSeq ω ⟨i + 1, hi⟩ = rotemSeq ω ⟨i, by omega⟩ := by
  refine ⟨fun hlr ↦ by rw [rotemSeq_succ ω hi]; simp only [hlr, ↓reduceIte], fun heq ↦ ?_⟩
  by_contra hnot
  exact (rotemSeq_succ_lt_of_not_isLRMin hw hi hnot).ne heq

private theorem sub_le_rotemSeq {n : ℕ} {ω : Perm (Fin n)} (hw : ω.Avoids123) (i : Fin n) :
    n - i.val ≤ rotemSeq ω i := by
  have haux : ∀ (m : ℕ) (hm : m < n), n - m ≤ rotemSeq ω ⟨m, hm⟩ := fun m ↦ by
    induction m with
    | zero => intro hm; rw [rotemSeq_zero]; omega
    | succ m ih =>
      intro hm
      by_cases hlr : ω.IsLRMin ⟨m + 1, hm⟩
      · rw [rotemSeq_succ ω hm]; simp only [hlr, ↓reduceIte]
        have := ih (by omega); omega
      · rw [rotemSeq_succ ω hm]; simp only [hlr, ↓reduceIte]
        have hgt : (⟨m + 1, hm⟩ : Fin n).rev < ω ⟨m + 1, hm⟩ :=
          lt_of_not_ge fun hle ↦ hlr ((hw.isLRMin_iff_le_rev _).mpr hle)
        rw [Fin.lt_def, Fin.val_rev] at hgt
        dsimp at hgt
        omega
  exact haux i.val i.isLt

private def clampRotem {n : ℕ} (b : Fin n → ℕ) : ℕ → ℕ
  | 0 => n
  | i + 1 => if hi : i < n then min (clampRotem b i) (max (b ⟨i, hi⟩) (n - i)) else 0

private theorem clampRotem_succ_le {n : ℕ} (b : Fin n → ℕ) {i : ℕ} (hi : i < n) :
    clampRotem b (i + 1) ≤ clampRotem b i := by
  simp [clampRotem, hi]

private theorem antitone_le_zero (f : ℕ → ℕ) (k : ℕ) (hf : ∀ i < k, f (i + 1) ≤ f i) :
    f k ≤ f 0 := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (hf k (Nat.lt_succ_self k)).trans (ih fun i hi ↦ hf i (by omega))

private theorem sub_le_clampRotem_succ {n : ℕ} (b : Fin n → ℕ) {i : ℕ} (hi : i < n) :
    n - i ≤ clampRotem b (i + 1) := by
  induction i with
  | zero =>
    simp only [clampRotem, hi, ↓reduceDIte, Nat.sub_zero, le_min_iff]
    exact ⟨le_rfl, le_max_right _ _⟩
  | succ i ih =>
    simp only [clampRotem, hi, ↓reduceDIte, le_min_iff]
    exact ⟨(by omega : n - (i + 1) ≤ n - i).trans (ih (by omega)), le_max_right _ _⟩

private theorem clampRotem_eq_of_valid {n : ℕ} {b : Fin n → ℕ}
    (hb0 : ∀ hn : 0 < n, b ⟨0, hn⟩ = n)
    (hb_anti : ∀ (i : ℕ) (hi : i + 1 < n), b ⟨i + 1, hi⟩ ≤ b ⟨i, by omega⟩)
    (hb_lb : ∀ i : Fin n, n - i.val ≤ b i) {i : ℕ} (hi : i < n) :
    clampRotem b (i + 1) = b ⟨i, hi⟩ := by
  induction i with
  | zero =>
    simp only [clampRotem, hi, ↓reduceDIte, hb0 hi, Nat.sub_zero, max_self, min_self]
  | succ i ih =>
    conv_lhs => unfold clampRotem
    simp only [hi, ↓reduceDIte, ih (by omega), max_eq_left (hb_lb ⟨i + 1, hi⟩),
      min_eq_right (hb_anti i hi)]

private def rotemPrefixSteps (f : ℕ → ℕ) : ℕ → List DyckStep
  | 0 => []
  | k + 1 => rotemPrefixSteps f k ++ List.replicate (f k - f (k + 1)) D ++ [U]

private theorem rotemPrefixSteps_congr (f g : ℕ → ℕ) (k : ℕ) (h : ∀ i ≤ k, f i = g i) :
    rotemPrefixSteps f k = rotemPrefixSteps g k := by
  induction k with
  | zero => rfl
  | succ i ih =>
    simp only [rotemPrefixSteps, ih (fun j hj ↦ h j (by omega)), h i (by omega), h (i + 1) le_rfl]

private theorem count_U_rotemPrefixSteps (f : ℕ → ℕ) (k : ℕ) :
    (rotemPrefixSteps f k).count U = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [rotemPrefixSteps, List.count_append, List.count_replicate, ih]

private theorem count_D_rotemPrefixSteps (n : ℕ) (f : ℕ → ℕ) (k : ℕ) (hf0 : f 0 = n)
    (hf : ∀ i < k, f (i + 1) ≤ f i) :
    (rotemPrefixSteps f k).count D = n - f k := by
  have hUD : (U == D) = false := by decide
  induction k with
  | zero => simp [rotemPrefixSteps, hf0]
  | succ k ih =>
    have hfk : f (k + 1) ≤ f k := hf k (Nat.lt_succ_self k)
    have hfk0 : f k ≤ n := hf0 ▸ antitone_le_zero f k fun i hi ↦ hf i (by omega)
    simp only [rotemPrefixSteps, List.count_append, List.count_replicate,
      ↓reduceIte, beq_self_eq_true, List.count_singleton, hUD, Bool.false_eq_true,
      ih fun i hi ↦ hf i (by omega)]
    omega

private def rotemStepsOfFn {n : ℕ} (b : Fin n → ℕ) : List DyckStep :=
  rotemPrefixSteps (clampRotem b) n ++ List.replicate (clampRotem b n) D

private theorem count_D_le_count_U_rotemSteps {n : ℕ} (b : Fin n → ℕ) (t : ℕ) :
    ((rotemStepsOfFn b).take t).count D ≤ ((rotemStepsOfFn b).take t).count U := by
  have hDU : (D == U) = false := by decide
  unfold rotemStepsOfFn
  let f := clampRotem b
  have hf_anti : ∀ i < n, f (i + 1) ≤ f i := fun _ hi ↦ clampRotem_succ_le b hi
  rw [List.take_append, List.count_append, List.count_append, List.take_replicate,
    List.count_replicate, List.count_replicate]
  simp only [beq_self_eq_true, ↓reduceIte, hDU, Bool.false_eq_true]
  by_cases ht : t ≤ (rotemPrefixSteps f n).length
  · rw [Nat.sub_eq_zero_of_le ht, Nat.zero_min, add_zero]
    have haux : ∀ k ≤ n, ∀ s ≤ (rotemPrefixSteps f k).length,
        ((rotemPrefixSteps f k).take s).count D ≤ ((rotemPrefixSteps f k).take s).count U := by
      intro k hk
      induction k with
      | zero =>
        intro s hs
        simp only [rotemPrefixSteps, List.length_nil, Nat.le_zero] at hs
        subst hs; simp
      | succ k ih =>
        intro s hs
        simp only [rotemPrefixSteps, List.append_assoc, List.take_append, List.count_append,
          List.length_replicate]
        by_cases hs1 : s ≤ (rotemPrefixSteps f k).length
        · simp only [Nat.sub_eq_zero_of_le hs1, List.take_zero, List.count_nil, Nat.zero_sub,
            add_zero]
          exact ih (by omega) s hs1
        · have hU := count_U_rotemPrefixSteps f k
          have hD := count_D_rotemPrefixSteps n f k rfl fun i hi ↦ hf_anti i (by omega)
          have hlb := sub_le_clampRotem_succ b (show k < n by omega)
          have hfk_le : f (k + 1) ≤ f k := hf_anti k (by omega)
          have hfk_n : f k ≤ n := antitone_le_zero f k fun i hi ↦ hf_anti i (by omega)
          simp only [List.take_replicate, List.count_replicate, beq_self_eq_true, ↓reduceIte,
            hDU, Bool.false_eq_true]
          have hD_tail : ([U].take (s - (rotemPrefixSteps f k).length -
              (f k - f (k + 1)))).count D = 0 := by
            rcases s - (rotemPrefixSteps f k).length - (f k - f (k + 1)) with _ | _ <;> simp
          rw [hD_tail, add_zero, List.take_of_length_le (le_of_not_ge hs1), hD, hU]
          change n - k ≤ f (k + 1) at hlb
          have hU_tail : f k - f (k + 1) < s - (rotemPrefixSteps f k).length →
              ([U].take (s - (rotemPrefixSteps f k).length - (f k - f (k + 1)))).count U = 1 := by
            intro hgt
            have hlen : (rotemPrefixSteps f (k + 1)).length =
                (rotemPrefixSteps f k).length + (f k - f (k + 1)) + 1 := by
              simp [rotemPrefixSteps, List.length_replicate, Nat.add_assoc]
            have heq1 : s - (rotemPrefixSteps f k).length - (f k - f (k + 1)) = 1 := by omega
            rw [heq1]; simp
          by_cases hgt : f k - f (k + 1) < s - (rotemPrefixSteps f k).length
          · rw [hU_tail hgt]; omega
          · omega
    exact haux n le_rfl t ht
  · rw [List.take_of_length_le (le_of_not_ge ht), count_U_rotemPrefixSteps,
      count_D_rotemPrefixSteps n f n rfl hf_anti]
    have hfn : f n ≤ n := antitone_le_zero f n hf_anti
    have hmin : min (t - (rotemPrefixSteps f n).length) (f n) ≤ f n := min_le_right _ _
    dsimp [f] at hfn hmin
    dsimp [f]
    omega

/-- The Dyck word of semilength `n` associated with `ω : Equiv.Perm (Fin n)` via the
complement-conjugated Rotem bijection. -/
def rotemDyckWord {n : ℕ} (ω : Perm (Fin n)) : {p : DyckWord // p.semilength = n} :=
  have hU : (rotemStepsOfFn (rotemSeq ω)).count U = n := by
    simp [rotemStepsOfFn, List.count_append, List.count_replicate, count_U_rotemPrefixSteps]
  have hD : (rotemStepsOfFn (rotemSeq ω)).count D = n := by
    have hfn : clampRotem (rotemSeq ω) n ≤ n :=
      antitone_le_zero (clampRotem (rotemSeq ω)) n fun _ hi ↦ clampRotem_succ_le (rotemSeq ω) hi
    simp only [rotemStepsOfFn, List.count_append, count_D_rotemPrefixSteps n _ n rfl
      (fun i hi ↦ clampRotem_succ_le (rotemSeq ω) hi), List.count_replicate,
      beq_self_eq_true, ↓reduceIte]
    omega
  ⟨⟨rotemStepsOfFn (rotemSeq ω), hU.trans hD.symm, count_D_le_count_U_rotemSteps (rotemSeq ω)⟩, hU⟩

private def unclampedPrev {n : ℕ} (b : Fin n → ℕ) : ℕ → ℕ
  | 0 => n
  | i + 1 => if hi : i < n then b ⟨i, hi⟩ else 0

private theorem rotemDyckWord_toList_eq_unclamped {n : ℕ} {ω : Perm (Fin n)}
    (h123 : ω.AvoidsPattern perm123) :
    (rotemDyckWord ω).1.toList =
      rotemPrefixSteps (unclampedPrev (rotemSeq ω)) n ++
        List.replicate (unclampedPrev (rotemSeq ω) n) D := by
  have hw := (avoids123_iff_avoidsPattern_perm123 ω).mpr h123
  have hclamp : ∀ k ≤ n, clampRotem (rotemSeq ω) k = unclampedPrev (rotemSeq ω) k := by
    intro k hk
    cases k with
    | zero => rfl
    | succ i =>
      rw [clampRotem_eq_of_valid (rotemSeq_zero ω) (fun _ hi ↦ rotemSeq_succ_le hw hi)
        (sub_le_rotemSeq hw) (by omega)]
      simp [unclampedPrev, show i < n by omega]
  dsimp [rotemDyckWord, rotemStepsOfFn]
  rw [rotemPrefixSteps_congr _ _ n hclamp, hclamp n le_rfl]

/-- Explicit verification for `n = 11` on the `123`-avoiding permutation
`[7, 10, 5, 9, 3, 8, 6, 4, 2, 0, 1]`, whose Rotem sequence is
`[11, 10, 10, 9, 9, 8, 6, 4, 4, 4, 1]` and whose associated Dyck word is
`U D U^2 D U^2 D U D^2 U D^2 U^3 D^3 U D`. -/
theorem rotemSeq_and_dyckWord_example_eleven :
    ∃ ω : Perm (Fin 11), ω.AvoidsPattern perm123 ∧
      (∀ i : Fin 11, ω i = ![7, 10, 5, 9, 3, 8, 6, 4, 2, 0, 1] i) ∧
      List.ofFn (rotemSeq ω) = [11, 10, 10, 9, 9, 8, 6, 4, 4, 4, 1] ∧
      (rotemDyckWord ω).1.toList =
        [U, D, U, U, D, U, U, D, U, D, D, U, D, D, U, U, U, D, D, D, U, D] := by
  let ω : Perm (Fin 11) :=
    { toFun := ![7, 10, 5, 9, 3, 8, 6, 4, 2, 0, 1]
      invFun := ![9, 10, 8, 4, 7, 2, 6, 0, 5, 3, 1]
      left_inv := by decide, right_inv := by decide }
  refine ⟨ω, by rw [avoidsPattern_perm123_iff]; decide, fun _ ↦ rfl, by decide, by decide⟩

private def runHeights : List DyckStep → ℕ → List ℕ
  | [], _ => []
  | D :: xs, h => runHeights xs (h - 1)
  | U :: xs, h => h :: runHeights xs h

private theorem length_runHeights (l : List DyckStep) (h : ℕ) :
    (runHeights l h).length = l.count U := by
  induction l generalizing h with
  | nil => rfl
  | cons s xs ih => cases s <;> simp [runHeights, ih]

private theorem runHeights_replicate_D_append (d : ℕ) (l : List DyckStep) (h : ℕ) :
    runHeights (List.replicate d D ++ l) h = runHeights l (h - d) := by
  induction d generalizing h with
  | zero => simp
  | succ d ih =>
    simp only [List.replicate_succ, List.cons_append, runHeights, ih]
    congr 1; omega

private theorem list_ofFn_succ_append {α : Type*} (g : ℕ → α) (m : ℕ) :
    List.ofFn (fun i : Fin (m + 1) ↦ g i.val) =
      List.ofFn (fun i : Fin m ↦ g i.val) ++ [g m] := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
  rw [List.getElem_ofFn, List.getElem_append]
  split_ifs with him
  · rw [List.getElem_ofFn]
  · simp only [List.length_ofFn] at hi1 him
    have him_eq : i = m := by omega
    subst him_eq; simp

private theorem runHeights_rotemPrefixSteps {n : ℕ} (f : ℕ → ℕ) (k : ℕ) (hf0 : f 0 = n)
    (hf : ∀ i < k, f (i + 1) ≤ f i) (tail : List DyckStep) :
    runHeights (rotemPrefixSteps f k ++ tail) n =
      List.ofFn (fun i : Fin k ↦ f (i.val + 1)) ++ runHeights tail (f k) := by
  have haux : ∀ m ≤ k, ∀ rest : List DyckStep,
      runHeights (rotemPrefixSteps f m ++ rest) n =
        List.ofFn (fun i : Fin m ↦ f (i.val + 1)) ++ runHeights rest (f m) := by
    intro m hm
    induction m with
    | zero => intro rest; simp [rotemPrefixSteps, hf0]
    | succ m ih =>
      intro rest
      have hfm : f (m + 1) ≤ f m := hf m (by omega)
      have hfn : f m ≤ n := by
        rw [← hf0]
        clear ih hfm rest
        induction m with
        | zero => exact le_rfl
        | succ m ihm => exact (hf m (by omega)).trans (ihm (by omega))
      simp only [rotemPrefixSteps, List.append_assoc]
      rw [ih (by omega), runHeights_replicate_D_append,
        show f m - (f m - f (m + 1)) = f (m + 1) by omega,
        list_ofFn_succ_append (fun r ↦ f (r + 1)) m]
      simp [runHeights, List.append_assoc]
  exact haux k le_rfl tail

private theorem runHeights_properties (l : List DyckStep) (h : ℕ)
    (hbal : ∀ t, (l.take t).count D ≤ (l.take t).count U) (hh : l.count U ≤ h) :
    (∀ x ∈ runHeights l h, x ≤ h) ∧
      (runHeights l h).Pairwise (· ≥ ·) ∧
      (∀ (i : ℕ) (hi : i < (runHeights l h).length), h - i ≤ (runHeights l h)[i]) ∧
      (∀ (hl : l ≠ []) (hlen : 0 < (runHeights l h).length),
        l.head hl = U → (runHeights l h)[0] = h) := by
  have hDU : (D == U) = false := by decide
  have hgen : ∀ (l : List DyckStep) (h k : ℕ),
      (∀ t, (l.take t).count D ≤ (l.take t).count U + k) →
      k + l.count U ≤ h →
      l.count D ≤ h →
      (∀ x ∈ runHeights l h, x ≤ h) ∧
        (runHeights l h).Pairwise (· ≥ ·) ∧
        (∀ (i : ℕ) (hi : i < (runHeights l h).length), h - k - i ≤ (runHeights l h)[i]) := by
    intro l
    induction l with
    | nil => intro h k _ _ _; simp [runHeights]
    | cons s xs ih =>
      intro h k hbal' hh' hd'
      cases s with
      | D =>
        have hk1 : 1 ≤ k := by simpa using hbal' 1
        simp only [List.count_cons, beq_self_eq_true, ↓reduceIte, hDU,
          Bool.false_eq_true] at hh' hd'
        have hbal_xs : ∀ t, (xs.take t).count D ≤ (xs.take t).count U + (k - 1) := fun t ↦ by
          have h1 := hbal' (t + 1)
          simp only [List.take_succ_cons, List.count_cons, beq_self_eq_true, ↓reduceIte,
            hDU, Bool.false_eq_true] at h1
          omega
        obtain ⟨hle, hpair, hlb⟩ := ih (h - 1) (k - 1) hbal_xs (by omega) (by omega)
        refine ⟨fun x hx ↦ (hle x hx).trans (Nat.sub_le _ _), hpair, fun i hi ↦ ?_⟩
        have := hlb i hi
        have : 1 ≤ h := by omega
        dsimp [runHeights]
        omega
      | U =>
        simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at hh' hd'
        have hbal_xs : ∀ t, (xs.take t).count D ≤ (xs.take t).count U + (k + 1) := fun t ↦ by
          have h1 := hbal' (t + 1)
          simp only [List.take_succ_cons, List.count_cons, beq_self_eq_true, ↓reduceIte] at h1
          omega
        obtain ⟨hle, hpair, hlb⟩ := ih h (k + 1) hbal_xs (by omega) hd'
        refine ⟨?_, ?_, ?_⟩
        · intro x hx
          simp only [runHeights, List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact le_rfl
          · exact hle x hx
        · simp only [runHeights, List.pairwise_cons]
          exact ⟨fun x hx ↦ hle x hx, hpair⟩
        · intro i hi
          cases i with
          | zero => simp only [runHeights, List.getElem_cons_zero]; omega
          | succ i =>
            simp only [runHeights, List.getElem_cons_succ]
            have := hlb i (by simp [runHeights] at hi; omega)
            omega
  have hdl : l.count D ≤ l.count U := by simpa using hbal l.length
  obtain ⟨h1, h2, h3⟩ := hgen l h 0 (by simpa using hbal) (by simpa using hh) (hdl.trans hh)
  refine ⟨h1, h2, fun i hi ↦ by simpa using h3 i hi, fun hl _ hhead ↦ ?_⟩
  cases l with
  | nil => exact absurd rfl hl
  | cons s xs =>
    simp only [List.head_cons] at hhead
    subst hhead; rfl

private theorem rotemSteps_of_runHeights (l : List DyckStep) (h : ℕ)
    (hd : l.count D = h) :
    ∃ (f : ℕ → ℕ), f 0 = h ∧
      (∀ i < l.count U, f (i + 1) ≤ f i) ∧
      (∀ (i : ℕ) (hi : i < l.count U),
        f (i + 1) = (runHeights l h)[i]'(by rw [length_runHeights]; exact hi)) ∧
      l = rotemPrefixSteps f (l.count U) ++ List.replicate (f (l.count U)) D := by
  induction l generalizing h with
  | nil =>
    simp only [List.count_nil] at hd; subst hd
    exact ⟨fun _ ↦ 0, rfl, fun _ hi ↦ by simp at hi, fun _ hi ↦ by simp at hi, rfl⟩
  | cons s xs ih =>
    cases s with
    | D =>
      have hd' : xs.count D + 1 = h := by simpa using hd
      have hU_eq : (D :: xs).count U = xs.count U := by simp
      obtain ⟨f, hf0, hf_anti, hfget, hl_eq⟩ := ih (h - 1) (by omega)
      let g : ℕ → ℕ | 0 => h | k + 1 => f (k + 1)
      refine ⟨g, rfl, ?_, ?_, ?_⟩
      · intro i hi
        rw [hU_eq] at hi
        cases i with
        | zero =>
          have hf1 : f 1 ≤ h - 1 := hf0 ▸ hf_anti 0 hi
          dsimp [g]; omega
        | succ i => exact hf_anti (i + 1) hi
      · intro i hi
        rw [hU_eq] at hi
        dsimp [g, runHeights]
        exact hfget i hi
      · have hpref : ∀ m, 1 ≤ m → m ≤ xs.count U →
            rotemPrefixSteps g m = D :: rotemPrefixSteps f m := by
          intro m hm1 hm2
          induction m with
          | zero => omega
          | succ m ihm =>
            cases m with
            | zero =>
              have hf1 : f 1 ≤ h - 1 := hf0 ▸ hf_anti 0 hm2
              simp only [rotemPrefixSteps, List.nil_append, g, hf0]
              rw [show h - f 1 = (h - 1 - f 1) + 1 by omega, List.replicate_succ]; rfl
            | succ m =>
              rw [rotemPrefixSteps, ihm (by omega) (by omega)]
              simp [rotemPrefixSteps, g, List.append_assoc]
        have hh1 : 1 ≤ h := by omega
        cases hcnt : xs.count U with
        | zero =>
          have hDU : (D == U) = false := by decide
          rw [hU_eq, hl_eq, hcnt]
          simp only [rotemPrefixSteps, List.nil_append, List.count_replicate, hDU,
            Bool.false_eq_true, ↓reduceIte, g]
          rw [hf0, ← List.replicate_succ]; congr 1; exact Nat.sub_add_cancel hh1
        | succ m =>
          have hstep := hpref (m + 1) (by omega) (by omega)
          rw [hU_eq, hcnt, hstep, hl_eq, hcnt]
          simp only [List.cons_append, g]
    | U =>
      have hd' : xs.count D = h := by simpa using hd
      have hU_eq : (U :: xs).count U = xs.count U + 1 := by simp
      obtain ⟨f, hf0, hf_anti, hfget, hl_eq⟩ := ih h hd'
      let g : ℕ → ℕ | 0 => h | k + 1 => f k
      refine ⟨g, rfl, ?_, ?_, ?_⟩
      · intro i hi
        rw [hU_eq] at hi
        cases i with
        | zero => simp [g, hf0]
        | succ i => exact hf_anti i (by omega)
      · intro i hi
        rw [hU_eq] at hi
        cases i with
        | zero => simp [g, runHeights, hf0]
        | succ i => simp only [g, runHeights, List.getElem_cons_succ]; exact hfget i (by omega)
      · have hpref : ∀ m ≤ xs.count U,
            rotemPrefixSteps g (m + 1) = [U] ++ rotemPrefixSteps f m := by
          intro m hm
          induction m with
          | zero => simp [rotemPrefixSteps, g, hf0]
          | succ m ihm =>
            rw [rotemPrefixSteps, ihm (by omega)]
            simp [rotemPrefixSteps, g, List.append_assoc]
        have hstep := hpref (xs.count U) le_rfl
        rw [hU_eq, hstep]
        simp only [List.cons_append, g]
        exact congrArg (U :: ·) hl_eq

private def antiBijection {n : ℕ} (S V : Finset (Fin n)) (hSV : S.card = V.card) : S ≃ V :=
  ((S.orderIsoOfFin rfl).symm.toEquiv.trans Fin.revPerm).trans
    ((Fin.castOrderIso hSV).toEquiv.trans (V.orderIsoOfFin rfl).toEquiv)

private theorem antiBijection_strictAnti {n : ℕ} (S V : Finset (Fin n)) (hSV : S.card = V.card) :
    StrictAnti fun x : S ↦ (antiBijection S V hSV x : Fin n) := fun _ _ hab ↦ by
  simp only [antiBijection, Equiv.trans_apply, OrderIso.toEquiv_symm, OrderIso.coe_toEquiv,
    Fin.revPerm_apply, Fin.castOrderIso_apply]
  exact (V.orderIsoOfFin rfl).strictMono ((Fin.castOrderIso hSV).strictMono
    (Fin.rev_lt_rev.mpr ((S.orderIsoOfFin rfl).symm.strictMono hab)))

private noncomputable def permOfValidRotemSeq {n : ℕ} (b : Fin n → ℕ)
    (hb0 : ∀ hn : 0 < n, b ⟨0, hn⟩ = n)
    (hb_anti : ∀ (i : ℕ) (hi : i + 1 < n), b ⟨i + 1, hi⟩ ≤ b ⟨i, by omega⟩)
    (hb_lb : ∀ i : Fin n, n - i.val ≤ b i) :
    {ω : Perm (Fin n) // ω.Avoids123 ∧ rotemSeq ω = b} := by
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦
    if hi : i.val = 0 then True else b i = b ⟨i.val - 1, by omega⟩
  have hb_le_of_le : ∀ {x y : Fin n}, x ≤ y → b y ≤ b x := fun {x y} hxy ↦ by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp hxy)
    induction d generalizing y with
    | zero => have : y = x := Fin.ext (by omega); subst this; exact le_rfl
    | succ d ih =>
      have hy1 : (⟨y.val - 1, by omega⟩ : Fin n).val = x.val + d := by dsimp; omega
      exact (by convert hb_anti (y.val - 1) (by omega) using 2; exact Fin.ext (by dsimp; omega) :
        b y ≤ b ⟨y.val - 1, by omega⟩).trans (ih (Fin.le_def.mpr (by dsimp; omega)) hy1)
  have hb_lt_of_notS : ∀ i : Fin n, i ∉ S → 0 < i.val ∧ b i < n := fun i hi ↦ by
    have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 i
    have h0 : 0 < i.val := Nat.pos_of_ne_zero fun h0 ↦ hi (by simp [S, h0])
    have hne : b i ≠ b ⟨i.val - 1, by omega⟩ := fun heq ↦ hi (by simp [S, Nat.ne_of_gt h0, heq])
    have hlt := lt_of_le_of_ne (hb_le_of_le (Fin.le_def.mpr (by dsimp; omega))) hne
    exact ⟨h0, hlt.trans_le ((hb_le_of_le (Fin.le_def.mpr (Nat.zero_le _))).trans (hb0 hn).le)⟩
  let valOfNotS (i : (Sᶜ : Finset (Fin n))) : Fin n :=
    ⟨b i.1, (hb_lt_of_notS i.1 (Finset.mem_compl.mp i.2)).2⟩
  have hanti_notS : StrictAnti valOfNotS := fun x y hxy ↦ by
    have hy := hb_lt_of_notS y.1 (Finset.mem_compl.mp y.2)
    have hne : b y.1 ≠ b ⟨y.1.val - 1, by omega⟩ := fun heq ↦
      (Finset.mem_compl.mp y.2) (by simp [S, Nat.ne_of_gt hy.1, heq])
    have hlt1 := lt_of_le_of_ne (hb_le_of_le (Fin.le_def.mpr (by dsimp; omega))) hne
    have hle2 := hb_le_of_le (show x.1 ≤ ⟨y.1.val - 1, by omega⟩ from
      Fin.le_def.mpr (by have := Fin.lt_def.mp hxy; dsimp; omega))
    exact Fin.lt_def.mpr (hlt1.trans_le hle2)
  let Vc : Finset (Fin n) := (Sᶜ : Finset (Fin n)).attach.image valOfNotS
  have hcardVc : Vc.card = Sᶜ.card := by
    rw [Finset.card_image_of_injective _ hanti_notS.injective, Finset.card_attach]
  have hSV : S.card = Vcᶜ.card := by
    rw [Finset.card_compl, hcardVc, Finset.card_compl, Nat.sub_sub_self (Finset.card_le_univ S)]
  let eCompl (A : Finset (Fin n)) : {x : Fin n // x ∉ A} ≃ (Aᶜ : Finset (Fin n)) :=
    Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl.symm
  let eNotS : (Sᶜ : Finset (Fin n)) ≃ (Vc : Finset (Fin n)) :=
    Equiv.ofBijective
      (fun x ↦ ⟨valOfNotS x, Finset.mem_image.mpr ⟨x, Finset.mem_attach _ _, rfl⟩⟩)
      ⟨fun x y h ↦ hanti_notS.injective (Subtype.ext_iff.mp h),
       fun ⟨y, hy⟩ ↦ by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy; exact ⟨x, rfl⟩⟩
  let w : Perm (Fin n) :=
    (((Equiv.sumCompl (· ∈ S)).symm.trans
      (Equiv.sumCongr ((antiBijection S Vcᶜ hSV).trans (eCompl Vc).symm)
        ((eCompl S).trans eNotS))).trans (Equiv.sumComm _ _)).trans
      (Equiv.sumCompl (· ∈ Vc))
  have hw_mem : ∀ (x : Fin n) (hx : x ∈ S),
      w x = (antiBijection S Vcᶜ hSV ⟨x, hx⟩ : Fin n) := fun x hx ↦ by
    dsimp [w]; rw [Equiv.sumCompl_symm_apply_of_pos hx]; rfl
  have hw_notMem : ∀ (x : Fin n) (hx : x ∉ S),
      w x = ⟨b x, (hb_lt_of_notS x hx).2⟩ := fun x hx ↦ by
    dsimp [w]; rw [Equiv.sumCompl_symm_apply_of_neg hx]; rfl
  have hw123 : w.Avoids123 := by
    rw [avoids123_iff_exists_two_strictAntiOn]
    refine ⟨(S : Set (Fin n)), fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
    · rw [hw_mem x hx, hw_mem y hy]; exact antiBijection_strictAnti S Vcᶜ hSV hxy
    · rw [hw_notMem x hx, hw_notMem y hy]
      exact hanti_notS (show (⟨x, Finset.mem_compl.mpr hx⟩ : (Sᶜ : Finset (Fin n))) <
        ⟨y, Finset.mem_compl.mpr hy⟩ from hxy)
  have hcard_ioi : ∀ (z k : Fin n),
      (∀ y ∈ Sᶜ, y < k → z < w y) → (∀ s ∈ S, s < k → z < w s) →
      k.val ≤ (Finset.Ioi z).card := fun z k hy_gt hs_gt ↦ by
    have hdisj : Disjoint (Vc.filter (z < ·)) (Vcᶜ.filter (z < ·)) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦
        (Finset.mem_compl.mp (Finset.mem_filter.mp h2).1) (Finset.mem_filter.mp h1).1
    have hsub : Vc.filter (z < ·) ∪ Vcᶜ.filter (z < ·) ⊆ Finset.Ioi z := fun v hv ↦ by
      rcases Finset.mem_union.mp hv with h1 | h2
      · exact Finset.mem_Ioi.mpr (Finset.mem_filter.mp h1).2
      · exact Finset.mem_Ioi.mpr (Finset.mem_filter.mp h2).2
    have hle1 : (Sᶜ.filter (· < k)).card ≤ (Vc.filter (z < ·)).card := by
      refine Finset.card_le_card_of_injOn (fun y ↦ w y) (fun y hy ↦ ?_)
        (fun _ _ _ _ h ↦ w.injective h)
      rcases Finset.mem_filter.mp hy with ⟨hySc, hyk⟩
      refine Finset.mem_filter.mpr ⟨?_, hy_gt y hySc hyk⟩
      change w y ∈ Vc; rw [hw_notMem y (Finset.mem_compl.mp hySc)]
      exact Finset.mem_image.mpr ⟨⟨y, hySc⟩, Finset.mem_attach _ _, rfl⟩
    have hle2 : (S.filter (· < k)).card ≤ (Vcᶜ.filter (z < ·)).card := by
      refine Finset.card_le_card_of_injOn (fun s ↦ w s) (fun s hs ↦ ?_)
        (fun _ _ _ _ h ↦ w.injective h)
      rcases Finset.mem_filter.mp hs with ⟨hsS, hsk⟩
      refine Finset.mem_filter.mpr ⟨?_, hs_gt s hsS hsk⟩
      change w s ∈ Vcᶜ; rw [hw_mem s hsS]
      exact (antiBijection S Vcᶜ hSV ⟨s, hsS⟩).2
    have hsum : (Sᶜ.filter (· < k)).card + (S.filter (· < k)).card = k.val := by
      have h1 : (Sᶜ.filter (· < k)).card = ((Finset.Iio k).filter (· ∉ S)).card := by
        congr 1; ext a; simp [and_comm]
      have h2 : (S.filter (· < k)).card = ((Finset.Iio k).filter (· ∈ S)).card := by
        congr 1; ext a; simp [and_comm]
      rw [h1, h2, add_comm, Finset.card_filter_add_card_filter_not, Fin.card_Iio]
    have hcard_union :=
      (Finset.card_union_of_disjoint hdisj).symm.trans_le (Finset.card_le_card hsub)
    omega
  have hlr_eq : lrMinFinset w = S := by
    ext j; rw [mem_lrMinFinset]
    by_cases hjS : j ∈ S
    · simp only [hjS, iff_true]
      rw [hw123.isLRMin_iff_le_rev, Fin.le_def, Fin.val_rev]
      have h1 := hcard_ioi (w j) j
        (fun y hySc hyj ↦ by
          by_contra! hle
          have hy_lt : y.val < j.val := Fin.lt_def.mp hyj
          have hy_pos : 0 < (w y).val := by
            rw [hw_notMem y (Finset.mem_compl.mp hySc)]
            dsimp only
            have := hb_lb y; have := j.isLt; omega
          let z₀ : Fin n := ⟨(w y).val - 1, by omega⟩
          have h2 := hcard_ioi z₀ ⟨y.val + 1, by omega⟩
            (fun z hzSc hzy ↦ by
              have hzy0 : z.val < y.val + 1 := Fin.lt_def.mp hzy
              have hzy' : z ≤ y := Fin.le_def.mpr (by omega)
              have hwyz : w y ≤ w z := by
                rcases eq_or_lt_of_le hzy' with rfl | hlt_zy
                · exact le_rfl
                · rw [hw_notMem z (Finset.mem_compl.mp hzSc),
                    hw_notMem y (Finset.mem_compl.mp hySc)]
                  exact (hanti_notS (show (⟨z, hzSc⟩ : (Sᶜ : Finset (Fin n))) <
                    ⟨y, hySc⟩ from hlt_zy)).le
              exact (Fin.lt_def.mpr (by dsimp [z₀]; omega)).trans_le hwyz)
            (fun s hsS hsy ↦ by
              have hsy0 : s.val < y.val + 1 := Fin.lt_def.mp hsy
              have hsy' : s < y := by
                have hne : s ≠ y := fun h ↦ Finset.mem_compl.mp hySc (h ▸ hsS)
                exact lt_of_le_of_ne (Fin.le_def.mpr (by omega)) hne
              have hwjs : w j < w s := by
                rw [hw_mem s hsS, hw_mem j hjS]
                exact antiBijection_strictAnti S Vcᶜ hSV (hsy'.trans hyj)
              exact ((Fin.lt_def.mpr (by dsimp [z₀]; omega)).trans_le hle).trans hwjs)
          rw [Fin.card_Ioi] at h2
          dsimp [z₀] at h2
          rw [hw_notMem y (Finset.mem_compl.mp hySc)] at h2
          dsimp only at h2
          have := hb_lb y; have := y.isLt; omega)
        (fun s hsS hsj ↦ by
          rw [hw_mem s hsS, hw_mem j hjS]; exact antiBijection_strictAnti S Vcᶜ hSV hsj)
      rw [Fin.card_Ioi] at h1; omega
    · simp only [hjS, iff_false]
      have hj0 : 0 < j.val := (hb_lt_of_notS j hjS).1
      let T := S.filter (· < j)
      have hTne : T.Nonempty :=
        ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨by simp [S], Fin.lt_def.mpr hj0⟩⟩
      set s := T.max' hTne
      have hsmem := Finset.mem_filter.mp (Finset.max'_mem T hTne)
      intro hlr
      have hwjs : w j < w s := (isLRMin_def w j).mp hlr s hsmem.2
      have h1 := hcard_ioi (w j) j
        (fun y hySc hyj ↦ by
          rw [hw_notMem y (Finset.mem_compl.mp hySc), hw_notMem j hjS]
          exact hanti_notS (show (⟨y, hySc⟩ : (Sᶜ : Finset (Fin n))) <
            ⟨j, Finset.mem_compl.mpr hjS⟩ from hyj))
        (fun t htS htj ↦ by
          have hts : t ≤ s := Finset.le_max' T t (Finset.mem_filter.mpr ⟨htS, htj⟩)
          rcases eq_or_lt_of_le hts with rfl | hlt
          · exact hwjs
          · exact hwjs.trans (by
              rw [hw_mem s hsmem.1, hw_mem t htS]
              exact antiBijection_strictAnti S Vcᶜ hSV hlt))
      rw [Fin.card_Ioi, hw_notMem j hjS] at h1
      dsimp only at h1
      have := hb_lb j; have := j.isLt; omega
  have hseq : rotemSeq w = b := by
    ext i; rcases i with ⟨m, hm⟩
    induction m with
    | zero => rw [rotemSeq_zero, hb0 hm]
    | succ m ih =>
      rw [rotemSeq_succ w hm]
      by_cases hlr : w.IsLRMin ⟨m + 1, hm⟩
      · simp only [hlr, ↓reduceIte]
        rw [ih (by omega)]
        have hmemS : (⟨m + 1, hm⟩ : Fin n) ∈ S := hlr_eq ▸ (mem_lrMinFinset w _).mpr hlr
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel] at hmemS
        exact hmemS.symm
      · simp only [hlr, ↓reduceIte]
        have hnotS : (⟨m + 1, hm⟩ : Fin n) ∉ S := fun hmem ↦
          hlr ((mem_lrMinFinset w _).mp (hlr_eq.symm ▸ hmem))
        rw [hw_notMem _ hnotS]
  exact ⟨w, hw123, hseq⟩

/-- Inverse map of `rotemDyckWordEquiv` reconstructing the unique `123`-avoiding permutation from
the height sequence of a Dyck word of semilength `n`. -/
noncomputable def ofRotemDyckWord {n : ℕ} (p : {p : DyckWord // p.semilength = n}) :
    {ω : Perm (Fin n) // ω.AvoidsPattern perm123} :=
  have hlen : (runHeights p.1.toList n).length = n := by
    rw [length_runHeights]; exact p.2
  let b : Fin n → ℕ := fun i ↦ (runHeights p.1.toList n)[i.val]'(by omega)
  have hprops := runHeights_properties p.1.toList n p.1.count_D_le_count_U (le_of_eq p.2)
  have hb0 : ∀ hn : 0 < n, b ⟨0, hn⟩ = n := fun hn ↦ by
    have hne : p.1.toList ≠ [] := by
      rw [← List.length_pos_iff, ← p.1.two_mul_semilength_eq_length, p.2]; omega
    exact hprops.2.2.2 hne (by omega) (p.1.head_eq_U hne)
  have hb_anti : ∀ (i : ℕ) (hi : i + 1 < n), b ⟨i + 1, hi⟩ ≤ b ⟨i, by omega⟩ := fun i hi ↦
    (List.pairwise_iff_getElem.mp hprops.2.1) i (i + 1) (by omega) (by omega) (by omega)
  have hb_lb : ∀ i : Fin n, n - i.val ≤ b i := fun i ↦ hprops.2.2.1 i.val (by omega)
  let res := permOfValidRotemSeq b hb0 hb_anti hb_lb
  ⟨res.1, (avoids123_iff_avoidsPattern_perm123 res.1).mp res.2.1⟩

/-- Explicit bijection between `123`-avoiding permutations of `Fin n` and Dyck words of semilength
`n` via the complement-conjugated Rotem construction. -/
noncomputable def rotemDyckWordEquiv (n : ℕ) :
    {ω : Perm (Fin n) // ω.AvoidsPattern perm123} ≃ {p : DyckWord // p.semilength = n} where
  toFun ω := rotemDyckWord ω.1
  invFun p := ofRotemDyckWord p
  left_inv ω := by
    ext1
    have hw := (avoids123_iff_avoidsPattern_perm123 ω.1).mpr ω.2
    have hlist := rotemDyckWord_toList_eq_unclamped ω.2
    have hrun := runHeights_rotemPrefixSteps (unclampedPrev (rotemSeq ω.1)) n rfl
      (fun i hi ↦ by
        cases i with
        | zero =>
          by_cases h0 : 0 < n <;> simp [unclampedPrev, h0, rotemSeq_le_n]
        | succ i =>
          simp only [unclampedPrev, show i < n by omega, show i + 1 < n by omega, ↓reduceDIte]
          exact rotemSeq_succ_le hw (by omega))
      (List.replicate (unclampedPrev (rotemSeq ω.1) n) D)
    set u := (ofRotemDyckWord (rotemDyckWord ω.1)).1
    have hseq_eq : rotemSeq u = rotemSeq ω.1 := by
      dsimp only [u, ofRotemDyckWord]
      rw [(permOfValidRotemSeq _ _ _ _).2.2]
      ext i
      have hi : i.val < (runHeights (rotemDyckWord ω.1).1.toList n).length := by
        rw [length_runHeights]
        change i.val < (rotemDyckWord ω.1).1.semilength
        rw [(rotemDyckWord ω.1).2]; exact i.isLt
      have hrun' : runHeights (rotemDyckWord ω.1).1.toList n =
          List.ofFn (fun k : Fin n ↦ unclampedPrev (rotemSeq ω.1) (k.val + 1)) ++
            runHeights (List.replicate (unclampedPrev (rotemSeq ω.1) n) D)
              (unclampedPrev (rotemSeq ω.1) n) := by
        rw [hlist]; exact hrun
      have hget_opt :
          (runHeights (rotemDyckWord ω.1).1.toList n)[i.val]? = some (rotemSeq ω.1 i) := by
        rw [hrun', List.getElem?_append_left (by simp), List.getElem?_ofFn]
        simp [unclampedPrev]
      exact Option.some.inj (by rw [← List.getElem?_eq_getElem hi, hget_opt])
    have hw2 := (avoids123_iff_avoidsPattern_perm123 u).mpr
      (ofRotemDyckWord (rotemDyckWord ω.1)).2
    have hlr_eq : lrMinFinset u = lrMinFinset ω.1 := by
      ext j; rw [mem_lrMinFinset, mem_lrMinFinset]
      rcases j with ⟨_ | m, hm⟩
      · simp [isLRMin_zero _ hm]
      · rw [isLRMin_succ_iff_rotemSeq_eq hw2 hm, isLRMin_succ_iff_rotemSeq_eq hw hm, hseq_eq]
    refine hw2.eq_of_lrMinFinset_eq hw hlr_eq fun j hj ↦ ?_
    have hcompl_eq : ∀ x ∈ (lrMinFinset u)ᶜ, u x = ω.1 x := fun x hx ↦ by
      have hx1 : ¬ u.IsLRMin x := by simpa using hx
      have hx2 : ¬ ω.1.IsLRMin x := by rw [← mem_lrMinFinset, ← hlr_eq]; simpa using hx
      rcases x with ⟨_ | m, hm⟩
      · exact absurd (isLRMin_zero _ hm) hx1
      · apply Fin.ext
        have h1 := rotemSeq_succ u hm; have h2 := rotemSeq_succ ω.1 hm
        simp only [hx1, hx2, ↓reduceIte] at h1 h2
        rw [← h1, ← h2, hseq_eq]
    have himg : (lrMinFinset u).image u = (lrMinFinset ω.1).image ω.1 := by
      have hmem (v : Perm (Fin n)) (y : Fin n) :
          y ∈ (lrMinFinset v).image v ↔ y ∉ (lrMinFinset v)ᶜ.image v := by
        simp only [Finset.mem_image, Finset.mem_compl, mem_lrMinFinset]
        refine ⟨fun ⟨a, ha, hay⟩ ⟨b, hb, hby⟩ ↦ hb (v.injective (hby.trans hay.symm) ▸ ha),
          fun hy ↦ ⟨v.symm y, ?_, Equiv.apply_symm_apply v y⟩⟩
        by_contra h; exact hy ⟨v.symm y, h, Equiv.apply_symm_apply v y⟩
      ext y; rw [hmem, hmem, Finset.image_congr hcompl_eq, hlr_eq]
    set S := lrMinFinset u
    have hcardS : #(S.image u) = #S := Finset.card_image_of_injective S u.injective
    have hemb (v : Perm (Fin n)) (hv : StrictAntiOn v (S : Set (Fin n)))
        (hi : S.image v = S.image u) :
        (fun r : Fin #S ↦ v (S.orderEmbOfFin rfl r.rev)) = (S.image u).orderEmbOfFin hcardS :=
      Finset.orderEmbOfFin_unique hcardS
        (fun r ↦ hi ▸ Finset.mem_image_of_mem v (Finset.orderEmbOfFin_mem S rfl r.rev))
        (fun _ _ hab ↦ hv (Finset.orderEmbOfFin_mem S rfl _) (Finset.orderEmbOfFin_mem S rfl _)
          ((S.orderEmbOfFin rfl).strictMono (Fin.rev_lt_rev.mpr hab)))
    have himg' : S.image ω.1 = S.image u := by convert himg.symm using 2
    have hfun := (hemb u (strictAntiOn_lrMinFinset u) rfl).trans
      (hemb ω.1 (hlr_eq ▸ strictAntiOn_lrMinFinset ω.1) himg').symm
    let r := (S.orderIsoOfFin rfl).symm ⟨j, hj⟩
    have hj_eq : S.orderEmbOfFin rfl r.rev.rev = j := by
      rw [Fin.rev_rev, ← Finset.coe_orderIsoOfFin_apply]; simp [r]
    simpa only [hj_eq] using congrFun hfun r.rev
  right_inv p := by
    ext1; apply DyckWord.ext
    have hhd : p.1.toList.count D = n := by rw [← p.1.count_U_eq_count_D]; exact p.2
    obtain ⟨f, hf0, _, hfget, hl_eq⟩ := rotemSteps_of_runHeights p.1.toList n hhd
    have hseq : rotemSeq (ofRotemDyckWord p).1 = fun i : Fin n ↦ f (i.val + 1) := by
      dsimp only [ofRotemDyckWord]; rw [(permOfValidRotemSeq _ _ _ _).2.2]
      ext i; exact (hfget i.val (by change i.val < p.1.semilength; rw [p.2]; exact i.isLt)).symm
    have hU_p : p.1.toList.count U = n := p.2
    rw [rotemDyckWord_toList_eq_unclamped (ofRotemDyckWord p).2, hl_eq, hU_p]
    have hprev : ∀ k ≤ n, unclampedPrev (rotemSeq (ofRotemDyckWord p).1) k = f k := fun k hk ↦ by
      cases k with
      | zero => exact hf0.symm
      | succ i => simp [unclampedPrev, show i < n by omega, hseq]
    rw [rotemPrefixSteps_congr _ _ n hprev, hprev n le_rfl]

@[simp]
theorem rotemDyckWordEquiv_apply {n : ℕ} (ω : {ω : Perm (Fin n) // ω.AvoidsPattern perm123}) :
    rotemDyckWordEquiv n ω = rotemDyckWord ω.1 := by rfl

@[simp]
theorem rotemDyckWordEquiv_symm_apply {n : ℕ} (p : {p : DyckWord // p.semilength = n}) :
    (rotemDyckWordEquiv n).symm p = ofRotemDyckWord p := by rfl

end RotemBijection

/-! ### Avoidance of `dudu` factors and sortable-permutation bijection -/

section DuduAvoidance

/-- A Dyck word avoids `dudu` if `[D, U, D, U]` does not occur as a contiguous factor (infix) of
its step list. -/
def AvoidsDudu (p : DyckWord) : Prop :=
  ¬ [D, U, D, U] <:+: p.toList

/-- Decidability of `AvoidsDudu` via infix search on the underlying step list. -/
instance instDecidablePredAvoidsDudu : DecidablePred AvoidsDudu := fun p ↦
  inferInstanceAs (Decidable (¬ [D, U, D, U] <:+: p.toList))

theorem avoidsDudu_def (p : DyckWord) :
    AvoidsDudu p ↔ ¬ [D, U, D, U] <:+: p.toList := by rfl

@[simp, grind =]
theorem avoidsDudu_iff (p : DyckWord) :
    AvoidsDudu p ↔ ¬ [D, U, D, U] <:+: p.toList := by rfl

private def hasDudu : List DyckStep → Bool
  | [] => false
  | D :: U :: D :: U :: _ => true
  | _ :: xs => hasDudu xs

private theorem hasDudu_cons (s : DyckStep) (l : List DyckStep) :
    hasDudu l = true → hasDudu (s :: l) = true := by
  rcases s with _ | _
  · exact id
  · rcases l with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩⟩ <;> simp [hasDudu]

private theorem hasDudu_eq_true_iff (l : List DyckStep) :
    hasDudu l = true ↔ [D, U, D, U] <:+: l := by
  constructor
  · fun_induction hasDudu l with
    | case1 => simp
    | case2 => intro _; exact ⟨[], _, rfl⟩
    | case3 _ _ _ ih => intro h; obtain ⟨l₁, l₂, rfl⟩ := ih h; exact ⟨_ :: l₁, l₂, rfl⟩
  · rintro ⟨l₁, l₂, rfl⟩
    induction l₁ with
    | nil => simp [hasDudu]
    | cons s xs ih => exact hasDudu_cons s _ ih

private theorem hasDudu_replicate_D : ∀ m : ℕ, hasDudu (List.replicate m D) = false
  | 0 => rfl
  | 1 => rfl
  | m + 2 => hasDudu_replicate_D (m + 1)

private theorem hasDudu_replicate_D_cons_U (d : ℕ) (rest : List DyckStep) :
    hasDudu (List.replicate (d + 1) D ++ U :: rest) = hasDudu (D :: U :: rest) := by
  induction d with
  | zero => rfl
  | succ d ih => exact ih

private theorem hasDudu_D_cons_U_iff (rest : List DyckStep) :
    hasDudu (D :: U :: rest) = true ↔ (∃ rest', rest = D :: U :: rest') ∨ hasDudu rest = true := by
  rcases rest with _ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩ <;> simp [hasDudu]

private def rotemStepsFrom (f : ℕ → ℕ) (n : ℕ) : ℕ → List DyckStep
  | k =>
    if _hk : k < n then
      List.replicate (f k - f (k + 1)) D ++ U :: rotemStepsFrom f n (k + 1)
    else
      List.replicate (f n) D
termination_by k => n - k

private theorem rotemStepsFrom_zero_eq (f : ℕ → ℕ) (n : ℕ) :
    rotemStepsFrom f n 0 = rotemPrefixSteps f n ++ List.replicate (f n) D := by
  have haux : ∀ m ≤ n, rotemPrefixSteps f (n - m) ++ rotemStepsFrom f n (n - m) =
      rotemPrefixSteps f n ++ List.replicate (f n) D := fun m hm ↦ by
    induction m with
    | zero => rw [Nat.sub_zero, rotemStepsFrom]; simp
    | succ m ih =>
      have hlt : n - (m + 1) < n := by omega
      have hsucc : n - (m + 1) + 1 = n - m := by omega
      rw [rotemStepsFrom]; simp only [hlt, ↓reduceDIte, hsucc]
      have hstep : rotemPrefixSteps f (n - m) =
          rotemPrefixSteps f (n - (m + 1)) ++
            List.replicate (f (n - (m + 1)) - f (n - m)) D ++ [U] := by
        rw [← hsucc, rotemPrefixSteps]
      rw [← ih (by omega), hstep, List.append_assoc, List.append_assoc, List.singleton_append]
  simpa [rotemPrefixSteps] using haux n le_rfl

private theorem rotemStepsFrom_eq_D_cons_U_iff (f : ℕ → ℕ) {n m : ℕ} (hm : m < n)
    (hle : f (m + 1) ≤ f m) :
    (∃ rest', rotemStepsFrom f n m = D :: U :: rest') ↔ f m = f (m + 1) + 1 := by
  rw [rotemStepsFrom]; simp only [hm, ↓reduceDIte]
  cases hd : f m - f (m + 1) with
  | zero =>
    simp only [List.replicate_zero, List.nil_append]
    exact ⟨fun ⟨rest', h⟩ ↦ by cases rest' <;> simp at h, fun h ↦ by omega⟩
  | succ d =>
    cases d with
    | zero =>
      simp only [List.replicate_succ, List.replicate_zero, List.singleton_append]
      exact ⟨fun _ ↦ by omega, fun _ ↦ ⟨_, rfl⟩⟩
    | succ d =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq,
        reduceCtorEq, and_false, false_and, exists_false, false_iff]
      omega

private theorem hasDudu_rotemStepsFrom_iff (f : ℕ → ℕ) (n : ℕ)
    (hf : ∀ i < n, f (i + 1) ≤ f i) (k : ℕ) (hk : k ≤ n) :
    hasDudu (rotemStepsFrom f n k) = true ↔
      ∃ j, k ≤ j ∧ j + 1 < n ∧ f (j + 1) < f j ∧ f (j + 1) = f (j + 2) + 1 := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
  induction d generalizing k with
  | zero =>
    have hkn : k = n := by omega
    subst hkn; rw [rotemStepsFrom]
    simp only [lt_irrefl, ↓reduceDIte, hasDudu_replicate_D, Bool.false_eq_true,
      false_iff, not_exists, not_and]
    intro j hkj hj1; omega
  | succ d ih =>
    have hkn : k < n := by omega
    rw [rotemStepsFrom]; simp only [hkn, ↓reduceDIte]
    by_cases hlt : f (k + 1) < f k
    · obtain ⟨d₀, hd₀⟩ := Nat.exists_eq_add_of_le (show 1 ≤ f k - f (k + 1) by omega)
      rw [show f k - f (k + 1) = d₀ + 1 by omega, hasDudu_replicate_D_cons_U,
        hasDudu_D_cons_U_iff, ih (k + 1) (by omega) (by omega)]
      by_cases hk1 : k + 1 < n
      · rw [rotemStepsFrom_eq_D_cons_U_iff f hk1 (hf (k + 1) hk1)]
        refine ⟨?_, ?_⟩
        · rintro (h2 | ⟨j, hkj, hj1, h1, h2⟩)
          · exact ⟨k, le_rfl, hk1, hlt, h2⟩
          · exact ⟨j, by omega, hj1, h1, h2⟩
        · rintro ⟨j, hkj, hj1, h1, h2⟩
          rcases eq_or_lt_of_le hkj with rfl | hlt_j
          · exact Or.inl h2
          · exact Or.inr ⟨j, by omega, hj1, h1, h2⟩
      · have hnone : ¬ ∃ rest', rotemStepsFrom f n (k + 1) = D :: U :: rest' := by
          rw [rotemStepsFrom]; simp only [hk1, ↓reduceDIte]
          rintro ⟨rest', hrest⟩
          have hcnt := congrArg (List.count U) hrest
          simp [List.count_replicate] at hcnt
        simp only [hnone, false_or]
        exact ⟨fun ⟨j, hkj, hj1, h1, h2⟩ ↦ ⟨j, by omega, hj1, h1, h2⟩,
          fun ⟨j, hkj, hj1, _, _⟩ ↦ by omega⟩
    · have h0 : f k - f (k + 1) = 0 := by have := hf k hkn; omega
      rw [h0, List.replicate_zero, List.nil_append]
      change hasDudu (rotemStepsFrom f n (k + 1)) = true ↔ _
      rw [ih (k + 1) (by omega) (by omega)]
      refine ⟨fun ⟨j, hkj, hj1, h1, h2⟩ ↦ ⟨j, by omega, hj1, h1, h2⟩,
        fun ⟨j, hkj, hj1, h1, h2⟩ ↦ ?_⟩
      rcases eq_or_lt_of_le hkj with rfl | hlt_j
      · exact absurd h1 hlt
      · exact ⟨j, by omega, hj1, h1, h2⟩

/-- For a `123`-avoiding permutation `ω`, the Dyck word `(rotemDyckWord ω).1` avoids `dudu` if and
only if `ω` avoids the bivincular mesh pattern `132*`. -/
theorem rotemDyckWord_avoidsDudu_iff {n : ℕ} {ω : Perm (Fin n)}
    (h123 : ω.AvoidsPattern perm123) :
    AvoidsDudu (rotemDyckWord ω).1 ↔ ω.AvoidsMeshPattern perm132Star := by
  have hw := (avoids123_iff_avoidsPattern_perm123 ω).mpr h123
  rw [avoidsDudu_def, rotemDyckWord_toList_eq_unclamped h123,
    ← rotemStepsFrom_zero_eq, ← hasDudu_eq_true_iff,
    hasDudu_rotemStepsFrom_iff (unclampedPrev (rotemSeq ω)) n (fun i hi ↦ by
      cases i with
      | zero => by_cases h0 : 0 < n <;> simp [unclampedPrev, h0, rotemSeq_le_n]
      | succ i =>
        simp only [unclampedPrev, show i < n by omega, show i + 1 < n by omega, ↓reduceDIte]
        exact rotemSeq_succ_le hw (by omega)) 0 (Nat.zero_le n)]
  have hnot_iff : (∃ j, 0 ≤ j ∧ j + 1 < n ∧
      unclampedPrev (rotemSeq ω) (j + 1) < unclampedPrev (rotemSeq ω) j ∧
      unclampedPrev (rotemSeq ω) (j + 1) = unclampedPrev (rotemSeq ω) (j + 2) + 1) ↔
      ¬ ω.AvoidsMeshPattern perm132Star := by
    rw [avoidsMeshPattern_perm132Star_iff_no_adj_not_isLRMin ω]
    push Not
    constructor
    · rintro ⟨j, _, hj, h1, h2⟩
      cases j with
      | zero => simp [unclampedPrev, show 0 < n by omega, rotemSeq_zero] at h1
      | succ m =>
        simp only [unclampedPrev, show m < n by omega, show m + 1 < n by omega,
          hj, ↓reduceDIte] at h1 h2
        have hfin : (⟨m + 1 + 1, hj⟩ : Fin n) = ⟨m + 2, hj⟩ := rfl
        rw [hfin] at h2
        have hnot1 : ¬ ω.IsLRMin ⟨m + 1, by omega⟩ := fun hlr ↦
          h1.ne ((isLRMin_succ_iff_rotemSeq_eq hw (by omega)).mp hlr)
        have hnot2 : ¬ ω.IsLRMin ⟨m + 2, hj⟩ := fun hlr ↦ by
          have heq : rotemSeq ω ⟨m + 2, hj⟩ = rotemSeq ω ⟨m + 1, by omega⟩ :=
            (isLRMin_succ_iff_rotemSeq_eq hw hj).mp hlr
          omega
        have hval1 : rotemSeq ω ⟨m + 1, by omega⟩ = (ω ⟨m + 1, by omega⟩).val := by
          rw [rotemSeq_succ ω (by omega)]; simp [hnot1]
        have hval2 : rotemSeq ω ⟨m + 2, hj⟩ = (ω ⟨m + 2, hj⟩).val := by
          rw [rotemSeq_succ ω hj]; simp [hnot2]
        refine ⟨m + 1, hj, hnot1, hnot2, ?_⟩
        rw [hfin]
        omega
    · rintro ⟨j, hj, hnot1, hnot2, hadj⟩
      cases j with
      | zero => exact absurd (isLRMin_zero ω (by omega)) hnot1
      | succ m =>
        refine ⟨m + 1, Nat.zero_le _, hj, ?_, ?_⟩
        · simp only [unclampedPrev, show m < n by omega, show m + 1 < n by omega, ↓reduceDIte]
          exact rotemSeq_succ_lt_of_not_isLRMin hw (by omega) hnot1
        · simp only [unclampedPrev, show m + 1 < n by omega, hj, ↓reduceDIte]
          have hfin : (⟨m + 1 + 1, hj⟩ : Fin n) = ⟨m + 2, hj⟩ := rfl
          rw [hfin]
          rw [hfin] at hadj
          have h1 := rotemSeq_succ ω (by omega : m + 1 < n)
          have h2 : rotemSeq ω ⟨m + 2, hj⟩ = (ω ⟨m + 2, hj⟩).val := by
            rw [rotemSeq_succ ω hj]; simp [hnot2]
          simp only [hnot1, ↓reduceIte] at h1
          omega
  rw [← not_iff_not, not_not]
  exact hnot_iff

/-- Fintype instance on `dudu`-avoiding Dyck words of semilength `n`. -/
scoped instance instFintypeDyckWordSemilengthAvoidsDudu (n : ℕ) :
    Fintype {p : DyckWord // p.semilength = n ∧ AvoidsDudu p} :=
  Fintype.ofEquiv {p : {p : DyckWord // p.semilength = n} // AvoidsDudu p.1}
    { toFun := fun p ↦ ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun p ↦ ⟨⟨p.1, p.2.1⟩, p.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Explicit bijection between `(132, 321)`-sortable permutations of `Fin n` and `dudu`-avoiding
Dyck words of semilength `n`. -/
noncomputable def sort132_321_equiv_dyckWord_avoidsDudu (n : ℕ) :
    {ω : Perm (Fin n) // ω ∈ pairMachineSortable n perm132 perm321} ≃
      {p : DyckWord // p.semilength = n ∧ AvoidsDudu p} :=
  let e1 : {ω : Perm (Fin n) // ω ∈ pairMachineSortable n perm132 perm321} ≃
      {ω : {ω : Perm (Fin n) // ω.AvoidsPattern perm123} //
        ω.1.AvoidsMeshPattern perm132Star} :=
    { toFun := fun ω ↦ by
        have hmem : ω.1 ∈ Finset.univ.filter fun τ : Perm (Fin n) ↦
            τ.AvoidsPattern perm123 ∧ τ.AvoidsMeshPattern perm132Star :=
          sort132_321_eq_avoids_perm123_perm132Star n ▸ ω.2
        rw [Finset.mem_filter] at hmem
        exact ⟨⟨ω.1, hmem.2.1⟩, hmem.2.2⟩
      invFun := fun ω ↦ ⟨ω.1.1, by
        have hmem : ω.1.1 ∈ Finset.univ.filter fun τ : Perm (Fin n) ↦
            τ.AvoidsPattern perm123 ∧ τ.AvoidsMeshPattern perm132Star :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ω.1.2, ω.2⟩
        exact (sort132_321_eq_avoids_perm123_perm132Star n).symm ▸ hmem⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let e2 : {ω : {ω : Perm (Fin n) // ω.AvoidsPattern perm123} //
        ω.1.AvoidsMeshPattern perm132Star} ≃
      {p : {p : DyckWord // p.semilength = n} // AvoidsDudu p.1} :=
    Equiv.subtypeEquiv (rotemDyckWordEquiv n) fun ω ↦
      (rotemDyckWord_avoidsDudu_iff ω.2).symm
  let e3 : {p : {p : DyckWord // p.semilength = n} // AvoidsDudu p.1} ≃
      {p : DyckWord // p.semilength = n ∧ AvoidsDudu p} :=
    { toFun := fun p ↦ ⟨p.1.1, p.1.2, p.2⟩
      invFun := fun p ↦ ⟨⟨p.1, p.2.1⟩, p.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  (e1.trans e2).trans e3

/-- The number of `(132, 321)`-sortable permutations of `Fin n` equals the number of
`dudu`-avoiding Dyck words of semilength `n`. -/
theorem card_sort132_321_eq_card_dyckWord_avoidsDudu (n : ℕ) :
    (pairMachineSortable n perm132 perm321).card =
      Fintype.card {p : DyckWord // p.semilength = n ∧ AvoidsDudu p} := by
  rw [← Fintype.card_coe (pairMachineSortable n perm132 perm321),
    Fintype.card_congr (sort132_321_equiv_dyckWord_avoidsDudu n)]

end DuduAvoidance

end Papers.arxiv_2308_09344

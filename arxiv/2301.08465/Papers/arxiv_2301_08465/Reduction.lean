module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Tang, "Hinged-rulers fold in
   $2-\Theta(\frac{1}{2^{n/4}})$", arXiv:2301.08465 (v2), https://arxiv.org/abs/2301.08465v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08465.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Adjacent-Pair Merge Reduction for Hinged Rulers

Reduction of an arbitrary hinged-ruler segment sequence `a ∈ [0, 1]^n` to a sequence
`b ∈ [0, 1]^n` with `stepCover a ≤ stepCover b` and `1 < bᵢ + bᵢ₊₁` for all adjacent pairs,
obtained by repeatedly merging an adjacent pair whose sum is at most `1` and appending `1` at the
end.

## Main declarations

- `Papers.arxiv_2301_08465.mergePair`: merges `aᵢ` and `aᵢ₊₁` and appends a trailing `1`.
- `Papers.arxiv_2301_08465.mergePair_mem_unitCube`: `mergePair` stays in `[0, 1]^n` when
  `aᵢ + aᵢ₊₁ ≤ 1`.
- `Papers.arxiv_2301_08465.sum_mergePair`: `mergePair` increases the total sum by `1`.
- `Papers.arxiv_2301_08465.stepCover_le_mergePair`: `mergePair` does not decrease `stepCover`.
- `Papers.arxiv_2301_08465.exists_reduced_adjacent_gt_one`: every `a ∈ [0, 1]^n` reduces to
  some `b ∈ [0, 1]^n` with `stepCover a ≤ stepCover b` and all adjacent pairs summing above `1`.

## Source correspondence

Formalizes the adjacent-pair reduction at the start of Section 2 (`stepcover.tex:99-102`) of
Colin Tang (`arXiv:2301.08465v2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_08465

/-- Merge the adjacent pair `(aᵢ, aᵢ₊₁)` into `aᵢ + aᵢ₊₁`, shift subsequent entries left, and
append `1` at the last coordinate. -/
def mergePair {n : ℕ} (a : Fin n → ℝ) (i : Fin n) (hi : (i : ℕ) + 1 < n) : Fin n → ℝ :=
  fun j ↦
    if (j : ℕ) < i then a j
    else if (j : ℕ) = i then a i + a ⟨(i : ℕ) + 1, hi⟩
    else if hj : (j : ℕ) + 1 < n then a ⟨(j : ℕ) + 1, hj⟩
    else 1

theorem mergePair_def {n : ℕ} :
    @mergePair n = fun (a : Fin n → ℝ) (i : Fin n) (hi : (i : ℕ) + 1 < n) (j : Fin n) ↦
      if (j : ℕ) < i then a j
      else if (j : ℕ) = i then a i + a ⟨(i : ℕ) + 1, hi⟩
      else if hj : (j : ℕ) + 1 < n then a ⟨(j : ℕ) + 1, hj⟩
      else 1 := by
  ext a i hi j
  simp only [mergePair]

@[simp]
theorem mergePair_apply {n : ℕ} (a : Fin n → ℝ) (i : Fin n) (hi : (i : ℕ) + 1 < n) (j : Fin n) :
    mergePair a i hi j =
      if (j : ℕ) < i then a j
      else if (j : ℕ) = i then a i + a ⟨(i : ℕ) + 1, hi⟩
      else if hj : (j : ℕ) + 1 < n then a ⟨(j : ℕ) + 1, hj⟩
      else 1 := by
  simp only [mergePair]

/-- Merging an adjacent pair with sum at most `1` keeps all segment lengths in `[0, 1]`. -/
theorem mergePair_mem_unitCube {n : ℕ} {a : Fin n → ℝ} (ha : a ∈ unitCube n)
    (i : Fin n) (hi : (i : ℕ) + 1 < n) (hsum : a i + a ⟨(i : ℕ) + 1, hi⟩ ≤ 1) :
    mergePair a i hi ∈ unitCube n := by
  rw [mem_unitCube_iff] at ha ⊢
  intro j
  rw [mergePair_apply]
  split_ifs with hlt heq hj
  · exact ha j
  · exact ⟨add_nonneg (ha i).1 (ha ⟨(i : ℕ) + 1, hi⟩).1, hsum⟩
  · exact ha ⟨(j : ℕ) + 1, hj⟩
  · exact ⟨zero_le_one, le_rfl⟩

private lemma sum_prefix_merge_eq {m : ℕ} {i : Fin (m + 1)} (hi : (i : ℕ) + 1 < m + 1)
    {k : ℕ} (hik : (i : ℕ) + 1 < k) (hkn : k ≤ m + 1)
    (f g : Fin (m + 1) → ℝ)
    (hlt : ∀ j : Fin m, (j : ℕ) < i → g j.castSucc = f j.castSucc)
    (heq : g i = f i + f ⟨(i : ℕ) + 1, hi⟩)
    (hgt : ∀ j : Fin m, (i : ℕ) < j → g j.castSucc = f j.succ) :
    (∑ j : Fin (m + 1), if (j : ℕ) < k - 1 then g j else 0) =
      ∑ r : Fin (m + 1), if (r : ℕ) < k then f r else 0 := by
  rw [Fin.sum_univ_castSucc]
  have hlast_g : (if ((Fin.last m : Fin (m + 1)) : ℕ) < k - 1 then g (Fin.last m) else 0) =
      0 := by
    have hnot : ¬ ((Fin.last m : Fin (m + 1)) : ℕ) < k - 1 := by
      simp only [Fin.val_last]
      omega
    exact ite_eq_right_iff.mpr fun h ↦ (hnot h).elim
  rw [hlast_g, add_zero]
  have hg : ∀ j : Fin m,
      (if ((j.castSucc : Fin (m + 1)) : ℕ) < k - 1 then g j.castSucc else 0) =
        (if (j : ℕ) < k - 1 ∧ (j : ℕ) ≤ i then f j.castSucc else 0) +
          (if (j : ℕ) < k - 1 ∧ (i : ℕ) ≤ j then f j.succ else 0) := by
    intro j
    simp only [Fin.val_castSucc]
    by_cases hjk : (j : ℕ) < k - 1
    · rcases lt_trichotomy (j : ℕ) (i : ℕ) with h1 | h2 | h3
      · have hle : (j : ℕ) ≤ i := h1.le
        have hnot : ¬ (i : ℕ) ≤ j := not_le_of_gt h1
        simp only [hjk, hle, hnot, ↓reduceIte, hlt j h1, and_true, and_false, add_zero]
      · have hij : j.castSucc = i := Fin.ext h2
        have hjs : j.succ = ⟨(i : ℕ) + 1, hi⟩ := Fin.ext (by simp [h2])
        have hle : (j : ℕ) ≤ i := h2.le
        have hge : (i : ℕ) ≤ j := h2.ge
        simp only [hjk, hle, hge, ↓reduceIte, hij, hjs, heq, and_self]
      · have hnot : ¬ (j : ℕ) ≤ i := not_le_of_gt h3
        have hge : (i : ℕ) ≤ j := h3.le
        simp only [hjk, hnot, hge, ↓reduceIte, hgt j h3, and_true, and_false, zero_add]
    · simp [hjk]
  have hs1 : (∑ j : Fin m, if ((j.castSucc : Fin (m + 1)) : ℕ) < k - 1 then g j.castSucc else 0) =
      (∑ j : Fin m, if (j : ℕ) < k - 1 ∧ (j : ℕ) ≤ i then f j.castSucc else 0) +
        (∑ j : Fin m, if (j : ℕ) < k - 1 ∧ (i : ℕ) ≤ j then f j.succ else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hg j
  have hsplit : (∑ r : Fin (m + 1), if (r : ℕ) < k then f r else 0) =
      (∑ r : Fin (m + 1), if (r : ℕ) < k ∧ (r : ℕ) ≤ i then f r else 0) +
        (∑ r : Fin (m + 1), if (r : ℕ) < k ∧ (i : ℕ) < r then f r else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hrk : (r : ℕ) < k
    · by_cases hri : (r : ℕ) ≤ i
      · have hnot : ¬ (i : ℕ) < r := not_lt_of_ge hri
        simp [hrk, hri, hnot]
      · have hlt' : (i : ℕ) < r := lt_of_not_ge hri
        simp [hrk, hri, hlt']
    · simp [hrk]
  rw [hs1, hsplit]
  congr 1
  · rw [Fin.sum_univ_castSucc]
    have hlast_f : (if ((Fin.last m : Fin (m + 1)) : ℕ) < k ∧
        ((Fin.last m : Fin (m + 1)) : ℕ) ≤ i then f (Fin.last m) else 0) = 0 := by
      have hnot : ¬ (((Fin.last m : Fin (m + 1)) : ℕ) < k ∧
          ((Fin.last m : Fin (m + 1)) : ℕ) ≤ i) := by
        simp only [Fin.val_last]
        omega
      exact ite_eq_right_iff.mpr fun h ↦ (hnot h).elim
    rw [hlast_f, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Fin.val_castSucc]
    have hiff : ((j : ℕ) < k - 1 ∧ (j : ℕ) ≤ i) ↔ ((j : ℕ) < k ∧ (j : ℕ) ≤ i) := by omega
    simp only [hiff]
  · rw [Fin.sum_univ_succ]
    have hzero_f : (if ((0 : Fin (m + 1)) : ℕ) < k ∧ (i : ℕ) < ((0 : Fin (m + 1)) : ℕ)
        then f 0 else 0) = 0 := by
      simp
    rw [hzero_f, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Fin.val_succ]
    have hiff : ((j : ℕ) < k - 1 ∧ (i : ℕ) ≤ j) ↔ ((j : ℕ) + 1 < k ∧ (i : ℕ) < (j : ℕ) + 1) := by
      omega
    simp only [hiff]

/-- Merging an adjacent pair increases the total length sum by `1`. -/
theorem sum_mergePair {n : ℕ} (a : Fin n → ℝ) (i : Fin n) (hi : (i : ℕ) + 1 < n) :
    ∑ j : Fin n, mergePair a i hi j = (∑ j : Fin n, a j) + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hcast : ∑ j : Fin (m + 1), mergePair a i hi j =
      (∑ j : Fin (m + 1), if (j : ℕ) < m then mergePair a i hi j else 0) + 1 := by
    rw [Fin.sum_univ_castSucc]
    have hlast : mergePair a i hi (Fin.last m) = 1 := by
      rw [mergePair_apply]
      have h1 : ¬ m < (i : ℕ) := by omega
      have h2 : ¬ m = (i : ℕ) := by omega
      have h3 : ¬ m + 1 < m + 1 := Nat.lt_irrefl _
      simp only [Fin.val_last, h1, h2, h3, ↓reduceIte, ↓reduceDIte]
    rw [hlast]
    congr 1
    rw [Fin.sum_univ_castSucc]
    have hlast0 : (if ((Fin.last m : Fin (m + 1)) : ℕ) < m then mergePair a i hi (Fin.last m)
        else 0) = 0 := by
      simp
    rw [hlast0, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [j.isLt]
  rw [hcast]
  congr 1
  have hpre := sum_prefix_merge_eq (i := i) hi (k := m + 1) hi le_rfl a (mergePair a i hi)
    (fun j hj ↦ by rw [mergePair_apply]; simp [hj])
    (by rw [mergePair_apply]; simp)
    (fun j hj ↦ by
      rw [mergePair_apply]
      have h1 : ¬ (j : ℕ) < i := not_lt_of_gt hj
      have h2 : (j : ℕ) ≠ i := ne_of_gt hj
      have h3 : (j : ℕ) + 1 < m + 1 := Nat.succ_lt_succ j.isLt
      simp [h1, h2, h3]; rfl)
  have hrhs : (∑ r : Fin (m + 1), if (r : ℕ) < m + 1 then a r else 0) = ∑ r : Fin (m + 1), a r :=
    Finset.sum_congr rfl fun r _ ↦ by simp [r.isLt]
  exact hpre.trans hrhs

/-- For `a ∈ [0, 1]^n`, merging an adjacent pair does not decrease the step-cover. -/
theorem stepCover_le_mergePair {n : ℕ} {a : Fin n → ℝ} (ha : a ∈ unitCube n)
    (i : Fin n) (hi : (i : ℕ) + 1 < n) :
    stepCover a ≤ stepCover (mergePair a i hi) := by
  rw [le_stepCover_iff]
  intro e'
  let a' : Fin n → ℝ := mergePair a i hi
  let e : Fin n → ℤˣ := fun r ↦
    if (r : ℕ) ≤ i then e' r
    else e' ⟨(r : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.isLt⟩
  refine (stepCover_le_hingeRange e a).trans ?_
  let l : ℝ := Finset.univ.inf' Finset.univ_nonempty (partialSum e' a')
  let u : ℝ := Finset.univ.sup' Finset.univ_nonempty (partialSum e' a')
  have hlu : hingeRange e' a' = u - l := hingeRange_apply e' a'
  rw [hlu]
  refine hingeRange_le_of_mem_Icc e a (l := l) (u := u) fun k ↦ ?_
  have hmem_e' : ∀ k' : Fin (n + 1), partialSum e' a' k' ∈ Set.Icc l u := fun k' ↦
    ⟨Finset.inf'_le (partialSum e' a') (Finset.mem_univ k'),
      Finset.le_sup' (partialSum e' a') (Finset.mem_univ k')⟩
  have hle_case : ∀ k' : Fin (n + 1), (k' : ℕ) ≤ i →
      partialSum e a k' = partialSum e' a' k' := by
    intro k' hk'
    simp only [partialSum_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hrk : (r : ℕ) < k'
    · have hri : (r : ℕ) < i := lt_of_lt_of_le hrk hk'
      have he_eq : e r = e' r := by
        dsimp [e]
        exact ite_eq_left_iff.mpr fun h ↦ (h hri.le).elim
      have ha_eq : a' r = a r := by
        simp only [a', mergePair_apply]
        exact ite_eq_left_iff.mpr fun h ↦ (h hri).elim
      rw [he_eq, ha_eq]
    · simp [hrk]
  rcases lt_trichotomy (k : ℕ) ((i : ℕ) + 1) with hklt | hkeq | hkgt
  · have hki : (k : ℕ) ≤ i := Nat.lt_succ_iff.mp hklt
    rw [hle_case k hki]
    exact hmem_e' k
  · have hk_eq : k = i.succ := Fin.ext hkeq
    subst hk_eq
    rw [partialSum_succ, hle_case i.castSucc (by simp)]
    have he_i : e i = e' i := by simp [e]
    have ha'_i : a' i = a i + a ⟨(i : ℕ) + 1, hi⟩ := by
      simp [a', mergePair_apply]
    have hps_succ : partialSum e' a' i.succ =
        partialSum e' a' i.castSucc + ((e' i : ℤ) : ℝ) * (a i + a ⟨(i : ℕ) + 1, hi⟩) := by
      rw [partialSum_succ, ha'_i]
    have hmem0 := hmem_e' i.castSucc
    have hmem1 := hmem_e' i.succ
    have ha_i := mem_unitCube_iff.mp ha i
    have ha_i1 := mem_unitCube_iff.mp ha ⟨(i : ℕ) + 1, hi⟩
    rw [he_i]
    rcases Int.units_eq_one_or (e' i) with hunit | hunit
    · have hcast : (((1 : ℤˣ) : ℤ) : ℝ) = 1 := by simp
      rw [hunit, hcast, one_mul] at hps_succ ⊢
      exact ⟨by linarith [hmem0.1, ha_i.1], by linarith [hmem1.2, hps_succ, ha_i1.1]⟩
    · have hcast : (((-1 : ℤˣ) : ℤ) : ℝ) = -1 := by simp
      rw [hunit, hcast, neg_one_mul] at hps_succ ⊢
      exact ⟨by linarith [hmem1.1, hps_succ, ha_i1.1], by linarith [hmem0.2, ha_i.1]⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    let k' : Fin (m + 2) := ⟨(k : ℕ) - 1, by omega⟩
    have hps_eq : partialSum e a k = partialSum e' a' k' := by
      simp only [partialSum_apply]
      let f : Fin (m + 1) → ℝ := fun r ↦ ((e r : ℤ) : ℝ) * a r
      let g : Fin (m + 1) → ℝ := fun j ↦ ((e' j : ℤ) : ℝ) * a' j
      have hpre := sum_prefix_merge_eq (i := i) hi (k := (k : ℕ)) hkgt (Nat.le_of_lt_succ k.isLt)
        f g
        (fun j hj ↦ by
          have he_eq : e j.castSucc = e' j.castSucc := by
            dsimp [e]
            exact ite_eq_left_iff.mpr fun h ↦ (h hj.le).elim
          have ha_eq : a' j.castSucc = a j.castSucc := by
            simp only [a', mergePair_apply, Fin.val_castSucc]
            exact ite_eq_left_iff.mpr fun h ↦ (h hj).elim
          simp [f, g, he_eq, ha_eq])
        (by
          have he0 : e i = e' i := by simp [e]
          have he1 : e ⟨(i : ℕ) + 1, hi⟩ = e' i := by
            have hnot : ¬ (i : ℕ) + 1 ≤ i := by omega
            dsimp [e]
            exact ite_eq_right_iff.mpr fun h ↦ (hnot h).elim
          have ha_i : a' i = a i + a ⟨(i : ℕ) + 1, hi⟩ := by
            simp [a', mergePair_apply]
          simp only [f, g, he0, he1, ha_i]
          ring)
        (fun j hj ↦ by
          have hnot : ¬ (j : ℕ) + 1 ≤ i := by omega
          have he_eq : e j.succ = e' j.castSucc := by
            dsimp [e]
            rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]
            rfl
          have h1 : ¬ (j : ℕ) < i := not_lt_of_gt hj
          have h2 : (j : ℕ) ≠ i := ne_of_gt hj
          have h3 : (j : ℕ) + 1 < m + 1 := Nat.succ_lt_succ j.isLt
          have ha_eq : a' j.castSucc = a j.succ := by
            simp [a', mergePair_apply, h1, h2, h3]
            rfl
          simp [f, g, he_eq, ha_eq])
      exact hpre.symm
    rw [hps_eq]
    exact hmem_e' k'

private lemma exists_reduced_aux {n : ℕ} (k : ℕ) :
    ∀ a : Fin n → ℝ, a ∈ unitCube n → (n : ℝ) - ∑ j : Fin n, a j ≤ k →
      ∃ b ∈ unitCube n, stepCover a ≤ stepCover b ∧
        ∀ i : Fin n, ∀ hi : (i : ℕ) + 1 < n, 1 < b i + b ⟨(i : ℕ) + 1, hi⟩ := by
  induction k with
  | zero =>
    intro a ha hbound
    rw [Nat.cast_zero] at hbound
    have hge1 : ∀ j : Fin n, 1 ≤ a j := by
      intro j
      have hsingle : 1 - a j ≤ ∑ r : Fin n, (1 - a r) :=
        Finset.single_le_sum (fun r _ ↦ sub_nonneg.mpr (mem_unitCube_iff.mp ha r).2)
          (Finset.mem_univ j)
      have hsum_sub : ∑ r : Fin n, (1 - a r) = (n : ℝ) - ∑ r : Fin n, a r := by
        simp [Finset.sum_sub_distrib]
      rw [hsum_sub] at hsingle
      linarith
    exact ⟨a, ha, le_rfl, fun i hi ↦ by linarith [hge1 i, hge1 ⟨(i : ℕ) + 1, hi⟩]⟩
  | succ k ih =>
    intro a ha hbound
    by_cases h : ∀ i : Fin n, ∀ hi : (i : ℕ) + 1 < n, 1 < a i + a ⟨(i : ℕ) + 1, hi⟩
    · exact ⟨a, ha, le_rfl, h⟩
    · push Not at h
      obtain ⟨i, hi, hsum⟩ := h
      have ha' : mergePair a i hi ∈ unitCube n := mergePair_mem_unitCube ha i hi hsum
      have hbound' : (n : ℝ) - ∑ j : Fin n, mergePair a i hi j ≤ k := by
        rw [sum_mergePair]
        push_cast at hbound
        linarith
      obtain ⟨b, hb, hle, hgt⟩ := ih (mergePair a i hi) ha' hbound'
      exact ⟨b, hb, (stepCover_le_mergePair ha i hi).trans hle, hgt⟩

/-- Every sequence `a ∈ [0, 1]^n` reduces to a sequence `b ∈ [0, 1]^n` with `stepCover a ≤
stepCover b` such that every pair of adjacent entries sums strictly above `1`. -/
theorem exists_reduced_adjacent_gt_one {n : ℕ} {a : Fin n → ℝ} (ha : a ∈ unitCube n) :
    ∃ b ∈ unitCube n, stepCover a ≤ stepCover b ∧
      ∀ i : Fin n, ∀ hi : (i : ℕ) + 1 < n, 1 < b i + b ⟨(i : ℕ) + 1, hi⟩ := by
  have hsum_nonneg : 0 ≤ ∑ j : Fin n, a j :=
    Finset.sum_nonneg fun j _ ↦ (mem_unitCube_iff.mp ha j).1
  exact exists_reduced_aux n a ha (by linarith)

end Papers.arxiv_2301_08465

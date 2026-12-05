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

public import Papers.arxiv_2306_14734.Defs

/-!
# Unit Interval Parking Outcomes and Fubini Rankings

This module develops parking-outcome characterizations for unit interval parking functions and
structural properties of Fubini rankings for Elder, Harris, Kretschmann, and Martínez Mori,
*Parking functions, Fubini rankings, and Boolean intervals in the weak order of $\mathfrak{S}_n$*
(`arxiv_v2.tex`, Sections 2.2 and 4).

## Main declarations

- **Unit interval parking outcome and sorted-entry bounds**:
  `Papers.arxiv_2306_14734.isUnitIntervalParkingFunction_iff_parkingOutcome_le`,
  `Papers.arxiv_2306_14734.IsUnitIntervalParkingFunction.parkingOutcome_le_add_one`,
  `Papers.arxiv_2306_14734.parkingOutcome_lt_iff_of_card_lt_eq`,
  `Papers.arxiv_2306_14734.comp_sort_bounds_of_isUnitIntervalParkingFunction`,
  `Papers.arxiv_2306_14734.isUnitIntervalParkingFunction_comp_sort`.
- **Parking and unit interval parking witnesses**:
  `Papers.arxiv_2306_14734.examplePref7`,
  `Papers.arxiv_2306_14734.isParkingFunction_examplePref7`,
  `Papers.arxiv_2306_14734.parkingOutcome_examplePref7`,
  `Papers.arxiv_2306_14734.nonParkingExamplePref7`,
  `Papers.arxiv_2306_14734.not_isParkingFunction_nonParkingExamplePref7`,
  `Papers.arxiv_2306_14734.isUnitIntervalParkingFunction_witness1_fin5`,
  `Papers.arxiv_2306_14734.isUnitIntervalParkingFunction_witness2_fin5`,
  `Papers.arxiv_2306_14734.isUnitIntervalParkingFunction_witness3_fin5`,
  `Papers.arxiv_2306_14734.isParkingFunction_and_not_isUnitIntervalParkingFunction_fin5`.
- **Fubini ranking characterizations, permutation invariance, and witnesses**:
  `Papers.arxiv_2306_14734.IsFubiniRanking.add_prefCount_le`,
  `Papers.arxiv_2306_14734.isFubiniRanking_iff_parking_and_disallowed`,
  `Papers.arxiv_2306_14734.isFubiniRanking_comp_perm`,
  `Papers.arxiv_2306_14734.mem_fubiniRankings_comp_perm`,
  `Papers.arxiv_2306_14734.mem_fubiniRankings_witness_fin4`,
  `Papers.arxiv_2306_14734.notMem_fubiniRankings_witness_fin4`,
  `Papers.arxiv_2306_14734.mem_fubiniRankings_witness_fin5`,
  `Papers.arxiv_2306_14734.notMem_fubiniRankings_witness_fin5`.
-/

public section

namespace Papers.arxiv_2306_14734

open Combinatorics

/-! ### Unit interval parking outcome lemmas -/

/-- A parking function `α : Fin n → Fin n` is a unit interval parking function if and only if
every car parks at most one spot past its preference (`parkingOutcome hα i ≤ α i + 1`). -/
theorem isUnitIntervalParkingFunction_iff_parkingOutcome_le {n : ℕ} {α : Fin n → Fin n}
    (hα : IsParkingFunction α) :
    IsUnitIntervalParkingFunction α ↔
      ∀ i : Fin n, (parkingOutcome hα i : ℕ) ≤ (α i : ℕ) + 1 := by
  rw [isUnitIntervalParkingFunction_iff_carDisplacement_le_one hα]
  refine forall_congr' fun i ↦ ?_
  have hle : (α i : ℕ) ≤ (parkingOutcome hα i : ℕ) := Fin.le_def.mp (le_parkingOutcome hα i)
  rw [carDisplacement_def]
  omega

/-- Every car in a unit interval parking function `α` parks at most one spot past its
preference. -/
theorem IsUnitIntervalParkingFunction.parkingOutcome_le_add_one {n : ℕ} {α : Fin n → Fin n}
    (hα : IsUnitIntervalParkingFunction α) (i : Fin n) :
    (parkingOutcome hα.isParkingFunction i : ℕ) ≤ (α i : ℕ) + 1 :=
  (isUnitIntervalParkingFunction_iff_parkingOutcome_le hα.isParkingFunction).mp hα i

/-- Block-splitting independence for `parkingOutcome`: if exactly `m` cars prefer a spot `< m`,
then a car parks at a spot `< m` if and only if it prefers a spot `< m`. -/
theorem parkingOutcome_lt_iff_of_card_lt_eq {n : ℕ} {α : Fin n → Fin n}
    (hα : IsParkingFunction α) {m : ℕ}
    (hm : (Finset.univ.filter fun i : Fin n ↦ (α i : ℕ) < m).card = m) (i : Fin n) :
    (parkingOutcome hα i : ℕ) < m ↔ (α i : ℕ) < m := by
  let P := Finset.univ.filter fun k : Fin n ↦ (parkingOutcome hα k : ℕ) < m
  let A := Finset.univ.filter fun k : Fin n ↦ (α k : ℕ) < m
  have hsub : P ⊆ A := fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ k,
    lt_of_le_of_lt (Fin.le_def.mp (le_parkingOutcome hα k)) (Finset.mem_filter.mp hk).2⟩
  have hmn : m ≤ n := hm.symm.trans_le ((Finset.card_le_univ A).trans_eq (Fintype.card_fin n))
  have hP_card : P.card = m := by
    rw [← Finset.card_range m]
    refine Finset.card_bij (fun k _ ↦ (parkingOutcome hα k : ℕ))
      (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hk).2)
      (fun _ _ _ _ h ↦ (parkingOutcome hα).injective (Fin.ext h)) (fun s hs ↦ ?_)
    have hsn : s < n := lt_of_lt_of_le (Finset.mem_range.mp hs) hmn
    exact ⟨(parkingOutcome hα).symm ⟨s, hsn⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [Equiv.apply_symm_apply]; exact Finset.mem_range.mp hs⟩,
      by rw [Equiv.apply_symm_apply]⟩
  have heq : P = A := Finset.eq_of_subset_of_card_le hsub (by rw [hP_card, hm])
  simpa [P, A] using show i ∈ P ↔ i ∈ A by rw [heq]

/-- Sorted-entry bounds for any unit interval parking function `α : Fin n → Fin n`: the
nondecreasing rearrangement satisfies `i ≤ α (Tuple.sort α i) + 1` and
`α (Tuple.sort α i) ≤ i` for every `i : Fin n`. -/
theorem comp_sort_bounds_of_isUnitIntervalParkingFunction {n : ℕ} {α : Fin n → Fin n}
    (hα : IsUnitIntervalParkingFunction α) :
    ∀ i : Fin n,
      (i : ℕ) ≤ (α (Tuple.sort α i) : ℕ) + 1 ∧
        (α (Tuple.sort α i) : ℕ) ≤ (i : ℕ) := by
  intro i
  refine ⟨?_, Fin.le_def.mp
    ((isParkingFunction_iff_comp_sort_le α).mp hα.isParkingFunction i)⟩
  by_contra hnot
  let m := (α (Tuple.sort α i) : ℕ)
  let I := (Finset.Iic i).image (Tuple.sort α)
  let S := Finset.univ.filter fun s : Fin n ↦ (s : ℕ) ≤ m + 1
  have hI_card : I.card = (i : ℕ) + 1 := by
    rw [Finset.card_image_of_injective _ (Tuple.sort α).injective, Fin.card_Iic]
  have hsub : I.image (parkingOutcome hα.isParkingFunction) ⊆ S := fun s hs ↦ by
    obtain ⟨k, hkI, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hkI
    have hα_le := Fin.le_def.mp (Tuple.monotone_sort α (Finset.mem_Iic.mp hj))
    dsimp only [Function.comp_apply] at hα_le
    have hpark := IsUnitIntervalParkingFunction.parkingOutcome_le_add_one hα (Tuple.sort α j)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  have hS_card : S.card ≤ m + 2 := by
    calc S.card ≤ (Finset.range (m + 2)).card := Finset.card_le_card_of_injOn (fun s ↦ s.1)
          (fun s hs ↦ Finset.mem_range.mpr (by
            have hs' : (s : ℕ) ≤ m + 1 := (Finset.mem_filter.mp hs).2; dsimp only; omega))
          (fun _ _ _ _ h ↦ Fin.ext h)
      _ = m + 2 := Finset.card_range (m + 2)
  have hcard_le :=
    (Finset.card_image_of_injective I (parkingOutcome hα.isParkingFunction).injective).symm.trans_le
      ((Finset.card_le_card hsub).trans hS_card)
  omega

/-- Sorting a unit interval parking function yields a unit interval parking function. -/
theorem isUnitIntervalParkingFunction_comp_sort {n : ℕ} {α : Fin n → Fin n}
    (hα : IsUnitIntervalParkingFunction α) :
    IsUnitIntervalParkingFunction (α ∘ Tuple.sort α) :=
  (isUnitIntervalParkingFunction_iff_of_monotone (Tuple.monotone_sort α)).mpr fun i ↦
    ⟨Fin.le_def.mpr (comp_sort_bounds_of_isUnitIntervalParkingFunction hα i).2,
      (comp_sort_bounds_of_isUnitIntervalParkingFunction hα i).1⟩

/-! ### Parking and unit interval parking witnesses -/

/-- Example parking preference `(1, 6, 4, 4, 3, 3, 2)` (0-indexed) on `Fin 7`. -/
def examplePref7 : Fin 7 → Fin 7 := ![0, 5, 3, 3, 2, 2, 1]

/-- Positive parking-function witness on `Fin 7`: `![0, 5, 3, 3, 2, 2, 1]`. -/
theorem isParkingFunction_examplePref7 : IsParkingFunction examplePref7 := by
  decide

private def exampleOutcomePerm7 : Equiv.Perm (Fin 7) where
  toFun := ![0, 5, 3, 4, 2, 6, 1]
  invFun := ![0, 6, 4, 2, 3, 1, 5]
  left_inv := by decide
  right_inv := by decide

/-- Car-to-spot outcome permutation of `![0, 5, 3, 3, 2, 2, 1]` on `Fin 7` is
`![0, 5, 3, 4, 2, 6, 1]`. -/
theorem parkingOutcome_examplePref7 :
    ⇑(parkingOutcome isParkingFunction_examplePref7) = ![0, 5, 3, 4, 2, 6, 1] := by
  have heq : parkingOutcome isParkingFunction_examplePref7 = exampleOutcomePerm7 :=
    (parkingOutcome_eq_iff isParkingFunction_examplePref7 exampleOutcomePerm7).mpr (by decide)
  rw [heq]; rfl

/-- Spot-to-car outcome permutation of `![0, 5, 3, 3, 2, 2, 1]` on `Fin 7` is
`![0, 6, 4, 2, 3, 1, 5]` (upper row of Figure 3 in the source paper). -/
theorem parkingOutcome_symm_examplePref7 :
    ⇑((parkingOutcome isParkingFunction_examplePref7)⁻¹) = ![0, 6, 4, 2, 3, 1, 5] := by
  have heq : parkingOutcome isParkingFunction_examplePref7 = exampleOutcomePerm7 :=
    (parkingOutcome_eq_iff isParkingFunction_examplePref7 exampleOutcomePerm7).mpr (by decide)
  rw [heq]; rfl

/-- Non-parking preference `(1, 5, 4, 6, 6, 3, 7)` (0-indexed) on `Fin 7`. -/
def nonParkingExamplePref7 : Fin 7 → Fin 7 := ![0, 4, 3, 5, 5, 2, 6]

/-- Negative parking-function witness on `Fin 7`: `![0, 4, 3, 5, 5, 2, 6]`. -/
theorem not_isParkingFunction_nonParkingExamplePref7 :
    ¬ IsParkingFunction nonParkingExamplePref7 := by
  decide

/-- Positive unit-interval parking witness on `Fin 5`: `![0, 1, 2, 3, 4]`. -/
theorem isUnitIntervalParkingFunction_witness1_fin5 :
    IsUnitIntervalParkingFunction (![0, 1, 2, 3, 4] : Fin 5 → Fin 5) := by
  decide

/-- Positive unit-interval parking witness on `Fin 5`: `![0, 0, 2, 3, 4]`. -/
theorem isUnitIntervalParkingFunction_witness2_fin5 :
    IsUnitIntervalParkingFunction (![0, 0, 2, 3, 4] : Fin 5 → Fin 5) := by
  decide

/-- Positive unit-interval parking witness on `Fin 5`: `![0, 0, 1, 3, 4]`. -/
theorem isUnitIntervalParkingFunction_witness3_fin5 :
    IsUnitIntervalParkingFunction (![0, 0, 1, 3, 4] : Fin 5 → Fin 5) := by
  decide

/-- Separating witness on `Fin 5`: `![0, 0, 0, 0, 0]` is a classical parking function but not a
unit interval parking function. -/
theorem isParkingFunction_and_not_isUnitIntervalParkingFunction_fin5 :
    IsParkingFunction (![0, 0, 0, 0, 0] : Fin 5 → Fin 5) ∧
      ¬ IsUnitIntervalParkingFunction (![0, 0, 0, 0, 0] : Fin 5 → Fin 5) := by
  decide

/-! ### Fubini ranking properties and witnesses -/

private theorem prefCount_self_pos {n : ℕ} (r : Fin n → Fin n) (i : Fin n) :
    0 < prefCount r (r i) := by
  rw [prefCount_def]
  exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩

/-- If `v` appears in a Fubini ranking `r : Fin n → Fin n`, then
`(v : ℕ) + prefCount r v ≤ n`. -/
theorem IsFubiniRanking.add_prefCount_le {n : ℕ} {r : Fin n → Fin n}
    (hr : IsFubiniRanking r) (v : Fin n) (hv : 0 < prefCount r v) :
    (v : ℕ) + prefCount r v ≤ n := by
  rw [prefCount_def] at hv ⊢
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hv
  have hlt : (v : ℕ) = (Finset.univ.filter fun j : Fin n ↦ r j < v).card := by
    simpa [(Finset.mem_filter.mp hi).2] using isFubiniRanking_iff.mp hr i
  have hdisj : Disjoint (Finset.univ.filter fun j : Fin n ↦ r j < v)
      (Finset.univ.filter fun j : Fin n ↦ r j = v) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      ne_of_lt (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  rw [hlt, ← Finset.card_union_of_disjoint hdisj]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

private theorem isParkingFunction_of_isFubiniRanking {n : ℕ} {r : Fin n → Fin n}
    (hr : IsFubiniRanking r) : IsParkingFunction r := by
  rw [isParkingFunction_iff]
  intro j
  by_contra hnot
  let S := Finset.univ.filter fun i : Fin n ↦ j < r i
  have hpart : (Finset.univ.filter fun i : Fin n ↦ r i ≤ j).card + S.card = n := by
    have hS : S = Finset.univ.filter fun i : Fin n ↦ ¬ r i ≤ j := by ext i; simp [S, not_le]
    rw [hS, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  obtain ⟨i₀, hi₀S, hi₀m⟩ := S.exists_min_image r (Finset.card_pos.mp (by omega))
  have hsub : (Finset.univ.filter fun k : Fin n ↦ r k < r i₀) ⊆
      Finset.univ.filter fun k : Fin n ↦ r k ≤ j := fun k hk ↦ by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩
    by_contra hk_gt
    exact not_le_of_gt (Finset.mem_filter.mp hk).2
      (hi₀m k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, lt_of_not_ge hk_gt⟩))
  have hle_j : (r i₀ : ℕ) ≤ j.1 := by
    rw [isFubiniRanking_iff.mp hr i₀]
    exact (Finset.card_le_card hsub).trans (by omega)
  have := Fin.lt_def.mp (Finset.mem_filter.mp hi₀S).2
  omega

private theorem prefCount_eq_zero_of_isFubiniRanking {n : ℕ} {r : Fin n → Fin n}
    (hr : IsFubiniRanking r) {v w : Fin n} (hvw : (v : ℕ) < (w : ℕ))
    (hlt : (w : ℕ) < (v : ℕ) + prefCount r v) : prefCount r w = 0 := by
  by_contra hne
  rw [prefCount_def] at hne hlt
  obtain ⟨i₂, hi₂⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
  obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp (by omega :
    0 < (Finset.univ.filter fun i : Fin n ↦ r i = v).card)
  have hv_card : (v : ℕ) = (Finset.univ.filter fun j : Fin n ↦ r j < v).card := by
    simpa [(Finset.mem_filter.mp hi₁).2] using isFubiniRanking_iff.mp hr i₁
  have hw_card : (w : ℕ) = (Finset.univ.filter fun j : Fin n ↦ r j < w).card := by
    simpa [(Finset.mem_filter.mp hi₂).2] using isFubiniRanking_iff.mp hr i₂
  have hdisj : Disjoint (Finset.univ.filter fun j : Fin n ↦ r j < v)
      (Finset.univ.filter fun j : Fin n ↦ r j = v) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      ne_of_lt (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hsub : (Finset.univ.filter fun j : Fin n ↦ r j < v) ∪
      (Finset.univ.filter fun j : Fin n ↦ r j = v) ⊆
      Finset.univ.filter fun j : Fin n ↦ r j < w := fun j hj ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_union.mp hj).elim
      (fun h1 ↦ lt_trans (Finset.mem_filter.mp h1).2 (Fin.lt_def.mpr hvw))
      (fun h2 ↦ (Finset.mem_filter.mp h2).2.symm ▸ Fin.lt_def.mpr hvw)⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, ← hv_card, ← hw_card] at hle
  omega

private theorem isFubiniRanking_of_parking_and_disallowed {n : ℕ} {r : Fin n → Fin n}
    (hpf : IsParkingFunction r)
    (hdis : ∀ v w : Fin n, (v : ℕ) < (w : ℕ) →
      (w : ℕ) < (v : ℕ) + prefCount r v → prefCount r w = 0) :
    IsFubiniRanking r := by
  have hind : ∀ m : ℕ, ∀ w : Fin n, (w : ℕ) = m → 0 < prefCount r w →
      (w : ℕ) = (Finset.univ.filter fun j : Fin n ↦ r j < w).card := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro w hwm hw_pos
      have hlower : (w : ℕ) ≤ (Finset.univ.filter fun j : Fin n ↦ r j < w).card := by
        rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · omega
        · have hpfu := (isParkingFunction_iff.mp hpf) ⟨m - 1, by omega⟩
          have hfilt : (Finset.univ.filter fun j : Fin n ↦ r j ≤ ⟨m - 1, by omega⟩) =
              (Finset.univ.filter fun j : Fin n ↦ r j < w) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.lt_def]
            omega
          rw [hfilt] at hpfu
          change (m - 1) + 1 ≤ _ at hpfu
          omega
      have hupper : (Finset.univ.filter fun j : Fin n ↦ r j < w).card ≤ (w : ℕ) := by
        let P := Finset.univ.filter fun v : Fin n ↦ v < w ∧ 0 < prefCount r v
        by_cases hP : P.Nonempty
        · let v₀ := P.max' hP
          have hv₀ := (Finset.mem_filter.mp (P.max'_mem hP)).2
          have hv₀_eq := ih v₀.1 (by omega) v₀ rfl hv₀.2
          have hsub : (Finset.univ.filter fun j : Fin n ↦ r j < w) ⊆
              (Finset.univ.filter fun j : Fin n ↦ r j < v₀) ∪
              (Finset.univ.filter fun j : Fin n ↦ r j = v₀) := fun j hj ↦ by
            have hle := P.le_max' (r j) (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2, prefCount_self_pos r j⟩)
            exact hle.eq_or_lt.elim
              (fun h ↦ Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))
              (fun h ↦ Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))
          have hle_u := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          rw [← hv₀_eq, ← prefCount_def] at hle_u
          have hnot_lt : ¬ (w : ℕ) < (v₀ : ℕ) + prefCount r v₀ := fun hlt ↦ by
            have := hdis v₀ w (Fin.lt_def.mp hv₀.1) hlt
            omega
          omega
        · have hem : (Finset.univ.filter fun j : Fin n ↦ r j < w) = ∅ :=
            Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ hP ⟨r j, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2, prefCount_self_pos r j⟩⟩
          rw [hem, Finset.card_empty]
          exact Nat.zero_le _
      exact le_antisymm hlower hupper
  exact isFubiniRanking_iff.mpr fun i ↦ hind (r i : ℕ) (r i) rfl (prefCount_self_pos r i)

/-- A tuple `r : Fin n → Fin n` is a Fubini ranking if and only if it is a parking function and
whenever `k` competitors tie at rank `v`, the `k - 1` subsequent ranks `(v + 1), ..., (v + k - 1)`
do not occur. -/
theorem isFubiniRanking_iff_parking_and_disallowed {n : ℕ} (r : Fin n → Fin n) :
    IsFubiniRanking r ↔
      IsParkingFunction r ∧
        ∀ v w : Fin n, (v : ℕ) < (w : ℕ) →
          (w : ℕ) < (v : ℕ) + prefCount r v →
          prefCount r w = 0 :=
  ⟨fun hr ↦ ⟨isParkingFunction_of_isFubiniRanking hr,
      fun _ _ hvw hlt ↦ prefCount_eq_zero_of_isFubiniRanking hr hvw hlt⟩,
    fun ⟨hpf, hdis⟩ ↦ isFubiniRanking_of_parking_and_disallowed hpf hdis⟩

/-- Fubini rankings are invariant under permuting the competitors. -/
@[simp]
theorem isFubiniRanking_comp_perm {n : ℕ} (r : Fin n → Fin n) (σ : Equiv.Perm (Fin n)) :
    IsFubiniRanking (r ∘ σ) ↔ IsFubiniRanking r := by
  have hcard : ∀ v : Fin n,
      (Finset.univ.filter fun j : Fin n ↦ r (σ j) < v).card =
        (Finset.univ.filter fun j : Fin n ↦ r j < v).card := fun v ↦
    Finset.card_equiv σ fun j ↦ by simp
  simp only [isFubiniRanking_iff, Function.comp_apply, hcard]
  exact ⟨fun h i ↦ by simpa using h (σ.symm i), fun h i ↦ h (σ i)⟩

/-- Membership in `fubiniRankings` is invariant under permuting the competitors. -/
theorem mem_fubiniRankings_comp_perm {n : ℕ} (r : Fin n → Fin n) (σ : Equiv.Perm (Fin n)) :
    r ∘ σ ∈ fubiniRankings n ↔ r ∈ fubiniRankings n := by
  simp

/-- Positive Fubini ranking witness on `Fin 4`: `(4, 1, 1, 1)` (0-indexed). -/
theorem mem_fubiniRankings_witness_fin4 :
    (![3, 0, 0, 0] : Fin 4 → Fin 4) ∈ fubiniRankings 4 := by
  rw [mem_fubiniRankings]
  decide

/-- Negative Fubini ranking witness on `Fin 4`: `(1, 1, 2, 3)` (0-indexed). -/
theorem notMem_fubiniRankings_witness_fin4 :
    (![0, 0, 1, 2] : Fin 4 → Fin 4) ∉ fubiniRankings 4 := by
  rw [mem_fubiniRankings]
  decide

/-- Positive Fubini ranking witness on `Fin 5`: `(3, 1, 5, 1, 3)` (0-indexed). -/
theorem mem_fubiniRankings_witness_fin5 :
    (![2, 0, 4, 0, 2] : Fin 5 → Fin 5) ∈ fubiniRankings 5 := by
  rw [mem_fubiniRankings]
  decide

/-- Negative Fubini ranking witness on `Fin 5`: `(3, 1, 5, 1, 2)` (0-indexed). -/
theorem notMem_fubiniRankings_witness_fin5 :
    (![2, 0, 4, 0, 1] : Fin 5 → Fin 5) ∉ fubiniRankings 5 := by
  rw [mem_fubiniRankings]
  decide

end Papers.arxiv_2306_14734

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wolfdieter Lang, "Four Sequences of Length
   28 and the Gregorian Calendar", arXiv:2311.13646 (v1), https://arxiv.org/abs/2311.13646.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2311_13646.Calendar
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.IntervalCases

/-!
# Multiplicity Sequences `M(d, D)` and Toeplitz Reduction

Formalizes Section 2 (first half), Table 1, and Table 2 of Wolfdieter Lang, *Four Sequences of
Length 28 and the Gregorian Calendar* (`arXiv:2311.13646v1`): the annual weekday multiplicity
`M(d, D)(y)` across a 400-year Gregorian cycle, the 400-year weekday occurrence totals (Table 1),
and the `7 × 7` Toeplitz reduction `M(d, D) = M(d̄, D) = M(1, T_7(d̄, D))` for `1 ≤ d ≤ 28`
(Table 2).

## Main declarations

- `Papers.«arxiv-2311.13646».yearMultiplicity` and `multiplicitySeq`: annual count and length-400
  sequence `M(d, D)` of occurrences of day `d` on weekday `D` for `y = 0, ..., 399`.
- `Papers.«arxiv-2311.13646».cycleWeekdayTotal`: total occurrences of day `d` on weekday `D` over
  400 years (`table1_row_*`, `table1_toeplitz_symmetry`, `table1_max_*`).
- `Papers.«arxiv-2311.13646».modSevenRep` and `toeplitzShift`: residue representative `d̄ ∈ {1..7}`
  and Toeplitz shift `T_7(d̄, D) = (D + 1 - d̄) mod 7`.
- `Papers.«arxiv-2311.13646».multiplicitySeq_toeplitz`: reduction
  `M(d, D) = M(1, T_7(d̄, D))` for all `1 ≤ d ≤ 28` and `D : Fin 7`.

## Source correspondence

- Table 1 (`ArXivGregCalendarv2.tex`, lines 98–103 and 238–261): `cycleWeekdayTotal`,
  `sum_cycleWeekdayTotal_eq_appearances`, `table1_row_*`, `table1_toeplitz_symmetry`,
  `table1_max_le_7`, `table1_max_29`, `table1_max_30`, and `table1_max_31`.
- Section 2 and Table 2 (`ArXivGregCalendarv2.tex`, lines 107–115 and 263–287):
  `multiplicitySeq_eq_modSevenRep`, `multiplicitySeq_toeplitz`, `table2_matrix`, and
  `table2_example_17_4`.
-/

namespace Papers.arxiv_2311_13646

@[expose] public section

/-- Number of months `m ∈ {1, ..., 12}` in year `y` where day `d` is admissible and falls on
weekday `D`. -/
def yearMultiplicity (d : ℕ) (D : Fin 7) (y : ℕ) : ℕ :=
  ((List.range' 1 12).filter
    (fun m ↦ decide (IsAdmissibleDate d m y ∧ dayOfWeek d m y = D))).length

/-- Length-400 sequence `M(d, D)` of annual multiplicities for `y = 0, 1, ..., 399`, partitioned
into 16 blocks of 25 years. -/
def multiplicitySeq (d : ℕ) (D : Fin 7) : List ℕ :=
  (List.range 16).flatMap
    (fun q ↦ (List.range 25).map (fun r ↦ yearMultiplicity d D (q * 25 + r)))

/-- Periodic extension of `M(d, D)` to all years `y : ℕ`. -/
def periodicMultiplicity (d : ℕ) (D : Fin 7) (y : ℕ) : ℕ :=
  yearMultiplicity d D (y % 400)

/-- Total number of times day `d` falls on weekday `D` in a 400-year Gregorian cycle. -/
def cycleWeekdayTotal (d : ℕ) (D : Fin 7) : ℕ :=
  (multiplicitySeq d D).sum

/-- Residue representative `d̄ ∈ {1, ..., 7}` with `d̄ = 7` if `7 ∣ d` and `d mod 7` otherwise. -/
def modSevenRep (d : ℕ) : ℕ :=
  if d % 7 = 0 then 7 else d % 7

/-- Toeplitz weekday shift `T_7(d̄, D) = (D + 1 - d̄) mod 7`. -/
def toeplitzShift (dBar : ℕ) (D : Fin 7) : Fin 7 :=
  ⟨(((D.val : ℤ) + 1 - (dBar : ℤ)) % 7).toNat, by
    have hnonneg : 0 ≤ ((D.val : ℤ) + 1 - (dBar : ℤ)) % 7 := Int.emod_nonneg _ (by decide)
    have hlt : ((D.val : ℤ) + 1 - (dBar : ℤ)) % 7 < 7 := Int.emod_lt_of_pos _ (by decide)
    omega⟩

end

public section

/-- Finset cardinality form of `yearMultiplicity d D y`. -/
theorem yearMultiplicity_eq_card_Icc (d : ℕ) (D : Fin 7) (y : ℕ) :
    yearMultiplicity d D y =
      ((Finset.Icc 1 12).filter (fun m ↦ IsAdmissibleDate d m y ∧ dayOfWeek d m y = D)).card := by
  unfold yearMultiplicity
  have hset : (Finset.Icc 1 12).filter (fun m ↦ IsAdmissibleDate d m y ∧ dayOfWeek d m y = D) =
      ((List.range' 1 12).filter
        (fun m ↦ decide (IsAdmissibleDate d m y ∧ dayOfWeek d m y = D))).toFinset := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, List.mem_toFinset, List.mem_filter,
      List.mem_range', decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hm1, hm12⟩, h⟩
      exact ⟨⟨m - 1, by omega, by omega⟩, h⟩
    · rintro ⟨⟨k, hk, rfl⟩, h⟩
      exact ⟨⟨by omega, by omega⟩, h⟩
  have hnodup : ((List.range' 1 12).filter
      (fun m ↦ decide (IsAdmissibleDate d m y ∧ dayOfWeek d m y = D))).Nodup :=
    List.Nodup.filter _ (List.nodup_range' (s := 1) (n := 12) (step := 1) (by decide))
  rw [hset, List.toFinset_card_of_nodup hnodup]

private theorem list_range_mul_25 (k : ℕ) (f : ℕ → ℕ) :
    (List.range (k * 25)).map f =
      (List.range k).flatMap (fun q ↦ (List.range 25).map (fun r ↦ f (q * 25 + r))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hr : List.range (k + 1) = List.range k ++ [k] := List.range_succ
    rw [Nat.succ_mul, List.range_add, List.map_append, ih, hr,
      List.flatMap_append, List.flatMap_singleton]
    simp [Nat.add_comm]

/-- `multiplicitySeq d D` coincides with `(List.range 400).map (yearMultiplicity d D)`. -/
theorem multiplicitySeq_eq_range_400 (d : ℕ) (D : Fin 7) :
    multiplicitySeq d D = (List.range 400).map (yearMultiplicity d D) :=
  (list_range_mul_25 16 (yearMultiplicity d D)).symm

/-- Length of `multiplicitySeq d D` is `400`. -/
@[simp] theorem multiplicitySeq_length (d : ℕ) (D : Fin 7) :
    (multiplicitySeq d D).length = 400 := by
  rw [multiplicitySeq_eq_range_400, List.length_map, List.length_range]

/-- Entry `y < 400` of `multiplicitySeq d D` equals `yearMultiplicity d D y`. -/
theorem multiplicitySeq_getElem? {d : ℕ} {D : Fin 7} {y : ℕ} (hy : y < 400) :
    (multiplicitySeq d D)[y]? = some (yearMultiplicity d D y) := by
  rw [multiplicitySeq_eq_range_400, List.getElem?_map, List.getElem?_range hy]
  rfl

/-- Periodicity of `yearMultiplicity` under shifting by `400` years. -/
theorem yearMultiplicity_add_400 (d : ℕ) (D : Fin 7) (y : ℕ) :
    yearMultiplicity d D (y + 400) = yearMultiplicity d D y := by
  unfold yearMultiplicity
  refine congrArg List.length (List.filter_congr fun m _ ↦ ?_)
  simp [isAdmissibleDate_add_400, dayOfWeek_add_400]

/-- `periodicMultiplicity d D y` agrees with `yearMultiplicity d D y` for all `y : ℕ`. -/
theorem periodicMultiplicity_eq_yearMultiplicity (d : ℕ) (D : Fin 7) (y : ℕ) :
    periodicMultiplicity d D y = yearMultiplicity d D y := by
  have hshift : ∀ k r : ℕ, yearMultiplicity d D r = yearMultiplicity d D (r + 400 * k) := by
    intro k
    induction k with
    | zero => intro r; simp
    | succ k ih =>
      intro r
      have hstep : r + 400 * (k + 1) = (r + 400 * k) + 400 := by omega
      rw [hstep, yearMultiplicity_add_400, ih]
  unfold periodicMultiplicity
  have h := hshift (y / 400) (y % 400)
  rwa [Nat.mod_add_div] at h

private theorem sum_range_mul_25 (k : ℕ) (f : ℕ → ℕ) :
    ∑ y ∈ Finset.range (k * 25), f y =
      ∑ q ∈ Finset.range k, ∑ r ∈ Finset.range 25, f (q * 25 + r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih,
      Finset.sum_range_succ (fun q ↦ ∑ r ∈ Finset.range 25, f (q * 25 + r))]

private theorem list_range_400_sum (f : ℕ → ℕ) :
    ((List.range 400).map f).sum = ∑ y ∈ Finset.range 400, f y := by
  have hset : Finset.range 400 = (List.range 400).toFinset := by
    ext x
    simp
  rw [hset, List.sum_toFinset _ List.nodup_range]

private theorem cycleWeekdayTotal_eq_block_sum (d : ℕ) (D : Fin 7) :
    cycleWeekdayTotal d D =
      ∑ q ∈ Finset.range 16, ∑ r ∈ Finset.range 25, yearMultiplicity d D (q * 25 + r) := by
  rw [cycleWeekdayTotal, multiplicitySeq_eq_range_400, list_range_400_sum]
  exact sum_range_mul_25 16 (yearMultiplicity d D)

/-- Summing `cycleWeekdayTotal d D` over all seven weekdays `D : Fin 7` recovers
`cycleDayAppearances d`. -/
theorem sum_cycleWeekdayTotal_eq_appearances (d : ℕ) :
    ∑ D : Fin 7, cycleWeekdayTotal d D = cycleDayAppearances d := by
  simp_rw [cycleWeekdayTotal, multiplicitySeq_eq_range_400, list_range_400_sum,
    yearMultiplicity_eq_card_Icc]
  unfold cycleDayAppearances
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hfiber : ∀ m ∈ Finset.Icc 1 12,
      (∑ D : Fin 7, if IsAdmissibleDate d m y ∧ dayOfWeek d m y = D then 1 else 0) =
        if IsAdmissibleDate d m y then 1 else 0 := by
    intro m _
    by_cases hadm : IsAdmissibleDate d m y
    · have h1 : ∀ a : Fin 7, (∑ D : Fin 7, if a = D then 1 else 0) = 1 := by decide
      simp [hadm, h1]
    · simp [hadm]
  simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl hfiber

private theorem map_cycleWeekdayTotal_eq (d : ℕ) :
    (List.finRange 7).map (cycleWeekdayTotal d) =
      (List.finRange 7).map fun D ↦
        ∑ q ∈ Finset.range 16, ∑ r ∈ Finset.range 25, yearMultiplicity d D (q * 25 + r) :=
  List.map_congr_left fun D _ ↦ cycleWeekdayTotal_eq_block_sum d D

/-- Table 1 row for `d = 1` (and `8, 15, 22`): `[688, 684, 687, 685, 685, 687, 684]`. -/
theorem table1_row_1 :
    (List.finRange 7).map (cycleWeekdayTotal 1) = [688, 684, 687, 685, 685, 687, 684] := by
  rw [map_cycleWeekdayTotal_eq]
  decide

/-- Table 1 row for `d = 2` (and `9, 16, 23`): `[684, 688, 684, 687, 685, 685, 687]`. -/
theorem table1_row_2 :
    (List.finRange 7).map (cycleWeekdayTotal 2) = [684, 688, 684, 687, 685, 685, 687] := by
  rw [map_cycleWeekdayTotal_eq]
  decide

/-- Table 1 row for `d = 3` (and `10, 17, 24`): `[687, 684, 688, 684, 687, 685, 685]`. -/
theorem table1_row_3 :
    (List.finRange 7).map (cycleWeekdayTotal 3) = [687, 684, 688, 684, 687, 685, 685] := by
  rw [map_cycleWeekdayTotal_eq]
  decide

/-- Table 1 row for `d = 4` (and `11, 18, 25`): `[685, 687, 684, 688, 684, 687, 685]`. -/
theorem table1_row_4 :
    (List.finRange 7).map (cycleWeekdayTotal 4) = [685, 687, 684, 688, 684, 687, 685] := by
  rw [map_cycleWeekdayTotal_eq]
  decide

/-- Table 1 row for `d = 5` (and `12, 19, 26`): `[685, 685, 687, 684, 688, 684, 687]`. -/
theorem table1_row_5 :
    (List.finRange 7).map (cycleWeekdayTotal 5) = [685, 685, 687, 684, 688, 684, 687] := by
  rw [map_cycleWeekdayTotal_eq]
  decide

/-- Table 1 row for `d = 6` (and `13, 20, 27`, including Friday the 13th at `D = 5` with `688`):
`[687, 685, 685, 687, 684, 688, 684]`. -/
theorem table1_row_6 :
    (List.finRange 7).map (cycleWeekdayTotal 6) = [687, 685, 685, 687, 684, 688, 684] := by
  rw [map_cycleWeekdayTotal_eq]
  decide

/-- Table 1 row for `d = 7` (and `14, 21, 28`): `[684, 687, 685, 685, 687, 684, 688]`. -/
theorem table1_row_7 :
    (List.finRange 7).map (cycleWeekdayTotal 7) = [684, 687, 685, 685, 687, 684, 688] := by
  rw [map_cycleWeekdayTotal_eq]
  decide

/-- Table 1 row for `d = 29`: `[644, 641, 644, 642, 642, 643, 641]`. -/
theorem table1_row_29 :
    (List.finRange 7).map (cycleWeekdayTotal 29) = [644, 641, 644, 642, 642, 643, 641] := by
  rw [map_cycleWeekdayTotal_eq]
  decide

/-- Table 1 row for `d = 30`: `[627, 631, 626, 631, 627, 629, 629]`. -/
theorem table1_row_30 :
    (List.finRange 7).map (cycleWeekdayTotal 30) = [627, 631, 626, 631, 627, 629, 629] := by
  rw [map_cycleWeekdayTotal_eq]
  decide

/-- Table 1 row for `d = 31`: `[400, 399, 401, 398, 402, 399, 401]`. -/
theorem table1_row_31 :
    (List.finRange 7).map (cycleWeekdayTotal 31) = [400, 399, 401, 398, 402, 399, 401] := by
  rw [map_cycleWeekdayTotal_eq]
  decide

private theorem table1_submatrix_eq :
    (List.finRange 7).map (fun d ↦ (List.finRange 7).map (cycleWeekdayTotal (d.val + 1))) =
      [[688, 684, 687, 685, 685, 687, 684],
       [684, 688, 684, 687, 685, 685, 687],
       [687, 684, 688, 684, 687, 685, 685],
       [685, 687, 684, 688, 684, 687, 685],
       [685, 685, 687, 684, 688, 684, 687],
       [687, 685, 685, 687, 684, 688, 684],
       [684, 687, 685, 685, 687, 684, 688]] := by
  have h : (List.finRange 7).map (fun d ↦ (List.finRange 7).map (cycleWeekdayTotal (d.val + 1))) =
      [(List.finRange 7).map (cycleWeekdayTotal 1),
       (List.finRange 7).map (cycleWeekdayTotal 2),
       (List.finRange 7).map (cycleWeekdayTotal 3),
       (List.finRange 7).map (cycleWeekdayTotal 4),
       (List.finRange 7).map (cycleWeekdayTotal 5),
       (List.finRange 7).map (cycleWeekdayTotal 6),
       (List.finRange 7).map (cycleWeekdayTotal 7)] := rfl
  rw [h, table1_row_1, table1_row_2, table1_row_3, table1_row_4,
    table1_row_5, table1_row_6, table1_row_7]

private theorem cycleWeekdayTotal_le_7_lookup (d D : Fin 7) :
    cycleWeekdayTotal (d.val + 1) D =
      ([[688, 684, 687, 685, 685, 687, 684],
        [684, 688, 684, 687, 685, 685, 687],
        [687, 684, 688, 684, 687, 685, 685],
        [685, 687, 684, 688, 684, 687, 685],
        [685, 685, 687, 684, 688, 684, 687],
        [687, 685, 685, 687, 684, 688, 684],
        [684, 687, 685, 685, 687, 684, 688]][d.val]!)[D.val]! := by
  have hrow := congrArg (fun M ↦ (M[d.val]!)[D.val]!) table1_submatrix_eq
  simpa using hrow

/-- Symmetry of the `7 × 7` Toeplitz sub-matrix in Table 1 for `1 ≤ d₁, d₂ ≤ 7`. -/
theorem table1_toeplitz_symmetry (d₁ d₂ : Fin 7) :
    cycleWeekdayTotal (d₁.val + 1) d₂ = cycleWeekdayTotal (d₂.val + 1) d₁ := by
  rw [cycleWeekdayTotal_le_7_lookup, cycleWeekdayTotal_le_7_lookup]
  revert d₁ d₂
  decide

/-- For `d ∈ {1, ..., 7}`, the maximum weekday total in Table 1 is `688`, attained uniquely on the
main diagonal `D + 1 = d`. -/
theorem table1_max_le_7 (d D : Fin 7) :
    cycleWeekdayTotal (d.val + 1) D ≤ 688 ∧
      (cycleWeekdayTotal (d.val + 1) D = 688 ↔ D = d) := by
  rw [cycleWeekdayTotal_le_7_lookup]
  revert d D
  decide

/-- For `d = 29`, the maximum weekday total in Table 1 is `644`, attained at `D = 0` (Sunday) and
`D = 2` (Tuesday). -/
theorem table1_max_29 (D : Fin 7) :
    cycleWeekdayTotal 29 D ≤ 644 ∧
      (cycleWeekdayTotal 29 D = 644 ↔ D.val = 0 ∨ D.val = 2) := by
  simp only [cycleWeekdayTotal_eq_block_sum]
  revert D
  decide

/-- For `d = 30`, the maximum weekday total in Table 1 is `631`, attained at `D = 1` (Monday) and
`D = 3` (Wednesday). -/
theorem table1_max_30 (D : Fin 7) :
    cycleWeekdayTotal 30 D ≤ 631 ∧
      (cycleWeekdayTotal 30 D = 631 ↔ D.val = 1 ∨ D.val = 3) := by
  simp only [cycleWeekdayTotal_eq_block_sum]
  revert D
  decide

/-- For `d = 31`, the maximum weekday total in Table 1 is `402`, attained uniquely at `D = 4`
(Thursday). -/
theorem table1_max_31 (D : Fin 7) :
    cycleWeekdayTotal 31 D ≤ 402 ∧
      (cycleWeekdayTotal 31 D = 402 ↔ D.val = 4) := by
  simp only [cycleWeekdayTotal_eq_block_sum]
  revert D
  decide

private theorem modSevenRep_bounds (d : ℕ) :
    1 ≤ modSevenRep d ∧ modSevenRep d ≤ 7 ∧ (modSevenRep d : ℤ) % 7 = (d : ℤ) % 7 := by
  unfold modSevenRep
  split_ifs with h <;> omega

private theorem dayOfWeek_modSevenRep (d m y : ℕ) :
    dayOfWeek d m y = dayOfWeek (modSevenRep d) m y := by
  obtain ⟨_, _, hmod⟩ := modSevenRep_bounds d
  ext
  simp only [dayOfWeek]
  have hraw : dayOfWeekRaw d m y % 7 = dayOfWeekRaw (modSevenRep d) m y % 7 := by
    unfold dayOfWeekRaw
    omega
  rw [hraw]

private theorem dayOfWeek_shift_one {dBar m y : ℕ} (D : Fin 7) :
    dayOfWeek dBar m y = D ↔ dayOfWeek 1 m y = toeplitzShift dBar D := by
  simp only [Fin.ext_iff, dayOfWeek, toeplitzShift]
  have hraw : dayOfWeekRaw dBar m y = dayOfWeekRaw 1 m y + ((dBar : ℤ) - 1) := by
    unfold dayOfWeekRaw
    omega
  have hnonneg1 : 0 ≤ dayOfWeekRaw dBar m y % 7 := Int.emod_nonneg _ (by decide)
  have hnonneg2 : 0 ≤ dayOfWeekRaw 1 m y % 7 := Int.emod_nonneg _ (by decide)
  have hnonneg3 : 0 ≤ ((D.val : ℤ) + 1 - (dBar : ℤ)) % 7 := Int.emod_nonneg _ (by decide)
  have hlt1 : dayOfWeekRaw dBar m y % 7 < 7 := Int.emod_lt_of_pos _ (by decide)
  have hlt2 : dayOfWeekRaw 1 m y % 7 < 7 := Int.emod_lt_of_pos _ (by decide)
  have hlt3 : ((D.val : ℤ) + 1 - (dBar : ℤ)) % 7 < 7 := Int.emod_lt_of_pos _ (by decide)
  have hD : D.val < 7 := D.isLt
  omega

private theorem isAdmissibleDate_iff_of_le_28 {d₁ d₂ m y : ℕ}
    (h1 : 1 ≤ d₁) (h2 : d₁ ≤ 28) (h3 : 1 ≤ d₂) (h4 : d₂ ≤ 28)
    (hm1 : 1 ≤ m) (hm12 : m ≤ 12) :
    IsAdmissibleDate d₁ m y ↔ IsAdmissibleDate d₂ m y := by
  unfold IsAdmissibleDate monthDays
  cases hb : isLeapYear y <;> interval_cases m <;> simp_all <;> omega

/-- First Toeplitz reduction step for `1 ≤ d ≤ 28`: `M(d, D) = M(d̄, D)`. -/
theorem multiplicitySeq_eq_modSevenRep {d : ℕ} (hd1 : 1 ≤ d) (hd28 : d ≤ 28) (D : Fin 7) :
    multiplicitySeq d D = multiplicitySeq (modSevenRep d) D := by
  obtain ⟨hrep1, hrep7, _⟩ := modSevenRep_bounds d
  unfold multiplicitySeq
  refine List.flatMap_congr fun q _ ↦ ?_
  refine List.map_congr_left fun r _ ↦ ?_
  unfold yearMultiplicity
  refine congrArg List.length (List.filter_congr fun m hm ↦ ?_)
  obtain ⟨hm1, hm12⟩ : 1 ≤ m ∧ m ≤ 12 := by
    simp only [List.mem_range'] at hm
    omega
  simp only [decide_eq_decide]
  refine ⟨fun ⟨hadm, hdow⟩ ↦ ⟨?_, ?_⟩, fun ⟨hadm, hdow⟩ ↦ ⟨?_, ?_⟩⟩
  · exact (isAdmissibleDate_iff_of_le_28 hd1 hd28 hrep1 (by omega) hm1 hm12).mp hadm
  · rwa [← dayOfWeek_modSevenRep d]
  · exact (isAdmissibleDate_iff_of_le_28 hd1 hd28 hrep1 (by omega) hm1 hm12).mpr hadm
  · rwa [dayOfWeek_modSevenRep d]

/-- Second Toeplitz reduction step for `1 ≤ d ≤ 28`: `M(d, D) = M(1, T_7(d̄, D))`. -/
theorem multiplicitySeq_toeplitz {d : ℕ} (hd1 : 1 ≤ d) (hd28 : d ≤ 28) (D : Fin 7) :
    multiplicitySeq d D = multiplicitySeq 1 (toeplitzShift (modSevenRep d) D) := by
  rw [multiplicitySeq_eq_modSevenRep hd1 hd28 D]
  obtain ⟨hrep1, hrep7, _⟩ := modSevenRep_bounds d
  unfold multiplicitySeq
  refine List.flatMap_congr fun q _ ↦ ?_
  refine List.map_congr_left fun r _ ↦ ?_
  unfold yearMultiplicity
  refine congrArg List.length (List.filter_congr fun m hm ↦ ?_)
  obtain ⟨hm1, hm12⟩ : 1 ≤ m ∧ m ≤ 12 := by
    simp only [List.mem_range'] at hm
    omega
  simp only [decide_eq_decide]
  refine ⟨fun ⟨hadm, hdow⟩ ↦ ⟨?_, ?_⟩, fun ⟨hadm, hdow⟩ ↦ ⟨?_, ?_⟩⟩
  · exact (isAdmissibleDate_iff_of_le_28 hrep1 (by omega) (by decide) (by decide) hm1 hm12).mp hadm
  · exact (dayOfWeek_shift_one D).mp hdow
  · exact (isAdmissibleDate_iff_of_le_28 hrep1 (by omega) (by decide) (by decide) hm1 hm12).mpr hadm
  · exact (dayOfWeek_shift_one D).mpr hdow

/-- Complete `7 × 7` Toeplitz shift matrix `T_7(d̄, D)` from Table 2. -/
theorem table2_matrix :
    (List.range' 1 7).map (fun dBar ↦ (List.finRange 7).map fun D ↦ (toeplitzShift dBar D).val) =
      [[0, 1, 2, 3, 4, 5, 6],
       [6, 0, 1, 2, 3, 4, 5],
       [5, 6, 0, 1, 2, 3, 4],
       [4, 5, 6, 0, 1, 2, 3],
       [3, 4, 5, 6, 0, 1, 2],
       [2, 3, 4, 5, 6, 0, 1],
       [1, 2, 3, 4, 5, 6, 0]] := by
  decide

/-- Worked example below Table 2: `M(17, 4) = M(17̄, 4) = M(3, 4) = M(1, 2)`. -/
theorem table2_example_17_4 :
    multiplicitySeq 17 4 = multiplicitySeq (modSevenRep 17) 4 ∧
      multiplicitySeq (modSevenRep 17) 4 = multiplicitySeq 3 4 ∧
      multiplicitySeq 3 4 = multiplicitySeq 1 2 := by
  refine ⟨multiplicitySeq_eq_modSevenRep (by decide) (by decide) 4, rfl, ?_⟩
  exact multiplicitySeq_toeplitz (by decide) (by decide) 4

end

end Papers.arxiv_2311_13646

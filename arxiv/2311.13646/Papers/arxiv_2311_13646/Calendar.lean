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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Rat.Floor
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Gregorian Calendar Day-of-Week Congruence and 400-Year Cycle Counts

Formalizes Section 1 of Wolfdieter Lang, *Four Sequences of Length 28 and the Gregorian Calendar*
(`arXiv:2311.13646v1`): the Gregorian leap-year rule, admissible dates, Zeller-type weekday
congruence `D(d, m, y)` (Equation (1.1)), 400-year periodicity `D(d, m, y + 400) = D(d, m, y)`, and
total day and occurrence counts over a 400-year Gregorian cycle.

## Main declarations

- `Papers.«arxiv-2311.13646».isLeapYear` and `leapIndicator`: Gregorian leap-year predicate and
  indicator `L(y) ∈ {0, 1}`.
- `Papers.«arxiv-2311.13646».monthDays` and `IsAdmissibleDate`: admissible calendar dates
  `(d, m, y)` excluding impossible month-day combinations.
- `Papers.«arxiv-2311.13646».dayOfWeek`: Zeller-type weekday map `D(d, m, y) ∈ Fin 7`
  (`0 = Sunday, ..., 6 = Saturday`).
- `Papers.«arxiv-2311.13646».dayOfWeek_add_400`: 400-year periodicity
  `D(d, m, y + 400) = D(d, m, y)`.
- `Papers.«arxiv-2311.13646».cycle_total_days`: total number of days `146097 = 7 * 20871` across
  97 leap years and 303 ordinary years in a 400-year cycle.

## Source correspondence

- Equation (1.1) and Section 1 (`ArXivGregCalendarv2.tex`, lines 85–103): `dayOfWeek`,
  `floor_rational_month_term`, `dayOfWeek_gregorian_start`, `dayOfWeek_add_400`,
  `cycle_leap_year_count`, `cycle_ordinary_year_count`, `cycle_total_days`, and
  `cycle_day_appearances_*`.
-/

namespace Papers.arxiv_2311_13646

@[expose] public section

/-- Gregorian leap-year predicate: a year `y` is leap iff `4 ∣ y` and either `¬ 100 ∣ y` or
`400 ∣ y`. -/
def isLeapYear (y : ℕ) : Bool :=
  (y % 4 == 0) && ((y % 100 != 0) || (y % 400 == 0))

/-- Gregorian leap-year indicator `L(y) ∈ {0, 1}` (`1` for leap years, `0` otherwise). -/
def leapIndicator (y : ℕ) : ℕ :=
  if isLeapYear y then 1 else 0

/-- Number of days in month `m ∈ {1, ..., 12}` of Gregorian year `y` (`0` outside `1..12`). -/
def monthDays (m y : ℕ) : ℕ :=
  match m with
  | 2 => if isLeapYear y then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
  | _ => 0

/-- Admissibility predicate for a Gregorian date `(d, m, y)`: `1 ≤ m ≤ 12` and
`1 ≤ d ≤ monthDays m y`. -/
def IsAdmissibleDate (d m y : ℕ) : Prop :=
  1 ≤ d ∧ 1 ≤ m ∧ m ≤ 12 ∧ d ≤ monthDays m y

instance instDecidableIsAdmissibleDate (d m y : ℕ) : Decidable (IsAdmissibleDate d m y) := by
  unfold IsAdmissibleDate
  infer_instance

/-- Shifted month index `M(m)` with March = 1, ..., December = 10, January = 11, February = 12. -/
def shiftedMonth (m : ℕ) : ℕ :=
  if (m + 10) % 12 = 0 then 12 else (m + 10) % 12

/-- Last two decimal digits `T(y) = y mod 100` of year `y`. -/
def yearLastTwo (y : ℕ) : ℕ :=
  y % 100

/-- Century quotient `H(y) = ⌊y / 100⌋` of year `y`. -/
def yearFirstTwo (y : ℕ) : ℕ :=
  y / 100

/-- Unreduced integer expression inside Zeller's congruence (Equation (1.1)). -/
def dayOfWeekRaw (d m y : ℕ) : ℤ :=
  (d : ℤ) + ((13 * (shiftedMonth m : ℤ) - 1) / 5) + (yearLastTwo y : ℤ) +
    ((yearLastTwo y : ℤ) / 4) + ((yearFirstTwo y : ℤ) / 4) - 2 * (yearFirstTwo y : ℤ) -
    ((leapIndicator y : ℤ) + 1) * ((shiftedMonth m : ℤ) / 11)

/-- Gregorian day of the week `D(d, m, y) ∈ Fin 7` (`0` = Sunday, ..., `6` = Saturday). -/
def dayOfWeek (d m y : ℕ) : Fin 7 :=
  ⟨((dayOfWeekRaw d m y) % 7).toNat, by
    have hnonneg : 0 ≤ dayOfWeekRaw d m y % 7 := Int.emod_nonneg _ (by decide)
    have hlt : dayOfWeekRaw d m y % 7 < 7 := Int.emod_lt_of_pos _ (by decide)
    omega⟩

/-- Number of admissible appearances of day `d` across all 12 months and 400 years of a cycle. -/
def cycleDayAppearances (d : ℕ) : ℕ :=
  ∑ y ∈ Finset.range 400,
    ((Finset.Icc 1 12).filter (fun m ↦ IsAdmissibleDate d m y)).card

end

public section

/-- Characterization of `leapIndicator y = 0` matching the Gregorian non-leap rule. -/
theorem leapIndicator_eq_zero_iff (y : ℕ) :
    leapIndicator y = 0 ↔ y % 4 ≠ 0 ∨ (y % 100 = 0 ∧ y % 400 ≠ 0) := by
  unfold leapIndicator isLeapYear
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne, ne_eq,
    ite_eq_right_iff, one_ne_zero, imp_false, not_and, not_or, not_not]
  omega

/-- Year `1900` is not a leap year (`L(1900) = 0`). -/
theorem leapIndicator_1900 : leapIndicator 1900 = 0 := by
  decide

/-- Year `2000` is a leap year (`L(2000) = 1`). -/
theorem leapIndicator_2000 : leapIndicator 2000 = 1 := by
  decide

/-- Equivalence between `IsAdmissibleDate` (for `1 ≤ d ≤ 31`, `1 ≤ m ≤ 12`) and exclusion of
nonexistent calendar dates (`Feb 29` in non-leap years, `Feb 30`, and `31` in 30-day months). -/
theorem isAdmissibleDate_iff_not_excluded {d m y : ℕ}
    (hd1 : 1 ≤ d) (hd31 : d ≤ 31) (hm1 : 1 ≤ m) (hm12 : m ≤ 12) :
    IsAdmissibleDate d m y ↔
      ¬ ((d = 29 ∧ m = 2 ∧ leapIndicator y = 0) ∨
         (d = 30 ∧ m = 2) ∨
         (d = 31 ∧ m ∈ ({2, 4, 6, 9, 11} : Finset ℕ))) := by
  have hall : ∀ b : Bool, ∀ d ∈ Finset.Icc 1 31, ∀ m ∈ Finset.Icc 1 12,
      (1 ≤ d ∧ 1 ≤ m ∧ m ≤ 12 ∧ d ≤
        match m with
        | 2 => if b then 29 else 28
        | 4 | 6 | 9 | 11 => 30
        | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
        | _ => 0) ↔
      ¬ ((d = 29 ∧ m = 2 ∧ (if b then 1 else 0) = 0) ∨
         (d = 30 ∧ m = 2) ∨
         (d = 31 ∧ m ∈ ({2, 4, 6, 9, 11} : Finset ℕ))) := by
    decide
  simpa only [IsAdmissibleDate, monthDays, leapIndicator] using
    hall (isLeapYear y) d (Finset.mem_Icc.mpr ⟨hd1, hd31⟩) m (Finset.mem_Icc.mpr ⟨hm1, hm12⟩)

/-- Equivalence between the decimal floor term `⌊2.6 M(m) - 0.2⌋` in Equation (1.1) and the
integer floor `(13 * M(m) - 1) / 5` for every month `m ∈ {1, ..., 12}`. -/
theorem floor_rational_month_term {m : ℕ} (hm1 : 1 ≤ m) (hm12 : m ≤ 12) :
    ⌊(26 / 10 : ℚ) * (shiftedMonth m : ℚ) - (2 / 10 : ℚ)⌋ =
      (13 * (shiftedMonth m : ℤ) - 1) / 5 := by
  interval_cases m <;> norm_num [shiftedMonth]

/-- Start of the Gregorian calendar: October 15, 1582 is a Friday (`D(15, 10, 1582) = 5`). -/
theorem dayOfWeek_gregorian_start : dayOfWeek 15 10 1582 = ⟨5, by decide⟩ := by
  decide

/-- Weekdays of the first day of each month `m = 1, ..., 12` in year `0`:
`[6, 2, 3, 6, 1, 4, 6, 2, 5, 0, 3, 5]`. -/
theorem yearZero_first_months :
    (List.range' 1 12).map (fun m ↦ (dayOfWeek 1 m 0).val) =
      [6, 2, 3, 6, 1, 4, 6, 2, 5, 0, 3, 5] := by
  decide

/-- Periodicity of `isLeapYear` under shifting by `400` years. -/
theorem isLeapYear_add_400 (y : ℕ) : isLeapYear (y + 400) = isLeapYear y := by
  unfold isLeapYear
  have h4 : (y + 400) % 4 = y % 4 := by omega
  have h100 : (y + 400) % 100 = y % 100 := by omega
  have h400 : (y + 400) % 400 = y % 400 := by omega
  simp [h4, h100, h400]

/-- Periodicity of `leapIndicator` under shifting by `400` years. -/
theorem leapIndicator_add_400 (y : ℕ) : leapIndicator (y + 400) = leapIndicator y := by
  simp [leapIndicator, isLeapYear_add_400]

/-- Periodicity of `monthDays` under shifting by `400` years. -/
theorem monthDays_add_400 (m y : ℕ) : monthDays m (y + 400) = monthDays m y := by
  unfold monthDays
  rw [isLeapYear_add_400]

/-- Periodicity of `IsAdmissibleDate` under shifting by `400` years. -/
theorem isAdmissibleDate_add_400 (d m y : ℕ) :
    IsAdmissibleDate d m (y + 400) ↔ IsAdmissibleDate d m y := by
  simp [IsAdmissibleDate, monthDays_add_400]

/-- Periodicity of the Gregorian day-of-week function `D(d, m, y + 400) = D(d, m, y)` for all
`d, m, y : ℕ`. -/
theorem dayOfWeek_add_400 (d m y : ℕ) : dayOfWeek d m (y + 400) = dayOfWeek d m y := by
  ext
  simp only [dayOfWeek]
  have hraw : dayOfWeekRaw d m (y + 400) = dayOfWeekRaw d m y - 7 := by
    unfold dayOfWeekRaw yearLastTwo yearFirstTwo
    rw [leapIndicator_add_400]
    omega
  rw [hraw]
  have hmod : (dayOfWeekRaw d m y - 7) % 7 = dayOfWeekRaw d m y % 7 := by omega
  rw [hmod]

private theorem sum_range_mul_25 (k : ℕ) (f : ℕ → ℕ) :
    ∑ y ∈ Finset.range (k * 25), f y =
      ∑ q ∈ Finset.range k, ∑ r ∈ Finset.range 25, f (q * 25 + r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih,
      Finset.sum_range_succ (fun q ↦ ∑ r ∈ Finset.range 25, f (q * 25 + r))]

private theorem sum_range_400 (f : ℕ → ℕ) :
    ∑ y ∈ Finset.range 400, f y =
      ∑ q ∈ Finset.range 16, ∑ r ∈ Finset.range 25, f (q * 25 + r) :=
  sum_range_mul_25 16 f

private theorem card_range_filter (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((Finset.range n).filter p).card = ∑ y ∈ Finset.range n, if p y then 1 else 0 := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

/-- A 400-year Gregorian cycle contains `97` leap years. -/
theorem cycle_leap_year_count :
    ((Finset.range 400).filter (fun y ↦ isLeapYear y = true)).card = 97 := by
  rw [card_range_filter, sum_range_400]
  decide

/-- A 400-year Gregorian cycle contains `303` ordinary (non-leap) years. -/
theorem cycle_ordinary_year_count :
    ((Finset.range 400).filter (fun y ↦ isLeapYear y = false)).card = 303 := by
  rw [card_range_filter, sum_range_400]
  decide

private theorem sum_monthDays_eq (y : ℕ) :
    (∑ m ∈ Finset.Icc 1 12, monthDays m y) = if isLeapYear y then 366 else 365 := by
  unfold monthDays
  cases hb : isLeapYear y
  · simp only [Bool.false_eq_true, ↓reduceIte]
    decide
  · simp only [↓reduceIte]
    decide

/-- Every 400-year Gregorian cycle has `146097 = 7 * 20871` days. -/
theorem cycle_total_days :
    (∑ y ∈ Finset.range 400, ∑ m ∈ Finset.Icc 1 12, monthDays m y) = 146097 ∧
      146097 = 7 * 20871 := by
  simp_rw [sum_monthDays_eq]
  rw [sum_range_400]
  decide

private theorem twenty_eight_le_monthDays {m : ℕ} (hm1 : 1 ≤ m) (hm12 : m ≤ 12) (y : ℕ) :
    28 ≤ monthDays m y := by
  unfold monthDays
  cases hb : isLeapYear y <;> interval_cases m <;> simp_all

/-- Any day of the month `d ∈ {1, ..., 28}` appears `12 * 400 = 4800` times in a 400-year cycle,
and `4800` is not divisible by `7`. -/
theorem cycle_day_appearances_le_28 {d : ℕ} (hd1 : 1 ≤ d) (hd28 : d ≤ 28) :
    cycleDayAppearances d = 4800 ∧ 4800 % 7 ≠ 0 := by
  have hfilter : ∀ y : ℕ,
      (Finset.Icc 1 12).filter (fun m ↦ IsAdmissibleDate d m y) = Finset.Icc 1 12 := by
    intro y
    rw [Finset.filter_eq_self]
    intro m hm
    obtain ⟨hm1, hm12⟩ := Finset.mem_Icc.mp hm
    exact ⟨hd1, hm1, hm12, le_trans hd28 (twenty_eight_le_monthDays hm1 hm12 y)⟩
  unfold cycleDayAppearances
  simp [hfilter]

private theorem card_admissible_29 (y : ℕ) :
    ((Finset.Icc 1 12).filter (fun m ↦ IsAdmissibleDate 29 m y)).card =
      if isLeapYear y then 12 else 11 := by
  have h : ∀ b : Bool,
      ((Finset.Icc 1 12).filter (fun m ↦
        1 ≤ 29 ∧ 1 ≤ m ∧ m ≤ 12 ∧ 29 ≤
          match m with
          | 2 => if b then 29 else 28
          | 4 | 6 | 9 | 11 => 30
          | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
          | _ => 0)).card = if b then 12 else 11 := by
    decide
  refine (congrArg Finset.card (Finset.filter_congr fun m _ ↦ ?_)).trans (h (isLeapYear y))
  simp [IsAdmissibleDate, monthDays]

private theorem card_admissible_30 (y : ℕ) :
    ((Finset.Icc 1 12).filter (fun m ↦ IsAdmissibleDate 30 m y)).card = 11 := by
  have h : ∀ b : Bool,
      ((Finset.Icc 1 12).filter (fun m ↦
        1 ≤ 30 ∧ 1 ≤ m ∧ m ≤ 12 ∧ 30 ≤
          match m with
          | 2 => if b then 29 else 28
          | 4 | 6 | 9 | 11 => 30
          | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
          | _ => 0)).card = 11 := by
    decide
  refine (congrArg Finset.card (Finset.filter_congr fun m _ ↦ ?_)).trans (h (isLeapYear y))
  simp [IsAdmissibleDate, monthDays]

private theorem card_admissible_31 (y : ℕ) :
    ((Finset.Icc 1 12).filter (fun m ↦ IsAdmissibleDate 31 m y)).card = 7 := by
  have h : ∀ b : Bool,
      ((Finset.Icc 1 12).filter (fun m ↦
        1 ≤ 31 ∧ 1 ≤ m ∧ m ≤ 12 ∧ 31 ≤
          match m with
          | 2 => if b then 29 else 28
          | 4 | 6 | 9 | 11 => 30
          | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
          | _ => 0)).card = 7 := by
    decide
  refine (congrArg Finset.card (Finset.filter_congr fun m _ ↦ ?_)).trans (h (isLeapYear y))
  simp [IsAdmissibleDate, monthDays]

/-- Day `29` appears `12 * 97 + 11 * 303 = 4497` times in a 400-year Gregorian cycle. -/
theorem cycle_day_appearances_29 :
    cycleDayAppearances 29 = 4497 ∧ 12 * 97 + 11 * 303 = 4497 := by
  unfold cycleDayAppearances
  simp_rw [card_admissible_29]
  rw [sum_range_400]
  decide

/-- Day `30` appears `11 * 400 = 4400` times in a 400-year Gregorian cycle. -/
theorem cycle_day_appearances_30 :
    cycleDayAppearances 30 = 4400 ∧ 11 * 400 = 4400 := by
  unfold cycleDayAppearances
  simp [card_admissible_30]

/-- Day `31` appears `7 * 400 = 2800` times in a 400-year Gregorian cycle (`7 ∣ 2800`). -/
theorem cycle_day_appearances_31 :
    cycleDayAppearances 31 = 2800 ∧ 7 * 400 = 2800 ∧ 2800 % 7 = 0 := by
  unfold cycleDayAppearances
  simp [card_admissible_31]

end

end Papers.arxiv_2311_13646

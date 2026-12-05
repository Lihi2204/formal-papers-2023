module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Jones, David McCune, Jennifer M.
   Wilson, "Proportional Consistency of Apportionment Methods", arXiv:2311.06969 (v1),
   https://arxiv.org/abs/2311.06969. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Order

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions and API for Apportionment Methods

This module formalizes the foundational apportionment quantities, properties, and method
definitions from Jones, McCune, and Wilson, *Proportional Consistency of Apportionment Methods*
(`arXiv:2311.06969v1`), working under standard Lean axioms.

## Main declarations

- `totalPop`, `popProp`, `quota`, `shiftQuota`, `nearestSeat`, `ApportionmentMethod`:
  standing population totals, shares, standard/shifted quotas, nearest-integer rounding,
  and set-valued apportionment methods.
- `IsHomogeneous`, `IsWeaklyProportional`, `IsPropConsistent`, `IsProportional`:
  Balinski–Young proportionality properties.
- `SatisfiesQuotaAlloc`, `SatisfiesQuota`, `lowerQuotaSet`, `upperQuotaSet`:
  quota satisfaction and lower/upper quota index sets.
- `IsRoundingRule`, `divisorMethod`, `stationaryRule`, `hillHuntingtonRule`, `deanRule`:
  divisor methods and classical rounding rules, with homogeneity and weak proportionality.
- `shiftQuotaMethod`, `larMethod`, `smlMethod`, `lqeAlloc`, `lqeMethod`, `suqAlloc`, `suqMethod`,
  `nieAlloc`, `nieMethod`, `nisAlloc`, `nisMethod`: quota-based and nearest-integer methods.

## Source correspondence

- Standing notation, divisor methods, and shift-quota methods: Preliminaries section.
- Homogeneity, weak proportionality, proportional consistency, and proportionality: Preliminaries
  section.
- Quota satisfaction and lower/upper quota sets, LAR, SML, LQE, SUQ, NIE, and NIS methods:
  Divisor and Quota Methods and Proportional Consistency section.
-/

@[expose] public section

namespace Papers.arxiv_2311_06969

/-! ### Standing Quotas and Nearest-Integer Rounding -/

/-- Total population across all `n` states for population vector `v`. -/
noncomputable def totalPop {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ∑ i, v i

/-- Population proportion `v i / ∑ j, v j` of state `i`. -/
noncomputable def popProp {n : ℕ} (v : Fin n → ℝ) (i : Fin n) : ℝ :=
  v i / totalPop v

/-- Standard quota `H * v i / ∑ j, v j` of state `i` for house size `H`. -/
noncomputable def quota {n : ℕ} (v : Fin n → ℝ) (H : ℕ) (i : Fin n) : ℝ :=
  (H : ℝ) * popProp v i

/-- Shifted quota `(H + s) * v i / ∑ j, v j` of state `i` for shift parameter `s`. -/
noncomputable def shiftQuota (s : ℝ) {n : ℕ} (v : Fin n → ℝ) (H : ℕ) (i : Fin n) : ℝ :=
  ((H : ℝ) + s) * popProp v i

/-- Nearest-integer rounding `⌊x + 1 / 2⌋₊` on nonnegative real numbers, breaking `.5` ties
upward. -/
noncomputable def nearestSeat (x : ℝ) : ℕ :=
  ⌊x + 1 / 2⌋₊

/-- A set-valued apportionment method mapping population profiles `Fin n → ℝ` and house sizes
`H : ℕ` to sets of seat allocations `Fin n → ℕ`. -/
abbrev ApportionmentMethod :=
  ∀ {n : ℕ}, (Fin n → ℝ) → ℕ → Set (Fin n → ℕ)

theorem totalPop_def {n : ℕ} (v : Fin n → ℝ) : totalPop v = ∑ i, v i := rfl

theorem popProp_def {n : ℕ} (v : Fin n → ℝ) (i : Fin n) : popProp v i = v i / totalPop v := rfl

theorem quota_def {n : ℕ} (v : Fin n → ℝ) (H : ℕ) (i : Fin n) :
    quota v H i = (H : ℝ) * popProp v i := rfl

theorem shiftQuota_def (s : ℝ) {n : ℕ} (v : Fin n → ℝ) (H : ℕ) (i : Fin n) :
    shiftQuota s v H i = ((H : ℝ) + s) * popProp v i := rfl

theorem nearestSeat_def (x : ℝ) : nearestSeat x = ⌊x + 1 / 2⌋₊ := rfl

/-- When `0 < n` and every state has positive population, total population is positive. -/
theorem totalPop_pos {n : ℕ} {v : Fin n → ℝ} (hn : 0 < n) (hv : ∀ i, 0 < v i) :
    0 < totalPop v :=
  Finset.sum_pos (fun i _ ↦ hv i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩

/-- Every state has positive population proportion when all populations are positive. -/
theorem popProp_pos {n : ℕ} {v : Fin n → ℝ} (hv : ∀ i, 0 < v i) (i : Fin n) :
    0 < popProp v i :=
  div_pos (hv i) (totalPop_pos (lt_of_le_of_lt (Nat.zero_le _) i.isLt) hv)

/-- Every state's population proportion is at most `1` when all populations are positive. -/
theorem popProp_le_one {n : ℕ} {v : Fin n → ℝ} (hv : ∀ i, 0 < v i) (i : Fin n) :
    popProp v i ≤ 1 := by
  have htot : 0 < totalPop v :=
    totalPop_pos (lt_of_le_of_lt (Nat.zero_le _) i.isLt) hv
  rw [popProp_def, div_le_one htot]
  exact Finset.single_le_sum (fun j _ ↦ (hv j).le) (Finset.mem_univ i)

/-- Population proportions sum to `1` whenever `0 < n` and all populations are positive. -/
@[simp]
theorem sum_popProp {n : ℕ} {v : Fin n → ℝ} (hn : 0 < n) (hv : ∀ i, 0 < v i) :
    ∑ i, popProp v i = 1 := by
  have htot : totalPop v ≠ 0 := (totalPop_pos hn hv).ne'
  simp only [popProp_def, ← Finset.sum_div]
  exact div_self htot

/-- Standard quotas are nonnegative when all state populations are positive. -/
theorem quota_nonneg {n : ℕ} {v : Fin n → ℝ} (hv : ∀ i, 0 < v i) (H : ℕ) (i : Fin n) :
    0 ≤ quota v H i :=
  mul_nonneg (Nat.cast_nonneg H) (popProp_pos hv i).le

/-- Standard quotas are positive when `0 < H` and all state populations are positive. -/
theorem quota_pos {n : ℕ} {v : Fin n → ℝ} (hv : ∀ i, 0 < v i) {H : ℕ} (hH : 0 < H)
    (i : Fin n) : 0 < quota v H i :=
  mul_pos (Nat.cast_pos.mpr hH) (popProp_pos hv i)

/-- Standard quotas sum to the house size `H` when `0 < n` and all populations are positive. -/
@[simp]
theorem sum_quota {n : ℕ} {v : Fin n → ℝ} (hn : 0 < n) (hv : ∀ i, 0 < v i) (H : ℕ) :
    ∑ i, quota v H i = H := by
  simp only [quota_def, ← Finset.mul_sum, sum_popProp hn hv, mul_one]

/-- Shifted quotas are nonnegative when `0 ≤ s` and all state populations are positive. -/
theorem shiftQuota_nonneg {n : ℕ} {v : Fin n → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hv : ∀ i, 0 < v i) (H : ℕ) (i : Fin n) : 0 ≤ shiftQuota s v H i :=
  mul_nonneg (add_nonneg (Nat.cast_nonneg H) hs) (popProp_pos hv i).le

/-- Shifted quotas sum to `H + s` when `0 < n` and all populations are positive. -/
@[simp]
theorem sum_shiftQuota (s : ℝ) {n : ℕ} {v : Fin n → ℝ} (hn : 0 < n) (hv : ∀ i, 0 < v i)
    (H : ℕ) : ∑ i, shiftQuota s v H i = (H : ℝ) + s := by
  simp only [shiftQuota_def, ← Finset.mul_sum, sum_popProp hn hv, mul_one]

/-- Positive scaling of populations leaves population proportions invariant. -/
@[simp]
theorem popProp_smul {n : ℕ} {v : Fin n → ℝ} {lam : ℝ} (hlam : 0 < lam) :
    popProp (fun i ↦ lam * v i) = popProp v := by
  ext i
  simp only [popProp_def, totalPop_def, ← Finset.mul_sum]
  exact mul_div_mul_left (v i) (∑ j, v j) hlam.ne'

/-- Positive scaling of populations leaves standard quotas invariant. -/
@[simp]
theorem quota_smul {n : ℕ} {v : Fin n → ℝ} {lam : ℝ} (hlam : 0 < lam) (H : ℕ) :
    quota (fun i ↦ lam * v i) H = quota v H := by
  ext i
  simp only [quota_def, popProp_smul hlam]

/-- Positive scaling of populations leaves shifted quotas invariant. -/
@[simp]
theorem shiftQuota_smul (s : ℝ) {n : ℕ} {v : Fin n → ℝ} {lam : ℝ} (hlam : 0 < lam) (H : ℕ) :
    shiftQuota s (fun i ↦ lam * v i) H = shiftQuota s v H := by
  ext i
  simp only [shiftQuota_def, popProp_smul hlam]

/-- Setting the shift parameter to `0` recovers the standard quota. -/
@[simp]
theorem shiftQuota_zero {n : ℕ} (v : Fin n → ℝ) (H : ℕ) : shiftQuota 0 v H = quota v H := by
  ext i
  simp [shiftQuota_def, quota_def]

/-- For nonnegative `x`, `nearestSeat x` coincides with Mathlib's `round x`. -/
theorem natCast_nearestSeat_eq_round {x : ℝ} (hx : 0 ≤ x) :
    (nearestSeat x : ℤ) = round x := by
  rw [nearestSeat_def, round_eq, Int.natCast_floor_eq_floor (by linarith)]

/-- Lower bound `(nearestSeat x : ℝ) - 1 / 2 ≤ x` for `0 ≤ x`. -/
theorem nearestSeat_sub_half_le {x : ℝ} (hx : 0 ≤ x) : (nearestSeat x : ℝ) - 1 / 2 ≤ x := by
  have h : (⌊x + 1 / 2⌋₊ : ℝ) ≤ x + 1 / 2 := Nat.floor_le (by linarith)
  rw [nearestSeat_def]
  linarith

/-- Strict upper bound `x < (nearestSeat x : ℝ) + 1 / 2` for all `x : ℝ`. -/
theorem lt_nearestSeat_add_half (x : ℝ) : x < (nearestSeat x : ℝ) + 1 / 2 := by
  have h : x + 1 / 2 < (⌊x + 1 / 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (x + 1 / 2)
  rw [nearestSeat_def]
  linarith

/-- Natural numbers are fixed by `nearestSeat`. -/
@[simp]
theorem nearestSeat_natCast (m : ℕ) : nearestSeat (m : ℝ) = m := by
  rw [nearestSeat_def, Nat.floor_eq_iff (by positivity)]
  constructor <;> linarith

/-- Shifting a nonnegative real by a natural number commutes with `nearestSeat`. -/
@[simp]
theorem nearestSeat_add_natCast {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    nearestSeat (x + m) = nearestSeat x + m := by
  rw [nearestSeat_def, add_right_comm, Nat.floor_add_natCast (by linarith), ← nearestSeat_def]

/-- `nearestSeat` is monotone on `ℝ`. -/
theorem nearestSeat_mono : Monotone nearestSeat := fun _ _ h ↦
  Nat.floor_mono (add_le_add_left h _)

/-- `nearestSeat x = 0` holds if and only if `x < 1 / 2`. -/
@[simp]
theorem nearestSeat_eq_zero {x : ℝ} : nearestSeat x = 0 ↔ x < 1 / 2 := by
  rw [nearestSeat_def, Nat.floor_eq_zero]
  constructor <;> intro h <;> linarith

/-- Standard floor is at most `nearestSeat`. -/
theorem floor_le_nearestSeat (x : ℝ) : ⌊x⌋₊ ≤ nearestSeat x :=
  Nat.floor_mono (by linarith)

/-- `nearestSeat` is at most standard ceiling. -/
theorem nearestSeat_le_ceil (x : ℝ) : nearestSeat x ≤ ⌈x⌉₊ := by
  rw [nearestSeat_def, ← Nat.lt_add_one_iff, Nat.floor_lt' (Nat.add_one_ne_zero _)]
  have h : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  push_cast
  linarith

/-! ### Proportionality and Quota Properties -/

/-- Homogeneity: scaling all state populations by `lam > 0` preserves the apportionment set. -/
def IsHomogeneous (F : ApportionmentMethod) : Prop :=
  ∀ {n : ℕ} (v : Fin n → ℝ) (H : ℕ) (lam : ℝ),
    0 < n → (∀ i, 0 < v i) → Antitone v → 0 < H → 0 < lam →
    F v H = F (fun i ↦ lam * v i) H

/-- Weak proportionality: whenever every state's quota is an integer `qNat i`, the unique
apportionment returned is `qNat`. -/
def IsWeaklyProportional (F : ApportionmentMethod) : Prop :=
  ∀ {n : ℕ} (v : Fin n → ℝ) (H : ℕ) (qNat : Fin n → ℕ),
    0 < n → (∀ i, 0 < v i) → Antitone v → 0 < H →
    (∀ i, quota v H i = (qNat i : ℝ)) → F v H = {qNat}

/-- Proportional consistency: scaling down an apportionment `h ∈ F v H` by rational `0 < lam < 1`
yields an apportionment `hScaled ∈ F v HScaled` whenever `lam * H` and `lam * h i` are natural
numbers. -/
def IsPropConsistent (F : ApportionmentMethod) : Prop :=
  ∀ {n : ℕ} (v : Fin n → ℝ) (H : ℕ) (h : Fin n → ℕ),
    0 < n → (∀ i, 0 < v i) → Antitone v → 0 < H → h ∈ F v H →
    ∀ (lam : ℚ) (HScaled : ℕ) (hScaled : Fin n → ℕ),
      0 < lam → lam < 1 →
      (HScaled : ℚ) = lam * (H : ℚ) →
      (∀ i, (hScaled i : ℚ) = lam * (h i : ℚ)) →
      hScaled ∈ F v HScaled

/-- Balinski–Young proportionality: homogeneity, weak proportionality, and proportional
consistency. -/
def IsProportional (F : ApportionmentMethod) : Prop :=
  IsHomogeneous F ∧ IsWeaklyProportional F ∧ IsPropConsistent F

/-- Pointwise quota satisfaction for an allocation `h`: every state receives either `⌊q_i⌋₊` or
`⌈q_i⌉₊`. -/
def SatisfiesQuotaAlloc {n : ℕ} (v : Fin n → ℝ) (H : ℕ) (h : Fin n → ℕ) : Prop :=
  ∀ i, h i = ⌊quota v H i⌋₊ ∨ h i = ⌈quota v H i⌉₊

/-- An apportionment method satisfies quota if every allocation it produces on valid inputs
satisfies `SatisfiesQuotaAlloc`. -/
def SatisfiesQuota (F : ApportionmentMethod) : Prop :=
  ∀ {n : ℕ} (v : Fin n → ℝ) (H : ℕ),
    0 < n → (∀ i, 0 < v i) → Antitone v → 0 < H → ∀ h ∈ F v H, SatisfiesQuotaAlloc v H h

/-- States receiving their lower quota `⌊quota v H i⌋₊` under allocation `h`. -/
noncomputable def lowerQuotaSet {n : ℕ} (v : Fin n → ℝ) (H : ℕ) (h : Fin n → ℕ) :
    Finset (Fin n) :=
  Finset.univ.filter fun i ↦ h i = ⌊quota v H i⌋₊

/-- States receiving their strict upper quota `⌈quota v H i⌉₊ ≠ ⌊quota v H i⌋₊` under
allocation `h`. -/
noncomputable def upperQuotaSet {n : ℕ} (v : Fin n → ℝ) (H : ℕ) (h : Fin n → ℕ) :
    Finset (Fin n) :=
  Finset.univ.filter fun i ↦ h i ≠ ⌊quota v H i⌋₊ ∧ h i = ⌈quota v H i⌉₊

theorem isHomogeneous_def (F : ApportionmentMethod) :
    IsHomogeneous F ↔
      ∀ {n : ℕ} (v : Fin n → ℝ) (H : ℕ) (lam : ℝ),
        0 < n → (∀ i, 0 < v i) → Antitone v → 0 < H → 0 < lam →
        F v H = F (fun i ↦ lam * v i) H :=
  Iff.rfl

theorem isWeaklyProportional_def (F : ApportionmentMethod) :
    IsWeaklyProportional F ↔
      ∀ {n : ℕ} (v : Fin n → ℝ) (H : ℕ) (qNat : Fin n → ℕ),
        0 < n → (∀ i, 0 < v i) → Antitone v → 0 < H →
        (∀ i, quota v H i = (qNat i : ℝ)) → F v H = {qNat} :=
  Iff.rfl

theorem isPropConsistent_def (F : ApportionmentMethod) :
    IsPropConsistent F ↔
      ∀ {n : ℕ} (v : Fin n → ℝ) (H : ℕ) (h : Fin n → ℕ),
        0 < n → (∀ i, 0 < v i) → Antitone v → 0 < H → h ∈ F v H →
        ∀ (lam : ℚ) (HScaled : ℕ) (hScaled : Fin n → ℕ),
          0 < lam → lam < 1 →
          (HScaled : ℚ) = lam * (H : ℚ) →
          (∀ i, (hScaled i : ℚ) = lam * (h i : ℚ)) →
          hScaled ∈ F v HScaled :=
  Iff.rfl

theorem isProportional_def (F : ApportionmentMethod) :
    IsProportional F ↔ IsHomogeneous F ∧ IsWeaklyProportional F ∧ IsPropConsistent F :=
  Iff.rfl

theorem satisfiesQuotaAlloc_def {n : ℕ} (v : Fin n → ℝ) (H : ℕ) (h : Fin n → ℕ) :
    SatisfiesQuotaAlloc v H h ↔ ∀ i, h i = ⌊quota v H i⌋₊ ∨ h i = ⌈quota v H i⌉₊ :=
  Iff.rfl

theorem satisfiesQuota_def (F : ApportionmentMethod) :
    SatisfiesQuota F ↔
      ∀ {n : ℕ} (v : Fin n → ℝ) (H : ℕ),
        0 < n → (∀ i, 0 < v i) → Antitone v → 0 < H → ∀ h ∈ F v H, SatisfiesQuotaAlloc v H h :=
  Iff.rfl

theorem lowerQuotaSet_def {n : ℕ} (v : Fin n → ℝ) (H : ℕ) (h : Fin n → ℕ) :
    lowerQuotaSet v H h = Finset.univ.filter fun i ↦ h i = ⌊quota v H i⌋₊ :=
  rfl

theorem upperQuotaSet_def {n : ℕ} (v : Fin n → ℝ) (H : ℕ) (h : Fin n → ℕ) :
    upperQuotaSet v H h =
      Finset.univ.filter fun i ↦ h i ≠ ⌊quota v H i⌋₊ ∧ h i = ⌈quota v H i⌉₊ :=
  rfl

@[simp, grind =]
theorem mem_lowerQuotaSet_iff {n : ℕ} (v : Fin n → ℝ) (H : ℕ) (h : Fin n → ℕ) (i : Fin n) :
    i ∈ lowerQuotaSet v H h ↔ h i = ⌊quota v H i⌋₊ := by
  simp [lowerQuotaSet_def]

@[simp, grind =]
theorem mem_upperQuotaSet_iff {n : ℕ} (v : Fin n → ℝ) (H : ℕ) (h : Fin n → ℕ) (i : Fin n) :
    i ∈ upperQuotaSet v H h ↔ h i ≠ ⌊quota v H i⌋₊ ∧ h i = ⌈quota v H i⌉₊ := by
  simp [upperQuotaSet_def]

/-- `lowerQuotaSet` and `upperQuotaSet` are disjoint. -/
theorem disjoint_lowerQuotaSet_upperQuotaSet {n : ℕ} (v : Fin n → ℝ) (H : ℕ) (h : Fin n → ℕ) :
    Disjoint (lowerQuotaSet v H h) (upperQuotaSet v H h) := by
  rw [Finset.disjoint_left]
  intro i hiL hiU
  rw [mem_lowerQuotaSet_iff] at hiL
  rw [mem_upperQuotaSet_iff] at hiU
  exact hiU.1 hiL

/-- Under `SatisfiesQuotaAlloc`, `lowerQuotaSet` and `upperQuotaSet` cover all states. -/
theorem union_lowerQuotaSet_upperQuotaSet_of_satisfiesQuota {n : ℕ} {v : Fin n → ℝ} {H : ℕ}
    {h : Fin n → ℕ} (hh : SatisfiesQuotaAlloc v H h) :
    lowerQuotaSet v H h ∪ upperQuotaSet v H h = Finset.univ := by
  ext i
  simp only [Finset.mem_union, mem_lowerQuotaSet_iff, mem_upperQuotaSet_iff, Finset.mem_univ,
    iff_true]
  rcases eq_or_ne (h i) ⌊quota v H i⌋₊ with heq | hne
  · exact Or.inl heq
  · exact Or.inr ⟨hne, (hh i).resolve_left hne⟩

/-- When `⌈x⌉₊ ≠ ⌊x⌋₊`, we have `⌈x⌉₊ = ⌊x⌋₊ + 1`. -/
theorem ceil_eq_floor_add_one_of_ne {x : ℝ} (h : ⌈x⌉₊ ≠ ⌊x⌋₊) : ⌈x⌉₊ = ⌊x⌋₊ + 1 := by
  have h1 : ⌊x⌋₊ ≤ ⌈x⌉₊ := Nat.floor_le_ceil x
  have h2 : ⌈x⌉₊ ≤ ⌊x⌋₊ + 1 := Nat.ceil_le_floor_add_one x
  omega

/-- For any allocation satisfying quota, the total seat count equals the sum of lower quotas plus
the cardinality of `upperQuotaSet`. -/
theorem sum_add_card_upperQuotaSet_of_satisfiesQuota {n : ℕ} {v : Fin n → ℝ} {H : ℕ}
    {h : Fin n → ℕ} (hh : SatisfiesQuotaAlloc v H h) :
    ∑ i, h i = ∑ i, ⌊quota v H i⌋₊ + (upperQuotaSet v H h).card := by
  have huniv : lowerQuotaSet v H h ∪ upperQuotaSet v H h = Finset.univ :=
    union_lowerQuotaSet_upperQuotaSet_of_satisfiesQuota hh
  have hdisj : Disjoint (lowerQuotaSet v H h) (upperQuotaSet v H h) :=
    disjoint_lowerQuotaSet_upperQuotaSet v H h
  calc
    ∑ i, h i
        = ∑ i ∈ lowerQuotaSet v H h ∪ upperQuotaSet v H h, h i := by rw [huniv]
    _ = ∑ i ∈ lowerQuotaSet v H h, h i + ∑ i ∈ upperQuotaSet v H h, h i :=
        Finset.sum_union hdisj
    _ = ∑ i ∈ lowerQuotaSet v H h, ⌊quota v H i⌋₊ +
          ∑ i ∈ upperQuotaSet v H h, (⌊quota v H i⌋₊ + 1) := by
        congr 1
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          exact (mem_lowerQuotaSet_iff v H h i).mp hi
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          obtain ⟨hne, hceil⟩ := (mem_upperQuotaSet_iff v H h i).mp hi
          rw [hceil]
          exact ceil_eq_floor_add_one_of_ne (hceil ▸ hne)
    _ = (∑ i ∈ lowerQuotaSet v H h, ⌊quota v H i⌋₊ +
          ∑ i ∈ upperQuotaSet v H h, ⌊quota v H i⌋₊) +
          ∑ _i ∈ upperQuotaSet v H h, 1 := by
        rw [Finset.sum_add_distrib, add_assoc]
    _ = ∑ i, ⌊quota v H i⌋₊ + (upperQuotaSet v H h).card := by
        rw [← Finset.sum_union hdisj, huniv, Finset.sum_const, smul_eq_mul, mul_one]

/-! ### Divisor Methods and Classical Rounding Rules -/

/-- A function `f : ℕ → ℝ` is a valid rounding rule if `k ≤ f k ≤ k + 1` for all `k` and there
do not exist `a ≥ 1` and `b ≥ 0` with `f a = a` and `f b = b + 1`. -/
def IsRoundingRule (f : ℕ → ℝ) : Prop :=
  (∀ k : ℕ, (k : ℝ) ≤ f k ∧ f k ≤ (k : ℝ) + 1) ∧
    ¬∃ a b : ℕ, 1 ≤ a ∧ f a = (a : ℝ) ∧ f b = (b : ℝ) + 1

/-- Divisor method associated with rounding rule `f`. -/
def divisorMethod (f : ℕ → ℝ) : ApportionmentMethod :=
  fun v H ↦
    {h | ∑ i, h i = H ∧
      ∃ x : ℝ, 0 < x ∧
        (∀ i, 0 < h i → x * f (h i - 1) ≤ v i) ∧
        (∀ j, v j ≤ x * f (h j))}

/-- Stationary rounding rule `f(k) = k + s` for parameter `s ∈ [0, 1]`. -/
def stationaryRule (s : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) + s

/-- Hill–Huntington rounding rule `f(k) = √(k(k + 1))`. -/
noncomputable def hillHuntingtonRule (k : ℕ) : ℝ :=
  Real.sqrt ((k : ℝ) * ((k : ℝ) + 1))

/-- Dean rounding rule `f(k) = k(k + 1) / (k + 1/2)`. -/
noncomputable def deanRule (k : ℕ) : ℝ :=
  ((k : ℝ) * ((k : ℝ) + 1)) / ((k : ℝ) + 1 / 2)

theorem isRoundingRule_def (f : ℕ → ℝ) :
    IsRoundingRule f ↔
      (∀ k : ℕ, (k : ℝ) ≤ f k ∧ f k ≤ (k : ℝ) + 1) ∧
        ¬∃ a b : ℕ, 1 ≤ a ∧ f a = (a : ℝ) ∧ f b = (b : ℝ) + 1 :=
  Iff.rfl

theorem divisorMethod_def (f : ℕ → ℝ) {n : ℕ} (v : Fin n → ℝ) (H : ℕ) :
    divisorMethod f v H =
      {h | ∑ i, h i = H ∧
        ∃ x : ℝ, 0 < x ∧
          (∀ i, 0 < h i → x * f (h i - 1) ≤ v i) ∧
          (∀ j, v j ≤ x * f (h j))} :=
  rfl

@[simp, grind =]
theorem mem_divisorMethod_iff (f : ℕ → ℝ) {n : ℕ} (v : Fin n → ℝ) (H : ℕ) (h : Fin n → ℕ) :
    h ∈ divisorMethod f v H ↔
      ∑ i, h i = H ∧
        ∃ x : ℝ, 0 < x ∧
          (∀ i, 0 < h i → x * f (h i - 1) ≤ v i) ∧
          (∀ j, v j ≤ x * f (h j)) :=
  Iff.rfl

theorem stationaryRule_def (s : ℝ) (k : ℕ) : stationaryRule s k = (k : ℝ) + s := rfl

theorem hillHuntingtonRule_def (k : ℕ) :
    hillHuntingtonRule k = Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) := rfl

theorem deanRule_def (k : ℕ) :
    deanRule k = ((k : ℝ) * ((k : ℝ) + 1)) / ((k : ℝ) + 1 / 2) := rfl

/-- Stationary rules with `s ∈ [0, 1]` are valid rounding rules. -/
theorem isRoundingRule_stationaryRule {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    IsRoundingRule (stationaryRule s) := by
  refine ⟨fun k ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [stationaryRule_def]; linarith [hs.1]
  · rw [stationaryRule_def]; linarith [hs.2]
  · rintro ⟨a, b, _, ha, hb⟩
    rw [stationaryRule_def] at ha hb
    linarith

/-- The Hill–Huntington rule is a valid rounding rule. -/
theorem isRoundingRule_hillHuntingtonRule : IsRoundingRule hillHuntingtonRule := by
  refine ⟨fun k ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [hillHuntingtonRule_def]
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  · rw [hillHuntingtonRule_def, Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith⟩
  · rintro ⟨a, _, ha1, ha, _⟩
    rw [hillHuntingtonRule_def] at ha
    have hsq : (Real.sqrt ((a : ℝ) * ((a : ℝ) + 1))) ^ 2 = (a : ℝ) ^ 2 := by rw [ha]
    rw [Real.sq_sqrt (by positivity)] at hsq
    have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    nlinarith

/-- The Dean rule is a valid rounding rule. -/
theorem isRoundingRule_deanRule : IsRoundingRule deanRule := by
  refine ⟨fun k ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [deanRule_def, le_div_iff₀ (by positivity)]
    nlinarith
  · rw [deanRule_def, div_le_iff₀ (by positivity)]
    nlinarith
  · rintro ⟨a, _, ha1, ha, _⟩
    rw [deanRule_def, div_eq_iff (by positivity)] at ha
    have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    nlinarith

/-- Every divisor method is homogeneous. -/
theorem divisorMethod_isHomogeneous (f : ℕ → ℝ) : IsHomogeneous (divisorMethod f) := by
  intro n v H lam _ _ _ _ hlam
  ext h
  simp only [mem_divisorMethod_iff]
  constructor
  · rintro ⟨hsum, x, hx, hlo, hhi⟩
    refine ⟨hsum, lam * x, mul_pos hlam hx, fun i hi ↦ ?_, fun j ↦ ?_⟩
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hlo i hi) hlam.le
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hhi j) hlam.le
  · rintro ⟨hsum, x, hx, hlo, hhi⟩
    refine ⟨hsum, x / lam, div_pos hx hlam, fun i hi ↦ ?_, fun j ↦ ?_⟩
    · have h1 := hlo i hi
      rw [div_mul_eq_mul_div, div_le_iff₀ hlam, mul_comm (v i) lam]
      exact h1
    · have h1 := hhi j
      rw [div_mul_eq_mul_div, le_div_iff₀ hlam, mul_comm (v j) lam]
      exact h1

/-- Every divisor method associated with a valid rounding rule is weakly proportional. -/
theorem divisorMethod_isWeaklyProportional {f : ℕ → ℝ} (hf : IsRoundingRule f) :
    IsWeaklyProportional (divisorMethod f) := by
  intro n v H qNat hn hv _ hH hq
  have htot : 0 < totalPop v := totalPop_pos hn hv
  have hqsum : ∑ i, qNat i = H := by
    have hR : ((∑ i, qNat i : ℕ) : ℝ) = (H : ℝ) := by
      calc
        ((∑ i, qNat i : ℕ) : ℝ) = ∑ i, (qNat i : ℝ) := by push_cast; rfl
        _ = ∑ i, quota v H i := Finset.sum_congr rfl fun i _ ↦ (hq i).symm
        _ = (H : ℝ) := sum_quota hn hv H
    exact_mod_cast hR
  have hqpos : ∀ i, 1 ≤ qNat i := by
    intro i
    have hi : (0 : ℝ) < (qNat i : ℝ) := by rw [← hq i]; exact quota_pos hv hH i
    exact_mod_cast hi
  let x0 : ℝ := totalPop v / (H : ℝ)
  have hx0 : 0 < x0 := div_pos htot (Nat.cast_pos.mpr hH)
  have hv_eq : ∀ i, v i = x0 * (qNat i : ℝ) := by
    intro i
    have hqi := hq i
    rw [quota_def, popProp_def] at hqi
    have hHR : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH.ne'
    calc
      v i = (totalPop v / (H : ℝ)) * ((H : ℝ) * (v i / totalPop v)) := by
          field_simp [htot.ne', hHR]
      _ = x0 * (qNat i : ℝ) := by rw [hqi]
  ext h
  simp only [mem_divisorMethod_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hsum, x, hx, hlo, hhi⟩
    by_contra hne
    have hgt : ∃ i, qNat i < h i := by
      by_contra hno
      push Not at hno
      obtain ⟨i, hi⟩ : ∃ i, h i ≠ qNat i := Function.ne_iff.mp hne
      have hlt : ∑ j, h j < ∑ j, qNat j :=
        Finset.sum_lt_sum (fun j _ ↦ hno j) ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hno i) hi⟩
      omega
    have hlt : ∃ j, h j < qNat j := by
      by_contra hno
      push Not at hno
      obtain ⟨j, hj⟩ : ∃ j, h j ≠ qNat j := Function.ne_iff.mp hne
      have hgt' : ∑ k, qNat k < ∑ k, h k :=
        Finset.sum_lt_sum (fun k _ ↦ hno k) ⟨j, Finset.mem_univ j, lt_of_le_of_ne (hno j) hj.symm⟩
      omega
    obtain ⟨i, hi⟩ := hgt
    obtain ⟨j, hj⟩ := hlt
    have hi1 : 1 ≤ h i := by omega
    have hfi := hf.1 (h i - 1)
    have hfj := hf.1 (h j)
    have hi_le : x * (qNat i : ℝ) ≤ x0 * (qNat i : ℝ) := by
      have hcast1 : (qNat i : ℝ) ≤ ((h i - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show qNat i ≤ h i - 1 by omega)
      calc
        x * (qNat i : ℝ) ≤ x * ((h i - 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hcast1 hx.le
        _ ≤ x * f (h i - 1) := mul_le_mul_of_nonneg_left hfi.1 hx.le
        _ ≤ v i := hlo i hi1
        _ = x0 * (qNat i : ℝ) := hv_eq i
    have hj_le : x0 * ((h j : ℝ) + 1) ≤ x * ((h j : ℝ) + 1) := by
      have hcast2 : ((h j : ℝ) + 1) ≤ (qNat j : ℝ) := by
        exact_mod_cast (show h j + 1 ≤ qNat j by omega)
      calc
        x0 * ((h j : ℝ) + 1) ≤ x0 * (qNat j : ℝ) := mul_le_mul_of_nonneg_left hcast2 hx0.le
        _ = v j := (hv_eq j).symm
        _ ≤ x * f (h j) := hhi j
        _ ≤ x * ((h j : ℝ) + 1) := mul_le_mul_of_nonneg_left hfj.2 hx.le
    have hq_pos_R : (0 : ℝ) < (qNat i : ℝ) := by exact_mod_cast hqpos i
    have hx_le : x ≤ x0 := le_of_mul_le_mul_right hi_le hq_pos_R
    have hx0_le : x0 ≤ x := le_of_mul_le_mul_right hj_le (by positivity)
    have hxx0 : x = x0 := le_antisymm hx_le hx0_le
    have hfa : f (h i - 1) = ((h i - 1 : ℕ) : ℝ) := by
      have h1 : x0 * ((h i - 1 : ℕ) : ℝ) ≤ x0 * f (h i - 1) :=
        mul_le_mul_of_nonneg_left hfi.1 hx0.le
      have h2 : x0 * f (h i - 1) ≤ x0 * ((h i - 1 : ℕ) : ℝ) := by
        have hcast1 : (qNat i : ℝ) ≤ ((h i - 1 : ℕ) : ℝ) := by
          exact_mod_cast (show qNat i ≤ h i - 1 by omega)
        calc
          x0 * f (h i - 1) = x * f (h i - 1) := by rw [hxx0]
          _ ≤ v i := hlo i hi1
          _ = x0 * (qNat i : ℝ) := hv_eq i
          _ ≤ x0 * ((h i - 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hcast1 hx0.le
      exact mul_left_cancel₀ hx0.ne' (le_antisymm h2 h1)
    have hfb : f (h j) = (h j : ℝ) + 1 := by
      have h1 : x0 * f (h j) ≤ x0 * ((h j : ℝ) + 1) := mul_le_mul_of_nonneg_left hfj.2 hx0.le
      have h2 : x0 * ((h j : ℝ) + 1) ≤ x0 * f (h j) := by
        have hcast2 : ((h j : ℝ) + 1) ≤ (qNat j : ℝ) := by
          exact_mod_cast (show h j + 1 ≤ qNat j by omega)
        calc
          x0 * ((h j : ℝ) + 1) ≤ x0 * (qNat j : ℝ) := mul_le_mul_of_nonneg_left hcast2 hx0.le
          _ = v j := (hv_eq j).symm
          _ ≤ x * f (h j) := hhi j
          _ = x0 * f (h j) := by rw [hxx0]
      exact mul_left_cancel₀ hx0.ne' (le_antisymm h1 h2)
    exact hf.2 ⟨h i - 1, h j, by have := hqpos i; omega, hfa, hfb⟩
  · rintro h_eq
    rw [h_eq]
    refine ⟨hqsum, x0, hx0, fun i hi ↦ ?_, fun j ↦ ?_⟩
    · rw [hv_eq i]
      have hfi : f (qNat i - 1) ≤ ((qNat i - 1 : ℕ) : ℝ) + 1 := (hf.1 (qNat i - 1)).2
      have hcast : ((qNat i - 1 : ℕ) : ℝ) + 1 = (qNat i : ℝ) := by
        have : qNat i - 1 + 1 = qNat i := Nat.sub_add_cancel hi
        exact_mod_cast this
      exact mul_le_mul_of_nonneg_left (hcast ▸ hfi) hx0.le
    · rw [hv_eq j]
      exact mul_le_mul_of_nonneg_left (hf.1 (qNat j)).1 hx0.le

/-! ### Shift-Quota, LAR, SML, LQE, SUQ, NIE, and NIS Methods -/

/-- Shift-quota apportionment method with parameter `s`: states receive `⌊q^s_i⌋₊` or
`⌊q^s_i⌋₊ + 1` seats, with extra seats awarded only to states with positive fractional remainder
`Int.fract (q^s_i)` and never below a state receiving its lower shifted quota. -/
noncomputable def shiftQuotaMethod (s : ℝ) : ApportionmentMethod :=
  fun v H ↦
    {h | ∑ i, h i = H ∧
      (∀ i, h i = ⌊shiftQuota s v H i⌋₊ ∨ h i = ⌊shiftQuota s v H i⌋₊ + 1) ∧
      (∀ i, h i = ⌊shiftQuota s v H i⌋₊ + 1 → 0 < Int.fract (shiftQuota s v H i)) ∧
      (∀ i j, h i = ⌊shiftQuota s v H i⌋₊ → h j = ⌊shiftQuota s v H j⌋₊ + 1 →
        Int.fract (shiftQuota s v H i) ≤ Int.fract (shiftQuota s v H j))}

/-- Large (LAR) apportionment method: satisfies quota, and any extra seat beyond lower quota
goes to a non-integer-quota state with at least as large a population as any non-integer-quota
state staying at its lower quota. -/
noncomputable def larMethod : ApportionmentMethod :=
  fun v H ↦
    {h | ∑ i, h i = H ∧ SatisfiesQuotaAlloc v H h ∧
      ∀ i j, h i = ⌊quota v H i⌋₊ → Int.fract (quota v H i) ≠ 0 →
        h j ≠ ⌊quota v H j⌋₊ → v i ≤ v j}

/-- Small (SML) apportionment method: satisfies quota, and any extra seat beyond lower quota
goes to a non-integer-quota state with at most as large a population as any non-integer-quota
state staying at its lower quota. -/
noncomputable def smlMethod : ApportionmentMethod :=
  fun v H ↦
    {h | ∑ i, h i = H ∧ SatisfiesQuotaAlloc v H h ∧
      ∀ i j, h i = ⌊quota v H i⌋₊ → Int.fract (quota v H i) ≠ 0 →
        h j ≠ ⌊quota v H j⌋₊ → v j ≤ v i}

/-- Lower Quota Extremes (LQE) allocation: assigns `⌊q_i⌋₊` seats to all states and places all
remaining `H - ∑ j, ⌊q_j⌋₊` seats on state `0` (largest state when `Antitone v`). -/
noncomputable def lqeAlloc {n : ℕ} (v : Fin n → ℝ) (H : ℕ) (i : Fin n) : ℕ :=
  if (i : ℕ) = 0 then ⌊quota v H i⌋₊ + (H - ∑ j, ⌊quota v H j⌋₊) else ⌊quota v H i⌋₊

/-- Lower Quota Extremes (LQE) apportionment method. -/
noncomputable def lqeMethod : ApportionmentMethod :=
  fun v H ↦ {lqeAlloc v H}

/-- Sequential Upper Quota (SUQ) allocation: assigns `min ⌈q_i⌉₊ (H - ∑_{j < i} ⌈q_j⌉₊)` seats
to state `i`, removing over-allocated seats starting from the smallest states. -/
noncomputable def suqAlloc {n : ℕ} (v : Fin n → ℝ) (H : ℕ) (i : Fin n) : ℕ :=
  min ⌈quota v H i⌉₊ (H - ∑ j ∈ Finset.univ.filter (· < i), ⌈quota v H j⌉₊)

/-- Sequential Upper Quota (SUQ) apportionment method. -/
noncomputable def suqMethod : ApportionmentMethod :=
  fun v H ↦ {suqAlloc v H}

/-- Nearest-Integer Extremes (NIE) allocation: starts from `[q_i]` seats and adds any surplus
seats to state `0` if `∑ [q_j] ≤ H`, or removes excess seats starting from the smallest states
if `H < ∑ [q_j]`. -/
noncomputable def nieAlloc {n : ℕ} (v : Fin n → ℝ) (H : ℕ) (i : Fin n) : ℕ :=
  let r := fun j ↦ nearestSeat (quota v H j)
  let S := ∑ j, r j
  if S ≤ H then
    if (i : ℕ) = 0 then r i + (H - S) else r i
  else
    min (r i) (H - ∑ j ∈ Finset.univ.filter (· < i), r j)

/-- Nearest-Integer Extremes (NIE) apportionment method. -/
noncomputable def nieMethod : ApportionmentMethod :=
  fun v H ↦ {nieAlloc v H}

/-- Nearest-Integer Sequential (NIS) allocation: starts from `[q_i]` seats and adds `1` seat
each to the `H - ∑ [q_j]` largest states when `∑ [q_j] ≤ H`, or removes `1` seat each from the
`∑ [q_j] - H` smallest positive-seat states when `H < ∑ [q_j]`. -/
noncomputable def nisAlloc {n : ℕ} (v : Fin n → ℝ) (H : ℕ) (i : Fin n) : ℕ :=
  let r := fun j ↦ nearestSeat (quota v H j)
  let S := ∑ j, r j
  if S ≤ H then
    if (i : ℕ) < H - S then r i + 1 else r i
  else
    if 0 < r i ∧ (Finset.univ.filter (fun j : Fin n ↦ i < j ∧ 0 < r j)).card < S - H then
      r i - 1
    else
      r i

/-- Nearest-Integer Sequential (NIS) apportionment method. -/
noncomputable def nisMethod : ApportionmentMethod :=
  fun v H ↦ {nisAlloc v H}

theorem shiftQuotaMethod_def (s : ℝ) {n : ℕ} (v : Fin n → ℝ) (H : ℕ) :
    shiftQuotaMethod s v H =
      {h | ∑ i, h i = H ∧
        (∀ i, h i = ⌊shiftQuota s v H i⌋₊ ∨ h i = ⌊shiftQuota s v H i⌋₊ + 1) ∧
        (∀ i, h i = ⌊shiftQuota s v H i⌋₊ + 1 → 0 < Int.fract (shiftQuota s v H i)) ∧
        (∀ i j, h i = ⌊shiftQuota s v H i⌋₊ → h j = ⌊shiftQuota s v H j⌋₊ + 1 →
          Int.fract (shiftQuota s v H i) ≤ Int.fract (shiftQuota s v H j))} :=
  rfl

@[simp, grind =]
theorem mem_shiftQuotaMethod_iff (s : ℝ) {n : ℕ} (v : Fin n → ℝ) (H : ℕ) (h : Fin n → ℕ) :
    h ∈ shiftQuotaMethod s v H ↔
      ∑ i, h i = H ∧
        (∀ i, h i = ⌊shiftQuota s v H i⌋₊ ∨ h i = ⌊shiftQuota s v H i⌋₊ + 1) ∧
        (∀ i, h i = ⌊shiftQuota s v H i⌋₊ + 1 → 0 < Int.fract (shiftQuota s v H i)) ∧
        (∀ i j, h i = ⌊shiftQuota s v H i⌋₊ → h j = ⌊shiftQuota s v H j⌋₊ + 1 →
          Int.fract (shiftQuota s v H i) ≤ Int.fract (shiftQuota s v H j)) :=
  Iff.rfl

theorem larMethod_def {n : ℕ} (v : Fin n → ℝ) (H : ℕ) :
    larMethod v H =
      {h | ∑ i, h i = H ∧ SatisfiesQuotaAlloc v H h ∧
        ∀ i j, h i = ⌊quota v H i⌋₊ → Int.fract (quota v H i) ≠ 0 →
          h j ≠ ⌊quota v H j⌋₊ → v i ≤ v j} :=
  rfl

@[simp, grind =]
theorem mem_larMethod_iff {n : ℕ} (v : Fin n → ℝ) (H : ℕ) (h : Fin n → ℕ) :
    h ∈ larMethod v H ↔
      ∑ i, h i = H ∧ SatisfiesQuotaAlloc v H h ∧
        ∀ i j, h i = ⌊quota v H i⌋₊ → Int.fract (quota v H i) ≠ 0 →
          h j ≠ ⌊quota v H j⌋₊ → v i ≤ v j :=
  Iff.rfl

theorem smlMethod_def {n : ℕ} (v : Fin n → ℝ) (H : ℕ) :
    smlMethod v H =
      {h | ∑ i, h i = H ∧ SatisfiesQuotaAlloc v H h ∧
        ∀ i j, h i = ⌊quota v H i⌋₊ → Int.fract (quota v H i) ≠ 0 →
          h j ≠ ⌊quota v H j⌋₊ → v j ≤ v i} :=
  rfl

@[simp, grind =]
theorem mem_smlMethod_iff {n : ℕ} (v : Fin n → ℝ) (H : ℕ) (h : Fin n → ℕ) :
    h ∈ smlMethod v H ↔
      ∑ i, h i = H ∧ SatisfiesQuotaAlloc v H h ∧
        ∀ i j, h i = ⌊quota v H i⌋₊ → Int.fract (quota v H i) ≠ 0 →
          h j ≠ ⌊quota v H j⌋₊ → v j ≤ v i :=
  Iff.rfl

theorem lqeAlloc_def {n : ℕ} (v : Fin n → ℝ) (H : ℕ) (i : Fin n) :
    lqeAlloc v H i =
      if (i : ℕ) = 0 then ⌊quota v H i⌋₊ + (H - ∑ j, ⌊quota v H j⌋₊) else ⌊quota v H i⌋₊ :=
  rfl

theorem lqeMethod_def {n : ℕ} (v : Fin n → ℝ) (H : ℕ) : lqeMethod v H = {lqeAlloc v H} := rfl

@[simp, grind =]
theorem mem_lqeMethod_iff {n : ℕ} (v : Fin n → ℝ) (H : ℕ) (h : Fin n → ℕ) :
    h ∈ lqeMethod v H ↔ h = lqeAlloc v H :=
  Iff.rfl

theorem suqAlloc_def {n : ℕ} (v : Fin n → ℝ) (H : ℕ) (i : Fin n) :
    suqAlloc v H i =
      min ⌈quota v H i⌉₊ (H - ∑ j ∈ Finset.univ.filter (· < i), ⌈quota v H j⌉₊) :=
  rfl

theorem suqMethod_def {n : ℕ} (v : Fin n → ℝ) (H : ℕ) : suqMethod v H = {suqAlloc v H} := rfl

@[simp, grind =]
theorem mem_suqMethod_iff {n : ℕ} (v : Fin n → ℝ) (H : ℕ) (h : Fin n → ℕ) :
    h ∈ suqMethod v H ↔ h = suqAlloc v H :=
  Iff.rfl

theorem nieAlloc_def {n : ℕ} (v : Fin n → ℝ) (H : ℕ) (i : Fin n) :
    nieAlloc v H i =
      let r := fun j ↦ nearestSeat (quota v H j)
      let S := ∑ j, r j
      if S ≤ H then
        if (i : ℕ) = 0 then r i + (H - S) else r i
      else
        min (r i) (H - ∑ j ∈ Finset.univ.filter (· < i), r j) :=
  rfl

theorem nieMethod_def {n : ℕ} (v : Fin n → ℝ) (H : ℕ) : nieMethod v H = {nieAlloc v H} := rfl

@[simp, grind =]
theorem mem_nieMethod_iff {n : ℕ} (v : Fin n → ℝ) (H : ℕ) (h : Fin n → ℕ) :
    h ∈ nieMethod v H ↔ h = nieAlloc v H :=
  Iff.rfl

theorem nisAlloc_def {n : ℕ} (v : Fin n → ℝ) (H : ℕ) (i : Fin n) :
    nisAlloc v H i =
      let r := fun j ↦ nearestSeat (quota v H j)
      let S := ∑ j, r j
      if S ≤ H then
        if (i : ℕ) < H - S then r i + 1 else r i
      else
        if 0 < r i ∧ (Finset.univ.filter (fun j : Fin n ↦ i < j ∧ 0 < r j)).card < S - H then
          r i - 1
        else
          r i :=
  rfl

theorem nisMethod_def {n : ℕ} (v : Fin n → ℝ) (H : ℕ) : nisMethod v H = {nisAlloc v H} := rfl

@[simp, grind =]
theorem mem_nisMethod_iff {n : ℕ} (v : Fin n → ℝ) (H : ℕ) (h : Fin n → ℕ) :
    h ∈ nisMethod v H ↔ h = nisAlloc v H :=
  Iff.rfl

/-- For `s ∈ [0, 1)`, `0 < n`, and positive populations, the sum of lower shifted quotas lies
between `H - (n - 1)` and `H`. -/
theorem shiftQuotaMethod_rem_bounds {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) {n : ℕ}
    {v : Fin n → ℝ} (hn : 0 < n) (hv : ∀ i, 0 < v i) (H : ℕ) :
    H - (n - 1) ≤ ∑ i, ⌊shiftQuota s v H i⌋₊ ∧ ∑ i, ⌊shiftQuota s v H i⌋₊ ≤ H := by
  have hle : ((∑ i, ⌊shiftQuota s v H i⌋₊ : ℕ) : ℝ) < (H : ℝ) + 1 := by
    calc
      ((∑ i, ⌊shiftQuota s v H i⌋₊ : ℕ) : ℝ)
          = ∑ i, (⌊shiftQuota s v H i⌋₊ : ℝ) := by push_cast; rfl
      _ ≤ ∑ i, shiftQuota s v H i :=
          Finset.sum_le_sum fun i _ ↦ Nat.floor_le (shiftQuota_nonneg hs0 hv H i)
      _ = (H : ℝ) + s := sum_shiftQuota s hn hv H
      _ < (H : ℝ) + 1 := by linarith
  have hup : ∑ i, ⌊shiftQuota s v H i⌋₊ ≤ H := by
    have hlt : ∑ i, ⌊shiftQuota s v H i⌋₊ < H + 1 := by exact_mod_cast hle
    omega
  have hlt_sum : ∑ i, shiftQuota s v H i < ∑ i : Fin n, ((⌊shiftQuota s v H i⌋₊ : ℝ) + 1) :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      fun i _ ↦ Nat.lt_floor_add_one (shiftQuota s v H i)
  have hloR : (H : ℝ) < ((∑ i, ⌊shiftQuota s v H i⌋₊ + n : ℕ) : ℝ) := by
    calc
      (H : ℝ) ≤ (H : ℝ) + s := by linarith
      _ = ∑ i, shiftQuota s v H i := (sum_shiftQuota s hn hv H).symm
      _ < ∑ i : Fin n, ((⌊shiftQuota s v H i⌋₊ : ℝ) + 1) := hlt_sum
      _ = ((∑ i, ⌊shiftQuota s v H i⌋₊ + n : ℕ) : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
          push_cast; rfl
  have hlo : H - (n - 1) ≤ ∑ i, ⌊shiftQuota s v H i⌋₊ := by
    have hnat : H < ∑ i, ⌊shiftQuota s v H i⌋₊ + n := by exact_mod_cast hloR
    omega
  exact ⟨hlo, hup⟩

/-- Under positive populations and `0 < n`, `lqeAlloc v H` sums to `H`. -/
theorem sum_lqeAlloc {n : ℕ} {v : Fin n → ℝ} (hn : 0 < n) (hv : ∀ i, 0 < v i) (H : ℕ) :
    ∑ i, lqeAlloc v H i = H := by
  have hle : ∑ j, ⌊quota v H j⌋₊ ≤ H := by
    have hb := (shiftQuotaMethod_rem_bounds (s := 0) le_rfl zero_lt_one hn hv H).2
    simpa [shiftQuota_zero] using hb
  let i0 : Fin n := ⟨0, hn⟩
  have hsplit : ∀ i : Fin n,
      lqeAlloc v H i = ⌊quota v H i⌋₊ + if i = i0 then H - ∑ j, ⌊quota v H j⌋₊ else 0 := by
    intro i
    rw [lqeAlloc_def]
    by_cases hi : (i : ℕ) = 0
    · have hi0 : i = i0 := Fin.ext hi
      rw [ite_eq_left hi, ite_eq_left hi0]
    · have hi0 : i ≠ i0 := fun h ↦ hi (congrArg Fin.val h)
      rw [ite_eq_right hi, ite_eq_right hi0, add_zero]
  calc
    ∑ i, lqeAlloc v H i
        = ∑ i, (⌊quota v H i⌋₊ + if i = i0 then H - ∑ j, ⌊quota v H j⌋₊ else 0) :=
        Finset.sum_congr rfl fun i _ ↦ hsplit i
    _ = ∑ i, ⌊quota v H i⌋₊ + ∑ i, (if i = i0 then H - ∑ j, ⌊quota v H j⌋₊ else 0) :=
        Finset.sum_add_distrib
    _ = ∑ i, ⌊quota v H i⌋₊ + (H - ∑ j, ⌊quota v H j⌋₊) := by
        simp [Finset.sum_ite_eq']
    _ = H := by omega

private theorem sum_min_sub_filter_lt_take {n : ℕ} (c : Fin n → ℕ) (H : ℕ) :
    ∀ k : ℕ, k ≤ n →
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k),
          min (c i) (H - ∑ j ∈ Finset.univ.filter (· < i), c j) =
        min H (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k), c i) := by
  intro k hk
  induction k with
  | zero =>
      have hempty : Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < 0) = ∅ := by
        ext i; simp
      rw [hempty]
      simp
  | succ k ih =>
      have hkn : k ≤ n := Nat.le_of_succ_le hk
      let i0 : Fin n := ⟨k, hk⟩
      have hset : Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k + 1) =
          insert i0 (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        change (i : ℕ) < k + 1 ↔ (i : ℕ) = k ∨ (i : ℕ) < k
        omega
      have hi0_not : i0 ∉ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k) := by
        simp [i0]
      have hlt_eq : Finset.univ.filter (· < i0) =
          Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k) := by
        ext j
        simp [Fin.lt_def, i0]
      rw [hset, Finset.sum_insert hi0_not, Finset.sum_insert hi0_not, ih hkn, hlt_eq]
      omega

/-- Prefix-capped greedy truncation preserves the minimum of `H` and the total sum of `c`. -/
theorem sum_min_sub_filter_lt {n : ℕ} (c : Fin n → ℕ) (H : ℕ) :
    ∑ i : Fin n, min (c i) (H - ∑ j ∈ Finset.univ.filter (· < i), c j) =
      min H (∑ i, c i) := by
  have huniv : Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < n) = Finset.univ := by
    ext i
    simp
  have h := sum_min_sub_filter_lt_take c H n le_rfl
  rwa [huniv] at h

/-- Each state's SUQ allocation never exceeds its upper quota `⌈quota v H i⌉₊`. -/
theorem suqAlloc_le_ceil {n : ℕ} (v : Fin n → ℝ) (H : ℕ) (i : Fin n) :
    suqAlloc v H i ≤ ⌈quota v H i⌉₊ :=
  min_le_left _ _

/-- Under positive populations and `0 < n`, `suqAlloc v H` sums to `H`. -/
theorem sum_suqAlloc {n : ℕ} {v : Fin n → ℝ} (hn : 0 < n) (hv : ∀ i, 0 < v i) (H : ℕ) :
    ∑ i, suqAlloc v H i = H := by
  have hceil : H ≤ ∑ i, ⌈quota v H i⌉₊ := by
    have hR : (H : ℝ) ≤ ((∑ i, ⌈quota v H i⌉₊ : ℕ) : ℝ) := by
      calc
        (H : ℝ) = ∑ i, quota v H i := (sum_quota hn hv H).symm
        _ ≤ ∑ i, (⌈quota v H i⌉₊ : ℝ) := Finset.sum_le_sum fun i _ ↦ Nat.le_ceil _
        _ = ((∑ i, ⌈quota v H i⌉₊ : ℕ) : ℝ) := by push_cast; rfl
    exact_mod_cast hR
  calc
    ∑ i, suqAlloc v H i
        = ∑ i, min ⌈quota v H i⌉₊ (H - ∑ j ∈ Finset.univ.filter (· < i), ⌈quota v H j⌉₊) := rfl
    _ = min H (∑ i, ⌈quota v H i⌉₊) := sum_min_sub_filter_lt (fun i ↦ ⌈quota v H i⌉₊) H
    _ = H := min_eq_left hceil

/-- For `0 < n`, `nieAlloc v H` always sums to `H`. -/
theorem sum_nieAlloc {n : ℕ} (v : Fin n → ℝ) (hn : 0 < n) (H : ℕ) :
    ∑ i, nieAlloc v H i = H := by
  let r := fun j ↦ nearestSeat (quota v H j)
  let S := ∑ j, r j
  let i0 : Fin n := ⟨0, hn⟩
  by_cases hS : S ≤ H
  · have hsplit : ∀ i : Fin n, nieAlloc v H i = r i + if i = i0 then H - S else 0 := by
      intro i
      rw [nieAlloc_def]
      dsimp only [r, S]
      rw [ite_eq_left hS]
      by_cases hi : (i : ℕ) = 0
      · have hi0 : i = i0 := Fin.ext hi
        rw [ite_eq_left hi, ite_eq_left hi0]
      · have hi0 : i ≠ i0 := fun h ↦ hi (congrArg Fin.val h)
        rw [ite_eq_right hi, ite_eq_right hi0, add_zero]
    calc
      ∑ i, nieAlloc v H i
          = ∑ i, (r i + if i = i0 then H - S else 0) :=
          Finset.sum_congr rfl fun i _ ↦ hsplit i
      _ = ∑ i, r i + ∑ i, (if i = i0 then H - S else 0) := Finset.sum_add_distrib
      _ = S + (H - S) := by simp [Finset.sum_ite_eq', S]
      _ = H := by omega
  · have hsum : ∑ i, nieAlloc v H i =
        ∑ i : Fin n, min (r i) (H - ∑ j ∈ Finset.univ.filter (· < i), r j) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [nieAlloc_def]
      dsimp only [r, S]
      exact ite_eq_right hS
    rw [hsum, sum_min_sub_filter_lt r H]
    exact min_eq_left (Nat.le_of_not_ge hS)

end Papers.arxiv_2311_06969

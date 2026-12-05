module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karma Dajani, Slade Sanderson, "Ergodic
   properties of a parameterised family of symmetric golden maps: the matching phenomenon
   revisited", arXiv:2301.08623, https://arxiv.org/abs/2301.08623. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IntervalMap.BetaTransformation
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Dynamical Definitions for Symmetric Golden Maps

This module sets up the core dynamical objects of Dajani and Sanderson (arXiv:2301.08623):
the golden mean `β := Real.goldenRatio` (with arithmetic helpers `β_def`, `β_pos`, `β_ne_zero`,
`one_lt_β`, `β_lt_two`, `β_sq`, `inv_β_lt_one`, `inv_β_add_inv_β_sq`, `three_halves_lt_β`,
`one_add_inv_β_cube_eq`, `one_add_inv_β_sq_lt_β`, `one_add_inv_β_cube_lt`,
`one_add_inv_β_pow_four_lt`, `one_lt_half_add_inv_β`), the partition `J_neg`, `J_zero`,
`J_pos` of `[-1, 1]`, the skewed and symmetric golden maps `T α` and `S α`, the golden mean
`β`-transformation `B := Dynamics.betaMap β`, their digit expansions (Equations (2)–(4), (6) and
the `T_α`-expansion), and the matching predicates and indices `HasSMatching`, `HasTMatching`,
`matchingIndex`, `ellAlphaPt`, and `ellAlpha`.
-/

@[expose] public section

namespace Papers.arxiv_2301_08623

open Set Filter Topology

/-! ### Golden mean identities -/

/-- The golden mean `β = (1 + √5) / 2`. -/
noncomputable def β : ℝ := Real.goldenRatio

lemma β_def : β = Real.goldenRatio := rfl

lemma β_pos : 0 < β := Real.goldenRatio_pos

lemma β_ne_zero : β ≠ 0 := Real.goldenRatio_ne_zero

lemma one_lt_β : 1 < β := Real.one_lt_goldenRatio

lemma β_lt_two : β < 2 := Real.goldenRatio_lt_two

lemma β_sq : β ^ 2 = β + 1 := Real.goldenRatio_sq

lemma β_cube : β ^ 3 = 2 * β + 1 := by
  calc β ^ 3 = β ^ 2 * β := by ring
    _ = (β + 1) * β := by rw [β_sq]
    _ = β ^ 2 + β := by ring
    _ = 2 * β + 1 := by rw [β_sq]; ring

lemma β_pow_four : β ^ 4 = 3 * β + 2 := by
  calc β ^ 4 = β ^ 3 * β := by ring
    _ = (2 * β + 1) * β := by rw [β_cube]
    _ = 2 * β ^ 2 + β := by ring
    _ = 3 * β + 2 := by rw [β_sq]; ring

lemma inv_β_eq : 1 / β = β - 1 := by
  have h : β ≠ 0 := β_ne_zero
  field_simp
  linarith [β_sq]

lemma inv_β_pos : 0 < 1 / β := div_pos zero_lt_one β_pos

lemma inv_β_lt_one : 1 / β < 1 := by
  rw [div_lt_one β_pos]; exact one_lt_β

lemma inv_β_sq_eq : 1 / β ^ 2 = 2 - β := by
  have h : β ≠ 0 := β_ne_zero
  field_simp
  nlinarith [β_sq]

lemma inv_β_cube_eq : 1 / β ^ 3 = 2 * β - 3 := by
  have h : β ≠ 0 := β_ne_zero
  field_simp
  nlinarith [β_cube, β_sq]

lemma inv_β_pow_four_eq : 1 / β ^ 4 = 5 - 3 * β := by
  have h : β ≠ 0 := β_ne_zero
  field_simp
  nlinarith [β_pow_four, β_cube, β_sq]

lemma inv_β_add_inv_β_sq : 1 / β + 1 / β ^ 2 = 1 := by
  rw [inv_β_eq, inv_β_sq_eq]; ring

lemma inv_β_pow_add (n : ℕ) : 1 / β ^ (n + 1) + 1 / β ^ (n + 2) = 1 / β ^ n := by
  have h : β ≠ 0 := β_ne_zero
  calc 1 / β ^ (n + 1) + 1 / β ^ (n + 2)
      = (1 / β + 1 / β ^ 2) / β ^ n := by
        rw [pow_succ, pow_add]; field_simp
    _ = 1 / β ^ n := by rw [inv_β_add_inv_β_sq]

lemma eight_fifths_lt_β : (8 : ℝ) / 5 < β := by
  have h5 : (11 : ℝ) / 5 < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11 / 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [β_def, Real.goldenRatio]
  linarith

lemma three_halves_lt_β : (3 : ℝ) / 2 < β := by
  linarith [eight_fifths_lt_β]

lemma β_lt_five_thirds : β < 5 / 3 := by
  have h5 : Real.sqrt 5 < 7 / 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [β_def, Real.goldenRatio]
  linarith

lemma one_add_inv_β_cube_eq : 1 + 1 / β ^ 3 = 2 / β := by
  rw [inv_β_cube_eq, show (2 : ℝ) / β = 2 * (1 / β) by ring, inv_β_eq]; ring

lemma one_add_inv_β_sq_lt_β : 1 + 1 / β ^ 2 < β := by
  rw [inv_β_sq_eq]; linarith [three_halves_lt_β]

lemma one_add_inv_β_cube_lt : 1 + 1 / β ^ 3 < 1 + 1 / β ^ 2 := by
  rw [inv_β_cube_eq, inv_β_sq_eq]; linarith [β_lt_five_thirds]

lemma one_add_inv_β_pow_four_lt : 1 + 1 / β ^ 4 < 1 + 1 / β ^ 3 := by
  rw [inv_β_pow_four_eq, inv_β_cube_eq]; linarith [eight_fifths_lt_β]

lemma half_add_inv_β_lt : 1 / 2 + 1 / β < 1 + 1 / β ^ 4 := by
  rw [inv_β_eq, inv_β_pow_four_eq]
  have h5 : Real.sqrt 5 < 9 / 4 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [β_def, Real.goldenRatio]
  linarith

lemma one_lt_half_add_inv_β : 1 < 1 / 2 + 1 / β := by
  rw [inv_β_eq]; linarith [three_halves_lt_β]

/-! ### Partition of `[-1, 1]` and digit map `t(x)` -/

/-- Left outer subinterval `J_{-1} = [-1, -1/β)`. -/
noncomputable def J_neg : Set ℝ := Ico (-1) (-(1 / β))

/-- Middle subinterval `J_0 = [-1/β, 1/β]`. -/
noncomputable def J_zero : Set ℝ := Icc (-(1 / β)) (1 / β)

/-- Right outer subinterval `J_1 = (1/β, 1]`. -/
noncomputable def J_pos : Set ℝ := Ioc (1 / β) 1

/-- Outer union `J_{±1} = J_{-1} ∪ J_1`. -/
noncomputable def J_pm : Set ℝ := J_neg ∪ J_pos

lemma measurableSet_J_neg : MeasurableSet J_neg := measurableSet_Ico
lemma measurableSet_J_zero : MeasurableSet J_zero := measurableSet_Icc
lemma measurableSet_J_pos : MeasurableSet J_pos := measurableSet_Ioc
lemma measurableSet_J_pm : MeasurableSet J_pm := measurableSet_J_neg.union measurableSet_J_pos

lemma J_union_eq : J_neg ∪ J_zero ∪ J_pos = Icc (-1 : ℝ) 1 := by
  ext x
  simp only [J_neg, J_zero, J_pos, mem_union, mem_Ico, mem_Icc, mem_Ioc]
  have h1 : 1 / β < 1 := inv_β_lt_one
  have h0 : 0 < 1 / β := inv_β_pos
  constructor
  · rintro ((⟨h, h'⟩ | ⟨h, h'⟩) | ⟨h, h'⟩) <;> constructor <;> linarith
  · rintro ⟨hl, hr⟩
    by_cases hlt : x < -(1 / β)
    · exact Or.inl (Or.inl ⟨hl, hlt⟩)
    · by_cases hle : x ≤ 1 / β
      · exact Or.inl (Or.inr ⟨by linarith, hle⟩)
      · exact Or.inr ⟨by linarith, hr⟩

lemma J_zero_union_J_pm : J_zero ∪ J_pm = Icc (-1 : ℝ) 1 := by
  rw [← J_union_eq, J_pm]
  ext x; simp only [mem_union]; tauto

lemma disjoint_J_zero_J_pm : Disjoint J_zero J_pm := by
  rw [Set.disjoint_left]
  intro x hx0 hxpm
  simp only [J_zero, J_pm, J_neg, J_pos, mem_Icc, mem_union, mem_Ico, mem_Ioc] at hx0 hxpm
  rcases hxpm with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith

lemma neg_mem_J_zero_iff {x : ℝ} : -x ∈ J_zero ↔ x ∈ J_zero := by
  simp only [J_zero, mem_Icc]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma neg_mem_J_pos_iff {x : ℝ} : -x ∈ J_pos ↔ x ∈ J_neg := by
  simp only [J_pos, J_neg, mem_Ioc, mem_Ico]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma neg_mem_J_neg_iff {x : ℝ} : -x ∈ J_neg ↔ x ∈ J_pos := by
  simpa using (neg_mem_J_pos_iff (x := -x)).symm

/-- The digit function `t(x) ∈ {-1, 0, 1}` with `x ∈ J_{t(x)}` for `x ∈ [-1, 1]`. -/
noncomputable def digitT (x : ℝ) : ℤ :=
  if x < -(1 / β) then -1 else if x ≤ 1 / β then 0 else 1

lemma digitT_eq_neg_one_iff {x : ℝ} : digitT x = -1 ↔ x < -(1 / β) := by
  unfold digitT
  split_ifs <;> simp_all

lemma digitT_eq_zero_iff {x : ℝ} : digitT x = 0 ↔ x ∈ J_zero := by
  unfold digitT J_zero
  simp only [mem_Icc]
  split_ifs with h1 h2
  · exact ⟨by norm_num, fun h => absurd h1 (by linarith [h.1])⟩
  · exact ⟨fun _ => ⟨by linarith, h2⟩, fun _ => rfl⟩
  · exact ⟨by norm_num, fun h => absurd h.2 h2⟩

lemma digitT_eq_one_iff {x : ℝ} : digitT x = 1 ↔ 1 / β < x := by
  have h0 : 0 < 1 / β := inv_β_pos
  unfold digitT
  split_ifs with h1 h2
  · exact ⟨by norm_num, fun h => by linarith⟩
  · exact ⟨by norm_num, fun h => by linarith⟩
  · exact ⟨fun _ => by linarith, fun _ => rfl⟩

lemma digitT_of_mem_J_neg {x : ℝ} (hx : x ∈ J_neg) : digitT x = -1 :=
  digitT_eq_neg_one_iff.mpr hx.2

lemma digitT_of_mem_J_zero {x : ℝ} (hx : x ∈ J_zero) : digitT x = 0 :=
  digitT_eq_zero_iff.mpr hx

lemma digitT_of_mem_J_pos {x : ℝ} (hx : x ∈ J_pos) : digitT x = 1 :=
  digitT_eq_one_iff.mpr hx.1

lemma digitT_neg (x : ℝ) : digitT (-x) = -digitT x := by
  have h0 : 0 < 1 / β := inv_β_pos
  unfold digitT
  by_cases h1 : x < -(1 / β)
  · have h2 : ¬(-x < -(1 / β)) := by linarith
    have h3 : ¬(-x ≤ 1 / β) := by linarith
    simp only [h1, h2, h3, ↓reduceIte, neg_neg]
  · by_cases h2 : x ≤ 1 / β
    · have h3 : ¬(-x < -(1 / β)) := by linarith
      have h4 : -x ≤ 1 / β := by linarith
      simp only [h1, h2, h3, h4, ↓reduceIte, neg_zero]
    · have h3 : -x < -(1 / β) := by linarith
      simp only [h1, h2, h3, ↓reduceIte]

lemma digitT_zero : digitT 0 = 0 := by
  rw [digitT_eq_zero_iff, J_zero, mem_Icc]
  have := inv_β_pos; constructor <;> linarith

lemma digitT_one : digitT 1 = 1 :=
  digitT_eq_one_iff.mpr inv_β_lt_one

lemma digitT_neg_one : digitT (-1) = -1 := by
  rw [digitT_neg, digitT_one]

lemma digitT_mem (x : ℝ) : digitT x = -1 ∨ digitT x = 0 ∨ digitT x = 1 := by
  unfold digitT; split_ifs <;> simp

lemma abs_digitT_le_one (x : ℝ) : |(digitT x : ℝ)| ≤ 1 := by
  rcases digitT_mem x with h | h | h <;> simp [h]

lemma measurable_digitT : Measurable digitT := by
  unfold digitT
  refine Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const ?_
  exact Measurable.ite (measurableSet_le measurable_id measurable_const)
    measurable_const measurable_const

/-! ### The maps `S_α`, `T_α`, and `B` -/

/-- The symmetric golden map `S_α(x) = β x - t(x) α`. -/
noncomputable def S (α x : ℝ) : ℝ := β * x - (digitT x : ℝ) * α

/-- The skewed symmetric golden map `T_α(x) = β^{1 + |t(x)|} x - t(x) β α`. -/
noncomputable def T (α x : ℝ) : ℝ :=
  β ^ (1 + (digitT x).natAbs) * x - (digitT x : ℝ) * β * α

/-- The golden mean `β`-transformation `B(x) = β x (mod 1)`. -/
noncomputable def B (x : ℝ) : ℝ := Dynamics.betaMap β x

/-- The digit function `b(x)` for the golden mean `β`-transformation `B`. -/
noncomputable def digitB (x : ℝ) : ℤ := if x < 1 / β then 0 else 1

lemma measurable_S (α : ℝ) : Measurable (S α) :=
  (measurable_const.mul measurable_id).sub
    (((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp measurable_digitT).mul measurable_const)

lemma measurable_T (α : ℝ) : Measurable (T α) := by
  unfold T
  have h1 : Measurable (fun x : ℝ => (digitT x).natAbs) :=
    (measurable_of_countable Int.natAbs).comp measurable_digitT
  have h2 : Measurable (fun x : ℝ => β ^ (1 + (digitT x).natAbs)) :=
    (measurable_of_countable (fun n : ℕ => β ^ (1 + n))).comp h1
  exact (h2.mul measurable_id).sub
    ((((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp measurable_digitT).mul
      measurable_const).mul measurable_const)

lemma measurable_B : Measurable B := Dynamics.measurable_betaMap β

lemma measurable_digitB : Measurable digitB :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const

lemma S_of_mem_J_neg {α x : ℝ} (hx : x ∈ J_neg) : S α x = β * x + α := by
  unfold S; rw [digitT_of_mem_J_neg hx]; push_cast; ring

lemma S_of_mem_J_zero {α x : ℝ} (hx : x ∈ J_zero) : S α x = β * x := by
  unfold S; rw [digitT_of_mem_J_zero hx]; push_cast; ring

lemma S_of_mem_J_pos {α x : ℝ} (hx : x ∈ J_pos) : S α x = β * x - α := by
  unfold S; rw [digitT_of_mem_J_pos hx]; push_cast; ring

lemma T_of_mem_J_neg {α x : ℝ} (hx : x ∈ J_neg) : T α x = β ^ 2 * x + β * α := by
  unfold T; rw [digitT_of_mem_J_neg hx]; norm_num

lemma T_of_mem_J_zero {α x : ℝ} (hx : x ∈ J_zero) : T α x = β * x := by
  unfold T; rw [digitT_of_mem_J_zero hx]; norm_num

lemma T_of_mem_J_pos {α x : ℝ} (hx : x ∈ J_pos) : T α x = β ^ 2 * x - β * α := by
  unfold T; rw [digitT_of_mem_J_pos hx]; norm_num

lemma S_neg (α x : ℝ) : S α (-x) = -S α x := by
  unfold S; rw [digitT_neg]; push_cast; ring

lemma S_iterate_neg (α : ℝ) (n : ℕ) (x : ℝ) : (S α)^[n] (-x) = -(S α)^[n] x := by
  induction n with
  | zero => simp
  | succ n ih => simp only [Function.iterate_succ_apply', ih, S_neg]

lemma T_neg (α x : ℝ) : T α (-x) = -T α x := by
  unfold T; rw [digitT_neg, Int.natAbs_neg]; push_cast; ring

lemma T_iterate_neg (α : ℝ) (n : ℕ) (x : ℝ) : (T α)^[n] (-x) = -(T α)^[n] x := by
  induction n with
  | zero => simp
  | succ n ih => simp only [Function.iterate_succ_apply', ih, T_neg]

lemma S_zero (α : ℝ) : S α 0 = 0 := by
  unfold S; rw [digitT_zero]; simp

lemma S_iterate_zero (α : ℝ) (n : ℕ) : (S α)^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Function.iterate_succ_apply', ih, S_zero]

lemma T_zero (α : ℝ) : T α 0 = 0 := by
  unfold T; rw [digitT_zero]; simp

lemma S_one (α : ℝ) : S α 1 = β - α := by
  unfold S; rw [digitT_one]; push_cast; ring

lemma one_sub_α_mem_J_zero {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) : 1 - α ∈ J_zero := by
  rw [J_zero, mem_Icc, inv_β_eq]
  constructor <;> linarith [hα.1, hα.2, one_lt_β]

lemma S_one_sub_α {α : ℝ} (hα : α ∈ Icc (1 : ℝ) β) : S α (1 - α) = β * (1 - α) :=
  S_of_mem_J_zero (one_sub_α_mem_J_zero hα)

lemma S_mem_J_zero_of_mem_J_pos {α x : ℝ} (hα : α ∈ Icc (1 : ℝ) β) (hx : x ∈ J_pos) :
    S α x ∈ J_zero := by
  rw [S_of_mem_J_pos hx, J_zero, mem_Icc]
  have h1 : 1 < β * x := by
    have := mul_lt_mul_of_pos_left hx.1 β_pos
    rwa [mul_one_div_cancel β_ne_zero] at this
  have h2 : β * x ≤ β := by nlinarith [hx.2, β_pos]
  rw [inv_β_eq]
  constructor <;> linarith [hα.1, hα.2]

lemma S_mem_J_zero_of_mem_J_neg {α x : ℝ} (hα : α ∈ Icc (1 : ℝ) β) (hx : x ∈ J_neg) :
    S α x ∈ J_zero := by
  rw [← neg_mem_J_zero_iff, ← S_neg]
  exact S_mem_J_zero_of_mem_J_pos hα (neg_mem_J_pos_iff.mpr hx)

lemma S_mem_J_zero_of_mem_J_pm {α x : ℝ} (hα : α ∈ Icc (1 : ℝ) β) (hx : x ∈ J_pm) :
    S α x ∈ J_zero := by
  rcases hx with hx | hx
  · exact S_mem_J_zero_of_mem_J_neg hα hx
  · exact S_mem_J_zero_of_mem_J_pos hα hx

lemma S_mem_Icc {α x : ℝ} (hα : α ∈ Icc (1 : ℝ) β) (hx : x ∈ Icc (-1 : ℝ) 1) :
    S α x ∈ Icc (-1 : ℝ) 1 := by
  rw [← J_zero_union_J_pm] at hx
  rcases hx with hx0 | hxpm
  · rw [S_of_mem_J_zero hx0, mem_Icc]
    have hmul : β * (1 / β) = 1 := mul_one_div_cancel β_ne_zero
    constructor
    · nlinarith [hx0.1, β_pos, hmul]
    · nlinarith [hx0.2, β_pos, hmul]
  · have hJ : -(1 / β) ≤ S α x ∧ S α x ≤ 1 / β := S_mem_J_zero_of_mem_J_pm hα hxpm
    exact ⟨by linarith [hJ.1, inv_β_lt_one], by linarith [hJ.2, inv_β_lt_one]⟩

lemma S_iterate_mem_Icc {α x : ℝ} (hα : α ∈ Icc (1 : ℝ) β) (hx : x ∈ Icc (-1 : ℝ) 1) (n : ℕ) :
    (S α)^[n] x ∈ Icc (-1 : ℝ) 1 := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact S_mem_Icc hα ih

/-- Equation (2): `T_α` is the jump transformation of `S_α` with respect to `J_0`. -/
theorem T_eq_S_of_mem_J_zero {α x : ℝ} (hx : x ∈ J_zero) : T α x = S α x := by
  rw [T_of_mem_J_zero hx, S_of_mem_J_zero hx]

/-- Equation (2) on `J_{±1}`: `T_α(x) = S_α^2(x)` for `x ∈ J_{-1} ∪ J_1`. -/
theorem T_eq_S_sq_of_mem_J_pm {α x : ℝ} (hα : α ∈ Icc (1 : ℝ) β) (hx : x ∈ J_pm) :
    T α x = S α (S α x) := by
  have hS : S α x ∈ J_zero := S_mem_J_zero_of_mem_J_pm hα hx
  rw [S_of_mem_J_zero hS]
  rcases hx with hx | hx
  · rw [T_of_mem_J_neg hx, S_of_mem_J_neg hx]; ring
  · rw [T_of_mem_J_pos hx, S_of_mem_J_pos hx]; ring

lemma T_mem_Icc {α x : ℝ} (hα : α ∈ Icc (1 : ℝ) β) (hx : x ∈ Icc (-1 : ℝ) 1) :
    T α x ∈ Icc (-1 : ℝ) 1 := by
  rw [← J_zero_union_J_pm] at hx
  rcases hx with hx0 | hxpm
  · rw [T_eq_S_of_mem_J_zero hx0]
    exact S_mem_Icc hα (by rw [← J_zero_union_J_pm]; exact Or.inl hx0)
  · rw [T_eq_S_sq_of_mem_J_pm hα hxpm]
    exact S_mem_Icc hα (S_mem_Icc hα (by rw [← J_zero_union_J_pm]; exact Or.inr hxpm))

lemma T_iterate_mem_Icc {α x : ℝ} (hα : α ∈ Icc (1 : ℝ) β) (hx : x ∈ Icc (-1 : ℝ) 1) (n : ℕ) :
    (T α)^[n] x ∈ Icc (-1 : ℝ) 1 := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact T_mem_Icc hα ih

lemma B_eq_of_mem_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    B x = β * x - (digitB x : ℝ) := by
  unfold B digitB
  rw [Dynamics.betaMap_apply]
  split_ifs with h
  · have h0 : 0 ≤ β * x := mul_nonneg β_pos.le hx.1
    have h1 : β * x < 1 := by
      calc β * x < β * (1 / β) := mul_lt_mul_of_pos_left h β_pos
        _ = 1 := mul_one_div_cancel β_ne_zero
    rw [Int.fract_eq_self.mpr ⟨h0, h1⟩]; norm_num
  · push Not at h
    have h1 : 1 ≤ β * x := by
      calc (1 : ℝ) = β * (1 / β) := (mul_one_div_cancel β_ne_zero).symm
        _ ≤ β * x := mul_le_mul_of_nonneg_left h β_pos.le
    have h2 : β * x < 2 := by
      calc β * x ≤ β * 1 := mul_le_mul_of_nonneg_left hx.2 β_pos.le
        _ < 2 := by simpa using β_lt_two
    have hfl : ⌊β * x⌋ = 1 := Int.floor_eq_iff.mpr ⟨by simp [h1], by norm_num; exact h2⟩
    rw [Int.fract, hfl]

lemma B_mem_Ico (x : ℝ) : B x ∈ Ico (0 : ℝ) 1 := Dynamics.betaMap_mem_Ico β x

lemma B_mem_Icc (x : ℝ) : B x ∈ Icc (0 : ℝ) 1 :=
  ⟨(B_mem_Ico x).1, (B_mem_Ico x).2.le⟩

lemma B_iterate_mem_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (n : ℕ) : B^[n] x ∈ Icc (0 : ℝ) 1 := by
  cases n with
  | zero => exact hx
  | succ n => rw [Function.iterate_succ_apply']; exact B_mem_Icc _

lemma B_zero : B 0 = 0 := Dynamics.betaMap_zero β

lemma B_inv_β : B (1 / β) = 0 := by
  rw [B_eq_of_mem_Icc ⟨inv_β_pos.le, inv_β_lt_one.le⟩]
  simp [digitB, mul_inv_cancel₀ β_ne_zero]

/-! ### Digit expansions for `S_α`, `T_α`, and `B` -/

/-- The 0-indexed `S_α`-expansion sequence `(s_{α, k+1}(x))_{k ≥ 0}`. -/
noncomputable def sSeq (α x : ℝ) (k : ℕ) : ℤ := digitT ((S α)^[k] x)

/-- The 0-indexed `T_α`-expansion sequence `(t_{α, k+1}(x))_{k ≥ 0}`. -/
noncomputable def tSeq (α x : ℝ) (k : ℕ) : ℤ := digitT ((T α)^[k] x)

/-- The 0-indexed `β`-expansion sequence `(b_{k+1}(x))_{k ≥ 0}`. -/
noncomputable def bSeq (x : ℝ) (k : ℕ) : ℤ := digitB (B^[k] x)

/-- The `S_α`-expansion of `1`: `d_{α, k+1} = s_{α, k+1}(1)`. -/
noncomputable def dSeq (α : ℝ) : ℕ → ℤ := sSeq α 1

/-- The `S_α`-expansion of `1 - α`: `e_{α, k+1} = s_{α, k+1}(1 - α)`. -/
noncomputable def eSeq (α : ℝ) : ℕ → ℤ := sSeq α (1 - α)

lemma sSeq_neg (α x : ℝ) (k : ℕ) : sSeq α (-x) k = -sSeq α x k := by
  unfold sSeq; rw [S_iterate_neg, digitT_neg]

lemma sSeq_succ (α x : ℝ) (k : ℕ) : sSeq α x (k + 1) = sSeq α (S α x) k := by
  unfold sSeq; rw [Function.iterate_succ_apply]

lemma bSeq_succ (x : ℝ) (k : ℕ) : bSeq x (k + 1) = bSeq (B x) k := by
  unfold bSeq; rw [Function.iterate_succ_apply]

lemma sSeq_succ_eq_zero_of_ne_zero {α x : ℝ} (hα : α ∈ Icc (1 : ℝ) β)
    (hx : x ∈ Icc (-1 : ℝ) 1) {k : ℕ} (hk : sSeq α x k ≠ 0) : sSeq α x (k + 1) = 0 := by
  have hmem := S_iterate_mem_Icc hα hx k
  rw [← J_zero_union_J_pm] at hmem
  rcases hmem with h0 | hpm
  · exact absurd (digitT_of_mem_J_zero h0) hk
  · unfold sSeq
    rw [Function.iterate_succ_apply']
    exact digitT_of_mem_J_zero (S_mem_J_zero_of_mem_J_pm hα hpm)

lemma bSeq_succ_eq_zero_of_eq_one {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) {k : ℕ}
    (hk : bSeq x k = 1) : bSeq x (k + 1) = 0 := by
  have hmem : B^[k] x ∈ Ico (0 : ℝ) 1 := by
    cases k with
    | zero => exact hx
    | succ k => rw [Function.iterate_succ_apply']; exact B_mem_Ico _
  unfold bSeq at hk ⊢
  rw [Function.iterate_succ_apply', B_eq_of_mem_Icc ⟨hmem.1, hmem.2.le⟩, hk]
  unfold digitB
  split_ifs with hlt
  · rfl
  · exfalso
    have : β * B^[k] x - (1 : ℤ) < β - 1 := by push_cast; nlinarith [hmem.2, β_pos]
    rw [inv_β_eq] at hlt
    linarith

/-- Equation (3): `S_α^k(x) = β^k (x - α ∑_{j=0}^{k-1} s_{α, j+1}(x) / β^{j+1})`. -/
theorem S_iterate_eq (α x : ℝ) (k : ℕ) :
    (S α)^[k] x = β ^ k * (x - α * ∑ j ∈ Finset.range k, (sSeq α x j : ℝ) / β ^ (j + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Finset.sum_range_succ]
    change β * (S α)^[k] x - (sSeq α x k : ℝ) * α = _
    rw [ih]
    have hβ : β ^ (k + 1) ≠ 0 := pow_ne_zero _ β_ne_zero
    field_simp
    ring

/-- Equation (4): convergence of the `S_α`-expansion to `x`. -/
theorem hasSum_S_expansion {α x : ℝ} (hα : α ∈ Icc (1 : ℝ) β) (hx : x ∈ Icc (-1 : ℝ) 1) :
    HasSum (fun j : ℕ => α * ((sSeq α x j : ℝ) / β ^ (j + 1))) x := by
  have hα0 : 0 ≤ α := by linarith [hα.1]
  have hterm : ∀ k : ℕ,
      ∑ j ∈ Finset.range k, α * ((sSeq α x j : ℝ) / β ^ (j + 1)) =
        x - (S α)^[k] x / β ^ k := by
    intro k
    rw [← Finset.mul_sum, S_iterate_eq]
    have hβ : β ^ k ≠ 0 := pow_ne_zero _ β_ne_zero
    field_simp
    ring
  rw [hasSum_iff_tendsto_nat_of_summable_norm]
  · simp_rw [hterm]
    have h0 : Tendsto (fun k : ℕ => (S α)^[k] x / β ^ k) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k => ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one inv_β_pos.le inv_β_lt_one)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos β_pos k), one_div_pow]
      have hmem := S_iterate_mem_Icc hα hx k
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨hmem.1, hmem.2⟩) (pow_nonneg β_pos.le k)
    simpa using tendsto_const_nhds.sub h0
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
      ((summable_geometric_of_lt_one inv_β_pos.le inv_β_lt_one).mul_left (α * (1 / β)))
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg hα0, abs_of_pos (pow_pos β_pos _)]
    calc α * (|(sSeq α x j : ℝ)| / β ^ (j + 1))
        ≤ α * (1 / β ^ (j + 1)) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (abs_digitT_le_one _) (pow_nonneg β_pos.le _)) hα0
      _ = α * (1 / β) * (1 / β) ^ j := by
          have hβ : β ≠ 0 := β_ne_zero
          rw [one_div_pow, pow_succ']
          field_simp

lemma S_expansion_eq {α x : ℝ} (hα : α ∈ Icc (1 : ℝ) β) (hx : x ∈ Icc (-1 : ℝ) 1) :
    x = α * ∑' j : ℕ, (sSeq α x j : ℝ) / β ^ (j + 1) := by
  have hs := hasSum_S_expansion hα hx
  exact hs.tsum_eq.symm.trans tsum_mul_left

lemma eq_of_sSeq_eq {α x y : ℝ} (hα : α ∈ Icc (1 : ℝ) β) (hx : x ∈ Icc (-1 : ℝ) 1)
    (hy : y ∈ Icc (-1 : ℝ) 1) (h : sSeq α x = sSeq α y) : x = y := by
  rw [S_expansion_eq hα hx, S_expansion_eq hα hy, h]

/-- Equation (6): `B^k(x) = β^k (x - ∑_{j=0}^{k-1} b_{j+1}(x) / β^{j+1})`. -/
theorem B_iterate_eq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (k : ℕ) :
    B^[k] x = β ^ k * (x - ∑ j ∈ Finset.range k, (bSeq x j : ℝ) / β ^ (j + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Finset.sum_range_succ,
      B_eq_of_mem_Icc (B_iterate_mem_Icc hx k)]
    change β * B^[k] x - (bSeq x k : ℝ) = _
    rw [ih]
    have hβ : β ^ (k + 1) ≠ 0 := pow_ne_zero _ β_ne_zero
    field_simp
    ring

theorem hasSum_B_expansion {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    HasSum (fun j : ℕ => (bSeq x j : ℝ) / β ^ (j + 1)) x := by
  have hterm : ∀ k : ℕ,
      ∑ j ∈ Finset.range k, (bSeq x j : ℝ) / β ^ (j + 1) = x - B^[k] x / β ^ k := by
    intro k
    rw [B_iterate_eq hx k]
    have hβ : β ^ k ≠ 0 := pow_ne_zero _ β_ne_zero
    field_simp
    ring
  rw [hasSum_iff_tendsto_nat_of_summable_norm]
  · simp_rw [hterm]
    have h0 : Tendsto (fun k : ℕ => B^[k] x / β ^ k) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k => ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one inv_β_pos.le inv_β_lt_one)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos β_pos k), one_div_pow]
      have hmem := B_iterate_mem_Icc hx k
      exact div_le_div_of_nonneg_right
        (abs_le.mpr ⟨by linarith [hmem.1], hmem.2⟩) (pow_nonneg β_pos.le k)
    simpa using tendsto_const_nhds.sub h0
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
      ((summable_geometric_of_lt_one inv_β_pos.le inv_β_lt_one).mul_left (1 / β))
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos β_pos _)]
    have hb : |(bSeq x j : ℝ)| ≤ 1 := by
      unfold bSeq digitB; split_ifs <;> norm_num
    calc |(bSeq x j : ℝ)| / β ^ (j + 1)
        ≤ 1 / β ^ (j + 1) := div_le_div_of_nonneg_right hb (pow_nonneg β_pos.le _)
      _ = 1 / β * (1 / β) ^ j := by
          have hβ : β ≠ 0 := β_ne_zero
          rw [one_div_pow, pow_succ']
          field_simp

lemma B_expansion_eq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    x = ∑' j : ℕ, (bSeq x j : ℝ) / β ^ (j + 1) :=
  (hasSum_B_expansion hx).tsum_eq.symm

lemma eq_of_bSeq_eq {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (h : bSeq x = bSeq y) : x = y := by
  rw [B_expansion_eq hx, B_expansion_eq hy, h]

/-- Partial `T_α`-expansion identity (Introduction, p. 2). -/
theorem T_iterate_eq (α x : ℝ) (n : ℕ) :
    x = α * ∑ j ∈ Finset.range n,
        (tSeq α x j : ℝ) / β ^ (j + ∑ k ∈ Finset.range (j + 1), (tSeq α x k).natAbs) +
      (T α)^[n] x / β ^ (n + ∑ k ∈ Finset.range n, (tSeq α x k).natAbs) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : (T α)^[n + 1] x =
        β ^ (1 + (tSeq α x n).natAbs) * (T α)^[n] x - (tSeq α x n : ℝ) * β * α := by
      rw [Function.iterate_succ_apply']
      rfl
    have hsum : ∑ k ∈ Finset.range (n + 1), (tSeq α x k).natAbs =
        (∑ k ∈ Finset.range n, (tSeq α x k).natAbs) + (tSeq α x n).natAbs :=
      Finset.sum_range_succ _ n
    set S_n := ∑ k ∈ Finset.range n, (tSeq α x k).natAbs
    set a_n := (tSeq α x n).natAbs
    have h1 : β ^ (n + 1 + (S_n + a_n)) = β ^ (n + S_n) * β ^ (1 + a_n) := by
      rw [← pow_add]; congr 1; omega
    have h2 : β ^ (n + (S_n + a_n)) * β = β ^ (n + 1 + (S_n + a_n)) := by
      rw [← pow_succ]; congr 1; omega
    have hne1 : β ^ (n + S_n) ≠ 0 := pow_ne_zero _ β_ne_zero
    have hne2 : β ^ (1 + a_n) ≠ 0 := pow_ne_zero _ β_ne_zero
    have hne3 : β ^ (n + (S_n + a_n)) ≠ 0 := pow_ne_zero _ β_ne_zero
    have hne4 : β ^ (n + 1 + (S_n + a_n)) ≠ 0 := pow_ne_zero _ β_ne_zero
    calc x = α * ∑ j ∈ Finset.range n,
            (tSeq α x j : ℝ) / β ^ (j + ∑ k ∈ Finset.range (j + 1), (tSeq α x k).natAbs) +
          (T α)^[n] x / β ^ (n + S_n) := ih
      _ = α * (∑ j ∈ Finset.range n,
            (tSeq α x j : ℝ) / β ^ (j + ∑ k ∈ Finset.range (j + 1), (tSeq α x k).natAbs) +
            (tSeq α x n : ℝ) / β ^ (n + (S_n + a_n))) +
          (β ^ (1 + a_n) * (T α)^[n] x - (tSeq α x n : ℝ) * β * α) /
            β ^ (n + 1 + (S_n + a_n)) := by
          rw [mul_add, add_assoc]
          congr 1
          rw [sub_div]
          have ha : β ^ (1 + a_n) * (T α)^[n] x / β ^ (n + 1 + (S_n + a_n)) =
              (T α)^[n] x / β ^ (n + S_n) := by
            rw [h1, mul_comm (β ^ (1 + a_n)), mul_div_mul_right _ _ hne2]
          have hb : (tSeq α x n : ℝ) * β * α / β ^ (n + 1 + (S_n + a_n)) =
              α * ((tSeq α x n : ℝ) / β ^ (n + (S_n + a_n))) := by
            rw [← h2]
            have hβ := β_ne_zero
            field_simp
          rw [ha, hb]
          ring
      _ = α * ∑ j ∈ Finset.range (n + 1),
            (tSeq α x j : ℝ) / β ^ (j + ∑ k ∈ Finset.range (j + 1), (tSeq α x k).natAbs) +
          (T α)^[n + 1] x / β ^ (n + 1 + ∑ k ∈ Finset.range (n + 1), (tSeq α x k).natAbs) := by
          rw [Finset.sum_range_succ, hstep, hsum]

/-- Convergence of the `T_α`-expansion (Introduction, p. 2). -/
theorem hasSum_T_expansion {α x : ℝ} (hα : α ∈ Icc (1 : ℝ) β) (hx : x ∈ Icc (-1 : ℝ) 1) :
    HasSum (fun j : ℕ =>
      α * ((tSeq α x j : ℝ) / β ^ (j + ∑ k ∈ Finset.range (j + 1), (tSeq α x k).natAbs))) x := by
  have hα0 : 0 ≤ α := by linarith [hα.1]
  have hterm : ∀ n : ℕ,
      ∑ j ∈ Finset.range n,
        α * ((tSeq α x j : ℝ) / β ^ (j + ∑ k ∈ Finset.range (j + 1), (tSeq α x k).natAbs)) =
        x - (T α)^[n] x / β ^ (n + ∑ k ∈ Finset.range n, (tSeq α x k).natAbs) := by
    intro n
    rw [← Finset.mul_sum]
    linarith [T_iterate_eq α x n]
  rw [hasSum_iff_tendsto_nat_of_summable_norm]
  · simp_rw [hterm]
    have h0 : Tendsto (fun n : ℕ =>
        (T α)^[n] x / β ^ (n + ∑ k ∈ Finset.range n, (tSeq α x k).natAbs)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one inv_β_pos.le inv_β_lt_one)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos β_pos _), one_div_pow]
      have hmem := T_iterate_mem_Icc hα hx n
      have hpow : β ^ n ≤ β ^ (n + ∑ k ∈ Finset.range n, (tSeq α x k).natAbs) :=
        pow_le_pow_right₀ one_lt_β.le (Nat.le_add_right _ _)
      calc |(T α)^[n] x| / β ^ (n + ∑ k ∈ Finset.range n, (tSeq α x k).natAbs)
          ≤ 1 / β ^ (n + ∑ k ∈ Finset.range n, (tSeq α x k).natAbs) :=
            div_le_div_of_nonneg_right (abs_le.mpr ⟨hmem.1, hmem.2⟩) (pow_nonneg β_pos.le _)
        _ ≤ 1 / β ^ n := div_le_div_of_nonneg_left zero_le_one (pow_pos β_pos n) hpow
    simpa using tendsto_const_nhds.sub h0
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
      ((summable_geometric_of_lt_one inv_β_pos.le inv_β_lt_one).mul_left α)
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg hα0,
      abs_of_pos (pow_pos β_pos _), one_div_pow]
    have hpow : β ^ j ≤ β ^ (j + ∑ k ∈ Finset.range (j + 1), (tSeq α x k).natAbs) :=
      pow_le_pow_right₀ one_lt_β.le (Nat.le_add_right _ _)
    calc α * (|(tSeq α x j : ℝ)| / β ^ (j + ∑ k ∈ Finset.range (j + 1), (tSeq α x k).natAbs))
        ≤ α * (1 / β ^ (j + ∑ k ∈ Finset.range (j + 1), (tSeq α x k).natAbs)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (abs_digitT_le_one _) (pow_nonneg β_pos.le _)) hα0
      _ ≤ α * (1 / β ^ j) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left zero_le_one (pow_pos β_pos j) hpow) hα0

/-! ### Matching predicates, matching index, and `ℓ_α` -/

/-- `S_α` has matching: the orbits of the left and right limits `1` and `1 - α` at `1/β` meet. -/
def HasSMatching (α : ℝ) : Prop :=
  ∃ M N : ℕ, 1 ≤ M ∧ 1 ≤ N ∧ (S α)^[M] 1 = (S α)^[N] (1 - α)

/-- `T_α` has matching: the orbits of `1` and `β(1 - α)` meet. -/
def HasTMatching (α : ℝ) : Prop :=
  ∃ M N : ℕ, 1 ≤ M ∧ 1 ≤ N ∧ (T α)^[M] 1 = (T α)^[N] (β * (1 - α))

lemma hasSMatching_iff_zero {α : ℝ} :
    HasSMatching α ↔ ∃ M N : ℕ, (S α)^[M] 1 = (S α)^[N] (1 - α) := by
  constructor
  · rintro ⟨M, N, _, _, h⟩; exact ⟨M, N, h⟩
  · rintro ⟨M, N, h⟩
    refine ⟨M + 1, N + 1, Nat.succ_pos _, Nat.succ_pos _, ?_⟩
    simp only [Function.iterate_succ_apply', h]

lemma hasTMatching_iff_zero {α : ℝ} :
    HasTMatching α ↔ ∃ M N : ℕ, (T α)^[M] 1 = (T α)^[N] (β * (1 - α)) := by
  constructor
  · rintro ⟨M, N, _, _, h⟩; exact ⟨M, N, h⟩
  · rintro ⟨M, N, h⟩
    refine ⟨M + 1, N + 1, Nat.succ_pos _, Nat.succ_pos _, ?_⟩
    simp only [Function.iterate_succ_apply', h]

/-- Definition 2.1: the matching index `m(α) = inf {m ≥ 1 | S_α^m(1) = S_α^m(1 - α)} ∈ ℕ∞`. -/
noncomputable def matchingIndex (α : ℝ) : ℕ∞ :=
  sInf {m : ℕ∞ | ∃ k : ℕ, m = k ∧ 1 ≤ k ∧ (S α)^[k] 1 = (S α)^[k] (1 - α)}

/-- `ℓ_α(x) = inf {j ≥ 0 | S_α^j(|x|) ≤ 0} - 1 ∈ ℕ∞`. -/
noncomputable def ellAlphaPt (α x : ℝ) : ℕ∞ :=
  sInf {j : ℕ∞ | ∃ k : ℕ, j = k ∧ (S α)^[k] |x| ≤ 0} - 1

/-- `ℓ_α = min {ℓ_α(1), ℓ_α(1 - α)} ∈ ℕ∞`. -/
noncomputable def ellAlpha (α : ℝ) : ℕ∞ :=
  min (ellAlphaPt α 1) (ellAlphaPt α (1 - α))

lemma ellAlphaPt_neg (α x : ℝ) : ellAlphaPt α (-x) = ellAlphaPt α x := by
  unfold ellAlphaPt; rw [abs_neg]

/-- The first `m` digits of the `S_α`-expansion of `1`. -/
noncomputable def matchingWord (α : ℝ) (m : ℕ) : List ℤ :=
  List.ofFn (fun i : Fin m => dSeq α i)

/-! ### Definitional unfolding API -/

lemma J_neg_def : J_neg = Ico (-1 : ℝ) (-(1 / β)) := rfl

lemma J_zero_def : J_zero = Icc (-(1 / β)) (1 / β) := rfl

lemma J_pos_def : J_pos = Ioc (1 / β) 1 := rfl

lemma J_pm_def : J_pm = J_neg ∪ J_pos := rfl

lemma digitT_def (x : ℝ) :
    digitT x = if x < -(1 / β) then -1 else if x ≤ 1 / β then 0 else 1 := rfl

lemma S_def (α x : ℝ) : S α x = β * x - (digitT x : ℝ) * α := rfl

lemma T_def (α x : ℝ) :
    T α x = β ^ (1 + (digitT x).natAbs) * x - (digitT x : ℝ) * β * α := rfl

lemma B_def (x : ℝ) : B x = Dynamics.betaMap β x := rfl

lemma digitB_def (x : ℝ) : digitB x = if x < 1 / β then 0 else 1 := rfl

lemma sSeq_def (α x : ℝ) (k : ℕ) : sSeq α x k = digitT ((S α)^[k] x) := rfl

lemma tSeq_def (α x : ℝ) (k : ℕ) : tSeq α x k = digitT ((T α)^[k] x) := rfl

lemma bSeq_def (x : ℝ) (k : ℕ) : bSeq x k = digitB (B^[k] x) := rfl

lemma dSeq_def (α : ℝ) (k : ℕ) : dSeq α k = sSeq α 1 k := rfl

lemma eSeq_def (α : ℝ) (k : ℕ) : eSeq α k = sSeq α (1 - α) k := rfl

lemma hasSMatching_def (α : ℝ) :
    HasSMatching α ↔ ∃ M N : ℕ, 1 ≤ M ∧ 1 ≤ N ∧ (S α)^[M] 1 = (S α)^[N] (1 - α) := Iff.rfl

lemma hasTMatching_def (α : ℝ) :
    HasTMatching α ↔ ∃ M N : ℕ, 1 ≤ M ∧ 1 ≤ N ∧ (T α)^[M] 1 = (T α)^[N] (β * (1 - α)) :=
  Iff.rfl

lemma matchingIndex_def (α : ℝ) :
    matchingIndex α =
      sInf {m : ℕ∞ | ∃ k : ℕ, m = k ∧ 1 ≤ k ∧ (S α)^[k] 1 = (S α)^[k] (1 - α)} := rfl

lemma ellAlphaPt_def (α x : ℝ) :
    ellAlphaPt α x = sInf {j : ℕ∞ | ∃ k : ℕ, j = k ∧ (S α)^[k] |x| ≤ 0} - 1 := rfl

lemma ellAlpha_def (α : ℝ) : ellAlpha α = min (ellAlphaPt α 1) (ellAlphaPt α (1 - α)) := rfl

lemma matchingWord_def (α : ℝ) (m : ℕ) :
    matchingWord α m = List.ofFn (fun i : Fin m => dSeq α i) := rfl

end Papers.arxiv_2301_08623


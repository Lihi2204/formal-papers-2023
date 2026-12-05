module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenz Frühwirth, Manuel Hauke, "On the
   metric upper density of Birkhoff sums for irrational rotations", arXiv:2303.15992,
   https://arxiv.org/abs/2303.15992, DOI: https://doi.org/10.1088/1361-6544/ad086f. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
 -/

public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2303_15992.Defs

import PaperLib.Dynamics.Circle.SmoothDerivBirkhoff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Sawtooth–Indicator Decomposition and Translation Analysis for Rational Discontinuities

This module formalizes the positive decomposition and rational-translation parts of Lemma 3.1
(`\label{LemRepresentationf}`, Decomposition Lemma) of Frühwirth and Hauke (`arXiv:2303.15992`)
for piecewise smooth `1`-periodic observables with rational discontinuities
(`HasRatBreakDecomp`, `IsPiecewiseSmoothRatDisc`):

- **Tail jump invariants and sawtooth–indicator model** (`ratBreakPrev`, `tailBreakJump`,
  `tailJumpMoment`, `ratDiscModelFun`, `literalRatDiscModelFun`): exact summation-by-parts
  identity rewriting the shifted sawtooth sum `∑ i, A_i ({t - x_i} - 1 / 2)` as the centered
  sawtooth term `({t} - 1 / 2) ∑ i, A_i` plus the disjoint rational-interval discrepancy sum
  `∑ i, d_i (1_{[x_{i-1}, x_i)}({t}) - (x_i - x_{i-1}))` with tail jump sums
  `d_i = ∑_{j ≥ i} A_j` (`ratDiscModelFun_eq_sawtooth_sum`).
- **Regularization and almost-everywhere `O(1)` Birkhoff decomposition**
  (`HasRatBreakDecomp.exists_continuous_bv_deriv_decomp`,
  `HasRatBreakDecomp.boundedVariationOn_Icc`,
  `exists_abs_periodicBirkhoffSum_sub_ratDiscModel_le_ae`,
  `IsPiecewiseSmoothRatDisc.exists_abs_periodicBirkhoffSum_sub_ratDiscModel_le_ae`): subtracting
  `ratDiscModelFun` cancels all jumps of `f`, extending across `{x_i} + ℤ` to a continuous
  `1`-periodic function `ψ` whose derivative off `{x_i}` has bounded variation on `[0, 1)`.
  Applying `Dynamics.ae_restrict_Ico_exists_abs_periodicBirkhoffSum_le_of_bv_deriv_Ico` yields
  `S_N(f, α, q) = S_N(g, α, q) + O_α(1)` uniformly across all `q : ℚ` and `N : ℕ` for almost every
  `α ∈ [0, 1)`.
- **Rational translation closure and moment shift formula** (`HasRatBreakDecomp.translate_rat`,
  `IsPiecewiseSmoothRatDisc.translate_rat`, `totalBreakJump_translate_rat`,
  `tailJumpMoment_translate_rat`,
  `HasRatBreakDecomp.totalBreakJump_ne_zero_or_tailJumpMoment_ne_zero_of_le_two`): closure of
  `HasRatBreakDecomp` and `IsPiecewiseSmoothRatDisc` under rational shifts `t ↦ f (t + y)`,
  invariance of `∑ A_i`, exact wraparound formula for `tailJumpMoment`, and unconditional
  non-vanishing when `ν ≤ 2`.

Companion errata counterexamples to the literal prefix-sum formula and general translation
invariance are proved in `Papers.«arxiv-2303.15992».RepresentationCounterexamples`.

## Source correspondence

- `main.tex` (`arXiv:2303.15992`, Section 3, lines 393–425):
  - `\label{LemRepresentationf}` (Lemma 3.1): `tailBreakJump`, `tailJumpMoment`, `ratDiscModelFun`,
    `ratDiscModelFun_eq_sawtooth_sum`, `exists_abs_periodicBirkhoffSum_sub_ratDiscModel_le_ae`,
    `IsPiecewiseSmoothRatDisc.exists_abs_periodicBirkhoffSum_sub_ratDiscModel_le_ae`,
    `HasRatBreakDecomp.translate_rat`, `IsPiecewiseSmoothRatDisc.translate_rat`,
    `totalBreakJump_translate_rat`, `tailJumpMoment_translate_rat`,
    `HasRatBreakDecomp.totalBreakJump_ne_zero_or_tailJumpMoment_ne_zero_of_le_two`.
-/

@[expose] public section

open Dynamics Finset Filter Function MeasureTheory Set
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2303_15992

/-! ### Tail Jump Sums, Sawtooth Decomposition Identity, and Model Variations -/

section ModelAndAlgebra

/-- Predecessor rational breakpoint `x_{i-1}` (`0` when `i = 0`). -/
def ratBreakPrev {ν : ℕ} (x : Fin ν → ℚ) (i : Fin ν) : ℚ :=
  if _h : i.1 = 0 then 0 else x ⟨i.1 - 1, by omega⟩

/-- Unfolding identity for `ratBreakPrev`. -/
lemma ratBreakPrev_def {ν : ℕ} (x : Fin ν → ℚ) (i : Fin ν) :
    ratBreakPrev x i = if _h : i.1 = 0 then 0 else x ⟨i.1 - 1, by omega⟩ := rfl

/-- Real-coercion characterization of `ratBreakPrev`. -/
@[simp]
lemma coe_ratBreakPrev {ν : ℕ} (x : Fin ν → ℚ) (i : Fin ν) :
    ((ratBreakPrev x i : ℚ) : ℝ) =
      if _h : i.1 = 0 then (0 : ℝ) else (x ⟨i.1 - 1, by omega⟩ : ℝ) := by
  dsimp only [ratBreakPrev]; split_ifs <;> simp

/-- Ordering bounds `0 ≤ x_{i-1} ≤ x_i < 1` for strictly increasing rational breakpoints in
`[0, 1)`. -/
lemma ratBreakPrev_bounds {ν : ℕ} {x : Fin ν → ℚ} (hx_mono : StrictMono x)
    (hx_mem : ∀ i, (0 : ℝ) ≤ (x i : ℝ) ∧ (x i : ℝ) < 1) (i : Fin ν) :
    (0 : ℝ) ≤ (ratBreakPrev x i : ℝ) ∧ (ratBreakPrev x i : ℝ) ≤ (x i : ℝ) ∧ (x i : ℝ) < 1 := by
  rw [coe_ratBreakPrev]
  split_ifs with h0
  · exact ⟨le_rfl, (hx_mem i).1, (hx_mem i).2⟩
  · have hlt : (⟨i.1 - 1, by omega⟩ : Fin ν) < i :=
      Nat.sub_lt (Nat.pos_of_ne_zero h0) zero_lt_one
    have hle : (x ⟨i.1 - 1, by omega⟩ : ℝ) ≤ (x i : ℝ) := by exact_mod_cast (hx_mono hlt).le
    exact ⟨(hx_mem _).1, hle, (hx_mem i).2⟩

/-- Unfolding identity for `breakJump`. -/
lemma breakJump_def (f : ℝ → ℝ) {ν : ℕ} (x : Fin ν → ℚ) (i : Fin ν) :
    breakJump f x i = jumpAt f (x i : ℝ) := rfl
/-- Unfolding identity for `cumBreakJump`. -/
lemma cumBreakJump_def (f : ℝ → ℝ) {ν : ℕ} (x : Fin ν → ℚ) (i : Fin ν) :
    cumBreakJump f x i = ∑ j ∈ Finset.univ.filter (· ≤ i), breakJump f x j := rfl
/-- Unfolding identity for `totalBreakJump`. -/
lemma totalBreakJump_def (f : ℝ → ℝ) {ν : ℕ} (x : Fin ν → ℚ) :
    totalBreakJump f x = ∑ i : Fin ν, breakJump f x i := rfl
/-- Unfolding identity for `meanJumpMoment`. -/
lemma meanJumpMoment_def (f : ℝ → ℝ) {ν : ℕ} (x : Fin ν → ℚ) :
    meanJumpMoment f x = ∑ i : Fin ν, cumBreakJump f x i *
      ((x i : ℝ) - if _h : i.1 = 0 then (0 : ℝ) else (x ⟨i.1 - 1, by omega⟩ : ℝ)) := rfl

/-- Tail jump sum `d_i = ∑_{j ≥ i} A_j` for `i : Fin ν`. -/
noncomputable def tailBreakJump (f : ℝ → ℝ) {ν : ℕ} (x : Fin ν → ℚ) (i : Fin ν) : ℝ :=
  ∑ j ∈ Finset.univ.filter (i ≤ ·), breakJump f x j
/-- Unfolding identity for `tailBreakJump`. -/
lemma tailBreakJump_def (f : ℝ → ℝ) {ν : ℕ} (x : Fin ν → ℚ) (i : Fin ν) :
    tailBreakJump f x i = ∑ j ∈ Finset.univ.filter (i ≤ ·), breakJump f x j := rfl
/-- `tailBreakJump` written as an unrestricted conditional sum over `Fin ν`. -/
lemma tailBreakJump_eq_sum_ite (f : ℝ → ℝ) {ν : ℕ} (x : Fin ν → ℚ) (i : Fin ν) :
    tailBreakJump f x i = ∑ j : Fin ν, if i ≤ j then breakJump f x j else 0 := by
  rw [tailBreakJump_def, Finset.sum_filter]

/-- At index `0`, `tailBreakJump` coincides with `totalBreakJump`. -/
lemma tailBreakJump_zero (f : ℝ → ℝ) {ν : ℕ} (x : Fin ν → ℚ) (hν : 1 ≤ ν) :
    tailBreakJump f x ⟨0, hν⟩ = totalBreakJump f x := by
  rw [tailBreakJump_def, totalBreakJump_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j; simp [Fin.le_iff_val_le_val]

/-- Relation between `tailBreakJump`, `totalBreakJump`, and `cumBreakJump` at index `i`. -/
lemma tailBreakJump_eq_sub_cumBreakJump (f : ℝ → ℝ) {ν : ℕ} (x : Fin ν → ℚ) (i : Fin ν) :
    tailBreakJump f x i = totalBreakJump f x - cumBreakJump f x i + breakJump f x i := by
  rw [tailBreakJump_eq_sum_ite, totalBreakJump_def, cumBreakJump_def, Finset.sum_filter]
  have hsum : (∑ j : Fin ν, ((if i ≤ j then breakJump f x j else 0) +
      (if j ≤ i then breakJump f x j else 0))) =
      ∑ j : Fin ν, (breakJump f x j + (if j = i then breakJump f x j else 0)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp [hlt.le, not_le.mpr hlt, hlt.ne']
    · simp
    · simp [hgt.le, not_le.mpr hgt, hgt.ne]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i,
    ite_eq_left (Finset.mem_univ i)] at hsum
  linarith

/-- For `i > 0`, `tailBreakJump f x i` equals `totalBreakJump f x - cumBreakJump f x (i - 1)`. -/
lemma tailBreakJump_eq_totalBreakJump_sub_cumBreakJump_pred (f : ℝ → ℝ) {ν : ℕ} (x : Fin ν → ℚ)
    (i : Fin ν) (hi : 0 < i.1) :
    tailBreakJump f x i = totalBreakJump f x - cumBreakJump f x ⟨i.1 - 1, by omega⟩ := by
  rw [tailBreakJump_eq_sum_ite, totalBreakJump_def, cumBreakJump_def, Finset.sum_filter]
  have hsum : (∑ j : Fin ν, ((if i ≤ j then breakJump f x j else 0) +
      (if j ≤ (⟨i.1 - 1, by omega⟩ : Fin ν) then breakJump f x j else 0))) =
      ∑ j : Fin ν, breakJump f x j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : i ≤ j
    · have hnot : ¬ j ≤ (⟨i.1 - 1, by omega⟩ : Fin ν) := by
        intro hle; have h1 : i.1 ≤ j.1 := hij; have h2 : j.1 ≤ i.1 - 1 := hle; omega
      simp [hij, hnot]
    · have hle : j ≤ (⟨i.1 - 1, by omega⟩ : Fin ν) := by
        have hlt : j.1 < i.1 := not_le.mp hij; change j.1 ≤ i.1 - 1; omega
      simp [hij, hle]
  rw [Finset.sum_add_distrib] at hsum
  linarith

/-- Repaired jump moment `∑_{i=1}^ν d_i (x_i - x_{i-1})` with `d_i = ∑_{j ≥ i} A_j` and
`x_0 := 0`. -/
noncomputable def tailJumpMoment (f : ℝ → ℝ) {ν : ℕ} (x : Fin ν → ℚ) : ℝ :=
  ∑ i : Fin ν, tailBreakJump f x i * ((x i : ℝ) - (ratBreakPrev x i : ℝ))

/-- Unfolding identity for `tailJumpMoment`. -/
lemma tailJumpMoment_def (f : ℝ → ℝ) {ν : ℕ} (x : Fin ν → ℚ) :
    tailJumpMoment f x =
      ∑ i : Fin ν, tailBreakJump f x i * ((x i : ℝ) - (ratBreakPrev x i : ℝ)) := rfl

private lemma filter_le_fin_zero {ν : ℕ} (hm : 0 < ν) :
    Finset.univ.filter (· ≤ (⟨0, hm⟩ : Fin ν)) = {⟨0, hm⟩} := by
  ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    Fin.ext_iff, Fin.le_iff_val_le_val]
  omega

private lemma filter_le_fin_succ {ν : ℕ} {m : ℕ} (hm : m + 1 < ν) :
    Finset.univ.filter (· ≤ (⟨m + 1, hm⟩ : Fin ν)) =
      insert ⟨m + 1, hm⟩ (Finset.univ.filter (· ≤ (⟨m, by omega⟩ : Fin ν))) := by
  ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.ext_iff, Fin.le_iff_val_le_val]
  omega

private lemma sum_sub_ratBreakPrev_le {ν : ℕ} (x : Fin ν → ℚ) (j : Fin ν) :
    (∑ k ∈ Finset.univ.filter (· ≤ j), ((x k : ℝ) - (ratBreakPrev x k : ℝ))) = (x j : ℝ) := by
  rcases j with ⟨m, hm⟩
  induction m with
  | zero =>
    rw [filter_le_fin_zero hm, Finset.sum_singleton, coe_ratBreakPrev]; simp
  | succ m ih =>
    have hnot : (⟨m + 1, hm⟩ : Fin ν) ∉ Finset.univ.filter (· ≤ (⟨m, by omega⟩ : Fin ν)) := by
      simp [Fin.le_iff_val_le_val]
    rw [filter_le_fin_succ hm, Finset.sum_insert hnot, ih (by omega), coe_ratBreakPrev]
    simp

/-- Telescoping identity `∑_{i=1}^ν d_i (x_i - x_{i-1}) = ∑_{i=1}^ν A_i x_i`. -/
theorem tailJumpMoment_eq_sum_breakJump_mul (f : ℝ → ℝ) {ν : ℕ} (x : Fin ν → ℚ) :
    tailJumpMoment f x = ∑ i : Fin ν, breakJump f x i * (x i : ℝ) := by
  rw [tailJumpMoment_def]
  simp only [tailBreakJump_eq_sum_ite, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hrew : (∑ i : Fin ν, (if i ≤ j then breakJump f x j else 0) *
      ((x i : ℝ) - (ratBreakPrev x i : ℝ))) =
      breakJump f x j *
        ∑ i ∈ Finset.univ.filter (· ≤ j), ((x i : ℝ) - (ratBreakPrev x i : ℝ)) := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  rw [hrew, sum_sub_ratBreakPrev_le]

/-- Sawtooth–indicator model function with tail jump coefficients `d_i = ∑_{j ≥ i} A_j`:
`({t} - 1 / 2) ∑ i, A_i + ∑ i, (∑_{j ≥ i} A_j) (1_{[x_{i-1}, x_i)}({t}) - (x_i - x_{i-1}))`. -/
noncomputable def ratDiscModelFun {ν : ℕ} (x : Fin ν → ℚ) (A : Fin ν → ℝ) (t : ℝ) : ℝ :=
  (Int.fract t - 1 / 2) * (∑ i : Fin ν, A i) +
    ∑ i : Fin ν, (∑ j ∈ Finset.univ.filter (i ≤ ·), A j) *
      ((Set.Ico (ratBreakPrev x i : ℝ) (x i : ℝ)).indicator (1 : ℝ → ℝ) (Int.fract t) -
        ((x i : ℝ) - (ratBreakPrev x i : ℝ)))

/-- Unfolding identity for `ratDiscModelFun`. -/
lemma ratDiscModelFun_def {ν : ℕ} (x : Fin ν → ℚ) (A : Fin ν → ℝ) (t : ℝ) :
    ratDiscModelFun x A t =
      (Int.fract t - 1 / 2) * (∑ i : Fin ν, A i) +
        ∑ i : Fin ν, (∑ j ∈ Finset.univ.filter (i ≤ ·), A j) *
          ((Set.Ico (ratBreakPrev x i : ℝ) (x i : ℝ)).indicator (1 : ℝ → ℝ) (Int.fract t) -
            ((x i : ℝ) - (ratBreakPrev x i : ℝ))) := rfl

/-- Prefix-sum step–sawtooth model function weighting `[x_{i-1}, x_i)` by the prefix jump sum
`c_i = ∑_{j ≤ i} A_j` rather than the tail jump sum `∑_{j ≥ i} A_j`. -/
noncomputable def literalRatDiscModelFun {ν : ℕ} (x : Fin ν → ℚ) (A : Fin ν → ℝ) (t : ℝ) : ℝ :=
  (Int.fract t - 1 / 2) * (∑ i : Fin ν, A i) +
    ∑ i : Fin ν, (∑ j ∈ Finset.univ.filter (· ≤ i), A j) *
      ((Set.Ico (ratBreakPrev x i : ℝ) (x i : ℝ)).indicator (1 : ℝ → ℝ) (Int.fract t) -
        ((x i : ℝ) - (ratBreakPrev x i : ℝ)))

/-- Unfolding identity for `literalRatDiscModelFun`. -/
lemma literalRatDiscModelFun_def {ν : ℕ} (x : Fin ν → ℚ) (A : Fin ν → ℝ) (t : ℝ) :
    literalRatDiscModelFun x A t =
      (Int.fract t - 1 / 2) * (∑ i : Fin ν, A i) +
        ∑ i : Fin ν, (∑ j ∈ Finset.univ.filter (· ≤ i), A j) *
          ((Set.Ico (ratBreakPrev x i : ℝ) (x i : ℝ)).indicator (1 : ℝ → ℝ) (Int.fract t) -
            ((x i : ℝ) - (ratBreakPrev x i : ℝ))) := rfl

/-- `ratDiscModelFun x A` is `1`-periodic. -/
theorem ratDiscModelFun_periodic {ν : ℕ} (x : Fin ν → ℚ) (A : Fin ν → ℝ) :
    Function.Periodic (ratDiscModelFun x A) 1 := fun t ↦ by
  simp [ratDiscModelFun, Int.fract_add_one]

/-- `literalRatDiscModelFun x A` is `1`-periodic. -/
theorem literalRatDiscModelFun_periodic {ν : ℕ} (x : Fin ν → ℚ) (A : Fin ν → ℝ) :
    Function.Periodic (literalRatDiscModelFun x A) 1 := fun t ↦ by
  simp [literalRatDiscModelFun, Int.fract_add_one]

/-- Pointwise shifted-sawtooth identity `{t - a} - 1 / 2 = {t} - 1 / 2 - a + 1_{[0, a)}({t})`
valid for every `t : ℝ` and every `a ∈ [0, 1)`. -/
theorem fract_sub_eq_fract_sub_add_indicator {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (t : ℝ) :
    Int.fract (t - a) - 1 / 2 =
      Int.fract t - 1 / 2 - a + (Set.Ico 0 a).indicator (1 : ℝ → ℝ) (Int.fract t) := by
  have hper : Int.fract (t - a) = Int.fract (Int.fract t - a) := by
    have h := (Int.fract_periodic (α := ℝ)).int_mul (-⌊t⌋) (t - a)
    rw [Int.cast_neg, mul_one,
      show t - a + -(⌊t⌋ : ℝ) = Int.fract t - a by rw [Int.fract]; ring] at h
    exact h.symm
  rw [hper]
  set u : ℝ := Int.fract t
  have hu0 : 0 ≤ u := Int.fract_nonneg t
  have hu1 : u < 1 := Int.fract_lt_one t
  by_cases hua : u < a
  · have hmem : u ∈ Set.Ico 0 a := ⟨hu0, hua⟩
    have hfr : Int.fract (u - a) = u - a + 1 := by
      rw [← Int.fract_add_one (u - a)]
      exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    rw [hfr, Set.indicator_of_mem hmem, Pi.one_apply]; ring
  · have hnot : u ∉ Set.Ico 0 a := fun h ↦ hua h.2
    have hfr : Int.fract (u - a) = u - a :=
      Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    rw [hfr, Set.indicator_of_notMem hnot]; ring

private lemma sum_indicator_ratBreakPrev_le {ν : ℕ} {x : Fin ν → ℚ} (hx_mono : StrictMono x)
    (hx_mem : ∀ i, (0 : ℝ) ≤ (x i : ℝ) ∧ (x i : ℝ) < 1) (j : Fin ν) (u : ℝ) :
    (∑ k ∈ Finset.univ.filter (· ≤ j),
        (Set.Ico (ratBreakPrev x k : ℝ) (x k : ℝ)).indicator (1 : ℝ → ℝ) u) =
      (Set.Ico (0 : ℝ) (x j : ℝ)).indicator (1 : ℝ → ℝ) u := by
  rcases j with ⟨m, hm⟩
  induction m with
  | zero =>
    rw [filter_le_fin_zero hm, Finset.sum_singleton, coe_ratBreakPrev]; simp
  | succ m ih =>
    let j' : Fin ν := ⟨m, by omega⟩
    let j : Fin ν := ⟨m + 1, hm⟩
    have hnot : j ∉ Finset.univ.filter (· ≤ j') := by simp [j, j', Fin.le_iff_val_le_val]
    have hprev : (ratBreakPrev x j : ℝ) = (x j' : ℝ) := by
      rw [coe_ratBreakPrev, dite_eq_right (Nat.succ_ne_zero m)]; rfl
    rw [filter_le_fin_succ hm, Finset.sum_insert hnot, ih (by omega), hprev]
    have hle1 : (0 : ℝ) ≤ (x j' : ℝ) := (hx_mem j').1
    have hle2 : (x j' : ℝ) ≤ (x j : ℝ) := by
      exact_mod_cast (hx_mono (show j' < j by change m < m + 1; omega)).le
    have hdisj : Disjoint (Set.Ico (0 : ℝ) (x j' : ℝ)) (Set.Ico (x j' : ℝ) (x j : ℝ)) := by
      rw [Set.disjoint_left]; intro z hz1 hz2; linarith [hz1.2, hz2.1]
    have hunion : Set.Ico (0 : ℝ) (x j' : ℝ) ∪ Set.Ico (x j' : ℝ) (x j : ℝ) =
        Set.Ico (0 : ℝ) (x j : ℝ) := Set.Ico_union_Ico_eq_Ico hle1 hle2
    have hind := congrFun (Set.indicator_union_of_disjoint hdisj (1 : ℝ → ℝ)) u
    rw [hunion] at hind
    change (Set.Ico (x j' : ℝ) (x j : ℝ)).indicator (1 : ℝ → ℝ) u +
      (Set.Ico (0 : ℝ) (x j' : ℝ)).indicator (1 : ℝ → ℝ) u =
      (Set.Ico (0 : ℝ) (x j : ℝ)).indicator (1 : ℝ → ℝ) u
    linarith

/-- **Exact sawtooth–indicator algebraic identity**: for strictly increasing rational breakpoints
`0 ≤ x_0 < ... < x_{ν-1} < 1` and arbitrary jump weights `A : Fin ν → ℝ`, `ratDiscModelFun x A t`
equals `∑ i, A_i (Int.fract (t - x_i) - 1 / 2)` identically for every `t : ℝ`. -/
theorem ratDiscModelFun_eq_sawtooth_sum {ν : ℕ} {x : Fin ν → ℚ} (hx_mono : StrictMono x)
    (hx_mem : ∀ i, (0 : ℝ) ≤ (x i : ℝ) ∧ (x i : ℝ) < 1) (A : Fin ν → ℝ) (t : ℝ) :
    ratDiscModelFun x A t = ∑ i : Fin ν, A i * (Int.fract (t - (x i : ℝ)) - 1 / 2) := by
  have hterm : ∀ j : Fin ν, A j * (Int.fract (t - (x j : ℝ)) - 1 / 2) =
      (Int.fract t - 1 / 2) * A j + A j *
        (∑ k ∈ Finset.univ.filter (· ≤ j),
          ((Set.Ico (ratBreakPrev x k : ℝ) (x k : ℝ)).indicator (1 : ℝ → ℝ) (Int.fract t) -
            ((x k : ℝ) - (ratBreakPrev x k : ℝ)))) := fun j ↦ by
    rw [fract_sub_eq_fract_sub_add_indicator (hx_mem j).1 (hx_mem j).2 t,
      Finset.sum_sub_distrib, sum_indicator_ratBreakPrev_le hx_mono hx_mem j (Int.fract t),
      sum_sub_ratBreakPrev_le x j]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [ratDiscModelFun]; congr 1
  simp only [Finset.sum_filter, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> ring

private lemma boundedVariationOn_zero_fun (S : Set ℝ) :
    BoundedVariationOn (fun _ : ℝ ↦ (0 : ℝ)) S := by
  have h0 : eVariationOn (fun _ : ℝ ↦ (0 : ℝ)) S = 0 :=
    (eVariationOn.eq_zero_iff _).mpr fun _ _ _ _ ↦ by simp
  rw [BoundedVariationOn, h0]; exact ENNReal.zero_ne_top

private lemma boundedVariationOn_const_mul {f : ℝ → ℝ} {S : Set ℝ}
    (hf : BoundedVariationOn f S) (c : ℝ) :
    BoundedVariationOn (fun t ↦ c * f t) S := by
  have hlip : LipschitzWith ‖c‖₊ (fun y : ℝ ↦ c * y) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y; rw [Real.dist_eq, Real.dist_eq, coe_nnNorm, Real.norm_eq_abs, ← mul_sub, abs_mul]
  exact hlip.comp_boundedVariationOn hf

private lemma boundedVariationOn_shifted_sawtooth_Icc (a : ℝ) :
    BoundedVariationOn (fun t : ℝ ↦ Int.fract (t - a) - 1 / 2) (Set.Icc (0 : ℝ) 1) := by
  let g₀ : ℝ → ℝ := fun u ↦ Int.fract u - 1 / 2
  have hg₀_per : Function.Periodic g₀ 1 := fun u ↦ by simp [g₀]
  have hg₀_bv_Icc : BoundedVariationOn g₀ (Set.Icc (0 : ℝ) 1) :=
    (boundedVariationOn_Icc_iff_Ico_of_periodic hg₀_per).mpr
      (by rw [BoundedVariationOn, eVariationOn_sawtooth_Ico]; exact ENNReal.one_ne_top)
  let g : ℝ → ℝ := fun t ↦ g₀ (t - a)
  have hg_per : Function.Periodic g 1 := fun t ↦ by
    dsimp only [g]; rw [show t + 1 - a = (t - a) + 1 by ring, hg₀_per]
  rw [BoundedVariationOn, ← eVariationOn_Icc_add_one_eq_of_periodic hg_per a]
  let φ : ℝ → ℝ := fun u ↦ u + a
  have hmono : MonotoneOn φ (Set.Icc 0 1) := fun _ _ _ _ h ↦ by dsimp only [φ]; linarith
  have himg : φ '' Set.Icc 0 1 = Set.Icc a (a + 1) := by
    ext z; simp only [φ, Set.mem_image, Set.mem_Icc]
    exact ⟨fun ⟨u, hu, huz⟩ ↦ ⟨by linarith, by linarith⟩,
      fun hz ↦ ⟨z - a, ⟨by linarith, by linarith⟩, by ring⟩⟩
  rw [← himg, ← eVariationOn.comp_eq_of_monotoneOn g φ hmono]
  have hcongr : Set.EqOn (g ∘ φ) g₀ (Set.Icc 0 1) := fun u _ ↦ by
    dsimp only [Function.comp_apply, g, φ]; rw [add_sub_cancel_right]
  rw [eVariationOn.congr hcongr]
  exact hg₀_bv_Icc

private lemma boundedVariationOn_sum_fin {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ} {S : Set ℝ}
    (hF : ∀ i ∈ s, BoundedVariationOn (F i) S) :
    BoundedVariationOn (fun t ↦ ∑ i ∈ s, F i t) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using boundedVariationOn_zero_fun S
  | @insert i s hi ih =>
    have hsum : (fun t ↦ ∑ j ∈ insert i s, F j t) = F i + (fun t ↦ ∑ j ∈ s, F j t) := by
      ext t; simp [Finset.sum_insert hi]
    rw [hsum]
    exact (hF i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

/-- `ratDiscModelFun x A` has bounded variation on `[0, 1]` whenever `0 ≤ x_i < 1` and
`StrictMono x`. -/
theorem boundedVariationOn_ratDiscModelFun_Icc {ν : ℕ} {x : Fin ν → ℚ} (hx_mono : StrictMono x)
    (hx_mem : ∀ i, (0 : ℝ) ≤ (x i : ℝ) ∧ (x i : ℝ) < 1) (A : Fin ν → ℝ) :
    BoundedVariationOn (ratDiscModelFun x A) (Set.Icc (0 : ℝ) 1) := by
  have heq : Set.EqOn (ratDiscModelFun x A)
      (fun t ↦ ∑ i : Fin ν, A i * (Int.fract (t - (x i : ℝ)) - 1 / 2)) (Set.Icc (0 : ℝ) 1) :=
    fun t _ ↦ ratDiscModelFun_eq_sawtooth_sum hx_mono hx_mem A t
  rw [BoundedVariationOn, eVariationOn.congr heq]
  exact boundedVariationOn_sum_fin Finset.univ fun i _ ↦
    boundedVariationOn_const_mul (boundedVariationOn_shifted_sawtooth_Icc (x i : ℝ)) (A i)

private lemma integrableOn_Ico_of_intervalIntegrable {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 1) : IntegrableOn f (Set.Ico (0 : ℝ) 1) :=
  ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hf).congr_set_ae Ico_ae_eq_Ioc

private lemma integrableOn_indicator_Ico_fract (a b : ℝ) :
    IntegrableOn (fun t : ℝ ↦ (Set.Ico a b).indicator (1 : ℝ → ℝ) (Int.fract t))
      (Set.Ico (0 : ℝ) 1) := by
  have heq : Set.EqOn (fun t : ℝ ↦ (Set.Ico a b).indicator (1 : ℝ → ℝ) (Int.fract t))
      ((Set.Ico a b).indicator (1 : ℝ → ℝ)) (Set.Ico (0 : ℝ) 1) := fun t ht ↦ by
    dsimp only; rw [Int.fract_eq_self.mpr ht]
  exact ((integrableOn_const (hs := by simp)).indicator measurableSet_Ico).congr_fun
    heq.symm measurableSet_Ico

/-- `ratDiscModelFun x A` is integrable on `[0, 1)`. -/
theorem integrableOn_ratDiscModelFun_Ico {ν : ℕ} (x : Fin ν → ℚ) (A : Fin ν → ℝ) :
    IntegrableOn (ratDiscModelFun x A) (Set.Ico (0 : ℝ) 1) := by
  have hbv : BoundedVariationOn (fun t : ℝ ↦ Int.fract t - 1 / 2) (Set.Icc (0 : ℝ) 1) := by
    simpa using boundedVariationOn_shifted_sawtooth_Icc 0
  have hsaw := (integrableOn_Ico_of_intervalIntegrable
    (hbv.intervalIntegrable (by rw [Set.uIcc_of_le zero_le_one]))).mul_const (∑ i : Fin ν, A i)
  refine hsaw.add (MeasureTheory.integrable_finsetSum _ fun i _ ↦ ?_)
  exact ((integrableOn_indicator_Ico_fract _ _).sub
    (integrableOn_const (hs := by simp))).const_mul _

/-- `literalRatDiscModelFun x A` is integrable on `[0, 1)`. -/
theorem integrableOn_literalRatDiscModelFun_Ico {ν : ℕ} (x : Fin ν → ℚ) (A : Fin ν → ℝ) :
    IntegrableOn (literalRatDiscModelFun x A) (Set.Ico (0 : ℝ) 1) := by
  have hbv : BoundedVariationOn (fun t : ℝ ↦ Int.fract t - 1 / 2) (Set.Icc (0 : ℝ) 1) := by
    simpa using boundedVariationOn_shifted_sawtooth_Icc 0
  have hsaw := (integrableOn_Ico_of_intervalIntegrable
    (hbv.intervalIntegrable (by rw [Set.uIcc_of_le zero_le_one]))).mul_const (∑ i : Fin ν, A i)
  refine hsaw.add (MeasureTheory.integrable_finsetSum _ fun i _ ↦ ?_)
  exact ((integrableOn_indicator_Ico_fract _ _).sub
    (integrableOn_const (hs := by simp))).const_mul _

/-- Every `ratDiscModelFun x A` has zero mean `∫_{[0, 1)} g = 0` when `StrictMono x` and
`0 ≤ x_i < 1`. -/
theorem integral_ratDiscModelFun_Ico {ν : ℕ} {x : Fin ν → ℚ} (hx_mono : StrictMono x)
    (hx_mem : ∀ i, (0 : ℝ) ≤ (x i : ℝ) ∧ (x i : ℝ) < 1) (A : Fin ν → ℝ) :
    ∫ t in Set.Ico (0 : ℝ) 1, ratDiscModelFun x A t = 0 := by
  have hsaw_zero : ∀ a : ℝ, ∫ t in Set.Ico (0 : ℝ) 1, (Int.fract (t - a) - 1 / 2) = 0 := fun a ↦ by
    let g₀ : ℝ → ℝ := fun u ↦ Int.fract u - 1 / 2
    have hg₀_per : Function.Periodic g₀ 1 := fun u ↦ by simp [g₀]
    rw [MeasureTheory.setIntegral_congr_set Ico_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_sub_right g₀ a]
    have hper := hg₀_per.intervalIntegral_add_eq (0 - a) 0
    simp only [zero_add] at hper
    rw [show (1 - a : ℝ) = (0 - a) + 1 by ring, hper,
      intervalIntegral.integral_of_le zero_le_one,
      ← MeasureTheory.setIntegral_congr_set Ico_ae_eq_Ioc]
    have heq : Set.EqOn g₀ (fun u : ℝ ↦ u - 1 / 2) (Set.Ico (0 : ℝ) 1) := fun u hu ↦ by
      dsimp only [g₀]; rw [Int.fract_eq_self.mpr hu]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ico heq,
      MeasureTheory.setIntegral_congr_set Ico_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun w : ℝ ↦ w ^ 2 / 2 - w / 2) (u - 1 / 2) u := fun u _ ↦ by
      have hd := ((hasDerivAt_pow 2 u).div_const 2).sub ((hasDerivAt_id u).div_const 2)
      rw [show ((2 : ℕ) : ℝ) * u ^ (2 - 1) / 2 - 1 / 2 = u - 1 / 2 by norm_num] at hd
      exact hd.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (by ext; simp))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_id.sub continuous_const).intervalIntegrable 0 1)]
    norm_num
  have heq : (fun t ↦ ratDiscModelFun x A t) =
      fun t ↦ ∑ i : Fin ν, A i * (Int.fract (t - (x i : ℝ)) - 1 / 2) :=
    funext (ratDiscModelFun_eq_sawtooth_sum hx_mono hx_mem A)
  rw [heq, MeasureTheory.integral_finsetSum]
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [MeasureTheory.integral_const_mul, hsaw_zero, mul_zero]
  · intro i _
    exact (integrableOn_Ico_of_intervalIntegrable
      ((boundedVariationOn_shifted_sawtooth_Icc (x i : ℝ)).intervalIntegrable
        (by rw [Set.uIcc_of_le zero_le_one]))).const_mul _

end ModelAndAlgebra

/-! ### Smooth-Derivative Regularization and Decomposition Lemma -/

section Decomposition

private lemma lipschitz_exists_tendsto_Ioo {f : ℝ → ℝ} {a b : ℝ} {K : ℝ≥0} (hab : a < b)
    (hlip : LipschitzOnWith K f (Set.Ioo a b)) :
    (∃ R : ℝ, Tendsto f (𝓝[>] a) (𝓝 R)) ∧ (∃ L : ℝ, Tendsto f (𝓝[<] b) (𝓝 L)) := by
  have heq_a : 𝓝[Set.Ioo a b] a = 𝓝[>] a :=
    nhdsWithin_eq_nhdsWithin' (Iio_mem_nhds hab)
      (by ext u; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioi, Set.mem_Iio]; tauto)
  have heq_b : 𝓝[Set.Ioo a b] b = 𝓝[<] b :=
    nhdsWithin_eq_nhdsWithin' (Ioi_mem_nhds hab)
      (by ext u; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Iio, Set.mem_Ioi]; tauto)
  have hcauchy : ∀ c : ℝ, NeBot (𝓝[Set.Ioo a b] c) → Cauchy ((𝓝[Set.Ioo a b] c).map f) := by
    intro c hne
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
    let δ : ℝ := ε / (2 * ((K : ℝ) + 1))
    have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
    refine ⟨f '' (Set.Ioo a b ∩ Metric.ball c δ),
      Filter.image_mem_map (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds c hδ_pos)), ?_⟩
    rintro _ ⟨u, ⟨hu_Ioo, hu_ball⟩, rfl⟩ _ ⟨v, ⟨hv_Ioo, hv_ball⟩, rfl⟩
    have hd_uv : dist u v < 2 * δ := by
      have h1 : dist u c < δ := Metric.mem_ball.mp hu_ball
      have h2 : dist v c < δ := Metric.mem_ball.mp hv_ball
      linarith [dist_triangle_right u v c]
    calc dist (f u) (f v) ≤ (K : ℝ) * dist u v := hlip.dist_le_mul u hu_Ioo v hv_Ioo
      _ ≤ (K : ℝ) * (2 * δ) := mul_le_mul_of_nonneg_left hd_uv.le (NNReal.coe_nonneg K)
      _ < ((K : ℝ) + 1) * (2 * δ) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = ε := by dsimp only [δ]; field_simp [show (K : ℝ) + 1 ≠ 0 by positivity]
  have hne_a : NeBot (𝓝[Set.Ioo a b] a) := by rw [heq_a]; infer_instance
  have hne_b : NeBot (𝓝[Set.Ioo a b] b) := by rw [heq_b]; infer_instance
  obtain ⟨R, hR⟩ := cauchy_map_iff_exists_tendsto.mp (hcauchy a hne_a)
  obtain ⟨L, hL⟩ := cauchy_map_iff_exists_tendsto.mp (hcauchy b hne_b)
  rw [heq_a] at hR; rw [heq_b] at hL
  exact ⟨⟨R, hR⟩, ⟨L, hL⟩⟩

/-- Every observable satisfying `HasRatBreakDecomp f x h` possesses finite left and right limits at
every breakpoint `x_i`, whose difference equals `breakJump f x i`. -/
theorem HasRatBreakDecomp.exists_tendsto_left_right {f : ℝ → ℝ} {ν : ℕ} {x : Fin ν → ℚ}
    {h : ℝ → ℝ} (hf : HasRatBreakDecomp f x h) (i : Fin ν) :
    ∃ L R : ℝ, Tendsto f (𝓝[<] (x i : ℝ)) (𝓝 L) ∧
      Tendsto f (𝓝[>] (x i : ℝ)) (𝓝 R) ∧ breakJump f x i = L - R := by
  obtain ⟨hf_per, hν, hx_mono, hx_mem, hf_diff, hh_bv, hf_deriv, _⟩ := hf
  let B : ℝ := |h 0| + (eVariationOn h (Set.Ico (0 : ℝ) 1)).toReal
  let K : ℝ≥0 := ⟨B, by dsimp only [B]; positivity⟩
  have hh_bound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖h t‖₊ ≤ K := fun t ht ↦ by
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
    have hed := eVariationOn.edist_le h ht ⟨le_rfl, zero_lt_one⟩
    have hd : |h t - h 0| ≤ (eVariationOn h (Set.Ico (0 : ℝ) 1)).toReal := by
      rw [← Real.dist_eq, ← ENNReal.toReal_ofReal dist_nonneg, ← edist_dist]
      exact ENNReal.toReal_mono hh_bv hed
    change |h t| ≤ B; dsimp only [B]
    calc |h t| = |(h t - h 0) + h 0| := by ring_nf
      _ ≤ |h t - h 0| + |h 0| := abs_add_le _ _
      _ ≤ |h 0| + (eVariationOn h (Set.Ico (0 : ℝ) 1)).toReal := by linarith
  have hsub_lip : ∀ {a b : ℝ}, 0 ≤ a → a < b → b ≤ 1 →
      (∀ t ∈ Set.Ioo a b, ∀ j : Fin ν, t ≠ (x j : ℝ)) →
      (∃ R : ℝ, Tendsto f (𝓝[>] a) (𝓝 R)) ∧ (∃ L : ℝ, Tendsto f (𝓝[<] b) (𝓝 L)) := by
    intro a b ha0 hab hb1 hfree
    have hIoo_sub : Set.Ioo a b ⊆ Set.Ico (0 : ℝ) 1 :=
      fun t ht ↦ ⟨ha0.trans ht.1.le, ht.2.trans_le hb1⟩
    exact lipschitz_exists_tendsto_Ioo hab <| Convex.lipschitzOnWith_of_nnNorm_deriv_le
      (fun t ht ↦ hf_diff t (hIoo_sub ht) (hfree t ht))
      (fun t ht ↦ by rw [hf_deriv t (hIoo_sub ht) (hfree t ht)]; exact hh_bound t (hIoo_sub ht))
      (convex_Ioo a b)
  have hright : ∃ R : ℝ, Tendsto f (𝓝[>] (x i : ℝ)) (𝓝 R) := by
    let b : ℝ := if hlt : i.1 + 1 < ν then (x ⟨i.1 + 1, hlt⟩ : ℝ) else 1
    have hab : (x i : ℝ) < b := by
      dsimp only [b]; split_ifs with hlt
      · exact_mod_cast hx_mono (show i < ⟨i.1 + 1, hlt⟩ by change i.1 < i.1 + 1; omega)
      · exact (hx_mem i).2
    have hb1 : b ≤ 1 := by
      dsimp only [b]; split_ifs with hlt
      · exact (hx_mem _).2.le
      · exact le_rfl
    have hfree : ∀ t ∈ Set.Ioo (x i : ℝ) b, ∀ j : Fin ν, t ≠ (x j : ℝ) := fun t ht j ↦ by
      by_cases hji : j ≤ i
      · have hle : (x j : ℝ) ≤ (x i : ℝ) := by exact_mod_cast hx_mono.monotone hji
        linarith [ht.1]
      · have hij : i.1 + 1 ≤ j.1 := by have hlt : i.1 < j.1 := not_le.mp hji; omega
        have hlt : i.1 + 1 < ν := hij.trans_lt j.2
        have hb_eq : b = (x ⟨i.1 + 1, hlt⟩ : ℝ) := dite_eq_left hlt
        have hle : (x ⟨i.1 + 1, hlt⟩ : ℝ) ≤ (x j : ℝ) := by
          exact_mod_cast hx_mono.monotone (show (⟨i.1 + 1, hlt⟩ : Fin ν) ≤ j by exact hij)
        linarith [ht.2, hb_eq]
    exact (hsub_lip (hx_mem i).1 hab hb1 hfree).1
  have hleft : ∃ L : ℝ, Tendsto f (𝓝[<] (x i : ℝ)) (𝓝 L) := by
    by_cases hxi_pos : (0 : ℝ) < (x i : ℝ)
    · let a : ℝ := (ratBreakPrev x i : ℝ)
      have ha0 : 0 ≤ a := (ratBreakPrev_bounds hx_mono hx_mem i).1
      have hab : a < (x i : ℝ) := by
        dsimp only [a]; rw [coe_ratBreakPrev]; split_ifs with h0
        · exact hxi_pos
        · exact_mod_cast hx_mono (show (⟨i.1 - 1, by omega⟩ : Fin ν) < i by
            exact Nat.sub_lt (Nat.pos_of_ne_zero h0) zero_lt_one)
      have hfree : ∀ t ∈ Set.Ioo a (x i : ℝ), ∀ j : Fin ν, t ≠ (x j : ℝ) := fun t ht j ↦ by
        by_cases hij : i ≤ j
        · have hle : (x i : ℝ) ≤ (x j : ℝ) := by exact_mod_cast hx_mono.monotone hij
          linarith [ht.2]
        · have hji : j < i := not_le.mp hij
          have hi_pos : 0 < i.1 := Nat.zero_lt_of_lt hji
          have ha_eq : a = (x ⟨i.1 - 1, by omega⟩ : ℝ) := by
            dsimp only [a]; rw [coe_ratBreakPrev, dite_eq_right hi_pos.ne']
          have hle_fin : j ≤ (⟨i.1 - 1, by omega⟩ : Fin ν) := by
            change j.1 ≤ i.1 - 1; have : j.1 < i.1 := hji; omega
          have hle : (x j : ℝ) ≤ (x ⟨i.1 - 1, by omega⟩ : ℝ) := by
            exact_mod_cast hx_mono.monotone hle_fin
          linarith [ht.1, ha_eq]
      exact (hsub_lip ha0 hab (hx_mem i).2.le hfree).2
    · have hxi_zero : (x i : ℝ) = 0 := le_antisymm (not_lt.mp hxi_pos) (hx_mem i).1
      let i_last : Fin ν := ⟨ν - 1, by omega⟩
      have hfree : ∀ t ∈ Set.Ioo (x i_last : ℝ) 1, ∀ j : Fin ν, t ≠ (x j : ℝ) := fun t ht j ↦ by
        have hle : (x j : ℝ) ≤ (x i_last : ℝ) := by
          exact_mod_cast hx_mono.monotone (show j ≤ i_last by change j.1 ≤ ν - 1; omega)
        linarith [ht.1]
      obtain ⟨L, hL1⟩ := (hsub_lip (hx_mem i_last).1 (hx_mem i_last).2 le_rfl hfree).2
      refine ⟨L, ?_⟩
      rw [hxi_zero]
      have hmap : Tendsto (fun u : ℝ ↦ u + 1) (𝓝[<] (0 : ℝ)) (𝓝[<] (1 : ℝ)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hc : ContinuousAt (fun u : ℝ ↦ u + 1) (0 : ℝ) :=
            continuousAt_id.add continuousAt_const
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        · exact eventually_nhdsWithin_of_forall fun u (hu : u < 0) ↦ by simp [Set.mem_Iio]; linarith
      exact (hL1.comp hmap).congr fun u ↦ hf_per u
  obtain ⟨L, hL⟩ := hleft
  obtain ⟨R, hR⟩ := hright
  exact ⟨L, R, hL, hR, jumpAt_eq_of_tendsto hL hR⟩

/-- At least one breakpoint jump `breakJump f x i` is nonzero under `HasRatBreakDecomp f x h`. -/
theorem HasRatBreakDecomp.exists_breakJump_ne_zero {f : ℝ → ℝ} {ν : ℕ} {x : Fin ν → ℚ}
    {h : ℝ → ℝ} (hf : HasRatBreakDecomp f x h) :
    ∃ i : Fin ν, breakJump f x i ≠ 0 := by
  obtain ⟨_, _, _, _, _, _, _, i, L, R, hL, hR, hne⟩ := hf
  exact ⟨i, by rw [breakJump_def, jumpAt_eq_of_tendsto hL hR]; exact hne⟩

private lemma fract_eq_iff_distInt_sub_eq_zero {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (t : ℝ) :
    Int.fract t = a ↔ Real.distInt (t - a) = 0 := by
  rw [Real.distInt_eq_zero_iff]
  constructor
  · intro h; refine ⟨⌊t⌋, ?_⟩; linarith [Int.fract_add_floor t, h]
  · rintro ⟨m, hm⟩
    have ht : t = a + (m : ℝ) := by linarith
    rw [ht, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨ha0, ha1⟩]

private lemma shifted_sawtooth_hasDerivAt {a t : ℝ} (hne : ∀ m : ℤ, t - a ≠ (m : ℝ)) :
    HasDerivAt (fun y : ℝ ↦ Int.fract (y - a) - 1 / 2) 1 t := by
  let m : ℤ := ⌊t - a⌋
  have hlo : (m : ℝ) < t - a := lt_of_le_of_ne (Int.floor_le (t - a)) (hne m).symm
  have hhi : t - a < (m : ℝ) + 1 := Int.lt_floor_add_one (t - a)
  have hev : (fun y : ℝ ↦ Int.fract (y - a) - 1 / 2) =ᶠ[𝓝 t]
      fun y : ℝ ↦ y - a - (m : ℝ) - 1 / 2 := by
    filter_upwards [Ioo_mem_nhds (by linarith : a + (m : ℝ) < t)
      (by linarith : t < a + (m : ℝ) + 1)] with y hy
    have hfl : ⌊y - a⌋ = m := Int.floor_eq_iff.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
    dsimp only [Int.fract]; rw [hfl]
  have hlin : HasDerivAt (fun y : ℝ ↦ y - a - (m : ℝ) - 1 / 2) 1 t := by
    simpa only [id_eq] using
      (((hasDerivAt_id t).sub_const a).sub_const (m : ℝ)).sub_const (1 / 2 : ℝ)
  exact hlin.congr_of_eventuallyEq hev

private lemma shifted_sawtooth_tendsto_left (a : ℝ) :
    Tendsto (fun y : ℝ ↦ Int.fract (y - a) - 1 / 2) (𝓝[<] a) (𝓝 (1 / 2 : ℝ)) := by
  have hev : (fun y : ℝ ↦ Int.fract (y - a) - 1 / 2) =ᶠ[𝓝[<] a] fun y : ℝ ↦ y - a + 1 / 2 := by
    filter_upwards [Ioo_mem_nhdsLT (by linarith : a - 1 < a)] with y hy
    have hfl : ⌊y - a⌋ = (-1 : ℤ) :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hy.1], by push_cast; linarith [hy.2]⟩
    dsimp only [Int.fract]; rw [hfl]; push_cast; ring
  have hc : ContinuousAt (fun y : ℝ ↦ y - a + 1 / 2) a :=
    (continuousAt_id.sub continuousAt_const).add continuousAt_const
  have ht0 : Tendsto (fun y : ℝ ↦ y - a + 1 / 2) (𝓝[<] a) (𝓝 (1 / 2 : ℝ)) := by
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  exact ht0.congr' hev.symm

private lemma shifted_sawtooth_tendsto_right (a : ℝ) :
    Tendsto (fun y : ℝ ↦ Int.fract (y - a) - 1 / 2) (𝓝[>] a) (𝓝 (-1 / 2 : ℝ)) := by
  have hev : (fun y : ℝ ↦ Int.fract (y - a) - 1 / 2) =ᶠ[𝓝[>] a] fun y : ℝ ↦ y - a - 1 / 2 := by
    filter_upwards [Ioo_mem_nhdsGT (by linarith : a < a + 1)] with y hy
    have hfl : ⌊y - a⌋ = (0 : ℤ) :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hy.1], by push_cast; linarith [hy.2]⟩
    dsimp only [Int.fract]; rw [hfl]; push_cast; ring
  have hc : ContinuousAt (fun y : ℝ ↦ y - a - 1 / 2) a :=
    (continuousAt_id.sub continuousAt_const).sub continuousAt_const
  have ht0 : Tendsto (fun y : ℝ ↦ y - a - 1 / 2) (𝓝[>] a) (𝓝 (-1 / 2 : ℝ)) := by
    have hlim : a - a - (1 / 2 : ℝ) = -1 / 2 := by ring
    rw [← hlim]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  exact ht0.congr' hev.symm

private lemma tendsto_finset_sum_real {ι : Type*} {l : Filter ℝ} (s : Finset ι)
    {F : ι → ℝ → ℝ} {L : ι → ℝ} (hF : ∀ i ∈ s, Tendsto (F i) l (𝓝 (L i))) :
    Tendsto (fun y ↦ ∑ i ∈ s, F i y) l (𝓝 (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simpa [Finset.sum_insert hi] using
      (hF i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

/-- **Continuous BV-derivative regularization**: for `HasRatBreakDecomp f x h`, subtracting
`ratDiscModelFun x (breakJump f x)` removes every rational jump so that the remainder coincides
outside `⋃_i (x_i + ℤ)` with a continuous `1`-periodic function `ψ : ℝ → ℝ` whose derivative on
`[0, 1) \ {x_i}` equals `h - totalBreakJump f x` (of bounded variation on `[0, 1)`). -/
theorem HasRatBreakDecomp.exists_continuous_bv_deriv_decomp {f : ℝ → ℝ} {ν : ℕ} {x : Fin ν → ℚ}
    {h : ℝ → ℝ} (hf : HasRatBreakDecomp f x h) :
    ∃ ψ : ℝ → ℝ,
      Function.Periodic ψ 1 ∧
      Continuous ψ ∧
      (∀ t : ℝ, (∀ i : Fin ν, Int.fract t ≠ (x i : ℝ)) →
        f t = ratDiscModelFun x (breakJump f x) t + ψ t) ∧
      BoundedVariationOn (fun t ↦ h t - totalBreakJump f x) (Set.Ico (0 : ℝ) 1) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) 1 \ (Finset.univ.image (fun i : Fin ν ↦ (x i : ℝ)) : Set ℝ),
        DifferentiableAt ℝ ψ t ∧ deriv ψ t = h t - totalBreakJump f x) := by
  classical
  have hlim := fun i ↦ hf.exists_tendsto_left_right i
  obtain ⟨hf_per, _, hx_mono, hx_mem, hf_diff, hh_bv, hf_deriv, _⟩ := hf
  let A : Fin ν → ℝ := breakJump f x
  let g : ℝ → ℝ := ratDiscModelFun x A
  let φ : ℝ → ℝ := fun t ↦ f t - g t
  have hg_per : Function.Periodic g 1 := ratDiscModelFun_periodic x A
  have hφ_per : Function.Periodic φ 1 := fun t ↦ by dsimp only [φ]; rw [hf_per t, hg_per t]
  have hg_saw : ∀ t : ℝ, g t = ∑ i : Fin ν, A i * (Int.fract (t - (x i : ℝ)) - 1 / 2) :=
    ratDiscModelFun_eq_sawtooth_sum hx_mono hx_mem A
  let ψ : ℝ → ℝ := fun t ↦
    if hmem : ∃ i : Fin ν, Int.fract t = (x i : ℝ) then
      limUnder (𝓝[>] (x hmem.choose : ℝ)) φ
    else φ t
  have hψ_per : Function.Periodic ψ 1 := fun t ↦ by
    dsimp only [ψ]; simp only [Int.fract_add_one]; split_ifs <;> [rfl; exact hφ_per t]
  let U : Set ℝ := {t : ℝ | ∀ i : Fin ν, Int.fract t ≠ (x i : ℝ)}
  have hU_open : IsOpen U := by
    have hcompl : Uᶜ = ⋃ i : Fin ν, {t : ℝ | Real.distInt (t - (x i : ℝ)) = 0} := by
      ext t; simp only [U, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_ne_iff,
        Set.mem_iUnion, fract_eq_iff_distInt_sub_eq_zero (hx_mem _).1 (hx_mem _).2]
    rw [← isClosed_compl_iff, hcompl]
    exact isClosed_iUnion_of_finite fun i ↦
      isClosed_eq (Real.continuous_distInt.comp (continuous_id.sub continuous_const))
        continuous_const
  have hψ_eq_U : ∀ t ∈ U, ψ t = φ t := fun t ht ↦ by
    dsimp only [ψ]; exact dite_eq_right fun ⟨i, hi⟩ ↦ ht i hi
  have hg_hasDeriv_U : ∀ t ∈ U, HasDerivAt g (totalBreakJump f x) t := fun t ht ↦ by
    rw [show g = fun y ↦ ∑ i : Fin ν, A i * (Int.fract (y - (x i : ℝ)) - 1 / 2) from funext hg_saw,
      totalBreakJump_def]
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin ν)),
        HasDerivAt (fun y : ℝ ↦ A i * (Int.fract (y - (x i : ℝ)) - 1 / 2)) (A i * 1) t := by
      intro i _
      refine (shifted_sawtooth_hasDerivAt fun m hm ↦ ?_).const_mul (A i)
      exact ht i ((fract_eq_iff_distInt_sub_eq_zero (hx_mem i).1 (hx_mem i).2 t).mpr
        (Real.distInt_eq_zero_iff.mpr ⟨m, hm⟩))
    simpa only [mul_one] using HasDerivAt.fun_sum hterm
  have hφ_diff_Ico : ∀ t ∈ Set.Ico (0 : ℝ) 1, t ∈ U →
      DifferentiableAt ℝ φ t ∧ deriv φ t = h t - totalBreakJump f x := fun t htIco htU ↦ by
    have hne : ∀ i : Fin ν, t ≠ (x i : ℝ) := fun i heq ↦
      htU i (by rw [Int.fract_eq_self.mpr htIco, heq])
    have hdf : HasDerivAt f (h t) t := by
      rw [← hf_deriv t htIco hne]; exact (hf_diff t htIco hne).hasDerivAt
    have hdφ := hdf.sub (hg_hasDeriv_U t htU)
    exact ⟨hdφ.differentiableAt, hdφ.deriv⟩
  have hψ_cont_U : ∀ t ∈ U, ContinuousAt ψ t := fun t htU ↦ by
    have hev : ψ =ᶠ[𝓝 t] φ :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU_open.mem_nhds htU, fun y hy ↦ hψ_eq_U y hy⟩
    refine ContinuousAt.congr ?_ hev.symm
    have hfr_mem : Int.fract t ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
    have hfr_U : Int.fract t ∈ U := fun i hi ↦ by rw [Int.fract_fract] at hi; exact htU i hi
    have hc0 : ContinuousAt φ ((fun y : ℝ ↦ y - (⌊t⌋ : ℝ)) t) := by
      simpa only [Int.fract] using (hφ_diff_Ico (Int.fract t) hfr_mem hfr_U).1.continuousAt
    have hcomp : ContinuousAt (φ ∘ fun y : ℝ ↦ y - (⌊t⌋ : ℝ)) t :=
      ContinuousAt.comp hc0 (continuousAt_id.sub continuousAt_const)
    have hshift : φ = φ ∘ fun y : ℝ ↦ y - (⌊t⌋ : ℝ) := funext fun y ↦ by
      have hp := hφ_per.int_mul (-⌊t⌋) y
      rw [Int.cast_neg, mul_one, ← sub_eq_add_neg] at hp; exact hp.symm
    rwa [hshift]
  have hφ_punct_break : ∀ i : Fin ν,
      Tendsto φ (𝓝[≠] (x i : ℝ)) (𝓝 (limUnder (𝓝[>] (x i : ℝ)) φ)) := fun i ↦ by
    obtain ⟨L, R, hL, hR, hjump⟩ := hlim i
    have hne_other : ∀ j : Fin ν, j ≠ i → ∀ m : ℤ, (x i : ℝ) - (x j : ℝ) ≠ (m : ℝ) :=
      fun j hji m hm ↦ by
        have hfr := (fract_eq_iff_distInt_sub_eq_zero (hx_mem j).1 (hx_mem j).2 (x i : ℝ)).mpr
          (Real.distInt_eq_zero_iff.mpr ⟨m, hm⟩)
        rw [Int.fract_eq_self.mpr (hx_mem i)] at hfr
        exact hji (hx_mono.injective (by exact_mod_cast hfr.symm))
    have hg_right : Tendsto g (𝓝[>] (x i : ℝ)) (𝓝 (g (x i : ℝ))) := by
      have hfun : g = fun y ↦ ∑ j : Fin ν, A j * (Int.fract (y - (x j : ℝ)) - 1 / 2) :=
        funext hg_saw
      rw [hfun]
      refine tendsto_finset_sum_real Finset.univ fun j _ ↦ ?_
      by_cases hji : j = i
      · subst hji
        have hs0 : Int.fract ((x j : ℝ) - (x j : ℝ)) - 1 / 2 = -1 / 2 := by
          rw [sub_self, Int.fract_zero]; ring
        rw [hs0]; exact (shifted_sawtooth_tendsto_right (x j : ℝ)).const_mul (A j)
      · exact ((shifted_sawtooth_hasDerivAt (hne_other j hji)).continuousAt.const_mul
          (A j)).tendsto.mono_left nhdsWithin_le_nhds
    have hg_left : Tendsto g (𝓝[<] (x i : ℝ)) (𝓝 (g (x i : ℝ) + A i)) := by
      have hval : g (x i : ℝ) + A i =
          ∑ j : Fin ν, A j *
            (if j = i then (1 / 2 : ℝ) else Int.fract ((x i : ℝ) - (x j : ℝ)) - 1 / 2) := by
        rw [hg_saw (x i : ℝ)]
        have hpt : ∀ j : Fin ν,
            A j * (if j = i then (1 / 2 : ℝ) else Int.fract ((x i : ℝ) - (x j : ℝ)) - 1 / 2) =
              A j * (Int.fract ((x i : ℝ) - (x j : ℝ)) - 1 / 2) +
                if j = i then A j else 0 := fun j ↦ by
          by_cases hji : j = i
          · subst hji; rw [ite_eq_left rfl, ite_eq_left rfl, sub_self, Int.fract_zero]; ring
          · rw [ite_eq_right hji, ite_eq_right hji, add_zero]
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i]
        rw [ite_eq_left (Finset.mem_univ i)]
      rw [hval, show g = fun y ↦ ∑ j : Fin ν, A j * (Int.fract (y - (x j : ℝ)) - 1 / 2)
        from funext hg_saw]
      refine tendsto_finset_sum_real Finset.univ fun j _ ↦ ?_
      by_cases hji : j = i
      · subst hji; rw [ite_eq_left rfl]
        exact (shifted_sawtooth_tendsto_left (x j : ℝ)).const_mul (A j)
      · rw [ite_eq_right hji]
        exact ((shifted_sawtooth_hasDerivAt (hne_other j hji)).continuousAt.const_mul
          (A j)).tendsto.mono_left nhdsWithin_le_nhds
    have hφR : Tendsto φ (𝓝[>] (x i : ℝ)) (𝓝 (R - g (x i : ℝ))) := hR.sub hg_right
    have hφL : Tendsto φ (𝓝[<] (x i : ℝ)) (𝓝 (R - g (x i : ℝ))) := by
      rw [show R - g (x i : ℝ) = L - (g (x i : ℝ) + A i) by dsimp only [A]; linarith [hjump]]
      exact hL.sub hg_left
    rw [hφR.limUnder_eq, ← Iio_union_Ioi, nhdsWithin_union, tendsto_sup]
    exact ⟨hφL, hφR⟩
  have hψ_cont_break : ∀ i : Fin ν, ContinuousAt ψ (x i : ℝ) := fun i ↦ by
    rw [continuousAt_iff_punctured_nhds]
    have hψ_val : ψ (x i : ℝ) = limUnder (𝓝[>] (x i : ℝ)) φ := by
      dsimp only [ψ]
      have hex : ∃ j : Fin ν, Int.fract (x i : ℝ) = (x j : ℝ) :=
        ⟨i, Int.fract_eq_self.mpr (hx_mem i)⟩
      rw [dite_eq_left hex]
      have hspec : (x i : ℝ) = (x hex.choose : ℝ) :=
        (Int.fract_eq_self.mpr (hx_mem i)).symm.trans hex.choose_spec
      have hchoose : hex.choose = i := hx_mono.injective (by exact_mod_cast hspec.symm)
      rw [hchoose]
    rw [hψ_val]
    let W : Set ℝ := (⋃ j : {k : Fin ν // k ≠ i},
        {t : ℝ | Real.distInt (t - (x j.1 : ℝ)) = 0})ᶜ ∩
      Set.Ioo ((x i : ℝ) - 1) ((x i : ℝ) + 1)
    have hW_open : IsOpen W := IsOpen.inter (isOpen_compl_iff.mpr <|
      isClosed_iUnion_of_finite fun j ↦
        isClosed_eq (Real.continuous_distInt.comp (continuous_id.sub continuous_const))
          continuous_const) isOpen_Ioo
    have hxi_W : (x i : ℝ) ∈ W := by
      refine ⟨?_, by linarith, by linarith⟩
      rw [Set.mem_compl_iff, Set.mem_iUnion]
      rintro ⟨⟨j, hji⟩, hd0⟩
      have hfr := (fract_eq_iff_distInt_sub_eq_zero (hx_mem j).1 (hx_mem j).2 (x i : ℝ)).mpr hd0
      rw [Int.fract_eq_self.mpr (hx_mem i)] at hfr
      exact hji (hx_mono.injective (by exact_mod_cast hfr.symm))
    have hev : ψ =ᶠ[𝓝[≠] (x i : ℝ)] φ := by
      filter_upwards [sdiff_mem_nhdsWithin_compl (hW_open.mem_nhds hxi_W) {(x i : ℝ)}] with y
        ⟨⟨hy_other, hy_Ioo⟩, hy_ne⟩
      refine hψ_eq_U y fun j hj_fr ↦ ?_
      have hd0 := (fract_eq_iff_distInt_sub_eq_zero (hx_mem j).1 (hx_mem j).2 y).mp hj_fr
      by_cases hji : j = i
      · subst hji
        obtain ⟨m, hm⟩ := Real.distInt_eq_zero_iff.mp hd0
        have hm0 : m = 0 := by
          have h1 : (-1 : ℤ) < m := by exact_mod_cast (by linarith [hy_Ioo.1, hm] : (-1 : ℝ) < m)
          have h2 : m < (1 : ℤ) := by exact_mod_cast (by linarith [hy_Ioo.2, hm] : (m : ℝ) < 1)
          omega
        rw [hm0, Int.cast_zero] at hm
        exact hy_ne (Set.mem_singleton_iff.mpr (by linarith))
      · exact hy_other (Set.mem_iUnion.mpr ⟨⟨j, hji⟩, hd0⟩)
    exact (hφ_punct_break i).congr' hev.symm
  have hψ_cont : Continuous ψ := by
    rw [continuous_iff_continuousAt]; intro t
    by_cases htU : t ∈ U
    · exact hψ_cont_U t htU
    · simp only [U, Set.mem_ofPred_eq, not_forall, not_ne_iff] at htU
      obtain ⟨i, hi⟩ := htU
      have hshift : ψ = fun y ↦ ψ (y - (⌊t⌋ : ℝ)) := funext fun y ↦ by
        have hp := hψ_per.int_mul (-⌊t⌋) y
        rw [Int.cast_neg, mul_one, ← sub_eq_add_neg] at hp; exact hp.symm
      have hxi : t - (⌊t⌋ : ℝ) = (x i : ℝ) := by linarith [Int.fract_add_floor t, hi]
      have hc_at : ContinuousAt ψ ((fun y : ℝ ↦ y - (⌊t⌋ : ℝ)) t) := by
        dsimp only; rw [hxi]; exact hψ_cont_break i
      have hcomp : ContinuousAt (ψ ∘ fun y : ℝ ↦ y - (⌊t⌋ : ℝ)) t :=
        ContinuousAt.comp hc_at (continuousAt_id.sub continuousAt_const)
      rwa [hshift]
  have hbv_sub : BoundedVariationOn (fun t ↦ h t - totalBreakJump f x) (Set.Ico (0 : ℝ) 1) := by
    have heq : eVariationOn (fun t ↦ h t - totalBreakJump f x) (Set.Ico (0 : ℝ) 1) =
        eVariationOn h (Set.Ico (0 : ℝ) 1) := by
      refine iSup_congr fun p ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]; congr 2; ring
    rwa [BoundedVariationOn, heq]
  refine ⟨ψ, hψ_per, hψ_cont, fun t ht ↦ ?_, hbv_sub, fun t ht ↦ ?_⟩
  · rw [hψ_eq_U t ht]; dsimp only [φ]; ring
  · have htU : t ∈ U := fun i hi ↦ by
      rw [Int.fract_eq_self.mpr ht.1] at hi
      exact ht.2 (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩))
    have hev : ψ =ᶠ[𝓝 t] φ :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU_open.mem_nhds htU, fun y hy ↦ hψ_eq_U y hy⟩
    obtain ⟨hd, hder⟩ := hφ_diff_Ico t ht.1 htU
    exact ⟨hd.congr_of_eventuallyEq hev, (Filter.EventuallyEq.deriv_eq hev).trans hder⟩

/-- Every observable satisfying `HasRatBreakDecomp f x h` has bounded variation on `[0, 1]`. -/
theorem HasRatBreakDecomp.boundedVariationOn_Icc {f : ℝ → ℝ} {ν : ℕ} {x : Fin ν → ℚ}
    {h : ℝ → ℝ} (hf : HasRatBreakDecomp f x h) :
    BoundedVariationOn f (Set.Icc (0 : ℝ) 1) := by
  classical
  obtain ⟨ψ, _, hψ_cont, hdecomp, hbv_sub, hψ_deriv⟩ := hf.exists_continuous_bv_deriv_decomp
  obtain ⟨_, _, hx_mono, hx_mem, _, _, _, _⟩ := hf
  let h₁ : ℝ → ℝ := fun t ↦ h (Int.fract t) - totalBreakJump f x
  have hh₁_per : Function.Periodic h₁ 1 := fun t ↦ by dsimp only [h₁]; rw [Int.fract_add_one]
  have hh₁_eq : Set.EqOn h₁ (fun t ↦ h t - totalBreakJump f x) (Set.Ico (0 : ℝ) 1) := fun t ht ↦ by
    dsimp only [h₁]; rw [Int.fract_eq_self.mpr ht]
  have hh₁_bv_Icc : BoundedVariationOn h₁ (Set.Icc (0 : ℝ) 1) :=
    (boundedVariationOn_Icc_iff_Ico_of_periodic hh₁_per).mpr
      (by rwa [BoundedVariationOn, eVariationOn.congr hh₁_eq])
  let B : ℝ := |h₁ 0| + (eVariationOn h₁ (Set.Icc (0 : ℝ) 1)).toReal
  let KB : ℝ≥0 := ⟨B, by dsimp only [B]; positivity⟩
  have hh₁_bdd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖h₁ t‖ ≤ B := fun t ht ↦ by
    rw [Real.norm_eq_abs]; dsimp only [B]
    have hed := eVariationOn.edist_le h₁ ht ⟨le_rfl, zero_le_one⟩
    have hd : |h₁ t - h₁ 0| ≤ (eVariationOn h₁ (Set.Icc (0 : ℝ) 1)).toReal := by
      rw [← Real.dist_eq, ← ENNReal.toReal_ofReal dist_nonneg, ← edist_dist]
      exact ENNReal.toReal_mono hh₁_bv_Icc hed
    calc |h₁ t| = |(h₁ t - h₁ 0) + h₁ 0| := by ring_nf
      _ ≤ |h₁ t - h₁ 0| + |h₁ 0| := abs_add_le _ _
      _ ≤ |h₁ 0| + (eVariationOn h₁ (Set.Icc (0 : ℝ) 1)).toReal := by linarith
  let S : Finset ℝ := Finset.univ.image (fun i : Fin ν ↦ (x i : ℝ))
  have hψ_lip : LipschitzOnWith KB ψ (Set.Icc (0 : ℝ) 1) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro u hu v hv
    wlog huv : u ≤ v generalizing u v
    · rw [dist_comm, dist_comm u v]; exact this v hv u hu (le_of_not_ge huv)
    have hftc := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le ψ h₁ huv
      S.countable_toSet hψ_cont.continuousOn
      (fun t ht ↦ by
        have ht_Ico : t ∈ Set.Ico (0 : ℝ) 1 \ (S : Set ℝ) :=
          ⟨⟨hu.1.trans ht.1.1.le, ht.1.2.trans_le hv.2⟩, ht.2⟩
        obtain ⟨hd, hdeq⟩ := hψ_deriv t ht_Ico
        have h1t : h₁ t = h t - totalBreakJump f x := hh₁_eq ht_Ico.1
        rw [h1t, ← hdeq]; exact hd.hasDerivAt)
      (hh₁_bv_Icc.intervalIntegrable (by
        rw [Set.uIcc_of_le huv]; exact Set.Icc_subset_Icc hu.1 hv.2))
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr huv),
      show (KB : ℝ) = B from rfl, abs_sub_comm, ← hftc, intervalIntegral.integral_of_le huv,
      ← MeasureTheory.setIntegral_congr_set Ico_ae_eq_Ioc]
    calc |∫ t in Set.Ico u v, h₁ t|
        = ‖∫ t in Set.Ico u v, h₁ t‖ := (Real.norm_eq_abs _).symm
      _ ≤ B * volume.real (Set.Ico u v) :=
          MeasureTheory.norm_setIntegral_le_of_norm_le_const (s := Set.Ico u v) (by simp)
            fun t (ht : t ∈ Set.Ico u v) ↦ hh₁_bdd t ⟨hu.1.trans ht.1, ht.2.le.trans hv.2⟩
      _ = B * (v - u) := by rw [Real.volume_real_Ico, max_eq_left (sub_nonneg.mpr huv)]
  have hψ_bv : BoundedVariationOn ψ (Set.Icc (0 : ℝ) 1) :=
    hψ_lip.comp_boundedVariationOn (mapsTo_id _)
      ((monotoneOn_id (s := Set.Icc (0 : ℝ) 1)).boundedVariationOn (C := 1) fun t ht ↦ by
        rw [abs_of_nonneg ht.1]; exact ht.2)
  let g_base : ℝ → ℝ := fun t ↦ ratDiscModelFun x (breakJump f x) t + ψ t
  have hbase_bv : BoundedVariationOn g_base (Set.Icc (0 : ℝ) 1) :=
    (boundedVariationOn_ratDiscModelFun_Icc hx_mono hx_mem (breakJump f x)).add hψ_bv
  let T : Finset ℝ := insert 1 (Finset.univ.image (fun i : Fin ν ↦ (x i : ℝ)))
  have hdiff_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ T → (f t - g_base t) = 0 := fun t ht hnot ↦ by
    have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun h1 ↦ hnot (by simp [T, h1])
    have hne : ∀ i : Fin ν, Int.fract t ≠ (x i : ℝ) := fun i hi ↦ by
      rw [Int.fract_eq_self.mpr ⟨ht.1, ht1⟩] at hi
      exact hnot (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩))
    dsimp only [g_base]; linarith [hdecomp t hne]
  have hfin_bv : BoundedVariationOn (fun t ↦ f t - g_base t) (Set.Icc (0 : ℝ) 1) := by
    have heq : Set.EqOn (fun t ↦ f t - g_base t)
        (fun t ↦ ∑ z ∈ T, ({z} : Set ℝ).indicator (fun u ↦ f u - g_base u) t)
        (Set.Icc (0 : ℝ) 1) := fun t ht ↦ by
      dsimp only
      by_cases htT : t ∈ T
      · rw [Finset.sum_eq_single t]
        · simp
        · intro z _ hzt; exact Set.indicator_of_notMem (by simp [Ne.symm hzt]) _
        · intro hmem; exact absurd htT hmem
      · rw [hdiff_zero t ht htT]
        exact (Finset.sum_eq_zero fun z hz ↦
          Set.indicator_of_notMem (by simp [show t ≠ z from fun h ↦ htT (h ▸ hz)]) _).symm
    rw [BoundedVariationOn, eVariationOn.congr heq]
    refine boundedVariationOn_sum_fin T fun z _ ↦ ?_
    let c : ℝ := f z - g_base z
    have hpt : ({z} : Set ℝ).indicator (fun w ↦ f w - g_base w) =
        fun u ↦ c * ((Set.Ici z).indicator (fun _ ↦ (1 : ℝ)) u -
          (Set.Ioi z).indicator (fun _ ↦ (1 : ℝ)) u) := by
      ext u; by_cases huz : u = z
      · subst huz; simp [c]
      · rcases lt_or_gt_of_ne huz with hlt | hgt
        · simp [huz, not_le.mpr hlt, hlt.not_gt]
        · simp [huz, hgt.le, hgt]
    rw [hpt]
    have hm1 : BoundedVariationOn ((Set.Ici z).indicator (fun _ ↦ (1 : ℝ))) (Set.Icc (0 : ℝ) 1) :=
      MonotoneOn.boundedVariationOn (C := 1) (fun u _ v _ huv ↦ by
        by_cases hu : z ≤ u
        · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hu),
            Set.indicator_of_mem (Set.mem_Ici.mpr (hu.trans huv))]
        · by_cases hv : z ≤ v
          · rw [Set.indicator_of_notMem hu, Set.indicator_of_mem hv]; exact zero_le_one
          · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hv]) fun u _ ↦ by
        by_cases hu : z ≤ u <;> [rw [Set.indicator_of_mem hu]; rw [Set.indicator_of_notMem hu]] <;>
          norm_num
    have hm2 : BoundedVariationOn ((Set.Ioi z).indicator (fun _ ↦ (1 : ℝ))) (Set.Icc (0 : ℝ) 1) :=
      MonotoneOn.boundedVariationOn (C := 1) (fun u _ v _ huv ↦ by
        by_cases hu : z < u
        · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hu),
            Set.indicator_of_mem (Set.mem_Ioi.mpr (hu.trans_le huv))]
        · by_cases hv : z < v
          · rw [Set.indicator_of_notMem hu, Set.indicator_of_mem hv]; exact zero_le_one
          · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hv]) fun u _ ↦ by
        by_cases hu : z < u <;> [rw [Set.indicator_of_mem hu]; rw [Set.indicator_of_notMem hu]] <;>
          norm_num
    exact boundedVariationOn_const_mul (hm1.sub hm2) c
  have hf_eq : f = g_base + (fun t ↦ f t - g_base t) := by ext t; simp
  rw [hf_eq]; exact hbase_bv.add hfin_bv

/-- Every observable satisfying `HasRatBreakDecomp f x h` has bounded variation on `[0, 1)`. -/
theorem HasRatBreakDecomp.boundedVariationOn_Ico {f : ℝ → ℝ} {ν : ℕ} {x : Fin ν → ℚ}
    {h : ℝ → ℝ} (hf : HasRatBreakDecomp f x h) : BoundedVariationOn f (Set.Ico (0 : ℝ) 1) :=
  hf.boundedVariationOn_Icc.mono Set.Ico_subset_Icc_self

/-- Every observable satisfying `HasRatBreakDecomp f x h` is integrable on `[0, 1)`. -/
theorem HasRatBreakDecomp.integrableOn_Ico {f : ℝ → ℝ} {ν : ℕ} {x : Fin ν → ℚ}
    {h : ℝ → ℝ} (hf : HasRatBreakDecomp f x h) : IntegrableOn f (Set.Ico (0 : ℝ) 1) :=
  integrableOn_Ico_of_intervalIntegrable
    (hf.boundedVariationOn_Icc.intervalIntegrable (by rw [Set.uIcc_of_le zero_le_one]))

/-- Every `IsPiecewiseSmoothRatDisc` observable has bounded variation on `[0, 1]`. -/
theorem IsPiecewiseSmoothRatDisc.boundedVariationOn_Icc {f : ℝ → ℝ}
    (hf : IsPiecewiseSmoothRatDisc f) : BoundedVariationOn f (Set.Icc (0 : ℝ) 1) :=
  let ⟨_, _, _, hdecomp⟩ := hf; hdecomp.boundedVariationOn_Icc

/-- Every `IsPiecewiseSmoothRatDisc` observable has bounded variation on `[0, 1)`. -/
theorem IsPiecewiseSmoothRatDisc.boundedVariationOn_Ico {f : ℝ → ℝ}
    (hf : IsPiecewiseSmoothRatDisc f) : BoundedVariationOn f (Set.Ico (0 : ℝ) 1) :=
  hf.boundedVariationOn_Icc.mono Set.Ico_subset_Icc_self

/-- Every `IsPiecewiseSmoothRatDisc` observable is integrable on `[0, 1)`. -/
theorem IsPiecewiseSmoothRatDisc.integrableOn_Ico {f : ℝ → ℝ}
    (hf : IsPiecewiseSmoothRatDisc f) : IntegrableOn f (Set.Ico (0 : ℝ) 1) :=
  let ⟨_, _, _, hdecomp⟩ := hf; hdecomp.integrableOn_Ico

/-- Exact orbit decomposition `S_N(f, α, q) = S_N(ratDiscModelFun, α, q) + S_N(ψ, α, q)` along any
irrational rotation `α` and rational phase `q : ℚ`. -/
theorem HasRatBreakDecomp.periodicBirkhoffSum_eq_add_regularized {f : ℝ → ℝ} {ν : ℕ}
    {x : Fin ν → ℚ} {h ψ : ℝ → ℝ} (_hf : HasRatBreakDecomp f x h) (hψ_cont : Continuous ψ)
    (hdecomp : ∀ t : ℝ, (∀ i : Fin ν, Int.fract t ≠ (x i : ℝ)) →
      f t = ratDiscModelFun x (breakJump f x) t + ψ t)
    {α : ℝ} (hα : Irrational α) (q : ℚ) (N : ℕ) :
    periodicBirkhoffSum f α (q : ℝ) N =
      periodicBirkhoffSum (ratDiscModelFun x (breakJump f x)) α (q : ℝ) N +
        periodicBirkhoffSum ψ α (q : ℝ) N := by
  let g := ratDiscModelFun x (breakJump f x)
  have hg_int := integrableOn_ratDiscModelFun_Ico x (breakJump f x)
  have hψ_int := integrableOn_Ico_of_intervalIntegrable (hψ_cont.intervalIntegrable 0 1)
  rw [← periodicBirkhoffSum_add_fun hg_int hψ_int α (q : ℝ) N]
  refine periodicBirkhoffSum_congr_orbit (fun n hn ↦ ?_) ?_
  · have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hirr : Irrational (Int.fract ((n : ℝ) * α + (q : ℝ))) := by
      have hm : Irrational (((n : ℚ) : ℝ) * α) :=
        hα.ratCast_mul (by exact_mod_cast (by omega : n ≠ 0))
      have hm' : Irrational ((n : ℝ) * α) := by simpa using hm
      have hs : Irrational ((n : ℝ) * α + (q : ℝ)) := hm'.add_ratCast q
      rw [Int.fract]; exact hs.sub_intCast _
    exact hdecomp _ fun i heq ↦ hirr ⟨x i, heq.symm⟩
  · let S : Finset ℝ := Finset.univ.image (fun i : Fin ν ↦ (x i : ℝ))
    have hS_null : (S : Set ℝ)ᶜ ∈ ae (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
      rw [compl_mem_ae_iff, Measure.restrict_apply S.measurableSet]
      exact measure_mono_null Set.inter_subset_left (S.countable_toSet.measure_zero volume)
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico, hS_null] with t htIco htS
    exact hdecomp t fun i hi ↦ by
      rw [Int.fract_eq_self.mpr htIco] at hi
      exact htS (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi.symm⟩))

/-- **Quantitative step–sawtooth decomposition** (Diophantine form): for `HasRatBreakDecomp f x h`
and irrational `α` with convergent Diophantine series `∑_{m=1}^∞ 1 / (m^2 * ‖m α‖)`,
`S_N(f, α, q) - S_N(ratDiscModelFun x (breakJump f x), α, q)` is uniformly bounded across all
`q : ℚ` and `N : ℕ`. -/
theorem exists_abs_periodicBirkhoffSum_sub_ratDiscModel_le_of_summable {f : ℝ → ℝ} {ν : ℕ}
    {x : Fin ν → ℚ} {h : ℝ → ℝ} (hf : HasRatBreakDecomp f x h) {α : ℝ} (hα : Irrational α)
    (hsum : Summable fun m : ℕ ↦
      1 / (((m + 1 : ℕ) : ℝ) ^ 2 * Real.distInt (((m + 1 : ℕ) : ℝ) * α))) :
    ∃ C > 0, ∀ (q : ℚ) (N : ℕ),
      |periodicBirkhoffSum f α (q : ℝ) N -
          periodicBirkhoffSum (ratDiscModelFun x (breakJump f x)) α (q : ℝ) N| ≤ C := by
  obtain ⟨ψ, hψ_per, hψ_cont, hdecomp, hbv_sub, hψ_deriv⟩ := hf.exists_continuous_bv_deriv_decomp
  refine ⟨max 1 (((eVariationOn (fun t ↦ h t - totalBreakJump f x) (Set.Ico (0 : ℝ) 1)).toReal /
      (4 * Real.pi)) * ∑' m : ℕ, 1 / (((m + 1 : ℕ) : ℝ) ^ 2 *
        Real.distInt (((m + 1 : ℕ) : ℝ) * α))),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun q N ↦ ?_⟩
  rw [hf.periodicBirkhoffSum_eq_add_regularized hψ_cont hdecomp hα q N, add_sub_cancel_left]
  exact (abs_periodicBirkhoffSum_le_of_bv_deriv_Ico hψ_per hψ_cont hbv_sub hψ_deriv hα hsum N
    (q : ℝ)).trans (le_max_right _ _)

/-- **Almost-everywhere step–sawtooth decomposition on `[0, 1)`**: for any `f` satisfying
`HasRatBreakDecomp f x h`, for Lebesgue-almost every `α ∈ [0, 1)` there exists `C > 0` such that
`|S_N(f, α, q) - S_N(ratDiscModelFun x (breakJump f x), α, q)| ≤ C` for all `q : ℚ` and all
`N : ℕ`. -/
theorem exists_abs_periodicBirkhoffSum_sub_ratDiscModel_le_ae {f : ℝ → ℝ} {ν : ℕ}
    {x : Fin ν → ℚ} {h : ℝ → ℝ} (hf : HasRatBreakDecomp f x h) :
    ∀ᵐ α ∂volume.restrict (Set.Ico (0 : ℝ) 1),
      ∃ C > 0, ∀ (q : ℚ) (N : ℕ),
        |periodicBirkhoffSum f α (q : ℝ) N -
            periodicBirkhoffSum (ratDiscModelFun x (breakJump f x)) α (q : ℝ) N| ≤ C := by
  obtain ⟨ψ, hψ_per, hψ_cont, hdecomp, hbv_sub, hψ_deriv⟩ := hf.exists_continuous_bv_deriv_decomp
  have hirr_ae : ∀ᵐ α : ℝ, Irrational α := by
    rw [ae_iff]
    have hset : {a : ℝ | ¬ Irrational a} = Set.range ((↑) : ℚ → ℝ) := by ext a; simp [Irrational]
    rw [hset]; exact (Set.countable_range _).measure_zero volume
  filter_upwards [ae_restrict_of_ae hirr_ae,
    ae_restrict_Ico_exists_abs_periodicBirkhoffSum_le_of_bv_deriv_Ico hψ_per hψ_cont hbv_sub
      hψ_deriv] with α hα ⟨C, hC_pos, hC⟩
  refine ⟨C, hC_pos, fun q N ↦ ?_⟩
  rw [hf.periodicBirkhoffSum_eq_add_regularized hψ_cont hdecomp hα q N, add_sub_cancel_left]
  exact hC N (q : ℝ)

/-- **Almost-everywhere step–sawtooth decomposition on `ℝ`**: almost-everywhere form on
`(ℝ, volume)`. -/
theorem exists_abs_periodicBirkhoffSum_sub_ratDiscModel_le_ae_volume {f : ℝ → ℝ} {ν : ℕ}
    {x : Fin ν → ℚ} {h : ℝ → ℝ} (hf : HasRatBreakDecomp f x h) :
    ∀ᵐ α : ℝ,
      ∃ C > 0, ∀ (q : ℚ) (N : ℕ),
        |periodicBirkhoffSum f α (q : ℝ) N -
            periodicBirkhoffSum (ratDiscModelFun x (breakJump f x)) α (q : ℝ) N| ≤ C := by
  obtain ⟨ψ, hψ_per, hψ_cont, hdecomp, hbv_sub, hψ_deriv⟩ := hf.exists_continuous_bv_deriv_decomp
  have hirr_ae : ∀ᵐ α : ℝ, Irrational α := by
    rw [ae_iff]
    have hset : {a : ℝ | ¬ Irrational a} = Set.range ((↑) : ℚ → ℝ) := by ext a; simp [Irrational]
    rw [hset]; exact (Set.countable_range _).measure_zero volume
  filter_upwards [hirr_ae,
    ae_volume_exists_abs_periodicBirkhoffSum_le_of_bv_deriv_Ico hψ_per hψ_cont hbv_sub hψ_deriv]
    with α hα ⟨C, hC_pos, hC⟩
  refine ⟨C, hC_pos, fun q N ↦ ?_⟩
  rw [hf.periodicBirkhoffSum_eq_add_regularized hψ_cont hdecomp hα q N, add_sub_cancel_left]
  exact hC N (q : ℝ)

/-- **Step–sawtooth decomposition for `IsPiecewiseSmoothRatDisc`**: every piecewise smooth
observable with rational discontinuities admits rational breakpoints `x` and a bounded-variation
derivative extension `h` such that `S_N(f, α, q)` and `S_N(ratDiscModelFun x (breakJump f x), α, q)`
differ by `O_α(1)` uniformly across all `q : ℚ` and `N : ℕ` for almost every `α ∈ [0, 1)`. -/
theorem IsPiecewiseSmoothRatDisc.exists_abs_periodicBirkhoffSum_sub_ratDiscModel_le_ae
    {f : ℝ → ℝ} (hf : IsPiecewiseSmoothRatDisc f) :
    ∃ (ν : ℕ) (x : Fin ν → ℚ) (h : ℝ → ℝ),
      HasRatBreakDecomp f x h ∧
      ∀ᵐ α ∂volume.restrict (Set.Ico (0 : ℝ) 1),
        ∃ C > 0, ∀ (q : ℚ) (N : ℕ),
          |periodicBirkhoffSum f α (q : ℝ) N -
              periodicBirkhoffSum (ratDiscModelFun x (breakJump f x)) α (q : ℝ) N| ≤ C := by
  obtain ⟨ν, x, h, hdecomp⟩ := hf
  exact ⟨ν, x, h, hdecomp,
    Papers.arxiv_2303_15992.exists_abs_periodicBirkhoffSum_sub_ratDiscModel_le_ae hdecomp⟩

end Decomposition

/-! ### Rational Translation Closure and Exact Jump-Moment Shift Formula -/

section Translation

/-- Sorted rational breakpoints `x'_k = {x_{σ(k)} - y}` after shifting `f` to `t ↦ f (t + y)`. -/
noncomputable def shiftedRatBreaks {ν : ℕ} (x : Fin ν → ℚ) (y : ℚ) : Fin ν → ℚ :=
  let raw : Fin ν → ℚ := fun i ↦ Int.fract (x i - y)
  raw ∘ Tuple.sort raw

/-- Unfolding identity for `shiftedRatBreaks`. -/
lemma shiftedRatBreaks_def {ν : ℕ} (x : Fin ν → ℚ) (y : ℚ) :
    shiftedRatBreaks x y =
      (fun i : Fin ν ↦ Int.fract (x i - y)) ∘
        Tuple.sort (fun i : Fin ν ↦ Int.fract (x i - y)) := rfl

private lemma ratCast_fract_eq (q : ℚ) : ((Int.fract q : ℚ) : ℝ) = Int.fract (q : ℝ) := by
  rw [Int.fract, Int.fract, Rat.cast_sub, Rat.cast_intCast, Rat.floor_cast]

private lemma shiftedRatBreaks_raw_injective {ν : ℕ} {x : Fin ν → ℚ} (hx_mono : StrictMono x)
    (hx_mem : ∀ i, (0 : ℝ) ≤ (x i : ℝ) ∧ (x i : ℝ) < 1) (y : ℚ) :
    Function.Injective (fun i : Fin ν ↦ Int.fract (x i - y)) := by
  intro i j hij
  have hreal : Int.fract ((x i : ℝ) - (y : ℝ)) = Int.fract ((x j : ℝ) - (y : ℝ)) := by
    have h := congrArg (fun r : ℚ ↦ (r : ℝ)) hij
    simpa only [ratCast_fract_eq, Rat.cast_sub] using h
  have hdiff : ∃ m : ℤ, (x i : ℝ) - (x j : ℝ) = (m : ℝ) := by
    refine ⟨⌊(x i : ℝ) - (y : ℝ)⌋ - ⌊(x j : ℝ) - (y : ℝ)⌋, ?_⟩
    push_cast
    linarith [Int.fract_add_floor ((x i : ℝ) - (y : ℝ)),
      Int.fract_add_floor ((x j : ℝ) - (y : ℝ)), hreal]
  obtain ⟨m, hm⟩ := hdiff
  have hm0 : m = 0 := by
    have h1 : (-1 : ℤ) < m := by exact_mod_cast (by linarith [(hx_mem i).1, (hx_mem j).2] :
      (-1 : ℝ) < m)
    have h2 : m < (1 : ℤ) := by exact_mod_cast (by linarith [(hx_mem i).2, (hx_mem j).1] :
      (m : ℝ) < 1)
    omega
  have heq : (x i : ℝ) = (x j : ℝ) := by rw [hm0, Int.cast_zero] at hm; linarith
  exact hx_mono.injective (by exact_mod_cast heq)

/-- Shifting `f` to `t ↦ f (t + y)` evaluates `jumpAt` at `x₀ + y`. -/
lemma jumpAt_translate (f : ℝ → ℝ) (y x₀ : ℝ) :
    jumpAt (fun t ↦ f (t + y)) x₀ = jumpAt f (x₀ + y) := by
  simp only [jumpAt_def]; congr 1; ext δ; ring_nf

/-- For a `1`-periodic observable `f`, `jumpAt` is invariant under integer shifts. -/
lemma jumpAt_add_int {f : ℝ → ℝ} (hf_per : Function.Periodic f 1) (x₀ : ℝ) (m : ℤ) :
    jumpAt f (x₀ + (m : ℝ)) = jumpAt f x₀ := by
  simp only [jumpAt_def]; congr 1; ext δ
  have h1 : f (x₀ + (m : ℝ) - δ) = f (x₀ - δ) := by
    rw [show x₀ + (m : ℝ) - δ = (x₀ - δ) + (m : ℝ) * 1 by ring]
    exact hf_per.int_mul m (x₀ - δ)
  have h2 : f (x₀ + (m : ℝ) + δ) = f (x₀ + δ) := by
    rw [show x₀ + (m : ℝ) + δ = (x₀ + δ) + (m : ℝ) * 1 by ring]
    exact hf_per.int_mul m (x₀ + δ)
  rw [h1, h2]

/-- Shifting a `1`-periodic observable `f` by `y : ℚ` permutes the breakpoint jumps `breakJump` by
`Tuple.sort (fun k ↦ Int.fract (x k - y))`. -/
lemma breakJump_translate_rat {f : ℝ → ℝ} (hf_per : Function.Periodic f 1) {ν : ℕ}
    (x : Fin ν → ℚ) (y : ℚ) (i : Fin ν) :
    breakJump (fun t ↦ f (t + (y : ℝ))) (shiftedRatBreaks x y) i =
      breakJump f x (Tuple.sort (fun k ↦ Int.fract (x k - y)) i) := by
  rw [breakJump_def, breakJump_def, jumpAt_translate, shiftedRatBreaks, Function.comp_apply,
    ratCast_fract_eq, Rat.cast_sub, Int.fract]
  set σ := Tuple.sort (fun k ↦ Int.fract (x k - y))
  rw [show (x (σ i) : ℝ) - (y : ℝ) - (⌊(x (σ i) : ℝ) - (y : ℝ)⌋ : ℝ) + (y : ℝ) =
    (x (σ i) : ℝ) + ((-⌊(x (σ i) : ℝ) - (y : ℝ)⌋ : ℤ) : ℝ) by push_cast; ring]
  exact jumpAt_add_int hf_per (x (σ i) : ℝ) (-⌊(x (σ i) : ℝ) - (y : ℝ)⌋)

/-- **Closure of `HasRatBreakDecomp` under rational translation** (`y : ℚ`): shifting `f` to
`f_y(t) := f (t + y)` yields `HasRatBreakDecomp (fun t ↦ f (t + y)) (shiftedRatBreaks x y)
(fun t ↦ h (Int.fract (t + y)))`, with breakpoints permuted by `σ = Tuple.sort (fun i ↦
Int.fract (x i - y))` and preserving every individual jump height `A_i`. -/
theorem HasRatBreakDecomp.translate_rat {f : ℝ → ℝ} {ν : ℕ} {x : Fin ν → ℚ} {h : ℝ → ℝ}
    (hf : HasRatBreakDecomp f x h) (y : ℚ) :
    HasRatBreakDecomp (fun t ↦ f (t + (y : ℝ))) (shiftedRatBreaks x y)
      (fun t ↦ h (Int.fract (t + (y : ℝ)))) := by
  obtain ⟨hf_per, hν, hx_mono, hx_mem, hf_diff, hh_bv, hf_deriv, i₀, L₀, R₀, hL₀, hR₀, hne₀⟩ := hf
  let raw : Fin ν → ℚ := fun i ↦ Int.fract (x i - y)
  let σ : Equiv.Perm (Fin ν) := Tuple.sort raw
  have hraw_inj : Function.Injective raw := shiftedRatBreaks_raw_injective hx_mono hx_mem y
  have hx'_mono : StrictMono (shiftedRatBreaks x y) := by
    rw [shiftedRatBreaks]
    exact (Tuple.monotone_sort raw).strictMono_of_injective (hraw_inj.comp σ.injective)
  have hx'_mem : ∀ i : Fin ν,
      (0 : ℝ) ≤ ((shiftedRatBreaks x y i : ℚ) : ℝ) ∧ ((shiftedRatBreaks x y i : ℚ) : ℝ) < 1 :=
    fun i ↦ by
      rw [shiftedRatBreaks, Function.comp_apply, ratCast_fract_eq]
      exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hf'_per : Function.Periodic (fun t ↦ f (t + (y : ℝ))) 1 := fun t ↦ by
    dsimp only; rw [show t + 1 + (y : ℝ) = (t + (y : ℝ)) + 1 by ring, hf_per]
  have hshift_eq : ∀ t : ℝ, (∀ j : Fin ν, t ≠ (shiftedRatBreaks x y j : ℝ)) →
      t ∈ Set.Ico (0 : ℝ) 1 →
      ∀ i : Fin ν, Int.fract (t + (y : ℝ)) ≠ (x i : ℝ) := by
    intro t hne htIco i hfr
    have ht_eq : t = ((Int.fract (x i - y) : ℚ) : ℝ) := by
      rw [ratCast_fract_eq, Rat.cast_sub, ← Int.fract_eq_self.mpr htIco]
      have h1 : Int.fract (t + (y : ℝ)) - (y : ℝ) = (x i : ℝ) - (y : ℝ) := by rw [hfr]
      have h2 : Int.fract (Int.fract (t + (y : ℝ)) - (y : ℝ)) = Int.fract t := by
        have hp := (Int.fract_periodic (α := ℝ)).int_mul (-⌊t + (y : ℝ)⌋) t
        rw [Int.cast_neg, mul_one,
          show t + -(⌊t + (y : ℝ)⌋ : ℝ) = Int.fract (t + (y : ℝ)) - (y : ℝ) by
            rw [Int.fract]; ring] at hp
        exact hp
      rw [← h1, h2]
    refine hne (σ.symm i) ?_
    rw [shiftedRatBreaks, Function.comp_apply]
    change t = (raw (σ (σ.symm i)) : ℝ)
    rw [Equiv.apply_symm_apply]; exact ht_eq
  have hf'_diff_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      (∀ j : Fin ν, t ≠ (shiftedRatBreaks x y j : ℝ)) →
      HasDerivAt (fun u ↦ f (u + (y : ℝ))) (h (Int.fract (t + (y : ℝ)))) t := by
    intro t htIco hne
    have hfr_mem : Int.fract (t + (y : ℝ)) ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have hfr_ne := hshift_eq t hne htIco
    have hdf : HasDerivAt f (h (Int.fract (t + (y : ℝ)))) (Int.fract (t + (y : ℝ))) := by
      rw [← hf_deriv _ hfr_mem hfr_ne]; exact (hf_diff _ hfr_mem hfr_ne).hasDerivAt
    have hf_per_eq : (fun u : ℝ ↦ f (u + (y : ℝ))) =
        fun u ↦ f (u + (y : ℝ) - (⌊t + (y : ℝ)⌋ : ℝ)) := by
      ext u
      have hp := hf_per.int_mul (-⌊t + (y : ℝ)⌋) (u + (y : ℝ))
      rw [Int.cast_neg, mul_one, ← sub_eq_add_neg] at hp; exact hp.symm
    rw [hf_per_eq]
    have hdf' : HasDerivAt f (h (Int.fract (t + (y : ℝ)))) (t + (y : ℝ) - (⌊t + (y : ℝ)⌋ : ℝ)) := by
      simpa only [Int.fract] using hdf
    have harg : HasDerivAt (fun u : ℝ ↦ u + (y : ℝ) - (⌊t + (y : ℝ)⌋ : ℝ)) 1 t := by
      simpa only [id_eq] using ((hasDerivAt_id t).add_const (y : ℝ)).sub_const (⌊t + (y : ℝ)⌋ : ℝ)
    simpa only [Function.comp_def, mul_one] using hdf'.comp t harg
  have hh'_bv : BoundedVariationOn (fun t ↦ h (Int.fract (t + (y : ℝ)))) (Set.Ico (0 : ℝ) 1) := by
    let h₀ : ℝ → ℝ := fun u ↦ h (Int.fract u)
    have hh₀_per : Function.Periodic h₀ 1 := fun u ↦ by dsimp only [h₀]; rw [Int.fract_add_one]
    have hh₀_eq : Set.EqOn h₀ h (Set.Ico (0 : ℝ) 1) := fun u hu ↦ by
      dsimp only [h₀]; rw [Int.fract_eq_self.mpr hu]
    have hh₀_bv_Icc : BoundedVariationOn h₀ (Set.Icc (0 : ℝ) 1) :=
      (boundedVariationOn_Icc_iff_Ico_of_periodic hh₀_per).mpr
        (by rwa [BoundedVariationOn, eVariationOn.congr hh₀_eq])
    have hshift_bv : BoundedVariationOn (fun t ↦ h₀ (t + (y : ℝ))) (Set.Icc (0 : ℝ) 1) := by
      let φ : ℝ → ℝ := fun t ↦ t + (y : ℝ)
      have hmono : MonotoneOn φ (Set.Icc 0 1) := fun _ _ _ _ hle ↦ by dsimp only [φ]; linarith
      have himg : φ '' Set.Icc 0 1 = Set.Icc (y : ℝ) ((y : ℝ) + 1) := by
        ext z; simp only [φ, Set.mem_image, Set.mem_Icc]
        exact ⟨fun ⟨u, hu, huz⟩ ↦ ⟨by linarith, by linarith⟩,
          fun hz ↦ ⟨z - (y : ℝ), ⟨by linarith, by linarith⟩, by ring⟩⟩
      rw [BoundedVariationOn, show (fun t ↦ h₀ (t + (y : ℝ))) = h₀ ∘ φ from rfl,
        eVariationOn.comp_eq_of_monotoneOn h₀ φ hmono, himg,
        eVariationOn_Icc_add_one_eq_of_periodic hh₀_per (y : ℝ)]
      exact hh₀_bv_Icc
    exact hshift_bv.mono Set.Ico_subset_Icc_self
  have harg₀ : (shiftedRatBreaks x y (σ.symm i₀) : ℝ) + (y : ℝ) =
      (x i₀ : ℝ) + ((-⌊(x i₀ : ℝ) - (y : ℝ)⌋ : ℤ) : ℝ) := by
    rw [shiftedRatBreaks, Function.comp_apply]
    change (raw (σ (σ.symm i₀)) : ℝ) + (y : ℝ) = _
    rw [Equiv.apply_symm_apply, ratCast_fract_eq, Rat.cast_sub, Int.fract]; push_cast; ring
  have hcongr_per : ∀ u : ℝ,
      f (u + (y : ℝ) - (-⌊(x i₀ : ℝ) - (y : ℝ)⌋ : ℤ)) = f (u + (y : ℝ)) := fun u ↦ by
    have hp := hf_per.int_mul (-⌊(x i₀ : ℝ) - (y : ℝ)⌋)
      (u + (y : ℝ) - (-⌊(x i₀ : ℝ) - (y : ℝ)⌋ : ℤ))
    simpa [mul_one, sub_add_cancel] using hp.symm
  refine ⟨hf'_per, hν, hx'_mono, hx'_mem, fun t ht hne ↦ (hf'_diff_deriv t ht hne).differentiableAt,
    hh'_bv, fun t ht hne ↦ (hf'_diff_deriv t ht hne).deriv, σ.symm i₀, L₀, R₀, ?_, ?_, hne₀⟩
  · have hmap : Tendsto (fun u : ℝ ↦ u + (y : ℝ) - (-⌊(x i₀ : ℝ) - (y : ℝ)⌋ : ℤ))
        (𝓝[<] (shiftedRatBreaks x y (σ.symm i₀) : ℝ)) (𝓝[<] (x i₀ : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun u : ℝ ↦ u + (y : ℝ) - (-⌊(x i₀ : ℝ) - (y : ℝ)⌋ : ℤ))
            (shiftedRatBreaks x y (σ.symm i₀) : ℝ) :=
          (continuousAt_id.add continuousAt_const).sub continuousAt_const
        have heval : (shiftedRatBreaks x y (σ.symm i₀) : ℝ) + (y : ℝ) -
            (-⌊(x i₀ : ℝ) - (y : ℝ)⌋ : ℤ) = (x i₀ : ℝ) := by linarith [harg₀]
        have hct := hc.tendsto
        rw [heval] at hct
        exact hct.mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun u (hu : u < _) ↦ by
          simp only [Set.mem_Iio]; linarith [harg₀]
    exact (hL₀.comp hmap).congr hcongr_per
  · have hmap : Tendsto (fun u : ℝ ↦ u + (y : ℝ) - (-⌊(x i₀ : ℝ) - (y : ℝ)⌋ : ℤ))
        (𝓝[>] (shiftedRatBreaks x y (σ.symm i₀) : ℝ)) (𝓝[>] (x i₀ : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun u : ℝ ↦ u + (y : ℝ) - (-⌊(x i₀ : ℝ) - (y : ℝ)⌋ : ℤ))
            (shiftedRatBreaks x y (σ.symm i₀) : ℝ) :=
          (continuousAt_id.add continuousAt_const).sub continuousAt_const
        have heval : (shiftedRatBreaks x y (σ.symm i₀) : ℝ) + (y : ℝ) -
            (-⌊(x i₀ : ℝ) - (y : ℝ)⌋ : ℤ) = (x i₀ : ℝ) := by linarith [harg₀]
        have hct := hc.tendsto
        rw [heval] at hct
        exact hct.mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun u (hu : _ < u) ↦ by
          simp only [Set.mem_Ioi]; linarith [harg₀]
    exact (hR₀.comp hmap).congr hcongr_per

/-- Closure of `IsPiecewiseSmoothRatDisc` under rational translation `t ↦ f (t + y)`. -/
theorem IsPiecewiseSmoothRatDisc.translate_rat {f : ℝ → ℝ} (hf : IsPiecewiseSmoothRatDisc f)
    (y : ℚ) : IsPiecewiseSmoothRatDisc (fun t ↦ f (t + (y : ℝ))) := by
  obtain ⟨ν, x, h, hdecomp⟩ := hf
  exact ⟨ν, shiftedRatBreaks x y, fun t ↦ h (Int.fract (t + (y : ℝ))), hdecomp.translate_rat y⟩

/-- **Translation invariance of the total jump `∑ A_i`**: shifting `f` by any `y : ℚ` preserves
`totalBreakJump`. -/
theorem totalBreakJump_translate_rat {f : ℝ → ℝ} (hf_per : Function.Periodic f 1) {ν : ℕ}
    (x : Fin ν → ℚ) (y : ℚ) :
    totalBreakJump (fun t ↦ f (t + (y : ℝ))) (shiftedRatBreaks x y) = totalBreakJump f x := by
  rw [totalBreakJump_def, totalBreakJump_def]
  simp_rw [breakJump_translate_rat hf_per x y]
  exact Equiv.sum_comp (Tuple.sort fun k ↦ Int.fract (x k - y)) (breakJump f x)

/-- **Exact translation formula for `tailJumpMoment`**: under `t ↦ f (t + y)` with `y ∈ [0, 1)`,
`tailJumpMoment f_y x' = tailJumpMoment f x - y * totalBreakJump f x + ∑_{x_i < y} A_i`. -/
theorem tailJumpMoment_translate_rat {f : ℝ → ℝ} (hf_per : Function.Periodic f 1) {ν : ℕ}
    {x : Fin ν → ℚ} (hx_mem : ∀ i, (0 : ℝ) ≤ (x i : ℝ) ∧ (x i : ℝ) < 1) {y : ℚ}
    (hy0 : (0 : ℝ) ≤ (y : ℝ)) (hy1 : (y : ℝ) < 1) :
    tailJumpMoment (fun t ↦ f (t + (y : ℝ))) (shiftedRatBreaks x y) =
      tailJumpMoment f x - (y : ℝ) * totalBreakJump f x +
        ∑ i : Fin ν, if (x i : ℝ) < (y : ℝ) then breakJump f x i else 0 := by
  let σ : Equiv.Perm (Fin ν) := Tuple.sort fun k ↦ Int.fract (x k - y)
  rw [tailJumpMoment_eq_sum_breakJump_mul, tailJumpMoment_eq_sum_breakJump_mul, totalBreakJump_def,
    Finset.mul_sum]
  have hterm : ∀ i : Fin ν,
      breakJump (fun t ↦ f (t + (y : ℝ))) (shiftedRatBreaks x y) i *
          ((shiftedRatBreaks x y i : ℚ) : ℝ) =
        breakJump f x (σ i) * Int.fract ((x (σ i) : ℝ) - (y : ℝ)) := fun i ↦ by
    rw [breakJump_translate_rat hf_per x y i, shiftedRatBreaks, Function.comp_apply,
      ratCast_fract_eq, Rat.cast_sub]
  simp_rw [hterm]
  rw [Equiv.sum_comp σ (fun i ↦ breakJump f x i * Int.fract ((x i : ℝ) - (y : ℝ)))]
  have hpt : ∀ i : Fin ν, breakJump f x i * Int.fract ((x i : ℝ) - (y : ℝ)) =
      breakJump f x i * (x i : ℝ) - (y : ℝ) * breakJump f x i +
        if (x i : ℝ) < (y : ℝ) then breakJump f x i else 0 := fun i ↦ by
    by_cases hlt : (x i : ℝ) < (y : ℝ)
    · have hfr : Int.fract ((x i : ℝ) - (y : ℝ)) = (x i : ℝ) - (y : ℝ) + 1 := by
        rw [← Int.fract_add_one]
        exact Int.fract_eq_self.mpr ⟨by linarith [(hx_mem i).1], by linarith⟩
      rw [hfr, ite_eq_left hlt]; ring
    · have hfr : Int.fract ((x i : ℝ) - (y : ℝ)) = (x i : ℝ) - (y : ℝ) :=
        Int.fract_eq_self.mpr ⟨by linarith, by linarith [(hx_mem i).2]⟩
      rw [hfr, ite_eq_right hlt]; ring
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- **Unconditional non-vanishing for `ν ≤ 2`**: if `HasRatBreakDecomp f x h` has at most `2`
breakpoints (covering sawtooth, two-point local discrepancy, and `1/2`-discrepancy observables, as
well as all their rational translates), then `totalBreakJump f x ≠ 0 ∨ tailJumpMoment f x ≠ 0`. -/
theorem HasRatBreakDecomp.totalBreakJump_ne_zero_or_tailJumpMoment_ne_zero_of_le_two
    {f : ℝ → ℝ} {ν : ℕ} {x : Fin ν → ℚ} {h : ℝ → ℝ} (hf : HasRatBreakDecomp f x h)
    (hν2 : ν ≤ 2) :
    totalBreakJump f x ≠ 0 ∨ tailJumpMoment f x ≠ 0 := by
  by_cases htot : totalBreakJump f x ≠ 0
  · exact Or.inl htot
  push Not at htot
  right
  obtain ⟨i₀, hi₀⟩ := hf.exists_breakJump_ne_zero
  obtain ⟨_, hν1, hx_mono, _, _, _, _, _⟩ := hf
  rcases (show ν = 1 ∨ ν = 2 by omega) with rfl | rfl
  · exfalso; apply hi₀
    have hfin : i₀ = 0 := Subsingleton.elim _ _
    rw [hfin]; simpa [totalBreakJump_def] using htot
  · rw [tailJumpMoment_eq_sum_breakJump_mul, Fin.sum_univ_two]
    rw [totalBreakJump_def, Fin.sum_univ_two] at htot
    have hA1 : breakJump f x 1 = -breakJump f x 0 := by linarith
    have hA0_ne : breakJump f x 0 ≠ 0 := by
      intro h0
      have h1 : breakJump f x 1 = 0 := by rw [hA1, h0, neg_zero]
      fin_cases i₀ <;> exact hi₀ (by assumption)
    have hlt : (x 0 : ℝ) < (x 1 : ℝ) := by exact_mod_cast hx_mono (by decide : (0 : Fin 2) < 1)
    rw [hA1, show breakJump f x 0 * (x 0 : ℝ) + -breakJump f x 0 * (x 1 : ℝ) =
      breakJump f x 0 * ((x 0 : ℝ) - (x 1 : ℝ)) by ring]
    exact mul_ne_zero hA0_ne (sub_ne_zero.mpr hlt.ne)

end Translation

end Papers.arxiv_2303_15992

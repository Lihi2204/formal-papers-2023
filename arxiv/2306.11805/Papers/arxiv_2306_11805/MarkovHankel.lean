module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Medvedev, "Closed-form
   expressions for the pure time delay in terms of the input and output Laguerre spectra",
   arXiv:2306.11805, https://arxiv.org/abs/2306.11805. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.TransferFunction
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2306_11805.LaguerrePolynomials

import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Laguerre-Domain Markov Parameters, State-Space Realization, and Unshifted Hankel Rank

This module formalizes the continuous- and discrete-time Laguerre-domain Markov parameters,
the discrete-time Laguerre state-space realization `(F, G, H, J)` (`\eqref{eq:dstate_laguerre}`),
and the unshifted Hankel rank characterization and counterexamples of Section 3 (Proposition
`\label{th:Markov}`) of `arXiv:2306.11805`. The repaired shifted Hankel rank theorems are proved
in `Papers.«arxiv-2306.11805».HankelRank`.

## Main declarations

* `Papers.«arxiv-2306.11805».contDelayMarkov`,
  `Papers.«arxiv-2306.11805».contDelayMarkov_ne_zero`,
  `Papers.«arxiv-2306.11805».contDelayMarkov_three_term`: continuous-time pure delay Markov
  parameters `h_k(κ) = e^{-κ/2} L_k(κ)` (`\eqref{eq:poly_pure_delay}`), strict positivity for
  `1 ≤ k` and `0 < κ`, and three-term recurrence.
* `Papers.«arxiv-2306.11805».discDelayMarkov`,
  `Papers.«arxiv-2306.11805».discDelayMarkov_three_term`: discrete-time pure delay Markov
  parameters `h_0 = √p^τ`, `h_k = (1 - p) L_k^{(τ)}(√p)` (`\eqref{eq:delay-coeffs}`), and
  three-term recurrence.
* `Papers.«arxiv-2306.11805».discStateF`, `Papers.«arxiv-2306.11805».discStateG`,
  `Papers.«arxiv-2306.11805».discStateH`, `Papers.«arxiv-2306.11805».discStateJ`,
  `Papers.«arxiv-2306.11805».markovParam_discState`,
  `Papers.«arxiv-2306.11805».markovParam_discState_zero`: discrete Laguerre-domain state-space
  realization (`\eqref{eq:dstate_laguerre}`) and proof that its `k`-th Markov parameter `H F^k G`
  equals `discDelayMarkov p τ (k + 1)` for all `k : ℕ` (`0 < p`, `1 ≤ τ`).
* `Papers.«arxiv-2306.11805».hankelMatrix`, `Papers.«arxiv-2306.11805».shiftedHankelMatrix`,
  `Papers.«arxiv-2306.11805».rank_hankelMatrix_contDelayMarkov_iff`,
  `Papers.«arxiv-2306.11805».rank_hankelMatrix_contDelayMarkov_two_zero_counterexample`,
  `Papers.«arxiv-2306.11805».rank_hankelMatrix_contDelayMarkov_two_pos_counterexample`,
  `Papers.«arxiv-2306.11805».rank_hankelMatrix_discDelayMarkov_one_two_counterexample`:
  Hankel matrix definitions, rank equivalence, and counterexamples documenting the two
  discrepancies in Proposition `\label{th:Markov}`.

## Source correspondence

* Section 3, Equations `\eqref{eq:poly_pure_delay}` and `\eqref{eq:delay-coeffs}`
  (`closed_delay.tex`, lines 182--209): `contDelayMarkov`,
  `discDelayMarkov`.
* Section 3, Proposition `\label{th:Markov}` and Equation `\eqref{eq:dstate_laguerre}`
  (`closed_delay.tex`, lines 223--270): `hankelMatrix`, `shiftedHankelMatrix`, `discStateF`,
  `discStateG`, `discStateH`, `discStateJ`, `markovParam_discState`,
  `rank_hankelMatrix_contDelayMarkov_iff`, and counterexamples.
-/

@[expose] public section

namespace Papers.arxiv_2306_11805

open Finset Matrix

/-! ### 1. Continuous-Time Delay Markov Parameters -/

/-- Continuous-time Laguerre-domain Markov parameters `h_k(κ) = e^{-κ/2} L_k(κ)`
(`\eqref{eq:poly_pure_delay}`, `closed_delay.tex:185`). -/
noncomputable def contDelayMarkov (κ : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-κ / 2) * laguerreNegOne k κ

/-- Definitional expansion of `contDelayMarkov`. -/
theorem contDelayMarkov_def (κ : ℝ) (k : ℕ) :
    contDelayMarkov κ k = Real.exp (-κ / 2) * laguerreNegOne k κ :=
  rfl

/-- `h_0(κ) = e^{-κ/2}` (`closed_delay.tex:186`). -/
@[simp]
theorem contDelayMarkov_zero (κ : ℝ) : contDelayMarkov κ 0 = Real.exp (-κ / 2) := by
  simp [contDelayMarkov_def]

/-- `h_1(κ) = e^{-κ/2} κ`. -/
theorem contDelayMarkov_one (κ : ℝ) : contDelayMarkov κ 1 = Real.exp (-κ / 2) * κ := by
  simp [contDelayMarkov_def]

/-- `h_2(κ) = e^{-κ/2} (κ + (1 / 2) κ^2)`. -/
theorem contDelayMarkov_two (κ : ℝ) :
    contDelayMarkov κ 2 = Real.exp (-κ / 2) * (κ + (1 / 2 : ℝ) * κ ^ 2) := by
  rw [contDelayMarkov_def, laguerreNegOne_two]

/-- Strict positivity `0 < h_m(κ)` for all `1 ≤ m` and `0 < κ`. -/
theorem contDelayMarkov_pos {m : ℕ} (hm : 1 ≤ m) {κ : ℝ} (hκ : 0 < κ) :
    0 < contDelayMarkov κ m :=
  mul_pos (Real.exp_pos _) (laguerreNegOne_pos hm hκ)

/-- Non-vanishing `h_m(κ) ≠ 0` for all `1 ≤ m` and `0 < κ`. -/
theorem contDelayMarkov_ne_zero {m : ℕ} (hm : 1 ≤ m) {κ : ℝ} (hκ : 0 < κ) :
    contDelayMarkov κ m ≠ 0 :=
  (contDelayMarkov_pos hm hκ).ne'

/-- Three-term recurrence for `contDelayMarkov κ` (`1 ≤ m`):
`(m + 1) h_{m+1}(κ) + (m - 1) h_{m-1}(κ) - 2 m h_m(κ) = κ h_m(κ)`. -/
theorem contDelayMarkov_three_term {m : ℕ} (hm : 1 ≤ m) (κ : ℝ) :
    ((m : ℝ) + 1) * contDelayMarkov κ (m + 1) +
      ((m : ℝ) - 1) * contDelayMarkov κ (m - 1) -
      2 * (m : ℝ) * contDelayMarkov κ m = κ * contDelayMarkov κ m := by
  simp only [contDelayMarkov_def]
  have hrec := laguerreNegOne_succ hm κ
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hlin : ((m : ℝ) + 1) * laguerreNegOne (m + 1) κ +
      ((m : ℝ) - 1) * laguerreNegOne (m - 1) κ -
      2 * (m : ℝ) * laguerreNegOne m κ = κ * laguerreNegOne m κ := by
    have hmul := congrArg (((m : ℝ) + 1) * ·) hrec
    field_simp [hm1] at hmul
    linear_combination hmul
  linear_combination Real.exp (-κ / 2) * hlin

/-! ### 2. Discrete-Time Delay Markov Parameters and State-Space Realization -/

/-- Discrete-time Laguerre-domain Markov parameters (`\eqref{eq:delay-coeffs}`,
`closed_delay.tex:207-208`): `h_0 = √p^τ` and `h_k = (1 - p) L_k^{(τ)}(√p)` for `k ≥ 1`. -/
noncomputable def discDelayMarkov (p : ℝ) (τ k : ℕ) : ℝ :=
  if k = 0 then (Real.sqrt p) ^ τ else (1 - p) * discDelayPoly τ k (Real.sqrt p)

/-- Definitional expansion of `discDelayMarkov`. -/
theorem discDelayMarkov_def (p : ℝ) (τ k : ℕ) :
    discDelayMarkov p τ k =
      if k = 0 then (Real.sqrt p) ^ τ else (1 - p) * discDelayPoly τ k (Real.sqrt p) :=
  rfl

/-- `h_0 = √p^τ`. -/
@[simp]
theorem discDelayMarkov_zero (p : ℝ) (τ : ℕ) :
    discDelayMarkov p τ 0 = (Real.sqrt p) ^ τ := by
  simp [discDelayMarkov_def]

/-- `h_{k+1} = (1 - p) L_{k+1}^{(τ)}(√p)`. -/
theorem discDelayMarkov_succ (p : ℝ) (τ k : ℕ) :
    discDelayMarkov p τ (k + 1) = (1 - p) * discDelayPoly τ (k + 1) (Real.sqrt p) := by
  simp [discDelayMarkov_def]

/-- `h_1 = (1 - p) τ √p^{τ - 1}` for `0 < p` and `1 ≤ τ`. -/
theorem discDelayMarkov_one {p : ℝ} (hp : 0 < p) {τ : ℕ} (hτ : 1 ≤ τ) :
    discDelayMarkov p τ 1 = (1 - p) * (τ : ℝ) * (Real.sqrt p) ^ (τ - 1) := by
  have hξ : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  rw [discDelayMarkov_succ, discDelayPoly_one hτ hξ]
  ring

/-- Three-term recurrence `\eqref{eq:three-term}` for `discDelayMarkov p τ` (`1 ≤ m`, `0 < p`):
`(m + 1) h_{m+1} + (m - 1) h_{m-1} + m (ξ + ξ⁻¹) h_m = -τ (ξ - ξ⁻¹) h_m` where `ξ = √p`. -/
theorem discDelayMarkov_three_term {m : ℕ} (hm : 1 ≤ m) (τ : ℕ) {p : ℝ} (hp : 0 < p) :
    ((m : ℝ) + 1) * discDelayMarkov p τ (m + 1) +
      ((m : ℝ) - 1) * discDelayMarkov p τ (m - 1) +
      (m : ℝ) * (Real.sqrt p + (Real.sqrt p)⁻¹) * discDelayMarkov p τ m =
      -(τ : ℝ) * (Real.sqrt p - (Real.sqrt p)⁻¹) * discDelayMarkov p τ m := by
  have hξ : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hpoly := discDelayPoly_three_term hm τ hξ
  cases m with
  | zero => omega
  | succ k =>
    rw [discDelayMarkov_succ, discDelayMarkov_succ]
    cases k with
    | zero =>
      simp only [Nat.cast_succ, CharP.cast_eq_zero, zero_add, sub_self, zero_mul, add_zero]
      linear_combination (1 - p) * hpoly
    | succ k' =>
      have hsub : k' + 1 + 1 - 1 = k' + 1 := rfl
      rw [hsub] at hpoly ⊢
      rw [discDelayMarkov_succ]
      linear_combination (1 - p) * hpoly

/-- State transition matrix `F ∈ ℝ^{τ × τ}` of the discrete Laguerre-domain realization
(`\eqref{eq:dstate_laguerre}`, `closed_delay.tex:260-265`). -/
noncomputable def discStateF (p : ℝ) (τ : ℕ) : Matrix (Fin τ) (Fin τ) ℝ :=
  Matrix.of fun i j ↦
    if i = j then -Real.sqrt p
    else if i.1 < j.1 then (Real.sqrt p) ^ (j.1 - i.1 - 1) * (1 - p)
    else 0

/-- Entrywise evaluation of `discStateF`. -/
@[simp] theorem discStateF_apply (p : ℝ) (τ : ℕ) (i j : Fin τ) :
    discStateF p τ i j =
      if i = j then -Real.sqrt p
      else if i.1 < j.1 then (Real.sqrt p) ^ (j.1 - i.1 - 1) * (1 - p)
      else 0 := rfl

/-- Input vector `G ∈ ℝ^τ` of the discrete Laguerre-domain realization
(`\eqref{eq:dstate_laguerre}`, `closed_delay.tex:266`). -/
noncomputable def discStateG (p : ℝ) (τ : ℕ) : Fin τ → ℝ :=
  fun i ↦ (1 - p) * (Real.sqrt p) ^ (τ - 1 - i.1)

/-- Entrywise evaluation of `discStateG`. -/
@[simp] theorem discStateG_apply (p : ℝ) (τ : ℕ) (i : Fin τ) :
    discStateG p τ i = (1 - p) * (Real.sqrt p) ^ (τ - 1 - i.1) := rfl

/-- Output row vector `H ∈ ℝ^τ` of the discrete Laguerre-domain realization
(`\eqref{eq:dstate_laguerre}`, `closed_delay.tex:267`). -/
noncomputable def discStateH (p : ℝ) (τ : ℕ) : Fin τ → ℝ :=
  fun j ↦ (Real.sqrt p) ^ j.1

/-- Entrywise evaluation of `discStateH`. -/
@[simp] theorem discStateH_apply (p : ℝ) (τ : ℕ) (j : Fin τ) :
    discStateH p τ j = (Real.sqrt p) ^ j.1 := rfl

/-- Feedthrough scalar `J = √p^τ` of the discrete Laguerre-domain realization
(`closed_delay.tex:269`). -/
noncomputable def discStateJ (p : ℝ) (τ : ℕ) : ℝ :=
  (Real.sqrt p) ^ τ

private def upperNilpotent (τ : ℕ) : Matrix (Fin τ) (Fin τ) ℝ :=
  Matrix.of fun i j ↦ if i.1 < j.1 then 1 else 0

private lemma sum_Ico_choose_eq {r d : ℕ} (hr : 1 ≤ r) (hrd : r ≤ d) :
    ∑ s ∈ Finset.Ico (r - 1) d, s.choose (r - 1) = d.choose r := by
  induction d with
  | zero => omega
  | succ d ih =>
    rcases eq_or_lt_of_le hrd with rfl | hlt
    · simp
    · rw [Finset.sum_Ico_succ_top (by omega : r - 1 ≤ d), ih (by omega)]
      obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      simp [Nat.choose_succ_succ, add_comm]

private lemma upperNilpotent_pow_apply (τ r : ℕ) (i j : Fin τ) :
    (upperNilpotent τ ^ r) i j =
      if r = 0 then (if i = j then 1 else 0)
      else if i.1 + r ≤ j.1 then ((j.1 - i.1 - 1).choose (r - 1) : ℝ) else 0 := by
  induction r generalizing i j with
  | zero =>
    simp [Matrix.one_apply]
  | succ r ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    cases r with
    | zero =>
      simp only [pow_zero, Matrix.one_apply, Nat.sub_self,
        Nat.choose_zero_right, Nat.cast_one]
      have hsum : (∑ m : Fin τ, upperNilpotent τ i m * (if m = j then (1 : ℝ) else 0)) =
          upperNilpotent τ i j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro m _ hmj
          simp [hmj]
        · intro hj
          exact absurd (Finset.mem_univ j) hj
      rw [hsum]
      simp only [upperNilpotent, Matrix.of_apply]
      by_cases hij : i.1 + 1 ≤ j.1
      · have hij' : i.1 < j.1 := by omega
        simp [hij, hij']
      · have hij' : ¬ i.1 < j.1 := by omega
        simp [hij, hij']
    | succ r' =>
      simp only [Nat.add_sub_cancel]
      by_cases hij : i.1 + (r' + 1 + 1) ≤ j.1
      · simp only [hij, ↓reduceIte]
        have hfilt : (∑ m : Fin τ, upperNilpotent τ i m * (upperNilpotent τ ^ (r' + 1)) m j) =
            ∑ m ∈ Finset.univ.filter (fun m : Fin τ ↦ i.1 < m.1 ∧ m.1 + (r' + 1) ≤ j.1),
              ((j.1 - m.1 - 1).choose r' : ℝ) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [ih m j]
          simp only [upperNilpotent, Matrix.of_apply, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            ↓reduceIte, Nat.add_sub_cancel]
          by_cases hm1 : i.1 < m.1 <;> by_cases hm2 : m.1 + (r' + 1) ≤ j.1 <;>
            simp [hm1, hm2]
        have hbij : (∑ m ∈ Finset.univ.filter (fun m : Fin τ ↦ i.1 < m.1 ∧ m.1 + (r' + 1) ≤ j.1),
              ((j.1 - m.1 - 1).choose r' : ℝ)) =
            ∑ s ∈ Finset.Ico r' (j.1 - i.1 - 1), (s.choose r' : ℝ) := by
          refine Finset.sum_bij (fun (m : Fin τ) _ ↦ j.1 - m.1 - 1) ?_ ?_ ?_ ?_
          · intro m hm
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
            rw [Finset.mem_Ico]
            omega
          · intro m₁ hm₁ m₂ hm₂ heq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm₁ hm₂
            ext
            omega
          · intro s hs
            rw [Finset.mem_Ico] at hs
            have hj' : j.1 < τ := j.2
            refine ⟨⟨j.1 - s - 1, by omega⟩, ?_, by dsimp; omega⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          · intro _ _
            rfl
        rw [hfilt, hbij]
        exact_mod_cast sum_Ico_choose_eq (by omega : 1 ≤ r' + 1) (by omega : r' + 1 ≤ j.1 - i.1 - 1)
      · simp only [hij, ↓reduceIte]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        rw [ih m j]
        simp only [upperNilpotent, Matrix.of_apply, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceIte]
        by_cases hm1 : i.1 < m.1 <;> by_cases hm2 : m.1 + (r' + 1) ≤ j.1
        · omega
        · simp [hm1, hm2]
        · simp [hm1, hm2]
        · simp [hm1, hm2]

private lemma upperNilpotent_pow_eq_zero {τ r : ℕ} (hτr : τ ≤ r) :
    upperNilpotent τ ^ r = 0 := by
  ext i j
  rw [upperNilpotent_pow_apply]
  have hj : j.1 < τ := j.2
  have hr0 : r ≠ 0 := by omega
  have hij : ¬ i.1 + r ≤ j.1 := by omega
  simp [hr0, hij]

private lemma sum_upperNilpotent_pow_col (τ r : ℕ) (j : Fin τ) :
    ∑ i : Fin τ, (upperNilpotent τ ^ r) i j = (j.1.choose r : ℝ) := by
  cases r with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Nat.choose_zero_right, Nat.cast_one]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  | succ r' =>
    by_cases hrj : r' + 1 ≤ j.1
    · have hfilt : (∑ i : Fin τ, (upperNilpotent τ ^ (r' + 1)) i j) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin τ ↦ i.1 + (r' + 1) ≤ j.1),
            ((j.1 - i.1 - 1).choose r' : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [upperNilpotent_pow_apply]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hbij : (∑ i ∈ Finset.univ.filter (fun i : Fin τ ↦ i.1 + (r' + 1) ≤ j.1),
            ((j.1 - i.1 - 1).choose r' : ℝ)) =
          ∑ s ∈ Finset.Ico r' j.1, (s.choose r' : ℝ) := by
        refine Finset.sum_bij (fun (i : Fin τ) _ ↦ j.1 - i.1 - 1) ?_ ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          rw [Finset.mem_Ico]
          omega
        · intro i₁ hi₁ i₂ hi₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
          ext
          omega
        · intro s hs
          rw [Finset.mem_Ico] at hs
          have hj' : j.1 < τ := j.2
          refine ⟨⟨j.1 - s - 1, by omega⟩, ?_, by dsimp; omega⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · intro _ _
          rfl
      rw [hfilt, hbij]
      exact_mod_cast sum_Ico_choose_eq (by omega : 1 ≤ r' + 1) hrj
    · rw [Nat.choose_eq_zero_of_lt (by omega : j.1 < r' + 1), Nat.cast_zero]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [upperNilpotent_pow_apply]
      have hij : ¬ i.1 + (r' + 1) ≤ j.1 := by omega
      simp [hij]

private lemma sum_upperNilpotent_pow_row (τ r : ℕ) (i : Fin τ) :
    ∑ j : Fin τ, (upperNilpotent τ ^ r) i j = ((τ - 1 - i.1).choose r : ℝ) := by
  cases r with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Nat.choose_zero_right, Nat.cast_one]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Ne.symm hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  | succ r' =>
    by_cases hri : r' + 1 ≤ τ - 1 - i.1
    · have hfilt : (∑ j : Fin τ, (upperNilpotent τ ^ (r' + 1)) i j) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin τ ↦ i.1 + (r' + 1) ≤ j.1),
            ((j.1 - i.1 - 1).choose r' : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [upperNilpotent_pow_apply]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hbij : (∑ j ∈ Finset.univ.filter (fun j : Fin τ ↦ i.1 + (r' + 1) ≤ j.1),
            ((j.1 - i.1 - 1).choose r' : ℝ)) =
          ∑ s ∈ Finset.Ico r' (τ - 1 - i.1), (s.choose r' : ℝ) := by
        refine Finset.sum_bij (fun (j : Fin τ) _ ↦ j.1 - i.1 - 1) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          rw [Finset.mem_Ico]
          have hj' : j.1 < τ := j.2
          omega
        · intro j₁ hj₁ j₂ hj₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
          ext
          omega
        · intro s hs
          rw [Finset.mem_Ico] at hs
          have hi' : i.1 < τ := i.2
          refine ⟨⟨i.1 + s + 1, by omega⟩, ?_, by dsimp; omega⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · intro _ _
          rfl
      rw [hfilt, hbij]
      exact_mod_cast sum_Ico_choose_eq (by omega : 1 ≤ r' + 1) hri
    · rw [Nat.choose_eq_zero_of_lt (by omega : τ - 1 - i.1 < r' + 1), Nat.cast_zero]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [upperNilpotent_pow_apply]
      have hij : ¬ i.1 + (r' + 1) ≤ j.1 := by omega
      simp [hij]

private lemma sum_upperNilpotent_pow (τ r : ℕ) :
    ∑ i : Fin τ, ∑ j : Fin τ, (upperNilpotent τ ^ r) i j = (τ.choose (r + 1) : ℝ) := by
  have hcomm_sum : (∑ i : Fin τ, ∑ j : Fin τ, (upperNilpotent τ ^ r) i j) =
      ∑ j : Fin τ, ∑ i : Fin τ, (upperNilpotent τ ^ r) i j := Finset.sum_comm
  rw [hcomm_sum]
  have hcol : (∑ j : Fin τ, ∑ i : Fin τ, (upperNilpotent τ ^ r) i j) =
      ∑ j : Fin τ, (j.1.choose r : ℝ) :=
    Finset.sum_congr rfl fun j _ ↦ sum_upperNilpotent_pow_col τ r j
  rw [hcol]
  by_cases hrτ : r + 1 ≤ τ
  · have hbij : (∑ j : Fin τ, (j.1.choose r : ℝ)) =
        ∑ s ∈ Finset.Ico r τ, (s.choose r : ℝ) := by
      have hfilt : (∑ j : Fin τ, (j.1.choose r : ℝ)) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin τ ↦ r ≤ j.1), (j.1.choose r : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : r ≤ j.1
        · simp [hj]
        · simp [hj, Nat.choose_eq_zero_of_lt (by omega : j.1 < r)]
      rw [hfilt]
      refine Finset.sum_bij (fun (j : Fin τ) _ ↦ j.1) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [Finset.mem_Ico]
        have hj' : j.1 < τ := j.2
        omega
      · intro j₁ _ j₂ _ heq
        exact Fin.ext heq
      · intro s hs
        rw [Finset.mem_Ico] at hs
        refine ⟨⟨s, by omega⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro _ _
        rfl
    rw [hbij]
    exact_mod_cast sum_Ico_choose_eq (by omega : 1 ≤ r + 1) hrτ
  · rw [Nat.choose_eq_zero_of_lt (by omega : τ < r + 1), Nat.cast_zero]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [Nat.choose_eq_zero_of_lt (by omega : j.1 < r), Nat.cast_zero]

private noncomputable def discStateTildeF (p : ℝ) (τ : ℕ) : Matrix (Fin τ) (Fin τ) ℝ :=
  (-Real.sqrt p) • (1 : Matrix (Fin τ) (Fin τ) ℝ) +
    ((Real.sqrt p)⁻¹ - Real.sqrt p) • upperNilpotent τ

private lemma discStateF_conj_one {p : ℝ} (hp : 0 < p) (τ : ℕ) (i j : Fin τ) :
    (Real.sqrt p) ^ i.1 * discStateF p τ i j =
      discStateTildeF p τ i j * (Real.sqrt p) ^ j.1 := by
  have hξ : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hsq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp.le
  simp only [discStateF, discStateTildeF, upperNilpotent, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, lt_self_iff_false, mul_zero, add_zero]
    ring
  · have hval : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
    simp only [hij, ↓reduceIte, mul_zero, zero_add]
    by_cases hlt : i.1 < j.1
    · simp only [hlt, ↓reduceIte, mul_one]
      have hexp : i.1 + (j.1 - i.1 - 1) + 1 = j.1 := by omega
      have hpow : (Real.sqrt p) ^ j.1 =
          (Real.sqrt p) ^ i.1 * (Real.sqrt p) ^ (j.1 - i.1 - 1) * Real.sqrt p := by
        rw [← pow_add, ← pow_succ, hexp]
      rw [hpow]
      have h1p : 1 - p = 1 - Real.sqrt p * Real.sqrt p := by linarith [hsq]
      rw [h1p]
      field_simp [hξ]
    · simp [hlt]

private lemma discStateF_pow_conj {p : ℝ} (hp : 0 < p) (τ k : ℕ) (i j : Fin τ) :
    (Real.sqrt p) ^ i.1 * ((discStateF p τ ^ k) i j) =
      (discStateTildeF p τ ^ k) i j * (Real.sqrt p) ^ j.1 := by
  induction k generalizing i j with
  | zero =>
    by_cases hij : i = j <;> simp [hij]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply, pow_succ', Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    calc
      (Real.sqrt p) ^ i.1 * (discStateF p τ i m * (discStateF p τ ^ k) m j)
        = ((Real.sqrt p) ^ i.1 * discStateF p τ i m) * (discStateF p τ ^ k) m j := by ring
      _ = (discStateTildeF p τ i m * (Real.sqrt p) ^ m.1) * (discStateF p τ ^ k) m j := by
          rw [discStateF_conj_one hp τ i m]
      _ = discStateTildeF p τ i m * ((Real.sqrt p) ^ m.1 * (discStateF p τ ^ k) m j) := by ring
      _ = discStateTildeF p τ i m * ((discStateTildeF p τ ^ k) m j * (Real.sqrt p) ^ j.1) := by
          rw [ih m j]
      _ = discStateTildeF p τ i m * (discStateTildeF p τ ^ k) m j * (Real.sqrt p) ^ j.1 := by ring

private lemma vandermonde_delay_choose_sum (k τ n : ℕ) (hn : n < τ) :
    (∑ s ∈ range (n + 1),
        k.choose (τ - 1 - s) * τ.choose (τ - s) * (τ - 1 - s).choose (n - s)) =
      (k + 1 + n).choose n * k.choose (τ - 1 - n) := by
  by_cases hτk : τ ≤ k + 1 + n
  · apply Nat.mul_right_cancel
      (m := (k + 1) * Nat.factorial (k + 1) * Nat.factorial (k + 1 + n - τ))
    · positivity
    have hterm : ∀ s ∈ range (n + 1),
        k.choose (τ - 1 - s) * τ.choose (τ - s) * (τ - 1 - s).choose (n - s) *
            ((k + 1) * Nat.factorial (k + 1) * Nat.factorial (k + 1 + n - τ)) =
          (n.choose s * (k + 1).choose (τ - s)) *
            (τ * (τ - 1).choose n * Nat.factorial (k + 1) * Nat.factorial (k + 1 + n - τ)) := by
      intro s hs
      have hs_le : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have h1 : (k + 1) * k.choose (τ - 1 - s) = (τ - s) * (k + 1).choose (τ - s) := by
        have ha := Nat.add_one_mul_choose_eq k (τ - 1 - s)
        have hsub : τ - 1 - s + 1 = τ - s := by omega
        rw [hsub] at ha
        linarith
      have h2 : (τ - s) * τ.choose (τ - s) = τ * (τ - 1).choose (τ - 1 - s) := by
        have ha := Nat.add_one_mul_choose_eq (τ - 1) (τ - 1 - s)
        have hsub1 : τ - 1 + 1 = τ := by omega
        have hsub2 : τ - 1 - s + 1 = τ - s := by omega
        rw [hsub1, hsub2] at ha
        linarith
      have h3 : (τ - 1).choose (τ - 1 - s) * (τ - 1 - s).choose (n - s) =
          (τ - 1).choose n * n.choose s := by
        have hnt : n ≤ τ - 1 := by omega
        have ha := Nat.choose_mul (n := τ - 1) (k := n) (s := s) hs_le
        have hsymm : (τ - 1).choose (τ - 1 - s) = (τ - 1).choose s :=
          Nat.choose_symm (by omega : s ≤ τ - 1)
        rw [hsymm, ha]
      calc
        k.choose (τ - 1 - s) * τ.choose (τ - s) * (τ - 1 - s).choose (n - s) *
            ((k + 1) * Nat.factorial (k + 1) * Nat.factorial (k + 1 + n - τ))
          = ((k + 1) * k.choose (τ - 1 - s)) * τ.choose (τ - s) *
              (τ - 1 - s).choose (n - s) *
              (Nat.factorial (k + 1) * Nat.factorial (k + 1 + n - τ)) := by ring
        _ = (τ - s) * (k + 1).choose (τ - s) * τ.choose (τ - s) *
              (τ - 1 - s).choose (n - s) *
              (Nat.factorial (k + 1) * Nat.factorial (k + 1 + n - τ)) := by rw [h1]
        _ = ((τ - s) * τ.choose (τ - s)) * (τ - 1 - s).choose (n - s) *
              (k + 1).choose (τ - s) *
              (Nat.factorial (k + 1) * Nat.factorial (k + 1 + n - τ)) := by ring
        _ = τ * ((τ - 1).choose (τ - 1 - s) * (τ - 1 - s).choose (n - s)) *
              (k + 1).choose (τ - s) *
              (Nat.factorial (k + 1) * Nat.factorial (k + 1 + n - τ)) := by rw [h2]; ring
        _ = τ * ((τ - 1).choose n * n.choose s) *
              (k + 1).choose (τ - s) *
              (Nat.factorial (k + 1) * Nat.factorial (k + 1 + n - τ)) := by rw [h3]
        _ = (n.choose s * (k + 1).choose (τ - s)) *
              (τ * (τ - 1).choose n * Nat.factorial (k + 1) *
                Nat.factorial (k + 1 + n - τ)) := by ring
    rw [Finset.sum_mul, Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hvand : (∑ s ∈ range (n + 1), n.choose s * (k + 1).choose (τ - s)) =
        (k + 1 + n).choose τ := by
      rw [add_comm (k + 1) n, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hsub : (∑ s ∈ range (τ + 1), n.choose s * (k + 1).choose (τ - s)) =
          ∑ s ∈ range (n + 1), n.choose s * (k + 1).choose (τ - s) := by
        refine (Finset.sum_subset (Finset.range_mono (by omega : n + 1 ≤ τ + 1)) ?_).symm
        intro s _ hs_not
        have hns : n < s := Nat.not_lt.mp (by simpa [Finset.mem_range] using hs_not)
        rw [Nat.choose_eq_zero_of_lt hns, zero_mul]
      exact hsub.symm
    rw [hvand]
    apply Nat.mul_right_cancel (m := Nat.factorial n * Nat.factorial (τ - 1 - n))
    · positivity
    have hfac_τ : τ * (τ - 1).choose n * Nat.factorial n * Nat.factorial (τ - 1 - n) =
        Nat.factorial τ := by
      have hch := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ τ - 1)
      calc
        τ * (τ - 1).choose n * Nat.factorial n * Nat.factorial (τ - 1 - n)
          = τ * ((τ - 1).choose n * Nat.factorial n * Nat.factorial (τ - 1 - n)) := by ring
        _ = τ * Nat.factorial (τ - 1) := by rw [hch]
        _ = Nat.factorial τ := by
          obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : τ ≠ 0)
          exact (Nat.factorial_succ t).symm
    have hfac_lhs : (k + 1 + n).choose τ *
        (τ * (τ - 1).choose n * Nat.factorial (k + 1) * Nat.factorial (k + 1 + n - τ)) *
        (Nat.factorial n * Nat.factorial (τ - 1 - n)) =
        Nat.factorial (k + 1 + n) * Nat.factorial (k + 1) := by
      have hch := Nat.choose_mul_factorial_mul_factorial hτk
      calc
        (k + 1 + n).choose τ *
            (τ * (τ - 1).choose n * Nat.factorial (k + 1) * Nat.factorial (k + 1 + n - τ)) *
            (Nat.factorial n * Nat.factorial (τ - 1 - n))
          = (k + 1 + n).choose τ *
              (τ * (τ - 1).choose n * Nat.factorial n * Nat.factorial (τ - 1 - n)) *
              Nat.factorial (k + 1 + n - τ) * Nat.factorial (k + 1) := by ring
        _ = ((k + 1 + n).choose τ * Nat.factorial τ * Nat.factorial (k + 1 + n - τ)) *
              Nat.factorial (k + 1) := by rw [hfac_τ]
        _ = Nat.factorial (k + 1 + n) * Nat.factorial (k + 1) := by rw [hch]
    have hfac_rhs : (k + 1 + n).choose n * k.choose (τ - 1 - n) *
        ((k + 1) * Nat.factorial (k + 1) * Nat.factorial (k + 1 + n - τ)) *
        (Nat.factorial n * Nat.factorial (τ - 1 - n)) =
        Nat.factorial (k + 1 + n) * Nat.factorial (k + 1) := by
      have hch1 := Nat.choose_mul_factorial_mul_factorial (by omega : n ≤ k + 1 + n)
      have hsub1 : k + 1 + n - n = k + 1 := by omega
      rw [hsub1] at hch1
      have hch2 := Nat.choose_mul_factorial_mul_factorial (by omega : τ - 1 - n ≤ k)
      have hsub2 : k - (τ - 1 - n) = k + 1 + n - τ := by omega
      rw [hsub2] at hch2
      have hk1 : (k + 1) * Nat.factorial k = Nat.factorial (k + 1) := (Nat.factorial_succ k).symm
      calc
        (k + 1 + n).choose n * k.choose (τ - 1 - n) *
            ((k + 1) * Nat.factorial (k + 1) * Nat.factorial (k + 1 + n - τ)) *
            (Nat.factorial n * Nat.factorial (τ - 1 - n))
          = ((k + 1 + n).choose n * Nat.factorial n * Nat.factorial (k + 1)) *
              (k.choose (τ - 1 - n) * Nat.factorial (τ - 1 - n) *
                Nat.factorial (k + 1 + n - τ)) * (k + 1) := by ring
        _ = Nat.factorial (k + 1 + n) * Nat.factorial k * (k + 1) := by rw [hch1, hch2]
        _ = Nat.factorial (k + 1 + n) * ((k + 1) * Nat.factorial k) := by ring
        _ = Nat.factorial (k + 1 + n) * Nat.factorial (k + 1) := by rw [hk1]
    rw [hfac_lhs, hfac_rhs]
  · have hzero1 : (k + 1 + n).choose n * k.choose (τ - 1 - n) = 0 := by
      rw [Nat.choose_eq_zero_of_lt (by omega : k < τ - 1 - n), mul_zero]
    rw [hzero1]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hs_le : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    rw [Nat.choose_eq_zero_of_lt (by omega : k < τ - 1 - s), zero_mul, zero_mul]

private lemma state_sum_eq_discDelayPoly {p : ℝ} (hp : 0 < p) {τ : ℕ} (hτ : 1 ≤ τ) (k : ℕ) :
    (Real.sqrt p) ^ (τ - 1) *
        ∑ r ∈ range τ, (k.choose r : ℝ) * (-Real.sqrt p) ^ (k - r) *
          ((Real.sqrt p)⁻¹ - Real.sqrt p) ^ r * (τ.choose (r + 1) : ℝ) =
      discDelayPoly τ (k + 1) (Real.sqrt p) := by
  have hξ : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have hneg1 : (-1 : ℝ) ≠ 0 := by norm_num
  rw [discDelayPoly_def, Finset.mul_sum]
  have hexpand : (∑ r ∈ range τ, (Real.sqrt p) ^ (τ - 1) *
        ((k.choose r : ℝ) * (-Real.sqrt p) ^ (k - r) *
          ((Real.sqrt p)⁻¹ - Real.sqrt p) ^ r * (τ.choose (r + 1) : ℝ))) =
      ∑ r ∈ range τ, ∑ j ∈ range (r + 1),
        ((k.choose r * τ.choose (r + 1) * r.choose j : ℕ) : ℝ) *
          ((-Real.sqrt p) ^ (k - r) * (Real.sqrt p) ^ (τ - r - 1) *
            (-(Real.sqrt p) ^ 2) ^ j) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrτ : r < τ := Finset.mem_range.mp hr
    have hpow_ξ : (Real.sqrt p) ^ (τ - 1) * ((Real.sqrt p)⁻¹ - Real.sqrt p) ^ r =
        (1 - (Real.sqrt p) ^ 2) ^ r * (Real.sqrt p) ^ (τ - r - 1) := by
      have hexp : (τ - 1) = (τ - r - 1) + r := by omega
      calc
        (Real.sqrt p) ^ (τ - 1) * ((Real.sqrt p)⁻¹ - Real.sqrt p) ^ r
          = (Real.sqrt p) ^ (τ - r - 1) *
              ((Real.sqrt p) ^ r * ((Real.sqrt p)⁻¹ - Real.sqrt p) ^ r) := by
            rw [hexp, pow_add]
            ring
        _ = (Real.sqrt p) ^ (τ - r - 1) *
              (Real.sqrt p * ((Real.sqrt p)⁻¹ - Real.sqrt p)) ^ r := by
            rw [← mul_pow]
        _ = (Real.sqrt p) ^ (τ - r - 1) * (1 - (Real.sqrt p) ^ 2) ^ r := by
            congr 2
            field_simp [hξ]
        _ = (1 - (Real.sqrt p) ^ 2) ^ r * (Real.sqrt p) ^ (τ - r - 1) := by ring
    have hbinom : (1 - (Real.sqrt p) ^ 2) ^ r =
        ∑ j ∈ range (r + 1), (r.choose j : ℝ) * (-(Real.sqrt p) ^ 2) ^ j := by
      rw [sub_eq_add_neg, add_comm, add_pow]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [mul_comm]
    calc
      (Real.sqrt p) ^ (τ - 1) *
          ((k.choose r : ℝ) * (-Real.sqrt p) ^ (k - r) *
            ((Real.sqrt p)⁻¹ - Real.sqrt p) ^ r * (τ.choose (r + 1) : ℝ))
        = (k.choose r : ℝ) * (τ.choose (r + 1) : ℝ) * (-Real.sqrt p) ^ (k - r) *
            ((Real.sqrt p) ^ (τ - 1) * ((Real.sqrt p)⁻¹ - Real.sqrt p) ^ r) := by ring
      _ = (k.choose r : ℝ) * (τ.choose (r + 1) : ℝ) * (-Real.sqrt p) ^ (k - r) *
            ((1 - (Real.sqrt p) ^ 2) ^ r * (Real.sqrt p) ^ (τ - r - 1)) := by rw [hpow_ξ]
      _ = ((k.choose r : ℝ) * (τ.choose (r + 1) : ℝ) * (-Real.sqrt p) ^ (k - r) *
            (Real.sqrt p) ^ (τ - r - 1)) *
            ∑ j ∈ range (r + 1), (r.choose j : ℝ) * (-(Real.sqrt p) ^ 2) ^ j := by
          rw [hbinom]; ring
      _ = ∑ j ∈ range (r + 1),
            ((k.choose r * τ.choose (r + 1) * r.choose j : ℕ) : ℝ) *
              ((-Real.sqrt p) ^ (k - r) * (Real.sqrt p) ^ (τ - r - 1) *
                (-(Real.sqrt p) ^ 2) ^ j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          push_cast
          ring
  rw [hexpand]
  let S := (range τ).sigma (fun r ↦ range (r + 1))
  have hsigma : (∑ r ∈ range τ, ∑ j ∈ range (r + 1),
        ((k.choose r * τ.choose (r + 1) * r.choose j : ℕ) : ℝ) *
          ((-Real.sqrt p) ^ (k - r) * (Real.sqrt p) ^ (τ - r - 1) *
            (-(Real.sqrt p) ^ 2) ^ j)) =
      ∑ x ∈ S, ((k.choose x.1 * τ.choose (x.1 + 1) * x.1.choose x.2 : ℕ) : ℝ) *
        ((-Real.sqrt p) ^ (k - x.1) * (Real.sqrt p) ^ (τ - x.1 - 1) *
          (-(Real.sqrt p) ^ 2) ^ x.2) :=
    Finset.sum_sigma' (range τ) (fun r ↦ range (r + 1)) _
  rw [hsigma]
  have hmaps : ∀ x ∈ S, τ - 1 - x.1 + x.2 ∈ range τ := by
    intro x hx
    simp only [S, Finset.mem_sigma, Finset.mem_range] at hx
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnτ : n < τ := Finset.mem_range.mp hn
  have hmono : ∀ x ∈ S.filter (fun x ↦ τ - 1 - x.1 + x.2 = n),
      x.1 ≤ k →
      (-Real.sqrt p) ^ (k - x.1) * (Real.sqrt p) ^ (τ - x.1 - 1) *
          (-(Real.sqrt p) ^ 2) ^ x.2 =
        (-Real.sqrt p) ^ (((k + 1 : ℕ) : ℤ) - (τ : ℤ)) * (-(Real.sqrt p) ^ 2) ^ n := by
    intro x hx hxk
    simp only [S, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hx
    rcases hx with ⟨⟨hrτ, hjr⟩, hfib⟩
    have := hnτ
    rw [neg_pow (Real.sqrt p), neg_pow ((Real.sqrt p) ^ 2),
      neg_eq_neg_one_mul (Real.sqrt p), mul_zpow, neg_pow ((Real.sqrt p) ^ 2)]
    rw [← pow_mul, ← pow_mul]
    rw [← zpow_natCast (-1 : ℝ), ← zpow_natCast (-1 : ℝ), ← zpow_natCast (-1 : ℝ),
      ← zpow_natCast (Real.sqrt p), ← zpow_natCast (Real.sqrt p), ← zpow_natCast (Real.sqrt p),
      ← zpow_natCast (Real.sqrt p)]
    have hmul_lhs : ((-1 : ℝ) ^ ((k - x.1 : ℕ) : ℤ) * (Real.sqrt p) ^ ((k - x.1 : ℕ) : ℤ)) *
        (Real.sqrt p) ^ ((τ - x.1 - 1 : ℕ) : ℤ) *
        ((-1 : ℝ) ^ (x.2 : ℤ) * (Real.sqrt p) ^ ((2 * x.2 : ℕ) : ℤ)) =
        (-1 : ℝ) ^ (((k - x.1 : ℕ) : ℤ) + (x.2 : ℤ)) *
          (Real.sqrt p) ^ (((k - x.1 : ℕ) : ℤ) + ((τ - x.1 - 1 : ℕ) : ℤ) +
            ((2 * x.2 : ℕ) : ℤ)) := by
      rw [zpow_add₀ hneg1, zpow_add₀ hξ, zpow_add₀ hξ]
      ring
    have hmul_rhs : ((-1 : ℝ) ^ (((k + 1 : ℕ) : ℤ) - (τ : ℤ)) *
        (Real.sqrt p) ^ (((k + 1 : ℕ) : ℤ) - (τ : ℤ))) *
        ((-1 : ℝ) ^ (n : ℤ) * (Real.sqrt p) ^ ((2 * n : ℕ) : ℤ)) =
        (-1 : ℝ) ^ ((((k + 1 : ℕ) : ℤ) - (τ : ℤ)) + (n : ℤ)) *
          (Real.sqrt p) ^ ((((k + 1 : ℕ) : ℤ) - (τ : ℤ)) + ((2 * n : ℕ) : ℤ)) := by
      rw [zpow_add₀ hneg1, zpow_add₀ hξ]
      ring
    rw [hmul_lhs, hmul_rhs]
    have he1 : ((k - x.1 : ℕ) : ℤ) + (x.2 : ℤ) =
        (((k + 1 : ℕ) : ℤ) - (τ : ℤ)) + (n : ℤ) := by omega
    have he2 : ((k - x.1 : ℕ) : ℤ) + ((τ - x.1 - 1 : ℕ) : ℤ) + ((2 * x.2 : ℕ) : ℤ) =
        (((k + 1 : ℕ) : ℤ) - (τ : ℤ)) + ((2 * n : ℕ) : ℤ) := by omega
    rw [he1, he2]
  have hfib_sum : (∑ x ∈ S.filter (fun x ↦ τ - 1 - x.1 + x.2 = n),
        ((k.choose x.1 * τ.choose (x.1 + 1) * x.1.choose x.2 : ℕ) : ℝ) *
          ((-Real.sqrt p) ^ (k - x.1) * (Real.sqrt p) ^ (τ - x.1 - 1) *
            (-(Real.sqrt p) ^ 2) ^ x.2)) =
      (((∑ x ∈ S.filter (fun x ↦ τ - 1 - x.1 + x.2 = n),
          k.choose x.1 * τ.choose (x.1 + 1) * x.1.choose x.2 : ℕ) : ℝ)) *
        ((-Real.sqrt p) ^ (((k + 1 : ℕ) : ℤ) - (τ : ℤ)) * (-(Real.sqrt p) ^ 2) ^ n) := by
    rw [Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    by_cases hxk : x.1 ≤ k
    · rw [hmono x hx hxk]
    · rw [Nat.choose_eq_zero_of_lt (by omega : k < x.1)]
      simp
  rw [hfib_sum]
  have hbij_nat : (∑ x ∈ S.filter (fun x ↦ τ - 1 - x.1 + x.2 = n),
        k.choose x.1 * τ.choose (x.1 + 1) * x.1.choose x.2) =
      ∑ s ∈ range (n + 1),
        k.choose (τ - 1 - s) * τ.choose (τ - s) * (τ - 1 - s).choose (n - s) := by
    refine Finset.sum_bij (fun x _ ↦ τ - 1 - x.1) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [S, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hx
      exact Finset.mem_range.mpr (by omega)
    · rintro ⟨r₁, j₁⟩ hx₁ ⟨r₂, j₂⟩ hx₂ heq
      simp only [S, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hx₁ hx₂
      dsimp at heq
      have := hnτ
      simp only [Sigma.mk.inj_iff]
      exact ⟨by omega, heq_of_eq (by omega)⟩
    · intro s hs
      have hs_le : s ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      refine ⟨⟨τ - 1 - s, n - s⟩, ?_, by dsimp; omega⟩
      simp only [S, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range]
      omega
    · intro x hx
      simp only [S, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hx
      have h1 : τ - 1 - (τ - 1 - x.1) = x.1 := by omega
      have h2 : τ - (τ - 1 - x.1) = x.1 + 1 := by omega
      have h3 : n - (τ - 1 - x.1) = x.2 := by omega
      rw [h1, h2, h3]
  rw [hbij_nat, vandermonde_delay_choose_sum k τ n hnτ]
  have hsub : k + 1 - 1 = k := rfl
  have hτn : τ - 1 - n = τ - n - 1 := by omega
  rw [hsub, hτn]
  push_cast
  ring

private lemma discStateTildeF_pow_sum {p : ℝ} (hp : 0 < p) {τ : ℕ} (hτ : 1 ≤ τ) (k : ℕ) :
    (1 - p) * (Real.sqrt p) ^ (τ - 1) *
        ∑ i : Fin τ, ∑ j : Fin τ, (discStateTildeF p τ ^ k) i j =
      discDelayMarkov p τ (k + 1) := by
  have hcomm : Commute ((-Real.sqrt p) • (1 : Matrix (Fin τ) (Fin τ) ℝ))
      (((Real.sqrt p)⁻¹ - Real.sqrt p) • upperNilpotent τ) :=
    Commute.smul_left (Commute.smul_right (Commute.one_left _) _) _
  have hpow : discStateTildeF p τ ^ k =
      ∑ r ∈ range (k + 1),
        (k.choose r : ℝ) • (((-Real.sqrt p) ^ (k - r) *
          ((Real.sqrt p)⁻¹ - Real.sqrt p) ^ r) • (upperNilpotent τ ^ r)) := by
    rw [discStateTildeF, add_comm, hcomm.symm.add_pow]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.natCast_apply,
      smul_eq_mul, smul_pow, one_pow, apply_ite (Nat.cast : ℕ → ℝ), Nat.cast_zero,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  rw [hpow, discDelayMarkov_succ]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hswap : (∑ i : Fin τ, ∑ j : Fin τ, ∑ r ∈ range (k + 1),
        (k.choose r : ℝ) * ((-Real.sqrt p) ^ (k - r) *
          ((Real.sqrt p)⁻¹ - Real.sqrt p) ^ r * (upperNilpotent τ ^ r) i j)) =
      ∑ r ∈ range (k + 1),
        (k.choose r : ℝ) * (-Real.sqrt p) ^ (k - r) *
          ((Real.sqrt p)⁻¹ - Real.sqrt p) ^ r * (τ.choose (r + 1) : ℝ) := by
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hpull : (∑ j : Fin τ, ∑ i : Fin τ,
          (k.choose r : ℝ) * ((-Real.sqrt p) ^ (k - r) *
            ((Real.sqrt p)⁻¹ - Real.sqrt p) ^ r * (upperNilpotent τ ^ r) i j)) =
        (k.choose r : ℝ) * (-Real.sqrt p) ^ (k - r) *
          ((Real.sqrt p)⁻¹ - Real.sqrt p) ^ r *
          ∑ i : Fin τ, ∑ j : Fin τ, (upperNilpotent τ ^ r) i j := by
      rw [Finset.sum_comm]
      simp_rw [← mul_assoc, ← Finset.mul_sum]
    rw [hpull, sum_upperNilpotent_pow]
  rw [hswap]
  have htrunc : (∑ r ∈ range (k + 1),
        (k.choose r : ℝ) * (-Real.sqrt p) ^ (k - r) *
          ((Real.sqrt p)⁻¹ - Real.sqrt p) ^ r * (τ.choose (r + 1) : ℝ)) =
      ∑ r ∈ range τ,
        (k.choose r : ℝ) * (-Real.sqrt p) ^ (k - r) *
          ((Real.sqrt p)⁻¹ - Real.sqrt p) ^ r * (τ.choose (r + 1) : ℝ) := by
    have h1 : (∑ r ∈ range (k + 1),
          (k.choose r : ℝ) * (-Real.sqrt p) ^ (k - r) *
            ((Real.sqrt p)⁻¹ - Real.sqrt p) ^ r * (τ.choose (r + 1) : ℝ)) =
        ∑ r ∈ range (k + τ + 1),
          (k.choose r : ℝ) * (-Real.sqrt p) ^ (k - r) *
            ((Real.sqrt p)⁻¹ - Real.sqrt p) ^ r * (τ.choose (r + 1) : ℝ) := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun r _ hr ↦ ?_
      have hkr : k < r := Nat.not_lt.mp (by simpa [Finset.mem_range] using hr)
      rw [Nat.choose_eq_zero_of_lt hkr, Nat.cast_zero, zero_mul, zero_mul, zero_mul]
    have h2 : (∑ r ∈ range τ,
          (k.choose r : ℝ) * (-Real.sqrt p) ^ (k - r) *
            ((Real.sqrt p)⁻¹ - Real.sqrt p) ^ r * (τ.choose (r + 1) : ℝ)) =
        ∑ r ∈ range (k + τ + 1),
          (k.choose r : ℝ) * (-Real.sqrt p) ^ (k - r) *
            ((Real.sqrt p)⁻¹ - Real.sqrt p) ^ r * (τ.choose (r + 1) : ℝ) := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun r _ hr ↦ ?_
      have hτr : τ < r + 1 := Nat.not_lt.mp (by simpa [Finset.mem_range] using hr)
      rw [Nat.choose_eq_zero_of_lt hτr, Nat.cast_zero, mul_zero]
    rw [h1, h2]
  rw [htrunc, mul_assoc, state_sum_eq_discDelayPoly hp hτ k]

/-- All Markov parameters `H F^k G = discDelayMarkov p τ (k + 1)` of the discrete Laguerre
state-space realization `(F, G, H, J)` (`\eqref{eq:dstate_laguerre}`) for `0 < p`, `1 ≤ τ`, and
every `k : ℕ`. -/
theorem markovParam_discState {p : ℝ} (hp : 0 < p) {τ : ℕ} (hτ : 1 ≤ τ) (k : ℕ) :
    Matrix.markovParam (discStateF p τ) (discStateG p τ) (discStateH p τ) k =
      discDelayMarkov p τ (k + 1) := by
  rw [Matrix.markovParam_def, dotProduct]
  simp only [Matrix.mulVec, dotProduct, discStateH, discStateG]
  have hsum : (∑ i : Fin τ, (Real.sqrt p) ^ i.1 *
        ∑ j : Fin τ, (discStateF p τ ^ k) i j * ((1 - p) * (Real.sqrt p) ^ (τ - 1 - j.1))) =
      (1 - p) * (Real.sqrt p) ^ (τ - 1) *
        ∑ i : Fin τ, ∑ j : Fin τ, (discStateTildeF p τ ^ k) i j := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp : j.1 + (τ - 1 - j.1) = τ - 1 := by omega
    calc
      (Real.sqrt p) ^ i.1 *
          ((discStateF p τ ^ k) i j * ((1 - p) * (Real.sqrt p) ^ (τ - 1 - j.1)))
        = ((Real.sqrt p) ^ i.1 * (discStateF p τ ^ k) i j) *
            ((1 - p) * (Real.sqrt p) ^ (τ - 1 - j.1)) := by ring
      _ = ((discStateTildeF p τ ^ k) i j * (Real.sqrt p) ^ j.1) *
            ((1 - p) * (Real.sqrt p) ^ (τ - 1 - j.1)) := by
          rw [discStateF_pow_conj hp τ k i j]
      _ = (1 - p) * ((Real.sqrt p) ^ j.1 * (Real.sqrt p) ^ (τ - 1 - j.1)) *
            (discStateTildeF p τ ^ k) i j := by ring
      _ = (1 - p) * (Real.sqrt p) ^ (τ - 1) * (discStateTildeF p τ ^ k) i j := by
          rw [← pow_add, hexp]
  rw [hsum, discStateTildeF_pow_sum hp hτ k]

/-- First Markov parameter `H G = (1 - p) τ √p^{τ - 1} = h_1` of `(F, G, H, J)`. -/
theorem markovParam_discState_zero {p : ℝ} (hp : 0 < p) {τ : ℕ} (hτ : 1 ≤ τ) :
    Matrix.markovParam (discStateF p τ) (discStateG p τ) (discStateH p τ) 0 =
      discDelayMarkov p τ 1 :=
  markovParam_discState hp hτ 0

/-! ### 3. Hankel Matrices and Rank Results (`\label{th:Markov}`) -/

/-- Unshifted `n × n` Hankel matrix `(ℋ_n)_{i,j} = h_{i+j}` (`closed_delay.tex:225-230`). -/
def hankelMatrix (h : ℕ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ h (i.1 + j.1)

/-- Shifted `n × n` Hankel matrix `(ℋ_n^{(1)})_{i,j} = h_{i+j+1}` starting at `h_1`. -/
def shiftedHankelMatrix (h : ℕ → ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ h (i.1 + j.1 + 1)

/-- Entrywise evaluation of `shiftedHankelMatrix`. -/
@[simp] theorem shiftedHankelMatrix_apply (h : ℕ → ℝ) (n : ℕ) (i j : Fin n) :
    shiftedHankelMatrix h n i j = h (i.1 + j.1 + 1) := rfl

private lemma matrix_rank_eq_iff_det_ne_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A.rank = n ↔ A.det ≠ 0 := by
  constructor
  · intro hrank hdet
    obtain ⟨v, hv0, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hker_mem : v ∈ LinearMap.ker A.mulVecLin := LinearMap.mem_ker.mpr hAv
    have hspan_le : Submodule.span ℝ ({v} : Set (Fin n → ℝ)) ≤ LinearMap.ker A.mulVecLin :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hker_mem)
    have hker_pos : 1 ≤ Module.finrank ℝ (LinearMap.ker A.mulVecLin) := by
      have h1 : Module.finrank ℝ (Submodule.span ℝ ({v} : Set (Fin n → ℝ))) = 1 :=
        finrank_span_singleton hv0
      linarith [Submodule.finrank_mono hspan_le]
    have hrn := A.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
    change A.rank + Module.finrank ℝ (LinearMap.ker A.mulVecLin) = n at hrn
    omega
  · intro hdet
    simpa [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet

/-- Full rank characterization for the continuous-time Hankel matrix `ℋ_n(κ)`:
`rank ℋ_n(κ) = n ↔ det ℋ_n(κ) ≠ 0`. -/
theorem rank_hankelMatrix_contDelayMarkov_iff (κ : ℝ) (n : ℕ) :
    (hankelMatrix (contDelayMarkov κ) n).rank = n ↔
      (hankelMatrix (contDelayMarkov κ) n).det ≠ 0 :=
  matrix_rank_eq_iff_det_ne_zero _

/-- **Errata counterexample 1 (`\label{th:Markov}` continuous time at `κ = 0`)**: when `τ = 0`
(`κ = 0`), `h_0(0) = 1` and `h_k(0) = 0` for `k ≥ 1`, so `det ℋ_2(0) = 0` and `rank ℋ_2(0) ≠ 2`. -/
theorem rank_hankelMatrix_contDelayMarkov_two_zero_counterexample :
    (hankelMatrix (contDelayMarkov 0) 2).det = 0 ∧
      (hankelMatrix (contDelayMarkov 0) 2).rank ≠ 2 := by
  have hdet : (hankelMatrix (contDelayMarkov 0) 2).det = 0 := by
    rw [Matrix.det_fin_two]
    simp [hankelMatrix, contDelayMarkov_def, laguerreNegOne_two]
  refine ⟨hdet, ?_⟩
  rw [ne_eq, rank_hankelMatrix_contDelayMarkov_iff]
  simp [hdet]

/-- **Errata counterexample 2 (`\label{th:Markov}` continuous time at `κ = 2`)**: for any `p > 0`
and positive delay `τ = 1 / p > 0` (`κ = 2 p τ = 2`), `det ℋ_2(2) = 0` and `rank ℋ_2(2) ≠ 2`. -/
theorem rank_hankelMatrix_contDelayMarkov_two_pos_counterexample :
    (hankelMatrix (contDelayMarkov 2) 2).det = 0 ∧
      (hankelMatrix (contDelayMarkov 2) 2).rank ≠ 2 := by
  have hdet : (hankelMatrix (contDelayMarkov 2) 2).det = 0 := by
    rw [Matrix.det_fin_two]
    simp only [hankelMatrix, Matrix.of_apply, Fin.val_zero, Fin.val_one, Nat.add_zero,
      Nat.zero_add, Nat.reduceAdd, contDelayMarkov_zero, contDelayMarkov_one, contDelayMarkov_two]
    norm_num
    ring
  refine ⟨hdet, ?_⟩
  rw [ne_eq, rank_hankelMatrix_contDelayMarkov_iff]
  simp [hdet]

/-- **Errata counterexample 3 (`\label{th:Markov}` discrete time at `τ = 1, n = 2`)**: for `τ = 1`,
`n = 2` (`τ ≤ n`), and `0 < p < 1`, the unshifted Hankel matrix starting at `h_0` has
`det ℋ_2 = -(1 - p) ≠ 0`, so `rank ℋ_2 = 2 ≠ 1 = τ`. -/
theorem rank_hankelMatrix_discDelayMarkov_one_two_counterexample
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    (hankelMatrix (discDelayMarkov p 1) 2).det = -(1 - p) ∧
      (hankelMatrix (discDelayMarkov p 1) 2).rank = 2 := by
  have h2 : discDelayMarkov p 1 2 = -(1 - p) * Real.sqrt p := by
    rw [discDelayMarkov_succ, discDelayPoly_def, Finset.range_one, Finset.sum_singleton]
    have hexp : ((2 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = 1 := by norm_num
    rw [hexp, zpow_one]
    norm_num
    ring
  have hdet : (hankelMatrix (discDelayMarkov p 1) 2).det = -(1 - p) := by
    rw [Matrix.det_fin_two]
    simp only [hankelMatrix, Matrix.of_apply, Fin.val_zero, Fin.val_one, Nat.add_zero,
      Nat.zero_add, Nat.reduceAdd, discDelayMarkov_zero, pow_one,
      discDelayMarkov_one hp0 (le_rfl), Nat.cast_one, Nat.sub_self, pow_zero, mul_one, h2]
    have hsq : Real.sqrt p * Real.sqrt p = p := Real.mul_self_sqrt hp0.le
    calc
      Real.sqrt p * (-(1 - p) * Real.sqrt p) - (1 - p) * (1 - p)
        = -(1 - p) * (Real.sqrt p * Real.sqrt p) - (1 - p) * (1 - p) := by ring
      _ = -(1 - p) * p - (1 - p) * (1 - p) := by rw [hsq]
      _ = -(1 - p) := by ring
  refine ⟨hdet, ?_⟩
  have hdet_ne : (hankelMatrix (discDelayMarkov p 1) 2).det ≠ 0 := by
    rw [hdet]
    linarith
  exact (matrix_rank_eq_iff_det_ne_zero _).mpr hdet_ne

end Papers.arxiv_2306_11805

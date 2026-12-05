module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanzhong Li, Lvzhou Li, "Derandomization
   of quantum algorithm for triangle finding", arXiv:2309.13268,
   https://arxiv.org/abs/2309.13268, DOI: https://doi.org/10.1016/j.ic.2025.105295. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13268.SecularWalk
public import Papers.arxiv_2309_13268.VertexWalk
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Layer 1 Invariant Subspace, Even-`t₁` Counterexample, and Hahn Spectral Basis

This module formalizes Section 5.3 (`subsec:layer_1`, `main.tex:789-869`) of Guanzhong Li and
Lvzhou Li, *Derandomization of quantum algorithm for triangle finding* (`arXiv:2309.13268`):

* The 10-dimensional invariant subspace `ℋ₀` of the Johnson edge-walk on `G₁ = J(n, r)` with
  swap involution `S = diag(1, X, 1, X, 1, X, 1)` (`l1Swap`), orthonormal 4-column matrix `A`
  (`l1ColA`), initial state `|ψ₀⟩` (`l1Init`), target `|t⟩ = |e₄⟩` (`l1Target`), walk step
  `W = S (2 A A† - I)` (`l1Walk`), and check `C₁ = 2 |t⟩⟨t| - I` (`l1Check`).
* **Case-1 Counterexample to Literal Lemma 6 (`layer1_literal_even_t1_counterexample`,
  `layer1_even_t1_concrete_witness`)**: Whenever the nearest integer `t₁ = ⌊(π / 2) √(2 r)⌉`
  (`l1T1Literal r`) is even (occurring for infinitely many `r`, e.g., `r = 81` with `t₁ = 20`),
  `W^{t₁}` fixes a `(-1)`-eigenvector `v₋` of `W` overlapping `|e₄⟩` by `Ω(1 / r)`, forcing
  `p ≤ O(r / √n) → 0` for `n = r³` and refuting the literal asymptotic bound
  `p = 1 - O(1 / r + r / n)` of `main.tex:837-839`.
* **Repaired Lemma 6 (`layer1_success_amplitude_odd_t1`)**: Taking the odd step count
  `t₁ = l1T1Odd r = 2 ⌊(π / 4) √(2 r)⌋ + 1` keeps `W^{t₁} v = -v` on the `(-1)`-eigenspace and
  achieves `1 - 20000 * (1 / r + r / n) ≤ |⟨t | (W^{t₁} C₁)^{t₂} | ψ₀⟩|` for all `4 ≤ r` and
  `r + 4 ≤ n`, via exact degree-3 Hahn orthogonal polynomials for `A† S A` and
  `secular_walk_rounded_bound`.
-/

public section

namespace Papers.arxiv_2309_13268

open scoped InnerProductSpace BigOperators

/-! ### 1. 10D Layer-1 Invariant Subspace (`main.tex:789-835`) -/

/-- Swap permutation `S = diag(1, X, 1, X, 1, X, 1)` on the 10 basis states of `ℋ₀`
(`main.tex:803`): transposes `(1, 2)`, `(4, 5)`, `(7, 8)` and fixes `0, 3, 6, 9`. -/
@[expose] def l1SwapPerm : Equiv.Perm (Fin 10) where
  toFun i := match i.1 with
    | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3 | 4 => 5
    | 5 => 4 | 6 => 6 | 7 => 8 | 8 => 7 | _ => 9
  invFun i := match i.1 with
    | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3 | 4 => 5
    | 5 => 4 | 6 => 6 | 7 => 8 | 8 => 7 | _ => 9
  left_inv := by decide
  right_inv := by decide

/-- Unitary swap involution `S` on `ℂ¹⁰` (`main.tex:803`). -/
@[expose] noncomputable def l1Swap :
    EuclideanSpace ℂ (Fin 10) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 10) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ l1SwapPerm

/-- The 4 columns of `A` in `ℋ₀` (`main.tex:805-816`). -/
@[expose] noncomputable def l1ColA (n r : ℕ) (j : Fin 4) : EuclideanSpace ℂ (Fin 10) :=
  WithLp.toLp 2 fun i : Fin 10 ↦
    match j.1, i.1 with
    | 0, 0 => (Real.sqrt (((n : ℝ) - r - 3) / ((n : ℝ) - r)) : ℂ)
    | 0, 1 => (Real.sqrt (3 / ((n : ℝ) - r)) : ℂ)
    | 1, 2 => (Real.sqrt (((n : ℝ) - r - 2) / ((r : ℝ) * ((n : ℝ) - r))) : ℂ)
    | 1, 3 => (Real.sqrt ((((r : ℝ) - 1) * ((n : ℝ) - r - 2) + 2) /
        ((r : ℝ) * ((n : ℝ) - r))) : ℂ)
    | 1, 4 => (Real.sqrt (2 * ((r : ℝ) - 1) / ((r : ℝ) * ((n : ℝ) - r))) : ℂ)
    | 2, 5 => (Real.sqrt (2 * ((n : ℝ) - r - 1) / ((r : ℝ) * ((n : ℝ) - r))) : ℂ)
    | 2, 6 => (Real.sqrt ((((r : ℝ) - 2) * ((n : ℝ) - r - 1) + 2) /
        ((r : ℝ) * ((n : ℝ) - r))) : ℂ)
    | 2, 7 => (Real.sqrt (((r : ℝ) - 2) / ((r : ℝ) * ((n : ℝ) - r))) : ℂ)
    | 3, 8 => (Real.sqrt (3 / (r : ℝ)) : ℂ)
    | 3, 9 => (Real.sqrt (((r : ℝ) - 3) / (r : ℝ)) : ℂ)
    | _, _ => 0

theorem l1ColA_real (n r : ℕ) (j : Fin 4) (i : Fin 10) :
    l1ColA n r j i = ((l1ColA n r j i).re : ℂ) ∧ 0 ≤ (l1ColA n r j i).re := by
  fin_cases j <;> fin_cases i <;> simp [l1ColA, Real.sqrt_nonneg, div_nonneg]

theorem l1ColA_0_0 (n r : ℕ) :
    l1ColA n r 0 0 = (Real.sqrt (((n : ℝ) - r - 3) / ((n : ℝ) - r)) : ℂ) := rfl

theorem l1ColA_0_1 (n r : ℕ) : l1ColA n r 0 1 = (Real.sqrt (3 / ((n : ℝ) - r)) : ℂ) := rfl

theorem l1ColA_1_2 (n r : ℕ) :
    l1ColA n r 1 2 = (Real.sqrt (((n : ℝ) - r - 2) / ((r : ℝ) * ((n : ℝ) - r))) : ℂ) := rfl

theorem l1ColA_1_3 (n r : ℕ) : l1ColA n r 1 3 =
    (Real.sqrt ((((r : ℝ) - 1) * ((n : ℝ) - r - 2) + 2) / ((r : ℝ) * ((n : ℝ) - r))) : ℂ) := rfl

theorem l1ColA_1_4 (n r : ℕ) :
    l1ColA n r 1 4 = (Real.sqrt (2 * ((r : ℝ) - 1) / ((r : ℝ) * ((n : ℝ) - r))) : ℂ) := rfl

theorem l1ColA_2_5 (n r : ℕ) :
    l1ColA n r 2 5 = (Real.sqrt (2 * ((n : ℝ) - r - 1) / ((r : ℝ) * ((n : ℝ) - r))) : ℂ) := rfl

theorem l1ColA_2_6 (n r : ℕ) : l1ColA n r 2 6 =
    (Real.sqrt ((((r : ℝ) - 2) * ((n : ℝ) - r - 1) + 2) / ((r : ℝ) * ((n : ℝ) - r))) : ℂ) := rfl

theorem l1ColA_2_7 (n r : ℕ) :
    l1ColA n r 2 7 = (Real.sqrt (((r : ℝ) - 2) / ((r : ℝ) * ((n : ℝ) - r))) : ℂ) := rfl

theorem l1ColA_3_8 (n r : ℕ) : l1ColA n r 3 8 = (Real.sqrt (3 / (r : ℝ)) : ℂ) := rfl

theorem l1ColA_3_9 (n r : ℕ) :
    l1ColA n r 3 9 = (Real.sqrt (((r : ℝ) - 3) / (r : ℝ)) : ℂ) := rfl

/-- 4-dimensional column space `range(A) ⊆ ℂ¹⁰`. -/
@[expose] noncomputable def l1SubA (n r : ℕ) : Submodule ℂ (EuclideanSpace ℂ (Fin 10)) :=
  Submodule.span ℂ (Set.range (l1ColA n r))

/-- Initial state `|ψ₀⟩` in `ℋ₀` (`main.tex:820-833`). -/
@[expose] noncomputable def l1Init (n r : ℕ) : EuclideanSpace ℂ (Fin 10) :=
  let den : ℝ := (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)
  WithLp.toLp 2 fun i : Fin 10 ↦
    match i.1 with
    | 0 => (Real.sqrt ((((n : ℝ) - r - 1) * ((n : ℝ) - r - 2) * ((n : ℝ) - r - 3)) / den) : ℂ)
    | 1 => (Real.sqrt ((3 * ((n : ℝ) - r - 1) * ((n : ℝ) - r - 2)) / den) : ℂ)
    | 2 => (Real.sqrt ((3 * ((n : ℝ) - r - 1) * ((n : ℝ) - r - 2)) / den) : ℂ)
    | 3 => (Real.sqrt ((3 * ((n : ℝ) - r - 1) *
        (((r : ℝ) - 1) * ((n : ℝ) - r - 2) + 2)) / den) : ℂ)
    | 4 => (Real.sqrt ((6 * ((r : ℝ) - 1) * ((n : ℝ) - r - 1)) / den) : ℂ)
    | 5 => (Real.sqrt ((6 * ((r : ℝ) - 1) * ((n : ℝ) - r - 1)) / den) : ℂ)
    | 6 => (Real.sqrt ((3 * ((r : ℝ) - 1) *
        (((r : ℝ) - 2) * ((n : ℝ) - r - 1) + 2)) / den) : ℂ)
    | 7 => (Real.sqrt ((3 * ((r : ℝ) - 1) * ((r : ℝ) - 2)) / den) : ℂ)
    | 8 => (Real.sqrt ((3 * ((r : ℝ) - 1) * ((r : ℝ) - 2)) / den) : ℂ)
    | _ => (Real.sqrt ((((r : ℝ) - 1) * ((r : ℝ) - 2) * ((r : ℝ) - 3)) / den) : ℂ)

theorem l1Init_real (n r : ℕ) (i : Fin 10) :
    l1Init n r i = ((l1Init n r i).re : ℂ) ∧ 0 ≤ (l1Init n r i).re := by
  fin_cases i <;> simp [l1Init, Real.sqrt_nonneg]

theorem l1Init_0 (n r : ℕ) : l1Init n r 0 = (Real.sqrt ((((n : ℝ) - r - 1) * ((n : ℝ) - r - 2) *
    ((n : ℝ) - r - 3)) / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) : ℂ) := rfl

theorem l1Init_1 (n r : ℕ) : l1Init n r 1 = (Real.sqrt ((3 * ((n : ℝ) - r - 1) *
    ((n : ℝ) - r - 2)) / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) : ℂ) := rfl

theorem l1Init_2 (n r : ℕ) : l1Init n r 2 = (Real.sqrt ((3 * ((n : ℝ) - r - 1) *
    ((n : ℝ) - r - 2)) / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) : ℂ) := rfl

theorem l1Init_3 (n r : ℕ) : l1Init n r 3 = (Real.sqrt ((3 * ((n : ℝ) - r - 1) *
    (((r : ℝ) - 1) * ((n : ℝ) - r - 2) + 2)) /
      ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) : ℂ) := rfl

theorem l1Init_4 (n r : ℕ) : l1Init n r 4 = (Real.sqrt ((6 * ((r : ℝ) - 1) *
    ((n : ℝ) - r - 1)) / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) : ℂ) := rfl

theorem l1Init_5 (n r : ℕ) : l1Init n r 5 = (Real.sqrt ((6 * ((r : ℝ) - 1) *
    ((n : ℝ) - r - 1)) / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) : ℂ) := rfl

theorem l1Init_6 (n r : ℕ) : l1Init n r 6 = (Real.sqrt ((3 * ((r : ℝ) - 1) *
    (((r : ℝ) - 2) * ((n : ℝ) - r - 1) + 2)) /
      ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) : ℂ) := rfl

theorem l1Init_7 (n r : ℕ) : l1Init n r 7 = (Real.sqrt ((3 * ((r : ℝ) - 1) * ((r : ℝ) - 2)) /
    ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) : ℂ) := rfl

theorem l1Init_8 (n r : ℕ) : l1Init n r 8 = (Real.sqrt ((3 * ((r : ℝ) - 1) * ((r : ℝ) - 2)) /
    ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) : ℂ) := rfl

theorem l1Init_9 (n r : ℕ) : l1Init n r 9 = (Real.sqrt ((((r : ℝ) - 1) * ((r : ℝ) - 2) *
    ((r : ℝ) - 3)) / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) : ℂ) := rfl

/-- Target state `|t⟩ = |e₄⟩` (0-indexed coordinate `3`) in `ℋ₀` (`main.tex:835`). -/
@[expose] noncomputable def l1Target : EuclideanSpace ℂ (Fin 10) :=
  EuclideanSpace.single (3 : Fin 10) (1 : ℂ)

theorem norm_l1Target : ‖l1Target‖ = 1 := by
  rw [l1Target, EuclideanSpace.single, PiLp.norm_single, norm_one]

theorem l1Target_apply (i : Fin 10) : l1Target i = if i = 3 then 1 else 0 := by
  simp [l1Target, EuclideanSpace.single]

theorem inner_l1Target_left (x : EuclideanSpace ℂ (Fin 10)) : ⟪l1Target, x⟫_ℂ = x 3 := by
  rw [l1Target, EuclideanSpace.inner_single_left]; simp

theorem inner_l1Target_right (x : EuclideanSpace ℂ (Fin 10)) : ⟪x, l1Target⟫_ℂ = star (x 3) := by
  rw [l1Target, EuclideanSpace.inner_single_right]; simp

/-- Layer-1 quantum edge-walk step `W = S (2 A A† - I)` (`main.tex:801`). -/
@[expose] noncomputable def l1Walk (n r : ℕ) :
    EuclideanSpace ℂ (Fin 10) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 10) :=
  ((phaseShift (l1SubA n r) Real.pi).trans (negEquiv _)).trans l1Swap

theorem l1Walk_apply (n r : ℕ) (x : EuclideanSpace ℂ (Fin 10)) :
    l1Walk n r x = l1Swap (-(phaseShift (l1SubA n r) Real.pi x)) := by
  simp only [l1Walk, LinearIsometryEquiv.trans_apply, negEquiv_apply]

/-- Layer-1 checking reflection `C₁ = 2 |t⟩⟨t| - I` (`main.tex:848`). -/
@[expose] noncomputable def l1Check :
    EuclideanSpace ℂ (Fin 10) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin 10) :=
  (negEquiv _).trans (phaseShift (ℂ ∙ l1Target) Real.pi)

theorem l1Check_apply (x : EuclideanSpace ℂ (Fin 10)) :
    l1Check x = markedPhaseShift (ℂ ∙ l1Target) Real.pi (-x) := by
  rw [markedPhaseShift_apply, l1Check, LinearIsometryEquiv.trans_apply, negEquiv_apply,
    phaseShift_apply]

/-- Literal paper inner step count `t₁ = ⌊(π / 2) √(2 r)⌉` (`main.tex:838`). -/
@[expose] noncomputable def l1T1Literal (r : ℕ) : ℕ :=
  Int.toNat (round ((Real.pi / 2) * Real.sqrt (2 * (r : ℝ))))

/-- Repaired odd inner step count `t₁ = 2 ⌊(π / 4) √(2 r)⌋ + 1` (guarantees `Odd t₁`). -/
@[expose] noncomputable def l1T1Odd (r : ℕ) : ℕ :=
  2 * Nat.floor ((Real.pi / 4) * Real.sqrt (2 * (r : ℝ))) + 1

theorem l1T1Odd_bounds (r : ℕ) :
    (Real.pi / 2) * Real.sqrt (2 * (r : ℝ)) - 1 < (l1T1Odd r : ℝ) ∧
      (l1T1Odd r : ℝ) ≤ (Real.pi / 2) * Real.sqrt (2 * (r : ℝ)) + 1 := by
  have hfl := Nat.floor_le (by positivity : 0 ≤ (Real.pi / 4) * Real.sqrt (2 * (r : ℝ)))
  have hlt := Nat.lt_floor_add_one ((Real.pi / 4) * Real.sqrt (2 * (r : ℝ)))
  have hcast : (l1T1Odd r : ℝ) =
      2 * (Nat.floor ((Real.pi / 4) * Real.sqrt (2 * (r : ℝ))) : ℝ) + 1 := by
    simp only [l1T1Odd]; push_cast; ring
  rw [hcast]; constructor <;> linarith only [hfl, hlt]

/-- Outer step count `t₂ = ⌊(π / 4) √(n / (3 r))⌉` (`main.tex:838`). -/
@[expose] noncomputable def l1T2 (n r : ℕ) : ℕ :=
  Int.toNat (round ((Real.pi / 4) * Real.sqrt ((n : ℝ) / (3 * (r : ℝ)))))

theorem l1T2_le (n r : ℕ) :
    (l1T2 n r : ℝ) ≤ (Real.pi / 4) * Real.sqrt ((n : ℝ) / (3 * (r : ℝ))) + 1 := by
  set x : ℝ := (Real.pi / 4) * Real.sqrt ((n : ℝ) / (3 * (r : ℝ)))
  have hx : 0 ≤ x := by positivity
  have hr_nn : (0 : ℤ) ≤ round x := by rw [round_eq]; exact Int.floor_nonneg.mpr (by linarith)
  have hcast : (l1T2 n r : ℝ) = (round x : ℝ) := by
    rw [l1T2, ← Int.cast_natCast, Int.toNat_of_nonneg hr_nn]
  have habs := abs_le.mp (abs_sub_round x)
  linarith only [hcast, habs.1]

/-- Exact marked fraction `ε₁ = |⟨t | ψ₀⟩|²` in Layer 1 (`main.tex:825, 835`). -/
@[expose] noncomputable def l1Eps (n r : ℕ) : ℝ :=
  (3 * ((n : ℝ) - r - 1) * (((r : ℝ) - 1) * ((n : ℝ) - r - 2) + 2)) /
    ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))

theorem l1Eps_pos {n r : ℕ} (hr : 4 ≤ r) (hn : r + 4 ≤ n) : 0 < l1Eps n r := by
  have hrR : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hnR : (r : ℝ) + 4 ≤ (n : ℝ) := by exact_mod_cast hn
  have : (0 : ℝ) < (n : ℝ) := by linarith only [hrR, hnR]
  have : (0 : ℝ) < (n : ℝ) - 1 := by linarith only [hrR, hnR]
  have : (0 : ℝ) < (n : ℝ) - 2 := by linarith only [hrR, hnR]
  have : (0 : ℝ) < (n : ℝ) - r - 1 := by linarith only [hnR]
  have : (0 : ℝ) < (n : ℝ) - r - 2 := by linarith only [hnR]
  have : (0 : ℝ) < (r : ℝ) - 1 := by linarith only [hrR]
  simp only [l1Eps]; positivity

theorem l1Eps_div_three_r_div_n {n r : ℕ} (hr : 0 < r) (hn : 3 ≤ n) :
    l1Eps n r / (3 * (r : ℝ) / (n : ℝ)) =
      ((n : ℝ) - r - 1) * (((r : ℝ) - 1) * ((n : ℝ) - r - 2) + 2) /
        ((r : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
  have hr0 : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith only [hnR]
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith only [hnR]
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith only [hnR]
  simp only [l1Eps]; field_simp [hr0.ne', hn0.ne', hn1.ne', hn2.ne']

theorem inner_l1Init_l1Target (n r : ℕ) :
    ⟪l1Init n r, l1Target⟫_ℂ = (Real.sqrt (l1Eps n r) : ℂ) := by
  rw [inner_l1Target_right]; simp [l1Init, l1Eps, Complex.conj_ofReal]

private theorem l1Swap_apply (x : EuclideanSpace ℂ (Fin 10)) (i : Fin 10) :
    (l1Swap x).ofLp i = x.ofLp (l1SwapPerm i) := by
  change x.ofLp (l1SwapPerm.symm i) = x.ofLp (l1SwapPerm i)
  rfl

/-- The Layer-1 swap operator `l1Swap` is an involution (`S² = I`). -/
theorem l1Swap_invol (x : EuclideanSpace ℂ (Fin 10)) :
    l1Swap (l1Swap x) = x := by
  ext i; rw [l1Swap_apply, l1Swap_apply]
  exact congrArg x.ofLp (by fin_cases i <;> rfl)

/-- The target vector `|t⟩ = |e₄⟩` is fixed by `l1Swap`. -/
theorem l1Swap_target : l1Swap l1Target = l1Target := by
  ext i; rw [l1Swap_apply]; fin_cases i <;> simp [l1Target, l1SwapPerm, EuclideanSpace.single]

/-- The initial state `|ψ₀⟩` is fixed by `l1Swap`. -/
theorem l1Swap_init (n r : ℕ) : l1Swap (l1Init n r) = l1Init n r := by
  ext i; rw [l1Swap_apply]; fin_cases i <;> simp [l1Init, l1SwapPerm]

/-- Unnormalized hypergeometric stationary weights `π(j)` for the 4-state Layer-1 Markov chain. -/
@[expose] def l1Pi (n r : ℝ) (j : Fin 4) : ℝ :=
  match j.1 with
  | 0 => (n - r) * (n - r - 1) * (n - r - 2)
  | 1 => 3 * r * (n - r) * (n - r - 1)
  | 2 => 3 * r * (r - 1) * (n - r)
  | _ => r * (r - 1) * (r - 2)

theorem l1Pi_zero (n r : ℝ) : l1Pi n r 0 = (n - r) * (n - r - 1) * (n - r - 2) := rfl

theorem l1Pi_one (n r : ℝ) : l1Pi n r 1 = 3 * r * (n - r) * (n - r - 1) := rfl

theorem l1Pi_two (n r : ℝ) : l1Pi n r 2 = 3 * r * (r - 1) * (n - r) := rfl

theorem l1Pi_three (n r : ℝ) : l1Pi n r 3 = r * (r - 1) * (r - 2) := rfl

/-- The 4 columns `l1ColA n r j` form an orthonormal system in `ℂ¹⁰`. -/
theorem l1ColA_orthonormal {n r : ℕ} (hr : 4 ≤ r) (hn : r + 4 ≤ n) :
    (∀ j : Fin 4, ‖l1ColA n r j‖ = 1) ∧
    (∀ j k : Fin 4, j ≠ k → ⟪l1ColA n r j, l1ColA n r k⟫_ℂ = 0) := by
  have hrR : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hnR : (r : ℝ) + 4 ≤ (n : ℝ) := by exact_mod_cast hn
  have hr0 : (0 : ℝ) < (r : ℝ) := by linarith only [hrR]
  have hnr : (0 : ℝ) < (n : ℝ) - r := by linarith only [hnR]
  have hnr2 : (0 : ℝ) < (n : ℝ) - r - 2 := by linarith only [hnR]
  have hnr3 : (0 : ℝ) < (n : ℝ) - r - 3 := by linarith only [hnR]
  have hnr1 : (0 : ℝ) < (n : ℝ) - r - 1 := by linarith only [hnR]
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by linarith only [hrR]
  have hr2 : (0 : ℝ) < (r : ℝ) - 2 := by linarith only [hrR]
  have hr3 : (0 : ℝ) < (r : ℝ) - 3 := by linarith only [hrR]
  constructor
  · intro j
    have hsq : ‖l1ColA n r j‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
        Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
        Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
        Fin.sum_univ_two]
      fin_cases j <;>
        simp only [l1ColA, Fin.val_zero, Fin.val_one, Fin.val_castSucc, Fin.val_last,
          Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, zero_add]
      · rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        field_simp [hnr.ne']; ring
      · rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
          Real.sq_sqrt (by positivity)]
        field_simp [hr0.ne', hnr.ne']; ring
      · rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
          Real.sq_sqrt (by positivity)]
        field_simp [hr0.ne', hnr.ne']; ring
      · rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        field_simp [hr0.ne']; ring
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith only [hsq])
  · intro j k hjk
    rw [PiLp.inner_apply, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc, Fin.sum_univ_two]
    fin_cases j <;> fin_cases k <;>
      first | exact absurd rfl hjk | simp [l1ColA]

private theorem l1SubA_starProjection {n r : ℕ} (hr : 4 ≤ r) (hn : r + 4 ≤ n)
    (x : EuclideanSpace ℂ (Fin 10)) :
    (l1SubA n r).starProjection x = ∑ j : Fin 4, ⟪l1ColA n r j, x⟫_ℂ • l1ColA n r j := by
  have hA := l1ColA_orthonormal hr hn
  set p := ∑ j : Fin 4, ⟪l1ColA n r j, x⟫_ℂ • l1ColA n r j
  have hp_mem : p ∈ l1SubA n r :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hrem_orth : x - p ∈ (l1SubA n r)ᗮ := by
    rw [l1SubA, Submodule.mem_orthogonal]; intro u hu
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hu
    rintro _ ⟨j, rfl⟩
    rw [inner_sub_right, inner_sum, Finset.sum_eq_single j]
    · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hA.1 j]; simp
    · intro k _ hkj; rw [inner_smul_right, hA.2 j k hkj.symm, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hker : (l1SubA n r).starProjection (x - p) = 0 :=
    LinearMap.mem_ker.mp ((Submodule.ker_starProjection (l1SubA n r)).symm ▸ hrem_orth)
  conv_lhs => rw [show x = p + (x - p) by abel]
  rw [map_add, Submodule.starProjection_eq_self_iff.mpr hp_mem, hker, add_zero]

private theorem l1Init_eq_sum_colA {n r : ℕ} (hr : 4 ≤ r) (hn : r + 4 ≤ n) :
    l1Init n r = ∑ j : Fin 4,
      (Real.sqrt (l1Pi (n : ℝ) (r : ℝ) j / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) : ℂ) •
        l1ColA n r j := by
  have hrR : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hnR : (r : ℝ) + 4 ≤ (n : ℝ) := by exact_mod_cast hn
  have hr0 : (0 : ℝ) < (r : ℝ) := by linarith only [hrR]
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith only [hrR, hnR]
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith only [hrR, hnR]
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith only [hrR, hnR]
  have hnr : (0 : ℝ) < (n : ℝ) - r := by linarith only [hnR]
  have hnr1 : (0 : ℝ) < (n : ℝ) - r - 1 := by linarith only [hnR]
  have hnr2 : (0 : ℝ) < (n : ℝ) - r - 2 := by linarith only [hnR]
  have hnr3 : (0 : ℝ) < (n : ℝ) - r - 3 := by linarith only [hnR]
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by linarith only [hrR]
  have hr2 : (0 : ℝ) < (r : ℝ) - 2 := by linarith only [hrR]
  have hr3 : (0 : ℝ) < (r : ℝ) - 3 := by linarith only [hrR]
  have hden : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by positivity
  ext i
  rw [Fin.sum_univ_four]
  have hmul_rt : ∀ {a b c : ℝ}, 0 ≤ a → a * b = c →
      (Real.sqrt a : ℂ) * (Real.sqrt b : ℂ) = (Real.sqrt c : ℂ) := fun {a b c} ha h ↦ by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul ha, h]
  fin_cases i <;>
    simp only [l1Init, l1ColA, l1Pi, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero, add_zero, zero_add] <;>
    exact (hmul_rt (by positivity)
      (by first | (field_simp [hr0.ne', hnr.ne', hden.ne']; done)
                | (field_simp [hr0.ne', hnr.ne', hden.ne']; ring))).symm

/-- The initial state `l1Init n r` lies in the 4D column space `l1SubA n r`. -/
theorem l1Init_mem_subA {n r : ℕ} (hr : 4 ≤ r) (hn : r + 4 ≤ n) :
    l1Init n r ∈ l1SubA n r := by
  rw [l1Init_eq_sum_colA hr hn]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- The initial state `l1Init n r` has unit norm. -/
theorem l1Init_norm {n r : ℕ} (hr : 4 ≤ r) (hn : r + 4 ≤ n) :
    ‖l1Init n r‖ = 1 := by
  have hrR : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hnR : (r : ℝ) + 4 ≤ (n : ℝ) := by exact_mod_cast hn
  have hA := l1ColA_orthonormal hr hn
  have hden : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
    have : (0 : ℝ) < (n : ℝ) := by linarith only [hrR, hnR]
    have : (0 : ℝ) < (n : ℝ) - 1 := by linarith only [hrR, hnR]
    have : (0 : ℝ) < (n : ℝ) - 2 := by linarith only [hrR, hnR]
    positivity
  have hpi_nn : ∀ j : Fin 4, 0 ≤ l1Pi (n : ℝ) (r : ℝ) j := fun j ↦ by
    have : (0 : ℝ) < (r : ℝ) := by linarith only [hrR]
    have : (0 : ℝ) < (r : ℝ) - 1 := by linarith only [hrR]
    have : (0 : ℝ) < (r : ℝ) - 2 := by linarith only [hrR]
    have : (0 : ℝ) < (n : ℝ) - r := by linarith only [hnR]
    have : (0 : ℝ) < (n : ℝ) - r - 1 := by linarith only [hnR]
    have : (0 : ℝ) < (n : ℝ) - r - 2 := by linarith only [hnR]
    fin_cases j <;> simp only [l1Pi] <;> positivity
  have hsqC : ⟪l1Init n r, l1Init n r⟫_ℂ = 1 := by
    rw [l1Init_eq_sum_colA hr hn, sum_inner]
    have hterm : ∀ j : Fin 4,
        ⟪(Real.sqrt (l1Pi (n : ℝ) (r : ℝ) j / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) : ℂ) •
            l1ColA n r j,
          ∑ k : Fin 4,
            (Real.sqrt (l1Pi (n : ℝ) (r : ℝ) k / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))) : ℂ) •
              l1ColA n r k⟫_ℂ =
          ((l1Pi (n : ℝ) (r : ℝ) j / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) : ℝ) : ℂ) := by
      intro j
      rw [inner_sum, Finset.sum_eq_single j]
      · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hA.1 j]
        simp only [Complex.conj_ofReal, Complex.coe_algebraMap, Complex.ofReal_one, one_pow,
          mul_one]
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (hpi_nn j) hden.le)]
      · intro k _ hkj; rw [inner_smul_left, inner_smul_right, hA.2 j k hkj.symm]; simp
      · intro hj; exact absurd (Finset.mem_univ j) hj
    simp_rw [hterm]
    rw [← Complex.ofReal_sum]
    exact Complex.ofReal_inj.mpr (by
      rw [Fin.sum_univ_four, ← add_div, ← add_div, ← add_div, div_eq_one_iff_eq hden.ne']
      simp only [l1Pi, Fin.val_zero, Fin.val_one, Fin.val_two,
        show ((3 : Fin 4) : ℕ) = 3 from rfl]; ring)
  simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap] at hsqC
  rw [← Complex.ofReal_pow, ← Complex.ofReal_one] at hsqC
  have hsq : ‖l1Init n r‖ ^ 2 = 1 := Complex.ofReal_inj.mp hsqC
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith only [hsq])

/-- The Layer-1 walk step `l1Walk n r` fixes `l1Init n r`. -/
theorem l1Walk_init {n r : ℕ} (hr : 4 ≤ r) (hn : r + 4 ≤ n) :
    l1Walk n r (l1Init n r) = l1Init n r := by
  simp only [l1Walk, LinearIsometryEquiv.trans_apply, negEquiv_apply]
  have hexp : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
    rw [mul_comm]; exact Complex.exp_pi_mul_I
  rw [phaseShift_of_mem _ _ (l1Init_mem_subA hr hn), hexp, neg_one_smul, neg_neg, l1Swap_init]

/-! ### 2. Case-1 Disproof of Literal Lemma 6 (`lem:layer_1_success`, Even `t₁`) -/

private noncomputable def l1SpuriousVec (n r : ℕ) : EuclideanSpace ℂ (Fin 10) :=
  WithLp.toLp 2 fun i : Fin 10 ↦
    match i.1 with
    | 0 => (-(Real.sqrt (3 / ((n : ℝ) - r - 3))) : ℂ)
    | 1 => 1
    | 2 => 1
    | 3 => (-(Real.sqrt (((n : ℝ) - r - 2) / (((r : ℝ) - 1) * ((n : ℝ) - r - 2) + 2))) : ℂ)
    | _ => 0

private theorem l1_even_t1_amplitude_le {n r t₁ : ℕ} (hr : 4 ≤ r) (hn : r + 10 ≤ n)
    (heven : Even t₁) (t₂ : ℕ) :
    ‖⟪l1Target,
        (l1Check.trans (iterLinearIsometryEquiv (l1Walk n r) t₁))^[t₂] (l1Init n r)⟫_ℂ‖ ^ 2 ≤
      l1Eps n r / (l1Eps n r + 1 / (3 * (r : ℝ))) := by
  have hrR : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hnR : (r : ℝ) + 10 ≤ (n : ℝ) := by exact_mod_cast hn
  have hr0 : (0 : ℝ) < (r : ℝ) := by linarith only [hrR]
  have hnr : (0 : ℝ) < (n : ℝ) - r := by linarith only [hnR]
  have hnr1 : (0 : ℝ) < (n : ℝ) - r - 1 := by linarith only [hnR]
  have hnr2 : (0 : ℝ) < (n : ℝ) - r - 2 := by linarith only [hnR]
  have hnr3 : (0 : ℝ) < (n : ℝ) - r - 3 := by linarith only [hnR]
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by linarith only [hrR]
  have hq3 : (0 : ℝ) < ((r : ℝ) - 1) * ((n : ℝ) - r - 2) + 2 := by positivity
  set v0 := l1SpuriousVec n r
  have hv0_swap : l1Swap v0 = v0 := by
    ext i; rw [l1Swap_apply]; fin_cases i <;> simp [v0, l1SpuriousVec, l1SwapPerm]
  have hv0_orth_colA : ∀ j : Fin 4, ⟪l1ColA n r j, v0⟫_ℂ = 0 := fun j ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc, Fin.sum_univ_two]
    fin_cases j <;>
      simp only [l1ColA, v0, l1SpuriousVec, Fin.val_zero, Fin.val_one,
        Fin.val_castSucc, Fin.val_last, RCLike.inner_apply, map_zero, zero_mul, mul_zero,
        add_zero, zero_add, one_mul, Complex.conj_ofReal]
    · rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_add]
      exact Complex.ofReal_inj.mpr (by
        rw [neg_mul, ← Real.sqrt_mul (by positivity)]
        have h : 3 / ((n : ℝ) - r - 3) * (((n : ℝ) - r - 3) / ((n : ℝ) - r)) =
            3 / ((n : ℝ) - r) := by field_simp [hnr3.ne', hnr.ne']
        rw [h, neg_add_cancel])
    · rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_add]
      exact Complex.ofReal_inj.mpr (by
        rw [neg_mul, ← Real.sqrt_mul (by positivity)]
        have h : ((n : ℝ) - r - 2) / (((r : ℝ) - 1) * ((n : ℝ) - r - 2) + 2) *
            ((((r : ℝ) - 1) * ((n : ℝ) - r - 2) + 2) / ((r : ℝ) * ((n : ℝ) - r))) =
            ((n : ℝ) - r - 2) / ((r : ℝ) * ((n : ℝ) - r)) := by
          field_simp [hq3.ne', hr0.ne', hnr.ne']
        rw [h, add_neg_cancel])
  have hv0_orth_subA : v0 ∈ (l1SubA n r)ᗮ := by
    rw [l1SubA, Submodule.mem_orthogonal]; intro u hu
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hu
    rintro _ ⟨j, rfl⟩; exact hv0_orth_colA j
  have hWv0 : l1Walk n r v0 = -v0 := by
    simp only [l1Walk, LinearIsometryEquiv.trans_apply, negEquiv_apply]
    rw [phaseShift_of_mem_orthogonal _ _ hv0_orth_subA, map_neg, hv0_swap]
  have hv0_norm_sq : ‖v0‖ ^ 2 = 3 / ((n : ℝ) - r - 3) + 2 +
      ((n : ℝ) - r - 2) / (((r : ℝ) - 1) * ((n : ℝ) - r - 2) + 2) := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_two]
    simp only [v0, l1SpuriousVec, Fin.val_zero, Fin.val_one,
      Fin.val_castSucc, Fin.val_last, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_one, one_pow, norm_zero,
      zero_pow (by norm_num : 2 ≠ 0), add_zero]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
  have hv0_pos : 0 < ‖v0‖ := by
    have hpos : 0 < ‖v0‖ ^ 2 := by rw [hv0_norm_sq]; positivity
    exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm (sq_pos_iff.mp hpos))
  have hv0_sq_le3 : ‖v0‖ ^ 2 ≤ 3 := by
    rw [hv0_norm_sq]
    have h1 : 3 / ((n : ℝ) - r - 3) ≤ 3 / 7 := by
      rw [div_le_div_iff₀ hnr3 (by norm_num)]; linarith only [hnR]
    have h2 : ((n : ℝ) - r - 2) / (((r : ℝ) - 1) * ((n : ℝ) - r - 2) + 2) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ hq3 (by norm_num)]; nlinarith only [hrR, hnr2]
    linarith only [h1, h2]
  set v : EuclideanSpace ℂ (Fin 10) := ((‖v0‖ : ℂ)⁻¹) • v0
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hv0_pos.le,
      inv_mul_cancel₀ hv0_pos.ne']
  have hψv : ⟪l1Init n r, v⟫_ℂ = 0 := by
    rw [inner_smul_right, (Submodule.mem_orthogonal _ _).mp hv0_orth_subA _
      (l1Init_mem_subA hr (by omega)), mul_zero]
  set R := iterLinearIsometryEquiv (l1Walk n r) t₁
  have hRψ : R (l1Init n r) = l1Init n r := by
    rw [iterLinearIsometryEquiv_apply]
    have h : ∀ m : ℕ, (l1Walk n r)^[m] (l1Init n r) = l1Init n r := fun m ↦ by
      induction m with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, l1Walk_init hr (by omega)]
    exact h t₁
  have hRv : R v = v := by
    obtain ⟨m, rfl⟩ := heven
    have h2 : ∀ k : ℕ, (l1Walk n r)^[k + k] v0 = v0 := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
        rw [show k + 1 + (k + 1) = (k + k) + 1 + 1 by omega,
          Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hWv0, map_neg, hWv0,
          neg_neg]
    rw [iterLinearIsometryEquiv_apply]
    have hlin : ∀ k : ℕ, (l1Walk n r)^[k] (((‖v0‖ : ℂ)⁻¹) • v0) =
        ((‖v0‖ : ℂ)⁻¹) • (l1Walk n r)^[k] v0 := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul]
    rw [hlin, h2]
  set γ : ℝ := Real.sqrt (l1Eps n r)
  set β : ℝ := -(Real.sqrt (((n : ℝ) - r - 2) / (((r : ℝ) - 1) * ((n : ℝ) - r - 2) + 2)) / ‖v0‖)
  have htψ : ⟪l1Target, l1Init n r⟫_ℂ = (γ : ℂ) := by
    rw [l1Target, EuclideanSpace.inner_single_left]
    simp [l1Init, γ, l1Eps]
  have htv : ⟪l1Target, v⟫_ℂ = (β : ℂ) := by
    rw [l1Target, EuclideanSpace.inner_single_left]
    have h3 : v0.ofLp (3 : Fin 10) =
        (-(Real.sqrt (((n : ℝ) - r - 2) / (((r : ℝ) - 1) * ((n : ℝ) - r - 2) + 2))) : ℂ) := rfl
    simp only [v, PiLp.smul_apply, smul_eq_mul, h3, map_one, one_mul, β, div_eq_mul_inv,
      Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_inv]
    ring
  have hβ_sq_ge : 1 / (3 * (r : ℝ)) ≤ β ^ 2 := by
    have hnum_ge : 1 / (r : ℝ) ≤
        ((n : ℝ) - r - 2) / (((r : ℝ) - 1) * ((n : ℝ) - r - 2) + 2) := by
      rw [div_le_div_iff₀ hr0 hq3]; nlinarith only [hnR, hrR]
    have hfrac_nn : 0 ≤ ((n : ℝ) - r - 2) / (((r : ℝ) - 1) * ((n : ℝ) - r - 2) + 2) := by
      positivity
    have hβ2 : β ^ 2 =
        (((n : ℝ) - r - 2) / (((r : ℝ) - 1) * ((n : ℝ) - r - 2) + 2)) / ‖v0‖ ^ 2 := by
      simp only [β, neg_sq, div_pow, Real.sq_sqrt hfrac_nn]
    rw [hβ2]
    have h1 := div_le_div₀ (by positivity) hnum_ge (by positivity : 0 < ‖v0‖ ^ 2) hv0_sq_le3
    have h2 : (1 / (r : ℝ)) / 3 = 1 / (3 * (r : ℝ)) := by ring
    linarith only [h1, h2]
  have hε_nn : 0 ≤ l1Eps n r := by
    have : (0 : ℝ) < (n : ℝ) := by linarith only [hrR, hnR]
    have : (0 : ℝ) < (n : ℝ) - 1 := by linarith only [hrR, hnR]
    have : (0 : ℝ) < (n : ℝ) - 2 := by linarith only [hrR, hnR]
    simp only [l1Eps]; positivity
  have hγ_sq : γ ^ 2 = l1Eps n r := Real.sq_sqrt hε_nn
  have hC_orth : ∀ z : EuclideanSpace ℂ (Fin 10),
      ⟪l1Target, z⟫_ℂ = 0 → l1Check z = z ∨ l1Check z = -z := fun z hz ↦ by
    right
    have hz_orth : z ∈ (ℂ ∙ l1Target)ᗮ := by
      rw [Submodule.mem_orthogonal]; intro u hu
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
      rw [inner_smul_left, hz, mul_zero]
    simp only [l1Check, LinearIsometryEquiv.trans_apply, negEquiv_apply]
    rw [phaseShift_of_mem_orthogonal _ _ (Submodule.neg_mem _ hz_orth)]
  have hpos_sum : 0 < β ^ 2 + γ ^ 2 := by
    have : 0 < 1 / (3 * (r : ℝ)) := by positivity
    linarith only [hβ_sq_ge, this, sq_nonneg γ]
  have hbound := spurious_fixed_vec_upper_bound R l1Check (l1Init_norm hr (by omega)) hv_norm
    (by rw [l1Target, EuclideanSpace.single, PiLp.norm_single, norm_one])
    hψv hRψ hRv htψ htv hpos_sum hC_orth t₂
  rw [hγ_sq] at hbound
  have hmono : l1Eps n r / (β ^ 2 + l1Eps n r) ≤ l1Eps n r / (l1Eps n r + 1 / (3 * (r : ℝ))) :=
    div_le_div_of_nonneg_left hε_nn (by positivity) (by linarith only [hβ_sq_ge])
  exact le_trans hbound hmono

/-- Upper bound `l1Eps n r ≤ 4 r / n` on the Layer-1 marked fraction. -/
theorem l1Eps_le_four_mul {n r : ℕ} (hr : 4 ≤ r) (hn : 2 * r ≤ n) :
    l1Eps n r ≤ 4 * (r : ℝ) / (n : ℝ) := by
  have hrR : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hnR : 2 * (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hr0 : (0 : ℝ) < (r : ℝ) := by linarith only [hrR]
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith only [hrR, hnR]
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith only [hrR, hnR]
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith only [hrR, hnR]
  simp only [l1Eps]
  rw [div_le_div_iff₀ (by positivity) hn0]
  have h1 : (n : ℝ) - r - 1 ≤ (n : ℝ) - 5 := by linarith only [hrR]
  have h2 : ((r : ℝ) - 1) * ((n : ℝ) - r - 2) + 2 ≤ (r : ℝ) * (n : ℝ) := by
    nlinarith only [hrR, hnR]
  have hnum : 3 * ((n : ℝ) - r - 1) * (((r : ℝ) - 1) * ((n : ℝ) - r - 2) + 2) ≤
      3 * ((n : ℝ) - 5) * ((r : ℝ) * (n : ℝ)) := by
    have hnn1 : 0 ≤ (n : ℝ) - r - 1 := by linarith only [hrR, hnR]
    have hnn2 : 0 ≤ ((r : ℝ) - 1) * ((n : ℝ) - r - 2) + 2 := by nlinarith only [hrR, hnR]
    nlinarith only [h1, h2, hnn1, hnn2, hr0, hn0]
  have hden : 3 * ((n : ℝ) - 5) * (n : ℝ) ≤ 4 * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
    nlinarith only [hn0]
  have hstep1 := mul_le_mul_of_nonneg_right hnum hn0.le
  have hstep2 := mul_le_mul_of_nonneg_right hden (mul_nonneg hr0.le hn0.le)
  linarith only [hstep1, hstep2,
    show 3 * ((n : ℝ) - 5) * ((r : ℝ) * (n : ℝ)) * (n : ℝ) =
      3 * ((n : ℝ) - 5) * (n : ℝ) * ((r : ℝ) * (n : ℝ)) by ring,
    show 4 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((r : ℝ) * (n : ℝ)) =
      4 * (r : ℝ) * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) by ring]

private theorem l1T1Literal_eq_of_abs_lt {r k : ℕ}
    (h : |(Real.pi / 2) * Real.sqrt (2 * (r : ℝ)) - (k : ℝ)| < 1 / 2) :
    l1T1Literal r = k := by
  have hround : round ((Real.pi / 2) * Real.sqrt (2 * (r : ℝ))) = (k : ℤ) := by
    rw [round_eq, Int.floor_eq_iff]
    have habs := abs_lt.mp h
    push_cast
    exact ⟨by linarith only [habs.1], by linarith only [habs.2]⟩
  simp only [l1T1Literal, hround, Int.toNat_natCast]

/-- **Concrete ground witness for the Lemma 6 even-`t₁` counterexample**:
At `r = 81`, `n = 81 ^ 3`, the literal nearest integer `l1T1Literal 81 = 20` is even, and the
Layer-1 walk amplitude satisfies `p ≤ 1 / 2` (in fact `p ≈ 0.26`). -/
theorem layer1_even_t1_concrete_witness :
    l1T1Literal 81 = 20 ∧
    ‖⟪l1Target,
      (l1Check.trans (iterLinearIsometryEquiv (l1Walk (81 ^ 3) 81) (l1T1Literal 81)))^[
        l1T2 (81 ^ 3) 81]
        (l1Init (81 ^ 3) 81)⟫_ℂ‖ ≤ 1 / 2 := by
  have ht1 : l1T1Literal 81 = 20 := by
    apply l1T1Literal_eq_of_abs_lt
    have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hpi_hi : Real.pi < 3.1416 := Real.pi_lt_d4
    have hs_lo : (12.72 : ℝ) < Real.sqrt (2 * (81 : ℝ)) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hs_hi : Real.sqrt (2 * (81 : ℝ)) < 12.73 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [abs_lt]; constructor <;> nlinarith only [hpi_lo, hpi_hi, hs_lo, hs_hi]
  refine ⟨ht1, ?_⟩
  rw [ht1]
  have hsq := l1_even_t1_amplitude_le (n := 81 ^ 3) (r := 81) (t₁ := 20)
    (by decide) (by decide) ⟨10, rfl⟩ (l1T2 (81 ^ 3) 81)
  have heps : l1Eps (81 ^ 3) 81 ≤ 4 * (81 : ℝ) / ((81 ^ 3 : ℕ) : ℝ) :=
    l1Eps_le_four_mul (by decide) (by decide)
  have heps_nn : 0 ≤ l1Eps (81 ^ 3) 81 := by simp only [l1Eps]; norm_num
  have hfrac : l1Eps (81 ^ 3) 81 / (l1Eps (81 ^ 3) 81 + 1 / (3 * (81 : ℝ))) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    push_cast at heps; linarith only [heps]
  have hnorm_sq : ‖⟪l1Target,
      (l1Check.trans (iterLinearIsometryEquiv (l1Walk (81 ^ 3) 81) 20))^[l1T2 (81 ^ 3) 81]
        (l1Init (81 ^ 3) 81)⟫_ℂ‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    linarith only [hsq, hfrac]
  nlinarith only [hnorm_sq, norm_nonneg ⟪l1Target,
    (l1Check.trans (iterLinearIsometryEquiv (l1Walk (81 ^ 3) 81) 20))^[l1T2 (81 ^ 3) 81]
      (l1Init (81 ^ 3) 81)⟫_ℂ]

/-- **Case-1 Disproof of literal Lemma 6 (`lem:layer_1_success`, `main.tex:837-839`)**:
There is NO constant `C` and threshold `N₀` such that the literal nearest-integer choice
`t₁ = ⌊(π / 2) √(2 r)⌉` achieves `1 - C * (1 / r + r / n) ≤ p` for all `N₀ ≤ r` and `N₀ * r ≤ n`,
because infinitely many `r` produce an even `t₁` for which `p ≤ 1 / 2` at `n = r³`. -/
theorem layer1_literal_even_t1_counterexample :
    ¬ ∃ (C : ℝ) (N₀ : ℕ), ∀ {n r : ℕ}, N₀ ≤ r → N₀ * r ≤ n →
      1 - C * (1 / (r : ℝ) + (r : ℝ) / (n : ℝ)) ≤
        ‖⟪l1Target,
          (l1Check.trans (iterLinearIsometryEquiv (l1Walk n r) (l1T1Literal r)))^[l1T2 n r]
            (l1Init n r)⟫_ℂ‖ := by
  rintro ⟨C, N₀, hC⟩
  set M : ℕ := max (max N₀ 100) (Nat.ceil (8 * |C|) + 100)
  set k : ℕ := max 10 (M + 10)
  set x : ℝ := 8 * ((k : ℝ) ^ 2) / (Real.pi ^ 2)
  set r : ℕ := Int.toNat (round x)
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < 3.15 := Real.pi_lt_d2
  have hk_ge : (10 : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_left 10 (M + 10)
  have hk_M : (M : ℝ) + 10 ≤ (k : ℝ) := by exact_mod_cast le_max_right 10 (M + 10)
  have hx_nn : 0 ≤ x := by dsimp only [x]; positivity
  have hr_err : |(r : ℝ) - x| ≤ 1 / 2 := by
    have hr_nn : (0 : ℤ) ≤ round x := by
      rw [round_eq]; exact Int.floor_nonneg.mpr (by linarith only [hx_nn])
    have hcast : (r : ℝ) = (round x : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hr_nn
    rw [hcast, abs_sub_comm]; exact abs_sub_round x
  have hr_ge_M : M ≤ r := by
    have hx_ge : (M : ℝ) + 1 ≤ x := by
      dsimp only [x]; rw [le_div_iff₀ (by positivity)]
      have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      have hpi2 : Real.pi ^ 2 < 10 := by nlinarith only [hpi_hi, Real.pi_pos]
      nlinarith only [hk_ge, hk_M, hpi2, hM_nn]
    have hr_ge : (M : ℝ) ≤ (r : ℝ) := by
      have := (abs_le.mp hr_err).1; linarith only [this, hx_ge]
    exact_mod_cast hr_ge
  have hr_ge_N0 : N₀ ≤ r := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hr_ge_M
  have hr_ge_100 : 100 ≤ r := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hr_ge_M
  have hr_ge_C : 8 * |C| + 100 ≤ (r : ℝ) := by
    have h1 : Nat.ceil (8 * |C|) + 100 ≤ r := le_trans (le_max_right _ _) hr_ge_M
    have h2 : (Nat.ceil (8 * |C|) : ℝ) + 100 ≤ (r : ℝ) := by exact_mod_cast h1
    linarith only [h2, Nat.le_ceil (8 * |C|)]
  have ht1 : l1T1Literal r = 2 * k := by
    apply l1T1Literal_eq_of_abs_lt
    set a : ℝ := (Real.pi / 2) * Real.sqrt (2 * (r : ℝ))
    have ha_nn : 0 ≤ a := by dsimp only [a]; positivity
    have hsq_diff : |a ^ 2 - ((2 * k : ℕ) : ℝ) ^ 2| ≤ 3 := by
      have ha2 : a ^ 2 = (Real.pi ^ 2 / 2) * (r : ℝ) := by
        dsimp only [a]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      have hkx : ((2 * k : ℕ) : ℝ) ^ 2 = (Real.pi ^ 2 / 2) * x := by
        dsimp only [x]; push_cast; field_simp [Real.pi_pos.ne']; ring
      rw [ha2, hkx, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < Real.pi ^ 2 / 2)]
      have hpi2 : Real.pi ^ 2 < 10 := by nlinarith only [hpi_hi, Real.pi_pos]
      nlinarith only [hr_err, hpi2]
    have hfac : |a ^ 2 - ((2 * k : ℕ) : ℝ) ^ 2| =
        |a - ((2 * k : ℕ) : ℝ)| * (a + ((2 * k : ℕ) : ℝ)) := by
      rw [show a ^ 2 - ((2 * k : ℕ) : ℝ) ^ 2 =
          (a - ((2 * k : ℕ) : ℝ)) * (a + ((2 * k : ℕ) : ℝ)) by ring, abs_mul,
        abs_of_pos (by positivity : 0 < a + ((2 * k : ℕ) : ℝ))]
    have hsum_ge : (20 : ℝ) ≤ a + ((2 * k : ℕ) : ℝ) := by
      push_cast; linarith only [ha_nn, hk_ge]
    nlinarith only [hsq_diff, hfac, hsum_ge, abs_nonneg (a - ((2 * k : ℕ) : ℝ))]
  set n : ℕ := r ^ 3
  have hr2_le_n : r * r ≤ n := by
    have : 1 ≤ r := by omega
    have h1 : r * r * 1 ≤ r * r * r := Nat.mul_le_mul_left (r * r) this
    simpa [n, pow_succ, mul_one] using h1
  have hr100_le_n : 100 * r ≤ n := le_trans (by nlinarith only [hr_ge_100]) hr2_le_n
  have hr10_le_n : r + 10 ≤ n := by omega
  have hr2r_le_n : 2 * r ≤ n := by omega
  have hn_N0 : N₀ * r ≤ n := le_trans (Nat.mul_le_mul_right r hr_ge_N0) hr2_le_n
  have hmain := hC hr_ge_N0 hn_N0
  rw [ht1] at hmain
  have hsq := l1_even_t1_amplitude_le (n := n) (r := r) (t₁ := 2 * k)
    (by omega) hr10_le_n ⟨k, by omega⟩ (l1T2 n r)
  have hrR : (100 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge_100
  have heps : l1Eps n r ≤ 4 * (r : ℝ) / (n : ℝ) := l1Eps_le_four_mul (by omega) hr2r_le_n
  have heps_r2 : l1Eps n r ≤ 4 / (r : ℝ) ^ 2 := by
    have hn_eq : (n : ℝ) = (r : ℝ) ^ 3 := by dsimp only [n]; push_cast; ring
    rw [hn_eq] at heps
    have hsimp : 4 * (r : ℝ) / (r : ℝ) ^ 3 = 4 / (r : ℝ) ^ 2 := by
      field_simp [(by linarith only [hrR] : (r : ℝ) ≠ 0)]
    linarith only [heps, hsimp]
  have heps_nn : 0 ≤ l1Eps n r := by
    have hn_ge : (r : ℝ) + 10 ≤ (n : ℝ) := by exact_mod_cast hr10_le_n
    have : (0 : ℝ) < (n : ℝ) := by linarith only [hrR, hn_ge]
    have : (0 : ℝ) < (n : ℝ) - 1 := by linarith only [hrR, hn_ge]
    have : (0 : ℝ) < (n : ℝ) - 2 := by linarith only [hrR, hn_ge]
    have : (0 : ℝ) < (n : ℝ) - r - 1 := by linarith only [hn_ge]
    have : (0 : ℝ) < (n : ℝ) - r - 2 := by linarith only [hn_ge]
    have : (0 : ℝ) < (r : ℝ) - 1 := by linarith only [hrR]
    simp only [l1Eps]; positivity
  have hfrac : l1Eps n r / (l1Eps n r + 1 / (3 * (r : ℝ))) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 4 * l1Eps n r ≤ 16 / (r : ℝ) ^ 2 := by
      linarith only [heps_r2, show 4 * (4 / (r : ℝ) ^ 2) = 16 / (r : ℝ) ^ 2 by ring]
    have h2 : 16 / (r : ℝ) ^ 2 ≤ 1 / (3 * (r : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hrR]
    linarith only [h1, h2, heps_nn]
  have hp_le : ‖⟪l1Target,
      (l1Check.trans (iterLinearIsometryEquiv (l1Walk n r) (2 * k)))^[l1T2 n r]
        (l1Init n r)⟫_ℂ‖ ≤ 1 / 2 := by
    have hnorm_sq : ‖⟪l1Target,
        (l1Check.trans (iterLinearIsometryEquiv (l1Walk n r) (2 * k)))^[l1T2 n r]
          (l1Init n r)⟫_ℂ‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      linarith only [hsq, hfrac]
    nlinarith only [hnorm_sq, norm_nonneg ⟪l1Target,
      (l1Check.trans (iterLinearIsometryEquiv (l1Walk n r) (2 * k)))^[l1T2 n r]
        (l1Init n r)⟫_ℂ]
  have hC_small : C * (1 / (r : ℝ) + (r : ℝ) / (n : ℝ)) < 1 / 2 := by
    have hrn : (r : ℝ) / (n : ℝ) ≤ 1 / (r : ℝ) := by
      have hn_eq : (n : ℝ) = (r : ℝ) ^ 3 := by dsimp only [n]; push_cast; ring
      rw [hn_eq, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [hrR]
    have hsum : 1 / (r : ℝ) + (r : ℝ) / (n : ℝ) ≤ 2 / (r : ℝ) := by
      linarith only [hrn, show 1 / (r : ℝ) + 1 / (r : ℝ) = 2 / (r : ℝ) by ring]
    have hsum_nn : 0 ≤ 1 / (r : ℝ) + (r : ℝ) / (n : ℝ) := by positivity
    have h1 : C * (1 / (r : ℝ) + (r : ℝ) / (n : ℝ)) ≤ |C| * (2 / (r : ℝ)) :=
      mul_le_mul (le_abs_self C) hsum hsum_nn (abs_nonneg C)
    have h2 : |C| * (2 / (r : ℝ)) < 1 / 2 := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < (r : ℝ))]
      linarith only [hr_ge_C]
    linarith only [h1, h2]
  linarith only [hmain, hp_le, hC_small]

/-! ### 3. Exact Degree-3 Hahn Spectral Decomposition of `A† S A` -/

/-- Unnormalized degree-3 Hahn orthogonal polynomials `P_k(j)` for the Layer-1 Markov chain. -/
@[expose] def l1HahnP (n r : ℝ) (k j : Fin 4) : ℝ :=
  match k.1, j.1 with
  | 0, _ => 1
  | 1, 0 => -3 * r
  | 1, 1 => n - 3 * r
  | 1, 2 => 2 * n - 3 * r
  | 1, _ => 3 * n - 3 * r
  | 2, 0 => 3 * r * (r - 1)
  | 2, 1 => 3 * r * (r - 1) - 2 * (r - 1) * (n - 1)
  | 2, 2 => 3 * r * (r - 1) - 4 * (r - 1) * (n - 1) + (n - 1) * (n - 2)
  | 2, _ => 3 * r * (r - 1) - 6 * (r - 1) * (n - 1) + 3 * (n - 1) * (n - 2)
  | _, 0 => -(r * (r - 1) * (r - 2))
  | _, 1 => (r - 1) * (r - 2) * (n - r - 2)
  | _, 2 => -((r - 2) * (n - r - 1) * (n - r - 2))
  | _, _ => (n - r) * (n - r - 1) * (n - r - 2)

theorem l1HahnP_two_one (n r : ℝ) : l1HahnP n r 2 1 = 3 * r * (r - 1) - 2 * (r - 1) * (n - 1) := rfl

theorem l1HahnP_three_one (n r : ℝ) : l1HahnP n r 3 1 = (r - 1) * (r - 2) * (n - r - 2) := rfl

/-- Weighted squared norms `N_k = ∑_j π(j) P_k(j)²` of the degree-3 Hahn polynomials. -/
@[expose] def l1HahnN (n r : ℝ) (k : Fin 4) : ℝ :=
  match k.1 with
  | 0 => n * (n - 1) * (n - 2)
  | 1 => 3 * n * r * (n - r) * (n - 2) * (n - 3)
  | 2 => 3 * r * (r - 1) * (n - r) * (n - r - 1) * (n - 1) * (n - 2) * (n - 4)
  | _ => r * (r - 1) * (r - 2) * (n - r) * (n - r - 1) * (n - r - 2) *
      (n - 2) * (n - 3) * (n - 4)

theorem l1HahnN_zero (n r : ℝ) : l1HahnN n r 0 = n * (n - 1) * (n - 2) := rfl

theorem l1HahnN_one (n r : ℝ) : l1HahnN n r 1 = 3 * n * r * (n - r) * (n - 2) * (n - 3) := rfl

theorem l1HahnN_two (n r : ℝ) :
    l1HahnN n r 2 = 3 * r * (r - 1) * (n - r) * (n - r - 1) * (n - 1) * (n - 2) * (n - 4) := rfl

theorem l1HahnN_three (n r : ℝ) :
    l1HahnN n r 3 = r * (r - 1) * (r - 2) * (n - r) * (n - r - 1) * (n - r - 2) *
      (n - 2) * (n - 3) * (n - 4) := rfl

/-- Exact eigenvalues `λ_k = 1 - k (n + 1 - k) / (r (n - r))` of `A† S A`. -/
@[expose] noncomputable def l1Lam (n r : ℝ) (k : Fin 4) : ℝ :=
  1 - (k.1 : ℝ) * (n + 1 - (k.1 : ℝ)) / (r * (n - r))

theorem l1Lam_succ (n r : ℝ) (k : Fin 3) :
    l1Lam n r k.succ =
      1 - ((k.1 + 1 : ℕ) : ℝ) * (n + 1 - ((k.1 + 1 : ℕ) : ℝ)) / (r * (n - r)) := by
  simp only [l1Lam, Fin.val_succ]

private noncomputable def l1MarkovM (n r : ℝ) (i j : Fin 4) : ℝ :=
  match i.1, j.1 with
  | 0, 0 => 1 - 3 / (n - r)
  | 0, 1 => 3 / (n - r)
  | 1, 0 => (n - r - 2) / (r * (n - r))
  | 1, 1 => ((r - 1) * (n - r - 2) + 2) / (r * (n - r))
  | 1, 2 => 2 * (r - 1) / (r * (n - r))
  | 2, 1 => 2 * (n - r - 1) / (r * (n - r))
  | 2, 2 => ((r - 2) * (n - r - 1) + 2) / (r * (n - r))
  | 2, 3 => (r - 2) / (r * (n - r))
  | 3, 2 => 3 / r
  | 3, 3 => 1 - 3 / r
  | _, _ => 0

/-- Exact orthogonality and squared norms of the degree-3 Hahn polynomials `l1HahnP`. -/
theorem l1Hahn_orth_norm (n r : ℝ) (k l : Fin 4) :
    ∑ j : Fin 4, l1Pi n r j * l1HahnP n r k j * l1HahnP n r l j =
      if k = l then l1HahnN n r k else 0 := by
  rw [Fin.sum_univ_four]
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  fin_cases k <;> fin_cases l <;>
    simp only [l1Pi, l1HahnP, l1HahnN, Fin.val_zero, Fin.val_one, Fin.val_two, h3] <;>
    split_ifs with h <;> first | exact absurd h (by decide) | ring

private theorem l1Markov_hahn_eig {n r : ℝ} (hr0 : r ≠ 0) (hnr : n - r ≠ 0) (k i : Fin 4) :
    ∑ j : Fin 4, l1MarkovM n r i j * l1HahnP n r k j = l1Lam n r k * l1HahnP n r k i := by
  rw [Fin.sum_univ_four]
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  fin_cases k <;> fin_cases i <;>
    simp only [l1MarkovM, l1HahnP, l1Lam, Fin.val_zero, Fin.val_one, Fin.val_two, h3,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] <;>
    (field_simp [hr0, hnr]; ring)

/-- Normalized eigenvectors `l1EigA n r k` of `A† S A` in `l1SubA n r`. -/
@[expose] noncomputable def l1EigA (n r : ℕ) (k : Fin 4) : EuclideanSpace ℂ (Fin 10) :=
  ∑ j : Fin 4,
    ((Real.sqrt (l1Pi (n : ℝ) (r : ℝ) j / l1HahnN (n : ℝ) (r : ℝ) k) *
      l1HahnP (n : ℝ) (r : ℝ) k j : ℝ) : ℂ) • l1ColA n r j

/-- The `k = 0` Hahn eigenvector `l1EigA n r 0` equals the Layer-1 initial state `l1Init n r`. -/
theorem l1EigA_zero {n r : ℕ} (hr : 4 ≤ r) (hn : r + 4 ≤ n) :
    l1EigA n r 0 = l1Init n r := by
  rw [l1Init_eq_sum_colA hr hn, l1EigA]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [l1HahnP, l1HahnN]

theorem inner_l1EigA_l1Target (n r : ℕ) (k : Fin 4) :
    ⟪l1EigA n r k, l1Target⟫_ℂ =
      ((Real.sqrt ((((r : ℝ) - 1) * ((n : ℝ) - r - 2) + 2) / ((r : ℝ) * ((n : ℝ) - r))) *
        Real.sqrt (l1Pi (n : ℝ) (r : ℝ) 1 / l1HahnN (n : ℝ) (r : ℝ) k) *
        l1HahnP (n : ℝ) (r : ℝ) k 1 : ℝ) : ℂ) := by
  rw [inner_l1Target_right]
  have h3_10 : ((3 : Fin 10) : ℕ) = 3 := rfl
  have h3_4 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [l1EigA, Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    l1ColA, Fin.val_zero, Fin.val_one, Fin.val_two, h3_10, h3_4, mul_zero, add_zero, zero_add,
    Complex.ofReal_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
  ring

private theorem l1ColA_swap_inner {n r : ℕ} (hr : 4 ≤ r) (hn : r + 4 ≤ n) (i j : Fin 4) :
    ⟪l1ColA n r i, l1Swap (l1ColA n r j)⟫_ℂ * (Real.sqrt (l1Pi (n : ℝ) (r : ℝ) j) : ℂ) =
      (Real.sqrt (l1Pi (n : ℝ) (r : ℝ) i) : ℂ) * (l1MarkovM (n : ℝ) (r : ℝ) i j : ℂ) := by
  have hrR : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hnR : (r : ℝ) + 4 ≤ (n : ℝ) := by exact_mod_cast hn
  have hr0 : (0 : ℝ) < (r : ℝ) := by linarith only [hrR]
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by linarith only [hrR]
  have hr2 : (0 : ℝ) < (r : ℝ) - 2 := by linarith only [hrR]
  have hr3 : (0 : ℝ) < (r : ℝ) - 3 := by linarith only [hrR]
  have hnr : (0 : ℝ) < (n : ℝ) - r := by linarith only [hnR]
  have hnr1 : (0 : ℝ) < (n : ℝ) - r - 1 := by linarith only [hnR]
  have hnr2 : (0 : ℝ) < (n : ℝ) - r - 2 := by linarith only [hnR]
  have hnr3 : (0 : ℝ) < (n : ℝ) - r - 3 := by linarith only [hnR]
  have hrt3 : ∀ {a b c d m : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → 0 ≤ m →
      a * b * c = d * m ^ 2 →
      (Real.sqrt a : ℂ) * (Real.sqrt b : ℂ) * (Real.sqrt c : ℂ) =
        (Real.sqrt d : ℂ) * (m : ℂ) := fun {a b c d m} ha hb hc hd hm h ↦ by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    exact Complex.ofReal_inj.mpr (by
      rw [← Real.sqrt_mul ha, ← Real.sqrt_mul (mul_nonneg ha hb), h, Real.sqrt_mul hd,
        Real.sqrt_sq hm])
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
    Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
    Fin.sum_univ_castSucc, Fin.sum_univ_two]
  simp only [l1Swap_apply]
  have hv3 : ((3 : Fin 10) : ℕ) = 3 := rfl
  have hv4 : ((4 : Fin 10) : ℕ) = 4 := rfl
  have hv5 : ((5 : Fin 10) : ℕ) = 5 := rfl
  have hv6 : ((6 : Fin 10) : ℕ) = 6 := rfl
  have hv7 : ((7 : Fin 10) : ℕ) = 7 := rfl
  have hv8 : ((8 : Fin 10) : ℕ) = 8 := rfl
  have hv9 : ((9 : Fin 10) : ℕ) = 9 := rfl
  fin_cases i <;> fin_cases j <;>
    simp only [l1ColA, l1SwapPerm, Equiv.coe_fn_mk, l1Pi, l1MarkovM, Fin.val_zero, Fin.val_one,
      Fin.val_two, Fin.val_castSucc, Fin.val_last, hv3, hv4, hv5, hv6, hv7, hv8, hv9,
      RCLike.inner_apply, Complex.ofReal_zero, map_zero, zero_mul, mul_zero, add_zero, zero_add,
      Complex.conj_ofReal]
  · exact hrt3 (by positivity) (by positivity) (by positivity) (by positivity)
      (by rw [sub_nonneg, div_le_one hnr]; linarith only [hnR]) (by field_simp [hnr.ne'])
  · exact hrt3 (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) (by field_simp [hr0.ne', hnr.ne'])
  · exact hrt3 (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) (by field_simp [hr0.ne', hnr.ne'])
  · exact hrt3 (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) (by field_simp [hr0.ne', hnr.ne'])
  · exact hrt3 (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) (by field_simp [hr0.ne', hnr.ne'])
  · exact hrt3 (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) (by field_simp [hr0.ne', hnr.ne'])
  · exact hrt3 (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) (by field_simp [hr0.ne', hnr.ne'])
  · exact hrt3 (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) (by field_simp [hr0.ne', hnr.ne'])
  · exact hrt3 (by positivity) (by positivity) (by positivity) (by positivity)
      (by positivity) (by field_simp [hr0.ne', hnr.ne'])
  · exact hrt3 (by positivity) (by positivity) (by positivity) (by positivity)
      (by rw [sub_nonneg, div_le_one hr0]; linarith only [hrR]) (by field_simp [hr0.ne'])

/-- Spectral properties of the Hahn orthonormal eigenbasis `l1EigA n r k` in `l1SubA n r`. -/
theorem l1EigA_properties {n r : ℕ} (hr : 4 ≤ r) (hn : r + 4 ≤ n) :
    (∀ k : Fin 4, l1EigA n r k ∈ l1SubA n r) ∧
    (∀ k : Fin 4, ‖l1EigA n r k‖ = 1) ∧
    (∀ k l : Fin 4, k ≠ l → ⟪l1EigA n r k, l1EigA n r l⟫_ℂ = 0) ∧
    (∀ k : Fin 4, (l1SubA n r).starProjection (l1Swap (l1EigA n r k)) =
      (l1Lam (n : ℝ) (r : ℝ) k : ℂ) • l1EigA n r k) := by
  have hrR : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hnR : (r : ℝ) + 4 ≤ (n : ℝ) := by exact_mod_cast hn
  have hr0 : (0 : ℝ) < (r : ℝ) := by linarith only [hrR]
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by linarith only [hrR]
  have hr2 : (0 : ℝ) < (r : ℝ) - 2 := by linarith only [hrR]
  have hnr : (0 : ℝ) < (n : ℝ) - r := by linarith only [hnR]
  have hnr1 : (0 : ℝ) < (n : ℝ) - r - 1 := by linarith only [hnR]
  have hnr2 : (0 : ℝ) < (n : ℝ) - r - 2 := by linarith only [hnR]
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith only [hrR, hnR]
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith only [hrR, hnR]
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith only [hrR, hnR]
  have hn3 : (0 : ℝ) < (n : ℝ) - 3 := by linarith only [hrR, hnR]
  have hn4 : (0 : ℝ) < (n : ℝ) - 4 := by linarith only [hrR, hnR]
  have hpi_pos : ∀ j : Fin 4, 0 < l1Pi (n : ℝ) (r : ℝ) j := fun j ↦ by
    fin_cases j <;> simp only [l1Pi] <;> positivity
  have hN_pos : ∀ k : Fin 4, 0 < l1HahnN (n : ℝ) (r : ℝ) k := fun k ↦ by
    fin_cases k <;> simp only [l1HahnN] <;> positivity
  have hA := l1ColA_orthonormal hr hn
  have hmem : ∀ k : Fin 4, l1EigA n r k ∈ l1SubA n r := fun k ↦
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hinner : ∀ k l : Fin 4, ⟪l1EigA n r k, l1EigA n r l⟫_ℂ = if k = l then 1 else 0 := by
    intro k l
    rw [l1EigA, l1EigA, sum_inner]
    have hterm : ∀ j : Fin 4,
        ⟪((Real.sqrt (l1Pi (n : ℝ) (r : ℝ) j / l1HahnN (n : ℝ) (r : ℝ) k) *
            l1HahnP (n : ℝ) (r : ℝ) k j : ℝ) : ℂ) • l1ColA n r j,
          ∑ j' : Fin 4,
            ((Real.sqrt (l1Pi (n : ℝ) (r : ℝ) j' / l1HahnN (n : ℝ) (r : ℝ) l) *
              l1HahnP (n : ℝ) (r : ℝ) l j' : ℝ) : ℂ) • l1ColA n r j'⟫_ℂ =
        (((Real.sqrt (l1HahnN (n : ℝ) (r : ℝ) k) * Real.sqrt (l1HahnN (n : ℝ) (r : ℝ) l))⁻¹ *
          (l1Pi (n : ℝ) (r : ℝ) j * l1HahnP (n : ℝ) (r : ℝ) k j *
            l1HahnP (n : ℝ) (r : ℝ) l j) : ℝ) : ℂ) := by
      intro j
      rw [inner_sum, Finset.sum_eq_single j]
      · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hA.1 j]
        simp only [Complex.conj_ofReal, Complex.coe_algebraMap, Complex.ofReal_one, one_pow,
          mul_one]
        rw [← Complex.ofReal_mul]
        exact Complex.ofReal_inj.mpr (by
          rw [Real.sqrt_div (hpi_pos j).le, Real.sqrt_div (hpi_pos j).le]
          have hsq := Real.mul_self_sqrt (hpi_pos j).le
          have hNk : Real.sqrt (l1HahnN (n : ℝ) (r : ℝ) k) ≠ 0 :=
            (Real.sqrt_pos.mpr (hN_pos k)).ne'
          have hNl : Real.sqrt (l1HahnN (n : ℝ) (r : ℝ) l) ≠ 0 :=
            (Real.sqrt_pos.mpr (hN_pos l)).ne'
          field_simp [hNk, hNl]
          linear_combination l1HahnP (n : ℝ) (r : ℝ) k j * l1HahnP (n : ℝ) (r : ℝ) l j * hsq)
      · intro j' _ hj'; rw [inner_smul_left, inner_smul_right, hA.2 j j' hj'.symm]; simp
      · intro hj; exact absurd (Finset.mem_univ j) hj
    simp_rw [hterm]
    rw [← Complex.ofReal_sum, ← Finset.mul_sum, l1Hahn_orth_norm]
    split_ifs with hkl
    · subst hkl
      exact Complex.ofReal_inj.mpr (by
        rw [Real.mul_self_sqrt (hN_pos k).le, inv_mul_cancel₀ (hN_pos k).ne'])
    · simp
  have hnorm : ∀ k : Fin 4, ‖l1EigA n r k‖ = 1 := fun k ↦ by
    have hC := hinner k k
    simp only [↓reduceIte, inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap] at hC
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one] at hC
    have hsq : ‖l1EigA n r k‖ ^ 2 = 1 := Complex.ofReal_inj.mp hC
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith only [hsq])
  have horth : ∀ k l : Fin 4, k ≠ l → ⟪l1EigA n r k, l1EigA n r l⟫_ℂ = 0 := fun k l hkl ↦ by
    rw [hinner k l]; simp only [hkl, ↓reduceIte]
  have hD : ∀ k : Fin 4, (l1SubA n r).starProjection (l1Swap (l1EigA n r k)) =
      (l1Lam (n : ℝ) (r : ℝ) k : ℂ) • l1EigA n r k := fun k ↦ by
    rw [l1SubA_starProjection hr hn, l1EigA, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul]; congr 1
    rw [map_sum, inner_sum]
    have hterm : ∀ j : Fin 4,
        ⟪l1ColA n r i, l1Swap
          (((Real.sqrt (l1Pi (n : ℝ) (r : ℝ) j / l1HahnN (n : ℝ) (r : ℝ) k) *
            l1HahnP (n : ℝ) (r : ℝ) k j : ℝ) : ℂ) • l1ColA n r j)⟫_ℂ =
        ((Real.sqrt (l1Pi (n : ℝ) (r : ℝ) i) / Real.sqrt (l1HahnN (n : ℝ) (r : ℝ) k) : ℝ) : ℂ) *
          ((l1MarkovM (n : ℝ) (r : ℝ) i j * l1HahnP (n : ℝ) (r : ℝ) k j : ℝ) : ℂ) := by
      intro j
      rw [map_smul, inner_smul_right, Real.sqrt_div (hpi_pos j).le]
      simp only [Complex.ofReal_mul, Complex.ofReal_div]
      have hswap := l1ColA_swap_inner hr hn i j
      calc (Real.sqrt (l1Pi (n : ℝ) (r : ℝ) j) : ℂ) / (Real.sqrt (l1HahnN (n : ℝ) (r : ℝ) k) : ℂ) *
            (l1HahnP (n : ℝ) (r : ℝ) k j : ℂ) * ⟪l1ColA n r i, l1Swap (l1ColA n r j)⟫_ℂ
          = (⟪l1ColA n r i, l1Swap (l1ColA n r j)⟫_ℂ * (Real.sqrt (l1Pi (n : ℝ) (r : ℝ) j) : ℂ)) *
              ((l1HahnP (n : ℝ) (r : ℝ) k j : ℂ) / (Real.sqrt (l1HahnN (n : ℝ) (r : ℝ) k) : ℂ)) :=
            by ring
        _ = ((Real.sqrt (l1Pi (n : ℝ) (r : ℝ) i) : ℂ) * (l1MarkovM (n : ℝ) (r : ℝ) i j : ℂ)) *
              ((l1HahnP (n : ℝ) (r : ℝ) k j : ℂ) / (Real.sqrt (l1HahnN (n : ℝ) (r : ℝ) k) : ℂ)) :=
            by rw [hswap]
        _ = _ := by ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, ← Complex.ofReal_sum, l1Markov_hahn_eig hr0.ne' hnr.ne' k i,
      Real.sqrt_div (hpi_pos i).le]
    simp only [Complex.ofReal_mul, Complex.ofReal_div]; ring
  exact ⟨hmem, hnorm, horth, hD⟩

end Papers.arxiv_2309_13268

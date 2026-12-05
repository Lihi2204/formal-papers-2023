module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. R. Yusupov, M. Ehrhardt, Kh. Sh.
   Matyokubov, D. U. Matrasulov, "Driven transparent quantum graphs", arXiv:2312.01448 (v1),
   https://arxiv.org/abs/2312.01448v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01448.Defs
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Star-Graph Scattering Approach and Transparency Sum Rules

Formalization of Section 3.1 of `arXiv:2312.01448v1` ("The scattering approach"):
free star-graph scattering (`scatteringWave`, `freeReflectionCoeff`, `freeScatteringMatrix`,
unitarity, `SumRule` equivalence, 1-bond impossibility, 3-bond witness), driven bond-potential
ansatz (`drivenWaveAnsatz`, exact `x = 0` derivative, non-constant potential ODE erratum), and
repaired piecewise-constant potential scattering (`constPotReflectionCoeff`,
`constPotScatteringMatrix`, `DrivenSumRule`).

## Source correspondence

* `main.tex` (`arXiv:2312.01448v1`), Section 3.1:
  `se`, `wf`, `rbc1`, `sigma`, `sumrule`, `seV`, `wfV`, `sigmaV`, `sumruleV`.
-/

public section

namespace Papers.arxiv_2312_01448

open Finset
open scoped Matrix

/-! ### 1. Free Star-Graph Scattering Ansatz and Exact Matrix -/

/-- Scattering-state wave component on bond `j` for an incoming wave on bond `i`. -/
noncomputable def scatteringWave {N : ℕ} (σ : Matrix (Fin N) (Fin N) ℂ) (k : ℝ)
    (i j : Fin N) (x : ℝ) : ℂ :=
  (if j = i then 1 else 0) * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) +
    σ i j * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))

/-- Definitional unfolding of `scatteringWave`. -/
theorem scatteringWave_def {N : ℕ} (σ : Matrix (Fin N) (Fin N) ℂ) (k : ℝ) (i j : Fin N) :
    scatteringWave σ k i j = fun x : ℝ ↦
      (if j = i then 1 else 0) * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) +
        σ i j * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) :=
  funext (scatteringWave.eq_1 σ k i j)

@[simp] theorem scatteringWave_apply {N : ℕ} (σ : Matrix (Fin N) (Fin N) ℂ) (k : ℝ)
    (i j : Fin N) (x : ℝ) : scatteringWave σ k i j x =
      (if j = i then 1 else 0) * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) +
        σ i j * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) :=
  scatteringWave.eq_1 σ k i j x

/-- Value of `scatteringWave σ k i j` at `x = 0`. -/
theorem scatteringWave_zero {N : ℕ} (σ : Matrix (Fin N) (Fin N) ℂ) (k : ℝ)
    (i j : Fin N) : scatteringWave σ k i j 0 = (if j = i then 1 else 0) + σ i j := by simp

/-- Diagonal reflection coefficient `σ_{i,i}` on a free star graph with weights `α`. -/
noncomputable def freeReflectionCoeff {N : ℕ} (α : Fin N → ℝ) (i : Fin N) : ℂ :=
  (1 - ∑ j ∈ Finset.univ.erase i, ((α i / α j : ℝ) : ℂ) ^ 2) /
    (1 + ∑ j ∈ Finset.univ.erase i, ((α i / α j : ℝ) : ℂ) ^ 2)

/-- Definitional unfolding of `freeReflectionCoeff`. -/
theorem freeReflectionCoeff_def {N : ℕ} (α : Fin N → ℝ) (i : Fin N) :
    freeReflectionCoeff α i =
      (1 - ∑ j ∈ Finset.univ.erase i, ((α i / α j : ℝ) : ℂ) ^ 2) /
        (1 + ∑ j ∈ Finset.univ.erase i, ((α i / α j : ℝ) : ℂ) ^ 2) :=
  freeReflectionCoeff.eq_1 α i

/-- Exact `N × N` scattering matrix `σ` for a free star graph with weights `α`. -/
noncomputable def freeScatteringMatrix {N : ℕ} (α : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ if j = i then freeReflectionCoeff α i
    else ((α i / α j : ℝ) : ℂ) * (1 + freeReflectionCoeff α i)

/-- Definitional unfolding of `freeScatteringMatrix`. -/
theorem freeScatteringMatrix_def {N : ℕ} (α : Fin N → ℝ) :
    freeScatteringMatrix α = Matrix.of fun i j ↦ if j = i then freeReflectionCoeff α i
      else ((α i / α j : ℝ) : ℂ) * (1 + freeReflectionCoeff α i) :=
  freeScatteringMatrix.eq_1 α

theorem freeScatteringMatrix_apply {N : ℕ} (α : Fin N → ℝ) (i j : Fin N) :
    freeScatteringMatrix α i j = if j = i then freeReflectionCoeff α i
      else ((α i / α j : ℝ) : ℂ) * (1 + freeReflectionCoeff α i) := by
  rw [freeScatteringMatrix_def]; rfl

@[simp] theorem freeScatteringMatrix_diag {N : ℕ} (α : Fin N → ℝ) (i : Fin N) :
    freeScatteringMatrix α i i = freeReflectionCoeff α i := by simp [freeScatteringMatrix_apply]

theorem freeScatteringMatrix_of_ne {N : ℕ} (α : Fin N → ℝ) {i j : Fin N} (hji : j ≠ i) :
    freeScatteringMatrix α i j = ((α i / α j : ℝ) : ℂ) * (1 + freeReflectionCoeff α i) := by
  simp [freeScatteringMatrix_apply, hji]

/-! ### 2. Shared Exponential Calculus & Vertex Matching Helpers -/

private lemma hasDerivAt_ofReal_cexp_const (r : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (r * (t : ℂ))) (r * Complex.exp (r * (x : ℂ))) x := by
  simpa [mul_comm] using ((hasDerivAt_id x).ofReal_comp.const_mul r).cexp

private lemma deriv_expLinearComb (a b r : ℂ) :
    deriv (fun t : ℝ ↦ a * Complex.exp (-r * (t : ℂ)) + b * Complex.exp (r * (t : ℂ))) =
      fun x : ℝ ↦
        (-a * r) * Complex.exp (-r * (x : ℂ)) + (b * r) * Complex.exp (r * (x : ℂ)) := by
  funext x
  convert (((hasDerivAt_ofReal_cexp_const (-r) x).const_mul a).add
    ((hasDerivAt_ofReal_cexp_const r x).const_mul b)).deriv using 1; ring

private lemma expLinearComb_contDiff_and_secondDeriv (a b r : ℂ) :
    ContDiff ℝ 2 (fun x : ℝ ↦ a * Complex.exp (-r * (x : ℂ)) + b * Complex.exp (r * (x : ℂ))) ∧
      ∀ x : ℝ, deriv (deriv (fun t : ℝ ↦
          a * Complex.exp (-r * (t : ℂ)) + b * Complex.exp (r * (t : ℂ)))) x =
        r ^ 2 * (a * Complex.exp (-r * (x : ℂ)) + b * Complex.exp (r * (x : ℂ))) := by
  refine ⟨(contDiff_const.mul (Complex.contDiff_exp.comp
    (contDiff_const.mul Complex.ofRealCLM.contDiff))).add (contDiff_const.mul
      (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff))), fun x ↦ ?_⟩
  rw [deriv_expLinearComb, deriv_expLinearComb]; ring

private lemma wave_bc1_iff {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, α j ≠ 0)
    (σ : Matrix (Fin N) (Fin N) ℂ) (i : Fin N) (ψ : Fin N → ℝ → ℂ)
    (hψ0 : ∀ j, ψ j 0 = (if j = i then 1 else 0) + σ i j) :
    SatisfiesContinuity α ψ ↔
      ∀ j ∈ Finset.univ.erase i, σ i j = ((α i / α j : ℝ) : ℂ) * (1 + σ i i) := by
  rw [satisfiesContinuity_iff]; constructor
  · intro hbc j hj; have h := hbc j i
    simp only [hψ0, Finset.ne_of_mem_erase hj, ↓reduceIte, zero_add] at h
    have hαj : (α j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hα j)
    push_cast; field_simp; linear_combination h
  · intro hoff j₁ j₂
    have hval : ∀ j : Fin N, (α j : ℂ) * ψ j 0 = (α i : ℂ) * (1 + σ i i) := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp [hψ0]
      · have hαj : (α j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hα j)
        simp only [hψ0, hji, ↓reduceIte, zero_add,
          hoff j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]; push_cast; field_simp
    rw [hval j₁, hval j₂]

private lemma wave_bc2_iff {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, α j ≠ 0)
    (σ : Matrix (Fin N) (Fin N) ℂ) (i : Fin N) {ω : Fin N → ℂ} (hωi : ω i ≠ 0)
    (ψ : Fin N → ℝ → ℂ)
    (hψ'0 : ∀ j, deriv (ψ j) 0 = Complex.I * ω j * (-(if j = i then 1 else 0) + σ i j)) :
    SatisfiesCurrentConservation α ψ ↔
      1 - σ i i =
        ∑ j ∈ Finset.univ.erase i, ((α i / α j : ℝ) : ℂ) * (ω j / ω i) * σ i j := by
  rw [satisfiesCurrentConservation_iff]
  have hαi : (α i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hα i)
  have hsum : (∑ j : Fin N, (α j : ℂ)⁻¹ * deriv (ψ j) 0) =
      (Complex.I * ω i * (α i : ℂ)⁻¹) * ((∑ j ∈ Finset.univ.erase i,
        ((α i / α j : ℝ) : ℂ) * (ω j / ω i) * σ i j) - (1 - σ i i)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]; simp_rw [hψ'0]
    rw [show (∑ j ∈ Finset.univ.erase i, (α j : ℂ)⁻¹ *
          (Complex.I * ω j * (-(if j = i then 1 else 0) + σ i j))) =
        (Complex.I * ω i * (α i : ℂ)⁻¹) * ∑ j ∈ Finset.univ.erase i,
          ((α i / α j : ℝ) : ℂ) * (ω j / ω i) * σ i j by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.ne_of_mem_erase hj, ↓reduceIte, neg_zero, zero_add]
      push_cast; field_simp]
    simp only [↓reduceIte]; ring
  rw [hsum, mul_eq_zero, or_iff_right
    (mul_ne_zero (mul_ne_zero Complex.I_ne_zero hωi) (inv_ne_zero hαi)), sub_eq_zero]
  exact eq_comm

private lemma wave_bc_solve_iff {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, α j ≠ 0)
    (σ : Matrix (Fin N) (Fin N) ℂ) (i : Fin N) {ω : Fin N → ℂ} (hωi : ω i ≠ 0)
    (ψ : Fin N → ℝ → ℂ) (hψ0 : ∀ j, ψ j 0 = (if j = i then 1 else 0) + σ i j)
    (hψ'0 : ∀ j, deriv (ψ j) 0 = Complex.I * ω j * (-(if j = i then 1 else 0) + σ i j))
    (hden : (1 + ∑ j ∈ Finset.univ.erase i, ((α i / α j : ℝ) : ℂ) ^ 2 * (ω j / ω i)) ≠ 0) :
    (SatisfiesContinuity α ψ ∧ SatisfiesCurrentConservation α ψ) ↔
      ∀ j : Fin N, σ i j =
        let S : ℂ := ∑ m ∈ Finset.univ.erase i, ((α i / α m : ℝ) : ℂ) ^ 2 * (ω m / ω i)
        if j = i then (1 - S) / (1 + S)
        else ((α i / α j : ℝ) : ℂ) * (1 + (1 - S) / (1 + S)) := by
  rw [wave_bc1_iff hα σ i ψ hψ0, wave_bc2_iff hα σ i hωi ψ hψ'0]
  let S : ℂ := ∑ m ∈ Finset.univ.erase i, ((α i / α m : ℝ) : ℂ) ^ 2 * (ω m / ω i)
  have hdenS : 1 + S ≠ 0 := hden
  have hS : ∀ c : ℂ, (∀ j ∈ Finset.univ.erase i, σ i j = ((α i / α j : ℝ) : ℂ) * c) →
      (∑ j ∈ Finset.univ.erase i, ((α i / α j : ℝ) : ℂ) * (ω j / ω i) * σ i j) = S * c := by
    intro c hc; rw [show S * c = ∑ j ∈ Finset.univ.erase i,
        ((α i / α j : ℝ) : ℂ) ^ 2 * (ω j / ω i) * c from Finset.sum_mul _ _ _]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hc j hj]; ring
  constructor
  · rintro ⟨hc1, hc2⟩; rw [hS (1 + σ i i) hc1] at hc2
    have hdiag : σ i i = (1 - S) / (1 + S) := by rw [eq_div_iff hdenS]; linear_combination -hc2
    intro j; by_cases hji : j = i
    · subst hji; simpa only [↓reduceIte] using hdiag
    · simpa only [hji, ↓reduceIte] using
        (hc1 j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)).trans (by rw [hdiag])
  · intro hrow
    have hdiag : σ i i = (1 - S) / (1 + S) := by simpa only [↓reduceIte] using hrow i
    have hc1 : ∀ j ∈ Finset.univ.erase i, σ i j = ((α i / α j : ℝ) : ℂ) * (1 + σ i i) := by
      intro j hj; have hj' := hrow j
      simp only [Finset.ne_of_mem_erase hj, ↓reduceIte] at hj'; exact hj'.trans (by rw [hdiag])
    refine ⟨hc1, ?_⟩; rw [hS (1 + σ i i) hc1, hdiag]; field_simp [hdenS]; ring

/-! ### 3. Free Star-Graph ODE, Boundary Conditions, and Unitarity -/

/-- The free scattering wave `scatteringWave σ k i j` solves `-y'' = k^2 y`. -/
theorem scatteringWave_solvesHelmholtz1D {N : ℕ} (σ : Matrix (Fin N) (Fin N) ℂ) (k : ℝ)
    (i j : Fin N) : SolvesHelmholtz1D k (scatteringWave σ k i j) := by
  rw [solvesHelmholtz1D_iff]
  let a : ℂ := if j = i then 1 else 0; let b : ℂ := σ i j; let r : ℂ := Complex.I * (k : ℂ)
  have hode := expLinearComb_contDiff_and_secondDeriv a b r
  rw [show scatteringWave σ k i j =
      fun x : ℝ ↦ a * Complex.exp (-r * (x : ℂ)) + b * Complex.exp (r * (x : ℂ)) from
    funext fun x ↦ by simp [a, b, r, mul_assoc]]
  refine ⟨hode.1, fun x ↦ ?_⟩
  rw [hode.2 x, show r ^ 2 = -((k : ℂ) ^ 2) by simp [r, mul_pow, Complex.I_sq]]; ring

/-- First derivative of `scatteringWave σ k i j` at `x = 0`. -/
theorem scatteringWave_deriv_zero {N : ℕ} (σ : Matrix (Fin N) (Fin N) ℂ) (k : ℝ)
    (i j : Fin N) : deriv (scatteringWave σ k i j) 0 =
      Complex.I * (k : ℂ) * (-(if j = i then 1 else 0) + σ i j) := by
  let a : ℂ := if j = i then 1 else 0; let b : ℂ := σ i j; let r : ℂ := Complex.I * (k : ℂ)
  rw [show scatteringWave σ k i j =
      fun x : ℝ ↦ a * Complex.exp (-r * (x : ℂ)) + b * Complex.exp (r * (x : ℂ)) from
    funext fun x ↦ by simp [a, b, r, mul_assoc], deriv_expLinearComb]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, a, b, r]; ring

/-- Vertex continuity `bc1` for `scatteringWave σ k i` iff `σ_{i,j} = (α_i / α_j)(1 + σ_{i,i})`
for all `j ≠ i`. -/
theorem scatteringWave_bc1_iff {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, α j ≠ 0)
    (σ : Matrix (Fin N) (Fin N) ℂ) (k : ℝ) (i : Fin N) :
    SatisfiesContinuity α (scatteringWave σ k i) ↔
      ∀ j ∈ Finset.univ.erase i, σ i j = ((α i / α j : ℝ) : ℂ) * (1 + σ i i) :=
  wave_bc1_iff hα σ i (scatteringWave σ k i) (scatteringWave_zero σ k i)

/-- Current conservation `bc2` for `scatteringWave σ k i` (`k ≠ 0`) iff
`1 - σ_{i,i} = ∑_{j ≠ i} (α_i / α_j) σ_{i,j}`. -/
theorem scatteringWave_bc2_iff {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, α j ≠ 0)
    (σ : Matrix (Fin N) (Fin N) ℂ) {k : ℝ} (hk : k ≠ 0) (i : Fin N) :
    SatisfiesCurrentConservation α (scatteringWave σ k i) ↔
      1 - σ i i = ∑ j ∈ Finset.univ.erase i, ((α i / α j : ℝ) : ℂ) * σ i j := by
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  simpa [div_self hkC] using
    wave_bc2_iff hα σ i hkC (scatteringWave σ k i) (scatteringWave_deriv_zero σ k i)

private lemma one_add_sum_div_sq_pos {N : ℕ} (α : Fin N → ℝ) (i : Fin N) :
    0 < 1 + ∑ j ∈ Finset.univ.erase i, (α i / α j) ^ 2 :=
  lt_add_of_lt_of_nonneg zero_lt_one (Finset.sum_nonneg fun j _ ↦ sq_nonneg (α i / α j))

private lemma complex_one_add_sum_div_sq_ne_zero {N : ℕ} (α : Fin N → ℝ) (i : Fin N) :
    (1 + ∑ j ∈ Finset.univ.erase i, ((α i / α j : ℝ) : ℂ) ^ 2) ≠ 0 := by
  rw [show (1 + ∑ j ∈ Finset.univ.erase i, ((α i / α j : ℝ) : ℂ) ^ 2) =
      ((1 + ∑ j ∈ Finset.univ.erase i, (α i / α j) ^ 2 : ℝ) : ℂ) by push_cast; rfl]
  exact Complex.ofReal_ne_zero.mpr (one_add_sum_div_sq_pos α i).ne'

/-- Identity `1 + σ_{i,i} = 2 / (1 + ∑_{j ≠ i} (α_i / α_j)^2)` for `freeReflectionCoeff`. -/
theorem one_add_freeReflectionCoeff {N : ℕ} (α : Fin N → ℝ) (i : Fin N) :
    1 + freeReflectionCoeff α i =
      2 / (1 + ∑ j ∈ Finset.univ.erase i, ((α i / α j : ℝ) : ℂ) ^ 2) := by
  rw [freeReflectionCoeff_def]; have hden := complex_one_add_sum_div_sq_ne_zero α i
  field_simp; ring

/-- For nonzero `α` and `k ≠ 0`, `scatteringWave σ k i` satisfies `bc1` and `bc2` iff row `i`
of `σ` equals row `i` of `freeScatteringMatrix α`. -/
theorem scatteringWave_bc_iff_eq_freeScatteringMatrix {N : ℕ} {α : Fin N → ℝ}
    (hα : ∀ j, α j ≠ 0) (σ : Matrix (Fin N) (Fin N) ℂ) {k : ℝ} (hk : k ≠ 0) (i : Fin N) :
    (SatisfiesContinuity α (scatteringWave σ k i) ∧
        SatisfiesCurrentConservation α (scatteringWave σ k i)) ↔
      ∀ j : Fin N, σ i j = freeScatteringMatrix α i j := by
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hden : (1 + ∑ j ∈ Finset.univ.erase i,
      ((α i / α j : ℝ) : ℂ) ^ 2 * ((k : ℂ) / (k : ℂ))) ≠ 0 := by
    simpa [div_self hkC] using complex_one_add_sum_div_sq_ne_zero α i
  simpa [div_self hkC, freeScatteringMatrix_apply, freeReflectionCoeff_def] using
    wave_bc_solve_iff hα σ i hkC (scatteringWave σ k i)
      (scatteringWave_zero σ k i) (scatteringWave_deriv_zero σ k i) hden

private lemma totalInvSq_pos {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, α j ≠ 0) (i : Fin N) :
    0 < ∑ k : Fin N, (α k ^ 2)⁻¹ :=
  lt_of_lt_of_le (inv_pos.mpr (sq_pos_of_ne_zero (hα i)))
    (Finset.single_le_sum (fun k _ ↦ inv_nonneg.mpr (sq_nonneg (α k))) (Finset.mem_univ i))

/-- Householder representation `σ_{i,j} = 2 α_i⁻¹ α_j⁻¹ / (∑_k α_k⁻²) - δ_{i,j}`. -/
theorem freeScatteringMatrix_eq_householder {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, α j ≠ 0)
    (i j : Fin N) : freeScatteringMatrix α i j =
      ((2 * ((α i)⁻¹ * (α j)⁻¹ / ∑ k : Fin N, (α k ^ 2)⁻¹) -
        if j = i then 1 else 0 : ℝ) : ℂ) := by
  let W : ℝ := ∑ k : Fin N, (α k ^ 2)⁻¹
  have hWC : (W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (totalInvSq_pos hα i).ne'
  have hαiC : (α i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hα i)
  have hαjC : (α j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hα j)
  have hcast : (1 + ∑ k ∈ Finset.univ.erase i, ((α i / α k : ℝ) : ℂ) ^ 2) =
      ((α i ^ 2 * W : ℝ) : ℂ) := by
    rw [show (1 + ∑ k ∈ Finset.univ.erase i, ((α i / α k : ℝ) : ℂ) ^ 2) =
        ((1 + ∑ k ∈ Finset.univ.erase i, (α i / α k) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      show 1 + ∑ k ∈ Finset.univ.erase i, (α i / α k) ^ 2 = α i ^ 2 * W by
        rw [show W = (α i ^ 2)⁻¹ + ∑ k ∈ Finset.univ.erase i, (α k ^ 2)⁻¹ from
            (Finset.add_sum_erase Finset.univ (fun k ↦ (α k ^ 2)⁻¹) (Finset.mem_univ i)).symm,
          mul_add, mul_inv_cancel₀ (pow_ne_zero 2 (hα i)), Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [div_pow, div_eq_mul_inv]]
  rw [show freeScatteringMatrix α i j = ((α i / α j : ℝ) : ℂ) * (1 + freeReflectionCoeff α i) -
      if j = i then 1 else 0 by
    rw [freeScatteringMatrix_apply]; split_ifs with hji <;> simp [hji, hα i],
    one_add_freeReflectionCoeff, hcast,
    show (∑ k : Fin N, (α k ^ 2)⁻¹) = W from rfl]
  split_ifs with hji
  · subst hji; push_cast; field_simp
  · push_cast; field_simp

/-- Symmetry of `freeScatteringMatrix α`: `σ_{i,j} = σ_{j,i}`. -/
theorem freeScatteringMatrix_symm {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, α j ≠ 0) (i j : Fin N) :
    freeScatteringMatrix α i j = freeScatteringMatrix α j i := by
  rw [freeScatteringMatrix_eq_householder hα i j, freeScatteringMatrix_eq_householder hα j i]
  have heq : (j = i) = (i = j) := propext eq_comm; simp [heq, mul_comm]

/-- Unitarity of `freeScatteringMatrix α`: `(σᴴ * σ) = 1` and `∑_j ‖σ_{i,j}‖^2 = 1`. -/
theorem freeScatteringMatrix_unitary {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, α j ≠ 0) :
    (freeScatteringMatrix α)ᴴ * freeScatteringMatrix α = 1 ∧
      ∀ i : Fin N, ∑ j : Fin N, ‖freeScatteringMatrix α i j‖ ^ 2 = 1 := by
  have hunit : (freeScatteringMatrix α)ᴴ * freeScatteringMatrix α = 1 := by
    ext i k; let W : ℝ := ∑ m : Fin N, (α m ^ 2)⁻¹
    have hW : W ≠ 0 := (totalInvSq_pos hα i).ne'
    have hentry : ((freeScatteringMatrix α)ᴴ * freeScatteringMatrix α) i k =
        ((∑ j : Fin N, (2 * ((α i)⁻¹ * (α j)⁻¹ / W) - if j = i then 1 else 0) *
          (2 * ((α j)⁻¹ * (α k)⁻¹ / W) - if k = j then 1 else 0) : ℝ) : ℂ) := by
      rw [Matrix.mul_apply]; push_cast; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.conjTranspose_apply, freeScatteringMatrix_symm hα j i,
        freeScatteringMatrix_eq_householder hα i j, freeScatteringMatrix_eq_householder hα j k]
      simp [W]
    have hreal : (∑ j : Fin N, (2 * ((α i)⁻¹ * (α j)⁻¹ / W) - if j = i then 1 else 0) *
          (2 * ((α j)⁻¹ * (α k)⁻¹ / W) - if k = j then 1 else 0)) = if i = k then 1 else 0 := by
      rw [show (∑ j : Fin N, (2 * ((α i)⁻¹ * (α j)⁻¹ / W) - if j = i then 1 else 0) *
            (2 * ((α j)⁻¹ * (α k)⁻¹ / W) - if k = j then 1 else 0)) =
          (4 * (α i)⁻¹ * (α k)⁻¹ / W ^ 2) * (∑ j : Fin N, (α j ^ 2)⁻¹) -
            (∑ j : Fin N, if k = j then 2 * ((α i)⁻¹ * (α j)⁻¹ / W) else 0) -
            (∑ j : Fin N, if j = i then 2 * ((α j)⁻¹ * (α k)⁻¹ / W) else 0) +
            (∑ j : Fin N, if j = i then (if k = j then (1 : ℝ) else 0) else 0) by
        rw [Finset.mul_sum]; simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, eq_comm]
      rw [show (∑ j : Fin N, (α j ^ 2)⁻¹) = W from rfl]
      linarith [show (4 * (α i)⁻¹ * (α k)⁻¹ / W ^ 2) * W -
        2 * ((α i)⁻¹ * (α k)⁻¹ / W) - 2 * ((α i)⁻¹ * (α k)⁻¹ / W) = 0 by field_simp; ring]
    rw [hentry, hreal, Matrix.one_apply]; split_ifs <;> simp
  refine ⟨hunit, fun i ↦ Complex.ofReal_injective ?_⟩
  have hdiag := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M i i) hunit
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hdiag
  simpa using show ((∑ j : Fin N, ‖freeScatteringMatrix α i j‖ ^ 2 : ℝ) : ℂ) = 1 by
    rw [← hdiag]; push_cast; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.conjTranspose_apply, freeScatteringMatrix_symm hα j i,
      freeScatteringMatrix_eq_householder hα i j, Complex.star_def, Complex.conj_ofReal,
      Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs]; push_cast; ring

/-! ### 4. Reflectionless Transparency Sum Rule and 3-Bond Witness -/

/-- Vanishing of `‖freeReflectionCoeff α i‖^2` is equivalent to `freeReflectionCoeff α i = 0`. -/
theorem norm_freeReflectionCoeff_sq_eq_zero_iff {N : ℕ} (α : Fin N → ℝ) (i : Fin N) :
    ‖freeReflectionCoeff α i‖ ^ 2 = 0 ↔ freeReflectionCoeff α i = 0 :=
  sq_eq_zero_iff.trans norm_eq_zero

/-- `freeReflectionCoeff α i = 0` if and only if `SumRule α i` holds. -/
theorem freeReflectionCoeff_eq_zero_iff_sumRule {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, α j ≠ 0)
    (i : Fin N) : freeReflectionCoeff α i = 0 ↔ SumRule α i := by
  rw [freeReflectionCoeff_def, div_eq_zero_iff,
    or_iff_left (complex_one_add_sum_div_sq_ne_zero α i), sub_eq_zero]
  rw [show (∑ j ∈ Finset.univ.erase i, ((α i / α j : ℝ) : ℂ) ^ 2) =
      ((∑ j ∈ Finset.univ.erase i, (α i / α j) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_one, Complex.ofReal_inj, eq_comm, sumRule_iff_sum_div_sq_eq_one (hα i)]

/-- Reflection probability `‖freeReflectionCoeff α i‖^2` vanishes iff `SumRule α i`. -/
theorem norm_freeReflectionCoeff_sq_eq_zero_iff_sumRule {N : ℕ} {α : Fin N → ℝ}
    (hα : ∀ j, α j ≠ 0) (i : Fin N) : ‖freeReflectionCoeff α i‖ ^ 2 = 0 ↔ SumRule α i :=
  (norm_freeReflectionCoeff_sq_eq_zero_iff α i).trans
    (freeReflectionCoeff_eq_zero_iff_sumRule hα i)

/-- A 1-bond star graph (`N = 1`) cannot satisfy `SumRule` with nonzero weight `α 0`. -/
theorem not_sumRule_one (α : Fin 1 → ℝ) (hα : α 0 ≠ 0) : ¬ SumRule α 0 := by
  rw [sumRule_iff, show Finset.univ.erase (0 : Fin 1) = ∅ by decide, Finset.sum_empty]
  exact inv_ne_zero (pow_ne_zero 2 hα)

/-- Concrete 3-bond transparent vertex witness `α = ![12 / 5, 3, 4]`. -/
theorem threeBondTransparentWitness :
    let α : Fin 3 → ℝ := ![12 / 5, 3, 4]
    SumRule α 0 ∧ freeReflectionCoeff α 0 = 0 ∧
      freeScatteringMatrix α 0 1 = 4 / 5 ∧ freeScatteringMatrix α 0 2 = 3 / 5 ∧
      (4 / 5 : ℝ) ^ 2 + (3 / 5 : ℝ) ^ 2 = 1 := by
  intro α
  have hα : ∀ j : Fin 3, α j ≠ 0 := fun j ↦ by fin_cases j <;> norm_num [α]
  have hsum : SumRule α 0 := by
    rw [sumRule_iff, show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide,
      Finset.sum_pair (by decide)]; norm_num [α]
  have hrefl : freeReflectionCoeff α 0 = 0 :=
    (freeReflectionCoeff_eq_zero_iff_sumRule hα 0).mpr hsum
  refine ⟨hsum, hrefl, ?_, ?_, by norm_num⟩ <;>
    · rw [freeScatteringMatrix_of_ne α (by decide), hrefl]; norm_num [α]

/-! ### 5. Driven Star Graph with Bond Potentials and Erratum Counterexample -/

/-- Driven star-graph ansatz `Ψ_{i,j}(x) = δ_{j,i} e^{-i √(k^2 - V_j(x)) x} +
σ_{i,j} e^{i √(k^2 - V_j(x)) x}`. -/
noncomputable def drivenWaveAnsatz {N : ℕ} (V : Fin N → ℝ → ℝ)
    (σ : Matrix (Fin N) (Fin N) ℂ) (k : ℝ) (i j : Fin N) (x : ℝ) : ℂ :=
  (if j = i then 1 else 0) * Complex.exp (-Complex.I * tbcSqrt (k ^ 2 - V j x) * (x : ℂ)) +
    σ i j * Complex.exp (Complex.I * tbcSqrt (k ^ 2 - V j x) * (x : ℂ))

/-- Definitional unfolding of `drivenWaveAnsatz`. -/
theorem drivenWaveAnsatz_def {N : ℕ} (V : Fin N → ℝ → ℝ) (σ : Matrix (Fin N) (Fin N) ℂ)
    (k : ℝ) (i j : Fin N) : drivenWaveAnsatz V σ k i j = fun x : ℝ ↦
      (if j = i then 1 else 0) * Complex.exp (-Complex.I * tbcSqrt (k ^ 2 - V j x) * (x : ℂ)) +
        σ i j * Complex.exp (Complex.I * tbcSqrt (k ^ 2 - V j x) * (x : ℂ)) :=
  funext (drivenWaveAnsatz.eq_1 V σ k i j)

@[simp] theorem drivenWaveAnsatz_apply {N : ℕ} (V : Fin N → ℝ → ℝ)
    (σ : Matrix (Fin N) (Fin N) ℂ) (k : ℝ) (i j : Fin N) (x : ℝ) :
    drivenWaveAnsatz V σ k i j x =
      (if j = i then 1 else 0) * Complex.exp (-Complex.I * tbcSqrt (k ^ 2 - V j x) * (x : ℂ)) +
        σ i j * Complex.exp (Complex.I * tbcSqrt (k ^ 2 - V j x) * (x : ℂ)) :=
  drivenWaveAnsatz.eq_1 V σ k i j x

/-- Value of `drivenWaveAnsatz V σ k i j` at `x = 0`. -/
theorem drivenWaveAnsatz_zero {N : ℕ} (V : Fin N → ℝ → ℝ)
    (σ : Matrix (Fin N) (Fin N) ℂ) (k : ℝ) (i j : Fin N) :
    drivenWaveAnsatz V σ k i j 0 = (if j = i then 1 else 0) + σ i j := by simp

private lemma hasDerivAt_expPM (a b : ℂ) {g : ℝ → ℝ} {g' x : ℝ} (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t : ℝ ↦ a * Complex.exp (-Complex.I * (g t : ℂ)) +
        b * Complex.exp (Complex.I * (g t : ℂ)))
      ((-Complex.I * a * Complex.exp (-Complex.I * (g x : ℂ)) +
        Complex.I * b * Complex.exp (Complex.I * (g x : ℂ))) * (g' : ℂ)) x := by
  convert (((hg.ofReal_comp.const_mul (-Complex.I)).cexp).const_mul a).add
    (((hg.ofReal_comp.const_mul Complex.I).cexp).const_mul b) using 1; ring

/-- Exact vertex derivative at `x = 0` for `drivenWaveAnsatz` when `V_j` is differentiable at
`0` and `V_j(0) < k^2`. -/
theorem drivenWaveAnsatz_deriv_zero {N : ℕ} (V : Fin N → ℝ → ℝ)
    (σ : Matrix (Fin N) (Fin N) ℂ) (k : ℝ) (i j : Fin N)
    (hVdiff : DifferentiableAt ℝ (V j) 0) (hVk : V j 0 < k ^ 2) :
    deriv (drivenWaveAnsatz V σ k i j) 0 =
      Complex.I * tbcSqrt (k ^ 2 - V j 0) * (-(if j = i then 1 else 0) + σ i j) := by
  have hpos : 0 < k ^ 2 - V j 0 := sub_pos.mpr hVk
  have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (k ^ 2 - V j x))
      ((-deriv (V j) 0) / (2 * Real.sqrt (k ^ 2 - V j 0))) 0 :=
    (hVdiff.hasDerivAt.const_sub (k ^ 2)).sqrt hpos.ne'
  have hg : HasDerivAt (fun x : ℝ ↦ Real.sqrt (k ^ 2 - V j x) * x)
      (Real.sqrt (k ^ 2 - V j 0)) 0 := by simpa using! hsqrt.mul (hasDerivAt_id (0 : ℝ))
  have hcont : ContinuousAt (fun x : ℝ ↦ k ^ 2 - V j x) 0 :=
    continuousAt_const.sub hVdiff.continuousAt
  have hev_eq : drivenWaveAnsatz V σ k i j =ᶠ[nhds (0 : ℝ)] fun x ↦
      (if j = i then 1 else 0) *
          Complex.exp (-Complex.I * ((Real.sqrt (k ^ 2 - V j x) * x : ℝ) : ℂ)) +
        σ i j * Complex.exp (Complex.I * ((Real.sqrt (k ^ 2 - V j x) * x : ℝ) : ℂ)) :=
    (hcont.eventually (Ioi_mem_nhds hpos)).mono fun x hx ↦ by
      simp only [drivenWaveAnsatz_apply, tbcSqrt_of_nonneg hx.le]; push_cast; ring_nf
  rw [((hasDerivAt_expPM (if j = i then 1 else 0) (σ i j) hg).congr_of_eventuallyEq hev_eq).deriv]
  simp only [mul_zero, Complex.ofReal_zero, Complex.exp_zero, tbcSqrt_of_nonneg hpos.le]; ring

/-- Second-derivative discrepancy at `x = 0` for `drivenWaveAnsatz` when `V_j` is `C^2` at `0`
and `V_j(0) < k^2`. -/
theorem drivenWaveAnsatz_secondDeriv_zero {N : ℕ} (V : Fin N → ℝ → ℝ)
    (σ : Matrix (Fin N) (Fin N) ℂ) (k : ℝ) (i j : Fin N)
    (hV2 : ContDiffAt ℝ 2 (V j) 0) (hVk : V j 0 < k ^ 2) :
    -deriv (deriv (drivenWaveAnsatz V σ k i j)) 0 +
        (V j 0 : ℂ) * drivenWaveAnsatz V σ k i j 0 =
      (k ^ 2 : ℂ) * drivenWaveAnsatz V σ k i j 0 +
        Complex.I * (σ i j - if j = i then 1 else 0) *
          (((deriv (V j) 0 : ℝ) : ℂ) / tbcSqrt (k ^ 2 - V j 0)) := by
  have hpos : 0 < k ^ 2 - V j 0 := sub_pos.mpr hVk
  let f : ℝ → ℝ := fun x ↦ k ^ 2 - V j x
  have hf2 : ContDiffAt ℝ 2 f 0 := contDiffAt_const.sub hV2
  have hf_ev_pos : ∀ᶠ x in nhds (0 : ℝ), 0 < f x :=
    (hf2.differentiableAt (by norm_num)).continuousAt.eventually (Ioi_mem_nhds hpos)
  let q : ℝ → ℝ := fun x ↦ Real.sqrt (f x); let g : ℝ → ℝ := fun x ↦ q x * x
  have hq_ev : ∀ᶠ x in nhds (0 : ℝ), HasDerivAt q (deriv f x / (2 * q x)) x :=
    (hf_ev_pos.and ((hf2.eventually (by simp)).mono fun _ hx ↦
      hx.differentiableAt (by norm_num))).mono fun _ ⟨hxpos, hxdiff⟩ ↦
      hxdiff.hasDerivAt.sqrt hxpos.ne'
  have hg_ev : ∀ᶠ x in nhds (0 : ℝ), HasDerivAt g (deriv f x / (2 * q x) * x + q x) x :=
    hq_ev.mono fun x hqx ↦ by simpa using! hqx.mul (hasDerivAt_id x)
  have hg'' : HasDerivAt (deriv g) (deriv f 0 / q 0) 0 := by
    have hmul : HasDerivAt (fun x ↦ deriv f x / (2 * q x) * x) (deriv f 0 / (2 * q 0)) 0 := by
      simpa using! (((hf2.derivWithin (m := (1 : ℕ∞)) (by norm_num)).differentiableAt
        (by norm_num)).hasDerivAt.div ((hq_ev.self_of_nhds).const_mul 2)
        (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr hpos).ne')).mul (hasDerivAt_id (0 : ℝ))
    refine ((hmul.add (hq_ev.self_of_nhds)).congr_of_eventuallyEq
      (hg_ev.mono fun _ h ↦ h.deriv)).congr_deriv ?_; ring
  have hg0d : HasDerivAt g (q 0) 0 := by simpa using hg_ev.self_of_nhds
  let a : ℂ := if j = i then 1 else 0; let b : ℂ := σ i j
  have hψ_ev : drivenWaveAnsatz V σ k i j =ᶠ[nhds (0 : ℝ)] fun x ↦
      a * Complex.exp (-Complex.I * (g x : ℂ)) + b * Complex.exp (Complex.I * (g x : ℂ)) :=
    hf_ev_pos.mono fun x hx ↦ by
      simp only [drivenWaveAnsatz_apply, a, b, g, q, f, tbcSqrt_of_nonneg hx.le]
      push_cast; ring_nf
  have hderiv_ev : deriv (drivenWaveAnsatz V σ k i j) =ᶠ[nhds (0 : ℝ)]
      fun x ↦ (-Complex.I * a * Complex.exp (-Complex.I * (g x : ℂ)) +
        Complex.I * b * Complex.exp (Complex.I * (g x : ℂ))) * ((deriv g x : ℝ) : ℂ) :=
    (hψ_ev.eventually_nhds.and hg_ev).mono fun _ ⟨hl, hgx⟩ ↦
      ((hasDerivAt_expPM a b hgx.differentiableAt.hasDerivAt).congr_of_eventuallyEq hl).deriv
  have hcoeff : HasDerivAt (fun x : ℝ ↦ -Complex.I * a * Complex.exp (-Complex.I * (g x : ℂ)) +
        Complex.I * b * Complex.exp (Complex.I * (g x : ℂ))) ((-(a + b)) * (q 0 : ℂ)) 0 := by
    convert hasDerivAt_expPM (-Complex.I * a) (Complex.I * b) hg0d using 1
    simp only [g, mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one]
    linear_combination -((a + b) * (q 0 : ℂ)) * Complex.I_sq
  rw [show deriv (deriv (drivenWaveAnsatz V σ k i j)) 0 = (-(a + b)) * ((q 0 : ℂ) ^ 2) +
        Complex.I * (b - a) * ((deriv f 0 / q 0 : ℝ) : ℂ) by
      rw [((hcoeff.mul hg''.ofReal_comp).congr_of_eventuallyEq hderiv_ev).deriv]
      simp only [g, mul_zero, hg0d.deriv, Complex.ofReal_zero, Complex.exp_zero, mul_one]; ring,
    show (q 0 : ℂ) ^ 2 = (k ^ 2 - V j 0 : ℂ) by exact_mod_cast Real.sq_sqrt hpos.le,
    show deriv f 0 = -deriv (V j) 0 from
      ((hV2.differentiableAt (by norm_num)).hasDerivAt.const_sub (k ^ 2)).deriv,
    tbcSqrt_of_nonneg hpos.le]
  simp only [drivenWaveAnsatz_zero, a, b, q, f]; push_cast; ring

/-- Erratum theorem: whenever `V_j` is `C^2` at `0` with `V_j(0) < k^2`, `deriv (V j) 0 ≠ 0`,
and `σ_{i,j} ≠ δ_{j,i}`, `drivenWaveAnsatz` fails `seV` at `x = 0` and `SolvesSchrodinger1D`. -/
theorem drivenWaveAnsatz_fails_seV_of_deriv_ne_zero {N : ℕ} (V : Fin N → ℝ → ℝ)
    (σ : Matrix (Fin N) (Fin N) ℂ) (k : ℝ) (i j : Fin N)
    (hV2 : ContDiffAt ℝ 2 (V j) 0) (hVk : V j 0 < k ^ 2)
    (hdV : deriv (V j) 0 ≠ 0) (hσ : σ i j ≠ if j = i then 1 else 0) :
    -deriv (deriv (drivenWaveAnsatz V σ k i j)) 0 +
        (V j 0 : ℂ) * drivenWaveAnsatz V σ k i j 0 ≠
      (k ^ 2 : ℂ) * drivenWaveAnsatz V σ k i j 0 ∧
        ¬ SolvesSchrodinger1D (V j) (k ^ 2) (drivenWaveAnsatz V σ k i j) := by
  have hsqrt_ne : tbcSqrt (k ^ 2 - V j 0) ≠ 0 := by
    rw [ne_eq, tbcSqrt_eq_zero_iff]; exact (sub_pos.mpr hVk).ne'
  have hneq : -deriv (deriv (drivenWaveAnsatz V σ k i j)) 0 +
      (V j 0 : ℂ) * drivenWaveAnsatz V σ k i j 0 ≠
      (k ^ 2 : ℂ) * drivenWaveAnsatz V σ k i j 0 := by
    rw [drivenWaveAnsatz_secondDeriv_zero V σ k i j hV2 hVk]
    exact add_ne_left.mpr (mul_ne_zero (mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr hσ))
      (div_ne_zero (Complex.ofReal_ne_zero.mpr hdV) hsqrt_ne))
  refine ⟨hneq, fun hsol ↦ hneq ?_⟩
  rw [solvesSchrodinger1D_iff] at hsol; simpa using hsol.2 0

/-- Concrete counterexample showing `wfV` fails `seV` for `V _ x = x`, `k = 2`, `N = 2`,
`i = 0`, `j = 1`, and unitary matrix `σ = ![![0, 1], ![1, 0]]`. -/
theorem drivenWaveAnsatz_linear_potential_counterexample :
    let V : Fin 2 → ℝ → ℝ := fun _ x ↦ x;
    let σ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]];
    -deriv (deriv (drivenWaveAnsatz V σ 2 0 1)) 0 +
        (V 1 0 : ℂ) * drivenWaveAnsatz V σ 2 0 1 0 ≠
      (2 ^ 2 : ℂ) * drivenWaveAnsatz V σ 2 0 1 0 ∧
        ¬ SolvesSchrodinger1D (V 1) (2 ^ 2) (drivenWaveAnsatz V σ 2 0 1) := by
  intro V σ; exact drivenWaveAnsatz_fails_seV_of_deriv_ne_zero V σ 2 0 1 contDiffAt_id
    (by norm_num [V]) (by simp [V]) (by simp [σ])

/-! ### 6. Repaired Piecewise-Constant Bond Potential Scattering -/

/-- For constant-per-bond potentials `V₀`, `drivenWaveAnsatz` solves `-y'' + V₀_j y = k^2 y`. -/
theorem constPotWave_solvesSchrodinger1D {N : ℕ} (V₀ : Fin N → ℝ)
    (σ : Matrix (Fin N) (Fin N) ℂ) (k : ℝ) (i j : Fin N) :
    SolvesSchrodinger1D (fun _ ↦ V₀ j) (k ^ 2) (drivenWaveAnsatz (fun j _ ↦ V₀ j) σ k i j) := by
  rw [solvesSchrodinger1D_iff]
  let r : ℂ := Complex.I * tbcSqrt (k ^ 2 - V₀ j)
  have hode := expLinearComb_contDiff_and_secondDeriv (if j = i then 1 else 0) (σ i j) r
  rw [show drivenWaveAnsatz (fun j _ ↦ V₀ j) σ k i j = fun x : ℝ ↦
      (if j = i then 1 else 0) * Complex.exp (-r * (x : ℂ)) +
        σ i j * Complex.exp (r * (x : ℂ)) from funext fun x ↦ by simp [r, mul_assoc]]
  refine ⟨hode.1, fun x ↦ ?_⟩
  rw [hode.2 x, show r ^ 2 = -((k : ℂ) ^ 2 - (V₀ j : ℂ)) by
    rw [show r ^ 2 = Complex.I ^ 2 * tbcSqrt (k ^ 2 - V₀ j) ^ 2 by ring, Complex.I_sq, tbcSqrt_sq]
    push_cast; ring]
  push_cast; ring

/-- Diagonal reflection coefficient `σ_{i,i}` for constant bond potentials `V₀`. -/
noncomputable def constPotReflectionCoeff {N : ℕ} (α V₀ : Fin N → ℝ) (k : ℝ) (i : Fin N) : ℂ :=
  (1 - ∑ j ∈ Finset.univ.erase i,
      ((α i / α j : ℝ) : ℂ) ^ 2 * (tbcSqrt (k ^ 2 - V₀ j) / tbcSqrt (k ^ 2 - V₀ i))) /
    (1 + ∑ j ∈ Finset.univ.erase i,
      ((α i / α j : ℝ) : ℂ) ^ 2 * (tbcSqrt (k ^ 2 - V₀ j) / tbcSqrt (k ^ 2 - V₀ i)))

/-- Definitional unfolding of `constPotReflectionCoeff`. -/
theorem constPotReflectionCoeff_def {N : ℕ} (α V₀ : Fin N → ℝ) (k : ℝ) (i : Fin N) :
    constPotReflectionCoeff α V₀ k i =
      (1 - ∑ j ∈ Finset.univ.erase i,
          ((α i / α j : ℝ) : ℂ) ^ 2 * (tbcSqrt (k ^ 2 - V₀ j) / tbcSqrt (k ^ 2 - V₀ i))) /
        (1 + ∑ j ∈ Finset.univ.erase i,
          ((α i / α j : ℝ) : ℂ) ^ 2 * (tbcSqrt (k ^ 2 - V₀ j) / tbcSqrt (k ^ 2 - V₀ i))) :=
  constPotReflectionCoeff.eq_1 α V₀ k i

/-- Exact scattering matrix `σ` for constant-per-bond potentials `V₀`. -/
noncomputable def constPotScatteringMatrix {N : ℕ} (α V₀ : Fin N → ℝ) (k : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ if j = i then constPotReflectionCoeff α V₀ k i
    else ((α i / α j : ℝ) : ℂ) * (1 + constPotReflectionCoeff α V₀ k i)

/-- Definitional unfolding of `constPotScatteringMatrix`. -/
theorem constPotScatteringMatrix_def {N : ℕ} (α V₀ : Fin N → ℝ) (k : ℝ) :
    constPotScatteringMatrix α V₀ k = Matrix.of fun i j ↦
      if j = i then constPotReflectionCoeff α V₀ k i
      else ((α i / α j : ℝ) : ℂ) * (1 + constPotReflectionCoeff α V₀ k i) :=
  constPotScatteringMatrix.eq_1 α V₀ k

theorem constPotScatteringMatrix_apply {N : ℕ} (α V₀ : Fin N → ℝ) (k : ℝ) (i j : Fin N) :
    constPotScatteringMatrix α V₀ k i j = if j = i then constPotReflectionCoeff α V₀ k i
      else ((α i / α j : ℝ) : ℂ) * (1 + constPotReflectionCoeff α V₀ k i) := by
  rw [constPotScatteringMatrix_def]; rfl

@[simp] theorem constPotScatteringMatrix_diag {N : ℕ} (α V₀ : Fin N → ℝ) (k : ℝ) (i : Fin N) :
    constPotScatteringMatrix α V₀ k i i = constPotReflectionCoeff α V₀ k i := by
  simp [constPotScatteringMatrix_apply]

theorem constPotScatteringMatrix_of_ne {N : ℕ} (α V₀ : Fin N → ℝ) (k : ℝ) {i j : Fin N}
    (hji : j ≠ i) : constPotScatteringMatrix α V₀ k i j =
      ((α i / α j : ℝ) : ℂ) * (1 + constPotReflectionCoeff α V₀ k i) := by
  simp [constPotScatteringMatrix_apply, hji]

private lemma constPotSum_eq_ofReal {N : ℕ} (α V₀ : Fin N → ℝ) {k : ℝ}
    (hVk : ∀ j, V₀ j < k ^ 2) (i : Fin N) :
    (∑ j ∈ Finset.univ.erase i,
        ((α i / α j : ℝ) : ℂ) ^ 2 * (tbcSqrt (k ^ 2 - V₀ j) / tbcSqrt (k ^ 2 - V₀ i))) =
      ((∑ j ∈ Finset.univ.erase i, (α i / α j) ^ 2 *
        (Real.sqrt (k ^ 2 - V₀ j) / Real.sqrt (k ^ 2 - V₀ i)) : ℝ) : ℂ) := by
  push_cast; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [tbcSqrt_of_nonneg (sub_pos.mpr (hVk j)).le, tbcSqrt_of_nonneg (sub_pos.mpr (hVk i)).le]

private lemma complex_constPot_den_ne_zero {N : ℕ} {α V₀ : Fin N → ℝ} {k : ℝ}
    (hVk : ∀ j, V₀ j < k ^ 2) (i : Fin N) :
    (1 + ∑ j ∈ Finset.univ.erase i,
      ((α i / α j : ℝ) : ℂ) ^ 2 * (tbcSqrt (k ^ 2 - V₀ j) / tbcSqrt (k ^ 2 - V₀ i))) ≠ 0 := by
  rw [constPotSum_eq_ofReal α V₀ hVk i, ← Complex.ofReal_one, ← Complex.ofReal_add]
  exact Complex.ofReal_ne_zero.mpr (lt_add_of_lt_of_nonneg zero_lt_one (Finset.sum_nonneg
    fun _ _ ↦ mul_nonneg (sq_nonneg _)
      (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))).ne'

/-- For constant-per-bond potentials `V₀` with `∀ j, V₀ j < k^2` and nonzero `α`, the
piecewise-constant wave satisfies `bc1` and `bc2` iff row `i` of `σ` equals row `i` of
`constPotScatteringMatrix α V₀ k`. -/
theorem constPotWave_bc_iff_eq_constPotScatteringMatrix {N : ℕ} {α V₀ : Fin N → ℝ}
    (hα : ∀ j, α j ≠ 0) (k : ℝ) (hVk : ∀ j, V₀ j < k ^ 2)
    (σ : Matrix (Fin N) (Fin N) ℂ) (i : Fin N) :
    (SatisfiesContinuity α (drivenWaveAnsatz (fun j _ ↦ V₀ j) σ k i) ∧
        SatisfiesCurrentConservation α (drivenWaveAnsatz (fun j _ ↦ V₀ j) σ k i)) ↔
      ∀ j : Fin N, σ i j = constPotScatteringMatrix α V₀ k i j := by
  simpa [constPotScatteringMatrix_apply, constPotReflectionCoeff_def] using
    wave_bc_solve_iff hα σ i (by rw [ne_eq, tbcSqrt_eq_zero_iff]; exact (sub_pos.mpr (hVk i)).ne')
      (drivenWaveAnsatz (fun j _ ↦ V₀ j) σ k i) (drivenWaveAnsatz_zero _ σ k i)
      (fun j ↦ drivenWaveAnsatz_deriv_zero _ σ k i j (differentiableAt_const (V₀ j)) (hVk j))
      (complex_constPot_den_ne_zero hVk i)

/-- Energy-dependent vertex transparency sum rule `sumruleV` for bond potentials `V₀`. -/
def DrivenSumRule {N : ℕ} (α V₀ : Fin N → ℝ) (k : ℝ) (i : Fin N) : Prop :=
  Real.sqrt (k ^ 2 - V₀ i) / α i ^ 2 =
    ∑ j ∈ Finset.univ.erase i, Real.sqrt (k ^ 2 - V₀ j) / α j ^ 2

/-- Definitional unfolding of `DrivenSumRule`. -/
theorem drivenSumRule_def {N : ℕ} (α V₀ : Fin N → ℝ) (k : ℝ) (i : Fin N) :
    DrivenSumRule α V₀ k i =
      (Real.sqrt (k ^ 2 - V₀ i) / α i ^ 2 =
        ∑ j ∈ Finset.univ.erase i, Real.sqrt (k ^ 2 - V₀ j) / α j ^ 2) :=
  DrivenSumRule.eq_1 α V₀ k i

@[simp] theorem drivenSumRule_iff {N : ℕ} {α V₀ : Fin N → ℝ} {k : ℝ} {i : Fin N} :
    DrivenSumRule α V₀ k i ↔
      Real.sqrt (k ^ 2 - V₀ i) / α i ^ 2 =
        ∑ j ∈ Finset.univ.erase i, Real.sqrt (k ^ 2 - V₀ j) / α j ^ 2 :=
  Iff.of_eq (drivenSumRule_def α V₀ k i)

/-- Vanishing of `constPotReflectionCoeff α V₀ k i` is equivalent to `DrivenSumRule α V₀ k i`
when `∀ j, α j ≠ 0` and `∀ j, V₀ j < k^2`. -/
theorem constPotReflectionCoeff_eq_zero_iff {N : ℕ} {α V₀ : Fin N → ℝ} {k : ℝ}
    (hα : ∀ j, α j ≠ 0) (hVk : ∀ j, V₀ j < k ^ 2) (i : Fin N) :
    constPotReflectionCoeff α V₀ k i = 0 ↔ DrivenSumRule α V₀ k i := by
  rw [constPotReflectionCoeff_def, div_eq_zero_iff,
    or_iff_left (complex_constPot_den_ne_zero hVk i), sub_eq_zero, drivenSumRule_iff,
    constPotSum_eq_ofReal α V₀ hVk i, ← Complex.ofReal_one, Complex.ofReal_inj]
  have hsqrt_i : Real.sqrt (k ^ 2 - V₀ i) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr (hVk i))).ne'
  have hαi : α i ≠ 0 := hα i
  rw [show (∑ j ∈ Finset.univ.erase i, (α i / α j) ^ 2 *
        (Real.sqrt (k ^ 2 - V₀ j) / Real.sqrt (k ^ 2 - V₀ i))) =
      (α i ^ 2 / Real.sqrt (k ^ 2 - V₀ i)) *
        ∑ j ∈ Finset.univ.erase i, Real.sqrt (k ^ 2 - V₀ j) / α j ^ 2 by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
  exact ⟨fun h ↦ by field_simp at h ⊢; linarith, fun h ↦ by field_simp at h ⊢; linarith⟩

/-- When all constant bond potentials coincide (`∀ j, V₀ j = V₀ i`) with `V₀ i < k^2`,
`DrivenSumRule α V₀ k i` reduces to `SumRule α i`. -/
theorem constPot_sumRule_eq_free_of_const {N : ℕ} {α V₀ : Fin N → ℝ} {k : ℝ} {i : Fin N}
    (hV : ∀ j, V₀ j = V₀ i) (hVk : V₀ i < k ^ 2) : DrivenSumRule α V₀ k i ↔ SumRule α i := by
  rw [drivenSumRule_iff, sumRule_iff, show (∑ j ∈ Finset.univ.erase i,
        Real.sqrt (k ^ 2 - V₀ j) / α j ^ 2) =
      Real.sqrt (k ^ 2 - V₀ i) * ∑ j ∈ Finset.univ.erase i, (α j ^ 2)⁻¹ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hV j, div_eq_mul_inv],
    div_eq_mul_inv]
  exact mul_right_inj' (Real.sqrt_pos.mpr (sub_pos.mpr hVk)).ne'

end Papers.arxiv_2312_01448

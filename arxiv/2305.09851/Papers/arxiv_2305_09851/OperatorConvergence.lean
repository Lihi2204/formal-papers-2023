module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Domingos Djinja, Sergei Silvestrov, and Alex Behakanira Tumwesigye, "Convergence of commutator of
linear integral operators with separable kernel representing monomial covariance type commutation
relations in L_p", arXiv:2305.09851 (v1), https://arxiv.org/abs/2305.09851. Original
paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2305.09851/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Norm Convergence of Operator Commutators

Bounded-operator commutator convergence criteria and the `ℝ²` Euclidean counterexample from
Djinja, Silvestrov, and Tumwesigye (`arXiv:2305.09851v1`):

1. Operator-norm convergence of commutators `C m * D - D * C m`, `C * D m - D m * C`, and
   `C m * D m - D m * C m` to `0` under norm convergence of the factors
   (`tendsto_commutator_left_zero_iff_commute`, `tendsto_commutator_right_zero_iff_commute`,
   `tendsto_commutator_zero_iff_commute`).
2. The concrete `ℝ²` Euclidean diagonal matrix counterexample
   (`commutatorCounterexampleLeft`, `commutatorCounterexampleRight`) showing that vanishing
   commutators do not force operator-norm convergence.

## Main declarations

- `Papers.«arxiv-2305.09851».tendsto_commutator_left_zero_iff_commute`,
  `Papers.«arxiv-2305.09851».tendsto_commutator_right_zero_iff_commute`,
  `Papers.«arxiv-2305.09851».tendsto_commutator_zero_iff_commute`.
- `Papers.«arxiv-2305.09851».commutatorCounterexampleLeft`,
  `Papers.«arxiv-2305.09851».commutatorCounterexampleRight`,
  `Papers.«arxiv-2305.09851».commutatorCounterexample_commute`,
  `Papers.«arxiv-2305.09851».not_exists_tendsto_commutatorCounterexampleLeft`.

## Source correspondence

- `\label{LemmaOnseSequenceConvOptorsCommute}` (`main.tex:774-800`):
  `tendsto_commutator_left_zero_iff_commute`, `tendsto_commutator_right_zero_iff_commute`.
- Remark 3 (`main.tex:802-822`): `commutatorCounterexampleLeft`,
  `commutatorCounterexampleRight`, `commutatorCounterexample_commute`,
  `not_exists_tendsto_commutatorCounterexampleLeft`.
- `\label{LemmaTwoOpSequencesConvOptorsCommute}` (`main.tex:824-857`):
  `tendsto_commutator_zero_iff_commute`.
-/

public section

namespace Papers.arxiv_2305_09851

open Filter
open scoped Topology

/-! ### Section 1: Norm convergence of operator commutators -/

section CommutatorConvergence

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- If a sequence `C : ℕ → E →L[𝕜] E` converges in operator norm to `C₀`, then the commutators
`C m * D - D * C m` converge in operator norm to `0` if and only if `C₀` and `D` commute. -/
theorem tendsto_commutator_left_zero_iff_commute {C : ℕ → E →L[𝕜] E} {C₀ D : E →L[𝕜] E}
    (hC : Tendsto C atTop (𝓝 C₀)) :
    Tendsto (fun m ↦ C m * D - D * C m) atTop (𝓝 0) ↔ C₀ * D = D * C₀ := by
  have hlim : Tendsto (fun m ↦ C m * D - D * C m) atTop (𝓝 (C₀ * D - D * C₀)) :=
    (hC.mul_const D).sub (hC.const_mul D)
  constructor
  · intro h0
    exact sub_eq_zero.1 (tendsto_nhds_unique hlim h0)
  · intro hcomm
    simpa only [hcomm, sub_self] using hlim

/-- Symmetric form: if a sequence `D : ℕ → E →L[𝕜] E` converges in operator norm to `D₀`, then
the commutators `C * D m - D m * C` converge in operator norm to `0` if and only if `C` and `D₀`
commute. -/
theorem tendsto_commutator_right_zero_iff_commute {C D₀ : E →L[𝕜] E} {D : ℕ → E →L[𝕜] E}
    (hD : Tendsto D atTop (𝓝 D₀)) :
    Tendsto (fun m ↦ C * D m - D m * C) atTop (𝓝 0) ↔ C * D₀ = D₀ * C := by
  have hlim : Tendsto (fun m ↦ C * D m - D m * C) atTop (𝓝 (C * D₀ - D₀ * C)) :=
    (hD.const_mul C).sub (hD.mul_const C)
  constructor
  · intro h0
    exact sub_eq_zero.1 (tendsto_nhds_unique hlim h0)
  · intro hcomm
    simpa only [hcomm, sub_self] using hlim

/-- If two sequences `C, D : ℕ → E →L[𝕜] E` converge in operator norm to `C₀` and `D₀`
respectively, then the commutators `C m * D m - D m * C m` converge in operator norm to `0` if
and only if `C₀` and `D₀` commute. -/
theorem tendsto_commutator_zero_iff_commute {C D : ℕ → E →L[𝕜] E} {C₀ D₀ : E →L[𝕜] E}
    (hC : Tendsto C atTop (𝓝 C₀)) (hD : Tendsto D atTop (𝓝 D₀)) :
    Tendsto (fun m ↦ C m * D m - D m * C m) atTop (𝓝 0) ↔ C₀ * D₀ = D₀ * C₀ := by
  have hlim : Tendsto (fun m ↦ C m * D m - D m * C m) atTop (𝓝 (C₀ * D₀ - D₀ * C₀)) :=
    (hC.mul hD).sub (hD.mul hC)
  constructor
  · intro h0
    exact sub_eq_zero.1 (tendsto_nhds_unique hlim h0)
  · intro hcomm
    simpa only [hcomm, sub_self] using hlim

end CommutatorConvergence

section CommutatorCounterexample

/-- Diagonal operator `diag((-1)^m, 1)` on `EuclideanSpace ℝ (Fin 2)` (with the genuine Euclidean
operator norm). -/
noncomputable def commutatorCounterexampleLeft (m : ℕ) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![((-1 : ℝ) ^ m) * x 0, x 1]
      map_add' := fun x y ↦ by
        ext i
        fin_cases i <;> simp [mul_add]
      map_smul' := fun r x ↦ by
        ext i
        fin_cases i <;> simp [mul_left_comm] }

/-- Diagonal projection operator `diag(1, 0)` on `EuclideanSpace ℝ (Fin 2)` (with the genuine
Euclidean operator norm). -/
noncomputable def commutatorCounterexampleRight :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0, 0]
      map_add' := fun x y ↦ by
        ext i
        fin_cases i <;> simp
      map_smul' := fun r x ↦ by
        ext i
        fin_cases i <;> simp }

/-- The operators `C m = diag((-1)^m, 1)` and `D = diag(1, 0)` commute for every `m : ℕ`. -/
theorem commutatorCounterexample_commute (m : ℕ) :
    commutatorCounterexampleLeft m * commutatorCounterexampleRight -
      commutatorCounterexampleRight * commutatorCounterexampleLeft m = 0 := by
  rw [sub_eq_zero]
  ext x i
  fin_cases i <;>
    simp [commutatorCounterexampleLeft, commutatorCounterexampleRight]

/-- The sequence `C m = diag((-1)^m, 1)` does not converge in the Euclidean operator norm on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem not_exists_tendsto_commutatorCounterexampleLeft :
    ¬ ∃ C₀, Tendsto commutatorCounterexampleLeft atTop (𝓝 C₀) := by
  rintro ⟨C₀, hC⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have heval : Tendsto (fun m ↦ (commutatorCounterexampleLeft m e₀) 0) atTop (𝓝 ((C₀ e₀) 0)) := by
    have h1 : Tendsto (fun m ↦ commutatorCounterexampleLeft m e₀) atTop (𝓝 (C₀ e₀)) :=
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) e₀).continuous.tendsto C₀).comp hC
    exact ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).tendsto (C₀ e₀)).comp h1
  have hval : (fun m ↦ (commutatorCounterexampleLeft m e₀) 0) = fun m ↦ (-1 : ℝ) ^ m := by
    ext m
    simp [commutatorCounterexampleLeft, e₀]
  rw [hval] at heval
  have h2k : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
    Filter.tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun a ha ↦ by omega⟩
  have h2k1 : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
    Filter.tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun a ha ↦ by omega⟩
  have heven : Tendsto (fun k : ℕ ↦ (-1 : ℝ) ^ (2 * k)) atTop (𝓝 ((C₀ e₀) 0)) :=
    heval.comp h2k
  have hodd : Tendsto (fun k : ℕ ↦ (-1 : ℝ) ^ (2 * k + 1)) atTop (𝓝 ((C₀ e₀) 0)) :=
    heval.comp h2k1
  have h1 : (C₀ e₀) 0 = 1 := by
    have hconst : (fun k : ℕ ↦ (-1 : ℝ) ^ (2 * k)) = fun _ ↦ (1 : ℝ) := by
      ext k
      simp [pow_mul]
    rw [hconst] at heven
    exact tendsto_nhds_unique heven tendsto_const_nhds
  have hneg1 : (C₀ e₀) 0 = -1 := by
    have hconst : (fun k : ℕ ↦ (-1 : ℝ) ^ (2 * k + 1)) = fun _ ↦ (-1 : ℝ) := by
      ext k
      simp [pow_succ, pow_mul]
    rw [hconst] at hodd
    exact tendsto_nhds_unique hodd tendsto_const_nhds
  linarith

end CommutatorCounterexample

end Papers.arxiv_2305_09851

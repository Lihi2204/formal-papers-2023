module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Miranda, Mattia Frasca, Ernesto
   Estrada, "Topologically-induced suppression of explosive synchronization", arXiv:2301.08000
   (v2), https://arxiv.org/abs/2301.08000, DOI: https://doi.org/10.1063/5.0142418. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2301_08000.OttAntonsenReduction
public import «Papers».arxiv_2301_08000.StarPhaseLocking

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Remark III.4 Bridge and Formalization Notes Verification

This module bridges the star-graph critical coupling from `StarPhaseLocking` with the
Ott–Antonsen threshold from `OttAntonsenReduction` (Remark III.4 of `arXiv:2301.08000v2`) and
provides compiling counterexamples on genuine carriers for the source statement discrepancies
recorded in `README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2301_08000.starCriticalCoupling_eq_odeCriticalCoupling`: Remark III.4 equality
  `starCriticalCoupling n α 1 (starFinalAngularSpeed n α) = odeCriticalCoupling n α`.
* `Papers.arxiv_2301_08000.erratum_pairwiseKuramotoOrder_trivial`: counterexample showing that
  Eq. `(2.3)` as printed identically equals `1` even for anti-phase oscillators.
* `Papers.arxiv_2301_08000.erratum_eq9_positive_sign_fails`: counterexample on
  `SimpleGraph.starGraph (0 : Fin 3)` showing that Eq. `(3.1)` (`eqs:star`) requires
  `-(ω_j - Ω) sin(ϕ_1)`.

## Source correspondence

* Section III (`DraftCayley.tex`): Remark III.4.
* `README.md#formalization-notes`: compiled statement discrepancies in `arXiv:2301.08000v2`.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2301_08000

/-- Remark III.4 (`DraftCayley.tex` Section III): the analytic backward critical coupling
`starCriticalCoupling n α 1 (starFinalAngularSpeed n α)` from Theorems III.1 and III.2 equals the
Ott–Antonsen equilibrium threshold `odeCriticalCoupling n α` from Theorem III.3 for all `n ≥ 3` and
`α : ℝ`. -/
theorem starCriticalCoupling_eq_odeCriticalCoupling {n : ℕ} (hn : 3 ≤ n) (α : ℝ) :
    starCriticalCoupling n α 1 (starFinalAngularSpeed n α) = odeCriticalCoupling n α := by
  rw [starCriticalCoupling_def, starFinalAngularSpeed_def]
  exact analyticCriticalCoupling_eq_odeCriticalCoupling hn α

/-- Counterexample for `DraftCayley.tex` Eq. `(2.3)`: for two oscillators rotating at
distinct frequencies (`θ t 0 = 0`, `θ t 1 = 2 π t`), the literal formula
`pairwiseKuramotoOrder 1 θ 0 1` evaluates to `1` rather than `0`, whereas
`pairwiseCoherence 1 θ 0 1 = 0`. -/
theorem erratum_pairwiseKuramotoOrder_trivial :
    let θ : ℝ → Fin 3 → ℝ := fun t i ↦ if i = 0 then 0 else 2 * Real.pi * t
    pairwiseKuramotoOrder 1 θ 0 1 = 1 ∧ pairwiseCoherence 1 θ 0 1 = 0 := by
  intro θ
  refine ⟨pairwiseKuramotoOrder_eq_one (V := Fin 3) (by norm_num : (0 : ℝ) < 1) θ 0 1, ?_⟩
  let c : ℂ := -(2 * (Real.pi : ℂ) * Complex.I)
  have hc : c ≠ 0 := by
    dsimp [c]
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hfn :
      (fun t : ℝ ↦ Complex.exp (Complex.I * ((θ t 0 - θ t 1 : ℝ) : ℂ))) =
        fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) := by
    ext t
    have h01 : θ t 0 - θ t 1 = -(2 * Real.pi * t) := by simp [θ]
    rw [h01]
    congr 1
    dsimp [c]
    push_cast
    ring
  have hexp1 : Complex.exp (c * ((1 : ℝ) : ℂ)) = 1 := by
    have harg : c * ((1 : ℝ) : ℂ) = (-2 * Real.pi : ℝ) * Complex.I := by
      dsimp [c]; push_cast; ring
    rw [harg, Complex.exp_mul_I]
    simp
  rw [pairwiseCoherence_def, hfn, integral_exp_mul_complex hc]
  simp only [Complex.ofReal_one, inv_one, mul_one, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_mul, Complex.norm_div, div_eq_zero_iff, norm_eq_zero]
  exact Or.inl (sub_eq_zero.mpr (by simpa using hexp1))

/-- Counterexample for `DraftCayley.tex` Eq. `(3.1)` (`eqs:star`): on the concrete phase-locked
solution `starExampleTrajectory` on `SimpleGraph.starGraph (0 : Fin 3)` (`α = 0`, `σ = 2 / 3`,
`Ω = 4 / 3`), `cos(ϕ_1)` does not equal either branch with `+(ω_1 - Ω) sin(ϕ_0)`. -/
theorem erratum_eq9_positive_sign_fails :
    let ϕ := starExamplePhases
    let ω := degreeFrequency (starGraph (0 : Fin 3))
    let σ : ℝ := 2 / 3
    let Ω : ℝ := 4 / 3
    let kc : ℝ := ((starGraph (0 : Fin 3)).degree 0 : ℝ)
    let kj : ℝ := ((starGraph (0 : Fin 3)).degree 1 : ℝ)
    let disc := (1 - Real.sin (ϕ 0) ^ 2) * (σ ^ 2 * (kc / kj) ^ (2 * (0 : ℝ)) - (ω 1 - Ω) ^ 2)
    Real.cos (ϕ 1) ≠
        ((ω 1 - Ω) * Real.sin (ϕ 0) + Real.sqrt disc) / (σ * (kc / kj) ^ (0 : ℝ)) ∧
      Real.cos (ϕ 1) ≠
        ((ω 1 - Ω) * Real.sin (ϕ 0) - Real.sqrt disc) / (σ * (kc / kj) ^ (0 : ℝ)) := by
  intro ϕ ω σ Ω kc kj disc
  set u : ℝ := 1 / (4 + Real.sqrt 3)
  set D : ℝ := Real.sqrt (1 + u ^ 2)
  have hsqrt3Pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3Sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3Lt2 : Real.sqrt 3 < 2 := by nlinarith
  have huPos : 0 < u := by dsimp [u]; positivity
  have huLt : u < 1 / 4 := by
    dsimp [u]
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hDPos : 0 < D := Real.sqrt_pos.mpr (by positivity)
  have hcos1 : Real.cos (ϕ 1) = 1 / D := by
    have h1 : ϕ 1 = -starExampleOffset := by simp [ϕ, starExamplePhases_def]
    rw [h1, Real.cos_neg, starExampleOffset_def, Real.cos_arctan]
  have hcos0 : Real.cos (ϕ 0) = (Real.sqrt 3 / 2 + 1 / 2 * u) / D := by
    have h0 : ϕ 0 = Real.pi / 6 - starExampleOffset := by simp [ϕ, starExamplePhases_def]
    rw [h0, Real.cos_sub, Real.cos_pi_div_six, Real.sin_pi_div_six,
      starExampleOffset_def, Real.cos_arctan, Real.sin_arctan]
    ring
  have hsin0 : Real.sin (ϕ 0) = (1 / 2 - Real.sqrt 3 / 2 * u) / D := by
    have h0 : ϕ 0 = Real.pi / 6 - starExampleOffset := by simp [ϕ, starExamplePhases_def]
    rw [h0, Real.sin_sub, Real.sin_pi_div_six, Real.cos_pi_div_six,
      starExampleOffset_def, Real.cos_arctan, Real.sin_arctan]
    ring
  have hfreq : ω 1 - Ω = -(1 / 3 : ℝ) := by
    have hd1 : (starGraph (0 : Fin 3)).degree 1 = 1 := by decide
    simp [ω, Ω, degreeFrequency_apply, hd1]
    norm_num
  have hden : σ * (kc / kj) ^ (0 : ℝ) = 2 / 3 := by
    simp [σ]
  have hdiscVal : Real.sqrt disc = Real.cos (ϕ 0) / Real.sqrt 3 := by
    have hcos0Pos : 0 ≤ Real.cos (ϕ 0) := by
      rw [hcos0]
      positivity
    have hdiscEq : disc = (Real.cos (ϕ 0) / Real.sqrt 3) ^ 2 := by
      dsimp [disc]
      rw [hfreq]
      have hpyth : 1 - Real.sin (ϕ 0) ^ 2 = Real.cos (ϕ 0) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq (ϕ 0)]
      rw [hpyth]
      have hpow0 : (kc / kj) ^ (2 * (0 : ℝ)) = 1 := by simp
      rw [hpow0]
      dsimp [σ]
      field_simp [hsqrt3Pos.ne']
      nlinarith [hsqrt3Sq]
    rw [hdiscEq]
    exact Real.sqrt_sq (by positivity)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
  · rw [hfreq, hden, hdiscVal, hcos1, hcos0, hsin0] at h
    have hmul := congrArg (· * D * Real.sqrt 3) h
    field_simp [hDPos.ne', hsqrt3Pos.ne'] at hmul
    nlinarith

end Papers.arxiv_2301_08000

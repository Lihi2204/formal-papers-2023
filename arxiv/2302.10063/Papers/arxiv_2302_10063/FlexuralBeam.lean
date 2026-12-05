/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bryn Davies, Lorenzo Morini, "Super band
   gaps and periodic approximants of generalised Fibonacci tilings", arXiv:2302.10063 (v1),
   https://arxiv.org/abs/2302.10063. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2302_10063.TilingsAndTraces

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.ODE.Gronwall.TwoSided

/-!
# Flexural Beam ODEs, Dynamic Stiffness, and Transfer Matrices

Formalization of the first half of Section 4.3 (`\eqref{beameq}`–`\eqref{eq:Psi_ab}`, `L727–772`)
of Bryn Davies and Lorenzo Morini, *Super band gaps and periodic approximants of generalised
Fibonacci tilings* (`arXiv:2302.10063v1`, `main.tex`), under
standard Lean axioms: fourth-order Euler–Bernoulli beam ODE modes, dynamic stiffnesses `Ψ_{aa}`
and `Ψ_{ab}`, `SL(2, ℝ)` transfer matrix and Grönwall BVP derivation, and Floquet–Bloch
dispersion and band-gap characterizations for multi-supported beams.

## Main declarations

* `Papers.arxiv_2302_10063.FlexuralBeam.beamP`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamP_def`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamP_pos`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamWaveNum`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamWaveNum_def`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamWaveNum_pos`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamWaveNum_pow_four`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamWaveNum_pow_four_mul_EI`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamCharPoly_roots`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamExp_hasDerivAt_fourth_order`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamExp_four_roots_solve_ode`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamRealBasis_solve_ode`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamPsiAA`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamPsiAA_def`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamPsiAB`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamPsiAB_def`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamPsiAA_eq_coth_sub_cot`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamPsiAB_eq_csc_sub_csch`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamPsiAA_eq_complex`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamPsiAB_eq_complex`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamPsiAB_pos`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamElement`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamElement_def`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamElement_apply`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamElement_apply_zero_zero`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamElement_apply_zero_one`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamElement_apply_one_zero`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamElement_apply_one_one`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamElement_one_one_eq_zero_zero`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamElement_zero_zero_eq`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamElement_zero_one_eq`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamElement_one_zero_eq`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamElement_one_one_eq`,
  `Papers.arxiv_2302_10063.FlexuralBeam.trace_beamElement`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beam_bvp_transfer`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamFreqElement`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamFreqElement_def`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamFreqElement_eq_beamElement`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamFreqElement_eq_of_lt`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamTransfer`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamTransfer_def`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamTransfer_zero`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamTransfer_one`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamTransfer_add_two`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamTraceSeq`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamTraceSeq_def`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamTraceSeq_eq_trace_beamTransfer`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamTraceSeq_zero`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamTraceSeq_one`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamCellLength`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamCellLength_def`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beamCellLength_pos`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beam_blochMode_dispersion_iff`,
  `Papers.arxiv_2302_10063.FlexuralBeam.beam_bandGap_iff_no_real_blochMode`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.10063v1`), Section 4.3
(`L727–772`):
* `\eqref{beameq}`–`\eqref{eq:Kdefn}` (`L729–745`): `beamP`, `beamWaveNum`, `beamCharPoly_roots`,
  `beamExp_hasDerivAt_fourth_order`, `beamExp_four_roots_solve_ode`, `beamRealBasis_solve_ode`.
* `\eqref{multibeamcell}`, `\eqref{eq:beammatrix}`–`\eqref{eq:Psi_ab}` (`L747–772`): `beamPsiAA`,
  `beamPsiAB`, `beamElement`, `beam_bvp_transfer`, `beamFreqElement`, `beamTransfer`,
  `beamTraceSeq`, `beamCellLength`, `beam_blochMode_dispersion_iff`,
  `beam_bandGap_iff_no_real_blochMode`.

## Formalization Notes

None (see `Papers/arxiv_2302_10063/FlexuralBeamGaps.lean` and `README.md#formalization-notes`
for Erratum 6 in `\eqref{eq:diaggrowth}`).
-/

@[expose] public section

namespace Papers.arxiv_2302_10063.FlexuralBeam

open PaperLib
open scoped Matrix MatrixGroups Topology

/-! ### 1. Fourth-Order Beam Equation, Characteristic Roots, and Wavenumbers -/

section BeamODE

/-- Dimensionless cross-sectional inertia parameter `P = ρ r⁴ / (EI)`. -/
noncomputable def beamP (ρ r EI : ℝ) : ℝ := ρ * r ^ 4 / EI

/-- Definitional expansion of `beamP`. -/
theorem beamP_def (ρ r EI : ℝ) : beamP ρ r EI = ρ * r ^ 4 / EI := rfl

/-- Positivity of `beamP` for positive `ρ, r, EI`. -/
theorem beamP_pos {ρ r EI : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (hEI : 0 < EI) : 0 < beamP ρ r EI := by
  rw [beamP_def]; positivity

/-- Principal real flexural wavenumber `k₁(ω) = (1 / r) * √(ω * √P)`. -/
noncomputable def beamWaveNum (ρ r EI ω : ℝ) : ℝ :=
  (1 / r) * Real.sqrt (ω * Real.sqrt (beamP ρ r EI))

/-- Definitional expansion of `beamWaveNum`. -/
theorem beamWaveNum_def (ρ r EI ω : ℝ) :
    beamWaveNum ρ r EI ω = (1 / r) * Real.sqrt (ω * Real.sqrt (beamP ρ r EI)) := rfl

/-- Positivity of `beamWaveNum` when `0 < ρ, r, EI, ω`. -/
theorem beamWaveNum_pos {ρ r EI ω : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (hEI : 0 < EI) (hω : 0 < ω) :
    0 < beamWaveNum ρ r EI ω := by
  rw [beamWaveNum_def]; have hP := beamP_pos hρ hr hEI; positivity

/-- Characteristic identity `(k₁ * r)⁴ = P * ω²` for nonnegative `ρ, EI, ω` and `0 < r`. -/
theorem beamWaveNum_pow_four {ρ r EI ω : ℝ} (hρ : 0 ≤ ρ) (hEI : 0 ≤ EI) (hr : 0 < r)
    (hω : 0 ≤ ω) : (beamWaveNum ρ r EI ω * r) ^ 4 = beamP ρ r EI * ω ^ 2 := by
  rw [beamWaveNum_def, one_div, mul_right_comm, inv_mul_cancel₀ hr.ne', one_mul]
  have hP : 0 ≤ beamP ρ r EI := by rw [beamP_def]; positivity
  calc Real.sqrt (ω * Real.sqrt (beamP ρ r EI)) ^ 4
      = (Real.sqrt (ω * Real.sqrt (beamP ρ r EI)) ^ 2) ^ 2 := by ring
    _ = (ω * Real.sqrt (beamP ρ r EI)) ^ 2 := by
        rw [Real.sq_sqrt (mul_nonneg hω (Real.sqrt_nonneg _))]
    _ = beamP ρ r EI * ω ^ 2 := by rw [mul_pow, Real.sq_sqrt hP]; ring

/-- Scaled fourth-power identity `EI * k₁⁴ = ρ * ω²` for `0 ≤ ρ`, `0 < EI`, `0 < r`, `0 ≤ ω`. -/
theorem beamWaveNum_pow_four_mul_EI {ρ r EI ω : ℝ} (hρ : 0 ≤ ρ) (hEI : 0 < EI) (hr : 0 < r)
    (hω : 0 ≤ ω) : EI * beamWaveNum ρ r EI ω ^ 4 = ρ * ω ^ 2 := by
  have h4 := beamWaveNum_pow_four hρ hEI.le hr hω; rw [beamP_def] at h4
  have hr4 := pow_ne_zero 4 hr.ne'
  calc EI * beamWaveNum ρ r EI ω ^ 4 = EI * ((beamWaveNum ρ r EI ω * r) ^ 4 / r ^ 4) := by
        field_simp [hr4]
    _ = ρ * ω ^ 2 := by rw [h4]; field_simp [hEI.ne', hr4]

/-- All four wavenumbers `± k₁` and `± i k₁` solve `(k * r)⁴ - P * ω² = 0`. -/
theorem beamCharPoly_roots {ρ r EI ω : ℝ} (hρ : 0 ≤ ρ) (hEI : 0 ≤ EI) (hr : 0 < r)
    (hω : 0 ≤ ω) :
    let k₁ : ℂ := (beamWaveNum ρ r EI ω : ℂ)
    ∀ k ∈ [k₁, -k₁, Complex.I * k₁, -(Complex.I * k₁)],
      (k * (r : ℂ)) ^ 4 - (beamP ρ r EI : ℂ) * (ω : ℂ) ^ 2 = 0 := by
  intro k₁ k hk
  have h1 : (k₁ * (r : ℂ)) ^ 4 = (beamP ρ r EI : ℂ) * (ω : ℂ) ^ 2 := by
    dsimp only [k₁]; exact_mod_cast beamWaveNum_pow_four hρ hEI hr hω
  have hi4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [Complex.I_sq]; norm_num
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact sub_eq_zero.mpr h1
  · rw [show (-k₁ * (r : ℂ)) ^ 4 = (k₁ * (r : ℂ)) ^ 4 by ring, h1, sub_self]
  · rw [show (Complex.I * k₁ * (r : ℂ)) ^ 4 = Complex.I ^ 4 * (k₁ * (r : ℂ)) ^ 4 by ring,
      hi4, one_mul, h1, sub_self]
  · rw [show (-(Complex.I * k₁) * (r : ℂ)) ^ 4 =
        Complex.I ^ 4 * (k₁ * (r : ℂ)) ^ 4 by ring,
      hi4, one_mul, h1, sub_self]

private lemma hasDerivAt_cexp_mul (C α : ℂ) (z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ C * Complex.exp (α * (t : ℂ)))
      (C * α * Complex.exp (α * (z : ℂ))) z := by
  have harg : HasDerivAt (fun t : ℝ ↦ α * (t : ℂ)) α z := by
    simpa using Complex.ofRealCLM.hasDerivAt.const_mul α
  simpa [mul_assoc, smul_eq_mul] using
    ((Complex.hasDerivAt_exp (α * (z : ℂ))).scomp z harg).const_mul C

/-- Every mode `v(z) = C * exp(i k z)` with `(k * r)⁴ - P ω² = 0` solves `EI * v'''' = ρ * ω² * v`
via four consecutive `HasDerivAt` differentiations. -/
theorem beamExp_hasDerivAt_fourth_order {ρ r EI ω : ℝ} (hEI : 0 < EI) (hr : 0 < r)
    (C k : ℂ) (hk : (k * (r : ℂ)) ^ 4 - (beamP ρ r EI : ℂ) * (ω : ℂ) ^ 2 = 0) (z : ℝ) :
    let v : ℝ → ℂ := fun t ↦ C * Complex.exp (Complex.I * k * (t : ℂ))
    let v₁ : ℝ → ℂ := fun t ↦ C * (Complex.I * k) * Complex.exp (Complex.I * k * (t : ℂ))
    let v₂ : ℝ → ℂ := fun t ↦ C * (Complex.I * k) ^ 2 * Complex.exp (Complex.I * k * (t : ℂ))
    let v₃ : ℝ → ℂ := fun t ↦ C * (Complex.I * k) ^ 3 * Complex.exp (Complex.I * k * (t : ℂ))
    let v₄ : ℝ → ℂ := fun t ↦ C * (Complex.I * k) ^ 4 * Complex.exp (Complex.I * k * (t : ℂ))
    HasDerivAt v (v₁ z) z ∧ HasDerivAt v₁ (v₂ z) z ∧ HasDerivAt v₂ (v₃ z) z ∧
      HasDerivAt v₃ (v₄ z) z ∧ (EI : ℂ) * v₄ z = (ρ : ℂ) * (ω : ℂ) ^ 2 * v z := by
  refine ⟨hasDerivAt_cexp_mul C (Complex.I * k) z, ?_, ?_, ?_, ?_⟩
  · convert hasDerivAt_cexp_mul (C * (Complex.I * k)) (Complex.I * k) z using 1; ring
  · convert hasDerivAt_cexp_mul (C * (Complex.I * k) ^ 2) (Complex.I * k) z using 1; ring
  · convert hasDerivAt_cexp_mul (C * (Complex.I * k) ^ 3) (Complex.I * k) z using 1; ring
  · have hkr4 := sub_eq_zero.mp hk
    have hr_ne := Complex.ofReal_ne_zero.mpr hr.ne'
    have hEI_ne := Complex.ofReal_ne_zero.mpr hEI.ne'
    have hk4 : k ^ 4 = ((ρ : ℂ) * (ω : ℂ) ^ 2) / (EI : ℂ) := by
      rw [beamP_def] at hkr4; push_cast at hkr4
      calc k ^ 4 = (k * (r : ℂ)) ^ 4 / (r : ℂ) ^ 4 := by field_simp [hr_ne]
        _ = ((ρ : ℂ) * (ω : ℂ) ^ 2) / (EI : ℂ) := by rw [hkr4]; field_simp [hEI_ne, hr_ne]
    have hi4 : (Complex.I * k) ^ 4 = k ^ 4 := by rw [mul_pow, show Complex.I ^ 4 = 1 by
      calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
        _ = 1 := by rw [Complex.I_sq]; norm_num]; ring
    dsimp only; rw [hi4, hk4]; field_simp [hEI_ne]

/-- All four exponential modes `C * exp(i k z)` (`k ∈ {± k₁, ± i k₁}`) solve
`EI * v''''(z) = ρ * ω² * v(z)`. -/
theorem beamExp_four_roots_solve_ode {ρ r EI ω : ℝ} (hρ : 0 ≤ ρ) (hEI : 0 < EI) (hr : 0 < r)
    (hω : 0 ≤ ω) (C : ℂ) :
    let k₁ : ℂ := (beamWaveNum ρ r EI ω : ℂ)
    ∀ k ∈ [k₁, -k₁, Complex.I * k₁, -(Complex.I * k₁)], ∀ z : ℝ,
      let v : ℝ → ℂ := fun t ↦ C * Complex.exp (Complex.I * k * (t : ℂ))
      let v₁ : ℝ → ℂ := fun t ↦ C * (Complex.I * k) * Complex.exp (Complex.I * k * (t : ℂ))
      let v₂ : ℝ → ℂ := fun t ↦ C * (Complex.I * k) ^ 2 * Complex.exp (Complex.I * k * (t : ℂ))
      let v₃ : ℝ → ℂ := fun t ↦ C * (Complex.I * k) ^ 3 * Complex.exp (Complex.I * k * (t : ℂ))
      let v₄ : ℝ → ℂ := fun t ↦ C * (Complex.I * k) ^ 4 * Complex.exp (Complex.I * k * (t : ℂ))
      HasDerivAt v (v₁ z) z ∧ HasDerivAt v₁ (v₂ z) z ∧ HasDerivAt v₂ (v₃ z) z ∧
        HasDerivAt v₃ (v₄ z) z ∧ (EI : ℂ) * v₄ z = (ρ : ℂ) * (ω : ℂ) ^ 2 * v z :=
  fun k hk z ↦
    beamExp_hasDerivAt_fourth_order hEI hr C k (beamCharPoly_roots hρ hEI.le hr hω k hk) z

private lemma hasDerivAt_mul_id (k z : ℝ) : HasDerivAt (fun t : ℝ ↦ k * t) k z := by
  simpa using (hasDerivAt_id z).const_mul k

private lemma hasDerivAt_cos_mul (k z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (k * t)) (-k * Real.sin (k * z)) z := by
  convert (hasDerivAt_mul_id k z).cos using 1; ring

private lemma hasDerivAt_sin_mul (k z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (k * t)) (k * Real.cos (k * z)) z := by
  convert (hasDerivAt_mul_id k z).sin using 1; ring

private lemma hasDerivAt_cosh_mul (k z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cosh (k * t)) (k * Real.sinh (k * z)) z := by
  convert (hasDerivAt_mul_id k z).cosh using 1; ring

private lemma hasDerivAt_sinh_mul (k z : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sinh (k * t)) (k * Real.cosh (k * z)) z := by
  convert (hasDerivAt_mul_id k z).sinh using 1; ring

/-- The four real basis functions `cos(k₁ z)`, `sin(k₁ z)`, `cosh(k₁ z)`, and `sinh(k₁ z)` each
solve `EI * v''''(z) = ρ * ω² * v(z)` via four consecutive `HasDerivAt` differentiations. -/
theorem beamRealBasis_solve_ode {ρ r EI ω : ℝ} (hρ : 0 ≤ ρ) (hEI : 0 < EI) (hr : 0 < r)
    (hω : 0 ≤ ω) (z : ℝ) :
    let k₁ : ℝ := beamWaveNum ρ r EI ω
    (HasDerivAt (fun t ↦ Real.cos (k₁ * t)) (-k₁ * Real.sin (k₁ * z)) z ∧
      HasDerivAt (fun t ↦ -k₁ * Real.sin (k₁ * t)) (-(k₁ ^ 2) * Real.cos (k₁ * z)) z ∧
      HasDerivAt (fun t ↦ -(k₁ ^ 2) * Real.cos (k₁ * t)) (k₁ ^ 3 * Real.sin (k₁ * z)) z ∧
      HasDerivAt (fun t ↦ k₁ ^ 3 * Real.sin (k₁ * t)) (k₁ ^ 4 * Real.cos (k₁ * z)) z ∧
      EI * (k₁ ^ 4 * Real.cos (k₁ * z)) = ρ * ω ^ 2 * Real.cos (k₁ * z)) ∧
    (HasDerivAt (fun t ↦ Real.sin (k₁ * t)) (k₁ * Real.cos (k₁ * z)) z ∧
      HasDerivAt (fun t ↦ k₁ * Real.cos (k₁ * t)) (-(k₁ ^ 2) * Real.sin (k₁ * z)) z ∧
      HasDerivAt (fun t ↦ -(k₁ ^ 2) * Real.sin (k₁ * t)) (-(k₁ ^ 3) * Real.cos (k₁ * z)) z ∧
      HasDerivAt (fun t ↦ -(k₁ ^ 3) * Real.cos (k₁ * t)) (k₁ ^ 4 * Real.sin (k₁ * z)) z ∧
      EI * (k₁ ^ 4 * Real.sin (k₁ * z)) = ρ * ω ^ 2 * Real.sin (k₁ * z)) ∧
    (HasDerivAt (fun t ↦ Real.cosh (k₁ * t)) (k₁ * Real.sinh (k₁ * z)) z ∧
      HasDerivAt (fun t ↦ k₁ * Real.sinh (k₁ * t)) (k₁ ^ 2 * Real.cosh (k₁ * z)) z ∧
      HasDerivAt (fun t ↦ k₁ ^ 2 * Real.cosh (k₁ * t)) (k₁ ^ 3 * Real.sinh (k₁ * z)) z ∧
      HasDerivAt (fun t ↦ k₁ ^ 3 * Real.sinh (k₁ * t)) (k₁ ^ 4 * Real.cosh (k₁ * z)) z ∧
      EI * (k₁ ^ 4 * Real.cosh (k₁ * z)) = ρ * ω ^ 2 * Real.cosh (k₁ * z)) ∧
    (HasDerivAt (fun t ↦ Real.sinh (k₁ * t)) (k₁ * Real.cosh (k₁ * z)) z ∧
      HasDerivAt (fun t ↦ k₁ * Real.cosh (k₁ * t)) (k₁ ^ 2 * Real.sinh (k₁ * z)) z ∧
      HasDerivAt (fun t ↦ k₁ ^ 2 * Real.sinh (k₁ * t)) (k₁ ^ 3 * Real.cosh (k₁ * z)) z ∧
      HasDerivAt (fun t ↦ k₁ ^ 3 * Real.cosh (k₁ * t)) (k₁ ^ 4 * Real.sinh (k₁ * z)) z ∧
      EI * (k₁ ^ 4 * Real.sinh (k₁ * z)) = ρ * ω ^ 2 * Real.sinh (k₁ * z)) := by
  intro k₁; have h4 := beamWaveNum_pow_four_mul_EI hρ hEI hr hω
  refine ⟨⟨hasDerivAt_cos_mul k₁ z, ?_, ?_, ?_, by linear_combination Real.cos (k₁ * z) * h4⟩,
      ⟨hasDerivAt_sin_mul k₁ z, ?_, ?_, ?_, by linear_combination Real.sin (k₁ * z) * h4⟩,
      ⟨hasDerivAt_cosh_mul k₁ z, ?_, ?_, ?_, by linear_combination Real.cosh (k₁ * z) * h4⟩,
      ⟨hasDerivAt_sinh_mul k₁ z, ?_, ?_, ?_, by linear_combination Real.sinh (k₁ * z) * h4⟩⟩
  · convert (hasDerivAt_sin_mul k₁ z).const_mul (-k₁) using 1; ring
  · convert (hasDerivAt_cos_mul k₁ z).const_mul (-(k₁ ^ 2)) using 1; ring
  · convert (hasDerivAt_sin_mul k₁ z).const_mul (k₁ ^ 3) using 1; ring
  · convert (hasDerivAt_cos_mul k₁ z).const_mul k₁ using 1; ring
  · convert (hasDerivAt_sin_mul k₁ z).const_mul (-(k₁ ^ 2)) using 1; ring
  · convert (hasDerivAt_cos_mul k₁ z).const_mul (-(k₁ ^ 3)) using 1; ring
  · convert (hasDerivAt_sinh_mul k₁ z).const_mul k₁ using 1; ring
  · convert (hasDerivAt_cosh_mul k₁ z).const_mul (k₁ ^ 2) using 1; ring
  · convert (hasDerivAt_sinh_mul k₁ z).const_mul (k₁ ^ 3) using 1; ring
  · convert (hasDerivAt_cosh_mul k₁ z).const_mul k₁ using 1; ring
  · convert (hasDerivAt_sinh_mul k₁ z).const_mul (k₁ ^ 2) using 1; ring
  · convert (hasDerivAt_cosh_mul k₁ z).const_mul (k₁ ^ 3) using 1; ring

end BeamODE

/-! ### 2. Dynamic Stiffness, Transfer Matrix, and Boundary-Value Derivation -/

section DynamicStiffnessAndTransfer

/-- Real dynamic stiffness coefficient `Ψ_{aa}` in pole-free trigonometric/hyperbolic form. -/
noncomputable def beamPsiAA (k₁ l : ℝ) : ℝ :=
  (Real.sin (k₁ * l) * Real.cosh (k₁ * l) - Real.cos (k₁ * l) * Real.sinh (k₁ * l)) /
    (2 * k₁ * Real.sin (k₁ * l) * Real.sinh (k₁ * l))

/-- Definitional expansion of `beamPsiAA`. -/
theorem beamPsiAA_def (k₁ l : ℝ) :
    beamPsiAA k₁ l =
      (Real.sin (k₁ * l) * Real.cosh (k₁ * l) - Real.cos (k₁ * l) * Real.sinh (k₁ * l)) /
        (2 * k₁ * Real.sin (k₁ * l) * Real.sinh (k₁ * l)) := rfl

/-- Real cross dynamic stiffness coefficient `Ψ_{ab}` in pole-free form. -/
noncomputable def beamPsiAB (k₁ l : ℝ) : ℝ :=
  (Real.sinh (k₁ * l) - Real.sin (k₁ * l)) / (2 * k₁ * Real.sin (k₁ * l) * Real.sinh (k₁ * l))

/-- Definitional expansion of `beamPsiAB`. -/
theorem beamPsiAB_def (k₁ l : ℝ) :
    beamPsiAB k₁ l =
      (Real.sinh (k₁ * l) - Real.sin (k₁ * l)) /
        (2 * k₁ * Real.sin (k₁ * l) * Real.sinh (k₁ * l)) := rfl

private lemma sinh_ne_zero {x : ℝ} (hx : x ≠ 0) : Real.sinh x ≠ 0 := by
  rcases lt_or_gt_of_ne hx with h | h
  · exact (Real.sinh_neg_iff.mpr h).ne
  · exact (Real.sinh_pos_iff.mpr h).ne'

/-- Equivalent `coth - cot` form of `beamPsiAA` away from zeros of `sin`, `cos`, and `k₁ * l`. -/
theorem beamPsiAA_eq_coth_sub_cot {k₁ l : ℝ} (hsin : Real.sin (k₁ * l) ≠ 0)
    (hcos : Real.cos (k₁ * l) ≠ 0) (hkl : k₁ * l ≠ 0) :
    beamPsiAA k₁ l = (1 / Real.tanh (k₁ * l) - 1 / Real.tan (k₁ * l)) / (2 * k₁) := by
  have hsinh := sinh_ne_zero hkl; have hcosh := (Real.cosh_pos (k₁ * l)).ne'
  rw [beamPsiAA_def, Real.tanh_eq_sinh_div_cosh, Real.tan_eq_sin_div_cos]
  by_cases hk₁ : k₁ = 0
  · subst hk₁; simp at hkl
  · field_simp [hk₁, hsin, hcos, hsinh, hcosh]

/-- Equivalent `csc - csch` form of `beamPsiAB` away from zeros of `sin` and `k₁ * l`. -/
theorem beamPsiAB_eq_csc_sub_csch {k₁ l : ℝ} (hsin : Real.sin (k₁ * l) ≠ 0) (hkl : k₁ * l ≠ 0) :
    beamPsiAB k₁ l = (1 / Real.sin (k₁ * l) - 1 / Real.sinh (k₁ * l)) / (2 * k₁) := by
  have hsinh := sinh_ne_zero hkl; rw [beamPsiAB_def]
  by_cases hk₁ : k₁ = 0
  · subst hk₁; simp at hkl
  · field_simp [hk₁, hsin, hsinh]

private lemma complex_beam_bridge_aux {k₁ l : ℝ} (hk₁ : 0 < k₁) (hl : 0 < l)
    (hsin : Real.sin (k₁ * l) ≠ 0) :
    (k₁ : ℂ) ≠ 0 ∧ Complex.sin ((k₁ * l : ℝ) : ℂ) ≠ 0 ∧
      Complex.sinh ((k₁ * l : ℝ) : ℂ) ≠ 0 ∧
      Complex.I * (k₁ : ℂ) * (l : ℂ) = ((k₁ * l : ℝ) : ℂ) * Complex.I ∧
      (k₁ : ℂ) * (l : ℂ) = ((k₁ * l : ℝ) : ℂ) := by
  have hsinh := sinh_ne_zero (mul_pos hk₁ hl).ne'
  refine ⟨Complex.ofReal_ne_zero.mpr hk₁.ne', ?_, ?_, by push_cast; ring, by push_cast; ring⟩
  · rw [← Complex.ofReal_sin]; exact Complex.ofReal_ne_zero.mpr hsin
  · rw [← Complex.ofReal_sinh]; exact Complex.ofReal_ne_zero.mpr hsinh

/-- Equivalence between real `beamPsiAA k₁ l` and its complex cotangent quotient at `k₃ = i k₁`. -/
theorem beamPsiAA_eq_complex {k₁ l : ℝ} (hk₁ : 0 < k₁) (hl : 0 < l)
    (hsin : Real.sin (k₁ * l) ≠ 0) :
    (beamPsiAA k₁ l : ℂ) =
      let k₃ : ℂ := Complex.I * (k₁ : ℂ)
      ((k₁ : ℂ) * Complex.cot ((k₁ : ℂ) * (l : ℂ)) - k₃ * Complex.cot (k₃ * (l : ℂ))) /
        (k₃ ^ 2 - (k₁ : ℂ) ^ 2) := by
  obtain ⟨hk₁c, hsinc, hsinhc, hmul, hklc⟩ := complex_beam_bridge_aux hk₁ hl hsin
  dsimp only; rw [beamPsiAA_def]; push_cast
  rw [Complex.cot, Complex.cot, hmul, Complex.cos_mul_I, Complex.sin_mul_I, hklc,
    show (Complex.I * (k₁ : ℂ)) ^ 2 - (k₁ : ℂ) ^ 2 = -(2 : ℂ) * (k₁ : ℂ) ^ 2 by
      rw [mul_pow, Complex.I_sq]; ring]
  field_simp [hk₁c, hsinc, hsinhc, Complex.I_ne_zero]; ring

/-- Equivalence between real `beamPsiAB k₁ l` and its complex cosecant quotient at `k₃ = i k₁`. -/
theorem beamPsiAB_eq_complex {k₁ l : ℝ} (hk₁ : 0 < k₁) (hl : 0 < l)
    (hsin : Real.sin (k₁ * l) ≠ 0) :
    (beamPsiAB k₁ l : ℂ) =
      let k₃ : ℂ := Complex.I * (k₁ : ℂ)
      ((k₁ : ℂ) * (1 / Complex.sin ((k₁ : ℂ) * (l : ℂ))) -
          k₃ * (1 / Complex.sin (k₃ * (l : ℂ)))) /
        ((k₁ : ℂ) ^ 2 - k₃ ^ 2) := by
  obtain ⟨hk₁c, hsinc, hsinhc, hmul, hklc⟩ := complex_beam_bridge_aux hk₁ hl hsin
  dsimp only; rw [beamPsiAB_def]; push_cast; rw [hmul, Complex.sin_mul_I, hklc,
    show (k₁ : ℂ) ^ 2 - (Complex.I * (k₁ : ℂ)) ^ 2 = (2 : ℂ) * (k₁ : ℂ) ^ 2 by
      rw [mul_pow, Complex.I_sq]; ring]
  field_simp [hk₁c, hsinc, hsinhc, Complex.I_ne_zero]

/-- Strict positivity of `beamPsiAB` on `0 < k₁ * l < π` (via `0 < sin θ < θ < sinh θ`). -/
theorem beamPsiAB_pos {k₁ l : ℝ} (hk₁ : 0 < k₁) (hl : 0 < l) (hkl : k₁ * l < Real.pi) :
    0 < beamPsiAB k₁ l := by
  have hθ := mul_pos hk₁ hl; have hsin := Real.sin_pos_of_pos_of_lt_pi hθ hkl
  have hsinh := Real.sinh_pos_iff.mpr hθ
  rw [beamPsiAB_def]
  exact div_pos (sub_pos.mpr ((Real.sin_lt hθ).trans (Real.self_lt_sinh_iff.mpr hθ)))
    (by positivity)

/-- Single-element `SL(2, ℝ)` transfer matrix `T^X` of a simply supported beam span. -/
noncomputable def beamElement (k₁ l : ℝ) (hψ : beamPsiAB k₁ l ≠ 0) : SL(2, ℝ) :=
  ⟨Matrix.of ![![-beamPsiAA k₁ l / beamPsiAB k₁ l,
        -beamPsiAB k₁ l - (-beamPsiAA k₁ l) * beamPsiAA k₁ l / beamPsiAB k₁ l],
      ![1 / beamPsiAB k₁ l, -beamPsiAA k₁ l / beamPsiAB k₁ l]],
    by rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]; field_simp [hψ]; ring⟩

/-- Matrix-entry expansion of `beamElement`. -/
theorem beamElement_def (k₁ l : ℝ) (hψ : beamPsiAB k₁ l ≠ 0) :
    (beamElement k₁ l hψ : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![-beamPsiAA k₁ l / beamPsiAB k₁ l,
          -beamPsiAB k₁ l - (-beamPsiAA k₁ l) * beamPsiAA k₁ l / beamPsiAB k₁ l],
        ![1 / beamPsiAB k₁ l, -beamPsiAA k₁ l / beamPsiAB k₁ l]] := rfl

/-- General entry evaluation of `beamElement`. -/
theorem beamElement_apply (k₁ l : ℝ) (hψ : beamPsiAB k₁ l ≠ 0) (i j : Fin 2) :
    (beamElement k₁ l hψ : Matrix (Fin 2) (Fin 2) ℝ) i j =
      Matrix.of ![![-beamPsiAA k₁ l / beamPsiAB k₁ l,
          -beamPsiAB k₁ l - (-beamPsiAA k₁ l) * beamPsiAA k₁ l / beamPsiAB k₁ l],
        ![1 / beamPsiAB k₁ l, -beamPsiAA k₁ l / beamPsiAB k₁ l]] i j := rfl

/-- The `(0, 0)` entry of `beamElement`. -/
@[simp, grind =] theorem beamElement_apply_zero_zero (k₁ l : ℝ) (hψ : beamPsiAB k₁ l ≠ 0) :
    (beamElement k₁ l hψ : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = -beamPsiAA k₁ l / beamPsiAB k₁ l := rfl

/-- The `(0, 1)` entry of `beamElement`. -/
@[simp, grind =] theorem beamElement_apply_zero_one (k₁ l : ℝ) (hψ : beamPsiAB k₁ l ≠ 0) :
    (beamElement k₁ l hψ : Matrix (Fin 2) (Fin 2) ℝ) 0 1 =
      -beamPsiAB k₁ l - (-beamPsiAA k₁ l) * beamPsiAA k₁ l / beamPsiAB k₁ l := rfl

/-- The `(1, 0)` entry of `beamElement`. -/
@[simp, grind =] theorem beamElement_apply_one_zero (k₁ l : ℝ) (hψ : beamPsiAB k₁ l ≠ 0) :
    (beamElement k₁ l hψ : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 1 / beamPsiAB k₁ l := rfl

/-- The `(1, 1)` entry of `beamElement`. -/
@[simp, grind =] theorem beamElement_apply_one_one (k₁ l : ℝ) (hψ : beamPsiAB k₁ l ≠ 0) :
    (beamElement k₁ l hψ : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = -beamPsiAA k₁ l / beamPsiAB k₁ l := rfl

/-- Equality of diagonal entries `(1, 1) = (0, 0)` in `beamElement`. -/
theorem beamElement_one_one_eq_zero_zero (k₁ l : ℝ) (hψ : beamPsiAB k₁ l ≠ 0) :
    (beamElement k₁ l hψ : Matrix (Fin 2) (Fin 2) ℝ) 1 1 =
      (beamElement k₁ l hψ : Matrix (Fin 2) (Fin 2) ℝ) 0 0 := rfl

private lemma beam_trig_hyp_ne_zero {k₁ l : ℝ} (hk₁ : 0 < k₁) (hl : 0 < l)
    (hkl : k₁ * l < Real.pi) :
    Real.sin (k₁ * l) ≠ 0 ∧ Real.sinh (k₁ * l) ≠ 0 ∧
      Real.sinh (k₁ * l) - Real.sin (k₁ * l) ≠ 0 := by
  have hθ := mul_pos hk₁ hl
  exact ⟨(Real.sin_pos_of_pos_of_lt_pi hθ hkl).ne', sinh_ne_zero hθ.ne',
    sub_ne_zero.mpr ((Real.sin_lt hθ).trans (Real.self_lt_sinh_iff.mpr hθ)).ne'⟩

/-- Simplified `(0, 0)` entry of `beamElement` on `0 < k₁ * l < π`. -/
theorem beamElement_zero_zero_eq {k₁ l : ℝ} (hk₁ : 0 < k₁) (hl : 0 < l) (hkl : k₁ * l < Real.pi)
    (hψ : beamPsiAB k₁ l ≠ 0) :
    (beamElement k₁ l hψ : Matrix (Fin 2) (Fin 2) ℝ) 0 0 =
      -(Real.sin (k₁ * l) * Real.cosh (k₁ * l) - Real.cos (k₁ * l) * Real.sinh (k₁ * l)) /
        (Real.sinh (k₁ * l) - Real.sin (k₁ * l)) := by
  obtain ⟨hsin, hsinh, hdiff⟩ := beam_trig_hyp_ne_zero hk₁ hl hkl
  rw [beamElement_apply_zero_zero, beamPsiAA_def, beamPsiAB_def]
  field_simp [hk₁.ne', hsin, hsinh, hdiff]

/-- Simplified `(0, 1)` entry of `beamElement` on `0 < k₁ * l < π`. -/
theorem beamElement_zero_one_eq {k₁ l : ℝ} (hk₁ : 0 < k₁) (hl : 0 < l) (hkl : k₁ * l < Real.pi)
    (hψ : beamPsiAB k₁ l ≠ 0) :
    (beamElement k₁ l hψ : Matrix (Fin 2) (Fin 2) ℝ) 0 1 =
      (1 - Real.cos (k₁ * l) * Real.cosh (k₁ * l)) /
        (k₁ * (Real.sinh (k₁ * l) - Real.sin (k₁ * l))) := by
  obtain ⟨hsin, hsinh, hdiff⟩ := beam_trig_hyp_ne_zero hk₁ hl hkl
  have h1 : Real.cos (k₁ * l) ^ 2 = 1 - Real.sin (k₁ * l) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (k₁ * l)]
  have h2 : Real.cosh (k₁ * l) ^ 2 = 1 + Real.sinh (k₁ * l) ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq (k₁ * l)]
  rw [beamElement_apply_zero_one, beamPsiAA_def, beamPsiAB_def]
  field_simp [hk₁.ne', hsin, hsinh, hdiff]; ring_nf; rw [h1, h2]; ring

/-- Simplified `(1, 0)` entry of `beamElement` on `0 < k₁ * l < π`. -/
theorem beamElement_one_zero_eq {k₁ l : ℝ} (hk₁ : 0 < k₁) (hl : 0 < l) (hkl : k₁ * l < Real.pi)
    (hψ : beamPsiAB k₁ l ≠ 0) :
    (beamElement k₁ l hψ : Matrix (Fin 2) (Fin 2) ℝ) 1 0 =
      2 * k₁ * Real.sin (k₁ * l) * Real.sinh (k₁ * l) /
        (Real.sinh (k₁ * l) - Real.sin (k₁ * l)) := by
  obtain ⟨hsin, hsinh, hdiff⟩ := beam_trig_hyp_ne_zero hk₁ hl hkl
  rw [beamElement_apply_one_zero, beamPsiAB_def]; field_simp [hk₁.ne', hsin, hsinh, hdiff]

/-- Simplified `(1, 1)` entry of `beamElement` on `0 < k₁ * l < π`. -/
theorem beamElement_one_one_eq {k₁ l : ℝ} (hk₁ : 0 < k₁) (hl : 0 < l) (hkl : k₁ * l < Real.pi)
    (hψ : beamPsiAB k₁ l ≠ 0) :
    (beamElement k₁ l hψ : Matrix (Fin 2) (Fin 2) ℝ) 1 1 =
      -(Real.sin (k₁ * l) * Real.cosh (k₁ * l) - Real.cos (k₁ * l) * Real.sinh (k₁ * l)) /
        (Real.sinh (k₁ * l) - Real.sin (k₁ * l)) := beamElement_zero_zero_eq hk₁ hl hkl hψ

/-- Trace of `beamElement`. -/
@[simp, grind =] theorem trace_beamElement (k₁ l : ℝ) (hψ : beamPsiAB k₁ l ≠ 0) :
    (beamElement k₁ l hψ : Matrix (Fin 2) (Fin 2) ℝ).trace =
      2 * (-beamPsiAA k₁ l / beamPsiAB k₁ l) := by
  rw [Matrix.trace_fin_two, beamElement_apply_zero_zero, beamElement_apply_one_one]; ring

private noncomputable def beamRealComb (k₁ c₁ c₂ c₃ c₄ z : ℝ) : ℝ :=
  c₁ * Real.cos (k₁ * z) + c₂ * Real.sin (k₁ * z) +
    c₃ * Real.cosh (k₁ * z) + c₄ * Real.sinh (k₁ * z)
private noncomputable def beamRealComb₁ (k₁ c₁ c₂ c₃ c₄ z : ℝ) : ℝ :=
  k₁ * (-c₁ * Real.sin (k₁ * z) + c₂ * Real.cos (k₁ * z) +
    c₃ * Real.sinh (k₁ * z) + c₄ * Real.cosh (k₁ * z))
private noncomputable def beamRealComb₂ (k₁ c₁ c₂ c₃ c₄ z : ℝ) : ℝ :=
  k₁ ^ 2 * (-c₁ * Real.cos (k₁ * z) - c₂ * Real.sin (k₁ * z) +
    c₃ * Real.cosh (k₁ * z) + c₄ * Real.sinh (k₁ * z))
private noncomputable def beamRealComb₃ (k₁ c₁ c₂ c₃ c₄ z : ℝ) : ℝ :=
  k₁ ^ 3 * (c₁ * Real.sin (k₁ * z) - c₂ * Real.cos (k₁ * z) +
    c₃ * Real.sinh (k₁ * z) + c₄ * Real.cosh (k₁ * z))

private lemma hasDerivAt_beamRealComb_all (k₁ c₁ c₂ c₃ c₄ z : ℝ) :
    HasDerivAt (beamRealComb k₁ c₁ c₂ c₃ c₄) (beamRealComb₁ k₁ c₁ c₂ c₃ c₄ z) z ∧
    HasDerivAt (beamRealComb₁ k₁ c₁ c₂ c₃ c₄) (beamRealComb₂ k₁ c₁ c₂ c₃ c₄ z) z ∧
    HasDerivAt (beamRealComb₂ k₁ c₁ c₂ c₃ c₄) (beamRealComb₃ k₁ c₁ c₂ c₃ c₄ z) z ∧
    HasDerivAt (beamRealComb₃ k₁ c₁ c₂ c₃ c₄) (k₁ ^ 4 * beamRealComb k₁ c₁ c₂ c₃ c₄ z) z := by
  have hc := hasDerivAt_cos_mul k₁ z; have hs := hasDerivAt_sin_mul k₁ z
  have hch := hasDerivAt_cosh_mul k₁ z; have hsh := hasDerivAt_sinh_mul k₁ z
  refine ⟨(((hc.const_mul c₁).add (hs.const_mul c₂)).add (hch.const_mul c₃)).add
      (hsh.const_mul c₄) |>.congr_deriv (by dsimp [beamRealComb₁]; ring),
    ((((hs.const_mul (-c₁)).add (hc.const_mul c₂)).add (hsh.const_mul c₃)).add
      (hch.const_mul c₄)).const_mul k₁ |>.congr_deriv (by dsimp [beamRealComb₂]; ring),
    ((((hc.const_mul (-c₁)).sub (hs.const_mul c₂)).add (hch.const_mul c₃)).add
      (hsh.const_mul c₄)).const_mul (k₁ ^ 2) |>.congr_deriv (by dsimp [beamRealComb₃]; ring),
    ((((hs.const_mul c₁).sub (hc.const_mul c₂)).add (hsh.const_mul c₃)).add
      (hch.const_mul c₄)).const_mul (k₁ ^ 3) |>.congr_deriv
      (by dsimp [beamRealComb]; ring)⟩

private lemma beamRealComb_bvp_rows {k₁ l : ℝ} (hk₁ : 0 < k₁) (hl : 0 < l)
    (hkl : k₁ * l < Real.pi) (c₁ c₂ c₃ c₄ : ℝ)
    (hw0 : beamRealComb k₁ c₁ c₂ c₃ c₄ 0 = 0) (hwl : beamRealComb k₁ c₁ c₂ c₃ c₄ l = 0) :
    ![beamRealComb₁ k₁ c₁ c₂ c₃ c₄ l, -(beamRealComb₂ k₁ c₁ c₂ c₃ c₄ l)] =
      (beamElement k₁ l (beamPsiAB_pos hk₁ hl hkl).ne' : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
        ![beamRealComb₁ k₁ c₁ c₂ c₃ c₄ 0, -(beamRealComb₂ k₁ c₁ c₂ c₃ c₄ 0)] := by
  let θ := k₁ * l; have hθ := mul_pos hk₁ hl
  have hdiff_pos : 0 < Real.sinh θ - Real.sin θ :=
    sub_pos.mpr ((Real.sin_lt hθ).trans (Real.self_lt_sinh_iff.mpr hθ))
  have hψ := (beamPsiAB_pos hk₁ hl hkl).ne'
  let w := beamRealComb k₁ c₁ c₂ c₃ c₄; let w₁ := beamRealComb₁ k₁ c₁ c₂ c₃ c₄
  let w₂ := beamRealComb₂ k₁ c₁ c₂ c₃ c₄
  have hrow0 : (Real.sinh θ - Real.sin θ) * w₁ l = (Real.sinh θ - Real.sin θ) *
      ((-(Real.sin θ * Real.cosh θ - Real.cos θ * Real.sinh θ) / (Real.sinh θ - Real.sin θ)) *
        w₁ 0 + ((1 - Real.cos θ * Real.cosh θ) / (k₁ * (Real.sinh θ - Real.sin θ))) * (-w₂ 0)) := by
    field_simp [hdiff_pos.ne', hk₁.ne']
    have hpoly : (Real.sinh θ - Real.sin θ) * k₁ * w₁ l +
          k₁ * (Real.sin θ * Real.cosh θ - Real.cos θ * Real.sinh θ) * w₁ 0 -
          (1 - Real.cos θ * Real.cosh θ) * (-w₂ 0) - k₁ ^ 2 * (Real.cosh θ - Real.cos θ) * w l +
          k₁ ^ 2 * Real.sin θ * Real.sinh θ * w 0 =
        k₁ ^ 2 * (-c₁ * (1 - (Real.sin θ ^ 2 + Real.cos θ ^ 2)) +
          c₃ * (1 - (Real.cosh θ ^ 2 - Real.sinh θ ^ 2))) := by
      simp only [w, w₁, w₂, beamRealComb, beamRealComb₁, beamRealComb₂, mul_zero,
        Real.cos_zero, Real.sin_zero, Real.cosh_zero, Real.sinh_zero, θ]; ring
    dsimp only [w] at hpoly
    rw [hwl, hw0, Real.sin_sq_add_cos_sq θ, Real.cosh_sq_sub_sinh_sq θ] at hpoly
    linarith only [hpoly]
  have hrow1 : (Real.sinh θ - Real.sin θ) * (-w₂ l) = (Real.sinh θ - Real.sin θ) *
      ((2 * k₁ * Real.sin θ * Real.sinh θ / (Real.sinh θ - Real.sin θ)) * w₁ 0 +
        (-(Real.sin θ * Real.cosh θ - Real.cos θ * Real.sinh θ) / (Real.sinh θ - Real.sin θ)) *
          (-w₂ 0)) := by
    field_simp [hdiff_pos.ne']
    have hpoly : (Real.sinh θ - Real.sin θ) * (-w₂ l) - 2 * k₁ * Real.sin θ * Real.sinh θ * w₁ 0 +
          (Real.sin θ * Real.cosh θ - Real.cos θ * Real.sinh θ) * (-w₂ 0) +
          k₁ ^ 2 * (Real.sinh θ + Real.sin θ) * w l -
          k₁ ^ 2 * (Real.sin θ * Real.cosh θ + Real.cos θ * Real.sinh θ) * w 0 = 0 := by
      simp only [w, w₁, w₂, beamRealComb, beamRealComb₁, beamRealComb₂, mul_zero,
        Real.cos_zero, Real.sin_zero, Real.cosh_zero, Real.sinh_zero, θ]; ring
    dsimp only [w] at hpoly; rw [hwl, hw0] at hpoly; linarith only [hpoly]
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, beamElement_zero_zero_eq hk₁ hl hkl hψ,
      beamElement_zero_one_eq hk₁ hl hkl hψ]
    exact mul_left_cancel₀ hdiff_pos.ne' hrow0
  · simp only [Fin.mk_one, Fin.isValue, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, beamElement_one_zero_eq hk₁ hl hkl hψ,
      beamElement_one_one_eq hk₁ hl hkl hψ]
    exact mul_left_cancel₀ hdiff_pos.ne' hrow1

/-- **BVP-to-transfer-matrix theorem**: on `0 < k₁ * l < π`, every solution `(v, v', v'', v''')` of
`v'''' = k₁⁴ v` on `[0, l]` with `v(0) = v(l) = 0` propagates `[v', -v'']ᵀ` by `beamElement`. -/
theorem beam_bvp_transfer {k₁ l : ℝ} (hk₁ : 0 < k₁) (hl : 0 < l) (hkl : k₁ * l < Real.pi)
    {v v' v'' v''' : ℝ → ℝ}
    (hv : ∀ z ∈ Set.Icc 0 l, HasDerivWithinAt v (v' z) (Set.Icc 0 l) z)
    (hv' : ∀ z ∈ Set.Icc 0 l, HasDerivWithinAt v' (v'' z) (Set.Icc 0 l) z)
    (hv'' : ∀ z ∈ Set.Icc 0 l, HasDerivWithinAt v'' (v''' z) (Set.Icc 0 l) z)
    (hv''' : ∀ z ∈ Set.Icc 0 l, HasDerivWithinAt v''' (k₁ ^ 4 * v z) (Set.Icc 0 l) z)
    (hv0 : v 0 = 0) (hvl : v l = 0) :
    ![v' l, -(v'' l)] =
      (beamElement k₁ l (beamPsiAB_pos hk₁ hl hkl).ne' : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ
        ![v' 0, -(v'' 0)] := by
  let c₁ := (v 0 - v'' 0 / k₁ ^ 2) / 2; let c₃ := (v 0 + v'' 0 / k₁ ^ 2) / 2
  let c₂ := (v' 0 / k₁ - v''' 0 / k₁ ^ 3) / 2; let c₄ := (v' 0 / k₁ + v''' 0 / k₁ ^ 3) / 2
  let w := beamRealComb k₁ c₁ c₂ c₃ c₄; let w₁ := beamRealComb₁ k₁ c₁ c₂ c₃ c₄
  let w₂ := beamRealComb₂ k₁ c₁ c₂ c₃ c₄; let w₃ := beamRealComb₃ k₁ c₁ c₂ c₃ c₄
  have hdiff : ∀ z ∈ Set.Icc 0 l,
      HasDerivWithinAt (fun t ↦ ((v t - w t, v' t - w₁ t), (v'' t - w₂ t, v''' t - w₃ t)))
        ((v' z - w₁ z, v'' z - w₂ z), (v''' z - w₃ z, k₁ ^ 4 * (v z - w z)))
        (Set.Icc 0 l) z := fun z hz ↦ by
    obtain ⟨dw, dw1, dw2, dw3⟩ := hasDerivAt_beamRealComb_all k₁ c₁ c₂ c₃ c₄ z
    have d3 := (hv''' z hz).sub dw3.hasDerivWithinAt; rw [← mul_sub] at d3
    exact (((hv z hz).sub dw.hasDerivWithinAt).prodMk ((hv' z hz).sub dw1.hasDerivWithinAt)).prodMk
      (((hv'' z hz).sub dw2.hasDerivWithinAt).prodMk d3)
  have hbound : ∀ z ∈ Set.Icc 0 l,
      ‖((v' z - w₁ z, v'' z - w₂ z), (v''' z - w₃ z, k₁ ^ 4 * (v z - w z)))‖ ≤
        max 1 (k₁ ^ 4) * ‖((v z - w z, v' z - w₁ z), (v'' z - w₂ z, v''' z - w₃ z))‖ + 0 := by
    intro z _
    let N := ‖((v z - w z, v' z - w₁ z), (v'' z - w₂ z, v''' z - w₃ z))‖
    have h1M : 1 ≤ max 1 (k₁ ^ 4) := le_max_left _ _; have hN : 0 ≤ N := norm_nonneg _
    simp only [Prod.norm_def, Real.norm_eq_abs, add_zero]
    refine max_le (max_le ((le_max_right _ _ |>.trans (le_max_left _ _)).trans
        (le_mul_of_one_le_left hN h1M))
      ((le_max_left _ _ |>.trans (le_max_right _ _)).trans (le_mul_of_one_le_left hN h1M)))
      (max_le ((le_max_right _ _ |>.trans (le_max_right _ _)).trans
        (le_mul_of_one_le_left hN h1M)) ?_)
    rw [abs_mul, abs_of_nonneg (pow_nonneg hk₁.le 4)]
    exact mul_le_mul (le_max_right _ _) ((le_max_left _ _).trans (le_max_left _ _))
      (abs_nonneg _) (zero_le_one.trans h1M)
  have hw0 : w 0 = v 0 := by
    simp only [w, beamRealComb, mul_zero, Real.cos_zero, Real.sin_zero, Real.cosh_zero,
      Real.sinh_zero, mul_one, add_zero, c₁, c₃]; ring
  have hw10 : w₁ 0 = v' 0 := by
    simp only [w₁, beamRealComb₁, mul_zero, Real.sin_zero, Real.cos_zero, Real.sinh_zero,
      Real.cosh_zero, mul_one, zero_add, add_zero, c₂, c₄]; field_simp [hk₁.ne']; ring
  have hw20 : w₂ 0 = v'' 0 := by
    simp only [w₂, beamRealComb₂, mul_zero, Real.cos_zero, Real.sin_zero, Real.cosh_zero,
      Real.sinh_zero, mul_one, sub_zero, add_zero, c₁, c₃]; field_simp [hk₁.ne']; ring
  have hw30 : w₃ 0 = v''' 0 := by
    simp only [w₃, beamRealComb₃, mul_zero, Real.sin_zero, Real.cos_zero, Real.sinh_zero,
      Real.cosh_zero, mul_one, zero_sub, add_zero, c₂, c₄]; field_simp [hk₁.ne']; ring
  have h0 : ‖((v 0 - w 0, v' 0 - w₁ 0), (v'' 0 - w₂ 0, v''' 0 - w₃ 0))‖ ≤ 0 := by
    simp [hw0, hw10, hw20, hw30]
  have hg := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le ⟨le_rfl, hl.le⟩ hdiff
    h0 hbound l ⟨hl.le, le_rfl⟩
  rw [gronwallBound_ε0_δ0] at hg
  have hzero := norm_le_zero_iff.mp hg
  have hsub : v l - w l = 0 := congrArg (fun p ↦ p.1.1) hzero
  have hwl : w l = 0 := by linarith [hvl, hsub]
  have hv1l : v' l = w₁ l := sub_eq_zero.mp (congrArg (fun p ↦ p.1.2) hzero)
  have hv2l : v'' l = w₂ l := sub_eq_zero.mp (congrArg (fun p ↦ p.2.1) hzero)
  simpa [w₁, w₂, hv1l, hv2l, hw10, hw20] using
    beamRealComb_bvp_rows hk₁ hl hkl c₁ c₂ c₃ c₄ (hw0.trans hv0) hwl

/-- Frequency-dependent single-element `SL(2, ℝ)` transfer matrix for a homogeneous beam span. -/
noncomputable def beamFreqElement (ρ r EI l ω : ℝ) : SL(2, ℝ) :=
  if h : beamPsiAB (beamWaveNum ρ r EI ω) l ≠ 0 then beamElement (beamWaveNum ρ r EI ω) l h else 1

/-- Definitional expansion of `beamFreqElement`. -/
theorem beamFreqElement_def (ρ r EI l ω : ℝ) :
    beamFreqElement ρ r EI l ω =
      if h : beamPsiAB (beamWaveNum ρ r EI ω) l ≠ 0 then
        beamElement (beamWaveNum ρ r EI ω) l h
      else 1 := rfl

/-- Evaluation of `beamFreqElement` whenever `beamPsiAB (beamWaveNum ρ r EI ω) l ≠ 0`. -/
@[simp, grind =] theorem beamFreqElement_eq_beamElement {ρ r EI l ω : ℝ}
    (hψ : beamPsiAB (beamWaveNum ρ r EI ω) l ≠ 0) :
    beamFreqElement ρ r EI l ω = beamElement (beamWaveNum ρ r EI ω) l hψ := by
  rw [beamFreqElement_def, dite_eq_left]

/-- On `0 < beamWaveNum ρ r EI ω * l < π` (`0 < ρ, r, EI, l, ω`), `beamFreqElement` equals
`beamElement (beamWaveNum ρ r EI ω) l`. -/
theorem beamFreqElement_eq_of_lt {ρ r EI l ω : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (hEI : 0 < EI)
    (hl : 0 < l) (hω : 0 < ω) (hkl : beamWaveNum ρ r EI ω * l < Real.pi) :
    beamFreqElement ρ r EI l ω = beamElement (beamWaveNum ρ r EI ω) l
      (beamPsiAB_pos (beamWaveNum_pos hρ hr hEI hω) hl hkl).ne' :=
  beamFreqElement_eq_beamElement _

/-- `SL(2, ℝ)` transfer matrix `T_n(ω)` of the `n`-th generalised Fibonacci beam cell. -/
noncomputable def beamTransfer (m_fib l_fib : ℕ) (ρ r EI l_A l_B : ℝ) (n : ℕ) (ω : ℝ) :
    SL(2, ℝ) :=
  transferCell m_fib l_fib (beamFreqElement ρ r EI l_A) (beamFreqElement ρ r EI l_B) n ω

/-- Definitional expansion of `beamTransfer`. -/
theorem beamTransfer_def (m_fib l_fib : ℕ) (ρ r EI l_A l_B : ℝ) (n : ℕ) (ω : ℝ) :
    beamTransfer m_fib l_fib ρ r EI l_A l_B n ω =
      transferCell m_fib l_fib (beamFreqElement ρ r EI l_A) (beamFreqElement ρ r EI l_B) n ω := rfl

/-- At `n = 0`, `beamTransfer` equals the phase-`B` element transfer matrix. -/
@[simp, grind =] theorem beamTransfer_zero (m_fib l_fib : ℕ) (ρ r EI l_A l_B ω : ℝ) :
    beamTransfer m_fib l_fib ρ r EI l_A l_B 0 ω = beamFreqElement ρ r EI l_B ω := by
  rw [beamTransfer_def, transferCell_zero]

/-- At `n = 1`, `beamTransfer` equals the phase-`A` element transfer matrix. -/
@[simp, grind =] theorem beamTransfer_one (m_fib l_fib : ℕ) (ρ r EI l_A l_B ω : ℝ) :
    beamTransfer m_fib l_fib ρ r EI l_A l_B 1 ω = beamFreqElement ρ r EI l_A ω := by
  rw [beamTransfer_def, transferCell_one]

/-- Contravariant recurrence `T_{n+2}(ω) = T_n(ω)^l * T_{n+1}(ω)^m` for `beamTransfer`. -/
theorem beamTransfer_add_two (m_fib l_fib : ℕ) (ρ r EI l_A l_B : ℝ) (n : ℕ) (ω : ℝ) :
    beamTransfer m_fib l_fib ρ r EI l_A l_B (n + 2) ω =
      beamTransfer m_fib l_fib ρ r EI l_A l_B n ω ^ l_fib *
        beamTransfer m_fib l_fib ρ r EI l_A l_B (n + 1) ω ^ m_fib := by
  rw [beamTransfer_def, transferCell_add_two]; rfl

/-- Trace sequence `x_n(ω) = \mathrm{tr}(T_n(ω))` of the multi-supported beam cell. -/
noncomputable def beamTraceSeq (m_fib l_fib : ℕ) (ρ r EI l_A l_B : ℝ) (n : ℕ) (ω : ℝ) : ℝ :=
  traceSeq m_fib l_fib (beamFreqElement ρ r EI l_A) (beamFreqElement ρ r EI l_B) n ω

/-- Definitional expansion of `beamTraceSeq`. -/
theorem beamTraceSeq_def (m_fib l_fib : ℕ) (ρ r EI l_A l_B : ℝ) (n : ℕ) (ω : ℝ) :
    beamTraceSeq m_fib l_fib ρ r EI l_A l_B n ω =
      traceSeq m_fib l_fib (beamFreqElement ρ r EI l_A) (beamFreqElement ρ r EI l_B) n ω := rfl

/-- Characterization of `beamTraceSeq` as the trace of `beamTransfer`. -/
theorem beamTraceSeq_eq_trace_beamTransfer (m_fib l_fib : ℕ) (ρ r EI l_A l_B : ℝ) (n : ℕ)
    (ω : ℝ) :
    beamTraceSeq m_fib l_fib ρ r EI l_A l_B n ω =
      ((beamTransfer m_fib l_fib ρ r EI l_A l_B n ω : SL(2, ℝ)) :
        Matrix (Fin 2) (Fin 2) ℝ).trace := by
  rw [beamTraceSeq_def, beamTransfer_def, traceSeq_eq_trace_transferCell]

/-- At `n = 0`, `beamTraceSeq` equals `\mathrm{tr}(T^B(ω))`. -/
@[simp, grind =] theorem beamTraceSeq_zero (m_fib l_fib : ℕ) (ρ r EI l_A l_B ω : ℝ) :
    beamTraceSeq m_fib l_fib ρ r EI l_A l_B 0 ω =
      ((beamFreqElement ρ r EI l_B ω : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace := by
  rw [beamTraceSeq_def, traceSeq_zero]

/-- At `n = 1`, `beamTraceSeq` equals `\mathrm{tr}(T^A(ω))`. -/
@[simp, grind =] theorem beamTraceSeq_one (m_fib l_fib : ℕ) (ρ r EI l_A l_B ω : ℝ) :
    beamTraceSeq m_fib l_fib ρ r EI l_A l_B 1 ω =
      ((beamFreqElement ρ r EI l_A ω : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ).trace := by
  rw [beamTraceSeq_def, traceSeq_one]

/-- Total physical length `L_n` of the `n`-th generalised Fibonacci multi-supported beam cell. -/
noncomputable def beamCellLength (m_fib l_fib : ℕ) (l_A l_B : ℝ) (n : ℕ) : ℝ :=
  ((List.genFibWord m_fib l_fib n).count true : ℝ) * l_A +
    ((List.genFibWord m_fib l_fib n).count false : ℝ) * l_B

/-- Definitional expansion of `beamCellLength`. -/
theorem beamCellLength_def (m_fib l_fib : ℕ) (l_A l_B : ℝ) (n : ℕ) :
    beamCellLength m_fib l_fib l_A l_B n =
      ((List.genFibWord m_fib l_fib n).count true : ℝ) * l_A +
        ((List.genFibWord m_fib l_fib n).count false : ℝ) * l_B := rfl

/-- Strict positivity of `beamCellLength` when `1 ≤ m_fib ∨ 1 ≤ l_fib` and `0 < l_A, l_B`. -/
theorem beamCellLength_pos {m_fib l_fib : ℕ} (hml : 1 ≤ m_fib ∨ 1 ≤ l_fib) {l_A l_B : ℝ}
    (hl_A : 0 < l_A) (hl_B : 0 < l_B) (n : ℕ) : 0 < beamCellLength m_fib l_fib l_A l_B n := by
  rw [beamCellLength_def]
  have hsum := List.count_true_add_count_false_genFibWord m_fib l_fib n
  have hpos := Nat.genFib_pos hml n
  rcases (by omega : 0 < (List.genFibWord m_fib l_fib n).count true ∨
      0 < (List.genFibWord m_fib l_fib n).count false) with ht | hf
  · exact add_pos_of_pos_of_nonneg (mul_pos (Nat.cast_pos.mpr ht) hl_A) (by positivity)
  · exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos (Nat.cast_pos.mpr hf) hl_B)

/-- **Floquet–Bloch dispersion relation for multi-supported beams**. -/
theorem beam_blochMode_dispersion_iff (m_fib l_fib : ℕ) (ρ r EI l_A l_B : ℝ) (n : ℕ)
    (ω L K : ℝ) :
    (∃ u : Fin 2 → ℂ, u ≠ 0 ∧
        complexTransfer (beamTransfer m_fib l_fib ρ r EI l_A l_B n ω) *ᵥ u =
          Complex.exp (Complex.I * K * L) • u) ↔
      Real.cos (K * L) = (1 / 2 : ℝ) * beamTraceSeq m_fib l_fib ρ r EI l_A l_B n ω := by
  rw [beamTraceSeq_eq_trace_beamTransfer]; exact blochMode_dispersion_iff _ L K

/-- **Band-gap criterion for multi-supported beams**. -/
theorem beam_bandGap_iff_no_real_blochMode {m_fib l_fib : ℕ} (hml : 1 ≤ m_fib ∨ 1 ≤ l_fib)
    (ρ r EI : ℝ) {l_A l_B : ℝ} (hl_A : 0 < l_A) (hl_B : 0 < l_B) (n : ℕ) (ω : ℝ) :
    2 < |beamTraceSeq m_fib l_fib ρ r EI l_A l_B n ω| ↔
      ¬ ∃ K : ℝ, ∃ u : Fin 2 → ℂ, u ≠ 0 ∧
        complexTransfer (beamTransfer m_fib l_fib ρ r EI l_A l_B n ω) *ᵥ u =
          Complex.exp (Complex.I * K * beamCellLength m_fib l_fib l_A l_B n) • u := by
  rw [beamTraceSeq_eq_trace_beamTransfer]
  exact bandGap_iff_no_real_blochMode (beamCellLength_pos hml hl_A hl_B n).ne'

end DynamicStiffnessAndTransfer

end Papers.arxiv_2302_10063.FlexuralBeam

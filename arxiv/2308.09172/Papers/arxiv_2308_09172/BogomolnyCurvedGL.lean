module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukasz Stepien, Krzysztof Pomorski,
   "Bogomolny approach in description of superconducting structures", arXiv:2308.09172 (v1),
   https://arxiv.org/abs/2308.09172v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09172.CurvedGLPartials

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Curved-Space Ginzburg–Landau Bogomolny Equations and Uniform Magnetic Field

Formalization of Sections 5 and 6 of Łukasz T. Stępień and Krzysztof Pomorski,
*Bogomolny approach in description of superconducting structures* (`arXiv:2308.09172v1`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Curved-Space Bogomolny (BPS) Equations**:
   `IsCurvedGLBogomolny` and covariant-derivative cancellation identities
   `covDerivSum_eq_of_bps1` and `covDerivBarSum_eq_of_bps2`.
2. **Reduction of CSNC and 2D Euler–Lagrange Equations to the Bogomolny System**:
   under the metric/coupling reduction `a₁ = a₂ = a₃ = a₄`, `a₅ = a₆ = -a₈`, `a₇ = a₈`,
   constant `R₁ ≡ c_{R₁}`, vanishing `R₂, R₃` partials (necessary whenever `R_{2,3}` partials
   are constant), and potential condition `V(ω, ω*) = -a₈(ω, ω*)² / (2 a₄ m) + c₂`,
   every solution of `IsCurvedGLBogomolny` satisfies all 10 Ginzburg–Landau Strong Necessary
   Conditions (`IsStrongNecessaryGL10`) and all four second-order 2D Euler–Lagrange equations
   (`multiEulerLagrange2D ... i p = 0`).
3. **Topological Charge Density & Uniform Magnetic Field**:
   reduction of the topological charge density to `c_{R₁}(A_{φ,z} - A_{z,φ})` and constant
   magnetic field `B = c_{R₁} / (2 c₁)`.
4. **Non-Vacuous Smooth Solution Witnesses & Errata Counterexamples**:
   explicit analytic Landau-gauge condensate and `tanh` non-constant potential witnesses on
   `ℝ × ℝ`, plus compiling counterexamples for sign/factor/constant typos in Section 5.
-/

public section

namespace Papers.arxiv_2308_09172

/-- Curved-space Ginzburg–Landau Bogomolny (BPS) system at `q : ℝ × ℝ`, with the corrected `+
a₈(ω, ω*) c` sign in `\label{BPS2}` and
`- c_{R₁}` sign in `\label{BPS3}` matching the exact variational derivatives of
`gaugedCurvedGLLagrangian`. -/
noncomputable def IsCurvedGLBogomolny
    (h e c c1 cR1 : ℂ) (a4 : ℝ × ℝ → ℂ) (a8 : ℂ → ℂ → ℂ)
    (omega omegaBar APhi AZ : ℝ × ℝ → ℂ) (q : ℝ × ℝ) : Prop :=
  partialPhi omega q + partialZ omega q =
    (Complex.I / (a4 q * c * h)) *
      (APhi q * a4 q * e * omega q + AZ q * a4 q * e * omega q -
        a8 (omega q) (omegaBar q) * c) ∧
  partialPhi omegaBar q + partialZ omegaBar q =
    -(Complex.I / (a4 q * c * h)) *
      (APhi q * a4 q * e * omegaBar q + AZ q * a4 q * e * omegaBar q +
        a8 (omega q) (omegaBar q) * c) ∧
  2 * c1 * (partialPhi AZ q - partialZ APhi q) - cR1 = 0

/-- Definitional unfolding of `IsCurvedGLBogomolny`. -/
theorem isCurvedGLBogomolny_def
    (h e c c1 cR1 : ℂ) (a4 : ℝ × ℝ → ℂ) (a8 : ℂ → ℂ → ℂ)
    (omega omegaBar APhi AZ : ℝ × ℝ → ℂ) (q : ℝ × ℝ) :
    IsCurvedGLBogomolny h e c c1 cR1 a4 a8 omega omegaBar APhi AZ q ↔
      partialPhi omega q + partialZ omega q =
        (Complex.I / (a4 q * c * h)) *
          (APhi q * a4 q * e * omega q + AZ q * a4 q * e * omega q -
            a8 (omega q) (omegaBar q) * c) ∧
      partialPhi omegaBar q + partialZ omegaBar q =
        -(Complex.I / (a4 q * c * h)) *
          (APhi q * a4 q * e * omegaBar q + AZ q * a4 q * e * omegaBar q +
            a8 (omega q) (omegaBar q) * c) ∧
      2 * c1 * (partialPhi AZ q - partialZ APhi q) - cR1 = 0 := by
  unfold IsCurvedGLBogomolny; rfl

/-- Raw printed form of `\label{BPS1}`–`\label{BPS3}` in `arXiv:2308.09172v1` (lines 576–579),
which prints `- a₈(ω, ω*) c` in `\label{BPS2}` and `+ c_{R₁}` in `\label{BPS3}`. -/
noncomputable def IsCurvedGLBogomolnyPaperEq
    (h e c c1 cR1 : ℂ) (a4 : ℝ × ℝ → ℂ) (a8 : ℂ → ℂ → ℂ)
    (omega omegaBar APhi AZ : ℝ × ℝ → ℂ) (q : ℝ × ℝ) : Prop :=
  partialPhi omega q + partialZ omega q =
    (Complex.I / (a4 q * c * h)) *
      (APhi q * a4 q * e * omega q + AZ q * a4 q * e * omega q -
        a8 (omega q) (omegaBar q) * c) ∧
  partialPhi omegaBar q + partialZ omegaBar q =
    -(Complex.I / (a4 q * c * h)) *
      (APhi q * a4 q * e * omegaBar q + AZ q * a4 q * e * omegaBar q -
        a8 (omega q) (omegaBar q) * c) ∧
  2 * c1 * (partialPhi AZ q - partialZ APhi q) + cR1 = 0

/-- Definitional unfolding of `IsCurvedGLBogomolnyPaperEq`. -/
theorem isCurvedGLBogomolnyPaperEq_def
    (h e c c1 cR1 : ℂ) (a4 : ℝ × ℝ → ℂ) (a8 : ℂ → ℂ → ℂ)
    (omega omegaBar APhi AZ : ℝ × ℝ → ℂ) (q : ℝ × ℝ) :
    IsCurvedGLBogomolnyPaperEq h e c c1 cR1 a4 a8 omega omegaBar APhi AZ q ↔
      partialPhi omega q + partialZ omega q =
        (Complex.I / (a4 q * c * h)) *
          (APhi q * a4 q * e * omega q + AZ q * a4 q * e * omega q -
            a8 (omega q) (omegaBar q) * c) ∧
      partialPhi omegaBar q + partialZ omegaBar q =
        -(Complex.I / (a4 q * c * h)) *
          (APhi q * a4 q * e * omegaBar q + AZ q * a4 q * e * omegaBar q -
            a8 (omega q) (omegaBar q) * c) ∧
      2 * c1 * (partialPhi AZ q - partialZ APhi q) + cR1 = 0 := by
  unfold IsCurvedGLBogomolnyPaperEq; rfl

/-- First Bogomolny equation `\label{BPS1}` implies `D_φ ω + D_z ω = -a₈(ω, ω*) / a₄`. -/
theorem covDerivSum_eq_of_bps1
    {h e c : ℂ} (hh : h ≠ 0) (hc : c ≠ 0)
    {a4 : ℝ × ℝ → ℂ} {a8 : ℂ → ℂ → ℂ}
    {omega omegaBar APhi AZ : ℝ × ℝ → ℂ} {q : ℝ × ℝ} (ha4 : a4 q ≠ 0)
    (hbps1 : partialPhi omega q + partialZ omega q =
      (Complex.I / (a4 q * c * h)) *
        (APhi q * a4 q * e * omega q + AZ q * a4 q * e * omega q -
          a8 (omega q) (omegaBar q) * c)) :
    glCovDerivPhi h e c (omega q) (partialPhi omega q) (APhi q) +
      glCovDerivZ h e c (omega q) (partialZ omega q) (AZ q) =
    -a8 (omega q) (omegaBar q) / a4 q := by
  have hlin :
      glCovDerivPhi h e c (omega q) (partialPhi omega q) (APhi q) +
        glCovDerivZ h e c (omega q) (partialZ omega q) (AZ q) =
      -Complex.I * h * (partialPhi omega q + partialZ omega q) -
        e * (APhi q + AZ q) * omega q / c := by
    simp only [glCovDerivPhi_apply, glCovDerivZ_apply]
    ring
  rw [hlin, hbps1]
  have hprod : a4 q * c * h ≠ 0 := mul_ne_zero (mul_ne_zero ha4 hc) hh
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Second Bogomolny equation `\label{BPS2}` implies
`\bar{D}_φ ω* + \bar{D}_z ω* = a₈(ω, ω*) / a₄`. -/
theorem covDerivBarSum_eq_of_bps2
    {h e c : ℂ} (hh : h ≠ 0) (hc : c ≠ 0)
    {a4 : ℝ × ℝ → ℂ} {a8 : ℂ → ℂ → ℂ}
    {omega omegaBar APhi AZ : ℝ × ℝ → ℂ} {q : ℝ × ℝ} (ha4 : a4 q ≠ 0)
    (hbps2 : partialPhi omegaBar q + partialZ omegaBar q =
      -(Complex.I / (a4 q * c * h)) *
        (APhi q * a4 q * e * omegaBar q + AZ q * a4 q * e * omegaBar q +
          a8 (omega q) (omegaBar q) * c)) :
    glCovDerivBarPhi h e c (omegaBar q) (partialPhi omegaBar q) (APhi q) +
      glCovDerivBarZ h e c (omegaBar q) (partialZ omegaBar q) (AZ q) =
    a8 (omega q) (omegaBar q) / a4 q := by
  have hlin :
      glCovDerivBarPhi h e c (omegaBar q) (partialPhi omegaBar q) (APhi q) +
        glCovDerivBarZ h e c (omegaBar q) (partialZ omegaBar q) (AZ q) =
      Complex.I * h * (partialPhi omegaBar q + partialZ omegaBar q) -
        e * (APhi q + AZ q) * omegaBar q / c := by
    simp only [glCovDerivBarPhi_apply, glCovDerivBarZ_apply]
    ring
  rw [hlin, hbps2]
  have hprod : a4 q * c * h ≠ 0 := mul_ne_zero (mul_ne_zero ha4 hc) hh
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Potential differential condition `V_{,ω} + a₈ a_{8,ω} / (a₄ m) = 0` and
`V_{,ω*} + a₈ a_{8,ω*} / (a₄ m) = 0` satisfied by the paper's potential ansatz
`V(ω, ω*) = -a₈(ω, ω*)² / (2 a₄ m) + c₂` (with constant `a₄ ≠ 0`). -/
theorem potential_ansatz_derivs
    {a4 m c2 : ℂ} (ha4 : a4 ≠ 0) (hm : m ≠ 0)
    {a8 : ℂ → ℂ → ℂ} {w wBar a8Omega a8OmegaBar : ℂ}
    (ha8O : HasDerivAt (fun z ↦ a8 z wBar) a8Omega w)
    (ha8OB : HasDerivAt (fun z ↦ a8 w z) a8OmegaBar wBar) :
    HasDerivAt (fun z ↦ -(a8 z wBar) ^ 2 / (2 * a4 * m) + c2)
      (-(a8 w wBar * a8Omega / (a4 * m))) w ∧
    HasDerivAt (fun z ↦ -(a8 w z) ^ 2 / (2 * a4 * m) + c2)
      (-(a8 w wBar * a8OmegaBar / (a4 * m))) wBar := by
  have hden : 2 * a4 * m ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero ha4) hm
  have hden2 : a4 * m ≠ 0 := mul_ne_zero ha4 hm
  refine ⟨?_, ?_⟩
  · have h1 := (((ha8O.pow 2).neg).div_const (2 * a4 * m)).add_const c2
    convert h1 using 1
    field_simp
    ring
  · have h1 := (((ha8OB.pow 2).neg).div_const (2 * a4 * m)).add_const c2
    convert h1 using 1
    field_simp
    ring

/-- Main reduction theorem (Section 5 of `arXiv:2308.09172v1`): under the metric/coupling
identification `a₁ = a₂ = a₃ = a₄`, `a₅ = a₆ = -a₈`, `a₇ = a₈`, constant `R₁ ≡ c_{R₁}`, vanishing
`R₂, R₃` partials, and the potential PDEs `V_{,ω} + a₈ a_{8,ω}/(a₄ m) = 0` and
`V_{,ω*} + a₈ a_{8,ω*}/(a₄ m) = 0`, any solution of the curved-space Bogomolny equations
`IsCurvedGLBogomolny` satisfies all 10 Ginzburg–Landau Strong Necessary Conditions
`IsStrongNecessaryGL10`. -/
theorem isStrongNecessaryGL10_of_curvedGLBogomolny
    {h e c m c1 lam cR1 : ℂ} (hh : h ≠ 0) (hc : c ≠ 0) (hm : m ≠ 0)
    {a4 : ℝ × ℝ → ℂ} {a8 V : ℂ → ℂ → ℂ}
    {a8Omega a8OmegaBar VOmega VOmegaBar : ℂ}
    {omega omegaBar APhi AZ : ℝ × ℝ → ℂ} {q : ℝ × ℝ} (ha4 : a4 q ≠ 0)
    (ha8O : HasDerivAt (fun w ↦ a8 w (omegaBar q)) a8Omega (omega q))
    (ha8OB : HasDerivAt (fun w ↦ a8 (omega q) w) a8OmegaBar (omegaBar q))
    (hVO : HasDerivAt (fun w ↦ V w (omegaBar q)) VOmega (omega q))
    (hVOB : HasDerivAt (fun w ↦ V (omega q) w) VOmegaBar (omegaBar q))
    (hVO_eq : VOmega + a8 (omega q) (omegaBar q) * a8Omega / (a4 q * m) = 0)
    (hVOB_eq : VOmegaBar + a8 (omega q) (omegaBar q) * a8OmegaBar / (a4 q * m) = 0)
    (hbps : IsCurvedGLBogomolny h e c c1 cR1 a4 a8 omega omegaBar APhi AZ q) :
    IsStrongNecessaryGL10
      (gaugedCurvedGLLagrangian h e c m c1 lam a4 a4 a4 a4
        (fun w wBar ↦ -a8 w wBar) (fun w wBar ↦ -a8 w wBar) a8 a8 V
        (fun _ ↦ cR1) (fun _ ↦ 0)
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0))
      omega omegaBar APhi AZ q := by
  rcases (isCurvedGLBogomolny_def h e c c1 cR1 a4 a8 omega omegaBar APhi AZ q).mp hbps with
    ⟨hbps1, hbps2, hbps3⟩
  have hD : glCovDerivPhi h e c (omega q) (partialPhi omega q) (APhi q) +
      glCovDerivZ h e c (omega q) (partialZ omega q) (AZ q) =
      -a8 (omega q) (omegaBar q) / a4 q :=
    covDerivSum_eq_of_bps1 hh hc ha4 hbps1
  have hDB : glCovDerivBarPhi h e c (omegaBar q) (partialPhi omegaBar q) (APhi q) +
      glCovDerivBarZ h e c (omegaBar q) (partialZ omegaBar q) (AZ q) =
      a8 (omega q) (omegaBar q) / a4 q :=
    covDerivBarSum_eq_of_bps2 hh hc ha4 hbps2
  have hm2 : 2 * m ≠ 0 := mul_ne_zero two_ne_zero hm
  have hcm2 : 2 * c * m ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hc) hm
  have ha4m : a4 q * m ≠ 0 := mul_ne_zero ha4 hm
  have hR1 : HasDerivAt (fun _ : ℂ ↦ cR1) 0 (omega q * omegaBar q) := hasDerivAt_const _ _
  have hR1' : HasDerivAt (fun _ : ℂ ↦ (0 : ℂ)) 0 (omega q * omegaBar q) := hasDerivAt_const _ _
  have h0 : HasDerivAt (fun _ : ℂ ↦ (0 : ℂ)) 0 (omega q) := hasDerivAt_const _ _
  have h0B : HasDerivAt (fun _ : ℂ ↦ (0 : ℂ)) 0 (omegaBar q) := hasDerivAt_const _ _
  rw [isStrongNecessaryGL10_def]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [multiJetPartialU_gaugedCurvedGLLagrangian_zero hc hm
      (by simpa only [fieldTuple4_zero, fieldTuple4_one] using ha8O.fun_neg)
      (by simpa only [fieldTuple4_zero, fieldTuple4_one] using ha8O.fun_neg)
      (by simpa only [fieldTuple4_zero, fieldTuple4_one] using ha8O)
      (by simpa only [fieldTuple4_zero, fieldTuple4_one] using ha8O)
      (by simpa only [fieldTuple4_zero, fieldTuple4_one] using hVO)
      (by simpa only [fieldTuple4_zero, fieldTuple4_one] using hR1)
      (by simpa only [fieldTuple4_zero, fieldTuple4_one] using hR1')
      (hasDerivAt_const _ _) (hasDerivAt_const _ _)
      (hasDerivAt_const _ _) (hasDerivAt_const _ _)]
    simp only [fieldTuple4_zero, fieldTuple4_one, fieldTuple4_two, fieldTuple4_three,
      fieldPhiTuple4_zero, fieldPhiTuple4_one, fieldPhiTuple4_three,
      fieldZTuple4_zero, fieldZTuple4_one, fieldZTuple4_two]
    have hsplit :
        -(a4 q * e * APhi q *
            glCovDerivBarPhi h e c (omegaBar q) (partialPhi omegaBar q) (APhi q)) /
            (2 * c * m) -
          a4 q * e * AZ q * glCovDerivBarZ h e c (omegaBar q) (partialZ omegaBar q) (AZ q) /
            (2 * c * m) -
          a4 q * e * APhi q * glCovDerivBarZ h e c (omegaBar q) (partialZ omegaBar q) (AZ q) /
            (2 * c * m) -
          a4 q * e * AZ q * glCovDerivBarPhi h e c (omegaBar q) (partialPhi omegaBar q) (APhi q) /
            (2 * c * m) +
          -a8Omega * glCovDerivPhi h e c (omega q) (partialPhi omega q) (APhi q) / (2 * m) -
          -a8 (omega q) (omegaBar q) * e * APhi q / (2 * c * m) +
          -a8Omega * glCovDerivZ h e c (omega q) (partialZ omega q) (AZ q) / (2 * m) -
          -a8 (omega q) (omegaBar q) * e * AZ q / (2 * c * m) +
          a8Omega * glCovDerivBarPhi h e c (omegaBar q) (partialPhi omegaBar q) (APhi q) / (2 * m) +
          a8Omega * glCovDerivBarZ h e c (omegaBar q) (partialZ omegaBar q) (AZ q) / (2 * m) +
          VOmega +
          lam * 0 * omegaBar q *
            (Complex.I * (partialPhi omega q * partialZ omegaBar q -
                partialZ omega q * partialPhi omegaBar q) -
              APhi q * (partialZ omega q * omegaBar q + omega q * partialZ omegaBar q) +
              AZ q * (partialPhi omega q * omegaBar q + omega q * partialPhi omegaBar q)) +
          lam * 0 * (partialPhi omegaBar q * AZ q - partialZ omegaBar q * APhi q) +
          0 * omegaBar q * (partialZ APhi q - partialPhi AZ q) +
          0 * partialPhi omega q + 0 * partialPhi omegaBar q +
          0 * partialZ omega q + 0 * partialZ omegaBar q =
        -(a4 q * e * (APhi q + AZ q) *
            (glCovDerivBarPhi h e c (omegaBar q) (partialPhi omegaBar q) (APhi q) +
              glCovDerivBarZ h e c (omegaBar q) (partialZ omegaBar q) (AZ q))) / (2 * c * m) -
          a8Omega * (glCovDerivPhi h e c (omega q) (partialPhi omega q) (APhi q) +
            glCovDerivZ h e c (omega q) (partialZ omega q) (AZ q)) / (2 * m) +
          a8Omega * (glCovDerivBarPhi h e c (omegaBar q) (partialPhi omegaBar q) (APhi q) +
            glCovDerivBarZ h e c (omegaBar q) (partialZ omegaBar q) (AZ q)) / (2 * m) +
          a8 (omega q) (omegaBar q) * e * (APhi q + AZ q) / (2 * c * m) + VOmega := by
      ring
    rw [hsplit, hD, hDB]
    have hred :
        -(a4 q * e * (APhi q + AZ q) * (a8 (omega q) (omegaBar q) / a4 q)) / (2 * c * m) -
          a8Omega * (-a8 (omega q) (omegaBar q) / a4 q) / (2 * m) +
          a8Omega * (a8 (omega q) (omegaBar q) / a4 q) / (2 * m) +
          a8 (omega q) (omegaBar q) * e * (APhi q + AZ q) / (2 * c * m) + VOmega =
        VOmega + a8 (omega q) (omegaBar q) * a8Omega / (a4 q * m) := by
      field_simp
      ring
    rw [hred, hVO_eq]
  · rw [multiJetPartialU_gaugedCurvedGLLagrangian_one hc hm
      (by simpa only [fieldTuple4_zero, fieldTuple4_one] using ha8OB.fun_neg)
      (by simpa only [fieldTuple4_zero, fieldTuple4_one] using ha8OB.fun_neg)
      (by simpa only [fieldTuple4_zero, fieldTuple4_one] using ha8OB)
      (by simpa only [fieldTuple4_zero, fieldTuple4_one] using ha8OB)
      (by simpa only [fieldTuple4_zero, fieldTuple4_one] using hVOB)
      (by simpa only [fieldTuple4_zero, fieldTuple4_one] using hR1)
      (by simpa only [fieldTuple4_zero, fieldTuple4_one] using hR1')
      (hasDerivAt_const _ _) (hasDerivAt_const _ _)
      (hasDerivAt_const _ _) (hasDerivAt_const _ _)]
    simp only [fieldTuple4_zero, fieldTuple4_one, fieldTuple4_two, fieldTuple4_three,
      fieldPhiTuple4_zero, fieldPhiTuple4_one, fieldPhiTuple4_three,
      fieldZTuple4_zero, fieldZTuple4_one, fieldZTuple4_two]
    have hsplit :
        -(a4 q * e * APhi q * glCovDerivPhi h e c (omega q) (partialPhi omega q) (APhi q)) /
            (2 * c * m) -
          a4 q * e * AZ q * glCovDerivZ h e c (omega q) (partialZ omega q) (AZ q) / (2 * c * m) -
          a4 q * e * AZ q * glCovDerivPhi h e c (omega q) (partialPhi omega q) (APhi q) /
            (2 * c * m) -
          a4 q * e * APhi q * glCovDerivZ h e c (omega q) (partialZ omega q) (AZ q) / (2 * c * m) +
          -a8OmegaBar * glCovDerivPhi h e c (omega q) (partialPhi omega q) (APhi q) / (2 * m) +
          -a8OmegaBar * glCovDerivZ h e c (omega q) (partialZ omega q) (AZ q) / (2 * m) +
          a8OmegaBar * glCovDerivBarPhi h e c (omegaBar q) (partialPhi omegaBar q) (APhi q) /
            (2 * m) -
          a8 (omega q) (omegaBar q) * e * APhi q / (2 * c * m) +
          a8OmegaBar * glCovDerivBarZ h e c (omegaBar q) (partialZ omegaBar q) (AZ q) / (2 * m) -
          a8 (omega q) (omegaBar q) * e * AZ q / (2 * c * m) +
          VOmegaBar +
          lam * 0 * omega q *
            (Complex.I * (partialPhi omega q * partialZ omegaBar q -
                partialZ omega q * partialPhi omegaBar q) -
              APhi q * (partialZ omega q * omegaBar q + omega q * partialZ omegaBar q) +
              AZ q * (partialPhi omega q * omegaBar q + omega q * partialPhi omegaBar q)) +
          lam * 0 * (partialPhi omega q * AZ q - partialZ omega q * APhi q) +
          0 * omega q * (partialZ APhi q - partialPhi AZ q) +
          0 * partialPhi omega q + 0 * partialPhi omegaBar q +
          0 * partialZ omega q + 0 * partialZ omegaBar q =
        -(a4 q * e * (APhi q + AZ q) *
            (glCovDerivPhi h e c (omega q) (partialPhi omega q) (APhi q) +
              glCovDerivZ h e c (omega q) (partialZ omega q) (AZ q))) / (2 * c * m) -
          a8OmegaBar * (glCovDerivPhi h e c (omega q) (partialPhi omega q) (APhi q) +
            glCovDerivZ h e c (omega q) (partialZ omega q) (AZ q)) / (2 * m) +
          a8OmegaBar * (glCovDerivBarPhi h e c (omegaBar q) (partialPhi omegaBar q) (APhi q) +
            glCovDerivBarZ h e c (omegaBar q) (partialZ omegaBar q) (AZ q)) / (2 * m) -
          a8 (omega q) (omegaBar q) * e * (APhi q + AZ q) / (2 * c * m) + VOmegaBar := by
      ring
    rw [hsplit, hD, hDB]
    have hred :
        -(a4 q * e * (APhi q + AZ q) * (-a8 (omega q) (omegaBar q) / a4 q)) / (2 * c * m) -
          a8OmegaBar * (-a8 (omega q) (omegaBar q) / a4 q) / (2 * m) +
          a8OmegaBar * (a8 (omega q) (omegaBar q) / a4 q) / (2 * m) -
          a8 (omega q) (omegaBar q) * e * (APhi q + AZ q) / (2 * c * m) + VOmegaBar =
        VOmegaBar + a8 (omega q) (omegaBar q) * a8OmegaBar / (a4 q * m) := by
      field_simp
      ring
    rw [hred, hVOB_eq]
  · rw [multiJetPartialU_gaugedCurvedGLLagrangian_two hc hm]
    simp only [fieldTuple4_zero, fieldTuple4_one, fieldTuple4_two, fieldTuple4_three,
      fieldPhiTuple4_zero, fieldPhiTuple4_one, fieldZTuple4_zero, fieldZTuple4_one]
    have hsplit :
        -(a4 q * e * omega q *
            glCovDerivBarPhi h e c (omegaBar q) (partialPhi omegaBar q) (APhi q)) / (2 * c * m) -
          a4 q * e * omegaBar q * glCovDerivPhi h e c (omega q) (partialPhi omega q) (APhi q) /
            (2 * c * m) -
          a4 q * e * omega q * glCovDerivBarZ h e c (omegaBar q) (partialZ omegaBar q) (AZ q) /
            (2 * c * m) -
          a4 q * e * omegaBar q * glCovDerivZ h e c (omega q) (partialZ omega q) (AZ q) /
            (2 * c * m) -
          -a8 (omega q) (omegaBar q) * e * omega q / (2 * c * m) -
          a8 (omega q) (omegaBar q) * e * omegaBar q / (2 * c * m) +
          lam * 0 * (-(partialZ omega q * omegaBar q) - partialZ omegaBar q * omega q) =
        -(a4 q * e * omega q *
            (glCovDerivBarPhi h e c (omegaBar q) (partialPhi omegaBar q) (APhi q) +
              glCovDerivBarZ h e c (omegaBar q) (partialZ omegaBar q) (AZ q))) / (2 * c * m) -
          a4 q * e * omegaBar q *
            (glCovDerivPhi h e c (omega q) (partialPhi omega q) (APhi q) +
              glCovDerivZ h e c (omega q) (partialZ omega q) (AZ q)) / (2 * c * m) +
          a8 (omega q) (omegaBar q) * e * omega q / (2 * c * m) -
          a8 (omega q) (omegaBar q) * e * omegaBar q / (2 * c * m) := by
      ring
    rw [hsplit, hD, hDB]
    field_simp
    ring
  · rw [multiJetPartialU_gaugedCurvedGLLagrangian_three hc hm]
    simp only [fieldTuple4_zero, fieldTuple4_one, fieldTuple4_two, fieldTuple4_three,
      fieldPhiTuple4_zero, fieldPhiTuple4_one, fieldZTuple4_zero, fieldZTuple4_one]
    have hsplit :
        -(a4 q * e * omega q *
            glCovDerivBarZ h e c (omegaBar q) (partialZ omegaBar q) (AZ q)) /
            (2 * c * m) -
          a4 q * e * omegaBar q * glCovDerivZ h e c (omega q) (partialZ omega q) (AZ q) /
            (2 * c * m) -
          a4 q * e * omegaBar q * glCovDerivPhi h e c (omega q) (partialPhi omega q) (APhi q) /
            (2 * c * m) -
          a4 q * e * omega q *
            glCovDerivBarPhi h e c (omegaBar q) (partialPhi omegaBar q) (APhi q) /
            (2 * c * m) -
          -a8 (omega q) (omegaBar q) * e * omega q / (2 * c * m) -
          a8 (omega q) (omegaBar q) * e * omegaBar q / (2 * c * m) +
          lam * 0 * (partialPhi omega q * omegaBar q + partialPhi omegaBar q * omega q) =
        -(a4 q * e * omega q *
            (glCovDerivBarPhi h e c (omegaBar q) (partialPhi omegaBar q) (APhi q) +
              glCovDerivBarZ h e c (omegaBar q) (partialZ omegaBar q) (AZ q))) / (2 * c * m) -
          a4 q * e * omegaBar q *
            (glCovDerivPhi h e c (omega q) (partialPhi omega q) (APhi q) +
              glCovDerivZ h e c (omega q) (partialZ omega q) (AZ q)) / (2 * c * m) +
          a8 (omega q) (omegaBar q) * e * omega q / (2 * c * m) -
          a8 (omega q) (omegaBar q) * e * omegaBar q / (2 * c * m) := by
      ring
    rw [hsplit, hD, hDB]
    field_simp
    ring
  · rw [multiJetPartialPhi_gaugedCurvedGLLagrangian_zero hm]
    simp only [fieldTuple4_zero, fieldTuple4_one, fieldTuple4_two, fieldTuple4_three,
      fieldPhiTuple4_one, fieldZTuple4_one]
    have hsplit :
        -(Complex.I * a4 q * h *
            glCovDerivBarPhi h e c (omegaBar q) (partialPhi omegaBar q) (APhi q)) / (2 * m) -
          Complex.I * a4 q * h *
            glCovDerivBarZ h e c (omegaBar q) (partialZ omegaBar q) (AZ q) / (2 * m) -
          Complex.I * (-a8 (omega q) (omegaBar q)) * h / (2 * m) +
          lam * 0 * (Complex.I * partialZ omegaBar q + AZ q * omegaBar q) + 0 =
        -(Complex.I * a4 q * h *
            (glCovDerivBarPhi h e c (omegaBar q) (partialPhi omegaBar q) (APhi q) +
              glCovDerivBarZ h e c (omegaBar q) (partialZ omegaBar q) (AZ q))) / (2 * m) +
          Complex.I * a8 (omega q) (omegaBar q) * h / (2 * m) := by
      ring
    rw [hsplit, hDB]
    field_simp
    ring
  · rw [multiJetPartialZ_gaugedCurvedGLLagrangian_zero hm]
    simp only [fieldTuple4_zero, fieldTuple4_one, fieldTuple4_two, fieldTuple4_three,
      fieldPhiTuple4_one, fieldZTuple4_one]
    have hsplit :
        -(Complex.I * a4 q * h *
            glCovDerivBarZ h e c (omegaBar q) (partialZ omegaBar q) (AZ q)) / (2 * m) -
          Complex.I * a4 q * h *
            glCovDerivBarPhi h e c (omegaBar q) (partialPhi omegaBar q) (APhi q) / (2 * m) -
          Complex.I * (-a8 (omega q) (omegaBar q)) * h / (2 * m) +
          lam * 0 * (-(Complex.I * partialPhi omegaBar q) - APhi q * omegaBar q) + 0 =
        -(Complex.I * a4 q * h *
            (glCovDerivBarPhi h e c (omegaBar q) (partialPhi omegaBar q) (APhi q) +
              glCovDerivBarZ h e c (omegaBar q) (partialZ omegaBar q) (AZ q))) / (2 * m) +
          Complex.I * a8 (omega q) (omegaBar q) * h / (2 * m) := by
      ring
    rw [hsplit, hDB]
    field_simp
    ring
  · rw [multiJetPartialPhi_gaugedCurvedGLLagrangian_one hm]
    simp only [fieldTuple4_zero, fieldTuple4_one, fieldTuple4_two, fieldTuple4_three,
      fieldPhiTuple4_zero, fieldZTuple4_zero]
    have hsplit :
        Complex.I * a4 q * h * glCovDerivPhi h e c (omega q) (partialPhi omega q) (APhi q) /
            (2 * m) +
          Complex.I * a4 q * h * glCovDerivZ h e c (omega q) (partialZ omega q) (AZ q) / (2 * m) +
          Complex.I * a8 (omega q) (omegaBar q) * h / (2 * m) +
          lam * 0 * (-(Complex.I * partialZ omega q) + AZ q * omega q) + 0 =
        Complex.I * a4 q * h *
            (glCovDerivPhi h e c (omega q) (partialPhi omega q) (APhi q) +
              glCovDerivZ h e c (omega q) (partialZ omega q) (AZ q)) / (2 * m) +
          Complex.I * a8 (omega q) (omegaBar q) * h / (2 * m) := by
      ring
    rw [hsplit, hD]
    field_simp
    ring
  · rw [multiJetPartialZ_gaugedCurvedGLLagrangian_one hm]
    simp only [fieldTuple4_zero, fieldTuple4_one, fieldTuple4_two, fieldTuple4_three,
      fieldPhiTuple4_zero, fieldZTuple4_zero]
    have hsplit :
        Complex.I * a4 q * h * glCovDerivZ h e c (omega q) (partialZ omega q) (AZ q) / (2 * m) +
          Complex.I * a4 q * h * glCovDerivPhi h e c (omega q) (partialPhi omega q) (APhi q) /
            (2 * m) +
          Complex.I * a8 (omega q) (omegaBar q) * h / (2 * m) +
          lam * 0 * (Complex.I * partialPhi omega q - APhi q * omega q) + 0 =
        Complex.I * a4 q * h *
            (glCovDerivPhi h e c (omega q) (partialPhi omega q) (APhi q) +
              glCovDerivZ h e c (omega q) (partialZ omega q) (AZ q)) / (2 * m) +
          Complex.I * a8 (omega q) (omegaBar q) * h / (2 * m) := by
      ring
    rw [hsplit, hD]
    field_simp
    ring
  · rw [multiJetPartialZ_gaugedCurvedGLLagrangian_two]
    simp only [fieldPhiTuple4_three, fieldZTuple4_two]
    linear_combination -hbps3
  · rw [multiJetPartialPhi_gaugedCurvedGLLagrangian_three]
    simp only [fieldPhiTuple4_three, fieldZTuple4_two]
    exact hbps3

/-- Full Section 5 + Section 4 synthesis theorem: any curved-space Bogomolny solution on an open
neighborhood `U` of `p` with the potential ansatz `V(ω, ω*) = -a₈(ω, ω*)² / (2 a₄ m) + c₂`
(constant `a₄ ≠ 0`) satisfies all four second-order 2D Euler–Lagrange equations for
`(ω, ω*, A_φ, A_z)` at `p`. -/
theorem multiEulerLagrange2D_eq_zero_of_curvedGLBogomolny
    {h e c m c1 lam cR1 a4 c2 : ℂ} (hh : h ≠ 0) (hc : c ≠ 0) (hm : m ≠ 0) (ha4 : a4 ≠ 0)
    {a8 : ℂ → ℂ → ℂ} {omega omegaBar APhi AZ : ℝ × ℝ → ℂ}
    {U : Set (ℝ × ℝ)} {p : ℝ × ℝ} (hU : IsOpen U) (hp : p ∈ U)
    (ha8O : ∀ q ∈ U, ∃ a8O, HasDerivAt (fun w ↦ a8 w (omegaBar q)) a8O (omega q))
    (ha8OB : ∀ q ∈ U, ∃ a8OB, HasDerivAt (fun w ↦ a8 (omega q) w) a8OB (omegaBar q))
    (hbps : ∀ q ∈ U, IsCurvedGLBogomolny h e c c1 cR1 (fun _ ↦ a4) a8 omega omegaBar APhi AZ q) :
    ∀ i : Fin 4,
      multiEulerLagrange2D
        (gaugedCurvedGLLagrangian h e c m c1 lam (fun _ ↦ a4) (fun _ ↦ a4) (fun _ ↦ a4)
          (fun _ ↦ a4) (fun w wBar ↦ -a8 w wBar) (fun w wBar ↦ -a8 w wBar) a8 a8
          (fun w wBar ↦ -(a8 w wBar) ^ 2 / (2 * a4 * m) + c2)
          (fun _ ↦ cR1) (fun _ ↦ 0)
          (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0))
        omega omegaBar APhi AZ i p = 0 := by
  refine multiEulerLagrange2D_eq_zero_of_isStrongNecessaryGL10
    (gaugedCurvedGLLagrangian_indep_uPhi2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    (gaugedCurvedGLLagrangian_indep_uZ3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    hU hp fun q hq ↦ ?_
  rcases ha8O q hq with ⟨a8O, hO⟩
  rcases ha8OB q hq with ⟨a8OB, hOB⟩
  rcases potential_ansatz_derivs ha4 hm hO hOB with ⟨hVO, hVOB⟩
  exact isStrongNecessaryGL10_of_curvedGLBogomolny hh hc hm ha4 hO hOB hVO hVOB
    (by ring) (by ring) (hbps q hq)

/-- Section 6 topological charge density (`main11Q3Done41.tex` lines 608–610) for the curved-space
gauged Ginzburg–Landau model. -/
noncomputable def curvedGLTopChargeDensity
    (lam : ℂ) (R1 R1' : ℂ → ℂ) (omega omegaBar APhi AZ : ℝ × ℝ → ℂ) (q : ℝ × ℝ) : ℂ :=
  lam * R1' (omega q * omegaBar q) *
    (Complex.I * (partialPhi omega q * partialZ omegaBar q -
        partialZ omega q * partialPhi omegaBar q) -
      AZ q * (partialPhi omega q * omegaBar q + omega q * partialPhi omegaBar q) +
      APhi q * (partialZ omega q * omegaBar q + omega q * partialZ omegaBar q)) +
    R1 (omega q * omegaBar q) * (partialZ APhi q - partialPhi AZ q)

/-- Definitional unfolding of `curvedGLTopChargeDensity`. -/
theorem curvedGLTopChargeDensity_def
    (lam : ℂ) (R1 R1' : ℂ → ℂ) (omega omegaBar APhi AZ : ℝ × ℝ → ℂ) (q : ℝ × ℝ) :
    curvedGLTopChargeDensity lam R1 R1' omega omegaBar APhi AZ q =
      lam * R1' (omega q * omegaBar q) *
        (Complex.I * (partialPhi omega q * partialZ omegaBar q -
            partialZ omega q * partialPhi omegaBar q) -
          AZ q * (partialPhi omega q * omegaBar q + omega q * partialPhi omegaBar q) +
          APhi q * (partialZ omega q * omegaBar q + omega q * partialZ omegaBar q)) +
        R1 (omega q * omegaBar q) * (partialZ APhi q - partialPhi AZ q) := by
  unfold curvedGLTopChargeDensity; rfl

/-- Reduction `\label{gestLad_poleMagn}` (Section 6): when `R₁ ≡ c_{R₁}` is constant (`R₁' ≡ 0`),
the topological charge density reduces identically to `c_{R₁} (A_{φ,z} - A_{z,φ})`. -/
theorem curvedGLTopChargeDensity_const_R1
    (lam cR1 : ℂ) (omega omegaBar APhi AZ : ℝ × ℝ → ℂ) (q : ℝ × ℝ) :
    curvedGLTopChargeDensity lam (fun _ ↦ cR1) (fun _ ↦ 0) omega omegaBar APhi AZ q =
      cR1 * (partialZ APhi q - partialPhi AZ q) := by
  simp [curvedGLTopChargeDensity_def]

/-- Section 6 uniform magnetic field conclusion: along any solution of `\label{BPS3}` with
`c₁ ≠ 0`, the magnetic field component `B = A_{z,φ} - A_{φ,z}` is space-independent and equals
`c_{R₁} / (2 c₁)`. -/
theorem uniformMagField_of_bps3
    {c1 cR1 : ℂ} (hc1 : c1 ≠ 0) {APhi AZ : ℝ × ℝ → ℂ} {q : ℝ × ℝ}
    (hbps3 : 2 * c1 * (partialPhi AZ q - partialZ APhi q) - cR1 = 0) :
    partialPhi AZ q - partialZ APhi q = cR1 / (2 * c1) := by
  have h2c1 : 2 * c1 ≠ 0 := mul_ne_zero two_ne_zero hc1
  apply mul_left_cancel₀ h2c1
  have h1 : 2 * c1 * (partialPhi AZ q - partialZ APhi q) = cR1 := sub_eq_zero.mp hbps3
  rw [h1]
  field_simp

/-- Non-vacuous smooth Landau-gauge condensate witness on `ℝ × ℝ` (`h = e = c = m = c₁ = 1`,
`a₄ = 1`, `a₈ = 0`, `V = c₂`, `R₁ = c_{R₁}`):
`ω(φ, z) = exp(i (c_{R₁}/4) φ²)`, `ω*(φ, z) = exp(-i (c_{R₁}/4) φ²)`, `A_φ = 0`,
`A_z(φ, z) = (c_{R₁}/2) φ`. Satisfies `\label{BPS1}`,
non-vanishing condensate `ω(p) ω*(p) = 1`, uniform magnetic field `B = c_{R₁} / 2`, all 10 CSNC,
and all four second-order 2D Euler–Lagrange equations at every `p : ℝ × ℝ`. -/
theorem curvedGLBogomolny_landau_witness (lam cR1 c2 : ℂ) (p : ℝ × ℝ) :
    let omega : ℝ × ℝ → ℂ := fun q ↦ Complex.exp (Complex.I * (cR1 / 4) * (q.1 : ℂ) ^ 2)
    let omegaBar : ℝ × ℝ → ℂ := fun q ↦ Complex.exp (-Complex.I * (cR1 / 4) * (q.1 : ℂ) ^ 2)
    let APhi : ℝ × ℝ → ℂ := fun _ ↦ 0
    let AZ : ℝ × ℝ → ℂ := fun q ↦ (cR1 / 2) * (q.1 : ℂ)
    omega p * omegaBar p = 1 ∧
      IsCurvedGLBogomolny 1 1 1 1 cR1 (fun _ ↦ 1) (fun _ _ ↦ 0) omega omegaBar APhi AZ p ∧
      (∀ i : Fin 4,
        multiEulerLagrange2D
          (gaugedCurvedGLLagrangian 1 1 1 1 1 lam (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
            (fun _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
            (fun _ _ ↦ c2) (fun _ ↦ cR1) (fun _ ↦ 0)
            (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0))
          omega omegaBar APhi AZ i p = 0) := by
  intro omega omegaBar APhi AZ
  have hcond : ∀ q : ℝ × ℝ, omega q * omegaBar q = 1 := by
    intro q
    dsimp only [omega, omegaBar]
    rw [← Complex.exp_add]
    have hzero : Complex.I * (cR1 / 4) * (q.1 : ℂ) ^ 2 +
        -Complex.I * (cR1 / 4) * (q.1 : ℂ) ^ 2 = 0 := by ring
    rw [hzero, Complex.exp_zero]
  have hp_omega : ∀ q : ℝ × ℝ,
      partialPhi omega q = Complex.I * (cR1 / 2) * (q.1 : ℂ) * omega q := by
    intro q
    rw [partialPhi_def]
    have hreal : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) (1 : ℂ) q.1 := by
      simpa using (hasDerivAt_id q.1).ofReal_comp
    have harg := (hreal.pow 2).const_mul (Complex.I * (cR1 / 4))
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (cR1 / 4) * (s : ℂ) ^ 2))
        (Complex.exp (Complex.I * (cR1 / 4) * (q.1 : ℂ) ^ 2) *
          (Complex.I * (cR1 / 4) * (2 * (q.1 : ℂ) ^ 1 * 1))) q.1 := by
      simpa using harg.cexp
    dsimp only [omega]
    rw [hexp.deriv]
    ring
  have hz_omega : ∀ q : ℝ × ℝ, partialZ omega q = 0 := by
    intro q
    rw [partialZ_def]
    exact deriv_const q.2 (omega (q.1, q.2))
  have hp_omegaBar : ∀ q : ℝ × ℝ,
      partialPhi omegaBar q = -Complex.I * (cR1 / 2) * (q.1 : ℂ) * omegaBar q := by
    intro q
    rw [partialPhi_def]
    have hreal : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) (1 : ℂ) q.1 := by
      simpa using (hasDerivAt_id q.1).ofReal_comp
    have harg := (hreal.pow 2).const_mul (-Complex.I * (cR1 / 4))
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * (cR1 / 4) * (s : ℂ) ^ 2))
        (Complex.exp (-Complex.I * (cR1 / 4) * (q.1 : ℂ) ^ 2) *
          (-Complex.I * (cR1 / 4) * (2 * (q.1 : ℂ) ^ 1 * 1))) q.1 := by
      simpa using harg.cexp
    dsimp only [omegaBar]
    rw [hexp.deriv]
    ring
  have hz_omegaBar : ∀ q : ℝ × ℝ, partialZ omegaBar q = 0 := by
    intro q
    rw [partialZ_def]
    exact deriv_const q.2 (omegaBar (q.1, q.2))
  have hp_AZ : ∀ q : ℝ × ℝ, partialPhi AZ q = cR1 / 2 := by
    intro q
    rw [partialPhi_def]
    have hreal : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) (1 : ℂ) q.1 := by
      simpa using (hasDerivAt_id q.1).ofReal_comp
    have h1 := hreal.const_mul (cR1 / 2)
    simpa [AZ] using h1.deriv
  have hz_APhi : ∀ q : ℝ × ℝ, partialZ APhi q = 0 := by
    intro q
    rw [partialZ_def]
    exact deriv_const q.2 (0 : ℂ)
  have hbps_all : ∀ q : ℝ × ℝ,
      IsCurvedGLBogomolny 1 1 1 1 cR1 (fun _ ↦ 1) (fun _ _ ↦ 0) omega omegaBar APhi AZ q := by
    intro q
    rw [isCurvedGLBogomolny_def]
    refine ⟨?_, ?_, ?_⟩
    · rw [hp_omega, hz_omega]
      dsimp only [APhi, AZ]
      ring
    · rw [hp_omegaBar, hz_omegaBar]
      dsimp only [APhi, AZ]
      ring
    · rw [hp_AZ, hz_APhi]
      ring
  refine ⟨hcond p, hbps_all p, ?_⟩
  have hEL := multiEulerLagrange2D_eq_zero_of_curvedGLBogomolny
    (h := 1) (e := 1) (c := 1) (m := 1) (c1 := 1) (lam := lam) (cR1 := cR1) (a4 := 1) (c2 := c2)
    one_ne_zero one_ne_zero one_ne_zero one_ne_zero (a8 := fun _ _ ↦ 0)
    (omega := omega) (omegaBar := omegaBar) (APhi := APhi) (AZ := AZ)
    isOpen_univ (Set.mem_univ p)
    (fun q _ ↦ ⟨0, hasDerivAt_const _ _⟩)
    (fun q _ ↦ ⟨0, hasDerivAt_const _ _⟩)
    (fun q _ ↦ hbps_all q)
  intro i
  convert hEL i using 2
  ext q u uPhi uZ
  simp [gaugedCurvedGLLagrangian_def, curvedGLLagrangian_def]

/-- Errata counterexample 1: the raw printed `\label{BPS2}` sign (`- a₈(ω, ω*) c` instead of
`+ a₈(ω, ω*) c`) in `arXiv:2308.09172v1` (line 578) fails to satisfy `\label{dolneI_1}`
(`∂L̃ / ∂ω_{,φ} = 0`) when `a₈ ≠ 0`. For `h = e = c = m = c₁ = 1`, `c_{R₁} = 0`, `a₄ = 1`,
`a₈ = 1`, `V = -1/4`, the constant fields `ω ≡ 1, ω* ≡ 1, A_φ ≡ 1, A_z ≡ 0` satisfy
`IsCurvedGLBogomolnyPaperEq` yet have `∂L̃ / ∂ω_{,φ} = i ≠ 0`. -/
theorem curvedGLBogomolnyPaperEq_counterexample (p : ℝ × ℝ) :
    let omega : ℝ × ℝ → ℂ := fun _ ↦ 1
    let omegaBar : ℝ × ℝ → ℂ := fun _ ↦ 1
    let APhi : ℝ × ℝ → ℂ := fun _ ↦ 1
    let AZ : ℝ × ℝ → ℂ := fun _ ↦ 0
    IsCurvedGLBogomolnyPaperEq 1 1 1 1 0 (fun _ ↦ 1) (fun _ _ ↦ 1) omega omegaBar APhi AZ p ∧
      multiJetPartialPhi
        (gaugedCurvedGLLagrangian 1 1 1 1 1 0 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
          (fun _ ↦ 1) (fun _ _ ↦ -1) (fun _ _ ↦ -1) (fun _ _ ↦ 1) (fun _ _ ↦ 1)
          (fun _ _ ↦ -(1 : ℂ) / 4) (fun _ ↦ 0) (fun _ ↦ 0)
          (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0))
        p (fieldTuple4 omega omegaBar APhi AZ p)
        (fieldPhiTuple4 omega omegaBar APhi AZ p)
        (fieldZTuple4 omega omegaBar APhi AZ p) 0 = Complex.I := by
  intro omega omegaBar APhi AZ
  have hp_c : ∀ (f : ℝ × ℝ → ℂ), (∃ k, f = fun _ ↦ k) → partialPhi f p = 0 := by
    rintro f ⟨k, rfl⟩; rw [partialPhi_def]; exact deriv_const p.1 k
  have hz_c : ∀ (f : ℝ × ℝ → ℂ), (∃ k, f = fun _ ↦ k) → partialZ f p = 0 := by
    rintro f ⟨k, rfl⟩; rw [partialZ_def]; exact deriv_const p.2 k
  have hu1 : fieldTuple4 omega omegaBar APhi AZ p 1 = omegaBar p := by rw [fieldTuple4_def]; rfl
  have hu2 : fieldTuple4 omega omegaBar APhi AZ p 2 = APhi p := by rw [fieldTuple4_def]; rfl
  have hu3 : fieldTuple4 omega omegaBar APhi AZ p 3 = AZ p := by rw [fieldTuple4_def]; rfl
  have hp1 : fieldPhiTuple4 omega omegaBar APhi AZ p 1 = partialPhi omegaBar p := by
    rw [fieldPhiTuple4_def]; rfl
  have hz1 : fieldZTuple4 omega omegaBar APhi AZ p 1 = partialZ omegaBar p := by
    rw [fieldZTuple4_def]; rfl
  refine ⟨?_, ?_⟩
  · rw [isCurvedGLBogomolnyPaperEq_def]
    rw [hp_c omega ⟨1, rfl⟩, hz_c omega ⟨1, rfl⟩, hp_c AZ ⟨0, rfl⟩]
    dsimp only [omega, omegaBar, APhi, AZ]
    ring_nf
    exact ⟨trivial, trivial, trivial⟩
  · rw [multiJetPartialPhi_gaugedCurvedGLLagrangian_zero one_ne_zero]
    simp only [hu1, hu2, hu3, hp1, hz1]
    rw [hp_c omegaBar ⟨1, rfl⟩, hz_c omegaBar ⟨1, rfl⟩]
    dsimp only [omega, omegaBar, APhi, AZ]
    simp only [glCovDerivBarPhi_apply, glCovDerivBarZ_apply]
    ring

/-- Errata counterexample 2: in `arXiv:2308.09172v1` (lines 559 & 579), `\label{dolneI_A2}` and
`\label{BPS3}` write `2 c₁ (A_{z,φ} - A_{φ,z}) + c_{R₁} = 0` for the Lagrangian term
`+ R₁ (A_{φ,z} - A_{z,φ})` (and `\label{dolneI_A1}` at L558 prints `- R₁` instead of `+ R₁`).
At `c₁ = 1, c_{R₁} = 2` and `A_{z,φ} - A_{φ,z} = -1`, the paper's `\label{BPS3}` holds
(`2·1·(-1) + 2 = 0`), whereas the exact derivative
`∂L̃ / ∂A_{z,φ} = 2 c₁ (A_{z,φ} - A_{φ,z}) - R₁ = -4 ≠ 0`. -/
theorem curvedGLFluxSign_counterexample (q : ℝ × ℝ) (u uPhi uZ : Fin 4 → ℂ)
    (hflux : uPhi 3 - uZ 2 = -1) :
    2 * (1 : ℂ) * (uPhi 3 - uZ 2) + 2 = 0 ∧
      multiJetPartialPhi
        (gaugedCurvedGLLagrangian 1 1 1 1 1 0 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
          (fun _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
          (fun _ _ ↦ 0) (fun _ ↦ 2) (fun _ ↦ 0)
          (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0))
        q u uPhi uZ 3 = -4 := by
  refine ⟨?_, ?_⟩
  · rw [hflux]; norm_num
  · rw [multiJetPartialPhi_gaugedCurvedGLLagrangian_three, hflux]
    norm_num

/-- Combining `\label{gestLad_poleMagn}` with the uniform magnetic field `\label{BPS3}` evaluates
the constant-`R₁` topological charge density (`c₁ ≠ 0`) to `-c_{R₁}² / (2 c₁)`. -/
theorem curvedGLTopChargeDensity_const_R1_of_bps3
    {lam c1 cR1 : ℂ} (hc1 : c1 ≠ 0) (omega omegaBar APhi AZ : ℝ × ℝ → ℂ) {q : ℝ × ℝ}
    (hbps3 : 2 * c1 * (partialPhi AZ q - partialZ APhi q) - cR1 = 0) :
    curvedGLTopChargeDensity lam (fun _ ↦ cR1) (fun _ ↦ 0) omega omegaBar APhi AZ q =
      -(cR1 ^ 2 / (2 * c1)) := by
  rw [curvedGLTopChargeDensity_const_R1,
    show partialZ APhi q - partialPhi AZ q = -(partialPhi AZ q - partialZ APhi q) by ring,
    uniformMagField_of_bps3 hc1 hbps3]
  ring

/-- Non-vacuous smooth witness with non-constant `a₈` and non-constant potential `V` satisfying
`omegaBar = star ∘ omega`: for `h = e = c = m = c₁ = a₄ = 1`, `c_{R₁} = 0`,
`a₈(w, w*) = i(1 - w w*)`, and `V(w, w*) = -a₈(w, w*)² / 2 + c₂ = (1 - w w*)² / 2 + c₂`, the
real `tanh` domain-wall `ω(φ, z) = ω*(φ, z) = tanh φ` with `A_φ = A_z = 0` satisfies
`IsCurvedGLBogomolny`, `IsStrongNecessaryGL10`, and all four 2D Euler–Lagrange equations. -/
theorem curvedGLBogomolny_nonconst_potential_witness (lam c2 : ℂ) (p : ℝ × ℝ) :
    let omega : ℝ × ℝ → ℂ := fun q ↦ (Real.tanh q.1 : ℂ)
    let omegaBar : ℝ × ℝ → ℂ := fun q ↦ (Real.tanh q.1 : ℂ)
    let APhi : ℝ × ℝ → ℂ := fun _ ↦ 0
    let AZ : ℝ × ℝ → ℂ := fun _ ↦ 0
    let a8 : ℂ → ℂ → ℂ := fun w wBar ↦ Complex.I * (1 - w * wBar)
    let V : ℂ → ℂ → ℂ := fun w wBar ↦ -(a8 w wBar) ^ 2 / 2 + c2
    (∀ q, omegaBar q = star (omega q)) ∧
      a8 (omega (0, 0)) (omegaBar (0, 0)) ≠ 0 ∧
      V (omega (0, 0)) (omegaBar (0, 0)) ≠ V (omega (1, 0)) (omegaBar (1, 0)) ∧
      IsCurvedGLBogomolny 1 1 1 1 0 (fun _ ↦ 1) a8 omega omegaBar APhi AZ p ∧
      IsStrongNecessaryGL10
        (gaugedCurvedGLLagrangian 1 1 1 1 1 lam (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
          (fun _ ↦ 1) (fun w wBar ↦ -a8 w wBar) (fun w wBar ↦ -a8 w wBar) a8 a8 V
          (fun _ ↦ 0) (fun _ ↦ 0)
          (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0))
        omega omegaBar APhi AZ p ∧
      (∀ i : Fin 4,
        multiEulerLagrange2D
          (gaugedCurvedGLLagrangian 1 1 1 1 1 lam (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
            (fun _ ↦ 1) (fun w wBar ↦ -a8 w wBar) (fun w wBar ↦ -a8 w wBar) a8 a8 V
            (fun _ ↦ 0) (fun _ ↦ 0)
            (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0))
          omega omegaBar APhi AZ i p = 0) := by
  intro omega omegaBar APhi AZ a8 V
  have hconj : ∀ q, omegaBar q = star (omega q) := fun q ↦ by
    simp only [omega, omegaBar, Complex.star_def, Complex.conj_ofReal]
  have ha8_0 : a8 (omega (0, 0)) (omegaBar (0, 0)) ≠ 0 := by
    simp [a8, omega, omegaBar, Complex.I_ne_zero]
  have hV_ne : V (omega (0, 0)) (omegaBar (0, 0)) ≠ V (omega (1, 0)) (omegaBar (1, 0)) := by
    dsimp only [V, a8, omega, omegaBar]
    simp only [Real.tanh_zero, Complex.ofReal_zero, mul_zero, sub_zero, mul_one, mul_pow,
      Complex.I_sq]
    intro h
    have hsq : (1 - (Real.tanh 1 : ℂ) * (Real.tanh 1 : ℂ)) ^ 2 = 1 := by
      linear_combination -2 * h
    have hre := congrArg Complex.re hsq
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_pow, Complex.ofReal_re] at hre
    have ht_lt : Real.tanh 1 < 1 := by
      rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos 1)]
      exact Real.sinh_lt_cosh 1
    have ht_pos : 0 < Real.tanh 1 := by
      rw [← Real.tanh_zero]
      exact Real.tanh_lt_tanh_iff.mpr zero_lt_one
    have ht2_pos : 0 < Real.tanh 1 ^ 2 := sq_pos_of_pos ht_pos
    have ht2_lt : Real.tanh 1 ^ 2 < 1 := by nlinarith
    nlinarith
  have hp_tanh : ∀ q : ℝ × ℝ,
      partialPhi omega q = 1 - (Real.tanh q.1 : ℂ) ^ 2 := by
    intro q
    rw [partialPhi_def]
    have hd : HasDerivAt (fun s : ℝ ↦ (Real.tanh s : ℂ))
        ((1 / Real.cosh q.1 ^ 2 : ℝ) : ℂ) q.1 :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt q.1 (Real.hasDerivAt_tanh q.1)
    dsimp only [omega]
    rw [hd.deriv, ← Real.one_sub_tanh_sq q.1]
    push_cast
    ring
  have hz_tanh : ∀ q : ℝ × ℝ, partialZ omega q = 0 := fun q ↦ by
    rw [partialZ_def]; exact deriv_const q.2 (omega q)
  have hbps_all : ∀ q : ℝ × ℝ,
      IsCurvedGLBogomolny 1 1 1 1 0 (fun _ ↦ 1) a8 omega omegaBar APhi AZ q := by
    intro q
    rw [isCurvedGLBogomolny_def]
    refine ⟨?_, ?_, ?_⟩
    · rw [hp_tanh q, hz_tanh q]
      dsimp only [a8, omega, omegaBar, APhi, AZ]
      ring_nf; rw [Complex.I_sq]; ring
    · rw [show omegaBar = omega from rfl, hp_tanh q, hz_tanh q]
      dsimp only [a8, omega, APhi, AZ]
      ring_nf; rw [Complex.I_sq]; ring
    · rw [show partialPhi AZ q = 0 from by rw [partialPhi_def]; exact deriv_const q.1 (0 : ℂ),
        show partialZ APhi q = 0 from by rw [partialZ_def]; exact deriv_const q.2 (0 : ℂ)]
      ring
  have ha8O : ∀ q : ℝ × ℝ,
      HasDerivAt (fun w ↦ a8 w (omegaBar q)) (-Complex.I * omegaBar q) (omega q) := by
    intro q
    dsimp only [a8]
    have h1 := ((hasDerivAt_id (omega q)).mul_const (omegaBar q)).const_sub (1 : ℂ)
    rw [show (fun w ↦ Complex.I * (1 - w * omegaBar q)) =
        (fun x ↦ Complex.I * (1 - id x * omegaBar q)) from by ext w; rfl]
    exact (h1.const_mul Complex.I).congr_deriv (by ring)
  have ha8OB : ∀ q : ℝ × ℝ,
      HasDerivAt (fun w ↦ a8 (omega q) w) (-Complex.I * omega q) (omegaBar q) := by
    intro q
    dsimp only [a8]
    have h1 := ((hasDerivAt_id (omegaBar q)).const_mul (omega q)).const_sub (1 : ℂ)
    rw [show (fun w ↦ Complex.I * (1 - omega q * w)) =
        (fun x ↦ Complex.I * (1 - omega q * id x)) from by ext w; rfl]
    exact (h1.const_mul Complex.I).congr_deriv (by ring)
  have hcsnc : IsStrongNecessaryGL10
      (gaugedCurvedGLLagrangian 1 1 1 1 1 lam (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
        (fun _ ↦ 1) (fun w wBar ↦ -a8 w wBar) (fun w wBar ↦ -a8 w wBar) a8 a8 V
        (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0))
      omega omegaBar APhi AZ p := by
    rcases potential_ansatz_derivs (a4 := (1 : ℂ)) (m := (1 : ℂ)) (c2 := c2)
      one_ne_zero one_ne_zero (ha8O p) (ha8OB p) with ⟨hVO, hVOB⟩
    rw [show (fun z ↦ -(a8 z (omegaBar p)) ^ 2 / (2 * 1 * 1) + c2) =
        (fun w ↦ V w (omegaBar p)) from by ext w; simp only [V]; ring] at hVO
    rw [show (fun z ↦ -(a8 (omega p) z) ^ 2 / (2 * 1 * 1) + c2) =
        (fun w ↦ V (omega p) w) from by ext w; simp only [V]; ring] at hVOB
    exact isStrongNecessaryGL10_of_curvedGLBogomolny one_ne_zero one_ne_zero one_ne_zero
      (a4 := fun _ ↦ (1 : ℂ)) one_ne_zero (ha8O p) (ha8OB p) hVO hVOB
      (by ring) (by ring) (hbps_all p)
  have hEL := multiEulerLagrange2D_eq_zero_of_curvedGLBogomolny
    (h := 1) (e := 1) (c := 1) (m := 1) (c1 := 1) (lam := lam) (cR1 := 0) (a4 := 1) (c2 := c2)
    one_ne_zero one_ne_zero one_ne_zero one_ne_zero (a8 := a8)
    (omega := omega) (omegaBar := omegaBar) (APhi := APhi) (AZ := AZ)
    isOpen_univ (Set.mem_univ p)
    (fun q _ ↦ ⟨_, ha8O q⟩) (fun q _ ↦ ⟨_, ha8OB q⟩) (fun q _ ↦ hbps_all q)
  have hL_eq :
      gaugedCurvedGLLagrangian 1 1 1 1 1 lam (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
        (fun _ ↦ 1) (fun w wBar ↦ -a8 w wBar) (fun w wBar ↦ -a8 w wBar) a8 a8 V
        (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) =
      gaugedCurvedGLLagrangian 1 1 1 1 1 lam (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
        (fun _ ↦ 1) (fun w wBar ↦ -a8 w wBar) (fun w wBar ↦ -a8 w wBar) a8 a8
        (fun w wBar ↦ -(a8 w wBar) ^ 2 / (2 * 1 * 1) + c2)
        (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) := by
    ext q u uPhi uZ
    simp only [gaugedCurvedGLLagrangian_def, curvedGLLagrangian_def, V]
    ring
  refine ⟨hconj, ha8_0, hV_ne, hbps_all p, hcsnc, fun i ↦ ?_⟩
  rw [hL_eq]
  exact hEL i

/-- Errata counterexample 3 (`main11Q3Done41.tex` lines 586–587): the printed potential PDE
`(1/(a₄ m)) (V_{,ω} a₄ m + a_{8,ω}) = 0` omits the factor `a₈` on `a_{8,ω}`. For `a₄ = m = 1`,
`a₈(w, w*) = w`, `V(w, w*) = -w² / 2`, the conjugate constant configuration
`(ω ≡ i, ω* ≡ -i, A_φ ≡ 1, A_z ≡ 0)` satisfies `ω* = star ∘ ω`, `IsCurvedGLBogomolny`,
`IsStrongNecessaryGL10`, and all four 2D Euler–Lagrange equations, yet the printed expression
evaluates to `1 - i ≠ 0`; conversely, solving the printed PDE (`V'(w, w*) = -w`) breaks
`\label{gorneI_1}`. -/
theorem curvedGLPotentialCondition_missing_a8_counterexample (lam : ℂ) (p : ℝ × ℝ) :
    let omega : ℝ × ℝ → ℂ := fun _ ↦ Complex.I
    let omegaBar : ℝ × ℝ → ℂ := fun _ ↦ -Complex.I
    let APhi : ℝ × ℝ → ℂ := fun _ ↦ 1
    let AZ : ℝ × ℝ → ℂ := fun _ ↦ 0
    let a8 : ℂ → ℂ → ℂ := fun w _ ↦ w
    let V : ℂ → ℂ → ℂ := fun w _ ↦ -w ^ 2 / 2
    let Vbad : ℂ → ℂ → ℂ := fun w _ ↦ -w
    (∀ q, omegaBar q = star (omega q)) ∧
      IsCurvedGLBogomolny 1 1 1 1 0 (fun _ ↦ 1) a8 omega omegaBar APhi AZ p ∧
      IsStrongNecessaryGL10
        (gaugedCurvedGLLagrangian 1 1 1 1 1 lam (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
          (fun _ ↦ 1) (fun w wBar ↦ -a8 w wBar) (fun w wBar ↦ -a8 w wBar) a8 a8 V
          (fun _ ↦ 0) (fun _ ↦ 0)
          (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0))
        omega omegaBar APhi AZ p ∧
      (1 / ((1 : ℂ) * 1)) * ((-Complex.I) * 1 * 1 + 1) ≠ 0 ∧
      multiJetPartialU
        (gaugedCurvedGLLagrangian 1 1 1 1 1 lam (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
          (fun _ ↦ 1) (fun w wBar ↦ -a8 w wBar) (fun w wBar ↦ -a8 w wBar) a8 a8 Vbad
          (fun _ ↦ 0) (fun _ ↦ 0)
          (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0))
        p (fieldTuple4 omega omegaBar APhi AZ p)
        (fieldPhiTuple4 omega omegaBar APhi AZ p)
        (fieldZTuple4 omega omegaBar APhi AZ p) 0 ≠ 0 := by
  intro omega omegaBar APhi AZ a8 V Vbad
  have hconj : ∀ q, omegaBar q = star (omega q) := fun q ↦ by simp [omega, omegaBar]
  have hp_c : ∀ (k : ℂ) (q : ℝ × ℝ), partialPhi (fun _ : ℝ × ℝ ↦ k) q = 0 := fun k q ↦ by
    rw [partialPhi_def]; exact deriv_const q.1 k
  have hz_c : ∀ (k : ℂ) (q : ℝ × ℝ), partialZ (fun _ : ℝ × ℝ ↦ k) q = 0 := fun k q ↦ by
    rw [partialZ_def]; exact deriv_const q.2 k
  have hbps : IsCurvedGLBogomolny 1 1 1 1 0 (fun _ ↦ 1) a8 omega omegaBar APhi AZ p := by
    rw [isCurvedGLBogomolny_def, hp_c, hz_c, hp_c, hz_c, hp_c, hz_c]
    dsimp only [a8, omega, omegaBar, APhi, AZ]
    refine ⟨by ring, by ring, by ring⟩
  have ha8O : HasDerivAt (fun w ↦ a8 w (omegaBar p)) 1 (omega p) := hasDerivAt_id _
  have ha8OB : HasDerivAt (fun w ↦ a8 (omega p) w) 0 (omegaBar p) := hasDerivAt_const _ _
  have hVO : HasDerivAt (fun w ↦ V w (omegaBar p)) (-omega p) (omega p) := by
    dsimp only [V]
    convert (((hasDerivAt_pow 2 (omega p)).neg).div_const 2) using 1; ring
  have hVOB : HasDerivAt (fun w ↦ V (omega p) w) 0 (omegaBar p) := hasDerivAt_const _ _
  have hcsnc : IsStrongNecessaryGL10
      (gaugedCurvedGLLagrangian 1 1 1 1 1 lam (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
        (fun _ ↦ 1) (fun w wBar ↦ -a8 w wBar) (fun w wBar ↦ -a8 w wBar) a8 a8 V
        (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0))
      omega omegaBar APhi AZ p :=
    isStrongNecessaryGL10_of_curvedGLBogomolny one_ne_zero one_ne_zero one_ne_zero
      (a4 := fun _ ↦ (1 : ℂ)) one_ne_zero ha8O ha8OB hVO hVOB
      (by dsimp only [a8, omega]; ring) (by ring) hbps
  have hne1 : (1 / ((1 : ℂ) * 1)) * ((-Complex.I) * 1 * 1 + 1) ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    simp at him
  have hVbad : HasDerivAt (fun w ↦ Vbad w (omegaBar p)) (-1) (omega p) :=
    (hasDerivAt_id (omega p)).neg
  have hbad : multiJetPartialU
      (gaugedCurvedGLLagrangian 1 1 1 1 1 lam (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
        (fun _ ↦ 1) (fun w wBar ↦ -a8 w wBar) (fun w wBar ↦ -a8 w wBar) a8 a8 Vbad
        (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0))
      p (fieldTuple4 omega omegaBar APhi AZ p)
      (fieldPhiTuple4 omega omegaBar APhi AZ p)
      (fieldZTuple4 omega omegaBar APhi AZ p) 0 = -1 + Complex.I := by
    rw [multiJetPartialU_gaugedCurvedGLLagrangian_zero one_ne_zero one_ne_zero
      (by simpa only [fieldTuple4_zero] using ha8O.fun_neg)
      (by simpa only [fieldTuple4_zero] using ha8O.fun_neg)
      (by simpa only [fieldTuple4_zero] using ha8O)
      (by simpa only [fieldTuple4_zero] using ha8O)
      (by simpa only [fieldTuple4_zero] using hVbad)
      (hasDerivAt_const _ _) (hasDerivAt_const _ _)
      (hasDerivAt_const _ _) (hasDerivAt_const _ _)
      (hasDerivAt_const _ _) (hasDerivAt_const _ _)]
    simp only [fieldTuple4_zero, fieldTuple4_one, fieldTuple4_two, fieldTuple4_three,
      fieldPhiTuple4_zero, fieldPhiTuple4_one, fieldPhiTuple4_three,
      fieldZTuple4_zero, fieldZTuple4_one, fieldZTuple4_two]
    rw [hp_c, hz_c, hp_c, hz_c, hp_c, hz_c]
    dsimp only [a8, omega, omegaBar, APhi, AZ]
    simp only [glCovDerivPhi_apply, glCovDerivZ_apply, glCovDerivBarPhi_apply,
      glCovDerivBarZ_apply]
    ring
  have hbad_ne : -1 + Complex.I ≠ 0 := by
    intro h; have him := congrArg Complex.im h; simp at him
  exact ⟨hconj, hbps, hcsnc, hne1, hbad ▸ hbad_ne⟩

/-- Errata counterexample 4 (`main11Q3Done41.tex` lines 474–558): compiling discrepancies in the
printed Section 5 jet partial derivative equations:
1. `\label{gorneI_1}` (L474–476): prints extra `c` in `(2cm)` denominators on `a_{5..8, ω}`
   and reverses the curl sign `+ R₁' ω* (A_{z,φ} - A_{φ,z})` (L482).
2. `\label{gorneI_2}` (L493–497, L504): prints `-ih ω*_{,z} - e A_z ω* / c` instead of
   `-ih ω_{,z} - e A_z ω / c` in `a_{6,ω*}` (plus extra `c` in `2cm` across `a_{5..8, ω*}`)
   and reverses the curl sign `+ R₁' ω (A_{z,φ} - A_{φ,z})`.
3. `\label{gorneI_3}` (L513): prints `-ih ω*_{,φ}` instead of `-ih ω_{,φ}` in the `a₁` term.
4. `\label{gorneI_4}` (L520): prints `-ih ω*_{,z} - e A_z ω* / c` in `a₂` and
   `ih ω*_{,φ}` instead of `-ih ω_{,φ}` in `a₃`.
5. `\label{dolneI_4}` (L553): prints `+ R_{3,ω}` instead of `+ R_{3,ω*}`.
6. `\label{dolneI_A1}` (L558): prints `-2c₁(A_{z,φ} - A_{φ,z}) - R₁` instead of `+ R₁`. -/
theorem curvedGLJetPartials_paper_typos_counterexample (q : ℝ × ℝ) :
    let L_a8 : (ℝ × ℝ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → ℂ :=
      gaugedCurvedGLLagrangian 1 1 2 1 0 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun w _ ↦ w) (fun _ _ ↦ 0)
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
    let L_R1 : (ℝ × ℝ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → ℂ :=
      gaugedCurvedGLLagrangian 1 1 1 1 0 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        id (fun _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
    let L_a6 : (ℝ × ℝ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → ℂ :=
      gaugedCurvedGLLagrangian 1 1 2 1 0 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ _ ↦ 0) (fun _ wBar ↦ wBar) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
    let L_a1 : (ℝ × ℝ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → ℂ :=
      gaugedCurvedGLLagrangian 1 1 1 1 0 0 (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
    let L_a2 : (ℝ × ℝ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → ℂ :=
      gaugedCurvedGLLagrangian 1 1 1 1 0 0 (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
    let L_a3 : (ℝ × ℝ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → ℂ :=
      gaugedCurvedGLLagrangian 1 1 1 1 0 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0)
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
    let L_R3 : (ℝ × ℝ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → ℂ :=
      gaugedCurvedGLLagrangian 1 1 1 1 0 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 1)
    let L_A1 : (ℝ × ℝ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → (Fin 4 → ℂ) → ℂ :=
      gaugedCurvedGLLagrangian 1 1 1 1 1 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (fun _ ↦ 2) (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
    multiJetPartialU L_a8 q 0 0 ![0, -Complex.I, 0, 0] 0 = (1 / 2 : ℂ) ∧
      (1 / (2 * 2 * 1 : ℂ)) ≠ (1 / 2 : ℂ) ∧
      multiJetPartialU L_R1 q ![0, 1, 0, 0] ![0, 0, 0, 1] 0 0 = (-1 : ℂ) ∧
      multiJetPartialU L_R1 q ![1, 0, 0, 0] ![0, 0, 0, 1] 0 1 = (-1 : ℂ) ∧
      multiJetPartialU L_a6 q 0 0 ![Complex.I, 0, 0, 0] 1 = (1 / 2 : ℂ) ∧
      multiJetPartialU L_a1 q ![0, 1, 0, 0] ![Complex.I, 0, 0, 0] 0 2 = (-1 / 2 : ℂ) ∧
      multiJetPartialU L_a2 q ![0, 1, 0, 0] 0 ![Complex.I, 0, 0, 0] 3 = (-1 / 2 : ℂ) ∧
      multiJetPartialU L_a3 q ![0, 1, 0, 0] ![Complex.I, 0, 0, 0] 0 3 = (-1 / 2 : ℂ) ∧
      multiJetPartialZ L_R3 q 0 0 0 1 = (1 : ℂ) ∧
      (-2 * (1 : ℂ) * (-1) - 2 = 0 ∧
        multiJetPartialZ L_A1 q 0 ![0, 0, 0, 0] ![0, 0, 1, 0] 2 = (4 : ℂ)) := by
  intro L_a8 L_R1 L_a6 L_a1 L_a2 L_a3 L_R3 L_A1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [L_a8]
    rw [multiJetPartialU_gaugedCurvedGLLagrangian_zero (by norm_num) one_ne_zero
      (hasDerivAt_const _ _) (hasDerivAt_const _ _) (hasDerivAt_const _ _) (hasDerivAt_id _)
      (hasDerivAt_const _ _) (hasDerivAt_const _ _) (hasDerivAt_const _ _)
      (hasDerivAt_const _ _) (hasDerivAt_const _ _) (hasDerivAt_const _ _)
      (hasDerivAt_const _ _)]
    simp [glCovDerivBarZ_apply]
  · norm_num
  · dsimp only [L_R1]
    rw [multiJetPartialU_gaugedCurvedGLLagrangian_zero one_ne_zero one_ne_zero
      (hasDerivAt_const _ _) (hasDerivAt_const _ _) (hasDerivAt_const _ _)
      (hasDerivAt_const _ _) (hasDerivAt_const _ _) (hasDerivAt_id _) (hasDerivAt_const _ _)
      (hasDerivAt_const _ _) (hasDerivAt_const _ _) (hasDerivAt_const _ _)
      (hasDerivAt_const _ _)]
    simp
  · dsimp only [L_R1]
    rw [multiJetPartialU_gaugedCurvedGLLagrangian_one one_ne_zero one_ne_zero
      (hasDerivAt_const _ _) (hasDerivAt_const _ _) (hasDerivAt_const _ _)
      (hasDerivAt_const _ _) (hasDerivAt_const _ _) (hasDerivAt_id _) (hasDerivAt_const _ _)
      (hasDerivAt_const _ _) (hasDerivAt_const _ _) (hasDerivAt_const _ _)
      (hasDerivAt_const _ _)]
    simp
  · dsimp only [L_a6]
    rw [multiJetPartialU_gaugedCurvedGLLagrangian_one (by norm_num) one_ne_zero
      (hasDerivAt_const _ _) (hasDerivAt_id _) (hasDerivAt_const _ _)
      (hasDerivAt_const _ _) (hasDerivAt_const _ _) (hasDerivAt_const _ _)
      (hasDerivAt_const _ _) (hasDerivAt_const _ _) (hasDerivAt_const _ _)
      (hasDerivAt_const _ _) (hasDerivAt_const _ _)]
    simp [glCovDerivZ_apply]
  · dsimp only [L_a1]
    rw [multiJetPartialU_gaugedCurvedGLLagrangian_two one_ne_zero one_ne_zero]
    simp [glCovDerivPhi_apply]
    norm_num
  · dsimp only [L_a2]
    rw [multiJetPartialU_gaugedCurvedGLLagrangian_three one_ne_zero one_ne_zero]
    simp [glCovDerivZ_apply]
    norm_num
  · dsimp only [L_a3]
    rw [multiJetPartialU_gaugedCurvedGLLagrangian_three one_ne_zero one_ne_zero]
    simp [glCovDerivPhi_apply]
    norm_num
  · dsimp only [L_R3]
    rw [multiJetPartialZ_gaugedCurvedGLLagrangian_one one_ne_zero]
    simp
  · refine ⟨by norm_num, ?_⟩
    dsimp only [L_A1]
    rw [multiJetPartialZ_gaugedCurvedGLLagrangian_two]
    norm_num

/-- Sharp compatibility theorem (`main11Q3Done41.tex` line 571 vs. lines 527–554 & 576–579):
under `a₁ = a₂ = a₃ = a₄`, `a₅ = a₆ = -a₈`, `a₇ = a₈`, constant `R₁ ≡ c_{R₁}`, constant
divergent-invariant partials `(c2O, c2OB, c3O, c3OB)`, and the potential PDEs, a solution of
`IsCurvedGLBogomolny` satisfies all 10 Strong Necessary Conditions `IsStrongNecessaryGL10` if and
only if all four divergent-invariant constants vanish (`c2O = c2OB = c3O = c3OB = 0`). -/
theorem isStrongNecessaryGL10_constDiv_iff_of_curvedGLBogomolny
    {h e c m c1 lam cR1 c2O c2OB c3O c3OB : ℂ} (hh : h ≠ 0) (hc : c ≠ 0) (hm : m ≠ 0)
    {a4 : ℝ × ℝ → ℂ} {a8 V : ℂ → ℂ → ℂ}
    {a8Omega a8OmegaBar VOmega VOmegaBar : ℂ}
    {omega omegaBar APhi AZ : ℝ × ℝ → ℂ} {q : ℝ × ℝ} (ha4 : a4 q ≠ 0)
    (ha8O : HasDerivAt (fun w ↦ a8 w (omegaBar q)) a8Omega (omega q))
    (ha8OB : HasDerivAt (fun w ↦ a8 (omega q) w) a8OmegaBar (omegaBar q))
    (hVO : HasDerivAt (fun w ↦ V w (omegaBar q)) VOmega (omega q))
    (hVOB : HasDerivAt (fun w ↦ V (omega q) w) VOmegaBar (omegaBar q))
    (hVO_eq : VOmega + a8 (omega q) (omegaBar q) * a8Omega / (a4 q * m) = 0)
    (hVOB_eq : VOmegaBar + a8 (omega q) (omegaBar q) * a8OmegaBar / (a4 q * m) = 0)
    (hbps : IsCurvedGLBogomolny h e c c1 cR1 a4 a8 omega omegaBar APhi AZ q) :
    IsStrongNecessaryGL10
        (gaugedCurvedGLLagrangian h e c m c1 lam a4 a4 a4 a4
          (fun w wBar ↦ -a8 w wBar) (fun w wBar ↦ -a8 w wBar) a8 a8 V
          (fun _ ↦ cR1) (fun _ ↦ 0)
          (fun _ _ ↦ c2O) (fun _ _ ↦ c2OB) (fun _ _ ↦ c3O) (fun _ _ ↦ c3OB))
        omega omegaBar APhi AZ q ↔
      c2O = 0 ∧ c2OB = 0 ∧ c3O = 0 ∧ c3OB = 0 := by
  refine ⟨?_, ?_⟩
  · intro hcsnc
    rcases (isStrongNecessaryGL10_def _ omega omegaBar APhi AZ q).mp hcsnc with
      ⟨_, _, _, _, hPhi0, hZ0, hPhi1, hZ1, _, _⟩
    rcases (isCurvedGLBogomolny_def h e c c1 cR1 a4 a8 omega omegaBar APhi AZ q).mp hbps with
      ⟨hbps1, hbps2, _⟩
    have hD := covDerivSum_eq_of_bps1 hh hc ha4 hbps1
    have hDB := covDerivBarSum_eq_of_bps2 hh hc ha4 hbps2
    have h2m : 2 * m ≠ 0 := mul_ne_zero two_ne_zero hm
    have hc2O : c2O = 0 := by
      rw [multiJetPartialPhi_gaugedCurvedGLLagrangian_zero hm] at hPhi0
      simp only [fieldTuple4_zero, fieldTuple4_one, fieldTuple4_two, fieldTuple4_three,
        fieldPhiTuple4_one, fieldZTuple4_one] at hPhi0
      have hsplit :
          -(Complex.I * a4 q * h *
              glCovDerivBarPhi h e c (omegaBar q) (partialPhi omegaBar q) (APhi q)) / (2 * m) -
            Complex.I * a4 q * h *
              glCovDerivBarZ h e c (omegaBar q) (partialZ omegaBar q) (AZ q) / (2 * m) -
            Complex.I * (-a8 (omega q) (omegaBar q)) * h / (2 * m) +
            lam * 0 * (Complex.I * partialZ omegaBar q + AZ q * omegaBar q) + c2O =
          -(Complex.I * a4 q * h *
              (glCovDerivBarPhi h e c (omegaBar q) (partialPhi omegaBar q) (APhi q) +
                glCovDerivBarZ h e c (omegaBar q) (partialZ omegaBar q) (AZ q))) / (2 * m) +
            Complex.I * a8 (omega q) (omegaBar q) * h / (2 * m) + c2O := by
        ring
      rw [hsplit, hDB] at hPhi0
      have hzero :
          -(Complex.I * a4 q * h * (a8 (omega q) (omegaBar q) / a4 q)) / (2 * m) +
            Complex.I * a8 (omega q) (omegaBar q) * h / (2 * m) = 0 := by
        field_simp; ring
      rwa [hzero, zero_add] at hPhi0
    have hc3O : c3O = 0 := by
      rw [multiJetPartialZ_gaugedCurvedGLLagrangian_zero hm] at hZ0
      simp only [fieldTuple4_zero, fieldTuple4_one, fieldTuple4_two, fieldTuple4_three,
        fieldPhiTuple4_one, fieldZTuple4_one] at hZ0
      have hsplit :
          -(Complex.I * a4 q * h *
              glCovDerivBarZ h e c (omegaBar q) (partialZ omegaBar q) (AZ q)) / (2 * m) -
            Complex.I * a4 q * h *
              glCovDerivBarPhi h e c (omegaBar q) (partialPhi omegaBar q) (APhi q) / (2 * m) -
            Complex.I * (-a8 (omega q) (omegaBar q)) * h / (2 * m) +
            lam * 0 * (-(Complex.I * partialPhi omegaBar q) - APhi q * omegaBar q) + c3O =
          -(Complex.I * a4 q * h *
              (glCovDerivBarPhi h e c (omegaBar q) (partialPhi omegaBar q) (APhi q) +
                glCovDerivBarZ h e c (omegaBar q) (partialZ omegaBar q) (AZ q))) / (2 * m) +
            Complex.I * a8 (omega q) (omegaBar q) * h / (2 * m) + c3O := by
        ring
      rw [hsplit, hDB] at hZ0
      have hzero :
          -(Complex.I * a4 q * h * (a8 (omega q) (omegaBar q) / a4 q)) / (2 * m) +
            Complex.I * a8 (omega q) (omegaBar q) * h / (2 * m) = 0 := by
        field_simp; ring
      rwa [hzero, zero_add] at hZ0
    have hc2OB : c2OB = 0 := by
      rw [multiJetPartialPhi_gaugedCurvedGLLagrangian_one hm] at hPhi1
      simp only [fieldTuple4_zero, fieldTuple4_one, fieldTuple4_two, fieldTuple4_three,
        fieldPhiTuple4_zero, fieldZTuple4_zero] at hPhi1
      have hsplit :
          Complex.I * a4 q * h *
              glCovDerivPhi h e c (omega q) (partialPhi omega q) (APhi q) / (2 * m) +
            Complex.I * a4 q * h *
              glCovDerivZ h e c (omega q) (partialZ omega q) (AZ q) / (2 * m) +
            Complex.I * a8 (omega q) (omegaBar q) * h / (2 * m) +
            lam * 0 * (-(Complex.I * partialZ omega q) + AZ q * omega q) + c2OB =
          Complex.I * a4 q * h *
              (glCovDerivPhi h e c (omega q) (partialPhi omega q) (APhi q) +
                glCovDerivZ h e c (omega q) (partialZ omega q) (AZ q)) / (2 * m) +
            Complex.I * a8 (omega q) (omegaBar q) * h / (2 * m) + c2OB := by
        ring
      rw [hsplit, hD] at hPhi1
      have hzero :
          Complex.I * a4 q * h * (-a8 (omega q) (omegaBar q) / a4 q) / (2 * m) +
            Complex.I * a8 (omega q) (omegaBar q) * h / (2 * m) = 0 := by
        field_simp; ring
      rwa [hzero, zero_add] at hPhi1
    have hc3OB : c3OB = 0 := by
      rw [multiJetPartialZ_gaugedCurvedGLLagrangian_one hm] at hZ1
      simp only [fieldTuple4_zero, fieldTuple4_one, fieldTuple4_two, fieldTuple4_three,
        fieldPhiTuple4_zero, fieldZTuple4_zero] at hZ1
      have hsplit :
          Complex.I * a4 q * h *
              glCovDerivZ h e c (omega q) (partialZ omega q) (AZ q) / (2 * m) +
            Complex.I * a4 q * h *
              glCovDerivPhi h e c (omega q) (partialPhi omega q) (APhi q) / (2 * m) +
            Complex.I * a8 (omega q) (omegaBar q) * h / (2 * m) +
            lam * 0 * (Complex.I * partialPhi omega q - APhi q * omega q) + c3OB =
          Complex.I * a4 q * h *
              (glCovDerivPhi h e c (omega q) (partialPhi omega q) (APhi q) +
                glCovDerivZ h e c (omega q) (partialZ omega q) (AZ q)) / (2 * m) +
            Complex.I * a8 (omega q) (omegaBar q) * h / (2 * m) + c3OB := by
        ring
      rw [hsplit, hD] at hZ1
      have hzero :
          Complex.I * a4 q * h * (-a8 (omega q) (omegaBar q) / a4 q) / (2 * m) +
            Complex.I * a8 (omega q) (omegaBar q) * h / (2 * m) = 0 := by
        field_simp; ring
      rwa [hzero, zero_add] at hZ1
    exact ⟨hc2O, hc2OB, hc3O, hc3OB⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact isStrongNecessaryGL10_of_curvedGLBogomolny hh hc hm ha4 ha8O ha8OB hVO hVOB
      hVO_eq hVOB_eq hbps

/-- Errata counterexample 5 (`main11Q3Done41.tex` line 571 vs. lines 527–554 & 576–579):
on the conjugate constant Bogomolny solution `(ω ≡ 1, ω* ≡ 1, A_φ ≡ 0, A_z ≡ 0)` (`a₈ = 0`,
`V ≡ c₂`, `R₁ ≡ 0`), constant divergent partials `(c2O, c2OB, c3O, c3OB)` yield
`∂L̃/∂ω_{,φ} = c2O`, `∂L̃/∂ω_{,z} = c3O`, `∂L̃/∂ω*_{,φ} = c2OB`, and `∂L̃/∂ω*_{,z} = c3OB`.
Hence `IsStrongNecessaryGL10` fails whenever any of `(c2O, c2OB, c3O, c3OB)` is nonzero. -/
theorem curvedGLDivergentConstants_nonzero_counterexample
    (lam c2 c2O c2OB c3O c3OB : ℂ) (p : ℝ × ℝ) :
    let L := gaugedCurvedGLLagrangian 1 1 1 1 1 lam (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
      (fun _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (fun _ _ ↦ c2) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ _ ↦ c2O) (fun _ _ ↦ c2OB) (fun _ _ ↦ c3O) (fun _ _ ↦ c3OB)
    let omega : ℝ × ℝ → ℂ := fun _ ↦ 1
    let omegaBar : ℝ × ℝ → ℂ := fun _ ↦ 1
    let APhi : ℝ × ℝ → ℂ := fun _ ↦ 0
    let AZ : ℝ × ℝ → ℂ := fun _ ↦ 0
    (∀ q, omegaBar q = star (omega q)) ∧
      IsCurvedGLBogomolny 1 1 1 1 0 (fun _ ↦ 1) (fun _ _ ↦ 0) omega omegaBar APhi AZ p ∧
      multiJetPartialPhi L p (fieldTuple4 omega omegaBar APhi AZ p)
        (fieldPhiTuple4 omega omegaBar APhi AZ p)
        (fieldZTuple4 omega omegaBar APhi AZ p) 0 = c2O ∧
      multiJetPartialZ L p (fieldTuple4 omega omegaBar APhi AZ p)
        (fieldPhiTuple4 omega omegaBar APhi AZ p)
        (fieldZTuple4 omega omegaBar APhi AZ p) 0 = c3O ∧
      multiJetPartialPhi L p (fieldTuple4 omega omegaBar APhi AZ p)
        (fieldPhiTuple4 omega omegaBar APhi AZ p)
        (fieldZTuple4 omega omegaBar APhi AZ p) 1 = c2OB ∧
      multiJetPartialZ L p (fieldTuple4 omega omegaBar APhi AZ p)
        (fieldPhiTuple4 omega omegaBar APhi AZ p)
        (fieldZTuple4 omega omegaBar APhi AZ p) 1 = c3OB ∧
      ((c2O ≠ 0 ∨ c2OB ≠ 0 ∨ c3O ≠ 0 ∨ c3OB ≠ 0) →
        ¬ IsStrongNecessaryGL10 L omega omegaBar APhi AZ p) := by
  intro L omega omegaBar APhi AZ
  have hconj : ∀ q, omegaBar q = star (omega q) := fun q ↦ by simp [omega, omegaBar]
  have hp_c : ∀ (k : ℂ) (q : ℝ × ℝ), partialPhi (fun _ : ℝ × ℝ ↦ k) q = 0 := fun k q ↦ by
    rw [partialPhi_def]; exact deriv_const q.1 k
  have hz_c : ∀ (k : ℂ) (q : ℝ × ℝ), partialZ (fun _ : ℝ × ℝ ↦ k) q = 0 := fun k q ↦ by
    rw [partialZ_def]; exact deriv_const q.2 k
  have hbps : IsCurvedGLBogomolny 1 1 1 1 0 (fun _ ↦ 1) (fun _ _ ↦ 0) omega omegaBar APhi AZ p := by
    rw [isCurvedGLBogomolny_def]
    dsimp only [omega, omegaBar, APhi, AZ]
    simp only [hp_c, hz_c]
    refine ⟨by ring, by ring, by ring⟩
  have hL_eq : L =
      gaugedCurvedGLLagrangian 1 1 1 1 1 lam (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1)
        (fun _ ↦ 1) (fun w wBar ↦ -(fun _ _ : ℂ ↦ (0 : ℂ)) w wBar)
        (fun w wBar ↦ -(fun _ _ : ℂ ↦ (0 : ℂ)) w wBar) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (fun _ _ ↦ c2) (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ _ ↦ c2O) (fun _ _ ↦ c2OB) (fun _ _ ↦ c3O) (fun _ _ ↦ c3OB) := by
    ext q u uPhi uZ
    simp only [L, gaugedCurvedGLLagrangian_def, curvedGLLagrangian_def, neg_zero]
  refine ⟨hconj, hbps, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [L]
    rw [multiJetPartialPhi_gaugedCurvedGLLagrangian_zero one_ne_zero]
    simp only [fieldTuple4_one, fieldTuple4_two, fieldTuple4_three,
      fieldPhiTuple4_one, fieldZTuple4_one]
    dsimp only [omegaBar, APhi, AZ]
    rw [hp_c, hz_c]
    simp [glCovDerivBarPhi_apply, glCovDerivBarZ_apply]
  · dsimp only [L]
    rw [multiJetPartialZ_gaugedCurvedGLLagrangian_zero one_ne_zero]
    simp only [fieldTuple4_one, fieldTuple4_two, fieldTuple4_three,
      fieldPhiTuple4_one, fieldZTuple4_one]
    dsimp only [omegaBar, APhi, AZ]
    rw [hp_c, hz_c]
    simp [glCovDerivBarPhi_apply, glCovDerivBarZ_apply]
  · dsimp only [L]
    rw [multiJetPartialPhi_gaugedCurvedGLLagrangian_one one_ne_zero]
    simp only [fieldTuple4_zero, fieldTuple4_two, fieldTuple4_three,
      fieldPhiTuple4_zero, fieldZTuple4_zero]
    dsimp only [omega, APhi, AZ]
    rw [hp_c, hz_c]
    simp [glCovDerivPhi_apply, glCovDerivZ_apply]
  · dsimp only [L]
    rw [multiJetPartialZ_gaugedCurvedGLLagrangian_one one_ne_zero]
    simp only [fieldTuple4_zero, fieldTuple4_two, fieldTuple4_three,
      fieldPhiTuple4_zero, fieldZTuple4_zero]
    dsimp only [omega, APhi, AZ]
    rw [hp_c, hz_c]
    simp [glCovDerivPhi_apply, glCovDerivZ_apply]
  · intro hne hcsnc
    rw [hL_eq, isStrongNecessaryGL10_constDiv_iff_of_curvedGLBogomolny one_ne_zero one_ne_zero
      one_ne_zero one_ne_zero (hasDerivAt_const _ _) (hasDerivAt_const _ _)
      (hasDerivAt_const _ _) (hasDerivAt_const _ _) (by ring) (by ring) hbps] at hcsnc
    rcases hcsnc with ⟨rfl, rfl, rfl, rfl⟩
    simp at hne

end Papers.arxiv_2308_09172

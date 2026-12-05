module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Şengül Kuru, Javier Negro, and Sergio Salamanca, "Quantum, classical symmetries and action-angle
variables by factorization of superintegrable systems", arXiv:2305.10147 (v1),
https://arxiv.org/abs/2305.10147 (DOI: 10.1140/epjp/s13360-023-04524-x). Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2305_10147.ClassicalAngular
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Classical Radial Symmetries, Ladder Functions, and Fradkin–Demkov Tensor of the HO

This module formalizes the classical radial factorization, shift and ladder functions, complex
symmetry functions, real polynomial symmetries, and Fradkin–Demkov tensor representation for the
three-dimensional isotropic harmonic oscillator Hamiltonian
`H = p_r² + (ω² / 4) r² + L² / r²` on `Papers.arxiv_2305_10147.PhaseSpace`.

## Main declarations

* `Papers.arxiv_2305_10147.clHoPotential`, `Papers.arxiv_2305_10147.clHoH`,
  `Papers.arxiv_2305_10147.clHoHReduced`,
  `Papers.arxiv_2305_10147.hasFDerivAt_clHoH`,
  `Papers.arxiv_2305_10147.hasDerivAt_clHoHReduced_l`: classical HO potential, Hamiltonian,
  reduced radial Hamiltonian, and derivatives.
* `Papers.arxiv_2305_10147.clHoA`, `Papers.arxiv_2305_10147.clHoB`,
  `Papers.arxiv_2305_10147.clHoA_mul_neg`,
  `Papers.arxiv_2305_10147.clHoB_mul_neg`, `Papers.arxiv_2305_10147.clHoA_normSq`,
  `Papers.arxiv_2305_10147.clHoB_normSq`: basic radial factorization functions `a_ℓ^±`, `b_ℓ^±`
  and their factorization and modulus identities.
* `Papers.arxiv_2305_10147.clHoShiftParam`, `Papers.arxiv_2305_10147.clHoShift`,
  `Papers.arxiv_2305_10147.clHoLadderParam`, `Papers.arxiv_2305_10147.clHoLadder`: radial shift
  `Σ_{r,ℓ}^±` and ladder `Λ_{ℓ,r}^±` functions with explicit formulas, squared moduli, Fréchet
  derivatives, and Poisson brackets with `H`, `L²`, and `L_z`.
* `Papers.arxiv_2305_10147.clHoSymParam`, `Papers.arxiv_2305_10147.pbRC_clHoH_clHoSymParam`,
  `Papers.arxiv_2305_10147.pbRC_sqrt_clLSq_clHoSymParam`, `Papers.arxiv_2305_10147.clHoSym`,
  `Papers.arxiv_2305_10147.pbRC_clHoH_clHoSym`,
  `Papers.arxiv_2305_10147.pbRC_sqrt_clLSq_clHoSym`,
  `Papers.arxiv_2305_10147.pbRC_clLz_clHoSym`,
  `Papers.arxiv_2305_10147.clHoSym_conj`, `Papers.arxiv_2305_10147.clHoSym_mul_neg`,
  `Papers.arxiv_2305_10147.clHoSym_normSq`: fixed-`ℓ` and dynamical complex symmetries
  `S_{r,θ}^± = Σ_r^± (λ_θ^±)²`, their Poisson brackets, conjugation, modulus, and differentiability.
* `Papers.arxiv_2305_10147.clHoSymS`, `Papers.arxiv_2305_10147.clHoSymA`,
  `Papers.arxiv_2305_10147.fradkinDemkov`,
  `Papers.arxiv_2305_10147.clHoSymS_eq_spherical`,
  `Papers.arxiv_2305_10147.clHoSymS_eq_fradkinDemkov`,
  `Papers.arxiv_2305_10147.clHoSymA_eq_spherical`,
  `Papers.arxiv_2305_10147.clHoSymA_eq_fradkinDemkov`,
  `Papers.arxiv_2305_10147.pb_clHoH_clHoSymS`, `Papers.arxiv_2305_10147.pb_clHoH_clHoSymA`: real
  polynomial symmetries, spherical and Fradkin–Demkov tensor expressions, and conservation laws.
* `Papers.arxiv_2305_10147.not_clHoSymA_eq_compiled_line991`,
  `Papers.arxiv_2305_10147.not_clHoSymA_eq_neg_line991`,
  `Papers.arxiv_2305_10147.not_clHoShift_eq_line1304`,
  `Papers.arxiv_2305_10147.not_clHoShift_eq_line1305`,
  `Papers.arxiv_2305_10147.not_clHoLadder_eq_line1345`,
  `Papers.arxiv_2305_10147.not_clHoLadder_eq_line1346`,
  `clHo_witness`: source discrepancy counterexamples and non-vacuity witness.

## Source correspondence

Formalizes Section 5.2 and the radial HO
explicit formulas of Section 6.2 of `KC_HO_17may23.tex`
(`arXiv:2305.10147v1`).

## Formalization Notes

* In the displayed spherical expression for `A_{r,θ}` (lines 991–992 of `KC_HO_17may23.tex`), a
  TeX `%` comment drops `r \cos 2\theta +`, and even with that term restored the printed expression
  has the opposite overall sign compared to `(S^+ - S^-) / (2 i √L²)` and the Fradkin–Demkov form
  `2 (L_x Q_{yz} - L_y Q_{zx})` in `\label{simho}`. Witnessed by
  `not_clHoSymA_eq_compiled_line991` and `not_clHoSymA_eq_neg_line991`; the exact formula is proved
  in `clHoSymA_eq_spherical`.
* In Section 6.2 (lines 1304–1305 of `KC_HO_17may23.tex`), the product factor order is written as
  `a_ℓ^± b_ℓ^∓` instead of `b_ℓ^± a_ℓ^±` (witnessed by `not_clHoShift_eq_line1304`), and the
  explicit formula for `Σ_r^±` omits `1 / r` in `∓ 2 i √L² p_r / r` (witnessed by
  `not_clHoShift_eq_line1305`; exact form in `clHoShift_eq_explicit`).
* In Section 6.2 (lines 1345–1346 of `KC_HO_17may23.tex`), the product factor order is written as
  `a^± b^±` instead of `a^± b^∓` (witnessed by `not_clHoLadder_eq_line1345`), and the explicit
  formula for `Λ_r^±` writes `∓ i (ω / 2) p_r` in place of `± i ω r p_r` (witnessed by
  `not_clHoLadder_eq_line1346`; exact form in `clHoLadder_eq_explicit`).
-/

public section

namespace Papers.arxiv_2305_10147

open scoped Real

/-! ### Classical HO Hamiltonian and Basic Factorization Functions -/

/-- The classical three-dimensional harmonic oscillator potential `V(r) = (ω² / 4) r²`. -/
noncomputable def clHoPotential (ω : ℝ) (r : ℝ) : ℝ := ω ^ 2 / 4 * r ^ 2

/-- The classical three-dimensional harmonic oscillator Hamiltonian
`H = p_r² + (ω² / 4) r² + L² / r²`. -/
noncomputable def clHoH (ω : ℝ) (x : PhaseSpace) : ℝ := clCentralH (clHoPotential ω) x

/-- The reduced radial harmonic oscillator Hamiltonian `H_{r,ℓ} = p_r² + (ω² / 4) r² + ℓ² / r²`. -/
noncomputable def clHoHReduced (ω l : ℝ) (x : PhaseSpace) : ℝ :=
  clCentralHReduced (clHoPotential ω) l x

/-- Basic radial factorization function `a_ℓ^s = -i s p_r + (ℓ / r + (ω / 2) r)` (for `s = ±1`). -/
noncomputable def clHoA (ω s l : ℝ) (x : PhaseSpace) : ℂ :=
  -Complex.I * ((s * coordPr x : ℝ) : ℂ) + ((l / coordR x + ω / 2 * coordR x : ℝ) : ℂ)

/-- Basic radial factorization function `b_ℓ^s = -i s p_r + (ℓ / r - (ω / 2) r)` (for `s = ±1`). -/
noncomputable def clHoB (ω s l : ℝ) (x : PhaseSpace) : ℂ :=
  -Complex.I * ((s * coordPr x : ℝ) : ℂ) + ((l / coordR x - ω / 2 * coordR x : ℝ) : ℂ)

theorem clHoPotential_def (ω r : ℝ) : clHoPotential ω r = ω ^ 2 / 4 * r ^ 2 := (rfl)
theorem clHoH_def (ω : ℝ) (x : PhaseSpace) : clHoH ω x = clCentralH (clHoPotential ω) x := (rfl)
theorem clHoHReduced_def (ω l : ℝ) (x : PhaseSpace) :
    clHoHReduced ω l x = clCentralHReduced (clHoPotential ω) l x := (rfl)
theorem clHoA_def (ω s l : ℝ) (x : PhaseSpace) :
    clHoA ω s l x =
      -Complex.I * ((s * coordPr x : ℝ) : ℂ) + ((l / coordR x + ω / 2 * coordR x : ℝ) : ℂ) := (rfl)
theorem clHoB_def (ω s l : ℝ) (x : PhaseSpace) :
    clHoB ω s l x =
      -Complex.I * ((s * coordPr x : ℝ) : ℂ) + ((l / coordR x - ω / 2 * coordR x : ℝ) : ℂ) := (rfl)

@[simp] theorem clHoA_re (ω s l : ℝ) (x : PhaseSpace) :
    (clHoA ω s l x).re = l / coordR x + ω / 2 * coordR x := by
  rw [clHoA_def, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re]; ring

@[simp] theorem clHoA_im (ω s l : ℝ) (x : PhaseSpace) :
    (clHoA ω s l x).im = -(s * coordPr x) := by
  rw [clHoA_def, Complex.add_im, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_im]; ring

@[simp] theorem clHoB_re (ω s l : ℝ) (x : PhaseSpace) :
    (clHoB ω s l x).re = l / coordR x - ω / 2 * coordR x := by
  rw [clHoB_def, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re]; ring

@[simp] theorem clHoB_im (ω s l : ℝ) (x : PhaseSpace) :
    (clHoB ω s l x).im = -(s * coordPr x) := by
  rw [clHoB_def, Complex.add_im, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_im]; ring

/-- Derivative of the harmonic oscillator potential `V(r) = (ω² / 4) r²`: `V'(r) = (ω² / 2) r`. -/
theorem hasDerivAt_clHoPotential (ω r : ℝ) :
    HasDerivAt (clHoPotential ω) (ω ^ 2 / 2 * r) r := by
  have hfun : clHoPotential ω = fun t ↦ ω ^ 2 / 4 * t ^ 2 := funext (clHoPotential_def ω)
  rw [hfun]
  convert (hasDerivAt_pow 2 r).const_mul (ω ^ 2 / 4) using 1
  ring

/-- Fréchet derivative of `clHoH ω` in `gradCLM` form away from `r = 0` and `sin θ = 0`. -/
theorem hasFDerivAt_clHoH (ω : ℝ) {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) :
    HasFDerivAt (clHoH ω) (gradCLM (ω ^ 2 / 2 * coordR x - 2 * clLSq x / coordR x ^ 3)
      (-2 * coordPphi x ^ 2 * Real.cos (coordTheta x) /
        (coordR x ^ 2 * Real.sin (coordTheta x) ^ 3)) 0 (2 * coordPr x)
      (2 * coordPtheta x / coordR x ^ 2)
      (2 * coordPphi x / (coordR x ^ 2 * Real.sin (coordTheta x) ^ 2))) x :=
  hasFDerivAt_clCentralH (hasDerivAt_clHoPotential ω (coordR x)) hr hsin

/-- Parameter derivative of the reduced radial HO Hamiltonian `H_{r,ℓ}` with respect to `ℓ`:
`∂H_{r,ℓ}/∂ℓ = 2 ℓ / r²`. -/
theorem hasDerivAt_clHoHReduced_l (ω l : ℝ) (x : PhaseSpace) :
    HasDerivAt (fun l' ↦ clHoHReduced ω l' x) (2 * l / coordR x ^ 2) l :=
  hasDerivAt_clCentralHReduced_l (clHoPotential ω) l x

/-- First classical radial HO factorization: `a_ℓ^+ a_ℓ^- - ω ℓ = H_{r,ℓ}` for `r ≠ 0`. -/
theorem clHoA_mul_neg (ω l : ℝ) {x : PhaseSpace} (hr : coordR x ≠ 0) :
    clHoA ω 1 l x * clHoA ω (-1) l x - ((ω * l : ℝ) : ℂ) = (clHoHReduced ω l x : ℂ) := by
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.mul_re, clHoA_re, clHoA_im, Complex.ofReal_re,
      clHoHReduced_def, clCentralHReduced_def, clHoPotential_def]
    field_simp; ring
  · simp only [Complex.sub_im, Complex.mul_im, clHoA_re, clHoA_im, Complex.ofReal_im]; ring

/-- Second classical radial HO factorization: `b_ℓ^- b_ℓ^+ + ω ℓ = H_{r,ℓ}` for `r ≠ 0`. -/
theorem clHoB_mul_neg (ω l : ℝ) {x : PhaseSpace} (hr : coordR x ≠ 0) :
    clHoB ω (-1) l x * clHoB ω 1 l x + ((ω * l : ℝ) : ℂ) = (clHoHReduced ω l x : ℂ) := by
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, clHoB_re, clHoB_im, Complex.ofReal_re,
      clHoHReduced_def, clCentralHReduced_def, clHoPotential_def]
    field_simp; ring
  · simp only [Complex.add_im, Complex.mul_im, clHoB_re, clHoB_im, Complex.ofReal_im]; ring

/-- Squared modulus of `a_ℓ^s`: `|a_ℓ^s|² = H_{r,ℓ} + ω ℓ` for `r ≠ 0` and `s² = 1`. -/
theorem clHoA_normSq {ω s l : ℝ} {x : PhaseSpace} (hr : coordR x ≠ 0) (hs : s ^ 2 = 1) :
    (clHoA ω s l x).re ^ 2 + (clHoA ω s l x).im ^ 2 = clHoHReduced ω l x + ω * l := by
  rw [clHoA_re, clHoA_im, clHoHReduced_def, clCentralHReduced_def, clHoPotential_def,
    show (-(s * coordPr x)) ^ 2 = s ^ 2 * coordPr x ^ 2 by ring, hs]
  field_simp; ring

/-- Squared modulus of `b_ℓ^s`: `|b_ℓ^s|² = H_{r,ℓ} - ω ℓ` for `r ≠ 0` and `s² = 1`. -/
theorem clHoB_normSq {ω s l : ℝ} {x : PhaseSpace} (hr : coordR x ≠ 0) (hs : s ^ 2 = 1) :
    (clHoB ω s l x).re ^ 2 + (clHoB ω s l x).im ^ 2 = clHoHReduced ω l x - ω * l := by
  rw [clHoB_re, clHoB_im, clHoHReduced_def, clCentralHReduced_def, clHoPotential_def,
    show (-(s * coordPr x)) ^ 2 = s ^ 2 * coordPr x ^ 2 by ring, hs]
  field_simp; ring

/-! ### Classical HO Radial Shift and Ladder Functions -/

/-- Parameterized radial shift function `Σ_{r,ℓ}^s = b_ℓ^s a_ℓ^s` (for `s = ±1`). -/
noncomputable def clHoShiftParam (ω s l : ℝ) (x : PhaseSpace) : ℂ :=
  clHoB ω s l x * clHoA ω s l x

/-- Radial shift function `Σ_r^s = Σ_{r,√L²}^s` evaluated at `ℓ = √L²`. -/
noncomputable def clHoShift (ω s : ℝ) (x : PhaseSpace) : ℂ :=
  clHoShiftParam ω s (Real.sqrt (clLSq x)) x

/-- Parameterized radial ladder function `Λ_{ℓ,r}^s = a_ℓ^s b_ℓ^{-s}` (for `s = ±1`). -/
noncomputable def clHoLadderParam (ω s l : ℝ) (x : PhaseSpace) : ℂ :=
  clHoA ω s l x * clHoB ω (-s) l x

/-- Radial ladder function `Λ_r^s = Λ_{√L²,r}^s` evaluated at `ℓ = √L²`. -/
noncomputable def clHoLadder (ω s : ℝ) (x : PhaseSpace) : ℂ :=
  clHoLadderParam ω s (Real.sqrt (clLSq x)) x

theorem clHoShiftParam_def (ω s l : ℝ) (x : PhaseSpace) :
    clHoShiftParam ω s l x = clHoB ω s l x * clHoA ω s l x := (rfl)
theorem clHoShift_def (ω s : ℝ) (x : PhaseSpace) :
    clHoShift ω s x = clHoShiftParam ω s (Real.sqrt (clLSq x)) x := (rfl)
theorem clHoLadderParam_def (ω s l : ℝ) (x : PhaseSpace) :
    clHoLadderParam ω s l x = clHoA ω s l x * clHoB ω (-s) l x := (rfl)
theorem clHoLadder_def (ω s : ℝ) (x : PhaseSpace) :
    clHoLadder ω s x = clHoLadderParam ω s (Real.sqrt (clLSq x)) x := (rfl)

@[simp] theorem clHoShiftParam_re (ω s l : ℝ) (x : PhaseSpace) :
    (clHoShiftParam ω s l x).re =
      l ^ 2 / coordR x ^ 2 - ω ^ 2 / 4 * coordR x ^ 2 - s ^ 2 * coordPr x ^ 2 := by
  rw [clHoShiftParam_def, Complex.mul_re, clHoB_re, clHoB_im, clHoA_re, clHoA_im]
  ring

@[simp] theorem clHoShiftParam_im (ω s l : ℝ) (x : PhaseSpace) :
    (clHoShiftParam ω s l x).im = -(2 * s * l * coordPr x / coordR x) := by
  rw [clHoShiftParam_def, Complex.mul_im, clHoB_re, clHoB_im, clHoA_re, clHoA_im]
  ring

@[simp] theorem clHoLadderParam_re (ω s l : ℝ) (x : PhaseSpace) :
    (clHoLadderParam ω s l x).re =
      l ^ 2 / coordR x ^ 2 - ω ^ 2 / 4 * coordR x ^ 2 + s ^ 2 * coordPr x ^ 2 := by
  rw [clHoLadderParam_def, Complex.mul_re, clHoA_re, clHoA_im, clHoB_re, clHoB_im]
  ring

@[simp] theorem clHoLadderParam_im (ω s l : ℝ) (x : PhaseSpace) :
    (clHoLadderParam ω s l x).im = s * ω * coordR x * coordPr x := by
  rw [clHoLadderParam_def, Complex.mul_im, clHoA_re, clHoA_im, clHoB_re, clHoB_im]
  ring

private theorem clLSq_nonneg (x : PhaseSpace) : 0 ≤ clLSq x := by
  rw [clLSq_def]; positivity

/-- Explicit formula for the radial shift function `Σ_r^s` (for `s² = 1`):
`Σ_r^s = (-H + 2 L² / r²) - i (2 s √L² p_r / r)`. -/
theorem clHoShift_eq_explicit {ω s : ℝ} {x : PhaseSpace} (hs : s ^ 2 = 1) :
    clHoShift ω s x = ((-clHoH ω x + 2 * clLSq x / coordR x ^ 2 : ℝ) : ℂ) -
      Complex.I * ((2 * s * Real.sqrt (clLSq x) * coordPr x / coordR x : ℝ) : ℂ) := by
  have hsq : Real.sqrt (clLSq x) ^ 2 = clLSq x := Real.sq_sqrt (clLSq_nonneg x)
  apply Complex.ext
  · rw [clHoShift_def, clHoShiftParam_re, hsq, Complex.sub_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      clHoH_def, clCentralH_def, clHoPotential_def]
    linear_combination -coordPr x ^ 2 * hs
  · rw [clHoShift_def, clHoShiftParam_im, Complex.sub_im, Complex.ofReal_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring

/-- Explicit formula for the radial ladder function `Λ_r^s` (for `s² = 1`):
`Λ_r^s = (H - (ω² / 2) r²) + i (s ω r p_r)`, depending on angular variables only through `L²`
inside `H`. -/
theorem clHoLadder_eq_explicit {ω s : ℝ} {x : PhaseSpace} (hs : s ^ 2 = 1) :
    clHoLadder ω s x = ((clHoH ω x - ω ^ 2 / 2 * coordR x ^ 2 : ℝ) : ℂ) +
      Complex.I * ((s * ω * coordR x * coordPr x : ℝ) : ℂ) := by
  have hsq : Real.sqrt (clLSq x) ^ 2 = clLSq x := Real.sq_sqrt (clLSq_nonneg x)
  apply Complex.ext
  · rw [clHoLadder_def, clHoLadderParam_re, hsq, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      clHoH_def, clCentralH_def, clHoPotential_def]
    linear_combination coordPr x ^ 2 * hs
  · rw [clHoLadder_def, clHoLadderParam_im, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring

/-- Squared modulus of `Σ_r^s`: `|Σ_r^s|² = H² - ω² L²` for `r ≠ 0` and `s² = 1`. -/
theorem clHoShift_normSq {ω s : ℝ} {x : PhaseSpace} (hr : coordR x ≠ 0) (hs : s ^ 2 = 1) :
    (clHoShift ω s x).re ^ 2 + (clHoShift ω s x).im ^ 2 = clHoH ω x ^ 2 - ω ^ 2 * clLSq x := by
  set l := Real.sqrt (clLSq x)
  have hl : clLSq x = l ^ 2 := (Real.sq_sqrt (clLSq_nonneg x)).symm
  have hH : clHoH ω x = clHoHReduced ω l x := clCentralH_eq_clCentralHReduced hl
  have hA := clHoA_normSq (ω := ω) (l := l) hr hs
  have hB := clHoB_normSq (ω := ω) (l := l) hr hs
  have hmul : (clHoShift ω s x).re ^ 2 + (clHoShift ω s x).im ^ 2 =
      ((clHoB ω s l x).re ^ 2 + (clHoB ω s l x).im ^ 2) *
        ((clHoA ω s l x).re ^ 2 + (clHoA ω s l x).im ^ 2) := by
    rw [clHoShift_def, clHoShiftParam_def, Complex.mul_re, Complex.mul_im]; ring
  rw [hmul, hA, hB, ← hH, hl]; ring

/-- Squared modulus of `Λ_r^s`: `|Λ_r^s|² = H² - ω² L²` for `r ≠ 0` and `s² = 1`. -/
theorem clHoLadder_normSq {ω s : ℝ} {x : PhaseSpace} (hr : coordR x ≠ 0) (hs : s ^ 2 = 1) :
    (clHoLadder ω s x).re ^ 2 + (clHoLadder ω s x).im ^ 2 = clHoH ω x ^ 2 - ω ^ 2 * clLSq x := by
  set l := Real.sqrt (clLSq x)
  have hl : clLSq x = l ^ 2 := (Real.sq_sqrt (clLSq_nonneg x)).symm
  have hH : clHoH ω x = clHoHReduced ω l x := clCentralH_eq_clCentralHReduced hl
  have hns : (-s) ^ 2 = 1 := by linear_combination hs
  have hA := clHoA_normSq (ω := ω) (l := l) hr hs
  have hB := clHoB_normSq (ω := ω) (l := l) hr hns
  have hmul : (clHoLadder ω s x).re ^ 2 + (clHoLadder ω s x).im ^ 2 =
      ((clHoA ω s l x).re ^ 2 + (clHoA ω s l x).im ^ 2) *
        ((clHoB ω (-s) l x).re ^ 2 + (clHoB ω (-s) l x).im ^ 2) := by
    rw [clHoLadder_def, clHoLadderParam_def, Complex.mul_re, Complex.mul_im]; ring
  rw [hmul, hA, hB, ← hH, hl]; ring

/-! ### Fréchet Derivatives and Poisson Brackets of Radial Shift and Ladder Functions -/

private theorem hasFDerivAt_clHoShiftParam_re (ω s l : ℝ) {x : PhaseSpace} (hr : coordR x ≠ 0) :
    HasFDerivAt (fun y ↦ (clHoShiftParam ω s l y).re)
      (gradCLM (-2 * l ^ 2 / coordR x ^ 3 - ω ^ 2 / 2 * coordR x) 0 0
        (-2 * s ^ 2 * coordPr x) 0 0) x := by
  have hfun : (fun y ↦ (clHoShiftParam ω s l y).re) =
      fun y ↦ l ^ 2 / coordR y ^ 2 - ω ^ 2 / 4 * coordR y ^ 2 - s ^ 2 * coordPr y ^ 2 :=
    funext (clHoShiftParam_re ω s l)
  rw [hfun]
  have hr2 : HasFDerivAt (fun y ↦ coordR y ^ 2) (gradCLM (2 * coordR x) 0 0 0 0 0) x :=
    (hasFDerivAt_gradCLM_pow 2 (hasFDerivAt_coordR x)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp only [gradCLM_apply]; ring)
  have hpr2 : HasFDerivAt (fun y ↦ coordPr y ^ 2) (gradCLM 0 0 0 (2 * coordPr x) 0 0) x :=
    (hasFDerivAt_gradCLM_pow 2 (hasFDerivAt_coordPr x)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp only [gradCLM_apply]; ring)
  have h1 := hasFDerivAt_gradCLM_div (hasFDerivAt_const_gradCLM (l ^ 2) x) hr2 (pow_ne_zero 2 hr)
  have h2 := hr2.const_mul (ω ^ 2 / 4)
  have h3 := hpr2.const_mul (s ^ 2)
  refine ((h1.sub h2).sub h3).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [sub_apply, smul_apply, smul_eq_mul, gradCLM_apply]
  field_simp; ring

private theorem hasFDerivAt_clHoShiftParam_im (ω s l : ℝ) {x : PhaseSpace} (hr : coordR x ≠ 0) :
    HasFDerivAt (fun y ↦ (clHoShiftParam ω s l y).im)
      (gradCLM (2 * s * l * coordPr x / coordR x ^ 2) 0 0 (-(2 * s * l / coordR x)) 0 0) x := by
  have hfun : (fun y ↦ (clHoShiftParam ω s l y).im) =
      fun y ↦ -(2 * s * l * coordPr y / coordR y) :=
    funext (clHoShiftParam_im ω s l)
  rw [hfun]
  have hnum : HasFDerivAt (fun y ↦ 2 * s * l * coordPr y) (gradCLM 0 0 0 (2 * s * l) 0 0) x :=
    ((hasFDerivAt_coordPr x).const_mul (2 * s * l)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp only [smul_apply, smul_eq_mul, gradCLM_apply]; ring)
  refine (hasFDerivAt_gradCLM_div hnum (hasFDerivAt_coordR x) hr).neg.congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [neg_apply, gradCLM_apply]; field_simp; ring

private theorem hasFDerivAt_clHoLadderParam_re (ω s l : ℝ) {x : PhaseSpace} (hr : coordR x ≠ 0) :
    HasFDerivAt (fun y ↦ (clHoLadderParam ω s l y).re)
      (gradCLM (-2 * l ^ 2 / coordR x ^ 3 - ω ^ 2 / 2 * coordR x) 0 0
        (2 * s ^ 2 * coordPr x) 0 0) x := by
  have hfun : (fun y ↦ (clHoLadderParam ω s l y).re) =
      fun y ↦ l ^ 2 / coordR y ^ 2 - ω ^ 2 / 4 * coordR y ^ 2 + s ^ 2 * coordPr y ^ 2 :=
    funext (clHoLadderParam_re ω s l)
  rw [hfun]
  have hr2 : HasFDerivAt (fun y ↦ coordR y ^ 2) (gradCLM (2 * coordR x) 0 0 0 0 0) x :=
    (hasFDerivAt_gradCLM_pow 2 (hasFDerivAt_coordR x)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp only [gradCLM_apply]; ring)
  have hpr2 : HasFDerivAt (fun y ↦ coordPr y ^ 2) (gradCLM 0 0 0 (2 * coordPr x) 0 0) x :=
    (hasFDerivAt_gradCLM_pow 2 (hasFDerivAt_coordPr x)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp only [gradCLM_apply]; ring)
  have h1 := hasFDerivAt_gradCLM_div (hasFDerivAt_const_gradCLM (l ^ 2) x) hr2 (pow_ne_zero 2 hr)
  have h2 := hr2.const_mul (ω ^ 2 / 4)
  have h3 := hpr2.const_mul (s ^ 2)
  refine ((h1.sub h2).add h3).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, gradCLM_apply]
  field_simp; ring

private theorem hasFDerivAt_clHoLadderParam_im (ω s l : ℝ) (x : PhaseSpace) :
    HasFDerivAt (fun y ↦ (clHoLadderParam ω s l y).im)
      (gradCLM (s * ω * coordPr x) 0 0 (s * ω * coordR x) 0 0) x := by
  have hfun : (fun y ↦ (clHoLadderParam ω s l y).im) =
      fun y ↦ (s * ω * coordR y) * coordPr y := funext fun y ↦ by rw [clHoLadderParam_im]
  rw [hfun]
  have h1 : HasFDerivAt (fun y ↦ s * ω * coordR y) (gradCLM (s * ω) 0 0 0 0 0) x :=
    ((hasFDerivAt_coordR x).const_mul (s * ω)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp only [smul_apply, smul_eq_mul, gradCLM_apply]; ring)
  refine (hasFDerivAt_gradCLM_mul h1 (hasFDerivAt_coordPr x)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [gradCLM_apply]; ring

/-- Fréchet derivative of `Re(Σ_r^s)` in `gradCLM` form for `r ≠ 0`, `sin θ ≠ 0`, `s² = 1`. -/
theorem hasFDerivAt_clHoShift_re {ω s : ℝ} {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hs : s ^ 2 = 1) :
    HasFDerivAt (fun y ↦ (clHoShift ω s y).re)
      (gradCLM (-ω ^ 2 / 2 * coordR x - 2 * clLSq x / coordR x ^ 3)
        (-2 * coordPphi x ^ 2 * Real.cos (coordTheta x) /
          (coordR x ^ 2 * Real.sin (coordTheta x) ^ 3)) 0 (-2 * coordPr x)
        (2 * coordPtheta x / coordR x ^ 2)
        (2 * coordPphi x / (coordR x ^ 2 * Real.sin (coordTheta x) ^ 2))) x := by
  have hfun : (fun y ↦ (clHoShift ω s y).re) =
      fun y ↦ -clHoH ω y + 2 * (clLSq y / coordR y ^ 2) := funext fun y ↦ by
    have h := congrArg Complex.re (clHoShift_eq_explicit (ω := ω) (x := y) hs)
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im] at h
    rw [h]; ring
  rw [hfun]
  have hr2 : HasFDerivAt (fun y ↦ coordR y ^ 2) (gradCLM (2 * coordR x) 0 0 0 0 0) x :=
    (hasFDerivAt_gradCLM_pow 2 (hasFDerivAt_coordR x)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp only [gradCLM_apply]; ring)
  have hq := (hasFDerivAt_gradCLM_div (hasFDerivAt_clLSq hsin) hr2 (pow_ne_zero 2 hr)).const_mul 2
  refine ((hasFDerivAt_clHoH ω hr hsin).neg.add hq).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [add_apply, neg_apply, smul_apply, smul_eq_mul, gradCLM_apply]
  field_simp; ring

/-- Fréchet derivative of `Im(Σ_r^s)` in `gradCLM` form for `r ≠ 0`, `sin θ ≠ 0`, `L² > 0`. -/
theorem hasFDerivAt_clHoShift_im (ω s : ℝ) {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hL : 0 < clLSq x) :
    HasFDerivAt (fun y ↦ (clHoShift ω s y).im)
      (gradCLM (2 * s * Real.sqrt (clLSq x) * coordPr x / coordR x ^ 2)
        (2 * s * coordPr x * coordPphi x ^ 2 * Real.cos (coordTheta x) /
          (Real.sqrt (clLSq x) * coordR x * Real.sin (coordTheta x) ^ 3)) 0
        (-(2 * s * Real.sqrt (clLSq x) / coordR x))
        (-(2 * s * coordPr x * coordPtheta x / (Real.sqrt (clLSq x) * coordR x)))
        (-(2 * s * coordPr x * coordPphi x /
          (Real.sqrt (clLSq x) * coordR x * Real.sin (coordTheta x) ^ 2)))) x := by
  have hfun : (fun y ↦ (clHoShift ω s y).im) =
      fun y ↦ -(2 * s * (Real.sqrt (clLSq y) * (coordPr y / coordR y))) := funext fun y ↦ by
    rw [clHoShift_def, clHoShiftParam_im]; ring
  rw [hfun]
  have hsqL := hasFDerivAt_gradCLM_comp_real (Real.hasDerivAt_sqrt hL.ne')
    (hasFDerivAt_clLSq hsin)
  have hprr := hasFDerivAt_gradCLM_div (hasFDerivAt_coordPr x) (hasFDerivAt_coordR x) hr
  have hmul := hasFDerivAt_gradCLM_mul hsqL hprr
  have hsq_ne : Real.sqrt (clLSq x) ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  refine (hmul.const_mul (2 * s)).neg.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [neg_apply, smul_apply, smul_eq_mul, gradCLM_apply]
  field_simp; ring

/-- Fréchet derivative of `Re(Λ_r^s)` in `gradCLM` form for `r ≠ 0`, `sin θ ≠ 0`, `s² = 1`. -/
theorem hasFDerivAt_clHoLadder_re {ω s : ℝ} {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hs : s ^ 2 = 1) :
    HasFDerivAt (fun y ↦ (clHoLadder ω s y).re)
      (gradCLM (-ω ^ 2 / 2 * coordR x - 2 * clLSq x / coordR x ^ 3)
        (-2 * coordPphi x ^ 2 * Real.cos (coordTheta x) /
          (coordR x ^ 2 * Real.sin (coordTheta x) ^ 3)) 0 (2 * coordPr x)
        (2 * coordPtheta x / coordR x ^ 2)
        (2 * coordPphi x / (coordR x ^ 2 * Real.sin (coordTheta x) ^ 2))) x := by
  have hfun : (fun y ↦ (clHoLadder ω s y).re) =
      fun y ↦ clHoH ω y - ω ^ 2 / 2 * coordR y ^ 2 := funext fun y ↦ by
    have h := congrArg Complex.re (clHoLadder_eq_explicit (ω := ω) (x := y) hs)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im] at h
    rw [h]; ring
  rw [hfun]
  have hr2 : HasFDerivAt (fun y ↦ coordR y ^ 2) (gradCLM (2 * coordR x) 0 0 0 0 0) x :=
    (hasFDerivAt_gradCLM_pow 2 (hasFDerivAt_coordR x)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp only [gradCLM_apply]; ring)
  refine ((hasFDerivAt_clHoH ω hr hsin).sub (hr2.const_mul (ω ^ 2 / 2))).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [sub_apply, smul_apply, smul_eq_mul, gradCLM_apply]
  ring

/-- Fréchet derivative of `Im(Λ_r^s)` in `gradCLM` form everywhere on `PhaseSpace`. -/
theorem hasFDerivAt_clHoLadder_im (ω s : ℝ) (x : PhaseSpace) :
    HasFDerivAt (fun y ↦ (clHoLadder ω s y).im)
      (gradCLM (s * ω * coordPr x) 0 0 (s * ω * coordR x) 0 0) x := by
  have hfun : (fun y ↦ (clHoLadder ω s y).im) = fun y ↦ (clHoLadderParam ω s 0 y).im :=
    funext fun y ↦ by rw [clHoLadder_def, clHoLadderParam_im, clHoLadderParam_im]
  rw [hfun]
  exact hasFDerivAt_clHoLadderParam_im ω s 0 x

/-- Differentiability of `Re(Σ_r^s)` at `x` for `r ≠ 0`, `sin θ ≠ 0`, `s² = 1`. -/
theorem differentiableAt_clHoShift_re {ω s : ℝ} {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hs : s ^ 2 = 1) :
    DifferentiableAt ℝ (fun y ↦ (clHoShift ω s y).re) x :=
  (hasFDerivAt_clHoShift_re hr hsin hs).differentiableAt

/-- Differentiability of `Im(Σ_r^s)` at `x` for `r ≠ 0`, `sin θ ≠ 0`, `L² > 0`. -/
theorem differentiableAt_clHoShift_im (ω s : ℝ) {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hL : 0 < clLSq x) :
    DifferentiableAt ℝ (fun y ↦ (clHoShift ω s y).im) x :=
  (hasFDerivAt_clHoShift_im ω s hr hsin hL).differentiableAt

/-- Differentiability of `Re(Λ_r^s)` at `x` for `r ≠ 0`, `sin θ ≠ 0`, `s² = 1`. -/
theorem differentiableAt_clHoLadder_re {ω s : ℝ} {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hs : s ^ 2 = 1) :
    DifferentiableAt ℝ (fun y ↦ (clHoLadder ω s y).re) x :=
  (hasFDerivAt_clHoLadder_re hr hsin hs).differentiableAt

/-- Differentiability of `Im(Λ_r^s)` everywhere on `PhaseSpace`. -/
theorem differentiableAt_clHoLadder_im (ω s : ℝ) (x : PhaseSpace) :
    DifferentiableAt ℝ (fun y ↦ (clHoLadder ω s y).im) x :=
  (hasFDerivAt_clHoLadder_im ω s x).differentiableAt

/-- Shift-style Poisson bracket `{H, Σ_{r,ℓ}^s} = i s (4 ℓ / r²) Σ_{r,ℓ}^s` on `L² = ℓ²`
(for `r ≠ 0`, `sin θ ≠ 0`, `s² = 1`). -/
theorem pbRC_clHoH_clHoShiftParam {ω s l : ℝ} {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hl : clLSq x = l ^ 2)
    (hs : s ^ 2 = 1) :
    pbRC (clHoH ω) (clHoShiftParam ω s l) x =
      Complex.I * (s : ℂ) * ((4 * l / coordR x ^ 2 : ℝ) : ℂ) * clHoShiftParam ω s l x := by
  have hre : pb (clHoH ω) (fun y ↦ (clHoShiftParam ω s l y).re) x =
      8 * l ^ 2 * coordPr x / coordR x ^ 3 := by
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clHoH ω hr hsin) (hasFDerivAt_clHoShiftParam_re ω s l hr),
      hl, hs]
    field_simp; ring
  have him : pb (clHoH ω) (fun y ↦ (clHoShiftParam ω s l y).im) x =
      4 * s * l / coordR x ^ 2 * (clHoShiftParam ω s l x).re := by
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clHoH ω hr hsin) (hasFDerivAt_clHoShiftParam_im ω s l hr),
      clHoShiftParam_re, hl, hs]
    field_simp; ring
  apply Complex.ext
  · rw [pbRC_re, hre]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, clHoShiftParam_im]
    field_simp
    linear_combination -8 * l ^ 2 * coordPr x * hs
  · rw [pbRC_im, him]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring

/-- Shift-style Poisson bracket `{H, Σ_r^s} = i s (4 √L² / r²) Σ_r^s`
(for `r ≠ 0`, `sin θ ≠ 0`, `L² > 0`, `s² = 1`). -/
theorem pbRC_clHoH_clHoShift {ω s : ℝ} {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hL : 0 < clLSq x)
    (hs : s ^ 2 = 1) :
    pbRC (clHoH ω) (clHoShift ω s) x =
      Complex.I * (s : ℂ) * ((4 * Real.sqrt (clLSq x) / coordR x ^ 2 : ℝ) : ℂ) *
        clHoShift ω s x := by
  have hsq_ne : Real.sqrt (clLSq x) ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  have hsq : Real.sqrt (clLSq x) ^ 2 = clLSq x := Real.sq_sqrt hL.le
  have hre : pb (clHoH ω) (fun y ↦ (clHoShift ω s y).re) x =
      8 * clLSq x * coordPr x / coordR x ^ 3 := by
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clHoH ω hr hsin) (hasFDerivAt_clHoShift_re hr hsin hs)]
    field_simp; ring
  have him : pb (clHoH ω) (fun y ↦ (clHoShift ω s y).im) x =
      4 * s * Real.sqrt (clLSq x) / coordR x ^ 2 * (clHoShift ω s x).re := by
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clHoH ω hr hsin)
      (hasFDerivAt_clHoShift_im ω s hr hsin hL), clHoShift_def, clHoShiftParam_re, hsq, hs]
    field_simp; ring
  apply Complex.ext
  · rw [pbRC_re, hre]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, clHoShift_def, clHoShiftParam_im]
    field_simp
    linear_combination -8 * coordPr x * hsq - 8 * Real.sqrt (clLSq x) ^ 2 * coordPr x * hs
  · rw [pbRC_im, him]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring

/-- Ladder-style Poisson bracket `{H, Λ_{ℓ,r}^s} = -i s (2 ω) Λ_{ℓ,r}^s` on `L² = ℓ²`
(for `r ≠ 0`, `sin θ ≠ 0`, `s² = 1`). -/
theorem pbRC_clHoH_clHoLadderParam {ω s l : ℝ} {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hl : clLSq x = l ^ 2)
    (hs : s ^ 2 = 1) :
    pbRC (clHoH ω) (clHoLadderParam ω s l) x =
      -Complex.I * (s : ℂ) * ((2 * ω : ℝ) : ℂ) * clHoLadderParam ω s l x := by
  have hre : pb (clHoH ω) (fun y ↦ (clHoLadderParam ω s l y).re) x =
      2 * ω ^ 2 * coordR x * coordPr x := by
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clHoH ω hr hsin)
      (hasFDerivAt_clHoLadderParam_re ω s l hr), hl, hs]
    field_simp; ring
  have him : pb (clHoH ω) (fun y ↦ (clHoLadderParam ω s l y).im) x =
      -(2 * s * ω * (clHoLadderParam ω s l x).re) := by
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clHoH ω hr hsin)
      (hasFDerivAt_clHoLadderParam_im ω s l x), clHoLadderParam_re, hl, hs]
    field_simp; ring
  apply Complex.ext
  · rw [pbRC_re, hre]
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, clHoLadderParam_im]
    linear_combination -2 * ω ^ 2 * coordR x * coordPr x * hs
  · rw [pbRC_im, him]
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring

/-- Ladder-style Poisson bracket `{H, Λ_r^s} = -i s (2 ω) Λ_r^s`
(for `r ≠ 0`, `sin θ ≠ 0`, `s² = 1`). -/
theorem pbRC_clHoH_clHoLadder {ω s : ℝ} {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hs : s ^ 2 = 1) :
    pbRC (clHoH ω) (clHoLadder ω s) x =
      -Complex.I * (s : ℂ) * ((2 * ω : ℝ) : ℂ) * clHoLadder ω s x := by
  have hsq : Real.sqrt (clLSq x) ^ 2 = clLSq x := Real.sq_sqrt (clLSq_nonneg x)
  have hre : pb (clHoH ω) (fun y ↦ (clHoLadder ω s y).re) x =
      2 * ω ^ 2 * coordR x * coordPr x := by
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clHoH ω hr hsin) (hasFDerivAt_clHoLadder_re hr hsin hs)]
    field_simp; ring
  have him : pb (clHoH ω) (fun y ↦ (clHoLadder ω s y).im) x =
      -(2 * s * ω * (clHoLadder ω s x).re) := by
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clHoH ω hr hsin) (hasFDerivAt_clHoLadder_im ω s x),
      clHoLadder_def, clHoLadderParam_re, hsq, hs]
    field_simp; ring
  apply Complex.ext
  · rw [pbRC_re, hre]
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, clHoLadder_def, clHoLadderParam_im]
    linear_combination -2 * ω ^ 2 * coordR x * coordPr x * hs
  · rw [pbRC_im, him]
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring

/-- `L_z` Poisson-commutes with `Λ_r^s`: `{L_z, Λ_r^s} = 0` (for `r ≠ 0`, `sin θ ≠ 0`, `s² = 1`). -/
theorem pbRC_clLz_clHoLadder {ω s : ℝ} {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hs : s ^ 2 = 1) :
    pbRC clLz (clHoLadder ω s) x = 0 := by
  have hre : pb clLz (fun y ↦ (clHoLadder ω s y).re) x = 0 := by
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clLz x) (hasFDerivAt_clHoLadder_re hr hsin hs)]; ring
  have him : pb clLz (fun y ↦ (clHoLadder ω s y).im) x = 0 := by
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clLz x) (hasFDerivAt_clHoLadder_im ω s x)]; ring
  exact Complex.ext (by rw [pbRC_re, hre, Complex.zero_re]) (by rw [pbRC_im, him, Complex.zero_im])

/-- `L²` Poisson-commutes with `Λ_r^s`: `{L², Λ_r^s} = 0` (for `r ≠ 0`, `sin θ ≠ 0`, `s² = 1`). -/
theorem pbRC_clLSq_clHoLadder {ω s : ℝ} {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hs : s ^ 2 = 1) :
    pbRC clLSq (clHoLadder ω s) x = 0 := by
  have hre : pb clLSq (fun y ↦ (clHoLadder ω s y).re) x = 0 := by
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clLSq hsin) (hasFDerivAt_clHoLadder_re hr hsin hs)]
    field_simp; ring
  have him : pb clLSq (fun y ↦ (clHoLadder ω s y).im) x = 0 := by
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clLSq hsin) (hasFDerivAt_clHoLadder_im ω s x)]; ring
  exact Complex.ext (by rw [pbRC_re, hre, Complex.zero_re]) (by rw [pbRC_im, him, Complex.zero_im])

/-- `L_z` Poisson-commutes with `Σ_r^s`: `{L_z, Σ_r^s} = 0`
(for `r ≠ 0`, `sin θ ≠ 0`, `L² > 0`, `s² = 1`). -/
theorem pbRC_clLz_clHoShift {ω s : ℝ} {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hL : 0 < clLSq x)
    (hs : s ^ 2 = 1) :
    pbRC clLz (clHoShift ω s) x = 0 := by
  have hre : pb clLz (fun y ↦ (clHoShift ω s y).re) x = 0 := by
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clLz x) (hasFDerivAt_clHoShift_re hr hsin hs)]; ring
  have him : pb clLz (fun y ↦ (clHoShift ω s y).im) x = 0 := by
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clLz x) (hasFDerivAt_clHoShift_im ω s hr hsin hL)]; ring
  exact Complex.ext (by rw [pbRC_re, hre, Complex.zero_re]) (by rw [pbRC_im, him, Complex.zero_im])

/-- `L²` Poisson-commutes with `Σ_r^s`: `{L², Σ_r^s} = 0`
(for `r ≠ 0`, `sin θ ≠ 0`, `L² > 0`, `s² = 1`). -/
theorem pbRC_clLSq_clHoShift {ω s : ℝ} {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hL : 0 < clLSq x)
    (hs : s ^ 2 = 1) :
    pbRC clLSq (clHoShift ω s) x = 0 := by
  have hre : pb clLSq (fun y ↦ (clHoShift ω s y).re) x = 0 := by
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clLSq hsin) (hasFDerivAt_clHoShift_re hr hsin hs)]
    field_simp; ring
  have him : pb clLSq (fun y ↦ (clHoShift ω s y).im) x = 0 := by
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clLSq hsin) (hasFDerivAt_clHoShift_im ω s hr hsin hL)]
    have hsq_ne : Real.sqrt (clLSq x) ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
    field_simp; ring
  exact Complex.ext (by rw [pbRC_re, hre, Complex.zero_re]) (by rw [pbRC_im, him, Complex.zero_im])

/-! ### Classical HO Complex Symmetries -/

/-- Parameterized classical HO complex symmetry function `S_{r,ℓ,θ}^s = Σ_{r,ℓ}^s (λ_{ℓ,θ}^s)²`
(for `s = ±1`). -/
noncomputable def clHoSymParam (ω s l : ℝ) (x : PhaseSpace) : ℂ :=
  clHoShiftParam ω s l x * clThetaLadderParam s l x ^ 2

theorem clHoSymParam_def (ω s l : ℝ) (x : PhaseSpace) :
    clHoSymParam ω s l x = clHoShiftParam ω s l x * clThetaLadderParam s l x ^ 2 := (rfl)

/-- The classical HO complex symmetry function `S_{r,θ}^s = Σ_r^s (λ_{√L², θ}^s)²`
(for `s = ±1`). -/
noncomputable def clHoSym (ω s : ℝ) (x : PhaseSpace) : ℂ :=
  clHoShift ω s x * clThetaLadder s x ^ 2

theorem clHoSym_def (ω s : ℝ) (x : PhaseSpace) :
    clHoSym ω s x = clHoShift ω s x * clThetaLadder s x ^ 2 := (rfl)

private theorem hasFDerivAt_clThetaLadder_re_aux (s : ℝ) {x : PhaseSpace}
    (hsin : Real.sin (coordTheta x) ≠ 0) (hL : 0 < clLSq x) :
    HasFDerivAt (fun y ↦ (clThetaLadder s y).re)
      (gradCLM 0
        (-Real.sqrt (clLSq x) * Real.sin (coordTheta x) -
          coordPphi x ^ 2 * Real.cos (coordTheta x) ^ 2 /
            (Real.sqrt (clLSq x) * Real.sin (coordTheta x) ^ 3))
        0 0 (coordPtheta x * Real.cos (coordTheta x) / Real.sqrt (clLSq x))
        (coordPphi x * Real.cos (coordTheta x) /
          (Real.sqrt (clLSq x) * Real.sin (coordTheta x) ^ 2))) x := by
  have hfun : (fun y ↦ (clThetaLadder s y).re) =
      fun y ↦ Real.sqrt (clLSq y) * Real.cos (coordTheta y) := funext fun y ↦ by
    rw [clThetaLadder_def, clThetaLadderParam_re]
  rw [hfun]
  have hsqL := hasFDerivAt_gradCLM_comp_real (Real.hasDerivAt_sqrt hL.ne')
    (hasFDerivAt_clLSq hsin)
  have hcos : HasFDerivAt (fun y ↦ Real.cos (coordTheta y))
      (gradCLM 0 (-Real.sin (coordTheta x)) 0 0 0 0) x :=
    (hasFDerivAt_gradCLM_comp_real (Real.hasDerivAt_cos (coordTheta x))
      (hasFDerivAt_coordTheta x)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp only [gradCLM_apply]; ring)
  have hsq_ne : Real.sqrt (clLSq x) ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  refine (hasFDerivAt_gradCLM_mul hsqL hcos).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [gradCLM_apply]; field_simp; ring

private theorem hasFDerivAt_clThetaLadder_im_aux (s : ℝ) (x : PhaseSpace) :
    HasFDerivAt (fun y ↦ (clThetaLadder s y).im)
      (gradCLM 0 (s * Real.cos (coordTheta x) * coordPtheta x) 0
        0 (s * Real.sin (coordTheta x)) 0) x := by
  have hfun : (fun y ↦ (clThetaLadder s y).im) =
      fun y ↦ (s * Real.sin (coordTheta y)) * coordPtheta y := funext fun y ↦ by
    rw [clThetaLadder_def, clThetaLadderParam_im]
  rw [hfun]
  have hsin_f : HasFDerivAt (fun y ↦ s * Real.sin (coordTheta y))
      (gradCLM 0 (s * Real.cos (coordTheta x)) 0 0 0 0) x :=
    (hasFDerivAt_gradCLM_comp_real ((Real.hasDerivAt_sin (coordTheta x)).const_mul s)
      (hasFDerivAt_coordTheta x)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp only [gradCLM_apply]; ring)
  refine (hasFDerivAt_gradCLM_mul hsin_f (hasFDerivAt_coordPtheta x)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [gradCLM_apply]; ring

private theorem hasFDerivAt_clThetaLadderParam_re (s l : ℝ) (x : PhaseSpace) :
    HasFDerivAt (fun y ↦ (clThetaLadderParam s l y).re)
      (gradCLM 0 (-l * Real.sin (coordTheta x)) 0 0 0 0) x := by
  have hfun : (fun y ↦ (clThetaLadderParam s l y).re) = fun y ↦ l * Real.cos (coordTheta y) :=
    funext (clThetaLadderParam_re s l)
  rw [hfun]
  refine (hasFDerivAt_gradCLM_comp_real ((Real.hasDerivAt_cos (coordTheta x)).const_mul l)
    (hasFDerivAt_coordTheta x)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [gradCLM_apply]; ring

private theorem hasFDerivAt_clThetaLadderParam_im (s l : ℝ) (x : PhaseSpace) :
    HasFDerivAt (fun y ↦ (clThetaLadderParam s l y).im)
      (gradCLM 0 (s * Real.cos (coordTheta x) * coordPtheta x) 0
        0 (s * Real.sin (coordTheta x)) 0) x := by
  have hfun : (fun y ↦ (clThetaLadderParam s l y).im) = fun y ↦ (clThetaLadder s y).im :=
    funext fun y ↦ by rw [clThetaLadderParam_im, clThetaLadder_def, clThetaLadderParam_im]
  rw [hfun]; exact hasFDerivAt_clThetaLadder_im_aux s x

private theorem pbRC_clHoSymParam (F : PhaseSpace → ℝ) {ω s l : ℝ} {x : PhaseSpace}
    (hr : coordR x ≠ 0) :
    pbRC F (clHoSymParam ω s l) x =
      clHoShiftParam ω s l x *
        ((2 : ℂ) * clThetaLadderParam s l x * pbRC F (clThetaLadderParam s l) x) +
      clThetaLadderParam s l x ^ 2 * pbRC F (clHoShiftParam ω s l) x := by
  have hre := (hasFDerivAt_clThetaLadderParam_re s l x).differentiableAt
  have him := (hasFDerivAt_clThetaLadderParam_im s l x).differentiableAt
  have hsq_re : DifferentiableAt ℝ (fun y ↦ (clThetaLadderParam s l y ^ 2).re) x := by
    have h : (fun y ↦ (clThetaLadderParam s l y ^ 2).re) =
        fun y ↦ (clThetaLadderParam s l y).re ^ 2 - (clThetaLadderParam s l y).im ^ 2 :=
      funext fun y ↦ by rw [sq, Complex.mul_re]; ring
    rw [h]; exact (hre.pow 2).sub (him.pow 2)
  have hsq_im : DifferentiableAt ℝ (fun y ↦ (clThetaLadderParam s l y ^ 2).im) x := by
    have h : (fun y ↦ (clThetaLadderParam s l y ^ 2).im) =
        fun y ↦ 2 * ((clThetaLadderParam s l y).re * (clThetaLadderParam s l y).im) :=
      funext fun y ↦ by rw [sq, Complex.mul_im]; ring
    rw [h]; exact (hre.mul him).const_mul 2
  have hpow : pbRC F (fun y ↦ clThetaLadderParam s l y ^ 2) x =
      (2 : ℂ) * clThetaLadderParam s l x * pbRC F (clThetaLadderParam s l) x := by
    simpa [Nat.cast_ofNat, pow_one] using pbRC_pow_right F hre him 2
  have hfun : clHoSymParam ω s l = fun y ↦ clHoShiftParam ω s l y * clThetaLadderParam s l y ^ 2 :=
    rfl
  rw [hfun, pbRC_mul_right F (hasFDerivAt_clHoShiftParam_re ω s l hr).differentiableAt
    (hasFDerivAt_clHoShiftParam_im ω s l hr).differentiableAt hsq_re hsq_im, hpow]

/-- Fixed-`ℓ` complex symmetry bracket `{H, S_{r,ℓ,θ}^s} = 0` on `L² = ℓ²`
(for `r ≠ 0`, `sin θ ≠ 0`, `s² = 1`). -/
theorem pbRC_clHoH_clHoSymParam {ω s l : ℝ} {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hl : clLSq x = l ^ 2)
    (hs : s ^ 2 = 1) :
    pbRC (clHoH ω) (clHoSymParam ω s l) x = 0 := by
  have h1 : pbRC (clHoH ω) (clThetaLadderParam s l) x =
      ((1 / coordR x ^ 2 : ℝ) : ℂ) * pbRC clLSq (clThetaLadderParam s l) x := by
    apply Complex.ext
    · rw [pbRC_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, pbRC_re,
        pb_eq_of_hasFDerivAt (hasFDerivAt_clHoH ω hr hsin)
          (hasFDerivAt_clThetaLadderParam_re s l x),
        pb_eq_of_hasFDerivAt (hasFDerivAt_clLSq hsin) (hasFDerivAt_clThetaLadderParam_re s l x)]
      field_simp; ring
    · rw [pbRC_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, pbRC_im,
        pb_eq_of_hasFDerivAt (hasFDerivAt_clHoH ω hr hsin)
          (hasFDerivAt_clThetaLadderParam_im s l x),
        pb_eq_of_hasFDerivAt (hasFDerivAt_clLSq hsin) (hasFDerivAt_clThetaLadderParam_im s l x)]
      field_simp; ring
  rw [pbRC_clHoSymParam (clHoH ω) hr, h1, pbRC_clLSq_clThetaLadderParam hsin hl hs,
    pbRC_clHoH_clHoShiftParam hr hsin hl hs]
  push_cast; ring

/-- Fixed-`ℓ` angular-momentum ladder bracket `{√L², S_{r,ℓ,θ}^s} = -2 i s S_{r,ℓ,θ}^s` on
`L² = ℓ²` (for `r ≠ 0`, `sin θ ≠ 0`, `ℓ > 0`, `s² = 1`). -/
theorem pbRC_sqrt_clLSq_clHoSymParam {ω s l : ℝ} {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hl_pos : 0 < l)
    (hl : clLSq x = l ^ 2) (hs : s ^ 2 = 1) :
    pbRC (fun y ↦ Real.sqrt (clLSq y)) (clHoSymParam ω s l) x =
      -Complex.I * (2 * s : ℂ) * clHoSymParam ω s l x := by
  have hL_d : DifferentiableAt ℝ clLSq x := (hasFDerivAt_clLSq hsin).differentiableAt
  have hsq_d : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (clLSq x))) (clLSq x) := by
    simpa [one_div] using Real.hasDerivAt_sqrt (by rw [hl]; positivity : 0 < clLSq x).ne'
  have hsh : pbRC (fun y ↦ Real.sqrt (clLSq y)) (clHoShiftParam ω s l) x = 0 := by
    apply Complex.ext
    · rw [pbRC_re, Complex.zero_re]
      change pb (Real.sqrt ∘ clLSq) (fun y ↦ (clHoShiftParam ω s l y).re) x = 0
      rw [pb_comp_left _ hsq_d hL_d, pb_eq_of_hasFDerivAt (hasFDerivAt_clLSq hsin)
        (hasFDerivAt_clHoShiftParam_re ω s l hr)]; ring
    · rw [pbRC_im, Complex.zero_im]
      change pb (Real.sqrt ∘ clLSq) (fun y ↦ (clHoShiftParam ω s l y).im) x = 0
      rw [pb_comp_left _ hsq_d hL_d, pb_eq_of_hasFDerivAt (hasFDerivAt_clLSq hsin)
        (hasFDerivAt_clHoShiftParam_im ω s l hr)]; ring
  rw [pbRC_clHoSymParam _ hr, pbRC_sqrt_clLSq_clThetaLadderParam hsin hl_pos hl hs, hsh,
    clHoSymParam_def]
  ring

private theorem differentiableAt_clThetaLadder_sq_re (s : ℝ) {x : PhaseSpace}
    (hsin : Real.sin (coordTheta x) ≠ 0) (hL : 0 < clLSq x) :
    DifferentiableAt ℝ (fun y ↦ (clThetaLadder s y ^ 2).re) x := by
  have hre := (hasFDerivAt_clThetaLadder_re_aux s hsin hL).differentiableAt
  have him := (hasFDerivAt_clThetaLadder_im_aux s x).differentiableAt
  have hfun : (fun y ↦ (clThetaLadder s y ^ 2).re) =
      fun y ↦ (clThetaLadder s y).re ^ 2 - (clThetaLadder s y).im ^ 2 := funext fun y ↦ by
    rw [sq, Complex.mul_re]; ring
  rw [hfun]
  exact (hre.pow 2).sub (him.pow 2)

private theorem differentiableAt_clThetaLadder_sq_im (s : ℝ) {x : PhaseSpace}
    (hsin : Real.sin (coordTheta x) ≠ 0) (hL : 0 < clLSq x) :
    DifferentiableAt ℝ (fun y ↦ (clThetaLadder s y ^ 2).im) x := by
  have hre := (hasFDerivAt_clThetaLadder_re_aux s hsin hL).differentiableAt
  have him := (hasFDerivAt_clThetaLadder_im_aux s x).differentiableAt
  have hfun : (fun y ↦ (clThetaLadder s y ^ 2).im) =
      fun y ↦ 2 * ((clThetaLadder s y).re * (clThetaLadder s y).im) := funext fun y ↦ by
    rw [sq, Complex.mul_im]; ring
  rw [hfun]
  exact (hre.mul him).const_mul 2

/-- Differentiability of `Re(S_{r,θ}^s)` at `x` for `r ≠ 0`, `sin θ ≠ 0`, `L² > 0`, `s² = 1`. -/
theorem differentiableAt_clHoSym_re {ω s : ℝ} {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hL : 0 < clLSq x)
    (hs : s ^ 2 = 1) :
    DifferentiableAt ℝ (fun y ↦ (clHoSym ω s y).re) x := by
  have hfun : (fun y ↦ (clHoSym ω s y).re) =
      fun y ↦ (clHoShift ω s y).re * (clThetaLadder s y ^ 2).re -
        (clHoShift ω s y).im * (clThetaLadder s y ^ 2).im := funext fun y ↦ by
    rw [clHoSym_def, Complex.mul_re]
  rw [hfun]
  exact ((differentiableAt_clHoShift_re hr hsin hs).mul
    (differentiableAt_clThetaLadder_sq_re s hsin hL)).sub
    ((differentiableAt_clHoShift_im ω s hr hsin hL).mul
      (differentiableAt_clThetaLadder_sq_im s hsin hL))

/-- Differentiability of `Im(S_{r,θ}^s)` at `x` for `r ≠ 0`, `sin θ ≠ 0`, `L² > 0`, `s² = 1`. -/
theorem differentiableAt_clHoSym_im {ω s : ℝ} {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hL : 0 < clLSq x)
    (hs : s ^ 2 = 1) :
    DifferentiableAt ℝ (fun y ↦ (clHoSym ω s y).im) x := by
  have hfun : (fun y ↦ (clHoSym ω s y).im) =
      fun y ↦ (clHoShift ω s y).re * (clThetaLadder s y ^ 2).im +
        (clHoShift ω s y).im * (clThetaLadder s y ^ 2).re := funext fun y ↦ by
    rw [clHoSym_def, Complex.mul_im]
  rw [hfun]
  exact ((differentiableAt_clHoShift_re hr hsin hs).mul
    (differentiableAt_clThetaLadder_sq_im s hsin hL)).add
    ((differentiableAt_clHoShift_im ω s hr hsin hL).mul
      (differentiableAt_clThetaLadder_sq_re s hsin hL))

private theorem pbRC_clHoH_clThetaLadder {ω s : ℝ} {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hL : 0 < clLSq x)
    (hs : s ^ 2 = 1) :
    pbRC (clHoH ω) (clThetaLadder s) x =
      -Complex.I * (s : ℂ) * ((2 * Real.sqrt (clLSq x) / coordR x ^ 2 : ℝ) : ℂ) *
        clThetaLadder s x := by
  have hsc : ∀ {G : PhaseSpace → ℝ} {a₁ a₂ b₁ b₂ : ℝ},
      HasFDerivAt G (gradCLM 0 a₁ a₂ 0 b₁ b₂) x →
      pb (clHoH ω) G x = (1 / coordR x ^ 2) * pb clLSq G x := fun hG ↦ by
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clHoH ω hr hsin) hG,
      pb_eq_of_hasFDerivAt (hasFDerivAt_clLSq hsin) hG]
    field_simp; ring
  have hsqrt_L : pbRC clLSq (clThetaLadder s) x =
      ((2 * Real.sqrt (clLSq x) : ℝ) : ℂ) *
        pbRC (fun y ↦ Real.sqrt (clLSq y)) (clThetaLadder s) x := by
    have hL_d : DifferentiableAt ℝ clLSq x := (hasFDerivAt_clLSq hsin).differentiableAt
    have hsq_d : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (clLSq x))) (clLSq x) := by
      simpa [one_div] using Real.hasDerivAt_sqrt hL.ne'
    have hsq_ne : 2 * Real.sqrt (clLSq x) ≠ 0 := (mul_pos two_pos (Real.sqrt_pos.mpr hL)).ne'
    have hre : pb (fun y ↦ Real.sqrt (clLSq y)) (fun y ↦ (clThetaLadder s y).re) x =
        (1 / (2 * Real.sqrt (clLSq x))) * pb clLSq (fun y ↦ (clThetaLadder s y).re) x :=
      pb_comp_left (fun y ↦ (clThetaLadder s y).re) hsq_d hL_d
    have him : pb (fun y ↦ Real.sqrt (clLSq y)) (fun y ↦ (clThetaLadder s y).im) x =
        (1 / (2 * Real.sqrt (clLSq x))) * pb clLSq (fun y ↦ (clThetaLadder s y).im) x :=
      pb_comp_left (fun y ↦ (clThetaLadder s y).im) hsq_d hL_d
    apply Complex.ext
    · rw [pbRC_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, pbRC_re, hre]
      field_simp; ring
    · rw [pbRC_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, pbRC_im, him]
      field_simp; ring
  have hH_L : pbRC (clHoH ω) (clThetaLadder s) x =
      ((1 / coordR x ^ 2 : ℝ) : ℂ) * pbRC clLSq (clThetaLadder s) x := by
    apply Complex.ext
    · rw [pbRC_re, hsc (hasFDerivAt_clThetaLadder_re_aux s hsin hL), Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, pbRC_re]; ring
    · rw [pbRC_im, hsc (hasFDerivAt_clThetaLadder_im_aux s x), Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, pbRC_im]; ring
  rw [hH_L, hsqrt_L, pbRC_sqrt_clLSq_clThetaLadder hsin hL hs]
  push_cast; ring

/-- The complex function `S_{r,θ}^s` is a constant of motion of the classical HO Hamiltonian:
`{H, S_{r,θ}^s} = 0` (for `r ≠ 0`, `sin θ ≠ 0`, `L² > 0`, `s² = 1`). -/
theorem pbRC_clHoH_clHoSym {ω s : ℝ} {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hL : 0 < clLSq x)
    (hs : s ^ 2 = 1) :
    pbRC (clHoH ω) (clHoSym ω s) x = 0 := by
  have hfun : clHoSym ω s = fun y ↦ clHoShift ω s y * clThetaLadder s y ^ 2 :=
    funext (clHoSym_def ω s)
  have hpow : pbRC (clHoH ω) (fun y ↦ clThetaLadder s y ^ 2) x =
      (2 : ℂ) * clThetaLadder s x * pbRC (clHoH ω) (clThetaLadder s) x := by
    simpa [Nat.cast_ofNat, pow_one] using pbRC_pow_right (clHoH ω)
      (hasFDerivAt_clThetaLadder_re_aux s hsin hL).differentiableAt
      (hasFDerivAt_clThetaLadder_im_aux s x).differentiableAt 2
  rw [hfun, pbRC_mul_right (clHoH ω)
    (differentiableAt_clHoShift_re hr hsin hs) (differentiableAt_clHoShift_im ω s hr hsin hL)
    (differentiableAt_clThetaLadder_sq_re s hsin hL)
    (differentiableAt_clThetaLadder_sq_im s hsin hL),
    hpow, pbRC_clHoH_clThetaLadder hr hsin hL hs, pbRC_clHoH_clHoShift hr hsin hL hs]
  push_cast; ring

/-- Angular-momentum ladder bracket `{√L², S_{r,θ}^s} = -2 i s S_{r,θ}^s`
(for `r ≠ 0`, `sin θ ≠ 0`, `L² > 0`, `s² = 1`). -/
theorem pbRC_sqrt_clLSq_clHoSym {ω s : ℝ} {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hL : 0 < clLSq x)
    (hs : s ^ 2 = 1) :
    pbRC (fun y ↦ Real.sqrt (clLSq y)) (clHoSym ω s) x =
      -Complex.I * (s : ℂ) * 2 * clHoSym ω s x := by
  have hL_d : DifferentiableAt ℝ clLSq x := (hasFDerivAt_clLSq hsin).differentiableAt
  have hsq_d : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (clLSq x))) (clLSq x) := by
    simpa [one_div] using Real.hasDerivAt_sqrt hL.ne'
  have hsh0 := pbRC_clLSq_clHoShift (ω := ω) hr hsin hL hs
  have hsh : pbRC (fun y ↦ Real.sqrt (clLSq y)) (clHoShift ω s) x = 0 := by
    have hre0 : pb clLSq (fun y ↦ (clHoShift ω s y).re) x = 0 := by
      simpa [pbRC_re] using congrArg Complex.re hsh0
    have him0 : pb clLSq (fun y ↦ (clHoShift ω s y).im) x = 0 := by
      simpa [pbRC_im] using congrArg Complex.im hsh0
    apply Complex.ext
    · rw [pbRC_re, Complex.zero_re]
      change pb (Real.sqrt ∘ clLSq) (fun y ↦ (clHoShift ω s y).re) x = 0
      rw [pb_comp_left (fun y ↦ (clHoShift ω s y).re) hsq_d hL_d, hre0, mul_zero]
    · rw [pbRC_im, Complex.zero_im]
      change pb (Real.sqrt ∘ clLSq) (fun y ↦ (clHoShift ω s y).im) x = 0
      rw [pb_comp_left (fun y ↦ (clHoShift ω s y).im) hsq_d hL_d, him0, mul_zero]
  have hpow : pbRC (fun y ↦ Real.sqrt (clLSq y)) (fun y ↦ clThetaLadder s y ^ 2) x =
      (2 : ℂ) * clThetaLadder s x * pbRC (fun y ↦ Real.sqrt (clLSq y)) (clThetaLadder s) x := by
    simpa [Nat.cast_ofNat, pow_one] using pbRC_pow_right (fun y ↦ Real.sqrt (clLSq y))
      (hasFDerivAt_clThetaLadder_re_aux s hsin hL).differentiableAt
      (hasFDerivAt_clThetaLadder_im_aux s x).differentiableAt 2
  have hfun : clHoSym ω s = fun y ↦ clHoShift ω s y * clThetaLadder s y ^ 2 :=
    funext (clHoSym_def ω s)
  rw [hfun, pbRC_mul_right (fun y ↦ Real.sqrt (clLSq y))
    (differentiableAt_clHoShift_re hr hsin hs) (differentiableAt_clHoShift_im ω s hr hsin hL)
    (differentiableAt_clThetaLadder_sq_re s hsin hL)
    (differentiableAt_clThetaLadder_sq_im s hsin hL),
    hpow, pbRC_sqrt_clLSq_clThetaLadder hsin hL hs, hsh]
  ring

/-- `L_z` Poisson-commutes with `S_{r,θ}^s`: `{L_z, S_{r,θ}^s} = 0`
(for `r ≠ 0`, `sin θ ≠ 0`, `L² > 0`, `s² = 1`). -/
theorem pbRC_clLz_clHoSym {ω s : ℝ} {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hL : 0 < clLSq x)
    (hs : s ^ 2 = 1) :
    pbRC clLz (clHoSym ω s) x = 0 := by
  have hpow : pbRC clLz (fun y ↦ clThetaLadder s y ^ 2) x =
      (2 : ℂ) * clThetaLadder s x * pbRC clLz (clThetaLadder s) x := by
    simpa [Nat.cast_ofNat, pow_one] using pbRC_pow_right clLz
      (hasFDerivAt_clThetaLadder_re_aux s hsin hL).differentiableAt
      (hasFDerivAt_clThetaLadder_im_aux s x).differentiableAt 2
  have hfun : clHoSym ω s = fun y ↦ clHoShift ω s y * clThetaLadder s y ^ 2 :=
    funext (clHoSym_def ω s)
  rw [hfun, pbRC_mul_right clLz
    (differentiableAt_clHoShift_re hr hsin hs) (differentiableAt_clHoShift_im ω s hr hsin hL)
    (differentiableAt_clThetaLadder_sq_re s hsin hL)
    (differentiableAt_clThetaLadder_sq_im s hsin hL),
    hpow, pbRC_clLz_clThetaLadder s hsin hL, pbRC_clLz_clHoShift hr hsin hL hs]
  ring

/-- Complex conjugation swaps `S_{r,θ}^+` and `S_{r,θ}^-`. -/
theorem clHoSym_conj (ω : ℝ) (x : PhaseSpace) : star (clHoSym ω 1 x) = clHoSym ω (-1) x := by
  have hsh : star (clHoShift ω 1 x) = clHoShift ω (-1) x := by
    apply Complex.ext
    · simp only [Complex.star_def, Complex.conj_re, clHoShift_def, clHoShiftParam_re]; ring
    · simp only [Complex.star_def, Complex.conj_im, clHoShift_def, clHoShiftParam_im]; ring
  have hth : star (clThetaLadder 1 x) = clThetaLadder (-1) x := by
    apply Complex.ext
    · simp only [Complex.star_def, Complex.conj_re, clThetaLadder_def, clThetaLadderParam_re]
    · simp only [Complex.star_def, Complex.conj_im, clThetaLadder_def, clThetaLadderParam_im]; ring
  rw [clHoSym_def, clHoSym_def, star_mul', star_pow, hsh, hth]

/-- Factorization product `S_{r,θ}^+ S_{r,θ}^- = (H² - ω² L²)(L² - L_z²)²`
(for `r ≠ 0`, `sin θ ≠ 0`). -/
theorem clHoSym_mul_neg (ω : ℝ) {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) :
    clHoSym ω 1 x * clHoSym ω (-1) x =
      (((clHoH ω x ^ 2 - ω ^ 2 * clLSq x) * (clLSq x - clLz x ^ 2) ^ 2 : ℝ) : ℂ) := by
  have hsh_conj : clHoShift ω (-1) x = star (clHoShift ω 1 x) := by
    apply Complex.ext
    · simp only [Complex.star_def, Complex.conj_re, clHoShift_def, clHoShiftParam_re]; ring
    · simp only [Complex.star_def, Complex.conj_im, clHoShift_def, clHoShiftParam_im]; ring
  have hsh_mul : clHoShift ω 1 x * clHoShift ω (-1) x =
      ((clHoH ω x ^ 2 - ω ^ 2 * clLSq x : ℝ) : ℂ) := by
    rw [hsh_conj, ← clHoShift_normSq (ω := ω) (s := 1) hr (by norm_num)]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re]; ring
    · simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_im]; ring
  rw [clHoSym_def, clHoSym_def]
  calc clHoShift ω 1 x * clThetaLadder 1 x ^ 2 * (clHoShift ω (-1) x * clThetaLadder (-1) x ^ 2)
    _ = (clHoShift ω 1 x * clHoShift ω (-1) x) * (clThetaLadder 1 x * clThetaLadder (-1) x) ^ 2 :=
      by ring
    _ = ((clHoH ω x ^ 2 - ω ^ 2 * clLSq x : ℝ) : ℂ) *
          ((clLSq x - clLz x ^ 2 : ℝ) : ℂ) ^ 2 := by
      rw [hsh_mul, clThetaLadder_mul_neg hsin]
    _ = (((clHoH ω x ^ 2 - ω ^ 2 * clLSq x) * (clLSq x - clLz x ^ 2) ^ 2 : ℝ) : ℂ) := by
      push_cast; ring

/-- Squared modulus of `S_{r,θ}^s`: `|S_{r,θ}^s|² = (H² - ω² L²)(L² - L_z²)²`
(for `r ≠ 0`, `sin θ ≠ 0`, `s² = 1`). -/
theorem clHoSym_normSq {ω s : ℝ} {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hs : s ^ 2 = 1) :
    (clHoSym ω s x).re ^ 2 + (clHoSym ω s x).im ^ 2 =
      (clHoH ω x ^ 2 - ω ^ 2 * clLSq x) * (clLSq x - clLz x ^ 2) ^ 2 := by
  have hth_sq : (clThetaLadder s x).re ^ 2 + (clThetaLadder s x).im ^ 2 =
      clLSq x - clLz x ^ 2 := by
    have h1 := clThetaLadder_normSq hsin
    rw [clThetaLadder_def, clThetaLadderParam_re, clThetaLadderParam_im] at h1 ⊢
    linear_combination h1 + (Real.sin (coordTheta x) * coordPtheta x) ^ 2 * hs
  have hmul : (clHoSym ω s x).re ^ 2 + (clHoSym ω s x).im ^ 2 =
      ((clHoShift ω s x).re ^ 2 + (clHoShift ω s x).im ^ 2) *
        ((clThetaLadder s x).re ^ 2 + (clThetaLadder s x).im ^ 2) ^ 2 := by
    rw [clHoSym_def, Complex.mul_re, Complex.mul_im, sq (clThetaLadder s x),
      Complex.mul_re, Complex.mul_im]
    ring
  rw [hmul, clHoShift_normSq hr hs, hth_sq]

/-! ### Polynomial Symmetries and Fradkin–Demkov Tensor -/

/-- Symmetric real polynomial symmetry `S_{r,θ} = (S_{r,θ}^+ + S_{r,θ}^-) / 2`. -/
noncomputable def clHoSymS (ω : ℝ) (x : PhaseSpace) : ℝ :=
  ((clHoSym ω 1 x + clHoSym ω (-1) x) / 2).re

/-- Antisymmetric real polynomial symmetry `A_{r,θ} = (S_{r,θ}^+ - S_{r,θ}^-) / (2 i √L²)`. -/
noncomputable def clHoSymA (ω : ℝ) (x : PhaseSpace) : ℝ :=
  ((clHoSym ω 1 x - clHoSym ω (-1) x) / (2 * Complex.I * (Real.sqrt (clLSq x) : ℂ))).re

/-- Component `Q_{ij} = p_i p_j + (ω² / 4) x_i x_j` of the classical Fradkin–Demkov tensor in
Cartesian phase-space coordinates. -/
noncomputable def fradkinDemkov (ω : ℝ) (i j : Fin 3) (y : PhaseSpace) : ℝ :=
  y.2 i * y.2 j + ω ^ 2 / 4 * y.1 i * y.1 j

theorem clHoSymS_def (ω : ℝ) (x : PhaseSpace) :
    clHoSymS ω x = ((clHoSym ω 1 x + clHoSym ω (-1) x) / 2).re := (rfl)
theorem clHoSymA_def (ω : ℝ) (x : PhaseSpace) :
    clHoSymA ω x =
      ((clHoSym ω 1 x - clHoSym ω (-1) x) / (2 * Complex.I * (Real.sqrt (clLSq x) : ℂ))).re :=
  (rfl)
theorem fradkinDemkov_def (ω : ℝ) (i j : Fin 3) (y : PhaseSpace) :
    fradkinDemkov ω i j y = y.2 i * y.2 j + ω ^ 2 / 4 * y.1 i * y.1 j := (rfl)

/-- `S_{r,θ}` equals the real part of `S_{r,θ}^+`. -/
theorem clHoSymS_eq_re (ω : ℝ) (x : PhaseSpace) : clHoSymS ω x = (clHoSym ω 1 x).re := by
  rw [clHoSymS_def, ← clHoSym_conj ω x]
  simp only [Complex.div_ofNat_re, Complex.add_re, Complex.star_def, Complex.conj_re]
  ring

/-- `A_{r,θ}` equals `Im(S_{r,θ}^+) / √L²`. -/
theorem clHoSymA_eq_im_div (ω : ℝ) (x : PhaseSpace) :
    clHoSymA ω x = (clHoSym ω 1 x).im / Real.sqrt (clLSq x) := by
  rw [clHoSymA_def, ← clHoSym_conj ω x]
  set z := clHoSym ω 1 x
  set l := Real.sqrt (clLSq x)
  by_cases hl : l = 0
  · simp [hl]
  · have hlC : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl
    have hnum : z - star z = 2 * Complex.I * (z.im : ℂ) := by
      apply Complex.ext
      · simp only [Complex.sub_re, Complex.star_def, Complex.conj_re, Complex.mul_re,
          Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im]; ring
      · simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.mul_im,
          Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]; ring
    have hdiv : (z - star z) / (2 * Complex.I * (l : ℂ)) = ((z.im / l : ℝ) : ℂ) := by
      rw [hnum, Complex.ofReal_div]
      field_simp [Complex.I_ne_zero, hlC]
    rw [hdiv, Complex.ofReal_re]

private theorem clThetaLadder_sq_re_eq {x : PhaseSpace} (hsin : Real.sin (coordTheta x) ≠ 0) :
    (clThetaLadder 1 x ^ 2).re = clLz x ^ 2 + clLSq x * Real.cos (2 * coordTheta x) := by
  rw [sq, Complex.mul_re, clThetaLadder_def, clThetaLadderParam_re, clThetaLadderParam_im,
    Real.cos_two_mul]
  have hsq : Real.sqrt (clLSq x) ^ 2 = clLSq x := Real.sq_sqrt (clLSq_nonneg x)
  have hL : coordPtheta x ^ 2 * Real.sin (coordTheta x) ^ 2 =
      clLSq x * Real.sin (coordTheta x) ^ 2 - clLz x ^ 2 := by
    rw [clLSq_def, clLz_def]; field_simp; ring
  have hsc := Real.sin_sq_add_cos_sq (coordTheta x)
  have hre : Real.sqrt (clLSq x) * Real.cos (coordTheta x) *
      (Real.sqrt (clLSq x) * Real.cos (coordTheta x)) =
      Real.sqrt (clLSq x) ^ 2 * Real.cos (coordTheta x) ^ 2 := by ring
  rw [hre, hsq]
  linear_combination -hL - clLSq x * hsc

private theorem clThetaLadder_sq_im_eq (x : PhaseSpace) :
    (clThetaLadder 1 x ^ 2).im =
      Real.sqrt (clLSq x) * coordPtheta x * Real.sin (2 * coordTheta x) := by
  rw [sq, Complex.mul_im, clThetaLadder_def, clThetaLadderParam_re, clThetaLadderParam_im,
    Real.sin_two_mul]
  ring

/-- Explicit spherical-coordinate expression for the fourth-degree polynomial symmetry `S_{r,θ}`
(for `r ≠ 0`, `sin θ ≠ 0`). -/
theorem clHoSymS_eq_spherical (ω : ℝ) {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) :
    clHoSymS ω x =
      ((2 * clLSq x - clHoH ω x * coordR x ^ 2) *
          (clLz x ^ 2 + clLSq x * Real.cos (2 * coordTheta x)) +
        2 * clLSq x * coordPr x * coordPtheta x * coordR x * Real.sin (2 * coordTheta x)) /
        coordR x ^ 2 := by
  rw [clHoSymS_eq_re, clHoSym_def, Complex.mul_re, clThetaLadder_sq_re_eq hsin,
    clThetaLadder_sq_im_eq, clHoShift_eq_explicit (s := 1) (by norm_num)]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im]
  have hsq : Real.sqrt (clLSq x) ^ 2 = clLSq x := Real.sq_sqrt (clLSq_nonneg x)
  field_simp
  linear_combination (2 * coordPr x * coordPtheta x * coordR x * Real.sin (2 * coordTheta x)) * hsq

/-- Fradkin–Demkov tensor representation of `S_{r,θ}`:
`S_{r,θ} = (L² - L_z²) H - 2 L² Q_{zz}` under `sphToCart` (for `r ≠ 0`, `sin θ ≠ 0`). -/
theorem clHoSymS_eq_fradkinDemkov (ω : ℝ) {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) :
    clHoSymS ω x =
      (clLSq x - clLz x ^ 2) * clHoH ω x - 2 * clLSq x * fradkinDemkov ω 2 2 (sphToCart x) := by
  rw [clHoSymS_eq_spherical ω hr hsin, fradkinDemkov_def, sphToCart_def, sphToCartPos_def,
    sphToCartMom_def]
  simp only [phaseVec_apply_two]
  rw [clHoH_def, clCentralH_def, clHoPotential_def, Real.cos_two_mul, Real.sin_two_mul]
  have hcos2 : Real.cos (coordTheta x) ^ 2 = 1 - Real.sin (coordTheta x) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (coordTheta x)]
  rw [clLSq_def, clLz_def]
  field_simp
  ring_nf
  simp only [hcos2]
  ring

/-- Explicit spherical-coordinate expression for the third-degree polynomial symmetry `A_{r,θ}`
(for `r ≠ 0`, `sin θ ≠ 0`, `L² > 0`). -/
theorem clHoSymA_eq_spherical (ω : ℝ) {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hL : 0 < clLSq x) :
    clHoSymA ω x =
      -(8 * clLz x ^ 2 * coordPr x * coordR x +
          8 * clLSq x * coordPr x * coordR x * Real.cos (2 * coordTheta x) +
          coordPtheta x * (-4 * clLSq x + 4 * coordPr x ^ 2 * coordR x ^ 2 + ω ^ 2 * coordR x ^ 4) *
            Real.sin (2 * coordTheta x)) / (4 * coordR x ^ 2) := by
  rw [clHoSymA_eq_im_div, clHoSym_def, Complex.mul_im, clThetaLadder_sq_re_eq hsin,
    clThetaLadder_sq_im_eq, clHoShift_eq_explicit (s := 1) (by norm_num)]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, clHoH_def, clCentralH_def, clHoPotential_def]
  have hsq_ne : Real.sqrt (clLSq x) ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  field_simp; ring

private theorem cartLx_sphToCart {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) :
    cartLx (sphToCart x) =
      -coordPtheta x * Real.sin (coordPhi x) -
        coordPphi x * (Real.cos (coordTheta x) / Real.sin (coordTheta x)) * Real.cos (coordPhi x) :=
  by
  rw [cartLx_eq, sphToCart_def, sphToCartPos_def, sphToCartMom_def]
  simp only [phaseVec_apply_one, phaseVec_apply_two]
  have hcos2 : Real.cos (coordTheta x) ^ 2 = 1 - Real.sin (coordTheta x) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (coordTheta x)]
  field_simp
  linear_combination -coordPtheta x * Real.sin (coordPhi x) * Real.sin (coordTheta x) * hcos2

private theorem cartLy_sphToCart {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) :
    cartLy (sphToCart x) =
      coordPtheta x * Real.cos (coordPhi x) -
        coordPphi x * (Real.cos (coordTheta x) / Real.sin (coordTheta x)) * Real.sin (coordPhi x) :=
  by
  rw [cartLy_eq, sphToCart_def, sphToCartPos_def, sphToCartMom_def]
  simp only [phaseVec_apply_zero, phaseVec_apply_two]
  have hcos2 : Real.cos (coordTheta x) ^ 2 = 1 - Real.sin (coordTheta x) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (coordTheta x)]
  field_simp
  linear_combination coordPtheta x * Real.cos (coordPhi x) * Real.sin (coordTheta x) * hcos2

/-- Fradkin–Demkov tensor representation of `A_{r,θ}`:
`A_{r,θ} = 2 (L_x Q_{yz} - L_y Q_{zx})` under `sphToCart`
(for `r ≠ 0`, `sin θ ≠ 0`, `L² > 0`). -/
theorem clHoSymA_eq_fradkinDemkov (ω : ℝ) {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hL : 0 < clLSq x) :
    clHoSymA ω x =
      2 * (cartLx (sphToCart x) * fradkinDemkov ω 1 2 (sphToCart x) -
        cartLy (sphToCart x) * fradkinDemkov ω 2 0 (sphToCart x)) := by
  set r := coordR x
  set θ := coordTheta x
  set φ := coordPhi x
  set pr := coordPr x
  set pθ := coordPtheta x
  set pφ := coordPphi x
  set A := pr * Real.sin θ + pθ / r * Real.cos θ
  set B := pφ / (r * Real.sin θ)
  set C := pr * Real.cos θ - pθ / r * Real.sin θ
  set D := ω ^ 2 / 4 * r ^ 2 * Real.sin θ * Real.cos θ
  have hQ12 : fradkinDemkov ω 1 2 (sphToCart x) = (A * C + D) * Real.sin φ + B * C * Real.cos φ :=
    by
    rw [fradkinDemkov_def, sphToCart_def, sphToCartPos_def, sphToCartMom_def]
    simp only [phaseVec_apply_one, phaseVec_apply_two]
    dsimp only [A, B, C, D, r, θ, φ, pr, pθ, pφ]
    ring
  have hQ20 : fradkinDemkov ω 2 0 (sphToCart x) = (A * C + D) * Real.cos φ - B * C * Real.sin φ :=
    by
    rw [fradkinDemkov_def, sphToCart_def, sphToCartPos_def, sphToCartMom_def]
    simp only [phaseVec_apply_zero, phaseVec_apply_two]
    dsimp only [A, B, C, D, r, θ, φ, pr, pθ, pφ]
    ring
  have hphi_comb :
      cartLx (sphToCart x) * fradkinDemkov ω 1 2 (sphToCart x) -
        cartLy (sphToCart x) * fradkinDemkov ω 2 0 (sphToCart x) =
      -(pθ * (A * C + D) + pφ * (Real.cos θ / Real.sin θ) * (B * C)) := by
    rw [cartLx_sphToCart hr hsin, cartLy_sphToCart hr hsin, hQ12, hQ20]
    have hphi := Real.sin_sq_add_cos_sq φ
    linear_combination -(pθ * (A * C + D) + pφ * (Real.cos θ / Real.sin θ) * (B * C)) * hphi
  rw [hphi_comb, clHoSymA_eq_spherical ω hr hsin hL, clLSq_def, clLz_def,
    Real.cos_two_mul, Real.sin_two_mul]
  dsimp only [A, B, C, D, r, θ, pr, pθ, pφ]
  have hr' : coordR x ≠ 0 := hr
  have hsin' : Real.sin (coordTheta x) ≠ 0 := hsin
  have hcos2 : Real.cos (coordTheta x) ^ 2 = 1 - Real.sin (coordTheta x) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (coordTheta x)]
  field_simp [hr', hsin']
  ring_nf
  simp only [hcos2]
  ring

/-- `S_{r,θ}` Poisson-commutes with `H`: `{H, S_{r,θ}} = 0`
(for `r ≠ 0`, `sin θ ≠ 0`, `L² > 0`). -/
theorem pb_clHoH_clHoSymS (ω : ℝ) {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hL : 0 < clLSq x) :
    pb (clHoH ω) (clHoSymS ω) x = 0 := by
  have hfun : clHoSymS ω = fun y ↦ (clHoSym ω 1 y).re := funext (clHoSymS_eq_re ω)
  rw [hfun, ← pbRC_re, pbRC_clHoH_clHoSym hr hsin hL (by norm_num), Complex.zero_re]

/-- `A_{r,θ}` Poisson-commutes with `H`: `{H, A_{r,θ}} = 0`
(for `r ≠ 0`, `sin θ ≠ 0`, `L² > 0`). -/
theorem pb_clHoH_clHoSymA (ω : ℝ) {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hL : 0 < clLSq x) :
    pb (clHoH ω) (clHoSymA ω) x = 0 := by
  have hfun : clHoSymA ω = fun y ↦ (clHoSym ω 1 y).im * (Real.sqrt (clLSq y))⁻¹ :=
    funext fun y ↦ by rw [clHoSymA_eq_im_div, div_eq_mul_inv]
  have him_d : DifferentiableAt ℝ (fun y ↦ (clHoSym ω 1 y).im) x :=
    differentiableAt_clHoSym_im hr hsin hL (by norm_num)
  have hL_d : DifferentiableAt ℝ clLSq x := (hasFDerivAt_clLSq hsin).differentiableAt
  have hsq_d : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (clLSq x))) (clLSq x) := by
    simpa [one_div] using Real.hasDerivAt_sqrt hL.ne'
  have hsq_L_d : DifferentiableAt ℝ (fun y ↦ Real.sqrt (clLSq y)) x :=
    hsq_d.differentiableAt.comp x hL_d
  have hsq_ne : Real.sqrt (clLSq x) ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  have hinv_d : DifferentiableAt ℝ (fun y ↦ (Real.sqrt (clLSq y))⁻¹) x :=
    (hasDerivAt_inv hsq_ne).differentiableAt.comp x hsq_L_d
  have hpb_im : pb (clHoH ω) (fun y ↦ (clHoSym ω 1 y).im) x = 0 := by
    rw [← pbRC_im, pbRC_clHoH_clHoSym hr hsin hL (by norm_num), Complex.zero_im]
  have hpb_L : pb (clHoH ω) clLSq x = 0 := by
    rw [pb_skew]
    change -pb clLSq (clCentralH (clHoPotential ω)) x = 0
    rw [pb_clLSq_clCentralH (hasDerivAt_clHoPotential ω (coordR x)) hr hsin, neg_zero]
  have hpb_sq : pb (clHoH ω) (fun y ↦ Real.sqrt (clLSq y)) x = 0 := by
    change pb (clHoH ω) (Real.sqrt ∘ clLSq) x = 0
    rw [pb_comp_right (clHoH ω) hsq_d hL_d, hpb_L, mul_zero]
  have hpb_inv : pb (clHoH ω) (fun y ↦ (Real.sqrt (clLSq y))⁻¹) x = 0 := by
    change pb (clHoH ω) (Inv.inv ∘ (fun y ↦ Real.sqrt (clLSq y))) x = 0
    rw [pb_comp_right (clHoH ω) (hasDerivAt_inv hsq_ne) hsq_L_d, hpb_sq, mul_zero]
  rw [hfun, pb_leibniz_right (clHoH ω) him_d hinv_d, hpb_im, hpb_inv]
  ring

/-! ### Source Discrepancy Counterexamples -/

private noncomputable def errataWitnessPoint : PhaseSpace :=
  (phaseVec 2 (Real.pi / 4) 0, phaseVec 1 1 1)

private theorem errataWitness_coords :
    coordR errataWitnessPoint = 2 ∧
    coordTheta errataWitnessPoint = Real.pi / 4 ∧
    coordPr errataWitnessPoint = 1 ∧
    coordPtheta errataWitnessPoint = 1 ∧
    coordPphi errataWitnessPoint = 1 ∧
    clLz errataWitnessPoint = 1 ∧
    Real.sin (coordTheta errataWitnessPoint) ^ 2 = 1 / 2 ∧
    clLSq errataWitnessPoint = 3 := by
  have hr : coordR errataWitnessPoint = 2 := by simp [errataWitnessPoint]
  have hth : coordTheta errataWitnessPoint = Real.pi / 4 := by simp [errataWitnessPoint]
  have hpr : coordPr errataWitnessPoint = 1 := by simp [errataWitnessPoint]
  have hpt : coordPtheta errataWitnessPoint = 1 := by simp [errataWitnessPoint]
  have hpp : coordPphi errataWitnessPoint = 1 := by simp [errataWitnessPoint]
  have hLz : clLz errataWitnessPoint = 1 := by rw [clLz_def, hpp]
  have hsin2 : Real.sin (coordTheta errataWitnessPoint) ^ 2 = 1 / 2 := by
    rw [hth, Real.sin_pi_div_four]; ring_nf; norm_num
  have hL : clLSq errataWitnessPoint = 3 := by
    rw [clLSq_def, hpt, hpp, hsin2]; norm_num
  exact ⟨hr, hth, hpr, hpt, hpp, hLz, hsin2, hL⟩

/-- Counterexample showing `A_{r,θ}` disagrees with the compiled TeX expression on lines 991–992
of `KC_HO_17may23.tex` (where a `%` comment drops `r cos(2θ) +`) on an intended-domain point with
`ω > 0`, `r > 0`, `θ ∈ (0, π)`, and nonzero momenta `p_r, p_θ, p_φ`. -/
theorem not_clHoSymA_eq_compiled_line991 :
    ∃ (ω : ℝ) (x : PhaseSpace),
      0 < ω ∧ 0 < coordR x ∧ 0 < coordTheta x ∧ coordTheta x < Real.pi ∧
      coordPr x ≠ 0 ∧ coordPtheta x ≠ 0 ∧ coordPphi x ≠ 0 ∧
      clHoSymA ω x ≠
        (8 * clLz x ^ 2 * coordPr x * coordR x +
          8 * clLSq x * coordPr x * coordPtheta x *
            (-4 * clLSq x + 4 * coordPr x ^ 2 * coordR x ^ 2 + ω ^ 2 * coordR x ^ 4) *
            Real.sin (2 * coordTheta x)) / (4 * coordR x ^ 2) := by
  refine ⟨2, errataWitnessPoint, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals obtain ⟨hr, hth, hpr, hpt, hpp, hLz, hsin2, hL⟩ := errataWitness_coords
  · linarith
  · rw [hth]; positivity
  · rw [hth]; linarith [Real.pi_pos]
  · rw [hpr]; norm_num
  · rw [hpt]; norm_num
  · rw [hpp]; norm_num
  · have hsin : Real.sin (coordTheta errataWitnessPoint) ≠ 0 := by
      intro h0; rw [h0] at hsin2; norm_num at hsin2
    rw [clHoSymA_eq_spherical 2 (by linarith) hsin (by linarith), hr, hth, hpr, hpt, hLz, hL]
    have h2 : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
    rw [h2, Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num

/-- Counterexample showing `A_{r,θ}` also has the opposite sign to the uncommented lines 991–992
formula of `KC_HO_17may23.tex` on an intended-domain point with `ω > 0`, `r > 0`, `θ ∈ (0, π)`,
and nonzero momenta `p_r, p_θ, p_φ`. -/
theorem not_clHoSymA_eq_neg_line991 :
    ∃ (ω : ℝ) (x : PhaseSpace),
      0 < ω ∧ 0 < coordR x ∧ 0 < coordTheta x ∧ coordTheta x < Real.pi ∧
      coordPr x ≠ 0 ∧ coordPtheta x ≠ 0 ∧ coordPphi x ≠ 0 ∧
      clHoSymA ω x ≠
        (8 * clLz x ^ 2 * coordPr x * coordR x +
          8 * clLSq x * coordPr x * coordR x * Real.cos (2 * coordTheta x) +
          coordPtheta x *
            (-4 * clLSq x + 4 * coordPr x ^ 2 * coordR x ^ 2 + ω ^ 2 * coordR x ^ 4) *
            Real.sin (2 * coordTheta x)) / (4 * coordR x ^ 2) := by
  refine ⟨2, errataWitnessPoint, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals obtain ⟨hr, hth, hpr, hpt, hpp, hLz, hsin2, hL⟩ := errataWitness_coords
  · linarith
  · rw [hth]; positivity
  · rw [hth]; linarith [Real.pi_pos]
  · rw [hpr]; norm_num
  · rw [hpt]; norm_num
  · rw [hpp]; norm_num
  · have hsin : Real.sin (coordTheta errataWitnessPoint) ≠ 0 := by
      intro h0; rw [h0] at hsin2; norm_num at hsin2
    rw [clHoSymA_eq_spherical 2 (by linarith) hsin (by linarith), hr, hth, hpr, hpt, hLz, hL]
    have h2 : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
    rw [h2, Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num

/-- Counterexample showing `Σ_r^+` disagrees with line 1305 of `KC_HO_17may23.tex` (which omits the
factor `1 / r` in the imaginary part) on an intended-domain point with `r = 2`, `ω > 0`,
`θ ∈ (0, π)`, and nonzero momenta `p_r, p_θ, p_φ`. -/
theorem not_clHoShift_eq_line1305 :
    ∃ (ω : ℝ) (x : PhaseSpace),
      0 < ω ∧ 0 < coordR x ∧ 0 < coordTheta x ∧ coordTheta x < Real.pi ∧
      coordPr x ≠ 0 ∧ coordPtheta x ≠ 0 ∧ coordPphi x ≠ 0 ∧
      clHoShift ω 1 x ≠
        -2 * Complex.I * ((Real.sqrt (clLSq x) : ℝ) : ℂ) * ((coordPr x : ℝ) : ℂ) +
          ((-clHoH ω x + 2 * clLSq x / coordR x ^ 2 : ℝ) : ℂ) := by
  refine ⟨2, errataWitnessPoint, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals obtain ⟨hr, hth, hpr, hpt, hpp, _, _, hL⟩ := errataWitness_coords
  · linarith
  · rw [hth]; positivity
  · rw [hth]; linarith [Real.pi_pos]
  · rw [hpr]; norm_num
  · rw [hpt]; norm_num
  · rw [hpp]; norm_num
  · intro heq
    have him := congrArg Complex.im heq
    rw [clHoShift_eq_explicit (s := 1) (by norm_num)] at him
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.neg_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.re_ofNat,
      Complex.im_ofNat] at him
    rw [hr, hpr, hL] at him
    have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith

/-- Counterexample showing `Λ_r^+` disagrees with line 1346 of `KC_HO_17may23.tex` (which writes
`-i (ω / 2) p_r` in place of `+i ω r p_r`) on an intended-domain point with `ω > 0`, `r > 0`,
`θ ∈ (0, π)`, and nonzero momenta `p_r, p_θ, p_φ`. -/
theorem not_clHoLadder_eq_line1346 :
    ∃ (ω : ℝ) (x : PhaseSpace),
      0 < ω ∧ 0 < coordR x ∧ 0 < coordTheta x ∧ coordTheta x < Real.pi ∧
      coordPr x ≠ 0 ∧ coordPtheta x ≠ 0 ∧ coordPphi x ≠ 0 ∧
      clHoLadder ω 1 x ≠
        -Complex.I * ((ω / 2 * coordPr x : ℝ) : ℂ) +
          ((clHoH ω x - ω ^ 2 / 2 * coordR x ^ 2 : ℝ) : ℂ) := by
  refine ⟨2, errataWitnessPoint, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals obtain ⟨hr, hth, hpr, hpt, hpp, _, _, _⟩ := errataWitness_coords
  · linarith
  · rw [hth]; positivity
  · rw [hth]; linarith [Real.pi_pos]
  · rw [hpr]; norm_num
  · rw [hpt]; norm_num
  · rw [hpp]; norm_num
  · intro heq
    have him := congrArg Complex.im heq
    rw [clHoLadder_eq_explicit (s := 1) (by norm_num)] at him
    simp only [Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.neg_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at him
    rw [hr, hpr] at him
    norm_num at him

/-- Counterexample showing `Σ_{r,ℓ}^+ ≠ a_ℓ^+ b_ℓ^-` (correcting the factor-order typo
`a_ℓ^± b_ℓ^∓` on line 1304 of `KC_HO_17may23.tex`). -/
theorem not_clHoShift_eq_line1304 :
    ¬ ∀ ω l x, clHoShiftParam ω 1 l x = clHoA ω 1 l x * clHoB ω (-1) l x := by
  intro h
  have hre := congrArg Complex.re (h 2 1 errataWitnessPoint)
  obtain ⟨hr, _, hpr, _, _, _, _, _⟩ := errataWitness_coords
  simp only [clHoShiftParam_re, Complex.mul_re, clHoA_re, clHoA_im, clHoB_re, clHoB_im,
    hr, hpr] at hre
  norm_num at hre

/-- Counterexample showing `Λ_{ℓ,r}^+ ≠ a_ℓ^+ b_ℓ^+` (correcting the factor-sign typo
`a^± b^±` on line 1345 of `KC_HO_17may23.tex`). -/
theorem not_clHoLadder_eq_line1345 :
    ¬ ∀ ω l x, clHoLadderParam ω 1 l x = clHoA ω 1 l x * clHoB ω 1 l x := by
  intro h
  have hre := congrArg Complex.re (h 2 1 errataWitnessPoint)
  obtain ⟨hr, _, hpr, _, _, _, _, _⟩ := errataWitness_coords
  simp only [clHoLadderParam_re, Complex.mul_re, clHoA_re, clHoA_im, clHoB_re, clHoB_im,
    hr, hpr] at hre
  norm_num at hre

/-! ### Non-Vacuity Witness -/

/-- Non-vacuity witness showing the regularity, sign, and angular-momentum hypotheses of
Section 5.2 are jointly satisfiable on `PhaseSpace`. -/
theorem clHo_witness :
    ∃ x : PhaseSpace, 0 < coordR x ∧ 0 < Real.sin (coordTheta x) ∧ coordPr x < 0 ∧
      0 < coordPtheta x ∧ 0 < coordPphi x ∧ 0 < clLSq x ∧ coordPphi x ^ 2 < clLSq x := by
  refine ⟨(phaseVec 1 (Real.pi / 4) 0, phaseVec (-1) 1 1), ?_⟩
  have hsin : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hsin2 : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [hsin, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hL : clLSq (phaseVec 1 (Real.pi / 4) 0, phaseVec (-1) 1 1) = 3 := by
    rw [clLSq_def]; simp only [coordPtheta_apply, coordPphi_apply, coordTheta_apply,
      phaseVec_apply_one, phaseVec_apply_two, hsin2]; norm_num
  refine ⟨by simp, ?_, by simp, by simp, by simp, by rw [hL]; norm_num, by rw [hL]; simp⟩
  rw [coordTheta_apply, phaseVec_apply_one, hsin]; positivity

end Papers.arxiv_2305_10147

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
public import TauCeti.Geometry.Symplectic.Hamiltonian.CentralForce
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Classical Kepler–Coulomb System: Shift and Ladder Functions

This module formalizes the classical radial factorization, shift functions, complex symmetries,
and dilation-exponential ladder functions of the three-dimensional Kepler–Coulomb (KC) system in
spherical canonical coordinates on `Papers.arxiv_2305_10147.PhaseSpace`.

## Main declarations

* `Papers.arxiv_2305_10147.clKcPotential`, `Papers.arxiv_2305_10147.clKcH`,
  `Papers.arxiv_2305_10147.clKcHReduced`, `Papers.arxiv_2305_10147.hasFDerivAt_clKcH`,
  `Papers.arxiv_2305_10147.hasDerivAt_clKcHReduced_l`,
  `Papers.arxiv_2305_10147.hasFDerivAt_sqrt_clLSq`: classical Kepler–Coulomb potential
  `-k / r`, full and reduced Hamiltonians, parameter derivative, and Fréchet gradients.
* `Papers.arxiv_2305_10147.clKcShiftParam`, `Papers.arxiv_2305_10147.clKcShift`,
  `Papers.arxiv_2305_10147.clKcShiftParam_mul_neg`, `Papers.arxiv_2305_10147.clKcShift_normSq`,
  `Papers.arxiv_2305_10147.pbRC_clKcH_clKcShiftParam`,
  `Papers.arxiv_2305_10147.pbRC_clLz_clKcShift`,
  `Papers.arxiv_2305_10147.pbRC_clLSq_clKcShift`: radial shift functions `\Sigma^\pm_{r,\ell}` and
  their factorization and Poisson-bracket laws.
* `Papers.arxiv_2305_10147.clKcSym`, `Papers.arxiv_2305_10147.pbRC_clKcH_clKcSym`,
  `Papers.arxiv_2305_10147.pbRC_sqrt_clLSq_clKcSym`,
  `Papers.arxiv_2305_10147.pbRC_clLz_clKcSym`, `Papers.arxiv_2305_10147.clKcSym_conj`,
  `Papers.arxiv_2305_10147.clKcSym_mul_neg`, `Papers.arxiv_2305_10147.clKcSym_normSq`,
  `Papers.arxiv_2305_10147.differentiableAt_clKcSym_re`,
  `Papers.arxiv_2305_10147.differentiableAt_clKcSym_im`: complex KC symmetries
  `\mathcal{S}^\pm_{r,\theta}` and their algebra and regularity.
* `Papers.arxiv_2305_10147.clKcDilationFactor`, `Papers.arxiv_2305_10147.clKcLadderPre`,
  `Papers.arxiv_2305_10147.clKcLadder`, `Papers.arxiv_2305_10147.clKcFreq`,
  `Papers.arxiv_2305_10147.clKcLadder_conj`, `Papers.arxiv_2305_10147.clKcLadder_normSq`,
  `Papers.arxiv_2305_10147.pbRC_clKcH_clKcLadder`,
  `Papers.arxiv_2305_10147.pbC_clKcLadder_pos_neg`,
  `Papers.arxiv_2305_10147.pbRC_clLz_clKcLadder`,
  `Papers.arxiv_2305_10147.pbRC_clLSq_clKcLadder`,
  `Papers.arxiv_2305_10147.differentiableAt_clKcLadder_re`,
  `Papers.arxiv_2305_10147.differentiableAt_clKcLadder_im`: classical KC radial ladder functions
  `\Lambda^\pm_r`, frequency `\alpha(H) = 4 (-H) \sqrt{-H} / k`, modulus identity, and
  Poisson-bracket algebra.
* `Papers.arxiv_2305_10147.clKc_witness`: concrete bound Kepler–Coulomb phase-space witness.

## Source correspondence

Formalizes Section 5.2 and the radial ladder modulus identity of Section 6 (item (3))
from `arXiv:2305.10147v1`.

## Formalization Notes

None (see `ClassicalKCRungeLenz.lean` for Section 5.2 polynomial-symmetry and ladder-bracket
errata counterexamples).
-/

public section

namespace Papers.arxiv_2305_10147

open scoped InnerProductSpace Real Topology

/-! ### 1. Classical KC Hamiltonian and Radial Shift Functions -/

/-- The classical Kepler–Coulomb central potential `V(r) = -k / r`. -/
noncomputable def clKcPotential (k : ℝ) (r : ℝ) : ℝ := -k / r

/-- The classical Kepler–Coulomb Hamiltonian `H = p_r² - k / r + L² / r²`. -/
noncomputable def clKcH (k : ℝ) (x : PhaseSpace) : ℝ := clCentralH (clKcPotential k) x

/-- The reduced radial Kepler–Coulomb Hamiltonian `H_ℓ = p_r² - k / r + ℓ² / r²`. -/
noncomputable def clKcHReduced (k l : ℝ) (x : PhaseSpace) : ℝ :=
  clCentralHReduced (clKcPotential k) l x

/-- The parameterized radial shift function
`\Sigma^s_{r,\ell} = -i s p_r + \ell / r - k / (2 \ell)` (with `s = ±1`). -/
noncomputable def clKcShiftParam (k s l : ℝ) (x : PhaseSpace) : ℂ :=
  -Complex.I * ((s * coordPr x : ℝ) : ℂ) + ((l / coordR x - k / (2 * l) : ℝ) : ℂ)

/-- The radial shift function `\Sigma^s_r` evaluated at `\ell = \sqrt{L²}` on phase space. -/
noncomputable def clKcShift (k s : ℝ) (x : PhaseSpace) : ℂ :=
  clKcShiftParam k s (Real.sqrt (clLSq x)) x

theorem clKcPotential_def (k r : ℝ) : clKcPotential k r = -k / r := (rfl)
theorem clKcH_def (k : ℝ) (x : PhaseSpace) : clKcH k x = clCentralH (clKcPotential k) x := (rfl)
theorem clKcHReduced_def (k l : ℝ) (x : PhaseSpace) :
    clKcHReduced k l x = clCentralHReduced (clKcPotential k) l x := (rfl)
theorem clKcShiftParam_def (k s l : ℝ) (x : PhaseSpace) :
    clKcShiftParam k s l x =
      -Complex.I * ((s * coordPr x : ℝ) : ℂ) + ((l / coordR x - k / (2 * l) : ℝ) : ℂ) := (rfl)
theorem clKcShift_def (k s : ℝ) (x : PhaseSpace) :
    clKcShift k s x = clKcShiftParam k s (Real.sqrt (clLSq x)) x := (rfl)

@[simp] theorem clKcShiftParam_re (k s l : ℝ) (x : PhaseSpace) :
    (clKcShiftParam k s l x).re = l / coordR x - k / (2 * l) := by
  rw [clKcShiftParam_def, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re]; ring

@[simp] theorem clKcShiftParam_im (k s l : ℝ) (x : PhaseSpace) :
    (clKcShiftParam k s l x).im = -(s * coordPr x) := by
  rw [clKcShiftParam_def, Complex.add_im, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_im]; ring

@[simp] theorem clKcShift_re (k s : ℝ) (x : PhaseSpace) :
    (clKcShift k s x).re = Real.sqrt (clLSq x) / coordR x - k / (2 * Real.sqrt (clLSq x)) := by
  rw [clKcShift_def, clKcShiftParam_re]

@[simp] theorem clKcShift_im (k s : ℝ) (x : PhaseSpace) :
    (clKcShift k s x).im = -(s * coordPr x) := by
  rw [clKcShift_def, clKcShiftParam_im]

/-- Fréchet derivative of `clKcH k` in `gradCLM` form away from `r = 0` and `sin θ = 0`. -/
theorem hasFDerivAt_clKcH (k : ℝ) {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) :
    HasFDerivAt (clKcH k) (gradCLM (k / coordR x ^ 2 - 2 * clLSq x / coordR x ^ 3)
      (-2 * coordPphi x ^ 2 * Real.cos (coordTheta x) /
        (coordR x ^ 2 * Real.sin (coordTheta x) ^ 3)) 0 (2 * coordPr x)
      (2 * coordPtheta x / coordR x ^ 2)
      (2 * coordPphi x / (coordR x ^ 2 * Real.sin (coordTheta x) ^ 2))) x :=
  hasFDerivAt_clCentralH (TauCeti.hasDerivAt_kepler_potential k hr) hr hsin

/-- Parameter derivative of the reduced radial Kepler–Coulomb Hamiltonian `H_ℓ` with respect to
`ℓ`: `∂H_ℓ/∂ℓ = 2 ℓ / r²`. -/
theorem hasDerivAt_clKcHReduced_l (k l : ℝ) (x : PhaseSpace) :
    HasDerivAt (fun l' ↦ clKcHReduced k l' x) (2 * l / coordR x ^ 2) l :=
  hasDerivAt_clCentralHReduced_l (clKcPotential k) l x

/-- Factorization of the reduced Kepler–Coulomb Hamiltonian by `\Sigma^\pm_{r,\ell}`:
`\Sigma^+_{r,\ell} \Sigma^-_{r,\ell} = H_\ell + k² / (4 \ell²)` for `r ≠ 0` and `\ell ≠ 0`. -/
theorem clKcShiftParam_mul_neg (k l : ℝ) {x : PhaseSpace} (hr : coordR x ≠ 0) (hl : l ≠ 0) :
    clKcShiftParam k 1 l x * clKcShiftParam k (-1) l x =
      ((clKcHReduced k l x + k ^ 2 / (4 * l ^ 2) : ℝ) : ℂ) := by
  apply Complex.ext
  · simp only [Complex.mul_re, clKcShiftParam_re, clKcShiftParam_im, Complex.ofReal_re,
      clKcHReduced_def, clCentralHReduced_def, clKcPotential_def]
    field_simp; ring
  · simp only [Complex.mul_im, clKcShiftParam_re, clKcShiftParam_im, Complex.ofReal_im]; ring

/-- Squared modulus of the radial shift function `\Sigma^s_r` for `r ≠ 0`, `L² > 0`, and `s² = 1`:
`|\Sigma^s_r|² = H + k² / (4 L²)`. -/
theorem clKcShift_normSq (k : ℝ) {s : ℝ} {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hL : 0 < clLSq x) (hs : s ^ 2 = 1) :
    (clKcShift k s x).re ^ 2 + (clKcShift k s x).im ^ 2 =
      clKcH k x + k ^ 2 / (4 * clLSq x) := by
  have hl_ne : Real.sqrt (clLSq x) ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  have hsq : Real.sqrt (clLSq x) ^ 2 = clLSq x := Real.sq_sqrt hL.le
  simp only [clKcShift_re, clKcShift_im, clKcH_def, clCentralH_def, clKcPotential_def]
  have h1 : (Real.sqrt (clLSq x) / coordR x - k / (2 * Real.sqrt (clLSq x))) ^ 2 +
      (-(s * coordPr x)) ^ 2 =
      Real.sqrt (clLSq x) ^ 2 / coordR x ^ 2 - k / coordR x +
        k ^ 2 / (4 * Real.sqrt (clLSq x) ^ 2) + s ^ 2 * coordPr x ^ 2 := by
    field_simp; ring
  rw [h1, hsq, hs]; ring

private theorem hasDerivAt_const_div_two_mul (k : ℝ) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ k / (2 * t)) (-k / (2 * u ^ 2)) u := by
  have h := (hasDerivAt_inv hu).const_mul (k / 2)
  have hfn : (fun t : ℝ ↦ k / (2 * t)) = fun t ↦ (k / 2) * t⁻¹ := by ext t; ring
  rw [hfn]
  convert h using 1
  field_simp

private theorem hasDerivAt_sqrt_neg {E : ℝ} (hE : E < 0) :
    HasDerivAt (fun t : ℝ ↦ Real.sqrt (-t)) (-1 / (2 * Real.sqrt (-E))) E := by
  have h := (Real.hasDerivAt_sqrt (neg_pos.mpr hE).ne').comp E (hasDerivAt_neg E)
  have hfn : (fun t : ℝ ↦ Real.sqrt (-t)) = Real.sqrt ∘ Neg.neg := rfl
  rw [hfn]
  convert h using 1
  ring

private theorem hasFDerivAt_clKcShiftParam_re (k s l : ℝ) {x : PhaseSpace} (hr : coordR x ≠ 0) :
    HasFDerivAt (fun y ↦ (clKcShiftParam k s l y).re)
      (gradCLM (-l / coordR x ^ 2) 0 0 0 0 0) x := by
  have hfun : (fun y ↦ (clKcShiftParam k s l y).re) = fun y ↦ l / coordR y - k / (2 * l) := by
    ext y; exact clKcShiftParam_re k s l y
  rw [hfun]
  have hd : HasDerivAt (fun r : ℝ ↦ l / r - k / (2 * l)) (-l / coordR x ^ 2) (coordR x) := by
    have hsub := ((hasDerivAt_inv hr).const_mul l).sub_const (k / (2 * l))
    have hfn : (fun r : ℝ ↦ l / r - k / (2 * l)) = fun r ↦ l * r⁻¹ - k / (2 * l) := by
      ext r; rw [div_eq_mul_inv]
    rw [hfn]
    convert hsub using 1
    field_simp
  simpa [mul_zero, mul_one] using hasFDerivAt_gradCLM_comp_real hd (hasFDerivAt_coordR x)

private theorem hasFDerivAt_clKcShiftParam_im (k s l : ℝ) (x : PhaseSpace) :
    HasFDerivAt (fun y ↦ (clKcShiftParam k s l y).im) (gradCLM 0 0 0 (-s) 0 0) x := by
  have hfun : (fun y ↦ (clKcShiftParam k s l y).im) = fun y ↦ (-s) * coordPr y := by
    ext y; rw [clKcShiftParam_im]; ring
  rw [hfun]
  have hd : HasDerivAt (fun p : ℝ ↦ (-s) * p) (-s) (coordPr x) := by
    simpa using (hasDerivAt_id (coordPr x)).const_mul (-s)
  simpa [mul_zero, mul_one] using hasFDerivAt_gradCLM_comp_real hd (hasFDerivAt_coordPr x)

/-- Shift Poisson bracket of `H` with `\Sigma^s_{r,\ell}` on `L² = \ell²` (for `r ≠ 0`,
`sin θ ≠ 0`, `\ell ≠ 0`, `s² = 1`): `{H, \Sigma^s_{r,\ell}} = i s (2 \ell / r²) \Sigma^s_{r,\ell}`.
-/
theorem pbRC_clKcH_clKcShiftParam (k : ℝ) {s l : ℝ} {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hl : l ≠ 0)
    (hL : clLSq x = l ^ 2) (hs : s ^ 2 = 1) :
    pbRC (clKcH k) (clKcShiftParam k s l) x =
      Complex.I * (s : ℂ) * ((2 * l / coordR x ^ 2 : ℝ) : ℂ) * clKcShiftParam k s l x := by
  have hre : pb (clKcH k) (fun y ↦ (clKcShiftParam k s l y).re) x =
      2 * l * coordPr x / coordR x ^ 2 := by
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clKcH k hr hsin) (hasFDerivAt_clKcShiftParam_re k s l hr)]
    ring
  have him : pb (clKcH k) (fun y ↦ (clKcShiftParam k s l y).im) x =
      -s * (k / coordR x ^ 2 - 2 * l ^ 2 / coordR x ^ 3) := by
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clKcH k hr hsin) (hasFDerivAt_clKcShiftParam_im k s l x),
      hL]; ring
  apply Complex.ext
  · rw [pbRC_re, hre]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, clKcShiftParam_re, clKcShiftParam_im]
    field_simp
    linear_combination (-4 * l ^ 2 * coordR x * coordPr x) * hs
  · rw [pbRC_im, him]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, clKcShiftParam_re, clKcShiftParam_im]
    field_simp; ring

/-- Fréchet derivative of `√L²` in `gradCLM` form for `sin θ ≠ 0` and `L² > 0`. -/
theorem hasFDerivAt_sqrt_clLSq {x : PhaseSpace}
    (hsin : Real.sin (coordTheta x) ≠ 0) (hL : 0 < clLSq x) :
    HasFDerivAt (fun y ↦ Real.sqrt (clLSq y))
      (gradCLM 0
        ((-coordPphi x ^ 2 * Real.cos (coordTheta x) / Real.sin (coordTheta x) ^ 3) /
          Real.sqrt (clLSq x)) 0
        0 (coordPtheta x / Real.sqrt (clLSq x))
        ((coordPphi x / Real.sin (coordTheta x) ^ 2) / Real.sqrt (clLSq x))) x := by
  have hne : Real.sqrt (clLSq x) ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  have hsd : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (clLSq x))) (clLSq x) := by
    simpa [one_div] using Real.hasDerivAt_sqrt hL.ne'
  refine (hasFDerivAt_gradCLM_comp_real hsd (hasFDerivAt_clLSq hsin)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [gradCLM_apply]; field_simp; ring

private theorem hasFDerivAt_clKcShift_re (k s : ℝ) {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hL : 0 < clLSq x) :
    HasFDerivAt (fun y ↦ (clKcShift k s y).re)
      (gradCLM (-Real.sqrt (clLSq x) / coordR x ^ 2)
        ((1 / coordR x + k / (2 * clLSq x)) *
          ((-coordPphi x ^ 2 * Real.cos (coordTheta x) / Real.sin (coordTheta x) ^ 3) /
            Real.sqrt (clLSq x))) 0
        0 ((1 / coordR x + k / (2 * clLSq x)) * (coordPtheta x / Real.sqrt (clLSq x)))
        ((1 / coordR x + k / (2 * clLSq x)) *
          ((coordPphi x / Real.sin (coordTheta x) ^ 2) / Real.sqrt (clLSq x)))) x := by
  have hl_ne : Real.sqrt (clLSq x) ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  have hsq : Real.sqrt (clLSq x) ^ 2 = clLSq x := Real.sq_sqrt hL.le
  have hfun : (fun y ↦ (clKcShift k s y).re) =
      fun y ↦ Real.sqrt (clLSq y) / coordR y - k / (2 * Real.sqrt (clLSq y)) := by
    ext y; exact clKcShift_re k s y
  rw [hfun]
  have h1 := hasFDerivAt_gradCLM_div (hasFDerivAt_sqrt_clLSq hsin hL) (hasFDerivAt_coordR x) hr
  have h2 := hasFDerivAt_gradCLM_comp_real (hasDerivAt_const_div_two_mul k hl_ne)
    (hasFDerivAt_sqrt_clLSq hsin hL)
  refine (h1.sub h2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [sub_apply, gradCLM_apply]
  rw [hsq]
  have hL_ne : clLSq x ≠ 0 := hL.ne'
  field_simp; ring

private theorem hasFDerivAt_clKcShift_im (k s : ℝ) (x : PhaseSpace) :
    HasFDerivAt (fun y ↦ (clKcShift k s y).im) (gradCLM 0 0 0 (-s) 0 0) x := by
  have hfun : (fun y ↦ (clKcShift k s y).im) = fun y ↦ (clKcShiftParam k s 0 y).im := by
    ext y; simp [clKcShift_im, clKcShiftParam_im]
  rw [hfun]; exact hasFDerivAt_clKcShiftParam_im k s 0 x

private theorem pb_clLz_eq_zero_of_independent {F : PhaseSpace → ℝ} {x : PhaseSpace}
    (hind : ∀ c : ℝ, F (x.1 + phaseVec 0 0 c, x.2) = F x) :
    pb clLz F x = 0 := by
  rw [pb_def, TauCeti.SymplecticForm.poissonBracket_eq_neg_fderiv]
  have hX : (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).hamiltonianVectorField
      clLz x = (phaseVec 0 0 1, phaseVec 0 0 0) := by
    have hcl := hasFDerivAt_clLz x
    rw [gradCLM_def] at hcl
    rw [TauCeti.stdSymplecticForm_hamiltonianVectorField hcl, phaseVec_neg]; simp
  rw [hX, neg_eq_zero]
  by_cases hd : DifferentiableAt ℝ F x
  · set v : PhaseSpace := (phaseVec 0 0 1, phaseVec 0 0 0)
    have hconst : (fun t : ℝ ↦ F (x + t • v)) = fun _ ↦ F x := by
      ext t
      have hv : x + t • v = (x.1 + phaseVec 0 0 t, x.2) := by
        ext i <;> simp [v, phaseVec_smul]
      rw [hv, hind t]
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have h0 : x + (0 : ℝ) • v = x := by simp
    have hcomp : HasDerivAt (fun t : ℝ ↦ F (x + t • v)) (fderiv ℝ F x v) 0 := by
      have hfd : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • v) := by
        rw [h0]; exact hd.hasFDerivAt
      exact hfd.comp_hasDerivAt 0 hline
    rw [hconst] at hcomp
    exact hcomp.unique (hasDerivAt_const (0 : ℝ) (F x))
  · rw [fderiv_zero_of_not_differentiableAt hd, zero_apply]

/-- `L_z` Poisson-commutes with the radial shift function `\Sigma^s_r`: `{L_z, \Sigma^s_r} = 0`. -/
theorem pbRC_clLz_clKcShift (k s : ℝ) (x : PhaseSpace) :
    pbRC clLz (clKcShift k s) x = 0 := by
  have hre : pb clLz (fun y ↦ (clKcShift k s y).re) x = 0 := by
    apply pb_clLz_eq_zero_of_independent
    intro c
    simp [clKcShift_re, clLSq_def, coordR_def, coordTheta_def, coordPtheta_def, coordPphi_def]
  have him : pb clLz (fun y ↦ (clKcShift k s y).im) x = 0 := by
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clLz x) (hasFDerivAt_clKcShift_im k s x)]; ring
  exact Complex.ext (by rw [pbRC_re, hre, Complex.zero_re]) (by rw [pbRC_im, him, Complex.zero_im])

/-- `L²` Poisson-commutes with the radial shift function `\Sigma^s_r` away from `r = 0`,
`sin θ = 0`, and `L² = 0`: `{L², \Sigma^s_r} = 0`. -/
theorem pbRC_clLSq_clKcShift (k s : ℝ) {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hL : 0 < clLSq x) :
    pbRC clLSq (clKcShift k s) x = 0 := by
  have hre : pb clLSq (fun y ↦ (clKcShift k s y).re) x = 0 := by
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clLSq hsin) (hasFDerivAt_clKcShift_re k s hr hsin hL)]
    ring
  have him : pb clLSq (fun y ↦ (clKcShift k s y).im) x = 0 := by
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clLSq hsin) (hasFDerivAt_clKcShift_im k s x)]; ring
  exact Complex.ext (by rw [pbRC_re, hre, Complex.zero_re]) (by rw [pbRC_im, him, Complex.zero_im])

/-! ### 2. Classical KC Symmetries `\mathcal{S}^\pm_{r,\theta}` -/

/-- The classical Kepler–Coulomb complex symmetry
`\mathcal{S}^s_{r,\theta} = \Sigma^s_r \lambda^s_{\sqrt{L²}, \theta}` (with `s = ±1`). -/
noncomputable def clKcSym (k s : ℝ) (x : PhaseSpace) : ℂ :=
  clKcShift k s x * clThetaLadder s x

theorem clKcSym_def (k s : ℝ) (x : PhaseSpace) :
    clKcSym k s x = clKcShift k s x * clThetaLadder s x := (rfl)

private theorem hasFDerivAt_clThetaLadder_re (s : ℝ) {x : PhaseSpace}
    (hsin : Real.sin (coordTheta x) ≠ 0) (hL : 0 < clLSq x) :
    HasFDerivAt (fun y ↦ (clThetaLadder s y).re)
      (gradCLM 0
        (Real.cos (coordTheta x) *
            ((-coordPphi x ^ 2 * Real.cos (coordTheta x) / Real.sin (coordTheta x) ^ 3) /
              Real.sqrt (clLSq x)) -
          Real.sqrt (clLSq x) * Real.sin (coordTheta x)) 0
        0 (Real.cos (coordTheta x) * (coordPtheta x / Real.sqrt (clLSq x)))
        (Real.cos (coordTheta x) *
          ((coordPphi x / Real.sin (coordTheta x) ^ 2) / Real.sqrt (clLSq x)))) x := by
  have hfun : (fun y ↦ (clThetaLadder s y).re) =
      fun y ↦ Real.sqrt (clLSq y) * Real.cos (coordTheta y) := by
    ext y; simp [clThetaLadder_def, clThetaLadderParam_re]
  rw [hfun]
  have hcos : HasFDerivAt (fun y ↦ Real.cos (coordTheta y))
      (gradCLM 0 (-Real.sin (coordTheta x)) 0 0 0 0) x := by
    refine (hasFDerivAt_gradCLM_comp_real (Real.hasDerivAt_cos (coordTheta x))
      (hasFDerivAt_coordTheta x)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [gradCLM_apply]; ring
  refine (hasFDerivAt_gradCLM_mul (hasFDerivAt_sqrt_clLSq hsin hL) hcos).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [gradCLM_apply]; ring

private theorem hasFDerivAt_clThetaLadder_im (s : ℝ) (x : PhaseSpace) :
    HasFDerivAt (fun y ↦ (clThetaLadder s y).im)
      (gradCLM 0 (s * Real.cos (coordTheta x) * coordPtheta x) 0
        0 (s * Real.sin (coordTheta x)) 0) x := by
  have hfun : (fun y ↦ (clThetaLadder s y).im) =
      fun y ↦ (s * Real.sin (coordTheta y)) * coordPtheta y := by
    ext y; simp [clThetaLadder_def, clThetaLadderParam_im]
  rw [hfun]
  have hsin : HasFDerivAt (fun y ↦ s * Real.sin (coordTheta y))
      (gradCLM 0 (s * Real.cos (coordTheta x)) 0 0 0 0) x := by
    refine (hasFDerivAt_gradCLM_comp_real ((Real.hasDerivAt_sin (coordTheta x)).const_mul s)
      (hasFDerivAt_coordTheta x)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [gradCLM_apply]; ring
  refine (hasFDerivAt_gradCLM_mul hsin (hasFDerivAt_coordPtheta x)).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [gradCLM_apply]; ring

/-- Differentiability of the real part of `\mathcal{S}^s_{r,\theta}` away from `r = 0`,
`sin θ = 0`, and `L² = 0`. -/
theorem differentiableAt_clKcSym_re (k s : ℝ) {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hL : 0 < clLSq x) :
    DifferentiableAt ℝ (fun y ↦ (clKcSym k s y).re) x := by
  have hfun : (fun y ↦ (clKcSym k s y).re) =
      fun y ↦ (clKcShift k s y).re * (clThetaLadder s y).re -
        (clKcShift k s y).im * (clThetaLadder s y).im := by
    ext y; rw [clKcSym_def, Complex.mul_re]
  rw [hfun]
  exact ((hasFDerivAt_clKcShift_re k s hr hsin hL).differentiableAt.mul
    (hasFDerivAt_clThetaLadder_re s hsin hL).differentiableAt).sub
    ((hasFDerivAt_clKcShift_im k s x).differentiableAt.mul
      (hasFDerivAt_clThetaLadder_im s x).differentiableAt)

/-- Differentiability of the imaginary part of `\mathcal{S}^s_{r,\theta}` away from `r = 0`,
`sin θ = 0`, and `L² = 0`. -/
theorem differentiableAt_clKcSym_im (k s : ℝ) {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hL : 0 < clLSq x) :
    DifferentiableAt ℝ (fun y ↦ (clKcSym k s y).im) x := by
  have hfun : (fun y ↦ (clKcSym k s y).im) =
      fun y ↦ (clKcShift k s y).re * (clThetaLadder s y).im +
        (clKcShift k s y).im * (clThetaLadder s y).re := by
    ext y; rw [clKcSym_def, Complex.mul_im]
  rw [hfun]
  exact ((hasFDerivAt_clKcShift_re k s hr hsin hL).differentiableAt.mul
    (hasFDerivAt_clThetaLadder_im s x).differentiableAt).add
    ((hasFDerivAt_clKcShift_im k s x).differentiableAt.mul
      (hasFDerivAt_clThetaLadder_re s hsin hL).differentiableAt)

private theorem pbRC_clKcH_clKcShift (k : ℝ) {s : ℝ} {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hL : 0 < clLSq x)
    (hs : s ^ 2 = 1) :
    pbRC (clKcH k) (clKcShift k s) x =
      Complex.I * (s : ℂ) * ((2 * Real.sqrt (clLSq x) / coordR x ^ 2 : ℝ) : ℂ) *
        clKcShift k s x := by
  have hl_ne : Real.sqrt (clLSq x) ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  have hsq : Real.sqrt (clLSq x) ^ 2 = clLSq x := Real.sq_sqrt hL.le
  have hre : pb (clKcH k) (fun y ↦ (clKcShift k s y).re) x =
      2 * Real.sqrt (clLSq x) * coordPr x / coordR x ^ 2 := by
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clKcH k hr hsin)
      (hasFDerivAt_clKcShift_re k s hr hsin hL)]
    have hL_ne : clLSq x ≠ 0 := hL.ne'
    field_simp; ring
  have him : pb (clKcH k) (fun y ↦ (clKcShift k s y).im) x =
      -s * (k / coordR x ^ 2 - 2 * clLSq x / coordR x ^ 3) := by
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clKcH k hr hsin) (hasFDerivAt_clKcShift_im k s x)]; ring
  apply Complex.ext
  · rw [pbRC_re, hre]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, clKcShift_re, clKcShift_im]
    field_simp
    linear_combination (-4 * Real.sqrt (clLSq x) ^ 2 * coordR x * coordPr x) * hs
  · rw [pbRC_im, him]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, clKcShift_re, clKcShift_im]
    field_simp
    rw [hsq]; ring

private theorem pbRC_clKcH_clThetaLadder (k : ℝ) {s : ℝ} {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hL : 0 < clLSq x)
    (hs : s ^ 2 = 1) :
    pbRC (clKcH k) (clThetaLadder s) x =
      -Complex.I * (s : ℂ) * ((2 * Real.sqrt (clLSq x) / coordR x ^ 2 : ℝ) : ℂ) *
        clThetaLadder s x := by
  have hl_ne : Real.sqrt (clLSq x) ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
  have hsc : ∀ {G : PhaseSpace → ℝ} {a₁ a₂ b₁ b₂ : ℝ},
      HasFDerivAt G (gradCLM 0 a₁ a₂ 0 b₁ b₂) x →
      pb (clKcH k) G x = (2 * Real.sqrt (clLSq x) / coordR x ^ 2) *
        pb (fun y ↦ Real.sqrt (clLSq y)) G x := fun hG ↦ by
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clKcH k hr hsin) hG,
      pb_eq_of_hasFDerivAt (hasFDerivAt_sqrt_clLSq hsin hL) hG]
    field_simp; ring
  have hre := hsc (hasFDerivAt_clThetaLadder_re s hsin hL)
  have him := hsc (hasFDerivAt_clThetaLadder_im s x)
  have hbr := pbRC_sqrt_clLSq_clThetaLadder hsin hL hs
  have hbr_re := congrArg Complex.re hbr
  have hbr_im := congrArg Complex.im hbr
  rw [pbRC_re] at hbr_re
  rw [pbRC_im] at hbr_im
  apply Complex.ext
  · rw [pbRC_re, hre, hbr_re]
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  · rw [pbRC_im, him, hbr_im]
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring

/-- `\mathcal{S}^s_{r,\theta}` is a conserved symmetry of `H`: `{H, \mathcal{S}^s_{r,\theta}} = 0`
for `r ≠ 0`, `sin θ ≠ 0`, `L² > 0`, and `s² = 1`. -/
theorem pbRC_clKcH_clKcSym (k : ℝ) {s : ℝ} {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hL : 0 < clLSq x)
    (hs : s ^ 2 = 1) :
    pbRC (clKcH k) (clKcSym k s) x = 0 := by
  have hfun : clKcSym k s = fun y ↦ clKcShift k s y * clThetaLadder s y := rfl
  rw [hfun, pbRC_mul_right (clKcH k)
    (hasFDerivAt_clKcShift_re k s hr hsin hL).differentiableAt
    (hasFDerivAt_clKcShift_im k s x).differentiableAt
    (hasFDerivAt_clThetaLadder_re s hsin hL).differentiableAt
    (hasFDerivAt_clThetaLadder_im s x).differentiableAt,
    pbRC_clKcH_clThetaLadder k hr hsin hL hs, pbRC_clKcH_clKcShift k hr hsin hL hs]
  ring

/-- Ladder bracket of `\sqrt{L²}` with `\mathcal{S}^s_{r,\theta}`:
`{\sqrt{L²}, \mathcal{S}^s_{r,\theta}} = -i s \mathcal{S}^s_{r,\theta}` for `r ≠ 0`, `sin θ ≠ 0`,
`L² > 0`, and `s² = 1`. -/
theorem pbRC_sqrt_clLSq_clKcSym (k : ℝ) {s : ℝ} {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hL : 0 < clLSq x)
    (hs : s ^ 2 = 1) :
    pbRC (fun y ↦ Real.sqrt (clLSq y)) (clKcSym k s) x = -Complex.I * (s : ℂ) * clKcSym k s x := by
  have hsh_re : pb (fun y ↦ Real.sqrt (clLSq y)) (fun y ↦ (clKcShift k s y).re) x = 0 := by
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_sqrt_clLSq hsin hL)
      (hasFDerivAt_clKcShift_re k s hr hsin hL)]; ring
  have hsh_im : pb (fun y ↦ Real.sqrt (clLSq y)) (fun y ↦ (clKcShift k s y).im) x = 0 := by
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_sqrt_clLSq hsin hL)
      (hasFDerivAt_clKcShift_im k s x)]; ring
  have hsh : pbRC (fun y ↦ Real.sqrt (clLSq y)) (clKcShift k s) x = 0 :=
    Complex.ext (by rw [pbRC_re, hsh_re, Complex.zero_re])
      (by rw [pbRC_im, hsh_im, Complex.zero_im])
  have hfun : clKcSym k s = fun y ↦ clKcShift k s y * clThetaLadder s y := rfl
  rw [hfun, pbRC_mul_right (fun y ↦ Real.sqrt (clLSq y))
    (hasFDerivAt_clKcShift_re k s hr hsin hL).differentiableAt
    (hasFDerivAt_clKcShift_im k s x).differentiableAt
    (hasFDerivAt_clThetaLadder_re s hsin hL).differentiableAt
    (hasFDerivAt_clThetaLadder_im s x).differentiableAt,
    pbRC_sqrt_clLSq_clThetaLadder hsin hL hs, hsh]
  dsimp only; ring

/-- `L_z` Poisson-commutes with `\mathcal{S}^s_{r,\theta}`: `{L_z, \mathcal{S}^s_{r,\theta}} = 0`
for `r ≠ 0`, `sin θ ≠ 0`, and `L² > 0`. -/
theorem pbRC_clLz_clKcSym (k s : ℝ) {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hL : 0 < clLSq x) :
    pbRC clLz (clKcSym k s) x = 0 := by
  have hfun : clKcSym k s = fun y ↦ clKcShift k s y * clThetaLadder s y := rfl
  rw [hfun, pbRC_mul_right clLz
    (hasFDerivAt_clKcShift_re k s hr hsin hL).differentiableAt
    (hasFDerivAt_clKcShift_im k s x).differentiableAt
    (hasFDerivAt_clThetaLadder_re s hsin hL).differentiableAt
    (hasFDerivAt_clThetaLadder_im s x).differentiableAt,
    pbRC_clLz_clThetaLadder s hsin hL, pbRC_clLz_clKcShift k s x]
  ring

/-- Complex conjugation swaps `\mathcal{S}^+_{r,\theta}` and `\mathcal{S}^-_{r,\theta}`. -/
theorem clKcSym_conj (k : ℝ) (x : PhaseSpace) : star (clKcSym k 1 x) = clKcSym k (-1) x := by
  apply Complex.ext <;> simp [clKcSym_def, clKcShift_def, clThetaLadder_def]

/-- Product identity for `\mathcal{S}^\pm_{r,\theta}`:
`\mathcal{S}^+_{r,\theta} \mathcal{S}^-_{r,\theta} = (H + k² / (4 L²))(L² - L_z²)` for `r ≠ 0`,
`sin θ ≠ 0`, and `L² > 0`. -/
theorem clKcSym_mul_neg (k : ℝ) {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hL : 0 < clLSq x) :
    clKcSym k 1 x * clKcSym k (-1) x =
      (((clKcH k x + k ^ 2 / (4 * clLSq x)) * (clLSq x - clLz x ^ 2) : ℝ) : ℂ) := by
  have hl_pos : 0 < Real.sqrt (clLSq x) := Real.sqrt_pos.mpr hL
  have hsq : Real.sqrt (clLSq x) ^ 2 = clLSq x := Real.sq_sqrt hL.le
  have hsh : clKcShift k 1 x * clKcShift k (-1) x =
      ((clKcH k x + k ^ 2 / (4 * clLSq x) : ℝ) : ℂ) := by
    rw [clKcShift_def, clKcShift_def, clKcShiftParam_mul_neg k (Real.sqrt (clLSq x)) hr hl_pos.ne',
      hsq, clKcH_def, clKcHReduced_def, clCentralH_eq_clCentralHReduced hsq.symm]
  have hth := clThetaLadder_mul_neg hsin
  calc clKcSym k 1 x * clKcSym k (-1) x
    _ = (clKcShift k 1 x * clKcShift k (-1) x) * (clThetaLadder 1 x * clThetaLadder (-1) x) := by
        rw [clKcSym_def, clKcSym_def]; ring
    _ = ((clKcH k x + k ^ 2 / (4 * clLSq x) : ℝ) : ℂ) * ((clLSq x - clLz x ^ 2 : ℝ) : ℂ) := by
        rw [hsh, hth]
    _ = (((clKcH k x + k ^ 2 / (4 * clLSq x)) * (clLSq x - clLz x ^ 2) : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul]

/-- Squared modulus of `\mathcal{S}^s_{r,\theta}` for `r ≠ 0`, `sin θ ≠ 0`, `L² > 0`, `s² = 1`:
`|\mathcal{S}^s_{r,\theta}|² = (H + k² / (4 L²))(L² - L_z²)`. -/
theorem clKcSym_normSq (k : ℝ) {s : ℝ} {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hL : 0 < clLSq x)
    (hs : s ^ 2 = 1) :
    (clKcSym k s x).re ^ 2 + (clKcSym k s x).im ^ 2 =
      (clKcH k x + k ^ 2 / (4 * clLSq x)) * (clLSq x - clLz x ^ 2) := by
  have hmul : (clKcSym k s x).re ^ 2 + (clKcSym k s x).im ^ 2 =
      ((clKcShift k s x).re ^ 2 + (clKcShift k s x).im ^ 2) *
        ((clThetaLadder s x).re ^ 2 + (clThetaLadder s x).im ^ 2) := by
    rw [clKcSym_def, Complex.mul_re, Complex.mul_im]; ring
  have hth_s : (clThetaLadder s x).re ^ 2 + (clThetaLadder s x).im ^ 2 =
      (clThetaLadder 1 x).re ^ 2 + (clThetaLadder 1 x).im ^ 2 := by
    simp only [clThetaLadder_def, clThetaLadderParam_re, clThetaLadderParam_im, one_mul]
    linear_combination (Real.sin (coordTheta x) * coordPtheta x) ^ 2 * hs
  rw [hmul, clKcShift_normSq k hr hL hs, hth_s, clThetaLadder_normSq hsin]

/-! ### 3. Classical KC Radial Ladder Functions `\Lambda^\pm_r` -/

/-- The radial dilation exponential factor
`D_H^{-s} = \exp(-i s (2 r p_r \sqrt{-H} / k))` of the classical KC ladder function. -/
noncomputable def clKcDilationFactor (k s : ℝ) (x : PhaseSpace) : ℂ :=
  Complex.exp (-Complex.I * ((s * 2 * coordR x * coordPr x * Real.sqrt (-clKcH k x) / k : ℝ) : ℂ))

/-- The pre-exponential factor `-i s r p_r + r \sqrt{-H} - k / (2 \sqrt{-H})` of `\Lambda^s_r`. -/
noncomputable def clKcLadderPre (k s : ℝ) (x : PhaseSpace) : ℂ :=
  -Complex.I * ((s * coordR x * coordPr x : ℝ) : ℂ) +
    ((coordR x * Real.sqrt (-clKcH k x) - k / (2 * Real.sqrt (-clKcH k x)) : ℝ) : ℂ)

/-- The classical Kepler–Coulomb radial ladder function `\Lambda^s_r = \text{pre}^s \cdot D_H^{-s}`
(with `s = ±1`). -/
noncomputable def clKcLadder (k s : ℝ) (x : PhaseSpace) : ℂ :=
  clKcLadderPre k s x * clKcDilationFactor k s x

/-- The classical Kepler–Coulomb radial frequency `\alpha(E) = 4 (-E) \sqrt{-E} / k`. -/
noncomputable def clKcFreq (k E : ℝ) : ℝ := 4 * (-E) * Real.sqrt (-E) / k

theorem clKcDilationFactor_def (k s : ℝ) (x : PhaseSpace) :
    clKcDilationFactor k s x =
      Complex.exp
        (-Complex.I * ((s * 2 * coordR x * coordPr x * Real.sqrt (-clKcH k x) / k : ℝ) : ℂ)) :=
  (rfl)

theorem clKcLadderPre_def (k s : ℝ) (x : PhaseSpace) :
    clKcLadderPre k s x =
      -Complex.I * ((s * coordR x * coordPr x : ℝ) : ℂ) +
        ((coordR x * Real.sqrt (-clKcH k x) - k / (2 * Real.sqrt (-clKcH k x)) : ℝ) : ℂ) :=
  (rfl)

theorem clKcLadder_def (k s : ℝ) (x : PhaseSpace) :
    clKcLadder k s x = clKcLadderPre k s x * clKcDilationFactor k s x := (rfl)

theorem clKcFreq_def (k E : ℝ) : clKcFreq k E = 4 * (-E) * Real.sqrt (-E) / k := (rfl)

@[simp] theorem clKcLadderPre_re (k s : ℝ) (x : PhaseSpace) :
    (clKcLadderPre k s x).re =
      coordR x * Real.sqrt (-clKcH k x) - k / (2 * Real.sqrt (-clKcH k x)) := by
  rw [clKcLadderPre_def, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re]; ring

@[simp] theorem clKcLadderPre_im (k s : ℝ) (x : PhaseSpace) :
    (clKcLadderPre k s x).im = -(s * coordR x * coordPr x) := by
  rw [clKcLadderPre_def, Complex.add_im, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_im]; ring

@[simp] theorem clKcDilationFactor_re (k s : ℝ) (x : PhaseSpace) :
    (clKcDilationFactor k s x).re =
      Real.cos (-(s * 2 * coordR x * coordPr x * Real.sqrt (-clKcH k x) / k)) := by
  rw [clKcDilationFactor_def]
  have h : -Complex.I * ((s * 2 * coordR x * coordPr x * Real.sqrt (-clKcH k x) / k : ℝ) : ℂ) =
      ((-(s * 2 * coordR x * coordPr x * Real.sqrt (-clKcH k x) / k) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I_re]

@[simp] theorem clKcDilationFactor_im (k s : ℝ) (x : PhaseSpace) :
    (clKcDilationFactor k s x).im =
      Real.sin (-(s * 2 * coordR x * coordPr x * Real.sqrt (-clKcH k x) / k)) := by
  rw [clKcDilationFactor_def]
  have h : -Complex.I * ((s * 2 * coordR x * coordPr x * Real.sqrt (-clKcH k x) / k : ℝ) : ℂ) =
      ((-(s * 2 * coordR x * coordPr x * Real.sqrt (-clKcH k x) / k) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I_im]

/-- Complex conjugation swaps `\Lambda^+_r` and `\Lambda^-_r`. -/
theorem clKcLadder_conj (k : ℝ) (x : PhaseSpace) :
    star (clKcLadder k 1 x) = clKcLadder k (-1) x := by
  have hcos : Real.cos (-(-2 * coordR x * coordPr x * Real.sqrt (-clKcH k x) / k)) =
      Real.cos (-(2 * coordR x * coordPr x * Real.sqrt (-clKcH k x) / k)) := by
    rw [show -(-2 * coordR x * coordPr x * Real.sqrt (-clKcH k x) / k) =
      2 * coordR x * coordPr x * Real.sqrt (-clKcH k x) / k by ring, Real.cos_neg]
  have hsin : Real.sin (-(-2 * coordR x * coordPr x * Real.sqrt (-clKcH k x) / k)) =
      -Real.sin (-(2 * coordR x * coordPr x * Real.sqrt (-clKcH k x) / k)) := by
    rw [show -(-2 * coordR x * coordPr x * Real.sqrt (-clKcH k x) / k) =
      2 * coordR x * coordPr x * Real.sqrt (-clKcH k x) / k by ring, Real.sin_neg]; ring
  apply Complex.ext
  · simp only [clKcLadder_def, Complex.star_def, Complex.conj_re, Complex.mul_re,
      clKcLadderPre_re, clKcLadderPre_im, clKcDilationFactor_re, clKcDilationFactor_im,
      neg_one_mul, one_mul]
    rw [hcos, hsin]; ring
  · simp only [clKcLadder_def, Complex.star_def, Complex.conj_im, Complex.mul_im,
      clKcLadderPre_re, clKcLadderPre_im, clKcDilationFactor_re, clKcDilationFactor_im,
      neg_one_mul, one_mul]
    rw [hcos, hsin]; ring

/-- Squared modulus of the classical KC ladder function `\Lambda^s_r` for `r ≠ 0`, `H < 0`,
and `s² = 1`: `|\Lambda^s_r|² = k² / (-4 H) - L²`. -/
theorem clKcLadder_normSq (k : ℝ) {s : ℝ} {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hH : clKcH k x < 0) (hs : s ^ 2 = 1) :
    (clKcLadder k s x).re ^ 2 + (clKcLadder k s x).im ^ 2 =
      k ^ 2 / (-4 * clKcH k x) - clLSq x := by
  have hnegH : 0 < -clKcH k x := neg_pos.mpr hH
  have hsq : Real.sqrt (-clKcH k x) ^ 2 = -clKcH k x := Real.sq_sqrt hnegH.le
  have hrt_ne : Real.sqrt (-clKcH k x) ≠ 0 := (Real.sqrt_pos.mpr hnegH).ne'
  have hmul : (clKcLadder k s x).re ^ 2 + (clKcLadder k s x).im ^ 2 =
      ((clKcLadderPre k s x).re ^ 2 + (clKcLadderPre k s x).im ^ 2) *
        ((clKcDilationFactor k s x).re ^ 2 + (clKcDilationFactor k s x).im ^ 2) := by
    rw [clKcLadder_def, Complex.mul_re, Complex.mul_im]; ring
  have hunit : (clKcDilationFactor k s x).re ^ 2 + (clKcDilationFactor k s x).im ^ 2 = 1 := by
    simp only [clKcDilationFactor_re, clKcDilationFactor_im]
    exact Real.cos_sq_add_sin_sq _
  rw [hmul, hunit, mul_one, clKcLadderPre_re, clKcLadderPre_im]
  have hH_ne : clKcH k x ≠ 0 := hH.ne
  have hrel : coordR x ^ 2 * clKcH k x = coordR x ^ 2 * coordPr x ^ 2 - k * coordR x + clLSq x := by
    rw [clKcH_def, clCentralH_def, clKcPotential_def]; field_simp; ring
  field_simp
  rw [hsq]
  linear_combination -16 * clKcH k x ^ 2 * (coordR x * coordPr x) ^ 2 * hs +
    16 * clKcH k x ^ 2 * hrel

private theorem differentiableAt_sqrt_neg_clKcH (k : ℝ) {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hH : clKcH k x < 0) :
    DifferentiableAt ℝ (fun y ↦ Real.sqrt (-clKcH k y)) x :=
  (hasDerivAt_sqrt_neg hH).differentiableAt.comp x (hasFDerivAt_clKcH k hr hsin).differentiableAt

private theorem differentiableAt_clKcLadderPre_re (k s : ℝ) {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hH : clKcH k x < 0) :
    DifferentiableAt ℝ (fun y ↦ (clKcLadderPre k s y).re) x := by
  have hfun : (fun y ↦ (clKcLadderPre k s y).re) =
      fun y ↦ coordR y * Real.sqrt (-clKcH k y) - k / (2 * Real.sqrt (-clKcH k y)) := by
    ext y; exact clKcLadderPre_re k s y
  rw [hfun]
  have hrt_d := differentiableAt_sqrt_neg_clKcH k hr hsin hH
  have hrt_ne : Real.sqrt (-clKcH k x) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hH)).ne'
  have hdiv : DifferentiableAt ℝ (fun y ↦ k / (2 * Real.sqrt (-clKcH k y))) x := by
    change DifferentiableAt ℝ ((fun t : ℝ ↦ k / (2 * t)) ∘ (fun y ↦ Real.sqrt (-clKcH k y))) x
    exact (hasDerivAt_const_div_two_mul k hrt_ne).differentiableAt.comp x hrt_d
  exact ((hasFDerivAt_coordR x).differentiableAt.mul hrt_d).sub hdiv

private theorem differentiableAt_clKcLadderPre_im (k s : ℝ) (x : PhaseSpace) :
    DifferentiableAt ℝ (fun y ↦ (clKcLadderPre k s y).im) x := by
  have hfun : (fun y ↦ (clKcLadderPre k s y).im) = fun y ↦ -(s * coordR y * coordPr y) := by
    ext y; exact clKcLadderPre_im k s y
  rw [hfun]
  exact (((hasFDerivAt_coordR x).differentiableAt.const_mul s).mul
    (hasFDerivAt_coordPr x).differentiableAt).neg

private theorem differentiableAt_clKcPhi (k s : ℝ) {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hH : clKcH k x < 0) :
    DifferentiableAt ℝ
      (fun y ↦ -(s * 2 * coordR y * coordPr y * Real.sqrt (-clKcH k y) / k)) x := by
  have hfn : (fun y ↦ -(s * 2 * coordR y * coordPr y * Real.sqrt (-clKcH k y) / k)) =
      fun y ↦ (-s * 2 / k) * ((coordR y * coordPr y) * Real.sqrt (-clKcH k y)) := by
    ext y; ring
  rw [hfn]
  exact (((hasFDerivAt_coordR x).differentiableAt.mul
    (hasFDerivAt_coordPr x).differentiableAt).mul
    (differentiableAt_sqrt_neg_clKcH k hr hsin hH)).const_mul (-s * 2 / k)

private theorem differentiableAt_clKcDilationFactor_re (k s : ℝ) {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hH : clKcH k x < 0) :
    DifferentiableAt ℝ (fun y ↦ (clKcDilationFactor k s y).re) x := by
  have hfun : (fun y ↦ (clKcDilationFactor k s y).re) =
      fun y ↦ Real.cos (-(s * 2 * coordR y * coordPr y * Real.sqrt (-clKcH k y) / k)) := by
    ext y; exact clKcDilationFactor_re k s y
  rw [hfun]
  exact (Real.hasDerivAt_cos _).differentiableAt.comp x
    (differentiableAt_clKcPhi k s hr hsin hH)

private theorem differentiableAt_clKcDilationFactor_im (k s : ℝ) {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hH : clKcH k x < 0) :
    DifferentiableAt ℝ (fun y ↦ (clKcDilationFactor k s y).im) x := by
  have hfun : (fun y ↦ (clKcDilationFactor k s y).im) =
      fun y ↦ Real.sin (-(s * 2 * coordR y * coordPr y * Real.sqrt (-clKcH k y) / k)) := by
    ext y; exact clKcDilationFactor_im k s y
  rw [hfun]
  exact (Real.hasDerivAt_sin _).differentiableAt.comp x
    (differentiableAt_clKcPhi k s hr hsin hH)

/-- Differentiability of the real part of `\Lambda^s_r` for `r ≠ 0`, `sin θ ≠ 0`, and `H < 0`. -/
theorem differentiableAt_clKcLadder_re (k s : ℝ) {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hH : clKcH k x < 0) :
    DifferentiableAt ℝ (fun y ↦ (clKcLadder k s y).re) x := by
  have hfun : (fun y ↦ (clKcLadder k s y).re) =
      fun y ↦ (clKcLadderPre k s y).re * (clKcDilationFactor k s y).re -
        (clKcLadderPre k s y).im * (clKcDilationFactor k s y).im := by
    ext y; rw [clKcLadder_def, Complex.mul_re]
  rw [hfun]
  exact ((differentiableAt_clKcLadderPre_re k s hr hsin hH).mul
    (differentiableAt_clKcDilationFactor_re k s hr hsin hH)).sub
    ((differentiableAt_clKcLadderPre_im k s x).mul
      (differentiableAt_clKcDilationFactor_im k s hr hsin hH))

/-- Differentiability of the imaginary part of `\Lambda^s_r` for `r ≠ 0`, `sin θ ≠ 0`, and `H < 0`.
-/
theorem differentiableAt_clKcLadder_im (k s : ℝ) {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hH : clKcH k x < 0) :
    DifferentiableAt ℝ (fun y ↦ (clKcLadder k s y).im) x := by
  have hfun : (fun y ↦ (clKcLadder k s y).im) =
      fun y ↦ (clKcLadderPre k s y).re * (clKcDilationFactor k s y).im +
        (clKcLadderPre k s y).im * (clKcDilationFactor k s y).re := by
    ext y; rw [clKcLadder_def, Complex.mul_im]
  rw [hfun]
  exact ((differentiableAt_clKcLadderPre_re k s hr hsin hH).mul
    (differentiableAt_clKcDilationFactor_im k s hr hsin hH)).add
    ((differentiableAt_clKcLadderPre_im k s x).mul
      (differentiableAt_clKcDilationFactor_re k s hr hsin hH))

private theorem pb_clKcH_coordR (k : ℝ) {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) :
    pb (clKcH k) coordR x = -(2 * coordPr x) := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clKcH k hr hsin) (hasFDerivAt_coordR x)]; ring

private theorem pb_clKcH_coordPr (k : ℝ) {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) :
    pb (clKcH k) coordPr x = k / coordR x ^ 2 - 2 * clLSq x / coordR x ^ 3 := by
  rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clKcH k hr hsin) (hasFDerivAt_coordPr x)]; ring

private theorem pb_clKcH_sqrt_neg_clKcH (k : ℝ) {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hH : clKcH k x < 0) :
    pb (clKcH k) (fun y ↦ Real.sqrt (-clKcH k y)) x = 0 := by
  change pb (clKcH k) ((fun E : ℝ ↦ Real.sqrt (-E)) ∘ clKcH k) x = 0
  rw [pb_comp_right (clKcH k) (hasDerivAt_sqrt_neg hH)
      (hasFDerivAt_clKcH k hr hsin).differentiableAt,
    pb_self, mul_zero]

private theorem pbRC_exp_I_real (F : PhaseSpace → ℝ) {Φ : PhaseSpace → ℝ} {x : PhaseSpace}
    (hΦ : DifferentiableAt ℝ Φ x) :
    pbRC F (fun y ↦ Complex.exp (Complex.I * (Φ y : ℂ))) x =
      Complex.I * ((pb F Φ x : ℝ) : ℂ) * Complex.exp (Complex.I * (Φ x : ℂ)) := by
  have hre_fn : (fun y ↦ (Complex.exp (Complex.I * (Φ y : ℂ))).re) = Real.cos ∘ Φ := by
    ext y; rw [Function.comp_apply, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  have him_fn : (fun y ↦ (Complex.exp (Complex.I * (Φ y : ℂ))).im) = Real.sin ∘ Φ := by
    ext y; rw [Function.comp_apply, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
  apply Complex.ext
  · rw [pbRC_re, hre_fn, pb_comp_right F (Real.hasDerivAt_cos (Φ x)) hΦ]
    rw [mul_comm Complex.I (Φ x : ℂ)]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; ring
  · rw [pbRC_im, him_fn, pb_comp_right F (Real.hasDerivAt_sin (Φ x)) hΦ]
    rw [mul_comm Complex.I (Φ x : ℂ)]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]; ring

private theorem pb_clKcH_r_pr (k : ℝ) {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) :
    pb (clKcH k) (fun y ↦ coordR y * coordPr y) x = -(2 * clKcH k x + k / coordR x) := by
  rw [pb_leibniz_right (clKcH k) (hasFDerivAt_coordR x).differentiableAt
    (hasFDerivAt_coordPr x).differentiableAt, pb_clKcH_coordPr k hr hsin,
    pb_clKcH_coordR k hr hsin, clKcH_def, clCentralH_def, clKcPotential_def]
  field_simp; ring

/-- Ladder Poisson bracket of `H` with `\Lambda^s_r` for `k ≠ 0`, `r ≠ 0`, `sin θ ≠ 0`, `H < 0`,
and `s² = 1`: `{H, \Lambda^s_r} = -i s \alpha(H) \Lambda^s_r` with
`\alpha(H) = 4 (-H) \sqrt{-H} / k`. -/
theorem pbRC_clKcH_clKcLadder {k s : ℝ} {x : PhaseSpace}
    (hk : k ≠ 0) (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0)
    (hH : clKcH k x < 0) (hs : s ^ 2 = 1) :
    pbRC (clKcH k) (clKcLadder k s) x =
      -Complex.I * (s : ℂ) * ((clKcFreq k (clKcH k x) : ℝ) : ℂ) * clKcLadder k s x := by
  set u := Real.sqrt (-clKcH k x)
  have hu_ne : u ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hH)).ne'
  have hu_sq : u ^ 2 = -clKcH k x := Real.sq_sqrt (neg_pos.mpr hH).le
  have hrt_d := differentiableAt_sqrt_neg_clKcH k hr hsin hH
  have hrt_pb := pb_clKcH_sqrt_neg_clKcH k hr hsin hH
  have hr_d := (hasFDerivAt_coordR x).differentiableAt
  have hpr_d := (hasFDerivAt_coordPr x).differentiableAt
  have hpre_re : pb (clKcH k) (fun y ↦ (clKcLadderPre k s y).re) x = -2 * coordPr x * u := by
    have hfun : (fun y ↦ (clKcLadderPre k s y).re) =
        fun y ↦ coordR y * Real.sqrt (-clKcH k y) - k / (2 * Real.sqrt (-clKcH k y)) := by
      ext y; exact clKcLadderPre_re k s y
    have h2 : pb (clKcH k) (fun y ↦ k / (2 * Real.sqrt (-clKcH k y))) x = 0 := by
      change pb (clKcH k) ((fun t : ℝ ↦ k / (2 * t)) ∘ (fun y ↦ Real.sqrt (-clKcH k y))) x = 0
      rw [pb_comp_right (clKcH k) (hasDerivAt_const_div_two_mul k hu_ne) hrt_d, hrt_pb, mul_zero]
    have hdiv_d : DifferentiableAt ℝ (fun y ↦ k / (2 * Real.sqrt (-clKcH k y))) x := by
      change DifferentiableAt ℝ ((fun t : ℝ ↦ k / (2 * t)) ∘ (fun y ↦ Real.sqrt (-clKcH k y))) x
      exact (hasDerivAt_const_div_two_mul k hu_ne).differentiableAt.comp x hrt_d
    have hmul_pb : pb (clKcH k) (fun y ↦ coordR y * Real.sqrt (-clKcH k y)) x =
        coordR x * pb (clKcH k) (fun y ↦ Real.sqrt (-clKcH k y)) x +
          Real.sqrt (-clKcH k x) * pb (clKcH k) coordR x :=
      pb_leibniz_right (clKcH k) hr_d hrt_d
    rw [hfun,
      @pb_sub_right (clKcH k) (fun y ↦ coordR y * Real.sqrt (-clKcH k y))
        (fun y ↦ k / (2 * Real.sqrt (-clKcH k y))) x (hr_d.mul hrt_d) hdiv_d,
      hmul_pb, hrt_pb, pb_clKcH_coordR k hr hsin, h2]; ring
  have hpre_im : pb (clKcH k) (fun y ↦ (clKcLadderPre k s y).im) x =
      s * (2 * clKcH k x + k / coordR x) := by
    have hfun : (fun y ↦ (clKcLadderPre k s y).im) = fun y ↦ (-s) * (coordR y * coordPr y) := by
      ext y; rw [clKcLadderPre_im]; ring
    rw [hfun, pb_const_mul_right, pb_clKcH_r_pr k hr hsin]; ring
  have hphi_pb : pb (clKcH k)
      (fun y ↦ -(s * 2 * coordR y * coordPr y * Real.sqrt (-clKcH k y) / k)) x =
      (2 * s * u / k) * (2 * clKcH k x + k / coordR x) := by
    have hfun : (fun y ↦ -(s * 2 * coordR y * coordPr y * Real.sqrt (-clKcH k y) / k)) =
        fun y ↦ (-2 * s / k) * ((coordR y * coordPr y) * Real.sqrt (-clKcH k y)) := by
      ext y; ring
    have hmul_pb : pb (clKcH k) (fun y ↦ (coordR y * coordPr y) * Real.sqrt (-clKcH k y)) x =
        (coordR x * coordPr x) * pb (clKcH k) (fun y ↦ Real.sqrt (-clKcH k y)) x +
          Real.sqrt (-clKcH k x) * pb (clKcH k) (fun y ↦ coordR y * coordPr y) x :=
      pb_leibniz_right (clKcH k) (hr_d.mul hpr_d) hrt_d
    rw [hfun, pb_const_mul_right, hmul_pb, hrt_pb, pb_clKcH_r_pr k hr hsin]; ring
  have hdil_fn : clKcDilationFactor k s =
      fun y ↦ Complex.exp
        (Complex.I * ((-(s * 2 * coordR y * coordPr y * Real.sqrt (-clKcH k y) / k) : ℝ) : ℂ)) := by
    ext y; rw [clKcDilationFactor_def]; congr 1; push_cast; ring
  have hdil_pb : pbRC (clKcH k) (clKcDilationFactor k s) x =
      Complex.I * (((2 * s * u / k) * (2 * clKcH k x + k / coordR x) : ℝ) : ℂ) *
        clKcDilationFactor k s x := by
    rw [hdil_fn, pbRC_exp_I_real (clKcH k) (differentiableAt_clKcPhi k s hr hsin hH), hphi_pb]
  have hfac : pbRC (clKcH k) (clKcLadderPre k s) x +
      clKcLadderPre k s x *
        (Complex.I * (((2 * s * u / k) * (2 * clKcH k x + k / coordR x) : ℝ) : ℂ)) =
      -Complex.I * (s : ℂ) * ((clKcFreq k (clKcH k x) : ℝ) : ℂ) * clKcLadderPre k s x := by
    apply Complex.ext
    · rw [Complex.add_re, pbRC_re, hpre_re]
      simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, clKcLadderPre_re, clKcLadderPre_im,
        clKcFreq_def]
      field_simp
      linear_combination (4 * coordPr x * u * coordR x * k) * hs
    · rw [Complex.add_im, pbRC_im, hpre_im]
      simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, clKcLadderPre_re, clKcLadderPre_im,
        clKcFreq_def]
      rw [show Real.sqrt (-clKcH k x) = u from rfl]
      field_simp
      linear_combination (4 * s * k * coordR x * u) * hu_sq
  have hfun : clKcLadder k s = fun y ↦ clKcLadderPre k s y * clKcDilationFactor k s y := rfl
  rw [hfun, pbRC_mul_right (clKcH k)
    (differentiableAt_clKcLadderPre_re k s hr hsin hH)
    (differentiableAt_clKcLadderPre_im k s x)
    (differentiableAt_clKcDilationFactor_re k s hr hsin hH)
    (differentiableAt_clKcDilationFactor_im k s hr hsin hH), hdil_pb]
  dsimp only
  linear_combination clKcDilationFactor k s x * hfac

private theorem pb_func_of_r_pr_H (k : ℝ) {F G : PhaseSpace → ℝ} {x : PhaseSpace}
    {Fr Fp Fh Gr Gp Gh : ℝ}
    (hF : HasFDerivAt F
      (Fr • fderiv ℝ coordR x + Fp • fderiv ℝ coordPr x + Fh • fderiv ℝ (clKcH k) x) x)
    (hG : HasFDerivAt G
      (Gr • fderiv ℝ coordR x + Gp • fderiv ℝ coordPr x + Gh • fderiv ℝ (clKcH k) x) x)
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) :
    pb F G x = (Fr * Gp - Fp * Gr) +
      (Fr * Gh - Fh * Gr) * (2 * coordPr x) +
      (Fp * Gh - Fh * Gp) * (2 * clLSq x / coordR x ^ 3 - k / coordR x ^ 2) := by
  have hR_f : fderiv ℝ coordR x = gradCLM 1 0 0 0 0 0 := (hasFDerivAt_coordR x).fderiv
  have hP_f : fderiv ℝ coordPr x = gradCLM 0 0 0 1 0 0 := (hasFDerivAt_coordPr x).fderiv
  have hH_f := (hasFDerivAt_clKcH k hr hsin).fderiv
  rw [hR_f, hP_f, hH_f] at hF hG
  simp only [gradCLM_smul, gradCLM_add] at hF hG
  rw [pb_eq_of_hasFDerivAt hF hG]
  field_simp; ring

private theorem pbC_polar_conj {A B Φ : PhaseSpace → ℝ} {x : PhaseSpace}
    (hAd : DifferentiableAt ℝ A x) (hBd : DifferentiableAt ℝ B x) (hΦd : DifferentiableAt ℝ Φ x) :
    pbC (fun y ↦ (((A y : ℂ) - Complex.I * (B y : ℂ)) * Complex.exp (-Complex.I * (Φ y : ℂ))))
      (fun y ↦ (((A y : ℂ) + Complex.I * (B y : ℂ)) * Complex.exp (Complex.I * (Φ y : ℂ)))) x =
      Complex.I * ((2 * (pb A B x + A x * pb A Φ x + B x * pb B Φ x) : ℝ) : ℂ) := by
  set Z₁ : PhaseSpace → ℂ :=
    fun y ↦ ((A y : ℂ) - Complex.I * (B y : ℂ)) * Complex.exp (-Complex.I * (Φ y : ℂ))
  set Z₂ : PhaseSpace → ℂ :=
    fun y ↦ ((A y : ℂ) + Complex.I * (B y : ℂ)) * Complex.exp (Complex.I * (Φ y : ℂ))
  have hcos_d : DifferentiableAt ℝ (fun y ↦ Real.cos (Φ y)) x :=
    (Real.hasDerivAt_cos (Φ x)).differentiableAt.comp x hΦd
  have hsin_d : DifferentiableAt ℝ (fun y ↦ Real.sin (Φ y)) x :=
    (Real.hasDerivAt_sin (Φ x)).differentiableAt.comp x hΦd
  have h1re : ∀ y, (Z₁ y).re = A y * Real.cos (Φ y) - B y * Real.sin (Φ y) := fun y ↦ by
    dsimp only [Z₁]
    have he : -Complex.I * (Φ y : ℂ) = ((-Φ y : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [he, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Real.cos_neg, Real.sin_neg]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have h1im : ∀ y, (Z₁ y).im = -(A y * Real.sin (Φ y) + B y * Real.cos (Φ y)) := fun y ↦ by
    dsimp only [Z₁]
    have he : -Complex.I * (Φ y : ℂ) = ((-Φ y : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [he, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Real.cos_neg, Real.sin_neg]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have h2re : ∀ y, (Z₂ y).re = A y * Real.cos (Φ y) - B y * Real.sin (Φ y) := fun y ↦ by
    dsimp only [Z₂]
    rw [mul_comm Complex.I (Φ y : ℂ), Complex.mul_re,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have h2im : ∀ y, (Z₂ y).im = A y * Real.sin (Φ y) + B y * Real.cos (Φ y) := fun y ↦ by
    dsimp only [Z₂]
    rw [mul_comm Complex.I (Φ y : ℂ), Complex.mul_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have h1re_fn : (fun y ↦ (Z₁ y).re) = fun y ↦ A y * Real.cos (Φ y) - B y * Real.sin (Φ y) :=
    funext h1re
  have h2re_fn : (fun y ↦ (Z₂ y).re) = fun y ↦ A y * Real.cos (Φ y) - B y * Real.sin (Φ y) :=
    funext h2re
  have h2im_fn : (fun y ↦ (Z₂ y).im) = fun y ↦ A y * Real.sin (Φ y) + B y * Real.cos (Φ y) :=
    funext h2im
  have h1im_eq : (fun y ↦ (Z₁ y).im) = fun y ↦ (-1 : ℝ) * (Z₂ y).im :=
    funext fun y ↦ by rw [h1im, h2im]; ring
  have hre_re : pb (fun y ↦ (Z₁ y).re) (fun y ↦ (Z₂ y).re) x = 0 := by
    rw [h1re_fn, h2re_fn, pb_self]
  have him_im : pb (fun y ↦ (Z₁ y).im) (fun y ↦ (Z₂ y).im) x = 0 := by
    rw [h1im_eq, pb_const_mul_left, pb_self, mul_zero]
  have hre_im : pb (fun y ↦ (Z₁ y).re) (fun y ↦ (Z₂ y).im) x =
      pb A B x + A x * pb A Φ x + B x * pb B Φ x := by
    have hpb_Ac : pb A (fun y ↦ Real.cos (Φ y)) x = -Real.sin (Φ x) * pb A Φ x :=
      pb_comp_right A (Real.hasDerivAt_cos (Φ x)) hΦd
    have hpb_As : pb A (fun y ↦ Real.sin (Φ y)) x = Real.cos (Φ x) * pb A Φ x :=
      pb_comp_right A (Real.hasDerivAt_sin (Φ x)) hΦd
    have hpb_Bc : pb B (fun y ↦ Real.cos (Φ y)) x = -Real.sin (Φ x) * pb B Φ x :=
      pb_comp_right B (Real.hasDerivAt_cos (Φ x)) hΦd
    have hpb_Bs : pb B (fun y ↦ Real.sin (Φ y)) x = Real.cos (Φ x) * pb B Φ x :=
      pb_comp_right B (Real.hasDerivAt_sin (Φ x)) hΦd
    have hpb_cs : pb (fun y ↦ Real.cos (Φ y)) (fun y ↦ Real.sin (Φ y)) x = 0 := by
      change pb (Real.cos ∘ Φ) (Real.sin ∘ Φ) x = 0
      rw [pb_comp_left _ (Real.hasDerivAt_cos (Φ x)) hΦd,
        pb_comp_right _ (Real.hasDerivAt_sin (Φ x)) hΦd, pb_self, mul_zero, mul_zero]
    have hAc_d : DifferentiableAt ℝ (fun y ↦ A y * Real.cos (Φ y)) x := hAd.mul hcos_d
    have hBs_d : DifferentiableAt ℝ (fun y ↦ B y * Real.sin (Φ y)) x := hBd.mul hsin_d
    have hAs_d : DifferentiableAt ℝ (fun y ↦ A y * Real.sin (Φ y)) x := hAd.mul hsin_d
    have hBc_d : DifferentiableAt ℝ (fun y ↦ B y * Real.cos (Φ y)) x := hBd.mul hcos_d
    rw [h1re_fn, h2im_fn, pb_sub_left _ hAc_d hBs_d, pb_add_right _ hAs_d hBc_d,
      pb_add_right _ hAs_d hBc_d, pb_leibniz_left _ hAd hcos_d, pb_leibniz_left _ hAd hcos_d,
      pb_leibniz_left _ hBd hsin_d, pb_leibniz_left _ hBd hsin_d,
      pb_leibniz_right _ hAd hsin_d, pb_leibniz_right _ hAd hsin_d,
      pb_leibniz_right _ hBd hcos_d, pb_leibniz_right _ hBd hcos_d,
      pb_leibniz_right _ hAd hsin_d, pb_leibniz_right _ hAd hsin_d,
      pb_leibniz_right _ hBd hcos_d, pb_leibniz_right _ hBd hcos_d,
      pb_self A, pb_self B, pb_self (fun y ↦ Real.cos (Φ y)), pb_self (fun y ↦ Real.sin (Φ y)),
      pb_skew (fun y ↦ Real.cos (Φ y)) A, pb_skew (fun y ↦ Real.cos (Φ y)) B,
      pb_skew (fun y ↦ Real.sin (Φ y)) A, pb_skew (fun y ↦ Real.sin (Φ y)) B,
      pb_skew (fun y ↦ Real.sin (Φ y)) (fun y ↦ Real.cos (Φ y)), pb_skew B A,
      hpb_Ac, hpb_As, hpb_Bc, hpb_Bs, hpb_cs]
    linear_combination (pb A B x + A x * pb A Φ x + B x * pb B Φ x) * Real.sin_sq_add_cos_sq (Φ x)
  have him_re : pb (fun y ↦ (Z₁ y).im) (fun y ↦ (Z₂ y).re) x =
      pb A B x + A x * pb A Φ x + B x * pb B Φ x := by
    have h21 : (fun y ↦ (Z₂ y).re) = fun y ↦ (Z₁ y).re := funext fun y ↦ by rw [h2re, h1re]
    rw [h1im_eq, h21, pb_const_mul_left, pb_skew, hre_im]; ring
  apply Complex.ext
  · simp only [pbC_re, hre_re, him_im, sub_self, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  · simp only [pbC_im, hre_im, him_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring

/-- Canonical ladder bracket `{\Lambda^+_r, \Lambda^-_r} = i k / \sqrt{-H}` for `k ≠ 0`, `r ≠ 0`,
`sin θ ≠ 0`, and `H < 0`. -/
theorem pbC_clKcLadder_pos_neg {k : ℝ} {x : PhaseSpace}
    (hk : k ≠ 0) (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0)
    (hH : clKcH k x < 0) :
    pbC (clKcLadder k 1) (clKcLadder k (-1)) x =
      Complex.I * ((k / Real.sqrt (-clKcH k x) : ℝ) : ℂ) := by
  set r := coordR x
  set pr := coordPr x
  set u := Real.sqrt (-clKcH k x)
  have hu_ne : u ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hH)).ne'
  have hu_sq : u ^ 2 = -clKcH k x := Real.sq_sqrt (neg_pos.mpr hH).le
  set A : PhaseSpace → ℝ :=
    fun y ↦ coordR y * Real.sqrt (-clKcH k y) - k / (2 * Real.sqrt (-clKcH k y))
  set B : PhaseSpace → ℝ := fun y ↦ coordR y * coordPr y
  set Φ : PhaseSpace → ℝ :=
    fun y ↦ 2 * coordR y * coordPr y * Real.sqrt (-clKcH k y) / k
  have hR_fd := (hasFDerivAt_coordR x).differentiableAt.hasFDerivAt
  have hP_fd := (hasFDerivAt_coordPr x).differentiableAt.hasFDerivAt
  have hu_fd : HasFDerivAt (fun y ↦ Real.sqrt (-clKcH k y))
      ((-1 / (2 * u)) • fderiv ℝ (clKcH k) x) x :=
    (hasDerivAt_sqrt_neg hH).comp_hasFDerivAt x
      (hasFDerivAt_clKcH k hr hsin).differentiableAt.hasFDerivAt
  have hA_fd : HasFDerivAt A
      (u • fderiv ℝ coordR x + (0 : ℝ) • fderiv ℝ coordPr x +
        (-(r + k / (2 * u ^ 2)) / (2 * u)) • fderiv ℝ (clKcH k) x) x := by
    have h1 := hR_fd.mul hu_fd
    have h2 := (hasDerivAt_const_div_two_mul k hu_ne).comp_hasFDerivAt x hu_fd
    refine (h1.sub h2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, zero_mul, add_zero]
    field_simp; ring
  have hB_fd : HasFDerivAt B
      (pr • fderiv ℝ coordR x + r • fderiv ℝ coordPr x + (0 : ℝ) • fderiv ℝ (clKcH k) x) x := by
    refine (hR_fd.mul hP_fd).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [add_apply, smul_apply, smul_eq_mul, zero_mul, add_zero]; ring
  have hΦ_fd : HasFDerivAt Φ
      ((2 * pr * u / k) • fderiv ℝ coordR x + (2 * r * u / k) • fderiv ℝ coordPr x +
        (-(r * pr / (k * u))) • fderiv ℝ (clKcH k) x) x := by
    have hfun : Φ = fun y ↦ (2 / k) * ((coordR y * coordPr y) * Real.sqrt (-clKcH k y)) := by
      ext y; dsimp [Φ]; ring
    rw [hfun]
    have hmul := ((hR_fd.mul hP_fd).mul hu_fd).const_mul (2 / k)
    refine hmul.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [Pi.mul_apply, add_apply, smul_apply, smul_eq_mul]
    change (2 / k) * (r * pr * (-1 / (2 * u) * fderiv ℝ (clKcH k) x v) +
        u * (r * fderiv ℝ coordPr x v + pr * fderiv ℝ coordR x v)) = _
    field_simp; ring
  have hPB_AB := pb_func_of_r_pr_H k hA_fd hB_fd hr hsin
  have hPB_AΦ := pb_func_of_r_pr_H k hA_fd hΦ_fd hr hsin
  have hPB_BΦ := pb_func_of_r_pr_H k hB_fd hΦ_fd hr hsin
  have hL_plus : clKcLadder k 1 =
      fun y ↦ (((A y : ℂ) - Complex.I * (B y : ℂ)) * Complex.exp (-Complex.I * (Φ y : ℂ))) := by
    ext y; rw [clKcLadder_def, clKcLadderPre_def, clKcDilationFactor_def]
    dsimp [A, B, Φ]; congr 1 <;> [push_cast; (congr 1; push_cast)] <;> ring
  have hL_minus : clKcLadder k (-1) =
      fun y ↦ (((A y : ℂ) + Complex.I * (B y : ℂ)) * Complex.exp (Complex.I * (Φ y : ℂ))) := by
    ext y; rw [clKcLadder_def, clKcLadderPre_def, clKcDilationFactor_def]
    dsimp [A, B, Φ]; congr 1 <;> [push_cast; (congr 1; push_cast)] <;> ring
  have hpb_A_B_Φ : pb A B x + A x * pb A Φ x + B x * pb B Φ x = k / (2 * u) := by
    rw [hPB_AB, hPB_AΦ, hPB_BΦ]
    change (u * r - 0 * pr + (u * 0 - -(r + k / (2 * u ^ 2)) / (2 * u) * pr) * (2 * pr) +
          (0 * 0 - -(r + k / (2 * u ^ 2)) / (2 * u) * r) *
            (2 * clLSq x / r ^ 3 - k / r ^ 2)) +
        (r * u - k / (2 * u)) *
          (u * (2 * r * u / k) - 0 * (2 * pr * u / k) +
            (u * -(r * pr / (k * u)) - -(r + k / (2 * u ^ 2)) / (2 * u) * (2 * pr * u / k)) *
              (2 * pr) +
            (0 * -(r * pr / (k * u)) - -(r + k / (2 * u ^ 2)) / (2 * u) * (2 * r * u / k)) *
              (2 * clLSq x / r ^ 3 - k / r ^ 2)) +
        (r * pr) *
          (pr * (2 * r * u / k) - r * (2 * pr * u / k) +
            (pr * -(r * pr / (k * u)) - 0 * (2 * pr * u / k)) * (2 * pr) +
            (r * -(r * pr / (k * u)) - 0 * (2 * r * u / k)) *
              (2 * clLSq x / r ^ 3 - k / r ^ 2)) =
      k / (2 * u)
    have hH_rel : r ^ 2 * (-u ^ 2) = r ^ 2 * pr ^ 2 - k * r + clLSq x := by
      have h1 : clKcH k x = pr ^ 2 - k / r + clLSq x / r ^ 2 := by
        rw [clKcH_def, clCentralH_def, clKcPotential_def]; ring
      rw [hu_sq, neg_neg, h1]; field_simp
    have hL_eq : clLSq x = r ^ 2 * (-u ^ 2) - r ^ 2 * pr ^ 2 + k * r := by
      linear_combination -hH_rel
    rw [hL_eq]; field_simp; ring
  rw [hL_plus, hL_minus, pbC_polar_conj hA_fd.differentiableAt hB_fd.differentiableAt
    hΦ_fd.differentiableAt, hpb_A_B_Φ]
  congr 1
  exact_mod_cast (show 2 * (k / (2 * u)) = k / u by field_simp)

/-- `L_z` Poisson-commutes with the classical KC ladder function `\Lambda^s_r`:
`{L_z, \Lambda^s_r} = 0`. -/
theorem pbRC_clLz_clKcLadder (k s : ℝ) (x : PhaseSpace) :
    pbRC clLz (clKcLadder k s) x = 0 := by
  have hind : ∀ c : ℝ, clKcLadder k s (x.1 + phaseVec 0 0 c, x.2) = clKcLadder k s x := by
    intro c
    simp [clKcLadder_def, clKcLadderPre_def, clKcDilationFactor_def, clKcH_def, clCentralH_def,
      clKcPotential_def, clLSq_def, coordR_def, coordTheta_def, coordPr_def,
      coordPtheta_def, coordPphi_def]
  have hre : pb clLz (fun y ↦ (clKcLadder k s y).re) x = 0 :=
    pb_clLz_eq_zero_of_independent (fun c ↦ congrArg Complex.re (hind c))
  have him : pb clLz (fun y ↦ (clKcLadder k s y).im) x = 0 :=
    pb_clLz_eq_zero_of_independent (fun c ↦ congrArg Complex.im (hind c))
  exact Complex.ext (by rw [pbRC_re, hre, Complex.zero_re]) (by rw [pbRC_im, him, Complex.zero_im])

/-- `L²` Poisson-commutes with the classical KC ladder function `\Lambda^s_r` for `r ≠ 0`,
`sin θ ≠ 0`, and `H < 0`: `{L², \Lambda^s_r} = 0`. -/
theorem pbRC_clLSq_clKcLadder (k s : ℝ) {x : PhaseSpace}
    (hr : coordR x ≠ 0) (hsin : Real.sin (coordTheta x) ≠ 0) (hH : clKcH k x < 0) :
    pbRC clLSq (clKcLadder k s) x = 0 := by
  have hrt_d := differentiableAt_sqrt_neg_clKcH k hr hsin hH
  have hr_d := (hasFDerivAt_coordR x).differentiableAt
  have hpr_d := (hasFDerivAt_coordPr x).differentiableAt
  have hpb_r : pb clLSq coordR x = 0 := by
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clLSq hsin) (hasFDerivAt_coordR x)]; ring
  have hpb_pr : pb clLSq coordPr x = 0 := by
    rw [pb_eq_of_hasFDerivAt (hasFDerivAt_clLSq hsin) (hasFDerivAt_coordPr x)]; ring
  have hpb_H : pb clLSq (clKcH k) x = 0 :=
    pb_clLSq_clCentralH (TauCeti.hasDerivAt_kepler_potential k hr) hr hsin
  have hpb_rt : pb clLSq (fun y ↦ Real.sqrt (-clKcH k y)) x = 0 := by
    change pb clLSq ((fun E : ℝ ↦ Real.sqrt (-E)) ∘ clKcH k) x = 0
    rw [pb_comp_right clLSq (hasDerivAt_sqrt_neg hH) (hasFDerivAt_clKcH k hr hsin).differentiableAt,
      hpb_H, mul_zero]
  have hu_ne : Real.sqrt (-clKcH k x) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hH)).ne'
  have hpre_re : pb clLSq (fun y ↦ (clKcLadderPre k s y).re) x = 0 := by
    have hfun : (fun y ↦ (clKcLadderPre k s y).re) =
        fun y ↦ coordR y * Real.sqrt (-clKcH k y) - k / (2 * Real.sqrt (-clKcH k y)) := by
      ext y; exact clKcLadderPre_re k s y
    have h2 : pb clLSq (fun y ↦ k / (2 * Real.sqrt (-clKcH k y))) x = 0 := by
      change pb clLSq ((fun t : ℝ ↦ k / (2 * t)) ∘ (fun y ↦ Real.sqrt (-clKcH k y))) x = 0
      rw [pb_comp_right clLSq (hasDerivAt_const_div_two_mul k hu_ne) hrt_d, hpb_rt, mul_zero]
    have hdiv_d : DifferentiableAt ℝ (fun y ↦ k / (2 * Real.sqrt (-clKcH k y))) x := by
      change DifferentiableAt ℝ ((fun t : ℝ ↦ k / (2 * t)) ∘ (fun y ↦ Real.sqrt (-clKcH k y))) x
      exact (hasDerivAt_const_div_two_mul k hu_ne).differentiableAt.comp x hrt_d
    have hmul_pb : pb clLSq (fun y ↦ coordR y * Real.sqrt (-clKcH k y)) x =
        coordR x * pb clLSq (fun y ↦ Real.sqrt (-clKcH k y)) x +
          Real.sqrt (-clKcH k x) * pb clLSq coordR x :=
      pb_leibniz_right clLSq hr_d hrt_d
    rw [hfun,
      @pb_sub_right clLSq (fun y ↦ coordR y * Real.sqrt (-clKcH k y))
        (fun y ↦ k / (2 * Real.sqrt (-clKcH k y))) x (hr_d.mul hrt_d) hdiv_d,
      hmul_pb, hpb_rt, hpb_r, h2]; ring
  have hpre_im : pb clLSq (fun y ↦ (clKcLadderPre k s y).im) x = 0 := by
    have hfun : (fun y ↦ (clKcLadderPre k s y).im) = fun y ↦ (-s) * (coordR y * coordPr y) := by
      ext y; rw [clKcLadderPre_im]; ring
    rw [hfun, pb_const_mul_right, pb_leibniz_right clLSq hr_d hpr_d, hpb_pr, hpb_r]; ring
  have hpre : pbRC clLSq (clKcLadderPre k s) x = 0 :=
    Complex.ext (by rw [pbRC_re, hpre_re, Complex.zero_re])
      (by rw [pbRC_im, hpre_im, Complex.zero_im])
  have hphi_pb : pb clLSq
      (fun y ↦ -(s * 2 * coordR y * coordPr y * Real.sqrt (-clKcH k y) / k)) x = 0 := by
    have hfun : (fun y ↦ -(s * 2 * coordR y * coordPr y * Real.sqrt (-clKcH k y) / k)) =
        fun y ↦ (-2 * s / k) * ((coordR y * coordPr y) * Real.sqrt (-clKcH k y)) := by
      ext y; ring
    have hmul_pb : pb clLSq (fun y ↦ (coordR y * coordPr y) * Real.sqrt (-clKcH k y)) x =
        (coordR x * coordPr x) * pb clLSq (fun y ↦ Real.sqrt (-clKcH k y)) x +
          Real.sqrt (-clKcH k x) * pb clLSq (fun y ↦ coordR y * coordPr y) x :=
      pb_leibniz_right clLSq (hr_d.mul hpr_d) hrt_d
    have hrpr_pb : pb clLSq (fun y ↦ coordR y * coordPr y) x = 0 := by
      rw [pb_leibniz_right clLSq hr_d hpr_d, hpb_pr, hpb_r]; ring
    rw [hfun, pb_const_mul_right, hmul_pb, hpb_rt, hrpr_pb]; ring
  have hdil_fn : clKcDilationFactor k s =
      fun y ↦ Complex.exp
        (Complex.I * ((-(s * 2 * coordR y * coordPr y * Real.sqrt (-clKcH k y) / k) : ℝ) : ℂ)) := by
    ext y; rw [clKcDilationFactor_def]; congr 1; push_cast; ring
  have hdil : pbRC clLSq (clKcDilationFactor k s) x = 0 := by
    rw [hdil_fn, pbRC_exp_I_real clLSq (differentiableAt_clKcPhi k s hr hsin hH), hphi_pb]
    simp
  have hfun : clKcLadder k s = fun y ↦ clKcLadderPre k s y * clKcDilationFactor k s y := rfl
  rw [hfun, pbRC_mul_right clLSq
    (differentiableAt_clKcLadderPre_re k s hr hsin hH)
    (differentiableAt_clKcLadderPre_im k s x)
    (differentiableAt_clKcDilationFactor_re k s hr hsin hH)
    (differentiableAt_clKcDilationFactor_im k s hr hsin hH), hpre, hdil]
  ring

/-- Concrete non-vacuity witness for the bound Kepler–Coulomb open domain (`k = 10`, `r = 1`,
`θ = π / 2`, `φ = 0`, `p_r = -1`, `p_θ = 1`, `p_φ = 1`, where `L² = 2` and `H_{KC} = -7 < 0`). -/
theorem clKc_witness :
    ∃ x : PhaseSpace, 0 < coordR x ∧ 0 < Real.sin (coordTheta x) ∧ coordPr x < 0 ∧
      0 < coordPtheta x ∧ 0 < coordPphi x ∧ 0 < clLSq x ∧ clKcH 10 x < 0 := by
  refine ⟨(phaseVec 1 (Real.pi / 2) 0, phaseVec (-1) 1 1), ?_⟩
  have hR : coordR (phaseVec 1 (Real.pi / 2) 0, phaseVec (-1) 1 1) = 1 := by simp [coordR_apply]
  have hTh : coordTheta (phaseVec 1 (Real.pi / 2) 0, phaseVec (-1) 1 1) = Real.pi / 2 := by
    simp [coordTheta_apply]
  have hPr : coordPr (phaseVec 1 (Real.pi / 2) 0, phaseVec (-1) 1 1) = -1 := by
    simp [coordPr_apply]
  have hPth : coordPtheta (phaseVec 1 (Real.pi / 2) 0, phaseVec (-1) 1 1) = 1 := by
    simp [coordPtheta_apply]
  have hPph : coordPphi (phaseVec 1 (Real.pi / 2) 0, phaseVec (-1) 1 1) = 1 := by
    simp [coordPphi_apply]
  have hsin : Real.sin (coordTheta (phaseVec 1 (Real.pi / 2) 0, phaseVec (-1) 1 1)) = 1 := by
    rw [hTh, Real.sin_pi_div_two]
  have hL : clLSq (phaseVec 1 (Real.pi / 2) 0, phaseVec (-1) 1 1) = 2 := by
    rw [clLSq_def, hPth, hPph, hsin]; norm_num
  have hH : clKcH 10 (phaseVec 1 (Real.pi / 2) 0, phaseVec (-1) 1 1) = -7 := by
    rw [clKcH_def, clCentralH_def, clKcPotential_def, hPr, hR, hL]; norm_num
  rw [hR, hsin, hPr, hPth, hPph, hL, hH]
  norm_num

end Papers.arxiv_2305_10147

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixuan Feng, "Spin Statistics and Field
   Equations for any Spin", arXiv:2304.11394 (v1), https://arxiv.org/abs/2304.11394v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2304_11394.SpinSum

import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.SU2.Irreducible
import TauCeti.RingTheory.Semisimple.Schur

/-!
# Twisted Spin Sums and Covariant Massive Field Equations

This module formalizes the twisted spin sum `Π^{AB, CD}(p)`, its momentum-space field equations,
its Lorentz covariance, its exact relation to the ordinary spin sum `π^{AB, CD}(p)` via the
tensor-factor swap intertwiner `Ω_{CD}` (including the unit-phase relation between independently
chosen isometric rest-frame intertwiners `u^{CD}` and `u^{DC}`), its four-momentum polynomial
realization, the coordinate-space covariant differential operator `P(-i∂)`, the massive free-field
equations for arbitrary spin representations `(A, B)` and `(C, D)`, Klein–Gordon non-uniqueness,
and the degree-structure special cases for Zixuan Feng, *Spin Statistics and Field Equations for
any Spin* (`arXiv:2304.11394v1`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `twistedSpinSum`, `twistedSpinSum_zero`, `twistedSpinSum_eq_conjRestIntertwinerOf`: twisted spin
  sum `Π^{AB, CD}(p)` and its antiparticle form.
* `twistedSpinSum_mul_boostedU`, `twistedSpinSum_mul_boostedV`, `twistedSpinSum_mul_negFreq_mode`:
  momentum-space field equations for positive- and negative-frequency modes.
* `twistedSpinSum_lorentzMatrix`: Lorentz covariance
  `Π^{AB, CD}(Λ p) = D^{AB}(Λ) Π^{AB, CD}(p) D^{CD}(Λ)⁻¹`.
* `isRestIntertwiner_swapIntertwiner_mul`, `isIsometricRestIntertwiner_swapIntertwiner_mul`,
  `twistedSpinSum_eq_spinSum_mul_swapIntertwiner`, `exists_unit_phase_swapIntertwiner_mul`,
  `twistedSpinSum_eq_phase_mul_spinSum_mul_swap`, `twistedSpinSum_eq_spinSum_mul_swap_of_eq`,
  `repABMatrix_zero_left_eq_conjTransposeInv_right`: swap intertwiner action, existence of the
  unit phase `η` with `Ω_{CD} u^{CD} = η u^{DC}`, exact relation between twisted and ordinary
  spin sums, and chiral `(j, 0)` / `(0, j)` specializations.
* `twistedSpinSumPoly`, `twistedSpinSumPoly_eval_massShellVec`, `twistedSpinSumPoly_parity`,
  `twistedSpinSumPoly_coeff_eq_zero_of_not_admissible`, `exists_twistedSpinSum_mvPolynomial`:
  four-momentum polynomial realization of `Π^{AB, CD}(p)`.
* `partialDeriv`, `covMomentumOp`, `monomialDiffOp`, `evalDiffOp`, `evalMatrixDiffOp`: genuine
  coordinate partial derivative and matrix polynomial differential operator `P(-i∂)`.
* `posFreqMode`, `negFreqMode`, `freeFieldMode`, `freeFieldPacket`, `field_equation_posFreqMode`,
  `field_equation_negFreqMode`, `field_equation_general`, `field_equation_packet`,
  `field_equation_via_spinSum`, `field_equation_via_spinSum_of_eq`: position-space massive
  free-field equations in twisted and ordinary spin-sum forms.
* `kleinGordonPoly`, `eval_kleinGordonPoly_massShellVec`,
  `evalDiffOp_mul_kleinGordonPoly_freeFieldMode`: Klein–Gordon non-uniqueness of the differential
  operator.
* `admissibleDegree_twisted_chiral_same_left`, `admissibleDegree_twisted_chiral_same_right`,
  `admissibleDegree_twisted_chiral_opp_left`, `admissibleDegree_twisted_chiral_opp_right`,
  `admissibleDegree_twisted_vector_inhomogeneous`: degree special cases.

## Source correspondence

* `main.tex` (`arXiv:2304.11394v1`):
  * Section 4.1 (`L749–L870`): momentum-space field equations (`L765–L770`), Definition 4.1
    (`L775–L784`), Proposition 4.1 (`L789–L809`), Theorem 4.1 (`L813–L834`), Theorem 4.2
    (`L836–L856`), Klein–Gordon non-uniqueness (`L858`), and degree special cases (`L860–L869`).
  * Section 4.1 (`L882–L957`): swap intertwiner `Ω_{CD}`, Proposition 4.2 (`L931–L936`),
    Theorem 4.3 (`L941–L947`), and chiral special cases (`L950–L957`).

## Formalization notes

Proposition 4.2 (`L931–L936`) and Theorem 4.3 (`L941–L947`) assume `Ω_{CD} u^{CD}(0) = u^{DC}(0)`
(`L903`); for independently chosen isometric rest-frame intertwiners `u^{CD}` and `u^{DC}`, Schur's
lemma and Clebsch–Gordan multiplicity-freeness determine `Ω_{CD} u^{CD}(0) = η u^{DC}(0)` only up
to a unit complex phase `η` (`‖η‖ = 1`), giving the sharp phase-adjusted identities proved in
`twistedSpinSum_eq_phase_mul_spinSum_mul_swap` and `field_equation_via_spinSum` (with `η = 1`
recovering the printed formulas verbatim). See `Papers/arxiv_2304_11394/README.md`
(`## Formalization Notes`).
-/

public section

noncomputable section

open Matrix Complex TauCeti
open scoped Matrix ComplexConjugate Kronecker TensorProduct DirectSum

namespace Papers.arxiv_2304_11394

/-! ### 1. Twisted Spin Sum and Momentum-Space Field Equations -/

/-- The massive twisted spin sum `Π^{AB, CD}(p) = D^{AB}(L(p)) u^{AB} u^{CD}ᴴ D^{CD}(L(p))⁻¹`. -/
def twistedSpinSum {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    (uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ)
    (p : Fin 3 → ℝ) :
    Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dC + 1) × Fin (dD + 1)) ℂ :=
  repABMatrix dA dB (pureBoost hm p) * (uAB * uCDᴴ) * repABMatrix dC dD (pureBoost hm p)⁻¹

/-- Definitional unfolding of `twistedSpinSum`. -/
theorem twistedSpinSum_def {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    (uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ)
    (p : Fin 3 → ℝ) :
    twistedSpinSum hm uAB uCD p =
      repABMatrix dA dB (pureBoost hm p) * (uAB * uCDᴴ) *
        repABMatrix dC dD (pureBoost hm p)⁻¹ := by rfl

@[simp]
theorem twistedSpinSum_zero {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    (uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ) :
    twistedSpinSum hm uAB uCD 0 = uAB * uCDᴴ := by
  simp only [twistedSpinSum_def, pureBoost_zero hm, inv_one, map_one, Matrix.one_mul,
    Matrix.mul_one]

/-- Antiparticle representation of the twisted spin sum using `conjRestIntertwinerOf`. -/
theorem twistedSpinSum_eq_conjRestIntertwinerOf {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    (uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ)
    (p : Fin 3 → ℝ) :
    twistedSpinSum hm uAB uCD p =
      repABMatrix dA dB (pureBoost hm p) *
        (conjRestIntertwinerOf uAB * (conjRestIntertwinerOf uCD)ᴴ) *
        repABMatrix dC dD (pureBoost hm p)⁻¹ := by
  rw [twistedSpinSum_def, conjRestIntertwinerOf_mul_conjTranspose]

/-- Momentum-space field equation for positive-frequency polarization matrices:
`Π^{AB, CD}(p) u^{CD}(p) = u^{AB}(p)` whenever `u^{CD}ᴴ u^{CD} = 1`. -/
theorem twistedSpinSum_mul_boostedU {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    (uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    (hiso : uCDᴴ * uCD = 1) (p : Fin 3 → ℝ) :
    twistedSpinSum hm uAB uCD p * boostedU hm uCD p = boostedU hm uAB p := by
  rw [twistedSpinSum_def, boostedU_def, boostedU_def, Matrix.mul_smul]
  congr 1
  calc repABMatrix dA dB (pureBoost hm p) * (uAB * uCDᴴ) * repABMatrix dC dD (pureBoost hm p)⁻¹ *
          (repABMatrix dC dD (pureBoost hm p) * uCD)
      = repABMatrix dA dB (pureBoost hm p) * uAB *
          (uCDᴴ * ((repABMatrix dC dD (pureBoost hm p)⁻¹ *
            repABMatrix dC dD (pureBoost hm p)) * uCD)) := by simp only [Matrix.mul_assoc]
    _ = repABMatrix dA dB (pureBoost hm p) * uAB * (uCDᴴ * uCD) := by
        rw [← map_mul, inv_mul_cancel, map_one, Matrix.one_mul]
    _ = repABMatrix dA dB (pureBoost hm p) * uAB := by rw [hiso, Matrix.mul_one]

/-- Momentum-space field equation for negative-frequency polarization matrices:
`Π^{AB, CD}(p) v^{CD}(p) = v^{AB}(p)` whenever `u^{CD}ᴴ u^{CD} = 1`. -/
theorem twistedSpinSum_mul_boostedV {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    (uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    (hiso : uCDᴴ * uCD = 1) (p : Fin 3 → ℝ) :
    twistedSpinSum hm uAB uCD p * boostedV hm (conjRestIntertwinerOf uCD) p =
      boostedV hm (conjRestIntertwinerOf uAB) p := by
  rw [twistedSpinSum_eq_conjRestIntertwinerOf, boostedV_def, boostedV_def, Matrix.mul_smul]
  congr 1
  calc repABMatrix dA dB (pureBoost hm p) *
          (conjRestIntertwinerOf uAB * (conjRestIntertwinerOf uCD)ᴴ) *
          repABMatrix dC dD (pureBoost hm p)⁻¹ *
          (repABMatrix dC dD (pureBoost hm p) * conjRestIntertwinerOf uCD)
      = repABMatrix dA dB (pureBoost hm p) * conjRestIntertwinerOf uAB *
          ((conjRestIntertwinerOf uCD)ᴴ *
            ((repABMatrix dC dD (pureBoost hm p)⁻¹ *
              repABMatrix dC dD (pureBoost hm p)) * conjRestIntertwinerOf uCD)) := by
        simp only [Matrix.mul_assoc]
    _ = repABMatrix dA dB (pureBoost hm p) * conjRestIntertwinerOf uAB *
          ((conjRestIntertwinerOf uCD)ᴴ * conjRestIntertwinerOf uCD) := by
        rw [← map_mul, inv_mul_cancel, map_one, Matrix.one_mul]
    _ = repABMatrix dA dB (pureBoost hm p) * conjRestIntertwinerOf uAB := by
        rw [conjRestIntertwinerOf_isometric hiso, Matrix.mul_one]

/-- Momentum-space field equation for the negative-frequency mode with canonical phase `(-1)^{2B}`.
-/
theorem twistedSpinSum_mul_negFreq_mode {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    (uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    (hiso : uCDᴴ * uCD = 1) (p : Fin 3 → ℝ) :
    (-1 : ℂ) ^ (dB + dD) •
        (twistedSpinSum hm uAB uCD p *
          ((-1 : ℂ) ^ dD • boostedV hm (conjRestIntertwinerOf uCD) p)) =
      (-1 : ℂ) ^ dB • boostedV hm (conjRestIntertwinerOf uAB) p := by
  rw [Matrix.mul_smul, smul_smul, twistedSpinSum_mul_boostedV hm uAB hiso p]
  congr 1
  have hsq : (-1 : ℂ) ^ dD * (-1 : ℂ) ^ dD = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  rw [pow_add, mul_assoc, hsq, mul_one]

/-! ### 2. Lorentz Covariance of the Twisted Spin Sum -/

private lemma conjTransposeSL_toSL_eq_inv (U : TauCeti.SU2) :
    conjTransposeSL (Matrix.specialUnitaryGroup.toSL U) =
      (Matrix.specialUnitaryGroup.toSL U)⁻¹ := by
  have h := conjTransposeSL_conjTransposeInvSL (Matrix.specialUnitaryGroup.toSL U)
  rwa [conjTransposeInvSL_toSL] at h

private lemma repSpinMatrix_toSL_mul_conjTranspose' (d : ℕ) (U : TauCeti.SU2) :
    repSpinMatrix d (Matrix.specialUnitaryGroup.toSL U) *
      (repSpinMatrix d (Matrix.specialUnitaryGroup.toSL U))ᴴ = 1 := by
  rw [← repSpinMatrix_conjTransposeSL, conjTransposeSL_toSL_eq_inv, ← map_mul,
    mul_inv_cancel, map_one]

/-- Lorentz transformation law of the twisted spin sum:
`Π^{AB, CD}(Λ p) = D^{AB}(Λ) Π^{AB, CD}(p) D^{CD}(Λ)⁻¹`. -/
theorem twistedSpinSum_lorentzMatrix {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    {uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    (huAB : IsRestIntertwiner dA dB dj uAB) (huCD : IsRestIntertwiner dC dD dj uCD)
    (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : Fin 3 → ℝ) :
    twistedSpinSum hm uAB uCD (spatialPart (lorentzMatrix Λ *ᵥ massShellVec m p)) =
      repABMatrix dA dB Λ * twistedSpinSum hm uAB uCD p * repABMatrix dC dD Λ⁻¹ := by
  set q := spatialPart (lorentzMatrix Λ *ᵥ massShellVec m p)
  set W := wignerRotation hm Λ p
  have hW : Λ * pureBoost hm p = pureBoost hm q * Matrix.specialUnitaryGroup.toSL W :=
    mul_pureBoost_eq_pureBoost_mul_wignerRotation hm Λ p
  have hWinv : (pureBoost hm p)⁻¹ * Λ⁻¹ =
      (Matrix.specialUnitaryGroup.toSL W)⁻¹ * (pureBoost hm q)⁻¹ := by
    rw [← _root_.mul_inv_rev, hW, _root_.mul_inv_rev]
  have hCD_conj : uCDᴴ * (repABMatrix dC dD (Matrix.specialUnitaryGroup.toSL W))ᴴ =
      (repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL W))ᴴ * uCDᴴ := by
    simpa only [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose (huCD W)
  have hW_adj : repABMatrix dC dD (Matrix.specialUnitaryGroup.toSL W)⁻¹ =
      (repABMatrix dC dD (Matrix.specialUnitaryGroup.toSL W))ᴴ := by
    rw [← conjTransposeSL_toSL_eq_inv, repABMatrix_conjTransposeSL]
  symm
  calc repABMatrix dA dB Λ * twistedSpinSum hm uAB uCD p * repABMatrix dC dD Λ⁻¹
      = repABMatrix dA dB (Λ * pureBoost hm p) * (uAB * uCDᴴ) *
          repABMatrix dC dD ((pureBoost hm p)⁻¹ * Λ⁻¹) := by
        rw [twistedSpinSum_def, map_mul, map_mul]; simp only [Matrix.mul_assoc]
    _ = repABMatrix dA dB (pureBoost hm q) *
          (repABMatrix dA dB (Matrix.specialUnitaryGroup.toSL W) * uAB) *
          (uCDᴴ * (repABMatrix dC dD (Matrix.specialUnitaryGroup.toSL W))ᴴ) *
          repABMatrix dC dD (pureBoost hm q)⁻¹ := by
        rw [hW, hWinv, map_mul, map_mul, hW_adj]; simp only [Matrix.mul_assoc]
    _ = repABMatrix dA dB (pureBoost hm q) *
          (uAB * (repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL W) *
            (repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL W))ᴴ) * uCDᴴ) *
          repABMatrix dC dD (pureBoost hm q)⁻¹ := by
        rw [huAB W, hCD_conj]; simp only [Matrix.mul_assoc]
    _ = twistedSpinSum hm uAB uCD q := by
        rw [repSpinMatrix_toSL_mul_conjTranspose' dj W, Matrix.mul_one, twistedSpinSum_def]

/-! ### 3. Swap Intertwiner and Exact Relation to the Ordinary Spin Sum -/

/-- Left multiplication by `swapIntertwiner dC dD` maps a `(C, D)` rest-frame intertwiner to a
`(D, C)` rest-frame intertwiner. -/
theorem isRestIntertwiner_swapIntertwiner_mul {dC dD dj : ℕ}
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    (huCD : IsRestIntertwiner dC dD dj uCD) :
    IsRestIntertwiner dD dC dj (swapIntertwiner dC dD * uCD) := by
  intro U
  calc repABMatrix dD dC (Matrix.specialUnitaryGroup.toSL U) * (swapIntertwiner dC dD * uCD)
      = (repABMatrix dD dC (conjTransposeInvSL (Matrix.specialUnitaryGroup.toSL U)) *
          swapIntertwiner dC dD) * uCD := by rw [conjTransposeInvSL_toSL, Matrix.mul_assoc]
    _ = swapIntertwiner dC dD * (repABMatrix dC dD (Matrix.specialUnitaryGroup.toSL U) * uCD) := by
        rw [repABMatrix_conjTransposeInvSL_mul_swapIntertwiner, Matrix.mul_assoc]
    _ = (swapIntertwiner dC dD * uCD) * repSpinMatrix dj (Matrix.specialUnitaryGroup.toSL U) := by
        rw [huCD U, Matrix.mul_assoc]

/-- Left multiplication by `swapIntertwiner dC dD` preserves isometric rest-frame intertwiners. -/
theorem isIsometricRestIntertwiner_swapIntertwiner_mul {dC dD dj : ℕ}
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    (huCD : IsIsometricRestIntertwiner dC dD dj uCD) :
    IsIsometricRestIntertwiner dD dC dj (swapIntertwiner dC dD * uCD) := by
  refine ⟨isRestIntertwiner_swapIntertwiner_mul huCD.1, ?_⟩
  rw [Matrix.conjTranspose_mul]
  calc uCDᴴ * (swapIntertwiner dC dD)ᴴ * (swapIntertwiner dC dD * uCD)
      = uCDᴴ * ((swapIntertwiner dC dD)ᴴ * swapIntertwiner dC dD) * uCD := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [conjTranspose_swapIntertwiner_mul_self, Matrix.mul_one, huCD.2]

private lemma conjTransposeInvSL_inv (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    conjTransposeInvSL A⁻¹ = conjTransposeSL A := by
  rw [map_inv, conjTransposeInvSL_apply, inv_inv]

/-- Exact algebraic relation between the twisted spin sum and the ordinary spin sum:
`Π^{AB, CD}(p) = (2 m)⁻¹ π^{AB, DC}(p) Ω_{CD}` with `u^{DC} = Ω_{CD} u^{CD}`. -/
theorem twistedSpinSum_eq_spinSum_mul_swapIntertwiner {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    (uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ)
    (p : Fin 3 → ℝ) :
    twistedSpinSum hm uAB uCD p =
      ((2 * m : ℂ)⁻¹) •
        (spinSum hm uAB (swapIntertwiner dC dD * uCD) p * swapIntertwiner dC dD) := by
  have h2m : (2 * m : ℂ) ≠ 0 := by
    have : (0 : ℝ) < 2 * m := by positivity
    exact_mod_cast this.ne'
  have hswap_boost :
      (swapIntertwiner dC dD)ᴴ * (repABMatrix dD dC (pureBoost hm p))ᴴ * swapIntertwiner dC dD =
        repABMatrix dC dD (pureBoost hm p)⁻¹ := by
    rw [← repABMatrix_conjTransposeSL, ← conjTransposeInvSL_inv (pureBoost hm p),
      Matrix.mul_assoc, repABMatrix_conjTransposeInvSL_mul_swapIntertwiner, ← Matrix.mul_assoc,
      conjTranspose_swapIntertwiner_mul_self, Matrix.one_mul]
  rw [spinSum_eq_boost, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ h2m, one_smul,
    Matrix.conjTranspose_mul, twistedSpinSum_def]
  calc repABMatrix dA dB (pureBoost hm p) * (uAB * uCDᴴ) * repABMatrix dC dD (pureBoost hm p)⁻¹
      = repABMatrix dA dB (pureBoost hm p) * (uAB * uCDᴴ) *
          ((swapIntertwiner dC dD)ᴴ * (repABMatrix dD dC (pureBoost hm p))ᴴ *
            swapIntertwiner dC dD) := by rw [hswap_boost]
    _ = repABMatrix dA dB (pureBoost hm p) * (uAB * (uCDᴴ * (swapIntertwiner dC dD)ᴴ)) *
          (repABMatrix dD dC (pureBoost hm p))ᴴ * swapIntertwiner dC dD := by
        simp only [Matrix.mul_assoc]

private lemma spinSum_smul_right {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    (uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ)
    (c : ℂ) (p : Fin 3 → ℝ) :
    spinSum hm uAB (c • uCD) p = (star c) • spinSum hm uAB uCD p := by
  rw [spinSum_eq_boost, spinSum_eq_boost, Matrix.conjTranspose_smul, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.smul_mul, smul_comm]

/-- Phase-adjusted relation between twisted and ordinary spin sums: if `Ω_{CD} u^{CD} = η u^{DC}`
with `‖η‖ = 1`, then `Π^{AB, DC}(p) = (η / (2 m)) π^{AB, CD}(p) Ω_{CD}ᴴ`. -/
theorem twistedSpinSum_eq_phase_mul_spinSum_mul_swap {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    (uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    {uDC : Matrix (Fin (dD + 1) × Fin (dC + 1)) (Fin (dj + 1)) ℂ}
    {η : ℂ} (hη : ‖η‖ = 1) (hswap : swapIntertwiner dC dD * uCD = η • uDC) (p : Fin 3 → ℝ) :
    twistedSpinSum hm uAB uDC p =
      (η / (2 * m : ℂ)) • (spinSum hm uAB uCD p * (swapIntertwiner dC dD)ᴴ) := by
  have hη_mul : star η * η = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hη]; norm_num
  have hrev : swapIntertwiner dD dC * uDC = (star η) • uCD := by
    have h1 := congrArg (fun M ↦ swapIntertwiner dD dC * M) hswap
    simp only [← Matrix.mul_assoc, swapIntertwiner_mul_swapIntertwiner, Matrix.one_mul,
      Matrix.mul_smul] at h1
    simpa only [smul_smul, hη_mul, one_smul] using congrArg (fun M ↦ (star η) • M) h1.symm
  rw [twistedSpinSum_eq_spinSum_mul_swapIntertwiner hm uAB uDC p, hrev, spinSum_smul_right,
    star_star, Matrix.smul_mul, smul_smul, conjTranspose_swapIntertwiner, div_eq_inv_mul]

/-- Exact relation `Π^{AB, DC}(p) = (2 m)⁻¹ π^{AB, CD}(p) Ω_{CD}ᴴ` when `Ω_{CD} u^{CD} = u^{DC}`.
-/
theorem twistedSpinSum_eq_spinSum_mul_swap_of_eq {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    (uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    {uDC : Matrix (Fin (dD + 1) × Fin (dC + 1)) (Fin (dj + 1)) ℂ}
    (hswap : swapIntertwiner dC dD * uCD = uDC) (p : Fin 3 → ℝ) :
    twistedSpinSum hm uAB uDC p =
      ((2 * m : ℂ)⁻¹) • (spinSum hm uAB uCD p * (swapIntertwiner dC dD)ᴴ) := by
  simpa only [one_div] using
    twistedSpinSum_eq_phase_mul_spinSum_mul_swap hm uAB (η := 1) (by simp)
      (by simpa using hswap) p

private lemma toMatrix_repSpin_toSL' (d : ℕ) (U : TauCeti.SU2) :
    LinearMap.toMatrix (unitaryWeightBasis d) (unitaryWeightBasis d)
        (TauCeti.SU2.symPower d U) =
      repSpinMatrix d (Matrix.specialUnitaryGroup.toSL U) := by
  have hact : TauCeti.SU2.symPower d U = repSpin d (Matrix.specialUnitaryGroup.toSL U) :=
    (congrArg (fun r : Representation ℂ TauCeti.SU2 _ ↦ r U) (repSpin_comp_toSL d)).symm
  ext i j
  rw [hact, LinearMap.toMatrix_apply, unitaryWeightBasis_repr_eq_symPowerHermForm,
    repSpinMatrix_apply]

private lemma toMatrix_tprod_symPower' (dA dB : ℕ) (U : TauCeti.SU2) :
    LinearMap.toMatrix
        ((unitaryWeightBasis dA).tensorProduct (unitaryWeightBasis dB))
        ((unitaryWeightBasis dA).tensorProduct (unitaryWeightBasis dB))
        (((TauCeti.SU2.symPower dA).tprod (TauCeti.SU2.symPower dB)) U) =
      repABMatrix dA dB (Matrix.specialUnitaryGroup.toSL U) := by
  have hact (d : ℕ) : TauCeti.SU2.symPower d U = repSpin d (Matrix.specialUnitaryGroup.toSL U) :=
    (congrArg (fun r : Representation ℂ TauCeti.SU2 _ ↦ r U) (repSpin_comp_toSL d)).symm
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  rw [LinearMap.toMatrix_apply, Module.Basis.tensorProduct_apply', Representation.tprod_apply,
    TensorProduct.map_tmul, Module.Basis.tensorProduct_repr_tmul_apply]
  simp only [hact, unitaryWeightBasis_repr_eq_symPowerHermForm, repABMatrix_apply,
    conjTransposeInvSL_toSL, Matrix.kroneckerMap_apply, repSpinMatrix_apply, smul_eq_mul, mul_comm]

private lemma restIntertwiner_toIntertwiningMap {dA dB dj : ℕ}
    {u : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    (hu : IsRestIntertwiner dA dB dj u) :
    ∀ (U : TauCeti.SU2) (v : Sym[ℂ]^dj(Fin 2 → ℂ)),
      ((LinearMap.toMatrix (unitaryWeightBasis dj)
          ((unitaryWeightBasis dA).tensorProduct (unitaryWeightBasis dB))).symm u)
          (TauCeti.SU2.symPower dj U v) =
        ((TauCeti.SU2.symPower dA).tprod (TauCeti.SU2.symPower dB)) U
          (((LinearMap.toMatrix (unitaryWeightBasis dj)
            ((unitaryWeightBasis dA).tensorProduct (unitaryWeightBasis dB))).symm u) v) := by
  let bj := unitaryWeightBasis dj
  let bAB := (unitaryWeightBasis dA).tensorProduct (unitaryWeightBasis dB)
  let f := (LinearMap.toMatrix bj bAB).symm u
  intro U
  have hcomp : f ∘ₗ TauCeti.SU2.symPower dj U =
      ((TauCeti.SU2.symPower dA).tprod (TauCeti.SU2.symPower dB)) U ∘ₗ f := by
    apply (LinearMap.toMatrix bj bAB).injective
    rw [LinearMap.toMatrix_comp bj bj bAB, LinearMap.toMatrix_comp bj bAB bAB,
      toMatrix_repSpin_toSL' dj U, toMatrix_tprod_symPower' dA dB U,
      LinearEquiv.apply_symm_apply]
    exact (hu U).symm
  exact fun v ↦ LinearMap.congr_fun hcomp v

private lemma exists_scalar_of_isRestIntertwiner_ne_zero {dA dB dj : ℕ}
    {u₁ u₂ : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    (hu₁ : IsRestIntertwiner dA dB dj u₁) (hu₂ : IsRestIntertwiner dA dB dj u₂) (hne : u₂ ≠ 0) :
    ∃ η : ℂ, u₁ = η • u₂ := by
  let bj := unitaryWeightBasis dj
  let bAB := (unitaryWeightBasis dA).tensorProduct (unitaryWeightBasis dB)
  let f₁ := (LinearMap.toMatrix bj bAB).symm u₁
  let f₂ := (LinearMap.toMatrix bj bAB).symm u₂
  let φ₁ : Representation.IntertwiningMap (TauCeti.SU2.symPower dj)
      ((TauCeti.SU2.symPower dA).tprod (TauCeti.SU2.symPower dB)) :=
    LinearMap.intertwiningMap_of_isIntertwiningMap _ _ f₁ (restIntertwiner_toIntertwiningMap hu₁)
  let φ₂ : Representation.IntertwiningMap (TauCeti.SU2.symPower dj)
      ((TauCeti.SU2.symPower dA).tprod (TauCeti.SU2.symPower dB)) :=
    LinearMap.intertwiningMap_of_isIntertwiningMap _ _ f₂ (restIntertwiner_toIntertwiningMap hu₂)
  let e := (TauCeti.SU2.nonempty_clebschGordanEquiv dA dB).some
  let ψ₁ := e.toIntertwiningMap.comp φ₁
  let ψ₂ := e.toIntertwiningMap.comp φ₂
  let deg (k : Fin (min dA dB + 1)) : ℕ := dA + dB - 2 * k.val
  have : IsSimpleModule (MonoidAlgebra ℂ TauCeti.SU2) (TauCeti.SU2.symPower dj).asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule _).mp
      (TauCeti.SU2.isIrreducible_symPower dj)
  let compOf (ψ : Representation.IntertwiningMap (TauCeti.SU2.symPower dj)
      (Representation.directSum fun k : Fin (min dA dB + 1) ↦ TauCeti.SU2.symPower (deg k)))
      (k : Fin (min dA dB + 1)) :
      Representation.IntertwiningMap (TauCeti.SU2.symPower dj) (TauCeti.SU2.symPower (deg k)) :=
    LinearMap.intertwiningMap_of_isIntertwiningMap _ _
      (DirectSum.component ℂ (Fin (min dA dB + 1))
        (fun i ↦ Sym[ℂ]^(deg i)(Fin 2 → ℂ)) k ∘ₗ ψ.toLinearMap) fun U v ↦ by
      have hU := LinearMap.congr_fun (ψ.isIntertwining' U) v
      simp only [LinearMap.comp_apply, Representation.directSum_apply] at hU ⊢
      rw [hU]
      change (DirectSum.lmap (fun x ↦ TauCeti.SU2.symPower (deg x) U) (ψ.toLinearMap v)) k = _
      rw [DirectSum.lmap_apply]
      rfl
  have hcomp_zero : ∀ (ψ : Representation.IntertwiningMap (TauCeti.SU2.symPower dj)
      (Representation.directSum fun k : Fin (min dA dB + 1) ↦ TauCeti.SU2.symPower (deg k)))
      (k : Fin (min dA dB + 1)), deg k ≠ dj → compOf ψ k = 0 := by
    intro ψ k hne_deg
    have : IsSimpleModule (MonoidAlgebra ℂ TauCeti.SU2) (TauCeti.SU2.symPower (deg k)).asModule :=
      (Representation.irreducible_iff_isSimpleModule_asModule _).mp
        (TauCeti.SU2.isIrreducible_symPower (deg k))
    have hempty : IsEmpty ((TauCeti.SU2.symPower dj).asModule ≃ₗ[MonoidAlgebra ℂ TauCeti.SU2]
        (TauCeti.SU2.symPower (deg k)).asModule) :=
      ⟨fun L ↦ hne_deg ((TauCeti.SU2.nonempty_equiv_symPower_iff (d := dj) (deg k)).mp
        ⟨TauCeti.Representation.equivOfAsModuleLinearEquiv L⟩).symm⟩
    have hzero : (Representation.IntertwiningMap.equivLinearMapAsModule _ _) (compOf ψ k) = 0 :=
      TauCeti.hom_eq_zero_of_isEmpty_linearEquiv hempty _
    exact (Representation.IntertwiningMap.equivLinearMapAsModule _ _).injective
      (hzero.trans (map_zero _).symm)
  have hψ₂_ne : ψ₂ ≠ 0 := by
    intro h0
    apply hne
    have hf₂0 : f₂ = 0 := LinearMap.ext fun v ↦ e.injective (by
      simpa [ψ₂, φ₂] using congrArg (fun L ↦ L.toLinearMap v) h0)
    simpa [f₂] using congrArg (LinearMap.toMatrix bj bAB) hf₂0
  have hex_k : ∃ k₀ : Fin (min dA dB + 1), deg k₀ = dj := by
    by_contra h
    push Not at h
    apply hψ₂_ne
    refine Representation.IntertwiningMap.ext
      (LinearMap.ext fun v ↦ DirectSum.ext_component ℂ fun k ↦ ?_)
    simpa [compOf] using congrArg (fun L ↦ L.toLinearMap v) (hcomp_zero ψ₂ k (h k))
  obtain ⟨k₀, hk₀⟩ := hex_k
  have hdeg_inj {k : Fin (min dA dB + 1)} (hk : k ≠ k₀) : deg k ≠ dj := by
    intro hEq
    apply hk; apply Fin.ext
    have h1 : k.val ≤ min dA dB := Nat.lt_succ_iff.mp k.isLt
    have h2 : k₀.val ≤ min dA dB := Nat.lt_succ_iff.mp k₀.isLt
    dsimp only [deg] at hEq hk₀; omega
  have hcomp_ne : compOf ψ₂ k₀ ≠ 0 := by
    intro h0
    apply hψ₂_ne
    refine Representation.IntertwiningMap.ext
      (LinearMap.ext fun v ↦ DirectSum.ext_component ℂ fun k ↦ ?_)
    by_cases hk : k = k₀
    · subst hk; simpa [compOf] using congrArg (fun L ↦ L.toLinearMap v) h0
    · simpa [compOf] using congrArg (fun L ↦ L.toLinearMap v) (hcomp_zero ψ₂ k (hdeg_inj hk))
  have : IsSimpleModule (MonoidAlgebra ℂ TauCeti.SU2) (TauCeti.SU2.symPower (deg k₀)).asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule _).mp
      (TauCeti.SU2.isIrreducible_symPower (deg k₀))
  have hfin1 : Module.finrank ℂ (Representation.IntertwiningMap (TauCeti.SU2.symPower dj)
      (TauCeti.SU2.symPower (deg k₀))) = 1 := by
    rw [(Representation.IntertwiningMap.equivLinearMapAsModule _ _).finrank_eq]
    have hE : Nonempty ((TauCeti.SU2.symPower dj).Equiv (TauCeti.SU2.symPower (deg k₀))) :=
      (TauCeti.SU2.nonempty_equiv_symPower_iff (d := dj) (deg k₀)).mpr hk₀.symm
    exact (TauCeti.Representation.asModuleLinearEquivOfEquiv hE.some).finrank_linearMap_eq_one
  have hspan_top : Submodule.span ℂ {compOf ψ₂ k₀} = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hcomp_ne, hfin1])
  rcases Submodule.mem_span_singleton.mp (hspan_top.symm ▸ trivial :
      compOf ψ₁ k₀ ∈ Submodule.span ℂ {compOf ψ₂ k₀}) with ⟨η, hη⟩
  have hψ_eq : ψ₁ = η • ψ₂ := by
    refine Representation.IntertwiningMap.ext
      (LinearMap.ext fun v ↦ DirectSum.ext_component ℂ fun k ↦ ?_)
    by_cases hk : k = k₀
    · subst hk; simpa [compOf] using congrArg (fun L ↦ L.toLinearMap v) hη.symm
    · have hv1 : DirectSum.component ℂ _ _ k (ψ₁ v) = 0 := by
        simpa [compOf] using congrArg (fun L ↦ L.toLinearMap v) (hcomp_zero ψ₁ k (hdeg_inj hk))
      have hv2 : DirectSum.component ℂ _ _ k (ψ₂ v) = 0 := by
        simpa [compOf] using congrArg (fun L ↦ L.toLinearMap v) (hcomp_zero ψ₂ k (hdeg_inj hk))
      simpa [map_smul, hv2] using hv1
  have hf_eq : f₁ = η • f₂ := LinearMap.ext fun v ↦ e.injective (by
    simpa [ψ₁, ψ₂, φ₁, φ₂, map_smul] using congrArg (fun L ↦ L.toLinearMap v) hψ_eq)
  exact ⟨η, by simpa [f₁, f₂] using congrArg (LinearMap.toMatrix bj bAB) hf_eq⟩

/-- Any two isometric rest-frame intertwiners `u^{CD}` and `u^{DC}` for the same spin `j` are
related by `Ω_{CD} u^{CD} = η u^{DC}` for a unit complex phase `η` (`‖η‖ = 1`). -/
theorem exists_unit_phase_swapIntertwiner_mul {dC dD dj : ℕ}
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    {uDC : Matrix (Fin (dD + 1) × Fin (dC + 1)) (Fin (dj + 1)) ℂ}
    (huCD : IsIsometricRestIntertwiner dC dD dj uCD)
    (huDC : IsIsometricRestIntertwiner dD dC dj uDC) :
    ∃ η : ℂ, ‖η‖ = 1 ∧ swapIntertwiner dC dD * uCD = η • uDC := by
  have huDC_ne : uDC ≠ 0 := fun h0 ↦ by have h1 := congrFun₂ huDC.2 0 0; simp [h0] at h1
  have hswap_iso := isIsometricRestIntertwiner_swapIntertwiner_mul huCD
  obtain ⟨η, hη⟩ := exists_scalar_of_isRestIntertwiner_ne_zero hswap_iso.1 huDC.1 huDC_ne
  refine ⟨η, ?_, hη⟩
  have hiso := hswap_iso.2
  rw [hη, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, huDC.2] at hiso
  have h00 := congrFun₂ hiso 0 0
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.star_def,
    mul_comm (starRingEnd ℂ η) η, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h00
  have hsq : ‖η‖ ^ 2 = 1 := by exact_mod_cast h00
  have hnn : 0 ≤ ‖η‖ := norm_nonneg η
  nlinarith

/-- Direct equality `D^{j, 0}(Λ) = (D^{0, j}(Λ)⁻¹)ᴴ` up to the canonical trivial-factor index
equivalence `Fin (d + 1) × Fin 1 ≃ Fin 1 × Fin (d + 1)`. -/
theorem repABMatrix_zero_left_eq_conjTransposeInv_right (d : ℕ)
    (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) (a b : Fin (d + 1)) :
    repABMatrix d 0 A (a, 0) (b, 0) = (repABMatrix 0 d A⁻¹)ᴴ (0, a) (0, b) := by
  have h1 : repABMatrix d 0 A (a, 0) (b, 0) = repSpinMatrix d A a b := by
    simp [repABMatrix_apply, Matrix.kroneckerMap_apply]
  have h2 : (repABMatrix 0 d A⁻¹)ᴴ (0, a) (0, b) =
      repSpinMatrix d (conjTransposeInvSL (conjTransposeSL A⁻¹)) a b := by
    rw [← repABMatrix_conjTransposeSL]
    simp [repABMatrix_apply, Matrix.kroneckerMap_apply]
  have hgrp : conjTransposeInvSL (conjTransposeSL A⁻¹) = A := by
    rw [conjTransposeInvSL_apply, conjTransposeSL_conjTransposeSL, inv_inv]
  rw [h1, h2, hgrp]

/-! ### 4. Four-Momentum Polynomial Realization of the Twisted Spin Sum -/

/-- Explicit four-momentum polynomial matrix realizing the twisted spin sum `Π^{AB, CD}(p)`. -/
def twistedSpinSumPoly {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    {uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    (huAB : IsRestIntertwiner dA dB dj uAB) (huCD : IsRestIntertwiner dC dD dj uCD) :
    Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dC + 1) × Fin (dD + 1)) (MvPolynomial (Fin 4) ℂ) :=
  Matrix.of fun a b ↦
    MvPolynomial.C ((2 * m : ℂ)⁻¹) *
      ∑ c : Fin (dD + 1) × Fin (dC + 1),
        spinSumPoly hm huAB (isRestIntertwiner_swapIntertwiner_mul huCD) a c *
          MvPolynomial.C (swapIntertwiner dC dD c b)

/-- Definitional unfolding of `twistedSpinSumPoly`. -/
theorem twistedSpinSumPoly_def {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    {uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    (huAB : IsRestIntertwiner dA dB dj uAB) (huCD : IsRestIntertwiner dC dD dj uCD) :
    twistedSpinSumPoly hm huAB huCD =
      Matrix.of fun a b ↦
        MvPolynomial.C ((2 * m : ℂ)⁻¹) *
          ∑ c : Fin (dD + 1) × Fin (dC + 1),
            spinSumPoly hm huAB (isRestIntertwiner_swapIntertwiner_mul huCD) a c *
              MvPolynomial.C (swapIntertwiner dC dD c b) := by rfl

/-- On the positive-energy mass shell, `twistedSpinSumPoly` evaluates to `twistedSpinSum`. -/
theorem twistedSpinSumPoly_eval_massShellVec {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    {uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    (huAB : IsRestIntertwiner dA dB dj uAB) (huCD : IsRestIntertwiner dC dD dj uCD)
    (p : Fin 3 → ℝ) :
    (twistedSpinSumPoly hm huAB huCD).map
        (MvPolynomial.eval (fun μ ↦ (massShellVec m p μ : ℂ))) =
      twistedSpinSum hm uAB uCD p := by
  rw [twistedSpinSum_eq_spinSum_mul_swapIntertwiner hm uAB uCD p,
    ← spinSumPoly_eval_massShellVec hm huAB (isRestIntertwiner_swapIntertwiner_mul huCD) p]
  ext a b
  rw [twistedSpinSumPoly_def]
  simp only [Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul,
    map_mul, map_sum, MvPolynomial.eval_C]

/-- Every entry of `twistedSpinSumPoly` has definite four-momentum parity `(-1)^{dA + dC}`. -/
theorem twistedSpinSumPoly_parity {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    {uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    (huAB : IsRestIntertwiner dA dB dj uAB) (huCD : IsRestIntertwiner dC dD dj uCD)
    (a : Fin (dA + 1) × Fin (dB + 1)) (b : Fin (dC + 1) × Fin (dD + 1)) :
    MvPolynomial.aeval (fun μ : Fin 4 ↦ (-MvPolynomial.X μ : MvPolynomial (Fin 4) ℂ))
        (twistedSpinSumPoly hm huAB huCD a b) =
      ((-1 : ℂ) ^ (dA + dC)) • twistedSpinSumPoly hm huAB huCD a b := by
  rw [twistedSpinSumPoly_def]
  simp only [Matrix.of_apply, map_mul, map_sum, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
    spinSumPoly_parity hm huAB (isRestIntertwiner_swapIntertwiner_mul huCD), smul_mul_assoc,
    ← Finset.smul_sum, mul_smul_comm]

/-- Only monomials whose total degree satisfies `IsAdmissibleGammaDegree dA dB dD dC d` can have
nonzero coefficient in `twistedSpinSumPoly`. -/
theorem twistedSpinSumPoly_coeff_eq_zero_of_not_admissible {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    {uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    (huAB : IsRestIntertwiner dA dB dj uAB) (huCD : IsRestIntertwiner dC dD dj uCD)
    (a : Fin (dA + 1) × Fin (dB + 1)) (b : Fin (dC + 1) × Fin (dD + 1))
    (s : Fin 4 →₀ ℕ) (hs : ¬ IsAdmissibleGammaDegree dA dB dD dC (s.sum fun _ k ↦ k)) :
    (twistedSpinSumPoly hm huAB huCD a b).coeff s = 0 := by
  have hs' : (∑ μ : Fin 4, s μ) ∉ admissibleGammaDegrees dA dB dD dC := by
    rw [mem_admissibleGammaDegrees_iff, ← Finsupp.sum_fintype s (fun _ n ↦ n) (fun _ ↦ rfl)]
    exact hs
  rw [twistedSpinSumPoly_def]
  simp only [Matrix.of_apply, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_zero]
  · simp
  · intro c _
    rw [mul_comm, MvPolynomial.coeff_C_mul,
      spinSumPoly_coeff_eq_zero_of_not_admissible hm huAB
        (isRestIntertwiner_swapIntertwiner_mul huCD) a c s hs', mul_zero]

private lemma eval_aeval_neg_fin4' (P : MvPolynomial (Fin 4) ℂ) (p : Fin 4 → ℝ) :
    MvPolynomial.eval (fun μ ↦ -(p μ : ℂ)) P =
      MvPolynomial.eval (fun μ ↦ (p μ : ℂ))
        (MvPolynomial.aeval (fun μ : Fin 4 ↦ (-MvPolynomial.X μ : MvPolynomial (Fin 4) ℂ)) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | mul_X f μ hf =>
    rw [map_mul, map_mul, map_mul, hf, MvPolynomial.aeval_X, map_neg, MvPolynomial.eval_X,
      MvPolynomial.eval_X]

/-- Polynomial realization of the massive twisted spin sum: there exists a matrix `P` of
four-variable polynomials matching `Π^{AB, CD}(p)` on the mass shell, having parity
`(-1)^{2A + 2C}`, and supported exclusively on admissible degrees `IsAdmissibleGammaDegree dA dB
dD dC d`. -/
theorem exists_twistedSpinSum_mvPolynomial {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    {uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    (huAB : IsRestIntertwiner dA dB dj uAB) (huCD : IsRestIntertwiner dC dD dj uCD) :
    ∃ P : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dC + 1) × Fin (dD + 1))
        (MvPolynomial (Fin 4) ℂ),
      (∀ p : Fin 3 → ℝ,
        P.map (MvPolynomial.eval (fun μ ↦ (massShellVec m p μ : ℂ))) =
          twistedSpinSum hm uAB uCD p) ∧
      (∀ a b,
        MvPolynomial.aeval (fun μ : Fin 4 ↦ (-MvPolynomial.X μ : MvPolynomial (Fin 4) ℂ))
            (P a b) =
          ((-1 : ℂ) ^ (dA + dC)) • P a b) ∧
      (∀ p : Fin 4 → ℝ,
        P.map (MvPolynomial.eval (fun μ ↦ -(p μ : ℂ))) =
          ((-1 : ℂ) ^ (dA + dC)) • P.map (MvPolynomial.eval (fun μ ↦ (p μ : ℂ)))) ∧
      (∀ a b (s : Fin 4 →₀ ℕ),
        ¬ IsAdmissibleGammaDegree dA dB dD dC (s.sum fun _ k ↦ k) →
          (P a b).coeff s = 0) := by
  refine ⟨twistedSpinSumPoly hm huAB huCD,
    twistedSpinSumPoly_eval_massShellVec hm huAB huCD,
    twistedSpinSumPoly_parity hm huAB huCD,
    fun p ↦ ?_,
    twistedSpinSumPoly_coeff_eq_zero_of_not_admissible hm huAB huCD⟩
  ext a b
  rw [Matrix.map_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, eval_aeval_neg_fin4',
    twistedSpinSumPoly_parity hm huAB huCD a b, MvPolynomial.smul_eq_C_mul, map_mul,
    MvPolynomial.eval_C]

/-! ### 5. Covariant Differential Operator `P(-i∂)` and Position-Space Field Equations -/

/-- Coordinate partial derivative `∂_μ f(x)` of a complex-valued function on Minkowski space. -/
def partialDeriv (μ : Fin 4) (f : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) : ℂ :=
  deriv (fun t : ℝ ↦ f (Function.update x μ t)) (x μ)

/-- Definitional unfolding of `partialDeriv`. -/
theorem partialDeriv_def (μ : Fin 4) (f : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) :
    partialDeriv μ f x = deriv (fun t : ℝ ↦ f (Function.update x μ t)) (x μ) := by rfl

/-- Covariant momentum differential operator `-i η_{μμ} ∂_μ = -i ∂^μ` acting on scalar fields. -/
def covMomentumOp (μ : Fin 4) (f : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) : ℂ :=
  (-Complex.I) * (minkowskiMetric μ μ : ℂ) * partialDeriv μ f x

/-- Definitional unfolding of `covMomentumOp`. -/
theorem covMomentumOp_def (μ : Fin 4) (f : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) :
    covMomentumOp μ f x =
      (-Complex.I) * (minkowskiMetric μ μ : ℂ) * partialDeriv μ f x := by rfl

/-- Monomial differential operator `(-i ∂^0)^{s_0} (-i ∂^1)^{s_1} (-i ∂^2)^{s_2} (-i ∂^3)^{s_3}`. -/
def monomialDiffOp (s : Fin 4 →₀ ℕ) (f : (Fin 4 → ℝ) → ℂ) : (Fin 4 → ℝ) → ℂ :=
  (covMomentumOp 0)^[s 0] ((covMomentumOp 1)^[s 1]
    ((covMomentumOp 2)^[s 2] ((covMomentumOp 3)^[s 3] f)))

/-- Definitional unfolding of `monomialDiffOp`. -/
theorem monomialDiffOp_def (s : Fin 4 →₀ ℕ) (f : (Fin 4 → ℝ) → ℂ) :
    monomialDiffOp s f =
      (covMomentumOp 0)^[s 0] ((covMomentumOp 1)^[s 1]
        ((covMomentumOp 2)^[s 2] ((covMomentumOp 3)^[s 3] f))) := by rfl

/-- Evaluation `P(-i∂) f(x)` of a four-variable polynomial as a differential operator. -/
def evalDiffOp (P : MvPolynomial (Fin 4) ℂ) (f : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) : ℂ :=
  ∑ s ∈ P.support, P.coeff s * monomialDiffOp s f x

/-- Definitional unfolding of `evalDiffOp`. -/
theorem evalDiffOp_def (P : MvPolynomial (Fin 4) ℂ) (f : (Fin 4 → ℝ) → ℂ) (x : Fin 4 → ℝ) :
    evalDiffOp P f x = ∑ s ∈ P.support, P.coeff s * monomialDiffOp s f x := by rfl

/-- Matrix polynomial differential operator `(P(-i∂) ψ)(x)_a = ∑_b P_{ab}(-i∂) ψ_b(x)`. -/
def evalMatrixDiffOp {ι κ : Type*} [Fintype κ]
    (P : Matrix ι κ (MvPolynomial (Fin 4) ℂ))
    (ψ : (Fin 4 → ℝ) → κ → ℂ) (x : Fin 4 → ℝ) (a : ι) : ℂ :=
  ∑ b : κ, evalDiffOp (P a b) (fun y ↦ ψ y b) x

/-- Definitional unfolding of `evalMatrixDiffOp`. -/
theorem evalMatrixDiffOp_def {ι κ : Type*} [Fintype κ]
    (P : Matrix ι κ (MvPolynomial (Fin 4) ℂ))
    (ψ : (Fin 4 → ℝ) → κ → ℂ) (x : Fin 4 → ℝ) (a : ι) :
    evalMatrixDiffOp P ψ x a = ∑ b : κ, evalDiffOp (P a b) (fun y ↦ ψ y b) x := by rfl

private lemma minkowskiMetric_diag_mul (p : Fin 4 → ℝ) (μ : Fin 4) :
    minkowskiMetric μ μ * p μ = lowerIndex p μ := by
  fin_cases μ <;> simp [minkowskiMetric_apply, TauCeti.minkowskiDual_def, lowerIndex_apply]

private lemma minkowskiMetric_diag_sq (μ : Fin 4) :
    (minkowskiMetric μ μ : ℂ) * (minkowskiMetric μ μ : ℂ) = 1 := by
  fin_cases μ <;> simp [minkowskiMetric_apply, TauCeti.minkowskiDual_def]

private lemma hasDerivAt_minkowskiDot_update (p x : Fin 4 → ℝ) (μ : Fin 4) :
    HasDerivAt (fun t : ℝ ↦ minkowskiDot p (Function.update x μ t))
      (minkowskiMetric μ μ * p μ) (x μ) := by
  have hfn : (fun t : ℝ ↦ minkowskiDot p (Function.update x μ t)) =
      fun t : ℝ ↦ ∑ ν : Fin 4, lowerIndex p ν * Function.update x μ t ν := by
    funext t; exact minkowskiDot_eq_sum_lower p (Function.update x μ t)
  rw [hfn, minkowskiMetric_diag_mul]
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ ν : Fin 4, lowerIndex p ν * Function.update x μ t ν)
      (∑ ν : Fin 4, if ν = μ then lowerIndex p ν else 0) (x μ) := by
    refine HasDerivAt.fun_sum fun ν _ ↦ ?_
    by_cases hν : ν = μ
    · subst hν; simpa using (hasDerivAt_id (x ν)).const_mul (lowerIndex p ν)
    · have hconst : (fun t : ℝ ↦ lowerIndex p ν * Function.update x μ t ν) =
          fun _ ↦ lowerIndex p ν * x ν := by funext t; simp [Function.update_of_ne hν]
      rw [hconst, ite_eq_right_iff.mpr (fun h ↦ absurd h hν)]
      exact hasDerivAt_const (x μ) (lowerIndex p ν * x ν)
  simpa [Finset.sum_ite_eq'] using hsum

private lemma hasDerivAt_exp_term (c α : ℂ) (p x : Fin 4 → ℝ) (μ : Fin 4) :
    HasDerivAt
      (fun t : ℝ ↦ c * Complex.exp (α * (minkowskiDot p (Function.update x μ t) : ℂ)))
      (α * (minkowskiMetric μ μ * p μ : ℂ) *
        (c * Complex.exp (α * (minkowskiDot p x : ℂ)))) (x μ) := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ (minkowskiDot p (Function.update x μ t) : ℂ))
      ((minkowskiMetric μ μ * p μ : ℝ) : ℂ) (x μ) :=
    (hasDerivAt_minkowskiDot_update p x μ).ofReal_comp
  have hd2 := (hd1.const_mul α).cexp.const_mul c
  simp only [Function.update_eq_self] at hd2
  convert hd2 using 1
  push_cast; ring

private lemma covMomentumOp_exp_sum {ι : Type*} (s : Finset ι)
    (c α : ι → ℂ) (p : ι → Fin 4 → ℝ) (μ : Fin 4) :
    covMomentumOp μ
        (fun x ↦ ∑ i ∈ s, c i * Complex.exp (α i * (minkowskiDot (p i) x : ℂ))) =
      fun x ↦ ∑ i ∈ s, ((-Complex.I * α i * (p i μ : ℂ)) * c i) *
        Complex.exp (α i * (minkowskiDot (p i) x : ℂ)) := by
  funext x
  rw [covMomentumOp_def, partialDeriv_def]
  have hd : HasDerivAt
      (fun t : ℝ ↦ ∑ i ∈ s, c i * Complex.exp (α i * (minkowskiDot (p i)
        (Function.update x μ t) : ℂ)))
      (∑ i ∈ s, α i * (minkowskiMetric μ μ * p i μ : ℂ) *
        (c i * Complex.exp (α i * (minkowskiDot (p i) x : ℂ)))) (x μ) :=
    HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_exp_term (c i) (α i) (p i) x μ
  rw [hd.deriv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsq := minkowskiMetric_diag_sq μ
  calc (-Complex.I) * (minkowskiMetric μ μ : ℂ) *
          (α i * (minkowskiMetric μ μ * (p i μ : ℂ)) *
            (c i * Complex.exp (α i * (minkowskiDot (p i) x : ℂ))))
      = (-Complex.I * α i * (p i μ : ℂ)) *
          ((minkowskiMetric μ μ : ℂ) * (minkowskiMetric μ μ : ℂ)) *
          (c i * Complex.exp (α i * (minkowskiDot (p i) x : ℂ))) := by ring
    _ = ((-Complex.I * α i * (p i μ : ℂ)) * c i) *
          Complex.exp (α i * (minkowskiDot (p i) x : ℂ)) := by rw [hsq]; ring

private lemma covMomentumOp_iterate_exp_sum {ι : Type*} (s : Finset ι)
    (c α : ι → ℂ) (p : ι → Fin 4 → ℝ) (μ : Fin 4) (n : ℕ) :
    (covMomentumOp μ)^[n]
        (fun x ↦ ∑ i ∈ s, c i * Complex.exp (α i * (minkowskiDot (p i) x : ℂ))) =
      fun x ↦ ∑ i ∈ s, ((-Complex.I * α i * (p i μ : ℂ)) ^ n * c i) *
        Complex.exp (α i * (minkowskiDot (p i) x : ℂ)) := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, covMomentumOp_exp_sum, ih]
    funext x
    exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma monomialDiffOp_exp_sum {ι : Type*} (s : Finset ι)
    (c α : ι → ℂ) (p : ι → Fin 4 → ℝ) (m : Fin 4 →₀ ℕ) (x : Fin 4 → ℝ) :
    monomialDiffOp m
        (fun y ↦ ∑ i ∈ s, c i * Complex.exp (α i * (minkowskiDot (p i) y : ℂ))) x =
      ∑ i ∈ s, (∏ μ : Fin 4, (-Complex.I * α i * (p i μ : ℂ)) ^ m μ) *
        (c i * Complex.exp (α i * (minkowskiDot (p i) x : ℂ))) := by
  rw [monomialDiffOp_def, covMomentumOp_iterate_exp_sum, covMomentumOp_iterate_exp_sum,
    covMomentumOp_iterate_exp_sum, covMomentumOp_iterate_exp_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.prod_univ_four]; ring

private lemma evalDiffOp_exp_sum {ι : Type*} (s : Finset ι)
    (P : MvPolynomial (Fin 4) ℂ) (c α : ι → ℂ) (p : ι → Fin 4 → ℝ) (x : Fin 4 → ℝ) :
    evalDiffOp P
        (fun y ↦ ∑ i ∈ s, c i * Complex.exp (α i * (minkowskiDot (p i) y : ℂ))) x =
      ∑ i ∈ s, MvPolynomial.eval (fun μ ↦ -Complex.I * α i * (p i μ : ℂ)) P *
        (c i * Complex.exp (α i * (minkowskiDot (p i) x : ℂ))) := by
  rw [evalDiffOp_def]
  simp only [monomialDiffOp_exp_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- Action of `partialDeriv μ` on a positive-frequency plane wave. -/
theorem partialDeriv_exp_pos (μ : Fin 4) (c : ℂ) (p x : Fin 4 → ℝ) :
    partialDeriv μ (fun y ↦ c * Complex.exp (Complex.I * (minkowskiDot p y : ℂ))) x =
      Complex.I * (minkowskiMetric μ μ * p μ : ℂ) *
        (c * Complex.exp (Complex.I * (minkowskiDot p x : ℂ))) := by
  rw [partialDeriv_def]; exact (hasDerivAt_exp_term c Complex.I p x μ).deriv

/-- Action of `covMomentumOp μ` on a positive-frequency plane wave:
`-i ∂^μ e^{i p·x} = p^μ e^{i p·x}`. -/
theorem covMomentumOp_exp_pos (μ : Fin 4) (c : ℂ) (p x : Fin 4 → ℝ) :
    covMomentumOp μ (fun y ↦ c * Complex.exp (Complex.I * (minkowskiDot p y : ℂ))) x =
      (p μ : ℂ) * (c * Complex.exp (Complex.I * (minkowskiDot p x : ℂ))) := by
  have h := congrFun (covMomentumOp_exp_sum (Finset.univ : Finset Unit)
    (fun _ ↦ c) (fun _ ↦ Complex.I) (fun _ ↦ p) μ) x
  simp only [Fintype.sum_unique, neg_mul, Complex.I_mul_I, neg_neg, one_mul] at h
  simpa only [mul_assoc] using h

/-- Action of `covMomentumOp μ` on a negative-frequency plane wave:
`-i ∂^μ e^{-i p·x} = -p^μ e^{-i p·x}`. -/
theorem covMomentumOp_exp_neg (μ : Fin 4) (c : ℂ) (p x : Fin 4 → ℝ) :
    covMomentumOp μ (fun y ↦ c * Complex.exp (-Complex.I * (minkowskiDot p y : ℂ))) x =
      -(p μ : ℂ) * (c * Complex.exp (-Complex.I * (minkowskiDot p x : ℂ))) := by
  have h := congrFun (covMomentumOp_exp_sum (Finset.univ : Finset Unit)
    (fun _ ↦ c) (fun _ ↦ -Complex.I) (fun _ ↦ p) μ) x
  simp only [Fintype.sum_unique, mul_neg, neg_mul, neg_neg, Complex.I_mul_I] at h
  simpa only [neg_mul, one_mul, mul_assoc] using h

/-- Action of `evalDiffOp P` on a positive-frequency plane wave:
`P(-i∂) (c e^{i p·x}) = P(p) (c e^{i p·x})`. -/
theorem evalDiffOp_exp_pos (P : MvPolynomial (Fin 4) ℂ) (c : ℂ) (p x : Fin 4 → ℝ) :
    evalDiffOp P (fun y ↦ c * Complex.exp (Complex.I * (minkowskiDot p y : ℂ))) x =
      MvPolynomial.eval (fun μ ↦ (p μ : ℂ)) P *
        (c * Complex.exp (Complex.I * (minkowskiDot p x : ℂ))) := by
  have h := evalDiffOp_exp_sum (Finset.univ : Finset Unit) P
    (fun _ ↦ c) (fun _ ↦ Complex.I) (fun _ ↦ p) x
  simp only [Fintype.sum_unique, neg_mul, Complex.I_mul_I, neg_neg, one_mul] at h
  exact h

/-- Action of `evalDiffOp P` on a negative-frequency plane wave:
`P(-i∂) (c e^{-i p·x}) = P(-p) (c e^{-i p·x})`. -/
theorem evalDiffOp_exp_neg (P : MvPolynomial (Fin 4) ℂ) (c : ℂ) (p x : Fin 4 → ℝ) :
    evalDiffOp P (fun y ↦ c * Complex.exp (-Complex.I * (minkowskiDot p y : ℂ))) x =
      MvPolynomial.eval (fun μ ↦ -(p μ : ℂ)) P *
        (c * Complex.exp (-Complex.I * (minkowskiDot p x : ℂ))) := by
  have h := evalDiffOp_exp_sum (Finset.univ : Finset Unit) P
    (fun _ ↦ c) (fun _ ↦ -Complex.I) (fun _ ↦ p) x
  simp only [Fintype.sum_unique, mul_neg, neg_mul, neg_neg, Complex.I_mul_I, one_mul] at h
  simpa only [neg_mul] using h

/-- Positive-frequency on-shell free-field mode `e^{i p·x} u^{AB}(p) a`. -/
def posFreqMode {dA dB dj : ℕ} {m : ℝ} (hm : 0 < m)
    (u : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (p : Fin 3 → ℝ) (amp : Fin (dj + 1) → ℂ) (x : Fin 4 → ℝ)
    (a : Fin (dA + 1) × Fin (dB + 1)) : ℂ :=
  Complex.exp (Complex.I * (minkowskiDot (massShellVec m p) x : ℂ)) *
    (boostedU hm u p *ᵥ amp) a

/-- Definitional unfolding of `posFreqMode`. -/
theorem posFreqMode_def {dA dB dj : ℕ} {m : ℝ} (hm : 0 < m)
    (u : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (p : Fin 3 → ℝ) (amp : Fin (dj + 1) → ℂ) (x : Fin 4 → ℝ)
    (a : Fin (dA + 1) × Fin (dB + 1)) :
    posFreqMode hm u p amp x a =
      Complex.exp (Complex.I * (minkowskiDot (massShellVec m p) x : ℂ)) *
        (boostedU hm u p *ᵥ amp) a := by rfl

/-- Negative-frequency on-shell free-field mode with canonical phase `(-1)^{2B}`:
`(-1)^{2B} e^{-i p·x} v^{AB}(p) a†`. -/
def negFreqMode {dA dB dj : ℕ} {m : ℝ} (hm : 0 < m)
    (u : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (p : Fin 3 → ℝ) (amp : Fin (dj + 1) → ℂ) (x : Fin 4 → ℝ)
    (a : Fin (dA + 1) × Fin (dB + 1)) : ℂ :=
  (-1 : ℂ) ^ dB * Complex.exp (-Complex.I * (minkowskiDot (massShellVec m p) x : ℂ)) *
    (boostedV hm (conjRestIntertwinerOf u) p *ᵥ amp) a

/-- Definitional unfolding of `negFreqMode`. -/
theorem negFreqMode_def {dA dB dj : ℕ} {m : ℝ} (hm : 0 < m)
    (u : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (p : Fin 3 → ℝ) (amp : Fin (dj + 1) → ℂ) (x : Fin 4 → ℝ)
    (a : Fin (dA + 1) × Fin (dB + 1)) :
    negFreqMode hm u p amp x a =
      (-1 : ℂ) ^ dB * Complex.exp (-Complex.I * (minkowskiDot (massShellVec m p) x : ℂ)) *
        (boostedV hm (conjRestIntertwinerOf u) p *ᵥ amp) a := by rfl

/-- Combined positive- and negative-frequency on-shell free-field mode. -/
def freeFieldMode {dA dB dj : ℕ} {m : ℝ} (hm : 0 < m)
    (u : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (p : Fin 3 → ℝ) (ampPos ampNeg : Fin (dj + 1) → ℂ) (x : Fin 4 → ℝ)
    (a : Fin (dA + 1) × Fin (dB + 1)) : ℂ :=
  posFreqMode hm u p ampPos x a + negFreqMode hm u p ampNeg x a

/-- Definitional unfolding of `freeFieldMode`. -/
theorem freeFieldMode_def {dA dB dj : ℕ} {m : ℝ} (hm : 0 < m)
    (u : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (p : Fin 3 → ℝ) (ampPos ampNeg : Fin (dj + 1) → ℂ) (x : Fin 4 → ℝ)
    (a : Fin (dA + 1) × Fin (dB + 1)) :
    freeFieldMode hm u p ampPos ampNeg x a =
      posFreqMode hm u p ampPos x a + negFreqMode hm u p ampNeg x a := by rfl

/-- Finite on-shell free-field wavepacket summing positive- and negative-frequency modes. -/
def freeFieldPacket {ι : Type*} [Fintype ι] {dA dB dj : ℕ} {m : ℝ} (hm : 0 < m)
    (u : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (p : ι → Fin 3 → ℝ) (ampPos ampNeg : ι → Fin (dj + 1) → ℂ) (x : Fin 4 → ℝ)
    (a : Fin (dA + 1) × Fin (dB + 1)) : ℂ :=
  ∑ i : ι, freeFieldMode hm u (p i) (ampPos i) (ampNeg i) x a

/-- Definitional unfolding of `freeFieldPacket`. -/
theorem freeFieldPacket_def {ι : Type*} [Fintype ι] {dA dB dj : ℕ} {m : ℝ} (hm : 0 < m)
    (u : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (p : ι → Fin 3 → ℝ) (ampPos ampNeg : ι → Fin (dj + 1) → ℂ) (x : Fin 4 → ℝ)
    (a : Fin (dA + 1) × Fin (dB + 1)) :
    freeFieldPacket hm u p ampPos ampNeg x a =
      ∑ i : ι, freeFieldMode hm u (p i) (ampPos i) (ampNeg i) x a := by rfl

private lemma parity_phase_cancel {dA dB dC dD dj : ℕ}
    (hcgAB : IsClebschGordanHalfInt dA dB dj) (hcgCD : IsClebschGordanHalfInt dC dD dj) :
    (-1 : ℂ) ^ (dA + dC) * (-1 : ℂ) ^ dD = (-1 : ℂ) ^ dB := by
  rcases (isClebschGordanHalfInt_iff.mp hcgAB).2.2.2 with ⟨r, hr⟩
  rcases (isClebschGordanHalfInt_iff.mp hcgCD).2.2.2 with ⟨s, hs⟩
  have hsum : Even (dA + dC + dD + dB) := ⟨r + s - dj, by omega⟩
  have h1 : (-1 : ℂ) ^ (dA + dC + dD + dB) = 1 := hsum.neg_one_pow
  have hsq : (-1 : ℂ) ^ dB * (-1 : ℂ) ^ dB = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc (-1 : ℂ) ^ (dA + dC) * (-1 : ℂ) ^ dD
      = ((-1 : ℂ) ^ (dA + dC) * (-1 : ℂ) ^ dD * (-1 : ℂ) ^ dB) * (-1 : ℂ) ^ dB := by
        rw [mul_assoc, hsq, mul_one]
    _ = (-1 : ℂ) ^ (dA + dC + dD + dB) * (-1 : ℂ) ^ dB := by rw [← pow_add, ← pow_add]
    _ = (-1 : ℂ) ^ dB := by rw [h1, one_mul]

private lemma evalDiffOp_freeFieldMode (P : MvPolynomial (Fin 4) ℂ)
    {dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    (uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ)
    (p : Fin 3 → ℝ) (ampPos ampNeg : Fin (dj + 1) → ℂ) (x : Fin 4 → ℝ)
    (b : Fin (dC + 1) × Fin (dD + 1)) :
    evalDiffOp P (fun y ↦ freeFieldMode hm uCD p ampPos ampNeg y b) x =
      evalDiffOp P (fun y ↦ posFreqMode hm uCD p ampPos y b) x +
        evalDiffOp P (fun y ↦ negFreqMode hm uCD p ampNeg y b) x := by
  let c : Bool → ℂ := fun fl ↦
    if fl then (boostedU hm uCD p *ᵥ ampPos) b
    else (-1 : ℂ) ^ dD * (boostedV hm (conjRestIntertwinerOf uCD) p *ᵥ ampNeg) b
  let α : Bool → ℂ := fun fl ↦ if fl then Complex.I else -Complex.I
  let q : Bool → Fin 4 → ℝ := fun _ ↦ massShellVec m p
  have hsum : (fun y ↦ freeFieldMode hm uCD p ampPos ampNeg y b) =
      fun y ↦ ∑ fl : Bool, c fl * Complex.exp (α fl * (minkowskiDot (q fl) y : ℂ)) := by
    funext y
    rw [freeFieldMode_def, posFreqMode_def, negFreqMode_def, Fintype.sum_bool]
    dsimp only [c, α, q]
    simp only [↓reduceIte, Bool.false_eq_true]
    ring
  rw [hsum, evalDiffOp_exp_sum Finset.univ P c α q x, Fintype.sum_bool]
  have hpos : (fun y ↦ posFreqMode hm uCD p ampPos y b) =
      fun y ↦ (boostedU hm uCD p *ᵥ ampPos) b *
        Complex.exp (Complex.I * (minkowskiDot (massShellVec m p) y : ℂ)) := by
    funext y; rw [posFreqMode_def, mul_comm]
  have hneg : (fun y ↦ negFreqMode hm uCD p ampNeg y b) =
      fun y ↦ ((-1 : ℂ) ^ dD * (boostedV hm (conjRestIntertwinerOf uCD) p *ᵥ ampNeg) b) *
        Complex.exp (-Complex.I * (minkowskiDot (massShellVec m p) y : ℂ)) := by
    funext y; rw [negFreqMode_def]; ring
  rw [hpos, hneg, evalDiffOp_exp_pos, evalDiffOp_exp_neg]
  dsimp only [c, α, q]
  simp only [↓reduceIte, Bool.false_eq_true, neg_mul, mul_neg, neg_neg, Complex.I_mul_I, one_mul]

private lemma field_equation_pos_of_eval {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    {uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    (hiso : uCDᴴ * uCD = 1)
    (Q : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dC + 1) × Fin (dD + 1))
      (MvPolynomial (Fin 4) ℂ))
    (p : Fin 3 → ℝ)
    (hQ_eval : Q.map (MvPolynomial.eval (fun μ ↦ (massShellVec m p μ : ℂ))) =
      twistedSpinSum hm uAB uCD p)
    (amp : Fin (dj + 1) → ℂ) (x : Fin 4 → ℝ) :
    evalMatrixDiffOp Q (posFreqMode hm uCD p amp) x = posFreqMode hm uAB p amp x := by
  ext a
  rw [evalMatrixDiffOp_def, posFreqMode_def]
  have hfn (b : Fin (dC + 1) × Fin (dD + 1)) :
      (fun y ↦ posFreqMode hm uCD p amp y b) =
        fun y ↦ (boostedU hm uCD p *ᵥ amp) b *
          Complex.exp (Complex.I * (minkowskiDot (massShellVec m p) y : ℂ)) := by
    funext y; rw [posFreqMode_def, mul_comm]
  have hmul : (twistedSpinSum hm uAB uCD p *ᵥ (boostedU hm uCD p *ᵥ amp)) a =
      (boostedU hm uAB p *ᵥ amp) a := by
    rw [Matrix.mulVec_mulVec, twistedSpinSum_mul_boostedU hm uAB hiso p]
  calc ∑ b, evalDiffOp (Q a b) (fun y ↦ posFreqMode hm uCD p amp y b) x
      = ∑ b, twistedSpinSum hm uAB uCD p a b *
          ((boostedU hm uCD p *ᵥ amp) b *
            Complex.exp (Complex.I * (minkowskiDot (massShellVec m p) x : ℂ))) := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        have hb := congrFun₂ hQ_eval a b
        simp only [Matrix.map_apply] at hb
        rw [hfn b, evalDiffOp_exp_pos, hb]
    _ = Complex.exp (Complex.I * (minkowskiDot (massShellVec m p) x : ℂ)) *
          (twistedSpinSum hm uAB uCD p *ᵥ (boostedU hm uCD p *ᵥ amp)) a := by
        rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ ↦ by ring
    _ = Complex.exp (Complex.I * (minkowskiDot (massShellVec m p) x : ℂ)) *
          (boostedU hm uAB p *ᵥ amp) a := by rw [hmul]

private lemma field_equation_neg_of_eval_parity {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    (hcgAB : IsClebschGordanHalfInt dA dB dj) (hcgCD : IsClebschGordanHalfInt dC dD dj)
    {uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    (hiso : uCDᴴ * uCD = 1)
    (Q : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dC + 1) × Fin (dD + 1))
      (MvPolynomial (Fin 4) ℂ))
    (p : Fin 3 → ℝ)
    (hQ_eval : Q.map (MvPolynomial.eval (fun μ ↦ (massShellVec m p μ : ℂ))) =
      twistedSpinSum hm uAB uCD p)
    (hQ_par : ∀ a b, MvPolynomial.aeval
        (fun μ : Fin 4 ↦ (-MvPolynomial.X μ : MvPolynomial (Fin 4) ℂ)) (Q a b) =
      ((-1 : ℂ) ^ (dA + dC)) • Q a b)
    (amp : Fin (dj + 1) → ℂ) (x : Fin 4 → ℝ) :
    evalMatrixDiffOp Q (negFreqMode hm uCD p amp) x = negFreqMode hm uAB p amp x := by
  ext a
  rw [evalMatrixDiffOp_def, negFreqMode_def]
  have hfn (b : Fin (dC + 1) × Fin (dD + 1)) :
      (fun y ↦ negFreqMode hm uCD p amp y b) =
        fun y ↦ ((-1 : ℂ) ^ dD * (boostedV hm (conjRestIntertwinerOf uCD) p *ᵥ amp) b) *
          Complex.exp (-Complex.I * (minkowskiDot (massShellVec m p) y : ℂ)) := by
    funext y; rw [negFreqMode_def]; ring
  have heval_neg (b : Fin (dC + 1) × Fin (dD + 1)) :
      MvPolynomial.eval (fun μ ↦ -(massShellVec m p μ : ℂ)) (Q a b) =
        (-1 : ℂ) ^ (dA + dC) * twistedSpinSum hm uAB uCD p a b := by
    rw [eval_aeval_neg_fin4', hQ_par a b, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
    have hb := congrFun₂ hQ_eval a b
    simpa only [Matrix.map_apply] using congrArg (((-1 : ℂ) ^ (dA + dC)) * ·) hb
  have hmul :
      (twistedSpinSum hm uAB uCD p *ᵥ
          (boostedV hm (conjRestIntertwinerOf uCD) p *ᵥ amp)) a =
        (boostedV hm (conjRestIntertwinerOf uAB) p *ᵥ amp) a := by
    rw [Matrix.mulVec_mulVec, twistedSpinSum_mul_boostedV hm uAB hiso p]
  calc ∑ b, evalDiffOp (Q a b) (fun y ↦ negFreqMode hm uCD p amp y b) x
      = ∑ b, ((-1 : ℂ) ^ (dA + dC) * twistedSpinSum hm uAB uCD p a b) *
          (((-1 : ℂ) ^ dD * (boostedV hm (conjRestIntertwinerOf uCD) p *ᵥ amp) b) *
            Complex.exp (-Complex.I * (minkowskiDot (massShellVec m p) x : ℂ))) := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [hfn b, evalDiffOp_exp_neg, heval_neg b]
    _ = ((-1 : ℂ) ^ (dA + dC) * (-1 : ℂ) ^ dD) *
          Complex.exp (-Complex.I * (minkowskiDot (massShellVec m p) x : ℂ)) *
          (twistedSpinSum hm uAB uCD p *ᵥ
            (boostedV hm (conjRestIntertwinerOf uCD) p *ᵥ amp)) a := by
        rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ ↦ by ring
    _ = (-1 : ℂ) ^ dB * Complex.exp (-Complex.I * (minkowskiDot (massShellVec m p) x : ℂ)) *
          (boostedV hm (conjRestIntertwinerOf uAB) p *ᵥ amp) a := by
        rw [parity_phase_cancel hcgAB hcgCD, hmul]

private lemma field_equation_mode_of_eval_parity {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    (hcgAB : IsClebschGordanHalfInt dA dB dj) (hcgCD : IsClebschGordanHalfInt dC dD dj)
    {uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    (hiso : uCDᴴ * uCD = 1)
    (Q : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dC + 1) × Fin (dD + 1))
      (MvPolynomial (Fin 4) ℂ))
    (p : Fin 3 → ℝ)
    (hQ_eval : Q.map (MvPolynomial.eval (fun μ ↦ (massShellVec m p μ : ℂ))) =
      twistedSpinSum hm uAB uCD p)
    (hQ_par : ∀ a b, MvPolynomial.aeval
        (fun μ : Fin 4 ↦ (-MvPolynomial.X μ : MvPolynomial (Fin 4) ℂ)) (Q a b) =
      ((-1 : ℂ) ^ (dA + dC)) • Q a b)
    (ampPos ampNeg : Fin (dj + 1) → ℂ) (x : Fin 4 → ℝ) :
    evalMatrixDiffOp Q (freeFieldMode hm uCD p ampPos ampNeg) x =
      freeFieldMode hm uAB p ampPos ampNeg x := by
  ext a
  rw [evalMatrixDiffOp_def, freeFieldMode_def]
  simp only [evalDiffOp_freeFieldMode, Finset.sum_add_distrib]
  have hpos := congrFun (field_equation_pos_of_eval hm hiso Q p hQ_eval ampPos x) a
  have hneg := congrFun
    (field_equation_neg_of_eval_parity hm hcgAB hcgCD hiso Q p hQ_eval hQ_par ampNeg x) a
  rw [evalMatrixDiffOp_def] at hpos hneg
  rw [hpos, hneg]

/-- Position-space field equation for positive-frequency modes:
`Π^{AB, CD}(-i∂) ψ^{(+)CD}(x) = ψ^{(+)AB}(x)`. -/
theorem field_equation_posFreqMode {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    {uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    (huAB : IsRestIntertwiner dA dB dj uAB) (huCD : IsIsometricRestIntertwiner dC dD dj uCD)
    (p : Fin 3 → ℝ) (amp : Fin (dj + 1) → ℂ) (x : Fin 4 → ℝ) :
    evalMatrixDiffOp (twistedSpinSumPoly hm huAB huCD.1) (posFreqMode hm uCD p amp) x =
      posFreqMode hm uAB p amp x :=
  field_equation_pos_of_eval hm huCD.2 (twistedSpinSumPoly hm huAB huCD.1) p
    (twistedSpinSumPoly_eval_massShellVec hm huAB huCD.1 p) amp x

/-- Position-space field equation for negative-frequency modes:
`Π^{AB, CD}(-i∂) ψ^{(-)CD}(x) = ψ^{(-)AB}(x)`. -/
theorem field_equation_negFreqMode {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    (hcgAB : IsClebschGordanHalfInt dA dB dj) (hcgCD : IsClebschGordanHalfInt dC dD dj)
    {uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    (huAB : IsRestIntertwiner dA dB dj uAB) (huCD : IsIsometricRestIntertwiner dC dD dj uCD)
    (p : Fin 3 → ℝ) (amp : Fin (dj + 1) → ℂ) (x : Fin 4 → ℝ) :
    evalMatrixDiffOp (twistedSpinSumPoly hm huAB huCD.1) (negFreqMode hm uCD p amp) x =
      negFreqMode hm uAB p amp x :=
  field_equation_neg_of_eval_parity hm hcgAB hcgCD huCD.2 (twistedSpinSumPoly hm huAB huCD.1) p
    (twistedSpinSumPoly_eval_massShellVec hm huAB huCD.1 p)
    (twistedSpinSumPoly_parity hm huAB huCD.1) amp x

/-- General massive free-field equation for arbitrary spin representations:
`Π^{AB, CD}(-i∂) ψ^{CD}(x) = ψ^{AB}(x)`. -/
theorem field_equation_general {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    (hcgAB : IsClebschGordanHalfInt dA dB dj) (hcgCD : IsClebschGordanHalfInt dC dD dj)
    {uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    (huAB : IsRestIntertwiner dA dB dj uAB) (huCD : IsIsometricRestIntertwiner dC dD dj uCD)
    (p : Fin 3 → ℝ) (ampPos ampNeg : Fin (dj + 1) → ℂ) (x : Fin 4 → ℝ) :
    evalMatrixDiffOp (twistedSpinSumPoly hm huAB huCD.1)
        (freeFieldMode hm uCD p ampPos ampNeg) x =
      freeFieldMode hm uAB p ampPos ampNeg x :=
  field_equation_mode_of_eval_parity hm hcgAB hcgCD huCD.2 (twistedSpinSumPoly hm huAB huCD.1) p
    (twistedSpinSumPoly_eval_massShellVec hm huAB huCD.1 p)
    (twistedSpinSumPoly_parity hm huAB huCD.1) ampPos ampNeg x

/-- General massive free-field equation for arbitrary finite wavepackets. -/
theorem field_equation_packet {ι : Type*} [Fintype ι] {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    (hcgAB : IsClebschGordanHalfInt dA dB dj) (hcgCD : IsClebschGordanHalfInt dC dD dj)
    {uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    (huAB : IsRestIntertwiner dA dB dj uAB) (huCD : IsIsometricRestIntertwiner dC dD dj uCD)
    (p : ι → Fin 3 → ℝ) (ampPos ampNeg : ι → Fin (dj + 1) → ℂ) (x : Fin 4 → ℝ) :
    evalMatrixDiffOp (twistedSpinSumPoly hm huAB huCD.1)
        (freeFieldPacket hm uCD p ampPos ampNeg) x =
      freeFieldPacket hm uAB p ampPos ampNeg x := by
  ext a
  rw [evalMatrixDiffOp_def, freeFieldPacket_def]
  have hlin (b : Fin (dC + 1) × Fin (dD + 1)) :
      evalDiffOp (twistedSpinSumPoly hm huAB huCD.1 a b)
          (fun y ↦ freeFieldPacket hm uCD p ampPos ampNeg y b) x =
        ∑ i : ι, evalDiffOp (twistedSpinSumPoly hm huAB huCD.1 a b)
          (fun y ↦ freeFieldMode hm uCD (p i) (ampPos i) (ampNeg i) y b) x := by
    let c : ι × Bool → ℂ := fun ⟨i, fl⟩ ↦
      if fl then (boostedU hm uCD (p i) *ᵥ ampPos i) b
      else (-1 : ℂ) ^ dD * (boostedV hm (conjRestIntertwinerOf uCD) (p i) *ᵥ ampNeg i) b
    let α : ι × Bool → ℂ := fun ⟨_, fl⟩ ↦ if fl then Complex.I else -Complex.I
    let q : ι × Bool → Fin 4 → ℝ := fun ⟨i, _⟩ ↦ massShellVec m (p i)
    have hpack : (fun y ↦ freeFieldPacket hm uCD p ampPos ampNeg y b) =
        fun y ↦ ∑ idx : ι × Bool,
          c idx * Complex.exp (α idx * (minkowskiDot (q idx) y : ℂ)) := by
      funext y
      rw [freeFieldPacket_def, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [freeFieldMode_def, posFreqMode_def, negFreqMode_def, Fintype.sum_bool]
      dsimp only [c, α, q]
      simp only [↓reduceIte, Bool.false_eq_true]
      ring
    rw [hpack, evalDiffOp_exp_sum Finset.univ _ c α q x, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [evalDiffOp_freeFieldMode, Fintype.sum_bool]
    have hpos : (fun y ↦ posFreqMode hm uCD (p i) (ampPos i) y b) =
        fun y ↦ (boostedU hm uCD (p i) *ᵥ ampPos i) b *
          Complex.exp (Complex.I * (minkowskiDot (massShellVec m (p i)) y : ℂ)) := by
      funext y; rw [posFreqMode_def, mul_comm]
    have hneg : (fun y ↦ negFreqMode hm uCD (p i) (ampNeg i) y b) =
        fun y ↦ ((-1 : ℂ) ^ dD * (boostedV hm (conjRestIntertwinerOf uCD) (p i) *ᵥ ampNeg i) b) *
          Complex.exp (-Complex.I * (minkowskiDot (massShellVec m (p i)) y : ℂ)) := by
      funext y; rw [negFreqMode_def]; ring
    rw [hpos, hneg, evalDiffOp_exp_pos, evalDiffOp_exp_neg]
    dsimp only [c, α, q]
    simp only [↓reduceIte, Bool.false_eq_true, neg_mul, mul_neg, neg_neg, Complex.I_mul_I, one_mul]
  simp only [hlin]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa only [evalMatrixDiffOp_def] using
    congrFun (field_equation_general hm hcgAB hcgCD huAB huCD (p i) (ampPos i) (ampNeg i) x) a

/-- Phase-adjusted massive free-field equation expressed in terms of the ordinary spin sum:
if `Ω_{DC} u^{DC} = η u^{CD}` with `‖η‖ = 1`, then
`ψ^{AB}(x) = (η / (2 m)) π^{AB, DC}(-i∂) Ω_{DC}ᴴ ψ^{CD}(x)`. -/
theorem field_equation_via_spinSum {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    (hcgAB : IsClebschGordanHalfInt dA dB dj) (hcgCD : IsClebschGordanHalfInt dC dD dj)
    {uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    {uDC : Matrix (Fin (dD + 1) × Fin (dC + 1)) (Fin (dj + 1)) ℂ}
    (huAB : IsRestIntertwiner dA dB dj uAB)
    (huCD : IsIsometricRestIntertwiner dC dD dj uCD)
    (huDC : IsIsometricRestIntertwiner dD dC dj uDC)
    {η : ℂ} (hη : ‖η‖ = 1) (hswap : swapIntertwiner dD dC * uDC = η • uCD)
    (p : Fin 3 → ℝ) (ampPos ampNeg : Fin (dj + 1) → ℂ) (x : Fin 4 → ℝ) :
    freeFieldMode hm uAB p ampPos ampNeg x =
      evalMatrixDiffOp
        (Matrix.of fun a b ↦
          MvPolynomial.C (η / (2 * m : ℂ)) *
            ∑ c : Fin (dD + 1) × Fin (dC + 1),
              spinSumPoly hm huAB huDC.1 a c *
                MvPolynomial.C ((swapIntertwiner dD dC)ᴴ c b))
        (freeFieldMode hm uCD p ampPos ampNeg) x := by
  let Q : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dC + 1) × Fin (dD + 1))
      (MvPolynomial (Fin 4) ℂ) :=
    Matrix.of fun a b ↦
      MvPolynomial.C (η / (2 * m : ℂ)) *
        ∑ c : Fin (dD + 1) × Fin (dC + 1),
          spinSumPoly hm huAB huDC.1 a c * MvPolynomial.C ((swapIntertwiner dD dC)ᴴ c b)
  have hQ_eval : Q.map (MvPolynomial.eval (fun μ ↦ (massShellVec m p μ : ℂ))) =
      twistedSpinSum hm uAB uCD p := by
    rw [twistedSpinSum_eq_phase_mul_spinSum_mul_swap hm uAB hη hswap p,
      ← spinSumPoly_eval_massShellVec hm huAB huDC.1 p]
    ext a b
    simp only [Q, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.mul_apply,
      smul_eq_mul, map_mul, map_sum, MvPolynomial.eval_C]
  have hQ_par (a : Fin (dA + 1) × Fin (dB + 1)) (b : Fin (dC + 1) × Fin (dD + 1)) :
      MvPolynomial.aeval (fun μ : Fin 4 ↦ (-MvPolynomial.X μ : MvPolynomial (Fin 4) ℂ)) (Q a b) =
        ((-1 : ℂ) ^ (dA + dC)) • Q a b := by
    simp only [Q, Matrix.of_apply, map_mul, map_sum, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, spinSumPoly_parity hm huAB huDC.1, smul_mul_assoc,
      ← Finset.smul_sum, mul_smul_comm]
  exact (field_equation_mode_of_eval_parity hm hcgAB hcgCD huCD.2 Q p hQ_eval hQ_par
    ampPos ampNeg x).symm

/-- Massive free-field equation in ordinary spin-sum form when `Ω_{DC} u^{DC} = u^{CD}`:
`ψ^{AB}(x) = (2 m)⁻¹ π^{AB, DC}(-i∂) Ω_{DC}ᴴ ψ^{CD}(x)`. -/
theorem field_equation_via_spinSum_of_eq {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    (hcgAB : IsClebschGordanHalfInt dA dB dj) (hcgCD : IsClebschGordanHalfInt dC dD dj)
    {uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    {uDC : Matrix (Fin (dD + 1) × Fin (dC + 1)) (Fin (dj + 1)) ℂ}
    (huAB : IsRestIntertwiner dA dB dj uAB)
    (huCD : IsIsometricRestIntertwiner dC dD dj uCD)
    (huDC : IsIsometricRestIntertwiner dD dC dj uDC)
    (hswap : swapIntertwiner dD dC * uDC = uCD)
    (p : Fin 3 → ℝ) (ampPos ampNeg : Fin (dj + 1) → ℂ) (x : Fin 4 → ℝ) :
    freeFieldMode hm uAB p ampPos ampNeg x =
      evalMatrixDiffOp
        (Matrix.of fun a b ↦
          MvPolynomial.C ((2 * m : ℂ)⁻¹) *
            ∑ c : Fin (dD + 1) × Fin (dC + 1),
              spinSumPoly hm huAB huDC.1 a c *
                MvPolynomial.C ((swapIntertwiner dD dC)ᴴ c b))
        (freeFieldMode hm uCD p ampPos ampNeg) x := by
  simpa only [one_div] using
    field_equation_via_spinSum hm hcgAB hcgCD huAB huCD huDC (η := 1) (by simp)
      (by simpa using hswap) p ampPos ampNeg x

/-! ### 6. Klein–Gordon Non-Uniqueness and Admissible Degree Special Cases -/

/-- The four-momentum Klein–Gordon polynomial `-p₀² + p₁² + p₂² + p₃² + m²`. -/
def kleinGordonPoly (m : ℝ) : MvPolynomial (Fin 4) ℂ :=
  -(MvPolynomial.X 0) ^ 2 + (MvPolynomial.X 1) ^ 2 + (MvPolynomial.X 2) ^ 2 +
    (MvPolynomial.X 3) ^ 2 + MvPolynomial.C ((m : ℂ) ^ 2)

/-- Definitional unfolding of `kleinGordonPoly`. -/
theorem kleinGordonPoly_def (m : ℝ) :
    kleinGordonPoly m =
      -(MvPolynomial.X 0) ^ 2 + (MvPolynomial.X 1) ^ 2 + (MvPolynomial.X 2) ^ 2 +
        (MvPolynomial.X 3) ^ 2 + MvPolynomial.C ((m : ℂ) ^ 2) := by rfl

/-- The Klein–Gordon polynomial vanishes on the positive-energy mass shell. -/
theorem eval_kleinGordonPoly_massShellVec (m : ℝ) (p : Fin 3 → ℝ) :
    MvPolynomial.eval (fun μ ↦ (massShellVec m p μ : ℂ)) (kleinGordonPoly m) = 0 := by
  rw [kleinGordonPoly_def]
  simp only [map_add, map_neg, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C,
    massShellVec_zero_coord]
  have h1 : massShellVec m p 1 = p 0 := by
    rw [← spatialPart_apply_zero (massShellVec m p), spatialPart_massShellVec]
  have h2 : massShellVec m p 2 = p 1 := by
    rw [← spatialPart_apply_one (massShellVec m p), spatialPart_massShellVec]
  have h3 : massShellVec m p 3 = p 2 := by
    rw [← spatialPart_apply_two (massShellVec m p), spatialPart_massShellVec]
  rw [h1, h2, h3]
  have hsq : (massShellEnergy m p) ^ 2 = p 0 * p 0 + p 1 * p 1 + p 2 * p 2 + m ^ 2 := by
    simpa [dotProduct, Fin.sum_univ_three] using massShellEnergy_sq m p
  have hsqC : (massShellEnergy m p : ℂ) ^ 2 =
      (p 0 : ℂ) * (p 0 : ℂ) + (p 1 : ℂ) * (p 1 : ℂ) + (p 2 : ℂ) * (p 2 : ℂ) + (m : ℂ) ^ 2 := by
    exact_mod_cast hsq
  rw [hsqC]; ring

/-- The Klein–Gordon polynomial also vanishes on the negative-energy mass shell. -/
theorem eval_kleinGordonPoly_neg_massShellVec (m : ℝ) (p : Fin 3 → ℝ) :
    MvPolynomial.eval (fun μ ↦ -(massShellVec m p μ : ℂ)) (kleinGordonPoly m) = 0 := by
  have h := eval_kleinGordonPoly_massShellVec m p
  rw [kleinGordonPoly_def] at h ⊢
  simpa only [map_add, map_neg, map_pow, MvPolynomial.eval_X, MvPolynomial.eval_C, neg_sq] using h

/-- Adding any multiple of `kleinGordonPoly m` leaves on-shell polynomial evaluation unchanged. -/
theorem eval_add_mul_kleinGordonPoly_massShellVec (P Q : MvPolynomial (Fin 4) ℂ)
    (m : ℝ) (p : Fin 3 → ℝ) :
    MvPolynomial.eval (fun μ ↦ (massShellVec m p μ : ℂ)) (P + Q * kleinGordonPoly m) =
      MvPolynomial.eval (fun μ ↦ (massShellVec m p μ : ℂ)) P := by
  rw [map_add, map_mul, eval_kleinGordonPoly_massShellVec, mul_zero, add_zero]

/-- Any differential operator of the form `Q(-i∂) (-∂² + m²)` annihilates every on-shell
free-field mode. -/
theorem evalDiffOp_mul_kleinGordonPoly_freeFieldMode {dA dB dj : ℕ} {m : ℝ} (hm : 0 < m)
    (Q : MvPolynomial (Fin 4) ℂ)
    (u : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (p : Fin 3 → ℝ) (ampPos ampNeg : Fin (dj + 1) → ℂ) (x : Fin 4 → ℝ)
    (a : Fin (dA + 1) × Fin (dB + 1)) :
    evalDiffOp (Q * kleinGordonPoly m) (fun y ↦ freeFieldMode hm u p ampPos ampNeg y a) x = 0 := by
  rw [evalDiffOp_freeFieldMode]
  have hpos : (fun y ↦ posFreqMode hm u p ampPos y a) =
      fun y ↦ (boostedU hm u p *ᵥ ampPos) a *
        Complex.exp (Complex.I * (minkowskiDot (massShellVec m p) y : ℂ)) := by
    funext y; rw [posFreqMode_def, mul_comm]
  have hneg : (fun y ↦ negFreqMode hm u p ampNeg y a) =
      fun y ↦ ((-1 : ℂ) ^ dB * (boostedV hm (conjRestIntertwinerOf u) p *ᵥ ampNeg) a) *
        Complex.exp (-Complex.I * (minkowskiDot (massShellVec m p) y : ℂ)) := by
    funext y; rw [negFreqMode_def]; ring
  rw [hpos, hneg, evalDiffOp_exp_pos, evalDiffOp_exp_neg, map_mul, map_mul,
    eval_kleinGordonPoly_massShellVec, eval_kleinGordonPoly_neg_massShellVec]
  ring

/-- For the self-coupling `(j, 0; j, 0)` twisted spin sum, the only admissible degree is `0`. -/
theorem admissibleDegree_twisted_chiral_same_left (dj d : ℕ)
    (h : IsAdmissibleGammaDegree dj 0 0 dj d) : d = 0 := by
  rw [isAdmissibleGammaDegree_iff, isClebschGordanHalfInt_iff, isClebschGordanHalfInt_iff] at h
  omega

/-- For the self-coupling `(0, j; 0, j)` twisted spin sum, the only admissible degree is `0`. -/
theorem admissibleDegree_twisted_chiral_same_right (dj d : ℕ)
    (h : IsAdmissibleGammaDegree 0 dj dj 0 d) : d = 0 := by
  rw [isAdmissibleGammaDegree_iff, isClebschGordanHalfInt_iff, isClebschGordanHalfInt_iff] at h
  omega

/-- For the chiral `(j, 0; 0, j)` twisted spin sum, the admissible degrees are homogeneous of
degree `2j` (`d = dj`). -/
theorem admissibleDegree_twisted_chiral_opp_left (dj d : ℕ) :
    IsAdmissibleGammaDegree dj 0 dj 0 d ↔ d = dj := by
  rw [isAdmissibleGammaDegree_iff, isClebschGordanHalfInt_iff, isClebschGordanHalfInt_iff]
  constructor
  · intro h; omega
  · rintro rfl
    exact ⟨⟨by omega, by omega, by omega, ⟨d, by omega⟩⟩,
      ⟨by omega, by omega, by omega, ⟨d, by omega⟩⟩⟩

/-- For the chiral `(0, j; j, 0)` twisted spin sum, the admissible degrees are homogeneous of
degree `2j` (`d = dj`). -/
theorem admissibleDegree_twisted_chiral_opp_right (dj d : ℕ) :
    IsAdmissibleGammaDegree 0 dj 0 dj d ↔ d = dj := by
  rw [isAdmissibleGammaDegree_iff, isClebschGordanHalfInt_iff, isClebschGordanHalfInt_iff]
  constructor
  · intro h; omega
  · rintro rfl
    exact ⟨⟨by omega, by omega, by omega, ⟨d, by omega⟩⟩,
      ⟨by omega, by omega, by omega, ⟨d, by omega⟩⟩⟩

/-- For the vector representation `(1/2, 1/2; 1/2, 1/2)`, both degree `0` and degree `2` are
admissible, showing that general twisted spin-sum polynomials need not be homogeneous. -/
theorem admissibleDegree_twisted_vector_inhomogeneous :
    IsAdmissibleGammaDegree 1 1 1 1 0 ∧ IsAdmissibleGammaDegree 1 1 1 1 2 := by
  rw [isAdmissibleGammaDegree_iff, isAdmissibleGammaDegree_iff,
    isClebschGordanHalfInt_iff, isClebschGordanHalfInt_iff]
  exact ⟨⟨⟨by omega, by omega, by omega, ⟨1, rfl⟩⟩, ⟨by omega, by omega, by omega, ⟨1, rfl⟩⟩⟩,
    ⟨⟨by omega, by omega, by omega, ⟨2, rfl⟩⟩, ⟨by omega, by omega, by omega, ⟨2, rfl⟩⟩⟩⟩

end Papers.arxiv_2304_11394

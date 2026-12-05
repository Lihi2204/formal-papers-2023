/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaotian Dai, Zhenyun Qin, "Bell Polynomial
   Approach and Wronskian Technique to Good Boussinesq Equation", arXiv:2305.06853 (v1),
   https://arxiv.org/abs/2305.06853. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_06853.BellFoundations
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Multi-Soliton Solutions of the Good Boussinesq Equation (`arXiv:2305.06853v1`)

Formalization of Section 3.2 of Xiaotian Dai and Zhenyun Qin, *"Bell Polynomial Approach and
Wronskian Technique to Good Boussinesq Equation"* (`arXiv:2305.06853v1`), covering:

1. **Dispersion Relation and Wave Phases (`Eq. (3.7)`)**:
   Dispersion polynomial `boussinesqDispersionPoly k w = w^2 - k^2 + (1 / 3) k^4`, soliton
   parameter predicate `IsBoussinesqSolitonParam k w`, and affine wave phase
   `solitonPhase k w η₀ p = k * p.1 + w * p.2 + η₀`.
2. **Interaction Ratios and Phase Shifts (`Eqs. (3.7), (3.9), (3.10)`)**:
   Two-soliton interaction ratio `solitonInteractionRatio`, logarithmic phase shift
   `solitonPhaseShift`, and the paper's absolute-value variant `solitonPhaseShiftAbs`.
3. **General $n$-Soliton $\tau$-Function and Solution (`Eq. (3.7)`)**:
   Definitions `nSolitonTau`, `nSolitonTauAbs`, `nSolitonSolution`, and `nSolitonSolutionAbs`,
   strict positivity `nSolitonTau_pos`, and smoothness `contDiff_nSolitonTau`.
4. **Explicit $1$-, $2$-, and $3$-Soliton Solutions (`Eqs. (3.8)–(3.10)`)**:
   Specializations `oneSolitonTau`, `twoSolitonTau`, `threeSolitonTau` and their corresponding
   solutions, equivalence with `nSolitonTau` / `nSolitonSolution`, the `sech^2` form of the
   single soliton, direct verification of the Hirota bilinear equation and the Good Boussinesq
   PDE for $n = 1, 2, 3$, and concrete non-vacuity witnesses.
5. **Erratum Counterexample for Absolute-Value Phase Shifts (`Eqs. (3.7), (3.10)`)**:
   Explicit two-soliton parameter choice with negative interaction ratio `-2` showing that
   taking `log |...|` in the phase shift violates both the Hirota bilinear equation and the Good
   Boussinesq PDE.

## Main declarations

* `Papers.arxiv_2305_06853.boussinesqDispersionPoly`,
  `Papers.arxiv_2305_06853.IsBoussinesqSolitonParam`,
  `Papers.arxiv_2305_06853.solitonPhase`,
  `Papers.arxiv_2305_06853.solitonInteractionRatio`,
  `Papers.arxiv_2305_06853.solitonPhaseShift`,
  `Papers.arxiv_2305_06853.solitonPhaseShiftAbs`.
* `Papers.arxiv_2305_06853.nSolitonTau`,
  `Papers.arxiv_2305_06853.nSolitonTauAbs`,
  `Papers.arxiv_2305_06853.nSolitonSolution`,
  `Papers.arxiv_2305_06853.nSolitonSolutionAbs`,
  `Papers.arxiv_2305_06853.nSolitonTau_pos`,
  `Papers.arxiv_2305_06853.contDiff_nSolitonTau`.
* `Papers.arxiv_2305_06853.oneSolitonTau`,
  `Papers.arxiv_2305_06853.oneSolitonSolution`,
  `Papers.arxiv_2305_06853.oneSolitonSolution_eq_sech_sq`,
  `Papers.arxiv_2305_06853.oneSolitonTau_solves_bilinear`,
  `Papers.arxiv_2305_06853.oneSolitonSolution_isGoodBoussinesq`,
  `Papers.arxiv_2305_06853.exists_nondegenerate_oneSolitonSolution`.
* `Papers.arxiv_2305_06853.twoSolitonTau`,
  `Papers.arxiv_2305_06853.twoSolitonSolution`,
  `Papers.arxiv_2305_06853.twoSolitonTau_solves_bilinear`,
  `Papers.arxiv_2305_06853.twoSolitonSolution_isGoodBoussinesq`,
  `Papers.arxiv_2305_06853.exists_nondegenerate_twoSolitonSolution`.
* `Papers.arxiv_2305_06853.threeSolitonTau`,
  `Papers.arxiv_2305_06853.threeSolitonSolution`,
  `Papers.arxiv_2305_06853.threeSolitonTau_solves_bilinear`,
  `Papers.arxiv_2305_06853.threeSolitonSolution_isGoodBoussinesq`.
* `Papers.arxiv_2305_06853.erratum_twoSoliton_abs_phaseShift_counterexample`.

## Source correspondence

* `main.tex` (`arXiv:2305.06853v1`), Section 3.2
  (Eqs. `(3.7)`–`(3.10)`).

## Formalization Notes

* In `main.tex`, Section 3.2 (Eqs. `(3.7)` and `(3.10)`), the phase
  shift is written with an absolute value `A_{ij} = log |...|`, whereas Eq. `(3.9)` uses the
  signed ratio `e^{A_{12}} = -...`. When the interaction ratio is negative (e.g.
  `k = (1, 1)`, `w = (√(2 / 3), -√(2 / 3))`, ratio `-2`), the absolute-value formula flips the
  sign of `e^{A_{12}}` and fails to satisfy the Hirota bilinear equation and the Good Boussinesq
  equation (`erratum_twoSoliton_abs_phaseShift_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_06853

open TauCeti IntegrablePDE
open scoped ContDiff

/-! ### 1. Dispersion Relation, Wave Phases, and Interaction Shifts (`Eq. (3.7)`) -/

section DispersionAndShifts

/-- Dispersion polynomial `w^2 - k^2 + (1 / 3) k^4` associated with the Good Boussinesq
equation (`Eq. (3.7)`). -/
def boussinesqDispersionPoly (k w : ℝ) : ℝ :=
  w ^ 2 - k ^ 2 + (1 / 3 : ℝ) * k ^ 4

/-- Definitional formula for `boussinesqDispersionPoly`. -/
theorem boussinesqDispersionPoly_def (k w : ℝ) :
    boussinesqDispersionPoly k w = w ^ 2 - k ^ 2 + (1 / 3 : ℝ) * k ^ 4 := by
  unfold boussinesqDispersionPoly; rfl

/-- Soliton dispersion relation `w^2 = k^2 (1 - (1 / 3) k^2)` (`Eq. (3.7)`). -/
def IsBoussinesqSolitonParam (k w : ℝ) : Prop :=
  w ^ 2 = k ^ 2 * (1 - (1 / 3 : ℝ) * k ^ 2)

/-- Definitional characterization of `IsBoussinesqSolitonParam`. -/
theorem isBoussinesqSolitonParam_def (k w : ℝ) :
    IsBoussinesqSolitonParam k w ↔ w ^ 2 = k ^ 2 * (1 - (1 / 3 : ℝ) * k ^ 2) := by
  unfold IsBoussinesqSolitonParam; exact Iff.rfl

/-- Equivalence between `IsBoussinesqSolitonParam k w` and vanishing of the dispersion
polynomial `boussinesqDispersionPoly k w = 0`. -/
theorem isBoussinesqSolitonParam_iff_dispersionPoly_eq_zero (k w : ℝ) :
    IsBoussinesqSolitonParam k w ↔ boussinesqDispersionPoly k w = 0 := by
  rw [isBoussinesqSolitonParam_def, boussinesqDispersionPoly_def]
  constructor <;> intro h <;> linarith

/-- Linear wave phase `η(x, t) = k x + w t + η₀` (`Eq. (3.7)`). -/
def solitonPhase (k w η₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  k * p.1 + w * p.2 + η₀

/-- Definitional formula for `solitonPhase`. -/
theorem solitonPhase_def (k w η₀ : ℝ) (p : ℝ × ℝ) :
    solitonPhase k w η₀ p = k * p.1 + w * p.2 + η₀ := by
  unfold solitonPhase; rfl

/-- Smoothness of `solitonPhase k w η₀` on `ℝ × ℝ`. -/
theorem contDiff_solitonPhase (k w η₀ : ℝ) :
    ContDiff ℝ ∞ (solitonPhase k w η₀) := by
  have h : solitonPhase k w η₀ = fun p : ℝ × ℝ ↦ k * p.1 + w * p.2 + η₀ := by
    ext p; exact solitonPhase_def k w η₀ p
  rw [h]
  exact ((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)).add contDiff_const

/-- Spatial derivative `∂ₓ (solitonPhase k w η₀) p = k`. -/
theorem partialX_solitonPhase (k w η₀ : ℝ) (p : ℝ × ℝ) :
    ∂ₓ (solitonPhase k w η₀) p = k := by
  rw [partialX_def]
  have h1 : HasDerivAt (fun x : ℝ ↦ k * x + w * p.2 + η₀) k p.1 := by
    simpa using ((hasDerivAt_id p.1).const_mul k).add_const (w * p.2 + η₀)
  simp [solitonPhase_def, h1.deriv]

/-- Temporal derivative `∂ₜ (solitonPhase k w η₀) p = w`. -/
theorem partialT_solitonPhase (k w η₀ : ℝ) (p : ℝ × ℝ) :
    ∂ₜ (solitonPhase k w η₀) p = w := by
  rw [partialT_def]
  have h1 : HasDerivAt (fun t : ℝ ↦ k * p.1 + w * t + η₀) w p.2 := by
    simpa using (((hasDerivAt_id p.2).const_mul w).const_add (k * p.1)).add_const η₀
  simp [solitonPhase_def, h1.deriv]

/-- Two-soliton interaction coefficient `exp(A_{12})` (`Eqs. (3.7), (3.9)`). -/
def solitonInteractionRatio (k₁ w₁ k₂ w₂ : ℝ) : ℝ :=
  -(((w₁ - w₂) ^ 2 - (k₁ - k₂) ^ 2 + (1 / 3 : ℝ) * (k₁ - k₂) ^ 4) /
    ((w₁ + w₂) ^ 2 - (k₁ + k₂) ^ 2 + (1 / 3 : ℝ) * (k₁ + k₂) ^ 4))

/-- Definitional formula for `solitonInteractionRatio`. -/
theorem solitonInteractionRatio_def (k₁ w₁ k₂ w₂ : ℝ) :
    solitonInteractionRatio k₁ w₁ k₂ w₂ =
      -(((w₁ - w₂) ^ 2 - (k₁ - k₂) ^ 2 + (1 / 3 : ℝ) * (k₁ - k₂) ^ 4) /
        ((w₁ + w₂) ^ 2 - (k₁ + k₂) ^ 2 + (1 / 3 : ℝ) * (k₁ + k₂) ^ 4)) := by
  unfold solitonInteractionRatio; rfl

/-- Expression of `solitonInteractionRatio` as `-P(k₁ - k₂, w₁ - w₂) / P(k₁ + k₂, w₁ + w₂)`. -/
theorem solitonInteractionRatio_eq_neg_div_dispersionPoly (k₁ w₁ k₂ w₂ : ℝ) :
    solitonInteractionRatio k₁ w₁ k₂ w₂ =
      -(boussinesqDispersionPoly (k₁ - k₂) (w₁ - w₂) /
        boussinesqDispersionPoly (k₁ + k₂) (w₁ + w₂)) := by
  rw [solitonInteractionRatio_def, boussinesqDispersionPoly_def, boussinesqDispersionPoly_def]

/-- Signed logarithmic phase shift `A_{12} = log (solitonInteractionRatio k₁ w₁ k₂ w₂)`. -/
def solitonPhaseShift (k₁ w₁ k₂ w₂ : ℝ) : ℝ :=
  Real.log (solitonInteractionRatio k₁ w₁ k₂ w₂)

/-- Definitional formula for `solitonPhaseShift`. -/
theorem solitonPhaseShift_def (k₁ w₁ k₂ w₂ : ℝ) :
    solitonPhaseShift k₁ w₁ k₂ w₂ = Real.log (solitonInteractionRatio k₁ w₁ k₂ w₂) := by
  unfold solitonPhaseShift; rfl

/-- Exponential of `solitonPhaseShift` when `solitonInteractionRatio > 0`. -/
theorem exp_solitonPhaseShift {k₁ w₁ k₂ w₂ : ℝ}
    (hpos : 0 < solitonInteractionRatio k₁ w₁ k₂ w₂) :
    Real.exp (solitonPhaseShift k₁ w₁ k₂ w₂) = solitonInteractionRatio k₁ w₁ k₂ w₂ := by
  rw [solitonPhaseShift_def, Real.exp_log hpos]

/-- Paper's absolute-value logarithmic phase shift `A_{12} = log |...|` (`Eqs. (3.7), (3.10)`). -/
def solitonPhaseShiftAbs (k₁ w₁ k₂ w₂ : ℝ) : ℝ :=
  Real.log |solitonInteractionRatio k₁ w₁ k₂ w₂|

/-- Definitional formula for `solitonPhaseShiftAbs`. -/
theorem solitonPhaseShiftAbs_def (k₁ w₁ k₂ w₂ : ℝ) :
    solitonPhaseShiftAbs k₁ w₁ k₂ w₂ = Real.log |solitonInteractionRatio k₁ w₁ k₂ w₂| := by
  unfold solitonPhaseShiftAbs; rfl

/-- Coincidence of `solitonPhaseShiftAbs` and `solitonPhaseShift` when
`solitonInteractionRatio > 0`. -/
theorem solitonPhaseShiftAbs_eq_solitonPhaseShift {k₁ w₁ k₂ w₂ : ℝ}
    (hpos : 0 < solitonInteractionRatio k₁ w₁ k₂ w₂) :
    solitonPhaseShiftAbs k₁ w₁ k₂ w₂ = solitonPhaseShift k₁ w₁ k₂ w₂ := by
  rw [solitonPhaseShiftAbs_def, solitonPhaseShift_def, abs_of_pos hpos]

end DispersionAndShifts

/-! ### 2. Bilinear Action on Affine Exponentials -/

section AffineExponentialBilinear

private lemma contDiff_exp_affine (a b c : ℝ) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ ↦ Real.exp (a * q.1 + b * q.2 + c)) :=
  (((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)).add contDiff_const).exp

private lemma partialX_iterate_exp_affine (m : ℕ) (a b c : ℝ) (p : ℝ × ℝ) :
    ∂ₓ^[m] (fun q : ℝ × ℝ ↦ Real.exp (a * q.1 + b * q.2 + c)) p =
      a ^ m * Real.exp (a * p.1 + b * p.2 + c) := by
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hfun : ∂ₓ^[m] (fun q : ℝ × ℝ ↦ Real.exp (a * q.1 + b * q.2 + c)) =
        fun q : ℝ × ℝ ↦ a ^ m * Real.exp (a * q.1 + b * q.2 + c) :=
      funext fun q ↦ ih q
    rw [hfun, partialX_const_mul (a ^ m) (contDiff_exp_affine a b c) p,
      partialX_exp_affine a b c p]
    ring

private lemma partialT_iterate_exp_affine (m : ℕ) (a b c : ℝ) (p : ℝ × ℝ) :
    ∂ₜ^[m] (fun q : ℝ × ℝ ↦ Real.exp (a * q.1 + b * q.2 + c)) p =
      b ^ m * Real.exp (a * p.1 + b * p.2 + c) := by
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hfun : ∂ₜ^[m] (fun q : ℝ × ℝ ↦ Real.exp (a * q.1 + b * q.2 + c)) =
        fun q : ℝ × ℝ ↦ b ^ m * Real.exp (a * q.1 + b * q.2 + c) :=
      funext fun q ↦ ih q
    rw [hfun, partialT_const_mul (b ^ m) (contDiff_exp_affine a b c) p,
      partialT_exp_affine a b c p]
    ring

/-- Action of `bilinearBoussinesqOp` on two affine exponentials `exp(solitonPhase k₁ w₁ η₁₀ ·)`
and `exp(solitonPhase k₂ w₂ η₂₀ ·)`. -/
theorem bilinearBoussinesqOp_exp_affine (k₁ w₁ η₁₀ k₂ w₂ η₂₀ : ℝ) (p : ℝ × ℝ) :
    bilinearBoussinesqOp
        (fun q ↦ Real.exp (solitonPhase k₁ w₁ η₁₀ q))
        (fun q ↦ Real.exp (solitonPhase k₂ w₂ η₂₀ q)) p =
      boussinesqDispersionPoly (k₁ - k₂) (w₁ - w₂) *
        Real.exp (solitonPhase k₁ w₁ η₁₀ p + solitonPhase k₂ w₂ η₂₀ p) := by
  have h1 : (fun q ↦ Real.exp (solitonPhase k₁ w₁ η₁₀ q)) =
      fun q : ℝ × ℝ ↦ Real.exp (k₁ * q.1 + w₁ * q.2 + η₁₀) := by
    ext q; rw [solitonPhase_def]
  have h2 : (fun q ↦ Real.exp (solitonPhase k₂ w₂ η₂₀ q)) =
      fun q : ℝ × ℝ ↦ Real.exp (k₂ * q.1 + w₂ * q.2 + η₂₀) := by
    ext q; rw [solitonPhase_def]
  rw [h1, h2,
    bilinearBoussinesqOp_eq (contDiff_exp_affine k₁ w₁ η₁₀) (contDiff_exp_affine k₂ w₂ η₂₀) p]
  simp only [partialT_exp_affine, partialX_exp_affine,
    partialT_iterate_exp_affine, partialX_iterate_exp_affine]
  simp only [boussinesqDispersionPoly_def, solitonPhase_def, Real.exp_add]
  ring

private lemma bilinearBoussinesqOp_sum {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (k w η₀ : ι → ℝ) (p : ℝ × ℝ) :
    bilinearBoussinesqOp
        (fun q ↦ ∑ i ∈ s, c i * Real.exp (solitonPhase (k i) (w i) (η₀ i) q))
        (fun q ↦ ∑ j ∈ s, c j * Real.exp (solitonPhase (k j) (w j) (η₀ j) q)) p =
      ∑ i ∈ s, ∑ j ∈ s, c i * c j *
        boussinesqDispersionPoly (k i - k j) (w i - w j) *
        Real.exp (solitonPhase (k i) (w i) (η₀ i) p + solitonPhase (k j) (w j) (η₀ j) p) := by
  have hterm : ∀ i : ι,
      ContDiff ℝ ∞ (fun q ↦ c i * Real.exp (solitonPhase (k i) (w i) (η₀ i) q)) := fun i ↦
    contDiff_const.mul (contDiff_solitonPhase (k i) (w i) (η₀ i)).exp
  have hleft : ∀ G : ℝ × ℝ → ℝ, ContDiff ℝ ∞ G →
      bilinearBoussinesqOp
          (fun q ↦ ∑ i ∈ s, c i * Real.exp (solitonPhase (k i) (w i) (η₀ i) q)) G p =
        ∑ i ∈ s, c i * bilinearBoussinesqOp
          (fun q ↦ Real.exp (solitonPhase (k i) (w i) (η₀ i) q)) G p := by
    intro G hG
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have h0 : (fun _ : ℝ × ℝ ↦ (0 : ℝ)) = fun q ↦ (0 : ℝ) * (0 : ℝ) := by ext; ring
      rw [h0, bilinearBoussinesqOp_const_mul_left 0 contDiff_const hG p]
      ring
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [bilinearBoussinesqOp_add_left (hterm a) (ContDiff.sum fun i _ ↦ hterm i) hG p,
        bilinearBoussinesqOp_const_mul_left (c a) (contDiff_solitonPhase _ _ _).exp hG p, ih]
  have hright : ∀ i : ι,
      bilinearBoussinesqOp
          (fun q ↦ Real.exp (solitonPhase (k i) (w i) (η₀ i) q))
          (fun q ↦ ∑ j ∈ s, c j * Real.exp (solitonPhase (k j) (w j) (η₀ j) q)) p =
        ∑ j ∈ s, c j * boussinesqDispersionPoly (k i - k j) (w i - w j) *
          Real.exp (solitonPhase (k i) (w i) (η₀ i) p + solitonPhase (k j) (w j) (η₀ j) p) := by
    intro i
    have hFi : ContDiff ℝ ∞ (fun q ↦ Real.exp (solitonPhase (k i) (w i) (η₀ i) q)) :=
      (contDiff_solitonPhase _ _ _).exp
    clear hleft
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have h0 : (fun _ : ℝ × ℝ ↦ (0 : ℝ)) = fun q ↦ (0 : ℝ) * (0 : ℝ) := by ext; ring
      rw [h0, bilinearBoussinesqOp_const_mul_right 0 hFi contDiff_const p]
      ring
    | insert b s hb ih =>
      simp only [Finset.sum_insert hb]
      rw [bilinearBoussinesqOp_add_right hFi (hterm b) (ContDiff.sum fun j _ ↦ hterm j) p,
        bilinearBoussinesqOp_const_mul_right (c b) hFi (contDiff_solitonPhase _ _ _).exp p,
        bilinearBoussinesqOp_exp_affine, ih]
      ring
  rw [hleft _ (ContDiff.sum fun j _ ↦ hterm j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hright i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

end AffineExponentialBilinear

/-! ### 3. General $n$-Soliton $\tau$-Function and Solution (`Eq. (3.7)`) -/

section GeneralNSoliton

/-- General $n$-soliton $\tau$-function (`Eq. (3.7)`) using the signed logarithmic phase
shift `solitonPhaseShift`. -/
def nSolitonTau (n : ℕ) (k w η₀ : Fin n → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑ μ : Fin n → Bool, Real.exp
    ((∑ i : Fin n, if μ i then solitonPhase (k i) (w i) (η₀ i) p else 0) +
      ∑ i : Fin n, ∑ j : Fin n,
        if i < j ∧ μ i ∧ μ j then solitonPhaseShift (k i) (w i) (k j) (w j) else 0)

/-- Definitional formula for `nSolitonTau`. -/
theorem nSolitonTau_def (n : ℕ) (k w η₀ : Fin n → ℝ) (p : ℝ × ℝ) :
    nSolitonTau n k w η₀ p =
      ∑ μ : Fin n → Bool, Real.exp
        ((∑ i : Fin n, if μ i then solitonPhase (k i) (w i) (η₀ i) p else 0) +
          ∑ i : Fin n, ∑ j : Fin n,
            if i < j ∧ μ i ∧ μ j then solitonPhaseShift (k i) (w i) (k j) (w j) else 0) := by
  unfold nSolitonTau; rfl

/-- General $n$-soliton $\tau$-function (`Eq. (3.7)`) using the paper's modulus phase shift
`solitonPhaseShiftAbs`. -/
def nSolitonTauAbs (n : ℕ) (k w η₀ : Fin n → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑ μ : Fin n → Bool, Real.exp
    ((∑ i : Fin n, if μ i then solitonPhase (k i) (w i) (η₀ i) p else 0) +
      ∑ i : Fin n, ∑ j : Fin n,
        if i < j ∧ μ i ∧ μ j then solitonPhaseShiftAbs (k i) (w i) (k j) (w j) else 0)

/-- Definitional formula for `nSolitonTauAbs`. -/
theorem nSolitonTauAbs_def (n : ℕ) (k w η₀ : Fin n → ℝ) (p : ℝ × ℝ) :
    nSolitonTauAbs n k w η₀ p =
      ∑ μ : Fin n → Bool, Real.exp
        ((∑ i : Fin n, if μ i then solitonPhase (k i) (w i) (η₀ i) p else 0) +
          ∑ i : Fin n, ∑ j : Fin n,
            if i < j ∧ μ i ∧ μ j then solitonPhaseShiftAbs (k i) (w i) (k j) (w j) else 0) := by
  unfold nSolitonTauAbs; rfl

/-- General $n$-soliton solution `u = 2 (log τ)_{xx}` (`Eq. (3.7)`). -/
def nSolitonSolution (n : ℕ) (k w η₀ : Fin n → ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * ∂ₓ^[2] (fun q ↦ Real.log (nSolitonTau n k w η₀ q)) p

/-- Definitional formula for `nSolitonSolution`. -/
theorem nSolitonSolution_def (n : ℕ) (k w η₀ : Fin n → ℝ) (p : ℝ × ℝ) :
    nSolitonSolution n k w η₀ p = 2 * ∂ₓ^[2] (fun q ↦ Real.log (nSolitonTau n k w η₀ q)) p := by
  unfold nSolitonSolution; rfl

/-- General $n$-soliton expression constructed from `nSolitonTauAbs` (`Eq. (3.7)`). -/
def nSolitonSolutionAbs (n : ℕ) (k w η₀ : Fin n → ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * ∂ₓ^[2] (fun q ↦ Real.log (nSolitonTauAbs n k w η₀ q)) p

/-- Definitional formula for `nSolitonSolutionAbs`. -/
theorem nSolitonSolutionAbs_def (n : ℕ) (k w η₀ : Fin n → ℝ) (p : ℝ × ℝ) :
    nSolitonSolutionAbs n k w η₀ p =
      2 * ∂ₓ^[2] (fun q ↦ Real.log (nSolitonTauAbs n k w η₀ q)) p := by
  unfold nSolitonSolutionAbs; rfl

/-- Strict positivity `nSolitonTau n k w η₀ p > 0` everywhere on `ℝ × ℝ`. -/
theorem nSolitonTau_pos (n : ℕ) (k w η₀ : Fin n → ℝ) (p : ℝ × ℝ) :
    0 < nSolitonTau n k w η₀ p := by
  rw [nSolitonTau_def]
  have hle := Finset.single_le_sum (s := (Finset.univ : Finset (Fin n → Bool)))
    (f := fun μ : Fin n → Bool ↦ Real.exp
      ((∑ i : Fin n, if μ i then solitonPhase (k i) (w i) (η₀ i) p else 0) +
        ∑ i : Fin n, ∑ j : Fin n,
          if i < j ∧ μ i ∧ μ j then solitonPhaseShift (k i) (w i) (k j) (w j) else 0))
    (fun μ _ ↦ Real.exp_nonneg _) (Finset.mem_univ (fun _ : Fin n ↦ false))
  simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, and_false, add_zero,
    Real.exp_zero] at hle
  linarith

/-- Strict positivity `nSolitonTauAbs n k w η₀ p > 0` everywhere on `ℝ × ℝ`. -/
theorem nSolitonTauAbs_pos (n : ℕ) (k w η₀ : Fin n → ℝ) (p : ℝ × ℝ) :
    0 < nSolitonTauAbs n k w η₀ p := by
  rw [nSolitonTauAbs_def]
  have hle := Finset.single_le_sum (s := (Finset.univ : Finset (Fin n → Bool)))
    (f := fun μ : Fin n → Bool ↦ Real.exp
      ((∑ i : Fin n, if μ i then solitonPhase (k i) (w i) (η₀ i) p else 0) +
        ∑ i : Fin n, ∑ j : Fin n,
          if i < j ∧ μ i ∧ μ j then solitonPhaseShiftAbs (k i) (w i) (k j) (w j) else 0))
    (fun μ _ ↦ Real.exp_nonneg _) (Finset.mem_univ (fun _ : Fin n ↦ false))
  simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero, and_false, add_zero,
    Real.exp_zero] at hle
  linarith

/-- Smoothness of `nSolitonTau n k w η₀` on `ℝ × ℝ`. -/
theorem contDiff_nSolitonTau (n : ℕ) (k w η₀ : Fin n → ℝ) :
    ContDiff ℝ ∞ (nSolitonTau n k w η₀) := by
  rw [show nSolitonTau n k w η₀ = _ from funext (nSolitonTau_def n k w η₀)]
  refine ContDiff.sum fun μ _ ↦ ContDiff.exp (ContDiff.add ?_ contDiff_const)
  refine ContDiff.sum fun i _ ↦ ?_
  by_cases hi : μ i <;> simp [hi, contDiff_solitonPhase, contDiff_const]

/-- Smoothness of `nSolitonTauAbs n k w η₀` on `ℝ × ℝ`. -/
theorem contDiff_nSolitonTauAbs (n : ℕ) (k w η₀ : Fin n → ℝ) :
    ContDiff ℝ ∞ (nSolitonTauAbs n k w η₀) := by
  rw [show nSolitonTauAbs n k w η₀ = _ from funext (nSolitonTauAbs_def n k w η₀)]
  refine ContDiff.sum fun μ _ ↦ ContDiff.exp (ContDiff.add ?_ contDiff_const)
  refine ContDiff.sum fun i _ ↦ ?_
  by_cases hi : μ i <;> simp [hi, contDiff_solitonPhase, contDiff_const]

end GeneralNSoliton

/-! ### 4. Single-Soliton Solution (`n = 1`, `Eq. (3.8)`) -/

section SingleSoliton

/-- Single-soliton $\tau$-function `τ₁ = 1 + exp(η₁)` (`Eq. (3.8)`). -/
def oneSolitonTau (k₁ w₁ η₁₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  1 + Real.exp (solitonPhase k₁ w₁ η₁₀ p)

/-- Definitional formula for `oneSolitonTau`. -/
theorem oneSolitonTau_def (k₁ w₁ η₁₀ : ℝ) (p : ℝ × ℝ) :
    oneSolitonTau k₁ w₁ η₁₀ p = 1 + Real.exp (solitonPhase k₁ w₁ η₁₀ p) := by
  unfold oneSolitonTau; rfl

/-- Single-soliton solution `u₁ = 2 (log(1 + exp(η₁)))_{xx}` (`Eq. (3.8)`). -/
def oneSolitonSolution (k₁ w₁ η₁₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * ∂ₓ^[2] (fun q ↦ Real.log (oneSolitonTau k₁ w₁ η₁₀ q)) p

/-- Definitional formula for `oneSolitonSolution`. -/
theorem oneSolitonSolution_def (k₁ w₁ η₁₀ : ℝ) (p : ℝ × ℝ) :
    oneSolitonSolution k₁ w₁ η₁₀ p =
      2 * ∂ₓ^[2] (fun q ↦ Real.log (oneSolitonTau k₁ w₁ η₁₀ q)) p := by
  unfold oneSolitonSolution; rfl

/-- Strict positivity `oneSolitonTau k₁ w₁ η₁₀ p > 0`. -/
theorem oneSolitonTau_pos (k₁ w₁ η₁₀ : ℝ) (p : ℝ × ℝ) :
    0 < oneSolitonTau k₁ w₁ η₁₀ p := by
  rw [oneSolitonTau_def]; positivity

/-- Smoothness of `oneSolitonTau k₁ w₁ η₁₀`. -/
theorem contDiff_oneSolitonTau (k₁ w₁ η₁₀ : ℝ) :
    ContDiff ℝ ∞ (oneSolitonTau k₁ w₁ η₁₀) := by
  rw [show oneSolitonTau k₁ w₁ η₁₀ = _ from funext (oneSolitonTau_def k₁ w₁ η₁₀)]
  exact contDiff_const.add (contDiff_solitonPhase k₁ w₁ η₁₀).exp

/-- Coincidence of `oneSolitonTau` with `nSolitonTau 1`. -/
theorem oneSolitonTau_eq_nSolitonTau (k₁ w₁ η₁₀ : ℝ) (p : ℝ × ℝ) :
    oneSolitonTau k₁ w₁ η₁₀ p = nSolitonTau 1 ![k₁] ![w₁] ![η₁₀] p := by
  rw [oneSolitonTau_def, nSolitonTau_def,
    ← Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool).symm _ _ (fun _ ↦ rfl),
    Fintype.sum_bool]
  simp [add_comm]

/-- Coincidence of `oneSolitonSolution` with `nSolitonSolution 1`. -/
theorem oneSolitonSolution_eq_nSolitonSolution (k₁ w₁ η₁₀ : ℝ) :
    oneSolitonSolution k₁ w₁ η₁₀ = nSolitonSolution 1 ![k₁] ![w₁] ![η₁₀] := by
  ext p
  rw [oneSolitonSolution_def, nSolitonSolution_def,
    show oneSolitonTau k₁ w₁ η₁₀ = _ from funext (oneSolitonTau_eq_nSolitonTau k₁ w₁ η₁₀)]

/-- Closed-form hyperbolic secant representation (`Eq. (3.8)`):
`u₁(x, t) = (k₁^2 / 2) sech^2(η₁ / 2)`. -/
theorem oneSolitonSolution_eq_sech_sq (k₁ w₁ η₁₀ : ℝ) (p : ℝ × ℝ) :
    oneSolitonSolution k₁ w₁ η₁₀ p =
      (k₁ ^ 2 / 2) * (Real.cosh (solitonPhase k₁ w₁ η₁₀ p / 2))⁻¹ ^ 2 := by
  have htau_eq : oneSolitonTau k₁ w₁ η₁₀ =
      fun q ↦ 1 + Real.exp (k₁ * q.1 + w₁ * q.2 + η₁₀) := by
    ext q; rw [oneSolitonTau_def, solitonPhase_def]
  have hdx : ∂ₓ (oneSolitonTau k₁ w₁ η₁₀) p = k₁ * Real.exp (solitonPhase k₁ w₁ η₁₀ p) := by
    rw [htau_eq, partialX_add contDiff_const (contDiff_exp_affine k₁ w₁ η₁₀) p,
      partialX_exp_affine, solitonPhase_def]
    simp [partialX_def]
  have hdxx : ∂ₓ^[2] (oneSolitonTau k₁ w₁ η₁₀) p =
      k₁ ^ 2 * Real.exp (solitonPhase k₁ w₁ η₁₀ p) := by
    have hfun : ∂ₓ (oneSolitonTau k₁ w₁ η₁₀) =
        fun q ↦ k₁ * Real.exp (k₁ * q.1 + w₁ * q.2 + η₁₀) := by
      ext q
      rw [htau_eq, partialX_add contDiff_const (contDiff_exp_affine k₁ w₁ η₁₀) q,
        partialX_exp_affine]
      simp [partialX_def]
    rw [Function.iterate_succ_apply', Function.iterate_one, hfun,
      partialX_const_mul k₁ (contDiff_exp_affine k₁ w₁ η₁₀) p, partialX_exp_affine,
      solitonPhase_def]
    ring
  rw [oneSolitonSolution_def,
    partialX_two_log_of_pos (contDiff_oneSolitonTau k₁ w₁ η₁₀) (oneSolitonTau_pos k₁ w₁ η₁₀) p,
    hdx, hdxx, oneSolitonTau_def]
  set z : ℝ := solitonPhase k₁ w₁ η₁₀ p / 2
  have hexp : Real.exp (solitonPhase k₁ w₁ η₁₀ p) = Real.exp z ^ 2 := by
    rw [show solitonPhase k₁ w₁ η₁₀ p = 2 * z by ring, two_mul, Real.exp_add, sq]
  rw [hexp, Real.cosh_eq, Real.exp_neg]
  have hez_ne : Real.exp z ≠ 0 := (Real.exp_pos z).ne'
  have hden1 : 1 + Real.exp z ^ 2 ≠ 0 := by positivity
  have hden2 : Real.exp z + (Real.exp z)⁻¹ ≠ 0 := by positivity
  field_simp
  ring

/-- `oneSolitonTau` solves the Good Boussinesq Hirota bilinear equation (`Eq. (3.6)`) under the
dispersion relation `IsBoussinesqSolitonParam k₁ w₁`. -/
theorem oneSolitonTau_solves_bilinear (k₁ w₁ η₁₀ : ℝ)
    (h₁ : IsBoussinesqSolitonParam k₁ w₁) (p : ℝ × ℝ) :
    bilinearBoussinesqOp (oneSolitonTau k₁ w₁ η₁₀) (oneSolitonTau k₁ w₁ η₁₀) p = 0 := by
  have hp1 : boussinesqDispersionPoly k₁ w₁ = 0 :=
    (isBoussinesqSolitonParam_iff_dispersionPoly_eq_zero k₁ w₁).mp h₁
  have hp1_neg : boussinesqDispersionPoly (-k₁) (-w₁) = 0 := by
    rw [boussinesqDispersionPoly_def] at hp1 ⊢
    linarith [show (-w₁) ^ 2 = w₁ ^ 2 by ring, show (-k₁) ^ 2 = k₁ ^ 2 by ring,
      show (-k₁) ^ 4 = k₁ ^ 4 by ring]
  have htau : oneSolitonTau k₁ w₁ η₁₀ =
      fun q ↦ ∑ b ∈ (Finset.univ : Finset Bool), (1 : ℝ) *
        Real.exp (solitonPhase (cond b k₁ 0) (cond b w₁ 0) (cond b η₁₀ 0) q) := by
    ext q
    rw [oneSolitonTau_def, Fintype.sum_bool]
    simp [solitonPhase_def, add_comm]
  rw [htau, bilinearBoussinesqOp_sum, Fintype.sum_bool]
  simp only [Fintype.sum_bool, Bool.cond_true, Bool.cond_false, sub_self, zero_sub, sub_zero,
    hp1, hp1_neg]
  simp [boussinesqDispersionPoly_def]

/-- `oneSolitonSolution` is a smooth global solution of the Good Boussinesq equation
(`Eq. (1.1)`) whenever `IsBoussinesqSolitonParam k₁ w₁`. -/
theorem oneSolitonSolution_isGoodBoussinesq (k₁ w₁ η₁₀ : ℝ)
    (h₁ : IsBoussinesqSolitonParam k₁ w₁) :
    IsGoodBoussinesqSolution (oneSolitonSolution k₁ w₁ η₁₀) := by
  rw [show oneSolitonSolution k₁ w₁ η₁₀ = _ from funext (oneSolitonSolution_def k₁ w₁ η₁₀)]
  exact isGoodBoussinesqSolution_of_bilinear
    (contDiff_oneSolitonTau k₁ w₁ η₁₀)
    (oneSolitonTau_pos k₁ w₁ η₁₀)
    (oneSolitonTau_solves_bilinear k₁ w₁ η₁₀ h₁)

/-- Non-vacuity witness for single-soliton solutions: `k₁ = 1`, `w₁ = √(2 / 3)`, `η₁₀ = 0`
produces a non-trivial smooth global solution of the Good Boussinesq equation. -/
theorem exists_nondegenerate_oneSolitonSolution :
    ∃ k₁ w₁ η₁₀ : ℝ, k₁ ≠ 0 ∧ IsGoodBoussinesqSolution (oneSolitonSolution k₁ w₁ η₁₀) := by
  refine ⟨1, Real.sqrt (2 / 3), 0, one_ne_zero, oneSolitonSolution_isGoodBoussinesq 1 _ 0 ?_⟩
  rw [isBoussinesqSolitonParam_def, Real.sq_sqrt (by norm_num)]
  norm_num

end SingleSoliton

/-! ### 5. Two-Soliton Solution (`n = 2`, `Eq. (3.9)`) -/

section TwoSoliton

/-- Two-soliton $\tau$-function
`τ₂ = 1 + exp(η₁) + exp(η₂) + exp(η₁ + η₂ + A₁₂)` (`Eq. (3.9)`). -/
def twoSolitonTau (k₁ w₁ η₁₀ k₂ w₂ η₂₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  1 + Real.exp (solitonPhase k₁ w₁ η₁₀ p) + Real.exp (solitonPhase k₂ w₂ η₂₀ p) +
    Real.exp (solitonPhase k₁ w₁ η₁₀ p + solitonPhase k₂ w₂ η₂₀ p +
      solitonPhaseShift k₁ w₁ k₂ w₂)

/-- Definitional formula for `twoSolitonTau`. -/
theorem twoSolitonTau_def (k₁ w₁ η₁₀ k₂ w₂ η₂₀ : ℝ) (p : ℝ × ℝ) :
    twoSolitonTau k₁ w₁ η₁₀ k₂ w₂ η₂₀ p =
      1 + Real.exp (solitonPhase k₁ w₁ η₁₀ p) + Real.exp (solitonPhase k₂ w₂ η₂₀ p) +
        Real.exp (solitonPhase k₁ w₁ η₁₀ p + solitonPhase k₂ w₂ η₂₀ p +
          solitonPhaseShift k₁ w₁ k₂ w₂) := by
  unfold twoSolitonTau; rfl

/-- Two-soliton solution `u₂ = 2 (log τ₂)_{xx}` (`Eq. (3.9)`). -/
def twoSolitonSolution (k₁ w₁ η₁₀ k₂ w₂ η₂₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * ∂ₓ^[2] (fun q ↦ Real.log (twoSolitonTau k₁ w₁ η₁₀ k₂ w₂ η₂₀ q)) p

/-- Definitional formula for `twoSolitonSolution`. -/
theorem twoSolitonSolution_def (k₁ w₁ η₁₀ k₂ w₂ η₂₀ : ℝ) (p : ℝ × ℝ) :
    twoSolitonSolution k₁ w₁ η₁₀ k₂ w₂ η₂₀ p =
      2 * ∂ₓ^[2] (fun q ↦ Real.log (twoSolitonTau k₁ w₁ η₁₀ k₂ w₂ η₂₀ q)) p := by
  unfold twoSolitonSolution; rfl

/-- Strict positivity `twoSolitonTau k₁ w₁ η₁₀ k₂ w₂ η₂₀ p > 0`. -/
theorem twoSolitonTau_pos (k₁ w₁ η₁₀ k₂ w₂ η₂₀ : ℝ) (p : ℝ × ℝ) :
    0 < twoSolitonTau k₁ w₁ η₁₀ k₂ w₂ η₂₀ p := by
  rw [twoSolitonTau_def]; positivity

/-- Smoothness of `twoSolitonTau`. -/
theorem contDiff_twoSolitonTau (k₁ w₁ η₁₀ k₂ w₂ η₂₀ : ℝ) :
    ContDiff ℝ ∞ (twoSolitonTau k₁ w₁ η₁₀ k₂ w₂ η₂₀) := by
  rw [show twoSolitonTau k₁ w₁ η₁₀ k₂ w₂ η₂₀ = _ from
    funext (twoSolitonTau_def k₁ w₁ η₁₀ k₂ w₂ η₂₀)]
  exact ((contDiff_const.add (contDiff_solitonPhase k₁ w₁ η₁₀).exp).add
    (contDiff_solitonPhase k₂ w₂ η₂₀).exp).add
    (((contDiff_solitonPhase k₁ w₁ η₁₀).add (contDiff_solitonPhase k₂ w₂ η₂₀)).add
      contDiff_const).exp

private def fin2BoolEquiv : (Fin 2 → Bool) ≃ Bool × Bool where
  toFun μ := (μ 0, μ 1)
  invFun b := ![b.1, b.2]
  left_inv μ := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

private lemma fin2BoolEquiv_symm_zero (b : Bool × Bool) : fin2BoolEquiv.symm b 0 = b.1 := rfl
private lemma fin2BoolEquiv_symm_one (b : Bool × Bool) : fin2BoolEquiv.symm b 1 = b.2 := rfl

/-- Coincidence of `twoSolitonTau` with `nSolitonTau 2`. -/
theorem twoSolitonTau_eq_nSolitonTau (k₁ w₁ η₁₀ k₂ w₂ η₂₀ : ℝ) (p : ℝ × ℝ) :
    twoSolitonTau k₁ w₁ η₁₀ k₂ w₂ η₂₀ p = nSolitonTau 2 ![k₁, k₂] ![w₁, w₂] ![η₁₀, η₂₀] p := by
  rw [twoSolitonTau_def, nSolitonTau_def,
    ← Fintype.sum_equiv fin2BoolEquiv.symm _ _ (fun _ ↦ rfl),
    Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [fin2BoolEquiv_symm_zero, fin2BoolEquiv_symm_one, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Bool.false_eq_true, ↓reduceIte,
    Fin.isValue, lt_self_iff_false, false_and, and_false, zero_lt_one, true_and,
    not_lt_of_gt, add_zero, zero_add, Real.exp_zero]
  ring

/-- Coincidence of `twoSolitonSolution` with `nSolitonSolution 2`. -/
theorem twoSolitonSolution_eq_nSolitonSolution (k₁ w₁ η₁₀ k₂ w₂ η₂₀ : ℝ) :
    twoSolitonSolution k₁ w₁ η₁₀ k₂ w₂ η₂₀ =
      nSolitonSolution 2 ![k₁, k₂] ![w₁, w₂] ![η₁₀, η₂₀] := by
  ext p
  rw [twoSolitonSolution_def, nSolitonSolution_def,
    show twoSolitonTau k₁ w₁ η₁₀ k₂ w₂ η₂₀ = _ from
      funext (twoSolitonTau_eq_nSolitonTau k₁ w₁ η₁₀ k₂ w₂ η₂₀)]

private lemma dispersionPoly_neg (k w : ℝ) :
    boussinesqDispersionPoly (-k) (-w) = boussinesqDispersionPoly k w := by
  rw [boussinesqDispersionPoly_def, boussinesqDispersionPoly_def]; ring

private lemma dispersionPoly_zero : boussinesqDispersionPoly 0 0 = 0 := by
  rw [boussinesqDispersionPoly_def]; ring

private lemma interactionRatio_linear_identity {k₁ w₁ k₂ w₂ : ℝ}
    (hpos : 0 < solitonInteractionRatio k₁ w₁ k₂ w₂) :
    boussinesqDispersionPoly (k₁ - k₂) (w₁ - w₂) +
      solitonInteractionRatio k₁ w₁ k₂ w₂ * boussinesqDispersionPoly (k₁ + k₂) (w₁ + w₂) = 0 := by
  have hne : boussinesqDispersionPoly (k₁ + k₂) (w₁ + w₂) ≠ 0 := by
    intro h0
    rw [solitonInteractionRatio_eq_neg_div_dispersionPoly, h0, div_zero, neg_zero] at hpos
    exact lt_irrefl 0 hpos
  rw [solitonInteractionRatio_eq_neg_div_dispersionPoly]
  field_simp
  ring

/-- `twoSolitonTau` solves the Good Boussinesq Hirota bilinear equation (`Eq. (3.6)`) under the
single-soliton dispersion relations and positive interaction ratio `solitonInteractionRatio > 0`. -/
theorem twoSolitonTau_solves_bilinear (k₁ w₁ η₁₀ k₂ w₂ η₂₀ : ℝ)
    (h₁ : IsBoussinesqSolitonParam k₁ w₁) (h₂ : IsBoussinesqSolitonParam k₂ w₂)
    (hpos : 0 < solitonInteractionRatio k₁ w₁ k₂ w₂) (p : ℝ × ℝ) :
    bilinearBoussinesqOp
      (twoSolitonTau k₁ w₁ η₁₀ k₂ w₂ η₂₀) (twoSolitonTau k₁ w₁ η₁₀ k₂ w₂ η₂₀) p = 0 := by
  have hp1 : boussinesqDispersionPoly k₁ w₁ = 0 :=
    (isBoussinesqSolitonParam_iff_dispersionPoly_eq_zero k₁ w₁).mp h₁
  have hp2 : boussinesqDispersionPoly k₂ w₂ = 0 :=
    (isBoussinesqSolitonParam_iff_dispersionPoly_eq_zero k₂ w₂).mp h₂
  have hlin := interactionRatio_linear_identity hpos
  have hexp12 : Real.exp (solitonPhaseShift k₁ w₁ k₂ w₂) =
      solitonInteractionRatio k₁ w₁ k₂ w₂ := exp_solitonPhaseShift hpos
  set a₁₂ : ℝ := solitonInteractionRatio k₁ w₁ k₂ w₂
  have htau : twoSolitonTau k₁ w₁ η₁₀ k₂ w₂ η₂₀ =
      fun q ↦ ∑ b ∈ (Finset.univ : Finset (Bool × Bool)),
        (if b.1 ∧ b.2 then a₁₂ else 1) *
          Real.exp (solitonPhase (cond b.1 k₁ 0 + cond b.2 k₂ 0)
            (cond b.1 w₁ 0 + cond b.2 w₂ 0) (cond b.1 η₁₀ 0 + cond b.2 η₂₀ 0) q) := by
    ext q
    rw [twoSolitonTau_def, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
      Fintype.sum_bool]
    simp only [Bool.cond_true, Bool.cond_false, solitonPhase_def, zero_add, add_zero]
    rw [show k₁ * q.1 + w₁ * q.2 + η₁₀ + (k₂ * q.1 + w₂ * q.2 + η₂₀) +
        solitonPhaseShift k₁ w₁ k₂ w₂ =
      solitonPhaseShift k₁ w₁ k₂ w₂ +
        ((k₁ + k₂) * q.1 + (w₁ + w₂) * q.2 + (η₁₀ + η₂₀)) by ring,
      Real.exp_add (solitonPhaseShift k₁ w₁ k₂ w₂), hexp12]
    simp [add_comm, add_left_comm, add_assoc]
  rw [htau, bilinearBoussinesqOp_sum, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.cond_true, Bool.cond_false,
    add_zero, zero_add, sub_zero, sub_self, dispersionPoly_zero]
  have hsub21 : boussinesqDispersionPoly (k₂ - k₁) (w₂ - w₁) =
      boussinesqDispersionPoly (k₁ - k₂) (w₁ - w₂) := by
    rw [← dispersionPoly_neg]; congr 1 <;> ring
  have h0_12 : boussinesqDispersionPoly (0 - (k₁ + k₂)) (0 - (w₁ + w₂)) =
      boussinesqDispersionPoly (k₁ + k₂) (w₁ + w₂) := by
    rw [← dispersionPoly_neg]; congr 1 <;> ring
  have h0_1 : boussinesqDispersionPoly (0 - k₁) (0 - w₁) = 0 := by
    rw [show (0 : ℝ) - k₁ = -k₁ by ring, show (0 : ℝ) - w₁ = -w₁ by ring,
      dispersionPoly_neg, hp1]
  have h0_2 : boussinesqDispersionPoly (0 - k₂) (0 - w₂) = 0 := by
    rw [show (0 : ℝ) - k₂ = -k₂ by ring, show (0 : ℝ) - w₂ = -w₂ by ring,
      dispersionPoly_neg, hp2]
  have h1_12 : boussinesqDispersionPoly (k₁ - (k₁ + k₂)) (w₁ - (w₁ + w₂)) = 0 := by
    rw [show k₁ - (k₁ + k₂) = -k₂ by ring, show w₁ - (w₁ + w₂) = -w₂ by ring,
      dispersionPoly_neg, hp2]
  have h2_12 : boussinesqDispersionPoly (k₂ - (k₁ + k₂)) (w₂ - (w₁ + w₂)) = 0 := by
    rw [show k₂ - (k₁ + k₂) = -k₁ by ring, show w₂ - (w₁ + w₂) = -w₁ by ring,
      dispersionPoly_neg, hp1]
  have h12_1 : boussinesqDispersionPoly (k₁ + k₂ - k₁) (w₁ + w₂ - w₁) = 0 := by
    rw [show k₁ + k₂ - k₁ = k₂ by ring, show w₁ + w₂ - w₁ = w₂ by ring, hp2]
  have h12_2 : boussinesqDispersionPoly (k₁ + k₂ - k₂) (w₁ + w₂ - w₂) = 0 := by
    rw [show k₁ + k₂ - k₂ = k₁ by ring, show w₁ + w₂ - w₂ = w₁ by ring, hp1]
  rw [hsub21, h0_12, h0_1, h0_2, h1_12, h2_12, h12_1, h12_2, hp1, hp2]
  simp only [solitonPhase_def, zero_mul, zero_add, add_mul, Real.exp_add, Real.exp_zero,
    Bool.false_eq_true, and_self, false_and, and_false, ↓reduceIte, one_mul, mul_one]
  set E₁ : ℝ := Real.exp (k₁ * p.1) * Real.exp (w₁ * p.2) * Real.exp η₁₀
  set E₂ : ℝ := Real.exp (k₂ * p.1) * Real.exp (w₂ * p.2) * Real.exp η₂₀
  linear_combination 2 * E₁ * E₂ * hlin

/-- `twoSolitonSolution` is a smooth global solution of the Good Boussinesq equation
(`Eq. (1.1)`) whenever both modes satisfy the dispersion relation and
`0 < solitonInteractionRatio k₁ w₁ k₂ w₂`. -/
theorem twoSolitonSolution_isGoodBoussinesq (k₁ w₁ η₁₀ k₂ w₂ η₂₀ : ℝ)
    (h₁ : IsBoussinesqSolitonParam k₁ w₁) (h₂ : IsBoussinesqSolitonParam k₂ w₂)
    (hpos : 0 < solitonInteractionRatio k₁ w₁ k₂ w₂) :
    IsGoodBoussinesqSolution (twoSolitonSolution k₁ w₁ η₁₀ k₂ w₂ η₂₀) := by
  rw [show twoSolitonSolution k₁ w₁ η₁₀ k₂ w₂ η₂₀ = _ from
    funext (twoSolitonSolution_def k₁ w₁ η₁₀ k₂ w₂ η₂₀)]
  exact isGoodBoussinesqSolution_of_bilinear
    (contDiff_twoSolitonTau k₁ w₁ η₁₀ k₂ w₂ η₂₀)
    (twoSolitonTau_pos k₁ w₁ η₁₀ k₂ w₂ η₂₀)
    (twoSolitonTau_solves_bilinear k₁ w₁ η₁₀ k₂ w₂ η₂₀ h₁ h₂ hpos)

/-- Concrete non-vacuity witness for two-soliton solutions: `k₁ = 1, w₁ = √(2 / 3)` and
`k₂ = 1 / 2, w₂ = √(11 / 48)` have positive interaction ratio and yield a smooth global solution
of the Good Boussinesq equation. -/
theorem exists_nondegenerate_twoSolitonSolution :
    ∃ k₁ w₁ η₁₀ k₂ w₂ η₂₀ : ℝ, k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ k₁ ≠ k₂ ∧
      IsGoodBoussinesqSolution (twoSolitonSolution k₁ w₁ η₁₀ k₂ w₂ η₂₀) := by
  refine ⟨1, Real.sqrt (2 / 3), 0, 1 / 2, Real.sqrt (11 / 48), 0,
    by norm_num, by norm_num, by norm_num, ?_⟩
  have h₁ : IsBoussinesqSolitonParam 1 (Real.sqrt (2 / 3)) := by
    rw [isBoussinesqSolitonParam_def, Real.sq_sqrt (by norm_num)]; norm_num
  have h₂ : IsBoussinesqSolitonParam (1 / 2) (Real.sqrt (11 / 48)) := by
    rw [isBoussinesqSolitonParam_def, Real.sq_sqrt (by norm_num)]; norm_num
  have hw_prod_gt : (1 / 3 : ℝ) < Real.sqrt (2 / 3) * Real.sqrt (11 / 48) := by
    rw [← Real.sqrt_mul (by norm_num),
      show (1 / 3 : ℝ) = Real.sqrt (1 / 9) by
        rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hw_prod_pos : 0 < Real.sqrt (2 / 3) * Real.sqrt (11 / 48) := by positivity
  have hpos : 0 < solitonInteractionRatio 1 (Real.sqrt (2 / 3)) (1 / 2) (Real.sqrt (11 / 48)) := by
    rw [solitonInteractionRatio_def]
    have hnum : (Real.sqrt (2 / 3) - Real.sqrt (11 / 48)) ^ 2 - (1 - 1 / 2 : ℝ) ^ 2 +
        (1 / 3 : ℝ) * (1 - 1 / 2 : ℝ) ^ 4 < 0 := by
      have hs1 : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
      have hs2 : Real.sqrt (11 / 48) ^ 2 = 11 / 48 := Real.sq_sqrt (by norm_num)
      nlinarith
    have hden : 0 < (Real.sqrt (2 / 3) + Real.sqrt (11 / 48)) ^ 2 - (1 + 1 / 2 : ℝ) ^ 2 +
        (1 / 3 : ℝ) * (1 + 1 / 2 : ℝ) ^ 4 := by
      have hs1 : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
      have hs2 : Real.sqrt (11 / 48) ^ 2 = 11 / 48 := Real.sq_sqrt (by norm_num)
      nlinarith
    exact neg_pos.mpr (div_neg_of_neg_of_pos hnum hden)
  exact twoSolitonSolution_isGoodBoussinesq _ _ _ _ _ _ h₁ h₂ hpos

end TwoSoliton

/-! ### 6. Three-Soliton Solution (`n = 3`, `Eq. (3.10)`) -/

section ThreeSoliton

/-- Three-soliton $\tau$-function (`Eq. (3.10)`). -/
def threeSolitonTau (k₁ w₁ η₁₀ k₂ w₂ η₂₀ k₃ w₃ η₃₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  1 + Real.exp (solitonPhase k₁ w₁ η₁₀ p) + Real.exp (solitonPhase k₂ w₂ η₂₀ p) +
    Real.exp (solitonPhase k₃ w₃ η₃₀ p) +
    Real.exp (solitonPhase k₁ w₁ η₁₀ p + solitonPhase k₂ w₂ η₂₀ p +
      solitonPhaseShift k₁ w₁ k₂ w₂) +
    Real.exp (solitonPhase k₁ w₁ η₁₀ p + solitonPhase k₃ w₃ η₃₀ p +
      solitonPhaseShift k₁ w₁ k₃ w₃) +
    Real.exp (solitonPhase k₂ w₂ η₂₀ p + solitonPhase k₃ w₃ η₃₀ p +
      solitonPhaseShift k₂ w₂ k₃ w₃) +
    Real.exp (solitonPhase k₁ w₁ η₁₀ p + solitonPhase k₂ w₂ η₂₀ p +
      solitonPhase k₃ w₃ η₃₀ p + solitonPhaseShift k₁ w₁ k₂ w₂ +
      solitonPhaseShift k₁ w₁ k₃ w₃ + solitonPhaseShift k₂ w₂ k₃ w₃)

/-- Definitional formula for `threeSolitonTau`. -/
theorem threeSolitonTau_def (k₁ w₁ η₁₀ k₂ w₂ η₂₀ k₃ w₃ η₃₀ : ℝ) (p : ℝ × ℝ) :
    threeSolitonTau k₁ w₁ η₁₀ k₂ w₂ η₂₀ k₃ w₃ η₃₀ p =
      1 + Real.exp (solitonPhase k₁ w₁ η₁₀ p) + Real.exp (solitonPhase k₂ w₂ η₂₀ p) +
        Real.exp (solitonPhase k₃ w₃ η₃₀ p) +
        Real.exp (solitonPhase k₁ w₁ η₁₀ p + solitonPhase k₂ w₂ η₂₀ p +
          solitonPhaseShift k₁ w₁ k₂ w₂) +
        Real.exp (solitonPhase k₁ w₁ η₁₀ p + solitonPhase k₃ w₃ η₃₀ p +
          solitonPhaseShift k₁ w₁ k₃ w₃) +
        Real.exp (solitonPhase k₂ w₂ η₂₀ p + solitonPhase k₃ w₃ η₃₀ p +
          solitonPhaseShift k₂ w₂ k₃ w₃) +
        Real.exp (solitonPhase k₁ w₁ η₁₀ p + solitonPhase k₂ w₂ η₂₀ p +
          solitonPhase k₃ w₃ η₃₀ p + solitonPhaseShift k₁ w₁ k₂ w₂ +
          solitonPhaseShift k₁ w₁ k₃ w₃ + solitonPhaseShift k₂ w₂ k₃ w₃) := by
  unfold threeSolitonTau; rfl

/-- Three-soliton solution `u₃ = 2 (log τ₃)_{xx}` (`Eq. (3.10)`). -/
def threeSolitonSolution (k₁ w₁ η₁₀ k₂ w₂ η₂₀ k₃ w₃ η₃₀ : ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * ∂ₓ^[2] (fun q ↦ Real.log (threeSolitonTau k₁ w₁ η₁₀ k₂ w₂ η₂₀ k₃ w₃ η₃₀ q)) p

/-- Definitional formula for `threeSolitonSolution`. -/
theorem threeSolitonSolution_def (k₁ w₁ η₁₀ k₂ w₂ η₂₀ k₃ w₃ η₃₀ : ℝ) (p : ℝ × ℝ) :
    threeSolitonSolution k₁ w₁ η₁₀ k₂ w₂ η₂₀ k₃ w₃ η₃₀ p =
      2 * ∂ₓ^[2] (fun q ↦ Real.log (threeSolitonTau k₁ w₁ η₁₀ k₂ w₂ η₂₀ k₃ w₃ η₃₀ q)) p := by
  unfold threeSolitonSolution; rfl

/-- Strict positivity `threeSolitonTau ... p > 0`. -/
theorem threeSolitonTau_pos (k₁ w₁ η₁₀ k₂ w₂ η₂₀ k₃ w₃ η₃₀ : ℝ) (p : ℝ × ℝ) :
    0 < threeSolitonTau k₁ w₁ η₁₀ k₂ w₂ η₂₀ k₃ w₃ η₃₀ p := by
  rw [threeSolitonTau_def]; positivity

/-- Smoothness of `threeSolitonTau`. -/
theorem contDiff_threeSolitonTau (k₁ w₁ η₁₀ k₂ w₂ η₂₀ k₃ w₃ η₃₀ : ℝ) :
    ContDiff ℝ ∞ (threeSolitonTau k₁ w₁ η₁₀ k₂ w₂ η₂₀ k₃ w₃ η₃₀) := by
  rw [show threeSolitonTau k₁ w₁ η₁₀ k₂ w₂ η₂₀ k₃ w₃ η₃₀ = _ from
    funext (threeSolitonTau_def k₁ w₁ η₁₀ k₂ w₂ η₂₀ k₃ w₃ η₃₀)]
  have hs1 := contDiff_solitonPhase k₁ w₁ η₁₀
  have hs2 := contDiff_solitonPhase k₂ w₂ η₂₀
  have hs3 := contDiff_solitonPhase k₃ w₃ η₃₀
  exact ((((((contDiff_const.add hs1.exp).add hs2.exp).add hs3.exp).add
    ((hs1.add hs2).add contDiff_const).exp).add
    ((hs1.add hs3).add contDiff_const).exp).add
    ((hs2.add hs3).add contDiff_const).exp).add
    (((((hs1.add hs2).add hs3).add contDiff_const).add contDiff_const).add contDiff_const).exp

private def fin3BoolEquiv : (Fin 3 → Bool) ≃ Bool × Bool × Bool where
  toFun μ := (μ 0, μ 1, μ 2)
  invFun b := ![b.1, b.2.1, b.2.2]
  left_inv μ := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

private lemma fin3BoolEquiv_symm_zero (b : Bool × Bool × Bool) :
    fin3BoolEquiv.symm b 0 = b.1 := rfl
private lemma fin3BoolEquiv_symm_one (b : Bool × Bool × Bool) :
    fin3BoolEquiv.symm b 1 = b.2.1 := rfl
private lemma fin3BoolEquiv_symm_two (b : Bool × Bool × Bool) :
    fin3BoolEquiv.symm b 2 = b.2.2 := rfl

/-- Coincidence of `threeSolitonTau` with `nSolitonTau 3`. -/
theorem threeSolitonTau_eq_nSolitonTau (k₁ w₁ η₁₀ k₂ w₂ η₂₀ k₃ w₃ η₃₀ : ℝ) (p : ℝ × ℝ) :
    threeSolitonTau k₁ w₁ η₁₀ k₂ w₂ η₂₀ k₃ w₃ η₃₀ p =
      nSolitonTau 3 ![k₁, k₂, k₃] ![w₁, w₂, w₃] ![η₁₀, η₂₀, η₃₀] p := by
  rw [threeSolitonTau_def, nSolitonTau_def,
    ← Fintype.sum_equiv fin3BoolEquiv.symm _ _ (fun _ ↦ rfl),
    Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [fin3BoolEquiv_symm_zero, fin3BoolEquiv_symm_one, fin3BoolEquiv_symm_two,
    Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons,
    Bool.false_eq_true, ↓reduceIte, Fin.isValue, lt_self_iff_false, false_and, and_false,
    add_zero, zero_add, Real.exp_zero]
  have h01 : (0 : Fin 3) < 1 := by decide
  have h02 : (0 : Fin 3) < 2 := by decide
  have h12 : (1 : Fin 3) < 2 := by decide
  have h10 : ¬ ((1 : Fin 3) < 0) := by decide
  have h20 : ¬ ((2 : Fin 3) < 0) := by decide
  have h21 : ¬ ((2 : Fin 3) < 1) := by decide
  simp only [h01, h02, h12, h10, h20, h21, true_and, false_and, ↓reduceIte, add_zero, zero_add]
  ring

/-- Coincidence of `threeSolitonSolution` with `nSolitonSolution 3`. -/
theorem threeSolitonSolution_eq_nSolitonSolution (k₁ w₁ η₁₀ k₂ w₂ η₂₀ k₃ w₃ η₃₀ : ℝ) :
    threeSolitonSolution k₁ w₁ η₁₀ k₂ w₂ η₂₀ k₃ w₃ η₃₀ =
      nSolitonSolution 3 ![k₁, k₂, k₃] ![w₁, w₂, w₃] ![η₁₀, η₂₀, η₃₀] := by
  ext p
  rw [threeSolitonSolution_def, nSolitonSolution_def,
    show threeSolitonTau k₁ w₁ η₁₀ k₂ w₂ η₂₀ k₃ w₃ η₃₀ = _ from
      funext (threeSolitonTau_eq_nSolitonTau k₁ w₁ η₁₀ k₂ w₂ η₂₀ k₃ w₃ η₃₀)]

private lemma dispersionPoly_add_pair {kᵢ wᵢ kⱼ wⱼ : ℝ}
    (hi : IsBoussinesqSolitonParam kᵢ wᵢ) (hj : IsBoussinesqSolitonParam kⱼ wⱼ) :
    boussinesqDispersionPoly (kᵢ + kⱼ) (wᵢ + wⱼ) =
      2 * kᵢ ^ 2 * kⱼ ^ 2 +
        2 * (wᵢ * wⱼ - kᵢ * kⱼ + (2 / 3 : ℝ) * kᵢ * kⱼ * (kᵢ ^ 2 + kⱼ ^ 2)) := by
  rw [isBoussinesqSolitonParam_def] at hi hj
  rw [boussinesqDispersionPoly_def]
  linear_combination hi + hj

private lemma dispersionPoly_sub_pair {kᵢ wᵢ kⱼ wⱼ : ℝ}
    (hi : IsBoussinesqSolitonParam kᵢ wᵢ) (hj : IsBoussinesqSolitonParam kⱼ wⱼ) :
    boussinesqDispersionPoly (kᵢ - kⱼ) (wᵢ - wⱼ) =
      2 * kᵢ ^ 2 * kⱼ ^ 2 -
        2 * (wᵢ * wⱼ - kᵢ * kⱼ + (2 / 3 : ℝ) * kᵢ * kⱼ * (kᵢ ^ 2 + kⱼ ^ 2)) := by
  rw [isBoussinesqSolitonParam_def] at hi hj
  rw [boussinesqDispersionPoly_def]
  linear_combination hi + hj

private lemma dispersionPoly_signed_triple {k₁ w₁ k₂ w₂ k₃ w₃ s₁ s₂ s₃ : ℝ}
    (h₁ : IsBoussinesqSolitonParam k₁ w₁) (h₂ : IsBoussinesqSolitonParam k₂ w₂)
    (h₃ : IsBoussinesqSolitonParam k₃ w₃)
    (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) (hs₃ : s₃ ^ 2 = 1) :
    boussinesqDispersionPoly (s₁ * k₁ + s₂ * k₂ + s₃ * k₃) (s₁ * w₁ + s₂ * w₂ + s₃ * w₃) =
      (2 * k₁ ^ 2 * k₂ ^ 2 + 2 * k₁ ^ 2 * k₃ ^ 2 + 2 * k₂ ^ 2 * k₃ ^ 2) +
      s₁ * s₂ * (2 * (w₁ * w₂ - k₁ * k₂ + (2 / 3 : ℝ) * k₁ * k₂ * (k₁ ^ 2 + k₂ ^ 2)) +
        4 * k₁ * k₂ * k₃ ^ 2) +
      s₁ * s₃ * (2 * (w₁ * w₃ - k₁ * k₃ + (2 / 3 : ℝ) * k₁ * k₃ * (k₁ ^ 2 + k₃ ^ 2)) +
        4 * k₁ * k₂ ^ 2 * k₃) +
      s₂ * s₃ * (2 * (w₂ * w₃ - k₂ * k₃ + (2 / 3 : ℝ) * k₂ * k₃ * (k₂ ^ 2 + k₃ ^ 2)) +
        4 * k₁ ^ 2 * k₂ * k₃) := by
  rw [isBoussinesqSolitonParam_def] at h₁ h₂ h₃
  rw [boussinesqDispersionPoly_def]
  have hs1_4 : s₁ ^ 4 = 1 := by linear_combination (s₁ ^ 2 + 1) * hs₁
  have hs2_4 : s₂ ^ 4 = 1 := by linear_combination (s₂ ^ 2 + 1) * hs₂
  have hs3_4 : s₃ ^ 4 = 1 := by linear_combination (s₃ ^ 2 + 1) * hs₃
  linear_combination
    s₁ ^ 2 * h₁ + s₂ ^ 2 * h₂ + s₃ ^ 2 * h₃ -
    (1 / 3 : ℝ) * k₁ ^ 4 * hs₁ - (1 / 3 : ℝ) * k₂ ^ 4 * hs₂ - (1 / 3 : ℝ) * k₃ ^ 4 * hs₃ +
    (1 / 3 : ℝ) * k₁ ^ 4 * hs1_4 + (1 / 3 : ℝ) * k₂ ^ 4 * hs2_4 + (1 / 3 : ℝ) * k₃ ^ 4 * hs3_4 +
    (4 / 3 : ℝ) * k₁ ^ 3 * k₂ * s₁ * s₂ * hs₁ + (4 / 3 : ℝ) * k₁ ^ 3 * k₃ * s₁ * s₃ * hs₁ +
    (4 / 3 : ℝ) * k₁ * k₂ ^ 3 * s₁ * s₂ * hs₂ + (4 / 3 : ℝ) * k₂ ^ 3 * k₃ * s₂ * s₃ * hs₂ +
    (4 / 3 : ℝ) * k₁ * k₃ ^ 3 * s₁ * s₃ * hs₃ + (4 / 3 : ℝ) * k₂ * k₃ ^ 3 * s₂ * s₃ * hs₃ +
    2 * k₁ ^ 2 * k₂ ^ 2 * (s₁ ^ 2 * hs₂ + hs₁) +
    2 * k₁ ^ 2 * k₃ ^ 2 * (s₁ ^ 2 * hs₃ + hs₁) +
    2 * k₂ ^ 2 * k₃ ^ 2 * (s₂ ^ 2 * hs₃ + hs₂) +
    4 * k₁ ^ 2 * k₂ * k₃ * s₂ * s₃ * hs₁ +
    4 * k₁ * k₂ ^ 2 * k₃ * s₁ * s₃ * hs₂ +
    4 * k₁ * k₂ * k₃ ^ 2 * s₁ * s₂ * hs₃

private lemma threeSoliton_algebraic_fold
    (A₁₂ A₁₃ A₂₃ B₁₂ B₁₃ B₂₃ D₁₂ D₁₃ D₂₃ : ℝ) :
    -((A₁₂ - B₁₂) * (A₁₃ - B₁₃) * (A₂₃ - B₂₃) *
      (A₁₂ + A₁₃ + A₂₃ + 1 * 1 * (B₁₂ + D₁₂) + 1 * 1 * (B₁₃ + D₁₃) + 1 * 1 * (B₂₃ + D₂₃))) -
    (A₁₂ + B₁₂) * (A₁₃ + B₁₃) * (A₂₃ - B₂₃) *
      (A₁₂ + A₁₃ + A₂₃ + 1 * -1 * (B₁₂ + D₁₂) + 1 * -1 * (B₁₃ + D₁₃) + -1 * -1 * (B₂₃ + D₂₃)) -
    (A₁₂ + B₁₂) * (A₁₃ - B₁₃) * (A₂₃ + B₂₃) *
      (A₁₂ + A₁₃ + A₂₃ + -1 * 1 * (B₁₂ + D₁₂) + -1 * -1 * (B₁₃ + D₁₃) + 1 * -1 * (B₂₃ + D₂₃)) -
    (A₁₂ - B₁₂) * (A₁₃ + B₁₃) * (A₂₃ + B₂₃) *
      (A₁₂ + A₁₃ + A₂₃ + -1 * -1 * (B₁₂ + D₁₂) + -1 * 1 * (B₁₃ + D₁₃) + -1 * 1 * (B₂₃ + D₂₃)) =
    4 * (B₁₂ * A₁₃ * A₂₃ * (B₁₂ + D₁₂) +
      A₁₂ * B₁₃ * A₂₃ * (B₁₃ + D₁₃) +
      A₁₂ * A₁₃ * B₂₃ * (B₂₃ + D₂₃) -
      B₁₂ * B₁₃ * A₂₃ * (B₂₃ + D₂₃) -
      B₁₂ * A₁₃ * B₂₃ * (B₁₃ + D₁₃) -
      A₁₂ * B₁₃ * B₂₃ * (B₁₂ + D₁₂) +
      (A₁₂ + A₁₃ + A₂₃) * (B₁₂ * B₁₃ * B₂₃ - A₁₂ * A₁₃ * A₂₃)) := by
  ring

private lemma threeSoliton_w_poly_step
    (w₁ w₂ w₃ A₁₂ A₁₃ A₂₃ P₁₂ P₁₃ P₂₃ D₁₂ D₁₃ D₂₃ : ℝ) :
    let B₁₂ : ℝ := 2 * w₁ * w₂ - 2 * P₁₂
    let B₁₃ : ℝ := 2 * w₁ * w₃ - 2 * P₁₃
    let B₂₃ : ℝ := 2 * w₂ * w₃ - 2 * P₂₃
    4 * (B₁₂ * A₁₃ * A₂₃ * (B₁₂ + D₁₂) +
      A₁₂ * B₁₃ * A₂₃ * (B₁₃ + D₁₃) +
      A₁₂ * A₁₃ * B₂₃ * (B₂₃ + D₂₃) -
      B₁₂ * B₁₃ * A₂₃ * (B₂₃ + D₂₃) -
      B₁₂ * A₁₃ * B₂₃ * (B₁₃ + D₁₃) -
      A₁₂ * B₁₃ * B₂₃ * (B₁₂ + D₁₂) +
      (A₁₂ + A₁₃ + A₂₃) * (B₁₂ * B₁₃ * B₂₃ - A₁₂ * A₁₃ * A₂₃)) =
    16 * A₁₃ * A₂₃ * (w₁ ^ 2) * (w₂ ^ 2) +
    16 * A₁₂ * A₂₃ * (w₁ ^ 2) * (w₃ ^ 2) +
    16 * A₁₂ * A₁₃ * (w₂ ^ 2) * (w₃ ^ 2) +
    (w₁ * w₂) * (-32 * P₁₂ * A₁₃ * A₂₃ + 8 * A₁₃ * A₂₃ * D₁₂ +
      16 * A₁₃ * D₁₃ * P₂₃ + 16 * A₂₃ * P₁₃ * D₂₃) +
    (w₁ * w₃) * (-32 * P₁₃ * A₁₂ * A₂₃ + 8 * A₁₂ * A₂₃ * D₁₃ +
      16 * P₁₂ * A₂₃ * D₂₃ + 16 * D₁₂ * A₁₂ * P₂₃) +
    (w₂ * w₃) * (-32 * P₂₃ * A₁₂ * A₁₃ + 8 * A₁₂ * A₁₃ * D₂₃ +
      16 * P₁₂ * A₁₃ * D₁₃ + 16 * D₁₂ * A₁₂ * P₁₃) -
    16 * D₁₂ * A₁₂ * (w₁ * w₂) * (w₃ ^ 2) -
    16 * D₁₃ * A₁₃ * (w₁ * w₃) * (w₂ ^ 2) -
    16 * D₂₃ * A₂₃ * (w₂ * w₃) * (w₁ ^ 2) +
    4 * ((-2 * P₁₂) * A₁₃ * A₂₃ * (-2 * P₁₂ + D₁₂) +
      A₁₂ * (-2 * P₁₃) * A₂₃ * (-2 * P₁₃ + D₁₃) +
      A₁₂ * A₁₃ * (-2 * P₂₃) * (-2 * P₂₃ + D₂₃) -
      (-2 * P₁₂) * (-2 * P₁₃) * A₂₃ * (-2 * P₂₃ + D₂₃) -
      (-2 * P₁₂) * A₁₃ * (-2 * P₂₃) * (-2 * P₁₃ + D₁₃) -
      A₁₂ * (-2 * P₁₃) * (-2 * P₂₃) * (-2 * P₁₂ + D₁₂) +
      (A₁₂ + A₁₃ + A₂₃) * ((-2 * P₁₂) * (-2 * P₁₃) * (-2 * P₂₃) - A₁₂ * A₁₃ * A₂₃)) := by
  dsimp only
  ring

private lemma threeSoliton_cubic_B_vanish {k₁ w₁ k₂ w₂ k₃ w₃ : ℝ}
    (h₁ : IsBoussinesqSolitonParam k₁ w₁) (h₂ : IsBoussinesqSolitonParam k₂ w₂)
    (h₃ : IsBoussinesqSolitonParam k₃ w₃) :
    let A₁₂ : ℝ := 2 * k₁ ^ 2 * k₂ ^ 2
    let A₁₃ : ℝ := 2 * k₁ ^ 2 * k₃ ^ 2
    let A₂₃ : ℝ := 2 * k₂ ^ 2 * k₃ ^ 2
    let B₁₂ : ℝ := 2 * (w₁ * w₂ - k₁ * k₂ + (2 / 3 : ℝ) * k₁ * k₂ * (k₁ ^ 2 + k₂ ^ 2))
    let B₁₃ : ℝ := 2 * (w₁ * w₃ - k₁ * k₃ + (2 / 3 : ℝ) * k₁ * k₃ * (k₁ ^ 2 + k₃ ^ 2))
    let B₂₃ : ℝ := 2 * (w₂ * w₃ - k₂ * k₃ + (2 / 3 : ℝ) * k₂ * k₃ * (k₂ ^ 2 + k₃ ^ 2))
    4 * (B₁₂ * A₁₃ * A₂₃ * (B₁₂ + 4 * k₁ * k₂ * k₃ ^ 2) +
      A₁₂ * B₁₃ * A₂₃ * (B₁₃ + 4 * k₁ * k₂ ^ 2 * k₃) +
      A₁₂ * A₁₃ * B₂₃ * (B₂₃ + 4 * k₁ ^ 2 * k₂ * k₃) -
      B₁₂ * B₁₃ * A₂₃ * (B₂₃ + 4 * k₁ ^ 2 * k₂ * k₃) -
      B₁₂ * A₁₃ * B₂₃ * (B₁₃ + 4 * k₁ * k₂ ^ 2 * k₃) -
      A₁₂ * B₁₃ * B₂₃ * (B₁₂ + 4 * k₁ * k₂ * k₃ ^ 2) +
      (A₁₂ + A₁₃ + A₂₃) * (B₁₂ * B₁₃ * B₂₃ - A₁₂ * A₁₃ * A₂₃)) = 0 := by
  intro A₁₂ A₁₃ A₂₃ B₁₂ B₁₃ B₂₃
  rw [isBoussinesqSolitonParam_def] at h₁ h₂ h₃
  have h1' : w₁ ^ 2 = k₁ ^ 2 - (1 / 3 : ℝ) * k₁ ^ 4 := by linarith
  have h2' : w₂ ^ 2 = k₂ ^ 2 - (1 / 3 : ℝ) * k₂ ^ 4 := by linarith
  have h3' : w₃ ^ 2 = k₃ ^ 2 - (1 / 3 : ℝ) * k₃ ^ 4 := by linarith
  have hB12 : B₁₂ = 2 * w₁ * w₂ - 2 * (k₁ * k₂ * (1 - (2 / 3 : ℝ) * (k₁ ^ 2 + k₂ ^ 2))) := by
    dsimp only [B₁₂]; ring
  have hB13 : B₁₃ = 2 * w₁ * w₃ - 2 * (k₁ * k₃ * (1 - (2 / 3 : ℝ) * (k₁ ^ 2 + k₃ ^ 2))) := by
    dsimp only [B₁₃]; ring
  have hB23 : B₂₃ = 2 * w₂ * w₃ - 2 * (k₂ * k₃ * (1 - (2 / 3 : ℝ) * (k₂ ^ 2 + k₃ ^ 2))) := by
    dsimp only [B₂₃]; ring
  rw [hB12, hB13, hB23, threeSoliton_w_poly_step, h1', h2', h3']
  dsimp only [A₁₂, A₁₃, A₂₃]
  ring

private lemma threeSoliton_hirota_cubic_identity {k₁ w₁ k₂ w₂ k₃ w₃ : ℝ}
    (h₁ : IsBoussinesqSolitonParam k₁ w₁) (h₂ : IsBoussinesqSolitonParam k₂ w₂)
    (h₃ : IsBoussinesqSolitonParam k₃ w₃) :
    -(boussinesqDispersionPoly (k₁ - k₂) (w₁ - w₂) *
        boussinesqDispersionPoly (k₁ - k₃) (w₁ - w₃) *
        boussinesqDispersionPoly (k₂ - k₃) (w₂ - w₃) *
        boussinesqDispersionPoly (k₁ + k₂ + k₃) (w₁ + w₂ + w₃)) -
    (boussinesqDispersionPoly (k₁ + k₂) (w₁ + w₂) *
        boussinesqDispersionPoly (k₁ + k₃) (w₁ + w₃) *
        boussinesqDispersionPoly (k₂ - k₃) (w₂ - w₃) *
        boussinesqDispersionPoly (k₁ - k₂ - k₃) (w₁ - w₂ - w₃)) -
    (boussinesqDispersionPoly (k₁ + k₂) (w₁ + w₂) *
        boussinesqDispersionPoly (k₁ - k₃) (w₁ - w₃) *
        boussinesqDispersionPoly (k₂ + k₃) (w₂ + w₃) *
        boussinesqDispersionPoly (-k₁ + k₂ - k₃) (-w₁ + w₂ - w₃)) -
    (boussinesqDispersionPoly (k₁ - k₂) (w₁ - w₂) *
        boussinesqDispersionPoly (k₁ + k₃) (w₁ + w₃) *
        boussinesqDispersionPoly (k₂ + k₃) (w₂ + w₃) *
        boussinesqDispersionPoly (-k₁ - k₂ + k₃) (-w₁ - w₂ + w₃)) = 0 := by
  have hp_ppp : boussinesqDispersionPoly (k₁ + k₂ + k₃) (w₁ + w₂ + w₃) =
      boussinesqDispersionPoly (1 * k₁ + 1 * k₂ + 1 * k₃) (1 * w₁ + 1 * w₂ + 1 * w₃) := by
    congr 1 <;> ring
  have hp_pmm : boussinesqDispersionPoly (k₁ - k₂ - k₃) (w₁ - w₂ - w₃) =
      boussinesqDispersionPoly (1 * k₁ + (-1) * k₂ + (-1) * k₃)
        (1 * w₁ + (-1) * w₂ + (-1) * w₃) := by
    congr 1 <;> ring
  have hp_mpm : boussinesqDispersionPoly (-k₁ + k₂ - k₃) (-w₁ + w₂ - w₃) =
      boussinesqDispersionPoly ((-1) * k₁ + 1 * k₂ + (-1) * k₃)
        ((-1) * w₁ + 1 * w₂ + (-1) * w₃) := by
    congr 1 <;> ring
  have hp_mmp : boussinesqDispersionPoly (-k₁ - k₂ + k₃) (-w₁ - w₂ + w₃) =
      boussinesqDispersionPoly ((-1) * k₁ + (-1) * k₂ + 1 * k₃)
        ((-1) * w₁ + (-1) * w₂ + 1 * w₃) := by
    congr 1 <;> ring
  rw [hp_ppp, hp_pmm, hp_mpm, hp_mmp,
    dispersionPoly_add_pair h₁ h₂, dispersionPoly_add_pair h₁ h₃, dispersionPoly_add_pair h₂ h₃,
    dispersionPoly_sub_pair h₁ h₂, dispersionPoly_sub_pair h₁ h₃, dispersionPoly_sub_pair h₂ h₃,
    dispersionPoly_signed_triple h₁ h₂ h₃ (by norm_num) (by norm_num) (by norm_num),
    dispersionPoly_signed_triple h₁ h₂ h₃ (by norm_num) (by norm_num) (by norm_num),
    dispersionPoly_signed_triple h₁ h₂ h₃ (by norm_num) (by norm_num) (by norm_num),
    dispersionPoly_signed_triple h₁ h₂ h₃ (by norm_num) (by norm_num) (by norm_num),
    threeSoliton_algebraic_fold]
  exact threeSoliton_cubic_B_vanish h₁ h₂ h₃

/-- `threeSolitonTau` solves the Good Boussinesq Hirota bilinear equation (`Eq. (3.6)`) under
the single-soliton dispersion relations and positive pairwise interaction ratios. -/
theorem threeSolitonTau_solves_bilinear (k₁ w₁ η₁₀ k₂ w₂ η₂₀ k₃ w₃ η₃₀ : ℝ)
    (h₁ : IsBoussinesqSolitonParam k₁ w₁) (h₂ : IsBoussinesqSolitonParam k₂ w₂)
    (h₃ : IsBoussinesqSolitonParam k₃ w₃)
    (h₁₂ : 0 < solitonInteractionRatio k₁ w₁ k₂ w₂)
    (h₁₃ : 0 < solitonInteractionRatio k₁ w₁ k₃ w₃)
    (h₂₃ : 0 < solitonInteractionRatio k₂ w₂ k₃ w₃)
    (p : ℝ × ℝ) :
    bilinearBoussinesqOp
      (threeSolitonTau k₁ w₁ η₁₀ k₂ w₂ η₂₀ k₃ w₃ η₃₀)
      (threeSolitonTau k₁ w₁ η₁₀ k₂ w₂ η₂₀ k₃ w₃ η₃₀) p = 0 := by
  have hp1 : boussinesqDispersionPoly k₁ w₁ = 0 :=
    (isBoussinesqSolitonParam_iff_dispersionPoly_eq_zero k₁ w₁).mp h₁
  have hp2 : boussinesqDispersionPoly k₂ w₂ = 0 :=
    (isBoussinesqSolitonParam_iff_dispersionPoly_eq_zero k₂ w₂).mp h₂
  have hp3 : boussinesqDispersionPoly k₃ w₃ = 0 :=
    (isBoussinesqSolitonParam_iff_dispersionPoly_eq_zero k₃ w₃).mp h₃
  have hlin12 := interactionRatio_linear_identity h₁₂
  have hlin13 := interactionRatio_linear_identity h₁₃
  have hlin23 := interactionRatio_linear_identity h₂₃
  have hd12 : boussinesqDispersionPoly (k₁ + k₂) (w₁ + w₂) ≠ 0 := by
    intro h0; rw [solitonInteractionRatio_eq_neg_div_dispersionPoly, h0, div_zero, neg_zero] at h₁₂
    exact lt_irrefl 0 h₁₂
  have hd13 : boussinesqDispersionPoly (k₁ + k₃) (w₁ + w₃) ≠ 0 := by
    intro h0; rw [solitonInteractionRatio_eq_neg_div_dispersionPoly, h0, div_zero, neg_zero] at h₁₃
    exact lt_irrefl 0 h₁₃
  have hd23 : boussinesqDispersionPoly (k₂ + k₃) (w₂ + w₃) ≠ 0 := by
    intro h0; rw [solitonInteractionRatio_eq_neg_div_dispersionPoly, h0, div_zero, neg_zero] at h₂₃
    exact lt_irrefl 0 h₂₃
  have hcub := threeSoliton_hirota_cubic_identity h₁ h₂ h₃
  set a₁₂ : ℝ := solitonInteractionRatio k₁ w₁ k₂ w₂
  set a₁₃ : ℝ := solitonInteractionRatio k₁ w₁ k₃ w₃
  set a₂₃ : ℝ := solitonInteractionRatio k₂ w₂ k₃ w₃
  have hcubic_rat :
      a₁₂ * a₁₃ * a₂₃ * boussinesqDispersionPoly (k₁ + k₂ + k₃) (w₁ + w₂ + w₃) +
      a₂₃ * boussinesqDispersionPoly (k₁ - k₂ - k₃) (w₁ - w₂ - w₃) +
      a₁₃ * boussinesqDispersionPoly (-k₁ + k₂ - k₃) (-w₁ + w₂ - w₃) +
      a₁₂ * boussinesqDispersionPoly (-k₁ - k₂ + k₃) (-w₁ - w₂ + w₃) = 0 := by
    dsimp only [a₁₂, a₁₃, a₂₃]
    rw [solitonInteractionRatio_eq_neg_div_dispersionPoly k₁ w₁ k₂ w₂,
      solitonInteractionRatio_eq_neg_div_dispersionPoly k₁ w₁ k₃ w₃,
      solitonInteractionRatio_eq_neg_div_dispersionPoly k₂ w₂ k₃ w₃]
    field_simp
    linarith
  have htau : threeSolitonTau k₁ w₁ η₁₀ k₂ w₂ η₂₀ k₃ w₃ η₃₀ =
      fun q ↦ ∑ b ∈ (Finset.univ : Finset (Bool × Bool × Bool)),
        ((if b.1 ∧ b.2.1 then a₁₂ else 1) * (if b.1 ∧ b.2.2 then a₁₃ else 1) *
          (if b.2.1 ∧ b.2.2 then a₂₃ else 1)) *
          Real.exp (solitonPhase
            (cond b.1 k₁ 0 + cond b.2.1 k₂ 0 + cond b.2.2 k₃ 0)
            (cond b.1 w₁ 0 + cond b.2.1 w₂ 0 + cond b.2.2 w₃ 0)
            (cond b.1 η₁₀ 0 + cond b.2.1 η₂₀ 0 + cond b.2.2 η₃₀ 0) q) := by
    ext q
    rw [threeSolitonTau_def, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.cond_true, Bool.cond_false,
      solitonPhase_def, zero_add, add_zero]
    rw [show k₁ * q.1 + w₁ * q.2 + η₁₀ + (k₂ * q.1 + w₂ * q.2 + η₂₀) +
        solitonPhaseShift k₁ w₁ k₂ w₂ =
      solitonPhaseShift k₁ w₁ k₂ w₂ +
        ((k₁ + k₂) * q.1 + (w₁ + w₂) * q.2 + (η₁₀ + η₂₀)) by ring,
      show k₁ * q.1 + w₁ * q.2 + η₁₀ + (k₃ * q.1 + w₃ * q.2 + η₃₀) +
        solitonPhaseShift k₁ w₁ k₃ w₃ =
      solitonPhaseShift k₁ w₁ k₃ w₃ +
        ((k₁ + k₃) * q.1 + (w₁ + w₃) * q.2 + (η₁₀ + η₃₀)) by ring,
      show k₂ * q.1 + w₂ * q.2 + η₂₀ + (k₃ * q.1 + w₃ * q.2 + η₃₀) +
        solitonPhaseShift k₂ w₂ k₃ w₃ =
      solitonPhaseShift k₂ w₂ k₃ w₃ +
        ((k₂ + k₃) * q.1 + (w₂ + w₃) * q.2 + (η₂₀ + η₃₀)) by ring,
      show k₁ * q.1 + w₁ * q.2 + η₁₀ + (k₂ * q.1 + w₂ * q.2 + η₂₀) +
        (k₃ * q.1 + w₃ * q.2 + η₃₀) + solitonPhaseShift k₁ w₁ k₂ w₂ +
        solitonPhaseShift k₁ w₁ k₃ w₃ + solitonPhaseShift k₂ w₂ k₃ w₃ =
      (solitonPhaseShift k₁ w₁ k₂ w₂ +
        (solitonPhaseShift k₁ w₁ k₃ w₃ + solitonPhaseShift k₂ w₂ k₃ w₃)) +
        ((k₁ + k₂ + k₃) * q.1 + (w₁ + w₂ + w₃) * q.2 + (η₁₀ + η₂₀ + η₃₀)) by ring,
      Real.exp_add (solitonPhaseShift k₁ w₁ k₂ w₂ +
        (solitonPhaseShift k₁ w₁ k₃ w₃ + solitonPhaseShift k₂ w₂ k₃ w₃)),
      Real.exp_add (solitonPhaseShift k₁ w₁ k₂ w₂),
      Real.exp_add (solitonPhaseShift k₁ w₁ k₂ w₂),
      Real.exp_add (solitonPhaseShift k₁ w₁ k₃ w₃),
      Real.exp_add (solitonPhaseShift k₁ w₁ k₃ w₃),
      Real.exp_add (solitonPhaseShift k₂ w₂ k₃ w₃),
      exp_solitonPhaseShift h₁₂, exp_solitonPhaseShift h₁₃, exp_solitonPhaseShift h₂₃]
    simp only [Bool.false_eq_true, and_self, false_and, and_false,
      ↓reduceIte, one_mul, mul_one, zero_mul, add_zero, Real.exp_zero]
    dsimp only [a₁₂, a₁₃, a₂₃]
    ring
  rw [htau, bilinearBoussinesqOp_sum, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.cond_true, Bool.cond_false,
    add_zero, zero_add, sub_zero, zero_sub, sub_self, dispersionPoly_zero]
  have h1_sym : boussinesqDispersionPoly (k₂ - k₁) (w₂ - w₁) =
      boussinesqDispersionPoly (k₁ - k₂) (w₁ - w₂) := by
    rw [← dispersionPoly_neg]; congr 1 <;> ring
  have h2_sym : boussinesqDispersionPoly (k₃ - k₁) (w₃ - w₁) =
      boussinesqDispersionPoly (k₁ - k₃) (w₁ - w₃) := by
    rw [← dispersionPoly_neg]; congr 1 <;> ring
  have h3_sym : boussinesqDispersionPoly (k₃ - k₂) (w₃ - w₂) =
      boussinesqDispersionPoly (k₂ - k₃) (w₂ - w₃) := by
    rw [← dispersionPoly_neg]; congr 1 <;> ring
  have hc1_sym : boussinesqDispersionPoly (k₂ + k₃ - k₁) (w₂ + w₃ - w₁) =
      boussinesqDispersionPoly (k₁ - k₂ - k₃) (w₁ - w₂ - w₃) := by
    rw [← dispersionPoly_neg]; congr 1 <;> ring
  have hc2_sym : boussinesqDispersionPoly (k₁ + k₃ - k₂) (w₁ + w₃ - w₂) =
      boussinesqDispersionPoly (-k₁ + k₂ - k₃) (-w₁ + w₂ - w₃) := by
    rw [← dispersionPoly_neg]; congr 1 <;> ring
  have hc3_sym : boussinesqDispersionPoly (k₁ + k₂ - k₃) (w₁ + w₂ - w₃) =
      boussinesqDispersionPoly (-k₁ - k₂ + k₃) (-w₁ - w₂ + w₃) := by
    rw [← dispersionPoly_neg]; congr 1 <;> ring
  have hn13 : boussinesqDispersionPoly (-k₁ - k₃) (-w₁ - w₃) =
      boussinesqDispersionPoly (k₁ + k₃) (w₁ + w₃) := by
    rw [← dispersionPoly_neg]; congr 1 <;> ring
  have hn23 : boussinesqDispersionPoly (-k₂ - k₃) (-w₂ - w₃) =
      boussinesqDispersionPoly (k₂ + k₃) (w₂ + w₃) := by
    rw [← dispersionPoly_neg]; congr 1 <;> ring
  have hp_23_12 : boussinesqDispersionPoly (k₂ + k₃ - k₁ - k₂) (w₂ + w₃ - w₁ - w₂) =
      boussinesqDispersionPoly (k₁ - k₃) (w₁ - w₃) := by
    rw [← dispersionPoly_neg]; congr 1 <;> ring
  have hp_3_12 : boussinesqDispersionPoly (k₃ - k₁ - k₂) (w₃ - w₁ - w₂) =
      boussinesqDispersionPoly (-k₁ - k₂ + k₃) (-w₁ - w₂ + w₃) := by
    congr 1 <;> ring
  have hp_13_23 : boussinesqDispersionPoly (k₁ + k₃ - k₂ - k₃) (w₁ + w₃ - w₂ - w₃) =
      boussinesqDispersionPoly (k₁ - k₂) (w₁ - w₂) := by
    congr 1 <;> ring
  have hp_23_13 : boussinesqDispersionPoly (k₂ + k₃ - k₁ - k₃) (w₂ + w₃ - w₁ - w₃) =
      boussinesqDispersionPoly (k₁ - k₂) (w₁ - w₂) := by
    rw [← dispersionPoly_neg]; congr 1 <;> ring
  have hp_2_13 : boussinesqDispersionPoly (k₂ - k₁ - k₃) (w₂ - w₁ - w₃) =
      boussinesqDispersionPoly (-k₁ + k₂ - k₃) (-w₁ + w₂ - w₃) := by
    congr 1 <;> ring
  have hs1 : ∀ a b : ℝ, a - (a + b) = -b := fun a b ↦ by ring
  have hs2 : ∀ a b : ℝ, b - (a + b) = -a := fun a b ↦ by ring
  have hs3 : ∀ a b : ℝ, a + b - a = b := fun a b ↦ by ring
  have hs4 : ∀ a b : ℝ, a + b - b = a := fun a b ↦ by ring
  have hs6 : ∀ a b c : ℝ, a + c - (a + b + c) = -b := fun a b c ↦ by ring
  have hs7 : ∀ a b c : ℝ, b + c - (a + b + c) = -a := fun a b c ↦ by ring
  have hs9 : ∀ a b c : ℝ, a + b + c - (a + c) = b := fun a b c ↦ by ring
  have hs10 : ∀ a b c : ℝ, a + b + c - (b + c) = a := fun a b c ↦ by ring
  have hp_1 : ∀ a b c : ℝ, a - (b + c) = a - b - c := fun a b c ↦ by ring
  have hp_13 : ∀ a b c : ℝ, a + b + c - a = b + c := fun a b c ↦ by ring
  have hp_14 : ∀ a b c : ℝ, a + b + c - b = a + c := fun a b c ↦ by ring
  simp only [h1_sym, h2_sym, h3_sym, hc1_sym, hc2_sym, hc3_sym,
    hn13, hn23, hp_23_12, hp_3_12, hp_13_23, hp_23_13, hp_2_13,
    hs1, hs2, hs3, hs4, hs6, hs7, hs9, hs10, hp_1, hp_13, hp_14,
    dispersionPoly_neg, hp1, hp2, hp3, solitonPhase_def, zero_mul, zero_add, add_mul,
    Real.exp_add, Real.exp_zero, Bool.false_eq_true, and_self, false_and, and_false,
    ↓reduceIte, one_mul, mul_one]
  set E₁ : ℝ := Real.exp (k₁ * p.1) * Real.exp (w₁ * p.2) * Real.exp η₁₀
  set E₂ : ℝ := Real.exp (k₂ * p.1) * Real.exp (w₂ * p.2) * Real.exp η₂₀
  set E₃ : ℝ := Real.exp (k₃ * p.1) * Real.exp (w₃ * p.2) * Real.exp η₃₀
  linear_combination
    2 * E₁ * E₂ * (1 + a₁₃ * a₂₃ * E₃ ^ 2) * hlin12 +
    2 * E₁ * E₃ * (1 + a₁₂ * a₂₃ * E₂ ^ 2) * hlin13 +
    2 * E₂ * E₃ * (1 + a₁₂ * a₁₃ * E₁ ^ 2) * hlin23 +
    2 * E₁ * E₂ * E₃ * hcubic_rat

/-- `threeSolitonSolution` is a smooth global solution of the Good Boussinesq equation
(`Eq. (1.1)`) whenever all three modes satisfy the dispersion relation and the three pairwise
interaction ratios are strictly positive. -/
theorem threeSolitonSolution_isGoodBoussinesq (k₁ w₁ η₁₀ k₂ w₂ η₂₀ k₃ w₃ η₃₀ : ℝ)
    (h₁ : IsBoussinesqSolitonParam k₁ w₁) (h₂ : IsBoussinesqSolitonParam k₂ w₂)
    (h₃ : IsBoussinesqSolitonParam k₃ w₃)
    (h₁₂ : 0 < solitonInteractionRatio k₁ w₁ k₂ w₂)
    (h₁₃ : 0 < solitonInteractionRatio k₁ w₁ k₃ w₃)
    (h₂₃ : 0 < solitonInteractionRatio k₂ w₂ k₃ w₃) :
    IsGoodBoussinesqSolution (threeSolitonSolution k₁ w₁ η₁₀ k₂ w₂ η₂₀ k₃ w₃ η₃₀) := by
  rw [show threeSolitonSolution k₁ w₁ η₁₀ k₂ w₂ η₂₀ k₃ w₃ η₃₀ = _ from
    funext (threeSolitonSolution_def k₁ w₁ η₁₀ k₂ w₂ η₂₀ k₃ w₃ η₃₀)]
  exact isGoodBoussinesqSolution_of_bilinear
    (contDiff_threeSolitonTau k₁ w₁ η₁₀ k₂ w₂ η₂₀ k₃ w₃ η₃₀)
    (threeSolitonTau_pos k₁ w₁ η₁₀ k₂ w₂ η₂₀ k₃ w₃ η₃₀)
    (threeSolitonTau_solves_bilinear k₁ w₁ η₁₀ k₂ w₂ η₂₀ k₃ w₃ η₃₀ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃)

end ThreeSoliton

/-! ### 7. Section 3.2 Erratum Counterexample (`Eqs. (3.7), (3.10)`) -/

section ErratumCounterexample

private lemma deriv_exp_two_mul (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (2 * t)) (2 * Real.exp (2 * x)) x := by
  have h2t : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
    simpa using (hasDerivAt_id x).const_mul 2
  have hcomp : HasDerivAt (fun t : ℝ ↦ Real.exp (2 * t)) (Real.exp (2 * x) * 2) x :=
    (Real.hasDerivAt_exp (2 * x)).comp x h2t
  convert hcomp using 1
  ring

private lemma deriv2_counterexample_slice_at_zero :
    deriv^[2] (fun x : ℝ ↦
      ((32 / 3 : ℝ) * Real.exp (2 * x)) /
        (1 + 2 * Real.exp x + 2 * Real.exp (2 * x)) ^ 2) 0 = -(256 / 625 : ℝ) := by
  let D : ℝ → ℝ := fun x ↦ 1 + 2 * Real.exp x + 2 * Real.exp (2 * x)
  have hD_pos : ∀ x : ℝ, 0 < D x := fun x ↦ by dsimp only [D]; positivity
  have hD_deriv : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ ↦ 1 + 2 * Real.exp t + 2 * Real.exp (2 * t))
        (2 * Real.exp x + 4 * Real.exp (2 * x)) x := fun x ↦ by
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * Real.exp (2 * t)) (4 * Real.exp (2 * x)) x := by
      convert (deriv_exp_two_mul x).const_mul 2 using 1; ring
    convert ((hasDerivAt_const x (1 : ℝ)).add ((Real.hasDerivAt_exp x).const_mul 2)).add h2 using 1
    ring
  have hN_deriv : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ ↦ (32 / 3 : ℝ) * Real.exp (2 * t))
        ((64 / 3 : ℝ) * Real.exp (2 * x)) x := fun x ↦ by
    convert (deriv_exp_two_mul x).const_mul (32 / 3 : ℝ) using 1; ring
  let G : ℝ → ℝ := fun x ↦
    ((32 / 3 : ℝ) * Real.exp (2 * x)) / (1 + 2 * Real.exp x + 2 * Real.exp (2 * x)) ^ 2
  let G' : ℝ → ℝ := fun x ↦
    ((64 / 3 : ℝ) * Real.exp (2 * x) * (1 - 2 * Real.exp (2 * x))) /
      (1 + 2 * Real.exp x + 2 * Real.exp (2 * x)) ^ 3
  have hG_deriv : ∀ x : ℝ, HasDerivAt G (G' x) x := fun x ↦ by
    have hD2 : HasDerivAt (fun t : ℝ ↦ (1 + 2 * Real.exp t + 2 * Real.exp (2 * t)) ^ 2)
        ((2 * Real.exp x + 4 * Real.exp (2 * x)) * D x +
          D x * (2 * Real.exp x + 4 * Real.exp (2 * x))) x := by
      convert (hD_deriv x).mul (hD_deriv x) using 1
      ext t; dsimp only [Pi.mul_apply]; ring
    convert (hN_deriv x).div hD2 (pow_ne_zero 2 (hD_pos x).ne') using 1
    dsimp only [G', D]
    have hDne : 1 + 2 * Real.exp x + 2 * Real.exp (2 * x) ≠ 0 := (hD_pos x).ne'
    field_simp; ring
  have hM_deriv :
      HasDerivAt (fun t : ℝ ↦ (64 / 3 : ℝ) * Real.exp (2 * t) * (1 - 2 * Real.exp (2 * t)))
        ((128 / 3 : ℝ) * Real.exp (2 * 0) * (1 - 4 * Real.exp (2 * 0))) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (64 / 3 : ℝ) * Real.exp (2 * t))
        ((64 / 3 : ℝ) * (2 * Real.exp (2 * 0))) 0 :=
      (deriv_exp_two_mul 0).const_mul (64 / 3 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ 1 - 2 * Real.exp (2 * t))
        (0 - 2 * (2 * Real.exp (2 * 0))) 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((deriv_exp_two_mul 0).const_mul 2)
    convert h1.mul h2 using 1; ring
  have hD2_0 : HasDerivAt (fun t : ℝ ↦ (1 + 2 * Real.exp t + 2 * Real.exp (2 * t)) ^ 2)
      ((2 * Real.exp 0 + 4 * Real.exp (2 * 0)) * D 0 +
        D 0 * (2 * Real.exp 0 + 4 * Real.exp (2 * 0))) 0 := by
    convert (hD_deriv 0).mul (hD_deriv 0) using 1
    ext t; dsimp only [Pi.mul_apply]; ring
  have hD3_deriv : HasDerivAt (fun t : ℝ ↦ (1 + 2 * Real.exp t + 2 * Real.exp (2 * t)) ^ 3)
      (((2 * Real.exp 0 + 4 * Real.exp (2 * 0)) * D 0 +
        D 0 * (2 * Real.exp 0 + 4 * Real.exp (2 * 0))) * D 0 +
        D 0 ^ 2 * (2 * Real.exp 0 + 4 * Real.exp (2 * 0))) 0 := by
    rw [show (fun t : ℝ ↦ (1 + 2 * Real.exp t + 2 * Real.exp (2 * t)) ^ 3) =
      fun t : ℝ ↦ (1 + 2 * Real.exp t + 2 * Real.exp (2 * t)) ^ 2 *
        (1 + 2 * Real.exp t + 2 * Real.exp (2 * t)) by ext t; ring]
    exact hD2_0.mul (hD_deriv 0)
  have hG'_deriv0 : HasDerivAt G'
      ((((128 / 3 : ℝ) * Real.exp (2 * 0) * (1 - 4 * Real.exp (2 * 0))) * D 0 ^ 3 -
          ((64 / 3 : ℝ) * Real.exp (2 * 0) * (1 - 2 * Real.exp (2 * 0))) *
            (((2 * Real.exp 0 + 4 * Real.exp (2 * 0)) * D 0 +
              D 0 * (2 * Real.exp 0 + 4 * Real.exp (2 * 0))) * D 0 +
              D 0 ^ 2 * (2 * Real.exp 0 + 4 * Real.exp (2 * 0)))) /
        (D 0 ^ 3) ^ 2) 0 :=
    hM_deriv.div hD3_deriv (pow_ne_zero 3 (hD_pos 0).ne')
  change deriv^[2] G 0 = -(256 / 625 : ℝ)
  rw [Function.iterate_succ_apply', Function.iterate_one,
    show deriv G = G' from funext fun x ↦ (hG_deriv x).deriv, hG'_deriv0.deriv]
  dsimp only [D]; norm_num

/-- Erratum counterexample to the absolute-value phase shift `A_{ij} = log |...|` in Section 3.2
(`Eqs. (3.7), (3.10)`): for `k = ![1, 1]`, `w = ![√(2 / 3), -√(2 / 3)]`, and `η₀ = ![0, 0]`,
both modes satisfy the dispersion relation and `nSolitonTauAbs 2 k w η₀` is smooth and strictly
positive everywhere, but the interaction ratio is `-2 < 0` and `nSolitonTauAbs` /
`nSolitonSolutionAbs` fail to solve the Hirota bilinear equation and the Good Boussinesq PDE. -/
theorem erratum_twoSoliton_abs_phaseShift_counterexample :
    let k : Fin 2 → ℝ := ![1, 1]
    let w : Fin 2 → ℝ := ![Real.sqrt (2 / 3), -Real.sqrt (2 / 3)]
    let η₀ : Fin 2 → ℝ := ![0, 0]
    (∀ i : Fin 2, IsBoussinesqSolitonParam (k i) (w i)) ∧
    solitonInteractionRatio (k 0) (w 0) (k 1) (w 1) = -2 ∧
    ContDiff ℝ ∞ (nSolitonTauAbs 2 k w η₀) ∧
    (∀ p : ℝ × ℝ, 0 < nSolitonTauAbs 2 k w η₀ p) ∧
    bilinearBoussinesqOp (nSolitonTauAbs 2 k w η₀) (nSolitonTauAbs 2 k w η₀) (0, 0) ≠ 0 ∧
    ¬ IsGoodBoussinesqSolution (nSolitonSolutionAbs 2 k w η₀) := by
  intro k w η₀
  set w₀ : ℝ := Real.sqrt (2 / 3)
  have hw₀2 : w₀ ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hdisp : ∀ i : Fin 2, IsBoussinesqSolitonParam (k i) (w i) := by
    intro i; fin_cases i
    · change IsBoussinesqSolitonParam ((![1, 1] : Fin 2 → ℝ) 0) ((![w₀, -w₀] : Fin 2 → ℝ) 0)
      simp only [Matrix.cons_val_zero, isBoussinesqSolitonParam_def]; linarith
    · change IsBoussinesqSolitonParam ((![1, 1] : Fin 2 → ℝ) 1) ((![w₀, -w₀] : Fin 2 → ℝ) 1)
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, isBoussinesqSolitonParam_def]
      linarith [show (-w₀) ^ 2 = w₀ ^ 2 by ring]
  have hratio : solitonInteractionRatio (k 0) (w 0) (k 1) (w 1) = -2 := by
    simp only [k, w, Matrix.cons_val_zero, Matrix.cons_val_one, solitonInteractionRatio_def]
    have hnum : (w₀ - -w₀) ^ 2 - (1 - 1 : ℝ) ^ 2 + (1 / 3 : ℝ) * (1 - 1 : ℝ) ^ 4 = 8 / 3 := by
      linarith [show (w₀ - -w₀) ^ 2 = 4 * w₀ ^ 2 by ring]
    have hden : (w₀ + -w₀) ^ 2 - (1 + 1 : ℝ) ^ 2 + (1 / 3 : ℝ) * (1 + 1 : ℝ) ^ 4 = 4 / 3 := by
      ring
    rw [hnum, hden]; norm_num
  have hcd : ContDiff ℝ ∞ (nSolitonTauAbs 2 k w η₀) := contDiff_nSolitonTauAbs 2 k w η₀
  have hpos : ∀ p : ℝ × ℝ, 0 < nSolitonTauAbs 2 k w η₀ p := nSolitonTauAbs_pos 2 k w η₀
  have hexp_abs : Real.exp (solitonPhaseShiftAbs 1 w₀ 1 (-w₀)) = 2 := by
    rw [solitonPhaseShiftAbs_def]
    have hr : solitonInteractionRatio 1 w₀ 1 (-w₀) = -2 := hratio
    rw [hr, show |(-2 : ℝ)| = 2 by norm_num, Real.exp_log (by norm_num)]
  have htau_formula : ∀ p : ℝ × ℝ,
      nSolitonTauAbs 2 k w η₀ p =
        1 + Real.exp (p.1 + w₀ * p.2) + Real.exp (p.1 - w₀ * p.2) + 2 * Real.exp (2 * p.1) := by
    intro p
    rw [nSolitonTauAbs_def,
      ← Fintype.sum_equiv fin2BoolEquiv.symm _ _ (fun _ ↦ rfl),
      Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
    simp only [fin2BoolEquiv_symm_zero, fin2BoolEquiv_symm_one, Fin.sum_univ_two, k, w, η₀, w₀,
      Matrix.cons_val_zero, Matrix.cons_val_one, Bool.false_eq_true, ↓reduceIte,
      Fin.isValue, lt_self_iff_false, false_and, and_false, zero_lt_one, true_and,
      not_lt_of_gt, solitonPhase_def, add_zero, zero_add, one_mul, Real.exp_zero]
    rw [show p.1 + w₀ * p.2 + (p.1 + -w₀ * p.2) + solitonPhaseShiftAbs 1 w₀ 1 (-w₀) =
      solitonPhaseShiftAbs 1 w₀ 1 (-w₀) + 2 * p.1 by ring,
      Real.exp_add (solitonPhaseShiftAbs 1 w₀ 1 (-w₀)), hexp_abs]
    ring
  have hbil_all : ∀ p : ℝ × ℝ,
      bilinearBoussinesqOp (nSolitonTauAbs 2 k w η₀) (nSolitonTauAbs 2 k w η₀) p =
        (32 / 3 : ℝ) * Real.exp (2 * p.1) := by
    intro p
    have htau_sum : nSolitonTauAbs 2 k w η₀ =
        fun q ↦ ∑ b ∈ (Finset.univ : Finset (Bool × Bool)),
          (if b.1 ∧ b.2 then (2 : ℝ) else 1) *
            Real.exp (solitonPhase (cond b.1 1 0 + cond b.2 1 0)
              (cond b.1 w₀ 0 + cond b.2 (-w₀) 0) 0 q) := by
      ext q
      rw [htau_formula q, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool,
        Fintype.sum_bool]
      simp only [Bool.cond_true, Bool.cond_false, solitonPhase_def, zero_add, add_zero, one_mul]
      rw [show (1 + 1 : ℝ) * q.1 = 2 * q.1 by ring,
        show (w₀ + -w₀) * q.2 = 0 by ring, add_zero]
      simp only [Bool.false_eq_true, and_self, false_and, and_false, ↓reduceIte, one_mul,
        zero_mul, add_zero, Real.exp_zero]
      ring
    have hp1 : boussinesqDispersionPoly 1 w₀ = 0 := by
      rw [boussinesqDispersionPoly_def]; linarith
    have hp2 : boussinesqDispersionPoly 1 (-w₀) = 0 := by
      rw [boussinesqDispersionPoly_def]; linarith [show (-w₀) ^ 2 = w₀ ^ 2 by ring]
    have hp_m1_w : boussinesqDispersionPoly (-1) w₀ = 0 := by
      rw [boussinesqDispersionPoly_def]; linarith
    have hp_m1_mw : boussinesqDispersionPoly (-1) (-w₀) = 0 := by
      rw [dispersionPoly_neg]; exact hp1
    have hp02 : boussinesqDispersionPoly 0 (2 * w₀) = 8 / 3 := by
      rw [boussinesqDispersionPoly_def]; linarith [show (2 * w₀) ^ 2 = 4 * w₀ ^ 2 by ring]
    have hp0_m2 : boussinesqDispersionPoly 0 (-(2 * w₀)) = 8 / 3 := by
      rw [boussinesqDispersionPoly_def]; linarith [show (-(2 * w₀)) ^ 2 = 4 * w₀ ^ 2 by ring]
    have hp20 : boussinesqDispersionPoly 2 0 = 4 / 3 := by
      rw [boussinesqDispersionPoly_def]; norm_num
    have hp_m20 : boussinesqDispersionPoly (-2) 0 = 4 / 3 := by
      rw [boussinesqDispersionPoly_def]; norm_num
    rw [htau_sum, bilinearBoussinesqOp_sum, Fintype.sum_prod_type, Fintype.sum_bool,
      Fintype.sum_bool]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.cond_true, Bool.cond_false,
      add_zero, zero_add, sub_zero, sub_self, dispersionPoly_zero]
    rw [show (0 : ℝ) - 1 = -1 by ring, show (0 : ℝ) - w₀ = -w₀ by ring,
      show (0 : ℝ) - -w₀ = w₀ by ring, show (0 : ℝ) - (1 + 1) = -2 by ring,
      show (0 : ℝ) - (w₀ + -w₀) = 0 by ring,
      show (1 : ℝ) - (1 + 1) = -1 by ring, show w₀ - (w₀ + -w₀) = w₀ by ring,
      show -w₀ - (w₀ + -w₀) = -w₀ by ring,
      show (1 + 1 : ℝ) = 2 by ring, show w₀ + -w₀ = 0 by ring,
      show (2 : ℝ) - 1 = 1 by ring, show (0 : ℝ) - w₀ = -w₀ by ring,
      show (0 : ℝ) - -w₀ = w₀ by ring,
      show w₀ - -w₀ = 2 * w₀ by ring, show -w₀ - w₀ = -(2 * w₀) by ring,
      hp1, hp2, hp_m1_w, hp_m1_mw, hp02, hp0_m2, hp20, hp_m20]
    simp only [solitonPhase_def, zero_mul, zero_add, add_zero, Real.exp_add, Real.exp_zero,
      Bool.false_eq_true, and_self, false_and, and_false, ↓reduceIte, one_mul, mul_one]
    have he2 : Real.exp (2 * p.1) = Real.exp p.1 * Real.exp p.1 := by rw [two_mul, Real.exp_add]
    have hw_cancel : Real.exp (w₀ * p.2) * Real.exp (-(w₀ * p.2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hw_cancel2 :
        Real.exp p.1 * Real.exp (w₀ * p.2) * (Real.exp p.1 * Real.exp (-w₀ * p.2)) =
          Real.exp p.1 * Real.exp p.1 := by
      calc
        _ = Real.exp p.1 * Real.exp p.1 * (Real.exp (w₀ * p.2) * Real.exp (-(w₀ * p.2))) := by ring
        _ = Real.exp p.1 * Real.exp p.1 := by rw [hw_cancel, mul_one]
    have hw_cancel3 :
        Real.exp p.1 * Real.exp (-w₀ * p.2) * (Real.exp p.1 * Real.exp (w₀ * p.2)) =
          Real.exp p.1 * Real.exp p.1 := by
      calc
        _ = Real.exp p.1 * Real.exp p.1 * (Real.exp (w₀ * p.2) * Real.exp (-(w₀ * p.2))) := by ring
        _ = Real.exp p.1 * Real.exp p.1 := by rw [hw_cancel, mul_one]
    rw [he2, hw_cancel2, hw_cancel3]
    ring
  have hbil0 :
      bilinearBoussinesqOp (nSolitonTauAbs 2 k w η₀) (nSolitonTauAbs 2 k w η₀) (0, 0) ≠ 0 := by
    rw [hbil_all (0, 0)]; norm_num
  have hnot_sol : ¬ IsGoodBoussinesqSolution (nSolitonSolutionAbs 2 k w η₀) := by
    intro hsol
    have hres0 : goodBoussinesqResidual (nSolitonSolutionAbs 2 k w η₀) (0, 0) = 0 := hsol.2 (0, 0)
    have hlog_cd : ContDiff ℝ ∞ (fun q ↦ Real.log (nSolitonTauAbs 2 k w η₀ q)) :=
      contDiff_log_of_pos hcd hpos
    have hu_eq : nSolitonSolutionAbs 2 k w η₀ =
        fun q ↦ 1 * ∂ₓ^[2] (fun r ↦ 2 * Real.log (nSolitonTauAbs 2 k w η₀ r)) q := by
      ext q; rw [nSolitonSolutionAbs_def, partialX_iterate_const_mul 2 2 hlog_cd]; ring
    have hbridge : potentialBoussinesqParamResidual 1
        (fun r ↦ 2 * Real.log (nSolitonTauAbs 2 k w η₀ r)) =
        fun r ↦ ((32 / 3 : ℝ) * Real.exp (2 * r.1)) /
          (1 + Real.exp (r.1 + w₀ * r.2) + Real.exp (r.1 - w₀ * r.2) +
            2 * Real.exp (2 * r.1)) ^ 2 := by
      ext r
      change potentialBoussinesqResidual (fun q ↦ 2 * Real.log (nSolitonTauAbs 2 k w η₀ q)) r = _
      rw [bilinearBoussinesq_log_bridge hcd hpos r, hbil_all r, htau_formula r, div_eq_inv_mul]
      ring
    rw [hu_eq, goodBoussinesq_of_potential 1 (contDiff_const.mul hlog_cd) (0, 0),
      one_mul, hbridge] at hres0
    have hslice : ∂ₓ^[2] (fun r : ℝ × ℝ ↦ ((32 / 3 : ℝ) * Real.exp (2 * r.1)) /
        (1 + Real.exp (r.1 + w₀ * r.2) + Real.exp (r.1 - w₀ * r.2) +
          2 * Real.exp (2 * r.1)) ^ 2) (0, 0) =
        deriv^[2] (fun x : ℝ ↦ ((32 / 3 : ℝ) * Real.exp (2 * x)) /
          (1 + 2 * Real.exp x + 2 * Real.exp (2 * x)) ^ 2) 0 := by
      have h1 : ∂ₓ (fun r : ℝ × ℝ ↦ ((32 / 3 : ℝ) * Real.exp (2 * r.1)) /
          (1 + Real.exp (r.1 + w₀ * r.2) + Real.exp (r.1 - w₀ * r.2) +
            2 * Real.exp (2 * r.1)) ^ 2) =
          fun r : ℝ × ℝ ↦ deriv (fun x : ℝ ↦ ((32 / 3 : ℝ) * Real.exp (2 * x)) /
            (1 + Real.exp (x + w₀ * r.2) + Real.exp (x - w₀ * r.2) +
              2 * Real.exp (2 * x)) ^ 2) r.1 := by
        ext r; rw [partialX_def]
      rw [Function.iterate_succ_apply', Function.iterate_one, partialX_def, h1,
        Function.iterate_succ_apply', Function.iterate_one,
        ← show (fun x : ℝ ↦ ((32 / 3 : ℝ) * Real.exp (2 * x)) /
          (1 + Real.exp (x + w₀ * 0) + Real.exp (x - w₀ * 0) +
            2 * Real.exp (2 * x)) ^ 2) =
          fun x : ℝ ↦ ((32 / 3 : ℝ) * Real.exp (2 * x)) /
            (1 + 2 * Real.exp x + 2 * Real.exp (2 * x)) ^ 2 by ext x; ring_nf]
    rw [hslice, deriv2_counterexample_slice_at_zero] at hres0
    norm_num at hres0
  exact ⟨hdisp, hratio, hcd, hpos, hbil0, hnot_sol⟩

end ErratumCounterexample

end Papers.arxiv_2305_06853

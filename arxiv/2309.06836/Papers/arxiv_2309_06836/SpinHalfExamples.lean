module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shun Umekawa, Jaeha Lee, Naomichi Hatano,
   "Advantages of the Kirkwood-Dirac distribution among general quasi-probabilities for
   finite-state quantum systems", arXiv:2309.06836 (v1), https://arxiv.org/abs/2309.06836, DOI:
   https://doi.org/10.1093/ptep/ptae005. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06836.BlochSphere

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spin-1/2 Quasi-Probability Examples

This module formalizes the closed-form spin-1/2 hashed operators, explicit quasi-joint-spectral
distribution components, and benchmark quasi-joint-probability distributions of Subsection 3.2
(together with the QJSD matrix entries of Subsection 3.3) of Shun Umekawa, Jaeha Lee, and Naomichi
Hatano, *Advantages of the Kirkwood-Dirac distribution among general quasi-probabilities for
finite-state quantum systems* (`arXiv:2309.06836v1`), under standard Lean axioms.

## Main declarations

- **Closed-form spin-1/2 hashed operators**: `sAlphaHashedOp_spinHalf_xy`,
  `kirkwoodDiracHashedOp2_spinHalf_xy`, `sAlphaHashedOp_half_spinHalf_xy`,
  `margenauHillHashedOp_zero_spinHalf_xy`, `wignerHashedOp2_spinHalf_xy`,
  `wignerHashedOp2_spinHalf_xy_ne_zero`, `wignerHashedOp2_spinHalf_xy_ratio_sq`,
  `bornJordanHashedOp_spinHalf_xy`, `bornJordanHashedOp_spinHalf_xy_zero_left`,
  `bornJordanHashedOp_spinHalf_xy_printed_counterexample`.
- **Spin-1/2 QJSD components and benchmark state distributions**:
  `qjsd_kirkwoodDirac_spinHalf_xy_entries`, `kirkwoodDiracDist2_spinHalf_xy_rhoZPlus`,
  `kirkwoodDiracDist2_spinHalf_xy_rhoZMinus`,
  `kirkwoodDiracDist2_spinHalf_xy_rhoZPlus_ne_rhoZMinus`,
  `qjpd_sAlpha_half_spinHalf_xy_rhoZPlus`, `qjpd_sAlpha_half_spinHalf_xy_rhoZMinus`,
  `qjpd_sAlpha_half_spinHalf_xy_rhoZPlus_eq_rhoZMinus`,
  `not_isStateDistinguishable_sAlpha_half_spinHalf_xy`,
  `kirkwoodDiracDist2_spinHalf_xy_rhoYPlus`, `qjpd_sAlpha_half_spinHalf_xy_rhoYPlus`,
  `sAlpha_half_spinHalf_xy_rhoYPlus_not_subset_possibleValues`,
  `wignerDist2_spinHalf_xy_rhoZPlus_eq_rhoZMinus`,
  `not_isStateDistinguishable_wignerDist2_spinHalf_xy`.

## Source correspondence

Corresponds to `umekawa-lee-hatano.tex` (`arXiv:2309.06836v1`):
- Subsection 3.2 (`\label{Examples}`, lines 391–593).
- Subsection 3.3 (`\label{＃K11}`,
  lines 625–652): `qjsd_kirkwoodDirac_spinHalf_xy_entries`.

## Formalization notes

In Subsection 3.2, printed Equation (41) (`\label{＃B}`, lines 458–466) displays
`+(sin(s/2)/(s/2)) sin(t/2) - i sin(s/2) cos(t/2)` in the `(0, 1)` entry and
`-(sin(s/2)/(s/2)) sin(t/2) - i sin(s/2) cos(t/2)` in the `(1, 0)` entry of the Born-Jordan hashed
operator. Evaluating the defining integral `(1/2) ∫_{-1}^1 e^{-i((1-k)/2)s J₁} e^{-it J₂}
e^{-i((1+k)/2)s J₁} dk` gives the opposite signs on the real off-diagonal terms (matching the
`s → 0` limit `e^{-it J₂}` in Equation 36): `bornJordanHashedOp_spinHalf_xy` proves the exact
closed form, and `bornJordanHashedOp_spinHalf_xy_printed_counterexample` refutes the printed
`(0, 1)` sign at `(s, t) = (π, π)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_06836

open Complex Filter MeasureTheory Set
open scoped ComplexOrder FourierTransform InnerProductSpace Matrix SchwartzMap Topology

/-! ### 1. Closed-Form Spin-1/2 Hashed Operators (Subsection 3.2, Equations 37–41) -/

/-- Closed-form `2 × 2` matrix of the symmetric-ordering hashed operator
`sAlphaHashedOp α (spinHalf 0) (spinHalf 1) (phaseVec2 s t)` for all `α s t : ℝ`. -/
theorem sAlphaHashedOp_spinHalf_xy (α s t : ℝ) :
    sAlphaHashedOp α (spinHalf 0) (spinHalf 1) (phaseVec2 s t) =
      Matrix.of
        ![![(Real.cos (s / 2) * Real.cos (t / 2) : ℂ) -
              Complex.I * (Real.sin ((2 * α - 1) * (s / 2)) * Real.sin (t / 2) : ℂ),
            -(Real.cos ((2 * α - 1) * (s / 2)) * Real.sin (t / 2) : ℂ) -
              Complex.I * (Real.sin (s / 2) * Real.cos (t / 2) : ℂ)],
          ![(Real.cos ((2 * α - 1) * (s / 2)) * Real.sin (t / 2) : ℂ) -
              Complex.I * (Real.sin (s / 2) * Real.cos (t / 2) : ℂ),
            (Real.cos (s / 2) * Real.cos (t / 2) : ℂ) +
              Complex.I * (Real.sin ((2 * α - 1) * (s / 2)) * Real.sin (t / 2) : ℂ)]] := by
  let a : ℝ := α * s / 2
  let c : ℝ := (1 - α) * s / 2
  have hsum : a + c = s / 2 := by dsimp [a, c]; ring
  have hdiff : a - c = (2 * α - 1) * (s / 2) := by dsimp [a, c]; ring
  have hcos_add : Real.cos (s / 2) = Real.cos a * Real.cos c - Real.sin a * Real.sin c := by
    rw [← hsum, Real.cos_add]
  have hcos_sub :
      Real.cos ((2 * α - 1) * (s / 2)) = Real.cos a * Real.cos c + Real.sin a * Real.sin c := by
    rw [← hdiff, Real.cos_sub]
  have hsin_add : Real.sin (s / 2) = Real.sin a * Real.cos c + Real.cos a * Real.sin c := by
    rw [← hsum, Real.sin_add]
  have hsin_sub :
      Real.sin ((2 * α - 1) * (s / 2)) = Real.sin a * Real.cos c - Real.cos a * Real.sin c := by
    rw [← hdiff, Real.sin_sub]
  rw [sAlphaHashedOp_apply, phaseVec2_ofLp_zero, phaseVec2_ofLp_one, unitaryExp_spinHalf_zero,
    unitaryExp_spinHalf_one, unitaryExp_spinHalf_zero]
  change (Matrix.of ![![(Real.cos a : ℂ), -Complex.I * (Real.sin a : ℂ)],
        ![-Complex.I * (Real.sin a : ℂ), (Real.cos a : ℂ)]] *
      Matrix.of ![![(Real.cos (t / 2) : ℂ), -(Real.sin (t / 2) : ℂ)],
        ![(Real.sin (t / 2) : ℂ), (Real.cos (t / 2) : ℂ)]] *
      Matrix.of ![![(Real.cos c : ℂ), -Complex.I * (Real.sin c : ℂ)],
        ![-Complex.I * (Real.sin c : ℂ), (Real.cos c : ℂ)]]) = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, hcos_add, hcos_sub, hsin_add, hsin_sub]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring

/-- Closed-form `2 × 2` matrix of the spin-1/2 Kirkwood-Dirac hashed operator
`kirkwoodDiracHashedOp2 (spinHalf 0) (spinHalf 1) (phaseVec2 s t)`. -/
theorem kirkwoodDiracHashedOp2_spinHalf_xy (s t : ℝ) :
    kirkwoodDiracHashedOp2 (spinHalf 0) (spinHalf 1) (phaseVec2 s t) =
      Matrix.of
        ![![(Real.cos (s / 2) * Real.cos (t / 2) : ℂ) -
              Complex.I * (Real.sin (s / 2) * Real.sin (t / 2) : ℂ),
            -(Real.cos (s / 2) * Real.sin (t / 2) : ℂ) -
              Complex.I * (Real.sin (s / 2) * Real.cos (t / 2) : ℂ)],
          ![(Real.cos (s / 2) * Real.sin (t / 2) : ℂ) -
              Complex.I * (Real.sin (s / 2) * Real.cos (t / 2) : ℂ),
            (Real.cos (s / 2) * Real.cos (t / 2) : ℂ) +
              Complex.I * (Real.sin (s / 2) * Real.sin (t / 2) : ℂ)]] := by
  have h := sAlphaHashedOp_spinHalf_xy 1 s t
  have h1 : (2 * (1 : ℝ) - 1) * (s / 2) = s / 2 := by ring
  rw [h1] at h
  simpa [sAlphaHashedOp_apply, kirkwoodDiracHashedOp2_apply] using h

/-- Closed-form `2 × 2` matrix of the symmetric-ordering hashed operator
`sAlphaHashedOp (1 / 2) (spinHalf 0) (spinHalf 1) (phaseVec2 s t)`. -/
theorem sAlphaHashedOp_half_spinHalf_xy (s t : ℝ) :
    sAlphaHashedOp (1 / 2) (spinHalf 0) (spinHalf 1) (phaseVec2 s t) =
      Matrix.of
        ![![(Real.cos (s / 2) * Real.cos (t / 2) : ℂ),
            -(Real.sin (t / 2) : ℂ) -
              Complex.I * (Real.sin (s / 2) * Real.cos (t / 2) : ℂ)],
          ![(Real.sin (t / 2) : ℂ) -
              Complex.I * (Real.sin (s / 2) * Real.cos (t / 2) : ℂ),
            (Real.cos (s / 2) * Real.cos (t / 2) : ℂ)]] := by
  have h := sAlphaHashedOp_spinHalf_xy (1 / 2) s t
  have h0 : (2 * (1 / 2 : ℝ) - 1) * (s / 2) = 0 := by ring
  rw [h0, Real.sin_zero, Real.cos_zero] at h
  rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Closed-form `2 × 2` matrix of the symmetric Margenau-Hill hashed operator
`margenauHillHashedOp 0 (spinHalf 0) (spinHalf 1) (phaseVec2 s t)`. -/
theorem margenauHillHashedOp_zero_spinHalf_xy (s t : ℝ) :
    margenauHillHashedOp 0 (spinHalf 0) (spinHalf 1) (phaseVec2 s t) =
      Matrix.of
        ![![(Real.cos (s / 2) * Real.cos (t / 2) : ℂ),
            -(Real.cos (s / 2) * Real.sin (t / 2) : ℂ) -
              Complex.I * (Real.sin (s / 2) * Real.cos (t / 2) : ℂ)],
          ![(Real.cos (s / 2) * Real.sin (t / 2) : ℂ) -
              Complex.I * (Real.sin (s / 2) * Real.cos (t / 2) : ℂ),
            (Real.cos (s / 2) * Real.cos (t / 2) : ℂ)]] := by
  have h1 := sAlphaHashedOp_spinHalf_xy 1 s t
  have h0 := sAlphaHashedOp_spinHalf_xy 0 s t
  have ha1 : (2 * (1 : ℝ) - 1) * (s / 2) = s / 2 := by ring
  have ha0 : (2 * (0 : ℝ) - 1) * (s / 2) = -(s / 2) := by ring
  rw [ha1] at h1
  rw [ha0, Real.sin_neg, Real.cos_neg] at h0
  simp only [sAlphaHashedOp_apply, phaseVec2_ofLp_zero, phaseVec2_ofLp_one, one_mul, sub_self,
    zero_mul, unitaryExp_zero, Matrix.mul_one] at h1
  simp only [sAlphaHashedOp_apply, phaseVec2_ofLp_zero, phaseVec2_ofLp_one, zero_mul, sub_zero,
    one_mul, unitaryExp_zero] at h0
  rw [margenauHillHashedOp_apply, phaseVec2_ofLp_zero, phaseVec2_ofLp_one, h1, h0]
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      push_cast
      ring

private def planarAxis (u₀ u₁ : ℝ) (k : Fin 3) : ℝ :=
  if k = 0 then u₀ else if k = 1 then u₁ else 0

private lemma exp_neg_I_mul_pauli_planar {u₀ u₁ : ℝ} (hu : u₀ ^ 2 + u₁ ^ 2 = 1) (r : ℝ) :
    NormedSpace.exp ((-Complex.I * (r : ℂ)) • TauCeti.pauli (planarAxis u₀ u₁)) =
      (Real.cos r : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        Complex.I • (Real.sin r : ℂ) • TauCeti.pauli (planarAxis u₀ u₁) := by
  let u : Fin 3 → ℝ := planarAxis u₀ u₁
  let P : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli u
  have hdot : u ⬝ᵥ u = 1 := by
    simp only [u, planarAxis, Fin.sum_univ_three, dotProduct, Fin.isValue, ↓reduceIte,
      one_ne_zero, Fin.reduceEq, mul_zero, add_zero]
    linarith
  have hP2 : P * P = 1 := by simp [P, TauCeti.pauli_mul_self, hdot]
  have hH : P.IsHermitian := TauCeti.isHermitian_pauli u
  let ζ : ℂ := (u₀ : ℂ) + (u₁ : ℂ) * Complex.I
  have hζ_norm : ((u₀ : ℂ) - (u₁ : ℂ) * Complex.I) * ζ = 1 := by
    have huC : (u₀ : ℂ) ^ 2 + (u₁ : ℂ) ^ 2 = 1 := by exact_mod_cast hu
    dsimp [ζ]
    calc ((u₀ : ℂ) - (u₁ : ℂ) * Complex.I) * ((u₀ : ℂ) + (u₁ : ℂ) * Complex.I)
        = (u₀ : ℂ) ^ 2 - (u₁ : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = 1 := by rw [Complex.I_sq]; linear_combination huC
  have heig : hH.eigenvalueFinset = {1, -1} := by
    ext μ
    rw [hH.mem_eigenvalueFinset_iff_exists_eigenvector]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨v, hv, hev⟩
      have hsq : (P * P) *ᵥ v = ((μ : ℂ) ^ 2) • v := by
        rw [← Matrix.mulVec_mulVec, hev, Matrix.mulVec_smul, hev, smul_smul, ← sq]; rfl
      rw [hP2, Matrix.one_mulVec] at hsq
      have hzero : ((1 : ℂ) - (μ : ℂ) ^ 2) • v = 0 := by
        rw [sub_smul, one_smul, ← hsq, sub_self]
      rcases smul_eq_zero.mp hzero with hsc | hv0
      · have hr : (1 : ℝ) - μ ^ 2 = 0 := by exact_mod_cast hsc
        have : (μ - 1) * (μ + 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with h1 | h2
        · left; linarith
        · right; linarith
      · exact absurd hv0 hv
    · rintro (rfl | rfl)
      · refine ⟨![1, ζ], fun h ↦ by simpa using congrFun h 0, ?_⟩
        ext i; fin_cases i
        · simp [P, u, planarAxis, TauCeti.pauli_apply, Matrix.mulVec, dotProduct, hζ_norm]
        · simp [P, u, planarAxis, TauCeti.pauli_apply, Matrix.mulVec, dotProduct, ζ]
      · refine ⟨![1, -ζ], fun h ↦ by simpa using congrFun h 0, ?_⟩
        ext i; fin_cases i
        · simp [P, u, planarAxis, TauCeti.pauli_apply, Matrix.mulVec, dotProduct, hζ_norm]
        · simp [P, u, planarAxis, TauCeti.pauli_apply, Matrix.mulVec, dotProduct, ζ]
  have hsum1 : hH.eigenvalueProj 1 + hH.eigenvalueProj (-1) = 1 := by
    have hs := hH.sum_eigenvalueProj
    rwa [heig, Finset.sum_pair (by norm_num : (1 : ℝ) ≠ -1)] at hs
  have hsumP : hH.eigenvalueProj 1 - hH.eigenvalueProj (-1) = P := by
    have hs := hH.sum_smul_eigenvalueProj
    rw [heig, Finset.sum_pair (by norm_num : (1 : ℝ) ≠ -1)] at hs
    simpa [sub_eq_add_neg] using hs
  rw [hH.exp_complex_smul_eq_sum_eigenvalueProj, heig,
    Finset.sum_pair (by norm_num : (1 : ℝ) ≠ -1)]
  have hcos : Complex.exp (-Complex.I * (r : ℂ)) + Complex.exp (Complex.I * (r : ℂ)) =
      2 * (Real.cos r : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]; ring_nf
  have hsin : Complex.exp (-Complex.I * (r : ℂ)) - Complex.exp (Complex.I * (r : ℂ)) =
      -2 * Complex.I * (Real.sin r : ℂ) := by
    rw [Complex.ofReal_sin, Complex.sin]
    field_simp [Complex.I_ne_zero]
    ring_nf; rw [Complex.I_sq]; ring
  ext a b
  have h1 := congrFun (congrFun hsum1 a) b
  have h2 := congrFun (congrFun hsumP a) b
  have hexp : Complex.exp (-(-Complex.I * (r : ℂ))) = Complex.exp (Complex.I * (r : ℂ)) := by
    congr 1; ring
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_one, mul_one, Complex.ofReal_neg, mul_neg, hexp] at h1 h2 ⊢
  linear_combination
    (1 / 2 : ℂ) * (Complex.exp (-Complex.I * (r : ℂ)) + Complex.exp (Complex.I * (r : ℂ))) * h1 +
    (1 / 2 : ℂ) * (Complex.exp (-Complex.I * (r : ℂ)) - Complex.exp (Complex.I * (r : ℂ))) * h2 +
    ((1 / 2 : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) a b) * hcos +
    ((1 / 2 : ℂ) * P a b) * hsin

/-- Closed-form `2 × 2` matrix of the spin-1/2 Wigner hashed operator
`wignerHashedOp2 (spinHalf 0) (spinHalf 1) (phaseVec2 s t)` at every nonzero phase-space point
`phaseVec2 s t ≠ 0`. -/
theorem wignerHashedOp2_spinHalf_xy_ne_zero {s t : ℝ} (hp : phaseVec2 s t ≠ 0) :
    let r := Real.sqrt ((s / 2) ^ 2 + (t / 2) ^ 2)
    wignerHashedOp2 (spinHalf 0) (spinHalf 1) (phaseVec2 s t) =
      Matrix.of
        ![![(Real.cos r : ℂ),
            -Complex.I * ((((s / 2 : ℝ) : ℂ) - Complex.I * ((t / 2 : ℝ) : ℂ)) / (r : ℂ)) *
              (Real.sin r : ℂ)],
          ![-Complex.I * ((((s / 2 : ℝ) : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)) / (r : ℂ)) *
              (Real.sin r : ℂ),
            (Real.cos r : ℂ)]] := by
  intro r
  have hsq_pos : 0 < (s / 2) ^ 2 + (t / 2) ^ 2 := by
    by_contra hle
    push Not at hle
    have hs0 : s = 0 := by nlinarith [sq_nonneg (s / 2), sq_nonneg (t / 2)]
    have ht0 : t = 0 := by nlinarith [sq_nonneg (s / 2), sq_nonneg (t / 2)]
    exact hp (by simp [hs0, ht0])
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hsq_pos
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hrC_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_ne
  have hr_sq : r ^ 2 = (s / 2) ^ 2 + (t / 2) ^ 2 := Real.sq_sqrt hsq_pos.le
  have hu : ((s / 2) / r) ^ 2 + ((t / 2) / r) ^ 2 = 1 := by
    field_simp [hr_ne]
    linarith
  have harg :
      (-Complex.I) • ((s : ℂ) • spinHalf 0 + (t : ℂ) • spinHalf 1) =
        (-Complex.I * (r : ℂ)) • TauCeti.pauli (planarAxis ((s / 2) / r) ((t / 2) / r)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      · simp only [planarAxis, spinHalf_def, pauliMat_def, TauCeti.pauli_apply, Matrix.smul_apply,
          Matrix.add_apply, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
          Matrix.cons_val_one, Pi.single_apply, Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one,
          Fin.reduceEq, smul_eq_mul, Complex.ofReal_zero, neg_zero, mul_zero]
        push_cast
        field_simp [hrC_ne]
        ring
  rw [wignerHashedOp2_apply, phaseVec2_ofLp_zero, phaseVec2_ofLp_one, harg,
    exp_neg_I_mul_pauli_planar hu r]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [planarAxis, TauCeti.pauli_apply]
  · simp only [planarAxis, TauCeti.pauli_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, smul_eq_mul,
       mul_zero, zero_sub]
    push_cast; field_simp [hrC_ne]
  · simp only [planarAxis, TauCeti.pauli_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue, ↓reduceIte, one_ne_zero, smul_eq_mul, mul_zero, zero_sub]
    push_cast; field_simp [hrC_ne]
  · simp [planarAxis, TauCeti.pauli_apply]

/-- Diagonal entries `(0, 0)` and `(1, 1)` of the spin-1/2 Wigner hashed operator
`wignerHashedOp2 (spinHalf 0) (spinHalf 1) (phaseVec2 s t)` equal
`cos √((s/2)² + (t/2)²)` for all `s t : ℝ`. -/
theorem wignerHashedOp2_spinHalf_xy (s t : ℝ) :
    wignerHashedOp2 (spinHalf 0) (spinHalf 1) (phaseVec2 s t) 0 0 =
        (Real.cos (Real.sqrt ((s / 2) ^ 2 + (t / 2) ^ 2)) : ℂ) ∧
      wignerHashedOp2 (spinHalf 0) (spinHalf 1) (phaseVec2 s t) 1 1 =
        (Real.cos (Real.sqrt ((s / 2) ^ 2 + (t / 2) ^ 2)) : ℂ) := by
  by_cases hp : phaseVec2 s t = 0
  · rcases phaseVec2_inj.mp (hp.trans phaseVec2_zero.symm) with ⟨rfl, rfl⟩
    simp
  · rw [wignerHashedOp2_spinHalf_xy_ne_zero hp]
    simp

/-- Algebraic identity equating the squares of the unit-modulus off-diagonal phase factors in
`wignerHashedOp2_spinHalf_xy_ne_zero` to the complex conjugate ratios `((s/2) ∓ i(t/2)) /
((s/2) ± i(t/2))` for `phaseVec2 s t ≠ 0`. -/
theorem wignerHashedOp2_spinHalf_xy_ratio_sq {s t : ℝ} (hp : phaseVec2 s t ≠ 0) :
    let r := Real.sqrt ((s / 2) ^ 2 + (t / 2) ^ 2)
    ((((s / 2 : ℝ) : ℂ) - Complex.I * ((t / 2 : ℝ) : ℂ)) / (r : ℂ)) ^ 2 =
        (((s / 2 : ℝ) : ℂ) - Complex.I * ((t / 2 : ℝ) : ℂ)) /
          (((s / 2 : ℝ) : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)) ∧
      ((((s / 2 : ℝ) : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)) / (r : ℂ)) ^ 2 =
        (((s / 2 : ℝ) : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)) /
          (((s / 2 : ℝ) : ℂ) - Complex.I * ((t / 2 : ℝ) : ℂ)) := by
  intro r
  have hsq_pos : 0 < (s / 2) ^ 2 + (t / 2) ^ 2 := by
    by_contra hle
    push Not at hle
    exact hp (by simp [show s = 0 by nlinarith [sq_nonneg (s / 2), sq_nonneg (t / 2)],
      show t = 0 by nlinarith [sq_nonneg (s / 2), sq_nonneg (t / 2)]])
  have hr_sqC : (r : ℂ) ^ 2 =
      (((s / 2 : ℝ) : ℂ) - Complex.I * ((t / 2 : ℝ) : ℂ)) *
        (((s / 2 : ℝ) : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)) := by
    have hr_sq : ((r ^ 2 : ℝ) : ℂ) = (((s / 2) ^ 2 + (t / 2) ^ 2 : ℝ) : ℂ) :=
      congrArg Complex.ofReal (Real.sq_sqrt hsq_pos.le)
    calc (r : ℂ) ^ 2 = ((r ^ 2 : ℝ) : ℂ) := by push_cast; ring
      _ = (((s / 2) ^ 2 + (t / 2) ^ 2 : ℝ) : ℂ) := hr_sq
      _ = (((s / 2 : ℝ) : ℂ) - Complex.I * ((t / 2 : ℝ) : ℂ)) *
            (((s / 2 : ℝ) : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)) := by
          push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hpos_ne : (((s / 2 : ℝ) : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ)) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, one_mul, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.zero_re,
      Complex.add_im, Complex.mul_im, zero_add, Complex.zero_im] at hre him
    exact hp (by simp [show s = 0 by linarith, show t = 0 by linarith])
  have hneg_ne : (((s / 2 : ℝ) : ℂ) - Complex.I * ((t / 2 : ℝ) : ℂ)) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    have him := congrArg Complex.im h0
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, one_mul, Complex.ofReal_im, mul_zero, sub_self, sub_zero, Complex.zero_re,
      Complex.sub_im, Complex.mul_im, zero_add, zero_sub, Complex.zero_im] at hre him
    exact hp (by simp [show s = 0 by linarith, show t = 0 by linarith])
  constructor
  · rw [div_pow, hr_sqC]
    field_simp [hpos_ne, hneg_ne]
  · rw [div_pow, hr_sqC]
    field_simp [hpos_ne, hneg_ne]

private lemma integral_sin_mul_symm {ω : ℝ} (hω : ω ≠ 0) :
    ∫ k in (-1 : ℝ)..1, Real.sin (k * ω) = 0 := by
  let F : ℝ → ℝ := fun k ↦ -Real.cos (k * ω) / ω
  have hderiv : ∀ k ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt F (Real.sin (k * ω)) k := by
    intro k _
    have hlin : HasDerivAt (fun x : ℝ ↦ x * ω) ω k := by
      simpa using (hasDerivAt_id k).mul_const ω
    have hc : HasDerivAt (fun x : ℝ ↦ Real.cos (x * ω)) (-Real.sin (k * ω) * ω) k := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cos (k * ω)).comp k hlin
    have hd := hc.neg.div_const ω
    have hval : -(-Real.sin (k * ω) * ω) / ω = Real.sin (k * ω) := by field_simp [hω]
    rwa [hval] at hd
  have hint : IntervalIntegrable (fun k : ℝ ↦ Real.sin (k * ω)) volume (-1) 1 :=
    (Real.continuous_sin.comp (continuous_id.mul continuous_const)).intervalIntegrable (-1) 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F, Real.cos_neg]

private lemma integral_cos_mul_symm {ω : ℝ} (hω : ω ≠ 0) :
    ∫ k in (-1 : ℝ)..1, Real.cos (k * ω) = 2 * (Real.sin ω / ω) := by
  let F : ℝ → ℝ := fun k ↦ Real.sin (k * ω) / ω
  have hderiv : ∀ k ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt F (Real.cos (k * ω)) k := by
    intro k _
    have hlin : HasDerivAt (fun x : ℝ ↦ x * ω) ω k := by
      simpa using (hasDerivAt_id k).mul_const ω
    have hs : HasDerivAt (fun x : ℝ ↦ Real.sin (x * ω)) (Real.cos (k * ω) * ω) k := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sin (k * ω)).comp k hlin
    have hd := hs.div_const ω
    have hval : Real.cos (k * ω) * ω / ω = Real.cos (k * ω) := by field_simp [hω]
    rwa [hval] at hd
  have hint : IntervalIntegrable (fun k : ℝ ↦ Real.cos (k * ω)) volume (-1) 1 :=
    (Real.continuous_cos.comp (continuous_id.mul continuous_const)).intervalIntegrable (-1) 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, one_mul, neg_one_mul, Real.sin_neg]
  ring

private lemma half_integral_const_add_sin {ω : ℝ} (hω : ω ≠ 0) (A B : ℂ) :
    ((1 / 2 : ℝ) : ℂ) * (∫ k in (-1 : ℝ)..1, (A + (Real.sin (k * ω) : ℂ) * B)) = A := by
  have hiA : IntervalIntegrable (fun _ : ℝ ↦ A) volume (-1) 1 := intervalIntegrable_const
  have hiB : IntervalIntegrable (fun k : ℝ ↦ (Real.sin (k * ω) : ℂ) * B) volume (-1) 1 :=
    ((Complex.continuous_ofReal.comp
      (Real.continuous_sin.comp (continuous_id.mul continuous_const))).mul
      continuous_const).intervalIntegrable (-1) 1
  rw [intervalIntegral.integral_add hiA hiB, intervalIntegral.integral_const,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
    integral_sin_mul_symm hω, Complex.real_smul]
  push_cast
  ring

private lemma half_integral_cos_add_const {ω : ℝ} (hω : ω ≠ 0) (A B : ℂ) :
    ((1 / 2 : ℝ) : ℂ) * (∫ k in (-1 : ℝ)..1, ((Real.cos (k * ω) : ℂ) * A + B)) =
      ((Real.sin ω / ω : ℝ) : ℂ) * A + B := by
  have hiA : IntervalIntegrable (fun k : ℝ ↦ (Real.cos (k * ω) : ℂ) * A) volume (-1) 1 :=
    ((Complex.continuous_ofReal.comp
      (Real.continuous_cos.comp (continuous_id.mul continuous_const))).mul
      continuous_const).intervalIntegrable (-1) 1
  have hiB : IntervalIntegrable (fun _ : ℝ ↦ B) volume (-1) 1 := intervalIntegrable_const
  rw [intervalIntegral.integral_add hiA hiB, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, integral_cos_mul_symm hω, intervalIntegral.integral_const,
    Complex.real_smul]
  push_cast
  ring

/-- Repaired closed-form `2 × 2` matrix of the spin-1/2 Born-Jordan hashed operator
`bornJordanHashedOp (spinHalf 0) (spinHalf 1) (phaseVec2 s t)` for `s ≠ 0` and all `t : ℝ`. -/
theorem bornJordanHashedOp_spinHalf_xy {s : ℝ} (hs : s ≠ 0) (t : ℝ) :
    bornJordanHashedOp (spinHalf 0) (spinHalf 1) (phaseVec2 s t) =
      Matrix.of
        ![![(Real.cos (s / 2) * Real.cos (t / 2) : ℂ),
            -((Real.sin (s / 2) / (s / 2)) * Real.sin (t / 2) : ℂ) -
              Complex.I * (Real.sin (s / 2) * Real.cos (t / 2) : ℂ)],
          ![((Real.sin (s / 2) / (s / 2)) * Real.sin (t / 2) : ℂ) -
              Complex.I * (Real.sin (s / 2) * Real.cos (t / 2) : ℂ),
            (Real.cos (s / 2) * Real.cos (t / 2) : ℂ)]] := by
  have hω : s / 2 ≠ 0 := div_ne_zero hs two_ne_zero
  have hint_prod : ∀ k : ℝ,
      unitaryExp (spinHalf 0) (((1 - k) / 2) * s) * unitaryExp (spinHalf 1) t *
          unitaryExp (spinHalf 0) (((1 + k) / 2) * s) =
        sAlphaHashedOp ((1 - k) / 2) (spinHalf 0) (spinHalf 1) (phaseVec2 s t) := fun k ↦ by
    rw [sAlphaHashedOp_apply, phaseVec2_ofLp_zero, phaseVec2_ofLp_one]
    have hk : 1 - (1 - k) / 2 = (1 + k) / 2 := by ring
    rw [hk]
  ext i j
  rw [bornJordanHashedOp_apply, phaseVec2_ofLp_zero, phaseVec2_ofLp_one]
  simp_rw [hint_prod, sAlphaHashedOp_spinHalf_xy]
  have hang : ∀ k : ℝ, (2 * ((1 - k) / 2) - 1) * (s / 2) = -(k * (s / 2)) := fun k ↦ by ring
  fin_cases i <;> fin_cases j
  · simp only [Matrix.of_apply, Fin.zero_eta, Matrix.cons_val_zero, hang, Real.sin_neg,
      Complex.ofReal_neg]
    have heq : (fun k : ℝ ↦ (Real.cos (s / 2) * Real.cos (t / 2) : ℂ) -
        Complex.I * (-(Real.sin (k * (s / 2)) : ℂ) * (Real.sin (t / 2) : ℂ))) =
        fun k : ℝ ↦ (Real.cos (s / 2) * Real.cos (t / 2) : ℂ) +
          (Real.sin (k * (s / 2)) : ℂ) * (Complex.I * (Real.sin (t / 2) : ℂ)) := by
      ext k; ring
    rw [heq, half_integral_const_add_sin hω]
  · simp only [Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, hang, Real.cos_neg]
    have heq : (fun k : ℝ ↦ -((Real.cos (k * (s / 2)) : ℂ) * (Real.sin (t / 2) : ℂ)) -
        Complex.I * ((Real.sin (s / 2) : ℂ) * (Real.cos (t / 2) : ℂ))) =
        fun k : ℝ ↦ (Real.cos (k * (s / 2)) : ℂ) * (-(Real.sin (t / 2) : ℂ)) +
          (-Complex.I * ((Real.sin (s / 2) : ℂ) * (Real.cos (t / 2) : ℂ))) := by
      ext k; ring
    rw [heq, half_integral_cos_add_const hω]
    push_cast; ring
  · simp only [Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, hang, Real.cos_neg]
    have heq : (fun k : ℝ ↦ (Real.cos (k * (s / 2)) : ℂ) * (Real.sin (t / 2) : ℂ) -
        Complex.I * ((Real.sin (s / 2) : ℂ) * (Real.cos (t / 2) : ℂ))) =
        fun k : ℝ ↦ (Real.cos (k * (s / 2)) : ℂ) * (Real.sin (t / 2) : ℂ) +
          (-Complex.I * ((Real.sin (s / 2) : ℂ) * (Real.cos (t / 2) : ℂ))) := by
      ext k; ring
    rw [heq, half_integral_cos_add_const hω]
    push_cast; ring
  · simp only [Matrix.of_apply, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, hang, Real.sin_neg, Complex.ofReal_neg]
    have heq : (fun k : ℝ ↦ (Real.cos (s / 2) * Real.cos (t / 2) : ℂ) +
        Complex.I * (-(Real.sin (k * (s / 2)) : ℂ) * (Real.sin (t / 2) : ℂ))) =
        fun k : ℝ ↦ (Real.cos (s / 2) * Real.cos (t / 2) : ℂ) +
          (Real.sin (k * (s / 2)) : ℂ) * (-Complex.I * (Real.sin (t / 2) : ℂ)) := by
      ext k; ring
    rw [heq, half_integral_const_add_sin hω]

/-- At `s = 0`, the spin-1/2 Born-Jordan hashed operator reduces to `unitaryExp (spinHalf 1) t`. -/
theorem bornJordanHashedOp_spinHalf_xy_zero_left (t : ℝ) :
    bornJordanHashedOp (spinHalf 0) (spinHalf 1) (phaseVec2 0 t) =
      unitaryExp (spinHalf 1) t := by
  ext i j
  simp only [bornJordanHashedOp_apply, phaseVec2_ofLp_zero, phaseVec2_ofLp_one, mul_zero,
    unitaryExp_zero, Matrix.one_mul, Matrix.mul_one, intervalIntegral.integral_const,
    Complex.real_smul]
  push_cast
  ring

/-- Explicit counterexample at `(s, t) = (π, π)` refuting the printed `+` sign on the `(0, 1)`
off-diagonal term `(sin(s/2)/(s/2)) sin(t/2)` of the Born-Jordan hashed operator: the true `(0, 1)`
entry equals `-2 / π ≠ 2 / π`. -/
theorem bornJordanHashedOp_spinHalf_xy_printed_counterexample :
    bornJordanHashedOp (spinHalf 0) (spinHalf 1) (phaseVec2 Real.pi Real.pi) 0 1 =
        -((2 / Real.pi : ℝ) : ℂ) ∧
      -((2 / Real.pi : ℝ) : ℂ) ≠ ((2 / Real.pi : ℝ) : ℂ) := by
  constructor
  · rw [bornJordanHashedOp_spinHalf_xy Real.pi_ne_zero Real.pi]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.sin_pi_div_two,
      Real.cos_pi_div_two, mul_zero, Complex.ofReal_zero, sub_zero]
    push_cast
    field_simp [Real.pi_ne_zero]
  · intro h
    have hre := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.ofReal_re] at hre
    have hpos : 0 < 2 / Real.pi := div_pos two_pos Real.pi_pos
    linarith

/-! ### 2. Explicit QJSD Entries and Spin-1/2 Example Distributions (Equations 42–48, 51–54) -/

private lemma spinHalfPossibleValues_eq :
    spinHalfPossibleValues =
      {phaseVec2 (1 / 2) (1 / 2), phaseVec2 (1 / 2) (-1 / 2),
        phaseVec2 (-1 / 2) (1 / 2), phaseVec2 (-1 / 2) (-1 / 2)} := by
  ext p
  rw [← possibleValueFinset_spinHalf_xy, mem_possibleValueFinset_iff, isPossibleValue_iff]
  have h0 := eigenvalueFinset_spinHalf 0
  have h1 := eigenvalueFinset_spinHalf 1
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hp
    have hp0 : p.ofLp 0 = 1 / 2 ∨ p.ofLp 0 = -1 / 2 := by
      have := hp 0; simp only [Matrix.cons_val_zero] at this
      rwa [h0, Finset.mem_insert, Finset.mem_singleton] at this
    have hp1 : p.ofLp 1 = 1 / 2 ∨ p.ofLp 1 = -1 / 2 := by
      have := hp 1; simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at this
      rwa [h1, Finset.mem_insert, Finset.mem_singleton] at this
    rw [← phaseVec2_eta p]
    rcases hp0 with h0' | h0' <;> rcases hp1 with h1' | h1' <;> simp [h0', h1']
  · rintro (rfl | rfl | rfl | rfl) k <;> fin_cases k <;> simp [h0, h1]

private lemma sum_spinHalfPossibleValues {M : Type*} [AddCommMonoid M]
    (f : EuclideanSpace ℝ (Fin 2) → M) :
    ∑ α ∈ spinHalfPossibleValues, f α =
      f (phaseVec2 (1 / 2) (1 / 2)) + f (phaseVec2 (1 / 2) (-1 / 2)) +
        f (phaseVec2 (-1 / 2) (1 / 2)) + f (phaseVec2 (-1 / 2) (-1 / 2)) := by
  rw [spinHalfPossibleValues_eq,
    Finset.sum_insert (by norm_num [phaseVec2_inj]),
    Finset.sum_insert (by norm_num [phaseVec2_inj]),
    Finset.sum_insert (by norm_num [phaseVec2_inj]),
    Finset.sum_singleton]
  abel

private def sAlphaHalfSupportFinset : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {phaseVec2 (1 / 2) (1 / 2), phaseVec2 (1 / 2) (-1 / 2),
    phaseVec2 (-1 / 2) (1 / 2), phaseVec2 (-1 / 2) (-1 / 2),
    phaseVec2 0 (1 / 2), phaseVec2 0 (-1 / 2)}

private lemma sum_sAlphaHalfSupportFinset {M : Type*} [AddCommMonoid M]
    (f : EuclideanSpace ℝ (Fin 2) → M) :
    ∑ α ∈ sAlphaHalfSupportFinset, f α =
      f (phaseVec2 (1 / 2) (1 / 2)) + f (phaseVec2 (1 / 2) (-1 / 2)) +
        f (phaseVec2 (-1 / 2) (1 / 2)) + f (phaseVec2 (-1 / 2) (-1 / 2)) +
        f (phaseVec2 0 (1 / 2)) + f (phaseVec2 0 (-1 / 2)) := by
  unfold sAlphaHalfSupportFinset
  rw [Finset.sum_insert (by norm_num [phaseVec2_inj]),
    Finset.sum_insert (by norm_num [phaseVec2_inj]),
    Finset.sum_insert (by norm_num [phaseVec2_inj]),
    Finset.sum_insert (by norm_num [phaseVec2_inj]),
    Finset.sum_insert (by norm_num [phaseVec2_inj]),
    Finset.sum_singleton]
  abel

private def kdSpinHalfCoeff (α : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℂ :=
  let σ : ℂ := ((2 * α.ofLp 0 : ℝ) : ℂ)
  let τ : ℂ := ((2 * α.ofLp 1 : ℝ) : ℂ)
  Matrix.of
    ![![(1 + Complex.I * σ * τ) / 4, (σ - Complex.I * τ) / 4],
      ![(σ + Complex.I * τ) / 4, (1 - Complex.I * σ * τ) / 4]]

private def sHalfSpinHalfCoeff (α : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℂ :=
  let σ : ℂ := ((2 * α.ofLp 0 : ℝ) : ℂ)
  let τ : ℂ := ((2 * α.ofLp 1 : ℝ) : ℂ)
  Matrix.of
    ![![σ ^ 2 / 4, σ / 4 - Complex.I * (1 - σ ^ 2) * τ / 2],
      ![σ / 4 + Complex.I * (1 - σ ^ 2) * τ / 2, σ ^ 2 / 4]]

private lemma cos_sin_half_euler (θ : ℝ) :
    (Real.cos (θ / 2) : ℂ) =
        (Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) +
          Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ))) / 2 ∧
      (Real.sin (θ / 2) : ℂ) =
        Complex.I * (Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))) / 2 := by
  have hp : ((θ / 2 : ℝ) : ℂ) * Complex.I = Complex.I * ((θ / 2 : ℝ) : ℂ) := mul_comm _ _
  have hm : -((θ / 2 : ℝ) : ℂ) * Complex.I = -Complex.I * ((θ / 2 : ℝ) : ℂ) := by ring
  constructor
  · rw [Complex.ofReal_cos, Complex.cos, hp, hm]
  · rw [Complex.ofReal_sin, Complex.sin, hp, hm]
    field_simp [Complex.I_ne_zero]

private lemma exp_inner_phaseVec2_split (s t x y : ℝ) :
    Complex.exp (-Complex.I * (⟪phaseVec2 s t, phaseVec2 x y⟫_ℝ : ℂ)) =
      Complex.exp (-Complex.I * ((s * x : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((t * y : ℝ) : ℂ)) := by
  rw [inner_phaseVec2, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma kirkwoodDiracHashedOp2_spinHalf_xy_planeWave (p : EuclideanSpace ℝ (Fin 2)) :
    kirkwoodDiracHashedOp2 (spinHalf 0) (spinHalf 1) p =
      ∑ α ∈ spinHalfPossibleValues,
        Complex.exp (-Complex.I * (⟪p, α⟫_ℝ : ℂ)) • kdSpinHalfCoeff α := by
  let s : ℝ := p.ofLp 0
  let t : ℝ := p.ofLp 1
  have hp : p = phaseVec2 s t := (phaseVec2_eta p).symm
  have hI3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  rw [hp, kirkwoodDiracHashedOp2_spinHalf_xy, sum_spinHalfPossibleValues]
  simp only [exp_inner_phaseVec2_split]
  have h1 : Complex.exp (-Complex.I * ((s * (1 / 2) : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((s / 2 : ℝ) : ℂ)) := by congr 1; push_cast; ring
  have h2 : Complex.exp (-Complex.I * ((s * (-1 / 2) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((s / 2 : ℝ) : ℂ)) := by congr 1; push_cast; ring
  have h3 : Complex.exp (-Complex.I * ((t * (1 / 2) : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((t / 2 : ℝ) : ℂ)) := by congr 1; push_cast; ring
  have h4 : Complex.exp (-Complex.I * ((t * (-1 / 2) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) := by congr 1; push_cast; ring
  rw [h1, h2, h3, h4]
  rcases cos_sin_half_euler s with ⟨hcs, hss⟩
  rcases cos_sin_half_euler t with ⟨hct, hst⟩
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [kdSpinHalfCoeff, phaseVec2_ofLp_zero, phaseVec2_ofLp_one, Matrix.add_apply,
      Matrix.smul_apply, Matrix.of_apply, Fin.zero_eta, Matrix.cons_val_zero, smul_eq_mul,
      Complex.ofReal_mul, hcs, hss, hct, hst]
    push_cast; ring_nf; rw [hI3]; ring
  · simp only [kdSpinHalfCoeff, phaseVec2_ofLp_zero, phaseVec2_ofLp_one, Matrix.add_apply,
      Matrix.smul_apply, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, Complex.ofReal_mul, hcs, hss, hct, hst]
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  · simp only [kdSpinHalfCoeff, phaseVec2_ofLp_zero, phaseVec2_ofLp_one, Matrix.add_apply,
      Matrix.smul_apply, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, Complex.ofReal_mul, hcs, hss, hct, hst]
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  · simp only [kdSpinHalfCoeff, phaseVec2_ofLp_zero, phaseVec2_ofLp_one, Matrix.add_apply,
      Matrix.smul_apply, Matrix.of_apply, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, Complex.ofReal_mul, hcs, hss, hct, hst]
    push_cast; ring_nf; rw [hI3]; ring

private lemma sAlphaHashedOp_half_spinHalf_xy_planeWave (p : EuclideanSpace ℝ (Fin 2)) :
    sAlphaHashedOp (1 / 2) (spinHalf 0) (spinHalf 1) p =
      ∑ α ∈ sAlphaHalfSupportFinset,
        Complex.exp (-Complex.I * (⟪p, α⟫_ℝ : ℂ)) • sHalfSpinHalfCoeff α := by
  let s : ℝ := p.ofLp 0
  let t : ℝ := p.ofLp 1
  have hp : p = phaseVec2 s t := (phaseVec2_eta p).symm
  rw [hp, sAlphaHashedOp_half_spinHalf_xy, sum_sAlphaHalfSupportFinset]
  simp only [exp_inner_phaseVec2_split]
  have h1 : Complex.exp (-Complex.I * ((s * (1 / 2) : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((s / 2 : ℝ) : ℂ)) := by congr 1; push_cast; ring
  have h2 : Complex.exp (-Complex.I * ((s * (-1 / 2) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((s / 2 : ℝ) : ℂ)) := by congr 1; push_cast; ring
  have h0 : Complex.exp (-Complex.I * ((s * 0 : ℝ) : ℂ)) = 1 := by simp
  have h3 : Complex.exp (-Complex.I * ((t * (1 / 2) : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((t / 2 : ℝ) : ℂ)) := by congr 1; push_cast; ring
  have h4 : Complex.exp (-Complex.I * ((t * (-1 / 2) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) := by congr 1; push_cast; ring
  rw [h1, h2, h0, h3, h4]
  rcases cos_sin_half_euler s with ⟨hcs, hss⟩
  rcases cos_sin_half_euler t with ⟨hct, hst⟩
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [sHalfSpinHalfCoeff, phaseVec2_ofLp_zero, Matrix.add_apply, Matrix.smul_apply,
      Matrix.of_apply, Fin.zero_eta, Matrix.cons_val_zero, smul_eq_mul, Complex.ofReal_mul,
      hcs, hct]
    push_cast; ring
  · simp only [sHalfSpinHalfCoeff, phaseVec2_ofLp_zero, phaseVec2_ofLp_one, Matrix.add_apply,
      Matrix.smul_apply, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, Complex.ofReal_mul, hss, hct, hst]
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  · simp only [sHalfSpinHalfCoeff, phaseVec2_ofLp_zero, phaseVec2_ofLp_one, Matrix.add_apply,
      Matrix.smul_apply, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, Complex.ofReal_mul, hss, hct, hst]
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  · simp only [sHalfSpinHalfCoeff, phaseVec2_ofLp_zero, Matrix.add_apply, Matrix.smul_apply,
      Matrix.of_apply, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, Complex.ofReal_mul, hcs, hct]
    push_cast; ring

/-- Explicit four-entry Dirac delta expansion of the spin-1/2 Kirkwood-Dirac quasi-joint-spectral
distribution `qjsd (kirkwoodDiracHashedOp2 (spinHalf 0) (spinHalf 1))` over `(±1/2, ±1/2)`. -/
theorem qjsd_kirkwoodDirac_spinHalf_xy_entries :
    let dpp := TemperedDistribution.delta (phaseVec2 (1 / 2) (1 / 2))
    let dpm := TemperedDistribution.delta (phaseVec2 (1 / 2) (-1 / 2))
    let dmp := TemperedDistribution.delta (phaseVec2 (-1 / 2) (1 / 2))
    let dmm := TemperedDistribution.delta (phaseVec2 (-1 / 2) (-1 / 2))
    let Q := qjsd (kirkwoodDiracHashedOp2 (spinHalf 0) (spinHalf 1))
    Q 0 0 = (1 / 4 : ℂ) • (dpp + dpm + dmp + dmm) +
        (Complex.I / 4) • (dpp - dpm - dmp + dmm) ∧
      Q 0 1 = (1 / 4 : ℂ) • (dpp + dpm - dmp - dmm) -
        (Complex.I / 4) • (dpp - dpm + dmp - dmm) ∧
      Q 1 0 = (1 / 4 : ℂ) • (dpp + dpm - dmp - dmm) +
        (Complex.I / 4) • (dpp - dpm + dmp - dmm) ∧
      Q 1 1 = (1 / 4 : ℂ) • (dpp + dpm + dmp + dmm) -
        (Complex.I / 4) • (dpp - dpm - dmp + dmm) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [qjsd_eq_sum_delta_of_planeWave_sum spinHalfPossibleValues kdSpinHalfCoeff
        kirkwoodDiracHashedOp2_spinHalf_xy_planeWave, sum_spinHalfPossibleValues]
      ext φ
      simp only [kdSpinHalfCoeff, phaseVec2_ofLp_zero, phaseVec2_ofLp_one, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, add_apply, sub_apply, smul_apply, smul_eq_mul]
      push_cast
      ring

private lemma qjpd_rhoZPlus (H : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) :
    qjpd H rhoZPlus = qjsd H 0 0 := by
  rw [qjpd_def, qjpdOfQJSD_def, rhoZPlus_eq]
  simp [Fin.sum_univ_two]

private lemma qjpd_rhoZMinus (H : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℂ) :
    qjpd H rhoZMinus = qjsd H 1 1 := by
  rw [qjpd_def, qjpdOfQJSD_def, rhoZMinus_eq]
  simp [Fin.sum_univ_two]

/-- Explicit Dirac delta formula for the spin-1/2 Kirkwood-Dirac distribution in state
`rhoZPlus`. -/
theorem kirkwoodDiracDist2_spinHalf_xy_rhoZPlus :
    let dpp := TemperedDistribution.delta (phaseVec2 (1 / 2) (1 / 2))
    let dpm := TemperedDistribution.delta (phaseVec2 (1 / 2) (-1 / 2))
    let dmp := TemperedDistribution.delta (phaseVec2 (-1 / 2) (1 / 2))
    let dmm := TemperedDistribution.delta (phaseVec2 (-1 / 2) (-1 / 2))
    kirkwoodDiracDist2 (spinHalf 0) (spinHalf 1) rhoZPlus =
      (1 / 4 : ℂ) • (dpp + dpm + dmp + dmm) +
        (Complex.I / 4) • (dpp - dpm - dmp + dmm) := by
  rw [kirkwoodDiracDist2_def, qjpd_rhoZPlus]
  exact qjsd_kirkwoodDirac_spinHalf_xy_entries.1

/-- Explicit Dirac delta formula for the spin-1/2 Kirkwood-Dirac distribution in state
`rhoZMinus`. -/
theorem kirkwoodDiracDist2_spinHalf_xy_rhoZMinus :
    let dpp := TemperedDistribution.delta (phaseVec2 (1 / 2) (1 / 2))
    let dpm := TemperedDistribution.delta (phaseVec2 (1 / 2) (-1 / 2))
    let dmp := TemperedDistribution.delta (phaseVec2 (-1 / 2) (1 / 2))
    let dmm := TemperedDistribution.delta (phaseVec2 (-1 / 2) (-1 / 2))
    kirkwoodDiracDist2 (spinHalf 0) (spinHalf 1) rhoZMinus =
      (1 / 4 : ℂ) • (dpp + dpm + dmp + dmm) -
        (Complex.I / 4) • (dpp - dpm - dmp + dmm) := by
  rw [kirkwoodDiracDist2_def, qjpd_rhoZMinus]
  exact qjsd_kirkwoodDirac_spinHalf_xy_entries.2.2.2

/-- The spin-1/2 Kirkwood-Dirac distribution distinguishes `rhoZPlus` and `rhoZMinus`. -/
theorem kirkwoodDiracDist2_spinHalf_xy_rhoZPlus_ne_rhoZMinus :
    kirkwoodDiracDist2 (spinHalf 0) (spinHalf 1) rhoZPlus ≠
      kirkwoodDiracDist2 (spinHalf 0) (spinHalf 1) rhoZMinus := by
  rw [kirkwoodDiracDist2_def, kirkwoodDiracDist2_def, qjpd_rhoZPlus, qjpd_rhoZMinus,
    qjsd_eq_sum_delta_of_planeWave_sum spinHalfPossibleValues kdSpinHalfCoeff
      kirkwoodDiracHashedOp2_spinHalf_xy_planeWave,
    qjsd_eq_sum_delta_of_planeWave_sum spinHalfPossibleValues kdSpinHalfCoeff
      kirkwoodDiracHashedOp2_spinHalf_xy_planeWave]
  intro heq
  have hall := (TemperedDistribution.sum_smul_delta_eq_iff spinHalfPossibleValues
    (fun α ↦ kdSpinHalfCoeff α 0 0) (fun α ↦ kdSpinHalfCoeff α 1 1)).mp heq
  have hmem : phaseVec2 (1 / 2) (1 / 2) ∈ spinHalfPossibleValues := by
    rw [spinHalfPossibleValues_eq]; simp
  have hcoeff := hall (phaseVec2 (1 / 2) (1 / 2)) hmem
  have him := congrArg Complex.im hcoeff
  simp [kdSpinHalfCoeff] at him
  norm_num at him

/-- Explicit Dirac delta formula for the `S_{1/2}` quasi-joint-probability distribution in state
`rhoZPlus`. -/
theorem qjpd_sAlpha_half_spinHalf_xy_rhoZPlus :
    let dpp := TemperedDistribution.delta (phaseVec2 (1 / 2) (1 / 2))
    let dpm := TemperedDistribution.delta (phaseVec2 (1 / 2) (-1 / 2))
    let dmp := TemperedDistribution.delta (phaseVec2 (-1 / 2) (1 / 2))
    let dmm := TemperedDistribution.delta (phaseVec2 (-1 / 2) (-1 / 2))
    qjpd (sAlphaHashedOp (1 / 2) (spinHalf 0) (spinHalf 1)) rhoZPlus =
      (1 / 4 : ℂ) • (dpp + dpm + dmp + dmm) := by
  rw [qjpd_rhoZPlus,
    qjsd_eq_sum_delta_of_planeWave_sum sAlphaHalfSupportFinset sHalfSpinHalfCoeff
      sAlphaHashedOp_half_spinHalf_xy_planeWave,
    sum_sAlphaHalfSupportFinset]
  ext φ
  simp only [sHalfSpinHalfCoeff, phaseVec2_ofLp_zero, Matrix.of_apply, Matrix.cons_val_zero,
    add_apply, smul_apply, smul_eq_mul]
  push_cast
  ring

/-- Explicit Dirac delta formula for the `S_{1/2}` quasi-joint-probability distribution in state
`rhoZMinus`. -/
theorem qjpd_sAlpha_half_spinHalf_xy_rhoZMinus :
    let dpp := TemperedDistribution.delta (phaseVec2 (1 / 2) (1 / 2))
    let dpm := TemperedDistribution.delta (phaseVec2 (1 / 2) (-1 / 2))
    let dmp := TemperedDistribution.delta (phaseVec2 (-1 / 2) (1 / 2))
    let dmm := TemperedDistribution.delta (phaseVec2 (-1 / 2) (-1 / 2))
    qjpd (sAlphaHashedOp (1 / 2) (spinHalf 0) (spinHalf 1)) rhoZMinus =
      (1 / 4 : ℂ) • (dpp + dpm + dmp + dmm) := by
  rw [qjpd_rhoZMinus,
    qjsd_eq_sum_delta_of_planeWave_sum sAlphaHalfSupportFinset sHalfSpinHalfCoeff
      sAlphaHashedOp_half_spinHalf_xy_planeWave,
    sum_sAlphaHalfSupportFinset]
  ext φ
  simp only [sHalfSpinHalfCoeff, phaseVec2_ofLp_zero, Matrix.of_apply, Matrix.cons_val_one,
    add_apply, smul_apply, smul_eq_mul]
  push_cast
  ring

/-- The `S_{1/2}` quasi-joint-probability distributions of `rhoZPlus` and `rhoZMinus` coincide. -/
theorem qjpd_sAlpha_half_spinHalf_xy_rhoZPlus_eq_rhoZMinus :
    qjpd (sAlphaHashedOp (1 / 2) (spinHalf 0) (spinHalf 1)) rhoZPlus =
      qjpd (sAlphaHashedOp (1 / 2) (spinHalf 0) (spinHalf 1)) rhoZMinus := by
  rw [qjpd_sAlpha_half_spinHalf_xy_rhoZPlus, qjpd_sAlpha_half_spinHalf_xy_rhoZMinus]

/-- The spin-1/2 `S_{1/2}` quasi-joint-probability mapping fails state distinguishability. -/
theorem not_isStateDistinguishable_sAlpha_half_spinHalf_xy :
    ¬ IsStateDistinguishable (qjpd (sAlphaHashedOp (1 / 2) (spinHalf 0) (spinHalf 1))) := by
  intro hdist
  exact rhoZPlus_ne_rhoZMinus ((isStateDistinguishable_iff.mp hdist)
    isDensityMatrix_rhoZPlus isDensityMatrix_rhoZMinus
    qjpd_sAlpha_half_spinHalf_xy_rhoZPlus_eq_rhoZMinus)

/-- Explicit Dirac delta formula (Equation 46) for the spin-1/2 Kirkwood-Dirac distribution in
state `rhoYPlus = |y+⟩⟨y+|`: `K_{y+} = (1/2) (δ_{(1/2, 1/2)} + δ_{(-1/2, 1/2)})`. -/
theorem kirkwoodDiracDist2_spinHalf_xy_rhoYPlus :
    kirkwoodDiracDist2 (spinHalf 0) (spinHalf 1) rhoYPlus =
      (1 / 2 : ℂ) • (TemperedDistribution.delta (phaseVec2 (1 / 2) (1 / 2)) +
        TemperedDistribution.delta (phaseVec2 (-1 / 2) (1 / 2))) := by
  rw [kirkwoodDiracDist2_def,
    qjpd_eq_sum_delta_of_planeWave_sum spinHalfPossibleValues kdSpinHalfCoeff
      kirkwoodDiracHashedOp2_spinHalf_xy_planeWave,
    sum_spinHalfPossibleValues, rhoYPlus_eq]
  ext φ
  simp only [kdSpinHalfCoeff, phaseVec2_ofLp_zero, phaseVec2_ofLp_one,
    Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, add_apply, smul_apply, smul_eq_mul]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Explicit Dirac delta formula (Equation 47) for the `S_{1/2}` quasi-joint-probability
distribution in state `rhoYPlus = |y+⟩⟨y+|`, containing support at `(0, ±1/2)`. -/
theorem qjpd_sAlpha_half_spinHalf_xy_rhoYPlus :
    let dpp := TemperedDistribution.delta (phaseVec2 (1 / 2) (1 / 2))
    let dpm := TemperedDistribution.delta (phaseVec2 (1 / 2) (-1 / 2))
    let dmp := TemperedDistribution.delta (phaseVec2 (-1 / 2) (1 / 2))
    let dmm := TemperedDistribution.delta (phaseVec2 (-1 / 2) (-1 / 2))
    qjpd (sAlphaHashedOp (1 / 2) (spinHalf 0) (spinHalf 1)) rhoYPlus =
      (1 / 4 : ℂ) • (dpp + dpm + dmp + dmm) +
        (1 / 2 : ℂ) • (TemperedDistribution.delta (phaseVec2 0 (1 / 2)) -
          TemperedDistribution.delta (phaseVec2 0 (-1 / 2))) := by
  rw [qjpd_eq_sum_delta_of_planeWave_sum sAlphaHalfSupportFinset sHalfSpinHalfCoeff
      sAlphaHashedOp_half_spinHalf_xy_planeWave,
    sum_sAlphaHalfSupportFinset, rhoYPlus_eq]
  ext φ
  simp only [sHalfSpinHalfCoeff, phaseVec2_ofLp_zero, phaseVec2_ofLp_one,
    Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, add_apply, sub_apply, smul_apply, smul_eq_mul]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- For state `rhoYPlus`, the `S_{1/2}` quasi-joint-probability distribution has support at the
non-eigenvalue coordinate `(0, 1/2) ∉ spinHalfPossibleValues`. -/
theorem sAlpha_half_spinHalf_xy_rhoYPlus_not_subset_possibleValues :
    phaseVec2 0 (1 / 2) ∈
        Distribution.dsupport
          (qjpd (sAlphaHashedOp (1 / 2) (spinHalf 0) (spinHalf 1)) rhoYPlus) ∧
      phaseVec2 0 (1 / 2) ∉ (spinHalfPossibleValues : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ¬ (Distribution.dsupport
            (qjpd (sAlphaHashedOp (1 / 2) (spinHalf 0) (spinHalf 1)) rhoYPlus) ⊆
          (spinHalfPossibleValues : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have hmem0 : phaseVec2 0 (1 / 2) ∈
      Distribution.dsupport
        (qjpd (sAlphaHashedOp (1 / 2) (spinHalf 0) (spinHalf 1)) rhoYPlus) := by
    rw [qjpd_eq_sum_delta_of_planeWave_sum sAlphaHalfSupportFinset sHalfSpinHalfCoeff
        sAlphaHashedOp_half_spinHalf_xy_planeWave,
      TemperedDistribution.dsupport_coe_sum_smul_delta]
    refine ⟨by simp [sAlphaHalfSupportFinset], ?_⟩
    rw [rhoYPlus_eq]
    simp only [sHalfSpinHalfCoeff, phaseVec2_ofLp_zero, phaseVec2_ofLp_one,
      Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
    norm_num at hre
  have hnot_poss :
      phaseVec2 0 (1 / 2) ∉ (spinHalfPossibleValues : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [Finset.mem_coe, spinHalfPossibleValues_eq]
    simp; norm_num
  exact ⟨hmem0, hnot_poss, fun hsub ↦ hnot_poss (hsub hmem0)⟩

/-- The spin-1/2 Wigner distributions of `rhoZPlus` and `rhoZMinus` coincide as tempered
distributions because the `(0, 0)` and `(1, 1)` entries of
`wignerHashedOp2 (spinHalf 0) (spinHalf 1)` both equal `cos √((s/2)² + (t/2)²)` everywhere. -/
theorem wignerDist2_spinHalf_xy_rhoZPlus_eq_rhoZMinus :
    wignerDist2 (spinHalf 0) (spinHalf 1) rhoZPlus =
      wignerDist2 (spinHalf 0) (spinHalf 1) rhoZMinus := by
  have hadm : IsAdmissibleHashedOp (wignerHashedOp2 (spinHalf 0) (spinHalf 1)) :=
    isAdmissibleHashedOp_wignerHashedOp2 (isHermitian_spinHalf 0) (isHermitian_spinHalf 1)
  rw [wignerDist2_def, wignerDist2_def, qjpd_rhoZPlus, qjpd_rhoZMinus,
    qjsd_apply_of_admissible hadm 0 0, qjsd_apply_of_admissible hadm 1 1]
  congr 2
  apply MemLp.toLp_congr
  refine Filter.Eventually.of_forall fun ξ ↦ ?_
  let p := (2 * Real.pi) • ξ
  have hp : p = phaseVec2 (p.ofLp 0) (p.ofLp 1) := (phaseVec2_eta p).symm
  change wignerHashedOp2 (spinHalf 0) (spinHalf 1) p 0 0 =
    wignerHashedOp2 (spinHalf 0) (spinHalf 1) p 1 1
  rw [hp, (wignerHashedOp2_spinHalf_xy (p.ofLp 0) (p.ofLp 1)).1,
    (wignerHashedOp2_spinHalf_xy (p.ofLp 0) (p.ofLp 1)).2]

/-- The spin-1/2 Wigner quasi-joint-probability distribution fails state distinguishability. -/
theorem not_isStateDistinguishable_wignerDist2_spinHalf_xy :
    ¬ IsStateDistinguishable (wignerDist2 (spinHalf 0) (spinHalf 1)) := by
  intro hdist
  exact rhoZPlus_ne_rhoZMinus ((isStateDistinguishable_iff.mp hdist)
    isDensityMatrix_rhoZPlus isDensityMatrix_rhoZMinus
    wignerDist2_spinHalf_xy_rhoZPlus_eq_rhoZMinus)

end Papers.arxiv_2309_06836

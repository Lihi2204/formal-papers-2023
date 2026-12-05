module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Navarro-Obregón, L. M. Nieto, J. M.
   Queiruga, "Inclusion of radiation in the CCM approach of the $\phi^4$ model", arXiv:2305.00497
   (v1), https://arxiv.org/abs/2305.00497, DOI: https://doi.org/10.1103/PhysRevE.108.044216.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00497.ShapeRadiation
public import Papers.arxiv_2305_00497.TranslationalMode

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Translational Effective Lagrangian and Variational Euler–Lagrange Equations

This module formalizes the effective translational–shape–radiation Lagrangian and variational
Euler–Lagrange equations from Section 5 of S. Navarro-Obregón,
L. M. Nieto, and J. M. Queiruga, *Inclusion of radiation in the CCM approach of the $\phi^4$
model* (`arXiv:2305.00497v1`, Phys. Rev. E 108, 044216 (2023)), covering Eqs. `(5.3)` and
`(5.9)–(5.11)`:

- Coupling kernel bridges (`TranslationalMode`/`ShapeRadiation`), effective discrete and continuum
  translational Lagrangians `(5.3)` (`\label{Lag_sqt}`, including the `δ(q + q')` term),
  disproof that literal `(5.3)` at `a'(t) = 0` differs from `(4.5)` by `+(3π / 16) √(3/2) c_s^3`,
  and the repaired continuum Lagrangian recovering `(4.5)` at `a'(t) = 0`.
- Variational Euler–Lagrange equations `(5.9)–(5.11)` via `HasDerivAt` and
  `TauCeti.eulerLagrange1D`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2305_00497

open MeasureTheory
open scoped BigOperators

/-! ## Section 1: Kernel Bridges and Effective Lagrangian `(5.3)` -/

/-- Exact equality between translational and shape-section `f_s` kernels. -/
theorem transCouplingFS_eq_couplingFS (q : ℝ) : transCouplingFS q = couplingFS q := by
  by_cases hq : q = 0
  · subst hq; rw [transCouplingFS_zero, couplingFS_zero]
  · rw [transCouplingFS_apply_of_ne_zero hq, couplingFS_apply_of_ne_zero hq]

/-- Exact equality between translational and shape-section `f_{sq}` kernels. -/
theorem transCouplingFSQ_eq_couplingFSQ (q q' : ℝ) :
    transCouplingFSQ q q' = couplingFSQ q q' := by
  rw [transCouplingFSQ_apply, couplingFSQ_apply]

/-- Finite `N`-mode discretization of the effective translational–shape–radiation Lagrangian
`(5.3)`, including both `couplingFAReg` and the `δ(q + q')` piece
`∑ i, w i * couplingFADeltaCoeff (q i) * cqDot (σ i) * cq i`. -/
noncomputable def transRadiationLagrangian {N : ℕ} (aDot cs csDot : ℝ) (cq cqDot : Fin N → ℂ)
    (q w : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) : ℂ :=
  (1 / 2 : ℂ) * ((csDot : ℂ) ^ 2 - (omegaShape ^ 2 : ℂ) * (cs : ℂ) ^ 2) + (Real.pi : ℂ) *
      ∑ i, (w i : ℂ) * (cqDot i * cqDot (σ i) - (omegaRad (q i) ^ 2 : ℂ) * cq i * cq (σ i)) +
    (cs : ℂ) ^ 2 * ∑ i, (w i : ℂ) * couplingFS (q i) * cq i + (cs : ℂ) * ∑ i, ∑ j, (w i : ℂ) *
      (w j : ℂ) * (couplingFSQ (q i) (q j) : ℂ) * cq i * cq j + (2 / 3 : ℂ) * (aDot : ℂ) ^ 2 +
    ((Real.pi / 4 * Real.sqrt (3 / 2) : ℝ) : ℂ) * (aDot : ℂ) ^ 2 * (cs : ℂ) + (aDot : ℂ) ^ 2 *
      ∑ i, (w i : ℂ) * couplingFAA (q i) * cq i + (aDot : ℂ) * ∑ i, (w i : ℂ) *
      (couplingFAS (q i) : ℂ) * ((csDot : ℂ) * cq i - (cs : ℂ) * cqDot i) + (aDot : ℂ) *
      ((∑ i, ∑ j, (w i : ℂ) * (w j : ℂ) * couplingFAReg (q i) (q j) * cqDot i * cq j) +
      ∑ i, (w i : ℂ) * couplingFADeltaCoeff (q i) * cqDot (σ i) * cq i)
theorem transRadiationLagrangian_def {N : ℕ} : transRadiationLagrangian (N := N) =
    fun (aDot cs csDot : ℝ) (cq cqDot : Fin N → ℂ) (q w : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) ↦
      (1 / 2 : ℂ) * ((csDot : ℂ) ^ 2 - (omegaShape ^ 2 : ℂ) * (cs : ℂ) ^ 2) + (Real.pi : ℂ) *
        ∑ i, (w i : ℂ) * (cqDot i * cqDot (σ i) - (omegaRad (q i) ^ 2 : ℂ) * cq i * cq (σ i)) +
        (cs : ℂ) ^ 2 * ∑ i, (w i : ℂ) * couplingFS (q i) * cq i + (cs : ℂ) * ∑ i, ∑ j,
        (w i : ℂ) * (w j : ℂ) * (couplingFSQ (q i) (q j) : ℂ) * cq i * cq j + (2 / 3 : ℂ) *
        (aDot : ℂ) ^ 2 + ((Real.pi / 4 * Real.sqrt (3 / 2) : ℝ) : ℂ) * (aDot : ℂ) ^ 2 * (cs : ℂ) +
        (aDot : ℂ) ^ 2 * ∑ i, (w i : ℂ) * couplingFAA (q i) * cq i + (aDot : ℂ) * ∑ i, (w i : ℂ) *
        (couplingFAS (q i) : ℂ) * ((csDot : ℂ) * cq i - (cs : ℂ) * cqDot i) + (aDot : ℂ) *
        ((∑ i, ∑ j, (w i : ℂ) * (w j : ℂ) * couplingFAReg (q i) (q j) * cqDot i * cq j) +
        ∑ i, (w i : ℂ) * couplingFADeltaCoeff (q i) * cqDot (σ i) * cq i) := by rfl
@[simp] theorem transRadiationLagrangian_apply {N : ℕ} (aDot cs csDot : ℝ)
    (cq cqDot : Fin N → ℂ) (q w : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    transRadiationLagrangian aDot cs csDot cq cqDot q w σ = (1 / 2 : ℂ) * ((csDot : ℂ) ^ 2 -
        (omegaShape ^ 2 : ℂ) * (cs : ℂ) ^ 2) + (Real.pi : ℂ) * ∑ i, (w i : ℂ) * (cqDot i *
        cqDot (σ i) - (omegaRad (q i) ^ 2 : ℂ) * cq i * cq (σ i)) + (cs : ℂ) ^ 2 * ∑ i,
        (w i : ℂ) * couplingFS (q i) * cq i + (cs : ℂ) * ∑ i, ∑ j, (w i : ℂ) * (w j : ℂ) *
        (couplingFSQ (q i) (q j) : ℂ) * cq i * cq j + (2 / 3 : ℂ) * (aDot : ℂ) ^ 2 +
        ((Real.pi / 4 * Real.sqrt (3 / 2) : ℝ) : ℂ) * (aDot : ℂ) ^ 2 * (cs : ℂ) + (aDot : ℂ) ^ 2 *
        ∑ i, (w i : ℂ) * couplingFAA (q i) * cq i + (aDot : ℂ) * ∑ i, (w i : ℂ) *
        (couplingFAS (q i) : ℂ) * ((csDot : ℂ) * cq i - (cs : ℂ) * cqDot i) + (aDot : ℂ) *
        ((∑ i, ∑ j, (w i : ℂ) * (w j : ℂ) * couplingFAReg (q i) (q j) * cqDot i * cq j) +
        ∑ i, (w i : ℂ) * couplingFADeltaCoeff (q i) * cqDot (σ i) * cq i) := by rfl

private lemma conj_perm_sum {N : ℕ} (f : Fin N → ℂ) (σ : Equiv.Perm (Fin N))
    (hf : ∀ i, starRingEnd ℂ (f i) = f (σ i)) : starRingEnd ℂ (∑ i, f i) = ∑ i, f i := by
  rw [map_sum]; simp_rw [hf]; exact Fintype.sum_equiv σ _ f fun _ ↦ rfl

private lemma conj_perm_dbl_sum {N : ℕ} (f : Fin N → Fin N → ℂ) (σ : Equiv.Perm (Fin N))
    (hf : ∀ i j, starRingEnd ℂ (f i j) = f (σ i) (σ j)) :
    starRingEnd ℂ (∑ i, ∑ j, f i j) = ∑ i, ∑ j, f i j := by
  simp_rw [map_sum, hf]
  exact (Fintype.sum_equiv σ _ (fun i ↦ ∑ j, f i (σ j)) fun _ ↦ rfl).trans
    (Finset.sum_congr rfl fun i _ ↦ Fintype.sum_equiv σ _ (fun j ↦ f i j) fun _ ↦ rfl)

/-- Reality of the discrete Lagrangian `(5.3)` under Hermitian symmetry `c_{-q} = c_q^*`. -/
theorem im_transRadiationLagrangian_eq_zero {N : ℕ} (aDot cs csDot : ℝ)
    {cq cqDot : Fin N → ℂ} {q w : Fin N → ℝ} {σ : Equiv.Perm (Fin N)}
    (hσ : ∀ i, σ (σ i) = i) (hq : ∀ i, q (σ i) = -q i) (hw : ∀ i, w (σ i) = w i)
    (hc : ∀ i, cq (σ i) = starRingEnd ℂ (cq i))
    (hcd : ∀ i, cqDot (σ i) = starRingEnd ℂ (cqDot i)) :
    (transRadiationLagrangian aDot cs csDot cq cqDot q w σ).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  have hc' (i) : starRingEnd ℂ (cq i) = cq (σ i) := (hc i).symm
  have hcd' (i) : starRingEnd ℂ (cqDot i) = cqDot (σ i) := (hcd i).symm
  rw [transRadiationLagrangian_apply]
  simp only [map_add, map_sub, map_mul, map_div₀, map_pow, map_ofNat, map_one, Complex.conj_ofReal,
    conj_perm_sum (fun i ↦ (w i : ℂ) * (cqDot i * cqDot (σ i) -
      (omegaRad (q i) ^ 2 : ℂ) * cq i * cq (σ i))) σ (fun i ↦ by
      simp only [map_mul, map_sub, map_pow, Complex.conj_ofReal, hcd', hc', hσ i, hw i, hq i,
        omegaRad_neg]),
    conj_perm_sum (fun i ↦ (w i : ℂ) * couplingFS (q i) * cq i) σ (fun i ↦ by
      simp only [map_mul, Complex.conj_ofReal, conj_couplingFS, hq i, couplingFS_neg, hc', hw i]),
    conj_perm_dbl_sum (fun i j ↦ (w i : ℂ) * (w j : ℂ) * (couplingFSQ (q i) (q j) : ℂ) *
      cq i * cq j) σ (fun i j ↦ by
      simp only [map_mul, Complex.conj_ofReal, hc', hw i, hw j, hq i, hq j, couplingFSQ_neg_neg]),
    conj_perm_sum (fun i ↦ (w i : ℂ) * couplingFAA (q i) * cq i) σ (fun i ↦ by
      simp only [map_mul, Complex.conj_ofReal, hw i, hc', hq i, ← couplingFAA_neg]),
    conj_perm_sum (fun i ↦ (w i : ℂ) * (couplingFAS (q i) : ℂ) *
      ((csDot : ℂ) * cq i - (cs : ℂ) * cqDot i)) σ (fun i ↦ by
      simp only [map_mul, map_sub, Complex.conj_ofReal, hw i, hq i, couplingFAS_neg, hc', hcd']),
    conj_perm_dbl_sum (fun i j ↦ (w i : ℂ) * (w j : ℂ) * couplingFAReg (q i) (q j) *
      cqDot i * cq j) σ (fun i j ↦ by
      simp only [map_mul, Complex.conj_ofReal, hw i, hw j, hq i, hq j, hcd', hc',
        ← couplingFAReg_neg_neg]),
    conj_perm_sum (fun i ↦ (w i : ℂ) * couplingFADeltaCoeff (q i) * cqDot (σ i) * cq i) σ
      (fun i ↦ by simp only [map_mul, Complex.conj_ofReal, hw i, hq i, hcd', hc', hσ i,
        ← couplingFADeltaCoeff_neg_conj])]

/-- Continuum effective translational–shape–radiation Lagrangian `(5.3)`. -/
noncomputable def transRadiationLagrangianCont (aDot cs csDot : ℝ) (cq cqDot : ℝ → ℂ) : ℂ :=
  (1 / 2 : ℂ) * ((csDot : ℂ) ^ 2 - (omegaShape ^ 2 : ℂ) * (cs : ℂ) ^ 2) + (Real.pi : ℂ) *
      (∫ q : ℝ, (cqDot q * cqDot (-q) - (omegaRad q ^ 2 : ℂ) * cq q * cq (-q))) +
    (cs : ℂ) ^ 2 * (∫ q : ℝ, couplingFS q * cq q) + (cs : ℂ) * (∫ q : ℝ, ∫ q' : ℝ,
      (couplingFSQ q q' : ℂ) * cq q * cq q') + (2 / 3 : ℂ) * (aDot : ℂ) ^ 2 +
    ((Real.pi / 4 * Real.sqrt (3 / 2) : ℝ) : ℂ) * (aDot : ℂ) ^ 2 * (cs : ℂ) + (aDot : ℂ) ^ 2 *
      (∫ q : ℝ, couplingFAA q * cq q) + (aDot : ℂ) * (∫ q : ℝ, (couplingFAS q : ℂ) *
      ((csDot : ℂ) * cq q - (cs : ℂ) * cqDot q)) + (aDot : ℂ) * ((∫ q : ℝ, ∫ q' : ℝ,
      couplingFAReg q q' * cqDot q * cq q') + ∫ q : ℝ, couplingFADeltaCoeff q * cqDot (-q) * cq q)
theorem transRadiationLagrangianCont_def : transRadiationLagrangianCont =
    fun (aDot cs csDot : ℝ) (cq cqDot : ℝ → ℂ) ↦ (1 / 2 : ℂ) * ((csDot : ℂ) ^ 2 - (omegaShape ^ 2 :
      ℂ) * (cs : ℂ) ^ 2) + (Real.pi : ℂ) * (∫ q : ℝ, (cqDot q * cqDot (-q) - (omegaRad q ^ 2 : ℂ) *
      cq q * cq (-q))) + (cs : ℂ) ^ 2 * (∫ q : ℝ, couplingFS q * cq q) + (cs : ℂ) * (∫ q : ℝ,
      ∫ q' : ℝ, (couplingFSQ q q' : ℂ) * cq q * cq q') + (2 / 3 : ℂ) * (aDot : ℂ) ^ 2 +
      ((Real.pi / 4 * Real.sqrt (3 / 2) : ℝ) : ℂ) * (aDot : ℂ) ^ 2 * (cs : ℂ) + (aDot : ℂ) ^ 2 *
      (∫ q : ℝ, couplingFAA q * cq q) + (aDot : ℂ) * (∫ q : ℝ, (couplingFAS q : ℂ) *
      ((csDot : ℂ) * cq q - (cs : ℂ) * cqDot q)) + (aDot : ℂ) * ((∫ q : ℝ, ∫ q' : ℝ,
      couplingFAReg q q' * cqDot q * cq q') +
        ∫ q : ℝ, couplingFADeltaCoeff q * cqDot (-q) * cq q) :=
  by rfl
@[simp] theorem transRadiationLagrangianCont_apply (aDot cs csDot : ℝ) (cq cqDot : ℝ → ℂ) :
    transRadiationLagrangianCont aDot cs csDot cq cqDot = (1 / 2 : ℂ) * ((csDot : ℂ) ^ 2 -
        (omegaShape ^ 2 : ℂ) * (cs : ℂ) ^ 2) + (Real.pi : ℂ) * (∫ q : ℝ, (cqDot q * cqDot (-q) -
        (omegaRad q ^ 2 : ℂ) * cq q * cq (-q))) + (cs : ℂ) ^ 2 * (∫ q : ℝ, couplingFS q * cq q) +
        (cs : ℂ) * (∫ q : ℝ, ∫ q' : ℝ, (couplingFSQ q q' : ℂ) * cq q * cq q') + (2 / 3 : ℂ) *
        (aDot : ℂ) ^ 2 + ((Real.pi / 4 * Real.sqrt (3 / 2) : ℝ) : ℂ) * (aDot : ℂ) ^ 2 * (cs : ℂ) +
        (aDot : ℂ) ^ 2 * (∫ q : ℝ, couplingFAA q * cq q) + (aDot : ℂ) * (∫ q : ℝ,
        (couplingFAS q : ℂ) * ((csDot : ℂ) * cq q - (cs : ℂ) * cqDot q)) + (aDot : ℂ) *
        ((∫ q : ℝ, ∫ q' : ℝ, couplingFAReg q q' * cqDot q * cq q') +
          ∫ q : ℝ, couplingFADeltaCoeff q * cqDot (-q) * cq q) := by rfl

/-- Exact discrepancy between literal `(5.3)` at `a'(t) = 0` and `(4.5)`: `(5.3)` omits the
cubic shape self-coupling `-(3π / 16) √(3/2) c_s^3`. -/
theorem transRadiationLagrangianCont_zero_aDot_sub_shape (cs csDot : ℝ) (cq cqDot : ℝ → ℂ) :
    transRadiationLagrangianCont 0 cs csDot cq cqDot -
        shapeRadiationLagrangianCont cs csDot cq cqDot =
      ((3 * Real.pi / 16 * Real.sqrt (3 / 2) : ℝ) : ℂ) * (cs : ℂ) ^ 3 := by
  rw [transRadiationLagrangianCont_apply, shapeRadiationLagrangianCont_apply]
  simp only [Complex.ofReal_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, add_zero]; ring

/-- Counterexample showing literal `(5.3)` at `a'(t) = 0` disagrees with `(4.5)` at
`c_s = 1, c_s' = 0, c_q = 0, c_q' = 0`. -/
theorem transRadiationLagrangianCont_zero_aDot_ne_shape :
    transRadiationLagrangianCont 0 1 0 (fun _ ↦ 0) (fun _ ↦ 0) ≠
      shapeRadiationLagrangianCont 1 0 (fun _ ↦ 0) (fun _ ↦ 0) := by
  intro h; have hd := transRadiationLagrangianCont_zero_aDot_sub_shape 1 0 (fun _ ↦ 0) (fun _ ↦ 0)
  rw [h, sub_self, Complex.ofReal_one, one_pow, mul_one] at hd
  have hre := congrArg Complex.re hd; rw [Complex.zero_re, Complex.ofReal_re] at hre
  linarith [show 0 < 3 * Real.pi / 16 * Real.sqrt (3 / 2) by positivity]

/-- Repaired continuum effective translational–shape–radiation Lagrangian `(5.3)`, restoring the
omitted cubic shape self-coupling
`-(3π / 16) √(3 / 2) c_s^3`. -/
noncomputable def transRadiationLagrangianContRepaired (aDot cs csDot : ℝ)
    (cq cqDot : ℝ → ℂ) : ℂ :=
  transRadiationLagrangianCont aDot cs csDot cq cqDot -
    ((3 * Real.pi / 16 * Real.sqrt (3 / 2) : ℝ) : ℂ) * (cs : ℂ) ^ 3
theorem transRadiationLagrangianContRepaired_def : transRadiationLagrangianContRepaired =
    fun (aDot cs csDot : ℝ) (cq cqDot : ℝ → ℂ) ↦
      transRadiationLagrangianCont aDot cs csDot cq cqDot -
        ((3 * Real.pi / 16 * Real.sqrt (3 / 2) : ℝ) : ℂ) * (cs : ℂ) ^ 3 := by rfl
@[simp] theorem transRadiationLagrangianContRepaired_apply (aDot cs csDot : ℝ)
    (cq cqDot : ℝ → ℂ) :
    transRadiationLagrangianContRepaired aDot cs csDot cq cqDot =
      transRadiationLagrangianCont aDot cs csDot cq cqDot -
        ((3 * Real.pi / 16 * Real.sqrt (3 / 2) : ℝ) : ℂ) * (cs : ℂ) ^ 3 := by rfl

/-- Setting `a'(t) = 0` in the repaired continuum Lagrangian `(5.3)` recovers the
shape–radiation effective Lagrangian `(4.5)` identically. -/
theorem transRadiationLagrangianContRepaired_zero_aDot (cs csDot : ℝ) (cq cqDot : ℝ → ℂ) :
    transRadiationLagrangianContRepaired 0 cs csDot cq cqDot =
      shapeRadiationLagrangianCont cs csDot cq cqDot := by
  rw [transRadiationLagrangianContRepaired_apply]
  linear_combination transRadiationLagrangianCont_zero_aDot_sub_shape cs csDot cq cqDot

/-! ## Section 2: Variational Euler–Lagrange Equations `(5.9)–(5.11)` -/

/-- Radiation-mode Euler–Lagrange residual `(5.9)` for mode `k`. -/
noncomputable def transRadELResidual {N : ℕ} (aDot aDdot cs csDot : ℝ)
    (cq cqDot cqDdot : Fin N → ℂ) (q w : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (k : Fin N) : ℂ :=
  cqDdot (σ k) + (omegaRad (q k) ^ 2 : ℂ) * cq (σ k) - (1 / (2 * (Real.pi : ℂ))) *
      (cs : ℂ) ^ 2 * couplingFS (q k) - (1 / (Real.pi : ℂ)) * (cs : ℂ) * ∑ j, (w j : ℂ) *
      (couplingFSQ (q k) (q j) : ℂ) * cq j - (1 / (2 * (Real.pi : ℂ))) * (aDot : ℂ) ^ 2 *
      couplingFAA (q k) - (1 / (2 * (Real.pi : ℂ))) * (aDdot : ℂ) * (couplingFAS (q k) : ℂ) *
      (cs : ℂ) - (1 / (Real.pi : ℂ)) * (aDot : ℂ) * (couplingFAS (q k) : ℂ) * (csDot : ℂ) +
    (1 / (2 * (Real.pi : ℂ))) * (aDot : ℂ) * ((∑ j, (w j : ℂ) * cqDot j *
      (couplingFAReg (q k) (q j) - couplingFAReg (q j) (q k))) + 2 * couplingFADeltaCoeff (-q k) *
      cqDot (σ k)) + (1 / (2 * (Real.pi : ℂ))) * (aDdot : ℂ) * ((∑ j, (w j : ℂ) *
        couplingFAReg (q k) (q j) * cq j) + couplingFADeltaCoeff (-q k) * cq (σ k))
theorem transRadELResidual_def {N : ℕ} : transRadELResidual (N := N) =
    fun (aDot aDdot cs csDot : ℝ) (cq cqDot cqDdot : Fin N → ℂ) (q w : Fin N → ℝ)
      (σ : Equiv.Perm (Fin N)) (k : Fin N) ↦ cqDdot (σ k) + (omegaRad (q k) ^ 2 : ℂ) * cq (σ k) -
      (1 / (2 * (Real.pi : ℂ))) * (cs : ℂ) ^ 2 * couplingFS (q k) - (1 / (Real.pi : ℂ)) * (cs : ℂ)
      * ∑ j, (w j : ℂ) * (couplingFSQ (q k) (q j) : ℂ) * cq j - (1 / (2 * (Real.pi : ℂ))) *
      (aDot : ℂ) ^ 2 * couplingFAA (q k) - (1 / (2 * (Real.pi : ℂ))) * (aDdot : ℂ) *
      (couplingFAS (q k) : ℂ) * (cs : ℂ) - (1 / (Real.pi : ℂ)) * (aDot : ℂ) *
      (couplingFAS (q k) : ℂ) * (csDot : ℂ) + (1 / (2 * (Real.pi : ℂ))) * (aDot : ℂ) * ((∑ j,
      (w j : ℂ) * cqDot j * (couplingFAReg (q k) (q j) - couplingFAReg (q j) (q k))) + 2 *
      couplingFADeltaCoeff (-q k) * cqDot (σ k)) + (1 / (2 * (Real.pi : ℂ))) * (aDdot : ℂ) *
      ((∑ j, (w j : ℂ) * couplingFAReg (q k) (q j) * cq j) + couplingFADeltaCoeff (-q k) *
        cq (σ k)) := by rfl
@[simp] theorem transRadELResidual_apply {N : ℕ} (aDot aDdot cs csDot : ℝ)
    (cq cqDot cqDdot : Fin N → ℂ) (q w : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (k : Fin N) :
    transRadELResidual aDot aDdot cs csDot cq cqDot cqDdot q w σ k = cqDdot (σ k) +
        (omegaRad (q k) ^ 2 : ℂ) * cq (σ k) - (1 / (2 * (Real.pi : ℂ))) * (cs : ℂ) ^ 2 *
        couplingFS (q k) - (1 / (Real.pi : ℂ)) * (cs : ℂ) * ∑ j, (w j : ℂ) * (couplingFSQ (q k)
        (q j) : ℂ) * cq j - (1 / (2 * (Real.pi : ℂ))) * (aDot : ℂ) ^ 2 * couplingFAA (q k) - (1 /
        (2 * (Real.pi : ℂ))) * (aDdot : ℂ) * (couplingFAS (q k) : ℂ) * (cs : ℂ) - (1 /
        (Real.pi : ℂ)) * (aDot : ℂ) * (couplingFAS (q k) : ℂ) * (csDot : ℂ) + (1 / (2 * (Real.pi :
        ℂ))) * (aDot : ℂ) * ((∑ j, (w j : ℂ) * cqDot j * (couplingFAReg (q k) (q j) -
        couplingFAReg (q j) (q k))) + 2 * couplingFADeltaCoeff (-q k) * cqDot (σ k)) + (1 / (2 *
        (Real.pi : ℂ))) * (aDdot : ℂ) * ((∑ j, (w j : ℂ) * couplingFAReg (q k) (q j) * cq j) +
        couplingFADeltaCoeff (-q k) * cq (σ k)) := by rfl

/-- Shape-mode Euler–Lagrange residual `(5.10)` for `N` modes. -/
noncomputable def transShapeELResidual {N : ℕ} (aDot aDdot cs csDdot : ℝ) (cq cqDot : Fin N → ℂ)
    (q w : Fin N → ℝ) : ℂ :=
  (csDdot : ℂ) + (omegaShape ^ 2 : ℂ) * (cs : ℂ) - 2 * (cs : ℂ) * ∑ i, (w i : ℂ) *
      couplingFS (q i) * cq i - ∑ i, ∑ j, (w i : ℂ) * (w j : ℂ) * (couplingFSQ (q i) (q j) : ℂ) *
      cq i * cq j - ((Real.pi / 4 * Real.sqrt (3 / 2) : ℝ) : ℂ) * (aDot : ℂ) ^ 2 +
    2 * (aDot : ℂ) * ∑ i, (w i : ℂ) * (couplingFAS (q i) : ℂ) * cqDot i +
    (aDdot : ℂ) * ∑ i, (w i : ℂ) * (couplingFAS (q i) : ℂ) * cq i
theorem transShapeELResidual_def {N : ℕ} : transShapeELResidual (N := N) =
    fun (aDot aDdot cs csDdot : ℝ) (cq cqDot : Fin N → ℂ) (q w : Fin N → ℝ) ↦ (csDdot : ℂ) +
      (omegaShape ^ 2 : ℂ) * (cs : ℂ) - 2 * (cs : ℂ) * ∑ i, (w i : ℂ) * couplingFS (q i) * cq i -
      ∑ i, ∑ j, (w i : ℂ) * (w j : ℂ) * (couplingFSQ (q i) (q j) : ℂ) * cq i * cq j - ((Real.pi /
      4 * Real.sqrt (3 / 2) : ℝ) : ℂ) * (aDot : ℂ) ^ 2 + 2 * (aDot : ℂ) * ∑ i, (w i : ℂ) *
      (couplingFAS (q i) : ℂ) * cqDot i + (aDdot : ℂ) * ∑ i, (w i : ℂ) * (couplingFAS (q i) : ℂ) *
      cq i := by rfl
@[simp] theorem transShapeELResidual_apply {N : ℕ} (aDot aDdot cs csDdot : ℝ)
    (cq cqDot : Fin N → ℂ) (q w : Fin N → ℝ) :
    transShapeELResidual aDot aDdot cs csDdot cq cqDot q w = (csDdot : ℂ) + (omegaShape ^ 2 : ℂ) *
      (cs : ℂ) - 2 * (cs : ℂ) * ∑ i, (w i : ℂ) * couplingFS (q i) * cq i - ∑ i, ∑ j, (w i : ℂ) *
      (w j : ℂ) * (couplingFSQ (q i) (q j) : ℂ) * cq i * cq j - ((Real.pi / 4 * Real.sqrt (3 / 2) :
      ℝ) : ℂ) * (aDot : ℂ) ^ 2 + 2 * (aDot : ℂ) * ∑ i, (w i : ℂ) * (couplingFAS (q i) : ℂ) *
      cqDot i + (aDdot : ℂ) * ∑ i, (w i : ℂ) * (couplingFAS (q i) : ℂ) * cq i := by rfl

/-- Zero-mode Euler–Lagrange residual `(5.11)` for `N` modes. -/
noncomputable def transZeroELResidual {N : ℕ} (aDot aDdot cs csDot csDdot : ℝ)
    (cq cqDot cqDdot : Fin N → ℂ) (q w : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) : ℂ :=
  (4 / 3 : ℂ) * (aDdot : ℂ) + ((Real.pi / 2 * Real.sqrt (3 / 2) : ℝ) : ℂ) *
      ((aDdot : ℂ) * (cs : ℂ) + (aDot : ℂ) * (csDot : ℂ)) + 2 * ∑ i, (w i : ℂ) *
      couplingFAA (q i) * ((aDdot : ℂ) * cq i + (aDot : ℂ) * cqDot i) + ∑ i, (w i : ℂ) *
      (couplingFAS (q i) : ℂ) * ((csDdot : ℂ) * cq i - (cs : ℂ) * cqDdot i) + (∑ i, ∑ j,
      (w i : ℂ) * (w j : ℂ) * couplingFAReg (q i) (q j) * (cqDdot i * cq j + cqDot i * cqDot j)) +
    ∑ i, (w i : ℂ) * couplingFADeltaCoeff (q i) * (cqDdot (σ i) * cq i + cqDot (σ i) * cqDot i)
theorem transZeroELResidual_def {N : ℕ} : transZeroELResidual (N := N) =
    fun (aDot aDdot cs csDot csDdot : ℝ) (cq cqDot cqDdot : Fin N → ℂ) (q w : Fin N → ℝ)
      (σ : Equiv.Perm (Fin N)) ↦ (4 / 3 : ℂ) * (aDdot : ℂ) + ((Real.pi / 2 * Real.sqrt (3 / 2) :
      ℝ) : ℂ) * ((aDdot : ℂ) * (cs : ℂ) + (aDot : ℂ) * (csDot : ℂ)) + 2 * ∑ i, (w i : ℂ) *
      couplingFAA (q i) * ((aDdot : ℂ) * cq i + (aDot : ℂ) * cqDot i) + ∑ i, (w i : ℂ) *
      (couplingFAS (q i) : ℂ) * ((csDdot : ℂ) * cq i - (cs : ℂ) * cqDdot i) + (∑ i, ∑ j,
      (w i : ℂ) * (w j : ℂ) * couplingFAReg (q i) (q j) * (cqDdot i * cq j + cqDot i * cqDot j)) +
      ∑ i, (w i : ℂ) * couplingFADeltaCoeff (q i) * (cqDdot (σ i) * cq i + cqDot (σ i) * cqDot i) :=
  by rfl
@[simp] theorem transZeroELResidual_apply {N : ℕ} (aDot aDdot cs csDot csDdot : ℝ)
    (cq cqDot cqDdot : Fin N → ℂ) (q w : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    transZeroELResidual aDot aDdot cs csDot csDdot cq cqDot cqDdot q w σ = (4 / 3 : ℂ) *
        (aDdot : ℂ) + ((Real.pi / 2 * Real.sqrt (3 / 2) : ℝ) : ℂ) * ((aDdot : ℂ) * (cs : ℂ) +
        (aDot : ℂ) * (csDot : ℂ)) + 2 * ∑ i, (w i : ℂ) * couplingFAA (q i) * ((aDdot : ℂ) * cq i +
        (aDot : ℂ) * cqDot i) + ∑ i, (w i : ℂ) * (couplingFAS (q i) : ℂ) * ((csDdot : ℂ) * cq i -
        (cs : ℂ) * cqDdot i) + (∑ i, ∑ j, (w i : ℂ) * (w j : ℂ) * couplingFAReg (q i) (q j) *
        (cqDdot i * cq j + cqDot i * cqDot j)) + ∑ i, (w i : ℂ) * couplingFADeltaCoeff (q i) *
        (cqDdot (σ i) * cq i + cqDot (σ i) * cqDot i) := by rfl

/-- Continuum radiation-mode Euler–Lagrange residual `(5.9)`. -/
noncomputable def transRadELResidualCont (aDot aDdot cs csDot : ℝ)
    (cq cqDot cqDdot : ℝ → ℂ) (q : ℝ) : ℂ :=
  cqDdot (-q) + (omegaRad q ^ 2 : ℂ) * cq (-q) - (1 / (2 * (Real.pi : ℂ))) * (cs : ℂ) ^ 2 *
      couplingFS q - (1 / (Real.pi : ℂ)) * (cs : ℂ) * (∫ q' : ℝ, (couplingFSQ q q' : ℂ) * cq q') -
    (1 / (2 * (Real.pi : ℂ))) * (aDot : ℂ) ^ 2 * couplingFAA q - (1 / (2 * (Real.pi : ℂ))) *
      (aDdot : ℂ) * (couplingFAS q : ℂ) * (cs : ℂ) - (1 / (Real.pi : ℂ)) * (aDot : ℂ) *
      (couplingFAS q : ℂ) * (csDot : ℂ) + (1 / (2 * (Real.pi : ℂ))) * (aDot : ℂ) *
      ((∫ q' : ℝ, cqDot q' * (couplingFAReg q q' - couplingFAReg q' q)) +
        2 * couplingFADeltaCoeff (-q) * cqDot (-q)) + (1 / (2 * (Real.pi : ℂ))) * (aDdot : ℂ) *
      ((∫ q' : ℝ, couplingFAReg q q' * cq q') + couplingFADeltaCoeff (-q) * cq (-q))
theorem transRadELResidualCont_def : transRadELResidualCont =
    fun (aDot aDdot cs csDot : ℝ) (cq cqDot cqDdot : ℝ → ℂ) (q : ℝ) ↦ cqDdot (-q) + (omegaRad q ^
      2 : ℂ) * cq (-q) - (1 / (2 * (Real.pi : ℂ))) * (cs : ℂ) ^ 2 * couplingFS q - (1 / (Real.pi :
      ℂ)) * (cs : ℂ) * (∫ q' : ℝ, (couplingFSQ q q' : ℂ) * cq q') - (1 / (2 * (Real.pi : ℂ))) *
      (aDot : ℂ) ^ 2 * couplingFAA q - (1 / (2 * (Real.pi : ℂ))) * (aDdot : ℂ) * (couplingFAS q :
      ℂ) * (cs : ℂ) - (1 / (Real.pi : ℂ)) * (aDot : ℂ) * (couplingFAS q : ℂ) * (csDot : ℂ) + (1 /
      (2 * (Real.pi : ℂ))) * (aDot : ℂ) * ((∫ q' : ℝ, cqDot q' * (couplingFAReg q q' - couplingFAReg
      q' q)) + 2 * couplingFADeltaCoeff (-q) * cqDot (-q)) + (1 / (2 * (Real.pi : ℂ))) *
      (aDdot : ℂ) * ((∫ q' : ℝ, couplingFAReg q q' * cq q') +
        couplingFADeltaCoeff (-q) * cq (-q)) :=
  by rfl
@[simp] theorem transRadELResidualCont_apply (aDot aDdot cs csDot : ℝ)
    (cq cqDot cqDdot : ℝ → ℂ) (q : ℝ) : transRadELResidualCont aDot aDdot cs csDot cq cqDot cqDdot q
    = cqDdot (-q) + (omegaRad q ^ 2 : ℂ) * cq (-q) - (1 / (2 * (Real.pi : ℂ))) * (cs : ℂ) ^ 2 *
      couplingFS q - (1 / (Real.pi : ℂ)) * (cs : ℂ) * (∫ q' : ℝ, (couplingFSQ q q' : ℂ) * cq q') -
      (1 / (2 * (Real.pi : ℂ))) * (aDot : ℂ) ^ 2 * couplingFAA q - (1 / (2 * (Real.pi : ℂ))) *
      (aDdot : ℂ) * (couplingFAS q : ℂ) * (cs : ℂ) - (1 / (Real.pi : ℂ)) * (aDot : ℂ) *
      (couplingFAS q : ℂ) * (csDot : ℂ) + (1 / (2 * (Real.pi : ℂ))) * (aDot : ℂ) * ((∫ q' : ℝ,
      cqDot q' * (couplingFAReg q q' - couplingFAReg q' q)) + 2 * couplingFADeltaCoeff (-q) *
      cqDot (-q)) + (1 / (2 * (Real.pi : ℂ))) * (aDdot : ℂ) * ((∫ q' : ℝ, couplingFAReg q q' *
      cq q') + couplingFADeltaCoeff (-q) * cq (-q)) := by rfl

/-- Continuum shape-mode Euler–Lagrange residual `(5.10)`. -/
noncomputable def transShapeELResidualCont (aDot aDdot cs csDdot : ℝ) (cq cqDot : ℝ → ℂ) : ℂ :=
  (csDdot : ℂ) + (omegaShape ^ 2 : ℂ) * (cs : ℂ) - 2 * (cs : ℂ) * (∫ q : ℝ, couplingFS q * cq q) -
    (∫ q : ℝ, ∫ q' : ℝ, (couplingFSQ q q' : ℂ) * cq q * cq q') -
    ((Real.pi / 4 * Real.sqrt (3 / 2) : ℝ) : ℂ) * (aDot : ℂ) ^ 2 +
    2 * (aDot : ℂ) * (∫ q : ℝ, (couplingFAS q : ℂ) * cqDot q) +
    (aDdot : ℂ) * ∫ q : ℝ, (couplingFAS q : ℂ) * cq q
theorem transShapeELResidualCont_def : transShapeELResidualCont =
    fun (aDot aDdot cs csDdot : ℝ) (cq cqDot : ℝ → ℂ) ↦ (csDdot : ℂ) + (omegaShape ^ 2 : ℂ) *
      (cs : ℂ) - 2 * (cs : ℂ) * (∫ q : ℝ, couplingFS q * cq q) - (∫ q : ℝ, ∫ q' : ℝ, (couplingFSQ
      q q' : ℂ) * cq q * cq q') - ((Real.pi / 4 * Real.sqrt (3 / 2) : ℝ) : ℂ) * (aDot : ℂ) ^ 2 +
      2 * (aDot : ℂ) * (∫ q : ℝ, (couplingFAS q : ℂ) * cqDot q) + (aDdot : ℂ) * ∫ q : ℝ,
      (couplingFAS q : ℂ) * cq q := by rfl
@[simp] theorem transShapeELResidualCont_apply (aDot aDdot cs csDdot : ℝ) (cq cqDot : ℝ → ℂ) :
    transShapeELResidualCont aDot aDdot cs csDdot cq cqDot = (csDdot : ℂ) + (omegaShape ^ 2 : ℂ) *
      (cs : ℂ) - 2 * (cs : ℂ) * (∫ q : ℝ, couplingFS q * cq q) - (∫ q : ℝ, ∫ q' : ℝ,
      (couplingFSQ q q' : ℂ) * cq q * cq q') - ((Real.pi / 4 * Real.sqrt (3 / 2) : ℝ) : ℂ) *
      (aDot : ℂ) ^ 2 + 2 * (aDot : ℂ) * (∫ q : ℝ, (couplingFAS q : ℂ) * cqDot q) + (aDdot : ℂ) *
      ∫ q : ℝ, (couplingFAS q : ℂ) * cq q := by rfl

/-- Continuum zero-mode Euler–Lagrange residual `(5.11)`. -/
noncomputable def transZeroELResidualCont (aDot aDdot cs csDot csDdot : ℝ)
    (cq cqDot cqDdot : ℝ → ℂ) : ℂ :=
  (4 / 3 : ℂ) * (aDdot : ℂ) + ((Real.pi / 2 * Real.sqrt (3 / 2) : ℝ) : ℂ) *
      ((aDdot : ℂ) * (cs : ℂ) + (aDot : ℂ) * (csDot : ℂ)) +
    2 * (∫ q : ℝ, couplingFAA q * ((aDdot : ℂ) * cq q + (aDot : ℂ) * cqDot q)) +
    (∫ q : ℝ, (couplingFAS q : ℂ) * ((csDdot : ℂ) * cq q - (cs : ℂ) * cqDdot q)) +
    (∫ q : ℝ, ∫ q' : ℝ, couplingFAReg q q' * (cqDdot q * cq q' + cqDot q * cqDot q')) +
    ∫ q : ℝ, couplingFADeltaCoeff q * (cqDdot (-q) * cq q + cqDot (-q) * cqDot q)
theorem transZeroELResidualCont_def : transZeroELResidualCont =
    fun (aDot aDdot cs csDot csDdot : ℝ) (cq cqDot cqDdot : ℝ → ℂ) ↦ (4 / 3 : ℂ) * (aDdot : ℂ) +
      ((Real.pi / 2 * Real.sqrt (3 / 2) : ℝ) : ℂ) * ((aDdot : ℂ) * (cs : ℂ) + (aDot : ℂ) * (csDot :
      ℂ)) + 2 * (∫ q : ℝ, couplingFAA q * ((aDdot : ℂ) * cq q + (aDot : ℂ) * cqDot q)) + (∫ q : ℝ,
      (couplingFAS q : ℂ) * ((csDdot : ℂ) * cq q - (cs : ℂ) * cqDdot q)) + (∫ q : ℝ, ∫ q' : ℝ,
      couplingFAReg q q' * (cqDdot q * cq q' + cqDot q * cqDot q')) + ∫ q : ℝ,
      couplingFADeltaCoeff q * (cqDdot (-q) * cq q + cqDot (-q) * cqDot q) := by rfl
@[simp] theorem transZeroELResidualCont_apply (aDot aDdot cs csDot csDdot : ℝ)
    (cq cqDot cqDdot : ℝ → ℂ) : transZeroELResidualCont aDot aDdot cs csDot csDdot cq cqDot cqDdot =
      (4 / 3 : ℂ) * (aDdot : ℂ) + ((Real.pi / 2 * Real.sqrt (3 / 2) : ℝ) : ℂ) * ((aDdot : ℂ) *
      (cs : ℂ) + (aDot : ℂ) * (csDot : ℂ)) + 2 * (∫ q : ℝ, couplingFAA q * ((aDdot : ℂ) * cq q +
      (aDot : ℂ) * cqDot q)) + (∫ q : ℝ, (couplingFAS q : ℂ) * ((csDdot : ℂ) * cq q - (cs : ℂ) *
      cqDdot q)) + (∫ q : ℝ, ∫ q' : ℝ, couplingFAReg q q' * (cqDdot q * cq q' + cqDot q *
      cqDot q')) + ∫ q : ℝ, couplingFADeltaCoeff q * (cqDdot (-q) * cq q +
      cqDot (-q) * cqDot q) := by rfl

private lemma hasDerivAt_deriv_c2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {t : ℝ} (hf : ContDiffAt ℝ 2 f t) : HasDerivAt (deriv f) (deriv (deriv f) t) t :=
  ((hf.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
private lemma hasDerivAt_c2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {t : ℝ} (hf : ContDiffAt ℝ 2 f t) : HasDerivAt f (deriv f t) t :=
  (hf.differentiableAt (by decide)).hasDerivAt
private lemma hasDerivAt_ofReal_c2 {f : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ 2 f t) :
    HasDerivAt (fun s : ℝ ↦ (f s : ℂ)) ((deriv f t : ℝ) : ℂ) t := (hasDerivAt_c2 hf).ofReal_comp
private lemma hasDerivAt_ofReal_deriv_c2 {f : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ 2 f t) :
    HasDerivAt (fun s : ℝ ↦ ((deriv f s : ℝ) : ℂ)) ((deriv (deriv f) t : ℝ) : ℂ) t :=
  (hasDerivAt_deriv_c2 hf).ofReal_comp
private lemma hasDerivAt_real_quad (c₀ c₁ c₂ : ℂ) (x : ℝ) :
    HasDerivAt (fun v : ℝ ↦ c₀ + c₁ * (v : ℂ) + c₂ * (v : ℂ) ^ 2) (c₁ + 2 * c₂ * (x : ℂ)) x :=
  have hid : HasDerivAt (fun v : ℝ ↦ (v : ℂ)) 1 x := (hasDerivAt_id x).ofReal_comp
  (((hasDerivAt_const x c₀).add (hid.const_mul c₁)).add ((hid.pow 2).const_mul c₂)).congr_deriv
    (by ring)
private lemma hasDerivAt_C_quad_zero (c₀ c₁ c₂ : ℂ) :
    HasDerivAt (fun z : ℂ ↦ c₀ + c₁ * z + c₂ * z ^ 2) c₁ 0 :=
  (((hasDerivAt_const (0 : ℂ) c₀).add ((hasDerivAt_id (0 : ℂ)).const_mul c₁)).add
    ((hasDerivAt_pow 2 (0 : ℂ)).const_mul c₂)).congr_deriv (by simp)

private lemma eulerLagrange1D_of_complex (L : ℝ × ℝ × ℝ → ℂ) (x : ℝ → ℝ) (t : ℝ) (p : ℝ → ℂ)
    (f r : ℂ) (hvel : ∀ s : ℝ, HasDerivAt (fun v : ℝ ↦ L (v, x s, s)) (p s) (deriv x s))
    (hpos : HasDerivAt (fun u : ℝ ↦ L (deriv x t, u, t)) f (x t)) (hmom : HasDerivAt p (f + r) t) :
    TauCeti.eulerLagrange1D (fun q ↦ (L q).re) x t = r.re := by
  have hm_fun : TauCeti.lagrangianMomentum (fun q ↦ (L q).re) x = Complex.reCLM ∘ p := by
    ext s; rw [TauCeti.lagrangianMomentum_def, TauCeti.lagrangianVelDeriv_def]
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (deriv x s) (hvel s)).deriv
  have hm_d := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hmom; rw [← hm_fun] at hm_d
  have hpos_re : HasDerivAt (fun u : ℝ ↦ (L (deriv x t, u, t)).re) f.re (x t) :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt (x t) hpos
  rw [TauCeti.eulerLagrange1D_def, TauCeti.lagrangianPosDeriv_def, hm_d.deriv, hpos_re.deriv,
    Complex.reCLM_apply, Complex.add_re]; ring

private lemma perm_ite_eq {N : ℕ} (σ : Equiv.Perm (Fin N)) (hσ : ∀ i, σ (σ i) = i) (k i : Fin N) :
    (if σ i = k then (1 : ℂ) else 0) = if i = σ k then 1 else 0 := by
  simp only [show σ i = k ↔ i = σ k from ⟨fun h ↦ by rw [← h, hσ], fun h ↦ by rw [h, hσ]⟩]
private lemma sum_mul_shift {N : ℕ} (b x : Fin N → ℂ) (k : Fin N) (z : ℂ) :
    (∑ i, b i * (x i + z * if i = k then 1 else 0)) = (∑ i, b i * x i) + b k * z := by
  simp [mul_add, Finset.sum_add_distrib]
private lemma sum_dbl_shift_fst {N : ℕ} (M : Fin N → Fin N → ℂ) (x y : Fin N → ℂ)
    (k : Fin N) (z : ℂ) : (∑ i, ∑ j, M i j * (x i + z * if i = k then 1 else 0) * y j) =
      (∑ i, ∑ j, M i j * x i * y j) + (∑ j, M k j * y j) * z := by
  simp_rw [show ∀ i j, M i j * (x i + z * if i = k then 1 else 0) * y j = M i j * x i * y j +
    (M i j * y j * if i = k then 1 else 0) * z from fun _ _ ↦ by ring, Finset.sum_add_distrib,
    ← Finset.sum_mul]
  simp
private lemma sum_dbl_shift_snd {N : ℕ} (M : Fin N → Fin N → ℂ) (x y : Fin N → ℂ)
    (k : Fin N) (z : ℂ) : (∑ i, ∑ j, M i j * x i * (y j + z * if j = k then 1 else 0)) =
      (∑ i, ∑ j, M i j * x i * y j) + (∑ i, M i k * x i) * z := by
  simp_rw [show ∀ i j, M i j * x i * (y j + z * if j = k then 1 else 0) = M i j * x i * y j +
    (M i j * x i * if j = k then 1 else 0) * z from fun _ _ ↦ by ring, Finset.sum_add_distrib,
    ← Finset.sum_mul]
  simp
private lemma sum_perm_shift {N : ℕ} (b x y : Fin N → ℂ) (σ : Equiv.Perm (Fin N))
    (hσ : ∀ i, σ (σ i) = i) (k : Fin N) (z : ℂ) :
    (∑ i, b i * (x (σ i) + z * if σ i = k then 1 else 0) * y i) =
      (∑ i, b i * x (σ i) * y i) + b (σ k) * y (σ k) * z := by
  simp_rw [perm_ite_eq σ hσ k, show ∀ i, b i * (x (σ i) + z * if i = σ k then 1 else 0) * y i =
    b i * x (σ i) * y i + (b i * y i * if i = σ k then 1 else 0) * z from fun _ ↦ by ring,
    Finset.sum_add_distrib, ← Finset.sum_mul]
  simp
private lemma sum_bilin_shift {N : ℕ} (c x : Fin N → ℂ) (σ : Equiv.Perm (Fin N))
    (hσ : ∀ i, σ (σ i) = i) (hc : ∀ i, c (σ i) = c i) (k : Fin N) (z : ℂ) :
    let e : Fin N → ℂ := fun i ↦ if i = k then 1 else 0
    (∑ i, c i * (x i + z * e i) * (x (σ i) + z * e (σ i))) = (∑ i, c i * x i * x (σ i)) +
      (2 * c k * x (σ k)) * z + (∑ i, c i * e i * e (σ i)) * z ^ 2 := by
  intro e; have heσ (i : Fin N) : e (σ i) = if i = σ k then 1 else 0 := perm_ite_eq σ hσ k i
  simp_rw [show ∀ i, c i * (x i + z * e i) * (x (σ i) + z * e (σ i)) = c i * x i * x (σ i) +
    (c i * e i * x (σ i) + c i * x i * e (σ i)) * z + (c i * e i * e (σ i)) * z ^ 2 from
    fun _ ↦ by ring, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [Finset.sum_add_distrib, show (∑ i, c i * e i * x (σ i)) = c k * x (σ k) by simp [e],
    show (∑ i, c i * x i * e (σ i)) = c k * x (σ k) by simp_rw [heσ]; simp [hc k] ]; ring
private lemma sum_sym_quad_shift {N : ℕ} (K : Fin N → Fin N → ℂ)
    (hK : ∀ i j, K i j = K j i) (x : Fin N → ℂ) (k : Fin N) (u : ℂ) :
    let e : Fin N → ℂ := fun i ↦ if i = k then 1 else 0
    (∑ i, ∑ j, K i j * (x i + u * e i) * (x j + u * e j)) = (∑ i, ∑ j, K i j * x i * x j) +
      (2 * ∑ j, K k j * x j) * u + (∑ i, ∑ j, K i j * e i * e j) * u ^ 2 := by
  intro e
  simp_rw [show ∀ i j, K i j * (x i + u * e i) * (x j + u * e j) = K i j * x i * x j +
    (K i j * e i * x j + K i j * x i * e j) * u + (K i j * e i * e j) * u ^ 2 from
    fun _ _ ↦ by ring, Finset.sum_add_distrib, ← Finset.sum_mul]
  have s2 : (∑ i, ∑ j, K i j * x i * e j) = ∑ j, K k j * x j := by
    simp only [e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hK i k]
  simp_rw [Finset.sum_add_distrib]; rw [show (∑ i, ∑ j, K i j * e i * x j) = ∑ j, K k j * x j by
    simp [e], s2]; ring

/-- Exact radiation-mode variational derivatives of `transRadiationLagrangian` under a symmetric
`N`-mode discretization, yielding `(5.9)`. -/
theorem eulerLagrange_transRad_variation {N : ℕ} (a cs : ℝ → ℝ) (cq : Fin N → ℝ → ℂ)
    (q w : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (hσ : ∀ i, σ (σ i) = i)
    (hq : ∀ i, q (σ i) = -q i) (hw : ∀ i, w (σ i) = w i) (k : Fin N) {t : ℝ}
    (ha : ContDiffAt ℝ 2 a t) (hcs : ContDiffAt ℝ 2 cs t)
    (hcq : ∀ i, ContDiffAt ℝ 2 (cq i) t) :
    let e : Fin N → ℂ := fun i ↦ if i = k then 1 else 0
    let pRad : ℝ → ℂ := fun s ↦ (w k : ℂ) * (2 * (Real.pi : ℂ) * deriv (cq (σ k)) s -
      ((deriv a s : ℝ) : ℂ) * (couplingFAS (q k) : ℂ) * (cs s : ℂ) +
      ((deriv a s : ℝ) : ℂ) * ((∑ j, (w j : ℂ) * couplingFAReg (q k) (q j) * cq j s) +
        couplingFADeltaCoeff (-q k) * cq (σ k) s))
    let fRad : ℂ := (w k : ℂ) * (-2 * (Real.pi : ℂ) * (omegaRad (q k) ^ 2 : ℂ) * cq (σ k) t +
      (cs t : ℂ) ^ 2 * couplingFS (q k) + 2 * (cs t : ℂ) * ∑ j, (w j : ℂ) *
      (couplingFSQ (q k) (q j) : ℂ) * cq j t + ((deriv a t : ℝ) : ℂ) ^ 2 * couplingFAA (q k) +
      ((deriv a t : ℝ) : ℂ) * (couplingFAS (q k) : ℂ) * ((deriv cs t : ℝ) : ℂ) +
      ((deriv a t : ℝ) : ℂ) * ((∑ j, (w j : ℂ) * couplingFAReg (q j) (q k) * deriv (cq j) t) +
        couplingFADeltaCoeff (q k) * deriv (cq (σ k)) t))
    HasDerivAt (fun v : ℂ ↦ transRadiationLagrangian (deriv a t) (cs t) (deriv cs t)
        (fun i ↦ cq i t) (fun i ↦ deriv (cq i) t + v * e i) q w σ) (pRad t) 0 ∧
      HasDerivAt (fun u : ℂ ↦ transRadiationLagrangian (deriv a t) (cs t) (deriv cs t)
        (fun i ↦ cq i t + u * e i) (fun i ↦ deriv (cq i) t) q w σ) fRad 0 ∧
      HasDerivAt pRad (fRad + 2 * (Real.pi : ℂ) * (w k : ℂ) *
        transRadELResidual (deriv a t) (deriv (deriv a) t) (cs t) (deriv cs t)
          (fun i ↦ cq i t) (fun i ↦ deriv (cq i) t) (fun i ↦ deriv (deriv (cq i)) t)
          q w σ k) t := by
  intro e pRad fRad; refine ⟨?_, ?_, ?_⟩
  · rw [show (fun v : ℂ ↦ transRadiationLagrangian (deriv a t) (cs t) (deriv cs t)
          (fun i ↦ cq i t) (fun i ↦ deriv (cq i) t + v * e i) q w σ) = fun v : ℂ ↦
        transRadiationLagrangian (deriv a t) (cs t) (deriv cs t) (fun i ↦ cq i t)
          (fun i ↦ deriv (cq i) t) q w σ + pRad t * v + ((Real.pi : ℂ) * ∑ i, (w i : ℂ) * e i *
          e (σ i)) * v ^ 2 from funext fun v ↦ by
        simp only [transRadiationLagrangian_apply]
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← mul_assoc]
        rw [sum_bilin_shift (fun i ↦ (w i : ℂ)) (fun i ↦ deriv (cq i) t) σ hσ (fun i ↦ by
            rw [hw i]) k v,
          sum_mul_shift (fun i ↦ (w i : ℂ) * (couplingFAS (q i) : ℂ) * (cs t : ℂ))
            (fun i ↦ deriv (cq i) t) k v,
          sum_dbl_shift_fst (fun i j ↦ (w i : ℂ) * (w j : ℂ) * couplingFAReg (q i) (q j))
            (fun i ↦ deriv (cq i) t) (fun j ↦ cq j t) k v,
          sum_perm_shift (fun i ↦ (w i : ℂ) * couplingFADeltaCoeff (q i)) (fun i ↦ deriv (cq i) t)
            (fun i ↦ cq i t) σ hσ k v, hw k, hq k]
        dsimp only [pRad, e]; simp only [mul_add, add_mul, mul_sub, sub_mul]
        simp_rw [mul_assoc, ← Finset.mul_sum]; ring]
    exact hasDerivAt_C_quad_zero _ _ _
  · let K (i j : Fin N) : ℂ := (w i : ℂ) * (w j : ℂ) * (couplingFSQ (q i) (q j) : ℂ)
    rw [show (fun u : ℂ ↦ transRadiationLagrangian (deriv a t) (cs t) (deriv cs t)
          (fun i ↦ cq i t + u * e i) (fun i ↦ deriv (cq i) t) q w σ) = fun u : ℂ ↦
        transRadiationLagrangian (deriv a t) (cs t) (deriv cs t) (fun i ↦ cq i t)
          (fun i ↦ deriv (cq i) t) q w σ + fRad * u + (-(Real.pi : ℂ) * ∑ i, (w i : ℂ) *
          (omegaRad (q i) ^ 2 : ℂ) * e i * e (σ i) + (cs t : ℂ) * ∑ i, ∑ j, K i j * e i * e j) *
          u ^ 2 from funext fun u ↦ by
        simp only [transRadiationLagrangian_apply]
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← mul_assoc]
        rw [sum_bilin_shift (fun i ↦ (w i : ℂ) * (omegaRad (q i) ^ 2 : ℂ)) (fun i ↦ cq i t) σ hσ
            (fun i ↦ by rw [hw i, hq i, omegaRad_neg]) k u,
          sum_mul_shift (fun i ↦ (w i : ℂ) * couplingFS (q i)) (fun i ↦ cq i t) k u,
          sum_sym_quad_shift K (fun i j ↦ by dsimp only [K]; rw [couplingFSQ_symm]; ring)
            (fun i ↦ cq i t) k u,
          sum_mul_shift (fun i ↦ (w i : ℂ) * couplingFAA (q i)) (fun i ↦ cq i t) k u,
          sum_mul_shift (fun i ↦ (w i : ℂ) * (couplingFAS (q i) : ℂ) * ((deriv cs t : ℝ) : ℂ))
            (fun i ↦ cq i t) k u,
          sum_dbl_shift_snd (fun i j ↦ (w i : ℂ) * (w j : ℂ) * couplingFAReg (q i) (q j))
            (fun i ↦ deriv (cq i) t) (fun j ↦ cq j t) k u,
          sum_mul_shift (fun i ↦ (w i : ℂ) * couplingFADeltaCoeff (q i) * deriv (cq (σ i)) t)
            (fun i ↦ cq i t) k u]
        dsimp only [K, fRad, e]; simp only [mul_add, add_mul, mul_sub]
        have hw1 : (∑ j, (w k : ℂ) * (w j : ℂ) * (couplingFSQ (q k) (q j) : ℂ) * cq j t) =
            (w k : ℂ) * ∑ j, (w j : ℂ) * (couplingFSQ (q k) (q j) : ℂ) * cq j t := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        have hw2 : (∑ i, (w i : ℂ) * (w k : ℂ) * couplingFAReg (q i) (q k) * deriv (cq i) t) =
            (w k : ℂ) * ∑ i, (w i : ℂ) * couplingFAReg (q i) (q k) * deriv (cq i) t := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hw1, hw2]; ring]
    exact hasDerivAt_C_quad_zero _ _ _
  · have hsum_d := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      (hasDerivAt_c2 (hcq j)).const_mul ((w j : ℂ) * couplingFAReg (q k) (q j))
    have h1 := (hasDerivAt_deriv_c2 (hcq (σ k))).const_mul (2 * (Real.pi : ℂ))
    have h2 := ((hasDerivAt_ofReal_deriv_c2 ha).mul_const (couplingFAS (q k) : ℂ)).mul
      (hasDerivAt_ofReal_c2 hcs)
    have h3 := (hasDerivAt_ofReal_deriv_c2 ha).mul
      (hsum_d.add ((hasDerivAt_c2 (hcq (σ k))).const_mul (couplingFADeltaCoeff (-q k))))
    refine (((h1.sub h2).add h3).const_mul (w k : ℂ)).congr_deriv ?_
    have hdel : couplingFADeltaCoeff (q k) = -couplingFADeltaCoeff (-q k) := by
      simp [couplingFADeltaCoeff_apply]
    have hreg : (∑ j, (w j : ℂ) * deriv (cq j) t * (couplingFAReg (q k) (q j) -
          couplingFAReg (q j) (q k))) = (∑ j, (w j : ℂ) * couplingFAReg (q k) (q j) *
          deriv (cq j) t) - ∑ j, (w j : ℂ) * couplingFAReg (q j) (q k) * deriv (cq j) t := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    dsimp only [fRad, Pi.add_apply]; rw [transRadELResidual_apply, hreg, hdel]
    field_simp [(by exact_mod_cast Real.pi_ne_zero : (Real.pi : ℂ) ≠ 0)]; ring

/-- Real-valued 1D shape-mode reduced Lagrangian `(5.3)` for `TauCeti.eulerLagrange1D`. -/
noncomputable def transShapeReducedLagrangian {N : ℕ} (a : ℝ → ℝ) (cq : Fin N → ℝ → ℂ)
    (q w : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (v u s : ℝ) : ℝ :=
  (transRadiationLagrangian (deriv a s) u v (fun i ↦ cq i s) (fun i ↦ deriv (cq i) s) q w σ).re
theorem transShapeReducedLagrangian_def {N : ℕ} (a : ℝ → ℝ) (cq : Fin N → ℝ → ℂ)
    (q w : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) : transShapeReducedLagrangian a cq q w σ =
    fun v u s ↦ (transRadiationLagrangian (deriv a s) u v (fun i ↦ cq i s)
      (fun i ↦ deriv (cq i) s) q w σ).re := by rfl
@[simp] theorem transShapeReducedLagrangian_apply {N : ℕ} (a : ℝ → ℝ) (cq : Fin N → ℝ → ℂ)
    (q w : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (v u s : ℝ) :
    transShapeReducedLagrangian a cq q w σ v u s = (transRadiationLagrangian (deriv a s) u v
      (fun i ↦ cq i s) (fun i ↦ deriv (cq i) s) q w σ).re := by rfl

/-- Exact shape-mode variational derivatives of `transRadiationLagrangian` and
`TauCeti.eulerLagrange1D` bridge, yielding `(5.10)`. -/
theorem eulerLagrange_transShape_variation {N : ℕ} (a cs : ℝ → ℝ) (cq : Fin N → ℝ → ℂ)
    (q w : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) {t : ℝ} (ha : ContDiffAt ℝ 2 a t)
    (hcs : ContDiffAt ℝ 2 cs t) (hcq : ∀ i, ContDiffAt ℝ 2 (cq i) t) :
    let pShape : ℝ → ℂ := fun s ↦ ((deriv cs s : ℝ) : ℂ) +
      ((deriv a s : ℝ) : ℂ) * ∑ i, (w i : ℂ) * (couplingFAS (q i) : ℂ) * cq i s
    let fShape : ℂ := -(omegaShape ^ 2 : ℂ) * (cs t : ℂ) + 2 * (cs t : ℂ) * ∑ i, (w i : ℂ) *
      couplingFS (q i) * cq i t + ∑ i, ∑ j, (w i : ℂ) * (w j : ℂ) * (couplingFSQ (q i) (q j) : ℂ) *
      cq i t * cq j t + ((Real.pi / 4 * Real.sqrt (3 / 2) : ℝ) : ℂ) * ((deriv a t : ℝ) : ℂ) ^ 2 -
      ((deriv a t : ℝ) : ℂ) * ∑ i, (w i : ℂ) * (couplingFAS (q i) : ℂ) * deriv (cq i) t
    HasDerivAt (fun v : ℝ ↦ transRadiationLagrangian (deriv a t) (cs t) v (fun i ↦ cq i t)
        (fun i ↦ deriv (cq i) t) q w σ) (pShape t) (deriv cs t) ∧
      HasDerivAt (fun u : ℝ ↦ transRadiationLagrangian (deriv a t) u (deriv cs t) (fun i ↦ cq i t)
        (fun i ↦ deriv (cq i) t) q w σ) fShape (cs t) ∧
      HasDerivAt pShape (fShape + transShapeELResidual (deriv a t) (deriv (deriv a) t) (cs t)
        (deriv (deriv cs) t) (fun i ↦ cq i t) (fun i ↦ deriv (cq i) t) q w) t ∧
      TauCeti.eulerLagrange1D (fun (v, u, s) ↦ transShapeReducedLagrangian a cq q w σ v u s)
        cs t = (transShapeELResidual (deriv a t) (deriv (deriv a) t) (cs t) (deriv (deriv cs) t)
          (fun i ↦ cq i t) (fun i ↦ deriv (cq i) t) q w).re := by
  intro pShape fShape
  have hfas (s : ℝ) (x y : ℂ) : (∑ i, (w i : ℂ) * (couplingFAS (q i) : ℂ) *
      (x * cq i s - y * deriv (cq i) s)) = x * (∑ i, (w i : ℂ) * (couplingFAS (q i) : ℂ) *
      cq i s) - y * (∑ i, (w i : ℂ) * (couplingFAS (q i) : ℂ) * deriv (cq i) s) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ x, mul_left_comm _ y,
      ← Finset.mul_sum]
  have hvel (s : ℝ) : HasDerivAt (fun v : ℝ ↦ transRadiationLagrangian (deriv a s) (cs s) v
      (fun i ↦ cq i s) (fun i ↦ deriv (cq i) s) q w σ) (pShape s) (deriv cs s) := by
    let c₁ := ((deriv a s : ℝ) : ℂ) * ∑ i, (w i : ℂ) * (couplingFAS (q i) : ℂ) * cq i s
    rw [show (fun v : ℝ ↦ transRadiationLagrangian (deriv a s) (cs s) v (fun i ↦ cq i s)
        (fun i ↦ deriv (cq i) s) q w σ) = fun v : ℝ ↦ transRadiationLagrangian (deriv a s) (cs s)
        0 (fun i ↦ cq i s) (fun i ↦ deriv (cq i) s) q w σ + c₁ * (v : ℂ) +
        (1 / 2 : ℂ) * (v : ℂ) ^ 2 from funext fun v ↦ by
      simp only [transRadiationLagrangian_apply, c₁]; rw [hfas, hfas]
      simp only [Complex.ofReal_zero, zero_pow (by decide : 2 ≠ 0), zero_mul]; ring]
    exact (hasDerivAt_real_quad _ c₁ _ _).congr_deriv (by dsimp only [pShape, c₁]; ring)
  have hpos : HasDerivAt (fun u : ℝ ↦ transRadiationLagrangian (deriv a t) u (deriv cs t)
      (fun i ↦ cq i t) (fun i ↦ deriv (cq i) t) q w σ) fShape (cs t) := by
    let S₁ := ∑ i, (w i : ℂ) * couplingFS (q i) * cq i t
    let c₁ := (∑ i, ∑ j, (w i : ℂ) * (w j : ℂ) * (couplingFSQ (q i) (q j) : ℂ) * cq i t *
        cq j t) + ((Real.pi / 4 * Real.sqrt (3 / 2) : ℝ) : ℂ) * ((deriv a t : ℝ) : ℂ) ^ 2 -
      ((deriv a t : ℝ) : ℂ) * ∑ i, (w i : ℂ) * (couplingFAS (q i) : ℂ) * deriv (cq i) t
    rw [show (fun u : ℝ ↦ transRadiationLagrangian (deriv a t) u (deriv cs t) (fun i ↦ cq i t)
          (fun i ↦ deriv (cq i) t) q w σ) = fun u : ℝ ↦ transRadiationLagrangian (deriv a t) 0
        (deriv cs t) (fun i ↦ cq i t) (fun i ↦ deriv (cq i) t) q w σ + c₁ * (u : ℂ) +
        (S₁ - (1 / 2 : ℂ) * (omegaShape ^ 2 : ℂ)) * (u : ℂ) ^ 2 from funext fun u ↦ by
      simp only [transRadiationLagrangian_apply, c₁, S₁]; rw [hfas, hfas]
      simp only [Complex.ofReal_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul]; ring]
    exact (hasDerivAt_real_quad _ c₁ _ _).congr_deriv (by dsimp only [fShape, c₁, S₁]; ring)
  have hmom : HasDerivAt pShape (fShape + transShapeELResidual (deriv a t) (deriv (deriv a) t)
      (cs t) (deriv (deriv cs) t) (fun i ↦ cq i t) (fun i ↦ deriv (cq i) t) q w) t := by
    refine ((hasDerivAt_ofReal_deriv_c2 hcs).add ((hasDerivAt_ofReal_deriv_c2 ha).mul
      (HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_c2 (hcq i)).const_mul _))).congr_deriv ?_
    dsimp only [fShape]; rw [transShapeELResidual_apply]; ring
  exact ⟨hvel t, hpos, hmom, eulerLagrange1D_of_complex (fun (v, u, s) ↦
    transRadiationLagrangian (deriv a s) u v (fun i ↦ cq i s) (fun i ↦ deriv (cq i) s) q w σ)
    cs t pShape fShape _ hvel hpos hmom⟩

/-- Real-valued 1D translational-mode reduced Lagrangian `(5.3)` for `TauCeti.eulerLagrange1D`. -/
noncomputable def transZeroReducedLagrangian {N : ℕ} (cs : ℝ → ℝ) (cq : Fin N → ℝ → ℂ)
    (q w : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (v _ s : ℝ) : ℝ :=
  (transRadiationLagrangian v (cs s) (deriv cs s) (fun i ↦ cq i s)
    (fun i ↦ deriv (cq i) s) q w σ).re
theorem transZeroReducedLagrangian_def {N : ℕ} (cs : ℝ → ℝ) (cq : Fin N → ℝ → ℂ)
    (q w : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) : transZeroReducedLagrangian cs cq q w σ =
    fun v _ s ↦ (transRadiationLagrangian v (cs s) (deriv cs s) (fun i ↦ cq i s)
      (fun i ↦ deriv (cq i) s) q w σ).re := by rfl
@[simp] theorem transZeroReducedLagrangian_apply {N : ℕ} (cs : ℝ → ℝ) (cq : Fin N → ℝ → ℂ)
    (q w : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (v u s : ℝ) :
    transZeroReducedLagrangian cs cq q w σ v u s = (transRadiationLagrangian v (cs s) (deriv cs s)
      (fun i ↦ cq i s) (fun i ↦ deriv (cq i) s) q w σ).re := by rfl

/-- Exact translational zero-mode variational derivatives of `transRadiationLagrangian` and
`TauCeti.eulerLagrange1D` bridge, yielding `(5.11)`. -/
theorem eulerLagrange_transZero_variation {N : ℕ} (a cs : ℝ → ℝ) (cq : Fin N → ℝ → ℂ)
    (q w : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) {t : ℝ} (ha : ContDiffAt ℝ 2 a t)
    (hcs : ContDiffAt ℝ 2 cs t) (hcq : ∀ i, ContDiffAt ℝ 2 (cq i) t) :
    let pZero : ℝ → ℂ := fun s ↦ (4 / 3 : ℂ) * ((deriv a s : ℝ) : ℂ) +
      ((Real.pi / 2 * Real.sqrt (3 / 2) : ℝ) : ℂ) * ((deriv a s : ℝ) : ℂ) * (cs s : ℂ) +
      2 * ((deriv a s : ℝ) : ℂ) * ∑ i, (w i : ℂ) * couplingFAA (q i) * cq i s +
      ∑ i, (w i : ℂ) * (couplingFAS (q i) : ℂ) * (((deriv cs s : ℝ) : ℂ) * cq i s -
        (cs s : ℂ) * deriv (cq i) s) + (∑ i, ∑ j, (w i : ℂ) * (w j : ℂ) *
        couplingFAReg (q i) (q j) * deriv (cq i) s * cq j s) +
      ∑ i, (w i : ℂ) * couplingFADeltaCoeff (q i) * deriv (cq (σ i)) s * cq i s
    HasDerivAt (fun v : ℝ ↦ transRadiationLagrangian v (cs t) (deriv cs t) (fun i ↦ cq i t)
        (fun i ↦ deriv (cq i) t) q w σ) (pZero t) (deriv a t) ∧
      HasDerivAt (fun _ : ℝ ↦ transRadiationLagrangian (deriv a t) (cs t) (deriv cs t)
        (fun i ↦ cq i t) (fun i ↦ deriv (cq i) t) q w σ) 0 (a t) ∧
      HasDerivAt pZero (transZeroELResidual (deriv a t) (deriv (deriv a) t) (cs t) (deriv cs t)
        (deriv (deriv cs) t) (fun i ↦ cq i t) (fun i ↦ deriv (cq i) t)
        (fun i ↦ deriv (deriv (cq i)) t) q w σ) t ∧
      TauCeti.eulerLagrange1D (fun (v, u, s) ↦ transZeroReducedLagrangian cs cq q w σ v u s)
        a t = (transZeroELResidual (deriv a t) (deriv (deriv a) t) (cs t) (deriv cs t)
          (deriv (deriv cs) t) (fun i ↦ cq i t) (fun i ↦ deriv (cq i) t)
          (fun i ↦ deriv (deriv (cq i)) t) q w σ).re := by
  intro pZero
  have hpi : ((Real.pi / 2 * Real.sqrt (3 / 2) : ℝ) : ℂ) =
      2 * ((Real.pi / 4 * Real.sqrt (3 / 2) : ℝ) : ℂ) := by push_cast; ring
  have hvel (s : ℝ) : HasDerivAt (fun v : ℝ ↦ transRadiationLagrangian v (cs s) (deriv cs s)
      (fun i ↦ cq i s) (fun i ↦ deriv (cq i) s) q w σ) (pZero s) (deriv a s) := by
    let c₂ := (2 / 3 : ℂ) + ((Real.pi / 4 * Real.sqrt (3 / 2) : ℝ) : ℂ) * (cs s : ℂ) +
      ∑ i, (w i : ℂ) * couplingFAA (q i) * cq i s
    let c₁ := (∑ i, (w i : ℂ) * (couplingFAS (q i) : ℂ) * (((deriv cs s : ℝ) : ℂ) * cq i s -
        (cs s : ℂ) * deriv (cq i) s)) + (∑ i, ∑ j, (w i : ℂ) * (w j : ℂ) *
        couplingFAReg (q i) (q j) * deriv (cq i) s * cq j s) +
      ∑ i, (w i : ℂ) * couplingFADeltaCoeff (q i) * deriv (cq (σ i)) s * cq i s
    rw [show (fun v : ℝ ↦ transRadiationLagrangian v (cs s) (deriv cs s) (fun i ↦ cq i s)
          (fun i ↦ deriv (cq i) s) q w σ) = fun v : ℝ ↦ transRadiationLagrangian 0 (cs s)
        (deriv cs s) (fun i ↦ cq i s) (fun i ↦ deriv (cq i) s) q w σ + c₁ * (v : ℂ) +
        c₂ * (v : ℂ) ^ 2 from funext fun v ↦ by simp only [transRadiationLagrangian_apply, c₂, c₁,
      Complex.ofReal_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, add_zero]; ring]
    exact (hasDerivAt_real_quad _ c₁ c₂ (deriv a s)).congr_deriv
      (by dsimp only [pZero, c₂, c₁]; rw [hpi]; ring)
  have hpos := hasDerivAt_const (a t) (transRadiationLagrangian (deriv a t) (cs t) (deriv cs t)
    (fun i ↦ cq i t) (fun i ↦ deriv (cq i) t) q w σ)
  have hmom : HasDerivAt pZero (transZeroELResidual (deriv a t) (deriv (deriv a) t)
      (cs t) (deriv cs t) (deriv (deriv cs) t) (fun i ↦ cq i t) (fun i ↦ deriv (cq i) t)
      (fun i ↦ deriv (deriv (cq i)) t) q w σ) t := by
    have had := hasDerivAt_ofReal_deriv_c2 ha; have hcs0 := hasDerivAt_ofReal_c2 hcs
    have h2 := ((had.const_mul ((Real.pi / 2 * Real.sqrt (3 / 2) : ℝ) : ℂ)).mul hcs0).congr_deriv
      (by ring : _ = ((Real.pi / 2 * Real.sqrt (3 / 2) : ℝ) : ℂ) *
        (((deriv (deriv a) t : ℝ) : ℂ) * (cs t : ℂ) + ((deriv a t : ℝ) : ℂ) * ((deriv cs t : ℝ) :
        ℂ)))
    have h3 : HasDerivAt (fun s : ℝ ↦ 2 * ((deriv a s : ℝ) : ℂ) *
          ∑ i, (w i : ℂ) * couplingFAA (q i) * cq i s) (2 * ∑ i, (w i : ℂ) * couplingFAA (q i) *
          (((deriv (deriv a) t : ℝ) : ℂ) * cq i t + ((deriv a t : ℝ) : ℂ) * deriv (cq i) t)) t := by
      refine ((had.const_mul (2 : ℂ)).mul (HasDerivAt.fun_sum fun i _ ↦
        (hasDerivAt_c2 (hcq i)).const_mul _)).congr_deriv ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h4 : HasDerivAt (fun s : ℝ ↦ ∑ i, (w i : ℂ) * (couplingFAS (q i) : ℂ) *
          (((deriv cs s : ℝ) : ℂ) * cq i s - (cs s : ℂ) * deriv (cq i) s))
        (∑ i, (w i : ℂ) * (couplingFAS (q i) : ℂ) * (((deriv (deriv cs) t : ℝ) : ℂ) * cq i t -
          (cs t : ℂ) * deriv (deriv (cq i)) t)) t :=
      HasDerivAt.fun_sum fun i _ ↦ ((((hasDerivAt_ofReal_deriv_c2 hcs).mul
        (hasDerivAt_c2 (hcq i))).sub (hcs0.mul (hasDerivAt_deriv_c2 (hcq i)))).const_mul
        _).congr_deriv (by ring)
    have h5 : HasDerivAt (fun s : ℝ ↦ ∑ i, ∑ j, (w i : ℂ) * (w j : ℂ) *
          couplingFAReg (q i) (q j) * deriv (cq i) s * cq j s) (∑ i, ∑ j, (w i : ℂ) * (w j : ℂ) *
          couplingFAReg (q i) (q j) * (deriv (deriv (cq i)) t * cq j t +
            deriv (cq i) t * deriv (cq j) t)) t :=
      HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
        (((hasDerivAt_deriv_c2 (hcq i)).const_mul _).mul (hasDerivAt_c2 (hcq j))).congr_deriv
          (by ring)
    have h6 : HasDerivAt (fun s : ℝ ↦ ∑ i, (w i : ℂ) * couplingFADeltaCoeff (q i) *
          deriv (cq (σ i)) s * cq i s) (∑ i, (w i : ℂ) * couplingFADeltaCoeff (q i) *
          (deriv (deriv (cq (σ i))) t * cq i t + deriv (cq (σ i)) t * deriv (cq i) t)) t :=
      HasDerivAt.fun_sum fun i _ ↦ (((hasDerivAt_deriv_c2 (hcq (σ i))).const_mul _).mul
        (hasDerivAt_c2 (hcq i))).congr_deriv (by ring)
    rw [transZeroELResidual_apply]
    exact (((((had.const_mul (4 / 3 : ℂ)).add h2).add h3).add h4).add h5).add h6
  exact ⟨hvel t, hpos, hmom, eulerLagrange1D_of_complex (fun (v, _, s) ↦
    transRadiationLagrangian v (cs s) (deriv cs s) (fun i ↦ cq i s) (fun i ↦ deriv (cq i) s) q w σ)
    a t pZero 0 _ hvel hpos (hmom.congr_deriv (zero_add _).symm)⟩

end Papers.arxiv_2305_00497

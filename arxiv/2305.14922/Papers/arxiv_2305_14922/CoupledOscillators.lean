module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Colangeli, Antonio Di Francesco,
   Lamberto Rondoni, "Finite reservoirs and irreversibility corrections to Hamiltonian systems
   statistics", arXiv:2305.14922 (v1), https://arxiv.org/abs/2305.14922v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_14922.JarzynskiTheory
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Geometry.Symplectic.Prod.Basic
public import TauCeti.Geometry.Symplectic.SymplecticTransport

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Periodically Driven Coupled Harmonic Oscillators

Formalizes Section 3.3 and the coupled-oscillator results of Section 3.4 of Colangeli–Di
Francesco–Rondoni (`arXiv:2305.14922v1`):

1. **System–environment Hamiltonian (Eqs. 3.22–3.23)**: built from `totalHamiltonian` on the
   four-dimensional phase space `(ℝ × ℝ) × (ℝ × ℝ)` representing `((x_S, x_E), (p_S, p_E))`,
   equipped with the canonical symplectic form transported from `TauCeti.stdSymplecticForm` on
   `WithLp 2 (ℝ × ℝ) × WithLp 2 (ℝ × ℝ)` (equivalently the direct sum of two copies of
   `TauCeti.stdSymplecticForm (V := ℝ)`), plus equivalences to `(x_E, x_S, p_E, p_S)`.
2. **Equations of motion (Eq. 3.24)**: explicit computation of the Hamiltonian vector field via
   `TauCeti.stdSymplecticForm_hamiltonianVectorField`, global Lipschitzness of the suspended
   field, `ContDiff ℝ 2` regularity, and equivalence of `timeDependentHamiltonianFlow` with
   the coupled second-order Newton equations.
3. **Full-canonical Jarzynski equality and 4D Gaussian partition functions (Eqs. 2.4, 3.25)**:
   exact evaluation of `Z_t` via Fubini reduction, completing the square in `x_E` with effective
   coupling `k_eff = k_I * k_E / (k_E + k_I)`, and `Real.integral_exp_linear_sub_sq`, yielding
   `Z_τ / Z_0 = exp (-β * ΔF)` and `⟨exp (-β W_J)⟩_0 = 1` when `sin (γ * τ) = 0`.
4. **Truncated canonical ensemble (Eq. 3.26), asymptotic recovery, and Section 3.4 thermal
   scaling**: positivity on `[-L, L]^2 × [-M, M]^2`, dominated-convergence recovery of the full
   Jarzynski equality as `min L M → ∞`, exact thermal rescaling `(x, p) ↦ (√β x, √β p)`
   equating inverse temperature `β` to rescaled cutoffs `(√β L, √β M)` and scaled forcing
   `√β sin (γ t)`, and concrete positive-parameter witnesses.

## Source correspondence (`main_arxiv.tex`)

* `\label{pairOS}`, `\label{eq:ham_coup_oscill}`: `coupledSystemHam`, `coupledEnvHam`,
  `coupledInteractionHam`, `coupledTotalHam`, `coupledSymplecticForm`.
* `\label{eqmot_couposcill}`: `hamiltonianVectorField_coupledTotalHam`,
  `lipschitzWith_coupledOscillatorSuspension`, `coupledFlow_eq_newton_ode`.
* `\label{JE}`, `\label{LM0}`: `canonicalPartition_coupledTotalHam`, `coupledFullCanonicalJE`,
  `coupledTruncatedPartition`, `coupledTruncatedAvg`,
  `tendsto_coupledTruncatedAvg_jarzynski`.
* `\label{s:results}`: `coupledTruncatedAvg_thermalScaling`,
  `coupledTruncatedAvg_jarzynski_thermalScaling`, `coupledWitness_period`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti
open scoped NNReal Pointwise Topology

namespace Papers.arxiv_2305_14922

/-! ### 1. Phase-Space Coordinates, Symplectic Form, and Hamiltonian -/

/-- System oscillator position coordinate `x_S` of `Γ = ((x_S, x_E), (p_S, p_E))`. -/
def coupledXS (Γ : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ := Γ.1.1

theorem coupledXS_def (Γ : (ℝ × ℝ) × (ℝ × ℝ)) : coupledXS Γ = Γ.1.1 := by rfl

@[simp, grind =]
theorem coupledXS_apply (xS xE pS pE : ℝ) : coupledXS ((xS, xE), (pS, pE)) = xS := by rfl

/-- Environment oscillator position coordinate `x_E` of `Γ = ((x_S, x_E), (p_S, p_E))`. -/
def coupledXE (Γ : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ := Γ.1.2

theorem coupledXE_def (Γ : (ℝ × ℝ) × (ℝ × ℝ)) : coupledXE Γ = Γ.1.2 := by rfl

@[simp, grind =]
theorem coupledXE_apply (xS xE pS pE : ℝ) : coupledXE ((xS, xE), (pS, pE)) = xE := by rfl

/-- System oscillator momentum coordinate `p_S` of `Γ = ((x_S, x_E), (p_S, p_E))`. -/
def coupledPS (Γ : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ := Γ.2.1

theorem coupledPS_def (Γ : (ℝ × ℝ) × (ℝ × ℝ)) : coupledPS Γ = Γ.2.1 := by rfl

@[simp, grind =]
theorem coupledPS_apply (xS xE pS pE : ℝ) : coupledPS ((xS, xE), (pS, pE)) = pS := by rfl

/-- Environment oscillator momentum coordinate `p_E` of `Γ = ((x_S, x_E), (p_S, p_E))`. -/
def coupledPE (Γ : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ := Γ.2.2

theorem coupledPE_def (Γ : (ℝ × ℝ) × (ℝ × ℝ)) : coupledPE Γ = Γ.2.2 := by rfl

@[simp, grind =]
theorem coupledPE_apply (xS xE pS pE : ℝ) : coupledPE ((xS, xE), (pS, pE)) = pE := by rfl

/-- Linear equivalence regrouping position–momentum coordinates `((x_S, x_E), (p_S, p_E))`
into system–environment subsystem pairs `((x_S, p_S), (x_E, p_E))`. -/
def coupledPhaseSplitEquiv : ((ℝ × ℝ) × (ℝ × ℝ)) ≃ₗ[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)) where
  toFun Γ := ((Γ.1.1, Γ.2.1), (Γ.1.2, Γ.2.2))
  invFun z := ((z.1.1, z.2.1), (z.1.2, z.2.2))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp, grind =]
theorem coupledPhaseSplitEquiv_apply (xS xE pS pE : ℝ) :
    coupledPhaseSplitEquiv ((xS, xE), (pS, pE)) = ((xS, pS), (xE, pE)) := by rfl
@[simp, grind =]
theorem coupledPhaseSplitEquiv_symm_apply (xS pS xE pE : ℝ) :
    coupledPhaseSplitEquiv.symm ((xS, pS), (xE, pE)) = ((xS, xE), (pS, pE)) := by rfl

/-- Linear equivalence relating `((x_S, x_E), (p_S, p_E))` to `(x_E, x_S, p_E, p_S)`. -/
def coupledPaperOrderEquiv : ((ℝ × ℝ) × (ℝ × ℝ)) ≃ₗ[ℝ] (ℝ × ℝ × ℝ × ℝ) where
  toFun Γ := (Γ.1.2, Γ.1.1, Γ.2.2, Γ.2.1)
  invFun q := ((q.2.1, q.1), (q.2.2.2, q.2.2.1))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
@[simp, grind =]
theorem coupledPaperOrderEquiv_apply (xS xE pS pE : ℝ) :
    coupledPaperOrderEquiv ((xS, xE), (pS, pE)) = (xE, xS, pE, pS) := by rfl
@[simp, grind =]
theorem coupledPaperOrderEquiv_symm_apply (xE xS pE pS : ℝ) :
    coupledPaperOrderEquiv.symm (xE, xS, pE, pS) = ((xS, xE), (pS, pE)) := by rfl

/-- Linear equivalence identifying `WithLp 2 (ℝ × ℝ) × WithLp 2 (ℝ × ℝ)` with
`(ℝ × ℝ) × (ℝ × ℝ)` so `TauCeti.stdSymplecticForm` transfers to the position–momentum phase
space. -/
def coupledFromLpEquiv :
    (WithLp 2 (ℝ × ℝ) × WithLp 2 (ℝ × ℝ)) ≃ₗ[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).prodCongr (WithLp.linearEquiv 2 ℝ (ℝ × ℝ))
theorem coupledFromLpEquiv_def :
    coupledFromLpEquiv =
      (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).prodCongr
        (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)) := by rfl
@[simp, grind =]
theorem coupledFromLpEquiv_apply (q : WithLp 2 (ℝ × ℝ) × WithLp 2 (ℝ × ℝ)) :
    coupledFromLpEquiv q = (WithLp.ofLp q.1, WithLp.ofLp q.2) := by rfl
@[simp, grind =]
theorem coupledFromLpEquiv_symm_apply (Γ : (ℝ × ℝ) × (ℝ × ℝ)) :
    coupledFromLpEquiv.symm Γ = (WithLp.toLp 2 Γ.1, WithLp.toLp 2 Γ.2) := by rfl

/-- Canonical symplectic form `dx_S ∧ dp_S + dx_E ∧ dp_E` on `(ℝ × ℝ) × (ℝ × ℝ)` representing
`((x_S, x_E), (p_S, p_E))`, transported from `TauCeti.stdSymplecticForm`. -/
def coupledSymplecticForm : SymplecticForm ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (TauCeti.stdSymplecticForm (V := WithLp 2 (ℝ × ℝ))).transport coupledFromLpEquiv
theorem coupledSymplecticForm_def :
    coupledSymplecticForm =
      (TauCeti.stdSymplecticForm (V := WithLp 2 (ℝ × ℝ))).transport
        coupledFromLpEquiv := by rfl
@[simp, grind =]
theorem coupledSymplecticForm_apply (u w : (ℝ × ℝ) × (ℝ × ℝ)) :
    coupledSymplecticForm u w =
      (u.1.1 * w.2.1 - u.2.1 * w.1.1) + (u.1.2 * w.2.2 - u.2.2 * w.1.2) := by
  simp only [coupledSymplecticForm_def, SymplecticForm.transport_apply, stdSymplecticForm_apply,
    coupledFromLpEquiv_symm_apply, WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial]
  ring

/-- `coupledSymplecticForm` agrees with the direct sum of two single-oscillator standard
symplectic forms `TauCeti.stdSymplecticForm (V := ℝ)` under subsystem regrouping. -/
theorem coupledSymplecticForm_eq_prod :
    coupledSymplecticForm =
      ((TauCeti.stdSymplecticForm (V := ℝ)).prod
        (TauCeti.stdSymplecticForm (V := ℝ))).transport coupledPhaseSplitEquiv.symm := by
  symm
  rw [← SymplecticForm.isSymplectomorphism_iff_transport_eq,
    SymplecticForm.isSymplectomorphism_iff]
  rintro ⟨⟨xS₁, pS₁⟩, ⟨xE₁, pE₁⟩⟩ ⟨⟨xS₂, pS₂⟩, ⟨xE₂, pE₂⟩⟩
  simp only [coupledPhaseSplitEquiv_symm_apply, coupledSymplecticForm_apply,
    SymplecticForm.prod_apply, stdSymplecticForm_apply, RCLike.inner_apply, conj_trivial]
  ring

/-- Driven system Hamiltonian `H_S(x_S, p_S; λ) = p_S² / (2 m_S) + k_S x_S² / 2 +
k_D (λ - x_S)² / 2`. -/
def coupledSystemHam (m_S k_S k_D : ℝ) (z_S : ℝ × ℝ) (lam : ℝ) : ℝ :=
  z_S.2 ^ 2 / (2 * m_S) + k_S / 2 * z_S.1 ^ 2 + k_D / 2 * (lam - z_S.1) ^ 2
theorem coupledSystemHam_def (m_S k_S k_D : ℝ) (z_S : ℝ × ℝ) (lam : ℝ) :
    coupledSystemHam m_S k_S k_D z_S lam =
      z_S.2 ^ 2 / (2 * m_S) + k_S / 2 * z_S.1 ^ 2 + k_D / 2 * (lam - z_S.1) ^ 2 := by rfl
@[simp, grind =]
theorem coupledSystemHam_apply (m_S k_S k_D xS pS lam : ℝ) :
    coupledSystemHam m_S k_S k_D (xS, pS) lam =
      pS ^ 2 / (2 * m_S) + k_S / 2 * xS ^ 2 + k_D / 2 * (lam - xS) ^ 2 := by rfl

/-- Environment oscillator Hamiltonian `H_E(x_E, p_E) = p_E² / (2 m_E) + k_E x_E² / 2`. -/
def coupledEnvHam (m_E k_E : ℝ) (z_E : ℝ × ℝ) : ℝ :=
  z_E.2 ^ 2 / (2 * m_E) + k_E / 2 * z_E.1 ^ 2
theorem coupledEnvHam_def (m_E k_E : ℝ) (z_E : ℝ × ℝ) :
    coupledEnvHam m_E k_E z_E = z_E.2 ^ 2 / (2 * m_E) + k_E / 2 * z_E.1 ^ 2 := by rfl
@[simp, grind =]
theorem coupledEnvHam_apply (m_E k_E xE pE : ℝ) :
    coupledEnvHam m_E k_E (xE, pE) = pE ^ 2 / (2 * m_E) + k_E / 2 * xE ^ 2 := by rfl

/-- Harmonic interaction potential `h_I(x_S, x_E) = k_I (x_E - x_S)² / 2`. -/
def coupledInteractionHam (k_I : ℝ) (z_S z_E : ℝ × ℝ) : ℝ :=
  k_I / 2 * (z_E.1 - z_S.1) ^ 2
theorem coupledInteractionHam_def (k_I : ℝ) (z_S z_E : ℝ × ℝ) :
    coupledInteractionHam k_I z_S z_E = k_I / 2 * (z_E.1 - z_S.1) ^ 2 := by rfl
@[simp, grind =]
theorem coupledInteractionHam_apply (k_I xS pS xE pE : ℝ) :
    coupledInteractionHam k_I (xS, pS) (xE, pE) = k_I / 2 * (xE - xS) ^ 2 := by rfl

/-- Total coupled-oscillator Hamiltonian constructed via `totalHamiltonian` on phase space
`(ℝ × ℝ) × (ℝ × ℝ)` representing `((x_S, x_E), (p_S, p_E))`. -/
def coupledTotalHam (m_S m_E k_S k_D k_E k_I lam : ℝ) (Γ : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  totalHamiltonian (coupledSystemHam m_S k_S k_D) (coupledEnvHam m_E k_E)
    (coupledInteractionHam k_I) lam (coupledPhaseSplitEquiv Γ)
theorem coupledTotalHam_def (m_S m_E k_S k_D k_E k_I lam : ℝ) (Γ : (ℝ × ℝ) × (ℝ × ℝ)) :
    coupledTotalHam m_S m_E k_S k_D k_E k_I lam Γ =
      totalHamiltonian (coupledSystemHam m_S k_S k_D) (coupledEnvHam m_E k_E)
        (coupledInteractionHam k_I) lam (coupledPhaseSplitEquiv Γ) := by rfl
@[simp, grind =]
theorem coupledTotalHam_apply (m_S m_E k_S k_D k_E k_I lam xS xE pS pE : ℝ) :
    coupledTotalHam m_S m_E k_S k_D k_E k_I lam ((xS, xE), (pS, pE)) =
      pS ^ 2 / (2 * m_S) + k_S / 2 * xS ^ 2 + k_D / 2 * (lam - xS) ^ 2 +
        (pE ^ 2 / (2 * m_E) + k_E / 2 * xE ^ 2) + k_I / 2 * (xE - xS) ^ 2 := by
  rw [coupledTotalHam_def, totalHamiltonian_apply, coupledPhaseSplitEquiv_apply,
    coupledSystemHam_apply, coupledEnvHam_apply, coupledInteractionHam_apply]

/-- Evaluation of `coupledTotalHam` in the `(x_E, x_S, p_E, p_S)` coordinate order. -/
theorem coupledTotalHam_paperOrder (m_S m_E k_S k_D k_E k_I lam xE xS pE pS : ℝ) :
    coupledTotalHam m_S m_E k_S k_D k_E k_I lam
        (coupledPaperOrderEquiv.symm (xE, xS, pE, pS)) =
      pS ^ 2 / (2 * m_S) + k_S / 2 * xS ^ 2 + k_D / 2 * (lam - xS) ^ 2 +
        (pE ^ 2 / (2 * m_E) + k_E / 2 * xE ^ 2) + k_I / 2 * (xE - xS) ^ 2 := by
  rw [coupledPaperOrderEquiv_symm_apply, coupledTotalHam_apply]

/-- Time-dependent coupled-oscillator Hamiltonian under periodic forcing `λ(t) = sin (γ * t)`. -/
def coupledPeriodicHam (m_S m_E k_S k_D k_E k_I γ : ℝ) (t : ℝ)
    (Γ : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  coupledTotalHam m_S m_E k_S k_D k_E k_I (Real.sin (γ * t)) Γ

theorem coupledPeriodicHam_def (m_S m_E k_S k_D k_E k_I γ : ℝ) (t : ℝ)
    (Γ : (ℝ × ℝ) × (ℝ × ℝ)) :
    coupledPeriodicHam m_S m_E k_S k_D k_E k_I γ t Γ =
      coupledTotalHam m_S m_E k_S k_D k_E k_I (Real.sin (γ * t)) Γ := by rfl

theorem coupledPeriodicHam_eq (m_S m_E k_S k_D k_E k_I γ t : ℝ) :
    coupledPeriodicHam m_S m_E k_S k_D k_E k_I γ t =
      coupledTotalHam m_S m_E k_S k_D k_E k_I (Real.sin (γ * t)) := by
  funext Γ; exact coupledPeriodicHam_def _ _ _ _ _ _ _ t Γ

theorem coupledPeriodicHam_zero (m_S m_E k_S k_D k_E k_I γ : ℝ) :
    coupledPeriodicHam m_S m_E k_S k_D k_E k_I γ 0 =
      coupledTotalHam m_S m_E k_S k_D k_E k_I 0 := by
  rw [coupledPeriodicHam_eq, mul_zero, Real.sin_zero]

@[simp, grind =]
theorem coupledPeriodicHam_apply (m_S m_E k_S k_D k_E k_I γ t xS xE pS pE : ℝ) :
    coupledPeriodicHam m_S m_E k_S k_D k_E k_I γ t ((xS, xE), (pS, pE)) =
      pS ^ 2 / (2 * m_S) + k_S / 2 * xS ^ 2 + k_D / 2 * (Real.sin (γ * t) - xS) ^ 2 +
        (pE ^ 2 / (2 * m_E) + k_E / 2 * xE ^ 2) + k_I / 2 * (xE - xS) ^ 2 := by
  rw [coupledPeriodicHam_def, coupledTotalHam_apply]

/-! ### 2. Hamiltonian Vector Field, Lipschitz Suspension, and Newton ODEs -/

private def coupledTotalHamFDeriv (m_S m_E k_S k_D k_E k_I lam : ℝ)
    (Γ : (ℝ × ℝ) × (ℝ × ℝ)) : ((ℝ × ℝ) × (ℝ × ℝ)) →L[ℝ] ℝ :=
  let aS := (k_S + k_D) * Γ.1.1 - k_D * lam + k_I * (Γ.1.1 - Γ.1.2)
  let aE := k_E * Γ.1.2 + k_I * (Γ.1.2 - Γ.1.1)
  ((aS • ContinuousLinearMap.fst ℝ ℝ ℝ + aE • ContinuousLinearMap.snd ℝ ℝ ℝ).coprod
    ((Γ.2.1 / m_S) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (Γ.2.2 / m_E) • ContinuousLinearMap.snd ℝ ℝ ℝ))

private lemma hasFDerivAt_coupledTotalHam (m_S m_E k_S k_D k_E k_I lam : ℝ)
    (Γ : (ℝ × ℝ) × (ℝ × ℝ)) :
    HasFDerivAt (coupledTotalHam m_S m_E k_S k_D k_E k_I lam)
      (coupledTotalHamFDeriv m_S m_E k_S k_D k_E k_I lam Γ) Γ := by
  have hxS := (hasFDerivAt_fst (𝕜 := ℝ) (p := Γ.1)).comp Γ hasFDerivAt_fst
  have hxE := (hasFDerivAt_snd (𝕜 := ℝ) (p := Γ.1)).comp Γ hasFDerivAt_fst
  have hpS := (hasFDerivAt_fst (𝕜 := ℝ) (p := Γ.2)).comp Γ hasFDerivAt_snd
  have hpE := (hasFDerivAt_snd (𝕜 := ℝ) (p := Γ.2)).comp Γ hasFDerivAt_snd
  have htot := (((((hpS.pow 2).const_mul (2 * m_S)⁻¹).add
      ((hxS.pow 2).const_mul (k_S / 2))).add
      ((((hasFDerivAt_const lam Γ).sub hxS).pow 2).const_mul (k_D / 2))).add
      (((hpE.pow 2).const_mul (2 * m_E)⁻¹).add
        ((hxE.pow 2).const_mul (k_E / 2)))).add
      (((hxE.sub hxS).pow 2).const_mul (k_I / 2))
  have hfun : (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (2 * m_S)⁻¹ * q.2.1 ^ 2 + k_S / 2 * q.1.1 ^ 2 + k_D / 2 * (lam - q.1.1) ^ 2 +
        ((2 * m_E)⁻¹ * q.2.2 ^ 2 + k_E / 2 * q.1.2 ^ 2) + k_I / 2 * (q.1.2 - q.1.1) ^ 2) =
      coupledTotalHam m_S m_E k_S k_D k_E k_I lam := by
    funext ⟨⟨xS, xE⟩, ⟨pS, pE⟩⟩
    rw [coupledTotalHam_apply]
    ring
  rw [← hfun]
  refine htot.congr_fderiv (ContinuousLinearMap.ext fun ⟨⟨dxS, dxE⟩, ⟨dpS, dpE⟩⟩ ↦ ?_)
  have hmS : (2 * m_S)⁻¹ * (2 * Γ.2.1 * dpS) = (Γ.2.1 / m_S) * dpS := by
    by_cases h : m_S = 0
    · simp [h]
    · field_simp
  have hmE : (2 * m_E)⁻¹ * (2 * Γ.2.2 * dpE) = (Γ.2.2 / m_E) * dpE := by
    by_cases h : m_E = 0
    · simp [h]
    · field_simp
  simp only [coupledTotalHamFDeriv, add_apply, FunLike.coe_sub, neg_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_comp,
    ContinuousLinearMap.coprod_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Function.comp_apply, Pi.sub_apply, zero_sub, Nat.add_one_sub_one, pow_one]
  linarith [hmS, hmE]

/-- Explicit Hamiltonian vector field of `coupledTotalHam` on
`WithLp 2 (ℝ × ℝ) × WithLp 2 (ℝ × ℝ)` computed via
`TauCeti.stdSymplecticForm_hamiltonianVectorField`. -/
theorem stdSymplecticForm_hamiltonianVectorField_coupledTotalHam
    (m_S m_E k_S k_D k_E k_I lam : ℝ) (q : WithLp 2 (ℝ × ℝ) × WithLp 2 (ℝ × ℝ)) :
    (TauCeti.stdSymplecticForm (V := WithLp 2 (ℝ × ℝ))).hamiltonianVectorField
        (fun z ↦ coupledTotalHam m_S m_E k_S k_D k_E k_I lam (coupledFromLpEquiv z)) q =
      (WithLp.toLp 2 ((WithLp.ofLp q.2).1 / m_S, (WithLp.ofLp q.2).2 / m_E),
        WithLp.toLp 2
          (-((k_S + k_D) * (WithLp.ofLp q.1).1) + k_D * lam -
              k_I * ((WithLp.ofLp q.1).1 - (WithLp.ofLp q.1).2),
            -(k_E * (WithLp.ofLp q.1).2) -
              k_I * ((WithLp.ofLp q.1).2 - (WithLp.ofLp q.1).1))) := by
  let toProd : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toContinuousLinearMap
  let fromLp : (WithLp 2 (ℝ × ℝ) × WithLp 2 (ℝ × ℝ)) →L[ℝ] ((ℝ × ℝ) × (ℝ × ℝ)) :=
    (toProd.comp (ContinuousLinearMap.fst ℝ _ _)).prod
      (toProd.comp (ContinuousLinearMap.snd ℝ _ _))
  have hcomp : HasFDerivAt
      (fun z ↦ coupledTotalHam m_S m_E k_S k_D k_E k_I lam (coupledFromLpEquiv z))
      ((coupledTotalHamFDeriv m_S m_E k_S k_D k_E k_I lam (coupledFromLpEquiv q)).comp fromLp)
      q :=
    (hasFDerivAt_coupledTotalHam m_S m_E k_S k_D k_E k_I lam (coupledFromLpEquiv q)).comp q
      fromLp.hasFDerivAt
  let xS := (WithLp.ofLp q.1).1
  let xE := (WithLp.ofLp q.1).2
  let pS := (WithLp.ofLp q.2).1
  let pE := (WithLp.ofLp q.2).2
  let a : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2
    ((k_S + k_D) * xS - k_D * lam + k_I * (xS - xE), k_E * xE + k_I * (xE - xS))
  let b : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (pS / m_S, pE / m_E)
  have hleft (v : WithLp 2 (ℝ × ℝ)) : fromLp (v, 0) = (WithLp.ofLp v, (0, 0)) := rfl
  have hright (v : WithLp 2 (ℝ × ℝ)) : fromLp (0, v) = ((0, 0), WithLp.ofLp v) := rfl
  have hcongr :
      (coupledTotalHamFDeriv m_S m_E k_S k_D k_E k_I lam (coupledFromLpEquiv q)).comp fromLp =
        (innerSL ℝ a).coprod (innerSL ℝ b) := by
    ext v
    · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coprod_apply,
        ContinuousLinearMap.inl_apply, hleft, coupledTotalHamFDeriv, add_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
        innerSL_apply_apply, inner_zero_right, add_zero, WithLp.prod_inner_apply,
        RCLike.inner_apply, conj_trivial, coupledFromLpEquiv_apply, a, xS, xE]
      ring
    · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coprod_apply,
        ContinuousLinearMap.inr_apply, hright, coupledTotalHamFDeriv, add_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
        innerSL_apply_apply, inner_zero_right, zero_add, WithLp.prod_inner_apply,
        RCLike.inner_apply, conj_trivial, coupledFromLpEquiv_apply, b, pS, pE]
      ring
  rw [TauCeti.stdSymplecticForm_hamiltonianVectorField (hcomp.congr_fderiv hcongr)]
  refine Prod.ext rfl ?_
  apply WithLp.ofLp_injective
  ext <;> simp [a, xS, xE] <;> ring

/-- Explicit Hamiltonian vector field of `coupledTotalHam` on `(ℝ × ℝ) × (ℝ × ℝ)` under
`coupledSymplecticForm`. -/
@[simp]
theorem hamiltonianVectorField_coupledTotalHam (m_S m_E k_S k_D k_E k_I lam : ℝ)
    (Γ : (ℝ × ℝ) × (ℝ × ℝ)) :
    coupledSymplecticForm.hamiltonianVectorField (coupledTotalHam m_S m_E k_S k_D k_E k_I lam) Γ =
      ((Γ.2.1 / m_S, Γ.2.2 / m_E),
        (-((k_S + k_D) * Γ.1.1) + k_D * lam - k_I * (Γ.1.1 - Γ.1.2),
          -(k_E * Γ.1.2) - k_I * (Γ.1.2 - Γ.1.1))) := by
  symm
  rw [SymplecticForm.eq_hamiltonianVectorField_iff,
    (hasFDerivAt_coupledTotalHam m_S m_E k_S k_D k_E k_I lam Γ).fderiv]
  intro ⟨⟨vxS, vxE⟩, ⟨vpS, vpE⟩⟩
  simp only [coupledSymplecticForm_apply, coupledTotalHamFDeriv, ContinuousLinearMap.coprod_apply,
    add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  ring

/-- Explicit Hamiltonian vector field of `coupledPeriodicHam` at time `t`. -/
@[simp]
theorem hamiltonianVectorField_coupledPeriodicHam (m_S m_E k_S k_D k_E k_I γ t : ℝ)
    (Γ : (ℝ × ℝ) × (ℝ × ℝ)) :
    coupledSymplecticForm.hamiltonianVectorField
        (coupledPeriodicHam m_S m_E k_S k_D k_E k_I γ t) Γ =
      ((Γ.2.1 / m_S, Γ.2.2 / m_E),
        (-((k_S + k_D) * Γ.1.1) + k_D * Real.sin (γ * t) - k_I * (Γ.1.1 - Γ.1.2),
          -(k_E * Γ.1.2) - k_I * (Γ.1.2 - Γ.1.1))) :=
  hamiltonianVectorField_coupledTotalHam m_S m_E k_S k_D k_E k_I (Real.sin (γ * t)) Γ

/-- Joint `C²` regularity of the periodically forced coupled-oscillator Hamiltonian. -/
theorem contDiff_coupledPeriodicHam (m_S m_E k_S k_D k_E k_I γ : ℝ) :
    ContDiff ℝ 2 (Function.uncurry (coupledPeriodicHam m_S m_E k_S k_D k_E k_I γ)) := by
  have hfun : Function.uncurry (coupledPeriodicHam m_S m_E k_S k_D k_E k_I γ) =
      fun q : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) ↦
        q.2.2.1 ^ 2 / (2 * m_S) + k_S / 2 * q.2.1.1 ^ 2 +
          k_D / 2 * (Real.sin (γ * q.1) - q.2.1.1) ^ 2 +
          (q.2.2.2 ^ 2 / (2 * m_E) + k_E / 2 * q.2.1.2 ^ 2) +
          k_I / 2 * (q.2.1.2 - q.2.1.1) ^ 2 := by
    funext ⟨t, ⟨xS, xE⟩, ⟨pS, pE⟩⟩
    exact coupledPeriodicHam_apply _ _ _ _ _ _ _ t xS xE pS pE
  rw [hfun]
  fun_prop

/-- Explicit global Lipschitz constant for the suspended coupled-oscillator Hamiltonian field with
forcing Lipschitz constant `K_lam`. -/
def coupledOscillatorLipschitzConst (m_S m_E k_S k_D k_E k_I : ℝ) (K_lam : ℝ≥0) : ℝ≥0 :=
  max ‖m_S⁻¹‖₊ (max ‖m_E⁻¹‖₊
    (max (‖k_S + k_D + k_I‖₊ + ‖k_I‖₊ + ‖k_D‖₊ * K_lam) (‖k_E + k_I‖₊ + ‖k_I‖₊)))

theorem coupledOscillatorLipschitzConst_def (m_S m_E k_S k_D k_E k_I : ℝ) (K_lam : ℝ≥0) :
    coupledOscillatorLipschitzConst m_S m_E k_S k_D k_E k_I K_lam =
      max ‖m_S⁻¹‖₊ (max ‖m_E⁻¹‖₊
        (max (‖k_S + k_D + k_I‖₊ + ‖k_I‖₊ + ‖k_D‖₊ * K_lam)
          (‖k_E + k_I‖₊ + ‖k_I‖₊))) := by rfl

private lemma lipschitzWith_mul_const (c : ℝ) : LipschitzWith ‖c‖₊ (fun t : ℝ ↦ c * t) :=
  LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, coe_nnNorm, Real.norm_eq_abs]

private lemma lipschitzWith_sin_mul (γ : ℝ) :
    LipschitzWith ‖γ‖₊ (fun t : ℝ ↦ Real.sin (γ * t)) := by
  have h : LipschitzWith (1 * ‖γ‖₊) (Real.sin ∘ fun t : ℝ ↦ γ * t) :=
    Real.lipschitzWith_sin.comp (lipschitzWith_mul_const γ)
  rw [one_mul] at h
  exact h

private lemma lipschitzWith_coupledDrivenSuspension (m_S m_E k_S k_D k_E k_I : ℝ)
    {lam : ℝ → ℝ} {K_lam : ℝ≥0} (hlam : LipschitzWith K_lam lam) :
    LipschitzWith (coupledOscillatorLipschitzConst m_S m_E k_S k_D k_E k_I K_lam)
      (coupledSymplecticForm.timeDependentHamiltonianSuspension
        (fun t Γ ↦ coupledTotalHam m_S m_E k_S k_D k_E k_I (lam t) Γ)) := by
  refine LipschitzWith.of_dist_le_mul fun ⟨t₁, ⟨xS₁, xE₁⟩, ⟨pS₁, pE₁⟩⟩
      ⟨t₂, ⟨xS₂, xE₂⟩, ⟨pS₂, pE₂⟩⟩ ↦ ?_
  simp only [SymplecticForm.timeDependentHamiltonianSuspension_apply,
    hamiltonianVectorField_coupledTotalHam]
  set d := dist (t₁, ((xS₁, xE₁), (pS₁, pE₁))) (t₂, ((xS₂, xE₂), (pS₂, pE₂)))
  have hd_eq : max (dist t₁ t₂) (dist ((xS₁, xE₁), (pS₁, pE₁)) ((xS₂, xE₂), (pS₂, pE₂))) = d :=
    (Prod.dist_eq (x := (t₁, ((xS₁, xE₁), (pS₁, pE₁))))
      (y := (t₂, ((xS₂, xE₂), (pS₂, pE₂))))).symm
  have ht : |t₁ - t₂| ≤ d := by rw [← Real.dist_eq]; exact (le_max_left _ _).trans_eq hd_eq
  have hΓ : dist ((xS₁, xE₁), (pS₁, pE₁)) ((xS₂, xE₂), (pS₂, pE₂)) ≤ d :=
    (le_max_right _ _).trans_eq hd_eq
  have hxS : |xS₁ - xS₂| ≤ d := by
    rw [← Real.dist_eq]; exact (le_max_left _ _).trans ((le_max_left _ _).trans hΓ)
  have hxE : |xE₁ - xE₂| ≤ d := by
    rw [← Real.dist_eq]; exact (le_max_right _ _).trans ((le_max_left _ _).trans hΓ)
  have hpS : |pS₁ - pS₂| ≤ d := by
    rw [← Real.dist_eq]; exact (le_max_left _ _).trans ((le_max_right _ _).trans hΓ)
  have hpE : |pE₁ - pE₂| ≤ d := by
    rw [← Real.dist_eq]; exact (le_max_right _ _).trans ((le_max_right _ _).trans hΓ)
  have hd_nonneg : 0 ≤ d := dist_nonneg
  set K : ℝ := (coupledOscillatorLipschitzConst m_S m_E k_S k_D k_E k_I K_lam : ℝ)
  have hK_nonneg : 0 ≤ K := NNReal.coe_nonneg _
  have hK1 : |m_S⁻¹| ≤ K := by simp [K, coupledOscillatorLipschitzConst_def]
  have hK2 : |m_E⁻¹| ≤ K := by simp [K, coupledOscillatorLipschitzConst_def]
  have hK3 : |k_S + k_D + k_I| + |k_I| + |k_D| * (K_lam : ℝ) ≤ K := by
    simp [K, coupledOscillatorLipschitzConst_def]
  have hK4 : |k_E + k_I| + |k_I| ≤ K := by simp [K, coupledOscillatorLipschitzConst_def]
  rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
  refine max_le (by simp [mul_nonneg hK_nonneg hd_nonneg])
    (max_le (max_le ?_ ?_) (max_le ?_ ?_))
  · rw [Real.dist_eq, ← sub_div, div_eq_inv_mul, abs_mul]
    exact mul_le_mul hK1 hpS (abs_nonneg _) hK_nonneg
  · rw [Real.dist_eq, ← sub_div, div_eq_inv_mul, abs_mul]
    exact mul_le_mul hK2 hpE (abs_nonneg _) hK_nonneg
  · rw [Real.dist_eq]
    have hlam_d : |lam t₁ - lam t₂| ≤ (K_lam : ℝ) * d :=
      (show |lam t₁ - lam t₂| ≤ (K_lam : ℝ) * |t₁ - t₂| by
        simpa [Real.dist_eq] using hlam.dist_le_mul t₁ t₂).trans
        (mul_le_mul_of_nonneg_left ht (NNReal.coe_nonneg _))
    have hrew : (-((k_S + k_D) * xS₁) + k_D * lam t₁ - k_I * (xS₁ - xE₁)) -
          (-((k_S + k_D) * xS₂) + k_D * lam t₂ - k_I * (xS₂ - xE₂)) =
        -(k_S + k_D + k_I) * (xS₁ - xS₂) + k_I * (xE₁ - xE₂) + k_D * (lam t₁ - lam t₂) := by
      ring
    calc |(-((k_S + k_D) * xS₁) + k_D * lam t₁ - k_I * (xS₁ - xE₁)) -
            (-((k_S + k_D) * xS₂) + k_D * lam t₂ - k_I * (xS₂ - xE₂))|
        = |-(k_S + k_D + k_I) * (xS₁ - xS₂) + k_I * (xE₁ - xE₂) +
            k_D * (lam t₁ - lam t₂)| := by rw [hrew]
      _ ≤ |k_S + k_D + k_I| * |xS₁ - xS₂| + |k_I| * |xE₁ - xE₂| +
            |k_D| * |lam t₁ - lam t₂| := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul, abs_neg]
            · rw [abs_mul]
          · rw [abs_mul]
      _ ≤ |k_S + k_D + k_I| * d + |k_I| * d + |k_D| * ((K_lam : ℝ) * d) :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_left hxS (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hxE (abs_nonneg _)))
            (mul_le_mul_of_nonneg_left hlam_d (abs_nonneg _))
      _ = (|k_S + k_D + k_I| + |k_I| + |k_D| * (K_lam : ℝ)) * d := by ring
      _ ≤ K * d := mul_le_mul_of_nonneg_right hK3 hd_nonneg
  · rw [Real.dist_eq]
    have hrew : (-(k_E * xE₁) - k_I * (xE₁ - xS₁)) - (-(k_E * xE₂) - k_I * (xE₂ - xS₂)) =
        -(k_E + k_I) * (xE₁ - xE₂) + k_I * (xS₁ - xS₂) := by
      ring
    calc |(-(k_E * xE₁) - k_I * (xE₁ - xS₁)) - (-(k_E * xE₂) - k_I * (xE₂ - xS₂))|
        = |-(k_E + k_I) * (xE₁ - xE₂) + k_I * (xS₁ - xS₂)| := by rw [hrew]
      _ ≤ |k_E + k_I| * |xE₁ - xE₂| + |k_I| * |xS₁ - xS₂| := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_neg]
          · rw [abs_mul]
      _ ≤ |k_E + k_I| * d + |k_I| * d :=
          add_le_add (mul_le_mul_of_nonneg_left hxE (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hxS (abs_nonneg _))
      _ = (|k_E + k_I| + |k_I|) * d := by ring
      _ ≤ K * d := mul_le_mul_of_nonneg_right hK4 hd_nonneg

/-- The suspended time-dependent Hamiltonian vector field of the coupled oscillator system is
globally Lipschitz on `ℝ × ((ℝ × ℝ) × (ℝ × ℝ))`. -/
theorem lipschitzWith_coupledOscillatorSuspension (m_S m_E k_S k_D k_E k_I γ : ℝ) :
    LipschitzWith (coupledOscillatorLipschitzConst m_S m_E k_S k_D k_E k_I ‖γ‖₊)
      (coupledSymplecticForm.timeDependentHamiltonianSuspension
        (coupledPeriodicHam m_S m_E k_S k_D k_E k_I γ)) := by
  have heq : coupledPeriodicHam m_S m_E k_S k_D k_E k_I γ =
      fun t Γ ↦ coupledTotalHam m_S m_E k_S k_D k_E k_I (Real.sin (γ * t)) Γ := by
    funext t Γ; rfl
  rw [heq]
  exact lipschitzWith_coupledDrivenSuspension m_S m_E k_S k_D k_E k_I (lipschitzWith_sin_mul γ)

/-- Global two-time Hamiltonian evolution of the periodically forced coupled-oscillator system. -/
def coupledFlow (m_S m_E k_S k_D k_E k_I γ s t : ℝ) (Γ₀ : (ℝ × ℝ) × (ℝ × ℝ)) :
    (ℝ × ℝ) × (ℝ × ℝ) :=
  coupledSymplecticForm.timeDependentHamiltonianFlow
    (coupledPeriodicHam m_S m_E k_S k_D k_E k_I γ)
    (lipschitzWith_coupledOscillatorSuspension m_S m_E k_S k_D k_E k_I γ) s t Γ₀

theorem coupledFlow_def (m_S m_E k_S k_D k_E k_I γ s t : ℝ) (Γ₀ : (ℝ × ℝ) × (ℝ × ℝ)) :
    coupledFlow m_S m_E k_S k_D k_E k_I γ s t Γ₀ =
      coupledSymplecticForm.timeDependentHamiltonianFlow
        (coupledPeriodicHam m_S m_E k_S k_D k_E k_I γ)
        (lipschitzWith_coupledOscillatorSuspension m_S m_E k_S k_D k_E k_I γ)
        s t Γ₀ := by rfl

@[simp]
theorem coupledFlow_self (m_S m_E k_S k_D k_E k_I γ s : ℝ) (Γ₀ : (ℝ × ℝ) × (ℝ × ℝ)) :
    coupledFlow m_S m_E k_S k_D k_E k_I γ s s Γ₀ = Γ₀ :=
  coupledSymplecticForm.timeDependentHamiltonianFlow_self _ _ s Γ₀

private lemma isAddHaarMeasure_volume_coupled :
    Measure.IsAddHaarMeasure (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))) := by
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
    rw [Measure.volume_eq_prod]; exact Measure.prod.instIsAddHaarMeasure _ _
  rw [Measure.volume_eq_prod]
  exact Measure.prod.instIsAddHaarMeasure _ _

/-- Liouville volume preservation for the periodically forced coupled-oscillator flow. -/
theorem measurePreserving_coupledFlow (m_S m_E k_S k_D k_E k_I γ s t : ℝ) :
    MeasurePreserving (coupledFlow m_S m_E k_S k_D k_E k_I γ s t) volume volume := by
  have := isAddHaarMeasure_volume_coupled
  exact ODE.measurePreserving_timeDependentHamiltonianFlow volume coupledSymplecticForm
    (lipschitzWith_coupledOscillatorSuspension m_S m_E k_S k_D k_E k_I γ)
    (contDiff_coupledPeriodicHam m_S m_E k_S k_D k_E k_I γ) s t

/-- Equivalence between the Hamiltonian ODE for `coupledPeriodicHam` and the four component
first-order equations of motion. -/
theorem hasDerivAt_coupledHam_iff (m_S m_E k_S k_D k_E k_I γ : ℝ)
    (Γ : ℝ → (ℝ × ℝ) × (ℝ × ℝ)) (t : ℝ) :
    HasDerivAt Γ (coupledSymplecticForm.hamiltonianVectorField
        (coupledPeriodicHam m_S m_E k_S k_D k_E k_I γ t) (Γ t)) t ↔
      HasDerivAt (fun s ↦ (Γ s).1.1) ((Γ t).2.1 / m_S) t ∧
      HasDerivAt (fun s ↦ (Γ s).1.2) ((Γ t).2.2 / m_E) t ∧
      HasDerivAt (fun s ↦ (Γ s).2.1)
        (-((k_S + k_D) * (Γ t).1.1) + k_D * Real.sin (γ * t) -
          k_I * ((Γ t).1.1 - (Γ t).1.2)) t ∧
      HasDerivAt (fun s ↦ (Γ s).2.2)
        (-(k_E * (Γ t).1.2) - k_I * ((Γ t).1.2 - (Γ t).1.1)) t := by
  rw [hamiltonianVectorField_coupledPeriodicHam]
  exact ⟨fun h ↦ ⟨h.fst.fst, h.fst.snd, h.snd.fst, h.snd.snd⟩,
    fun ⟨hxS, hxE, hpS, hpE⟩ ↦ (hxS.prodMk hxE).prodMk (hpS.prodMk hpE)⟩

/-- Each coordinate of `coupledFlow` satisfies its first-order Hamilton equation of motion. -/
theorem hasDerivAt_coupledFlow_components (m_S m_E k_S k_D k_E k_I γ : ℝ)
    (Γ₀ : (ℝ × ℝ) × (ℝ × ℝ)) (t : ℝ) :
    let xS := fun s ↦ (coupledFlow m_S m_E k_S k_D k_E k_I γ 0 s Γ₀).1.1
    let xE := fun s ↦ (coupledFlow m_S m_E k_S k_D k_E k_I γ 0 s Γ₀).1.2
    let pS := fun s ↦ (coupledFlow m_S m_E k_S k_D k_E k_I γ 0 s Γ₀).2.1
    let pE := fun s ↦ (coupledFlow m_S m_E k_S k_D k_E k_I γ 0 s Γ₀).2.2
    HasDerivAt xS (pS t / m_S) t ∧
    HasDerivAt xE (pE t / m_E) t ∧
    HasDerivAt pS (-((k_S + k_D) * xS t) + k_D * Real.sin (γ * t) - k_I * (xS t - xE t)) t ∧
    HasDerivAt pE (-(k_E * xE t) - k_I * (xE t - xS t)) t := by
  rw [← hasDerivAt_coupledHam_iff]
  exact coupledSymplecticForm.hasDerivAt_timeDependentHamiltonianFlow
    (coupledPeriodicHam m_S m_E k_S k_D k_E k_I γ)
    (lipschitzWith_coupledOscillatorSuspension m_S m_E k_S k_D k_E k_I γ) 0 t Γ₀

/-- **Newton's second-order coupled ODE system**: when `m_S ≠ 0` and `m_E ≠ 0`, the positions
`x_S(t), x_E(t)` along `coupledFlow` satisfy
`m_S x_S'' = -(k_S + k_D) x_S + k_D sin (γ t) - k_I (x_S - x_E)` and
`m_E x_E'' = -k_E x_E - k_I (x_E - x_S)` with the prescribed initial conditions at `t = 0`. -/
theorem coupledFlow_eq_newton_ode {m_S m_E : ℝ} (hmS : m_S ≠ 0) (hmE : m_E ≠ 0)
    (k_S k_D k_E k_I γ : ℝ) (Γ₀ : (ℝ × ℝ) × (ℝ × ℝ)) (t : ℝ) :
    let xS := fun s ↦ (coupledFlow m_S m_E k_S k_D k_E k_I γ 0 s Γ₀).1.1
    let xE := fun s ↦ (coupledFlow m_S m_E k_S k_D k_E k_I γ 0 s Γ₀).1.2
    xS 0 = Γ₀.1.1 ∧
    xE 0 = Γ₀.1.2 ∧
    m_S * deriv xS 0 = Γ₀.2.1 ∧
    m_E * deriv xE 0 = Γ₀.2.2 ∧
    HasDerivAt (fun s ↦ m_S * deriv xS s)
      (-((k_S + k_D) * xS t) + k_D * Real.sin (γ * t) - k_I * (xS t - xE t)) t ∧
    HasDerivAt (fun s ↦ m_E * deriv xE s)
      (-(k_E * xE t) - k_I * (xE t - xS t)) t ∧
    m_S * deriv (deriv xS) t =
      -((k_S + k_D) * xS t) + k_D * Real.sin (γ * t) - k_I * (xS t - xE t) ∧
    m_E * deriv (deriv xE) t = -(k_E * xE t) - k_I * (xE t - xS t) := by
  intro xS xE
  have hcomp := fun s ↦ hasDerivAt_coupledFlow_components m_S m_E k_S k_D k_E k_I γ Γ₀ s
  have hmxS : (fun s ↦ m_S * deriv xS s) =
      fun s ↦ (coupledFlow m_S m_E k_S k_D k_E k_I γ 0 s Γ₀).2.1 := by
    funext s; rw [(hcomp s).1.deriv]; field_simp
  have hmxE : (fun s ↦ m_E * deriv xE s) =
      fun s ↦ (coupledFlow m_S m_E k_S k_D k_E k_I γ 0 s Γ₀).2.2 := by
    funext s; rw [(hcomp s).2.1.deriv]; field_simp
  have hdS := hmxS ▸ (hcomp t).2.2.1
  have hdE := hmxE ▸ (hcomp t).2.2.2
  have hdiffS : DifferentiableAt ℝ (deriv xS) t := by
    have : (fun s ↦ m_S⁻¹ * (m_S * deriv xS s)) = deriv xS := by funext s; field_simp
    exact this ▸ (hdS.const_mul m_S⁻¹).differentiableAt
  have hdiffE : DifferentiableAt ℝ (deriv xE) t := by
    have : (fun s ↦ m_E⁻¹ * (m_E * deriv xE s)) = deriv xE := by funext s; field_simp
    exact this ▸ (hdE.const_mul m_E⁻¹).differentiableAt
  refine ⟨by simp [xS], by simp [xE], ?_, ?_, hdS, hdE, ?_, ?_⟩
  · simpa using congrFun hmxS 0
  · simpa using congrFun hmxE 0
  · rw [← hdS.deriv]; exact ((hdiffS.hasDerivAt.const_mul m_S).deriv).symm
  · rw [← hdE.deriv]; exact ((hdiffE.hasDerivAt.const_mul m_E).deriv).symm

/-! ### 3. 4D Gaussian Partition Function and Full-Canonical Jarzynski Equality -/

/-- Effective harmonic stiffness `k_eff = k_I * k_E / (k_E + k_I)` induced on `S` after integrating
out the coupled environment coordinate `x_E`. -/
def coupledEffStiffness (k_E k_I : ℝ) : ℝ :=
  k_I * k_E / (k_E + k_I)

theorem coupledEffStiffness_def (k_E k_I : ℝ) :
    coupledEffStiffness k_E k_I = k_I * k_E / (k_E + k_I) := by rfl

/-- Exact equilibrium free-energy difference between `t = 0` and `t = τ` for the coupled
oscillator system under periodic driving `λ(t) = sin (γ * t)`. -/
def coupledFreeEnergy (k_S k_D k_E k_I γ τ : ℝ) : ℝ :=
  k_D * (Real.sin (γ * τ)) ^ 2 / 2 * (k_S + coupledEffStiffness k_E k_I) /
    (k_S + k_D + coupledEffStiffness k_E k_I)

theorem coupledFreeEnergy_def (k_S k_D k_E k_I γ τ : ℝ) :
    coupledFreeEnergy k_S k_D k_E k_I γ τ =
      k_D * (Real.sin (γ * τ)) ^ 2 / 2 * (k_S + coupledEffStiffness k_E k_I) /
        (k_S + k_D + coupledEffStiffness k_E k_I) := by rfl

private lemma coupledPosIntegrand_integrable {β k_S k_D k_E k_I lam : ℝ} (hβ : 0 < β)
    (hkS : 0 < k_S) (hkD : 0 ≤ k_D) (hkE : 0 < k_E) (hkI : 0 ≤ k_I) :
    Integrable (fun x : ℝ × ℝ ↦ Real.exp (-β *
      (k_S / 2 * x.1 ^ 2 + k_D / 2 * (lam - x.1) ^ 2 +
        k_E / 2 * x.2 ^ 2 + k_I / 2 * (x.2 - x.1) ^ 2))) volume := by
  have hprod : Integrable (fun x : ℝ × ℝ ↦
      Real.exp (-(β * k_S / 2) * x.1 ^ 2) * Real.exp (-(β * k_E / 2) * x.2 ^ 2)) volume := by
    rw [Measure.volume_eq_prod]
    exact (integrable_exp_neg_mul_sq (by positivity)).mul_prod
      (integrable_exp_neg_mul_sq (by positivity))
  refine hprod.mono' (by fun_prop : Continuous _).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ⟨xS, xE⟩ ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 : 0 ≤ k_D / 2 * (lam - xS) ^ 2 := by positivity
  have h2 : 0 ≤ k_I / 2 * (xE - xS) ^ 2 := by positivity
  nlinarith

/-- Global Lebesgue integrability of the coupled-oscillator canonical Boltzmann weight
`exp (-β H(Γ; λ))` on `(ℝ × ℝ) × (ℝ × ℝ)`. -/
theorem integrable_canonicalWeight_coupledTotalHam {β m_S m_E k_S k_D k_E k_I : ℝ}
    (hβ : 0 < β) (hmS : 0 < m_S) (hmE : 0 < m_E) (hkS : 0 < k_S) (hkD : 0 ≤ k_D)
    (hkE : 0 < k_E) (hkI : 0 ≤ k_I) (lam : ℝ) :
    Integrable (canonicalWeight β (coupledTotalHam m_S m_E k_S k_D k_E k_I lam)) volume := by
  let fPos : ℝ × ℝ → ℝ := fun x ↦ Real.exp (-β *
    (k_S / 2 * x.1 ^ 2 + k_D / 2 * (lam - x.1) ^ 2 +
      k_E / 2 * x.2 ^ 2 + k_I / 2 * (x.2 - x.1) ^ 2))
  let fMom : ℝ × ℝ → ℝ := fun p ↦
    Real.exp (-(β / (2 * m_S)) * p.1 ^ 2) * Real.exp (-(β / (2 * m_E)) * p.2 ^ 2)
  have hpos : Integrable fPos volume := coupledPosIntegrand_integrable hβ hkS hkD hkE hkI
  have hmom : Integrable fMom volume := by
    rw [Measure.volume_eq_prod]
    exact (integrable_exp_neg_mul_sq (by positivity)).mul_prod
      (integrable_exp_neg_mul_sq (by positivity))
  have hsplit : canonicalWeight β (coupledTotalHam m_S m_E k_S k_D k_E k_I lam) =
      fun Γ : (ℝ × ℝ) × (ℝ × ℝ) ↦ fPos Γ.1 * fMom Γ.2 := by
    funext ⟨⟨xS, xE⟩, ⟨pS, pE⟩⟩
    dsimp only [fPos, fMom]
    rw [canonicalWeight_apply, coupledTotalHam_apply, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  rw [hsplit, Measure.volume_eq_prod]
  exact hpos.mul_prod hmom

private lemma coupledPosIntegral_eq {β k_S k_D k_E k_I lam : ℝ} (hβ : 0 < β)
    (hkS : 0 < k_S) (hkD : 0 ≤ k_D) (hkE : 0 < k_E) (hkI : 0 ≤ k_I) :
    ∫ x : ℝ × ℝ, Real.exp (-β *
      (k_S / 2 * x.1 ^ 2 + k_D / 2 * (lam - x.1) ^ 2 +
        k_E / 2 * x.2 ^ 2 + k_I / 2 * (x.2 - x.1) ^ 2)) =
      Real.sqrt (2 * Real.pi / (β * (k_E + k_I))) *
        Real.sqrt (2 * Real.pi / (β * (k_S + k_D + coupledEffStiffness k_E k_I))) *
        Real.exp (-β * (k_D * lam ^ 2 / 2 * (k_S + coupledEffStiffness k_E k_I) /
          (k_S + k_D + coupledEffStiffness k_E k_I))) := by
  have hint := coupledPosIntegrand_integrable (lam := lam) hβ hkS hkD hkE hkI
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [integral_prod _ hint]
  set keff : ℝ := coupledEffStiffness k_E k_I
  have hkeff_nonneg : 0 ≤ keff := by dsimp [keff, coupledEffStiffness]; positivity
  have hkEI_ne : k_E + k_I ≠ 0 := by linarith
  set ktot : ℝ := k_S + k_D + keff
  have hktot_pos : 0 < ktot := by linarith
  have hcS_pos : 0 < β * ktot / 2 := by positivity
  have hinner : ∀ xS : ℝ,
      (∫ xE : ℝ, Real.exp (-β * (k_S / 2 * xS ^ 2 + k_D / 2 * (lam - xS) ^ 2 +
          k_E / 2 * xE ^ 2 + k_I / 2 * (xE - xS) ^ 2))) =
        Real.sqrt (2 * Real.pi / (β * (k_E + k_I))) *
          Real.exp (-(β * k_D * lam ^ 2 / 2)) *
          Real.exp ((β * k_D * lam) * xS - (β * ktot / 2) * xS ^ 2) := by
    intro xS
    have hexp_eq : (fun xE : ℝ ↦ Real.exp (-β * (k_S / 2 * xS ^ 2 + k_D / 2 * (lam - xS) ^ 2 +
          k_E / 2 * xE ^ 2 + k_I / 2 * (xE - xS) ^ 2))) =
        fun xE : ℝ ↦
          (Real.exp (-(β * k_D * lam ^ 2 / 2)) *
            Real.exp ((β * k_D * lam) * xS - (β * ktot / 2) * xS ^ 2)) *
            Real.exp (-(β * (k_E + k_I) / 2) * (xE - (k_I / (k_E + k_I)) * xS) ^ 2) := by
      funext xE
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; dsimp [ktot, keff, coupledEffStiffness]; field_simp [hkEI_ne]; ring
    rw [hexp_eq, integral_const_mul,
      integral_sub_right_eq_self (fun y : ℝ ↦ Real.exp (-(β * (k_E + k_I) / 2) * y ^ 2)),
      integral_gaussian]
    rw [show Real.pi / (β * (k_E + k_I) / 2) = 2 * Real.pi / (β * (k_E + k_I)) by field_simp]
    ring
  simp_rw [hinner, integral_const_mul, Real.integral_exp_linear_sub_sq hcS_pos (β * k_D * lam)]
  rw [show Real.pi / (β * ktot / 2) = 2 * Real.pi / (β * ktot) by field_simp]
  have hexp_comb :
      Real.exp (-(β * k_D * lam ^ 2 / 2)) *
          Real.exp ((β * k_D * lam) ^ 2 / (4 * (β * ktot / 2))) =
        Real.exp (-β * (k_D * lam ^ 2 / 2 * (k_S + keff) / ktot)) := by
    rw [← Real.exp_add]; congr 1; dsimp [ktot]; field_simp [hβ.ne', hktot_pos.ne']; ring
  rw [← hexp_comb]; ring

/-- **Exact 4D Gaussian partition function `Z(λ)`** for the coupled harmonic oscillator system. -/
theorem canonicalPartition_coupledTotalHam {β m_S m_E k_S k_D k_E k_I : ℝ}
    (hβ : 0 < β) (hmS : 0 < m_S) (hmE : 0 < m_E) (hkS : 0 < k_S) (hkD : 0 ≤ k_D)
    (hkE : 0 < k_E) (hkI : 0 ≤ k_I) (lam : ℝ) :
    canonicalPartition volume β (coupledTotalHam m_S m_E k_S k_D k_E k_I lam) =
      (2 * Real.pi / β) ^ 2 *
        Real.sqrt (m_S * m_E / ((k_E + k_I) * (k_S + k_D + coupledEffStiffness k_E k_I))) *
        Real.exp (-β * (k_D * lam ^ 2 / 2 * (k_S + coupledEffStiffness k_E k_I) /
          (k_S + k_D + coupledEffStiffness k_E k_I))) := by
  let fPos : ℝ × ℝ → ℝ := fun x ↦ Real.exp (-β *
    (k_S / 2 * x.1 ^ 2 + k_D / 2 * (lam - x.1) ^ 2 +
      k_E / 2 * x.2 ^ 2 + k_I / 2 * (x.2 - x.1) ^ 2))
  let fMom : ℝ × ℝ → ℝ := fun p ↦
    Real.exp (-(β / (2 * m_S)) * p.1 ^ 2) * Real.exp (-(β / (2 * m_E)) * p.2 ^ 2)
  have hsplit : (fun Γ : (ℝ × ℝ) × (ℝ × ℝ) ↦
        Real.exp (-β * coupledTotalHam m_S m_E k_S k_D k_E k_I lam Γ)) =
      fun Γ ↦ fPos Γ.1 * fMom Γ.2 := by
    funext ⟨⟨xS, xE⟩, ⟨pS, pE⟩⟩
    dsimp only [fPos, fMom]
    rw [coupledTotalHam_apply, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  have hmom : (∫ p : ℝ × ℝ, fMom p) =
      Real.sqrt (2 * Real.pi * m_S / β) * Real.sqrt (2 * Real.pi * m_E / β) := by
    dsimp only [fMom]
    rw [Measure.volume_eq_prod,
      integral_prod_mul (f := fun pS : ℝ ↦ Real.exp (-(β / (2 * m_S)) * pS ^ 2))
        (g := fun pE : ℝ ↦ Real.exp (-(β / (2 * m_E)) * pE ^ 2)),
      integral_gaussian, integral_gaussian,
      show Real.pi / (β / (2 * m_S)) = 2 * Real.pi * m_S / β by field_simp,
      show Real.pi / (β / (2 * m_E)) = 2 * Real.pi * m_E / β by field_simp]
  rw [canonicalPartition_def, hsplit, Measure.volume_eq_prod,
    integral_prod_mul (f := fPos) (g := fMom), hmom]
  dsimp only [fPos]
  rw [coupledPosIntegral_eq hβ hkS hkD hkE hkI]
  set keff : ℝ := coupledEffStiffness k_E k_I
  have hkeff_nonneg : 0 ≤ keff := by dsimp [keff, coupledEffStiffness]; positivity
  have hkEI_pos : 0 < k_E + k_I := by linarith
  have hktot_pos : 0 < k_S + k_D + keff := by linarith
  have hsqrt_prod :
      Real.sqrt (2 * Real.pi / (β * (k_E + k_I))) *
          Real.sqrt (2 * Real.pi / (β * (k_S + k_D + keff))) *
          (Real.sqrt (2 * Real.pi * m_S / β) * Real.sqrt (2 * Real.pi * m_E / β)) =
        (2 * Real.pi / β) ^ 2 *
          Real.sqrt (m_S * m_E / ((k_E + k_I) * (k_S + k_D + keff))) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_mul (by positivity)]
    have hrad :
        (2 * Real.pi / (β * (k_E + k_I)) * (2 * Real.pi / (β * (k_S + k_D + keff)))) *
            (2 * Real.pi * m_S / β * (2 * Real.pi * m_E / β)) =
          ((2 * Real.pi / β) ^ 2) ^ 2 * (m_S * m_E / ((k_E + k_I) * (k_S + k_D + keff))) := by
      field_simp
    rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  rw [← hsqrt_prod]; ring

/-- Positivity of the full-canonical coupled-oscillator partition function `Z(λ)`. -/
theorem canonicalPartition_coupledTotalHam_pos {β m_S m_E k_S k_D k_E k_I : ℝ}
    (hβ : 0 < β) (hmS : 0 < m_S) (hmE : 0 < m_E) (hkS : 0 < k_S) (hkD : 0 ≤ k_D)
    (hkE : 0 < k_E) (hkI : 0 ≤ k_I) (lam : ℝ) :
    0 < canonicalPartition volume β (coupledTotalHam m_S m_E k_S k_D k_E k_I lam) := by
  rw [canonicalPartition_coupledTotalHam hβ hmS hmE hkS hkD hkE hkI lam]
  have hkeff : 0 ≤ coupledEffStiffness k_E k_I := by rw [coupledEffStiffness_def]; positivity
  have hsqrt : 0 < Real.sqrt (m_S * m_E /
      ((k_E + k_I) * (k_S + k_D + coupledEffStiffness k_E k_I))) :=
    Real.sqrt_pos.mpr (by positivity)
  positivity

/-- Initial partition function `Z_0` at `t = 0` (`λ(0) = 0`). -/
theorem canonicalPartition_coupledPeriodicHam_zero {β m_S m_E k_S k_D k_E k_I : ℝ}
    (hβ : 0 < β) (hmS : 0 < m_S) (hmE : 0 < m_E) (hkS : 0 < k_S) (hkD : 0 ≤ k_D)
    (hkE : 0 < k_E) (hkI : 0 ≤ k_I) (γ : ℝ) :
    canonicalPartition volume β (coupledPeriodicHam m_S m_E k_S k_D k_E k_I γ 0) =
      (2 * Real.pi / β) ^ 2 *
        Real.sqrt (m_S * m_E / ((k_E + k_I) * (k_S + k_D + coupledEffStiffness k_E k_I))) := by
  rw [coupledPeriodicHam_zero,
    canonicalPartition_coupledTotalHam hβ hmS hmE hkS hkD hkE hkI 0]
  simp

/-- Exact partition-function ratio `Z_τ / Z_0 = exp (-β ΔF)` for the coupled oscillator system. -/
theorem canonicalPartition_coupledPeriodicHam_div {β m_S m_E k_S k_D k_E k_I : ℝ}
    (hβ : 0 < β) (hmS : 0 < m_S) (hmE : 0 < m_E) (hkS : 0 < k_S) (hkD : 0 ≤ k_D)
    (hkE : 0 < k_E) (hkI : 0 ≤ k_I) (γ τ : ℝ) :
    canonicalPartition volume β (coupledPeriodicHam m_S m_E k_S k_D k_E k_I γ τ) /
        canonicalPartition volume β (coupledPeriodicHam m_S m_E k_S k_D k_E k_I γ 0) =
      Real.exp (-β * coupledFreeEnergy k_S k_D k_E k_I γ τ) := by
  rw [coupledPeriodicHam_eq,
    canonicalPartition_coupledTotalHam hβ hmS hmE hkS hkD hkE hkI (Real.sin (γ * τ)),
    canonicalPartition_coupledPeriodicHam_zero hβ hmS hmE hkS hkD hkE hkI γ]
  have hkeff : 0 ≤ coupledEffStiffness k_E k_I := by rw [coupledEffStiffness_def]; positivity
  have hpref :
      (2 * Real.pi / β) ^ 2 *
          Real.sqrt (m_S * m_E / ((k_E + k_I) * (k_S + k_D + coupledEffStiffness k_E k_I))) ≠
        0 := by
    have h1 : 0 < (2 * Real.pi / β) ^ 2 := by positivity
    have h2 : 0 < Real.sqrt (m_S * m_E /
        ((k_E + k_I) * (k_S + k_D + coupledEffStiffness k_E k_I))) :=
      Real.sqrt_pos.mpr (by positivity)
    exact mul_ne_zero h1.ne' h2.ne'
  rw [mul_div_cancel_left₀ _ hpref, coupledFreeEnergy_def]

/-- Exact equilibrium free-energy difference `freeEnergyDiff` between `t = 0` and `t = τ`. -/
theorem freeEnergyDiff_coupledPeriodicHam {β m_S m_E k_S k_D k_E k_I : ℝ}
    (hβ : 0 < β) (hmS : 0 < m_S) (hmE : 0 < m_E) (hkS : 0 < k_S) (hkD : 0 ≤ k_D)
    (hkE : 0 < k_E) (hkI : 0 ≤ k_I) (γ τ : ℝ) :
    freeEnergyDiff volume β (coupledPeriodicHam m_S m_E k_S k_D k_E k_I γ 0)
        (coupledPeriodicHam m_S m_E k_S k_D k_E k_I γ τ) =
      coupledFreeEnergy k_S k_D k_E k_I γ τ := by
  rw [freeEnergyDiff_def,
    canonicalPartition_coupledPeriodicHam_div hβ hmS hmE hkS hkD hkE hkI γ τ, Real.log_exp]
  field_simp [hβ.ne']

/-- Deterministic Jarzynski work `W_J(Γ₀) = H(τ, Φ_τ(Γ₀)) - H(0, Γ₀)` for the periodically
driven coupled-oscillator system. -/
def coupledJarzynskiWork (m_S m_E k_S k_D k_E k_I γ τ : ℝ)
    (Γ₀ : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  jarzynskiWork coupledSymplecticForm (coupledPeriodicHam m_S m_E k_S k_D k_E k_I γ)
    (lipschitzWith_coupledOscillatorSuspension m_S m_E k_S k_D k_E k_I γ) τ Γ₀

theorem coupledJarzynskiWork_def (m_S m_E k_S k_D k_E k_I γ τ : ℝ)
    (Γ₀ : (ℝ × ℝ) × (ℝ × ℝ)) :
    coupledJarzynskiWork m_S m_E k_S k_D k_E k_I γ τ Γ₀ =
      coupledPeriodicHam m_S m_E k_S k_D k_E k_I γ τ
          (coupledFlow m_S m_E k_S k_D k_E k_I γ 0 τ Γ₀) -
        coupledPeriodicHam m_S m_E k_S k_D k_E k_I γ 0 Γ₀ := by
  rw [coupledJarzynskiWork, jarzynskiWork_def, coupledFlow_def]

/-- Full-canonical Jarzynski equality in partition-ratio form for the coupled harmonic oscillator
pair. -/
theorem coupledFullCanonicalJE_ratio (β m_S m_E k_S k_D k_E k_I γ τ : ℝ) :
    canonicalAvg volume β (coupledPeriodicHam m_S m_E k_S k_D k_E k_I γ 0)
        (fun Γ₀ ↦ Real.exp (-β * coupledJarzynskiWork m_S m_E k_S k_D k_E k_I γ τ Γ₀)) =
      canonicalPartition volume β (coupledPeriodicHam m_S m_E k_S k_D k_E k_I γ τ) /
        canonicalPartition volume β (coupledPeriodicHam m_S m_E k_S k_D k_E k_I γ 0) := by
  have := isAddHaarMeasure_volume_coupled
  exact jarzynskiEquality volume coupledSymplecticForm
    (lipschitzWith_coupledOscillatorSuspension m_S m_E k_S k_D k_E k_I γ)
    (contDiff_coupledPeriodicHam m_S m_E k_S k_D k_E k_I γ) β τ

/-- **Exact full-canonical Jarzynski equality**:
`⟨exp (-β W_J)⟩_0 = exp (-β ΔF)` with `ΔF = coupledFreeEnergy k_S k_D k_E k_I γ τ`. -/
theorem coupledFullCanonicalJE {β m_S m_E k_S k_D k_E k_I : ℝ}
    (hβ : 0 < β) (hmS : 0 < m_S) (hmE : 0 < m_E) (hkS : 0 < k_S) (hkD : 0 ≤ k_D)
    (hkE : 0 < k_E) (hkI : 0 ≤ k_I) (γ τ : ℝ) :
    canonicalAvg volume β (coupledPeriodicHam m_S m_E k_S k_D k_E k_I γ 0)
        (fun Γ₀ ↦ Real.exp (-β * coupledJarzynskiWork m_S m_E k_S k_D k_E k_I γ τ Γ₀)) =
      Real.exp (-β * coupledFreeEnergy k_S k_D k_E k_I γ τ) := by
  rw [coupledFullCanonicalJE_ratio,
    canonicalPartition_coupledPeriodicHam_div hβ hmS hmE hkS hkD hkE hkI γ τ]

/-- Full-canonical Jarzynski equality in the cyclic case `B = sin (γ τ) = 0`:
`⟨exp (-β W_J)⟩_0 = 1`. -/
theorem coupledFullCanonicalJE_of_sin_eq_zero {β m_S m_E k_S k_D k_E k_I γ τ : ℝ}
    (hβ : 0 < β) (hmS : 0 < m_S) (hmE : 0 < m_E) (hkS : 0 < k_S) (hkD : 0 ≤ k_D)
    (hkE : 0 < k_E) (hkI : 0 ≤ k_I) (hsin : Real.sin (γ * τ) = 0) :
    canonicalAvg volume β (coupledPeriodicHam m_S m_E k_S k_D k_E k_I γ 0)
        (fun Γ₀ ↦ Real.exp (-β * coupledJarzynskiWork m_S m_E k_S k_D k_E k_I γ τ Γ₀)) =
      1 := by
  rw [coupledFullCanonicalJE hβ hmS hmE hkS hkD hkE hkI γ τ, coupledFreeEnergy_def, hsin]
  simp

/-! ### 4. Truncated Canonical Ensemble, Asymptotic Recovery, and Thermal Scaling -/

/-- Truncated phase-space box `[-L, L]² × [-M, M]²` for `(x_S, x_E)` and `(p_S, p_E)`. -/
def coupledBox (L M : ℝ) : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (Icc (-L) L ×ˢ Icc (-L) L) ×ˢ (Icc (-M) M ×ˢ Icc (-M) M)

theorem coupledBox_def (L M : ℝ) :
    coupledBox L M = (Icc (-L) L ×ˢ Icc (-L) L) ×ˢ (Icc (-M) M ×ˢ Icc (-M) M) := by rfl

theorem measurableSet_coupledBox (L M : ℝ) : MeasurableSet (coupledBox L M) :=
  (measurableSet_Icc.prod measurableSet_Icc).prod (measurableSet_Icc.prod measurableSet_Icc)

theorem mem_coupledBox_iff (L M : ℝ) (Γ : (ℝ × ℝ) × (ℝ × ℝ)) :
    Γ ∈ coupledBox L M ↔ |Γ.1.1| ≤ L ∧ |Γ.1.2| ≤ L ∧ |Γ.2.1| ≤ M ∧ |Γ.2.2| ≤ M := by
  simp only [coupledBox_def, mem_prod, mem_Icc, abs_le]; tauto

/-- Truncated canonical partition function `Z_0(L, M)` over `[-L, L]² × [-M, M]²`. -/
def coupledTruncatedPartition (β m_S m_E k_S k_D k_E k_I L M : ℝ) : ℝ :=
  ∫ Γ in coupledBox L M, canonicalWeight β (coupledTotalHam m_S m_E k_S k_D k_E k_I 0) Γ

theorem coupledTruncatedPartition_def (β m_S m_E k_S k_D k_E k_I L M : ℝ) :
    coupledTruncatedPartition β m_S m_E k_S k_D k_E k_I L M =
      ∫ Γ in coupledBox L M,
        canonicalWeight β (coupledTotalHam m_S m_E k_S k_D k_E k_I 0) Γ := by rfl

/-- Truncated canonical probability density supported on `[-L, L]² × [-M, M]²`. -/
def coupledTruncatedWeight (β m_S m_E k_S k_D k_E k_I L M : ℝ)
    (Γ : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  if |Γ.1.1| ≤ L ∧ |Γ.1.2| ≤ L ∧ |Γ.2.1| ≤ M ∧ |Γ.2.2| ≤ M then
    (coupledTruncatedPartition β m_S m_E k_S k_D k_E k_I L M)⁻¹ *
      canonicalWeight β (coupledTotalHam m_S m_E k_S k_D k_E k_I 0) Γ
  else 0

theorem coupledTruncatedWeight_def (β m_S m_E k_S k_D k_E k_I L M : ℝ)
    (Γ : (ℝ × ℝ) × (ℝ × ℝ)) :
    coupledTruncatedWeight β m_S m_E k_S k_D k_E k_I L M Γ =
      if |Γ.1.1| ≤ L ∧ |Γ.1.2| ≤ L ∧ |Γ.2.1| ≤ M ∧ |Γ.2.2| ≤ M then
        (coupledTruncatedPartition β m_S m_E k_S k_D k_E k_I L M)⁻¹ *
          canonicalWeight β (coupledTotalHam m_S m_E k_S k_D k_E k_I 0) Γ
      else 0 := by rfl

/-- Truncated canonical expectation `⟨f⟩_{0;L,M}` over `[-L, L]² × [-M, M]²`. -/
def coupledTruncatedAvg (β m_S m_E k_S k_D k_E k_I L M : ℝ)
    (f : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ) : ℝ :=
  (coupledTruncatedPartition β m_S m_E k_S k_D k_E k_I L M)⁻¹ *
    ∫ Γ in coupledBox L M, f Γ * canonicalWeight β (coupledTotalHam m_S m_E k_S k_D k_E k_I 0) Γ

theorem coupledTruncatedAvg_def (β m_S m_E k_S k_D k_E k_I L M : ℝ)
    (f : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ) :
    coupledTruncatedAvg β m_S m_E k_S k_D k_E k_I L M f =
      (coupledTruncatedPartition β m_S m_E k_S k_D k_E k_I L M)⁻¹ *
        ∫ Γ in coupledBox L M,
          f Γ * canonicalWeight β (coupledTotalHam m_S m_E k_S k_D k_E k_I 0) Γ := by rfl

/-- Integrating `f * coupledTruncatedWeight` over all of phase space equals
`coupledTruncatedAvg ... f`. -/
theorem integral_mul_coupledTruncatedWeight (β m_S m_E k_S k_D k_E k_I L M : ℝ)
    (f : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ) :
    (∫ Γ, f Γ * coupledTruncatedWeight β m_S m_E k_S k_D k_E k_I L M Γ) =
      coupledTruncatedAvg β m_S m_E k_S k_D k_E k_I L M f := by
  have hpt : (fun Γ ↦ f Γ * coupledTruncatedWeight β m_S m_E k_S k_D k_E k_I L M Γ) =
      (coupledBox L M).indicator fun Γ ↦
        (coupledTruncatedPartition β m_S m_E k_S k_D k_E k_I L M)⁻¹ *
          (f Γ * canonicalWeight β (coupledTotalHam m_S m_E k_S k_D k_E k_I 0) Γ) := by
    funext Γ
    rw [coupledTruncatedWeight_def]
    by_cases hmem : Γ ∈ coupledBox L M
    · have hcond := (mem_coupledBox_iff L M Γ).mp hmem
      simp only [hcond, and_self, ↓reduceIte, indicator_of_mem hmem]
      ring
    · have hcond : ¬(|Γ.1.1| ≤ L ∧ |Γ.1.2| ≤ L ∧ |Γ.2.1| ≤ M ∧ |Γ.2.2| ≤ M) :=
        fun h ↦ hmem ((mem_coupledBox_iff L M Γ).mpr h)
      simp only [hcond, ↓reduceIte, mul_zero, indicator_of_notMem hmem]
  rw [hpt, integral_indicator (measurableSet_coupledBox L M), integral_const_mul,
    coupledTruncatedAvg_def]

private lemma volume_coupledBox_pos {L M : ℝ} (hL : 0 < L) (hM : 0 < M) :
    0 < volume.real (coupledBox L M) := by
  have hvol : (volume : Measure ((ℝ × ℝ) × (ℝ × ℝ))) (coupledBox L M) =
      (ENNReal.ofReal (2 * L) * ENNReal.ofReal (2 * L)) *
        (ENNReal.ofReal (2 * M) * ENNReal.ofReal (2 * M)) := by
    rw [coupledBox_def, Measure.volume_eq_prod, Measure.prod_prod]
    congr 1 <;>
      · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
        congr 1 <;> ring_nf
  have hreal : volume.real (coupledBox L M) = (2 * L * (2 * L)) * (2 * M * (2 * M)) := by
    rw [Measure.real, hvol, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
  rw [hreal]; positivity

private lemma isCompact_coupledBox (L M : ℝ) : IsCompact (coupledBox L M) :=
  (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)

private lemma setIntegral_pos_of_continuous_pos {f : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ}
    (hf_cont : Continuous f) (hf_pos : ∀ Γ, 0 < f Γ) {L M : ℝ} (hL : 0 < L) (hM : 0 < M) :
    0 < ∫ Γ in coupledBox L M, f Γ := by
  have hcomp := isCompact_coupledBox L M
  have hne : (coupledBox L M).Nonempty :=
    ⟨0, (mem_coupledBox_iff L M 0).mpr (by simp [hL.le, hM.le])⟩
  obtain ⟨Γ₀, _, hmin⟩ := hcomp.exists_isMinOn hne hf_cont.continuousOn
  have hmono : ∫ _ in coupledBox L M, f Γ₀ ≤ ∫ Γ in coupledBox L M, f Γ :=
    setIntegral_mono_on (integrableOn_const hcomp.measure_lt_top.ne)
      (hf_cont.continuousOn.integrableOn_compact hcomp) (measurableSet_coupledBox L M)
      fun Γ hΓ ↦ hmin hΓ
  have hconst : ∫ _ in coupledBox L M, f Γ₀ = volume.real (coupledBox L M) * f Γ₀ := by simp
  rw [hconst] at hmono
  exact lt_of_lt_of_le (mul_pos (volume_coupledBox_pos hL hM) (hf_pos Γ₀)) hmono

private lemma continuous_coupledTotalHam (m_S m_E k_S k_D k_E k_I lam : ℝ) :
    Continuous (coupledTotalHam m_S m_E k_S k_D k_E k_I lam) := by
  have hfun : coupledTotalHam m_S m_E k_S k_D k_E k_I lam =
      fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦
        q.2.1 ^ 2 / (2 * m_S) + k_S / 2 * q.1.1 ^ 2 + k_D / 2 * (lam - q.1.1) ^ 2 +
          (q.2.2 ^ 2 / (2 * m_E) + k_E / 2 * q.1.2 ^ 2) + k_I / 2 * (q.1.2 - q.1.1) ^ 2 := by
    funext ⟨⟨xS, xE⟩, ⟨pS, pE⟩⟩
    exact coupledTotalHam_apply _ _ _ _ _ _ _ xS xE pS pE
  rw [hfun]; fun_prop

/-- Strict positivity of the truncated partition function `Z_0(L, M)` for `0 < L, 0 < M`. -/
theorem coupledTruncatedPartition_pos (β m_S m_E k_S k_D k_E k_I : ℝ)
    {L M : ℝ} (hL : 0 < L) (hM : 0 < M) :
    0 < coupledTruncatedPartition β m_S m_E k_S k_D k_E k_I L M := by
  rw [coupledTruncatedPartition_def]
  have hrew : (fun Γ ↦ canonicalWeight β (coupledTotalHam m_S m_E k_S k_D k_E k_I 0) Γ) =
      fun Γ ↦ Real.exp (-β * coupledTotalHam m_S m_E k_S k_D k_E k_I 0 Γ) := by
    funext Γ; exact canonicalWeight_apply _ _ _
  rw [hrew]
  exact setIntegral_pos_of_continuous_pos
    (Real.continuous_exp.comp (continuous_const.mul (continuous_coupledTotalHam _ _ _ _ _ _ _)))
    (fun _ ↦ Real.exp_pos _) hL hM

/-- Probability normalization: `⟨1⟩_{0;L,M} = 1` for `0 < L, 0 < M`. -/
theorem coupledTruncatedAvg_const_one (β m_S m_E k_S k_D k_E k_I : ℝ)
    {L M : ℝ} (hL : 0 < L) (hM : 0 < M) :
    coupledTruncatedAvg β m_S m_E k_S k_D k_E k_I L M (fun _ ↦ 1) = 1 := by
  have hpos := coupledTruncatedPartition_pos β m_S m_E k_S k_D k_E k_I hL hM
  simp only [coupledTruncatedAvg_def, one_mul, ← coupledTruncatedPartition_def]
  exact inv_mul_cancel₀ hpos.ne'

/-- Unit normalization of the truncated probability density `coupledTruncatedWeight`. -/
theorem integral_coupledTruncatedWeight (β m_S m_E k_S k_D k_E k_I : ℝ)
    {L M : ℝ} (hL : 0 < L) (hM : 0 < M) :
    (∫ Γ, coupledTruncatedWeight β m_S m_E k_S k_D k_E k_I L M Γ) = 1 := by
  simpa using (integral_mul_coupledTruncatedWeight β m_S m_E k_S k_D k_E k_I L M
    (fun _ ↦ 1)).trans (coupledTruncatedAvg_const_one β m_S m_E k_S k_D k_E k_I hL hM)

/-- Strict positivity of the truncated Jarzynski exponential expectation for `0 < L, 0 < M`. -/
theorem coupledTruncatedAvg_jarzynski_pos (β m_S m_E k_S k_D k_E k_I γ τ : ℝ)
    {L M : ℝ} (hL : 0 < L) (hM : 0 < M) :
    0 < coupledTruncatedAvg β m_S m_E k_S k_D k_E k_I L M
      (fun Γ₀ ↦ Real.exp (-β * coupledJarzynskiWork m_S m_E k_S k_D k_E k_I γ τ Γ₀)) := by
  have hZpos := coupledTruncatedPartition_pos β m_S m_E k_S k_D k_E k_I hL hM
  rw [coupledTruncatedAvg_def]
  refine mul_pos (inv_pos.mpr hZpos) ?_
  have hcont_flow : Continuous (coupledFlow m_S m_E k_S k_D k_E k_I γ 0 τ) := by
    have heq : coupledFlow m_S m_E k_S k_D k_E k_I γ 0 τ =
        fun Γ₀ ↦ coupledSymplecticForm.timeDependentHamiltonianFlow
          (coupledPeriodicHam m_S m_E k_S k_D k_E k_I γ)
          (lipschitzWith_coupledOscillatorSuspension m_S m_E k_S k_D k_E k_I γ) 0 τ Γ₀ := by
      funext Γ₀; exact coupledFlow_def _ _ _ _ _ _ _ _ _ _
    rw [heq]
    exact (coupledSymplecticForm.continuous_timeDependentHamiltonianFlow
      (coupledPeriodicHam m_S m_E k_S k_D k_E k_I γ)
      (lipschitzWith_coupledOscillatorSuspension m_S m_E k_S k_D k_E k_I γ)).comp
      ((continuous_const : Continuous fun _ : (ℝ × ℝ) × (ℝ × ℝ) ↦ ((0 : ℝ), τ)).prodMk
        continuous_id)
  have hcont_H0 := continuous_coupledTotalHam m_S m_E k_S k_D k_E k_I 0
  have hcont_Htau : Continuous (coupledPeriodicHam m_S m_E k_S k_D k_E k_I γ τ) := by
    rw [coupledPeriodicHam_eq]; exact continuous_coupledTotalHam _ _ _ _ _ _ _
  have hcont_work : Continuous (coupledJarzynskiWork m_S m_E k_S k_D k_E k_I γ τ) := by
    have : coupledJarzynskiWork m_S m_E k_S k_D k_E k_I γ τ =
        fun Γ₀ ↦ coupledPeriodicHam m_S m_E k_S k_D k_E k_I γ τ
            (coupledFlow m_S m_E k_S k_D k_E k_I γ 0 τ Γ₀) -
          coupledTotalHam m_S m_E k_S k_D k_E k_I 0 Γ₀ := by
      funext Γ₀; rw [coupledJarzynskiWork_def, coupledPeriodicHam_zero]
    rw [this]; exact (hcont_Htau.comp hcont_flow).sub hcont_H0
  have hrew : (fun Γ₀ ↦
      Real.exp (-β * coupledJarzynskiWork m_S m_E k_S k_D k_E k_I γ τ Γ₀) *
        canonicalWeight β (coupledTotalHam m_S m_E k_S k_D k_E k_I 0) Γ₀) =
      fun Γ₀ ↦ Real.exp (-β * coupledJarzynskiWork m_S m_E k_S k_D k_E k_I γ τ Γ₀) *
        Real.exp (-β * coupledTotalHam m_S m_E k_S k_D k_E k_I 0 Γ₀) := by
    funext Γ₀; rw [canonicalWeight_apply]
  rw [hrew]
  exact setIntegral_pos_of_continuous_pos
    ((Real.continuous_exp.comp (continuous_const.mul hcont_work)).mul
      (Real.continuous_exp.comp (continuous_const.mul hcont_H0)))
    (fun _ ↦ mul_pos (Real.exp_pos _) (Real.exp_pos _)) hL hM

private lemma tendsto_box_setIntegral {g : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ} (hg : Integrable g volume) :
    Tendsto (fun p : ℝ × ℝ ↦ ∫ Γ in coupledBox p.1 p.2, g Γ) (atTop ×ˢ atTop)
      (𝓝 (∫ Γ, g Γ)) := by
  have hrew : (fun p : ℝ × ℝ ↦ ∫ Γ in coupledBox p.1 p.2, g Γ) =
      fun p : ℝ × ℝ ↦ ∫ Γ, (coupledBox p.1 p.2).indicator g Γ := by
    funext p; exact (integral_indicator (measurableSet_coupledBox p.1 p.2)).symm
  rw [hrew]
  refine tendsto_integral_filter_of_dominated_convergence (fun Γ ↦ ‖g Γ‖)
    (Filter.Eventually.of_forall fun p ↦ hg.aestronglyMeasurable.indicator
      (measurableSet_coupledBox p.1 p.2))
    (Filter.Eventually.of_forall fun p ↦ Filter.Eventually.of_forall fun Γ ↦ ?_)
    hg.norm (Filter.Eventually.of_forall fun Γ ↦ ?_)
  · by_cases hmem : Γ ∈ coupledBox p.1 p.2 <;> simp [hmem]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [(eventually_ge_atTop (max |Γ.1.1| |Γ.1.2|)).prod_mk
      (eventually_ge_atTop (max |Γ.2.1| |Γ.2.2|))] with p hp
    have hmem : Γ ∈ coupledBox p.1 p.2 := (mem_coupledBox_iff p.1 p.2 Γ).mpr
      ⟨(le_max_left _ _).trans hp.1, (le_max_right _ _).trans hp.1,
       (le_max_left _ _).trans hp.2, (le_max_right _ _).trans hp.2⟩
    exact (indicator_of_mem hmem g).symm

/-- Recovery of the full-canonical partition function `Z_0` from `Z_0(L, M)` as `min L M → ∞`. -/
theorem tendsto_coupledTruncatedPartition {β m_S m_E k_S k_D k_E k_I : ℝ}
    (hβ : 0 < β) (hmS : 0 < m_S) (hmE : 0 < m_E) (hkS : 0 < k_S) (hkD : 0 ≤ k_D)
    (hkE : 0 < k_E) (hkI : 0 ≤ k_I) :
    Tendsto (fun p : ℝ × ℝ ↦ coupledTruncatedPartition β m_S m_E k_S k_D k_E k_I p.1 p.2)
      (atTop ×ˢ atTop)
      (𝓝 (canonicalPartition volume β (coupledTotalHam m_S m_E k_S k_D k_E k_I 0))) := by
  have hrew : (fun Γ ↦ canonicalWeight β (coupledTotalHam m_S m_E k_S k_D k_E k_I 0) Γ) =
      fun Γ ↦ Real.exp (-β * coupledTotalHam m_S m_E k_S k_D k_E k_I 0 Γ) := by
    funext Γ; exact canonicalWeight_apply _ _ _
  have h := tendsto_box_setIntegral
    (integrable_canonicalWeight_coupledTotalHam hβ hmS hmE hkS hkD hkE hkI 0)
  rw [canonicalPartition_def, ← hrew]
  exact h

/-- General dominated-convergence recovery of `⟨f⟩_0` from `⟨f⟩_{0;L,M}` as `min L M → ∞`. -/
theorem tendsto_coupledTruncatedAvg {β m_S m_E k_S k_D k_E k_I : ℝ}
    (hβ : 0 < β) (hmS : 0 < m_S) (hmE : 0 < m_E) (hkS : 0 < k_S) (hkD : 0 ≤ k_D)
    (hkE : 0 < k_E) (hkI : 0 ≤ k_I) {f : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ}
    (hf : Integrable (fun Γ ↦ f Γ * canonicalWeight β (coupledTotalHam m_S m_E k_S k_D k_E k_I 0) Γ)
      volume) :
    Tendsto (fun p : ℝ × ℝ ↦ coupledTruncatedAvg β m_S m_E k_S k_D k_E k_I p.1 p.2 f)
      (atTop ×ˢ atTop)
      (𝓝 (canonicalAvg volume β (coupledTotalHam m_S m_E k_S k_D k_E k_I 0) f)) := by
  have hden := tendsto_coupledTruncatedPartition hβ hmS hmE hkS hkD hkE hkI
  have hnum := tendsto_box_setIntegral hf
  have hZpos := canonicalPartition_coupledTotalHam_pos hβ hmS hmE hkS hkD hkE hkI 0
  have hnum_rew : (∫ Γ, f Γ * canonicalWeight β (coupledTotalHam m_S m_E k_S k_D k_E k_I 0) Γ) =
      ∫ Γ, f Γ * Real.exp (-β * coupledTotalHam m_S m_E k_S k_D k_E k_I 0 Γ) := by
    congr 1; funext Γ; rw [canonicalWeight_apply]
  rw [hnum_rew] at hnum
  have hrew : (fun p : ℝ × ℝ ↦ coupledTruncatedAvg β m_S m_E k_S k_D k_E k_I p.1 p.2 f) =
      fun p : ℝ × ℝ ↦
        (coupledTruncatedPartition β m_S m_E k_S k_D k_E k_I p.1 p.2)⁻¹ *
          ∫ Γ in coupledBox p.1 p.2,
            f Γ * canonicalWeight β (coupledTotalHam m_S m_E k_S k_D k_E k_I 0) Γ := by
    funext p; exact coupledTruncatedAvg_def _ _ _ _ _ _ _ _ _ f
  rw [hrew, canonicalAvg_def]
  exact (hden.inv₀ hZpos.ne').mul hnum

/-- Global integrability of `exp (-β W_J) * exp (-β H_0)` via Liouville volume preservation. -/
theorem integrable_exp_neg_jarzynskiWork_mul_canonicalWeight {β m_S m_E k_S k_D k_E k_I : ℝ}
    (hβ : 0 < β) (hmS : 0 < m_S) (hmE : 0 < m_E) (hkS : 0 < k_S) (hkD : 0 ≤ k_D)
    (hkE : 0 < k_E) (hkI : 0 ≤ k_I) (γ τ : ℝ) :
    Integrable (fun Γ₀ ↦
      Real.exp (-β * coupledJarzynskiWork m_S m_E k_S k_D k_E k_I γ τ Γ₀) *
        canonicalWeight β (coupledTotalHam m_S m_E k_S k_D k_E k_I 0) Γ₀) volume := by
  have hrew : (fun Γ₀ ↦
      Real.exp (-β * coupledJarzynskiWork m_S m_E k_S k_D k_E k_I γ τ Γ₀) *
        canonicalWeight β (coupledTotalHam m_S m_E k_S k_D k_E k_I 0) Γ₀) =
      fun Γ₀ ↦ canonicalWeight β (coupledTotalHam m_S m_E k_S k_D k_E k_I (Real.sin (γ * τ)))
        (coupledFlow m_S m_E k_S k_D k_E k_I γ 0 τ Γ₀) := by
    funext Γ₀
    rw [coupledJarzynskiWork_def, canonicalWeight_apply, canonicalWeight_apply,
      coupledPeriodicHam_eq, coupledPeriodicHam_zero, ← Real.exp_add]
    congr 1; ring
  rw [hrew]
  exact (measurePreserving_coupledFlow m_S m_E k_S k_D k_E k_I γ 0 τ).integrable_comp_of_integrable
    (integrable_canonicalWeight_coupledTotalHam hβ hmS hmE hkS hkD hkE hkI (Real.sin (γ * τ)))

/-- **Asymptotic recovery of the full Jarzynski equality from truncated ensembles**:
`⟨exp (-β W_J)⟩_{0;L,M} → ⟨exp (-β W_J)⟩_0 = exp (-β ΔF)` as `min L M → ∞`. -/
theorem tendsto_coupledTruncatedAvg_jarzynski {β m_S m_E k_S k_D k_E k_I : ℝ}
    (hβ : 0 < β) (hmS : 0 < m_S) (hmE : 0 < m_E) (hkS : 0 < k_S) (hkD : 0 ≤ k_D)
    (hkE : 0 < k_E) (hkI : 0 ≤ k_I) (γ τ : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦
        coupledTruncatedAvg β m_S m_E k_S k_D k_E k_I p.1 p.2
          (fun Γ₀ ↦ Real.exp (-β * coupledJarzynskiWork m_S m_E k_S k_D k_E k_I γ τ Γ₀)))
      (atTop ×ˢ atTop)
      (𝓝 (Real.exp (-β * coupledFreeEnergy k_S k_D k_E k_I γ τ))) := by
  have hlim := tendsto_coupledTruncatedAvg hβ hmS hmE hkS hkD hkE hkI
    (integrable_exp_neg_jarzynskiWork_mul_canonicalWeight hβ hmS hmE hkS hkD hkE hkI γ τ)
  have hje := coupledFullCanonicalJE hβ hmS hmE hkS hkD hkE hkI γ τ
  rw [coupledPeriodicHam_zero] at hje
  rwa [hje] at hlim

/-- Cyclic case (`sin (γ τ) = 0`) of the asymptotic recovery `⟨exp (-β W_J)⟩_{0;L,M} → 1` as
`min L M → ∞`. -/
theorem tendsto_coupledTruncatedAvg_jarzynski_of_sin_eq_zero {β m_S m_E k_S k_D k_E k_I γ τ : ℝ}
    (hβ : 0 < β) (hmS : 0 < m_S) (hmE : 0 < m_E) (hkS : 0 < k_S) (hkD : 0 ≤ k_D)
    (hkE : 0 < k_E) (hkI : 0 ≤ k_I) (hsin : Real.sin (γ * τ) = 0) :
    Tendsto (fun p : ℝ × ℝ ↦
        coupledTruncatedAvg β m_S m_E k_S k_D k_E k_I p.1 p.2
          (fun Γ₀ ↦ Real.exp (-β * coupledJarzynskiWork m_S m_E k_S k_D k_E k_I γ τ Γ₀)))
      (atTop ×ˢ atTop) (𝓝 1) := by
  have h := tendsto_coupledTruncatedAvg_jarzynski hβ hmS hmE hkS hkD hkE hkI γ τ
  rwa [coupledFreeEnergy_def, hsin, sq, mul_zero, mul_zero, zero_div, zero_mul, zero_div,
    mul_zero, Real.exp_zero] at h

/-- `comap min atTop` filter reformulation of `tendsto_coupledTruncatedAvg_jarzynski`. -/
theorem tendsto_coupledTruncatedAvg_jarzynski_min {β m_S m_E k_S k_D k_E k_I : ℝ}
    (hβ : 0 < β) (hmS : 0 < m_S) (hmE : 0 < m_E) (hkS : 0 < k_S) (hkD : 0 ≤ k_D)
    (hkE : 0 < k_E) (hkI : 0 ≤ k_I) (γ τ : ℝ) :
    Tendsto (fun p : ℝ × ℝ ↦
        coupledTruncatedAvg β m_S m_E k_S k_D k_E k_I p.1 p.2
          (fun Γ₀ ↦ Real.exp (-β * coupledJarzynskiWork m_S m_E k_S k_D k_E k_I γ τ Γ₀)))
      (comap (fun p : ℝ × ℝ ↦ min p.1 p.2) atTop)
      (𝓝 (Real.exp (-β * coupledFreeEnergy k_S k_D k_E k_I γ τ))) := by
  have hle : comap (fun p : ℝ × ℝ ↦ min p.1 p.2) atTop ≤ atTop ×ˢ atTop := by
    intro s hs
    rcases Filter.mem_prod_iff.mp hs with ⟨s₁, hs₁, s₂, hs₂, hsub⟩
    rcases mem_atTop_sets.mp hs₁ with ⟨R₁, hR₁⟩
    rcases mem_atTop_sets.mp hs₂ with ⟨R₂, hR₂⟩
    refine Filter.mem_comap.mpr ⟨Ici (max R₁ R₂), Ici_mem_atTop _, fun p hp ↦ hsub ⟨?_, ?_⟩⟩
    · exact hR₁ p.1 ((le_max_left R₁ R₂).trans (hp.trans (min_le_left _ _)))
    · exact hR₂ p.2 ((le_max_right R₁ R₂).trans (hp.trans (min_le_right _ _)))
  exact (tendsto_coupledTruncatedAvg_jarzynski hβ hmS hmE hkS hkD hkE hkI γ τ).mono_left hle

/-! #### Finite-Temperature Scaling Equivalence `(x, p) ↦ (√β x, √β p)` -/

/-- Exact thermal rescaling of the coupled Hamiltonian under `Γ = (√β)⁻¹ • u`:
`β * H((√β)⁻¹ • u; λ) = H(u; √β * λ)`. -/
theorem coupledTotalHam_thermalScaling {β : ℝ} (hβ : 0 < β) (m_S m_E k_S k_D k_E k_I lam : ℝ)
    (u : (ℝ × ℝ) × (ℝ × ℝ)) :
    β * coupledTotalHam m_S m_E k_S k_D k_E k_I lam ((Real.sqrt β)⁻¹ • u) =
      coupledTotalHam m_S m_E k_S k_D k_E k_I (Real.sqrt β * lam) u := by
  rcases u with ⟨⟨uS, uE⟩, ⟨vS, vE⟩⟩
  have hs_ne : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  have hsq : (lam - (Real.sqrt β)⁻¹ * uS) ^ 2 = β⁻¹ * (Real.sqrt β * lam - uS) ^ 2 := by
    calc (lam - (Real.sqrt β)⁻¹ * uS) ^ 2
        = ((Real.sqrt β)⁻¹ * (Real.sqrt β * lam - uS)) ^ 2 := by congr 1; field_simp [hs_ne]
      _ = ((Real.sqrt β)⁻¹) ^ 2 * (Real.sqrt β * lam - uS) ^ 2 := mul_pow _ _ _
      _ = β⁻¹ * (Real.sqrt β * lam - uS) ^ 2 := by rw [inv_pow, Real.sq_sqrt hβ.le]
  simp only [Prod.smul_mk, smul_eq_mul, coupledTotalHam_apply, ← mul_sub, mul_pow, inv_pow,
    Real.sq_sqrt hβ.le, hsq]
  field_simp [hβ.ne']

/-- Time-dependent coupled Hamiltonian with thermally rescaled forcing `√β sin (γ t)`. -/
def coupledScaledPeriodicHam (β m_S m_E k_S k_D k_E k_I γ : ℝ) (t : ℝ)
    (u : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  coupledTotalHam m_S m_E k_S k_D k_E k_I (Real.sqrt β * Real.sin (γ * t)) u

theorem coupledScaledPeriodicHam_def (β m_S m_E k_S k_D k_E k_I γ : ℝ) (t : ℝ)
    (u : (ℝ × ℝ) × (ℝ × ℝ)) :
    coupledScaledPeriodicHam β m_S m_E k_S k_D k_E k_I γ t u =
      coupledTotalHam m_S m_E k_S k_D k_E k_I (Real.sqrt β * Real.sin (γ * t)) u := by rfl

theorem coupledScaledPeriodicHam_zero (β m_S m_E k_S k_D k_E k_I γ : ℝ) :
    coupledScaledPeriodicHam β m_S m_E k_S k_D k_E k_I γ 0 =
      coupledTotalHam m_S m_E k_S k_D k_E k_I 0 := by
  funext u
  rw [coupledScaledPeriodicHam_def, mul_zero, Real.sin_zero, mul_zero]

/-- Global Lipschitz bound for the thermally rescaled suspension field. -/
theorem lipschitzWith_coupledScaledOscillatorSuspension (β m_S m_E k_S k_D k_E k_I γ : ℝ) :
    LipschitzWith
        (coupledOscillatorLipschitzConst m_S m_E k_S k_D k_E k_I (‖Real.sqrt β‖₊ * ‖γ‖₊))
      (coupledSymplecticForm.timeDependentHamiltonianSuspension
        (coupledScaledPeriodicHam β m_S m_E k_S k_D k_E k_I γ)) := by
  have hlam : LipschitzWith (‖Real.sqrt β‖₊ * ‖γ‖₊)
      (fun t : ℝ ↦ Real.sqrt β * Real.sin (γ * t)) :=
    (lipschitzWith_mul_const (Real.sqrt β)).comp (lipschitzWith_sin_mul γ)
  have heq : coupledScaledPeriodicHam β m_S m_E k_S k_D k_E k_I γ =
      fun t u ↦ coupledTotalHam m_S m_E k_S k_D k_E k_I (Real.sqrt β * Real.sin (γ * t)) u := by
    funext t u; rfl
  rw [heq]
  exact lipschitzWith_coupledDrivenSuspension m_S m_E k_S k_D k_E k_I hlam

/-- Thermally rescaled flow `Φ_scaled(s, t)` driven by `√β sin (γ t)`. -/
def coupledScaledFlow (β m_S m_E k_S k_D k_E k_I γ s t : ℝ)
    (u₀ : (ℝ × ℝ) × (ℝ × ℝ)) : (ℝ × ℝ) × (ℝ × ℝ) :=
  coupledSymplecticForm.timeDependentHamiltonianFlow
    (coupledScaledPeriodicHam β m_S m_E k_S k_D k_E k_I γ)
    (lipschitzWith_coupledScaledOscillatorSuspension β m_S m_E k_S k_D k_E k_I γ) s t u₀

theorem coupledScaledFlow_def (β m_S m_E k_S k_D k_E k_I γ s t : ℝ)
    (u₀ : (ℝ × ℝ) × (ℝ × ℝ)) :
    coupledScaledFlow β m_S m_E k_S k_D k_E k_I γ s t u₀ =
      coupledSymplecticForm.timeDependentHamiltonianFlow
        (coupledScaledPeriodicHam β m_S m_E k_S k_D k_E k_I γ)
        (lipschitzWith_coupledScaledOscillatorSuspension β m_S m_E k_S k_D k_E k_I γ)
        s t u₀ := by rfl

/-- Jarzynski work for the thermally rescaled (`β = 1`, driving `√β sin (γ t)`) system. -/
def coupledScaledJarzynskiWork (β m_S m_E k_S k_D k_E k_I γ τ : ℝ)
    (u₀ : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  jarzynskiWork coupledSymplecticForm (coupledScaledPeriodicHam β m_S m_E k_S k_D k_E k_I γ)
    (lipschitzWith_coupledScaledOscillatorSuspension β m_S m_E k_S k_D k_E k_I γ) τ u₀

theorem coupledScaledJarzynskiWork_def (β m_S m_E k_S k_D k_E k_I γ τ : ℝ)
    (u₀ : (ℝ × ℝ) × (ℝ × ℝ)) :
    coupledScaledJarzynskiWork β m_S m_E k_S k_D k_E k_I γ τ u₀ =
      coupledScaledPeriodicHam β m_S m_E k_S k_D k_E k_I γ τ
          (coupledScaledFlow β m_S m_E k_S k_D k_E k_I γ 0 τ u₀) -
        coupledScaledPeriodicHam β m_S m_E k_S k_D k_E k_I γ 0 u₀ := by
  rw [coupledScaledJarzynskiWork, jarzynskiWork_def, coupledScaledFlow_def]

/-- Exact trajectory scaling: `(x(t), p(t)) ↦ (√β x(t), √β p(t))` conjugates `coupledFlow` at
`(√β)⁻¹ • u₀` to `coupledScaledFlow` at `u₀`. -/
theorem coupledFlow_thermalScaling {β : ℝ} (hβ : 0 < β) (m_S m_E k_S k_D k_E k_I γ s t : ℝ)
    (u₀ : (ℝ × ℝ) × (ℝ × ℝ)) :
    Real.sqrt β • coupledFlow m_S m_E k_S k_D k_E k_I γ s t ((Real.sqrt β)⁻¹ • u₀) =
      coupledScaledFlow β m_S m_E k_S k_D k_E k_I γ s t u₀ := by
  let y : ℝ → (ℝ × ℝ) × (ℝ × ℝ) :=
    fun r ↦ Real.sqrt β • coupledFlow m_S m_E k_S k_D k_E k_I γ s r ((Real.sqrt β)⁻¹ • u₀)
  have hs_ne : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  have hy_ode : ∀ r, HasDerivAt y
      (coupledSymplecticForm.hamiltonianVectorField
        (coupledScaledPeriodicHam β m_S m_E k_S k_D k_E k_I γ r) (y r)) r := by
    intro r
    have hsmul := (coupledSymplecticForm.hasDerivAt_timeDependentHamiltonianFlow
      (coupledPeriodicHam m_S m_E k_S k_D k_E k_I γ)
      (lipschitzWith_coupledOscillatorSuspension m_S m_E k_S k_D k_E k_I γ)
      s r ((Real.sqrt β)⁻¹ • u₀)).const_smul (Real.sqrt β)
    refine hsmul.congr_deriv ?_
    have heq_r : coupledScaledPeriodicHam β m_S m_E k_S k_D k_E k_I γ r =
        coupledTotalHam m_S m_E k_S k_D k_E k_I (Real.sqrt β * Real.sin (γ * r)) := by
      funext Γ; exact coupledScaledPeriodicHam_def _ _ _ _ _ _ _ _ _ _
    rw [heq_r, hamiltonianVectorField_coupledTotalHam, hamiltonianVectorField_coupledPeriodicHam]
    dsimp only [y]
    rw [← coupledFlow_def]
    rcases coupledFlow m_S m_E k_S k_D k_E k_I γ s r ((Real.sqrt β)⁻¹ • u₀) with
      ⟨⟨xS, xE⟩, ⟨pS, pE⟩⟩
    simp only [Prod.smul_mk, smul_eq_mul]
    apply Prod.ext <;> apply Prod.ext <;> ring
  have huniq := coupledSymplecticForm.eq_timeDependentHamiltonianFlow
    (coupledScaledPeriodicHam β m_S m_E k_S k_D k_E k_I γ)
    (lipschitzWith_coupledScaledOscillatorSuspension β m_S m_E k_S k_D k_E k_I γ) hy_ode s t
  have hinit : y s = u₀ := by
    simp only [y, coupledFlow_self, smul_smul, mul_inv_cancel₀ hs_ne, one_smul]
  rwa [hinit] at huniq

/-- Exact scaling of the dimensionless Jarzynski work `β * W_J((√β)⁻¹ • u₀)`:
equals the `β = 1` Jarzynski work under scaled forcing `√β sin (γ t)`. -/
theorem coupledJarzynskiWork_thermalScaling {β : ℝ} (hβ : 0 < β)
    (m_S m_E k_S k_D k_E k_I γ τ : ℝ) (u₀ : (ℝ × ℝ) × (ℝ × ℝ)) :
    β * coupledJarzynskiWork m_S m_E k_S k_D k_E k_I γ τ ((Real.sqrt β)⁻¹ • u₀) =
      coupledScaledJarzynskiWork β m_S m_E k_S k_D k_E k_I γ τ u₀ := by
  have hs_ne : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  rw [coupledJarzynskiWork_def, coupledScaledJarzynskiWork_def, mul_sub, coupledPeriodicHam_eq,
    coupledPeriodicHam_zero, coupledScaledPeriodicHam_zero]
  have hflow_eq : coupledFlow m_S m_E k_S k_D k_E k_I γ 0 τ ((Real.sqrt β)⁻¹ • u₀) =
      (Real.sqrt β)⁻¹ • coupledScaledFlow β m_S m_E k_S k_D k_E k_I γ 0 τ u₀ := by
    rw [← coupledFlow_thermalScaling hβ, smul_smul, inv_mul_cancel₀ hs_ne, one_smul]
  rw [hflow_eq, coupledTotalHam_thermalScaling hβ, coupledTotalHam_thermalScaling hβ, mul_zero,
    ← coupledScaledPeriodicHam_def]

private lemma smul_coupledBox_thermal {β : ℝ} (hβ : 0 < β) (L M : ℝ) :
    (Real.sqrt β)⁻¹ • coupledBox (Real.sqrt β * L) (Real.sqrt β * M) = coupledBox L M := by
  have hs_pos : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
  ext ⟨⟨xS, xE⟩, ⟨pS, pE⟩⟩
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hs_pos.ne'), inv_inv]
  simp only [mem_coupledBox_iff, Prod.smul_mk, smul_eq_mul, abs_mul, abs_of_pos hs_pos,
    mul_le_mul_iff_right₀ hs_pos]

private lemma finrank_coupledPhase : Module.finrank ℝ ((ℝ × ℝ) × (ℝ × ℝ)) = 4 := by
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self]

private lemma setIntegral_coupledBox_thermalScaling {β : ℝ} (hβ : 0 < β)
    (m_S m_E k_S k_D k_E k_I L M : ℝ) (g : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ) :
    (∫ Γ in coupledBox L M,
        g Γ * canonicalWeight β (coupledTotalHam m_S m_E k_S k_D k_E k_I 0) Γ) =
      (β ^ 2)⁻¹ * ∫ u in coupledBox (Real.sqrt β * L) (Real.sqrt β * M),
        g ((Real.sqrt β)⁻¹ • u) *
          canonicalWeight 1 (coupledTotalHam m_S m_E k_S k_D k_E k_I 0) u := by
  have hs_inv_pos : 0 < (Real.sqrt β)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hβ)
  have := isAddHaarMeasure_volume_coupled
  have hcov := MeasureTheory.Measure.setIntegral_comp_smul_of_pos (μ := volume)
    (fun Γ ↦ g Γ * canonicalWeight β (coupledTotalHam m_S m_E k_S k_D k_E k_I 0) Γ)
    (coupledBox (Real.sqrt β * L) (Real.sqrt β * M)) hs_inv_pos
  rw [smul_coupledBox_thermal hβ, finrank_coupledPhase, inv_pow, inv_inv] at hcov
  have hpow4 : (Real.sqrt β) ^ 4 = β ^ 2 := by
    calc (Real.sqrt β) ^ 4 = ((Real.sqrt β) ^ 2) ^ 2 := by ring
      _ = β ^ 2 := by rw [Real.sq_sqrt hβ.le]
  have hwt : (fun u ↦ g ((Real.sqrt β)⁻¹ • u) *
      canonicalWeight β (coupledTotalHam m_S m_E k_S k_D k_E k_I 0) ((Real.sqrt β)⁻¹ • u)) =
      fun u ↦ g ((Real.sqrt β)⁻¹ • u) *
        canonicalWeight 1 (coupledTotalHam m_S m_E k_S k_D k_E k_I 0) u := by
    funext u
    rw [canonicalWeight_apply, canonicalWeight_apply, neg_mul, neg_mul, one_mul,
      coupledTotalHam_thermalScaling hβ, mul_zero]
  rw [hpow4, smul_eq_mul, hwt] at hcov
  calc (∫ Γ in coupledBox L M,
          g Γ * canonicalWeight β (coupledTotalHam m_S m_E k_S k_D k_E k_I 0) Γ)
      = (β ^ 2)⁻¹ * (β ^ 2 * ∫ Γ in coupledBox L M,
          g Γ * canonicalWeight β (coupledTotalHam m_S m_E k_S k_D k_E k_I 0) Γ) := by
          rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hβ.ne'), one_mul]
    _ = _ := by rw [← hcov]

/-- Rescaling `(x, p) ↦ (√β x, √β p)` maps the temperature-`β` truncated partition function
on `[-L, L]² × [-M, M]²` to the `β = 1` truncated partition function on
`[-(√β L), √β L]² × [-(√β M), √β M]²` with Jacobian factor `β⁻²`. -/
theorem coupledTruncatedPartition_thermalScaling {β : ℝ} (hβ : 0 < β)
    (m_S m_E k_S k_D k_E k_I L M : ℝ) :
    coupledTruncatedPartition β m_S m_E k_S k_D k_E k_I L M =
      (β ^ 2)⁻¹ * coupledTruncatedPartition 1 m_S m_E k_S k_D k_E k_I
        (Real.sqrt β * L) (Real.sqrt β * M) := by
  simpa only [coupledTruncatedPartition_def, one_mul] using
    setIntegral_coupledBox_thermalScaling hβ m_S m_E k_S k_D k_E k_I L M (fun _ ↦ 1)

/-- **Finite-temperature scaling equivalence**: under `(x, p) ↦ (√β x, √β p)`, the normalized
truncated average at inverse temperature `β` over `[-L, L]² × [-M, M]²` equals the
unit-temperature (`β = 1`) normalized truncated average over
`[-(√β L), √β L]² × [-(√β M), √β M]²` applied to `u ↦ f ((√β)⁻¹ • u)`. -/
theorem coupledTruncatedAvg_thermalScaling {β : ℝ} (hβ : 0 < β)
    (m_S m_E k_S k_D k_E k_I L M : ℝ) (f : ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ) :
    coupledTruncatedAvg β m_S m_E k_S k_D k_E k_I L M f =
      coupledTruncatedAvg 1 m_S m_E k_S k_D k_E k_I (Real.sqrt β * L) (Real.sqrt β * M)
        (fun u ↦ f ((Real.sqrt β)⁻¹ • u)) := by
  rw [coupledTruncatedAvg_def, coupledTruncatedAvg_def,
    coupledTruncatedPartition_thermalScaling hβ,
    setIntegral_coupledBox_thermalScaling hβ m_S m_E k_S k_D k_E k_I L M f, mul_inv, inv_inv]
  field_simp [hβ.ne']

/-- Scaling equivalence for the truncated Jarzynski exponential average: `⟨exp (-β W_J)⟩_{0;L,M}`
at temperature `β` equals the `β = 1` truncated average over
`[-(√β L), √β L]² × [-(√β M), √β M]²` with thermally rescaled driving `√β sin (γ t)`. -/
theorem coupledTruncatedAvg_jarzynski_thermalScaling {β : ℝ} (hβ : 0 < β)
    (m_S m_E k_S k_D k_E k_I γ τ L M : ℝ) :
    coupledTruncatedAvg β m_S m_E k_S k_D k_E k_I L M
        (fun Γ₀ ↦ Real.exp (-β * coupledJarzynskiWork m_S m_E k_S k_D k_E k_I γ τ Γ₀)) =
      coupledTruncatedAvg 1 m_S m_E k_S k_D k_E k_I (Real.sqrt β * L) (Real.sqrt β * M)
        (fun u₀ ↦
          Real.exp (-coupledScaledJarzynskiWork β m_S m_E k_S k_D k_E k_I γ τ u₀)) := by
  rw [coupledTruncatedAvg_thermalScaling hβ]
  congr 1; funext u₀; rw [neg_mul, coupledJarzynskiWork_thermalScaling hβ]

/-! ### 5. Concrete Positive-Parameter Non-Vacuity Witnesses -/

/-- Non-vacuity witness at unit parameters (`m_S = m_E = k_S = k_D = k_E = k_I = β = γ = 1`)
and full-period duration `τ = 2π` (`sin(2π) = 0`), establishing joint positivity of partition
functions and truncated averages, exact `⟨exp (-W_J)⟩_0 = 1`, and asymptotic recovery. -/
theorem coupledWitness_period :
    canonicalPartition volume 1 (coupledTotalHam 1 1 1 1 1 1 0) =
      (2 * Real.pi) ^ 2 / Real.sqrt 5 ∧
    0 < coupledTruncatedPartition 1 1 1 1 1 1 1 1 1 ∧
    0 < coupledTruncatedAvg 1 1 1 1 1 1 1 1 1
      (fun Γ₀ ↦ Real.exp (-1 * coupledJarzynskiWork 1 1 1 1 1 1 1 (2 * Real.pi) Γ₀)) ∧
    canonicalAvg volume 1 (coupledPeriodicHam 1 1 1 1 1 1 1 0)
      (fun Γ₀ ↦ Real.exp (-1 * coupledJarzynskiWork 1 1 1 1 1 1 1 (2 * Real.pi) Γ₀)) = 1 ∧
    Tendsto (fun p : ℝ × ℝ ↦
        coupledTruncatedAvg 1 1 1 1 1 1 1 p.1 p.2
          (fun Γ₀ ↦ Real.exp (-1 * coupledJarzynskiWork 1 1 1 1 1 1 1 (2 * Real.pi) Γ₀)))
      (atTop ×ˢ atTop) (𝓝 1) := by
  have hsin : Real.sin (1 * (2 * Real.pi)) = 0 := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [canonicalPartition_coupledTotalHam one_pos one_pos one_pos one_pos zero_le_one
      one_pos zero_le_one 0]
    norm_num [coupledEffStiffness_def, Real.sqrt_div]
    rw [div_eq_mul_inv]
  · exact coupledTruncatedPartition_pos 1 1 1 1 1 1 1 one_pos one_pos
  · exact coupledTruncatedAvg_jarzynski_pos 1 1 1 1 1 1 1 1 (2 * Real.pi) one_pos one_pos
  · exact coupledFullCanonicalJE_of_sin_eq_zero one_pos one_pos one_pos one_pos zero_le_one
      one_pos zero_le_one hsin
  · exact tendsto_coupledTruncatedAvg_jarzynski_of_sin_eq_zero one_pos one_pos one_pos one_pos
      zero_le_one one_pos zero_le_one hsin

/-- Non-trivial asymmetric-parameter witness (`m_S = 1, m_E = 10, k_S = k_D = 1, k_E = k_I = 2`,
`β = 2, γ = 1, τ = π / 2`), where `ΔF = 1 / 3` and `⟨exp (-2 W_J)⟩_0 = exp (-2 / 3) < 1`. -/
theorem coupledWitness_quarterPeriod :
    coupledFreeEnergy 1 1 2 2 1 (Real.pi / 2) = 1 / 3 ∧
    canonicalPartition volume 2 (coupledPeriodicHam 1 10 1 1 2 2 1 0) =
      Real.pi ^ 2 * Real.sqrt (5 / 6) ∧
    0 < coupledTruncatedPartition 2 1 10 1 1 2 2 1 1 ∧
    0 < coupledTruncatedAvg 2 1 10 1 1 2 2 1 1
      (fun Γ₀ ↦ Real.exp (-2 * coupledJarzynskiWork 1 10 1 1 2 2 1 (Real.pi / 2) Γ₀)) ∧
    canonicalAvg volume 2 (coupledPeriodicHam 1 10 1 1 2 2 1 0)
      (fun Γ₀ ↦ Real.exp (-2 * coupledJarzynskiWork 1 10 1 1 2 2 1 (Real.pi / 2) Γ₀)) =
      Real.exp (-(2 / 3)) := by
  have hF : coupledFreeEnergy 1 1 2 2 1 (Real.pi / 2) = 1 / 3 := by
    rw [coupledFreeEnergy_def, coupledEffStiffness_def]
    simp only [one_mul, Real.sin_pi_div_two]
    norm_num
  refine ⟨hF, ?_, ?_, ?_, ?_⟩
  · rw [canonicalPartition_coupledPeriodicHam_zero (by norm_num) one_pos (by norm_num) one_pos
      zero_le_one (by norm_num) (by norm_num)]
    norm_num [coupledEffStiffness_def]
  · exact coupledTruncatedPartition_pos 2 1 10 1 1 2 2 one_pos one_pos
  · exact coupledTruncatedAvg_jarzynski_pos 2 1 10 1 1 2 2 1 (Real.pi / 2) one_pos one_pos
  · rw [coupledFullCanonicalJE (by norm_num) one_pos (by norm_num) one_pos zero_le_one
      (by norm_num) (by norm_num), hF]
    norm_num

end Papers.arxiv_2305_14922

end

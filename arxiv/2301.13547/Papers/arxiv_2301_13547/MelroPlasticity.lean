module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. B. C. M. Rocha, P. Kerfriden, F. P. van
   der Meer, "Machine learning of evolving physics-based material models for multiscale solid
   mechanics", arXiv:2301.13547 (v1), https://arxiv.org/abs/2301.13547. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Elasticity.J2Plasticity
public import Papers.arxiv_2301_13547.HybridArchitecture
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Associative Pressure-Dependent Melro et al. Plasticity Decoder

Formalization of the Melro et al. (2013) pressure-dependent non-associative plasticity decoder
from Subsection 3.4 (`\label{EQmelro}`, lines 458–466), Subsection 3.6 (line 503), and
Subsection 4.4 (Eq. (723), lines 723–726) of Rocha, Kerfriden, and van der Meer
(`arXiv:2301.13547v1`), built over `PaperLib.Analysis.Elasticity.J2Plasticity` and
`Papers.arxiv_2301_13547.HybridArchitecture`:

1. **Yield function, flow rule, and uniaxial calibration**: $\phi(\sigma) = 6 J_2^\sigma +
   2 I_1^\sigma (\sigma_{\mathrm{c}} - \sigma_{\mathrm{t}}) - 2 \sigma_{\mathrm{c}}
   \sigma_{\mathrm{t}}$ and $m(\sigma; \nu_{\mathrm{p}}) = 3 S +
   \frac{1 - 2\nu_{\mathrm{p}}}{1 + \nu_{\mathrm{p}}} I_1^\sigma I$, orthogonal invariance /
   equivariance, reduction to von Mises $J_2$, convexity, uniaxial tension/compression yield
   calibration, and exact uniaxial plastic contraction ratio $\nu_{\mathrm{p}}$.
2. **Implicit backward-Euler return mapping and canonical decoder**: closed-form return curve
   `melroReturnStress`, verification of the backward-Euler equation, IVT existence and strict
   uniqueness of $\gamma > 0$ for
   $K > 0, G > 0, \sigma_{\mathrm{t}} > 0, \sigma_{\mathrm{c}} > 0, \nu_{\mathrm{p}} \in (-1, 1/2)$
   (`exists_melroReturnMultiplier`, `exists_melroReturnMultiplier_backwardEuler`,
   `unique_melroReturnMultiplier`), canonical `ConstitutiveModel` decoder `melroDecoder`,
   KKT complementarity, idempotent state update, and $O(3)$ frame-equivariance inheritance.
3. **Yield gradient, non-associative tangent, and loss of ellipticity**: directional derivative
   `hasDerivAt_melroYieldFunction` and global quadratic Frobenius Fréchet remainder bound
   `melroYieldFunction_fderiv_remainder` for `melroYieldGrad`, non-associative tangent
   `melroTangentTensor`, and constructive witnesses of loss of major symmetry / positive
   definiteness (`exists_melroTangent_loss_of_posDef`) and negative acoustic-tensor determinant in
   the Section 4.4 parameter regime (`exists_melroTangent_acousticTensor_det_neg`).

## Main declarations

- `MelroParam`, `MelroParam.IsAdmissible`, `MelroParam.isAdmissible_iff`, `melroParamOfRatio`,
  `melroParamOfRatio_admissible`, `melroParamOfRatio_isAdmissible`, `melroPlasticFactor`,
  `melroYieldFunction`, `melroFlowDir`, `melroYieldFunction_conj_orthogonal`,
  `melroFlowDir_conj_orthogonal`, `melroYieldFunction_eq_j2_of_eq`,
  `convexOn_melroYieldFunction`, `melroYieldFunction_uniaxial_eq`,
  `melroFlowDir_uniaxial_contraction_ratio`, `melroReturnStress`,
  `melroReturnStress_solves_backwardEuler`, `exists_melroReturnMultiplier`,
  `exists_melroReturnMultiplier_backwardEuler`, `unique_melroReturnMultiplier`,
  `melroPlasticMultiplier`, `melroStressUpdate`, `melroPlasticStrainUpdate`, `melroDecoder`,
  `melroDecoder_step_snd`, `melroDecoder_kkt_and_backwardEuler`,
  `isOrthogonalEquivariant_melroDecoder`, `melroDecoder_updateState_idem`,
  `melroHybridSurrogate_conj_orthogonal_fin_three`, `melroYieldGrad`,
  `hasDerivAt_melroYieldFunction`, `melroYieldFunction_fderiv_remainder`, `melroTangentTensor`,
  `exists_melroTangent_loss_of_posDef`, `exists_melroTangent_acousticTensor_det_neg`
  (all in `namespace Papers.arxiv_2301_13547`).
-/

@[expose] public section

namespace Papers.arxiv_2301_13547

open Elasticity Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace Topology

/-! ### 1. Parameters, Yield Function, and Non-Associative Flow Direction -/

section MelroYieldAndFlow

/-- Material parameters $(\sigma_{\mathrm{t}}, \sigma_{\mathrm{c}}, \nu_{\mathrm{p}})$ of the
Melro et al. (2013) pressure-dependent non-associative plasticity model. -/
@[ext]
structure MelroParam where
  /-- Uniaxial tensile yield stress $\sigma_{\mathrm{t}}$. -/
  sigmaT : ℝ
  /-- Uniaxial compressive yield stress $\sigma_{\mathrm{c}}$. -/
  sigmaC : ℝ
  /-- Plastic Poisson's ratio $\nu_{\mathrm{p}}$. -/
  nuP : ℝ

/-- Constructs `MelroParam` from the bounded encoder parameterization
$\boldsymbol{\theta} = [\sigma_{\mathrm{t}}, \sigma_{\mathrm{c}} / \sigma_{\mathrm{t}},
\nu_{\mathrm{p}}]$. -/
def melroParamOfRatio (σt ratio νp : ℝ) : MelroParam where
  sigmaT := σt
  sigmaC := σt * ratio
  nuP := νp

/-- In the bounded encoder regime ($\sigma_{\mathrm{t}} > 0$,
$\sigma_{\mathrm{c}} / \sigma_{\mathrm{t}} > 1$, $0 < \nu_{\mathrm{p}} < 1/2$), the
reconstructed parameters automatically satisfy $0 < \sigma_{\mathrm{t}} < \sigma_{\mathrm{c}}$
and $0 < \frac{1 - 2\nu_{\mathrm{p}}}{1 + \nu_{\mathrm{p}}} < 1$. -/
theorem melroParamOfRatio_admissible {σt ratio νp : ℝ}
    (hσt : 0 < σt) (hr : 1 < ratio) (hν₀ : 0 < νp) (hν₁ : νp < 1 / 2) :
    0 < (melroParamOfRatio σt ratio νp).sigmaT ∧
      (melroParamOfRatio σt ratio νp).sigmaT < (melroParamOfRatio σt ratio νp).sigmaC ∧
      0 < (1 - 2 * (melroParamOfRatio σt ratio νp).nuP) /
          (1 + (melroParamOfRatio σt ratio νp).nuP) ∧
      (1 - 2 * (melroParamOfRatio σt ratio νp).nuP) /
          (1 + (melroParamOfRatio σt ratio νp).nuP) < 1 := by
  dsimp only [melroParamOfRatio]
  refine ⟨hσt, ?_, div_pos (by linarith) (by linarith), ?_⟩
  · nlinarith
  · rw [div_lt_one (by linarith)]; linarith

/-- Admissibility predicate for Melro et al. material parameters:
$\sigma_{\mathrm{t}} > 0$, $\sigma_{\mathrm{c}} > 0$, and $-1 < \nu_{\mathrm{p}} < 1 / 2$. -/
def MelroParam.IsAdmissible (θ : MelroParam) : Prop :=
  0 < θ.sigmaT ∧ 0 < θ.sigmaC ∧ -1 < θ.nuP ∧ θ.nuP < 1 / 2

@[simp, grind =]
theorem MelroParam.isAdmissible_iff (θ : MelroParam) :
    θ.IsAdmissible ↔ 0 < θ.sigmaT ∧ 0 < θ.sigmaC ∧ -1 < θ.nuP ∧ θ.nuP < 1 / 2 :=
  Iff.rfl

/-- In the bounded encoder regime ($\sigma_{\mathrm{t}} > 0$,
$\sigma_{\mathrm{c}} / \sigma_{\mathrm{t}} > 1$, $0 < \nu_{\mathrm{p}} < 1/2$),
`melroParamOfRatio σt ratio νp` satisfies `MelroParam.IsAdmissible`. -/
theorem melroParamOfRatio_isAdmissible {σt ratio νp : ℝ}
    (hσt : 0 < σt) (hr : 1 < ratio) (hν₀ : 0 < νp) (hν₁ : νp < 1 / 2) :
    (melroParamOfRatio σt ratio νp).IsAdmissible := by
  have h := melroParamOfRatio_admissible hσt hr hν₀ hν₁
  exact ⟨h.1, h.1.trans h.2.1, show -1 < νp by linarith, hν₁⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Volumetric plastic flow factor
$\alpha_{\mathrm{p}}(\nu_{\mathrm{p}}) = \frac{1 - 2\nu_{\mathrm{p}}}{1 + \nu_{\mathrm{p}}}$. -/
noncomputable def melroPlasticFactor (νp : ℝ) : ℝ :=
  (1 - 2 * νp) / (1 + νp)

theorem melroPlasticFactor_def (νp : ℝ) :
    melroPlasticFactor νp = (1 - 2 * νp) / (1 + νp) := rfl

/-- Melro et al. pressure-dependent parabolic yield function:
$\phi(\sigma; \sigma_{\mathrm{t}}, \sigma_{\mathrm{c}}) =
6 J_2^\sigma + 2 I_1^\sigma (\sigma_{\mathrm{c}} - \sigma_{\mathrm{t}}) -
2 \sigma_{\mathrm{c}} \sigma_{\mathrm{t}}$. -/
noncomputable def melroYieldFunction (σ : Matrix ι ι ℝ) (σt σc : ℝ) : ℝ :=
  6 * deviatoricInvariant2 σ + 2 * tensorInvariant1 σ * (σc - σt) - 2 * σc * σt

theorem melroYieldFunction_def (σ : Matrix ι ι ℝ) (σt σc : ℝ) :
    melroYieldFunction σ σt σc =
      6 * deviatoricInvariant2 σ + 2 * tensorInvariant1 σ * (σc - σt) - 2 * σc * σt := rfl

/-- Non-associative plastic flow direction of Melro et al.:
$m(\sigma; \nu_{\mathrm{p}}) = 3 S + \frac{1 - 2\nu_{\mathrm{p}}}{1 + \nu_{\mathrm{p}}}
I_1^\sigma I$, where $S = \mathrm{dev}(\sigma)$. -/
noncomputable def melroFlowDir (σ : Matrix ι ι ℝ) (νp : ℝ) : Matrix ι ι ℝ :=
  (3 : ℝ) • deviatoric σ + (melroPlasticFactor νp * tensorInvariant1 σ) • (1 : Matrix ι ι ℝ)

theorem melroFlowDir_def (σ : Matrix ι ι ℝ) (νp : ℝ) :
    melroFlowDir σ νp =
      (3 : ℝ) • deviatoric σ +
        (melroPlasticFactor νp * tensorInvariant1 σ) • (1 : Matrix ι ι ℝ) := rfl

/-- Symmetry preservation of `melroFlowDir`. -/
theorem isSymm_melroFlowDir {σ : Matrix ι ι ℝ} (hσ : σ.IsSymm) (νp : ℝ) :
    (melroFlowDir σ νp).IsSymm :=
  ((isSymm_deviatoric hσ).smul 3).add (isSymm_one.smul _)

/-- Trace of the Melro plastic flow direction:
$\mathrm{tr}(m(\sigma; \nu_{\mathrm{p}})) =
d \frac{1 - 2\nu_{\mathrm{p}}}{1 + \nu_{\mathrm{p}}} I_1^\sigma$
(incompressible iff $\nu_{\mathrm{p}} = 1/2$ or $I_1^\sigma = 0$). -/
theorem trace_melroFlowDir [Nonempty ι] (σ : Matrix ι ι ℝ) (νp : ℝ) :
    (melroFlowDir σ νp).trace =
      (Fintype.card ι : ℝ) * melroPlasticFactor νp * tensorInvariant1 σ := by
  rw [melroFlowDir_def, trace_add, trace_smul, trace_deviatoric, smul_zero, zero_add,
    trace_smul, trace_one, smul_eq_mul]
  ring

/-- Orthogonal frame invariance of the Melro yield function under $Q \in O(\iota)$. -/
theorem melroYieldFunction_conj_orthogonal {Q : Matrix ι ι ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) (σ : Matrix ι ι ℝ) (σt σc : ℝ) :
    melroYieldFunction (Q * σ * Qᵀ) σt σc = melroYieldFunction σ σt σc := by
  rw [melroYieldFunction_def, melroYieldFunction_def, deviatoricInvariant2_conj_orthogonal hQ,
    tensorInvariant1_conj_orthogonal hQ]

/-- Orthogonal frame equivariance of the Melro plastic flow direction under $Q \in O(\iota)$. -/
theorem melroFlowDir_conj_orthogonal {Q : Matrix ι ι ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ) (σ : Matrix ι ι ℝ) (νp : ℝ) :
    melroFlowDir (Q * σ * Qᵀ) νp = Q * melroFlowDir σ νp * Qᵀ := by
  have hQQ : Q * Qᵀ = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff.mp hQ)
  rw [melroFlowDir_def, melroFlowDir_def, deviatoric_conj_orthogonal hQ,
    tensorInvariant1_conj_orthogonal hQ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQQ]

/-- Reduction to von Mises $J_2$ plasticity when $\sigma_{\mathrm{c}} = \sigma_{\mathrm{t}} =
\sigma_{\mathrm{y}} \ge 0$: $\phi_{\mathrm{Melro}}(\sigma; \sigma_{\mathrm{y}},
\sigma_{\mathrm{y}}) \le 0 \iff \phi_{J_2}(\sigma; \sigma_{\mathrm{y}}) \le 0$. -/
theorem melroYieldFunction_eq_j2_of_eq {σ : Matrix ι ι ℝ} (hσ : σ.IsSymm)
    {σy : ℝ} (hσy : 0 ≤ σy) :
    melroYieldFunction σ σy σy ≤ 0 ↔ j2YieldFunction σ σy ≤ 0 := by
  rw [melroYieldFunction_def, j2YieldFunction_def, sub_self, mul_zero, add_zero]
  have hJ : 0 ≤ 3 * deviatoricInvariant2 σ :=
    mul_nonneg (by norm_num) (deviatoricInvariant2_nonneg hσ)
  constructor
  · intro h
    have hsqrt : Real.sqrt (3 * deviatoricInvariant2 σ) ≤ σy :=
      (Real.sqrt_le_left hσy).mpr (by linarith)
    linarith
  · intro h
    have hsq : 3 * deviatoricInvariant2 σ ≤ σy ^ 2 := (Real.sqrt_le_left hσy).mp (by linarith)
    linarith

/-- Convexity of the Melro yield function on symmetric stress tensors. -/
theorem convexOn_melroYieldFunction (σt σc : ℝ) :
    ConvexOn ℝ {σ : Matrix ι ι ℝ | σ.IsSymm} (fun σ ↦ melroYieldFunction σ σt σc) := by
  refine ⟨fun σ₁ h₁ σ₂ h₂ a b _ _ _ ↦ (h₁.smul a).add (h₂.smul b), ?_⟩
  intro σ₁ h₁ σ₂ h₂ a b ha hb hab
  dsimp only
  have hsym : (a • σ₁ + b • σ₂).IsSymm := (h₁.smul a).add (h₂.smul b)
  rw [melroYieldFunction_def, melroYieldFunction_def, melroYieldFunction_def,
    deviatoricInvariant2_eq_half_frobenius_norm_sq hsym,
    deviatoricInvariant2_eq_half_frobenius_norm_sq h₁,
    deviatoricInvariant2_eq_half_frobenius_norm_sq h₂,
    deviatoric_add, deviatoric_smul, deviatoric_smul,
    tensorInvariant1_add, tensorInvariant1_smul, tensorInvariant1_smul]
  have hquad :
      ‖a • deviatoric σ₁ + b • deviatoric σ₂‖ ^ 2 ≤
        a * ‖deviatoric σ₁‖ ^ 2 + b * ‖deviatoric σ₂‖ ^ 2 := by
    have hsub_nn : 0 ≤ a * b * ‖deviatoric σ₁ - deviatoric σ₂‖ ^ 2 :=
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    have hid :
        a * ‖deviatoric σ₁‖ ^ 2 + b * ‖deviatoric σ₂‖ ^ 2 -
            ‖a • deviatoric σ₁ + b • deviatoric σ₂‖ ^ 2 =
          a * b * ‖deviatoric σ₁ - deviatoric σ₂‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, frobenius_inner_smul_left,
        RCLike.conj_to_real, real_inner_comm, frobenius_inner_smul_left, RCLike.conj_to_real,
        real_inner_comm]
      have ha2 : a - a ^ 2 = a * b := by nlinarith
      have hb2 : b - b ^ 2 = a * b := by nlinarith
      nlinarith
    linarith
  have hconst : (a + b) * (2 * σc * σt) = 2 * σc * σt := by rw [hab, one_mul]
  simp only [smul_eq_mul]
  linarith [hquad, hconst]

/-- Exact uniaxial calibration: on 3D uniaxial stress $\sigma = \mathrm{diag}(s, 0, 0)$,
$\phi_{\mathrm{Melro}}(\sigma; \sigma_{\mathrm{t}}, \sigma_{\mathrm{c}}) =
2 (s - \sigma_{\mathrm{t}})(s + \sigma_{\mathrm{c}})$, vanishing at $s = \sigma_{\mathrm{t}}$
(tension) and $s = -\sigma_{\mathrm{c}}$ (compression). -/
theorem melroYieldFunction_uniaxial_eq (s σt σc : ℝ) :
    melroYieldFunction (Matrix.diagonal ![s, (0 : ℝ), 0]) σt σc =
      2 * (s - σt) * (s + σc) := by
  let σ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![s, (0 : ℝ), 0]
  have hI1 : tensorInvariant1 σ = s := by
    rw [tensorInvariant1_def, Matrix.trace_diagonal, Fin.sum_univ_three]; simp
  have htr2 : (σ * σ).trace = s ^ 2 := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_three]; simp [sq]
  have hI2 : tensorInvariant2 σ = 0 := by
    rw [tensorInvariant2_def, show σ.trace = s from hI1, htr2]; ring
  have hJ2 : deviatoricInvariant2 σ = s ^ 2 / 3 := by
    rw [deviatoricInvariant2_fin_three_eq, hI1, hI2]; ring
  rw [melroYieldFunction_def, hJ2, hI1]; ring

/-- Uniaxial tension yield occurs at $s = \sigma_{\mathrm{t}}$. -/
theorem melroYieldFunction_uniaxial_tension (σt σc : ℝ) :
    melroYieldFunction (Matrix.diagonal ![σt, (0 : ℝ), 0]) σt σc = 0 := by
  rw [melroYieldFunction_uniaxial_eq]; ring

/-- Uniaxial compression yield occurs at $s = -\sigma_{\mathrm{c}}$. -/
theorem melroYieldFunction_uniaxial_compression (σt σc : ℝ) :
    melroYieldFunction (Matrix.diagonal ![-σc, (0 : ℝ), 0]) σt σc = 0 := by
  rw [melroYieldFunction_uniaxial_eq]; ring

/-- Exact plastic Poisson contraction ratio: under uniaxial stress
$\sigma = \mathrm{diag}(s, 0, 0)$ with $s \ne 0$ and $\nu_{\mathrm{p}} \ne -1$, the
transverse-to-axial plastic strain increment ratio
$-\Delta \varepsilon^{\mathrm{p}}_{11} / \Delta \varepsilon^{\mathrm{p}}_{00}$
equals $\nu_{\mathrm{p}}$ identically. -/
theorem melroFlowDir_uniaxial_contraction_ratio {s νp : ℝ} (hs : s ≠ 0) (hν : 1 + νp ≠ 0) :
    let m := melroFlowDir (Matrix.diagonal ![s, (0 : ℝ), 0]) νp
    m 0 0 = 3 * s / (1 + νp) ∧ m 1 1 = -3 * νp * s / (1 + νp) ∧ -(m 1 1 / m 0 0) = νp := by
  let σ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![s, (0 : ℝ), 0]
  have hI1 : tensorInvariant1 σ = s := by
    rw [tensorInvariant1_def, Matrix.trace_diagonal, Fin.sum_univ_three]; simp
  have h00 : melroFlowDir σ νp 0 0 = 3 * s / (1 + νp) := by
    simp only [melroFlowDir_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      deviatoric_apply, Fintype.card_fin, Nat.cast_ofNat, Matrix.one_apply_eq,
      melroPlasticFactor_def, show σ.trace = s from hI1, hI1]
    change 3 * (s - 3⁻¹ * s * 1) + (1 - 2 * νp) / (1 + νp) * s * 1 = 3 * s / (1 + νp)
    field_simp [hν]; ring
  have h11 : melroFlowDir σ νp 1 1 = -3 * νp * s / (1 + νp) := by
    simp only [melroFlowDir_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      deviatoric_apply, Fintype.card_fin, Nat.cast_ofNat, Matrix.one_apply_eq,
      melroPlasticFactor_def, show σ.trace = s from hI1, hI1]
    change 3 * (0 - 3⁻¹ * s * 1) + (1 - 2 * νp) / (1 + νp) * s * 1 = -3 * νp * s / (1 + νp)
    field_simp [hν]; ring
  exact ⟨h00, h11, by rw [h00, h11]; field_simp [hs, hν]⟩

end MelroYieldAndFlow

/-! ### 2. Implicit Backward-Euler Return Mapping -/

section MelroReturnMapping

/-- Closed-form backward-Euler stress as a function of plastic multiplier $\gamma \ge 0$ starting
from elastic trial stress $\sigma^{\mathrm{tr}}$ in 3D:
$S(\gamma) = \frac{1}{1 + 6 G \gamma} S^{\mathrm{tr}}$,
$I_1(\sigma(\gamma)) = \frac{1}{1 + 9 K \alpha_{\mathrm{p}} \gamma} I_1(\sigma^{\mathrm{tr}})$. -/
noncomputable def melroReturnStress (K G νp γ : ℝ)
    (σtr : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ((1 / 3 : ℝ) * (tensorInvariant1 σtr / (1 + 9 * K * melroPlasticFactor νp * γ))) •
      (1 : Matrix (Fin 3) (Fin 3) ℝ) +
    (1 / (1 + 6 * G * γ)) • deviatoric σtr

private theorem trace_melroReturnStress (K G νp γ : ℝ) (σtr : Matrix (Fin 3) (Fin 3) ℝ) :
    (melroReturnStress K G νp γ σtr).trace =
      tensorInvariant1 σtr / (1 + 9 * K * melroPlasticFactor νp * γ) := by
  rw [melroReturnStress, trace_add, trace_smul, trace_one, trace_smul, trace_deviatoric,
    smul_zero, add_zero, smul_eq_mul, Fintype.card_fin, Nat.cast_ofNat]; ring

private theorem deviatoric_melroReturnStress (K G νp γ : ℝ) (σtr : Matrix (Fin 3) (Fin 3) ℝ) :
    deviatoric (melroReturnStress K G νp γ σtr) = (1 / (1 + 6 * G * γ)) • deviatoric σtr := by
  rw [melroReturnStress, deviatoric_add, deviatoric_smul, deviatoric_one, smul_zero, zero_add,
    deviatoric_smul, deviatoric_deviatoric]

/-- Exact verification that `melroReturnStress K G νp γ σtr` solves the backward-Euler return
equation $\sigma + \gamma \, \mathcal{L}(K, G) : m(\sigma; \nu_{\mathrm{p}}) = \sigma^{\mathrm{tr}}$
whenever $1 + 6 G \gamma \ne 0$ and $1 + 9 K \alpha_{\mathrm{p}} \gamma \ne 0$. -/
theorem melroReturnStress_solves_backwardEuler {K G νp γ : ℝ}
    (hdenG : 1 + 6 * G * γ ≠ 0) (hdenK : 1 + 9 * K * melroPlasticFactor νp * γ ≠ 0)
    {σtr : Matrix (Fin 3) (Fin 3) ℝ} (hσtr : σtr.IsSymm) :
    let σ := melroReturnStress K G νp γ σtr
    σ + γ • applyMatrix (isotropicElasticity K G) (melroFlowDir σ νp) = σtr := by
  set αp := melroPlasticFactor νp
  set c₁ := tensorInvariant1 σtr / (1 + 9 * K * αp * γ)
  set c₂ := 1 / (1 + 6 * G * γ)
  set σ := melroReturnStress K G νp γ σtr
  have hσ_symm : σ.IsSymm := (isSymm_one.smul _).add ((isSymm_deviatoric hσtr).smul _)
  have hm_tr : (melroFlowDir σ νp).trace = 3 * αp * c₁ := by
    rw [trace_melroFlowDir, Fintype.card_fin, Nat.cast_ofNat, tensorInvariant1_def,
      trace_melroReturnStress]
  have hm_dev : deviatoric (melroFlowDir σ νp) = (3 * c₂) • deviatoric σtr := by
    rw [melroFlowDir_def, deviatoric_add, deviatoric_smul, deviatoric_smul, deviatoric_one,
      smul_zero, add_zero, deviatoric_deviatoric, deviatoric_melroReturnStress, smul_smul]
  have heval : applyMatrix (isotropicElasticity K G) (melroFlowDir σ νp) =
      (K * (3 * αp * c₁)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        (2 * G * (3 * c₂)) • deviatoric σtr := by
    rw [isotropicElasticity_apply_symm_eq K G (isSymm_melroFlowDir hσ_symm νp), hm_tr, hm_dev,
      smul_smul]
  dsimp only; rw [heval, smul_add, smul_smul, smul_smul]
  have hcoeff1 : (1 / 3 : ℝ) * c₁ + γ * (K * (3 * αp * c₁)) = (1 / 3 : ℝ) * σtr.trace := by
    dsimp only [c₁]; rw [tensorInvariant1_def]; field_simp [hdenK]; ring
  have hcoeff2 : c₂ + γ * (2 * G * (3 * c₂)) = 1 := by
    dsimp only [c₂]; field_simp [hdenG]; ring
  calc σ + ((γ * (K * (3 * αp * c₁))) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
          (γ * (2 * G * (3 * c₂))) • deviatoric σtr)
      = (((1 / 3 : ℝ) * c₁ + γ * (K * (3 * αp * c₁))) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) +
          ((c₂ + γ * (2 * G * (3 * c₂))) • deviatoric σtr) := by
        change (((1 / 3 : ℝ) * c₁) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + c₂ • deviatoric σtr) + _ = _
        rw [add_smul, add_smul]; abel
    _ = ((1 / 3 : ℝ) * σtr.trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + (1 : ℝ) • deviatoric σtr := by
        rw [hcoeff1, hcoeff2]
    _ = σtr := by
        rw [one_smul, deviatoric_def, Fintype.card_fin, Nat.cast_ofNat, smul_smul]; norm_num

/-- Scalar backward-Euler yield residual $f(\gamma) = \phi(\sigma(\gamma); \sigma_{\mathrm{t}},
\sigma_{\mathrm{c}})$ along the Melro return curve. -/
noncomputable def melroReturnResidual (K G σt σc νp : ℝ)
    (σtr : Matrix (Fin 3) (Fin 3) ℝ) (γ : ℝ) : ℝ :=
  6 * deviatoricInvariant2 σtr / (1 + 6 * G * γ) ^ 2 +
    2 * tensorInvariant1 σtr * (σc - σt) / (1 + 9 * K * melroPlasticFactor νp * γ) -
    2 * σc * σt

/-- Exact identity `melroYieldFunction (melroReturnStress K G νp γ σtr) σt σc =
melroReturnResidual K G σt σc νp σtr γ`. -/
theorem melroYieldFunction_melroReturnStress_eq (K G σt σc νp γ : ℝ)
    (σtr : Matrix (Fin 3) (Fin 3) ℝ) :
    melroYieldFunction (melroReturnStress K G νp γ σtr) σt σc =
      melroReturnResidual K G σt σc νp σtr γ := by
  have hJ2 : deviatoricInvariant2 (melroReturnStress K G νp γ σtr) =
      deviatoricInvariant2 σtr / (1 + 6 * G * γ) ^ 2 := by
    rw [deviatoricInvariant2_def, deviatoric_melroReturnStress, Matrix.smul_mul, Matrix.mul_smul,
      trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, deviatoricInvariant2_def]
    simp only [div_eq_mul_inv]; rw [← inv_pow]; ring
  rw [melroYieldFunction_def, melroReturnResidual, tensorInvariant1_def, trace_melroReturnStress,
    hJ2]; ring

/-- Existence of an implicit backward-Euler plastic multiplier for Melro et al. plasticity:
for every admissible parameter set ($K > 0, G > 0, \sigma_{\mathrm{t}} > 0,
\sigma_{\mathrm{c}} > 0, -1 < \nu_{\mathrm{p}} < 1/2$) and every yielding trial stress
($\phi(\sigma^{\mathrm{tr}}) > 0$), there exists $\gamma > 0$ solving
$\phi(\sigma(\gamma); \sigma_{\mathrm{t}}, \sigma_{\mathrm{c}}) = 0$. -/
theorem exists_melroReturnMultiplier {K G σt σc νp : ℝ}
    (hK : 0 < K) (hG : 0 < G) (hσt : 0 < σt) (hσc : 0 < σc)
    (hν₀ : -1 < νp) (hν₁ : νp < 1 / 2)
    {σtr : Matrix (Fin 3) (Fin 3) ℝ}
    (hpos : 0 < melroYieldFunction σtr σt σc) :
    ∃ γ > 0, melroYieldFunction (melroReturnStress K G νp γ σtr) σt σc = 0 := by
  set αp := melroPlasticFactor νp
  have hαp : 0 < αp := div_pos (by linarith) (by linarith)
  set f := melroReturnResidual K G σt σc νp σtr
  have hf0 : 0 < f 0 := by
    dsimp only [f, melroReturnResidual]
    simpa only [mul_zero, add_zero, one_pow, div_one, ← melroYieldFunction_def] using hpos
  have hcont : ContinuousOn f (Set.Ici 0) := by
    intro γ hγ
    have hγnn : 0 ≤ γ := hγ
    have hd1 : (1 + 6 * G * γ) ^ 2 ≠ 0 := by positivity
    have hd2 : 1 + 9 * K * αp * γ ≠ 0 := by positivity
    refine ContinuousAt.continuousWithinAt ?_
    change ContinuousAt (fun x ↦
      6 * deviatoricInvariant2 σtr / (1 + 6 * G * x) ^ 2 +
        2 * tensorInvariant1 σtr * (σc - σt) / (1 + 9 * K * αp * x) - 2 * σc * σt) γ
    fun_prop (disch := assumption)
  have hlim : Filter.Tendsto f Filter.atTop (nhds (-2 * σc * σt)) := by
    have h1 : Filter.Tendsto (fun x : ℝ ↦ (1 + 6 * G * x) ^ 2) Filter.atTop Filter.atTop :=
      (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (Filter.tendsto_atTop_add_const_left _ 1
          (Filter.Tendsto.const_mul_atTop (by linarith) Filter.tendsto_id))
    have h2 : Filter.Tendsto (fun x : ℝ ↦ 1 + 9 * K * αp * x) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left _ 1
        (Filter.Tendsto.const_mul_atTop (by positivity) Filter.tendsto_id)
    have hcomb := ((tendsto_const_nhds (x := 6 * deviatoricInvariant2 σtr)).div_atTop h1 |>.add
      ((tendsto_const_nhds (x := 2 * tensorInvariant1 σtr * (σc - σt))).div_atTop h2)).sub
        (tendsto_const_nhds (x := 2 * σc * σt))
    change Filter.Tendsto (fun x ↦
      6 * deviatoricInvariant2 σtr / (1 + 6 * G * x) ^ 2 +
        2 * tensorInvariant1 σtr * (σc - σt) / (1 + 9 * K * αp * x) - 2 * σc * σt)
      Filter.atTop (nhds (-2 * σc * σt))
    simpa only [zero_add, zero_sub, neg_mul] using hcomb
  rcases Filter.eventually_atTop.mp
      (hlim.eventually (gt_mem_nhds (by nlinarith : -2 * σc * σt < 0))) with ⟨M, hM⟩
  set B : ℝ := max M 1
  have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hfB : f B < 0 := hM B (le_max_left M 1)
  rcases intermediate_value_Icc' hBpos.le (hcont.mono fun x hx ↦ hx.1) ⟨hfB.le, hf0.le⟩ with
    ⟨γ, hγIcc, hfγ⟩
  have hγpos : 0 < γ :=
    (eq_or_lt_of_le hγIcc.1).resolve_left fun h0 ↦ by rw [← h0] at hfγ; linarith
  exact ⟨γ, hγpos, by rw [melroYieldFunction_melroReturnStress_eq]; exact hfγ⟩

/-- Joint existence of an implicit backward-Euler plastic multiplier solving both the yield
equation $\phi(\sigma(\gamma); \sigma_{\mathrm{t}}, \sigma_{\mathrm{c}}) = 0$ and the exact
backward-Euler return equation
$\sigma(\gamma) + \gamma \, \mathcal{L}(K, G) : m(\sigma(\gamma); \nu_{\mathrm{p}}) =
\sigma^{\mathrm{tr}}$ for every symmetric yielding trial stress and admissible parameters
($K > 0, G > 0, \sigma_{\mathrm{t}} > 0, \sigma_{\mathrm{c}} > 0,
-1 < \nu_{\mathrm{p}} < 1/2$). -/
theorem exists_melroReturnMultiplier_backwardEuler {K G σt σc νp : ℝ}
    (hK : 0 < K) (hG : 0 < G) (hσt : 0 < σt) (hσc : 0 < σc)
    (hν₀ : -1 < νp) (hν₁ : νp < 1 / 2)
    {σtr : Matrix (Fin 3) (Fin 3) ℝ} (hσtr : σtr.IsSymm)
    (hpos : 0 < melroYieldFunction σtr σt σc) :
    ∃ γ > 0,
      melroYieldFunction (melroReturnStress K G νp γ σtr) σt σc = 0 ∧
      melroReturnStress K G νp γ σtr +
        γ • applyMatrix (isotropicElasticity K G)
          (melroFlowDir (melroReturnStress K G νp γ σtr) νp) = σtr := by
  rcases exists_melroReturnMultiplier hK hG hσt hσc hν₀ hν₁ hpos with ⟨γ, hγpos, hϕ0⟩
  have hαp : 0 < melroPlasticFactor νp := div_pos (by linarith) (by linarith)
  have hdenG : 1 + 6 * G * γ ≠ 0 := by positivity
  have hdenK : 1 + 9 * K * melroPlasticFactor νp * γ ≠ 0 := by positivity
  exact ⟨γ, hγpos, hϕ0, melroReturnStress_solves_backwardEuler hdenG hdenK hσtr⟩

private theorem melroReturnStress_zero (K G νp : ℝ) (σtr : Matrix (Fin 3) (Fin 3) ℝ) :
    melroReturnStress K G νp 0 σtr = σtr := by
  rw [melroReturnStress, mul_zero, add_zero, div_one, mul_zero, add_zero, div_one, one_smul,
    tensorInvariant1_def, deviatoric_def, Fintype.card_fin, Nat.cast_ofNat, smul_smul]
  norm_num

private theorem melroReturnStress_conj_orthogonal {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (K G νp γ : ℝ)
    (σtr : Matrix (Fin 3) (Fin 3) ℝ) :
    melroReturnStress K G νp γ (Q * σtr * Qᵀ) = Q * melroReturnStress K G νp γ σtr * Qᵀ := by
  have hQQ : Q * Qᵀ = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff.mp hQ)
  rw [melroReturnStress, melroReturnStress, tensorInvariant1_conj_orthogonal hQ,
    deviatoric_conj_orthogonal hQ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQQ]

private theorem melroReturnResidual_ne_zero_of_lt {K G σt σc νp : ℝ}
    (hK : 0 < K) (hG : 0 < G) (hσt : 0 < σt) (hσc : 0 < σc)
    (hν₀ : -1 < νp) (hν₁ : νp < 1 / 2)
    {σtr : Matrix (Fin 3) (Fin 3) ℝ} (hσtr : σtr.IsSymm)
    (hpos : 0 < melroYieldFunction σtr σt σc)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y)
    (hfx : melroReturnResidual K G σt σc νp σtr x = 0) :
    melroReturnResidual K G σt σc νp σtr y ≠ 0 := by
  set αp := melroPlasticFactor νp
  have hαp : 0 < αp := div_pos (by linarith) (by linarith)
  set A : ℝ := 6 * deviatoricInvariant2 σtr
  set D : ℝ := 2 * tensorInvariant1 σtr * (σc - σt)
  set C : ℝ := 2 * σc * σt
  have hA : 0 ≤ A := mul_nonneg (by norm_num) (deviatoricInvariant2_nonneg hσtr)
  have hC : 0 < C := by positivity
  have hADC : 0 < A + D - C := by simpa only [melroYieldFunction_def] using hpos
  have hy : 0 < y := hx.trans hxy
  have ha : 0 < 6 * G := by positivity
  have hb : 0 < 9 * K * αp := by positivity
  have hdenGx : 0 < 1 + 6 * G * x := by positivity
  have hdenGy : 0 < 1 + 6 * G * y := by positivity
  have hdenKx : 0 < 1 + 9 * K * αp * x := by positivity
  have hdenKy : 0 < 1 + 9 * K * αp * y := by positivity
  by_cases hD : 0 ≤ D
  · have hAD : 0 < A + D := by linarith
    have hGx : 1 + 6 * G * x < 1 + 6 * G * y := by nlinarith
    have hKx : 1 + 9 * K * αp * x < 1 + 9 * K * αp * y := by nlinarith
    have hGsq : (1 + 6 * G * x) ^ 2 < (1 + 6 * G * y) ^ 2 := by nlinarith
    have hterm1 : A / (1 + 6 * G * y) ^ 2 ≤ A / (1 + 6 * G * x) ^ 2 :=
      div_le_div_of_nonneg_left hA (sq_pos_of_pos hdenGx) hGsq.le
    have hterm2 : D / (1 + 9 * K * αp * y) ≤ D / (1 + 9 * K * αp * x) :=
      div_le_div_of_nonneg_left hD hdenKx hKx.le
    have hlt : melroReturnResidual K G σt σc νp σtr y <
        melroReturnResidual K G σt σc νp σtr x := by
      dsimp only [melroReturnResidual]
      rcases lt_or_eq_of_le hA with hApos | hA0
      · have h1 := div_lt_div_of_pos_left hApos (sq_pos_of_pos hdenGx) hGsq
        linarith
      · have hDpos : 0 < D := by linarith
        have h2 := div_lt_div_of_pos_left hDpos hdenKx hKx
        linarith
    linarith
  · push Not at hD
    set a : ℝ := 6 * G
    set b : ℝ := 9 * K * αp
    set p3 : ℝ := C * a ^ 2 * b
    set p2 : ℝ := C * (a ^ 2 + 2 * a * b) - D * a ^ 2
    set p1 : ℝ := C * (2 * a + b) - 2 * D * a - A * b
    set p0 : ℝ := C - D - A
    have hp3 : 0 < p3 := by positivity
    have hp2 : 0 < p2 := by
      have h1 : 0 < C * (a ^ 2 + 2 * a * b) := by positivity
      have h2 : 0 < -D * a ^ 2 := mul_pos (neg_pos.mpr hD) (sq_pos_of_pos ha)
      linarith
    have hp0 : p0 < 0 := by linarith
    have hpoly : ∀ {γ : ℝ}, 0 < γ →
        melroReturnResidual K G σt σc νp σtr γ = 0 →
          p3 * γ ^ 2 + p2 * γ + p1 + p0 / γ = 0 := by
      intro γ hγ hfγ
      have hres : melroReturnResidual K G σt σc νp σtr γ =
          A / (1 + a * γ) ^ 2 + D / (1 + b * γ) - C := rfl
      have hd1 : 1 + a * γ ≠ 0 := by positivity
      have hd2 : 1 + b * γ ≠ 0 := by positivity
      have hnum : -(1 + a * γ) ^ 2 * (1 + b * γ) *
          melroReturnResidual K G σt σc νp σtr γ =
          p3 * γ ^ 3 + p2 * γ ^ 2 + p1 * γ + p0 := by
        rw [hres]
        dsimp only [p3, p2, p1, p0]
        field_simp
        ring
      have hzero : p3 * γ ^ 3 + p2 * γ ^ 2 + p1 * γ + p0 = 0 := by
        rw [← hnum, hfγ, mul_zero]
      have hdiv : (p3 * γ ^ 3 + p2 * γ ^ 2 + p1 * γ + p0) / γ =
          p3 * γ ^ 2 + p2 * γ + p1 + p0 / γ := by
        field_simp [hγ.ne']
      rw [← hdiv, hzero, zero_div]
    intro hfy
    have gx := hpoly hx hfx
    have gy := hpoly hy hfy
    have h3 : p3 * x ^ 2 < p3 * y ^ 2 := mul_lt_mul_of_pos_left (by nlinarith) hp3
    have h2 : p2 * x < p2 * y := mul_lt_mul_of_pos_left hxy hp2
    have h0 : p0 / x < p0 / y := by
      have hneg : -p0 / y < -p0 / x := div_lt_div_of_pos_left (neg_pos.mpr hp0) hx hxy
      rw [neg_div, neg_div] at hneg
      linarith
    linarith

/-- Uniqueness of the positive implicit backward-Euler plastic multiplier for Melro et al.
plasticity: for admissible parameters and symmetric yielding trial stress
($\phi(\sigma^{\mathrm{tr}}) > 0$), there is at most one $\gamma > 0$ solving
$\phi(\sigma(\gamma); \sigma_{\mathrm{t}}, \sigma_{\mathrm{c}}) = 0$. -/
theorem unique_melroReturnMultiplier {K G σt σc νp : ℝ}
    (hK : 0 < K) (hG : 0 < G) (hσt : 0 < σt) (hσc : 0 < σc)
    (hν₀ : -1 < νp) (hν₁ : νp < 1 / 2)
    {σtr : Matrix (Fin 3) (Fin 3) ℝ} (hσtr : σtr.IsSymm)
    (hpos : 0 < melroYieldFunction σtr σt σc)
    {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hf₁ : melroYieldFunction (melroReturnStress K G νp γ₁ σtr) σt σc = 0)
    (hf₂ : melroYieldFunction (melroReturnStress K G νp γ₂ σtr) σt σc = 0) :
    γ₁ = γ₂ := by
  rw [melroYieldFunction_melroReturnStress_eq] at hf₁ hf₂
  rcases lt_trichotomy γ₁ γ₂ with hlt | rfl | hgt
  · exact absurd hf₂ (melroReturnResidual_ne_zero_of_lt hK hG hσt hσc hν₀ hν₁ hσtr hpos hγ₁ hlt hf₁)
  · rfl
  · exact absurd hf₁ (melroReturnResidual_ne_zero_of_lt hK hG hσt hσc hν₀ hν₁ hσtr hpos hγ₂ hgt hf₂)

/-- Canonical implicit backward-Euler plastic multiplier $\Delta\gamma \ge 0$ for the 3D Melro
et al. plasticity decoder: equals the unique positive multiplier solving the backward-Euler return
equation when $K > 0$, $G > 0$, `θ.IsAdmissible`, and
$\phi(\sigma^{\mathrm{tr}}; \sigma_{\mathrm{t}}, \sigma_{\mathrm{c}}) > 0$, and `0` otherwise. -/
noncomputable def melroPlasticMultiplier (K G : ℝ) (θ : MelroParam)
    (ε εpOld : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := by
  classical
  exact if h : 0 < K ∧ 0 < G ∧ θ.IsAdmissible ∧
      0 < melroYieldFunction (j2TrialStress K G ε εpOld) θ.sigmaT θ.sigmaC then
    Classical.choose (exists_melroReturnMultiplier_backwardEuler
      h.1 h.2.1 h.2.2.1.1 h.2.2.1.2.1 h.2.2.1.2.2.1 h.2.2.1.2.2.2
      (isSymm_j2TrialStress K G ε εpOld) h.2.2.2)
  else 0

/-- Canonical backward-Euler updated stress tensor for the 3D Melro et al. plasticity decoder. -/
noncomputable def melroStressUpdate (K G : ℝ) (θ : MelroParam)
    (ε εpOld : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  melroReturnStress K G θ.nuP (melroPlasticMultiplier K G θ ε εpOld)
    (j2TrialStress K G ε εpOld)

/-- Canonical backward-Euler updated plastic strain tensor
$\boldsymbol{\varepsilon}^{\mathrm{p}}_{\mathrm{new}} =
\boldsymbol{\varepsilon}^{\mathrm{p}}_{\mathrm{old}} + \Delta\gamma \, m(\boldsymbol{\sigma};
\nu_{\mathrm{p}})$ for the 3D Melro et al. plasticity decoder. -/
noncomputable def melroPlasticStrainUpdate (K G : ℝ) (θ : MelroParam)
    (ε εpOld : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  εpOld + melroPlasticMultiplier K G θ ε εpOld •
    melroFlowDir (melroStressUpdate K G θ ε εpOld) θ.nuP

/-- Canonical 3D non-associative pressure-dependent Melro et al. elastoplastic material decoder
(`\label{EQmelro}`, Section 3.4) packaged as a `ConstitutiveModel`. -/
noncomputable def melroDecoder (K G : ℝ) :
    ConstitutiveModel (Matrix (Fin 3) (Fin 3) ℝ) (Matrix (Fin 3) (Fin 3) ℝ)
      (Matrix (Fin 3) (Fin 3) ℝ) MelroParam where
  updateState ε εpOld θ := melroPlasticStrainUpdate K G θ ε εpOld
  evalStress ε εpNew _ := applyMatrix (isotropicElasticity K G) (ε - εpNew)

@[simp]
theorem melroDecoder_updateState (K G : ℝ)
    (ε εpOld : Matrix (Fin 3) (Fin 3) ℝ) (θ : MelroParam) :
    (melroDecoder K G).updateState ε εpOld θ = melroPlasticStrainUpdate K G θ ε εpOld := rfl

@[simp, grind =]
theorem melroDecoder_evalStress (K G : ℝ)
    (ε εpNew : Matrix (Fin 3) (Fin 3) ℝ) (θ : MelroParam) :
    (melroDecoder K G).evalStress ε εpNew θ =
      applyMatrix (isotropicElasticity K G) (ε - εpNew) := rfl

private theorem melroPlasticMultiplier_of_pos {K G : ℝ} (hK : 0 < K) (hG : 0 < G)
    {θ : MelroParam} (hθ : θ.IsAdmissible) {ε εpOld : Matrix (Fin 3) (Fin 3) ℝ}
    (hpos : 0 < melroYieldFunction (j2TrialStress K G ε εpOld) θ.sigmaT θ.sigmaC) :
    0 < melroPlasticMultiplier K G θ ε εpOld ∧
      melroYieldFunction (melroStressUpdate K G θ ε εpOld) θ.sigmaT θ.sigmaC = 0 ∧
      melroStressUpdate K G θ ε εpOld +
        melroPlasticMultiplier K G θ ε εpOld •
          applyMatrix (isotropicElasticity K G)
            (melroFlowDir (melroStressUpdate K G θ ε εpOld) θ.nuP) =
        j2TrialStress K G ε εpOld := by
  classical
  have h : 0 < K ∧ 0 < G ∧ θ.IsAdmissible ∧
      0 < melroYieldFunction (j2TrialStress K G ε εpOld) θ.sigmaT θ.sigmaC :=
    ⟨hK, hG, hθ, hpos⟩
  have hγ : melroPlasticMultiplier K G θ ε εpOld =
      Classical.choose (exists_melroReturnMultiplier_backwardEuler
        h.1 h.2.1 h.2.2.1.1 h.2.2.1.2.1 h.2.2.1.2.2.1 h.2.2.1.2.2.2
        (isSymm_j2TrialStress K G ε εpOld) h.2.2.2) := by
    unfold melroPlasticMultiplier
    split_ifs
    rfl
  have hspec := Classical.choose_spec (exists_melroReturnMultiplier_backwardEuler
    h.1 h.2.1 h.2.2.1.1 h.2.2.1.2.1 h.2.2.1.2.2.1 h.2.2.1.2.2.2
    (isSymm_j2TrialStress K G ε εpOld) h.2.2.2)
  rw [melroStressUpdate, hγ]
  exact hspec

private theorem melroPlasticMultiplier_eq_zero_of_not {K G : ℝ} {θ : MelroParam}
    {ε εpOld : Matrix (Fin 3) (Fin 3) ℝ}
    (hnot : ¬ (0 < K ∧ 0 < G ∧ θ.IsAdmissible ∧
      0 < melroYieldFunction (j2TrialStress K G ε εpOld) θ.sigmaT θ.sigmaC)) :
    melroPlasticMultiplier K G θ ε εpOld = 0 := by
  classical
  unfold melroPlasticMultiplier
  split_ifs
  rfl

private theorem melroStressUpdate_solves_backwardEuler {K G : ℝ} (hK : 0 < K) (hG : 0 < G)
    {θ : MelroParam} (hθ : θ.IsAdmissible) (ε εpOld : Matrix (Fin 3) (Fin 3) ℝ) :
    melroStressUpdate K G θ ε εpOld +
      melroPlasticMultiplier K G θ ε εpOld •
        applyMatrix (isotropicElasticity K G)
          (melroFlowDir (melroStressUpdate K G θ ε εpOld) θ.nuP) =
      j2TrialStress K G ε εpOld := by
  by_cases hpos : 0 < melroYieldFunction (j2TrialStress K G ε εpOld) θ.sigmaT θ.sigmaC
  · exact (melroPlasticMultiplier_of_pos hK hG hθ hpos).2.2
  · have hγ0 := melroPlasticMultiplier_eq_zero_of_not (fun h ↦ hpos h.2.2.2)
    rw [melroStressUpdate, hγ0, melroReturnStress_zero, zero_smul, add_zero]

/-- Exact consistency of `melroDecoder.step`: for $K > 0$, $G > 0$, and admissible `θ`, the
elastic stress evaluation $\mathcal{L}(K, G) : (\boldsymbol{\varepsilon} -
\boldsymbol{\varepsilon}^{\mathrm{p}}_{\mathrm{new}})$ coincides identically with
`melroStressUpdate K G θ ε εpOld`. -/
theorem melroDecoder_step_snd {K G : ℝ} (hK : 0 < K) (hG : 0 < G)
    {θ : MelroParam} (hθ : θ.IsAdmissible) (ε εpOld : Matrix (Fin 3) (Fin 3) ℝ) :
    ((melroDecoder K G).step ε εpOld θ).2 = melroStressUpdate K G θ ε εpOld := by
  rw [ConstitutiveModel.step_snd, melroDecoder_evalStress, melroDecoder_updateState,
    melroPlasticStrainUpdate, sub_add_eq_sub_sub, applyMatrix_sub_right,
    applyMatrix_smul_right, ← j2TrialStress_def]
  exact sub_eq_of_eq_add (melroStressUpdate_solves_backwardEuler hK hG hθ ε εpOld).symm

/-- Karush–Kuhn–Tucker loading/unloading complementarity for `melroDecoder` under $K > 0$,
$G > 0$, and `θ.IsAdmissible`. -/
theorem melroDecoder_kkt_and_backwardEuler {K G : ℝ} (hK : 0 < K) (hG : 0 < G)
    {θ : MelroParam} (hθ : θ.IsAdmissible) (ε εpOld : Matrix (Fin 3) (Fin 3) ℝ) :
    IsKuhnTuckerPlastic (melroPlasticMultiplier K G θ ε εpOld)
      (melroYieldFunction ((melroDecoder K G).step ε εpOld θ).2 θ.sigmaT θ.sigmaC) := by
  rw [melroDecoder_step_snd hK hG hθ ε εpOld, isKuhnTuckerPlastic_iff]
  by_cases hpos : 0 < melroYieldFunction (j2TrialStress K G ε εpOld) θ.sigmaT θ.sigmaC
  · obtain ⟨hγ, hϕ, _⟩ := melroPlasticMultiplier_of_pos hK hG hθ hpos
    exact ⟨hγ.le, hϕ.le, by rw [hϕ, mul_zero]⟩
  · have hγ0 := melroPlasticMultiplier_eq_zero_of_not (fun h ↦ hpos h.2.2.2)
    have hσ : melroStressUpdate K G θ ε εpOld = j2TrialStress K G ε εpOld := by
      rw [melroStressUpdate, hγ0, melroReturnStress_zero]
    rw [hγ0, hσ]
    exact ⟨le_rfl, le_of_not_gt hpos, zero_mul _⟩

private theorem melroPlasticMultiplier_conj_orthogonal (K G : ℝ) (θ : MelroParam)
    {Q ε εpOld : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (hε : ε.IsSymm) (hεp : εpOld.IsSymm) :
    melroPlasticMultiplier K G θ (Q * ε * Qᵀ) (Q * εpOld * Qᵀ) =
      melroPlasticMultiplier K G θ ε εpOld := by
  have hsub : Q * ε * Qᵀ - Q * εpOld * Qᵀ = Q * (ε - εpOld) * Qᵀ := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
  have htrial : j2TrialStress K G (Q * ε * Qᵀ) (Q * εpOld * Qᵀ) =
      Q * j2TrialStress K G ε εpOld * Qᵀ := by
    rw [j2TrialStress_def, j2TrialStress_def, hsub]
    exact applyMatrix_isotropicElasticity_conj_orthogonal K G hQ (hε.sub hεp)
  have hyield :
      melroYieldFunction (j2TrialStress K G (Q * ε * Qᵀ) (Q * εpOld * Qᵀ)) θ.sigmaT θ.sigmaC =
        melroYieldFunction (j2TrialStress K G ε εpOld) θ.sigmaT θ.sigmaC := by
    rw [htrial, melroYieldFunction_conj_orthogonal hQ]
  by_cases h : 0 < K ∧ 0 < G ∧ θ.IsAdmissible ∧
      0 < melroYieldFunction (j2TrialStress K G ε εpOld) θ.sigmaT θ.sigmaC
  · have h' : 0 < K ∧ 0 < G ∧ θ.IsAdmissible ∧
        0 < melroYieldFunction (j2TrialStress K G (Q * ε * Qᵀ) (Q * εpOld * Qᵀ))
          θ.sigmaT θ.sigmaC := by
      rw [hyield]; exact h
    obtain ⟨hγ₁, hϕ₁, _⟩ := melroPlasticMultiplier_of_pos h'.1 h'.2.1 h'.2.2.1 h'.2.2.2
    obtain ⟨hγ₂, hϕ₂, _⟩ := melroPlasticMultiplier_of_pos h.1 h.2.1 h.2.2.1 h.2.2.2
    have hϕ₁' : melroYieldFunction
        (melroReturnStress K G θ.nuP
          (melroPlasticMultiplier K G θ (Q * ε * Qᵀ) (Q * εpOld * Qᵀ))
          (j2TrialStress K G ε εpOld))
        θ.sigmaT θ.sigmaC = 0 := by
      have h1 : melroYieldFunction
          (melroReturnStress K G θ.nuP
            (melroPlasticMultiplier K G θ (Q * ε * Qᵀ) (Q * εpOld * Qᵀ))
            (j2TrialStress K G (Q * ε * Qᵀ) (Q * εpOld * Qᵀ)))
          θ.sigmaT θ.sigmaC = 0 := hϕ₁
      rwa [htrial, melroReturnStress_conj_orthogonal hQ, melroYieldFunction_conj_orthogonal hQ]
        at h1
    exact unique_melroReturnMultiplier h.1 h.2.1 h.2.2.1.1 h.2.2.1.2.1
      h.2.2.1.2.2.1 h.2.2.1.2.2.2 (isSymm_j2TrialStress K G ε εpOld) h.2.2.2
      hγ₁ hγ₂ hϕ₁' hϕ₂
  · have h' : ¬ (0 < K ∧ 0 < G ∧ θ.IsAdmissible ∧
        0 < melroYieldFunction (j2TrialStress K G (Q * ε * Qᵀ) (Q * εpOld * Qᵀ))
          θ.sigmaT θ.sigmaC) := by
      rw [hyield]; exact h
    rw [melroPlasticMultiplier_eq_zero_of_not h', melroPlasticMultiplier_eq_zero_of_not h]

/-- Unconditional $O(3)$ orthogonal frame equivariance of `melroDecoder K G` for all
parameters `θ : MelroParam`. -/
theorem isOrthogonalEquivariant_melroDecoder (K G : ℝ) :
    IsOrthogonalEquivariantDecoder (melroDecoder K G) where
  symm_state {ε α} θ _ hα := by
    rw [melroDecoder_updateState, melroPlasticStrainUpdate]
    have hσ : (melroStressUpdate K G θ ε α).IsSymm :=
      (isSymm_one.smul _).add ((isSymm_deviatoric (isSymm_j2TrialStress K G ε α)).smul _)
    exact hα.add ((isSymm_melroFlowDir hσ θ.nuP).smul _)
  conj_state {Q ε α} θ hQ hε hα := by
    have hsub : Q * ε * Qᵀ - Q * α * Qᵀ = Q * (ε - α) * Qᵀ := by
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    have htrial : j2TrialStress K G (Q * ε * Qᵀ) (Q * α * Qᵀ) =
        Q * j2TrialStress K G ε α * Qᵀ := by
      rw [j2TrialStress_def, j2TrialStress_def, hsub]
      exact applyMatrix_isotropicElasticity_conj_orthogonal K G hQ (hε.sub hα)
    have hσ : melroStressUpdate K G θ (Q * ε * Qᵀ) (Q * α * Qᵀ) =
        Q * melroStressUpdate K G θ ε α * Qᵀ := by
      rw [melroStressUpdate, melroStressUpdate,
        melroPlasticMultiplier_conj_orthogonal K G θ hQ hε hα,
        htrial, melroReturnStress_conj_orthogonal hQ]
    rw [melroDecoder_updateState, melroDecoder_updateState, melroPlasticStrainUpdate,
      melroPlasticStrainUpdate, melroPlasticMultiplier_conj_orthogonal K G θ hQ hε hα,
      hσ, melroFlowDir_conj_orthogonal hQ, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  conj_stress {Q ε α} _ hQ hε hα := by
    rw [melroDecoder_evalStress, melroDecoder_evalStress]
    have hsub : Q * ε * Qᵀ - Q * α * Qᵀ = Q * (ε - α) * Qᵀ := by
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    rw [hsub]
    exact applyMatrix_isotropicElasticity_conj_orthogonal K G hQ (hε.sub hα)

/-- Physical rest-invariance (idempotence of `updateState`) for `melroDecoder K G` under $K > 0$,
$G > 0$, and `θ.IsAdmissible`. -/
theorem melroDecoder_updateState_idem {K G : ℝ} (hK : 0 < K) (hG : 0 < G)
    {θ : MelroParam} (hθ : θ.IsAdmissible) (ε εpOld : Matrix (Fin 3) (Fin 3) ℝ) :
    (melroDecoder K G).updateState ε ((melroDecoder K G).updateState ε εpOld θ) θ =
      (melroDecoder K G).updateState ε εpOld θ := by
  have hkkt := (isKuhnTuckerPlastic_iff _ _).mp
    (melroDecoder_kkt_and_backwardEuler hK hG hθ ε εpOld)
  have htrial : j2TrialStress K G ε ((melroDecoder K G).updateState ε εpOld θ) =
      ((melroDecoder K G).step ε εpOld θ).2 := rfl
  have hnot : ¬ (0 < K ∧ 0 < G ∧ θ.IsAdmissible ∧
      0 < melroYieldFunction
        (j2TrialStress K G ε ((melroDecoder K G).updateState ε εpOld θ))
        θ.sigmaT θ.sigmaC) := by
    rw [htrial]
    exact fun h ↦ not_lt_of_ge hkkt.2.1 h.2.2.2
  rw [melroDecoder_updateState, melroPlasticStrainUpdate,
    melroPlasticMultiplier_eq_zero_of_not hnot, zero_smul, add_zero]

/-- Concrete intended-domain frame-invariance specialization (Sections 3.2 & 4.4): any hybrid
surrogate combining `[I_1^ε, I_2^ε]` features, an arbitrary encoder
`D : (Fin 2 → ℝ) → MelroParam` predicting $(\sigma_{\mathrm{t}}, \sigma_{\mathrm{c}},
\nu_{\mathrm{p}})$, and the 3D Melro plasticity decoder is strictly $O(3)$-equivariant along
every symmetric strain path starting from zero plastic strain $\varepsilon^{\mathrm{p}}_0 = 0$. -/
theorem melroHybridSurrogate_conj_orthogonal_fin_three (K G : ℝ)
    (D : (Fin 2 → ℝ) → MelroParam)
    {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    {εPath : ℕ → Matrix (Fin 3) (Fin 3) ℝ} (hε : ∀ s, (εPath s).IsSymm) (t : ℕ) :
    let H : HybridSurrogate (Matrix (Fin 3) (Fin 3) ℝ) (Matrix (Fin 3) (Fin 3) ℝ)
        (Matrix (Fin 3) (Fin 3) ℝ) (Fin 2 → ℝ) MelroParam :=
      { extractor := featureI1I2, encoder := D, decoder := melroDecoder K G }
    H.unrollStress 0 (fun s ↦ Q * εPath s * Qᵀ) t = Q * H.unrollStress 0 εPath t * Qᵀ := by
  intro H
  have h0 : Q * (0 : Matrix (Fin 3) (Fin 3) ℝ) * Qᵀ = 0 := by simp
  have h := H.unrollStress_conj_orthogonal (featureI1I2_conj_orthogonal)
    (isOrthogonalEquivariant_melroDecoder K G) hQ isSymm_zero hε t
  simpa only [h0] using h

end MelroReturnMapping

/-! ### 3. Exact Yield Gradient, Non-Associative Tangent, and Loss of Ellipticity -/

section MelroTangentAndEllipticity

variable {ι : Type*} [Fintype ι]

private theorem acousticTensor_outerProd_apply (A B : Matrix ι ι ℝ) (n : ι → ℝ) (i k : ι) :
    acousticTensor (outerProd A B) n i k = (∑ j : ι, A i j * n j) * (∑ l : ι, B k l * n l) := by
  rw [acousticTensor_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [outerProd_apply]; ring

private theorem frobenius_inner_smul_right_real (r : ℝ) (X Y : Matrix ι ι ℝ) :
    ⟪X, r • Y⟫_ℝ = r * ⟪X, Y⟫_ℝ := by
  rw [real_inner_comm, frobenius_inner_smul_left, RCLike.conj_to_real, real_inner_comm]

private theorem abs_trace_mul_self_le_sq (K : Matrix ι ι ℝ) :
    |(K * K).trace| ≤ ‖K‖ ^ 2 := by
  have htr : (K * K).trace = ⟪Kᵀ, K⟫_ℝ := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
      transpose_transpose]
  have hnormT : ‖Kᵀ‖ = ‖K‖ := by
    have hsq : ‖Kᵀ‖ ^ 2 = ‖K‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        frobenius_inner_eq_trace_conjTranspose_mul, frobenius_inner_eq_trace_conjTranspose_mul,
        conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial,
        transpose_transpose, Matrix.trace_mul_comm]
    nlinarith [norm_nonneg Kᵀ, norm_nonneg K]
  rw [htr]
  calc |⟪Kᵀ, K⟫_ℝ| ≤ ‖Kᵀ‖ * ‖K‖ := abs_real_inner_le_norm Kᵀ K
    _ = ‖K‖ ^ 2 := by rw [hnormT, sq]

variable [DecidableEq ι]

/-- Yield-surface gradient $n(\sigma) = \frac{\partial \phi}{\partial \sigma} =
6 S + 2 (\sigma_{\mathrm{c}} - \sigma_{\mathrm{t}}) I$ for the Melro yield function. -/
noncomputable def melroYieldGrad (σ : Matrix ι ι ℝ) (σt σc : ℝ) : Matrix ι ι ℝ :=
  (6 : ℝ) • deviatoric σ + (2 * (σc - σt)) • (1 : Matrix ι ι ℝ)

private theorem melroYieldFunction_add_sub_linear [Nonempty ι] {σ : Matrix ι ι ℝ}
    (hσ : σ.IsSymm) (σt σc : ℝ) (H : Matrix ι ι ℝ) :
    melroYieldFunction (σ + H) σt σc - melroYieldFunction σ σt σc -
        ⟪melroYieldGrad σ σt σc, H⟫_ℝ =
      3 * (deviatoric H * deviatoric H).trace := by
  have hSsymm : (deviatoric σ).IsSymm := isSymm_deviatoric hσ
  have hSK : (deviatoric σ * deviatoric H).trace = ⟪deviatoric σ, H⟫_ℝ := by
    have h1 : (deviatoric σ * deviatoric H).trace = ⟪deviatoric σ, deviatoric H⟫_ℝ := by
      rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial,
        hSsymm.eq]
    rw [h1, deviatoric_def H, inner_sub_right, smul_smul, frobenius_inner_smul_right_real,
      frobenius_inner_deviatoric_one, mul_zero, sub_zero]
  have h1H : ⟪(1 : Matrix ι ι ℝ), H⟫_ℝ = H.trace := by
    rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_one, Matrix.one_mul]
  have hgrad : ⟪melroYieldGrad σ σt σc, H⟫_ℝ =
      6 * ⟪deviatoric σ, H⟫_ℝ + 2 * (σc - σt) * H.trace := by
    rw [melroYieldGrad, inner_add_left, frobenius_inner_smul_left, frobenius_inner_smul_left,
      RCLike.conj_to_real, RCLike.conj_to_real, h1H]
  have hJ2add : deviatoricInvariant2 (σ + H) =
      deviatoricInvariant2 σ + ⟪deviatoric σ, H⟫_ℝ +
        (1 / 2 : ℝ) * (deviatoric H * deviatoric H).trace := by
    rw [deviatoricInvariant2_def, deviatoricInvariant2_def, deviatoric_add,
      Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, trace_add, trace_add, trace_add,
      Matrix.trace_mul_comm (deviatoric H) (deviatoric σ), hSK]
    ring
  rw [melroYieldFunction_def, melroYieldFunction_def, hJ2add, tensorInvariant1_add,
    tensorInvariant1_def H, hgrad]
  ring

private theorem norm_deviatoric_sq_le [Nonempty ι] (H : Matrix ι ι ℝ) :
    ‖deviatoric H‖ ^ 2 ≤ ‖H‖ ^ 2 := by
  set c : ℝ := (Fintype.card ι : ℝ)⁻¹ * H.trace
  have hdecomp : H = deviatoric H + c • (1 : Matrix ι ι ℝ) := by
    rw [deviatoric_def, smul_smul]; abel
  have horth : ⟪deviatoric H, c • (1 : Matrix ι ι ℝ)⟫_ℝ = 0 := by
    rw [frobenius_inner_smul_right_real, frobenius_inner_deviatoric_one, mul_zero]
  have hpyth : ‖H‖ ^ 2 = ‖deviatoric H‖ ^ 2 + ‖c • (1 : Matrix ι ι ℝ)‖ ^ 2 := by
    conv_lhs => rw [hdecomp]
    rw [norm_add_sq_real, horth]; ring
  linarith [sq_nonneg ‖c • (1 : Matrix ι ι ℝ)‖]

/-- Exact directional derivative of `melroYieldFunction` at every symmetric stress tensor `σ`:
for every perturbation $H \in \mathbb{R}^{\iota \times \iota}$,
$\left.\frac{\mathrm{d}}{\mathrm{d}t}\right|_{t=0} \phi(\sigma + t H; \sigma_{\mathrm{t}},
\sigma_{\mathrm{c}}) = \langle \mathrm{melroYieldGrad}(\sigma; \sigma_{\mathrm{t}},
\sigma_{\mathrm{c}}), H \rangle_{\mathrm{F}}$. -/
theorem hasDerivAt_melroYieldFunction [Nonempty ι] {σ : Matrix ι ι ℝ} (hσ : σ.IsSymm)
    (σt σc : ℝ) (H : Matrix ι ι ℝ) :
    HasDerivAt (fun t : ℝ ↦ melroYieldFunction (σ + t • H) σt σc)
      ⟪melroYieldGrad σ σt σc, H⟫_ℝ 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  set q : ℝ := 3 * (deviatoric H * deviatoric H).trace
  have hslope : ∀ t : ℝ, t ≠ 0 →
      t⁻¹ • (melroYieldFunction (σ + (0 + t) • H) σt σc -
        melroYieldFunction (σ + (0 : ℝ) • H) σt σc) =
        ⟪melroYieldGrad σ σt σc, H⟫_ℝ + t * q := by
    intro t ht
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
    have hexp := melroYieldFunction_add_sub_linear hσ σt σc (t • H)
    have hlin : ⟪melroYieldGrad σ σt σc, t • H⟫_ℝ = t * ⟪melroYieldGrad σ σt σc, H⟫_ℝ :=
      frobenius_inner_smul_right_real t _ _
    have hquad : 3 * (deviatoric (t • H) * deviatoric (t • H)).trace = t ^ 2 * q := by
      dsimp only [q]
      rw [deviatoric_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul,
        smul_eq_mul, smul_eq_mul]
      ring
    have hdiff : melroYieldFunction (σ + t • H) σt σc - melroYieldFunction σ σt σc =
        t * (⟪melroYieldGrad σ σt σc, H⟫_ℝ + t * q) := by linarith
    rw [hdiff, ← mul_assoc, inv_mul_cancel₀ ht, one_mul]
  have htend : Filter.Tendsto (fun t : ℝ ↦ ⟪melroYieldGrad σ σt σc, H⟫_ℝ + t * q)
      (𝓝[≠] (0 : ℝ)) (𝓝 ⟪melroYieldGrad σ σt σc, H⟫_ℝ) := by
    have hcont : Continuous (fun t : ℝ ↦ ⟪melroYieldGrad σ σt σc, H⟫_ℝ + t * q) := by fun_prop
    simpa only [zero_mul, add_zero] using
      (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  exact htend.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht; exact (hslope t ht).symm)

/-- Global quadratic Frobenius Fréchet remainder bound for `melroYieldFunction` at every symmetric
stress tensor `σ`:
$|\phi(\sigma + H) - \phi(\sigma) - \langle \mathrm{melroYieldGrad}(\sigma; \sigma_{\mathrm{t}},
\sigma_{\mathrm{c}}), H \rangle_{\mathrm{F}}| \le 3 \|H\|_{\mathrm{F}}^2$ for all
$H \in \mathbb{R}^{\iota \times \iota}$. -/
theorem melroYieldFunction_fderiv_remainder [Nonempty ι] {σ : Matrix ι ι ℝ} (hσ : σ.IsSymm)
    (σt σc : ℝ) (H : Matrix ι ι ℝ) :
    |melroYieldFunction (σ + H) σt σc - melroYieldFunction σ σt σc -
        ⟪melroYieldGrad σ σt σc, H⟫_ℝ| ≤ 3 * ‖H‖ ^ 2 := by
  rw [melroYieldFunction_add_sub_linear hσ σt σc H, abs_mul, abs_of_nonneg (by norm_num)]
  calc 3 * |(deviatoric H * deviatoric H).trace|
      ≤ 3 * ‖deviatoric H‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (abs_trace_mul_self_le_sq (deviatoric H)) (by norm_num)
    _ ≤ 3 * ‖H‖ ^ 2 := mul_le_mul_of_nonneg_left (norm_deviatoric_sq_le H) (by norm_num)

/-- Continuum elastoplastic tangent stiffness of a general (possibly non-associative)
perfectly-plastic model with elastic tensor $\mathcal{L}(K, G)$, yield gradient $n$, and plastic
flow direction $m$:
$D^{\mathrm{ep}} = \mathcal{L}(K, G) -
\frac{(\mathcal{L}(K, G) : m) \otimes (\mathcal{L}(K, G) : n)}{\langle n, \mathcal{L}(K, G) : m
\rangle_{\mathrm{F}}}$. -/
noncomputable def melroTangentTensor (K G σt σc νp : ℝ)
    (σ : Matrix ι ι ℝ) : FourthOrderTensor ι :=
  let D := isotropicElasticity (ι := ι) K G
  let n := melroYieldGrad σ σt σc
  let m := melroFlowDir σ νp
  let Dm := applyMatrix D m
  let Dn := applyMatrix D n
  D - (⟪n, Dm⟫_ℝ)⁻¹ • outerProd Dm Dn

private theorem melroTangentTensor_def (K G σt σc νp : ℝ) (σ : Matrix ι ι ℝ) :
    melroTangentTensor K G σt σc νp σ =
      isotropicElasticity (ι := ι) K G -
        (⟪melroYieldGrad σ σt σc,
          applyMatrix (isotropicElasticity (ι := ι) K G) (melroFlowDir σ νp)⟫_ℝ)⁻¹ •
          outerProd
            (applyMatrix (isotropicElasticity (ι := ι) K G) (melroFlowDir σ νp))
            (applyMatrix (isotropicElasticity (ι := ι) K G) (melroYieldGrad σ σt σc)) := rfl

private theorem applyMatrix_isotropicElasticity_dev_add_one (K G a b : ℝ)
    {σ : Matrix (Fin 3) (Fin 3) ℝ} (hσ : σ.IsSymm) :
    applyMatrix (isotropicElasticity (ι := Fin 3) K G)
        (a • deviatoric σ + b • (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
      (2 * G * a) • deviatoric σ + (3 * K * b) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have hS : applyMatrix (isotropicElasticity (ι := Fin 3) K G) (deviatoric σ) =
      (2 * G) • deviatoric σ := by
    rw [isotropicElasticity_apply_symm_eq K G (isSymm_deviatoric hσ), trace_deviatoric,
      mul_zero, zero_smul, zero_add, deviatoric_deviatoric]
  have h1 : applyMatrix (isotropicElasticity (ι := Fin 3) K G) (1 : Matrix (Fin 3) (Fin 3) ℝ) =
      (3 * K) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [isotropicElasticity_apply_symm_eq K G isSymm_one, trace_one, Fintype.card_fin,
      Nat.cast_ofNat, deviatoric_one, smul_zero, add_zero, mul_comm]
  rw [applyMatrix_add_right, applyMatrix_smul_right, applyMatrix_smul_right, hS, h1,
    smul_smul, smul_smul, mul_comm a, mul_comm b]

private theorem deviatoric_uniaxial_fin3 (s : ℝ) :
    deviatoric (Matrix.diagonal ![s, (0 : ℝ), 0]) =
      Matrix.diagonal ![2 * s / 3, -s / 3, -s / 3] := by
  have htr : (Matrix.diagonal ![s, (0 : ℝ), 0]).trace = s := by
    rw [Matrix.trace_diagonal, Fin.sum_univ_three]; simp
  ext i j
  fin_cases i <;> fin_cases j <;> simp [deviatoric_apply, htr] <;> ring

private theorem uniaxial_lincomb_diag (s a b : ℝ) :
    a • deviatoric (Matrix.diagonal ![s, (0 : ℝ), 0]) + b • (1 : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.diagonal ![a * (2 * s / 3) + b, a * (-s / 3) + b, a * (-s / 3) + b] := by
  rw [deviatoric_uniaxial_fin3]
  ext i j; fin_cases i <;> fin_cases j <;> simp

private theorem melro_uniaxial_diag (K G σt σc νp s : ℝ) :
    let σ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![s, (0 : ℝ), 0]
    let αp := melroPlasticFactor νp
    melroYieldGrad σ σt σc =
        Matrix.diagonal ![4 * s + 2 * (σc - σt), -2 * s + 2 * (σc - σt),
          -2 * s + 2 * (σc - σt)] ∧
      applyMatrix (isotropicElasticity (ι := Fin 3) K G) (melroFlowDir σ νp) =
        Matrix.diagonal ![4 * G * s + 3 * K * αp * s, -2 * G * s + 3 * K * αp * s,
          -2 * G * s + 3 * K * αp * s] ∧
      applyMatrix (isotropicElasticity (ι := Fin 3) K G) (melroYieldGrad σ σt σc) =
        Matrix.diagonal ![8 * G * s + 6 * K * (σc - σt), -4 * G * s + 6 * K * (σc - σt),
          -4 * G * s + 6 * K * (σc - σt)] := by
  have hσ : (Matrix.diagonal ![s, (0 : ℝ), 0]).IsSymm := Matrix.isSymm_diagonal _
  have hI1 : tensorInvariant1 (Matrix.diagonal ![s, (0 : ℝ), 0]) = s := by
    rw [tensorInvariant1_def, Matrix.trace_diagonal, Fin.sum_univ_three]; simp
  refine ⟨?_, ?_, ?_⟩
  · rw [melroYieldGrad, uniaxial_lincomb_diag]; congr 1; ext i; fin_cases i <;> simp <;> ring
  · rw [melroFlowDir_def, hI1, applyMatrix_isotropicElasticity_dev_add_one K G 3 _ hσ,
      uniaxial_lincomb_diag]
    congr 1; ext i; fin_cases i <;> simp <;> ring
  · rw [melroYieldGrad, applyMatrix_isotropicElasticity_dev_add_one K G 6 _ hσ,
      uniaxial_lincomb_diag]
    congr 1; ext i; fin_cases i <;> simp <;> ring

/-- Constructive witness of loss of major symmetry and positive definiteness for the
non-associative Melro tangent stiffness: for admissible physical parameters
($K = 2, G = 1, \sigma_{\mathrm{t}} = 1, \sigma_{\mathrm{c}} = 20, \nu_{\mathrm{p}} = 1/5$) and
an explicit symmetric stress state on the Melro yield surface ($\phi(\sigma) = 0$), the tangent
stiffness $D^{\mathrm{ep}}_{\mathrm{Melro}}$ loses both major symmetry and positive
definiteness ($\exists A \text{ symmetric},
\langle A, D^{\mathrm{ep}}_{\mathrm{Melro}} : A \rangle_{\mathrm{F}} < 0$). -/
theorem exists_melroTangent_loss_of_posDef :
    ∃ (K G σt σc νp : ℝ) (σ A : Matrix (Fin 3) (Fin 3) ℝ),
      0 < K ∧ 0 < G ∧ 0 < σt ∧ σt < σc ∧ 0 < νp ∧ νp < 1 / 2 ∧
      σ.IsSymm ∧ A.IsSymm ∧
      melroYieldFunction σ σt σc = 0 ∧
      ¬ HasMajorSymm (melroTangentTensor K G σt σc νp σ) ∧
      ⟪A, applyMatrix (melroTangentTensor K G σt σc νp σ) A⟫_ℝ < 0 := by
  let σ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(1 : ℝ), 0, 0]
  have hσ : σ.IsSymm := Matrix.isSymm_diagonal _
  have hαp : melroPlasticFactor (1 / 5 : ℝ) = 1 / 2 := by rw [melroPlasticFactor_def]; norm_num
  have hϕ0 : melroYieldFunction σ 1 20 = 0 := by
    simpa [σ] using melroYieldFunction_uniaxial_tension (1 : ℝ) 20
  obtain ⟨hn, hDm, hDn⟩ := melro_uniaxial_diag 2 1 1 20 (1 / 5) 1
  have hn_diag : melroYieldGrad σ 1 20 = Matrix.diagonal ![(42 : ℝ), 36, 36] := by
    rw [hn]; congr 1; ext i; fin_cases i <;> simp <;> norm_num
  have hDm_diag : applyMatrix (isotropicElasticity (ι := Fin 3) 2 1) (melroFlowDir σ (1 / 5)) =
      Matrix.diagonal ![(7 : ℝ), 1, 1] := by
    rw [hDm, hαp]; congr 1; ext i; fin_cases i <;> simp <;> norm_num
  have hDn_diag : applyMatrix (isotropicElasticity (ι := Fin 3) 2 1) (melroYieldGrad σ 1 20) =
      Matrix.diagonal ![(236 : ℝ), 224, 224] := by
    rw [hDn]; congr 1; ext i; fin_cases i <;> simp <;> norm_num
  have hden : ⟪melroYieldGrad σ 1 20,
      applyMatrix (isotropicElasticity (ι := Fin 3) 2 1) (melroFlowDir σ (1 / 5))⟫_ℝ = 366 := by
    rw [hn_diag, hDm_diag, frobenius_real_inner_eq_sum_mul]
    simp only [Fin.sum_univ_three, Matrix.diagonal_apply]; norm_num
  let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(5 / 3 : ℝ), 2 / 3, 2 / 3]
  have hB : B.IsSymm := Matrix.isSymm_diagonal _
  have hBDm : ⟪B, applyMatrix (isotropicElasticity (ι := Fin 3) 2 1) (melroFlowDir σ (1 / 5))⟫_ℝ =
      13 := by
    rw [hDm_diag, frobenius_real_inner_eq_sum_mul]
    simp only [B, Fin.sum_univ_three, Matrix.diagonal_apply]; norm_num
  have hDnB : ⟪applyMatrix (isotropicElasticity (ι := Fin 3) 2 1) (melroYieldGrad σ 1 20), B⟫_ℝ =
      692 := by
    rw [hDn_diag, frobenius_real_inner_eq_sum_mul]
    simp only [B, Fin.sum_univ_three, Matrix.diagonal_apply]; norm_num
  have hBDB : ⟪B, applyMatrix (isotropicElasticity (ι := Fin 3) 2 1) B⟫_ℝ = 58 / 3 := by
    have hB_eq : B = (1 : ℝ) • deviatoric σ + (1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      rw [uniaxial_lincomb_diag]; dsimp only [B]; congr 1; ext i; fin_cases i <;> simp <;> norm_num
    have hDB : applyMatrix (isotropicElasticity (ι := Fin 3) 2 1) B =
        Matrix.diagonal ![(22 / 3 : ℝ), 16 / 3, 16 / 3] := by
      rw [hB_eq, applyMatrix_isotropicElasticity_dev_add_one 2 1 1 1 hσ, uniaxial_lincomb_diag]
      congr 1; ext i; fin_cases i <;> simp <;> norm_num
    rw [hDB, frobenius_real_inner_eq_sum_mul]
    simp only [B, Fin.sum_univ_three, Matrix.diagonal_apply]; norm_num
  have hquadB : ⟪B, applyMatrix (melroTangentTensor 2 1 1 20 (1 / 5) σ) B⟫_ℝ < 0 := by
    rw [melroTangentTensor_def, applyMatrix_sub_left, applyMatrix_smul_left, applyMatrix_outerProd,
      inner_sub_right, frobenius_inner_smul_right_real, frobenius_inner_smul_right_real,
      hBDB, hden, hDnB, hBDm]
    norm_num
  have hnot_maj : ¬ HasMajorSymm (melroTangentTensor 2 1 1 20 (1 / 5) σ) := by
    intro hmaj
    have h01 := hasMajorSymm_iff.mp hmaj 0 0 1 1
    rw [melroTangentTensor_def, hden, hDm_diag, hDn_diag] at h01
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, outerProd_apply,
      isotropicElasticity_fin_three_apply] at h01
    norm_num at h01
  exact ⟨2, 1, 1, 20, 1 / 5, σ, B, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, hσ, hB, hϕ0, hnot_maj, hquadB⟩

/-- Constructive witness of loss of strong ellipticity (negative acoustic-tensor determinant) for
the non-associative Melro tangent stiffness in the admissible bounded encoder parameter regime
($K = 14/5, G = 1, \sigma_{\mathrm{t}} = 20 \in (10, 10^4),
\sigma_{\mathrm{c}} = 200 \in (\sigma_{\mathrm{t}}, 100 \sigma_{\mathrm{t}}),
\nu_{\mathrm{p}} = 1/5 \in (0, 1/2)$), at uniaxial compression $\sigma = \mathrm{diag}(-200, 0, 0)$
with 45-degree localization normal $n = (1, 1, 0)$ (where $\det Q = -48/11 < 0$ and the plastic
denominator equals $52800 > 0$). -/
theorem exists_melroTangent_acousticTensor_det_neg :
    ∃ (K G σt σc νp : ℝ) (σ : Matrix (Fin 3) (Fin 3) ℝ) (nd : Fin 3 → ℝ),
      0 < K ∧ 0 < G ∧ 10 < σt ∧ σt < 10000 ∧ σt < σc ∧ σc < 100 * σt ∧
      0 < νp ∧ νp < 1 / 2 ∧
      σ.IsSymm ∧ melroYieldFunction σ σt σc = 0 ∧
      0 < ⟪melroYieldGrad σ σt σc,
        applyMatrix (isotropicElasticity K G) (melroFlowDir σ νp)⟫_ℝ ∧
      nd ≠ 0 ∧ (acousticTensor (melroTangentTensor K G σt σc νp σ) nd).det < 0 := by
  let σ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![(-200 : ℝ), 0, 0]
  let nd : Fin 3 → ℝ := ![(1 : ℝ), 1, 0]
  have hσ : σ.IsSymm := Matrix.isSymm_diagonal _
  have hαp : melroPlasticFactor (1 / 5 : ℝ) = 1 / 2 := by rw [melroPlasticFactor_def]; norm_num
  have hϕ0 : melroYieldFunction σ 20 200 = 0 := by
    simpa [σ] using melroYieldFunction_uniaxial_compression (20 : ℝ) 200
  obtain ⟨hn, hDm, hDn⟩ := melro_uniaxial_diag (14 / 5) 1 20 200 (1 / 5) (-200)
  have hn_diag : melroYieldGrad σ 20 200 = Matrix.diagonal ![(-440 : ℝ), 760, 760] := by
    rw [hn]; congr 1; ext i; fin_cases i <;> simp <;> norm_num
  have hDm_diag : applyMatrix (isotropicElasticity (ι := Fin 3) (14 / 5) 1)
      (melroFlowDir σ (1 / 5)) = Matrix.diagonal ![(-1640 : ℝ), -440, -440] := by
    rw [hDm, hαp]; congr 1; ext i; fin_cases i <;> simp <;> norm_num
  have hDn_diag : applyMatrix (isotropicElasticity (ι := Fin 3) (14 / 5) 1)
      (melroYieldGrad σ 20 200) = Matrix.diagonal ![(1424 : ℝ), 3824, 3824] := by
    rw [hDn]; congr 1; ext i; fin_cases i <;> simp <;> norm_num
  have hden : ⟪melroYieldGrad σ 20 200,
      applyMatrix (isotropicElasticity (ι := Fin 3) (14 / 5) 1) (melroFlowDir σ (1 / 5))⟫_ℝ =
      52800 := by
    rw [hn_diag, hDm_diag, frobenius_real_inner_eq_sum_mul]
    simp only [Fin.sum_univ_three, Matrix.diagonal_apply]; norm_num
  have hQ_eq : acousticTensor (melroTangentTensor (14 / 5) 1 20 200 (1 / 5) σ) nd =
      !![(543 / 11 : ℝ), 1341 / 11, 0; 15, 37, 0; 0, 0, 2] := by
    ext i k
    rw [melroTangentTensor_def, acousticTensor_sub_left, acousticTensor_smul_left,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hden, hDm_diag, hDn_diag,
      acousticTensor_isotropicElasticity_apply, acousticTensor_outerProd_apply]
    fin_cases i <;> fin_cases k <;>
      simp [nd, dotProduct, Fin.sum_univ_three] <;> norm_num
  have hdet : (acousticTensor (melroTangentTensor (14 / 5) 1 20 200 (1 / 5) σ) nd).det =
      -(48 / 11 : ℝ) := by
    rw [hQ_eq, Matrix.det_fin_three]; norm_num
  have hnd : nd ≠ 0 := by
    intro h; have h0 : nd 0 = 0 := congrFun h 0; simp [nd] at h0
  refine ⟨14 / 5, 1, 20, 200, 1 / 5, σ, nd, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, hσ, hϕ0, ?_, hnd, ?_⟩
  · rw [hden]; norm_num
  · rw [hdet]; norm_num

end MelroTangentAndEllipticity

end Papers.arxiv_2301_13547

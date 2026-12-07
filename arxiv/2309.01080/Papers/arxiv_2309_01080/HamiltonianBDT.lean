module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manabendra Sharma, Gustavo S. Vicente,
   Leila L. Graef, Rudnei O. Ramos, Anzhong Wang, "Quantum geometric formulation of Brans-Dicke
   theory for Bianchi I spacetime", arXiv:2309.01080 (v3), https://arxiv.org/abs/2309.01080v3,
   DOI: https://doi.org/10.1103/PhysRevD.111.043501. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.PiolaNullLagrangian
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# ADM and Ashtekar-Barbero Hamiltonian Formulation of Brans-Dicke Theory

This module formalizes Section 2 of Sharma, Vicente, Graef, Ramos, and Wang,
`arXiv:2309.01080v3`:

* The 4D Brans-Dicke Lagrangian density (`bdtCovariantLagrangian`) and its 3+1
  Arnowitt-Deser-Misner (ADM) decomposition (`admBDTLagrangian`, in reduced Planck mass units
  `M_Pl = 1`, `κ² = 1`).
* Exact derivation of the ADM conjugate momenta `p^{ab}` (`admMetricMomentum`) and `p_φ`
  (`admScalarMomentum`), together with the primary constraints `p_N = 0` and `p_a = 0`, via
  directional and scalar derivatives of `admBDTLagrangian`.
* Exact Legendre transform inversion expressing velocities in terms of canonical momenta and
  proving the algebraic equivalence of the ADM kinetic Legendre transform with the ADM Hamiltonian
  constraint (`admBDTScalarConstraint`).
* Passage to Ashtekar-Barbero densitized triad variables `E^a_i = √q e^a_i` and
  extrinsic-curvature 1-forms `\tilde{K}^i_a`, proving the 3D Levi-Civita contraction identity
  and exact equivalence between the Ashtekar scalar constraint (`ashtekarBDTScalarConstraint`)
  and the ADM scalar constraint.

## Main declarations

* `Papers.arxiv_2309_01080.bdtCovariantLagrangian`
* `Papers.arxiv_2309_01080.extrinsicCurvature`, `Papers.arxiv_2309_01080.admBDTLagrangian`
* `Papers.arxiv_2309_01080.admMetricMomentum`, `Papers.arxiv_2309_01080.admScalarMomentum`
* `Papers.arxiv_2309_01080.hasDerivAt_admBDTLagrangian_qdot`,
  `Papers.arxiv_2309_01080.hasDerivAt_admBDTLagrangian_phiDot`,
  `Papers.arxiv_2309_01080.hasDerivAt_admBDTLagrangian_lapseDot`,
  `Papers.arxiv_2309_01080.hasDerivAt_admBDTLagrangian_shiftDot`
* `Papers.arxiv_2309_01080.admBDTScalarConstraint`,
  `Papers.arxiv_2309_01080.admLegendreKinetic_eq`
* `Papers.arxiv_2309_01080.sum_leviCivita3_triad_extCurv`,
  `Papers.arxiv_2309_01080.ashtekarBDTScalarConstraint`,
  `Papers.arxiv_2309_01080.ashtekarBDTScalarConstraint_eq_adm`

## Source correspondence

* `BDT_v4.tex` (`arXiv:2309.01080v3`):
  - `Eq. 2.1`: `bdtCovariantLagrangian`.
  - `Eqs. 2.2–2.6`: `admBDTLagrangian`,
    `admMetricMomentum`, `admScalarMomentum`, and the four `hasDerivAt_admBDTLagrangian_*`
    conjugate-momentum theorems.
  - Legendre transform and ADM Hamiltonian: `admBDTScalarConstraint`, `admLegendreKinetic_eq`.
  - Ashtekar variables and scalar constraint (`Eq. 2.11`): `Matrix.leviCivita3`
    (`PaperLib.Analysis.PDE.PiolaNullLagrangian`), `sum_leviCivita3_triad_extCurv`,
    `ashtekarBDTScalarConstraint`, `ashtekarBDTScalarConstraint_eq_adm`.

## Formalization Notes

* Review `Eq. 2.6` and the Legendre transform display in `BDT_v4.tex` show
  minor notational typos (`κ²` retained in `Eq. 2.6` whereas `M_Pl = 1` sets `κ² = 1`
  elsewhere; an extra `√q` in the integral Legendre display; `w` for `ω`; and `K^i_a` vs
  `\tilde{K}^i_a` in `A^i_a` and `\tilde{K}^i_a`). The mathematically consistent ADM and Ashtekar
  conventions used throughout Sections 3 and 4 of `BDT_v4.tex` are formalized below.
-/

public section

namespace Papers.arxiv_2309_01080

open Matrix

/-! ### 1. Covariant and ADM 3+1 Brans-Dicke Lagrangians -/

/-- The integrand of the 4D Brans-Dicke action (`Eq. 2.1`) in reduced Planck
units `M_Pl = 1`: `(1 / 2) * √(-g) * (φ * R - (ω / φ) * g^{μν} ∂_μ φ ∂_ν φ)`.
Here `negDetG` stands for `-det g` (`> 0`), `ricciR` for `R`, and `gradSqPhi` for
`g^{μν} ∂_μ φ ∂_ν φ`. -/
@[nolint defsWithUnderscore]
noncomputable def bdtCovariantLagrangian (ω negDetG φ ricciR gradSqPhi : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.sqrt negDetG * (φ * ricciR - (ω / φ) * gradSqPhi)

theorem bdtCovariantLagrangian_def (ω negDetG φ ricciR gradSqPhi : ℝ) :
    bdtCovariantLagrangian ω negDetG φ ricciR gradSqPhi =
      (1 / 2 : ℝ) * Real.sqrt negDetG * (φ * ricciR - (ω / φ) * gradSqPhi) := by
  rfl

/-- Symmetrized extrinsic curvature matrix `K_{ab} = (1 / (2 N)) * (q̇_{ab} - (D_a N_b + D_b N_a))`
associated with lapse `N`, spatial metric velocity `qdot`, and shift symmetrized covariant
derivative `shiftDeriv = D_a N_b + D_b N_a`. -/
@[nolint defsWithUnderscore]
noncomputable def extrinsicCurvature (N : ℝ) (qdot shiftDeriv : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  let sym := (1 / 2 : ℝ) • ((qdot - shiftDeriv) + (qdot - shiftDeriv)ᵀ)
  (2 * N)⁻¹ • sym

@[simp]
theorem extrinsicCurvature_apply (N : ℝ) (qdot shiftDeriv : Matrix (Fin 3) (Fin 3) ℝ)
    (a b : Fin 3) :
    extrinsicCurvature N qdot shiftDeriv a b =
      (2 * N)⁻¹ *
        ((1 / 2 : ℝ) * ((qdot a b - shiftDeriv a b) + (qdot b a - shiftDeriv b a))) := by
  simp only [extrinsicCurvature]
  rfl

theorem extrinsicCurvature_isSymm (N : ℝ) (qdot shiftDeriv : Matrix (Fin 3) (Fin 3) ℝ) :
    (extrinsicCurvature N qdot shiftDeriv).IsSymm := by
  ext a b
  simp only [transpose_apply, extrinsicCurvature_apply]
  ring

theorem extrinsicCurvature_eq_of_isSymm {N : ℝ} {qdot shiftDeriv : Matrix (Fin 3) (Fin 3) ℝ}
    (hq : qdot.IsSymm) (hs : shiftDeriv.IsSymm) :
    extrinsicCurvature N qdot shiftDeriv = (2 * N)⁻¹ • (qdot - shiftDeriv) := by
  ext a b
  have h1 : qdot b a = qdot a b := congr_fun (congr_fun hq a) b
  have h2 : shiftDeriv b a = shiftDeriv a b := congr_fun (congr_fun hs a) b
  rw [extrinsicCurvature_apply, h1, h2]
  change (2 * N)⁻¹ * (1 / 2 * ((qdot a b - shiftDeriv a b) + (qdot a b - shiftDeriv a b))) =
    (2 * N)⁻¹ * (qdot a b - shiftDeriv a b)
  ring

/-- The 3+1 ADM Brans-Dicke Lagrangian density (`Eq. 2.6`, with `κ² = 1`).
Here `qInv = q⁻¹` is the inverse spatial metric, `spatialR` is `ℛ`, `spatialGradNPhi` is
`q^{ab} D_a N D_b φ`, `spatialGradSqPhi` is `q^{ab} D_a φ D_b φ`, and `shiftDotGradPhi` is
`N^a D_a φ`. -/
@[nolint defsWithUnderscore]
noncomputable def admBDTLagrangian (ω N φ spatialR spatialGradNPhi spatialGradSqPhi
    shiftDotGradPhi : ℝ) (q qdot shiftDeriv : Matrix (Fin 3) (Fin 3) ℝ) (φdot : ℝ) : ℝ :=
  let qInv := q⁻¹
  let K := extrinsicCurvature N qdot shiftDeriv
  let KMixed := qInv * K
  let KTrace := KMixed.trace
  let KSq := (KMixed * KMixed).trace
  let dPhiConv := φdot - shiftDotGradPhi
  (Real.sqrt q.det / 2) *
    (N * φ * (spatialR + (KSq - KTrace ^ 2)) + 2 * spatialGradNPhi -
      (ω / (N * φ)) * (N ^ 2 * spatialGradSqPhi - dPhiConv ^ 2) -
      2 * KTrace * dPhiConv)

theorem admBDTLagrangian_def (ω N φ spatialR spatialGradNPhi spatialGradSqPhi
    shiftDotGradPhi : ℝ) (q qdot shiftDeriv : Matrix (Fin 3) (Fin 3) ℝ) (φdot : ℝ) :
    admBDTLagrangian ω N φ spatialR spatialGradNPhi spatialGradSqPhi shiftDotGradPhi q qdot
        shiftDeriv φdot =
      (Real.sqrt q.det / 2) *
        (N * φ * (spatialR + ((q⁻¹ * extrinsicCurvature N qdot shiftDeriv) *
            (q⁻¹ * extrinsicCurvature N qdot shiftDeriv)).trace -
          (q⁻¹ * extrinsicCurvature N qdot shiftDeriv).trace ^ 2) + 2 * spatialGradNPhi -
          (ω / (N * φ)) * (N ^ 2 * spatialGradSqPhi - (φdot - shiftDotGradPhi) ^ 2) -
          2 * (q⁻¹ * extrinsicCurvature N qdot shiftDeriv).trace * (φdot - shiftDotGradPhi)) := by
  simp only [admBDTLagrangian]
  ring

/-! ### 2. Canonical Conjugate Momenta (`Eqs. 2.2–2.5`) -/

/-- Canonical momentum `p^{ab}` conjugate to the spatial metric `q_{ab}` (`Eq. 2.2`):
`p^{ab} = (√q / 2) * (φ (K^{ab} - K q^{ab}) - (q^{ab} / N) (φ̇ - N^c ∂_c φ))`. -/
@[nolint defsWithUnderscore]
noncomputable def admMetricMomentum (N φ shiftDotGradPhi : ℝ)
    (q qdot shiftDeriv : Matrix (Fin 3) (Fin 3) ℝ) (φdot : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let qInv := q⁻¹
  let K := extrinsicCurvature N qdot shiftDeriv
  let KUp := qInv * K * qInv
  let KTrace := (qInv * K).trace
  (Real.sqrt q.det / 2) •
    (φ • (KUp - KTrace • qInv) - ((φdot - shiftDotGradPhi) / N) • qInv)

@[simp]
theorem admMetricMomentum_apply (N φ shiftDotGradPhi : ℝ)
    (q qdot shiftDeriv : Matrix (Fin 3) (Fin 3) ℝ) (φdot : ℝ) (a b : Fin 3) :
    admMetricMomentum N φ shiftDotGradPhi q qdot shiftDeriv φdot a b =
      (Real.sqrt q.det / 2) *
        (φ * ((q⁻¹ * extrinsicCurvature N qdot shiftDeriv * q⁻¹) a b -
            (q⁻¹ * extrinsicCurvature N qdot shiftDeriv).trace * q⁻¹ a b) -
          ((φdot - shiftDotGradPhi) / N) * q⁻¹ a b) := by
  simp only [admMetricMomentum]
  rfl

/-- Canonical momentum `p_φ` conjugate to the Brans-Dicke scalar `φ` (`Eq. 2.3`):
`p_φ = -√q * (K - (ω / (N φ)) (φ̇ - N^c ∂_c φ))`. -/
@[nolint defsWithUnderscore]
noncomputable def admScalarMomentum (ω N φ shiftDotGradPhi : ℝ)
    (q qdot shiftDeriv : Matrix (Fin 3) (Fin 3) ℝ) (φdot : ℝ) : ℝ :=
  -Real.sqrt q.det *
    ((q⁻¹ * extrinsicCurvature N qdot shiftDeriv).trace -
      (ω / (N * φ)) * (φdot - shiftDotGradPhi))

theorem admScalarMomentum_def (ω N φ shiftDotGradPhi : ℝ)
    (q qdot shiftDeriv : Matrix (Fin 3) (Fin 3) ℝ) (φdot : ℝ) :
    admScalarMomentum ω N φ shiftDotGradPhi q qdot shiftDeriv φdot =
      -Real.sqrt q.det *
        ((q⁻¹ * extrinsicCurvature N qdot shiftDeriv).trace -
          (ω / (N * φ)) * (φdot - shiftDotGradPhi)) := by
  rfl

private lemma trace_mul_symm_eq_sum {A B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.IsSymm) :
    (A * B).trace = ∑ a : Fin 3, ∑ b : Fin 3, A a b * B a b := by
  change (∑ a : Fin 3, (A * B) a a) = _
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hba : B b a = B a b := congr_fun (congr_fun hB a) b
  rw [hba]

private lemma trace_qInv_mul_symm_deriv {qInv K δK : Matrix (Fin 3) (Fin 3) ℝ}
    (hq : qInv.IsSymm) (hK : K.IsSymm) (hδK : δK.IsSymm) :
    ((qInv * K) * (qInv * δK)).trace + ((qInv * δK) * (qInv * K)).trace =
      2 * ∑ a : Fin 3, ∑ b : Fin 3, (qInv * K * qInv) a b * δK a b := by
  have h1 : ((qInv * K) * (qInv * δK)).trace =
      ∑ a : Fin 3, ∑ b : Fin 3, (qInv * K * qInv) a b * δK a b := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc K qInv δK,
      ← Matrix.mul_assoc qInv (K * qInv) δK, trace_mul_symm_eq_sum hδK]
    simp only [Matrix.mul_assoc]
  have h2 : ((qInv * δK) * (qInv * K)).trace = ((qInv * K) * (qInv * δK)).trace := by
    rw [← Matrix.trace_transpose ((qInv * δK) * (qInv * K)),
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      hq.eq, hK.eq, hδK.eq]
    calc
      ((K * qInv) * (δK * qInv)).trace = ((δK * qInv) * (K * qInv)).trace :=
        Matrix.trace_mul_comm _ _
      _ = (δK * (qInv * K * qInv)).trace := by simp only [Matrix.mul_assoc]
      _ = ((qInv * K * qInv) * δK).trace := Matrix.trace_mul_comm _ _
      _ = ((qInv * K) * (qInv * δK)).trace := by simp only [Matrix.mul_assoc]
  rw [h2, h1, two_mul]

/-- The directional derivative of the ADM Brans-Dicke Lagrangian (`Eq. 2.6`) with respect to a
symmetric spatial metric velocity variation `δq` equals `∑_{a,b} p^{ab} δq_{ab}` (`Eq. 2.2`). -/
theorem hasDerivAt_admBDTLagrangian_qdot {ω N φ spatialR spatialGradNPhi spatialGradSqPhi
    shiftDotGradPhi : ℝ} (hN : N ≠ 0) {q qdot shiftDeriv δq : Matrix (Fin 3) (Fin 3) ℝ}
    (hq : q.IsSymm) (hδq : δq.IsSymm) (φdot : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ admBDTLagrangian ω N φ spatialR spatialGradNPhi spatialGradSqPhi
        shiftDotGradPhi q (qdot + s • δq) shiftDeriv φdot)
      (∑ a : Fin 3, ∑ b : Fin 3,
        admMetricMomentum N φ shiftDotGradPhi q qdot shiftDeriv φdot a b * δq a b) 0 := by
  have hqInv : q⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hq.eq]
  have hK0 : (extrinsicCurvature N qdot shiftDeriv).IsSymm :=
    extrinsicCurvature_isSymm N qdot shiftDeriv
  let K0 := extrinsicCurvature N qdot shiftDeriv
  let δK := (2 * N)⁻¹ • δq
  have hδK : δK.IsSymm := by
    ext a b
    have h : δq b a = δq a b := congr_fun (congr_fun hδq a) b
    change (2 * N)⁻¹ * δq b a = (2 * N)⁻¹ * δq a b
    rw [h]
  have hKsplit : ∀ s : ℝ, extrinsicCurvature N (qdot + s • δq) shiftDeriv = K0 + s • δK := by
    intro s
    ext a b
    have h : δq b a = δq a b := congr_fun (congr_fun hδq a) b
    change (2 * N)⁻¹ * ((1 / 2 : ℝ) * (((qdot a b + s * δq a b) - shiftDeriv a b) +
      ((qdot b a + s * δq b a) - shiftDeriv b a))) =
      extrinsicCurvature N qdot shiftDeriv a b + s * ((2 * N)⁻¹ * δq a b)
    rw [extrinsicCurvature_apply, h]
    ring
  let A : ℝ := ((q⁻¹ * K0) * (q⁻¹ * K0)).trace
  let B : ℝ := 2 * ∑ a : Fin 3, ∑ b : Fin 3, (q⁻¹ * K0 * q⁻¹) a b * δK a b
  let C : ℝ := ((q⁻¹ * δK) * (q⁻¹ * δK)).trace
  let t0 : ℝ := (q⁻¹ * K0).trace
  let t1 : ℝ := (q⁻¹ * δK).trace
  have hEq : ∀ s : ℝ,
      admBDTLagrangian ω N φ spatialR spatialGradNPhi spatialGradSqPhi shiftDotGradPhi
        q (qdot + s • δq) shiftDeriv φdot =
      (Real.sqrt q.det / 2) *
        (N * φ * (spatialR + (A + B * s + C * s ^ 2 - (t0 + t1 * s) ^ 2)) +
          2 * spatialGradNPhi -
          (ω / (N * φ)) * (N ^ 2 * spatialGradSqPhi - (φdot - shiftDotGradPhi) ^ 2) -
          2 * (t0 + t1 * s) * (φdot - shiftDotGradPhi)) := by
    intro s
    simp only [admBDTLagrangian, hKsplit s]
    have hm : q⁻¹ * (K0 + s • δK) = q⁻¹ * K0 + s • (q⁻¹ * δK) := by
      rw [Matrix.mul_add, Matrix.mul_smul]
    have htr : (q⁻¹ * (K0 + s • δK)).trace = t0 + t1 * s := by
      rw [hm, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, mul_comm]
    have hsq : ((q⁻¹ * (K0 + s • δK)) * (q⁻¹ * (K0 + s • δK))).trace =
        A + B * s + C * s ^ 2 := by
      rw [hm]
      set M0 := q⁻¹ * K0
      set M1 := q⁻¹ * δK
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
        Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul]
      have hcross : (M0 * M1).trace + (M1 * M0).trace = B :=
        trace_qInv_mul_symm_deriv hqInv hK0 hδK
      have hA : (M0 * M0).trace = A := rfl
      have hC : (M1 * M1).trace = C := rfl
      rw [hA, hC, ← hcross]
      ring
    rw [htr, hsq]
  have hPoly : HasDerivAt
      (fun s : ℝ ↦ (Real.sqrt q.det / 2) *
        (N * φ * (spatialR + (A + B * s + C * s ^ 2 - (t0 + t1 * s) ^ 2)) +
          2 * spatialGradNPhi -
          (ω / (N * φ)) * (N ^ 2 * spatialGradSqPhi - (φdot - shiftDotGradPhi) ^ 2) -
          2 * (t0 + t1 * s) * (φdot - shiftDotGradPhi)))
      ((Real.sqrt q.det / 2) * (N * φ * (B - 2 * t0 * t1) -
        2 * t1 * (φdot - shiftDotGradPhi))) 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ A + B * s + C * s ^ 2) B 0 := by
      have ha := (hasDerivAt_const 0 A).fun_add ((hasDerivAt_id 0).const_mul B)
      have hb := ha.fun_add ((hasDerivAt_pow 2 0).const_mul C)
      simpa using hb
    have hlin : HasDerivAt (fun s : ℝ ↦ t0 + t1 * s) t1 0 := by
      simpa using (hasDerivAt_const 0 t0).fun_add ((hasDerivAt_id 0).const_mul t1)
    have h2 : HasDerivAt (fun s : ℝ ↦ (t0 + t1 * s) ^ 2) (2 * t0 * t1) 0 := by
      have hp := hlin.mul hlin
      refine hp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ sq (t0 + t1 * s))
        |>.congr_deriv ?_
      ring
    have h4 := (((h1.fun_sub h2).const_add spatialR).const_mul (N * φ)).add_const
      (2 * spatialGradNPhi -
        (ω / (N * φ)) * (N ^ 2 * spatialGradSqPhi - (φdot - shiftDotGradPhi) ^ 2))
    have h5 := (hlin.const_mul 2).mul_const (φdot - shiftDotGradPhi)
    simpa only [sub_eq_add_neg, add_assoc] using (h4.fun_sub h5).const_mul (Real.sqrt q.det / 2)
  refine hPoly.congr_of_eventuallyEq (Filter.Eventually.of_forall hEq) |>.congr_deriv ?_
  have ht1 : t1 = (2 * N)⁻¹ * ∑ a : Fin 3, ∑ b : Fin 3, q⁻¹ a b * δq a b := by
    rw [show t1 = (q⁻¹ * δK).trace from rfl, trace_mul_symm_eq_sum hδK]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    change q⁻¹ a b * ((2 * N)⁻¹ * δq a b) = (2 * N)⁻¹ * (q⁻¹ a b * δq a b)
    ring
  have hB : B = (2 * N)⁻¹ * 2 *
      ∑ a : Fin 3, ∑ b : Fin 3, (q⁻¹ * K0 * q⁻¹) a b * δq a b := by
    simp only [B]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    change 2 * ((q⁻¹ * K0 * q⁻¹) a b * ((2 * N)⁻¹ * δq a b)) =
      (2 * N)⁻¹ * 2 * ((q⁻¹ * K0 * q⁻¹) a b * δq a b)
    ring
  rw [ht1, hB]
  simp only [admMetricMomentum_apply, K0]
  have hsum : (∑ a : Fin 3, ∑ b : Fin 3,
      (Real.sqrt q.det / 2) * (φ * ((q⁻¹ * extrinsicCurvature N qdot shiftDeriv * q⁻¹) a b -
        (q⁻¹ * extrinsicCurvature N qdot shiftDeriv).trace * q⁻¹ a b) -
        (φdot - shiftDotGradPhi) / N * q⁻¹ a b) * δq a b) =
      (Real.sqrt q.det / 2) *
        (φ * (∑ a : Fin 3, ∑ b : Fin 3,
            (q⁻¹ * extrinsicCurvature N qdot shiftDeriv * q⁻¹) a b * δq a b) -
          φ * (q⁻¹ * extrinsicCurvature N qdot shiftDeriv).trace *
            (∑ a : Fin 3, ∑ b : Fin 3, q⁻¹ a b * δq a b) -
          ((φdot - shiftDotGradPhi) / N) *
            (∑ a : Fin 3, ∑ b : Fin 3, q⁻¹ a b * δq a b)) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  rw [hsum]
  field_simp [hN]
  ring

/-- The derivative of `admBDTLagrangian` with respect to `φdot` equals `admScalarMomentum`
(`Eq. 2.3`). -/
theorem hasDerivAt_admBDTLagrangian_phiDot (ω N φ spatialR spatialGradNPhi spatialGradSqPhi
    shiftDotGradPhi : ℝ) (q qdot shiftDeriv : Matrix (Fin 3) (Fin 3) ℝ) (φdot : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ admBDTLagrangian ω N φ spatialR spatialGradNPhi spatialGradSqPhi
        shiftDotGradPhi q qdot shiftDeriv u)
      (admScalarMomentum ω N φ shiftDotGradPhi q qdot shiftDeriv φdot) φdot := by
  let KTrace := (q⁻¹ * extrinsicCurvature N qdot shiftDeriv).trace
  let C₀ := N * φ * (spatialR + ((q⁻¹ * extrinsicCurvature N qdot shiftDeriv) *
    (q⁻¹ * extrinsicCurvature N qdot shiftDeriv)).trace - KTrace ^ 2) + 2 * spatialGradNPhi
  have hlin : HasDerivAt (fun u : ℝ ↦ u - shiftDotGradPhi) 1 φdot := by
    simpa using (hasDerivAt_id φdot).sub_const shiftDotGradPhi
  have hsq : HasDerivAt (fun u : ℝ ↦ (u - shiftDotGradPhi) ^ 2)
      (2 * (φdot - shiftDotGradPhi)) φdot := by
    have hp := hlin.mul hlin
    refine hp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ sq (u - shiftDotGradPhi))
      |>.congr_deriv ?_
    ring
  have h1 : HasDerivAt
      (fun u : ℝ ↦ (ω / (N * φ)) * (N ^ 2 * spatialGradSqPhi - (u - shiftDotGradPhi) ^ 2))
      ((ω / (N * φ)) * (-(2 * (φdot - shiftDotGradPhi)))) φdot := by
    simpa using ((hasDerivAt_const φdot (N ^ 2 * spatialGradSqPhi)).fun_sub hsq).const_mul
      (ω / (N * φ))
  have h2 : HasDerivAt (fun u : ℝ ↦ 2 * KTrace * (u - shiftDotGradPhi))
      (2 * KTrace) φdot := by
    simpa using hlin.const_mul (2 * KTrace)
  have h3 := (((hasDerivAt_const φdot C₀).fun_sub h1).fun_sub h2).const_mul (Real.sqrt q.det / 2)
  refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_) |>.congr_deriv ?_
  · simp only [admBDTLagrangian, C₀, KTrace]
    ring
  · simp only [admScalarMomentum_def, KTrace]
    ring

/-- The ADM Brans-Dicke Lagrangian does not depend on the time derivative `Ndot` of the lapse, so
its conjugate momentum vanishes identically (`Eq. 2.4`). -/
theorem hasDerivAt_admBDTLagrangian_lapseDot (ω N φ spatialR spatialGradNPhi spatialGradSqPhi
    shiftDotGradPhi : ℝ) (q qdot shiftDeriv : Matrix (Fin 3) (Fin 3) ℝ) (φdot Ndot : ℝ) :
    HasDerivAt
      (fun _ : ℝ ↦ admBDTLagrangian ω N φ spatialR spatialGradNPhi spatialGradSqPhi
        shiftDotGradPhi q qdot shiftDeriv φdot) 0 Ndot :=
  hasDerivAt_const Ndot _

/-- The ADM Brans-Dicke Lagrangian does not depend on the time derivative `Nvecdot` of the shift,
so its conjugate momentum vanishes identically (`Eq. 2.5`). -/
theorem hasDerivAt_admBDTLagrangian_shiftDot (ω N φ spatialR spatialGradNPhi spatialGradSqPhi
    shiftDotGradPhi : ℝ) (q qdot shiftDeriv : Matrix (Fin 3) (Fin 3) ℝ) (φdot : ℝ)
    (Nvecdot : Fin 3 → ℝ) :
    HasFDerivAt
      (fun _ : Fin 3 → ℝ ↦ admBDTLagrangian ω N φ spatialR spatialGradNPhi spatialGradSqPhi
        shiftDotGradPhi q qdot shiftDeriv φdot)
      (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) Nvecdot :=
  hasFDerivAt_const _ Nvecdot

/-! ### 3. Legendre Transform and ADM Hamiltonian (`Eqs. 2.7–2.8`) -/

/-- Trace of the metric momentum: `p = q_{ab} p^{ab} = tr(q * p)`. -/
@[nolint defsWithUnderscore]
def admMomentumTrace (q p : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (q * p).trace

/-- Momentum contraction `p_{ab} p^{ab} = tr(q * p * q * p)`. -/
@[nolint defsWithUnderscore]
def admMomentumSq (q p : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (q * p * q * p).trace

/-- The ADM Brans-Dicke scalar Hamiltonian constraint density (`Eq. 2.8`), multiplying the lapse
`N`: `(2 / (√q φ)) * (p_{ab} p^{ab} - p² / 2 + (p - p_φ φ)² / (2 (3 + 2ω))) +
(√q / 2) * (-φ R + (ω / φ) (D_a φ)(D^a φ) + 2 D_a D^a φ)`. -/
@[nolint defsWithUnderscore]
noncomputable def admBDTScalarConstraint (ω φ spatialR spatialGradSqPhi spatialLapPhi : ℝ)
    (q p : Matrix (Fin 3) (Fin 3) ℝ) (pPhi : ℝ) : ℝ :=
  let sqrtq := Real.sqrt q.det
  let pTr := admMomentumTrace q p
  let p2 := admMomentumSq q p
  (2 / (sqrtq * φ)) * (p2 - pTr ^ 2 / 2 + (pTr - pPhi * φ) ^ 2 / (2 * (3 + 2 * ω))) +
    (sqrtq / 2) * (-φ * spatialR + (ω / φ) * spatialGradSqPhi + 2 * spatialLapPhi)

theorem admBDTScalarConstraint_def (ω φ spatialR spatialGradSqPhi spatialLapPhi : ℝ)
    (q p : Matrix (Fin 3) (Fin 3) ℝ) (pPhi : ℝ) :
    admBDTScalarConstraint ω φ spatialR spatialGradSqPhi spatialLapPhi q p pPhi =
      (2 / (Real.sqrt q.det * φ)) *
          (admMomentumSq q p - admMomentumTrace q p ^ 2 / 2 +
            (admMomentumTrace q p - pPhi * φ) ^ 2 / (2 * (3 + 2 * ω))) +
        (Real.sqrt q.det / 2) *
          (-φ * spatialR + (ω / φ) * spatialGradSqPhi + 2 * spatialLapPhi) := by
  rfl

/-- Algebraic velocity-momentum relation
`p - p_φ φ = -(√q (3 + 2ω) / (2 N)) (φ̇ - N^c ∂_c φ)`. -/
theorem admMomentumTrace_sub_scalarMomentum_mul {ω N φ shiftDotGradPhi : ℝ}
    {q : Matrix (Fin 3) (Fin 3) ℝ}
    (hN : N ≠ 0) (hφ : φ ≠ 0) (hq : IsUnit q.det) (qdot shiftDeriv : Matrix (Fin 3) (Fin 3) ℝ)
    (φdot : ℝ) :
    let p := admMetricMomentum N φ shiftDotGradPhi q qdot shiftDeriv φdot
    let pPhi := admScalarMomentum ω N φ shiftDotGradPhi q qdot shiftDeriv φdot
    admMomentumTrace q p - pPhi * φ =
      -(Real.sqrt q.det * (3 + 2 * ω) / (2 * N)) * (φdot - shiftDotGradPhi) := by
  intro p pPhi
  have hqq : q * q⁻¹ = 1 := Matrix.mul_nonsing_inv q hq
  have htr1 : (q * (q⁻¹ * extrinsicCurvature N qdot shiftDeriv * q⁻¹)).trace =
      (q⁻¹ * extrinsicCurvature N qdot shiftDeriv).trace := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hqq, Matrix.one_mul, Matrix.trace_mul_comm]
  have htr2 : (q * q⁻¹).trace = 3 := by
    rw [hqq, Matrix.trace_one, Fintype.card_fin]
    norm_num
  have hpTr : admMomentumTrace q p =
      -Real.sqrt q.det * φ * (q⁻¹ * extrinsicCurvature N qdot shiftDeriv).trace -
        (3 * Real.sqrt q.det / (2 * N)) * (φdot - shiftDotGradPhi) := by
    simp only [admMomentumTrace, p, admMetricMomentum, Matrix.mul_smul, Matrix.mul_sub,
      Matrix.trace_smul, Matrix.trace_sub, htr1, htr2, smul_eq_mul]
    ring
  rw [hpTr]
  simp only [pPhi, admScalarMomentum_def]
  field_simp [hN, hφ]
  ring

/-- The rescaled extrinsic curvature
`\tilde{K}^{ab} = φ K^{ab} + (q^{ab} / (2 N)) (φ̇ - N^c ∂_c φ)` (`Eq. 2.12`) in lowered-index
matrix form `\tilde{K}_{ab}`. -/
@[nolint defsWithUnderscore]
noncomputable def rescaledExtrinsicCurvature (N φ shiftDotGradPhi : ℝ)
    (q qdot shiftDeriv : Matrix (Fin 3) (Fin 3) ℝ) (φdot : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  φ • extrinsicCurvature N qdot shiftDeriv + ((φdot - shiftDotGradPhi) / (2 * N)) • q

theorem admMetricMomentum_eq_rescaledExtrinsic {N φ shiftDotGradPhi : ℝ}
    {q : Matrix (Fin 3) (Fin 3) ℝ}
    (hq : IsUnit q.det) (qdot shiftDeriv : Matrix (Fin 3) (Fin 3) ℝ) (φdot : ℝ) :
    let Ktilde := rescaledExtrinsicCurvature N φ shiftDotGradPhi q qdot shiftDeriv φdot
    admMetricMomentum N φ shiftDotGradPhi q qdot shiftDeriv φdot =
      (Real.sqrt q.det / 2) •
        (q⁻¹ * Ktilde * q⁻¹ - (q⁻¹ * Ktilde).trace • q⁻¹) := by
  intro Ktilde
  have hqInvq : q⁻¹ * q = 1 := Matrix.nonsing_inv_mul q hq
  have htrOne : (1 : Matrix (Fin 3) (Fin 3) ℝ).trace = 3 := by
    rw [Matrix.trace_one, Fintype.card_fin]
    norm_num
  simp only [admMetricMomentum, Ktilde, rescaledExtrinsicCurvature, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, hqInvq,
    Matrix.one_mul, htrOne]
  ext a b
  change (Real.sqrt q.det / 2) * (φ * ((q⁻¹ * extrinsicCurvature N qdot shiftDeriv * q⁻¹) a b -
      (q⁻¹ * extrinsicCurvature N qdot shiftDeriv).trace * q⁻¹ a b) -
      (φdot - shiftDotGradPhi) / N * q⁻¹ a b) =
    (Real.sqrt q.det / 2) * ((φ * (q⁻¹ * extrinsicCurvature N qdot shiftDeriv * q⁻¹) a b +
      (φdot - shiftDotGradPhi) / (2 * N) * q⁻¹ a b) -
      (φ * (q⁻¹ * extrinsicCurvature N qdot shiftDeriv).trace +
        (φdot - shiftDotGradPhi) / (2 * N) * 3) * q⁻¹ a b)
  ring

/-- **Exact ADM Legendre transform identity (`Eq. 2.7` → `Eq. 2.8`)**:
with `dPhiConv = φ̇ - N^c ∂_c φ`, the kinetic Legendre transform
`2 N tr(p K) + dPhiConv * p_φ - L_kin` equals the kinetic part of `N * ℋ_ADM`. -/
theorem admLegendreKinetic_eq {ω N φ shiftDotGradPhi : ℝ} {q : Matrix (Fin 3) (Fin 3) ℝ}
    (hN : N ≠ 0) (hφ : φ ≠ 0) (hβ : 3 + 2 * ω ≠ 0) (hq : IsUnit q.det) (hqPos : 0 < q.det)
    (qdot shiftDeriv : Matrix (Fin 3) (Fin 3) ℝ) (φdot : ℝ) :
    let K := extrinsicCurvature N qdot shiftDeriv
    let p := admMetricMomentum N φ shiftDotGradPhi q qdot shiftDeriv φdot
    let pPhi := admScalarMomentum ω N φ shiftDotGradPhi q qdot shiftDeriv φdot
    let dPhiConv := φdot - shiftDotGradPhi
    let Lkin := (Real.sqrt q.det / 2) *
      (N * φ * ((q⁻¹ * K * (q⁻¹ * K)).trace - (q⁻¹ * K).trace ^ 2) +
        (ω / (N * φ)) * dPhiConv ^ 2 - 2 * (q⁻¹ * K).trace * dPhiConv)
    2 * N * (p * K).trace + dPhiConv * pPhi - Lkin =
      (2 * N / (Real.sqrt q.det * φ)) *
        (admMomentumSq q p - admMomentumTrace q p ^ 2 / 2 +
          (admMomentumTrace q p - pPhi * φ) ^ 2 / (2 * (3 + 2 * ω))) := by
  intro K p pPhi dPhiConv Lkin
  have hsqrt : Real.sqrt q.det ≠ 0 := (Real.sqrt_pos.mpr hqPos).ne'
  have hqq : q * q⁻¹ = 1 := Matrix.mul_nonsing_inv q hq
  have hqInvq : q⁻¹ * q = 1 := Matrix.nonsing_inv_mul q hq
  have htrOne : (1 : Matrix (Fin 3) (Fin 3) ℝ).trace = 3 := by
    rw [Matrix.trace_one, Fintype.card_fin]
    norm_num
  have htr1 : (q * (q⁻¹ * K * q⁻¹)).trace = (q⁻¹ * K).trace := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hqq, Matrix.one_mul, Matrix.trace_mul_comm]
  have htrq : (q * q⁻¹).trace = 3 := by
    rw [hqq, htrOne]
  have hpK : (p * K).trace = (Real.sqrt q.det / 2) *
      (φ * ((q⁻¹ * K * (q⁻¹ * K)).trace - (q⁻¹ * K).trace ^ 2) -
        (dPhiConv / N) * (q⁻¹ * K).trace) := by
    have hpDef : p = (Real.sqrt q.det / 2) •
        (φ • (q⁻¹ * K * q⁻¹ - (q⁻¹ * K).trace • q⁻¹) - (dPhiConv / N) • q⁻¹) := rfl
    rw [hpDef, Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul,
      Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_sub,
      Matrix.trace_smul, Matrix.smul_mul, Matrix.trace_smul]
    have htr_sq : (q⁻¹ * K * q⁻¹ * K).trace = (q⁻¹ * K * (q⁻¹ * K)).trace := by
      simp [Matrix.mul_assoc]
    have htr_comm : (q⁻¹ * K).trace = (K * q⁻¹).trace := Matrix.trace_mul_comm q⁻¹ K
    rw [htr_sq, Matrix.trace_mul_comm q⁻¹ K, ← htr_comm]
    simp only [smul_eq_mul]
    ring
  have hpSq : admMomentumSq q p = (q.det / 4) *
      (φ ^ 2 * ((q⁻¹ * K * (q⁻¹ * K)).trace + (q⁻¹ * K).trace ^ 2) +
        (4 * φ * (dPhiConv / N)) * (q⁻¹ * K).trace + 3 * (dPhiConv / N) ^ 2) := by
    have hKtilde := admMetricMomentum_eq_rescaledExtrinsic (N := N) (φ := φ)
      (shiftDotGradPhi := shiftDotGradPhi) hq qdot shiftDeriv φdot
    set Kt := rescaledExtrinsicCurvature N φ shiftDotGradPhi q qdot shiftDeriv φdot
    have hp_eq : p = (Real.sqrt q.det / 2) • (q⁻¹ * Kt * q⁻¹ - (q⁻¹ * Kt).trace • q⁻¹) := hKtilde
    have hq_mul_p : q * p =
        (Real.sqrt q.det / 2) • (Kt * q⁻¹ - (q⁻¹ * Kt).trace • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
      rw [hp_eq, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, hqq, Matrix.one_mul]
    have hqp_sq : (q * p * q * p).trace = (Real.sqrt q.det / 2) ^ 2 *
        ((q⁻¹ * Kt * (q⁻¹ * Kt)).trace + (q⁻¹ * Kt).trace ^ 2) := by
      rw [show q * p * q * p = (q * p) * (q * p) by simp [Matrix.mul_assoc], hq_mul_p,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
      have hsq_exp : ((Kt * q⁻¹ - (q⁻¹ * Kt).trace • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *
          (Kt * q⁻¹ - (q⁻¹ * Kt).trace • (1 : Matrix (Fin 3) (Fin 3) ℝ))).trace =
          (Kt * q⁻¹ * (Kt * q⁻¹)).trace - 2 * (q⁻¹ * Kt).trace * (Kt * q⁻¹).trace +
            (q⁻¹ * Kt).trace ^ 2 * (1 : Matrix (Fin 3) (Fin 3) ℝ).trace := by
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
          Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
        ring
      have htr1' : (Kt * q⁻¹).trace = (q⁻¹ * Kt).trace := Matrix.trace_mul_comm Kt q⁻¹
      have htr2' : (Kt * q⁻¹ * (Kt * q⁻¹)).trace = (q⁻¹ * Kt * (q⁻¹ * Kt)).trace := by
        calc
          (Kt * q⁻¹ * (Kt * q⁻¹)).trace = (Kt * (q⁻¹ * Kt * q⁻¹)).trace := by
            simp only [Matrix.mul_assoc]
          _ = ((q⁻¹ * Kt * q⁻¹) * Kt).trace := Matrix.trace_mul_comm Kt _
          _ = (q⁻¹ * Kt * (q⁻¹ * Kt)).trace := by simp only [Matrix.mul_assoc]
      rw [hsq_exp, htr1', htr2', htrOne]
      ring
    rw [show admMomentumSq q p = (q * p * q * p).trace from rfl, hqp_sq]
    have hKt1 : (q⁻¹ * Kt).trace = φ * (q⁻¹ * K).trace + 3 * (dPhiConv / (2 * N)) := by
      simp only [Kt, rescaledExtrinsicCurvature, Matrix.mul_add, Matrix.mul_smul,
        Matrix.trace_add, Matrix.trace_smul, hqInvq, htrOne, smul_eq_mul]
      ring
    have hKt2 : (q⁻¹ * Kt * (q⁻¹ * Kt)).trace =
        φ ^ 2 * (q⁻¹ * K * (q⁻¹ * K)).trace + 2 * φ * (dPhiConv / (2 * N)) * (q⁻¹ * K).trace +
          3 * (dPhiConv / (2 * N)) ^ 2 := by
      have hmul : q⁻¹ * Kt =
          φ • (q⁻¹ * K) + (dPhiConv / (2 * N)) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
        simp only [Kt, rescaledExtrinsicCurvature, Matrix.mul_add, Matrix.mul_smul, hqInvq]
        rfl
      rw [hmul]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul,
        htrOne, smul_eq_mul]
      ring
    have hsq_det : (Real.sqrt q.det / 2) ^ 2 = q.det / 4 := by
      rw [div_pow, Real.sq_sqrt hqPos.le]
      norm_num
    rw [hKt1, hKt2, hsq_det]
    ring
  have hpTr : admMomentumTrace q p =
      -Real.sqrt q.det * φ * (q⁻¹ * K).trace - (3 * Real.sqrt q.det / (2 * N)) * dPhiConv := by
    simp only [admMomentumTrace, p, admMetricMomentum, Matrix.mul_smul, Matrix.mul_sub,
      Matrix.trace_smul, Matrix.trace_sub, htrq, smul_eq_mul]
    rw [htr1]
    ring
  have hDiff := admMomentumTrace_sub_scalarMomentum_mul (ω := ω)
    (shiftDotGradPhi := shiftDotGradPhi) hN hφ hq qdot shiftDeriv φdot
  change admMomentumTrace q p - pPhi * φ =
    -(Real.sqrt q.det * (3 + 2 * ω) / (2 * N)) * dPhiConv at hDiff
  have hpPhi : pPhi = -Real.sqrt q.det * ((q⁻¹ * K).trace - (ω / (N * φ)) * dPhiConv) := rfl
  have hLkin : Lkin = (Real.sqrt q.det / 2) *
      (N * φ * ((q⁻¹ * K * (q⁻¹ * K)).trace - (q⁻¹ * K).trace ^ 2) +
        (ω / (N * φ)) * dPhiConv ^ 2 - 2 * (q⁻¹ * K).trace * dPhiConv) := rfl
  have hqdet_sq : Real.sqrt q.det ^ 2 = q.det := Real.sq_sqrt hqPos.le
  have hDiffSq :
      (admMomentumTrace q p - pPhi * φ) ^ 2 / (2 * (3 + 2 * ω)) =
        q.det * (3 + 2 * ω) * dPhiConv ^ 2 / (8 * N ^ 2) := by
    rw [hDiff]
    field_simp [hN, hβ]
    rw [hqdet_sq]
    ring
  rw [hLkin, hpK, hpSq, hDiffSq, hpTr, hpPhi]
  field_simp [hN, hφ, hsqrt]
  rw [hqdet_sq]
  ring

/-! ### 4. Ashtekar-Barbero Densitized Triad Reduction (`Eqs. 2.9–2.13`) -/

private lemma sum_leviCivita3_first_contract (k l m n : Fin 3) :
    ∑ j : Fin 3, Matrix.leviCivita3 j k l * Matrix.leviCivita3 j m n =
      (if k = m then (1 : ℝ) else 0) * (if l = n then 1 else 0) -
        (if k = n then 1 else 0) * (if l = m then 1 else 0) := by
  have hL : ∀ j : Fin 3,
      Matrix.leviCivita3 j k l * Matrix.leviCivita3 j m n =
        Matrix.leviCivita3 k l j * Matrix.leviCivita3 m n j := fun j ↦ by
    rw [← Matrix.leviCivita3_cyclic j k l, ← Matrix.leviCivita3_cyclic j m n]
  simp_rw [hL]
  exact Matrix.sum_leviCivita3_mul_leviCivita3 k l m n

private lemma sum7_pull_j (f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3, ∑ n : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
      f j k l m n a b) =
    ∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3, ∑ n : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ j : Fin 3,
      f j k l m n a b := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  exact Finset.sum_comm

private lemma sum_ite_delta1 (g : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    (∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3, ∑ n : Fin 3,
      (if k = m then (1 : ℝ) else 0) * (if l = n then 1 else 0) * g k l m n) =
    ∑ k : Fin 3, ∑ l : Fin 3, g k l k l := by
  classical
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  have hin : ∀ m : Fin 3,
      (∑ n : Fin 3, (if k = m then (1 : ℝ) else 0) * (if l = n then 1 else 0) * g k l m n) =
      (if k = m then (1 : ℝ) else 0) * g k l m l := by
    intro m
    calc
      (∑ n : Fin 3, (if k = m then (1 : ℝ) else 0) * (if l = n then 1 else 0) * g k l m n)
          = ∑ n : Fin 3, (if l = n then (if k = m then (1 : ℝ) else 0) * g k l m n else 0) := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            split_ifs <;> simp
      _ = (if k = m then (1 : ℝ) else 0) * g k l m l := by
            simp [Finset.sum_ite_eq, Finset.mem_univ]
  simp_rw [hin]
  calc
    (∑ m : Fin 3, (if k = m then (1 : ℝ) else 0) * g k l m l)
        = ∑ m : Fin 3, (if k = m then g k l m l else 0) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          split_ifs <;> simp
    _ = g k l k l := by simp [Finset.sum_ite_eq, Finset.mem_univ]

private lemma sum_ite_delta2 (g : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    (∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3, ∑ n : Fin 3,
      (if k = n then (1 : ℝ) else 0) * (if l = m then 1 else 0) * g k l m n) =
    ∑ k : Fin 3, ∑ l : Fin 3, g k l l k := by
  classical
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  have hin : ∀ m : Fin 3,
      (∑ n : Fin 3, (if k = n then (1 : ℝ) else 0) * (if l = m then 1 else 0) * g k l m n) =
      (if l = m then (1 : ℝ) else 0) * g k l m k := by
    intro m
    calc
      (∑ n : Fin 3, (if k = n then (1 : ℝ) else 0) * (if l = m then 1 else 0) * g k l m n)
          = ∑ n : Fin 3, (if k = n then (if l = m then (1 : ℝ) else 0) * g k l m n else 0) := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            split_ifs <;> simp
      _ = (if l = m then (1 : ℝ) else 0) * g k l m k := by
            simp [Finset.sum_ite_eq, Finset.mem_univ]
  simp_rw [hin]
  calc
    (∑ m : Fin 3, (if l = m then (1 : ℝ) else 0) * g k l m k)
        = ∑ m : Fin 3, (if l = m then g k l m k else 0) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          split_ifs <;> simp
    _ = g k l l k := by simp [Finset.sum_ite_eq, Finset.mem_univ]

/-- General algebraic contraction identity (`Eq. 3.7` in general):
`∑_{j,k,l,m,n} ε_{jkl} ε_{jmn} E^a_k E^b_l \tilde{K}^m_a \tilde{K}^n_b =
  (∑_{a,m} E^a_m \tilde{K}^m_a)² - ∑_{a,b,m,n} E^a_m E^b_n \tilde{K}^m_b \tilde{K}^n_a`. -/
theorem sum_leviCivita3_triad_extCurv (E Ktilde : Fin 3 → Fin 3 → ℝ) :
    (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3, ∑ n : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
      Matrix.leviCivita3 j k l * Matrix.leviCivita3 j m n *
        E a k * E b l * Ktilde m a * Ktilde n b) =
      (∑ a : Fin 3, ∑ m : Fin 3, E a m * Ktilde m a) ^ 2 -
        ∑ a : Fin 3, ∑ b : Fin 3, ∑ m : Fin 3, ∑ n : Fin 3,
          E a m * E b n * Ktilde m b * Ktilde n a := by
  have h1 :
      (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3, ∑ n : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
        Matrix.leviCivita3 j k l * Matrix.leviCivita3 j m n *
          E a k * E b l * Ktilde m a * Ktilde n b) =
      ∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3, ∑ n : Fin 3,
        (∑ j : Fin 3, Matrix.leviCivita3 j k l * Matrix.leviCivita3 j m n) *
          (∑ a : Fin 3, ∑ b : Fin 3, E a k * E b l * Ktilde m a * Ktilde n b) := by
    rw [sum7_pull_j]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [h1]
  simp_rw [sum_leviCivita3_first_contract, sub_mul, Finset.sum_sub_distrib]
  rw [sum_ite_delta1
      (fun k l m n ↦ ∑ a : Fin 3, ∑ b : Fin 3, E a k * E b l * Ktilde m a * Ktilde n b),
    sum_ite_delta2
      (fun k l m n ↦ ∑ a : Fin 3, ∑ b : Fin 3, E a k * E b l * Ktilde m a * Ktilde n b)]
  congr 1
  · rw [sq]
    simp only [Finset.sum_mul, Finset.mul_sum]
    calc
      (∑ k : Fin 3, ∑ l : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
          E a k * E b l * Ktilde k a * Ktilde l b)
          = ∑ k : Fin 3, ∑ a : Fin 3, ∑ l : Fin 3, ∑ b : Fin 3,
              (E b l * Ktilde l b) * (E a k * Ktilde k a) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun l _ ↦
              Finset.sum_congr rfl fun b _ ↦ ?_
            ring
      _ = ∑ a : Fin 3, ∑ k : Fin 3, ∑ b : Fin 3, ∑ l : Fin 3,
            (E b l * Ktilde l b) * (E a k * Ktilde k a) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun k _ ↦
              Finset.sum_comm
  · calc
      (∑ k : Fin 3, ∑ l : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
          E a k * E b l * Ktilde l a * Ktilde k b)
          = ∑ k : Fin 3, ∑ a : Fin 3, ∑ l : Fin 3, ∑ b : Fin 3,
              E a k * E b l * Ktilde k b * Ktilde l a := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun l _ ↦
              Finset.sum_congr rfl fun b _ ↦ ?_
            ring
      _ = ∑ a : Fin 3, ∑ k : Fin 3, ∑ b : Fin 3, ∑ l : Fin 3,
            E a k * E b l * Ktilde k b * Ktilde l a := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun k _ ↦
              Finset.sum_comm
      _ = ∑ a : Fin 3, ∑ b : Fin 3, ∑ m : Fin 3, ∑ n : Fin 3,
            E a m * E b n * Ktilde m b * Ktilde n a := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            exact Finset.sum_comm

/-- The Ashtekar-Barbero scalar constraint density for Brans-Dicke theory (`Eq. 2.11`):
`(φ / (2 √q)) * ∑ (F^j_{ab} - (γ² + 1/φ²) ε_{jmn} \tilde{K}^m_a \tilde{K}^n_b) ε_{jkl} E^a_k E^b_l +
 (1 / (3 + 2ω)) * ((\tilde{K}^i_a E^a_i)² / (φ √q) + 2 (\tilde{K}^i_a E^a_i) p_φ / √q +
   p_φ² φ / √q) + (ω / (2φ)) √q gradSqPhi + √q lapPhi`. -/
@[nolint defsWithUnderscore]
noncomputable def ashtekarBDTScalarConstraint (ω γ φ sqrtq pPhi gradSqPhi lapPhi : ℝ)
    (F : Fin 3 → Fin 3 → Fin 3 → ℝ) (E Ktilde : Fin 3 → Fin 3 → ℝ) : ℝ :=
  let KE := ∑ i : Fin 3, ∑ a : Fin 3, Ktilde i a * E a i
  (φ / (2 * sqrtq)) *
      (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
        (F j a b - (γ ^ 2 + 1 / φ ^ 2) *
          ∑ m : Fin 3, ∑ n : Fin 3, Matrix.leviCivita3 j m n * Ktilde m a * Ktilde n b) *
          Matrix.leviCivita3 j k l * E a k * E b l) +
    (1 / (3 + 2 * ω)) *
      (KE ^ 2 / (φ * sqrtq) + 2 * KE * pPhi / sqrtq + pPhi ^ 2 * φ / sqrtq) +
    (ω / (2 * φ)) * sqrtq * gradSqPhi + sqrtq * lapPhi

theorem ashtekarBDTScalarConstraint_def (ω γ φ sqrtq pPhi gradSqPhi lapPhi : ℝ)
    (F : Fin 3 → Fin 3 → Fin 3 → ℝ) (E Ktilde : Fin 3 → Fin 3 → ℝ) :
    ashtekarBDTScalarConstraint ω γ φ sqrtq pPhi gradSqPhi lapPhi F E Ktilde =
      (φ / (2 * sqrtq)) *
          (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
            (F j a b - (γ ^ 2 + 1 / φ ^ 2) *
              ∑ m : Fin 3, ∑ n : Fin 3, Matrix.leviCivita3 j m n * Ktilde m a * Ktilde n b) *
              Matrix.leviCivita3 j k l * E a k * E b l) +
        (1 / (3 + 2 * ω)) *
          ((∑ i : Fin 3, ∑ a : Fin 3, Ktilde i a * E a i) ^ 2 / (φ * sqrtq) +
            2 * (∑ i : Fin 3, ∑ a : Fin 3, Ktilde i a * E a i) * pPhi / sqrtq +
            pPhi ^ 2 * φ / sqrtq) +
        (ω / (2 * φ)) * sqrtq * gradSqPhi + sqrtq * lapPhi := by
  unfold ashtekarBDTScalarConstraint
  rfl

/-- **Equivalence of the Ashtekar and ADM scalar constraints**:
Given a triad `e` with `q⁻¹ = e * eᵀ`, `E^a_i = √q e^a_i`, symmetric `\tilde{K}_{ab}`,
`\tilde{K}^m_a = ∑_c e^c_m \tilde{K}_{ac}`, and curvature `F^j_{ab}` satisfying the Gauss-Codazzi
spin-connection identity relating `F^j_{ab} - γ² ε^j_{mn} \tilde{K}^m_a \tilde{K}^n_b` to `ℛ`,
the Ashtekar scalar constraint (`Eq. 2.11`) equals the ADM scalar constraint (`Eq. 2.8`). -/
theorem ashtekarBDTScalarConstraint_eq_adm {ω γ φ spatialR gradSqPhi lapPhi N φdot
    shiftDotGradPhi : ℝ} {q qdot shiftDeriv e : Matrix (Fin 3) (Fin 3) ℝ}
    (hφ : φ ≠ 0) (hq : IsUnit q.det) (hqPos : 0 < q.det)
    (he : q⁻¹ = e * eᵀ)
    (F : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hF : (φ / (2 * Real.sqrt q.det)) *
        (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
          (F j a b - γ ^ 2 * ∑ m : Fin 3, ∑ n : Fin 3,
            Matrix.leviCivita3 j m n * ((∑ c : Fin 3, e c m *
              (rescaledExtrinsicCurvature N φ shiftDotGradPhi q qdot shiftDeriv φdot a c)) *
              (∑ d : Fin 3, e d n *
              (rescaledExtrinsicCurvature N φ shiftDotGradPhi q qdot shiftDeriv φdot b d)))) *
            Matrix.leviCivita3 j k l * (Real.sqrt q.det * e a k) * (Real.sqrt q.det * e b l)) =
        -(Real.sqrt q.det / 2) * φ * spatialR) :
    let E : Fin 3 → Fin 3 → ℝ := fun a i ↦ Real.sqrt q.det * e a i
    let KtildeMat := rescaledExtrinsicCurvature N φ shiftDotGradPhi q qdot shiftDeriv φdot
    let KtildeTriad : Fin 3 → Fin 3 → ℝ := fun i a ↦ ∑ c : Fin 3, e c i * KtildeMat a c
    let p := admMetricMomentum N φ shiftDotGradPhi q qdot shiftDeriv φdot
    let pPhi := admScalarMomentum ω N φ shiftDotGradPhi q qdot shiftDeriv φdot
    ashtekarBDTScalarConstraint ω γ φ (Real.sqrt q.det) pPhi gradSqPhi lapPhi F E KtildeTriad =
      admBDTScalarConstraint ω φ spatialR gradSqPhi lapPhi q p pPhi := by
  intro E KtildeMat KtildeTriad p pPhi
  have hsqrt : Real.sqrt q.det ≠ 0 := (Real.sqrt_pos.mpr hqPos).ne'
  have hKt_symm : KtildeMat.IsSymm := by
    have h1 : (extrinsicCurvature N qdot shiftDeriv).IsSymm :=
      extrinsicCurvature_isSymm N qdot shiftDeriv
    have hq_symm : q.IsSymm := by
      have hInv : q⁻¹.IsSymm := by
        rw [he]
        exact Matrix.isSymm_mul_transpose_self e
      have hInv2 : (q⁻¹)⁻¹.IsSymm := by
        rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hInv.eq]
      rwa [Matrix.nonsing_inv_nonsing_inv q hq] at hInv2
    ext a b
    have hK := congr_fun (congr_fun h1 a) b
    have hqab := congr_fun (congr_fun hq_symm a) b
    rw [transpose_apply] at hK hqab ⊢
    change φ * (extrinsicCurvature N qdot shiftDeriv b a) +
        (φdot - shiftDotGradPhi) / (2 * N) * q b a =
      φ * (extrinsicCurvature N qdot shiftDeriv a b) +
        (φdot - shiftDotGradPhi) / (2 * N) * q a b
    rw [hK, hqab]
  have hKE : (∑ i : Fin 3, ∑ a : Fin 3, KtildeTriad i a * E a i) =
      Real.sqrt q.det * (q⁻¹ * KtildeMat).trace := by
    rw [he]
    change (∑ i : Fin 3, ∑ a : Fin 3, KtildeTriad i a * E a i) =
      Real.sqrt q.det * ∑ x : Fin 3, ((e * eᵀ) * KtildeMat) x x
    simp only [KtildeTriad, E]
    calc
      (∑ i : Fin 3, ∑ a : Fin 3, (∑ c : Fin 3, e c i * KtildeMat a c) * (Real.sqrt q.det * e a i))
          = Real.sqrt q.det *
              ∑ a : Fin 3, ∑ c : Fin 3, (∑ i : Fin 3, e a i * e c i) * KtildeMat a c := by
            rw [Finset.mul_sum, Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            simp only [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            ring
      _ = Real.sqrt q.det * ∑ a : Fin 3, ∑ c : Fin 3, (e * eᵀ) a c * KtildeMat c a := by
            congr 1
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
            have hsym : KtildeMat a c = KtildeMat c a := congr_fun (congr_fun hKt_symm c) a
            rw [hsym, Matrix.mul_apply]
            rfl
      _ = Real.sqrt q.det * ∑ x : Fin 3, ((e * eᵀ) * KtildeMat) x x := by
            rfl
  have hqq : q * q⁻¹ = 1 := Matrix.mul_nonsing_inv q hq
  have htrOne : (1 : Matrix (Fin 3) (Fin 3) ℝ).trace = 3 := by
    rw [Matrix.trace_one, Fintype.card_fin]
    norm_num
  have hpDef := admMetricMomentum_eq_rescaledExtrinsic (N := N) (φ := φ)
    (shiftDotGradPhi := shiftDotGradPhi) hq qdot shiftDeriv φdot
  change p = (Real.sqrt q.det / 2) •
    (q⁻¹ * KtildeMat * q⁻¹ - (q⁻¹ * KtildeMat).trace • q⁻¹) at hpDef
  have hpTr : admMomentumTrace q p = -Real.sqrt q.det * (q⁻¹ * KtildeMat).trace := by
    simp only [admMomentumTrace, hpDef, Matrix.mul_smul, Matrix.mul_sub, ← Matrix.mul_assoc,
      hqq, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_sub, htrOne, smul_eq_mul]
    rw [Matrix.trace_mul_comm KtildeMat q⁻¹]
    ring
  have hKE_eq_neg_p : (∑ i : Fin 3, ∑ a : Fin 3, KtildeTriad i a * E a i) =
      -admMomentumTrace q p := by
    rw [hpTr, hKE]
    ring
  have hsq_det : Real.sqrt q.det * Real.sqrt q.det = q.det := Real.mul_self_sqrt hqPos.le
  have hQuad :
      (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
        (∑ m : Fin 3, ∑ n : Fin 3, Matrix.leviCivita3 j m n * KtildeTriad m a * KtildeTriad n b) *
          Matrix.leviCivita3 j k l * E a k * E b l) =
      q.det * ((q⁻¹ * KtildeMat).trace ^ 2 - (q⁻¹ * KtildeMat * (q⁻¹ * KtildeMat)).trace) := by
    have hL := sum_leviCivita3_triad_extCurv E KtildeTriad
    have hLHS :
        (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
          (∑ m : Fin 3, ∑ n : Fin 3,
            Matrix.leviCivita3 j m n * KtildeTriad m a * KtildeTriad n b) *
            Matrix.leviCivita3 j k l * E a k * E b l) =
        ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3, ∑ n : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
          Matrix.leviCivita3 j k l * Matrix.leviCivita3 j m n * E a k * E b l *
            KtildeTriad m a * KtildeTriad n b := by
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun l _ ↦ ?_
      calc
        (∑ a : Fin 3, ∑ b : Fin 3,
            (∑ m : Fin 3, ∑ n : Fin 3,
              Matrix.leviCivita3 j m n * KtildeTriad m a * KtildeTriad n b) *
              Matrix.leviCivita3 j k l * E a k * E b l)
            = ∑ a : Fin 3, ∑ b : Fin 3, ∑ m : Fin 3, ∑ n : Fin 3,
                Matrix.leviCivita3 j k l * Matrix.leviCivita3 j m n * E a k * E b l *
                  KtildeTriad m a * KtildeTriad n b := by
              refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
              simp only [Finset.sum_mul]
              refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
              ring
        _ = ∑ a : Fin 3, ∑ m : Fin 3, ∑ b : Fin 3, ∑ n : Fin 3,
              Matrix.leviCivita3 j k l * Matrix.leviCivita3 j m n * E a k * E b l *
                KtildeTriad m a * KtildeTriad n b := by
              refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
        _ = ∑ m : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ n : Fin 3,
              Matrix.leviCivita3 j k l * Matrix.leviCivita3 j m n * E a k * E b l *
                KtildeTriad m a * KtildeTriad n b := Finset.sum_comm
        _ = ∑ m : Fin 3, ∑ n : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
              Matrix.leviCivita3 j k l * Matrix.leviCivita3 j m n * E a k * E b l *
                KtildeTriad m a * KtildeTriad n b := by
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              calc
                (∑ a : Fin 3, ∑ b : Fin 3, ∑ n : Fin 3,
                    Matrix.leviCivita3 j k l * Matrix.leviCivita3 j m n * E a k * E b l *
                      KtildeTriad m a * KtildeTriad n b)
                    = ∑ a : Fin 3, ∑ n : Fin 3, ∑ b : Fin 3,
                        Matrix.leviCivita3 j k l * Matrix.leviCivita3 j m n * E a k * E b l *
                          KtildeTriad m a * KtildeTriad n b := by
                      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
                _ = _ := Finset.sum_comm
    rw [hLHS, hL]
    have hKE2 : (∑ a : Fin 3, ∑ m : Fin 3, E a m * KtildeTriad m a) =
        Real.sqrt q.det * (q⁻¹ * KtildeMat).trace := by
      rw [← hKE, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
    have hSq :
        (∑ a : Fin 3, ∑ b : Fin 3, ∑ m : Fin 3, ∑ n : Fin 3,
          E a m * E b n * KtildeTriad m b * KtildeTriad n a) =
        q.det * (q⁻¹ * KtildeMat * (q⁻¹ * KtildeMat)).trace := by
      have hterm1 :
          (∑ a : Fin 3, ∑ b : Fin 3, ∑ m : Fin 3, ∑ n : Fin 3,
            E a m * E b n * KtildeTriad m b * KtildeTriad n a) =
          q.det * ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
            (∑ m : Fin 3, e a m * e c m) * (∑ n : Fin 3, e b n * e d n) *
              KtildeMat b c * KtildeMat a d := by
        simp only [E, KtildeTriad]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        calc
          (∑ m : Fin 3, ∑ n : Fin 3,
              Real.sqrt q.det * e a m * (Real.sqrt q.det * e b n) *
                (∑ c : Fin 3, e c m * KtildeMat b c) * (∑ d : Fin 3, e d n * KtildeMat a d))
              = ∑ m : Fin 3, ∑ n : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
                  q.det * (e a m * e c m * (e b n * e d n) * KtildeMat b c * KtildeMat a d) := by
                refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
                calc
                  (√q.det * e a m * (√q.det * e b n) * ∑ c : Fin 3, e c m * KtildeMat b c) *
                      ∑ d : Fin 3, e d n * KtildeMat a d
                      = ∑ d : Fin 3, (√q.det * e a m * (√q.det * e b n) *
                          ∑ c : Fin 3, e c m * KtildeMat b c) * (e d n * KtildeMat a d) := by
                        rw [Finset.mul_sum]
                  _ = ∑ d : Fin 3, ∑ c : Fin 3,
                        q.det * (e a m * e c m * (e b n * e d n) *
                          KtildeMat b c * KtildeMat a d) := by
                        refine Finset.sum_congr rfl fun d _ ↦ ?_
                        rw [Finset.mul_sum, Finset.sum_mul]
                        refine Finset.sum_congr rfl fun c _ ↦ ?_
                        calc
                          √q.det * e a m * (√q.det * e b n) * (e c m * KtildeMat b c) *
                              (e d n * KtildeMat a d)
                              = (√q.det * √q.det) *
                                  (e a m * e c m * (e b n * e d n) *
                                    KtildeMat b c * KtildeMat a d) := by
                                ring
                          _ = q.det *
                                (e a m * e c m * (e b n * e d n) *
                                  KtildeMat b c * KtildeMat a d) := by
                                rw [hsq_det]
                  _ = ∑ c : Fin 3, ∑ d : Fin 3,
                        q.det * (e a m * e c m * (e b n * e d n) * KtildeMat b c * KtildeMat a d) :=
                        Finset.sum_comm
          _ = ∑ m : Fin 3, ∑ c : Fin 3, ∑ n : Fin 3, ∑ d : Fin 3,
                q.det * (e a m * e c m * (e b n * e d n) * KtildeMat b c * KtildeMat a d) := by
                refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm
          _ = ∑ c : Fin 3, ∑ m : Fin 3, ∑ d : Fin 3, ∑ n : Fin 3,
                q.det * (e a m * e c m * (e b n * e d n) * KtildeMat b c * KtildeMat a d) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun m _ ↦
                  Finset.sum_comm
          _ = ∑ c : Fin 3, ∑ d : Fin 3, ∑ m : Fin 3, ∑ n : Fin 3,
                q.det * (e a m * e c m * (e b n * e d n) * KtildeMat b c * KtildeMat a d) := by
                refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm
          _ = q.det * ∑ c : Fin 3, ∑ d : Fin 3,
                (∑ m : Fin 3, e a m * e c m) * (∑ n : Fin 3, e b n * e d n) *
                  KtildeMat b c * KtildeMat a d := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun c _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun d _ ↦ ?_
                symm
                rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun m _ ↦ ?_
                rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      have hterm2 :
          (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
            (∑ m : Fin 3, e a m * e c m) * (∑ n : Fin 3, e b n * e d n) *
              KtildeMat b c * KtildeMat a d) =
          (q⁻¹ * KtildeMat * (q⁻¹ * KtildeMat)).trace := by
        rw [he]
        change (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
            (∑ m : Fin 3, e a m * e c m) * (∑ n : Fin 3, e b n * e d n) *
              KtildeMat b c * KtildeMat a d) =
          ∑ a : Fin 3, ((e * eᵀ * KtildeMat) * (e * eᵀ * KtildeMat)) a a
        calc
          (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
            (∑ m : Fin 3, e a m * e c m) * (∑ n : Fin 3, e b n * e d n) *
              KtildeMat b c * KtildeMat a d)
              = ∑ a : Fin 3, ∑ b : Fin 3,
                  (∑ c : Fin 3, (e * eᵀ) a c * KtildeMat b c) *
                    (∑ d : Fin 3, (e * eᵀ) b d * KtildeMat a d) := by
                refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun c _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun d _ ↦ ?_
                have he_ac : ∑ m : Fin 3, e a m * e c m = (e * eᵀ) a c := by
                  rw [Matrix.mul_apply]
                  rfl
                have he_bd : ∑ n : Fin 3, e b n * e d n = (e * eᵀ) b d := by
                  rw [Matrix.mul_apply]
                  rfl
                rw [he_ac, he_bd]
                ring
          _ = ∑ a : Fin 3, ∑ b : Fin 3,
                  (∑ c : Fin 3, (e * eᵀ) a c * KtildeMat c b) *
                    (∑ d : Fin 3, (e * eᵀ) b d * KtildeMat d a) := by
                refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
                congr 1
                · refine Finset.sum_congr rfl fun c _ ↦ ?_
                  have hcb : KtildeMat b c = KtildeMat c b := congr_fun (congr_fun hKt_symm c) b
                  rw [hcb]
                · refine Finset.sum_congr rfl fun d _ ↦ ?_
                  have hda : KtildeMat a d = KtildeMat d a := congr_fun (congr_fun hKt_symm d) a
                  rw [hda]
          _ = ∑ a : Fin 3, ((e * eᵀ * KtildeMat) * (e * eᵀ * KtildeMat)) a a := by
                rfl
      rw [hterm1, hterm2]
    rw [hKE2, hSq]
    nlinarith [hsq_det]
  have hpSq_kt : admMomentumSq q p = (q.det / 4) *
      ((q⁻¹ * KtildeMat * (q⁻¹ * KtildeMat)).trace + (q⁻¹ * KtildeMat).trace ^ 2) := by
    have hq_mul_p : q * p =
        (Real.sqrt q.det / 2) •
          (KtildeMat * q⁻¹ - (q⁻¹ * KtildeMat).trace • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
      rw [hpDef, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, hqq, Matrix.one_mul]
    rw [show admMomentumSq q p = ((q * p) * (q * p)).trace by
        simp [admMomentumSq, Matrix.mul_assoc],
      hq_mul_p, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
    have hsq_exp : ((KtildeMat * q⁻¹ - (q⁻¹ * KtildeMat).trace • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *
        (KtildeMat * q⁻¹ - (q⁻¹ * KtildeMat).trace • (1 : Matrix (Fin 3) (Fin 3) ℝ))).trace =
        (KtildeMat * q⁻¹ * (KtildeMat * q⁻¹)).trace -
          2 * (q⁻¹ * KtildeMat).trace * (KtildeMat * q⁻¹).trace +
          (q⁻¹ * KtildeMat).trace ^ 2 * (1 : Matrix (Fin 3) (Fin 3) ℝ).trace := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
      ring
    have htr1' : (KtildeMat * q⁻¹).trace = (q⁻¹ * KtildeMat).trace :=
      Matrix.trace_mul_comm KtildeMat q⁻¹
    have htr2' : (KtildeMat * q⁻¹ * (KtildeMat * q⁻¹)).trace =
        (q⁻¹ * KtildeMat * (q⁻¹ * KtildeMat)).trace := by
      calc
        (KtildeMat * q⁻¹ * (KtildeMat * q⁻¹)).trace = (KtildeMat * (q⁻¹ * KtildeMat * q⁻¹)).trace :=
          by simp only [Matrix.mul_assoc]
        _ = ((q⁻¹ * KtildeMat * q⁻¹) * KtildeMat).trace := Matrix.trace_mul_comm KtildeMat _
        _ = (q⁻¹ * KtildeMat * (q⁻¹ * KtildeMat)).trace := by simp only [Matrix.mul_assoc]
    have hsq2 : (Real.sqrt q.det / 2) * (Real.sqrt q.det / 2) = q.det / 4 := by
      nlinarith [hsq_det]
    rw [hsq_exp, htr1', htr2', htrOne, hsq2]
    ring
  have hSplitF :
      (φ / (2 * Real.sqrt q.det)) *
        (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
          (F j a b - (γ ^ 2 + 1 / φ ^ 2) *
            ∑ m : Fin 3, ∑ n : Fin 3,
              Matrix.leviCivita3 j m n * KtildeTriad m a * KtildeTriad n b) *
            Matrix.leviCivita3 j k l * E a k * E b l) =
      -(Real.sqrt q.det / 2) * φ * spatialR -
        (1 / (2 * φ * Real.sqrt q.det)) *
          (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
            (∑ m : Fin 3, ∑ n : Fin 3,
              Matrix.leviCivita3 j m n * KtildeTriad m a * KtildeTriad n b) *
              Matrix.leviCivita3 j k l * E a k * E b l) := by
    have hsum_split :
        (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
          (F j a b - (γ ^ 2 + 1 / φ ^ 2) *
            ∑ m : Fin 3, ∑ n : Fin 3,
              Matrix.leviCivita3 j m n * KtildeTriad m a * KtildeTriad n b) *
            Matrix.leviCivita3 j k l * E a k * E b l) =
        (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
          (F j a b - γ ^ 2 *
            ∑ m : Fin 3, ∑ n : Fin 3,
              Matrix.leviCivita3 j m n * (KtildeTriad m a * KtildeTriad n b)) *
            Matrix.leviCivita3 j k l * E a k * E b l) -
          (1 / φ ^ 2) *
            (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
              (∑ m : Fin 3, ∑ n : Fin 3,
                Matrix.leviCivita3 j m n * KtildeTriad m a * KtildeTriad n b) *
                Matrix.leviCivita3 j k l * E a k * E b l) := by
      rw [Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hmn :
          (∑ m : Fin 3, ∑ n : Fin 3,
            Matrix.leviCivita3 j m n * KtildeTriad m a * KtildeTriad n b) =
          ∑ m : Fin 3, ∑ n : Fin 3,
            Matrix.leviCivita3 j m n * (KtildeTriad m a * KtildeTriad n b) := by
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ mul_assoc _ _ _
      rw [hmn]
      set S :=
        ∑ m : Fin 3, ∑ n : Fin 3, Matrix.leviCivita3 j m n * (KtildeTriad m a * KtildeTriad n b)
      ring
    rw [hsum_split, mul_sub]
    have hF' : (φ / (2 * Real.sqrt q.det)) *
        (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
          (F j a b - γ ^ 2 *
            ∑ m : Fin 3, ∑ n : Fin 3,
              Matrix.leviCivita3 j m n * (KtildeTriad m a * KtildeTriad n b)) *
            Matrix.leviCivita3 j k l * E a k * E b l) =
        -(Real.sqrt q.det / 2) * φ * spatialR := hF
    rw [hF']
    congr 1
    field_simp [hφ, hsqrt]
  simp only [ashtekarBDTScalarConstraint, admBDTScalarConstraint_def]
  rw [hSplitF, hQuad, hKE_eq_neg_p, hpSq_kt, hpTr]
  have hpTr_sq : (-Real.sqrt q.det * (q⁻¹ * KtildeMat).trace) ^ 2 =
      q.det * (q⁻¹ * KtildeMat).trace ^ 2 := by
    nlinarith [hsq_det]
  rw [hpTr_sq]
  field_simp [hφ, hsqrt]
  have hsq_det2 : Real.sqrt q.det ^ 2 = q.det := Real.sq_sqrt hqPos.le
  rw [hsq_det2]
  ring

end Papers.arxiv_2309_01080

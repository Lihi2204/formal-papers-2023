module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Ebert, Christian Ferko, Zhengdi
   Sun, "Root-$T \overline{T}$ Deformed Boundary Conditions in Holography", arXiv:2304.08723
   (v3), https://arxiv.org/abs/2304.08723, DOI: https://doi.org/10.1103/PhysRevD.107.126022.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08723.MetricAlgebra
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Deformed Boundary Conditions for $T\overline{T}$ and Root-$T\overline{T}$

This module formalizes the $T\overline{T}$ and root-$T\overline{T}$ deformed boundary
conditions, their differential flow equations, and their algebraic flow invariances from
Sections 1, 2.3, and Appendix A.1 of Ebert, Ferko, and Sun (`arXiv:2304.08723v3`).

## Main declarations
- `Papers.arxiv_2304_08723.ttDeformedMetric`,
  `Papers.arxiv_2304_08723.ttDeformedTraceRev`,
  `Papers.arxiv_2304_08723.ttDeformedStress`: $T\overline{T}$-deformed metric and stress tensor.
- `Papers.arxiv_2304_08723.ttDeformed_sq_invariant`,
  `Papers.arxiv_2304_08723.ttDeformed_ode_metric`,
  `Papers.arxiv_2304_08723.ttDeformed_ode_traceRev`,
  `Papers.arxiv_2304_08723.ttDeformed_ode_sq`: $T\overline{T}$ flow ODE system (Appendix A.1).
- `Papers.arxiv_2304_08723.rootTTDeformedMetric`,
  `Papers.arxiv_2304_08723.rootTTDeformedTraceless`,
  `Papers.arxiv_2304_08723.rootTTDeformedStress`: root-$T\overline{T}$ deformed boundary
  conditions (eqs. (1.9) and (2.43)).
- `Papers.arxiv_2304_08723.rootTTDeformedMetric_det`,
  `Papers.arxiv_2304_08723.rootTTDeformedMetric_isLorentzian`,
  `Papers.arxiv_2304_08723.rootTTDeformed_rootTTOperator_eq`: algebraic invariances along the
  root-$T\overline{T}$ flow (eq. (2.44)).

## Source correspondence
- Sections 1, 2.3, and Appendix A.1: eqs. (1.6), (1.9), (2.37), (2.43)--(2.44), and the
  $T\overline{T}$ flow ODE system in Appendix A.1.
-/

public section

namespace Papers.arxiv_2304_08723

open Matrix Real

noncomputable section

/-! ### 1. $T\overline{T}$ Deformed Boundary Conditions and Differential Flow -/

/-- $T\overline{T}$-deformed metric $\gamma^{(\lambda)} = \gamma - 2\lambda \widehat{T} +
\lambda^2 \widehat{T} \gamma^{-1} \widehat{T}$, eqs. (1.6) and (2.37). -/
def ttDeformedMetric (γ T : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let That := traceReversed γ T
  γ - (2 * lam) • That + lam ^ 2 • (That * γ⁻¹ * That)

theorem ttDeformedMetric_def (γ T : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ) :
    ttDeformedMetric γ T lam =
      γ - (2 * lam) • traceReversed γ T +
        lam ^ 2 • (traceReversed γ T * γ⁻¹ * traceReversed γ T) := by
  rfl

/-- $T\overline{T}$-deformed trace-reversed stress tensor $\widehat{T}^{(\lambda)} = \widehat{T}
- \lambda \widehat{T} \gamma^{-1} \widehat{T}$, eqs. (1.6) and (2.37). -/
def ttDeformedTraceRev (γ T : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let That := traceReversed γ T
  That - lam • (That * γ⁻¹ * That)

theorem ttDeformedTraceRev_def (γ T : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ) :
    ttDeformedTraceRev γ T lam =
      traceReversed γ T - lam • (traceReversed γ T * γ⁻¹ * traceReversed γ T) := by
  rfl

/-- Factorized form $\gamma^{(\lambda)} = \gamma (I - \lambda \gamma^{-1} \widehat{T})^2$. -/
theorem ttDeformedMetric_eq_mul_sq {γ T : Matrix (Fin 2) (Fin 2) ℝ} (hγ : IsUnit γ.det)
    (lam : ℝ) :
    ttDeformedMetric γ T lam =
      γ * (1 - lam • (γ⁻¹ * traceReversed γ T)) * (1 - lam • (γ⁻¹ * traceReversed γ T)) := by
  let K : Matrix (Fin 2) (Fin 2) ℝ := γ⁻¹ * traceReversed γ T
  have hγK : γ * K = traceReversed γ T := by
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv γ hγ, Matrix.one_mul]
  have hsq : (1 - lam • K) * (1 - lam • K) =
      1 - (2 * lam) • K + lam ^ 2 • (K * K) := by
    simp only [sub_mul, mul_sub, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hquad : traceReversed γ T * γ⁻¹ * traceReversed γ T = γ * (K * K) := by
    calc
      traceReversed γ T * γ⁻¹ * traceReversed γ T
          = (γ * K) * (γ⁻¹ * traceReversed γ T) := by rw [hγK, Matrix.mul_assoc]
      _ = γ * (K * K) := by rw [Matrix.mul_assoc]
  calc
    ttDeformedMetric γ T lam
        = γ - (2 * lam) • (γ * K) + lam ^ 2 • (γ * (K * K)) := by
            rw [ttDeformedMetric_def, hquad, hγK]
    _ = γ * (1 - (2 * lam) • K + lam ^ 2 • (K * K)) := by
            rw [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul]
    _ = γ * ((1 - lam • K) * (1 - lam • K)) := by rw [hsq]
    _ = γ * (1 - lam • K) * (1 - lam • K) := by rw [← Matrix.mul_assoc]

/-- Factorized form $\widehat{T}^{(\lambda)} = \widehat{T} (I - \lambda \gamma^{-1} \widehat{T})$.
-/
theorem ttDeformedTraceRev_eq_mul (γ T : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ) :
    ttDeformedTraceRev γ T lam =
      traceReversed γ T * (1 - lam • (γ⁻¹ * traceReversed γ T)) := by
  rw [ttDeformedTraceRev_def, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_assoc]

/-- Along the $T\overline{T}$ flow, $\widehat{T}^{(\lambda)} (\gamma^{(\lambda)})^{-1}
\widehat{T}^{(\lambda)} = \widehat{T} \gamma^{-1} \widehat{T}$ wherever
$1 - \lambda \gamma^{-1} \widehat{T}$ is invertible. -/
theorem ttDeformed_sq_invariant {γ T : Matrix (Fin 2) (Fin 2) ℝ} (hγ : IsUnit γ.det) {lam : ℝ}
    (hA : IsUnit (1 - lam • (γ⁻¹ * traceReversed γ T)).det) :
    ttDeformedTraceRev γ T lam * (ttDeformedMetric γ T lam)⁻¹ * ttDeformedTraceRev γ T lam =
      traceReversed γ T * γ⁻¹ * traceReversed γ T := by
  let K : Matrix (Fin 2) (Fin 2) ℝ := γ⁻¹ * traceReversed γ T
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1 - lam • K
  have hγK : γ * K = traceReversed γ T := by
    simp [K, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv γ hγ]
  have hgam : ttDeformedMetric γ T lam = (γ * A) * A := by
    simpa [K, A, Matrix.mul_assoc] using ttDeformedMetric_eq_mul_sq hγ lam
  have hThat : ttDeformedTraceRev γ T lam = (γ * K) * A := by
    rw [ttDeformedTraceRev_eq_mul, hγK]
  have hgam_inv : (ttDeformedMetric γ T lam)⁻¹ = A⁻¹ * (A⁻¹ * γ⁻¹) := by
    rw [hgam, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  have hKA : K * A = A * K := by
    dsimp [A]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  have hAinvK : A⁻¹ * K = K * A⁻¹ := by
    calc
      A⁻¹ * K = A⁻¹ * K * (A * A⁻¹) := by
          rw [Matrix.mul_nonsing_inv A hA, Matrix.mul_one]
      _ = A⁻¹ * (K * A) * A⁻¹ := by simp only [Matrix.mul_assoc]
      _ = A⁻¹ * (A * K) * A⁻¹ := by rw [hKA]
      _ = (A⁻¹ * A) * K * A⁻¹ := by simp only [Matrix.mul_assoc]
      _ = K * A⁻¹ := by rw [Matrix.nonsing_inv_mul A hA, Matrix.one_mul]
  calc
    ttDeformedTraceRev γ T lam * (ttDeformedMetric γ T lam)⁻¹ * ttDeformedTraceRev γ T lam
        = ((γ * K) * A) * (A⁻¹ * (A⁻¹ * γ⁻¹)) * ((γ * K) * A) := by
            rw [hThat, hgam_inv]
    _ = (γ * K) * (A * A⁻¹) * A⁻¹ * (γ⁻¹ * γ) * K * A := by
            simp only [Matrix.mul_assoc]
    _ = (γ * K) * (A⁻¹ * K) * A := by
            rw [Matrix.mul_nonsing_inv A hA, Matrix.mul_one,
              Matrix.nonsing_inv_mul γ hγ, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
    _ = (γ * K) * K * (A⁻¹ * A) := by
            rw [hAinvK]
            simp only [Matrix.mul_assoc]
    _ = (γ * K) * K := by rw [Matrix.nonsing_inv_mul A hA, Matrix.mul_one]
    _ = traceReversed γ T * γ⁻¹ * traceReversed γ T := by rw [hγK, Matrix.mul_assoc]

/-- First $T\overline{T}$ flow ODE (Appendix A.1): $\partial_\lambda \gamma^{(\lambda)} =
-2\widehat{T}^{(\lambda)}$.
-/
theorem ttDeformed_ode_metric (γ T : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ) (i j : Fin 2) :
    HasDerivAt (fun s ↦ ttDeformedMetric γ T s i j)
      ((-2 : ℝ) * ttDeformedTraceRev γ T lam i j) lam := by
  simp only [ttDeformedMetric_def, ttDeformedTraceRev_def, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul]
  have h1 : HasDerivAt (fun _ : ℝ ↦ γ i j) 0 lam := hasDerivAt_const _ _
  have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s * traceReversed γ T i j)
      (2 * traceReversed γ T i j) lam := by
    have := ((hasDerivAt_id lam).const_mul (2 : ℝ)).mul_const (traceReversed γ T i j)
    simpa [id] using this
  have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * (traceReversed γ T * γ⁻¹ * traceReversed γ T) i j)
      (2 * lam * (traceReversed γ T * γ⁻¹ * traceReversed γ T) i j) lam := by
    have hp := (hasDerivAt_pow 2 lam).mul_const
      ((traceReversed γ T * γ⁻¹ * traceReversed γ T) i j)
    simpa [pow_one] using hp
  convert (h1.sub h2).add h3 using 1
  ring

/-- Second $T\overline{T}$ flow ODE (Appendix A.1): $\partial_\lambda \widehat{T}^{(\lambda)} =
-\widehat{T}^{(\lambda)} (\gamma^{(\lambda)})^{-1} \widehat{T}^{(\lambda)}$. -/
theorem ttDeformed_ode_traceRev {γ T : Matrix (Fin 2) (Fin 2) ℝ} (hγ : IsUnit γ.det) {lam : ℝ}
    (hA : IsUnit (1 - lam • (γ⁻¹ * traceReversed γ T)).det) (i j : Fin 2) :
    HasDerivAt (fun s ↦ ttDeformedTraceRev γ T s i j)
      (-(ttDeformedTraceRev γ T lam * (ttDeformedMetric γ T lam)⁻¹ *
          ttDeformedTraceRev γ T lam) i j) lam := by
  rw [ttDeformed_sq_invariant hγ hA]
  simp only [ttDeformedTraceRev_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  have h1 : HasDerivAt (fun _ : ℝ ↦ traceReversed γ T i j) 0 lam := hasDerivAt_const _ _
  have h2 : HasDerivAt (fun s : ℝ ↦ s * (traceReversed γ T * γ⁻¹ * traceReversed γ T) i j)
      ((traceReversed γ T * γ⁻¹ * traceReversed γ T) i j) lam := by
    simpa using (hasDerivAt_id lam).mul_const ((traceReversed γ T * γ⁻¹ * traceReversed γ T) i j)
  convert h1.sub h2 using 1
  ring

/-- Third $T\overline{T}$ flow ODE (Appendix A.1): $\partial_\lambda (\widehat{T}^{(\lambda)}
(\gamma^{(\lambda)})^{-1} \widehat{T}^{(\lambda)}) = 0$ on the open invertibility locus. -/
theorem ttDeformed_ode_sq {γ T : Matrix (Fin 2) (Fin 2) ℝ} (hγ : IsUnit γ.det) {lam : ℝ}
    (hA : ∀ᶠ s in nhds lam, IsUnit (1 - s • (γ⁻¹ * traceReversed γ T)).det) (i j : Fin 2) :
    HasDerivAt (fun s ↦ (ttDeformedTraceRev γ T s * (ttDeformedMetric γ T s)⁻¹ *
        ttDeformedTraceRev γ T s) i j) 0 lam := by
  have hc := hasDerivAt_const lam ((traceReversed γ T * γ⁻¹ * traceReversed γ T) i j)
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [hA] with s hs
  rw [ttDeformed_sq_invariant hγ hs]

/-- Reconstructed $T\overline{T}$-deformed stress tensor $T^{(\lambda)}_{\alpha\beta}$. -/
def ttDeformedStress (γ T : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let gL := ttDeformedMetric γ T lam
  let ThatL := ttDeformedTraceRev γ T lam
  ThatL - stressTrace gL ThatL • gL

theorem ttDeformedStress_def (γ T : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ) :
    ttDeformedStress γ T lam =
      ttDeformedTraceRev γ T lam -
        stressTrace (ttDeformedMetric γ T lam) (ttDeformedTraceRev γ T lam) •
          ttDeformedMetric γ T lam := by
  rfl

theorem ttDeformedStress_traceReversed {γ T : Matrix (Fin 2) (Fin 2) ℝ} {lam : ℝ}
    (hlam : IsUnit (ttDeformedMetric γ T lam).det) :
    traceReversed (ttDeformedMetric γ T lam) (ttDeformedStress γ T lam) =
      ttDeformedTraceRev γ T lam := by
  rw [traceReversed_def, ttDeformedStress_def]
  have htr : stressTrace (ttDeformedMetric γ T lam)
      (ttDeformedTraceRev γ T lam -
        stressTrace (ttDeformedMetric γ T lam) (ttDeformedTraceRev γ T lam) •
          ttDeformedMetric γ T lam) =
      -stressTrace (ttDeformedMetric γ T lam) (ttDeformedTraceRev γ T lam) := by
    nth_rw 1 [stressTrace_def]
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.nonsing_inv_mul _ hlam, Matrix.trace_sub,
      Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, ← stressTrace_def]
    ring
  rw [htr]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-! ### 2. Root-$T\overline{T}$ Deformed Boundary Conditions and Flow Invariances -/

/-- Root-$T\overline{T}$-deformed boundary metric
$\gamma^{(\mu)} = \cosh(\mu)\gamma^{(0)} + \frac{\sinh(\mu)}{\mathcal{R}^{(0)}}\widetilde{T}^{(0)}$,
eqs. (1.9) and (2.43). -/
def rootTTDeformedMetric (γ T : Matrix (Fin 2) (Fin 2) ℝ) (mu : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Real.cosh mu • γ + (Real.sinh mu / rootTTOperator γ T) • tracelessPart γ T

theorem rootTTDeformedMetric_def (γ T : Matrix (Fin 2) (Fin 2) ℝ) (mu : ℝ) :
    rootTTDeformedMetric γ T mu =
      Real.cosh mu • γ + (Real.sinh mu / rootTTOperator γ T) • tracelessPart γ T := by
  rfl

/-- Root-$T\overline{T}$-deformed traceless stress tensor
$\widetilde{T}^{(\mu)} = \cosh(\mu)\widetilde{T}^{(0)} + \sinh(\mu)\mathcal{R}^{(0)}\gamma^{(0)}$,
eqs. (1.9) and (2.43). -/
def rootTTDeformedTraceless (γ T : Matrix (Fin 2) (Fin 2) ℝ) (mu : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Real.cosh mu • tracelessPart γ T + (Real.sinh mu * rootTTOperator γ T) • γ

theorem rootTTDeformedTraceless_def (γ T : Matrix (Fin 2) (Fin 2) ℝ) (mu : ℝ) :
    rootTTDeformedTraceless γ T mu =
      Real.cosh mu • tracelessPart γ T + (Real.sinh mu * rootTTOperator γ T) • γ := by
  rfl

/-- Root-$T\overline{T}$-deformed full stress tensor keeping the scalar trace invariant fixed:
$T^{(\mu)} = \widetilde{T}^{(\mu)} + \frac{1}{2} \mathrm{tr}(\gamma^{-1} T) \gamma^{(\mu)}$. -/
def rootTTDeformedStress (γ T : Matrix (Fin 2) (Fin 2) ℝ) (mu : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  rootTTDeformedTraceless γ T mu +
    ((1 / 2 : ℝ) * stressTrace γ T) • rootTTDeformedMetric γ T mu

theorem rootTTDeformedStress_def (γ T : Matrix (Fin 2) (Fin 2) ℝ) (mu : ℝ) :
    rootTTDeformedStress γ T mu =
      rootTTDeformedTraceless γ T mu +
        ((1 / 2 : ℝ) * stressTrace γ T) • rootTTDeformedMetric γ T mu := by
  rfl

theorem rootTTDeformedMetric_isSymm {γ T : Matrix (Fin 2) (Fin 2) ℝ} (hγ : γ.IsSymm)
    (hT : T.IsSymm) (mu : ℝ) : (rootTTDeformedMetric γ T mu).IsSymm := by
  rw [rootTTDeformedMetric_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_smul, hγ, tracelessPart_isSymm hγ hT]

theorem rootTTDeformedTraceless_isSymm {γ T : Matrix (Fin 2) (Fin 2) ℝ} (hγ : γ.IsSymm)
    (hT : T.IsSymm) (mu : ℝ) : (rootTTDeformedTraceless γ T mu).IsSymm := by
  rw [rootTTDeformedTraceless_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_smul, hγ, tracelessPart_isSymm hγ hT]

theorem rootTTOperator_pos {γ T : Matrix (Fin 2) (Fin 2) ℝ} (hR : 0 < rootTTOpSq γ T) :
    0 < rootTTOperator γ T := by
  rw [rootTTOperator_def]
  exact Real.sqrt_pos.mpr hR

theorem rootTTOperator_sq {γ T : Matrix (Fin 2) (Fin 2) ℝ} (hR : 0 < rootTTOpSq γ T) :
    rootTTOperator γ T ^ 2 = rootTTOpSq γ T := by
  rw [rootTTOperator_def, Real.sq_sqrt hR.le]

theorem rootTT_mixed_sq {γ T : Matrix (Fin 2) (Fin 2) ℝ} (hγ : IsUnit γ.det)
    (hR : 0 < rootTTOpSq γ T) :
    (γ⁻¹ * tracelessPart γ T) * (γ⁻¹ * tracelessPart γ T) =
      rootTTOperator γ T ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [rootTTOperator_sq hR]
  calc
    (γ⁻¹ * tracelessPart γ T) * (γ⁻¹ * tracelessPart γ T)
        = γ⁻¹ * (tracelessPart γ T * γ⁻¹ * tracelessPart γ T) := by
            simp only [Matrix.mul_assoc]
    _ = γ⁻¹ * (rootTTOpSq γ T • γ) := by rw [traceless_sq_eq_rootTTOpSq_smul hγ]
    _ = rootTTOpSq γ T • (γ⁻¹ * γ) := by rw [Matrix.mul_smul]
    _ = rootTTOpSq γ T • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
            rw [Matrix.nonsing_inv_mul γ hγ]

private theorem fin2_det_cosh_add_sinh_mul {S : Matrix (Fin 2) (Fin 2) ℝ} (htr : S.trace = 0)
    (hsq : S * S = 1) (c s : ℝ) :
    (c • (1 : Matrix (Fin 2) (Fin 2) ℝ) + s • S).det = c ^ 2 - s ^ 2 := by
  have htrM : (c • (1 : Matrix (Fin 2) (Fin 2) ℝ) + s • S).trace = 2 * c := by
    simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      Nat.cast_ofNat, htr, smul_eq_mul, mul_zero, add_zero]
    ring
  have hsqM : ((c • (1 : Matrix (Fin 2) (Fin 2) ℝ) + s • S) *
      (c • (1 : Matrix (Fin 2) (Fin 2) ℝ) + s • S)).trace = 2 * c ^ 2 + 2 * s ^ 2 := by
    have hmul : (c • (1 : Matrix (Fin 2) (Fin 2) ℝ) + s • S) *
        (c • (1 : Matrix (Fin 2) (Fin 2) ℝ) + s • S) =
        (c ^ 2 + s ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (2 * c * s) • S := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hsq]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      ring
    rw [hmul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, Nat.cast_ofNat, htr, smul_eq_mul, smul_eq_mul]
    ring
  have h := fin2_trace_sq_sub_trace_sq (c • (1 : Matrix (Fin 2) (Fin 2) ℝ) + s • S)
  rw [htrM, hsqM] at h
  linarith

/-- Eq. (2.44) part 1: $\det(\gamma^{(\mu)}) = \det(\gamma^{(0)})$. -/
theorem rootTTDeformedMetric_det {γ T : Matrix (Fin 2) (Fin 2) ℝ} (hγ : IsUnit γ.det)
    (hR : 0 < rootTTOpSq γ T) (mu : ℝ) :
    (rootTTDeformedMetric γ T mu).det = γ.det := by
  let R : ℝ := rootTTOperator γ T
  let S : Matrix (Fin 2) (Fin 2) ℝ := (1 / R) • (γ⁻¹ * tracelessPart γ T)
  have hR_pos : 0 < R := rootTTOperator_pos hR
  have hStr : S.trace = 0 := by
    dsimp [S]; rw [Matrix.trace_smul, ← stressTrace_def, tracelessPart_trace hγ, smul_zero]
  have hSsq : S * S = 1 := by
    dsimp [S, R]
    rw [Matrix.smul_mul, Matrix.mul_smul, rootTT_mixed_sq hγ hR, smul_smul, smul_smul]
    have hcoeff : (1 / rootTTOperator γ T) * ((1 / rootTTOperator γ T) *
        rootTTOperator γ T ^ 2) = 1 := by
      have hR0 : rootTTOperator γ T ≠ 0 := hR_pos.ne'
      field_simp [hR0]
    rw [mul_assoc, hcoeff, one_smul]
  have hfac : rootTTDeformedMetric γ T mu =
      γ * (Real.cosh mu • (1 : Matrix (Fin 2) (Fin 2) ℝ) + Real.sinh mu • S) := by
    have hγS : γ * S = (1 / R) • tracelessPart γ T := by
      dsimp [S]
      rw [Matrix.mul_smul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv γ hγ, Matrix.one_mul]
    rw [rootTTDeformedMetric_def, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul,
      hγS, smul_smul]
    simp [R, div_eq_mul_inv]
  rw [hfac, Matrix.det_mul, fin2_det_cosh_add_sinh_mul hStr hSsq,
    Real.cosh_sq_sub_sinh_sq, mul_one]

/-- The root-$T\overline{T}$ deformation preserves Lorentzian signature. -/
theorem rootTTDeformedMetric_isLorentzian {γ T : Matrix (Fin 2) (Fin 2) ℝ}
    (hγ : IsLorentzianMatrix2 γ) (hT : T.IsSymm) (hR : 0 < rootTTOpSq γ T) (mu : ℝ) :
    IsLorentzianMatrix2 (rootTTDeformedMetric γ T mu) := by
  have hγd := (isLorentzianMatrix2_def γ).mp hγ
  refine (isLorentzianMatrix2_def _).mpr ⟨rootTTDeformedMetric_isSymm hγd.1 hT mu, ?_⟩
  rw [rootTTDeformedMetric_det hγ.isUnit hR mu]
  exact hγd.2

/-- Explicit inverse formula: $(\gamma^{(\mu)})^{-1} = (\cosh(\mu) I -
\frac{\sinh(\mu)}{\mathcal{R}} \gamma^{-1}\widetilde{T}) \gamma^{-1}$. -/
theorem rootTTDeformedMetric_inv {γ T : Matrix (Fin 2) (Fin 2) ℝ} (hγ : IsUnit γ.det)
    (hR : 0 < rootTTOpSq γ T) (mu : ℝ) :
    (rootTTDeformedMetric γ T mu)⁻¹ =
      (Real.cosh mu • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        (Real.sinh mu / rootTTOperator γ T) • (γ⁻¹ * tracelessPart γ T)) * γ⁻¹ := by
  let R : ℝ := rootTTOperator γ T
  let M : Matrix (Fin 2) (Fin 2) ℝ := γ⁻¹ * tracelessPart γ T
  have hR_pos : 0 < R := rootTTOperator_pos hR
  have hM2 : M * M = R ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := rootTT_mixed_sq hγ hR
  apply Matrix.inv_eq_right_inv
  have hγM : γ * M = tracelessPart γ T := by
    simp [M, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv γ hγ]
  have hfac : Real.cosh mu • γ + (Real.sinh mu / R) • tracelessPart γ T =
      γ * (Real.cosh mu • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (Real.sinh mu / R) • M) := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, hγM]
  have hprod : (Real.cosh mu • (1 : Matrix (Fin 2) (Fin 2) ℝ) + (Real.sinh mu / R) • M) *
      (Real.cosh mu • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (Real.sinh mu / R) • M) = 1 := by
    simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      smul_smul, hM2]
    have hcs : Real.cosh mu ^ 2 - Real.sinh mu ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq mu
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    split_ifs
    · have : Real.cosh mu * Real.cosh mu - Real.sinh mu / R * (Real.sinh mu / R) * R ^ 2 =
          Real.cosh mu ^ 2 - Real.sinh mu ^ 2 := by field_simp [hR_pos.ne']
      linarith
    · ring
  rw [rootTTDeformedMetric_def]
  change (Real.cosh mu • γ + (Real.sinh mu / R) • tracelessPart γ T) *
      ((Real.cosh mu • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (Real.sinh mu / R) • M) * γ⁻¹) = 1
  rw [hfac, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ γ⁻¹, hprod, Matrix.one_mul,
    Matrix.mul_nonsing_inv γ hγ]

theorem rootTT_A_mul_inv_traceless {γ T : Matrix (Fin 2) (Fin 2) ℝ} (hγ : IsUnit γ.det)
    (hR : 0 < rootTTOpSq γ T) (mu : ℝ) :
    let M := γ⁻¹ * tracelessPart γ T
    (rootTTDeformedMetric γ T mu)⁻¹ * rootTTDeformedTraceless γ T mu = M := by
  intro M
  let R : ℝ := rootTTOperator γ T
  have hR_pos : 0 < R := rootTTOperator_pos hR
  have hM2 : M * M = R ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := rootTT_mixed_sq hγ hR
  rw [rootTTDeformedMetric_inv hγ hR mu, rootTTDeformedTraceless_def]
  have hprod : ((Real.cosh mu • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      (Real.sinh mu / R) • M) * γ⁻¹) *
      (Real.cosh mu • tracelessPart γ T + (Real.sinh mu * R) • γ) =
      (Real.cosh mu • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (Real.sinh mu / R) • M) *
        (Real.cosh mu • M + (Real.sinh mu * R) • 1) := by
    rw [Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.nonsing_inv_mul γ hγ]
  rw [hprod]
  simp only [Matrix.mul_add, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    smul_smul, hM2]
  have hcs : Real.cosh mu ^ 2 - Real.sinh mu ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq mu
  have hR0 : R ≠ 0 := hR_pos.ne'
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hc1 : Real.cosh mu * (Real.sinh mu * R) -
      (Real.sinh mu / R) * Real.cosh mu * R ^ 2 = 0 := by
    field_simp [hR0]; ring
  have hc2 : Real.cosh mu * Real.cosh mu - (Real.sinh mu / R) * (Real.sinh mu * R) = 1 := by
    field_simp [hR0]; linarith
  split_ifs
  · linear_combination hc1 + M i j * hc2
  · linear_combination M i j * hc2

theorem rootTTDeformedTraceless_trace {γ T : Matrix (Fin 2) (Fin 2) ℝ} (hγ : IsUnit γ.det)
    (hR : 0 < rootTTOpSq γ T) (mu : ℝ) :
    stressTrace (rootTTDeformedMetric γ T mu) (rootTTDeformedTraceless γ T mu) = 0 := by
  rw [stressTrace_def, rootTT_A_mul_inv_traceless hγ hR mu, ← stressTrace_def,
    tracelessPart_trace hγ]

theorem rootTTDeformedStress_trace {γ T : Matrix (Fin 2) (Fin 2) ℝ} (hγ : IsUnit γ.det)
    (hR : 0 < rootTTOpSq γ T) (mu : ℝ) :
    stressTrace (rootTTDeformedMetric γ T mu) (rootTTDeformedStress γ T mu) = stressTrace γ T := by
  have hgmu : IsUnit (rootTTDeformedMetric γ T mu).det := by
    rw [rootTTDeformedMetric_det hγ hR mu]; exact hγ
  rw [stressTrace_def, rootTTDeformedStress_def, Matrix.mul_add, Matrix.mul_smul,
    Matrix.nonsing_inv_mul _ hgmu, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul, ← stressTrace_def,
    rootTTDeformedTraceless_trace hγ hR mu]
  ring

/-- The traceless part of $T^{(\mu)}$ is $\widetilde{T}^{(\mu)}$. -/
theorem rootTTDeformedStress_tracelessPart {γ T : Matrix (Fin 2) (Fin 2) ℝ} (hγ : IsUnit γ.det)
    (hR : 0 < rootTTOpSq γ T) (mu : ℝ) :
    tracelessPart (rootTTDeformedMetric γ T mu) (rootTTDeformedStress γ T mu) =
      rootTTDeformedTraceless γ T mu := by
  rw [tracelessPart_def, rootTTDeformedStress_trace hγ hR mu, rootTTDeformedStress_def,
    add_sub_cancel_right]

/-- Eq. (2.44) part 3: $\mathcal{R}(\gamma^{(\mu)}, T^{(\mu)}) = \mathcal{R}(\gamma^{(0)},
T^{(0)})$. -/
theorem rootTTDeformed_rootTTOperator_eq {γ T : Matrix (Fin 2) (Fin 2) ℝ} (hγ : IsUnit γ.det)
    (hR : 0 < rootTTOpSq γ T) (mu : ℝ) :
    rootTTOperator (rootTTDeformedMetric γ T mu) (rootTTDeformedStress γ T mu) =
      rootTTOperator γ T := by
  have hgmu : IsUnit (rootTTDeformedMetric γ T mu).det := by
    rw [rootTTDeformedMetric_det hγ hR mu]; exact hγ
  rw [rootTTOperator_def, rootTTOpSq_eq_traceless hgmu,
    rootTTDeformedStress_tracelessPart hγ hR mu, stressSqTrace_def,
    rootTT_A_mul_inv_traceless hγ hR mu, rootTT_mixed_sq hγ hR, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, smul_eq_mul]
  have hval : (1 / 2 : ℝ) * (rootTTOperator γ T ^ 2 * 2) = rootTTOperator γ T ^ 2 := by ring
  rw [hval, Real.sqrt_sq (rootTTOperator_pos hR).le]

end

end Papers.arxiv_2304_08723

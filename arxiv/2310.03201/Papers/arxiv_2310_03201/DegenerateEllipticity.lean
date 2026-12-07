module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Acharya, "A Hidden Convexity in
   Continuum Mechanics, with application to classical, continuous-time, rate-(in)dependent
   plasticity", arXiv:2310.03201 (v3), https://arxiv.org/abs/2310.03201v3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03201.Defs
public import PaperLib.Analysis.EllipticBoundarySystems.LegendreHadamard
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Local Degenerate Ellipticity of the Dual Formulation of Continuum Mechanics

This module formalizes the local degenerate ellipticity theory for first-order conservation-source
systems in continuum mechanics from Amit Acharya, *A Hidden Convexity in Continuum Mechanics, with
application to classical, continuous-time, rate-(in)dependent plasticity* (`arXiv:2310.03201v3`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_03201.quadDualLagrangian`, `Papers.arxiv_2310_03201.quadDtPRhs`,
  `Papers.arxiv_2310_03201.fderiv_quadDualLagrangian_eq_zero_iff`,
  `Papers.arxiv_2310_03201.quadDtP_eq_uBar_iff_at_zero`: shifted diagonal-quadratic dual
  Lagrangian, fixed-point dual-to-primal stationarity equivalence, and unique base-state recovery
  at $(D, \nabla D) = (0, 0)$.
- `Papers.arxiv_2310_03201.primalHessian`, `Papers.arxiv_2310_03201.dualHessianCombo`,
  `Papers.arxiv_2310_03201.sensitivityMatrix`,
  `Papers.arxiv_2310_03201.sensitivityMatrix_mulVec_dtpGradDeriv`,
  `Papers.arxiv_2310_03201.dtpGradDeriv_eq_sensitivityMatrix_inv_mulVec`: second-partial Hessian
  combinations, sensitivity matrix $M$, and implicit differentiation of the DtP mapping.
- `Papers.arxiv_2310_03201.dualEllipticityOp`, `Papers.arxiv_2310_03201.dualEllipticitySymOp`,
  `Papers.arxiv_2310_03201.IsDegenerateElliptic`,
  `Papers.arxiv_2310_03201.posDef_diagonal_sub_of_sensitivityMatrix_pos`,
  `Papers.arxiv_2310_03201.dualDominanceThreshold`,
  `Papers.arxiv_2310_03201.frobInner_dualEllipticitySymOp_nonneg_of_dualDominanceThreshold`:
  principal-part operator $\mathbb{A}$ and its symmetric part $\mathbb{A}^{(\mathrm{sym})}$, base
  and local neighborhood degenerate ellipticity, and explicit diagonal-dominance thresholds.
- `Papers.arxiv_2310_03201.isRankOneConvex_quadEnergyDensity_of_isDegenerateElliptic`,
  `Papers.arxiv_2310_03201.burgersFlux`,
  `Papers.arxiv_2310_03201.exists_unit_det_acousticSymbol_burgersFlux_eq_zero`,
  `Papers.arxiv_2310_03201.doubleWellEnergy`, `Papers.arxiv_2310_03201.doubleWellPrimalFlux`:
  comparison with strong, Legendre–Hadamard, and Petrovskii ellipticity, inviscid Burgers
  characteristic degeneracy, and hidden dual convexity for 3D double-well hyperelasticity.

## Source correspondence

- `dual_cont_mech_plasticity.tex`, Sec. 3 (,
  `\eqref{eq:conserv_source}`–`\eqref{eq:dual_EL}`, lines 206–273).

## Source notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_03201

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

variable {N NStar d : ℕ}

/-! ### Shifted diagonal-quadratic Lagrangian and implicit DtP equation -/

/-- Partial derivative $\partial \mathcal{F}_{\Gamma \alpha} / \partial U_J$ of a flux component. -/
def partialU (flux : Fin NStar → Fin d → EuclideanSpace ℝ (Fin N) → ℝ)
    (Γ : Fin NStar) (α : Fin d) (U : EuclideanSpace ℝ (Fin N)) (J : Fin N) : ℝ :=
  fderiv ℝ (flux Γ α) U (EuclideanSpace.single J 1)

/-- Function-level unfolding of `partialU`. -/
theorem partialU_def (flux : Fin NStar → Fin d → EuclideanSpace ℝ (Fin N) → ℝ)
    (Γ : Fin NStar) (α : Fin d) :
    partialU flux Γ α = fun U J ↦ fderiv ℝ (flux Γ α) U (EuclideanSpace.single J 1) := by rfl

/-- Pointwise evaluation of `partialU`. -/
@[simp, grind =] theorem partialU_apply (flux : Fin NStar → Fin d → EuclideanSpace ℝ (Fin N) → ℝ)
    (Γ : Fin NStar) (α : Fin d) (U : EuclideanSpace ℝ (Fin N)) (J : Fin N) :
    partialU flux Γ α U J = fderiv ℝ (flux Γ α) U (EuclideanSpace.single J 1) := by rfl

/-- Partial derivative $\partial G_\Gamma / \partial U_J$ of a source component. -/
def partialG (G : Fin NStar → EuclideanSpace ℝ (Fin N) → ℝ)
    (Γ : Fin NStar) (U : EuclideanSpace ℝ (Fin N)) (J : Fin N) : ℝ :=
  fderiv ℝ (G Γ) U (EuclideanSpace.single J 1)

/-- Function-level unfolding of `partialG`. -/
theorem partialG_def (G : Fin NStar → EuclideanSpace ℝ (Fin N) → ℝ) (Γ : Fin NStar) :
    partialG G Γ = fun U J ↦ fderiv ℝ (G Γ) U (EuclideanSpace.single J 1) := by rfl

/-- Pointwise evaluation of `partialG`. -/
@[simp, grind =] theorem partialG_apply (G : Fin NStar → EuclideanSpace ℝ (Fin N) → ℝ)
    (Γ : Fin NStar) (U : EuclideanSpace ℝ (Fin N)) (J : Fin N) :
    partialG G Γ U J = fderiv ℝ (G Γ) U (EuclideanSpace.single J 1) := by rfl

/-- Shifted diagonal-quadratic dual Lagrangian
$-\mathcal{F}_{\Gamma \alpha}(U)\,\partial_\alpha D_\Gamma + D_\Gamma G_\Gamma(U)
+ \frac{1}{2}\sum_k a_k (U_k - \bar{U}_k)^2$. -/
def quadDualLagrangian (flux : Fin NStar → Fin d → EuclideanSpace ℝ (Fin N) → ℝ)
    (G : Fin NStar → EuclideanSpace ℝ (Fin N) → ℝ) (aDiag : Fin N → ℝ)
    (U UBar : EuclideanSpace ℝ (Fin N)) (D : EuclideanSpace ℝ (Fin NStar))
    (gradD : Matrix (Fin NStar) (Fin d) ℝ) : ℝ :=
  -(∑ Γ, ∑ α, flux Γ α U * gradD Γ α) + (∑ Γ, D Γ * G Γ U) +
    (1 / 2 : ℝ) * ∑ k : Fin N, aDiag k * (U k - UBar k) ^ 2

/-- Function-level unfolding of `quadDualLagrangian`. -/
theorem quadDualLagrangian_def (flux : Fin NStar → Fin d → EuclideanSpace ℝ (Fin N) → ℝ)
    (G : Fin NStar → EuclideanSpace ℝ (Fin N) → ℝ) (aDiag : Fin N → ℝ) :
    quadDualLagrangian flux G aDiag = fun U UBar D gradD ↦
      -(∑ Γ, ∑ α, flux Γ α U * gradD Γ α) + (∑ Γ, D Γ * G Γ U) +
        (1 / 2 : ℝ) * ∑ k : Fin N, aDiag k * (U k - UBar k) ^ 2 := by rfl

/-- Pointwise evaluation of `quadDualLagrangian`. -/
@[simp, grind =] theorem quadDualLagrangian_apply
    (flux : Fin NStar → Fin d → EuclideanSpace ℝ (Fin N) → ℝ)
    (G : Fin NStar → EuclideanSpace ℝ (Fin N) → ℝ) (aDiag : Fin N → ℝ)
    (U UBar : EuclideanSpace ℝ (Fin N)) (D : EuclideanSpace ℝ (Fin NStar))
    (gradD : Matrix (Fin NStar) (Fin d) ℝ) :
    quadDualLagrangian flux G aDiag U UBar D gradD =
      -(∑ Γ, ∑ α, flux Γ α U * gradD Γ α) + (∑ Γ, D Γ * G Γ U) +
        (1 / 2 : ℝ) * ∑ k : Fin N, aDiag k * (U k - UBar k) ^ 2 := by rfl

/-- Right-hand side of the fixed-point dual-to-primal (DtP) equation for `quadDualLagrangian`. -/
def quadDtPRhs (flux : Fin NStar → Fin d → EuclideanSpace ℝ (Fin N) → ℝ)
    (G : Fin NStar → EuclideanSpace ℝ (Fin N) → ℝ) (aDiag : Fin N → ℝ)
    (UBar U : EuclideanSpace ℝ (Fin N)) (D : EuclideanSpace ℝ (Fin NStar))
    (gradD : Matrix (Fin NStar) (Fin d) ℝ) (J : Fin N) : ℝ :=
  UBar J + (aDiag J)⁻¹ *
    ((∑ Γ, ∑ α, partialU flux Γ α U J * gradD Γ α) - ∑ Γ, D Γ * partialG G Γ U J)

/-- Function-level unfolding of `quadDtPRhs`. -/
theorem quadDtPRhs_def (flux : Fin NStar → Fin d → EuclideanSpace ℝ (Fin N) → ℝ)
    (G : Fin NStar → EuclideanSpace ℝ (Fin N) → ℝ) (aDiag : Fin N → ℝ)
    (UBar : EuclideanSpace ℝ (Fin N)) :
    quadDtPRhs flux G aDiag UBar = fun U D gradD J ↦ UBar J + (aDiag J)⁻¹ *
      ((∑ Γ, ∑ α, partialU flux Γ α U J * gradD Γ α) - ∑ Γ, D Γ * partialG G Γ U J) := by rfl

/-- Pointwise evaluation of `quadDtPRhs`. -/
@[simp, grind =] theorem quadDtPRhs_apply (flux : Fin NStar → Fin d → EuclideanSpace ℝ (Fin N) → ℝ)
    (G : Fin NStar → EuclideanSpace ℝ (Fin N) → ℝ) (aDiag : Fin N → ℝ)
    (UBar U : EuclideanSpace ℝ (Fin N)) (D : EuclideanSpace ℝ (Fin NStar))
    (gradD : Matrix (Fin NStar) (Fin d) ℝ) (J : Fin N) :
    quadDtPRhs flux G aDiag UBar U D gradD J = UBar J + (aDiag J)⁻¹ *
      ((∑ Γ, ∑ α, partialU flux Γ α U J * gradD Γ α) - ∑ Γ, D Γ * partialG G Γ U J) := by rfl

private def euclidCoordCLM (k : Fin N) : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
  innerSL ℝ (EuclideanSpace.single k (1 : ℝ))

private lemma euclidCoordCLM_apply (k : Fin N) (V : EuclideanSpace ℝ (Fin N)) :
    euclidCoordCLM k V = V k := by simp [euclidCoordCLM, EuclideanSpace.inner_single_left]

private lemma hasFDerivAt_shiftedDiagQuad (aDiag : Fin N → ℝ) (U UBar : EuclideanSpace ℝ (Fin N)) :
    HasFDerivAt (fun V : EuclideanSpace ℝ (Fin N) ↦
      (1 / 2 : ℝ) * ∑ k : Fin N, aDiag k * (V k - UBar k) ^ 2)
      (∑ k : Fin N, (aDiag k * (U k - UBar k)) • euclidCoordCLM k) U := by
  have hsum : HasFDerivAt (fun V : EuclideanSpace ℝ (Fin N) ↦ ∑ k, aDiag k * (V k - UBar k) ^ 2)
      (∑ k : Fin N, (aDiag k * (2 * (U k - UBar k))) • euclidCoordCLM k) U := by
    refine HasFDerivAt.fun_sum fun k _ ↦ ?_
    have hproj : HasFDerivAt (fun V : EuclideanSpace ℝ (Fin N) ↦ V k - UBar k)
        (euclidCoordCLM k) U :=
      (((euclidCoordCLM k).hasFDerivAt (x := U)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun V ↦ (euclidCoordCLM_apply k V).symm)).sub_const (UBar k)
    have hsq : HasFDerivAt (fun V : EuclideanSpace ℝ (Fin N) ↦ (V k - UBar k) ^ 2)
        ((2 * (U k - UBar k)) • euclidCoordCLM k) U := by
      refine ((hproj.fun_mul hproj).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ sq _)).congr_fderiv ?_
      ext w; simp only [add_apply, smul_apply, smul_eq_mul]; ring
    simpa [smul_smul, mul_assoc] using hsq.const_mul (aDiag k)
  refine (hsum.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext w
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply,
    euclidCoordCLM_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma clm_eq_zero_iff_forall_single (φ : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) :
    φ = 0 ↔ ∀ J : Fin N, φ (EuclideanSpace.single J 1) = 0 := by
  refine ⟨fun h J ↦ by simp [h], fun h ↦ ?_⟩
  ext w
  have hw : w = ∑ J : Fin N, w J • EuclideanSpace.single J 1 := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin N) ℝ).sum_repr w).symm
  rw [hw, map_sum]; simp [h]

/-- Stationarity of `quadDualLagrangian` with respect to `U` is equivalent to the implicit
fixed-point DtP equation when all `aDiag J` are positive. -/
theorem fderiv_quadDualLagrangian_eq_zero_iff
    {flux : Fin NStar → Fin d → EuclideanSpace ℝ (Fin N) → ℝ}
    {G : Fin NStar → EuclideanSpace ℝ (Fin N) → ℝ} {aDiag : Fin N → ℝ}
    {U UBar : EuclideanSpace ℝ (Fin N)} {D : EuclideanSpace ℝ (Fin NStar)}
    {gradD : Matrix (Fin NStar) (Fin d) ℝ}
    (hFlux : ∀ Γ α, DifferentiableAt ℝ (flux Γ α) U)
    (hG : ∀ Γ, DifferentiableAt ℝ (G Γ) U) (ha : ∀ J : Fin N, 0 < aDiag J) :
    fderiv ℝ (fun V ↦ quadDualLagrangian flux G aDiag V UBar D gradD) U = 0 ↔
      ∀ J : Fin N, U J = UBar J + (aDiag J)⁻¹ *
        ((∑ Γ, ∑ α, partialU flux Γ α U J * gradD Γ α) - ∑ Γ, D Γ * partialG G Γ U J) := by
  have h1 : HasFDerivAt (fun V ↦ ∑ Γ, ∑ α, flux Γ α V * gradD Γ α)
      (∑ Γ, ∑ α, gradD Γ α • fderiv ℝ (flux Γ α) U) U :=
    HasFDerivAt.fun_sum fun Γ _ ↦ HasFDerivAt.fun_sum fun α _ ↦ by
      simpa [mul_comm] using (hFlux Γ α).hasFDerivAt.mul_const (gradD Γ α)
  have h2 : HasFDerivAt (fun V ↦ ∑ Γ, D Γ * G Γ V) (∑ Γ, D Γ • fderiv ℝ (G Γ) U) U :=
    HasFDerivAt.fun_sum fun Γ _ ↦ (hG Γ).hasFDerivAt.const_mul (D Γ)
  have hL : HasFDerivAt (fun V ↦ quadDualLagrangian flux G aDiag V UBar D gradD)
      (-(∑ Γ, ∑ α, gradD Γ α • fderiv ℝ (flux Γ α) U) + (∑ Γ, D Γ • fderiv ℝ (G Γ) U) +
        ∑ k : Fin N, (aDiag k * (U k - UBar k)) • euclidCoordCLM k) U :=
    (h1.neg.add h2).add (hasFDerivAt_shiftedDiagQuad aDiag U UBar)
  rw [hL.fderiv, clm_eq_zero_iff_forall_single]
  refine forall_congr' fun J ↦ ?_
  have haJ : aDiag J ≠ 0 := (ha J).ne'
  have hproj : (∑ k : Fin N, (aDiag k * (U k - UBar k)) • euclidCoordCLM k)
      (EuclideanSpace.single J 1) = aDiag J * (U J - UBar J) := by
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, euclidCoordCLM_apply, smul_eq_mul]
    rw [Finset.sum_eq_single J]
    · simp
    · intro k _ hkJ; have h0 : (EuclideanSpace.single J (1 : ℝ)).ofLp k = 0 := by simp [hkJ]
      rw [h0, mul_zero]
    · intro hJ; exact absurd (Finset.mem_univ J) hJ
  simp only [add_apply, neg_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    hproj, partialU_apply, partialG_apply]
  have hcomm : (∑ x, ∑ y, gradD x y * (fderiv ℝ (flux x y) U) (EuclideanSpace.single J 1)) =
      ∑ x, ∑ y, (fderiv ℝ (flux x y) U) (EuclideanSpace.single J 1) * gradD x y :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hcomm]
  set S := (∑ Γ, ∑ α, (fderiv ℝ (flux Γ α) U) (EuclideanSpace.single J 1) * gradD Γ α) -
    ∑ Γ, D Γ * (fderiv ℝ (G Γ) U) (EuclideanSpace.single J 1)
  refine ⟨fun h0 ↦ ?_, fun hU ↦ ?_⟩
  · have hlin : aDiag J * (U J - UBar J) = S := by linarith
    calc U J = UBar J + (aDiag J)⁻¹ * (aDiag J * (U J - UBar J)) := by
          rw [← mul_assoc, inv_mul_cancel₀ haJ, one_mul]; ring
      _ = UBar J + (aDiag J)⁻¹ * S := by rw [hlin]
  · have hsub : U J - UBar J = (aDiag J)⁻¹ * S := by linarith
    have hmul : aDiag J * (U J - UBar J) = S := by rw [hsub, ← mul_assoc, mul_inv_cancel₀ haJ]; ring
    linarith

/-- At `(D, gradD) = (0, 0)`, `U = UBar` is the unique solution of the implicit DtP equation. -/
theorem quadDtP_eq_uBar_iff_at_zero (flux : Fin NStar → Fin d → EuclideanSpace ℝ (Fin N) → ℝ)
    (G : Fin NStar → EuclideanSpace ℝ (Fin N) → ℝ)
    {aDiag : Fin N → ℝ} (_ha : ∀ J : Fin N, 0 < aDiag J) (U UBar : EuclideanSpace ℝ (Fin N)) :
    (∀ J : Fin N, U J = UBar J + (aDiag J)⁻¹ *
      ((∑ Γ, ∑ α, partialU flux Γ α U J * (0 : Matrix (Fin NStar) (Fin d) ℝ) Γ α) -
        ∑ Γ, (0 : EuclideanSpace ℝ (Fin NStar)) Γ * partialG G Γ U J)) ↔ U = UBar := by
  simp only [Matrix.zero_apply, PiLp.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero,
    sub_zero, add_zero]
  exact ⟨fun h ↦ by ext J; exact h J, fun h J ↦ by rw [h]⟩

/-! ### Sensitivity matrix, implicit differentiation, and principal-part operator -/

/-- Second-partial Hessian matrix $\partial^2 f / (\partial U_R \partial U_S)$ on
`EuclideanSpace ℝ (Fin N)`. -/
def primalHessian (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (U : EuclideanSpace ℝ (Fin N)) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun R S ↦
    fderiv ℝ (fun V ↦ fderiv ℝ f V (EuclideanSpace.single R 1)) U (EuclideanSpace.single S 1)

/-- Function-level unfolding of `primalHessian`. -/
theorem primalHessian_def (f : EuclideanSpace ℝ (Fin N) → ℝ) :
    primalHessian f = fun U ↦ Matrix.of fun R S ↦
      fderiv ℝ (fun V ↦ fderiv ℝ f V (EuclideanSpace.single R 1)) U
        (EuclideanSpace.single S 1) := by rfl

/-- Entrywise evaluation of `primalHessian`. -/
@[simp, grind =] theorem primalHessian_apply (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (U : EuclideanSpace ℝ (Fin N)) (R S : Fin N) :
    primalHessian f U R S =
      fderiv ℝ (fun V ↦ fderiv ℝ f V (EuclideanSpace.single R 1)) U
        (EuclideanSpace.single S 1) := by rfl

private lemma hasFDerivAt_eval_fderiv {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {U : EuclideanSpace ℝ (Fin N)} (hf : ContDiffAt ℝ 2 f U) (R : Fin N) :
    HasFDerivAt (fun V ↦ fderiv ℝ f V (EuclideanSpace.single R 1))
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single R 1)).comp
        (fderiv ℝ (fderiv ℝ f) U)) U := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) U :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single R 1)).hasFDerivAt.comp U
    hdf.hasFDerivAt

/-- Symmetry of `primalHessian f U` for a $C^2$ function `f` at `U`. -/
theorem isSymm_primalHessian {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {U : EuclideanSpace ℝ (Fin N)} (hf : ContDiffAt ℝ 2 f U) : (primalHessian f U).IsSymm := by
  ext R S
  simp only [Matrix.transpose_apply, primalHessian_apply, (hasFDerivAt_eval_fderiv hf S).fderiv,
    (hasFDerivAt_eval_fderiv hf R).fderiv]
  exact (hf.isSymmSndFDerivAt (by simp)).eq (EuclideanSpace.single R 1) (EuclideanSpace.single S 1)

/-- Dual-weighted Hessian combination matrix
$H_{RS} = \sum_{\Gamma, \alpha} (\nabla D)_{\Gamma \alpha} (H^{\mathcal{F}}_{\Gamma \alpha})_{RS}
- \sum_\Gamma D_\Gamma (H^G_\Gamma)_{RS}$. -/
def dualHessianCombo (HFlux : Fin NStar → Fin d → Matrix (Fin N) (Fin N) ℝ)
    (HG : Fin NStar → Matrix (Fin N) (Fin N) ℝ) (D : EuclideanSpace ℝ (Fin NStar))
    (gradD : Matrix (Fin NStar) (Fin d) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun R S ↦ (∑ Γ, ∑ α, gradD Γ α * HFlux Γ α R S) - ∑ Γ, D Γ * HG Γ R S

/-- Function-level unfolding of `dualHessianCombo`. -/
theorem dualHessianCombo_def (HFlux : Fin NStar → Fin d → Matrix (Fin N) (Fin N) ℝ)
    (HG : Fin NStar → Matrix (Fin N) (Fin N) ℝ) :
    dualHessianCombo HFlux HG = fun D gradD ↦ Matrix.of fun R S ↦
      (∑ Γ, ∑ α, gradD Γ α * HFlux Γ α R S) - ∑ Γ, D Γ * HG Γ R S := by rfl

/-- Entrywise evaluation of `dualHessianCombo`. -/
@[simp, grind =] theorem dualHessianCombo_apply
    (HFlux : Fin NStar → Fin d → Matrix (Fin N) (Fin N) ℝ)
    (HG : Fin NStar → Matrix (Fin N) (Fin N) ℝ) (D : EuclideanSpace ℝ (Fin NStar))
    (gradD : Matrix (Fin NStar) (Fin d) ℝ) (R S : Fin N) :
    dualHessianCombo HFlux HG D gradD R S =
      (∑ Γ, ∑ α, gradD Γ α * HFlux Γ α R S) - ∑ Γ, D Γ * HG Γ R S := by rfl

/-- At `(D, gradD) = (0, 0)`, `dualHessianCombo` vanishes. -/
@[simp] theorem dualHessianCombo_zero (HFlux : Fin NStar → Fin d → Matrix (Fin N) (Fin N) ℝ)
    (HG : Fin NStar → Matrix (Fin N) (Fin N) ℝ) : dualHessianCombo HFlux HG 0 0 = 0 := by
  ext R S; simp

/-- Symmetry of `dualHessianCombo` when each `HFlux Γ α` and `HG Γ` is symmetric. -/
theorem isSymm_dualHessianCombo {HFlux : Fin NStar → Fin d → Matrix (Fin N) (Fin N) ℝ}
    {HG : Fin NStar → Matrix (Fin N) (Fin N) ℝ}
    (hHFlux : ∀ Γ α, (HFlux Γ α).IsSymm) (hHG : ∀ Γ, (HG Γ).IsSymm)
    (D : EuclideanSpace ℝ (Fin NStar)) (gradD : Matrix (Fin NStar) (Fin d) ℝ) :
    (dualHessianCombo HFlux HG D gradD).IsSymm := by
  ext R S
  have h1 : ∀ Γ α, HFlux Γ α S R = HFlux Γ α R S := fun Γ α ↦ (hHFlux Γ α).apply R S
  have h2 : ∀ Γ, HG Γ S R = HG Γ R S := fun Γ ↦ (hHG Γ).apply R S
  simp [h1, h2]

/-- Hermitian symmetry of `dualHessianCombo` over `ℝ` for $C^2$ flux and source maps. -/
theorem isHermitian_dualHessianCombo_primalHessian
    {flux : Fin NStar → Fin d → EuclideanSpace ℝ (Fin N) → ℝ}
    {G : Fin NStar → EuclideanSpace ℝ (Fin N) → ℝ} {U : EuclideanSpace ℝ (Fin N)}
    (hFlux : ∀ Γ α, ContDiffAt ℝ 2 (flux Γ α) U) (hG : ∀ Γ, ContDiffAt ℝ 2 (G Γ) U)
    (D : EuclideanSpace ℝ (Fin NStar)) (gradD : Matrix (Fin NStar) (Fin d) ℝ) :
    (dualHessianCombo (fun Γ α ↦ primalHessian (flux Γ α) U)
      (fun Γ ↦ primalHessian (G Γ) U) D gradD).IsHermitian := by
  simpa [Matrix.IsHermitian, Matrix.IsSymm] using
    isSymm_dualHessianCombo (fun Γ α ↦ isSymm_primalHessian (hFlux Γ α))
      (fun Γ ↦ isSymm_primalHessian (hG Γ)) D gradD

/-- Sensitivity matrix $M_{PS} = \delta_{PS} - (a^{-1})_{PR} H_{RS}$ of the DtP mapping. -/
def sensitivityMatrix (aDiag : Fin N → ℝ)
    (H : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  1 - (Matrix.diagonal aDiag)⁻¹ * H

/-- Function-level unfolding of `sensitivityMatrix`. -/
theorem sensitivityMatrix_def (aDiag : Fin N → ℝ) :
    sensitivityMatrix aDiag = fun H ↦ 1 - (Matrix.diagonal aDiag)⁻¹ * H := by rfl

/-- Pointwise matrix evaluation of `sensitivityMatrix`. -/
@[simp, grind =] theorem sensitivityMatrix_apply (aDiag : Fin N → ℝ)
    (H : Matrix (Fin N) (Fin N) ℝ) :
    sensitivityMatrix aDiag H = 1 - (Matrix.diagonal aDiag)⁻¹ * H := by rfl

/-- At `H = 0`, `sensitivityMatrix aDiag 0` is the identity matrix. -/
theorem sensitivityMatrix_zero (aDiag : Fin N → ℝ) : sensitivityMatrix aDiag 0 = 1 := by
  simp [sensitivityMatrix_apply]

private lemma inv_diagonal_of_pos {aDiag : Fin N → ℝ} (ha : ∀ P : Fin N, 0 < aDiag P) :
    (Matrix.diagonal aDiag)⁻¹ = Matrix.diagonal (fun P ↦ (aDiag P)⁻¹) := by
  let u : (Fin N → ℝ)ˣ :=
    ⟨aDiag, fun P ↦ (aDiag P)⁻¹, by ext P; exact mul_inv_cancel₀ (ha P).ne',
      by ext P; exact inv_mul_cancel₀ (ha P).ne'⟩
  rw [Matrix.inv_diagonal]
  exact congrArg Matrix.diagonal (Ring.inverse_unit u)

/-- Directional derivative vector $\partial U_P / \partial (\nabla D)_{\Lambda \mu}$ of a DtP map
`uQ : Matrix (Fin NStar) (Fin d) ℝ → EuclideanSpace ℝ (Fin N)` at `gradD`. -/
def dtpGradDeriv (uQ : Matrix (Fin NStar) (Fin d) ℝ → EuclideanSpace ℝ (Fin N))
    (gradD : Matrix (Fin NStar) (Fin d) ℝ) (Λ : Fin NStar) (μ : Fin d) (P : Fin N) : ℝ :=
  (fderiv ℝ uQ gradD (Matrix.single Λ μ 1)) P

/-- Function-level unfolding of `dtpGradDeriv`. -/
theorem dtpGradDeriv_def (uQ : Matrix (Fin NStar) (Fin d) ℝ → EuclideanSpace ℝ (Fin N)) :
    dtpGradDeriv uQ = fun gradD Λ μ P ↦ (fderiv ℝ uQ gradD (Matrix.single Λ μ 1)) P := by rfl

/-- Pointwise evaluation of `dtpGradDeriv`. -/
@[simp, grind =] theorem dtpGradDeriv_apply
    (uQ : Matrix (Fin NStar) (Fin d) ℝ → EuclideanSpace ℝ (Fin N))
    (gradD : Matrix (Fin NStar) (Fin d) ℝ) (Λ : Fin NStar) (μ : Fin d) (P : Fin N) :
    dtpGradDeriv uQ gradD Λ μ P = (fderiv ℝ uQ gradD (Matrix.single Λ μ 1)) P := by rfl

private lemma frobInnerCLM_single_apply {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (i : m) (j : n) (M : Matrix m n ℝ) :
    frobInnerCLM (Matrix.single i j 1) M = M i j := by
  rw [frobInnerCLM_apply, Matrix.frobInner_eq_sum, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro r _ hri; exact Finset.sum_eq_zero fun k _ ↦ by simp [hri.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma hasFDerivAt_matrix_entry {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (Q : Matrix m n ℝ) (i : m) (j : n) :
    HasFDerivAt (fun M : Matrix m n ℝ ↦ M i j) (frobInnerCLM (Matrix.single i j 1)) Q := by
  have heq : (fun M : Matrix m n ℝ ↦ M i j) = frobInnerCLM (Matrix.single i j 1) := by
    ext M; exact (frobInnerCLM_single_apply i j M).symm
  rw [heq]; exact (frobInnerCLM (Matrix.single i j 1)).hasFDerivAt

private lemma clm_apply_basis_expand (φ : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)
    (w : EuclideanSpace ℝ (Fin N)) :
    φ w = ∑ S : Fin N, φ (EuclideanSpace.single S 1) * w S := by
  have hw : w = ∑ S : Fin N, w S • EuclideanSpace.single S 1 := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin N) ℝ).sum_repr w).symm
  conv_lhs => rw [hw]
  rw [map_sum]; exact Finset.sum_congr rfl fun S _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

/-- Implicit differentiation identity for the fixed-point DtP equation with respect to
$(\nabla D)_{\Lambda \mu}$. -/
theorem sensitivityMatrix_mulVec_dtpGradDeriv
    {flux : Fin NStar → Fin d → EuclideanSpace ℝ (Fin N) → ℝ}
    {G : Fin NStar → EuclideanSpace ℝ (Fin N) → ℝ} {aDiag : Fin N → ℝ}
    {UBar : EuclideanSpace ℝ (Fin N)} {D : EuclideanSpace ℝ (Fin NStar)}
    {gradD : Matrix (Fin NStar) (Fin d) ℝ}
    {uQ : Matrix (Fin NStar) (Fin d) ℝ → EuclideanSpace ℝ (Fin N)}
    (huQ : DifferentiableAt ℝ uQ gradD)
    (hFlux : ∀ Γ α, ContDiffAt ℝ 2 (flux Γ α) (uQ gradD))
    (hG : ∀ Γ, ContDiffAt ℝ 2 (G Γ) (uQ gradD)) (ha : ∀ P : Fin N, 0 < aDiag P)
    (hEq : ∀ᶠ Q in 𝓝 gradD, ∀ J : Fin N, uQ Q J = quadDtPRhs flux G aDiag UBar (uQ Q) D Q J)
    (Λ : Fin NStar) (μ : Fin d) :
    sensitivityMatrix aDiag
      (dualHessianCombo (fun Γ α ↦ primalHessian (flux Γ α) (uQ gradD))
        (fun Γ ↦ primalHessian (G Γ) (uQ gradD)) D gradD) *ᵥ dtpGradDeriv uQ gradD Λ μ =
      (Matrix.diagonal aDiag)⁻¹ *ᵥ (fun R ↦ partialU flux Λ μ (uQ gradD) R) := by
  ext P
  let E : Matrix (Fin NStar) (Fin d) ℝ := Matrix.single Λ μ 1
  have hLHS : HasFDerivAt (fun Q ↦ uQ Q P)
      ((euclidCoordCLM P).comp (fderiv ℝ uQ gradD)) gradD :=
    (((euclidCoordCLM P).hasFDerivAt (x := uQ gradD)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun V ↦ (euclidCoordCLM_apply P V).symm)).comp
      gradD huQ.hasFDerivAt
  have hFluxTerm : ∀ Γ α, HasFDerivAt (fun Q ↦ partialU flux Γ α (uQ Q) P * Q Γ α)
      (partialU flux Γ α (uQ gradD) P • frobInnerCLM (Matrix.single Γ α 1) +
        gradD Γ α • (((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single P 1)).comp
          (fderiv ℝ (fderiv ℝ (flux Γ α)) (uQ gradD))).comp (fderiv ℝ uQ gradD))) gradD := by
    intro Γ α
    have hp : HasFDerivAt (fun Q ↦ partialU flux Γ α (uQ Q) P)
        ((((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single P 1)).comp
          (fderiv ℝ (fderiv ℝ (flux Γ α)) (uQ gradD))).comp (fderiv ℝ uQ gradD))) gradD :=
      (hasFDerivAt_eval_fderiv (hFlux Γ α) P).comp gradD huQ.hasFDerivAt
    exact hp.fun_mul (hasFDerivAt_matrix_entry gradD Γ α)
  have hGTerm : ∀ Γ, HasFDerivAt (fun Q ↦ D Γ * partialG G Γ (uQ Q) P)
      (D Γ • (((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single P 1)).comp
        (fderiv ℝ (fderiv ℝ (G Γ)) (uQ gradD))).comp (fderiv ℝ uQ gradD))) gradD := by
    intro Γ
    have hp : HasFDerivAt (fun Q ↦ partialG G Γ (uQ Q) P)
        ((((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single P 1)).comp
          (fderiv ℝ (fderiv ℝ (G Γ)) (uQ gradD))).comp (fderiv ℝ uQ gradD))) gradD :=
      (hasFDerivAt_eval_fderiv (hG Γ) P).comp gradD huQ.hasFDerivAt
    exact hp.const_mul (D Γ)
  have hRHS_inner :=
    (HasFDerivAt.fun_sum (u := Finset.univ) fun Γ _ ↦
      HasFDerivAt.fun_sum (u := Finset.univ) fun α _ ↦ hFluxTerm Γ α).sub
      (HasFDerivAt.fun_sum (u := Finset.univ) fun Γ _ ↦ hGTerm Γ)
  have hRHS : HasFDerivAt (fun Q ↦ quadDtPRhs flux G aDiag UBar (uQ Q) D Q P)
      ((aDiag P)⁻¹ • ((∑ Γ, ∑ α,
          (partialU flux Γ α (uQ gradD) P • frobInnerCLM (Matrix.single Γ α 1) +
            gradD Γ α • (((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single P 1)).comp
              (fderiv ℝ (fderiv ℝ (flux Γ α)) (uQ gradD))).comp (fderiv ℝ uQ gradD)))) -
        ∑ Γ, D Γ • (((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single P 1)).comp
          (fderiv ℝ (fderiv ℝ (G Γ)) (uQ gradD))).comp (fderiv ℝ uQ gradD)))) gradD :=
    (hRHS_inner.const_mul (aDiag P)⁻¹).const_add (UBar P)
  have hev : (fun Q ↦ uQ Q P) =ᶠ[𝓝 gradD] (fun Q ↦ quadDtPRhs flux G aDiag UBar (uQ Q) D Q P) :=
    hEq.mono fun Q hQ ↦ hQ P
  have happly := DFunLike.congr_fun ((hLHS.congr_of_eventuallyEq hev.symm).unique hRHS) E
  have hLHS_eval : ((euclidCoordCLM P).comp (fderiv ℝ uQ gradD)) E = dtpGradDeriv uQ gradD Λ μ P :=
    by simp [E, euclidCoordCLM_apply, dtpGradDeriv_apply]
  have hChainFlux : ∀ Γ α,
      (((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single P 1)).comp
        (fderiv ℝ (fderiv ℝ (flux Γ α)) (uQ gradD))).comp (fderiv ℝ uQ gradD)) E =
        ∑ S : Fin N, primalHessian (flux Γ α) (uQ gradD) P S * dtpGradDeriv uQ gradD Λ μ S := by
    intro Γ α
    change ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single P 1)).comp
      (fderiv ℝ (fderiv ℝ (flux Γ α)) (uQ gradD))) (fderiv ℝ uQ gradD E) = _
    rw [clm_apply_basis_expand]
    exact Finset.sum_congr rfl fun S _ ↦ by
      rw [primalHessian_apply, (hasFDerivAt_eval_fderiv (hFlux Γ α) P).fderiv]; rfl
  have hChainG : ∀ Γ,
      (((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single P 1)).comp
        (fderiv ℝ (fderiv ℝ (G Γ)) (uQ gradD))).comp (fderiv ℝ uQ gradD)) E =
        ∑ S : Fin N, primalHessian (G Γ) (uQ gradD) P S * dtpGradDeriv uQ gradD Λ μ S := by
    intro Γ
    change ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single P 1)).comp
      (fderiv ℝ (fderiv ℝ (G Γ)) (uQ gradD))) (fderiv ℝ uQ gradD E) = _
    rw [clm_apply_basis_expand]
    exact Finset.sum_congr rfl fun S _ ↦ by
      rw [primalHessian_apply, (hasFDerivAt_eval_fderiv (hG Γ) P).fderiv]; rfl
  have hDelta : (∑ Γ, ∑ α, partialU flux Γ α (uQ gradD) P *
      frobInnerCLM (Matrix.single Γ α 1) E) = partialU flux Λ μ (uQ gradD) P := by
    simp_rw [frobInnerCLM_single_apply]
    rw [Finset.sum_eq_single Λ]
    · rw [Finset.sum_eq_single μ]
      · simp [E]
      · intro α _ hαμ; simp [E, hαμ.symm]
      · intro hμ; exact absurd (Finset.mem_univ μ) hμ
    · intro Γ _ hΓΛ; exact Finset.sum_eq_zero fun α _ ↦ by simp [E, hΓΛ.symm]
    · intro hΛ; exact absurd (Finset.mem_univ Λ) hΛ
  rw [hLHS_eval] at happly
  simp only [smul_apply, sub_apply, FunLike.coe_sum, Finset.sum_apply,
    add_apply, smul_eq_mul, Finset.sum_add_distrib, hDelta, hChainFlux, hChainG] at happly
  set H := dualHessianCombo (fun Γ α ↦ primalHessian (flux Γ α) (uQ gradD))
    (fun Γ ↦ primalHessian (G Γ) (uQ gradD)) D gradD
  have hHsum : (∑ Γ, ∑ α, gradD Γ α *
        ∑ S, primalHessian (flux Γ α) (uQ gradD) P S * dtpGradDeriv uQ gradD Λ μ S) -
      (∑ Γ, D Γ * ∑ S, primalHessian (G Γ) (uQ gradD) P S * dtpGradDeriv uQ gradD Λ μ S) =
      ∑ S : Fin N, H P S * dtpGradDeriv uQ gradD Λ μ S := by
    simp only [H, dualHessianCombo_apply, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul,
      Finset.mul_sum, mul_assoc]
    congr 1
    · conv_rhs =>
        rw [Finset.sum_comm]
        arg 2; ext Γ; rw [Finset.sum_comm]
    · exact Finset.sum_comm
  have hmv : (sensitivityMatrix aDiag H *ᵥ dtpGradDeriv uQ gradD Λ μ) P =
      dtpGradDeriv uQ gradD Λ μ P -
        ∑ S : Fin N, (aDiag P)⁻¹ * H P S * dtpGradDeriv uQ gradD Λ μ S := by
    have hsub : sensitivityMatrix aDiag H *ᵥ dtpGradDeriv uQ gradD Λ μ =
        dtpGradDeriv uQ gradD Λ μ -
          (Matrix.diagonal (fun Q ↦ (aDiag Q)⁻¹) * H) *ᵥ dtpGradDeriv uQ gradD Λ μ := by
      rw [sensitivityMatrix_apply, inv_diagonal_of_pos ha, Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [hsub, Pi.sub_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_mul]
  rw [hmv, inv_diagonal_of_pos ha, Matrix.mulVec_diagonal]
  have hdiagH : (∑ S : Fin N, (aDiag P)⁻¹ * H P S * dtpGradDeriv uQ gradD Λ μ S) =
      (aDiag P)⁻¹ * ∑ S : Fin N, H P S * dtpGradDeriv uQ gradD Λ μ S := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S _ ↦ by ring
  rw [add_sub_assoc, hHsum, mul_add] at happly
  linarith [happly, hdiagH]

/-- Explicit solved formula $M^{-1} a^{-1} \nabla_U \mathcal{F}_{\Lambda \mu}$ for the DtP gradient
derivative whenever `IsUnit (sensitivityMatrix aDiag H)`. -/
theorem dtpGradDeriv_eq_sensitivityMatrix_inv_mulVec
    {flux : Fin NStar → Fin d → EuclideanSpace ℝ (Fin N) → ℝ}
    {G : Fin NStar → EuclideanSpace ℝ (Fin N) → ℝ} {aDiag : Fin N → ℝ}
    {UBar : EuclideanSpace ℝ (Fin N)} {D : EuclideanSpace ℝ (Fin NStar)}
    {gradD : Matrix (Fin NStar) (Fin d) ℝ}
    {uQ : Matrix (Fin NStar) (Fin d) ℝ → EuclideanSpace ℝ (Fin N)}
    (huQ : DifferentiableAt ℝ uQ gradD)
    (hFlux : ∀ Γ α, ContDiffAt ℝ 2 (flux Γ α) (uQ gradD))
    (hG : ∀ Γ, ContDiffAt ℝ 2 (G Γ) (uQ gradD)) (ha : ∀ P : Fin N, 0 < aDiag P)
    (hEq : ∀ᶠ Q in 𝓝 gradD, ∀ J : Fin N, uQ Q J = quadDtPRhs flux G aDiag UBar (uQ Q) D Q J)
    (hUnit : IsUnit (sensitivityMatrix aDiag
      (dualHessianCombo (fun Γ α ↦ primalHessian (flux Γ α) (uQ gradD))
        (fun Γ ↦ primalHessian (G Γ) (uQ gradD)) D gradD)))
    (Λ : Fin NStar) (μ : Fin d) :
    dtpGradDeriv uQ gradD Λ μ =
      (sensitivityMatrix aDiag
        (dualHessianCombo (fun Γ α ↦ primalHessian (flux Γ α) (uQ gradD))
          (fun Γ ↦ primalHessian (G Γ) (uQ gradD)) D gradD))⁻¹ *ᵥ
        ((Matrix.diagonal aDiag)⁻¹ *ᵥ (fun R ↦ partialU flux Λ μ (uQ gradD) R)) := by
  set M := sensitivityMatrix aDiag
    (dualHessianCombo (fun Γ α ↦ primalHessian (flux Γ α) (uQ gradD))
      (fun Γ ↦ primalHessian (G Γ) (uQ gradD)) D gradD)
  have hmul := sensitivityMatrix_mulVec_dtpGradDeriv huQ hFlux hG ha hEq Λ μ
  have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det M).mp hUnit)
  rw [← Matrix.one_mulVec (dtpGradDeriv uQ gradD Λ μ), ← hinv, ← Matrix.mulVec_mulVec, hmul]

/-- Fourth-order principal-part operator $\mathbb{A}$ of the linearized dual conservation-source
system on `Matrix (Fin d) (Fin NStar) ℝ` (indexed by space-time covector `Fin d` and equation
index `Fin NStar` for direct compatibility with `Matrix.acousticSymbol` and ellipticity classes). -/
def dualEllipticityOp (flux : Fin NStar → Fin d → EuclideanSpace ℝ (Fin N) → ℝ)
    (aDiag : Fin N → ℝ) (H : Matrix (Fin N) (Fin N) ℝ) (U : EuclideanSpace ℝ (Fin N)) :
    Matrix (Fin d) (Fin NStar) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin NStar) ℝ where
  toFun ξ := Matrix.of fun α Γ ↦
    ∑ Λ : Fin NStar, ∑ μ : Fin d,
      (∑ P : Fin N, ∑ R : Fin N, partialU flux Γ α U P *
        ((sensitivityMatrix aDiag H)⁻¹ * (Matrix.diagonal aDiag)⁻¹) P R *
        partialU flux Λ μ U R) * ξ μ Λ
  map_add' _ _ := by ext; simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext; simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Entrywise evaluation of `dualEllipticityOp`. -/
@[simp, grind =] theorem dualEllipticityOp_apply
    (flux : Fin NStar → Fin d → EuclideanSpace ℝ (Fin N) → ℝ) (aDiag : Fin N → ℝ)
    (H : Matrix (Fin N) (Fin N) ℝ) (U : EuclideanSpace ℝ (Fin N))
    (ξ : Matrix (Fin d) (Fin NStar) ℝ) (α : Fin d) (Γ : Fin NStar) :
    dualEllipticityOp flux aDiag H U ξ α Γ =
      ∑ Λ : Fin NStar, ∑ μ : Fin d,
        (∑ P : Fin N, ∑ R : Fin N, partialU flux Γ α U P *
          ((sensitivityMatrix aDiag H)⁻¹ * (Matrix.diagonal aDiag)⁻¹) P R *
          partialU flux Λ μ U R) * ξ μ Λ := by rfl

/-- Symmetric part $\mathbb{A}^{(\mathrm{sym})}$ of the dual principal-part operator on
`Matrix (Fin d) (Fin NStar) ℝ`. -/
def dualEllipticitySymOp (flux : Fin NStar → Fin d → EuclideanSpace ℝ (Fin N) → ℝ)
    (aDiag : Fin N → ℝ) (H : Matrix (Fin N) (Fin N) ℝ) (U : EuclideanSpace ℝ (Fin N)) :
    Matrix (Fin d) (Fin NStar) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin NStar) ℝ where
  toFun ξ := Matrix.of fun α Γ ↦
    ∑ Λ : Fin NStar, ∑ μ : Fin d,
      (∑ P : Fin N, ∑ R : Fin N, partialU flux Γ α U P *
        ((1 / 2 : ℝ) * (((sensitivityMatrix aDiag H)⁻¹ * (Matrix.diagonal aDiag)⁻¹) P R +
          ((sensitivityMatrix aDiag H)⁻¹ * (Matrix.diagonal aDiag)⁻¹) R P)) *
        partialU flux Λ μ U R) * ξ μ Λ
  map_add' _ _ := by ext; simp [mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext; simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Entrywise evaluation of `dualEllipticitySymOp`. -/
@[simp, grind =] theorem dualEllipticitySymOp_apply
    (flux : Fin NStar → Fin d → EuclideanSpace ℝ (Fin N) → ℝ) (aDiag : Fin N → ℝ)
    (H : Matrix (Fin N) (Fin N) ℝ) (U : EuclideanSpace ℝ (Fin N))
    (ξ : Matrix (Fin d) (Fin NStar) ℝ) (α : Fin d) (Γ : Fin NStar) :
    dualEllipticitySymOp flux aDiag H U ξ α Γ =
      ∑ Λ : Fin NStar, ∑ μ : Fin d,
        (∑ P : Fin N, ∑ R : Fin N, partialU flux Γ α U P *
          ((1 / 2 : ℝ) * (((sensitivityMatrix aDiag H)⁻¹ * (Matrix.diagonal aDiag)⁻¹) P R +
            ((sensitivityMatrix aDiag H)⁻¹ * (Matrix.diagonal aDiag)⁻¹) R P)) *
          partialU flux Λ μ U R) * ξ μ Λ := by rfl

/-- Explicit entry formula for `Matrix.acousticSymbol` applied to `dualEllipticityOp`. -/
theorem acousticSymbol_dualEllipticityOp_apply
    (flux : Fin NStar → Fin d → EuclideanSpace ℝ (Fin N) → ℝ) (aDiag : Fin N → ℝ)
    (H : Matrix (Fin N) (Fin N) ℝ) (U : EuclideanSpace ℝ (Fin N))
    (n : EuclideanSpace ℝ (Fin d)) (Γ Λ : Fin NStar) :
    Matrix.acousticSymbol (dualEllipticityOp flux aDiag H U) n Γ Λ =
      ∑ α : Fin d, ∑ μ : Fin d,
        (∑ P : Fin N, ∑ R : Fin N, partialU flux Γ α U P *
          ((sensitivityMatrix aDiag H)⁻¹ * (Matrix.diagonal aDiag)⁻¹) P R *
          partialU flux Λ μ U R) * n α * n μ := by
  rw [Matrix.acousticSymbol_apply_eq_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [dualEllipticityOp_apply, Finset.mul_sum, Finset.sum_eq_single Λ]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    simp only [Matrix.euclideanOuterProd_apply, PiLp.single_apply, ite_true, mul_one]; ring
  · intro Δ _ hΔΛ; rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun _ _ ↦ by simp [Matrix.euclideanOuterProd_apply, hΔΛ]
  · intro hΛ; exact absurd (Finset.mem_univ Λ) hΛ

/-! ### Base-state and local neighborhood degenerate ellipticity -/

/-- Degenerate ellipticity (positive semi-definiteness) of a fourth-order constitutive linear map
`𝒜 : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ` on the full matrix space `Matrix I J ℝ`. -/
def IsDegenerateElliptic {I J : Type*} [Fintype I] [Fintype J]
    (𝒜 : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ) : Prop :=
  ∀ ξ : Matrix I J ℝ, 0 ≤ Matrix.frobInner ξ (𝒜 ξ)

/-- Function-level unfolding of `IsDegenerateElliptic`. -/
theorem isDegenerateElliptic_def {I J : Type*} [Fintype I] [Fintype J] :
    IsDegenerateElliptic (I := I) (J := J) =
      fun 𝒜 ↦ ∀ ξ : Matrix I J ℝ, 0 ≤ Matrix.frobInner ξ (𝒜 ξ) := by rfl

/-- Equivalence characterization of `IsDegenerateElliptic`. -/
@[grind =] theorem isDegenerateElliptic_iff {I J : Type*} [Fintype I] [Fintype J]
    {𝒜 : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ} :
    IsDegenerateElliptic 𝒜 ↔ ∀ ξ : Matrix I J ℝ, 0 ≤ Matrix.frobInner ξ (𝒜 ξ) := by rfl

private def fluxContract (flux : Fin NStar → Fin d → EuclideanSpace ℝ (Fin N) → ℝ)
    (U : EuclideanSpace ℝ (Fin N)) (ξ : Matrix (Fin d) (Fin NStar) ℝ) : Fin N → ℝ :=
  fun P ↦ ∑ Γ : Fin NStar, ∑ α : Fin d, partialU flux Γ α U P * ξ α Γ

private lemma dualCore_entry_eq (flux : Fin NStar → Fin d → EuclideanSpace ℝ (Fin N) → ℝ)
    (K : Matrix (Fin N) (Fin N) ℝ) (U : EuclideanSpace ℝ (Fin N))
    (η : Matrix (Fin d) (Fin NStar) ℝ) (α : Fin d) (Γ : Fin NStar) :
    (∑ Λ : Fin NStar, ∑ μ : Fin d,
      (∑ P : Fin N, ∑ R : Fin N, partialU flux Γ α U P * K P R * partialU flux Λ μ U R) *
        η μ Λ) =
      ∑ P : Fin N, partialU flux Γ α U P * (K *ᵥ fluxContract flux U η) P := by
  have hinner : ∀ P : Fin N, (K *ᵥ fluxContract flux U η) P =
      ∑ Λ : Fin NStar, ∑ μ : Fin d, (∑ R : Fin N, K P R * partialU flux Λ μ U R) * η μ Λ := by
    intro P
    simp only [Matrix.mulVec, dotProduct, fluxContract, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun Λ _ ↦ ?_
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    exact Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun R _ ↦ by ring
  simp_rw [hinner, Finset.sum_mul, Finset.mul_sum]
  conv_rhs =>
    rw [Finset.sum_comm]
    arg 2; ext Λ; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun Λ _ ↦ Finset.sum_congr rfl fun μ _ ↦
    Finset.sum_congr rfl fun P _ ↦ Finset.sum_congr rfl fun R _ ↦ by ring

private lemma frobInner_dualEllipticityOp_eq
    (flux : Fin NStar → Fin d → EuclideanSpace ℝ (Fin N) → ℝ) (aDiag : Fin N → ℝ)
    (H : Matrix (Fin N) (Fin N) ℝ) (U : EuclideanSpace ℝ (Fin N))
    (ξ η : Matrix (Fin d) (Fin NStar) ℝ) :
    Matrix.frobInner ξ (dualEllipticityOp flux aDiag H U η) =
      fluxContract flux U ξ ⬝ᵥ
        (((sensitivityMatrix aDiag H)⁻¹ * (Matrix.diagonal aDiag)⁻¹) *ᵥ
          fluxContract flux U η) := by
  set w := ((sensitivityMatrix aDiag H)⁻¹ * (Matrix.diagonal aDiag)⁻¹) *ᵥ fluxContract flux U η
  have hentry : ∀ α Γ, dualEllipticityOp flux aDiag H U η α Γ =
      ∑ P : Fin N, partialU flux Γ α U P * w P := fun α Γ ↦ by
    rw [dualEllipticityOp_apply]; exact dualCore_entry_eq _ _ _ _ _ _
  rw [Matrix.frobInner_eq_sum, dotProduct]
  simp_rw [hentry, Finset.mul_sum, fluxContract, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  refine (Finset.sum_congr rfl fun Γ _ ↦ ?_).trans
    (Finset.sum_comm (s := Finset.univ) (t := Finset.univ))
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  exact Finset.sum_congr rfl fun P _ ↦ Finset.sum_congr rfl fun α _ ↦ by ring

/-- Quadratic forms of `dualEllipticitySymOp` and `dualEllipticityOp` coincide for all `ξ`. -/
theorem frobInner_dualEllipticitySymOp_eq
    (flux : Fin NStar → Fin d → EuclideanSpace ℝ (Fin N) → ℝ) (aDiag : Fin N → ℝ)
    (H : Matrix (Fin N) (Fin N) ℝ) (U : EuclideanSpace ℝ (Fin N))
    (ξ : Matrix (Fin d) (Fin NStar) ℝ) :
    Matrix.frobInner ξ (dualEllipticitySymOp flux aDiag H U ξ) =
      Matrix.frobInner ξ (dualEllipticityOp flux aDiag H U ξ) := by
  set K := (sensitivityMatrix aDiag H)⁻¹ * (Matrix.diagonal aDiag)⁻¹
  set v := fluxContract flux U ξ
  set Ksym : Matrix (Fin N) (Fin N) ℝ := (1 / 2 : ℝ) • (K + Kᵀ)
  have hentry : ∀ α Γ, dualEllipticitySymOp flux aDiag H U ξ α Γ =
      ∑ P : Fin N, partialU flux Γ α U P * (Ksym *ᵥ v) P := fun α Γ ↦ by
    rw [dualEllipticitySymOp_apply]; exact dualCore_entry_eq flux Ksym U ξ α Γ
  have hL : Matrix.frobInner ξ (dualEllipticitySymOp flux aDiag H U ξ) = v ⬝ᵥ (Ksym *ᵥ v) := by
    rw [Matrix.frobInner_eq_sum, dotProduct]
    simp_rw [hentry, Finset.mul_sum, v, fluxContract, Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine (Finset.sum_congr rfl fun Γ _ ↦ ?_).trans
      (Finset.sum_comm (s := Finset.univ) (t := Finset.univ))
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    exact Finset.sum_congr rfl fun P _ ↦ Finset.sum_congr rfl fun α _ ↦ by ring
  rw [hL, frobInner_dualEllipticityOp_eq]
  change v ⬝ᵥ (Ksym *ᵥ v) = v ⬝ᵥ (K *ᵥ v)
  simp only [Ksym, dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, smul_eq_mul, Finset.mul_sum]
  have hsplit : ∀ P : Fin N,
      (∑ R : Fin N, v P * (1 / 2 * (K P R + K R P) * v R)) =
        (∑ R : Fin N, (1 / 2) * (v P * K P R * v R)) +
          ∑ R : Fin N, (1 / 2) * (v P * K R P * v R) := fun P ↦ by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun R _ ↦ by ring
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap : (∑ P : Fin N, ∑ R : Fin N, (1 / 2 : ℝ) * (v P * K R P * v R)) =
      ∑ P : Fin N, ∑ R : Fin N, (1 / 2 : ℝ) * (v P * K P R * v R) := by
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hswap, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun P _ ↦ by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun R _ ↦ by ring

/-- Explicit base-state formula for `dualEllipticityOp` at `(D, gradD) = (0, 0)` (`H = 0`). -/
theorem dualEllipticityOp_zero_apply
    (flux : Fin NStar → Fin d → EuclideanSpace ℝ (Fin N) → ℝ)
    {aDiag : Fin N → ℝ} (ha : ∀ P : Fin N, 0 < aDiag P)
    (UBar : EuclideanSpace ℝ (Fin N)) (ξ : Matrix (Fin d) (Fin NStar) ℝ)
    (α : Fin d) (Γ : Fin NStar) :
    dualEllipticityOp flux aDiag 0 UBar ξ α Γ =
      ∑ Λ : Fin NStar, ∑ μ : Fin d,
        (∑ P : Fin N, (aDiag P)⁻¹ * partialU flux Γ α UBar P * partialU flux Λ μ UBar P) *
          ξ μ Λ := by
  rw [dualEllipticityOp_apply, sensitivityMatrix_zero, inv_one, Matrix.one_mul,
    inv_diagonal_of_pos ha]
  refine Finset.sum_congr rfl fun Λ _ ↦ Finset.sum_congr rfl fun μ _ ↦ congrArg (· * ξ μ Λ) ?_
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [Finset.sum_eq_single P]
  · simp [mul_comm, mul_left_comm]
  · intro R _ hRP; simp [hRP.symm]
  · intro hP; exact absurd (Finset.mem_univ P) hP

/-- Frobenius self-adjointness of the base-state operator `dualEllipticityOp flux aDiag 0 UBar`. -/
theorem frobInner_dualEllipticityOp_zero_comm
    (flux : Fin NStar → Fin d → EuclideanSpace ℝ (Fin N) → ℝ)
    {aDiag : Fin N → ℝ} (ha : ∀ P : Fin N, 0 < aDiag P)
    (UBar : EuclideanSpace ℝ (Fin N)) (ξ η : Matrix (Fin d) (Fin NStar) ℝ) :
    Matrix.frobInner ξ (dualEllipticityOp flux aDiag 0 UBar η) =
      Matrix.frobInner (dualEllipticityOp flux aDiag 0 UBar ξ) η := by
  rw [Matrix.frobInner_comm (dualEllipticityOp flux aDiag 0 UBar ξ) η,
    frobInner_dualEllipticityOp_eq, frobInner_dualEllipticityOp_eq, sensitivityMatrix_zero,
    inv_one, Matrix.one_mul, inv_diagonal_of_pos ha]
  simp only [Matrix.mulVec_diagonal, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Base-state degenerate ellipticity at `(D, gradD) = (0, 0)` for positive `aDiag`. -/
theorem frobInner_dualEllipticityOp_zero_nonneg
    (flux : Fin NStar → Fin d → EuclideanSpace ℝ (Fin N) → ℝ)
    {aDiag : Fin N → ℝ} (ha : ∀ P : Fin N, 0 < aDiag P)
    (UBar : EuclideanSpace ℝ (Fin N)) (ξ : Matrix (Fin d) (Fin NStar) ℝ) :
    0 ≤ Matrix.frobInner ξ (dualEllipticityOp flux aDiag 0 UBar ξ) := by
  rw [frobInner_dualEllipticityOp_eq, sensitivityMatrix_zero, inv_one, Matrix.one_mul,
    inv_diagonal_of_pos ha]
  simp only [Matrix.mulVec_diagonal, dotProduct]
  refine Finset.sum_nonneg fun P _ ↦ ?_
  have hpos : 0 ≤ (aDiag P)⁻¹ := inv_nonneg.mpr (ha P).le
  nlinarith [sq_nonneg (fluxContract flux UBar ξ P)]

/-- `IsDegenerateElliptic` holds for `dualEllipticityOp flux aDiag 0 UBar` when `aDiag > 0`. -/
theorem isDegenerateElliptic_dualEllipticityOp_zero
    (flux : Fin NStar → Fin d → EuclideanSpace ℝ (Fin N) → ℝ)
    {aDiag : Fin N → ℝ} (ha : ∀ P : Fin N, 0 < aDiag P) (UBar : EuclideanSpace ℝ (Fin N)) :
    IsDegenerateElliptic (dualEllipticityOp flux aDiag 0 UBar) :=
  frobInner_dualEllipticityOp_zero_nonneg flux ha UBar

/-- Factorization `Matrix.diagonal aDiag * sensitivityMatrix aDiag H = Matrix.diagonal aDiag - H`
when all `aDiag P` are positive. -/
theorem diagonal_mul_sensitivityMatrix {aDiag : Fin N → ℝ}
    (ha : ∀ P : Fin N, 0 < aDiag P) (H : Matrix (Fin N) (Fin N) ℝ) :
    Matrix.diagonal aDiag * sensitivityMatrix aDiag H = Matrix.diagonal aDiag - H := by
  have hmul : Matrix.diagonal aDiag * (Matrix.diagonal aDiag)⁻¹ = 1 := by
    rw [inv_diagonal_of_pos ha, Matrix.diagonal_mul_diagonal]
    have h1 : (fun P ↦ aDiag P * (aDiag P)⁻¹) = fun _ ↦ (1 : ℝ) := by
      ext P; exact mul_inv_cancel₀ (ha P).ne'
    rw [h1, Matrix.diagonal_one]
  rw [sensitivityMatrix_apply, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hmul,
    Matrix.one_mul]

/-- Symmetry of `Matrix.diagonal aDiag - H` when `H` is symmetric. -/
theorem isSymm_diagonal_sub (aDiag : Fin N → ℝ) {H : Matrix (Fin N) (Fin N) ℝ}
    (hSym : H.IsSymm) : (Matrix.diagonal aDiag - H).IsSymm :=
  (Matrix.isSymm_diagonal aDiag).sub hSym

private lemma inv_diagonal_mul_self {aDiag : Fin N → ℝ} (ha : ∀ P : Fin N, 0 < aDiag P) :
    (Matrix.diagonal aDiag)⁻¹ * Matrix.diagonal aDiag = 1 := by
  rw [inv_diagonal_of_pos ha, Matrix.diagonal_mul_diagonal]
  have h1 : (fun P ↦ (aDiag P)⁻¹ * aDiag P) = fun _ ↦ (1 : ℝ) := by
    ext P; exact inv_mul_cancel₀ (ha P).ne'
  rw [h1, Matrix.diagonal_one]

/-- Key algebraic positivity theorem: if `aDiag > 0`, `H` is symmetric, and `sensitivityMatrix`
has positive-definite quadratic form, then `Matrix.diagonal aDiag - H` is `Matrix.PosDef`. -/
theorem posDef_diagonal_sub_of_sensitivityMatrix_pos {aDiag : Fin N → ℝ}
    (ha : ∀ P : Fin N, 0 < aDiag P) {H : Matrix (Fin N) (Fin N) ℝ} (hSym : H.IsSymm)
    (hM : ∀ v : Fin N → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (sensitivityMatrix aDiag H *ᵥ v)) :
    (Matrix.diagonal aDiag - H).PosDef := by
  have hHerm : (Matrix.diagonal aDiag - H).IsHermitian := by
    simpa [Matrix.IsHermitian, Matrix.IsSymm] using isSymm_diagonal_sub aDiag hSym
  rw [hHerm.posDef_iff_eigenvalues_pos]
  intro i
  set u := hHerm.eigenvectorBasis i
  set v : Fin N → ℝ := u.ofLp
  have hu_norm : ‖u‖ = 1 := hHerm.eigenvectorBasis.orthonormal.1 i
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hu0 : u = 0 := by ext P; exact congrFun hv0 P
    simp [hu0] at hu_norm
  have hMv : sensitivityMatrix aDiag H *ᵥ v =
      hHerm.eigenvalues i • ((Matrix.diagonal aDiag)⁻¹ *ᵥ v) := by
    calc sensitivityMatrix aDiag H *ᵥ v
        = ((Matrix.diagonal aDiag)⁻¹ * (Matrix.diagonal aDiag * sensitivityMatrix aDiag H)) *ᵥ v :=
          by rw [← Matrix.mul_assoc, inv_diagonal_mul_self ha, Matrix.one_mul]
      _ = (Matrix.diagonal aDiag)⁻¹ *ᵥ ((Matrix.diagonal aDiag - H) *ᵥ v) := by
          rw [diagonal_mul_sensitivityMatrix ha H, Matrix.mulVec_mulVec]
      _ = hHerm.eigenvalues i • ((Matrix.diagonal aDiag)⁻¹ *ᵥ v) := by
          rw [hHerm.mulVec_eigenvectorBasis i, Matrix.mulVec_smul]
  have hposM : 0 < v ⬝ᵥ (sensitivityMatrix aDiag H *ᵥ v) := hM v hv_ne
  rw [hMv, dotProduct_smul, smul_eq_mul, inv_diagonal_of_pos ha] at hposM
  obtain ⟨P₀, hP₀⟩ : ∃ P₀ : Fin N, v P₀ ≠ 0 := Function.ne_iff.mp hv_ne
  have hquad : 0 < v ⬝ᵥ (Matrix.diagonal (fun P ↦ (aDiag P)⁻¹) *ᵥ v) := by
    simp only [Matrix.mulVec_diagonal, dotProduct]
    refine Finset.sum_pos' (fun P _ ↦ ?_) ⟨P₀, Finset.mem_univ P₀, ?_⟩
    · have hp : 0 ≤ (aDiag P)⁻¹ := inv_nonneg.mpr (ha P).le
      nlinarith [sq_nonneg (v P)]
    · have hp := mul_pos (inv_pos.mpr (ha P₀)) (sq_pos_of_ne_zero hP₀)
      linarith
  by_contra! hle
  nlinarith

/-- Invertibility of `sensitivityMatrix aDiag H` when `aDiag > 0`, `H.IsSymm`, and `M` has
positive-definite quadratic form. -/
theorem isUnit_sensitivityMatrix_of_pos {aDiag : Fin N → ℝ}
    (ha : ∀ P : Fin N, 0 < aDiag P) {H : Matrix (Fin N) (Fin N) ℝ} (hSym : H.IsSymm)
    (hM : ∀ v : Fin N → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (sensitivityMatrix aDiag H *ᵥ v)) :
    IsUnit (sensitivityMatrix aDiag H) := by
  have hUnitS : IsUnit (Matrix.diagonal aDiag - H) :=
    (posDef_diagonal_sub_of_sensitivityMatrix_pos ha hSym hM).isUnit
  let uAinv : (Matrix (Fin N) (Fin N) ℝ)ˣ :=
    ⟨(Matrix.diagonal aDiag)⁻¹, Matrix.diagonal aDiag, inv_diagonal_mul_self ha, by
      rw [inv_diagonal_of_pos ha, Matrix.diagonal_mul_diagonal]
      have h1 : (fun P ↦ aDiag P * (aDiag P)⁻¹) = fun _ ↦ (1 : ℝ) := by
        ext P; exact mul_inv_cancel₀ (ha P).ne'
      rw [h1, Matrix.diagonal_one]⟩
  have heq : (uAinv : Matrix (Fin N) (Fin N) ℝ) * (Matrix.diagonal aDiag - H) =
      sensitivityMatrix aDiag H := by
    rw [← diagonal_mul_sensitivityMatrix ha H, ← Matrix.mul_assoc, inv_diagonal_mul_self ha,
      Matrix.one_mul]
  rw [← heq]
  exact uAinv.isUnit.mul hUnitS

/-- Identity `(sensitivityMatrix aDiag H)⁻¹ * (Matrix.diagonal aDiag)⁻¹ =
(Matrix.diagonal aDiag - H)⁻¹` under positive-definite `sensitivityMatrix`. -/
theorem sensitivityMatrix_inv_mul_diagonal_inv {aDiag : Fin N → ℝ}
    (ha : ∀ P : Fin N, 0 < aDiag P) {H : Matrix (Fin N) (Fin N) ℝ} (hSym : H.IsSymm)
    (hM : ∀ v : Fin N → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (sensitivityMatrix aDiag H *ᵥ v)) :
    (sensitivityMatrix aDiag H)⁻¹ * (Matrix.diagonal aDiag)⁻¹ =
      (Matrix.diagonal aDiag - H)⁻¹ := by
  set A := Matrix.diagonal aDiag
  set M := sensitivityMatrix aDiag H
  set S := A - H
  have hUnitM := isUnit_sensitivityMatrix_of_pos ha hSym hM
  have hUnitS := (posDef_diagonal_sub_of_sensitivityMatrix_pos ha hSym hM).isUnit
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det M).mp hUnitM)
  have hAA : A * A⁻¹ = 1 := by
    rw [inv_diagonal_of_pos ha, Matrix.diagonal_mul_diagonal]
    have h1 : (fun P ↦ aDiag P * (aDiag P)⁻¹) = fun _ ↦ (1 : ℝ) := by
      ext P; exact mul_inv_cancel₀ (ha P).ne'
    rw [h1, Matrix.diagonal_one]
  have hSS : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det S).mp hUnitS)
  have hprod : S * (M⁻¹ * A⁻¹) = 1 := by
    calc S * (M⁻¹ * A⁻¹) = (A * M) * (M⁻¹ * A⁻¹) := by rw [diagonal_mul_sensitivityMatrix ha H]
      _ = A * ((M * M⁻¹) * A⁻¹) := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hMM, Matrix.one_mul, hAA]
  calc M⁻¹ * A⁻¹ = (S⁻¹ * S) * (M⁻¹ * A⁻¹) := by rw [hSS, Matrix.one_mul]
    _ = S⁻¹ * (S * (M⁻¹ * A⁻¹)) := by rw [Matrix.mul_assoc]
    _ = S⁻¹ := by rw [hprod, Matrix.mul_one]

/-- `(sensitivityMatrix aDiag H)⁻¹ * (Matrix.diagonal aDiag)⁻¹` is symmetric and `Matrix.PosDef`. -/
theorem posDef_sensitivityMatrix_inv_mul_diagonal_inv {aDiag : Fin N → ℝ}
    (ha : ∀ P : Fin N, 0 < aDiag P) {H : Matrix (Fin N) (Fin N) ℝ} (hSym : H.IsSymm)
    (hM : ∀ v : Fin N → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (sensitivityMatrix aDiag H *ᵥ v)) :
    ((sensitivityMatrix aDiag H)⁻¹ * (Matrix.diagonal aDiag)⁻¹).PosDef := by
  rw [sensitivityMatrix_inv_mul_diagonal_inv ha hSym hM]
  exact (posDef_diagonal_sub_of_sensitivityMatrix_pos ha hSym hM).inv

/-- Under symmetric `H` and positive-definite `sensitivityMatrix`, `dualEllipticitySymOp` equals
`dualEllipticityOp` identically as linear maps. -/
theorem dualEllipticitySymOp_eq_dualEllipticityOp
    (flux : Fin NStar → Fin d → EuclideanSpace ℝ (Fin N) → ℝ)
    {aDiag : Fin N → ℝ} (ha : ∀ P : Fin N, 0 < aDiag P)
    {H : Matrix (Fin N) (Fin N) ℝ} (hSym : H.IsSymm)
    (hM : ∀ v : Fin N → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (sensitivityMatrix aDiag H *ᵥ v))
    (U : EuclideanSpace ℝ (Fin N)) :
    dualEllipticitySymOp flux aDiag H U = dualEllipticityOp flux aDiag H U := by
  ext ξ α Γ
  rw [dualEllipticitySymOp_apply, dualEllipticityOp_apply]
  have hK := (posDef_sensitivityMatrix_inv_mul_diagonal_inv ha hSym hM).isHermitian
  refine Finset.sum_congr rfl fun Λ _ ↦ Finset.sum_congr rfl fun μ _ ↦ congrArg (· * ξ μ Λ) ?_
  refine Finset.sum_congr rfl fun P _ ↦ Finset.sum_congr rfl fun R _ ↦ ?_
  have hRP : ((sensitivityMatrix aDiag H)⁻¹ * (Matrix.diagonal aDiag)⁻¹) R P =
      ((sensitivityMatrix aDiag H)⁻¹ * (Matrix.diagonal aDiag)⁻¹) P R := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hK P) R
  rw [hRP]; ring

/-- Local degenerate ellipticity of `dualEllipticitySymOp` whenever `aDiag > 0`, `H` is symmetric,
and `sensitivityMatrix aDiag H` has positive-definite quadratic form. -/
theorem frobInner_dualEllipticitySymOp_nonneg
    (flux : Fin NStar → Fin d → EuclideanSpace ℝ (Fin N) → ℝ)
    {aDiag : Fin N → ℝ} (ha : ∀ P : Fin N, 0 < aDiag P)
    {H : Matrix (Fin N) (Fin N) ℝ} (hSym : H.IsSymm)
    (hM : ∀ v : Fin N → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (sensitivityMatrix aDiag H *ᵥ v))
    (U : EuclideanSpace ℝ (Fin N)) (ξ : Matrix (Fin d) (Fin NStar) ℝ) :
    0 ≤ Matrix.frobInner ξ (dualEllipticitySymOp flux aDiag H U ξ) := by
  rw [frobInner_dualEllipticitySymOp_eq, frobInner_dualEllipticityOp_eq]
  have hPSD := (posDef_sensitivityMatrix_inv_mul_diagonal_inv ha hSym hM).posSemidef
  simpa using hPSD.dotProduct_mulVec_nonneg (fluxContract flux U ξ)

/-- Explicit diagonal-dominance threshold ensuring positivity of `sensitivityMatrix` on the
bounded neighborhood `‖D‖ ≤ R_D`, `‖gradD‖ ≤ R_G` under second-partial bounds `B_F, B_G`. -/
def dualDominanceThreshold (N NStar d : ℕ) (R_D R_G B_F B_G : ℝ) : ℝ :=
  (N : ℝ) * ((NStar : ℝ) * (d : ℝ) * R_G * B_F + (NStar : ℝ) * R_D * B_G)

/-- Function-level unfolding of `dualDominanceThreshold`. -/
theorem dualDominanceThreshold_def (N NStar d : ℕ) :
    dualDominanceThreshold N NStar d = fun R_D R_G B_F B_G ↦
      (N : ℝ) * ((NStar : ℝ) * (d : ℝ) * R_G * B_F + (NStar : ℝ) * R_D * B_G) := by rfl

/-- Pointwise evaluation of `dualDominanceThreshold`. -/
@[simp, grind =] theorem dualDominanceThreshold_apply (N NStar d : ℕ) (R_D R_G B_F B_G : ℝ) :
    dualDominanceThreshold N NStar d R_D R_G B_F B_G =
      (N : ℝ) * ((NStar : ℝ) * (d : ℝ) * R_G * B_F + (NStar : ℝ) * R_D * B_G) := by rfl

private lemma abs_matrix_le_norm {m n : Type*} [Fintype m] [Fintype n]
    (Q : Matrix m n ℝ) (i : m) (j : n) : |Q i j| ≤ ‖Q‖ := by
  have hsq : (Q i j) ^ 2 ≤ ‖Q‖ ^ 2 := by
    rw [← Matrix.frobInner_self_eq_norm_sq, Matrix.frobInner_eq_sum]
    refine le_trans ?_ (Finset.single_le_sum
      (fun r _ ↦ Finset.sum_nonneg fun s _ ↦ mul_self_nonneg (Q r s)) (Finset.mem_univ i))
    simpa [sq] using Finset.single_le_sum (fun s _ ↦ mul_self_nonneg (Q i s)) (Finset.mem_univ j)
  nlinarith [norm_nonneg Q, sq_abs (Q i j), abs_nonneg (Q i j)]

private lemma abs_euclid_le_norm (D : EuclideanSpace ℝ (Fin NStar)) (Γ : Fin NStar) :
    |D Γ| ≤ ‖D‖ := by
  have hsq : (D Γ) ^ 2 ≤ ‖D‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [Real.norm_eq_abs] using Finset.single_le_sum (f := fun Δ ↦ ‖D Δ‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ Γ)
  nlinarith [norm_nonneg D, sq_abs (D Γ), abs_nonneg (D Γ)]

private lemma abs_dualHessianCombo_le {HFlux : Fin NStar → Fin d → Matrix (Fin N) (Fin N) ℝ}
    {HG : Fin NStar → Matrix (Fin N) (Fin N) ℝ} {D : EuclideanSpace ℝ (Fin NStar)}
    {gradD : Matrix (Fin NStar) (Fin d) ℝ} {R_D R_G B_F B_G : ℝ}
    (hD : ‖D‖ ≤ R_D) (hGradD : ‖gradD‖ ≤ R_G)
    (hBF : ∀ Γ α R S, |HFlux Γ α R S| ≤ B_F) (hBG : ∀ Γ R S, |HG Γ R S| ≤ B_G)
    (P S : Fin N) :
    |dualHessianCombo HFlux HG D gradD P S| ≤
      (NStar : ℝ) * (d : ℝ) * R_G * B_F + (NStar : ℝ) * R_D * B_G := by
  rw [dualHessianCombo_apply]
  have hRG : 0 ≤ R_G := le_trans (norm_nonneg _) hGradD
  have hRD : 0 ≤ R_D := le_trans (norm_nonneg _) hD
  have h1 : |∑ Γ, ∑ α, gradD Γ α * HFlux Γ α P S| ≤ (NStar : ℝ) * (d : ℝ) * R_G * B_F := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hinner : ∀ Γ : Fin NStar, |∑ α, gradD Γ α * HFlux Γ α P S| ≤ (d : ℝ) * (R_G * B_F) := by
      intro Γ
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      refine le_trans (Finset.sum_le_sum fun α _ ↦
        show |gradD Γ α * HFlux Γ α P S| ≤ R_G * B_F from ?_) (by simp)
      rw [abs_mul]
      exact mul_le_mul (le_trans (abs_matrix_le_norm gradD Γ α) hGradD) (hBF Γ α P S)
        (abs_nonneg _) hRG
    refine le_trans (Finset.sum_le_sum fun Γ _ ↦ hinner Γ) ?_
    simp [mul_assoc]
  have h2 : |∑ Γ, D Γ * HG Γ P S| ≤ (NStar : ℝ) * R_D * B_G := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum fun Γ _ ↦
      show |D Γ * HG Γ P S| ≤ R_D * B_G from ?_) (by simp [mul_assoc])
    rw [abs_mul]
    exact mul_le_mul (le_trans (abs_euclid_le_norm D Γ) hD) (hBG Γ P S) (abs_nonneg _) hRD
  have hsub : |(∑ Γ, ∑ α, gradD Γ α * HFlux Γ α P S) - ∑ Γ, D Γ * HG Γ P S| ≤
      |∑ Γ, ∑ α, gradD Γ α * HFlux Γ α P S| + |∑ Γ, D Γ * HG Γ P S| := by
    simpa [Real.norm_eq_abs] using norm_sub_le
      (∑ Γ, ∑ α, gradD Γ α * HFlux Γ α P S) (∑ Γ, D Γ * HG Γ P S)
  linarith

/-- Bounded-neighborhood dominance theorem: when `aDiag` exceeds `dualDominanceThreshold`, the
sensitivity matrix has strictly positive quadratic form, `Matrix.diagonal aDiag - H` is
`Matrix.PosDef`, and `dualEllipticitySymOp` is degenerate elliptic on the neighborhood. -/
theorem frobInner_dualEllipticitySymOp_nonneg_of_dualDominanceThreshold
    (flux : Fin NStar → Fin d → EuclideanSpace ℝ (Fin N) → ℝ)
    {HFlux : Fin NStar → Fin d → Matrix (Fin N) (Fin N) ℝ}
    {HG : Fin NStar → Matrix (Fin N) (Fin N) ℝ}
    {D : EuclideanSpace ℝ (Fin NStar)} {gradD : Matrix (Fin NStar) (Fin d) ℝ}
    {R_D R_G B_F B_G : ℝ} {aDiag : Fin N → ℝ}
    (hSymF : ∀ Γ α, (HFlux Γ α).IsSymm) (hSymG : ∀ Γ, (HG Γ).IsSymm)
    (hD : ‖D‖ ≤ R_D) (hGradD : ‖gradD‖ ≤ R_G)
    (hBF : ∀ Γ α R S, |HFlux Γ α R S| ≤ B_F) (hBG : ∀ Γ R S, |HG Γ R S| ≤ B_G)
    (ha : ∀ P : Fin N, dualDominanceThreshold N NStar d R_D R_G B_F B_G < aDiag P)
    (U : EuclideanSpace ℝ (Fin N)) :
    let H := dualHessianCombo HFlux HG D gradD
    (∀ v : Fin N → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (sensitivityMatrix aDiag H *ᵥ v)) ∧
      (Matrix.diagonal aDiag - H).PosDef ∧
      ∀ ξ : Matrix (Fin d) (Fin NStar) ℝ,
        0 ≤ Matrix.frobInner ξ (dualEllipticitySymOp flux aDiag H U ξ) := by
  intro H
  have haPos : ∀ P : Fin N, 0 < aDiag P := fun P ↦
    lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg N)
      (le_trans (abs_nonneg _) (abs_dualHessianCombo_le hD hGradD hBF hBG P P))) (ha P)
  have hSymH : H.IsSymm := isSymm_dualHessianCombo hSymF hSymG D gradD
  have hM : ∀ v : Fin N → ℝ, v ≠ 0 → 0 < v ⬝ᵥ (sensitivityMatrix aDiag H *ᵥ v) := by
    intro v hv
    obtain ⟨P₀, hP₀⟩ := Function.ne_iff.mp hv
    set C := (NStar : ℝ) * (d : ℝ) * R_G * B_F + (NStar : ℝ) * R_D * B_G
    have hHC : ∀ P S : Fin N, |H P S| ≤ C := abs_dualHessianCombo_le hD hGradD hBF hBG
    have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hHC P₀ P₀)
    set ρ := Finset.univ.sup' ⟨P₀, Finset.mem_univ P₀⟩ (fun P ↦ (aDiag P)⁻¹ * C)
    obtain ⟨PStar, _, hρeq⟩ :=
      Finset.exists_mem_eq_sup' ⟨P₀, Finset.mem_univ P₀⟩ (fun P ↦ (aDiag P)⁻¹ * C)
    have hρval : ρ = (aDiag PStar)⁻¹ * C := hρeq
    have hNρ : (N : ℝ) * ρ < 1 := by
      have haS : (N : ℝ) * C < aDiag PStar := ha PStar
      have hmul := mul_lt_mul_of_pos_left haS (inv_pos.mpr (haPos PStar))
      rw [inv_mul_cancel₀ (haPos PStar).ne'] at hmul
      rw [hρval]
      linarith [show (N : ℝ) * ((aDiag PStar)⁻¹ * C) = (aDiag PStar)⁻¹ * ((N : ℝ) * C) by ring]
    have hρ0 : 0 ≤ ρ := by rw [hρval]; exact mul_nonneg (inv_nonneg.mpr (haPos PStar).le) hC0
    have hvpos : 0 < ∑ P : Fin N, (v P) ^ 2 :=
      Finset.sum_pos' (fun P _ ↦ sq_nonneg (v P)) ⟨P₀, Finset.mem_univ P₀, sq_pos_of_ne_zero hP₀⟩
    have hbound : (∑ P : Fin N, ∑ S : Fin N, v P * ((aDiag P)⁻¹ * H P S * v S)) ≤
        (N : ℝ) * ρ * ∑ P : Fin N, (v P) ^ 2 := by
      have hterm : ∀ P S : Fin N, v P * ((aDiag P)⁻¹ * H P S * v S) ≤
          ρ * ((v P ^ 2 + v S ^ 2) / 2) := by
        intro P S
        have hleρ : (aDiag P)⁻¹ * |H P S| ≤ ρ :=
          le_trans (mul_le_mul_of_nonneg_left (hHC P S) (inv_nonneg.mpr (haPos P).le))
            (Finset.le_sup' (fun Q ↦ (aDiag Q)⁻¹ * C) (Finset.mem_univ P))
        have hamgm : |v P| * |v S| ≤ (v P ^ 2 + v S ^ 2) / 2 := by
          nlinarith [sq_nonneg (|v P| - |v S|), sq_abs (v P), sq_abs (v S)]
        have habs : v P * ((aDiag P)⁻¹ * H P S * v S) ≤
            ((aDiag P)⁻¹ * |H P S|) * (|v P| * |v S|) := by
          refine le_trans (le_abs_self _) ?_
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (haPos P))]
          linarith
        exact le_trans habs (mul_le_mul hleρ hamgm (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hρ0)
      refine le_trans (Finset.sum_le_sum fun P _ ↦ Finset.sum_le_sum fun S _ ↦ hterm P S) ?_
      have hid : (∑ P : Fin N, ∑ S : Fin N, ρ * ((v P ^ 2 + v S ^ 2) / 2)) =
          (N : ℝ) * ρ * ∑ P : Fin N, (v P) ^ 2 := by
        simp only [← Finset.mul_sum, add_div, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [← Finset.sum_div]; ring
      linarith
    have hexpand : v ⬝ᵥ (sensitivityMatrix aDiag H *ᵥ v) =
        (∑ P : Fin N, (v P) ^ 2) -
          ∑ P : Fin N, ∑ S : Fin N, v P * ((aDiag P)⁻¹ * H P S * v S) := by
      have hmv : sensitivityMatrix aDiag H *ᵥ v =
          v - (Matrix.diagonal (fun P ↦ (aDiag P)⁻¹) * H) *ᵥ v := by
        rw [sensitivityMatrix_apply, inv_diagonal_of_pos haPos, Matrix.sub_mulVec,
          Matrix.one_mulVec]
      rw [hmv, dotProduct_sub]
      congr 1
      · simp only [dotProduct]; exact Finset.sum_congr rfl fun P _ ↦ (sq (v P)).symm
      · simp only [dotProduct, Matrix.mulVec, Matrix.diagonal_mul, Finset.mul_sum]
    rw [hexpand]
    nlinarith [mul_lt_mul_of_pos_right hNρ hvpos]
  exact ⟨hM, posDef_diagonal_sub_of_sensitivityMatrix_pos haPos hSymH hM,
    frobInner_dualEllipticitySymOp_nonneg flux haPos hSymH hM U⟩

/-! ### Comparison with Legendre–Hadamard, Petrovskii ellipticity, and nonconvex hyperelasticity -/

/-- Strong ellipticity implies degenerate ellipticity. -/
theorem isDegenerateElliptic_of_isStronglyElliptic {I J : Type*} [Fintype I] [Fintype J]
    {𝒜 : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ} (h𝒜 : Matrix.IsStronglyElliptic 𝒜) :
    IsDegenerateElliptic 𝒜 := by
  obtain ⟨κ, hκ, hbound⟩ := h𝒜
  exact fun ξ ↦ le_trans (by positivity) (hbound ξ)

/-- Degenerate ellipticity implies rank-one convexity of `Matrix.quadEnergyDensity 𝒜` (weak
Legendre–Hadamard positive semi-definiteness on rank-one dyads `Matrix.euclideanOuterProd`). -/
theorem isRankOneConvex_quadEnergyDensity_of_isDegenerateElliptic {I J : Type*}
    [Fintype I] [Fintype J] {𝒜 : Matrix I J ℝ →ₗ[ℝ] Matrix I J ℝ}
    (h𝒜 : IsDegenerateElliptic 𝒜) : Matrix.IsRankOneConvex (Matrix.quadEnergyDensity 𝒜) :=
  (Matrix.isRankOneConvex_quadEnergyDensity_iff 𝒜).mpr fun n w ↦ h𝒜 (Matrix.euclideanOuterProd n w)

/-- Strict Legendre–Hadamard ellipticity on dyads does not imply degenerate ellipticity on full
`3 × 3` matrices (`Matrix.lameGradDivTensor (-3/2) 1`). -/
theorem lameGradDivTensor_fin_three_legendreHadamard_not_degenerateElliptic :
    Matrix.IsLegendreHadamard (Matrix.lameGradDivTensor (I := Fin 3) (-3 / 2) 1) ∧
      ¬ IsDegenerateElliptic (Matrix.lameGradDivTensor (I := Fin 3) (-3 / 2) 1) := by
  refine ⟨⟨min 1 (-3 / 2 + 2 * 1), Matrix.isLegendreHadamardWith_lameGradDivTensor
    (I := Fin 3) (lam := -3 / 2) (mu := 1) (by norm_num) (by norm_num)⟩, fun hdeg ↦ ?_⟩
  have h1 := hdeg (1 : Matrix (Fin 3) (Fin 3) ℝ)
  rw [Matrix.lameGradDivTensor_apply, Matrix.trace_one, Fintype.card_fin] at h1
  have hf1 : Matrix.frobInner (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 = 3 := by
    rw [Matrix.frobInner_eq_sum]; simp [Matrix.one_apply]
  have hval : Matrix.frobInner (1 : Matrix (Fin 3) (Fin 3) ℝ)
      ((1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
        (-3 / 2 + 1 : ℝ) • (3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = -3 / 2 := by
    simp only [one_smul, smul_smul, Matrix.frobInner_add_right, Matrix.frobInner_smul_right, hf1]
    norm_num
  linarith

/-- Space-time inviscid Burgers conservation flux $\mathcal{F}_{0,0}(U) = U_0$,
$\mathcal{F}_{0,1}(U) = \frac{1}{2} U_0^2$, and $\mathcal{F}_{0,\alpha}(U) = 0$ ($\alpha \ge 2$)
in dimension `m + 2` (covering space-time dimensions $3$ and $4$ for $m = 1, 2$). -/
def burgersFlux {m : ℕ} : Fin 1 → Fin (m + 2) → EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun _ α U ↦
    (EuclideanSpace.single (0 : Fin (m + 2)) (U 0)).ofLp α +
      (EuclideanSpace.single (1 : Fin (m + 2)) ((1 / 2 : ℝ) * (U 0) ^ 2)).ofLp α

/-- Function-level unfolding of `burgersFlux`. -/
theorem burgersFlux_def {m : ℕ} :
    burgersFlux (m := m) = fun _ α U ↦
      (EuclideanSpace.single (0 : Fin (m + 2)) (U 0)).ofLp α +
        (EuclideanSpace.single (1 : Fin (m + 2)) ((1 / 2 : ℝ) * (U 0) ^ 2)).ofLp α := by rfl

/-- Pointwise evaluation of `burgersFlux`. -/
@[simp, grind =] theorem burgersFlux_apply {m : ℕ} (Γ : Fin 1) (α : Fin (m + 2))
    (U : EuclideanSpace ℝ (Fin 1)) :
    burgersFlux Γ α U =
      (EuclideanSpace.single (0 : Fin (m + 2)) (U 0)).ofLp α +
        (EuclideanSpace.single (1 : Fin (m + 2)) ((1 / 2 : ℝ) * (U 0) ^ 2)).ofLp α := by rfl

private lemma fin_zero_ne_one_succ_succ (m : ℕ) : (0 : Fin (m + 2)) ≠ 1 :=
  fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)

private lemma partialU_burgersFlux {m : ℕ} (α : Fin (m + 2)) (U : EuclideanSpace ℝ (Fin 1)) :
    partialU (burgersFlux (m := m)) 0 α U 0 =
      (EuclideanSpace.single (0 : Fin (m + 2)) (1 : ℝ)).ofLp α +
        (EuclideanSpace.single (1 : Fin (m + 2)) (U 0)).ofLp α := by
  have h01 := fin_zero_ne_one_succ_succ m
  have hid : HasFDerivAt (fun V : EuclideanSpace ℝ (Fin 1) ↦ V 0) (euclidCoordCLM 0) U :=
    ((euclidCoordCLM 0).hasFDerivAt (x := U)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun V ↦ (euclidCoordCLM_apply 0 V).symm)
  have hsq : HasFDerivAt (fun V : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (V 0) ^ 2)
      (U 0 • euclidCoordCLM 0) U := by
    refine (((hid.fun_mul hid).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ sq _)).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext w; simp only [smul_apply, add_apply, smul_eq_mul]; ring
  by_cases h0 : α = 0
  · subst h0
    have heq : burgersFlux 0 (0 : Fin (m + 2)) = fun V : EuclideanSpace ℝ (Fin 1) ↦ V 0 := by
      ext V; simp [burgersFlux_apply, h01]
    rw [partialU_apply, heq, hid.fderiv, euclidCoordCLM_apply]
    simp [h01]
  · by_cases h1 : α = 1
    · subst h1
      have heq : burgersFlux 0 (1 : Fin (m + 2)) =
          fun V : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (V 0) ^ 2 := by
        ext V; simp [burgersFlux_apply, h01.symm]
      rw [partialU_apply, heq, hsq.fderiv]
      simp [euclidCoordCLM_apply, h01.symm]
    · have heq : burgersFlux 0 α = fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ) := by
        ext V; simp [burgersFlux_apply, h0, h1]
      rw [partialU_apply, heq]
      simp [h0, h1]

/-- Degenerate ellipticity does not imply Petrovskii ellipticity: for `burgersFlux` at any base
state `UBar` and positive weight `aDiag 0 > 0`, the dual base-state operator `𝔸₀` is non-zero and
degenerate elliptic, yet its acoustic determinant vanishes along a unit characteristic normal. -/
theorem exists_unit_det_acousticSymbol_burgersFlux_eq_zero {m : ℕ}
    {aDiag : Fin 1 → ℝ} (ha : ∀ P : Fin 1, 0 < aDiag P) (UBar : EuclideanSpace ℝ (Fin 1)) :
    let 𝔸₀ := dualEllipticityOp (burgersFlux (m := m)) aDiag 0 UBar
    IsDegenerateElliptic 𝔸₀ ∧ 𝔸₀ ≠ 0 ∧
      (∃ n : EuclideanSpace ℝ (Fin (m + 2)), ‖n‖ = 1 ∧ (Matrix.acousticSymbol 𝔸₀ n).det = 0) ∧
      ¬ Matrix.IsPetrovskiiElliptic 𝔸₀ := by
  intro 𝔸₀
  have h01 := fin_zero_ne_one_succ_succ m
  have hdeg : IsDegenerateElliptic 𝔸₀ := isDegenerateElliptic_dualEllipticityOp_zero _ ha UBar
  have hsym : ∀ n : EuclideanSpace ℝ (Fin (m + 2)),
      (Matrix.acousticSymbol 𝔸₀ n).det = (aDiag 0)⁻¹ * (n 0 + UBar 0 * n 1) ^ 2 := by
    intro n
    rw [Matrix.det_fin_one, acousticSymbol_dualEllipticityOp_apply, sensitivityMatrix_zero,
      inv_one, Matrix.one_mul, inv_diagonal_of_pos ha]
    have h1 : ∀ α μ : Fin (m + 2),
        (∑ P : Fin 1, ∑ R : Fin 1, partialU (burgersFlux (m := m)) 0 α UBar P *
          Matrix.diagonal (fun Q ↦ (aDiag Q)⁻¹) P R *
          partialU (burgersFlux (m := m)) 0 μ UBar R) =
          (aDiag 0)⁻¹ * partialU (burgersFlux (m := m)) 0 α UBar 0 *
            partialU (burgersFlux (m := m)) 0 μ UBar 0 := by
      intro α μ; simp only [Fintype.sum_unique, Fin.default_eq_zero, Matrix.diagonal_apply_eq]; ring
    simp_rw [h1]
    have hlin : (∑ α : Fin (m + 2), partialU (burgersFlux (m := m)) 0 α UBar 0 * n α) =
        n 0 + UBar 0 * n 1 := by
      simp_rw [partialU_burgersFlux, add_mul, Finset.sum_add_distrib]
      have hs0 : (∑ α : Fin (m + 2),
          (EuclideanSpace.single (0 : Fin (m + 2)) (1 : ℝ)).ofLp α * n α) = n 0 := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro α _ hα; simp [hα]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      have hs1 : (∑ α : Fin (m + 2),
          (EuclideanSpace.single (1 : Fin (m + 2)) (UBar 0)).ofLp α * n α) = UBar 0 * n 1 := by
        rw [Finset.sum_eq_single 1]
        · simp
        · intro α _ hα; simp [hα]
        · intro h1; exact absurd (Finset.mem_univ _) h1
      rw [hs0, hs1]
    calc (∑ α, ∑ μ, (aDiag 0)⁻¹ * partialU (burgersFlux (m := m)) 0 α UBar 0 *
          partialU (burgersFlux (m := m)) 0 μ UBar 0 * n α * n μ)
        = (aDiag 0)⁻¹ * ((∑ α, partialU (burgersFlux (m := m)) 0 α UBar 0 * n α) *
            ∑ μ, partialU (burgersFlux (m := m)) 0 μ UBar 0 * n μ) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun μ _ ↦ by ring
      _ = (aDiag 0)⁻¹ * (n 0 + UBar 0 * n 1) ^ 2 := by rw [hlin, sq]
  have hne : 𝔸₀ ≠ 0 := by
    intro h0
    have hdet := hsym (EuclideanSpace.single 0 1)
    have hn0 : (EuclideanSpace.single (0 : Fin (m + 2)) (1 : ℝ)) 0 = 1 := by simp
    have hn1 : (EuclideanSpace.single (0 : Fin (m + 2)) (1 : ℝ)) 1 = 0 := by simp [h01.symm]
    rw [h0, Matrix.det_fin_one, Matrix.acousticSymbol_apply, LinearMap.zero_apply,
      Matrix.frobInner_zero_right, hn0, hn1] at hdet
    linarith [inv_pos.mpr (ha 0)]
  set s := (Real.sqrt (1 + (UBar 0) ^ 2))⁻¹
  let n : EuclideanSpace ℝ (Fin (m + 2)) :=
    s • (-UBar 0 • EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)
  have hn0 : n 0 = -(s * UBar 0) := by
    change (s • (-UBar 0 • EuclideanSpace.single (0 : Fin (m + 2)) (1 : ℝ) +
      EuclideanSpace.single 1 1)).ofLp 0 = _
    simp
  have hn1 : n 1 = s := by
    change (s • (-UBar 0 • EuclideanSpace.single (0 : Fin (m + 2)) (1 : ℝ) +
      EuclideanSpace.single 1 1)).ofLp 1 = _
    simp
  have hnorm : ‖n‖ = 1 := by
    have h1pos : 0 < 1 + (UBar 0) ^ 2 := by positivity
    have hsq : ‖n‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hrest : ∀ α : Fin (m + 2), α ≠ 0 → α ≠ 1 → ‖n α‖ ^ 2 = 0 := by
        intro α hα0 hα1
        have hzero : n α = 0 := by
          change (s • (-UBar 0 • EuclideanSpace.single (0 : Fin (m + 2)) (1 : ℝ) +
            EuclideanSpace.single 1 1)).ofLp α = 0
          simp [hα0, hα1]
        simp [hzero]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 2))),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ 1⟩)]
      have htail : (∑ x ∈ (Finset.univ.erase 0).erase 1, ‖n x‖ ^ 2) = 0 :=
        Finset.sum_eq_zero fun α hα ↦
          hrest α (Finset.mem_erase.mp (Finset.mem_of_mem_erase hα)).1 (Finset.mem_erase.mp hα).1
      rw [htail, add_zero, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hn0, hn1]
      have hs2 : s ^ 2 * (1 + (UBar 0) ^ 2) = 1 := by
        dsimp [s]; rw [inv_pow, Real.sq_sqrt h1pos.le, inv_mul_cancel₀ h1pos.ne']
      linear_combination hs2
    nlinarith [norm_nonneg n]
  have hdet0 : (Matrix.acousticSymbol 𝔸₀ n).det = 0 := by rw [hsym n, hn0, hn1]; ring
  have hnotPet : ¬ Matrix.IsPetrovskiiElliptic 𝔸₀ := by
    rw [Matrix.isPetrovskiiElliptic_iff_det_ne_zero]
    exact fun hpet ↦ hpet n (by intro hn; rw [hn, norm_zero] at hnorm; norm_num at hnorm) hdet0
  exact ⟨hdeg, hne, ⟨n, hnorm, hdet0⟩, hnotPet⟩

/-- Nonconvex 3D double-well hyperelastic stored-energy density
$W(F) = \frac{1}{4}(\|F\|^2 - 1)^2$ on `Matrix (Fin 3) (Fin 3) ℝ`. -/
def doubleWellEnergy (F : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (1 / 4 : ℝ) * (Matrix.frobInner F F - 1) ^ 2

/-- Function-level unfolding of `doubleWellEnergy`. -/
theorem doubleWellEnergy_def :
    doubleWellEnergy = fun F : Matrix (Fin 3) (Fin 3) ℝ ↦
      (1 / 4 : ℝ) * (Matrix.frobInner F F - 1) ^ 2 := by rfl

/-- Pointwise evaluation of `doubleWellEnergy`. -/
@[simp, grind =] theorem doubleWellEnergy_apply (F : Matrix (Fin 3) (Fin 3) ℝ) :
    doubleWellEnergy F = (1 / 4 : ℝ) * (Matrix.frobInner F F - 1) ^ 2 := by rfl

/-- First Piola–Kirchhoff stress $P(F) = (\|F\|^2 - 1) F$ of `doubleWellEnergy`. -/
def doubleWellPiola (F : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (Matrix.frobInner F F - 1) • F

/-- Function-level unfolding of `doubleWellPiola`. -/
theorem doubleWellPiola_def :
    doubleWellPiola = fun F : Matrix (Fin 3) (Fin 3) ℝ ↦ (Matrix.frobInner F F - 1) • F := by rfl

/-- Pointwise evaluation of `doubleWellPiola`. -/
@[simp, grind =] theorem doubleWellPiola_apply (F : Matrix (Fin 3) (Fin 3) ℝ) :
    doubleWellPiola F = (Matrix.frobInner F F - 1) • F := by rfl

/-- Linearized incremental modulus tensor $\mathbb{C}(F)[\dot{F}] = (\|F\|^2 - 1)\dot{F}
+ 2(F : \dot{F}) F$ of `doubleWellPiola`. -/
def doubleWellTangentModulus (F : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ where
  toFun dF := (Matrix.frobInner F F - 1) • dF + (2 * Matrix.frobInner F dF) • F
  map_add' A B := by
    simp only [smul_add, Matrix.frobInner_add_right, mul_add, add_smul]; abel
  map_smul' c A := by
    simp only [RingHom.id_apply, smul_smul, Matrix.frobInner_smul_right, smul_add]
    congr 2 <;> ring

/-- Pointwise evaluation of `doubleWellTangentModulus`. -/
@[simp, grind =] theorem doubleWellTangentModulus_apply (F dF : Matrix (Fin 3) (Fin 3) ℝ) :
    doubleWellTangentModulus F dF =
      (Matrix.frobInner F F - 1) • dF + (2 * Matrix.frobInner F dF) • F := by rfl

private lemma hasFDerivAt_frobInner_self (F : Matrix (Fin 3) (Fin 3) ℝ) :
    HasFDerivAt (fun Q : Matrix (Fin 3) (Fin 3) ℝ ↦ Matrix.frobInner Q Q)
      ((2 : ℝ) • frobInnerCLM F) F := by
  have hsum : HasFDerivAt (fun Q : Matrix (Fin 3) (Fin 3) ℝ ↦ ∑ i, ∑ j, Q i j * Q i j)
      (∑ i : Fin 3, ∑ j : Fin 3, (2 * F i j) • frobInnerCLM (Matrix.single i j 1)) F := by
    refine HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ ?_
    have he := hasFDerivAt_matrix_entry F i j
    refine (he.fun_mul he).congr_fderiv ?_
    ext M; change F i j * _ + F i j * _ = (2 * F i j) * _; ring
  refine (hsum.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun Q ↦ (Matrix.frobInner_eq_sum Q Q).symm)).congr_fderiv ?_
  ext M
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    frobInnerCLM_single_apply]
  simp only [frobInnerCLM_apply, Matrix.frobInner_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- `doubleWellPiola F` is the exact Fréchet gradient of `doubleWellEnergy` at `F`. -/
theorem hasFDerivAt_doubleWellEnergy (F : Matrix (Fin 3) (Fin 3) ℝ) :
    HasFDerivAt doubleWellEnergy (frobInnerCLM (doubleWellPiola F)) F := by
  have hsub := (hasFDerivAt_frobInner_self F).sub_const 1
  have hsq := ((hsub.fun_mul hsub).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ sq _)).const_mul (1 / 4 : ℝ)
  refine hsq.congr_fderiv ?_
  ext dF
  change (1 / 4 : ℝ) *
      ((F.frobInner F - 1) * (2 * frobInnerCLM F dF) +
        (F.frobInner F - 1) * (2 * frobInnerCLM F dF)) =
    frobInnerCLM (doubleWellPiola F) dF
  rw [frobInnerCLM_apply, frobInnerCLM_apply, doubleWellPiola_apply, Matrix.frobInner_smul_left]
  ring

/-- `doubleWellTangentModulus F` is the exact Fréchet derivative of `doubleWellPiola` at `F`. -/
theorem hasFDerivAt_doubleWellPiola (F : Matrix (Fin 3) (Fin 3) ℝ) :
    HasFDerivAt doubleWellPiola (doubleWellTangentModulus F).toContinuousLinearMap F := by
  have h := ((hasFDerivAt_frobInner_self F).sub_const 1).smul (hasFDerivAt_id F)
  refine h.congr_fderiv (ContinuousLinearMap.ext fun dF ↦ ?_)
  change (F.frobInner F - 1) • dF + (2 * frobInnerCLM F dF) • F = doubleWellTangentModulus F dF
  rw [frobInnerCLM_apply, doubleWellTangentModulus_apply]

/-- First-order primal flux representation of `doubleWellPiola` on `EuclideanSpace ℝ (Fin 9)`
(packing $F \in \mathbb{R}^{3 \times 3}$ via `finProdFinEquiv`). -/
def doubleWellPrimalFlux : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 9) → ℝ :=
  fun i α U ↦ doubleWellPiola (Matrix.of fun r s ↦ U (finProdFinEquiv (r, s))) i α

/-- Function-level unfolding of `doubleWellPrimalFlux`. -/
theorem doubleWellPrimalFlux_def :
    doubleWellPrimalFlux = fun i α U ↦
      doubleWellPiola (Matrix.of fun r s ↦ U (finProdFinEquiv (r, s))) i α := by rfl

/-- Pointwise evaluation of `doubleWellPrimalFlux`. -/
@[simp, grind =] theorem doubleWellPrimalFlux_apply (i α : Fin 3) (U : EuclideanSpace ℝ (Fin 9)) :
    doubleWellPrimalFlux i α U =
      doubleWellPiola (Matrix.of fun r s ↦ U (finProdFinEquiv (r, s))) i α := by rfl

private lemma partialU_doubleWellPrimalFlux_zero (i α : Fin 3) (P : Fin 9) :
    partialU doubleWellPrimalFlux i α 0 P =
      if P = finProdFinEquiv (i, α) then -1 else 0 := by
  let L : EuclideanSpace ℝ (Fin 9) →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun U ↦ Matrix.of fun r s ↦ U (finProdFinEquiv (r, s))
        map_add' := fun _ _ ↦ by ext; rfl
        map_smul' := fun _ _ ↦ by ext; rfl }
  have hcomp : HasFDerivAt (doubleWellPrimalFlux i α)
      ((frobInnerCLM (Matrix.single i α 1)).comp
        ((doubleWellTangentModulus 0).toContinuousLinearMap.comp L)) 0 := by
    have hp : HasFDerivAt (fun U ↦ doubleWellPiola (L U))
        ((doubleWellTangentModulus 0).toContinuousLinearMap.comp L) 0 := by
      have h0 := (hasFDerivAt_doubleWellPiola (L 0)).comp (0 : EuclideanSpace ℝ (Fin 9))
        L.hasFDerivAt
      rwa [map_zero L] at h0
    exact (hasFDerivAt_matrix_entry (doubleWellPiola (L 0)) i α).comp 0 hp
  rw [partialU_apply, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    frobInnerCLM_single_apply, doubleWellTangentModulus_apply, Matrix.frobInner_zero_left,
    zero_sub, neg_one_smul, mul_zero, zero_smul, add_zero, Matrix.neg_apply, L]
  change -((EuclideanSpace.single P (1 : ℝ)).ofLp (finProdFinEquiv (i, α))) = _
  by_cases hP : P = finProdFinEquiv (i, α)
  · subst hP; simp
  · simp [hP, Ne.symm hP]

/-- Nonconvex hyperelastic vs dual comparison: at the spinodal state `F = 0` (`UBar = 0`), both
`doubleWellEnergy` and the primal incremental quadratic energy fail `Matrix.IsRankOneConvex` (with
strictly negative primal dyadic moduli), whereas for any positive weight `a > 0`, the dual
base-state operator is degenerate elliptic and `a⁻¹`-strongly elliptic. -/
theorem nonconvex_doubleWell_primal_vs_dual_ellipticity {a : ℝ} (ha : 0 < a) :
    ¬ Matrix.IsRankOneConvex doubleWellEnergy ∧
      ¬ Matrix.IsRankOneConvex (Matrix.quadEnergyDensity (doubleWellTangentModulus 0)) ∧
      (∀ n w : EuclideanSpace ℝ (Fin 3), n ≠ 0 → w ≠ 0 →
        Matrix.frobInner (Matrix.euclideanOuterProd n w)
          (doubleWellTangentModulus 0 (Matrix.euclideanOuterProd n w)) < 0) ∧
      IsDegenerateElliptic (dualEllipticityOp doubleWellPrimalFlux (fun _ ↦ a) 0 0) ∧
      Matrix.IsStronglyEllipticWith
        (dualEllipticityOp doubleWellPrimalFlux (fun _ ↦ a) 0 0) a⁻¹ := by
  have hnotW : ¬ Matrix.IsRankOneConvex doubleWellEnergy := by
    intro hrc
    let e0 : Fin 3 → ℝ := Pi.single 0 1
    have hconv := hrc.convexOn_vecMulVec 0 e0 e0
    have hf1 : Matrix.frobInner (Matrix.vecMulVec e0 e0) (Matrix.vecMulVec e0 e0) = 1 := by
      rw [Matrix.frobInner_eq_sum, Finset.sum_eq_single 0]
      · rw [Finset.sum_eq_single 0]
        · simp [e0, Matrix.vecMulVec_apply]
        · intro j _ hj; simp [e0, Matrix.vecMulVec_apply, hj]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · intro i _ hi; exact Finset.sum_eq_zero fun j _ ↦ by simp [e0, Matrix.vecMulVec_apply, hi]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hmid := hconv.2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (1 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have h0eq : (1 / 2 : ℝ) • (-1 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 0 := by norm_num
    rw [h0eq] at hmid
    simp only [zero_add, zero_smul, neg_one_smul, one_smul, doubleWellEnergy_apply,
      Matrix.frobInner_zero_left, Matrix.frobInner_neg_left, Matrix.frobInner_neg_right,
      neg_neg, hf1, smul_eq_mul] at hmid
    norm_num at hmid
  have hdyad : ∀ n w : EuclideanSpace ℝ (Fin 3), n ≠ 0 → w ≠ 0 →
      Matrix.frobInner (Matrix.euclideanOuterProd n w)
        (doubleWellTangentModulus 0 (Matrix.euclideanOuterProd n w)) < 0 := by
    intro n w hn hw
    rw [doubleWellTangentModulus_apply, Matrix.frobInner_zero_left, Matrix.frobInner_zero_left,
      zero_sub, mul_zero, zero_smul, add_zero, neg_one_smul, Matrix.frobInner_neg_right,
      Matrix.frobInner_self_eq_norm_sq, Matrix.norm_euclideanOuterProd_sq]
    linarith [mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hn)) (sq_pos_of_pos (norm_pos_iff.mpr hw))]
  have hnotLin : ¬ Matrix.IsRankOneConvex
      (Matrix.quadEnergyDensity (doubleWellTangentModulus 0)) := by
    rw [Matrix.isRankOneConvex_quadEnergyDensity_iff]
    intro hall
    have he0 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ≠ 0 := by
      intro h0
      have : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = 0 := by rw [h0]; rfl
      simp at this
    linarith [hall (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1), hdyad _ _ he0 he0]
  have haP : ∀ P : Fin 9, 0 < (fun _ : Fin 9 ↦ a) P := fun _ ↦ ha
  have hId : dualEllipticityOp doubleWellPrimalFlux (fun _ ↦ a) 0 0 = a⁻¹ • LinearMap.id := by
    ext ξ α i
    rw [dualEllipticityOp_zero_apply doubleWellPrimalFlux haP 0 ξ α i]
    simp only [partialU_doubleWellPrimalFlux_zero, LinearMap.smul_apply, LinearMap.id_apply,
      Matrix.smul_apply, smul_eq_mul]
    have hkill : ∀ k μ, (k ≠ i ∨ μ ≠ α) →
        (∑ P : Fin 9, a⁻¹ * (if P = finProdFinEquiv (i, α) then -1 else 0) *
          (if P = finProdFinEquiv (k, μ) then -1 else 0)) = 0 := by
      intro k μ hne_pair
      refine Finset.sum_eq_zero fun P _ ↦ ?_
      by_cases h1 : P = finProdFinEquiv (i, α)
      · subst h1
        have hne : finProdFinEquiv (i, α) ≠ finProdFinEquiv (k, μ) := fun heq ↦ by
          have hinj := Prod.mk.inj (finProdFinEquiv.injective heq)
          exact hne_pair.elim (fun hk ↦ hk hinj.1.symm) (fun hμ ↦ hμ hinj.2.symm)
        simp [hne]
      · simp [h1]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single α]
      · rw [Finset.sum_eq_single (finProdFinEquiv (i, α))]
        · simp
        · intro P _ hP; simp [hP]
        · intro hP; exact absurd (Finset.mem_univ _) hP
      · intro μ _ hμα; rw [hkill i μ (Or.inr hμα), zero_mul]
      · intro hα; exact absurd (Finset.mem_univ _) hα
    · intro k _ hki; exact Finset.sum_eq_zero fun μ _ ↦ by rw [hkill k μ (Or.inl hki), zero_mul]
    · intro hi; exact absurd (Finset.mem_univ _) hi
  have hSE : Matrix.IsStronglyEllipticWith
      (dualEllipticityOp doubleWellPrimalFlux (fun _ ↦ a) 0 0) a⁻¹ := by
    refine ⟨inv_pos.mpr ha, fun ξ ↦ ?_⟩
    rw [hId, LinearMap.smul_apply, LinearMap.id_apply, Matrix.frobInner_smul_right,
      Matrix.frobInner_self_eq_norm_sq]
  exact ⟨hnotW, hnotLin, hdyad,
    isDegenerateElliptic_dualEllipticityOp_zero doubleWellPrimalFlux haP 0, hSE⟩

end Papers.arxiv_2310_03201

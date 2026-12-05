module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mirco Ciallella, Stephane Clain, Elena Gaburro, Mario Ricchiuto, "Very high order treatment of
embedded curved boundaries in compressible flows: ADER discontinuous Galerkin with a space-time
Reconstruction for Off-site data", arXiv:2312.07170, https://arxiv.org/abs/2312.07170. Original
paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.NumericalAnalysis.Quadrature.SimplexPrism
public import Papers.arxiv_2312_07170.RodReconstruction
public import Papers.arxiv_2312_07170.SlipWallCalculus
public import Papers.arxiv_2312_07170.SpaceTimePredictor
public import Papers.arxiv_2312_07170.SpatialDg

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# ADER Predictor-Corrector Stepping, CFL Stability, and Curved-Boundary Robin ROD

Formalizes the ADER corrector integration (Section 3.3), explicit CFL stability and sub-cell
finite-volume equivalence (Section 3.4), and curved-boundary Robin ROD instantiation
(Sections 4.2 and 5.1) of Ciallella, Clain, Gaburro, and Ricchiuto (arXiv:2312.07170):

1. **ADER predictor-corrector time stepping (`Section 3.3`)**: both the continuous-time integral
   corrector (`\eqref{eq:corrector2}`) and the Gauss–Legendre quadrature corrector
   (`\eqref{eq:corrector2a}` via `Quadrature.unitJacobiNode` / `Quadrature.unitJacobiWeight`),
   steady-state preservation, exact reproduction of smooth modal Euler solutions, exact quadrature
   agreement for polynomial residuals of degree `< 2 * mt`, joint steady-state
   predictor-corrector consistency with `spaceTimeWeakPredictorResidual`, and a concrete
   `airWitnessState` witness on `unitDiamondTriangulation 0`.
2. **CFL stability and sub-cell FV equivalence (`Section 3.4`, `\eqref{eqn.cfl}`)**:
   `maxEigenvalueAbs` and `SatisfiesDgCfl` with $\mathrm{CFL} < 1 / d$, exact equivalence with
   $M = 0$ Finite Volume CFL on $(2M + 1)^d$ sub-cells of mesh size $h_{\min} / (2M + 1)$, planar
   area scaling under $1 / (2M + 1)$, an intended-domain air (`airWitnessState`) witness, and
   threshold violation counterexamples.
3. **Curved-boundary circle Robin ROD instantiation (`Sections 4.2 and 5.1`)**: on a circle of
   radius `R > 0` (`EuclideanGeometry.sphereSignedDist R`) with normal `levelSetNormal`,
   non-collinear $P_1$ stencil inside `unitDiamondTriangulation 0`, `rodWeight`, and
   `robinConstraintRow` ($\alpha \neq 0 \vee \beta \neq 0$), proofs of positive definiteness of
   `spatialRodNormalMatrix`, full row rank of `C`, saddle-point invertibility, and unique
   solvability for Dirichlet, Neumann, and Robin conditions.

## Main declarations

* ADER correctors (`Section 1`): `aderCorrector`, `aderQuadratureCorrector`,
  `aderCorrector_zero_residual`, `aderQuadratureCorrector_zero_residual`,
  `aderCorrector_exact_of_semiDiscrete`, `aderQuadratureCorrector_eq_aderCorrector_of_poly`,
  `aderPredictorCorrector_exact_of_steadyEuler2DAt`, `aderPredictorCorrector_airWitness`.
* CFL stability (`Section 2`): `maxEigenvalueAbs`, `maxEigenvalueAbs_eulerEigenvalues`,
  `SatisfiesDgCfl`, `satisfiesDgCfl_iff_div`, `satisfiesDgCfl_subcell_fv_iff`,
  `subtriangle_area_scale`, `airWitnessState_cfl_witness`, `not_satisfiesDgCfl_exceed_cfl`,
  `not_satisfiesDgCfl_exceed_dt`.
* Curved-boundary ROD (`Section 3`): `exists_circle_robinRod_unique_sol`.

## Source correspondence

Paper: `ms.tex` (Ciallella–Clain–Gaburro–Ricchiuto, 2023).
* Section 3.3, `\eqref{eq:corrector2}`, `\eqref{eq:corrector2a}` (lines 373–394): Section 1.
* Section 3.4, `\eqref{eqn.cfl}` (lines 423–450): Section 2.
* Section 4.2 & Section 5.1, `\eqref{eq:systemLSconstrained}` (lines 557–559, 843–905): Section 3.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2312_07170

open Matrix MeasureTheory
open scoped InnerProductSpace

/-! ### Private Euclidean and Derivative Helpers -/

private lemma norm_sq_eq_sum_two (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two, star_trivial]
  ring

private lemma deriv_apply_fin4 {g : ℝ → Fin 4 → ℝ} {t : ℝ} (hg : DifferentiableAt ℝ g t)
    (c : Fin 4) : deriv (fun s ↦ g s c) t = deriv g t c := by
  let p : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) c
  have hp := p.hasFDerivAt.comp t hg.hasFDerivAt
  rw [show (fun s ↦ g s c) = ⇑p ∘ g from rfl, hp.hasDerivAt.deriv]
  rfl

/-! ### 1. ADER Predictor-Corrector Time Integration (`Section 3.3`) -/

section AderCorrector

/-- One-step ADER-DG time corrector updating modal coefficients via exact time integration of the
semi-discrete residual (`\eqref{eq:corrector2}`, `ms.tex` lines 380–382):
$\mathcal{U}^{n+1} = \mathcal{U}^n - M^{-1} \int_{t_0}^{t_1} R(q_h(t))\,\mathrm{d}t$. -/
def aderCorrector {ι : Type*} [Fintype ι] [DecidableEq ι] (γ : ℝ)
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)
    (ψ : ι → EuclideanSpace ℝ (Fin 2) → ℝ) (t₀ t₁ : ℝ)
    (uHat : ι → Fin 4 → ℝ) (qMinus qPlus src : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ) :
    ι → Fin 4 → ℝ :=
  let MInv := (spatialMassMatrix ψ S.closedInterior)⁻¹
  fun k c ↦ uHat k c -
    (MInv *ᵥ fun l ↦ ∫ t in t₀..t₁,
      dgSemiDiscreteResidual γ S (ψ l) (qMinus t) (qPlus t) (src t) c) k

/-- Quadrature ADER-DG time corrector using `mt`-point Gauss–Legendre quadrature on `[0, 1]` mapped
to `[t₀, t₁]` (`\eqref{eq:corrector2a}`, `ms.tex` lines 387–390):
$\mathcal{U}^{n+1} = \mathcal{U}^n - \Delta t\, M^{-1} \sum_i \omega_i
R(q_h(t_0 + \Delta t\,\alpha_i))$. -/
def aderQuadratureCorrector {ι : Type*} [Fintype ι] [DecidableEq ι] (γ : ℝ)
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)
    (ψ : ι → EuclideanSpace ℝ (Fin 2) → ℝ) (t₀ t₁ : ℝ) (mt : ℕ)
    (uHat : ι → Fin 4 → ℝ) (qMinus qPlus src : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ) :
    ι → Fin 4 → ℝ :=
  let MInv := (spatialMassMatrix ψ S.closedInterior)⁻¹
  let dt := t₁ - t₀
  fun k c ↦ uHat k c - dt *
    (MInv *ᵥ fun l ↦ ∑ i : Fin mt, Quadrature.unitJacobiWeight 0 mt i *
      dgSemiDiscreteResidual γ S (ψ l)
        (qMinus (t₀ + dt * Quadrature.unitJacobiNode 0 mt i))
        (qPlus (t₀ + dt * Quadrature.unitJacobiNode 0 mt i))
        (src (t₀ + dt * Quadrature.unitJacobiNode 0 mt i)) c) k

theorem aderCorrector_def {ι : Type*} [Fintype ι] [DecidableEq ι] (γ : ℝ)
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)
    (ψ : ι → EuclideanSpace ℝ (Fin 2) → ℝ) (t₀ t₁ : ℝ)
    (uHat : ι → Fin 4 → ℝ) (qMinus qPlus src : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ) :
    aderCorrector γ S ψ t₀ t₁ uHat qMinus qPlus src =
      fun k c ↦ uHat k c - ((spatialMassMatrix ψ S.closedInterior)⁻¹ *ᵥ fun l ↦
        ∫ t in t₀..t₁, dgSemiDiscreteResidual γ S (ψ l) (qMinus t) (qPlus t) (src t) c) k := rfl

@[simp, grind =]
theorem aderCorrector_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (γ : ℝ)
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)
    (ψ : ι → EuclideanSpace ℝ (Fin 2) → ℝ) (t₀ t₁ : ℝ)
    (uHat : ι → Fin 4 → ℝ) (qMinus qPlus src : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ)
    (k : ι) (c : Fin 4) :
    aderCorrector γ S ψ t₀ t₁ uHat qMinus qPlus src k c =
      uHat k c - ((spatialMassMatrix ψ S.closedInterior)⁻¹ *ᵥ fun l ↦
        ∫ t in t₀..t₁, dgSemiDiscreteResidual γ S (ψ l) (qMinus t) (qPlus t) (src t) c) k := rfl

theorem aderQuadratureCorrector_def {ι : Type*} [Fintype ι] [DecidableEq ι] (γ : ℝ)
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)
    (ψ : ι → EuclideanSpace ℝ (Fin 2) → ℝ) (t₀ t₁ : ℝ) (mt : ℕ)
    (uHat : ι → Fin 4 → ℝ) (qMinus qPlus src : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ) :
    aderQuadratureCorrector γ S ψ t₀ t₁ mt uHat qMinus qPlus src =
      fun k c ↦ uHat k c - (t₁ - t₀) *
        ((spatialMassMatrix ψ S.closedInterior)⁻¹ *ᵥ fun l ↦
          ∑ i : Fin mt, Quadrature.unitJacobiWeight 0 mt i *
            dgSemiDiscreteResidual γ S (ψ l)
              (qMinus (t₀ + (t₁ - t₀) * Quadrature.unitJacobiNode 0 mt i))
              (qPlus (t₀ + (t₁ - t₀) * Quadrature.unitJacobiNode 0 mt i))
              (src (t₀ + (t₁ - t₀) * Quadrature.unitJacobiNode 0 mt i)) c) k := rfl

@[simp, grind =]
theorem aderQuadratureCorrector_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (γ : ℝ)
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)
    (ψ : ι → EuclideanSpace ℝ (Fin 2) → ℝ) (t₀ t₁ : ℝ) (mt : ℕ)
    (uHat : ι → Fin 4 → ℝ) (qMinus qPlus src : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ)
    (k : ι) (c : Fin 4) :
    aderQuadratureCorrector γ S ψ t₀ t₁ mt uHat qMinus qPlus src k c =
      uHat k c - (t₁ - t₀) *
        ((spatialMassMatrix ψ S.closedInterior)⁻¹ *ᵥ fun l ↦
          ∑ i : Fin mt, Quadrature.unitJacobiWeight 0 mt i *
            dgSemiDiscreteResidual γ S (ψ l)
              (qMinus (t₀ + (t₁ - t₀) * Quadrature.unitJacobiNode 0 mt i))
              (qPlus (t₀ + (t₁ - t₀) * Quadrature.unitJacobiNode 0 mt i))
              (src (t₀ + (t₁ - t₀) * Quadrature.unitJacobiNode 0 mt i)) c) k := rfl

/-- Steady-state / zero-residual preservation for `aderCorrector`: when the semi-discrete residual
vanishes on `[t₀, t₁]` (`t₀ ≤ t₁`), `aderCorrector` leaves `uHat` unchanged. -/
theorem aderCorrector_zero_residual {ι : Type*} [Fintype ι] [DecidableEq ι] {γ : ℝ}
    {S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2}
    {ψ : ι → EuclideanSpace ℝ (Fin 2) → ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    (uHat : ι → Fin 4 → ℝ) {qMinus qPlus src : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ}
    (hres : ∀ l t c, t ∈ Set.Icc t₀ t₁ →
      dgSemiDiscreteResidual γ S (ψ l) (qMinus t) (qPlus t) (src t) c = 0) :
    aderCorrector γ S ψ t₀ t₁ uHat qMinus qPlus src = uHat := by
  ext k c
  rw [aderCorrector_apply]
  have hint0 : (fun l ↦ ∫ t in t₀..t₁,
      dgSemiDiscreteResidual γ S (ψ l) (qMinus t) (qPlus t) (src t) c) = 0 := by
    ext l
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))
      fun t ht_mem ↦ hres l t c (Set.uIcc_of_le ht ▸ ht_mem), intervalIntegral.integral_zero]
    rfl
  rw [hint0, mulVec_zero, Pi.zero_apply, sub_zero]

/-- Steady-state / zero-residual preservation for `aderQuadratureCorrector`: when the semi-discrete
residual vanishes on `[t₀, t₁]` (`t₀ ≤ t₁`), `aderQuadratureCorrector` leaves `uHat` unchanged. -/
theorem aderQuadratureCorrector_zero_residual {ι : Type*} [Fintype ι] [DecidableEq ι] {γ : ℝ}
    {S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2}
    {ψ : ι → EuclideanSpace ℝ (Fin 2) → ℝ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (mt : ℕ)
    (uHat : ι → Fin 4 → ℝ) {qMinus qPlus src : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ}
    (hres : ∀ l t c, t ∈ Set.Icc t₀ t₁ →
      dgSemiDiscreteResidual γ S (ψ l) (qMinus t) (qPlus t) (src t) c = 0) :
    aderQuadratureCorrector γ S ψ t₀ t₁ mt uHat qMinus qPlus src = uHat := by
  ext k c
  rw [aderQuadratureCorrector_apply]
  have hsum0 : (fun l ↦ ∑ i : Fin mt, Quadrature.unitJacobiWeight 0 mt i *
      dgSemiDiscreteResidual γ S (ψ l)
        (qMinus (t₀ + (t₁ - t₀) * Quadrature.unitJacobiNode 0 mt i))
        (qPlus (t₀ + (t₁ - t₀) * Quadrature.unitJacobiNode 0 mt i))
        (src (t₀ + (t₁ - t₀) * Quadrature.unitJacobiNode 0 mt i)) c) = 0 := by
    ext l
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hnd := Quadrature.unitJacobiNode_mem_Ioo 0 mt i
    have ht_mem : t₀ + (t₁ - t₀) * Quadrature.unitJacobiNode 0 mt i ∈ Set.Icc t₀ t₁ :=
      ⟨by nlinarith [hnd.1], by nlinarith [hnd.2]⟩
    rw [hres l _ c ht_mem, mul_zero]
  rw [hsum0, mulVec_zero, Pi.zero_apply, mul_zero, sub_zero]

/-- **Exact reproduction of smooth modal Euler solutions by `aderCorrector`**: if `U t x =
modalDgEval ψ uHat t x` with $C^1$ modal coefficients solves `SatisfiesEuler2DAt γ U src t x`
on `S.closedInterior × [t₀, t₁]` (`t₀ ≤ t₁`) inside an open spatial set `Ω` with nonzero density,
and `ψ` is linearly independent inside `Module.polyFunSubmodule _ M`, then applying
`aderCorrector` to `uHat t₀` recovers `uHat t₁` exactly. -/
theorem aderCorrector_exact_of_semiDiscrete {ι : Type*} [Fintype ι] [DecidableEq ι]
    {γ : ℝ} {M : ℕ} (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) (hS : S.closedInterior ⊆ Ω)
    {ψ : ι → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ_mem : ∀ k : ι, ψ k ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) M)
    (hψ_li : LinearIndependent ℝ ψ)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁)
    {uHat : ℝ → ι → Fin 4 → ℝ} (huHat : ∀ k c, ContDiff ℝ 1 (fun s ↦ uHat s k c))
    {src : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ}
    (hρ : ∀ t ∈ Set.Icc t₀ t₁, ∀ x ∈ Ω, modalDgEval ψ uHat t x 0 ≠ 0)
    (hpde : ∀ t ∈ Set.Icc t₀ t₁, ∀ x ∈ S.closedInterior,
      SatisfiesEuler2DAt γ (modalDgEval ψ uHat) src t x)
    (hsrc_int : ∀ l c, ∀ t ∈ Set.Icc t₀ t₁,
      IntegrableOn (fun x ↦ ψ l x * src t x c) S.closedInterior) :
    aderCorrector γ S ψ t₀ t₁ (uHat t₀) (modalDgEval ψ uHat) (modalDgEval ψ uHat) src =
      uHat t₁ := by
  have hψ_cd : ∀ k : ι, ContDiffOn ℝ 1 (ψ k) Ω := fun k ↦
    ((FiniteElement.analyticOnNhd_of_mem_polyFunSubmodule (hψ_mem k)).contDiff.contDiffOn).of_le
      le_top
  have hψ_cont : ∀ k : ι, Continuous (ψ k) := fun k ↦
    (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      (hψ_mem k)).1.continuous
  have hM_pd : (spatialMassMatrix ψ S.closedInterior).PosDef :=
    posDef_spatialMassMatrix hψ_mem hψ_li S.isCompact_closedInterior
      (nonempty_interior_simplex_closedInterior S)
  have hM_inv : (spatialMassMatrix ψ S.closedInterior)⁻¹ *
      spatialMassMatrix ψ S.closedInterior = 1 :=
    Matrix.nonsing_inv_mul _
      ((spatialMassMatrix ψ S.closedInterior).isUnit_iff_isUnit_det.mp hM_pd.isUnit)
  have huHat_deriv : ∀ k c t,
      HasDerivAt (fun s ↦ uHat s k c) (deriv (fun s ↦ uHat s k c) t) t := fun k c t ↦
    ((huHat k c).differentiable one_ne_zero t).hasDerivAt
  have hU_deriv : ∀ t x c,
      deriv (fun s ↦ modalDgEval ψ uHat s x) t c =
        ∑ k : ι, ψ k x * deriv (fun s ↦ uHat s k c) t := fun t x c ↦ by
    have hdiff_c : ∀ j : Fin 4, HasDerivAt (fun s ↦ modalDgEval ψ uHat s x j)
        (∑ k : ι, ψ k x * deriv (fun s ↦ uHat s k j) t) t := fun j ↦ by
      have hsum : (fun s ↦ modalDgEval ψ uHat s x j) =
          fun s ↦ ∑ k : ι, ψ k x * uHat s k j := funext fun s ↦ modalDgEval_apply ψ uHat s x j
      rw [hsum]
      exact HasDerivAt.fun_sum fun k _ ↦ (huHat_deriv k j t).const_mul (ψ k x)
    have hdiff : DifferentiableAt ℝ (fun s ↦ modalDgEval ψ uHat s x) t :=
      differentiableAt_pi.mpr fun j ↦ (hdiff_c j).differentiableAt
    rw [← deriv_apply_fin4 hdiff c, (hdiff_c c).deriv]
  have hres_eq : ∀ l c, ∀ t ∈ Set.Icc t₀ t₁,
      dgSemiDiscreteResidual γ S (ψ l) (modalDgEval ψ uHat t) (modalDgEval ψ uHat t)
          (src t) c =
        -(∑ k : ι, spatialMassMatrix ψ S.closedInterior l k *
          deriv (fun s ↦ uHat s k c) t) := by
    intro l c t ht_mem
    have hU_cd : ContDiffOn ℝ 1 (modalDgEval ψ uHat t) Ω := by
      rw [contDiffOn_pi]
      intro j
      have hfun : (fun x ↦ modalDgEval ψ uHat t x j) =
          fun x ↦ ∑ k : ι, ψ k x * uHat t k j := funext fun x ↦ modalDgEval_apply ψ uHat t x j
      rw [hfun]
      exact ContDiffOn.sum fun k _ ↦ (hψ_cd k).mul contDiffOn_const
    have hcons := dgSemiDiscreteResidual_add_timeDeriv_eq_zero_of_satisfiesEuler2DAt S hΩ hS
      hU_cd (hρ t ht_mem) (hpde t ht_mem) (hψ_cd l) c (hsrc_int l c t ht_mem)
    have hdt_int : ∫ x in S.closedInterior, ψ l x * deriv (fun s ↦ modalDgEval ψ uHat s x) t c =
        ∑ k : ι, spatialMassMatrix ψ S.closedInterior l k *
          deriv (fun s ↦ uHat s k c) t := by
      have hfun : (fun x ↦ ψ l x * deriv (fun s ↦ modalDgEval ψ uHat s x) t c) =
          fun x ↦ ∑ k : ι, (ψ l x * ψ k x) * deriv (fun s ↦ uHat s k c) t := by
        ext x; rw [hU_deriv, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      have hint_k : ∀ k : ι,
          IntegrableOn (fun x ↦ (ψ l x * ψ k x) * deriv (fun s ↦ uHat s k c) t)
            S.closedInterior := fun k ↦
        ((((hψ_cont l).mul (hψ_cont k)).mul continuous_const).continuousOn).integrableOn_compact
          S.isCompact_closedInterior
      rw [hfun, integral_finsetSum _ fun k _ ↦ hint_k k]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_mul_const, spatialMassMatrix_apply]
    linarith
  ext k c
  rw [aderCorrector_apply]
  have hvec_eq : (fun l ↦ ∫ t in t₀..t₁,
      dgSemiDiscreteResidual γ S (ψ l) (modalDgEval ψ uHat t) (modalDgEval ψ uHat t)
        (src t) c) =
      -(spatialMassMatrix ψ S.closedInterior *ᵥ fun j ↦ uHat t₁ j c - uHat t₀ j c) := by
    ext l
    rw [intervalIntegral.integral_congr (fun t ht_mem ↦
      hres_eq l c t (Set.uIcc_of_le ht ▸ ht_mem)), intervalIntegral.integral_neg]
    have hint_t : ∀ j : ι, IntervalIntegrable
        (fun t ↦ spatialMassMatrix ψ S.closedInterior l j *
          deriv (fun s ↦ uHat s j c) t) volume t₀ t₁ := fun j ↦
      (continuous_const.mul ((huHat j c).continuous_deriv le_rfl)).intervalIntegrable _ _
    rw [intervalIntegral.integral_finsetSum fun j _ ↦ hint_t j]
    simp only [Pi.neg_apply, mulVec, dotProduct]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ huHat_deriv j c t)
        (((huHat j c).continuous_deriv le_rfl).intervalIntegrable _ _)]
  rw [hvec_eq, mulVec_neg, mulVec_mulVec, hM_inv, one_mulVec, Pi.neg_apply, sub_neg_eq_add]
  ring

/-- **Exact quadrature equivalence between `\eqref{eq:corrector2}` and `\eqref{eq:corrector2a}`**:
when on `[0, 1]` the mapped semi-discrete residual matches a univariate polynomial of degree
strictly less than `2 * mt`, `aderQuadratureCorrector` agrees identically with `aderCorrector`. -/
theorem aderQuadratureCorrector_eq_aderCorrector_of_poly {ι : Type*} [Fintype ι] [DecidableEq ι]
    {γ : ℝ} (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)
    (ψ : ι → EuclideanSpace ℝ (Fin 2) → ℝ) (t₀ t₁ : ℝ) (mt : ℕ)
    (uHat : ι → Fin 4 → ℝ) (qMinus qPlus src : ℝ → EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ)
    (hpoly : ∀ l c, ∃ p : Polynomial ℝ, p.natDegree < 2 * mt ∧ ∀ s ∈ Set.Icc (0 : ℝ) 1,
      dgSemiDiscreteResidual γ S (ψ l)
        (qMinus (t₀ + (t₁ - t₀) * s)) (qPlus (t₀ + (t₁ - t₀) * s))
        (src (t₀ + (t₁ - t₀) * s)) c = p.eval s) :
    aderQuadratureCorrector γ S ψ t₀ t₁ mt uHat qMinus qPlus src =
      aderCorrector γ S ψ t₀ t₁ uHat qMinus qPlus src := by
  by_cases hdt : t₁ - t₀ = 0
  · ext k c
    rw [aderQuadratureCorrector_apply, aderCorrector_apply, hdt, zero_mul, sub_zero,
      show t₁ = t₀ by linarith]
    simp_rw [intervalIntegral.integral_same]
    rw [show (fun _ : ι ↦ (0 : ℝ)) = 0 from rfl, mulVec_zero, Pi.zero_apply, sub_zero]
  · ext k c
    rw [aderQuadratureCorrector_apply, aderCorrector_apply]
    have hvec : (t₁ - t₀) • (fun l ↦ ∑ i : Fin mt, Quadrature.unitJacobiWeight 0 mt i *
        dgSemiDiscreteResidual γ S (ψ l)
          (qMinus (t₀ + (t₁ - t₀) * Quadrature.unitJacobiNode 0 mt i))
          (qPlus (t₀ + (t₁ - t₀) * Quadrature.unitJacobiNode 0 mt i))
          (src (t₀ + (t₁ - t₀) * Quadrature.unitJacobiNode 0 mt i)) c) =
        fun l ↦ ∫ t in t₀..t₁,
          dgSemiDiscreteResidual γ S (ψ l) (qMinus t) (qPlus t) (src t) c := by
      ext l
      obtain ⟨p, hp_deg, hp_eq⟩ := hpoly l c
      have hquad := Quadrature.integral_one_sub_pow_mul_eq_sum_unitJacobi (k := 0) hp_deg
      simp only [pow_zero, one_mul] at hquad
      have hsum_eq : ∑ i : Fin mt, Quadrature.unitJacobiWeight 0 mt i *
          dgSemiDiscreteResidual γ S (ψ l)
            (qMinus (t₀ + (t₁ - t₀) * Quadrature.unitJacobiNode 0 mt i))
            (qPlus (t₀ + (t₁ - t₀) * Quadrature.unitJacobiNode 0 mt i))
            (src (t₀ + (t₁ - t₀) * Quadrature.unitJacobiNode 0 mt i)) c =
          ∫ s in (0 : ℝ)..1, p.eval s := by
        rw [hquad]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hnd := Quadrature.unitJacobiNode_mem_Ioo 0 mt i
        rw [hp_eq _ ⟨hnd.1.le, hnd.2.le⟩]
      have hint_eq : ∫ s in (0 : ℝ)..1,
          dgSemiDiscreteResidual γ S (ψ l)
            (qMinus ((t₁ - t₀) * s + t₀)) (qPlus ((t₁ - t₀) * s + t₀))
            (src ((t₁ - t₀) * s + t₀)) c =
          ∫ s in (0 : ℝ)..1, p.eval s := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le zero_le_one] at hs
        rw [add_comm ((t₁ - t₀) * s) t₀]
        exact hp_eq s hs
      have hcomp := intervalIntegral.integral_comp_mul_add
        (fun t ↦ dgSemiDiscreteResidual γ S (ψ l) (qMinus t) (qPlus t) (src t) c)
        hdt t₀ (a := (0 : ℝ)) (b := 1)
      simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at hcomp
      rw [Pi.smul_apply, smul_eq_mul, hsum_eq, ← hint_eq, hcomp, ← mul_assoc,
        mul_inv_cancel₀ hdt, one_mul]
    have hsmul : (t₁ - t₀) *
        ((spatialMassMatrix ψ S.closedInterior)⁻¹ *ᵥ fun l ↦
          ∑ i : Fin mt, Quadrature.unitJacobiWeight 0 mt i *
            dgSemiDiscreteResidual γ S (ψ l)
              (qMinus (t₀ + (t₁ - t₀) * Quadrature.unitJacobiNode 0 mt i))
              (qPlus (t₀ + (t₁ - t₀) * Quadrature.unitJacobiNode 0 mt i))
              (src (t₀ + (t₁ - t₀) * Quadrature.unitJacobiNode 0 mt i)) c) k =
        ((spatialMassMatrix ψ S.closedInterior)⁻¹ *ᵥ
          ((t₁ - t₀) • fun l ↦ ∑ i : Fin mt, Quadrature.unitJacobiWeight 0 mt i *
            dgSemiDiscreteResidual γ S (ψ l)
              (qMinus (t₀ + (t₁ - t₀) * Quadrature.unitJacobiNode 0 mt i))
              (qPlus (t₀ + (t₁ - t₀) * Quadrature.unitJacobiNode 0 mt i))
              (src (t₀ + (t₁ - t₀) * Quadrature.unitJacobiNode 0 mt i)) c)) k := by
      rw [mulVec_smul, Pi.smul_apply, smul_eq_mul]
    rw [hsmul, hvec]

/-- **Joint ADER predictor-corrector steady-state consistency**: for any smooth steady 2D Euler
solution `(U, src0)` on an open neighborhood `Ω` of `S.closedInterior`, the space-time Taylor
basis predictor has vanishing weak residual `\eqref{eq:predictor2}` for every `M`, `xBar`, `h`,
and both `aderCorrector` and `aderQuadratureCorrector` preserve any modal coefficient vector `uHat`
for every polynomial test basis `ψ` (`ψ l ∈ Module.polyFunSubmodule _ Mp`). -/
theorem aderPredictorCorrector_exact_of_steadyEuler2DAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {γ : ℝ} {M Mp : ℕ} (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 2)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) (hS : S.closedInterior ⊆ Ω)
    {ψ : ι → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ_mem : ∀ k : ι, ψ k ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) Mp)
    (xBar : EuclideanSpace ℝ (Fin 2)) {t₀ t₁ h : ℝ} (ht : t₀ < t₁) (hh : h ≠ 0) (mt : ℕ)
    (uHat : ι → Fin 4 → ℝ) {U src0 : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ}
    (hU_cd : ContDiffOn ℝ 1 U Ω) (hρ : ∀ x ∈ Ω, U x 0 ≠ 0)
    (hpde : ∀ x ∈ S.closedInterior, SatisfiesSteadyEuler2DAt γ U src0 x) :
    IsUnit (spaceTimePredictorMatrix (spaceTimeTaylorBasisFin M xBar t₀ h)
        S.closedInterior t₀ t₁) ∧
      (∀ (α : MvPolynomial.PrincipalLattice 3 M) (c : Fin 4),
        spaceTimeWeakPredictorResidual γ S.closedInterior t₀ t₁
          (spaceTimeTaylorBasis M xBar t₀ h α)
          (fun z ↦ U z.1) (fun z ↦ U z.1) (fun z ↦ src0 z.1) c = 0) ∧
      aderCorrector γ S ψ t₀ t₁ uHat (fun _ ↦ U) (fun _ ↦ U) (fun _ ↦ src0) = uHat ∧
      aderQuadratureCorrector γ S ψ t₀ t₁ mt uHat (fun _ ↦ U) (fun _ ↦ U) (fun _ ↦ src0) =
        uHat := by
  have hunit := isUnit_spaceTimePredictorMatrix_taylorBasis M S xBar ht hh
  have hU_st : ContDiffOn ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) × ℝ ↦ U z.1) (Ω ×ˢ Set.univ) :=
    hU_cd.comp contDiff_fst.contDiffOn (fun _ hz ↦ hz.1)
  have hweak : ∀ (α : MvPolynomial.PrincipalLattice 3 M) (c : Fin 4),
      spaceTimeWeakPredictorResidual γ S.closedInterior t₀ t₁
        (spaceTimeTaylorBasis M xBar t₀ h α)
        (fun z ↦ U z.1) (fun z ↦ U z.1) (fun z ↦ src0 z.1) c = 0 := by
    intro α c
    have hθ : ContDiffOn ℝ 1 (spaceTimeTaylorBasis M xBar t₀ h α) (Ω ×ˢ Set.univ) :=
      ((FiniteElement.analyticOnNhd_of_mem_polyFunSubmodule
        (spaceTimeTaylorBasis_mem_polyFunSubmodule M xBar t₀ h α)).contDiff.contDiffOn).of_le
        le_top
    exact spaceTimeWeakPredictor_exact_of_satisfiesEuler2DAt S ht.le (hΩ.prod isOpen_univ)
      (Set.prod_mono hS (Set.subset_univ _)) hU_st (fun z hz ↦ hρ z.1 hz.1)
      (fun t _ x hx ↦ satisfiesSteadyEuler2DAt_iff_forall_time.mp (hpde x hx) t) hθ c
  have hres0 : ∀ l t c, t ∈ Set.Icc t₀ t₁ →
      dgSemiDiscreteResidual γ S (ψ l) U U src0 c = 0 := fun l _ c _ ↦
    dgSemiDiscreteResidual_eq_zero_of_satisfiesSteadyEuler2DAt S hΩ hS hU_cd hρ hpde
      (((FiniteElement.analyticOnNhd_of_mem_polyFunSubmodule (hψ_mem l)).contDiff.contDiffOn
        ).of_le le_top) c
  exact ⟨hunit, hweak, aderCorrector_zero_residual ht.le uHat hres0,
    aderQuadratureCorrector_zero_residual ht.le mt uHat hres0⟩

/-- Intended-domain non-vacuity witness for ADER predictor-corrector consistency on the
triangulation cell `unitDiamondTriangulation 0` and air state `airWitnessState` ($\gamma = 7/5$).
-/
theorem aderPredictorCorrector_airWitness :
    let S := unitDiamondTriangulation 0
    let ψ : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 1
    let uHat : Fin 1 → Fin 4 → ℝ := fun _ ↦ airWitnessState
    let U : EuclideanSpace ℝ (Fin 2) → Fin 4 → ℝ := fun _ ↦ airWitnessState
    IsUnit (spaceTimePredictorMatrix (spaceTimeTaylorBasisFin 1 0 0 1) S.closedInterior 0 1) ∧
      (∀ (α : MvPolynomial.PrincipalLattice 3 1) (c : Fin 4),
        spaceTimeWeakPredictorResidual (7 / 5) S.closedInterior 0 1
          (spaceTimeTaylorBasis 1 0 0 1 α) (fun z ↦ U z.1) (fun z ↦ U z.1) (fun _ ↦ 0) c = 0) ∧
      aderCorrector (7 / 5) S ψ 0 1 uHat (fun _ ↦ U) (fun _ ↦ U) (fun _ ↦ 0) = uHat ∧
      aderQuadratureCorrector (7 / 5) S ψ 0 1 1 uHat (fun _ ↦ U) (fun _ ↦ U) (fun _ ↦ 0) =
        uHat := by
  intro S ψ uHat U
  have hψ_mem : ∀ k : Fin 1, ψ k ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 2)) 0 := by
    intro _
    rw [Module.mem_polyFunSubmodule_euclidean_iff]
    exact ⟨MvPolynomial.C 1, (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr (by simp),
      fun _ ↦ by dsimp only [ψ]; simp⟩
  exact aderPredictorCorrector_exact_of_steadyEuler2DAt S isOpen_univ (Set.subset_univ _) hψ_mem
    0 zero_lt_one one_ne_zero 1 uHat contDiffOn_const
    (fun _ _ ↦ airWitnessState_isPhysical.density_ne_zero)
    (fun x _ ↦ satisfiesSteadyEuler2DAt_const (7 / 5) airWitnessState x)

end AderCorrector

/-! ### 2. CFL Stability Constraint and Sub-Cell FV Equivalence (`Section 3.4`) -/

section CflStability

/-- Maximum wave-speed magnitude $\max_k |\lambda_k|$ over a 4-component vector of Euler
characteristic eigenvalues (`ms.tex`, line 444). -/
def maxEigenvalueAbs (eig : Fin 4 → ℝ) : ℝ :=
  max |eig 0| (max |eig 1| (max |eig 2| |eig 3|))

theorem maxEigenvalueAbs_def (eig : Fin 4 → ℝ) :
    maxEigenvalueAbs eig = max |eig 0| (max |eig 1| (max |eig 2| |eig 3|)) := rfl

/-- Exact spectral-radius identity `maxEigenvalueAbs (eulerEigenvalues γ U n) = |u_n| + c`. -/
@[simp, grind =]
theorem maxEigenvalueAbs_eulerEigenvalues (γ : ℝ) (U : Fin 4 → ℝ)
    (n : EuclideanSpace ℝ (Fin 2)) :
    maxEigenvalueAbs (eulerEigenvalues γ U n) = |⟪velocity U, n⟫_ℝ| + soundSpeed γ U := by
  rw [maxEigenvalueAbs_def, eulerEigenvalues_zero, eulerEigenvalues_one, eulerEigenvalues_two,
    eulerEigenvalues_three, ← max_assoc |⟪velocity U, n⟫_ℝ|, max_self]
  exact maxEigenvalueAbs_eq γ U n

/-- Explicit DG CFL stability constraint (`\eqref{eqn.cfl}`, `ms.tex` lines 440–446):
$0 < \Delta t < \mathrm{CFL} \cdot \frac{|h_{\min}|}{(2M + 1) |\lambda_{\max}|}$ with
$0 < \mathrm{CFL} < 1 / d$, $0 < |h_{\min}|$, and $0 < |\lambda_{\max}|$. -/
def SatisfiesDgCfl (d M : ℕ) (dt cfl hMin maxSpeed : ℝ) : Prop :=
  0 < dt ∧ 0 < cfl ∧ cfl < 1 / (d : ℝ) ∧ 0 < hMin ∧ 0 < maxSpeed ∧
    dt < cfl * (hMin / ((2 * (M : ℝ) + 1) * maxSpeed))

theorem satisfiesDgCfl_def (d M : ℕ) (dt cfl hMin maxSpeed : ℝ) :
    SatisfiesDgCfl d M dt cfl hMin maxSpeed =
      (0 < dt ∧ 0 < cfl ∧ cfl < 1 / (d : ℝ) ∧ 0 < hMin ∧ 0 < maxSpeed ∧
        dt < cfl * (hMin / ((2 * (M : ℝ) + 1) * maxSpeed))) := rfl

@[simp, grind =]
theorem satisfiesDgCfl_iff (d M : ℕ) (dt cfl hMin maxSpeed : ℝ) :
    SatisfiesDgCfl d M dt cfl hMin maxSpeed ↔
      0 < dt ∧ 0 < cfl ∧ cfl < 1 / (d : ℝ) ∧ 0 < hMin ∧ 0 < maxSpeed ∧
        dt < cfl * (hMin / ((2 * (M : ℝ) + 1) * maxSpeed)) := Iff.rfl

/-- Ratio characterization of `SatisfiesDgCfl` (`(dt / (hMin / ((2M + 1) * maxSpeed))) < cfl`). -/
theorem satisfiesDgCfl_iff_div {d M : ℕ} {dt cfl hMin maxSpeed : ℝ}
    (hdt : 0 < dt) (hcfl : 0 < cfl) (hcfl_lt : cfl < 1 / (d : ℝ))
    (hh : 0 < hMin) (hs : 0 < maxSpeed) :
    SatisfiesDgCfl d M dt cfl hMin maxSpeed ↔
      dt / (hMin / ((2 * (M : ℝ) + 1) * maxSpeed)) < cfl := by
  have hden : 0 < hMin / ((2 * (M : ℝ) + 1) * maxSpeed) := by positivity
  rw [satisfiesDgCfl_iff, div_lt_iff₀ hden]
  exact ⟨fun h ↦ h.2.2.2.2.2, fun h ↦ ⟨hdt, hcfl, hcfl_lt, hh, hs, h⟩⟩

/-- **Sub-cell Finite Volume equivalence** (`ms.tex` lines 447–449): the degree-$M$ DG CFL
condition on mesh size `hMin` is identical to the $M = 0$ Finite Volume CFL condition on a
sub-triangulation of mesh size `hMin / (2 * M + 1)`. -/
theorem satisfiesDgCfl_subcell_fv_iff (d M : ℕ) (dt cfl hMin maxSpeed : ℝ) :
    SatisfiesDgCfl d M dt cfl hMin maxSpeed ↔
      SatisfiesDgCfl d 0 dt cfl (hMin / (2 * (M : ℝ) + 1)) maxSpeed := by
  have hm_pos : (0 : ℝ) < 2 * (M : ℝ) + 1 := by positivity
  rw [satisfiesDgCfl_iff, satisfiesDgCfl_iff]
  simp only [Nat.cast_zero, mul_zero, zero_add, one_mul, div_pos_iff_of_pos_right hm_pos]
  rw [div_div]

/-- Planar area scaling for the $(2M + 1)^2$ sub-cell refinement (`ms.tex` line 448): under linear
rescaling by `(2M + 1)⁻¹` in $\mathbb{R}^2$, Lebesgue measure scales by `(2M + 1)⁻²`. -/
theorem subtriangle_area_scale (M : ℕ) (K : Set (EuclideanSpace ℝ (Fin 2))) :
    ((2 * (M : ℝ) + 1) ^ 2) *
        volume.real ((fun x : EuclideanSpace ℝ (Fin 2) ↦
          ((2 * (M : ℝ) + 1 : ℝ)⁻¹) • x) '' K) =
      volume.real K := by
  let r : ℝ := (2 * (M : ℝ) + 1 : ℝ)⁻¹
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := r • LinearMap.id
  have hr_pos : 0 < r := inv_pos.mpr (by positivity)
  have himg : (fun x : EuclideanSpace ℝ (Fin 2) ↦ r • x) '' K = L '' K := rfl
  have hdet : LinearMap.det L = r ^ 2 := by
    rw [LinearMap.det_smul, finrank_euclideanSpace_fin, LinearMap.det_id, mul_one]
  rw [himg, Measure.real, Measure.addHaar_image_linearMap volume L K, hdet,
    abs_of_nonneg (sq_nonneg r), ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg r),
    ← Measure.real]
  have hm_ne : (2 * (M : ℝ) + 1) ≠ 0 := by positivity
  dsimp only [r]
  field_simp [hm_ne]

/-- Concrete intended-domain $P_3$ air (`airWitnessState`) CFL witness (`d = 2`, `M = 3`,
`cfl = 2 / 5 < 1 / 2`, `hMin = 1 / 10`, `maxSpeed = 3`, `dt = 1 / 1000`). -/
theorem airWitnessState_cfl_witness :
    let ex : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let maxSpeed := maxEigenvalueAbs (eulerEigenvalues (7 / 5) airWitnessState ex)
    maxSpeed = 3 ∧ SatisfiesDgCfl 2 3 (1 / 1000) (2 / 5) (1 / 10) maxSpeed := by
  intro ex maxSpeed
  have hmax : maxSpeed = 3 := by
    dsimp only [maxSpeed, ex]
    rw [airWitnessState_eigenvalues, maxEigenvalueAbs_def]
    change max |(1 : ℝ)| (max |(2 : ℝ)| (max |(2 : ℝ)| |(3 : ℝ)|)) = 3
    norm_num
  refine ⟨hmax, ?_⟩
  rw [hmax, satisfiesDgCfl_iff]
  norm_num

/-- Non-tautology witness: `cfl = 1 / 2` violates the 2D DG condition `CFL < 1 / d`. -/
theorem not_satisfiesDgCfl_exceed_cfl (M : ℕ) (dt hMin maxSpeed : ℝ) :
    ¬ SatisfiesDgCfl 2 M dt (1 / 2) hMin maxSpeed := by
  intro h
  rw [satisfiesDgCfl_iff] at h
  norm_num at h

/-- Non-tautology witness: equality `dt = cfl * (hMin / ((2M + 1) * maxSpeed))` violates strict
inequality in `\eqref{eqn.cfl}`. -/
theorem not_satisfiesDgCfl_exceed_dt (d M : ℕ) (cfl hMin maxSpeed : ℝ) :
    ¬ SatisfiesDgCfl d M (cfl * (hMin / ((2 * (M : ℝ) + 1) * maxSpeed))) cfl hMin maxSpeed := by
  intro h
  rw [satisfiesDgCfl_iff] at h
  exact lt_irrefl _ h.2.2.2.2.2

end CflStability

/-! ### 3. Curved-Boundary Circle Robin ROD Instantiation (`Sections 4.2 and 5.1`) -/

section CircleRobinRod

private lemma stencil_mem_diamond_zero (x : EuclideanSpace ℝ (Fin 2))
    (hx0 : 0 ≤ x 0) (hx1 : 0 ≤ x 1) (hxsum : x 0 + x 1 ≤ 1) :
    x ∈ (unitDiamondTriangulation 0).closedInterior := by
  rw [← simplexChart_image_fullSimplex]
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 - x 0 - x 1, x 0]
  refine ⟨u, ?_, ?_⟩
  · rw [TauCeti.mem_fullSimplex_iff, Fin.sum_univ_two]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i
      · change 0 ≤ 1 - x 0 - x 1; linarith
      · change 0 ≤ x 0; exact hx0
    · change (1 - x 0 - x 1) + x 0 ≤ 1; linarith
  · have hp0 : (unitDiamondTriangulation 0).points 0 = 0 := rfl
    have hp1 : (unitDiamondTriangulation 0).points 1 = WithLp.toLp 2 ![1, 0] := rfl
    have hp2 : (unitDiamondTriangulation 0).points 2 = WithLp.toLp 2 ![0, 1] := rfl
    rw [simplexChart_apply, hp0, hp1, hp2]
    ext i
    fin_cases i <;>
      simp only [u, Fin.isValue, Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply,
        PiLp.sub_apply, PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul] <;>
      ring

/-- **Curved-boundary circle Robin ROD well-posedness (`Sections 4.2 and 5.1`)**: on the circular
curved boundary $\|x_\Gamma\| = R$ ($R > 0$) defined by `EuclideanGeometry.sphereSignedDist R`
with real outward unit normal `n = levelSetNormal (sphereSignedDist R) xΓ`, an interior $P_1$
non-collinear 3-point stencil in `unitDiamondTriangulation 0` and positive distance weights
`rodWeight` yield a positive definite normal matrix `spatialRodNormalMatrix P w`, full row rank of
the Robin constraint matrix `C` whenever `α ≠ 0 ∨ β ≠ 0` (Dirichlet, Neumann, and Robin cases),
invertibility of the stabilized saddle-point matrix `\eqref{eq:systemLSconstrained}`, and a unique
solution `(η, λ)` for arbitrary RHS data `(b, ϱ)`. -/
theorem exists_circle_robinRod_unique_sol {R : ℝ} (hR : 0 < R)
    {xΓ : EuclideanSpace ℝ (Fin 2)}
    (hxΓ : xΓ ∈ EuclideanGeometry.levelSet (EuclideanGeometry.sphereSignedDist R) 0)
    (m xStar : EuclideanSpace ℝ (Fin 2)) {δ : ℝ} (hδ : 0 ≤ δ) (γ_w : ℝ)
    {α β : ℝ} (hαβ : α ≠ 0 ∨ β ≠ 0) :
    let n := levelSetNormal (EuclideanGeometry.sphereSignedDist R) xΓ
    let stencil : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1 / 4, 1 / 4], WithLp.toLp 2 ![1 / 2, 1 / 4],
        WithLp.toLp 2 ![1 / 4, 1 / 2]]
    let basisIdx : Fin 3 → MvPolynomial.PrincipalLattice 2 1 :=
      ![⟨![0, 0], by simp⟩, ⟨![1, 0], by simp⟩, ⟨![0, 1], by simp⟩]
    let P : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of fun q k ↦ spatialPolyVec 1 (stencil q) m (basisIdx k)
    let w : Fin 3 → ℝ := fun q ↦ rodWeight (dist xStar (stencil q)) δ γ_w
    let C : Matrix (Fin 1) (Fin 3) ℝ :=
      Matrix.of fun _ k ↦ robinConstraintRow 1 xΓ m n α β (basisIdx k)
    (∀ q : Fin 3, stencil q ∈ (unitDiamondTriangulation 0).closedInterior) ∧
    (∀ q : Fin 3, 0 < w q) ∧
    (spatialRodNormalMatrix P w).PosDef ∧
    C.HasFullRowRank ∧
    IsUnit (Matrix.stabilizedSaddleMatrix (spatialRodNormalMatrix P w) C 0) ∧
    ∀ (b : Fin 3 → ℝ) (ϱ : Fin 1 → ℝ),
      ∃! z : Fin 3 ⊕ Fin 1 → ℝ,
        Matrix.stabilizedSaddleMatrix (spatialRodNormalMatrix P w) C 0 *ᵥ z = Sum.elim b ϱ := by
  intro n stencil basisIdx P w C
  have hmem : ∀ q : Fin 3, stencil q ∈ (unitDiamondTriangulation 0).closedInterior := fun q ↦ by
    fin_cases q <;>
      exact stencil_mem_diamond_zero _ (by dsimp [stencil]; norm_num)
        (by dsimp [stencil]; norm_num) (by dsimp [stencil]; norm_num)
  have hw : ∀ q : Fin 3, 0 < w q := fun q ↦ rodWeight_pos dist_nonneg hδ γ_w
  have hP_inj : Function.Injective P.mulVec := by
    change Function.Injective (Matrix.toLin' P)
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    have hmul : P *ᵥ v = 0 := by simpa using hv
    have hrow : ∀ q : Fin 3, (P *ᵥ v) q = 0 := fun q ↦ by rw [hmul, Pi.zero_apply]
    have hP00 : P 0 0 = 1 := by simp [P, basisIdx, spatialPolyVec_apply]
    have hP01 : P 0 1 = 1 / 4 - m 0 := by simp [P, stencil, basisIdx, spatialPolyVec_apply]
    have hP02 : P 0 2 = 1 / 4 - m 1 := by simp [P, stencil, basisIdx, spatialPolyVec_apply]
    have hP10 : P 1 0 = 1 := by simp [P, basisIdx, spatialPolyVec_apply]
    have hP11 : P 1 1 = 1 / 2 - m 0 := by simp [P, stencil, basisIdx, spatialPolyVec_apply]
    have hP12 : P 1 2 = 1 / 4 - m 1 := by simp [P, stencil, basisIdx, spatialPolyVec_apply]
    have hP20 : P 2 0 = 1 := by simp [P, basisIdx, spatialPolyVec_apply]
    have hP21 : P 2 1 = 1 / 4 - m 0 := by simp [P, stencil, basisIdx, spatialPolyVec_apply]
    have hP22 : P 2 2 = 1 / 2 - m 1 := by simp [P, stencil, basisIdx, spatialPolyVec_apply]
    have hr0 : P 0 0 * v 0 + P 0 1 * v 1 + P 0 2 * v 2 = 0 := by
      simpa [mulVec, dotProduct, Fin.sum_univ_three, add_assoc] using hrow 0
    have hr1 : P 1 0 * v 0 + P 1 1 * v 1 + P 1 2 * v 2 = 0 := by
      simpa [mulVec, dotProduct, Fin.sum_univ_three, add_assoc] using hrow 1
    have hr2 : P 2 0 * v 0 + P 2 1 * v 1 + P 2 2 * v 2 = 0 := by
      simpa [mulVec, dotProduct, Fin.sum_univ_three, add_assoc] using hrow 2
    rw [hP00, hP01, hP02] at hr0
    rw [hP10, hP11, hP12] at hr1
    rw [hP20, hP21, hP22] at hr2
    have hv1 : v 1 = 0 := by linarith
    have hv2 : v 2 = 0 := by linarith
    rw [hv1, hv2] at hr0
    have hv0 : v 0 = 0 := by linarith
    ext i; fin_cases i <;> assumption
  have hPosDef : (spatialRodNormalMatrix P w).PosDef :=
    spatialRodNormalMatrix_posDef P hw hP_inj
  have hx_norm : ‖xΓ‖ = R := by
    rw [EuclideanGeometry.levelSet_zero_sphereSignedDist] at hxΓ
    simpa [Metric.mem_sphere, dist_zero_right] using hxΓ
  have hn_eq : n = R⁻¹ • xΓ := sphereSignedDist_levelSetNormal hR hx_norm
  have hn_norm : ‖n‖ = 1 := by
    rw [hn_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), hx_norm,
      inv_mul_cancel₀ hR.ne']
  have hn_sq : n 0 ^ 2 + n 1 ^ 2 = 1 := by
    rw [← norm_sq_eq_sum_two, hn_norm, one_pow]
  have hproj : ∀ i : Fin 2, fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i - m i) xΓ n = n i := by
    intro i
    have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y i - m i)
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i) xΓ :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt.sub_const (m i)
    rw [hp.fderiv]
    rfl
  have hC0 : C 0 0 = α := by
    simp [C, basisIdx, robinConstraintRow_def, spatialPolyVec_apply]
  have hC1 : C 0 1 = α * (xΓ 0 - m 0) + β * n 0 := by
    simp [C, basisIdx, robinConstraintRow_def, spatialPolyVec_apply, hproj 0]
  have hC2 : C 0 2 = α * (xΓ 1 - m 1) + β * n 1 := by
    simp [C, basisIdx, robinConstraintRow_def, spatialPolyVec_apply, hproj 1]
  have hnz : ∃ j : Fin 3, C 0 j ≠ 0 := by
    by_cases hα0 : α = 0
    · have hβ0 : β ≠ 0 := hαβ.resolve_left (not_not.mpr hα0)
      by_cases hn0 : n 0 = 0
      · have hn1_sq : n 1 ^ 2 = 1 := by rw [hn0] at hn_sq; linarith
        have hn1 : n 1 ≠ 0 := fun h ↦ by rw [h] at hn1_sq; norm_num at hn1_sq
        refine ⟨2, ?_⟩
        rw [hC2, hα0, zero_mul, zero_add]
        exact mul_ne_zero hβ0 hn1
      · refine ⟨1, ?_⟩
        rw [hC1, hα0, zero_mul, zero_add]
        exact mul_ne_zero hβ0 hn0
    · exact ⟨0, hC0 ▸ hα0⟩
  have hC : C.HasFullRowRank := by
    rw [Matrix.hasFullRowRank_iff_surjective_mulVec]
    intro y
    obtain ⟨j, hj⟩ := hnz
    refine ⟨(y 0 / C 0 j) • Pi.single j 1, ?_⟩
    ext i
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
      Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk])
        (fun h ↦ False.elim (h (Finset.mem_univ j)))]
    simp only [Pi.single_eq_same, mul_one]
    field_simp [hj]
  exact ⟨hmem, hw, hPosDef, hC, (isUnit_spatialRodSaddle_iff hPosDef C).mpr hC,
    fun b ϱ ↦ existsUnique_spatialRodSaddle_mulVec hPosDef hC b ϱ⟩

end CircleRobinRod

end Papers.arxiv_2312_07170

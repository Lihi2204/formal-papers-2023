module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Brodie A. J. Lawson, Kevin Burrage,
Kerrie Mengersen, and Rodrigo Weber dos Santos, "The Fisher Geometry and Geodesics of the
Multivariate Normals, without Differential Geometry", arXiv:2306.01278 (v1),
https://arxiv.org/abs/2306.01278v1. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2306_01278.ParallelTransport
public import Papers.arxiv_2306_01278.PathRefinement
public import Papers.arxiv_2306_01278.SymmetrizedKL

import Papers.arxiv_2306_01278.ScalarGeodesics

/-!
# Geodesic Shooting, Residual Pushforward, Damped Updates, and Fixed Points

This module formalizes the geodesic shooting iteration, residual pushforward maps, damped step
sizes, finite-difference Jacobi sensitivity, and fixed-point theorems from Sections 4.1–4.2 and
Supplementary Section S.4 (Algorithms S1 and S4) of Lawson, Burrage, Mengersen, and dos Santos
(`arXiv:2306.01278v1`), building on `SymmetrizedKL`, `ParallelTransport`, and `PathRefinement`:

- Origin-whitened residual pushforward `mvnResidualFromOriginApprox` and Euclidean residual
  `mvnEuclideanResidual` (proved equal to `θ' - θ` for positive-definite `θ.2`).
- Guarded damped step size `mvnDampedStepSize`, finite-difference Jacobi sensitivity
  `mvnFiniteDiffJacobi`, and guarded shooting velocity update `mvnShootingStep` matching
  Algorithm S1 (`mvnSymKL g θ_t ≤ tol` termination check and denominator guards).
- Exact fixed-point characterization: when `mvnOriginGeodesic 1 v.1 v.2 = θ_t` and `0 ≤ tol`,
  the symmetrized KL error vanishes, the residual vanishes for any origin-preserving
  approximation, `mvnShootingStep` leaves `v` invariant, and `mvnGeodesicFrom μ₀ S₀ R 1 v.1 v.2`
  reaches `(μ₁, S₁)` with Fisher norm equal to `mvnOriginGeodesicDist v.1 v.2`.
- Active-step characterization `mvnShootingStep_eq_add_of_pos` and a concrete bivariate (`Fin 2`)
  witness exhibiting both the exact fixed-point solution branch, an active non-solution update
  step (`tol < mvnSymKL`, nontrivial `Δv`, positive Jacobi sensitivity, and nontrivial update),
  and adaptive dyadic culling from `9` points to `3` points.

## Main declarations

- `Papers.arxiv_2306_01278.mvnResidualFromOriginApprox`,
  `Papers.arxiv_2306_01278.mvnEuclideanOriginApprox`,
  `Papers.arxiv_2306_01278.mvnEuclideanResidual`,
  `Papers.arxiv_2306_01278.mvnEuclideanResidual_eq_sub`,
  `Papers.arxiv_2306_01278.mvnResidualFromOriginApprox_self`
- `Papers.arxiv_2306_01278.mvnDampedStepSize`,
  `Papers.arxiv_2306_01278.mvnFiniteDiffJacobi`,
  `Papers.arxiv_2306_01278.tendsto_mvnFiniteDiffJacobi`
- `Papers.arxiv_2306_01278.mvnShootingStep`,
  `Papers.arxiv_2306_01278.mvnShootingStep_fixed_point`,
  `Papers.arxiv_2306_01278.mvnShootingStep_eq_add_of_pos`,
  `Papers.arxiv_2306_01278.mvnGeodesicFrom_one_of_mvnOriginGeodesic_eq`
- `Papers.arxiv_2306_01278.exists_bivariate_mvnShooting_witness`

All theorems in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source correspondence

- `MVNgeodesics.tex` (`arXiv:2306.01278v1`):
  - Geodesic shooting algorithm `MVNshooting` and residual subfunction `residualVector`:
    Sections 4.1–4.2 (lines 512–523) and Algorithms S1 & S4 (`\label{suppalg:MVNshooting}`,
    lines 843–867 and 962–986; note the minor notation slip
    `p_t` for `\theta_t` on line 851).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_01278

open Filter
open scoped Matrix MatrixOrder RealInnerProductSpace Topology

/-! ### Private square-root inverse helpers -/

section PrivateHelpers

private lemma det_cfcSqrt_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) : 0 < (CFC.sqrt S).det := by
  have hpsd : (CFC.sqrt S).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  refine (hpsd.posDef_iff_det_ne_zero.mpr fun hdet ↦ ?_).det_pos
  have hsq := congrArg Matrix.det (CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg)
  rw [Matrix.det_mul, hdet, zero_mul] at hsq
  exact hS.det_pos.ne' hsq.symm

private lemma cfcSqrt_mul_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) : CFC.sqrt S * (CFC.sqrt S)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_cfcSqrt_pos hS).ne')

private lemma inv_cfcSqrt_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) : (CFC.sqrt S)⁻¹ * CFC.sqrt S = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_cfcSqrt_pos hS).ne')

end PrivateHelpers

/-! ### Residual pushforward, damped shooting step, and geodesic fixed points -/

section ShootingStep

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Residual pushforward map: given an origin-space velocity approximation `approx`, whitens `θ'`
into the origin frame of `θ` via `mvnOriginTarget θ.1 θ.2 1 θ'.1 θ'.2`, evaluates `approx`, and
pushes the resulting tangent vector back to `θ` via `mvnAffineTangent (CFC.sqrt θ.2)`. -/
def mvnResidualFromOriginApprox
    (approx : EuclideanSpace ℝ ι × Matrix ι ι ℝ → EuclideanSpace ℝ ι × Matrix ι ι ℝ)
    (θ θ' : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    EuclideanSpace ℝ ι × Matrix ι ι ℝ :=
  mvnAffineTangent (CFC.sqrt θ.2) (approx (mvnOriginTarget θ.1 θ.2 1 θ'.1 θ'.2))

/-- Defining formula for `mvnResidualFromOriginApprox`. -/
theorem mvnResidualFromOriginApprox_def
    (approx : EuclideanSpace ℝ ι × Matrix ι ι ℝ → EuclideanSpace ℝ ι × Matrix ι ι ℝ)
    (θ θ' : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnResidualFromOriginApprox approx θ θ' =
      mvnAffineTangent (CFC.sqrt θ.2) (approx (mvnOriginTarget θ.1 θ.2 1 θ'.1 θ'.2)) := by rfl

/-- Euclidean origin-space residual approximation `(μ_t, Σ_t - I)`. -/
def mvnEuclideanOriginApprox (θ_t : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    EuclideanSpace ℝ ι × Matrix ι ι ℝ :=
  (θ_t.1, θ_t.2 - 1)

omit [Fintype ι] in
/-- Defining formula for `mvnEuclideanOriginApprox`. -/
theorem mvnEuclideanOriginApprox_def (θ_t : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnEuclideanOriginApprox θ_t = (θ_t.1, θ_t.2 - 1) := by rfl

omit [Fintype ι] in
/-- Value of `mvnEuclideanOriginApprox` at the origin `(0, 1)`. -/
@[simp, grind =]
theorem mvnEuclideanOriginApprox_origin :
    mvnEuclideanOriginApprox ((0 : EuclideanSpace ℝ ι), (1 : Matrix ι ι ℝ)) = (0, 0) := by
  ext <;> simp [mvnEuclideanOriginApprox]

/-- Euclidean residual vector `mvnResidualFromOriginApprox mvnEuclideanOriginApprox`. -/
def mvnEuclideanResidual (θ θ' : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    EuclideanSpace ℝ ι × Matrix ι ι ℝ :=
  mvnResidualFromOriginApprox mvnEuclideanOriginApprox θ θ'

/-- Defining formula for `mvnEuclideanResidual`. -/
theorem mvnEuclideanResidual_def (θ θ' : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnEuclideanResidual θ θ' =
      mvnResidualFromOriginApprox mvnEuclideanOriginApprox θ θ' := by rfl

/-- Exact recovery of the coordinate difference `θ' - θ` by `mvnEuclideanResidual θ θ'` whenever
`θ.2` is positive definite. -/
theorem mvnEuclideanResidual_eq_sub {θ θ' : EuclideanSpace ℝ ι × Matrix ι ι ℝ}
    (hS : θ.2.PosDef) :
    mvnEuclideanResidual θ θ' = θ' - θ := by
  have hCW : CFC.sqrt θ.2 * (CFC.sqrt θ.2)⁻¹ = 1 := cfcSqrt_mul_inv hS
  have hWC : (CFC.sqrt θ.2)⁻¹ * CFC.sqrt θ.2 = 1 := inv_cfcSqrt_mul hS
  have hCt : (CFC.sqrt θ.2)ᵀ = CFC.sqrt θ.2 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg θ.2)).isHermitian
  rw [mvnEuclideanResidual_def, mvnResidualFromOriginApprox_def, mvnEuclideanOriginApprox_def]
  refine Prod.ext ?_ ?_
  · rw [mvnAffineTangent_fst, mvnOriginTarget_fst, Matrix.transpose_one, Matrix.toEuclideanLin,
      ← LinearMap.comp_apply, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      ← Matrix.toLpLin_mul_same, mul_one, hCW, Matrix.toLpLin_one, LinearMap.id_apply]
    rfl
  · simp only [mvnAffineTangent_snd, mvnOriginTarget_snd, Matrix.transpose_one, one_mul, mul_one,
      hCt]
    rw [Matrix.mul_sub, Matrix.sub_mul, mul_one,
      CFC.sqrt_mul_sqrt_self θ.2 hS.posSemidef.nonneg]
    have hmul : CFC.sqrt θ.2 * ((CFC.sqrt θ.2)⁻¹ * θ'.2 * (CFC.sqrt θ.2)⁻¹) * CFC.sqrt θ.2 =
        θ'.2 := by
      calc CFC.sqrt θ.2 * ((CFC.sqrt θ.2)⁻¹ * θ'.2 * (CFC.sqrt θ.2)⁻¹) * CFC.sqrt θ.2
        _ = (CFC.sqrt θ.2 * (CFC.sqrt θ.2)⁻¹) * θ'.2 * ((CFC.sqrt θ.2)⁻¹ * CFC.sqrt θ.2) := by
            simp [Matrix.mul_assoc]
        _ = θ'.2 := by rw [hCW, hWC, one_mul, mul_one]
    rw [hmul]; rfl

/-- Vanishing of `mvnResidualFromOriginApprox approx θ θ` whenever `θ.2` is positive definite and
`approx (0, 1) = (0, 0)`. -/
theorem mvnResidualFromOriginApprox_self
    {approx : EuclideanSpace ℝ ι × Matrix ι ι ℝ → EuclideanSpace ℝ ι × Matrix ι ι ℝ}
    (h0 : approx (0, 1) = (0, 0)) {θ : EuclideanSpace ℝ ι × Matrix ι ι ℝ} (hS : θ.2.PosDef) :
    mvnResidualFromOriginApprox approx θ θ = (0, 0) := by
  have hWC : (CFC.sqrt θ.2)⁻¹ * CFC.sqrt θ.2 = 1 := inv_cfcSqrt_mul hS
  have htarg : mvnOriginTarget θ.1 θ.2 1 θ.1 θ.2 = (0, 1) := by
    refine Prod.ext (by simp [mvnOriginTarget_fst]) ?_
    simp only [mvnOriginTarget_snd, Matrix.transpose_one, one_mul, mul_one]
    nth_rw 2 [← CFC.sqrt_mul_sqrt_self θ.2 hS.posSemidef.nonneg]
    calc (CFC.sqrt θ.2)⁻¹ * (CFC.sqrt θ.2 * CFC.sqrt θ.2) * (CFC.sqrt θ.2)⁻¹
      _ = ((CFC.sqrt θ.2)⁻¹ * CFC.sqrt θ.2) * (CFC.sqrt θ.2 * (CFC.sqrt θ.2)⁻¹) := by
          simp [Matrix.mul_assoc]
      _ = 1 := by rw [hWC, cfcSqrt_mul_inv hS, one_mul]
  rw [mvnResidualFromOriginApprox_def, htarg, h0]
  ext <;> simp [mvnAffineTangent_fst, mvnAffineTangent_snd]

/-- Damped shooting step size `min s ((rNormMax / rNorm) * s)` when `0 < rNorm` (and `0`
otherwise). -/
def mvnDampedStepSize (s rNorm rNormMax : ℝ) : ℝ :=
  if rNorm ≤ 0 then 0 else min s ((rNormMax / rNorm) * s)

/-- Defining formula for `mvnDampedStepSize`. -/
theorem mvnDampedStepSize_def (s rNorm rNormMax : ℝ) :
    mvnDampedStepSize s rNorm rNormMax =
      if rNorm ≤ 0 then 0 else min s ((rNormMax / rNorm) * s) := by rfl

/-- Evaluation of `mvnDampedStepSize` when `0 < rNorm`. -/
theorem mvnDampedStepSize_eq_of_pos (s : ℝ) {rNorm : ℝ} (hr : 0 < rNorm) (rNormMax : ℝ) :
    mvnDampedStepSize s rNorm rNormMax = min s ((rNormMax / rNorm) * s) := by
  rw [mvnDampedStepSize_def]; split_ifs with h
  · exact absurd h hr.not_ge
  · rfl

/-- Nonnegativity of `mvnDampedStepSize` when `0 ≤ s`, `0 < rNorm`, and `0 ≤ rNormMax`. -/
theorem mvnDampedStepSize_nonneg {s rNorm rNormMax : ℝ} (hs : 0 ≤ s) (hr : 0 < rNorm)
    (hmax : 0 ≤ rNormMax) : 0 ≤ mvnDampedStepSize s rNorm rNormMax := by
  rw [mvnDampedStepSize_eq_of_pos s hr rNormMax]
  exact le_min hs (mul_nonneg (div_nonneg hmax hr.le) hs)

/-- `mvnDampedStepSize s rNorm rNormMax ≤ s` for all `0 ≤ s`, `rNorm`, and `rNormMax`. -/
theorem mvnDampedStepSize_le {s : ℝ} (hs : 0 ≤ s) (rNorm rNormMax : ℝ) :
    mvnDampedStepSize s rNorm rNormMax ≤ s := by
  rw [mvnDampedStepSize_def]
  split_ifs
  · exact hs
  · exact min_le_left _ _

/-- When `0 ≤ s`, `0 < rNorm`, and `rNorm ≤ rNormMax`, damping leaves the step size `s` unchanged.
-/
theorem mvnDampedStepSize_eq_of_le {s rNorm rNormMax : ℝ} (hs : 0 ≤ s) (hr : 0 < rNorm)
    (hle : rNorm ≤ rNormMax) : mvnDampedStepSize s rNorm rNormMax = s := by
  rw [mvnDampedStepSize_eq_of_pos s hr rNormMax]; refine min_eq_left ?_
  have h1 : 1 ≤ rNormMax / rNorm := (one_le_div hr).mpr hle; nlinarith

/-- Finite-difference Jacobi sensitivity `h⁻¹ • (G(v + h Δv) - G(v))` at `t = 1`. -/
def mvnFiniteDiffJacobi (v Δv : EuclideanSpace ℝ ι × Matrix ι ι ℝ) (h : ℝ) :
    EuclideanSpace ℝ ι × Matrix ι ι ℝ :=
  h⁻¹ • (mvnOriginGeodesic 1 (v.1 + h • Δv.1) (v.2 + h • Δv.2) - mvnOriginGeodesic 1 v.1 v.2)

/-- Defining formula for `mvnFiniteDiffJacobi`. -/
theorem mvnFiniteDiffJacobi_def (v Δv : EuclideanSpace ℝ ι × Matrix ι ι ℝ) (h : ℝ) :
    mvnFiniteDiffJacobi v Δv h =
      h⁻¹ • (mvnOriginGeodesic 1 (v.1 + h • Δv.1) (v.2 + h • Δv.2) -
        mvnOriginGeodesic 1 v.1 v.2) := by rfl

/-- Convergence of the finite-difference Jacobi estimate `mvnFiniteDiffJacobi v Δv h` to the exact
Jacobi field `mvnJacobiField v Δv 1` as `h → 0` (`h ≠ 0`) for any symmetric base matrix `v.2`. -/
theorem tendsto_mvnFiniteDiffJacobi {v : EuclideanSpace ℝ ι × Matrix ι ι ℝ} (hv : v.2.IsSymm)
    (Δv : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    Filter.Tendsto (mvnFiniteDiffJacobi v Δv) (𝓝[≠] 0) (𝓝 (mvnJacobiField v Δv 1)) :=
  tendsto_slope_mvnOriginGeodesic_perturb_one hv Δv

/-- Single iteration of origin-frame geodesic shooting (Algorithm S1): returns `v` unchanged if
`mvnSymKL g θ_t ≤ tol` or if any step denominator (`rNorm`, `‖Δv‖_I`, `tol`, `‖j‖_g²`) is
nonpositive; otherwise evaluates residual `r`, backward transport `Δv`, step `h = tol / ‖Δv‖_I`,
Jacobi sensitivity `j`, and damped step size `s` to return `v + s • Δv`. -/
def mvnShootingStep
    (approx : EuclideanSpace ℝ ι × Matrix ι ι ℝ → EuclideanSpace ℝ ι × Matrix ι ι ℝ)
    (backTransport : (EuclideanSpace ℝ ι × Matrix ι ι ℝ) →
      (EuclideanSpace ℝ ι × Matrix ι ι ℝ) → EuclideanSpace ℝ ι × Matrix ι ι ℝ)
    (tol rNormMax : ℝ) (θ_t v : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    EuclideanSpace ℝ ι × Matrix ι ι ℝ :=
  let g := mvnOriginGeodesic 1 v.1 v.2
  if mvnSymKL g θ_t ≤ tol then v
  else
    let r := mvnResidualFromOriginApprox approx g θ_t
    let rNorm := mvnFisherNorm g.2 r
    let Δv := backTransport r v
    let ΔvNorm := mvnFisherNorm 1 Δv
    if rNorm ≤ 0 ∨ ΔvNorm ≤ 0 ∨ tol ≤ 0 then v
    else
      let h := tol / ΔvNorm
      let j := mvnFiniteDiffJacobi v Δv h
      if mvnFisherNormSq g.2 j ≤ 0 then v
      else
        let s := mvnDampedStepSize (mvnShootingStepSize θ_t g j) rNorm rNormMax
        v + s • Δv

/-- Defining formula for `mvnShootingStep`. -/
theorem mvnShootingStep_def
    (approx : EuclideanSpace ℝ ι × Matrix ι ι ℝ → EuclideanSpace ℝ ι × Matrix ι ι ℝ)
    (backTransport : (EuclideanSpace ℝ ι × Matrix ι ι ℝ) →
      (EuclideanSpace ℝ ι × Matrix ι ι ℝ) → EuclideanSpace ℝ ι × Matrix ι ι ℝ)
    (tol rNormMax : ℝ) (θ_t v : EuclideanSpace ℝ ι × Matrix ι ι ℝ) :
    mvnShootingStep approx backTransport tol rNormMax θ_t v =
      let g := mvnOriginGeodesic 1 v.1 v.2
      if mvnSymKL g θ_t ≤ tol then v
      else
        let r := mvnResidualFromOriginApprox approx g θ_t
        let rNorm := mvnFisherNorm g.2 r
        let Δv := backTransport r v
        let ΔvNorm := mvnFisherNorm 1 Δv
        if rNorm ≤ 0 ∨ ΔvNorm ≤ 0 ∨ tol ≤ 0 then v
        else
          let h := tol / ΔvNorm
          let j := mvnFiniteDiffJacobi v Δv h
          if mvnFisherNormSq g.2 j ≤ 0 then v
          else
            let s := mvnDampedStepSize (mvnShootingStepSize θ_t g j) rNorm rNormMax
            v + s • Δv := by rfl

/-- Zero symmetrized KL termination error when `v` reaches `θ_t`
(`mvnOriginGeodesic 1 v.1 v.2 = θ_t`). -/
theorem mvnSymKL_eq_zero_of_mvnOriginGeodesic_eq {v θ_t : EuclideanSpace ℝ ι × Matrix ι ι ℝ}
    (hv2 : v.2.IsSymm) (hv : mvnOriginGeodesic 1 v.1 v.2 = θ_t) :
    mvnSymKL (mvnOriginGeodesic 1 v.1 v.2) θ_t = 0 := by
  have hpd : (mvnOriginGeodesic 1 v.1 v.2).2.PosDef := posDef_mvnOriginGeodesic_snd hv2 1 v.1
  rw [← hv]; exact mvnSymKL_self _ hpd

/-- Zero residual vector when `v` reaches `θ_t` and `approx (0, 1) = (0, 0)`. -/
theorem mvnResidualFromOriginApprox_eq_zero_of_mvnOriginGeodesic_eq
    {approx : EuclideanSpace ℝ ι × Matrix ι ι ℝ → EuclideanSpace ℝ ι × Matrix ι ι ℝ}
    (h0 : approx (0, 1) = (0, 0)) {v θ_t : EuclideanSpace ℝ ι × Matrix ι ι ℝ}
    (hv2 : v.2.IsSymm) (hv : mvnOriginGeodesic 1 v.1 v.2 = θ_t) :
    mvnResidualFromOriginApprox approx (mvnOriginGeodesic 1 v.1 v.2) θ_t = 0 := by
  have hpd : (mvnOriginGeodesic 1 v.1 v.2).2.PosDef := posDef_mvnOriginGeodesic_snd hv2 1 v.1
  rw [← hv]; exact mvnResidualFromOriginApprox_self h0 hpd

/-- Exact geodesic fixed-point theorem for shooting: if `v` (`v.2.IsSymm`) solves the origin
shooting problem `mvnOriginGeodesic 1 v.1 v.2 = θ_t` and `0 ≤ tol`, then the termination check
`mvnSymKL g θ_t ≤ tol` triggers and `mvnShootingStep approx backTransport tol rNormMax θ_t v = v`.
-/
theorem mvnShootingStep_fixed_point
    (approx : EuclideanSpace ℝ ι × Matrix ι ι ℝ → EuclideanSpace ℝ ι × Matrix ι ι ℝ)
    (backTransport : (EuclideanSpace ℝ ι × Matrix ι ι ℝ) →
      (EuclideanSpace ℝ ι × Matrix ι ι ℝ) → EuclideanSpace ℝ ι × Matrix ι ι ℝ)
    {tol : ℝ} (htol : 0 ≤ tol) (rNormMax : ℝ) {v θ_t : EuclideanSpace ℝ ι × Matrix ι ι ℝ}
    (hv2 : v.2.IsSymm) (hv : mvnOriginGeodesic 1 v.1 v.2 = θ_t) :
    mvnShootingStep approx backTransport tol rNormMax θ_t v = v := by
  rw [mvnShootingStep_def]; dsimp only
  rw [mvnSymKL_eq_zero_of_mvnOriginGeodesic_eq hv2 hv]
  split_ifs
  rfl

/-- Active-step evaluation of `mvnShootingStep` when `tol < mvnSymKL g θ_t` and all step
denominators are strictly positive. -/
theorem mvnShootingStep_eq_add_of_pos
    {approx : EuclideanSpace ℝ ι × Matrix ι ι ℝ → EuclideanSpace ℝ ι × Matrix ι ι ℝ}
    {backTransport : (EuclideanSpace ℝ ι × Matrix ι ι ℝ) →
      (EuclideanSpace ℝ ι × Matrix ι ι ℝ) → EuclideanSpace ℝ ι × Matrix ι ι ℝ}
    {tol : ℝ} (htol : 0 < tol) (rNormMax : ℝ)
    {θ_t v : EuclideanSpace ℝ ι × Matrix ι ι ℝ}
    (hkl : tol < mvnSymKL (mvnOriginGeodesic 1 v.1 v.2) θ_t)
    (hr : 0 < mvnFisherNorm (mvnOriginGeodesic 1 v.1 v.2).2
      (mvnResidualFromOriginApprox approx (mvnOriginGeodesic 1 v.1 v.2) θ_t))
    (hΔv : 0 < mvnFisherNorm 1
      (backTransport
        (mvnResidualFromOriginApprox approx (mvnOriginGeodesic 1 v.1 v.2) θ_t) v))
    (hj : 0 < mvnFisherNormSq (mvnOriginGeodesic 1 v.1 v.2).2
      (mvnFiniteDiffJacobi v
        (backTransport
          (mvnResidualFromOriginApprox approx (mvnOriginGeodesic 1 v.1 v.2) θ_t) v)
        (tol / mvnFisherNorm 1
          (backTransport
            (mvnResidualFromOriginApprox approx (mvnOriginGeodesic 1 v.1 v.2) θ_t) v)))) :
    mvnShootingStep approx backTransport tol rNormMax θ_t v =
      let g := mvnOriginGeodesic 1 v.1 v.2
      let r := mvnResidualFromOriginApprox approx g θ_t
      let rNorm := mvnFisherNorm g.2 r
      let Δv := backTransport r v
      let h := tol / mvnFisherNorm 1 Δv
      let j := mvnFiniteDiffJacobi v Δv h
      let s := mvnDampedStepSize (mvnShootingStepSize θ_t g j) rNorm rNormMax
      v + s • Δv := by
  rw [mvnShootingStep_def]; dsimp only
  split_ifs with h1 h2 h3
  · exact absurd h1 hkl.not_ge
  · rcases h2 with h2 | h2 | h2
    · exact absurd h2 hr.not_ge
    · exact absurd h2 hΔv.not_ge
    · exact absurd h2 htol.not_ge
  · exact absurd h3 hj.not_ge
  · rfl

/-- Exact endpoint and Fisher–Rao norm recovery in the original parameter coordinates: if
`mvnOriginGeodesic 1 v.1 v.2 = mvnOriginTarget μ₀ S₀ R μ₁ S₁`, then
`mvnGeodesicFrom μ₀ S₀ R 1 v.1 v.2 = (μ₁, S₁)` and the pushed-back velocity
`mvnAffineTangent (mvnOriginMatrix S₀ R) v` has Fisher norm at `S₀` equal to
`mvnOriginGeodesicDist v.1 v.2`. -/
theorem mvnGeodesicFrom_one_of_mvnOriginGeodesic_eq (μ₀ : EuclideanSpace ℝ ι)
    {S₀ R : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) (hR : R ∈ Matrix.orthogonalGroup ι ℝ)
    (μ₁ : EuclideanSpace ℝ ι) (S₁ : Matrix ι ι ℝ) {v : EuclideanSpace ℝ ι × Matrix ι ι ℝ}
    (hv : mvnOriginGeodesic 1 v.1 v.2 = mvnOriginTarget μ₀ S₀ R μ₁ S₁) :
    mvnGeodesicFrom μ₀ S₀ R 1 v.1 v.2 = (μ₁, S₁) ∧
      mvnFisherNorm S₀ (mvnAffineTangent (mvnOriginMatrix S₀ R) v) =
        mvnOriginGeodesicDist v.1 v.2 :=
  ⟨by rw [mvnGeodesicFrom_def, hv]; exact mvnAffineParam_mvnOriginMatrix_target μ₀ hS₀ hR μ₁ S₁,
   by rw [mvnFisherNorm_mvnOriginMatrix hS₀ hR, ← mvnOriginGeodesicDist_eq_mvnFisherNorm]⟩

end ShootingStep

/-! ### Concrete bivariate (`Fin 2`) shooting and dyadic culling witness -/

private lemma bivariate_active_step_kl_and_ne :
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1]
    let S₀ : Matrix (Fin 2) (Fin 2) ℝ := 1 + mvnOuter w w
    (1 / 16 : ℝ) < mvnSymKL (mvnOriginGeodesic 1 (0 : EuclideanSpace ℝ (Fin 2)) 0) (0, S₀) ∧
      mvnShootingStep mvnEuclideanOriginApprox (fun r _ ↦ r) (1 / 16) 10 (0, S₀) (0, 0) ≠
        (0, 0) := by
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1]
  let M : Matrix (Fin 2) (Fin 2) ℝ := mvnOuter w w
  let P : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • M
  let S₀ : Matrix (Fin 2) (Fin 2) ℝ := 1 + M
  let z₀ : EuclideanSpace ℝ (Fin 2) := 0
  let Z₀ : Matrix (Fin 2) (Fin 2) ℝ := 0
  have hS₀_inv : S₀⁻¹ = 1 - (1 / 3 : ℝ) • M := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [S₀, M, Matrix.mul_apply, Fin.sum_univ_two, w]
  have hkl0 : (1 / 16 : ℝ) < mvnSymKL ((0 : EuclideanSpace ℝ (Fin 2)), (1 : Matrix _ _ _))
      (0, S₀) := by
    rw [mvnSymKL_def, sub_self, map_zero, inner_zero_left, add_zero, mul_one, inv_one, one_mul,
      hS₀_inv]
    have htr : ((1 - (1 / 3 : ℝ) • M) + (1 + M) - (2 : ℝ) • 1).trace = 4 / 3 := by
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.add_apply,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, M, w]
      norm_num
    rw [htr]; norm_num
  have hkl : (1 / 16 : ℝ) < mvnSymKL (mvnOriginGeodesic 1 z₀ Z₀) (0, S₀) := by
    change _ < mvnSymKL (mvnOriginGeodesic 1 0 0) _
    rwa [mvnOriginGeodesic_zero_vel]
  refine ⟨hkl, ?_⟩
  have hPP : P * P = P := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [P, M, Matrix.mul_apply, Fin.sum_univ_two, w]
  have hM2_tr : (M * M).trace = 4 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, M, w]
    norm_num
  have hr_act : mvnResidualFromOriginApprox mvnEuclideanOriginApprox (0, 1) (0, S₀) = (0, M) := by
    rw [← mvnEuclideanResidual_def, mvnEuclideanResidual_eq_sub Matrix.PosDef.one]
    exact Prod.ext (sub_zero 0) (add_sub_cancel_left 1 M)
  have hfn_M : mvnFisherNormSq (1 : Matrix (Fin 2) (Fin 2) ℝ) (0, M) = 2 := by
    rw [mvnFisherNormSq_def, mvnFisherInner_def, map_zero, inner_zero_left, zero_add,
      inv_one, one_mul, mul_one, hM2_tr]
    norm_num
  have hrn_pos : 0 < mvnFisherNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) (0, M) := by
    rw [mvnFisherNorm_def, hfn_M]; norm_num
  let h : ℝ := (1 / 16 : ℝ) / mvnFisherNorm 1 (0, M)
  let c₁ : ℝ := (Real.exp (2 * h) - 1) / (2 * h)
  have hh_pos : 0 < h := by
    dsimp [h]; rw [mvnFisherNorm_def, hfn_M]; positivity
  have hc₁_pos : 0 < c₁ :=
    div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))) (by linarith)
  have hj_eq : mvnFiniteDiffJacobi (z₀, Z₀) (0, M) h = (0, c₁ • M) := by
    rw [mvnFiniteDiffJacobi_def, zero_add, zero_add, smul_zero,
      show h • M = (2 * h) • P by dsimp [P]; rw [smul_smul]; congr 1; ring,
      mvnOriginGeodesic_zero_fst, one_smul, exp_smul_idempotent hPP, mvnOriginGeodesic_zero_vel]
    refine Prod.ext (by simp) ?_
    change h⁻¹ • ((1 + (Real.exp (2 * h) - 1) • P) - 1) = c₁ • M
    rw [add_sub_cancel_left, smul_smul, show P = (1 / 2 : ℝ) • M from rfl, smul_smul]
    congr 1; dsimp [c₁]; field_simp [hh_pos.ne']
  have hj_norm : mvnFisherNormSq (1 : Matrix (Fin 2) (Fin 2) ℝ) (0, c₁ • M) = 2 * c₁ ^ 2 := by
    rw [mvnFisherNormSq_def, mvnFisherInner_def, map_zero, inner_zero_left, zero_add,
      inv_one, one_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      Matrix.trace_smul, smul_eq_mul, hM2_tr]
    ring
  have hj_pos : 0 < mvnFisherNormSq (1 : Matrix (Fin 2) (Fin 2) ℝ) (0, c₁ • M) := by
    rw [hj_norm]; positivity
  have hinner : mvnFisherInner (1 : Matrix (Fin 2) (Fin 2) ℝ) ((0, S₀) - (0, 1)) (0, c₁ • M) =
      2 * c₁ := by
    have hsub : ((0 : EuclideanSpace ℝ (Fin 2)), S₀) - (0, 1) = (0, M) :=
      Prod.ext (sub_zero 0) (add_sub_cancel_left 1 M)
    rw [hsub, mvnFisherInner_def, map_zero, inner_zero_left, zero_add, inv_one, one_mul,
      mul_one, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hM2_tr]
    ring
  have hs_raw : 0 < mvnShootingStepSize (0, S₀) (0, 1) (0, c₁ • M) := by
    rw [mvnShootingStepSize_def, hinner, hj_norm]; positivity
  have hs_pos : 0 < mvnDampedStepSize (mvnShootingStepSize (0, S₀) (0, 1) (0, c₁ • M))
      (mvnFisherNorm 1 (0, M)) 10 := by
    rw [mvnDampedStepSize_eq_of_pos _ hrn_pos 10]
    exact lt_min hs_raw (mul_pos (div_pos (by norm_num) hrn_pos) hs_raw)
  have hstep : mvnShootingStep mvnEuclideanOriginApprox (fun r _ ↦ r) (1 / 16) 10 (0, S₀)
      (z₀, Z₀) = (z₀, Z₀) + mvnDampedStepSize (mvnShootingStepSize (0, S₀) (0, 1) (0, c₁ • M))
      (mvnFisherNorm 1 (0, M)) 10 • (0, M) := by
    rw [mvnShootingStep_def]; dsimp only
    rw [mvnOriginGeodesic_zero_vel, ite_eq_right hkl0.not_ge, hr_act,
      ite_eq_right (not_or.mpr ⟨hrn_pos.not_ge, not_or.mpr ⟨hrn_pos.not_ge, by norm_num⟩⟩)]
    change (if mvnFisherNormSq 1 (mvnFiniteDiffJacobi (z₀, Z₀) (0, M) h) ≤ 0 then (z₀, Z₀)
      else (z₀, Z₀) + mvnDampedStepSize
        (mvnShootingStepSize (0, S₀) (0, 1) (mvnFiniteDiffJacobi (z₀, Z₀) (0, M) h))
        (mvnFisherNorm 1 (0, M)) 10 • (0, M)) = _
    rw [hj_eq, ite_eq_right hj_pos.not_ge]
  intro h0
  change mvnShootingStep mvnEuclideanOriginApprox (fun r _ ↦ r) (1 / 16) 10 (0, S₀)
    (z₀, Z₀) = (0, 0) at h0
  rw [hstep, show (z₀, Z₀) = (0 : EuclideanSpace ℝ (Fin 2) × Matrix (Fin 2) (Fin 2) ℝ) from rfl,
    zero_add] at h0
  have h00 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) × Matrix (Fin 2) (Fin 2) ℝ ↦ p.2 0 0) h0
  change mvnDampedStepSize (mvnShootingStepSize (0, S₀) (0, 1) (0, c₁ • M))
      (mvnFisherNorm 1 (0, M)) 10 * M 0 0 = 0 at h00
  have hM_val : M 0 0 = 1 := by norm_num [M, w]
  rw [hM_val, mul_one] at h00
  exact hs_pos.ne' h00

/-- Concrete bivariate (`Fin 2`) witness with non-diagonal positive-definite covariances,
non-zero mean shift, and non-diagonal symmetric geodesic velocity verifying strict positivity of
`mvnSymKL`, non-vanishing Euclidean residual, exact shooting fixed-point invariance at the
geodesic target, an active non-solution shooting step update (`tol < mvnSymKL`, nontrivial `Δv`,
nonzero Jacobi sensitivity, and `mvnShootingStep ... ≠ v₀`), and `2`-step adaptive dyadic culling
from `9` points (`m = 3`) to `3` points preserving endpoints, midpoint, and Fisher–Rao distance. -/
theorem exists_bivariate_mvnShooting_witness :
    ∃ (μ₀ μ₁ x : EuclideanSpace ℝ (Fin 2)) (S₀ S₁ B : Matrix (Fin 2) (Fin 2) ℝ),
      μ₀ ≠ μ₁ ∧ S₀.PosDef ∧ S₁.PosDef ∧ S₀ 0 1 ≠ 0 ∧ S₁ 0 1 ≠ 0 ∧ B.IsSymm ∧ B 0 1 ≠ 0 ∧
      0 < mvnSymKL (μ₀, S₀) (μ₁, S₁) ∧
      mvnEuclideanResidual (μ₀, S₀) (μ₁, S₁) ≠ 0 ∧
      mvnSymKL (mvnOriginGeodesic 1 x B) (mvnOriginGeodesic 1 x B) = 0 ∧
      mvnShootingStep mvnEuclideanOriginApprox (fun r _ ↦ r) (1 / 1000000) 1
        (mvnOriginGeodesic 1 x B) (x, B) = (x, B) ∧
      (1 / 16 : ℝ) < mvnSymKL (mvnOriginGeodesic 1 (0 : EuclideanSpace ℝ (Fin 2)) 0) (0, S₀) ∧
      mvnShootingStep mvnEuclideanOriginApprox (fun r _ ↦ r) (1 / 16) 10 (0, S₀) (0, 0) ≠
        (0, 0) ∧
      mvnCullDyadicPointsToThree (m := 3) (by norm_num)
        (mvnGeodesicDyadicPoints μ₀ S₀ 1 x B 3) 1 = mvnGeodesicFrom μ₀ S₀ 1 (1 / 2) x B ∧
      (∑ k : Fin (2 ^ (3 - 1)),
        mvnFisherNorm
          (mvnCullDyadicPoints (m := 3) (by norm_num)
            (mvnGeodesicDyadicPoints μ₀ S₀ 1 x B 3) k.castSucc).2
          (mvnCullDyadicVelocities (m := 3) (by norm_num)
            (mvnGeodesicDyadicVelocities S₀ 1 x B 3) k)) =
        mvnOriginGeodesicDist x B := by
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1]
  let w' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), -2]
  let μ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 2]
  let μ₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, (3 : ℝ)]
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), -1]
  let S₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), 1], ![1, 2]]
  let S₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(2 : ℝ), -2], ![-2, 5]]
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 2], ![2, -1]]
  have hS₀_eq : S₀ = 1 + mvnOuter w w := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [S₀, w]
  have hS₀ : S₀.PosDef := by
    rw [hS₀_eq]; exact Matrix.PosDef.one.add_posSemidef (posSemidef_mvnOuter_self w)
  have hS₁ : S₁.PosDef := by
    have h : S₁ = 1 + mvnOuter w' w' := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [S₁, w']
    rw [h]; exact Matrix.PosDef.one.add_posSemidef (posSemidef_mvnOuter_self w')
  have hB : B.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hμ_ne : μ₀ ≠ μ₁ := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [μ₀, μ₁] at h0
  have hkl_pos : 0 < mvnSymKL (μ₀, S₀) (μ₁, S₁) :=
    lt_of_le_of_ne (mvnSymKL_nonneg μ₀ μ₁ hS₀ hS₁) (Ne.symm fun h0 ↦
      hμ_ne (congrArg Prod.fst ((mvnSymKL_eq_zero_iff μ₀ μ₁ hS₀ hS₁).mp h0)))
  have hres_ne : mvnEuclideanResidual (μ₀, S₀) (μ₁, S₁) ≠ 0 := by
    rw [mvnEuclideanResidual_eq_sub hS₀]
    exact fun h0 ↦ hμ_ne (sub_eq_zero.mp (congrArg Prod.fst h0)).symm
  obtain ⟨hkl_act, hact_ne⟩ := bivariate_active_step_kl_and_ne
  rw [← hS₀_eq] at hkl_act hact_ne
  have hR : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ :=
    one_mem (Matrix.orthogonalGroup (Fin 2) ℝ)
  refine ⟨μ₀, μ₁, x, S₀, S₁, B, hμ_ne, hS₀, hS₁, by norm_num [S₀], by norm_num [S₁], hB,
    by norm_num [B], hkl_pos, hres_ne,
    mvnSymKL_eq_zero_of_mvnOriginGeodesic_eq (v := (x, B)) hB rfl,
    mvnShootingStep_fixed_point mvnEuclideanOriginApprox (fun r _ ↦ r)
      (by norm_num : (0 : ℝ) ≤ 1 / 1000000) 1 (v := (x, B)) hB rfl,
    hkl_act, hact_ne,
    (mvnCullDyadicPointsToThree_mvnGeodesicDyadicPoints μ₀ hS₀ hR x B (m := 3)
      (by norm_num)).2.1,
    sum_mvnCullDyadic_length_eq μ₀ hS₀ hR x hB (m := 3) (by norm_num)⟩

end Papers.arxiv_2306_01278

end

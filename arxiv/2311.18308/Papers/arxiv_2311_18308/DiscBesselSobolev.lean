module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongqian Han, "Symplectic Representation
   and Turbulent Global Solutions of Incompressible Navier-Stokes Equations in $\R^3$",
   arXiv:2311.18308 (arXiv:2311.18308v1), https://arxiv.org/abs/2311.18308. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Analysis.PDE.ClassicalSolution
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
import PaperLib.Analysis.SpecialFunctions.BesselZero
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Global $H^\infty(D_0)$ Sobolev Regularity of 2D Disc Dirichlet Eigenfunctions

This module proves that every smooth classical/weak Dirichlet eigenfunction $W$ of $-\Delta$ on
the open 2D disc $D_0 = \{x \in \mathbb{R}^2 \mid \|x\| < R_0\}$ extends smoothly to all of
$\mathbb{R}^2$ as a finite linear combination of canonical unit-disk Bessel eigenmodes
`Real.unitDiskBesselCosMode` and `Real.unitDiskBesselSinMode`, and hence lies in
$W^{k,2}(D_0)$ for every $k \in \mathbb{N}$ ($H^2(D_0) \cap H^\infty(D_0)$) in Section 3 of
Yongqian Han (`arXiv:2311.18308v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_18308.exists_contDiff_eqOn_ball_of_discDirichletEigenfunction`:
  smooth global $C^\infty(\mathbb{R}^2)$ extension of any weak/classical Dirichlet eigenfunction
  on `Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀` via polar Fourier–Bessel separation,
  Wronskian uniqueness, and harmonic-polynomial testing against $H^1_0(D_0)$.
* `Papers.arxiv_2311_18308.exists_wkp_value_ae_eq_of_discDirichletEigenfunction`:
  global $H^k(D_0)$ ($W^{k,2}(D_0)$) membership for every $k \in \mathbb{N}$
  ($H^2(D_0) \cap H^\infty(D_0)$).

## Source correspondence

* Section 3 of `main.tex` (`arXiv:2311.18308v2`, lines 395–420):
  2D disc Dirichlet eigenfunctions belong to $H^2(D_0) \cap H^\infty(D_0)$.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2311_18308

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open TauCeti TauCeti.PDE
open scoped ContDiff ENNReal Gradient InnerProductSpace Interval Pointwise Real Topology

/-! ### 1. Polar Coordinates, Polar Frame, and Polar Laplacian Identity -/

private def e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)

private def e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)

private def polarUnitR (θ : ℝ) : EuclideanSpace ℝ (Fin 2) := Real.cos θ • e0 + Real.sin θ • e1

private def polarUnitT (θ : ℝ) : EuclideanSpace ℝ (Fin 2) := (-Real.sin θ) • e0 + Real.cos θ • e1

private def polarVec (r θ : ℝ) : EuclideanSpace ℝ (Fin 2) := r • polarUnitR θ

private theorem polarVec_eq_toLp (r θ : ℝ) :
    polarVec r θ = WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ] := by
  ext i; fin_cases i <;> simp [polarVec, polarUnitR, e0, e1]

private theorem polarVec_add_two_pi (r θ : ℝ) : polarVec r (θ + 2 * Real.pi) = polarVec r θ := by
  simp [polarVec, polarUnitR, Real.cos_add_two_pi, Real.sin_add_two_pi]

private theorem norm_sq_polarVec (r θ : ℝ) : ‖polarVec r θ‖ ^ 2 = r ^ 2 := by
  rw [polarVec_eq_toLp, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ

private theorem polarVec_mem_ball {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) (θ : ℝ) :
    polarVec r θ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one,
    norm_sq_polarVec, one_pow]
  nlinarith [hr.1, hr.2]

private theorem contDiff_polarUnitR : ContDiff ℝ ∞ polarUnitR :=
  (Real.contDiff_cos.smul contDiff_const).add (Real.contDiff_sin.smul contDiff_const)

private theorem contDiff_polarUnitT : ContDiff ℝ ∞ polarUnitT :=
  (Real.contDiff_sin.neg.smul contDiff_const).add (Real.contDiff_cos.smul contDiff_const)

private theorem contDiff_polarVec : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ polarVec p.1 p.2) :=
  contDiff_fst.smul (contDiff_polarUnitR.comp contDiff_snd)

private theorem hasDerivAt_polarUnitR (θ : ℝ) : HasDerivAt polarUnitR (polarUnitT θ) θ :=
  ((Real.hasDerivAt_cos θ).smul_const e0).add ((Real.hasDerivAt_sin θ).smul_const e1)

private theorem hasDerivAt_polarUnitT (θ : ℝ) : HasDerivAt polarUnitT (-polarUnitR θ) θ := by
  refine (((Real.hasDerivAt_sin θ).neg.smul_const e0).add
    ((Real.hasDerivAt_cos θ).smul_const e1)).congr_deriv ?_
  simp only [polarUnitR, neg_add_rev, neg_smul]; abel

private theorem laplacian_eq_polar_bilinear
    {W₁ : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hdiff : DifferentiableAt ℝ (fderiv ℝ W₁) x) (θ : ℝ) :
    Δ W₁ x = fderiv ℝ (fderiv ℝ W₁) x (polarUnitR θ) (polarUnitR θ) +
      fderiv ℝ (fderiv ℝ W₁) x (polarUnitT θ) (polarUnitT θ) := by
  have hL : Δ W₁ x = fderiv ℝ (fderiv ℝ W₁) x e0 e0 + fderiv ℝ (fderiv ℝ W₁) x e1 e1 := by
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) hdiff,
      Fin.sum_univ_two]
    simp only [Fin.isValue, EuclideanSpace.basisFun_apply]
    rw [fderiv_clm_apply hdiff (differentiableAt_const _),
      fderiv_clm_apply hdiff (differentiableAt_const _)]
    simp [e0, e1]
  let H := fderiv ℝ (fderiv ℝ W₁) x
  have h1 : H (polarUnitR θ) (polarUnitR θ) =
      Real.cos θ ^ 2 * H e0 e0 + Real.cos θ * Real.sin θ * H e0 e1 +
        Real.sin θ * Real.cos θ * H e1 e0 + Real.sin θ ^ 2 * H e1 e1 := by
    simp only [polarUnitR, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]; ring
  have h2 : H (polarUnitT θ) (polarUnitT θ) =
      Real.sin θ ^ 2 * H e0 e0 - Real.sin θ * Real.cos θ * H e0 e1 -
        Real.cos θ * Real.sin θ * H e1 e0 + Real.cos θ ^ 2 * H e1 e1 := by
    simp only [polarUnitT, map_add, map_smul, add_apply, smul_apply, smul_eq_mul]; ring
  rw [hL]
  change _ = H (polarUnitR θ) (polarUnitR θ) + H (polarUnitT θ) (polarUnitT θ)
  rw [h1, h2]
  linear_combination -(H e0 e0 + H e1 e1) * Real.cos_sq_add_sin_sq θ

private theorem hasDerivAt_radial_polarVec {W₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hW₁ : ContDiffOn ℝ ∞ W₁ (Metric.ball 0 1)) {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) (θ : ℝ) :
    HasDerivAt (fun y : ℝ ↦ W₁ (polarVec y θ))
      (fderiv ℝ W₁ (polarVec r θ) (polarUnitR θ)) r := by
  have hdiff : DifferentiableAt ℝ W₁ (polarVec r θ) :=
    (hW₁.contDiffAt (Metric.isOpen_ball.mem_nhds (polarVec_mem_ball hr θ))).differentiableAt
      (by simp)
  have hvec : HasDerivAt (fun y : ℝ ↦ polarVec y θ) (polarUnitR θ) r := by
    simpa [polarVec] using (hasDerivAt_id' r).smul_const (polarUnitR θ)
  exact hdiff.hasFDerivAt.comp_hasDerivAt r hvec

private theorem radial_secondDeriv_polarVec {W₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hW₁ : ContDiffOn ℝ ∞ W₁ (Metric.ball 0 1)) {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) (θ : ℝ) :
    deriv (deriv (fun y : ℝ ↦ W₁ (polarVec y θ))) r =
      fderiv ℝ (fderiv ℝ W₁) (polarVec r θ) (polarUnitR θ) (polarUnitR θ) := by
  have hcd : ContDiffAt ℝ ∞ W₁ (polarVec r θ) :=
    hW₁.contDiffAt (Metric.isOpen_ball.mem_nhds (polarVec_mem_ball hr θ))
  have hdiff2 : DifferentiableAt ℝ (fderiv ℝ W₁) (polarVec r θ) :=
    (hcd.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hvec : HasDerivAt (fun y : ℝ ↦ polarVec y θ) (polarUnitR θ) r := by
    simpa [polarVec] using (hasDerivAt_id' r).smul_const (polarUnitR θ)
  have hd_clm : HasDerivAt (fun y : ℝ ↦ fderiv ℝ W₁ (polarVec y θ) (polarUnitR θ))
      (fderiv ℝ (fderiv ℝ W₁) (polarVec r θ) (polarUnitR θ) (polarUnitR θ)) r :=
    (ContinuousLinearMap.apply ℝ ℝ (polarUnitR θ)).hasFDerivAt.comp_hasDerivAt r
      (hdiff2.hasFDerivAt.comp_hasDerivAt r hvec)
  have hev : deriv (fun y : ℝ ↦ W₁ (polarVec y θ)) =ᶠ[𝓝 r]
      fun y : ℝ ↦ fderiv ℝ W₁ (polarVec y θ) (polarUnitR θ) := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with y hy
    exact (hasDerivAt_radial_polarVec hW₁ hy θ).deriv
  exact (hd_clm.congr_of_eventuallyEq hev).deriv

private theorem hasDerivAt_angular_polarVec {W₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hW₁ : ContDiffOn ℝ ∞ W₁ (Metric.ball 0 1)) {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) (θ : ℝ) :
    HasDerivAt (fun ϕ : ℝ ↦ W₁ (polarVec r ϕ))
      (r * fderiv ℝ W₁ (polarVec r θ) (polarUnitT θ)) θ := by
  have hdiff : DifferentiableAt ℝ W₁ (polarVec r θ) :=
    (hW₁.contDiffAt (Metric.isOpen_ball.mem_nhds (polarVec_mem_ball hr θ))).differentiableAt
      (by simp)
  have hvec : HasDerivAt (fun ϕ : ℝ ↦ polarVec r ϕ) (r • polarUnitT θ) θ :=
    (hasDerivAt_polarUnitR θ).const_smul r
  refine (hdiff.hasFDerivAt.comp_hasDerivAt θ hvec).congr_deriv ?_
  rw [map_smul, smul_eq_mul]

private theorem angular_secondDeriv_polarVec {W₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hW₁ : ContDiffOn ℝ ∞ W₁ (Metric.ball 0 1)) {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) (θ : ℝ) :
    deriv (deriv (fun ϕ : ℝ ↦ W₁ (polarVec r ϕ))) θ =
      r ^ 2 * fderiv ℝ (fderiv ℝ W₁) (polarVec r θ) (polarUnitT θ) (polarUnitT θ) -
        r * fderiv ℝ W₁ (polarVec r θ) (polarUnitR θ) := by
  have hcd : ContDiffAt ℝ ∞ W₁ (polarVec r θ) :=
    hW₁.contDiffAt (Metric.isOpen_ball.mem_nhds (polarVec_mem_ball hr θ))
  have hdiff2 : DifferentiableAt ℝ (fderiv ℝ W₁) (polarVec r θ) :=
    (hcd.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hvec : HasDerivAt (fun ϕ : ℝ ↦ polarVec r ϕ) (r • polarUnitT θ) θ :=
    (hasDerivAt_polarUnitR θ).const_smul r
  have hd_F : HasDerivAt (fun ϕ : ℝ ↦ fderiv ℝ W₁ (polarVec r ϕ))
      (fderiv ℝ (fderiv ℝ W₁) (polarVec r θ) (r • polarUnitT θ)) θ :=
    hdiff2.hasFDerivAt.comp_hasDerivAt θ hvec
  have hd_prod : HasDerivAt (fun ϕ : ℝ ↦ r * fderiv ℝ W₁ (polarVec r ϕ) (polarUnitT ϕ))
      (r * (fderiv ℝ (fderiv ℝ W₁) (polarVec r θ) (r • polarUnitT θ) (polarUnitT θ) +
        fderiv ℝ W₁ (polarVec r θ) (-polarUnitR θ))) θ :=
    (hd_F.clm_apply (hasDerivAt_polarUnitT θ)).const_mul r
  have heq : deriv (fun ϕ : ℝ ↦ W₁ (polarVec r ϕ)) =
      fun ϕ : ℝ ↦ r * fderiv ℝ W₁ (polarVec r ϕ) (polarUnitT ϕ) :=
    funext fun ϕ ↦ (hasDerivAt_angular_polarVec hW₁ hr ϕ).deriv
  rw [heq, hd_prod.deriv, map_smul, smul_apply, smul_eq_mul, map_neg]
  ring

private theorem polar_laplacian_identity {W₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hW₁ : ContDiffOn ℝ ∞ W₁ (Metric.ball 0 1)) {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) (θ : ℝ) :
    r ^ 2 * deriv (deriv (fun y : ℝ ↦ W₁ (polarVec y θ))) r +
      r * deriv (fun y : ℝ ↦ W₁ (polarVec y θ)) r +
      deriv (deriv (fun ϕ : ℝ ↦ W₁ (polarVec r ϕ))) θ =
      r ^ 2 * Δ W₁ (polarVec r θ) := by
  have hcd : ContDiffAt ℝ ∞ W₁ (polarVec r θ) :=
    hW₁.contDiffAt (Metric.isOpen_ball.mem_nhds (polarVec_mem_ball hr θ))
  have hdiff2 : DifferentiableAt ℝ (fderiv ℝ W₁) (polarVec r θ) :=
    (hcd.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  rw [radial_secondDeriv_polarVec hW₁ hr θ, (hasDerivAt_radial_polarVec hW₁ hr θ).deriv,
    angular_secondDeriv_polarVec hW₁ hr θ, laplacian_eq_polar_bilinear hdiff2 θ]
  ring

/-! ### 2. Smooth Angular Fourier Coefficients and Radial Bessel ODE -/

private def angMode (W₁ : EuclideanSpace ℝ (Fin 2) → ℝ) (g : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), W₁ (polarVec r θ) * g θ

private theorem contDiffOn_angMode {W₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hW₁ : ContDiffOn ℝ ∞ W₁ (Metric.ball 0 1)) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiffOn ℝ (2 : ℕ∞) (angMode W₁ g) (Ioo (-1 : ℝ) 1) := by
  let S : Set (ℝ × ℝ) := Ioo (-1 : ℝ) 1 ×ˢ [[(0 : ℝ), 2 * Real.pi]]
  have hW₁_pol : ContDiffOn ℝ (2 : ℕ∞) (fun p : ℝ × ℝ ↦ W₁ (polarVec p.1 p.2)) S :=
    (hW₁.of_le (by simp)).comp
      ((contDiff_polarVec.of_le (by simp)).contDiffOn (s := S))
      fun p hp ↦ polarVec_mem_ball hp.1 p.2
  have hF : ContDiffOn ℝ (2 : ℕ∞) (fun p : ℝ × ℝ ↦ W₁ (polarVec p.1 p.2) * g p.2) S :=
    hW₁_pol.mul (((hg.comp contDiff_snd).of_le (by simp)).contDiffOn (s := S))
  exact hF.parametric_intervalIntegral isOpen_Ioo

private theorem contDiffOn_radialDeriv_integrand {W₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hW₁ : ContDiffOn ℝ ∞ W₁ (Metric.ball 0 1)) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiffOn ℝ 1
      (fun p : ℝ × ℝ ↦ fderiv ℝ W₁ (polarVec p.1 p.2) (polarUnitR p.2) * g p.2)
      (Ioo (-1 : ℝ) 1 ×ˢ [[(0 : ℝ), 2 * Real.pi]]) := by
  let S : Set (ℝ × ℝ) := Ioo (-1 : ℝ) 1 ×ˢ [[(0 : ℝ), 2 * Real.pi]]
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ W₁) (Metric.ball 0 1) :=
    hW₁.fderiv_of_isOpen Metric.isOpen_ball (by simp)
  have hcomp : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ fderiv ℝ W₁ (polarVec p.1 p.2)) S :=
    hfd.comp ((contDiff_polarVec.of_le (by simp)).contDiffOn (s := S))
      fun p hp ↦ polarVec_mem_ball hp.1 p.2
  exact (hcomp.clm_apply
    (((contDiff_polarUnitR.comp contDiff_snd).of_le (by simp)).contDiffOn (s := S))).mul
    (((hg.comp contDiff_snd).of_le (by simp)).contDiffOn (s := S))

private theorem hasDerivAt_angMode {W₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hW₁ : ContDiffOn ℝ ∞ W₁ (Metric.ball 0 1)) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (angMode W₁ g)
      (∫ θ in (0 : ℝ)..(2 * Real.pi), fderiv ℝ W₁ (polarVec r θ) (polarUnitR θ) * g θ) r := by
  let S : Set (ℝ × ℝ) := Ioo (-1 : ℝ) 1 ×ˢ [[(0 : ℝ), 2 * Real.pi]]
  let F : ℝ → ℝ → ℝ := fun y θ ↦ W₁ (polarVec y θ) * g θ
  have hW₁_pol : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ W₁ (polarVec p.1 p.2)) S :=
    (hW₁.of_le (by simp)).comp
      ((contDiff_polarVec.of_le (by simp)).contDiffOn (s := S))
      fun p hp ↦ polarVec_mem_ball hp.1 p.2
  have hF : ContDiffOn ℝ 1 F.uncurry S :=
    hW₁_pol.mul (((hg.comp contDiff_snd).of_le (by simp)).contDiffOn (s := S))
  have hfd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (isOpen_Ioo.mem_nhds hr) hF
  have hfd_eq : (fun θ : ℝ ↦ fderiv ℝ (fun y ↦ F y θ) r) = fun θ ↦
      (fderiv ℝ W₁ (polarVec r θ) (polarUnitR θ) * g θ) • ContinuousLinearMap.id ℝ ℝ :=
    funext fun θ ↦ by
      rw [((hasDerivAt_radial_polarVec hW₁ hr θ).mul_const (g θ)).hasFDerivAt.fderiv]
      exact ContinuousLinearMap.ext_ring (by simp [mul_comm])
  rw [hfd_eq, intervalIntegral.integral_smul_const] at hfd
  have h1 := hfd.hasDerivAt
  rw [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one] at h1
  exact h1

private theorem hasDerivAt_deriv_angMode {W₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hW₁ : ContDiffOn ℝ ∞ W₁ (Metric.ball 0 1)) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (deriv (angMode W₁ g))
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (deriv (fun y : ℝ ↦ W₁ (polarVec y θ))) r * g θ) r := by
  let G : ℝ → ℝ → ℝ := fun y θ ↦ fderiv ℝ W₁ (polarVec y θ) (polarUnitR θ) * g θ
  have hG : ContDiffOn ℝ 1 G.uncurry (Ioo (-1 : ℝ) 1 ×ˢ [[(0 : ℝ), 2 * Real.pi]]) :=
    contDiffOn_radialDeriv_integrand hW₁ hg
  have hfd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (isOpen_Ioo.mem_nhds hr) hG
  have hev : deriv (angMode W₁ g) =ᶠ[𝓝 r] fun y ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), G y θ := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with y hy
    exact (hasDerivAt_angMode hW₁ hg hy).deriv
  have hfd_inner (θ : ℝ) :
      HasDerivAt (fun y ↦ fderiv ℝ W₁ (polarVec y θ) (polarUnitR θ))
        (deriv (deriv (fun y : ℝ ↦ W₁ (polarVec y θ))) r) r := by
    have hcdθ : ContDiffAt ℝ ∞ W₁ (polarVec r θ) :=
      hW₁.contDiffAt (Metric.isOpen_ball.mem_nhds (polarVec_mem_ball hr θ))
    have hdiff2 : DifferentiableAt ℝ (fderiv ℝ W₁) (polarVec r θ) :=
      (hcdθ.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
    have hvec : HasDerivAt (fun y : ℝ ↦ polarVec y θ) (polarUnitR θ) r := by
      simpa [polarVec] using (hasDerivAt_id' r).smul_const (polarUnitR θ)
    rw [radial_secondDeriv_polarVec hW₁ hr θ]
    exact (ContinuousLinearMap.apply ℝ ℝ (polarUnitR θ)).hasFDerivAt.comp_hasDerivAt r
      (hdiff2.hasFDerivAt.comp_hasDerivAt r hvec)
  have hfd_eq : (fun θ : ℝ ↦ fderiv ℝ (fun y ↦ G y θ) r) = fun θ ↦
      (deriv (deriv (fun y : ℝ ↦ W₁ (polarVec y θ))) r * g θ) • ContinuousLinearMap.id ℝ ℝ :=
    funext fun θ ↦ by
      rw [((hfd_inner θ).mul_const (g θ)).hasFDerivAt.fderiv]
      exact ContinuousLinearMap.ext_ring (by simp [mul_comm])
  rw [hfd_eq, intervalIntegral.integral_smul_const] at hfd
  simpa only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one] using
    (hfd.hasDerivAt.congr_of_eventuallyEq hev)

private theorem periodic_deriv_of_periodic {f : ℝ → ℝ} {T : ℝ}
    (hf_diff : Differentiable ℝ f) (hper : Function.Periodic f T) :
    Function.Periodic (deriv f) T := fun θ ↦ by
  have hd : HasDerivAt (fun t ↦ f (t + T)) (deriv f (θ + T)) θ :=
    ((hf_diff (θ + T)).hasDerivAt.comp θ ((hasDerivAt_id' θ).add_const T)).congr_deriv
      (mul_one _)
  have hfun : (fun t ↦ f (t + T)) = f := funext hper
  rw [hfun] at hd
  exact hd.deriv.symm

private theorem intervalIntegral_angular_secondDeriv_mul
    {W₁ : EuclideanSpace ℝ (Fin 2) → ℝ} (hW₁ : ContDiffOn ℝ ∞ W₁ (Metric.ball 0 1))
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (n : ℕ)
    (hper : Function.Periodic g (2 * Real.pi))
    (hg_ode : ∀ θ : ℝ, deriv (deriv g) θ = -((n : ℝ) ^ 2) * g θ)
    {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      deriv (deriv (fun ϕ : ℝ ↦ W₁ (polarVec r ϕ))) θ * g θ) =
      -((n : ℝ) ^ 2) * angMode W₁ g r := by
  let h : ℝ → ℝ := fun θ ↦ W₁ (polarVec r θ)
  have hp_cd : ContDiff ℝ ∞ (fun θ ↦ polarVec r θ) :=
    (contDiff_const (c := r)).smul contDiff_polarUnitR
  have hh_cd : ContDiff ℝ ∞ h := hW₁.comp_contDiff hp_cd fun θ ↦ polarVec_mem_ball hr θ
  have hh_per : Function.Periodic h (2 * Real.pi) := fun θ ↦ by
    dsimp only [h]; rw [polarVec_add_two_pi]
  have hh_deriv_per := periodic_deriv_of_periodic (hh_cd.differentiable (by simp)) hh_per
  have hg_deriv_per := periodic_deriv_of_periodic (hg.differentiable (by simp)) hper
  have hcd_h' : Continuous (deriv h) := (hh_cd.deriv' (n := ∞)).continuous
  have hcd_h'' : Continuous (deriv (deriv h)) :=
    ((hh_cd.deriv' (n := ∞)).deriv' (n := ∞)).continuous
  have hcd_g' : Continuous (deriv g) := (hg.deriv' (n := ∞)).continuous
  have hcd_g'' : Continuous (deriv (deriv g)) := ((hg.deriv' (n := ∞)).deriv' (n := ∞)).continuous
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := deriv h) (v := g) (u' := deriv (deriv h)) (v' := deriv g) (a := 0) (b := 2 * Real.pi)
    (fun θ _ ↦ ((hh_cd.deriv' (n := ∞)).differentiable (by simp) θ).hasDerivAt)
    (fun θ _ ↦ (hg.differentiable (by simp) θ).hasDerivAt)
    (hcd_h''.intervalIntegrable 0 (2 * Real.pi)) (hcd_g'.intervalIntegrable 0 (2 * Real.pi))
  have hb1 : deriv h (2 * Real.pi) * g (2 * Real.pi) - deriv h 0 * g 0 = 0 := by
    have hA := hh_deriv_per 0; have hB := hper 0; rw [zero_add] at hA hB; rw [hA, hB, sub_self]
  rw [hb1, zero_sub] at h1
  have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := h) (v := deriv g) (u' := deriv h) (v' := deriv (deriv g)) (a := 0) (b := 2 * Real.pi)
    (fun θ _ ↦ (hh_cd.differentiable (by simp) θ).hasDerivAt)
    (fun θ _ ↦ ((hg.deriv' (n := ∞)).differentiable (by simp) θ).hasDerivAt)
    (hcd_h'.intervalIntegrable 0 (2 * Real.pi)) (hcd_g''.intervalIntegrable 0 (2 * Real.pi))
  have hb2 : h (2 * Real.pi) * deriv g (2 * Real.pi) - h 0 * deriv g 0 = 0 := by
    have hA := hh_per 0; have hB := hg_deriv_per 0; rw [zero_add] at hA hB; rw [hA, hB, sub_self]
  rw [hb2, zero_sub] at h2
  have h3 : (∫ θ in (0 : ℝ)..(2 * Real.pi), h θ * deriv (deriv g) θ) =
      -((n : ℝ) ^ 2) * angMode W₁ g r := by
    dsimp only [angMode]; rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp only [h]; rw [hg_ode θ]; ring
  have hswap : (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (deriv h) θ * g θ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), h θ * deriv (deriv g) θ := by linarith
  exact hswap.trans h3

private theorem intervalIntegrable_polar_second_terms {W₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hW₁ : ContDiffOn ℝ ∞ W₁ (Metric.ball 0 1)) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    IntervalIntegrable (fun θ ↦ deriv (fun y : ℝ ↦ W₁ (polarVec y θ)) r * g θ)
        volume 0 (2 * Real.pi) ∧
      IntervalIntegrable (fun θ ↦ deriv (deriv (fun y : ℝ ↦ W₁ (polarVec y θ))) r * g θ)
        volume 0 (2 * Real.pi) ∧
      IntervalIntegrable (fun θ ↦ deriv (deriv (fun ϕ : ℝ ↦ W₁ (polarVec r ϕ))) θ * g θ)
        volume 0 (2 * Real.pi) ∧
      IntervalIntegrable (fun θ ↦ W₁ (polarVec r θ) * g θ) volume 0 (2 * Real.pi) := by
  have hp_cd : ContDiff ℝ ∞ (fun θ ↦ polarVec r θ) :=
    (contDiff_const (c := r)).smul contDiff_polarUnitR
  have hfd1 : ContDiffOn ℝ 1 (fderiv ℝ W₁) (Metric.ball 0 1) :=
    hW₁.fderiv_of_isOpen Metric.isOpen_ball (by simp)
  have hfd2 : ContDiffOn ℝ 0 (fderiv ℝ (fderiv ℝ W₁)) (Metric.ball 0 1) :=
    hfd1.fderiv_of_isOpen Metric.isOpen_ball (m := 0) (by simp)
  have hp1 : Continuous (fun θ ↦ fderiv ℝ W₁ (polarVec r θ)) :=
    hfd1.continuousOn.comp_continuous hp_cd.continuous fun θ ↦ polarVec_mem_ball hr θ
  have hp2 : Continuous (fun θ ↦ fderiv ℝ (fderiv ℝ W₁) (polarVec r θ)) :=
    hfd2.continuousOn.comp_continuous hp_cd.continuous fun θ ↦ polarVec_mem_ball hr θ
  have hc1 : Continuous (fun θ ↦ deriv (fun y : ℝ ↦ W₁ (polarVec y θ)) r * g θ) :=
    ((hp1.clm_apply contDiff_polarUnitR.continuous).mul hg.continuous).congr fun θ ↦ by
      dsimp only [Pi.mul_apply]; rw [(hasDerivAt_radial_polarVec hW₁ hr θ).deriv]
  have hc2 : Continuous (fun θ ↦ deriv (deriv (fun y : ℝ ↦ W₁ (polarVec y θ))) r * g θ) :=
    (((hp2.clm_apply contDiff_polarUnitR.continuous).clm_apply
      contDiff_polarUnitR.continuous).mul hg.continuous).congr fun θ ↦ by
      dsimp only [Pi.mul_apply]; rw [radial_secondDeriv_polarVec hW₁ hr θ]
  have hc3 : Continuous (fun θ ↦ deriv (deriv (fun ϕ : ℝ ↦ W₁ (polarVec r ϕ))) θ * g θ) :=
    ((((continuous_const (y := r ^ 2)).mul ((hp2.clm_apply
        contDiff_polarUnitT.continuous).clm_apply contDiff_polarUnitT.continuous)).sub
      ((continuous_const (y := r)).mul (hp1.clm_apply contDiff_polarUnitR.continuous))).mul
      hg.continuous).congr fun θ ↦ by
      dsimp only [Pi.mul_apply, Pi.sub_apply]; rw [angular_secondDeriv_polarVec hW₁ hr θ]
  have hc4 : Continuous (fun θ ↦ W₁ (polarVec r θ) * g θ) :=
    (hW₁.continuousOn.comp_continuous hp_cd.continuous fun θ ↦ polarVec_mem_ball hr θ).mul
      hg.continuous
  exact ⟨hc1.intervalIntegrable _ _, hc2.intervalIntegrable _ _,
    hc3.intervalIntegrable _ _, hc4.intervalIntegrable _ _⟩

private theorem angMode_bessel_ode {W₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hW₁ : ContDiffOn ℝ ∞ W₁ (Metric.ball 0 1)) {s : ℝ}
    (hΔ₁ : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, -Δ W₁ y = s ^ 2 * W₁ y)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (n : ℕ)
    (hper : Function.Periodic g (2 * Real.pi))
    (hg_ode : ∀ θ : ℝ, deriv (deriv g) θ = -((n : ℝ) ^ 2) * g θ)
    {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) :
    r ^ 2 * deriv (deriv (angMode W₁ g)) r + r * deriv (angMode W₁ g) r +
      (s ^ 2 * r ^ 2 - (n : ℝ) ^ 2) * angMode W₁ g r = 0 := by
  have hd1 : deriv (angMode W₁ g) r = ∫ θ in (0 : ℝ)..(2 * Real.pi),
      deriv (fun y : ℝ ↦ W₁ (polarVec y θ)) r * g θ := by
    rw [(hasDerivAt_angMode hW₁ hg hr).deriv]
    exact intervalIntegral.integral_congr fun θ _ ↦ by
      rw [(hasDerivAt_radial_polarVec hW₁ hr θ).deriv]
  have hd2 : deriv (deriv (angMode W₁ g)) r = ∫ θ in (0 : ℝ)..(2 * Real.pi),
      deriv (deriv (fun y : ℝ ↦ W₁ (polarVec y θ))) r * g θ :=
    (hasDerivAt_deriv_angMode hW₁ hg hr).deriv
  have hang := intervalIntegral_angular_secondDeriv_mul hW₁ hg n hper hg_ode hr
  obtain ⟨hi1, hi2, hi3, hi4⟩ := intervalIntegrable_polar_second_terms hW₁ hg hr
  have hlin : (s ^ 2 * r ^ 2 - (n : ℝ) ^ 2) * angMode W₁ g r =
      -((n : ℝ) ^ 2) * angMode W₁ g r + s ^ 2 * r ^ 2 * angMode W₁ g r := by ring
  have hsum : r ^ 2 * deriv (deriv (angMode W₁ g)) r + r * deriv (angMode W₁ g) r +
      (s ^ 2 * r ^ 2 - (n : ℝ) ^ 2) * angMode W₁ g r =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (r ^ 2 * (deriv (deriv (fun y : ℝ ↦ W₁ (polarVec y θ))) r * g θ) +
          r * (deriv (fun y : ℝ ↦ W₁ (polarVec y θ)) r * g θ)) +
        (deriv (deriv (fun ϕ : ℝ ↦ W₁ (polarVec r ϕ))) θ * g θ +
          s ^ 2 * r ^ 2 * (W₁ (polarVec r θ) * g θ)) := by
    rw [hd2, hd1, hlin, ← hang]
    have hA : r ^ 2 * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (deriv (fun y : ℝ ↦ W₁ (polarVec y θ))) r * g θ) +
        r * (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (fun y : ℝ ↦ W₁ (polarVec y θ)) r * g θ) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          r ^ 2 * (deriv (deriv (fun y : ℝ ↦ W₁ (polarVec y θ))) r * g θ) +
            r * (deriv (fun y : ℝ ↦ W₁ (polarVec y θ)) r * g θ) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hi2.const_mul _) (hi1.const_mul _)]
    have hB : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (deriv (fun ϕ : ℝ ↦ W₁ (polarVec r ϕ))) θ * g θ) +
        s ^ 2 * r ^ 2 * angMode W₁ g r =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (deriv (fun ϕ : ℝ ↦ W₁ (polarVec r ϕ))) θ * g θ +
            s ^ 2 * r ^ 2 * (W₁ (polarVec r θ) * g θ) := by
      dsimp only [angMode]
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add hi3 (hi4.const_mul _)]
    rw [add_assoc, hB, ← add_assoc, hA, ← intervalIntegral.integral_add
      ((hi2.const_mul _).add (hi1.const_mul _)) (hi3.add (hi4.const_mul _))]
  rw [hsum, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun θ _ ↦ ?_,
    intervalIntegral.integral_zero]
  have hid := polar_laplacian_identity hW₁ hr θ
  have hΔy := hΔ₁ (polarVec r θ) (polarVec_mem_ball hr θ)
  linear_combination (g θ) * hid - (r ^ 2 * g θ) * hΔy

/-! ### 3. Wronskian & Energy Uniqueness on `[0, 1)` -/

private theorem besselJ_mul_ode (n : ℕ) (s r : ℝ) :
    r ^ 2 * deriv (deriv (fun y : ℝ ↦ Real.besselJ (n : ℝ) (s * y))) r +
      r * deriv (fun y : ℝ ↦ Real.besselJ (n : ℝ) (s * y)) r +
      (s ^ 2 * r ^ 2 - (n : ℝ) ^ 2) * Real.besselJ (n : ℝ) (s * r) = 0 := by
  have ho := Real.sq_mul_deriv_deriv_besselJ_int_add (n : ℤ) (s * r)
  rw [Int.cast_natCast] at ho
  rw [(Real.hasDerivAt_besselJ_natCast_mul n s r).deriv,
    (Real.hasDerivAt_deriv_besselJ_natCast_mul n s r).deriv]
  linear_combination ho

private theorem exists_besselJ_mul_ne_zero_Ioo (n : ℕ) {s : ℝ} (hs : s ≠ 0) :
    ∃ r₀ ∈ Ioo (0 : ℝ) 1, Real.besselJ (n : ℝ) (s * r₀) ≠ 0 := by
  have hcont : Continuous fun t : ℝ ↦ Real.besselJReduced n (s ^ 2 * t ^ 2) :=
    (Real.contDiff_besselJReduced n).continuous.comp (continuous_const.mul (continuous_pow 2))
  have h0 : 0 < Real.besselJReduced n (s ^ 2 * 0 ^ 2) := by
    rw [zero_pow two_ne_zero, mul_zero, Real.besselJReduced_zero]; positivity
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (hcont.continuousAt.eventually (Ioi_mem_nhds h0))
  let r : ℝ := min (1 / 2) (δ / 2)
  have hr0 : 0 < r := lt_min (by positivity) (half_pos hδ)
  have hrδ : dist r 0 < δ := by
    rw [dist_zero_right, Real.norm_of_nonneg hr0.le]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ)
  refine ⟨r, ⟨hr0, (min_le_left _ _).trans_lt (by norm_num)⟩, ?_⟩
  rw [Real.besselJ_natCast_eq_pow_mul_besselJReduced, show (s * r) ^ 2 = s ^ 2 * r ^ 2 by ring]
  exact mul_ne_zero (pow_ne_zero n (div_ne_zero (mul_ne_zero hs hr0.ne') two_ne_zero))
    (hball hrδ).ne'

private theorem radial_ode_eq_zero_of_vanish_at {n : ℕ} {s r₀ : ℝ} (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1)
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Ioo (-1 : ℝ) 1))
    (hode : ∀ r ∈ Ioo (0 : ℝ) 1,
      r ^ 2 * deriv (deriv φ) r + r * deriv φ r + (s ^ 2 * r ^ 2 - (n : ℝ) ^ 2) * φ r = 0)
    (hφ0 : φ r₀ = 0) (hdφ0 : deriv φ r₀ = 0) :
    ∀ r ∈ Ico (0 : ℝ) 1, φ r = 0 := by
  have hφ_cd : ∀ r ∈ Ioo (-1 : ℝ) 1, DifferentiableAt ℝ φ r ∧ DifferentiableAt ℝ (deriv φ) r := by
    intro r hr
    have hcd : ContDiffAt ℝ 2 φ r := hφ.contDiffAt (isOpen_Ioo.mem_nhds hr)
    exact ⟨hcd.differentiableAt (by norm_num),
      ((hcd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
        (differentiableAt_const 1)⟩
  let E : ℝ → ℝ := fun t ↦ φ t ^ 2 + deriv φ t ^ 2
  have hE_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt E
      (2 * φ t * deriv φ t + 2 * deriv φ t * deriv (deriv φ) t) t := fun t ht ↦ by
    have ht1 : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    exact (((hφ_cd t ht1).1.hasDerivAt.pow 2).add
      ((hφ_cd t ht1).2.hasDerivAt.pow 2)).congr_deriv (by ring)
  have hE_cont : ContinuousOn E (Ioo (-1 : ℝ) 1) :=
    hφ.continuousOn.pow 2 |>.add ((hφ.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)).pow 2)
  have hzero_Ioo : ∀ r ∈ Ioo (0 : ℝ) 1, φ r = 0 := by
    intro r hr
    let a : ℝ := min r r₀
    let b : ℝ := max r r₀
    have ha0 : 0 < a := lt_min hr.1 hr₀.1
    have hb1 : b < 1 := max_lt hr.2 hr₀.2
    have har₀ : a ≤ r₀ := min_le_right r r₀
    have hr₀b : r₀ ≤ b := le_max_right r r₀
    let K : ℝ := 1 + s ^ 2 + (n : ℝ) ^ 2 / a ^ 2 + 2 / a
    have hE_bound : ∀ t ∈ Icc a b,
        |2 * φ t * deriv φ t + 2 * deriv φ t * deriv (deriv φ) t| ≤ K * E t := by
      intro t ht
      have ht_pos : 0 < t := ha0.trans_le ht.1
      have ht_oo : t ∈ Ioo (0 : ℝ) 1 := ⟨ht_pos, ht.2.trans_lt hb1⟩
      have hode_t := hode t ht_oo
      have hdd : deriv (deriv φ) t =
          -(deriv φ t / t) - (s ^ 2 - (n : ℝ) ^ 2 / t ^ 2) * φ t := by
        field_simp [ht_pos.ne']; linear_combination hode_t
      have hrew : 2 * φ t * deriv φ t + 2 * deriv φ t * deriv (deriv φ) t =
          (1 - s ^ 2 + (n : ℝ) ^ 2 / t ^ 2) * (2 * φ t * deriv φ t) -
            (2 / t) * deriv φ t ^ 2 := by rw [hdd]; ring
      rw [hrew]
      have h2ab : |2 * φ t * deriv φ t| ≤ E t := by
        dsimp only [E]
        rcases abs_cases (2 * φ t * deriv φ t) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;>
          nlinarith [sq_nonneg (φ t - deriv φ t), sq_nonneg (φ t + deriv φ t)]
      have hc1 : |1 - s ^ 2 + (n : ℝ) ^ 2 / t ^ 2| ≤ 1 + s ^ 2 + (n : ℝ) ^ 2 / a ^ 2 := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans ?_) ?_)
        · rw [abs_one, abs_sq]
        · rw [abs_div, abs_sq, abs_sq]; gcongr; exact ht.1
      have hc2 : |2 / t| ≤ 2 / a := by
        rw [abs_div, abs_of_pos two_pos, abs_of_pos ht_pos]; gcongr; exact ht.1
      calc |(1 - s ^ 2 + (n : ℝ) ^ 2 / t ^ 2) * (2 * φ t * deriv φ t) -
              (2 / t) * deriv φ t ^ 2|
          ≤ |(1 - s ^ 2 + (n : ℝ) ^ 2 / t ^ 2) * (2 * φ t * deriv φ t)| +
              |(2 / t) * deriv φ t ^ 2| := abs_sub _ _
        _ = |1 - s ^ 2 + (n : ℝ) ^ 2 / t ^ 2| * |2 * φ t * deriv φ t| +
              |2 / t| * |deriv φ t ^ 2| := by
            rw [abs_mul (1 - s ^ 2 + (n : ℝ) ^ 2 / t ^ 2), abs_mul (2 / t)]
        _ ≤ (1 + s ^ 2 + (n : ℝ) ^ 2 / a ^ 2) * E t + (2 / a) * E t := by
            refine add_le_add (mul_le_mul hc1 h2ab (abs_nonneg _) (by positivity)) ?_
            rw [abs_sq]; exact mul_le_mul hc2 (le_add_of_nonneg_left (sq_nonneg _))
              (sq_nonneg _) (by positivity)
        _ = K * E t := by dsimp only [K]; ring
    have hE_anti : AntitoneOn (fun t ↦ Real.exp (-K * t) * E t) (Icc r₀ b) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc r₀ b)
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          (hE_cont.mono fun t ht ↦ ⟨by linarith [hr₀.1, ht.1], ht.2.trans_lt hb1⟩))
        (fun t ht ↦ ((((hasDerivAt_id' t).const_mul (-K)).exp).mul
          (hE_deriv t ⟨hr₀.1.trans_le (interior_subset ht).1,
            (interior_subset ht).2.trans_lt hb1⟩)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      have ht_mem : t ∈ Ioo r₀ b := by rwa [interior_Icc] at ht
      have ht_oo : t ∈ Ioo (0 : ℝ) 1 := ⟨hr₀.1.trans ht_mem.1, lt_trans ht_mem.2 hb1⟩
      have hdF := ((((hasDerivAt_id' t).const_mul (-K)).exp).mul (hE_deriv t ht_oo))
      change deriv ((fun x ↦ Real.exp (-K * x)) * E) t ≤ 0
      rw [hdF.deriv]
      have hle := (abs_le.mp (hE_bound t ⟨har₀.trans (interior_subset ht).1,
        (interior_subset ht).2⟩)).2
      have h1 : Real.exp (-K * t) *
          (2 * φ t * deriv φ t + 2 * deriv φ t * deriv (deriv φ) t) ≤
          Real.exp (-K * t) * (K * E t) :=
        mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
      nlinarith [Real.exp_pos (-K * t), show (-K * 1 * Real.exp (-K * t)) = -K * Real.exp (-K * t)
        by ring]
    have hE_mono : MonotoneOn (fun t ↦ Real.exp (K * t) * E t) (Icc a r₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc a r₀)
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          (hE_cont.mono fun t ht ↦ ⟨by linarith [ha0, ht.1], ht.2.trans_lt hr₀.2⟩))
        (fun t ht ↦ ((((hasDerivAt_id' t).const_mul K).exp).mul
          (hE_deriv t ⟨ha0.trans_le (interior_subset ht).1,
            (interior_subset ht).2.trans_lt hr₀.2⟩)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      have ht_mem : t ∈ Ioo a r₀ := by rwa [interior_Icc] at ht
      have ht_oo : t ∈ Ioo (0 : ℝ) 1 := ⟨ha0.trans ht_mem.1, lt_trans ht_mem.2 hr₀.2⟩
      have hdF := ((((hasDerivAt_id' t).const_mul K).exp).mul (hE_deriv t ht_oo))
      change 0 ≤ deriv ((fun x ↦ Real.exp (K * x)) * E) t
      rw [hdF.deriv]
      have hge := (abs_le.mp (hE_bound t ⟨(interior_subset ht).1,
        (interior_subset ht).2.trans hr₀b⟩)).1
      have h1 : Real.exp (K * t) * (-K * E t) ≤
          Real.exp (K * t) * (2 * φ t * deriv φ t + 2 * deriv φ t * deriv (deriv φ) t) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      nlinarith [Real.exp_pos (K * t), show (K * 1 * Real.exp (K * t)) = K * Real.exp (K * t)
        by ring]
    have hEr0 : E r₀ = 0 := by simp [E, hφ0, hdφ0]
    have hEr : E r = 0 := by
      rcases le_total r r₀ with hle | hle
      · have hm := hE_mono ⟨min_le_left _ _, hle⟩ ⟨har₀, le_rfl⟩ hle
        dsimp only at hm; rw [hEr0, mul_zero] at hm
        have hEnn : E r ≤ 0 := nonpos_of_mul_nonpos_right hm (Real.exp_pos _)
        nlinarith [sq_nonneg (φ r), sq_nonneg (deriv φ r)]
      · have ha := hE_anti ⟨le_rfl, hr₀b⟩ ⟨hle, le_max_left _ _⟩ hle
        dsimp only at ha; rw [hEr0, mul_zero] at ha
        have hEnn : E r ≤ 0 := nonpos_of_mul_nonpos_right ha (Real.exp_pos _)
        nlinarith [sq_nonneg (φ r), sq_nonneg (deriv φ r)]
    nlinarith [sq_nonneg (φ r), sq_nonneg (deriv φ r)]
  intro r hr
  rcases eq_or_lt_of_le hr.1 with rfl | hpos
  · have hseq : Tendsto (fun k : ℕ ↦ φ (1 / ((k : ℝ) + 2))) atTop (𝓝 (φ 0)) :=
      (hφ.continuousOn.continuousAt (isOpen_Ioo.mem_nhds
        (by norm_num : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1))).tendsto.comp
        (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hzero : (fun k : ℕ ↦ φ (1 / ((k : ℝ) + 2))) = fun _ ↦ 0 := funext fun k ↦
      hzero_Ioo _ ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩
    rw [hzero] at hseq
    exact tendsto_nhds_unique hseq tendsto_const_nhds
  · exact hzero_Ioo r ⟨hpos, hr.2⟩

private theorem angMode_eq_mul_besselJ {W₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hW₁ : ContDiffOn ℝ ∞ W₁ (Metric.ball 0 1)) {s : ℝ} (hs : 0 < s)
    (hΔ₁ : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, -Δ W₁ y = s ^ 2 * W₁ y)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (n : ℕ)
    (hper : Function.Periodic g (2 * Real.pi))
    (hg_ode : ∀ θ : ℝ, deriv (deriv g) θ = -((n : ℝ) ^ 2) * g θ) :
    ∃ c : ℝ, ∀ r ∈ Ico (0 : ℝ) 1, angMode W₁ g r = c * Real.besselJ (n : ℝ) (s * r) := by
  let a := angMode W₁ g
  let f : ℝ → ℝ := fun r ↦ Real.besselJ (n : ℝ) (s * r)
  let Wr : ℝ → ℝ := fun r ↦ r * (deriv a r * f r - a r * deriv f r)
  have ha_cd : ContDiffOn ℝ 2 a (Ioo (-1 : ℝ) 1) :=
    (contDiffOn_angMode hW₁ hg).of_le (by simp)
  have hf_cd : ContDiff ℝ ∞ f :=
    (Real.contDiff_besselJ_natCast n).comp (contDiff_const.mul contDiff_id)
  have ha_diff : ∀ r ∈ Ioo (-1 : ℝ) 1, DifferentiableAt ℝ a r ∧ DifferentiableAt ℝ (deriv a) r :=
    fun r hr ↦ by
      have hcd := ha_cd.contDiffAt (isOpen_Ioo.mem_nhds hr)
      exact ⟨hcd.differentiableAt (by norm_num),
        ((hcd.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
          (differentiableAt_const 1)⟩
  have hf_diff : ∀ r : ℝ, DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ (deriv f) r := fun r ↦
    ⟨hf_cd.differentiable (by simp) r, (hf_cd.deriv' (n := ∞)).differentiable (by simp) r⟩
  have hWr_cont : ContinuousOn Wr (Ico 0 1) := by
    refine continuousOn_id.mul ((((ha_cd.continuousOn_deriv_of_isOpen isOpen_Ioo
      (by norm_num)).mono (fun (r : ℝ) (hr : r ∈ Ico 0 1) ↦ ⟨by linarith [hr.1], hr.2⟩)).mul
      hf_cd.continuous.continuousOn).sub (((ha_cd.continuousOn.mono
        (fun (r : ℝ) (hr : r ∈ Ico 0 1) ↦ ⟨by linarith [hr.1], hr.2⟩)).mul
        (hf_cd.deriv' (n := ∞)).continuous.continuousOn)))
  have hWr_deriv : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt Wr 0 r := fun r hr ↦ by
    have hr1 : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
    have hd1 : HasDerivAt (fun y ↦ deriv a y * f y - a y * deriv f y)
        (deriv (deriv a) r * f r + deriv a r * deriv f r -
          (deriv a r * deriv f r + a r * deriv (deriv f) r)) r :=
      (((ha_diff r hr1).2.hasDerivAt.mul (hf_diff r).1.hasDerivAt).sub
        ((ha_diff r hr1).1.hasDerivAt.mul (hf_diff r).2.hasDerivAt))
    refine ((hasDerivAt_id' r).mul hd1).congr_deriv ?_
    have ho_a := angMode_bessel_ode hW₁ hΔ₁ hg n hper hg_ode hr1
    have ho_f := besselJ_mul_ode n s r
    apply mul_left_cancel₀ hr.1.ne'
    linear_combination f r * ho_a - a r * ho_f
  have hWr_zero : ∀ r ∈ Ioo (0 : ℝ) 1, Wr r = 0 := fun r hr ↦ by
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope Wr (fun _ ↦ 0) hr.1
      (hWr_cont.mono (Icc_subset_Ico_right hr.2))
      (fun t ht ↦ hWr_deriv t ⟨ht.1, ht.2.trans hr.2⟩)
    have hW0 : Wr 0 = 0 := by simp [Wr]
    rw [hW0, sub_zero, sub_zero] at hslope
    have hdiv := hslope.symm
    rw [div_eq_zero_iff] at hdiv
    exact hdiv.resolve_right hr.1.ne'
  obtain ⟨r₀, hr₀, hfr₀⟩ := exists_besselJ_mul_ne_zero_Ioo n hs.ne'
  let c : ℝ := a r₀ / f r₀
  refine ⟨c, fun r hr ↦ ?_⟩
  let φ : ℝ → ℝ := fun t ↦ a t - c * f t
  have hφ_cd : ContDiffOn ℝ 2 φ (Ioo (-1 : ℝ) 1) :=
    ha_cd.sub (contDiffOn_const.mul (hf_cd.of_le (by simp)).contDiffOn)
  have hφ_d1 : ∀ t ∈ Ioo (-1 : ℝ) 1, deriv φ t = deriv a t - c * deriv f t := fun t ht ↦
    ((ha_diff t ht).1.hasDerivAt.sub ((hf_diff t).1.hasDerivAt.const_mul c)).deriv
  have hφ_ode : ∀ t ∈ Ioo (0 : ℝ) 1,
      t ^ 2 * deriv (deriv φ) t + t * deriv φ t + (s ^ 2 * t ^ 2 - (n : ℝ) ^ 2) * φ t = 0 :=
    fun t ht ↦ by
      have ht1 : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
      have hev : deriv φ =ᶠ[𝓝 t] deriv a - fun y ↦ c * deriv f y := by
        filter_upwards [isOpen_Ioo.mem_nhds ht1] with y hy; exact hφ_d1 y hy
      have hd2 : HasDerivAt (deriv φ) (deriv (deriv a) t - c * deriv (deriv f) t) t :=
        ((ha_diff t ht1).2.hasDerivAt.sub
          ((hf_diff t).2.hasDerivAt.const_mul c)).congr_of_eventuallyEq hev
      rw [hφ_d1 t ht1, hd2.deriv]
      have ho_a := angMode_bessel_ode hW₁ hΔ₁ hg n hper hg_ode ht1
      have ho_f := besselJ_mul_ode n s t
      linear_combination ho_a - c * ho_f
  have hφ0 : φ r₀ = 0 := by dsimp only [φ, c]; rw [div_mul_cancel₀ _ hfr₀, sub_self]
  have hdφ0 : deriv φ r₀ = 0 := by
    have hr₀1 : r₀ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr₀.1], hr₀.2⟩
    have hWr0 := hWr_zero r₀ hr₀
    have hwr : deriv a r₀ * f r₀ - a r₀ * deriv f r₀ = 0 :=
      (mul_eq_zero.mp hWr0).resolve_left hr₀.1.ne'
    rw [hφ_d1 r₀ hr₀1]
    apply mul_right_cancel₀ hfr₀
    dsimp only [c]
    linear_combination hwr + deriv f r₀ * (div_mul_cancel₀ (a r₀) hfr₀).symm
  exact sub_eq_zero.mp (radial_ode_eq_zero_of_vanish_at hr₀ hφ_cd hφ_ode hφ0 hdφ0 r hr)

/-! ### 4. Harmonic Polynomial Testing, Polar Change of Variables, and 1D FTC -/

private def harmPoly (L : ℂ →L[ℝ] ℝ) (n : ℕ) (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  L ((Complex.orthonormalBasisOneI.repr.symm y) ^ n)

private def polyTest (L : ℂ →L[ℝ] ℝ) (n : ℕ) (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 - ‖y‖ ^ 2) * harmPoly L n y

private theorem contDiff_harmPoly (L : ℂ →L[ℝ] ℝ) (n : ℕ) : ContDiff ℝ ∞ (harmPoly L n) :=
  (L.contDiff.comp ((contDiff_id.pow n : ContDiff ℂ ∞ _).restrict_scalars ℝ)).comp
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearMap.contDiff

private theorem contDiff_polyTest (L : ℂ →L[ℝ] ℝ) (n : ℕ) : ContDiff ℝ ∞ (polyTest L n) :=
  (contDiff_const.sub (contDiff_norm_sq ℝ)).mul (contDiff_harmPoly L n)

private theorem harmPoly_polarVec (L : ℂ →L[ℝ] ℝ) (n : ℕ) (r θ : ℝ) :
    harmPoly L n (polarVec r θ) =
      r ^ n * L ((Real.cos ((n : ℝ) * θ) : ℂ) + (Real.sin ((n : ℝ) * θ) : ℂ) * Complex.I) := by
  have hz : Complex.orthonormalBasisOneI.repr.symm (polarVec r θ) =
      (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [Complex.orthonormalBasisOneI_repr_symm_apply, polarVec_eq_toLp, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_mul]
    ring
  rw [harmPoly, hz, mul_pow, ← Complex.exp_nat_mul,
    show (n : ℂ) * ((θ : ℂ) * Complex.I) = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_pow,
    ← Complex.real_smul, map_smul, smul_eq_mul]

private theorem laplacian_harmPoly (L : ℂ →L[ℝ] ℝ) (n : ℕ) (y : EuclideanSpace ℝ (Fin 2)) :
    Δ (harmPoly L n) y = 0 := by
  change Δ ((fun z : ℂ ↦ L (z ^ n)) ∘ Complex.orthonormalBasisOneI.repr.symm) y = 0
  rw [TauCeti.laplacian_comp_linearIsometryEquiv_right, Function.comp_apply]
  exact ((analyticAt_id.pow n).harmonicAt.comp_CLM L).2.eq_of_nhds

private theorem fderiv_harmPoly_self (L : ℂ →L[ℝ] ℝ) (n : ℕ) (y : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (harmPoly L n) y y = (n : ℝ) * harmPoly L n y := by
  have hscale : (fun t : ℝ ↦ harmPoly L n (t • y)) = fun t : ℝ ↦ t ^ n * harmPoly L n y :=
    funext fun t ↦ by
      dsimp only [harmPoly]
      rw [map_smul, Complex.real_smul, mul_pow, ← Complex.ofReal_pow,
        ← Complex.real_smul, map_smul, smul_eq_mul]
  have h1 : HasDerivAt (fun t : ℝ ↦ harmPoly L n (t • y)) (fderiv ℝ (harmPoly L n) y y) 1 :=
    ((contDiff_harmPoly L n).differentiable (by simp) y).hasFDerivAt.comp_hasDerivAt_of_eq 1
      (by simpa using (hasDerivAt_id' (1 : ℝ)).smul_const y) (one_smul ℝ y).symm
  exact h1.unique
    (hscale ▸ (by simpa using ((hasDerivAt_pow n (1 : ℝ)).mul_const (harmPoly L n y))))

private theorem laplacian_polyTest (L : ℂ →L[ℝ] ℝ) (n : ℕ) (y : EuclideanSpace ℝ (Fin 2)) :
    Δ (polyTest L n) y = -4 * ((n : ℝ) + 1) * harmPoly L n y := by
  have h2le : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr le_top
  let q : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (1 : ℝ) - ‖z‖ ^ 2
  have h1 : ContDiffAt ℝ 2 q y := (contDiff_const.sub (contDiff_norm_sq ℝ)).contDiffAt.of_le h2le
  have h2 : ContDiffAt ℝ 2 (harmPoly L n) y := (contDiff_harmPoly L n).contDiffAt.of_le h2le
  have hΔq : Δ q y = (-4 : ℝ) := by
    have hdiff_c : ContDiffAt ℝ 2 (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) y :=
      contDiffAt_const
    have hdiff_n : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) y :=
      (contDiff_norm_sq ℝ).contDiffAt.of_le h2le
    have hsub : q = (fun _ ↦ (1 : ℝ)) - (fun z ↦ ‖z‖ ^ 2) := rfl
    rw [hsub, hdiff_c.laplacian_sub hdiff_n, laplacian_const, TauCeti.laplacian_norm_sq,
      finrank_euclideanSpace_fin]
    norm_num
  have hgrad_q : ∇ q y = (-2 : ℝ) • y := by
    have hfd : HasFDerivAt q ((-2 : ℝ) • innerSL ℝ y) y := by
      refine ((hasFDerivAt_const (1 : ℝ) y).sub
        (hasStrictFDerivAt_norm_sq y).hasFDerivAt).congr_fderiv ?_
      ext v; simp only [sub_apply, zero_apply, smul_apply, nsmul_eq_mul, smul_eq_mul,
        innerSL_apply_apply]; ring
    have hdual :
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm (innerSL ℝ y) = y := by
      apply ext_inner_right ℝ; intro v; rw [toDual_symm_apply, innerSL_apply_apply]
    rw [gradient, hfd.fderiv, map_smul, hdual]
  have hinner : ⟪∇ q y, ∇ (harmPoly L n) y⟫_ℝ = -2 * ((n : ℝ) * harmPoly L n y) := by
    rw [hgrad_q, inner_smul_left, conj_trivial, real_inner_comm, inner_gradient_left,
      fderiv_harmPoly_self]
  change Δ (fun z : EuclideanSpace ℝ (Fin 2) ↦ q z * harmPoly L n z) y = _
  rw [h1.laplacian_fun_mul h2, laplacian_harmPoly, hΔq, hinner]
  ring

private theorem intervalIntegral_poly_bessel_ftc (n : ℕ) (s : ℝ) :
    ∫ r in (0 : ℝ)..1,
        (4 * ((n : ℝ) + 1) * r ^ (n + 1) - s ^ 2 * r ^ (n + 1) * (1 - r ^ 2)) *
          Real.besselJ (n : ℝ) (s * r) =
      2 * Real.besselJ (n : ℝ) s := by
  let f : ℝ → ℝ := fun r ↦ Real.besselJ (n : ℝ) (s * r)
  let F : ℝ → ℝ := fun r ↦
    r ^ (n + 1) * (1 - r ^ 2) * deriv f r -
      ((n : ℝ) * r ^ n - ((n : ℝ) + 2) * r ^ (n + 2)) * f r
  have hf_cd : ContDiff ℝ ∞ f :=
    (Real.contDiff_besselJ_natCast n).comp (contDiff_const.mul contDiff_id)
  have hf_diff1 : ∀ r : ℝ, HasDerivAt f (deriv f r) r := fun r ↦
    (hf_cd.differentiable (by simp) r).hasDerivAt
  have hf_diff2 : ∀ r : ℝ, HasDerivAt (deriv f) (deriv (deriv f) r) r := fun r ↦
    ((hf_cd.deriv' (n := ∞)).differentiable (by simp) r).hasDerivAt
  have hF_deriv : ∀ r ∈ [[(0 : ℝ), 1]], HasDerivAt F
      ((4 * ((n : ℝ) + 1) * r ^ (n + 1) - s ^ 2 * r ^ (n + 1) * (1 - r ^ 2)) * f r) r := by
    intro r _
    have hpoly1 : HasDerivAt (fun t : ℝ ↦ t ^ (n + 1) * (1 - t ^ 2))
        (((n + 1 : ℕ) : ℝ) * r ^ n * (1 - r ^ 2) + r ^ (n + 1) * (-(2 * r))) r := by
      refine ((hasDerivAt_pow (n + 1) r).mul
        ((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_pow 2 r))).congr_deriv ?_
      simp only [Pi.sub_apply, zero_sub, Nat.add_sub_cancel, Nat.cast_ofNat]
      ring
    have hpoly2 : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * t ^ n - ((n : ℝ) + 2) * t ^ (n + 2))
        ((n : ℝ) * ((n : ℕ) : ℝ) * (if n = 0 then 0 else r ^ (n - 1)) -
          ((n : ℝ) + 2) * (((n + 2 : ℕ) : ℝ) * r ^ (n + 1))) r := by
      cases n with
      | zero =>
        simp only [Nat.cast_zero, zero_mul, zero_add, zero_sub, ite_true, mul_zero, Nat.cast_ofNat]
        exact (((hasDerivAt_pow 2 r).const_mul (2 : ℝ)).neg).congr_deriv (by ring)
      | succ m =>
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
        exact (((hasDerivAt_pow (m + 1) r).const_mul ((m + 1 : ℕ) : ℝ)).sub
          ((hasDerivAt_pow (m + 3) r).const_mul (((m + 1 : ℕ) : ℝ) + 2))).congr_deriv
          (by push_cast; ring)
    refine ((hpoly1.mul (hf_diff2 r)).sub (hpoly2.mul (hf_diff1 r))).congr_deriv ?_
    cases n with
    | zero =>
      have ho0 := Real.besselJ_zero_ode (s * r)
      have hfd1 : deriv (fun y : ℝ ↦ Real.besselJ 0 (s * y)) r =
          s * deriv (Real.besselJ 0) (s * r) := by
        simpa using (Real.hasDerivAt_besselJ_natCast_mul 0 s r).deriv
      have hfd2 : deriv (deriv (fun y : ℝ ↦ Real.besselJ 0 (s * y))) r =
          s ^ 2 * deriv (deriv (Real.besselJ 0)) (s * r) := by
        simpa using (Real.hasDerivAt_deriv_besselJ_natCast_mul 0 s r).deriv
      dsimp only [f]
      simp only [zero_add, pow_one, pow_zero, Nat.cast_zero, zero_mul, ite_true, mul_zero,
        Nat.cast_one, Nat.cast_ofNat, zero_sub, one_mul]
      rw [hfd1, hfd2]
      linear_combination (1 - r ^ 2) * s * ho0
    | succ m =>
      have ho := besselJ_mul_ode (m + 1) s r
      push_cast at ho
      dsimp only [f]
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      push_cast
      linear_combination r ^ m * (1 - r ^ 2) * ho
  have hcont : Continuous (fun r : ℝ ↦
      (4 * ((n : ℝ) + 1) * r ^ (n + 1) - s ^ 2 * r ^ (n + 1) * (1 - r ^ 2)) * f r) :=
    ((continuous_const.mul (continuous_pow (n + 1))).sub
      ((continuous_const.mul (continuous_pow (n + 1))).mul
        (continuous_const.sub (continuous_pow 2)))).mul hf_cd.continuous
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hcont.intervalIntegrable 0 1)]
  have hF1 : F 1 = 2 * f 1 := by simp [F]
  have hF0 : F 0 = 0 := by
    cases n with
    | zero => simp [F]
    | succ m => simp [F, zero_pow (Nat.succ_ne_zero _)]
  rw [hF1, hF0, sub_zero]
  simp [f, mul_one]

private theorem integrableOn_ball_of_w1p_memLp {R₀ : ℝ} (hR₀ : 0 < R₀)
    {W : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hmem : MemLp W 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀))) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin 2) ↦ W (R₀ • y))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) volume := by
  have hfin : IsFiniteMeasure
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hintW : IntegrableOn W (Metric.ball 0 R₀) volume := hmem.integrable one_le_two
  have hind : Integrable ((Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀).indicator W) volume :=
    (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr hintW
  have hind_smul := hind.comp_smul hR₀.ne'
  refine (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mp (hind_smul.congr ?_)
  refine ae_of_all _ fun y ↦ ?_
  dsimp only
  by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
  · have hRy : R₀ • y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀ := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hR₀.le]
      exact (mul_lt_mul_of_pos_left (by simpa using hy) hR₀).trans_eq (mul_one R₀)
    rw [Set.indicator_of_mem hRy, Set.indicator_of_mem hy]
  · have hRy : R₀ • y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀ := fun h ↦ hy <| by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hR₀.le] at h
      rw [Metric.mem_ball, dist_zero_right]
      nlinarith
    rw [Set.indicator_of_notMem hRy, Set.indicator_of_notMem hy]

private theorem radial_integral_eq_zero_of_setIntegral_ball_eq_zero
    {W₁ : EuclideanSpace ℝ (Fin 2) → ℝ} (hintW₁ : IntegrableOn W₁ (Metric.ball 0 1) volume)
    (L : ℂ →L[ℝ] ℝ) (n : ℕ) (s c : ℝ)
    (hc : ∀ r ∈ Ico (0 : ℝ) 1,
      angMode W₁ (fun θ ↦ L ((Real.cos ((n : ℝ) * θ) : ℂ) +
        (Real.sin ((n : ℝ) * θ) : ℂ) * Complex.I)) r = c * Real.besselJ (n : ℝ) (s * r))
    (hint_unit_zero : ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      W₁ y * (4 * ((n : ℝ) + 1) * harmPoly L n y - s ^ 2 * polyTest L n y) = 0) :
    c * ∫ r in (0 : ℝ)..1,
      (4 * ((n : ℝ) + 1) * r ^ (n + 1) - s ^ 2 * r ^ (n + 1) * (1 - r ^ 2)) *
        Real.besselJ (n : ℝ) (s * r) = 0 := by
  let Φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
    W₁ y * (4 * ((n : ℝ) + 1) * harmPoly L n y - s ^ 2 * polyTest L n y)
  have hint_unit : IntegrableOn Φ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) volume := by
    let G : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
      4 * ((n : ℝ) + 1) * harmPoly L n y - s ^ 2 * polyTest L n y
    have hGc : Continuous G :=
      (continuous_const.mul (contDiff_harmPoly L n).continuous).sub
        (continuous_const.mul (contDiff_polyTest L n).continuous)
    obtain ⟨M, hM⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).exists_bound_of_continuousOn
        hGc.continuousOn
    refine (hintW₁.bdd_mul (c := M) hGc.aestronglyMeasurable ?_).congr
      (ae_of_all _ fun y ↦ mul_comm _ _)
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with y hy
    exact hM y (Metric.ball_subset_closedBall hy)
  let e2 : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he2_mp : MeasurePreserving e2 volume volume :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have he2_symm (p : ℝ × ℝ) : e2.symm p = WithLp.toLp 2 ![p.1, p.2] := by
    ext i; fin_cases i <;> rfl
  let D2 : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < 1}
  have he2_pre : e2 ⁻¹' D2 = Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    ext y
    simp only [Set.mem_preimage, D2, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right,
      ← sq_lt_sq₀ (norm_nonneg y) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    rfl
  have hint_D2 : IntegrableOn (fun q : ℝ × ℝ ↦ Φ (e2.symm q)) D2 volume := by
    rw [← he2_mp.integrableOn_comp_preimage e2.measurableEmbedding, he2_pre]
    exact hint_unit.congr_fun (fun y _ ↦ by simp [e2.symm_apply_apply])
      Metric.isOpen_ball.measurableSet
  have hint_D2_zero : ∫ q in D2, Φ (e2.symm q) = 0 := by
    have heq := he2_mp.setIntegral_preimage_emb e2.measurableEmbedding (fun q ↦ Φ (e2.symm q)) D2
    rw [he2_pre] at heq; rw [← heq]
    simpa [e2.symm_apply_apply] using hint_unit_zero
  let T : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi
  have hT_meas : MeasurableSet T := measurableSet_Ioo.prod measurableSet_Ioo
  have hT_sub : T ⊆ polarCoord.target := Set.prod_mono Ioo_subset_Ioi_self le_rfl
  have him_eq : polarCoord.symm '' T = D2 ∩ polarCoord.source := by
    ext q; constructor
    · rintro ⟨⟨r, θ⟩, ⟨⟨hr0, hr1⟩, hθ⟩, rfl⟩
      refine ⟨?_, polarCoord.map_target ⟨hr0, hθ⟩⟩
      simp only [D2, Set.mem_ofPred_eq, polarCoord_symm_apply]
      linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ + (by nlinarith : r ^ 2 < 1)
    · rintro ⟨hqD, hqS⟩
      refine ⟨polarCoord q, ⟨⟨?_, ?_⟩, (polarCoord.map_source hqS).2⟩, polarCoord.left_inv hqS⟩
      · exact (polarCoord.map_source hqS).1
      · rw [polarCoord_apply, Real.sqrt_lt' zero_lt_one, one_pow]; exact hqD
  have him_ae : (polarCoord.symm '' T : Set (ℝ × ℝ)) =ᵐ[volume] D2 := by
    rw [him_eq]
    filter_upwards [polarCoord_source_ae_eq_univ] with q hq
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hq.mpr (Set.mem_univ q)⟩⟩
  have hint_T : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 * Φ (polarVec p.1 p.2)) T volume := by
    have h1 := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hT_meas
      (fun p _ ↦ (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
      (polarCoord.symm.injOn.mono hT_sub) (fun q ↦ Φ (e2.symm q))).1
      (hint_D2.congr_set_ae him_ae)
    refine h1.congr_fun (fun p hp ↦ ?_) hT_meas
    dsimp only
    rw [det_fderivPolarCoordSymm, abs_of_pos hp.1.1, smul_eq_mul, he2_symm, polarCoord_symm_apply,
      polarVec_eq_toLp]
  have hint_T_zero : ∫ p in T, p.1 * Φ (polarVec p.1 p.2) = 0 := by
    have h1 := integral_image_eq_integral_abs_det_fderiv_smul volume hT_meas
      (fun p _ ↦ (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
      (polarCoord.symm.injOn.mono hT_sub) (fun q ↦ Φ (e2.symm q))
    rw [setIntegral_congr_set him_ae, hint_D2_zero] at h1; rw [h1]
    refine setIntegral_congr_fun hT_meas fun p hp ↦ ?_
    rw [det_fderivPolarCoordSymm, abs_of_pos hp.1.1, smul_eq_mul, he2_symm, polarCoord_symm_apply,
      polarVec_eq_toLp]
  let g : ℝ → ℝ := fun θ ↦
    L ((Real.cos ((n : ℝ) * θ) : ℂ) + (Real.sin ((n : ℝ) * θ) : ℂ) * Complex.I)
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦ p.1 * Φ (polarVec p.1 p.2))
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ ℝ]
  have hfub := MeasureTheory.integral_prod (fun p : ℝ × ℝ ↦ p.1 * Φ (polarVec p.1 p.2)) hint_prod
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ ℝ] at hfub
  change ∫ p in T, p.1 * Φ (polarVec p.1 p.2) = _ at hfub
  rw [hint_T_zero] at hfub
  have hinner_eq : ∀ r ∈ Ioo (0 : ℝ) 1,
      (∫ θ in Ioo (-Real.pi) Real.pi, r * Φ (polarVec r θ)) =
        c * ((4 * ((n : ℝ) + 1) * r ^ (n + 1) - s ^ 2 * r ^ (n + 1) * (1 - r ^ 2)) *
          Real.besselJ (n : ℝ) (s * r)) := fun r hr ↦ by
    have hpt : ∀ θ : ℝ, r * Φ (polarVec r θ) =
        (4 * ((n : ℝ) + 1) * r ^ (n + 1) - s ^ 2 * r ^ (n + 1) * (1 - r ^ 2)) *
          (W₁ (polarVec r θ) * g θ) := fun θ ↦ by
      dsimp only [Φ, polyTest, g]; rw [norm_sq_polarVec, harmPoly_polarVec]; ring
    simp_rw [hpt, integral_const_mul]
    have hper : Function.Periodic (fun θ ↦ W₁ (polarVec r θ) * g θ) (2 * Real.pi) := fun θ ↦ by
      dsimp only [g]
      rw [polarVec_add_two_pi,
        show (n : ℝ) * (θ + 2 * Real.pi) = (n : ℝ) * θ + n * (2 * Real.pi) by ring,
        Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
    have hper_int : (∫ θ in Ioo (-Real.pi) Real.pi, W₁ (polarVec r θ) * g θ) = angMode W₁ g r := by
      dsimp only [angMode]
      rw [← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
      have hsh := hper.intervalIntegral_add_eq (-Real.pi) 0
      rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hsh
      exact hsh
    rw [hper_int, hc r ⟨hr.1.le, hr.2⟩]; ring
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ← integral_const_mul, ← setIntegral_congr_fun measurableSet_Ioo hinner_eq, ← hfub]

private theorem radial_coeff_mul_besselJ_eq_zero {R₀ ξ : ℝ} (hR₀ : 0 < R₀)
    (u : W1p0 volume ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀, Metric.isOpen_ball⟩ 2)
    {W : EuclideanSpace ℝ (Fin 2) → ℝ}
    (huW : W1p.value (u : W1p volume ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀,
        Metric.isOpen_ball⟩ 2) =ᵐ[volume.restrict (Metric.ball 0 R₀)] W)
    (heig : ∀ v : W1p0 volume ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀,
        Metric.isOpen_ball⟩ 2,
      energyFormH1 (fun _ ↦ 1) 0 0
        (u : W1p volume ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀, Metric.isOpen_ball⟩ 2)
        (v : W1p volume ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀, Metric.isOpen_ball⟩ 2) =
        ξ ^ 2 * ⟪W1p.value (u : W1p volume ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀,
            Metric.isOpen_ball⟩ 2),
          W1p.value (v : W1p volume ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀,
            Metric.isOpen_ball⟩ 2)⟫_ℝ)
    (L : ℂ →L[ℝ] ℝ) (n : ℕ) {c : ℝ}
    (hc : ∀ r ∈ Ico (0 : ℝ) 1,
      angMode (fun y ↦ W (R₀ • y))
        (fun θ ↦ L ((Real.cos ((n : ℝ) * θ) : ℂ) + (Real.sin ((n : ℝ) * θ) : ℂ) * Complex.I))
        r = c * Real.besselJ (n : ℝ) ((ξ * R₀) * r)) :
    c * Real.besselJ (n : ℝ) (ξ * R₀) = 0 := by
  let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 R₀, Metric.isOpen_ball⟩
  let Q : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ polyTest L n (R₀⁻¹ • x)
  have hQ_cd : ContDiff ℝ ∞ Q :=
    (contDiff_polyTest L n).comp ((contDiff_const (c := R₀⁻¹)).smul contDiff_id)
  have hQ_front : ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin 2))), Q x = 0 := fun x hx ↦ by
    have hx' : ‖x‖ = R₀ := by
      simpa [Ω, frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) hR₀.ne'] using hx
    dsimp only [Q, polyTest]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR₀.le), hx', inv_mul_cancel₀ hR₀.ne',
      one_pow, sub_self, zero_mul]
  have hΔQ : ∀ x : EuclideanSpace ℝ (Fin 2),
      Δ Q x = -(4 * ((n : ℝ) + 1) / R₀ ^ 2) * harmPoly L n (R₀⁻¹ • x) := fun x ↦ by
    have hsm := congrFun (TauCeti.laplacian_comp_smul_right R₀⁻¹ (polyTest L n)) x
    rw [show Q = fun y ↦ polyTest L n (R₀⁻¹ • y) from rfl, hsm, smul_eq_mul, laplacian_polyTest]
    ring
  have hΔQ_memLp : MemLp (Δ Q) 2 (volume.restrict Ω) :=
    ((hQ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).continuous_laplacian.continuousOn
      (s := Metric.closedBall 0 R₀)).memLp_restrict_of_subset_isCompact
      (isCompact_closedBall 0 R₀) Ω.isOpen.measurableSet Metric.ball_subset_closedBall 2
  obtain ⟨vq, hvq_ae, hvq_sol⟩ := exists_isWeakSolutionDirichlet_laplacian_of_contDiffOn
    Metric.isBounded_ball (hQ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
    hQ_cd.continuous.continuousOn hQ_front hΔQ_memLp
  have hsymm : energyFormH1 (fun _ ↦ 1) 0 0
      (u : W1p volume Ω 2) (vq : W1p volume Ω 2) =
      energyFormH1 (fun _ ↦ 1) 0 0 (vq : W1p volume Ω 2) (u : W1p volume Ω 2) := by
    rw [energyFormH1_zero_zero_eq_setIntegral, energyFormH1_zero_zero_eq_setIntegral]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [matrixBilinearForm_apply, Matrix.one_mulVec, dotProduct_comm]
  have hweak_lhs : energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume Ω 2) (vq : W1p volume Ω 2) =
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀,
        W x * ((4 * ((n : ℝ) + 1) / R₀ ^ 2) * harmPoly L n (R₀⁻¹ • x)) := by
    rw [hsymm, (isWeakSolutionDirichlet_iff _ _).1 hvq_sol u]
    refine integral_congr_ae ?_
    filter_upwards [hΔQ_memLp.neg.coeFn_toLp, huW] with x hx1 hx2
    rw [hx1, Pi.neg_apply, hΔQ x, hx2]; ring
  have hweak_rhs : energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume Ω 2) (vq : W1p volume Ω 2) =
      ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀, W x * (ξ ^ 2 * Q x) := by
    rw [heig vq, W1p.inner_value_eq_setIntegral, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [huW, hvq_ae] with x hx1 hx2
    rw [hx1, hx2]; ring
  have hW_memLp : MemLp W 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀)) :=
    (Lp.memLp (W1p.value (u : W1p volume Ω 2))).ae_eq huW
  have hfinΩ : IsFiniteMeasure (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hintW : IntegrableOn W (Metric.ball 0 R₀) volume := hW_memLp.integrable one_le_two
  have hint_fn : ∀ {F : EuclideanSpace ℝ (Fin 2) → ℝ}, Continuous F →
      IntegrableOn (fun x ↦ W x * F x) (Metric.ball 0 R₀) volume := fun {F} hFc ↦ by
    obtain ⟨M, hM⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) R₀).exists_bound_of_continuousOn
        hFc.continuousOn
    refine (hintW.bdd_mul (c := M) hFc.aestronglyMeasurable ?_).congr
      (ae_of_all _ fun x ↦ mul_comm _ _)
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    exact hM x (Metric.ball_subset_closedBall hx)
  have hF1_cd : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (4 * ((n : ℝ) + 1) / R₀ ^ 2) * harmPoly L n (R₀⁻¹ • x)) :=
    continuous_const.mul
      ((contDiff_harmPoly L n).continuous.comp ((continuous_const (y := R₀⁻¹)).smul continuous_id))
  have hF2_cd : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ ξ ^ 2 * Q x) :=
    continuous_const.mul hQ_cd.continuous
  have hintΩ_zero : ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀,
      W x * ((4 * ((n : ℝ) + 1) / R₀ ^ 2) * harmPoly L n (R₀⁻¹ • x) - ξ ^ 2 * Q x) = 0 := by
    have hsub := integral_sub (hint_fn hF1_cd) (hint_fn hF2_cd)
    have heq : (fun x ↦ W x * ((4 * ((n : ℝ) + 1) / R₀ ^ 2) * harmPoly L n (R₀⁻¹ • x) -
        ξ ^ 2 * Q x)) =
        (fun x ↦ W x * ((4 * ((n : ℝ) + 1) / R₀ ^ 2) * harmPoly L n (R₀⁻¹ • x)) -
          W x * (ξ ^ 2 * Q x)) := funext fun x ↦ by ring
    rw [heq, hsub, ← hweak_lhs, ← hweak_rhs, sub_self]
  have hsmul_ball : R₀ • Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 =
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀ := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hR₀.ne', Metric.mem_ball, Metric.mem_ball,
      dist_zero_right, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR₀.le)]
    constructor
    · intro hx; calc ‖x‖ = R₀ * (R₀⁻¹ * ‖x‖) := by field_simp [hR₀.ne']
        _ < R₀ * 1 := mul_lt_mul_of_pos_left hx hR₀
        _ = R₀ := mul_one R₀
    · intro hx; calc R₀⁻¹ * ‖x‖ < R₀⁻¹ * R₀ := mul_lt_mul_of_pos_left hx (inv_pos.mpr hR₀)
        _ = 1 := inv_mul_cancel₀ hR₀.ne'
  have hint_unit_zero : ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
      W (R₀ • y) * (4 * ((n : ℝ) + 1) * harmPoly L n y - (ξ * R₀) ^ 2 * polyTest L n y) = 0 := by
    have hsc := Measure.setIntegral_comp_smul_of_pos volume (fun x : EuclideanSpace ℝ (Fin 2) ↦
        W x * ((4 * ((n : ℝ) + 1) / R₀ ^ 2) * harmPoly L n (R₀⁻¹ • x) - ξ ^ 2 * Q x))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) hR₀
    rw [hsmul_ball, hintΩ_zero, smul_zero] at hsc
    have hcongr : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        W (R₀ • y) * (4 * ((n : ℝ) + 1) * harmPoly L n y - (ξ * R₀) ^ 2 * polyTest L n y)) =
        fun y ↦ R₀ ^ 2 * (W (R₀ • y) * ((4 * ((n : ℝ) + 1) / R₀ ^ 2) *
          harmPoly L n (R₀⁻¹ • (R₀ • y)) - ξ ^ 2 * Q (R₀ • y))) := funext fun y ↦ by
      dsimp only [Q]
      rw [smul_smul, inv_mul_cancel₀ hR₀.ne', one_smul]
      field_simp [hR₀.ne']
    rw [hcongr, integral_const_mul, hsc, mul_zero]
  have hrad := radial_integral_eq_zero_of_setIntegral_ball_eq_zero
    (integrableOn_ball_of_w1p_memLp hR₀ hW_memLp) L n (ξ * R₀) c hc hint_unit_zero
  rw [intervalIntegral_poly_bessel_ftc n (ξ * R₀)] at hrad
  have h2c : 2 * (c * Real.besselJ (n : ℝ) (ξ * R₀)) = 0 := by linear_combination hrad
  exact (mul_eq_zero.mp h2c).resolve_left two_ne_zero

/-! ### 5. Finite Fourier–Bessel Reconstruction and Global $H^\infty(D_0)$ Regularity -/

private theorem cos_or_sin_contDiff_and_ode (n : ℕ) :
    (ContDiff ℝ ∞ (fun θ : ℝ ↦ Real.cos ((n : ℝ) * θ)) ∧
      Function.Periodic (fun θ : ℝ ↦ Real.cos ((n : ℝ) * θ)) (2 * Real.pi) ∧
      ∀ θ : ℝ, deriv (deriv (fun θ : ℝ ↦ Real.cos ((n : ℝ) * θ))) θ =
        -((n : ℝ) ^ 2) * Real.cos ((n : ℝ) * θ)) ∧
    (ContDiff ℝ ∞ (fun θ : ℝ ↦ Real.sin ((n : ℝ) * θ)) ∧
      Function.Periodic (fun θ : ℝ ↦ Real.sin ((n : ℝ) * θ)) (2 * Real.pi) ∧
      ∀ θ : ℝ, deriv (deriv (fun θ : ℝ ↦ Real.sin ((n : ℝ) * θ))) θ =
        -((n : ℝ) ^ 2) * Real.sin ((n : ℝ) * θ)) := by
  refine ⟨⟨Real.contDiff_cos.comp (contDiff_const.mul contDiff_id), fun θ ↦ by
      dsimp only
      rw [show (n : ℝ) * (θ + 2 * Real.pi) = (n : ℝ) * θ + n * (2 * Real.pi) by ring,
        Real.cos_add_nat_mul_two_pi], fun θ ↦ ?_⟩,
    ⟨Real.contDiff_sin.comp (contDiff_const.mul contDiff_id), fun θ ↦ by
      dsimp only
      rw [show (n : ℝ) * (θ + 2 * Real.pi) = (n : ℝ) * θ + n * (2 * Real.pi) by ring,
        Real.sin_add_nat_mul_two_pi], fun θ ↦ ?_⟩⟩
  · have hd1 : deriv (fun ϕ : ℝ ↦ Real.cos ((n : ℝ) * ϕ)) =
        fun ϕ ↦ -(n : ℝ) * Real.sin ((n : ℝ) * ϕ) := funext fun ϕ ↦ by
      simp [mul_comm]
    have hd2 : HasDerivAt (fun ϕ : ℝ ↦ -(n : ℝ) * Real.sin ((n : ℝ) * ϕ))
        (-((n : ℝ) ^ 2) * Real.cos ((n : ℝ) * θ)) θ :=
      ((((hasDerivAt_id' θ).const_mul (n : ℝ)).sin).const_mul (-(n : ℝ))).congr_deriv (by ring)
    rw [hd1, hd2.deriv]
  · have hd1 : deriv (fun ϕ : ℝ ↦ Real.sin ((n : ℝ) * ϕ)) =
        fun ϕ ↦ (n : ℝ) * Real.cos ((n : ℝ) * ϕ) := funext fun ϕ ↦ by
      simp [mul_comm]
    have hd2 : HasDerivAt (fun ϕ : ℝ ↦ (n : ℝ) * Real.cos ((n : ℝ) * ϕ))
        (-((n : ℝ) ^ 2) * Real.sin ((n : ℝ) * θ)) θ :=
      ((((hasDerivAt_id' θ).const_mul (n : ℝ)).cos).const_mul (n : ℝ)).congr_deriv (by ring)
    rw [hd1, hd2.deriv]

private theorem sum_Icc_neg_to_pos {M : ℕ} (f : ℤ → ℂ) :
    ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f k =
      f 0 + ∑ n ∈ Finset.range M, (f ((n + 1 : ℕ) : ℤ) + f (-((n + 1 : ℕ) : ℤ))) := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
        insert ((m + 1 : ℕ) : ℤ) (insert (-((m + 1 : ℕ) : ℤ)) (Finset.Icc (-(m : ℤ)) (m : ℤ))) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : ((m + 1 : ℕ) : ℤ) ∉
        insert (-((m + 1 : ℕ) : ℤ)) (Finset.Icc (-(m : ℤ)) (m : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot2 : (-((m + 1 : ℕ) : ℤ)) ∉ Finset.Icc (-(m : ℤ)) (m : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih, Finset.sum_range_succ]
    ring

private theorem besselJ_ne_zero_of_floor_lt {s : ℝ} (hs : 0 < s) {n : ℕ} (hn : Nat.floor s < n) :
    Real.besselJ (n : ℝ) s ≠ 0 := by
  intro hz
  obtain ⟨m, hm, hsm⟩ := (Real.besselJ_natCast_eq_zero_iff_exists_besselJNatZero n hs).mp hz
  have hlb := Real.sqrt_sub_quarter_sq_add_sq_le_besselJNatZero n hm
  have hlt : s < (n : ℝ) := Nat.lt_of_floor_lt hn
  have hsq : (n : ℝ) ≤ Real.besselJNatZero n m := by
    refine le_trans ?_ hlb
    rw [Real.le_sqrt (Nat.cast_nonneg n) (by positivity)]
    nlinarith [sq_nonneg ((m : ℝ) - 1 / 4)]
  linarith

/-- **Smooth global extension of 2D disc Dirichlet eigenfunctions:** every weak and classical
Dirichlet eigenfunction `W` of `-Δ` on `Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀` with
eigenvalue `ξ ^ 2` (`ξ > 0`) extends to a globally `C^∞(ℝ²)` finite linear combination of
unit-disk Bessel eigenmodes agreeing identically with `W` on `Metric.ball 0 R₀`. -/
theorem exists_contDiff_eqOn_ball_of_discDirichletEigenfunction {R₀ ξ : ℝ}
    (hR₀ : 0 < R₀) (hξ : 0 < ξ)
    (u : W1p0 volume ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀, Metric.isOpen_ball⟩ 2)
    {W : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hW : ContDiffOn ℝ ∞ W (Metric.ball 0 R₀))
    (huW : W1p.value (u : W1p volume ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀,
        Metric.isOpen_ball⟩ 2) =ᵐ[volume.restrict (Metric.ball 0 R₀)] W)
    (heig : ∀ v : W1p0 volume ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀,
        Metric.isOpen_ball⟩ 2,
      energyFormH1 (fun _ ↦ 1) 0 0
        (u : W1p volume ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀, Metric.isOpen_ball⟩ 2)
        (v : W1p volume ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀, Metric.isOpen_ball⟩ 2) =
        ξ ^ 2 * ⟪W1p.value (u : W1p volume ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀,
            Metric.isOpen_ball⟩ 2),
          W1p.value (v : W1p volume ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀,
            Metric.isOpen_ball⟩ 2)⟫_ℝ)
    (hΔ : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀, -Δ W x = ξ ^ 2 * W x) :
    ∃ W_ext : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ ∞ W_ext ∧ ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀, W_ext x = W x := by
  let W₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ W (R₀ • y)
  let s : ℝ := ξ * R₀
  have hs : 0 < s := mul_pos hξ hR₀
  have hW₁_cd : ContDiffOn ℝ ∞ W₁ (Metric.ball 0 1) := by
    refine hW.comp ((contDiff_const (c := R₀)).smul contDiff_id).contDiffOn fun y hy ↦ ?_
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hR₀.le]
    exact (mul_lt_mul_of_pos_left (by simpa using hy) hR₀).trans_eq (mul_one R₀)
  have hΔ₁ : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, -Δ W₁ y = s ^ 2 * W₁ y :=
    fun y hy ↦ by
      have hRy : R₀ • y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀ := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hR₀.le]
        exact (mul_lt_mul_of_pos_left (by simpa using hy) hR₀).trans_eq (mul_one R₀)
      have hsm := congrFun (TauCeti.laplacian_comp_smul_right R₀ W) y
      dsimp only [W₁, s] at hsm ⊢
      rw [hsm, smul_eq_mul]
      linear_combination R₀ ^ 2 * hΔ (R₀ • y) hRy
  have hcos_ex : ∀ n : ℕ, ∃ c : ℝ,
      (∀ r ∈ Ico (0 : ℝ) 1,
        angMode W₁ (fun θ ↦ Real.cos ((n : ℝ) * θ)) r = c * Real.besselJ (n : ℝ) (s * r)) ∧
      c * Real.besselJ (n : ℝ) s = 0 := fun n ↦ by
    obtain ⟨hc_cd, hc_per, hc_ode⟩ := (cos_or_sin_contDiff_and_ode n).1
    obtain ⟨c, hc⟩ := angMode_eq_mul_besselJ hW₁_cd hs hΔ₁ hc_cd n hc_per hc_ode
    refine ⟨c, hc, radial_coeff_mul_besselJ_eq_zero hR₀ u huW heig Complex.reCLM n fun r hr ↦ ?_⟩
    simp only [Complex.reCLM_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
      Complex.ofReal_im, neg_zero, add_zero]
    simpa only [W₁, s, mul_assoc] using hc r hr
  have hsin_ex : ∀ n : ℕ, ∃ d : ℝ,
      (∀ r ∈ Ico (0 : ℝ) 1,
        angMode W₁ (fun θ ↦ Real.sin ((n : ℝ) * θ)) r = d * Real.besselJ (n : ℝ) (s * r)) ∧
      d * Real.besselJ (n : ℝ) s = 0 := fun n ↦ by
    obtain ⟨hs_cd, hs_per, hs_ode⟩ := (cos_or_sin_contDiff_and_ode n).2
    obtain ⟨d, hd⟩ := angMode_eq_mul_besselJ hW₁_cd hs hΔ₁ hs_cd n hs_per hs_ode
    refine ⟨d, hd, radial_coeff_mul_besselJ_eq_zero hR₀ u huW heig Complex.imCLM n fun r hr ↦ ?_⟩
    simp only [Complex.imCLM_apply, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im,
      Complex.ofReal_re, zero_add]
    simpa only [W₁, s, mul_assoc] using hd r hr
  choose c hc_mode hc_zero using hcos_ex
  choose d hd_mode hd_zero using hsin_ex
  let N : ℕ := Nat.floor s
  have hc_tail : ∀ n : ℕ, N < n → c n = 0 := fun n hn ↦
    (mul_eq_zero.mp (hc_zero n)).resolve_right (besselJ_ne_zero_of_floor_lt hs hn)
  have hd_tail : ∀ n : ℕ, N < n → d n = 0 := fun n hn ↦
    (mul_eq_zero.mp (hd_zero n)).resolve_right (besselJ_ne_zero_of_floor_lt hs hn)
  let A : ℕ → ℝ := fun n ↦ if n = 0 then (2 * Real.pi)⁻¹ * c 0 else Real.pi⁻¹ * c n
  let B : ℕ → ℝ := fun n ↦ if n = 0 then 0 else Real.pi⁻¹ * d n
  let W_unit : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
    ∑ n ∈ Finset.range (N + 1),
      (A n * Real.unitDiskBesselCosMode n s y + B n * Real.unitDiskBesselSinMode n s y)
  let W_ext : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ W_unit (R₀⁻¹ • x)
  have hW_unit_cd : ContDiff ℝ ∞ W_unit := ContDiff.sum fun n _ ↦
    (contDiff_const.mul (Real.contDiff_unitDiskBesselCosMode n s)).add
      (contDiff_const.mul (Real.contDiff_unitDiskBesselSinMode n s))
  refine ⟨W_ext, hW_unit_cd.comp ((contDiff_const (c := R₀⁻¹)).smul contDiff_id), fun x hx ↦ ?_⟩
  let y : EuclideanSpace ℝ (Fin 2) := R₀⁻¹ • x
  have hy_ball : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR₀.le)]
    calc R₀⁻¹ * ‖x‖ < R₀⁻¹ * R₀ := mul_lt_mul_of_pos_left (by simpa using hx) (inv_pos.mpr hR₀)
      _ = 1 := inv_mul_cancel₀ hR₀.ne'
  have hy_eq : W_ext x = W_unit y := rfl
  have hW_eq : W x = W₁ y := by
    dsimp only [W₁, y]; rw [smul_smul, mul_inv_cancel₀ hR₀.ne', one_smul]
  rw [hy_eq, hW_eq]
  let r : ℝ := ‖y‖
  let θ : ℝ := Complex.arg (⟨y 0, y 1⟩ : ℂ)
  have hr_mem : r ∈ Ico (0 : ℝ) 1 := ⟨norm_nonneg y, by simpa using hy_ball⟩
  have hr_oo : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr_mem.1], hr_mem.2⟩
  have hpol_y : polarVec r θ = y := by
    let z : ℂ := ⟨y 0, y 1⟩
    have hz_norm : ‖z‖ = r := by
      rw [Complex.norm_def, Complex.normSq_apply, ← pow_two, ← pow_two]
      dsimp only [r]; rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [z]
    rw [polarVec_eq_toLp]
    ext i; fin_cases i
    · simpa [hz_norm, θ] using Complex.norm_mul_cos_arg z
    · simpa [hz_norm, θ] using Complex.norm_mul_sin_arg z
  have hT : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let fℝ : ℝ → ℂ := fun ϕ ↦ (W₁ (polarVec r ϕ) : ℂ)
  have hf_per : Function.Periodic fℝ (2 * Real.pi) := fun ϕ ↦ by
    dsimp only [fℝ]; rw [polarVec_add_two_pi]
  have hf_cont : Continuous fℝ := Complex.continuous_ofReal.comp
    (hW₁_cd.continuousOn.comp_continuous ((contDiff_const (c := r)).smul
      contDiff_polarUnitR).continuous fun ϕ ↦ polarVec_mem_ball hr_oo ϕ)
  have hW₁_pol_cont : Continuous (fun ϕ : ℝ ↦ W₁ (polarVec r ϕ)) :=
    hW₁_cd.continuousOn.comp_continuous ((contDiff_const (c := r)).smul
      contDiff_polarUnitR).continuous fun ϕ ↦ polarVec_mem_ball hr_oo ϕ
  let H : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨hf_per.lift, continuous_coinduced_dom.mpr (Complex.continuous_ofReal.comp hW₁_pol_cont)⟩
  have hcoeff_pos (n : ℕ) :
      fourierCoeff H (n : ℤ) = ((2 * Real.pi : ℂ)⁻¹ *
          ((angMode W₁ (fun ϕ ↦ Real.cos ((n : ℝ) * ϕ)) r : ℂ) -
            (angMode W₁ (fun ϕ ↦ Real.sin ((n : ℝ) * ϕ)) r : ℂ) * Complex.I)) := by
    rw [fourierCoeff_eq_intervalIntegral H (n : ℤ) 0, zero_add, Complex.real_smul,
      Complex.ofReal_div, Complex.ofReal_one, one_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 1
    have hcongr : (∫ ϕ in (0 : ℝ)..(2 * Real.pi),
        @fourier (2 * Real.pi) (-(n : ℤ)) ϕ • H (ϕ : AddCircle (2 * Real.pi))) =
        ∫ ϕ in (0 : ℝ)..(2 * Real.pi),
          ((W₁ (polarVec r ϕ) * Real.cos ((n : ℝ) * ϕ) : ℝ) : ℂ) +
            ((-(W₁ (polarVec r ϕ) * Real.sin ((n : ℝ) * ϕ)) : ℝ) : ℂ) * Complex.I := by
      refine intervalIntegral.integral_congr fun ϕ _ ↦ ?_
      have hH : H (ϕ : AddCircle (2 * Real.pi)) = (W₁ (polarVec r ϕ) : ℂ) := hf_per.lift_coe ϕ
      have harg : 2 * Real.pi * Complex.I * ((-(n : ℤ) : ℤ) : ℂ) * (ϕ : ℂ) /
          ((2 * Real.pi : ℝ) : ℂ) = (-((n : ℝ) * ϕ : ℝ) : ℂ) * Complex.I := by
        push_cast; field_simp [Real.two_pi_pos.ne']
      rw [hH, smul_eq_mul, fourier_coe_apply, harg, Complex.exp_mul_I, Complex.cos_neg,
        Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast; ring
    have hi_cos : IntervalIntegrable
        (fun ϕ ↦ ((W₁ (polarVec r ϕ) * Real.cos ((n : ℝ) * ϕ) : ℝ) : ℂ)) volume 0 (2 * Real.pi) :=
      (Complex.continuous_ofReal.comp (hW₁_pol_cont.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
    have hi_sin : IntervalIntegrable
        (fun ϕ ↦ ((-(W₁ (polarVec r ϕ) * Real.sin ((n : ℝ) * ϕ)) : ℝ) : ℂ) * Complex.I)
        volume 0 (2 * Real.pi) :=
      ((Complex.continuous_ofReal.comp (hW₁_pol_cont.mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))).neg).mul
        continuous_const).intervalIntegrable _ _
    rw [hcongr, intervalIntegral.integral_add hi_cos hi_sin, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_neg]
    dsimp only [angMode]; push_cast; ring
  have hcoeff_neg (n : ℕ) :
      fourierCoeff H (-(n : ℤ)) = ((2 * Real.pi : ℂ)⁻¹ *
          ((angMode W₁ (fun ϕ ↦ Real.cos ((n : ℝ) * ϕ)) r : ℂ) +
            (angMode W₁ (fun ϕ ↦ Real.sin ((n : ℝ) * ϕ)) r : ℂ) * Complex.I)) := by
    rw [fourierCoeff_eq_intervalIntegral H (-(n : ℤ)) 0, zero_add, Complex.real_smul,
      Complex.ofReal_div, Complex.ofReal_one, one_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 1
    have hcongr : (∫ ϕ in (0 : ℝ)..(2 * Real.pi),
        @fourier (2 * Real.pi) (-(-(n : ℤ))) ϕ • H (ϕ : AddCircle (2 * Real.pi))) =
        ∫ ϕ in (0 : ℝ)..(2 * Real.pi),
          ((W₁ (polarVec r ϕ) * Real.cos ((n : ℝ) * ϕ) : ℝ) : ℂ) +
            ((W₁ (polarVec r ϕ) * Real.sin ((n : ℝ) * ϕ) : ℝ) : ℂ) * Complex.I := by
      refine intervalIntegral.integral_congr fun ϕ _ ↦ ?_
      have hH : H (ϕ : AddCircle (2 * Real.pi)) = (W₁ (polarVec r ϕ) : ℂ) := hf_per.lift_coe ϕ
      have harg : 2 * Real.pi * Complex.I * ((-(-(n : ℤ)) : ℤ) : ℂ) * (ϕ : ℂ) /
          ((2 * Real.pi : ℝ) : ℂ) = (((n : ℝ) * ϕ : ℝ) : ℂ) * Complex.I := by
        push_cast; field_simp [Real.two_pi_pos.ne']
      rw [hH, smul_eq_mul, fourier_coe_apply, harg, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin]
      push_cast; ring
    have hi_cos : IntervalIntegrable
        (fun ϕ ↦ ((W₁ (polarVec r ϕ) * Real.cos ((n : ℝ) * ϕ) : ℝ) : ℂ)) volume 0 (2 * Real.pi) :=
      (Complex.continuous_ofReal.comp (hW₁_pol_cont.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
    have hi_sin : IntervalIntegrable
        (fun ϕ ↦ ((W₁ (polarVec r ϕ) * Real.sin ((n : ℝ) * ϕ) : ℝ) : ℂ) * Complex.I)
        volume 0 (2 * Real.pi) :=
      ((Complex.continuous_ofReal.comp (hW₁_pol_cont.mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).mul
        continuous_const).intervalIntegrable _ _
    rw [hcongr, intervalIntegral.integral_add hi_cos hi_sin, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
    rfl
  have hcoeff_vanish : ∀ k : ℤ, k ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) → fourierCoeff H k = 0 := by
    intro k hk
    have hgt : N < k.natAbs := by
      simp only [Finset.mem_Icc, not_and, not_le] at hk; omega
    rcases Int.natAbs_eq k with hkn | hkn
    · rw [hkn, hcoeff_pos, hc_mode k.natAbs r hr_mem, hd_mode k.natAbs r hr_mem,
        hc_tail k.natAbs hgt, hd_tail k.natAbs hgt]
      simp
    · have hkneg : k = -(k.natAbs : ℤ) := by omega
      rw [hkneg, hcoeff_neg, hc_mode k.natAbs r hr_mem, hd_mode k.natAbs r hr_mem,
        hc_tail k.natAbs hgt, hd_tail k.natAbs hgt]
      simp
  have hsumm : Summable (fourierCoeff H) :=
    summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) (N : ℤ)) hcoeff_vanish
  have hhasSum := has_pointwise_sum_fourier_series_of_summable hsumm (θ : AddCircle (2 * Real.pi))
  have hfin_sum : H (θ : AddCircle (2 * Real.pi)) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        fourierCoeff H k • fourier k (θ : AddCircle (2 * Real.pi)) := by
    rw [← hhasSum.tsum_eq]
    exact tsum_eq_sum fun k hk ↦ by rw [hcoeff_vanish k hk, zero_smul]
  have hH_val : (H (θ : AddCircle (2 * Real.pi))).re = W₁ y := by
    change (hf_per.lift (θ : AddCircle (2 * Real.pi))).re = W₁ y
    rw [hf_per.lift_coe θ]; dsimp only [fℝ]; rw [Complex.ofReal_re, hpol_y]
  rw [← hH_val, hfin_sum, sum_Icc_neg_to_pos, Complex.add_re, Complex.re_sum]
  have hfour (m : ℕ) :
      (@fourier (2 * Real.pi) ((m : ℤ)) (θ : AddCircle (2 * Real.pi))) =
        (Real.cos ((m : ℝ) * θ) : ℂ) + (Real.sin ((m : ℝ) * θ) : ℂ) * Complex.I := by
    have harg : 2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) * (θ : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
        (((m : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; field_simp [Real.two_pi_pos.ne']
    rw [fourier_coe_apply, harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hfour_neg (m : ℕ) :
      (@fourier (2 * Real.pi) (-(m : ℤ)) (θ : AddCircle (2 * Real.pi))) =
        (Real.cos ((m : ℝ) * θ) : ℂ) - (Real.sin ((m : ℝ) * θ) : ℂ) * Complex.I := by
    have harg : 2 * Real.pi * Complex.I * ((-(m : ℤ) : ℤ) : ℂ) * (θ : ℂ) /
        ((2 * Real.pi : ℝ) : ℂ) = (-((m : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; field_simp [Real.two_pi_pos.ne']
    rw [fourier_coe_apply, harg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  have h0_term : (fourierCoeff H 0 • fourier 0 (θ : AddCircle (2 * Real.pi))).re =
      A 0 * Real.unitDiskBesselCosMode 0 s y + B 0 * Real.unitDiskBesselSinMode 0 s y := by
    have hsin0 : angMode W₁ (fun ϕ ↦ Real.sin ((0 : ℕ) * ϕ)) r = 0 := by
      simp [angMode]
    have hcoef0 := hcoeff_pos 0
    rw [Nat.cast_zero] at hcoef0
    rw [smul_eq_mul, hcoef0, hsin0, hc_mode 0 r hr_mem]
    simp only [fourier_zero, mul_one, Complex.ofReal_zero, zero_mul, sub_zero]
    rw [show (2 * (Real.pi : ℂ))⁻¹ * ((c 0 * Real.besselJ (0 : ℕ) (s * r) : ℝ) : ℂ) =
        (((2 * Real.pi)⁻¹ * c 0 * Real.besselJ 0 (s * r) : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re, ← hpol_y, polarVec_eq_toLp, Real.unitDiskBesselCosMode_polar,
      Real.unitDiskBesselSinMode_polar]
    simp [A, B]
  have hk_term (m : ℕ) :
      (fourierCoeff H ((m + 1 : ℕ) : ℤ) • fourier ((m + 1 : ℕ) : ℤ) (θ : AddCircle (2 * Real.pi)) +
        fourierCoeff H (-((m + 1 : ℕ) : ℤ)) •
          fourier (-((m + 1 : ℕ) : ℤ)) (θ : AddCircle (2 * Real.pi))).re =
        A (m + 1) * Real.unitDiskBesselCosMode (m + 1) s y +
          B (m + 1) * Real.unitDiskBesselSinMode (m + 1) s y := by
    rw [smul_eq_mul, smul_eq_mul, hcoeff_pos (m + 1), hcoeff_neg (m + 1), hfour (m + 1),
      hfour_neg (m + 1), hc_mode (m + 1) r hr_mem, hd_mode (m + 1) r hr_mem, ← hpol_y,
      polarVec_eq_toLp, Real.unitDiskBesselCosMode_polar, Real.unitDiskBesselSinMode_polar]
    have hre : ((((2 * Real.pi : ℂ)⁻¹ *
          ((c (m + 1) * Real.besselJ ((m + 1 : ℕ) : ℝ) (s * r) : ℝ) -
            (d (m + 1) * Real.besselJ ((m + 1 : ℕ) : ℝ) (s * r) : ℝ) * Complex.I)) *
          ((Real.cos (((m + 1 : ℕ) : ℝ) * θ) : ℂ) +
            (Real.sin (((m + 1 : ℕ) : ℝ) * θ) : ℂ) * Complex.I)) +
        ((2 * Real.pi : ℂ)⁻¹ *
          ((c (m + 1) * Real.besselJ ((m + 1 : ℕ) : ℝ) (s * r) : ℝ) +
            (d (m + 1) * Real.besselJ ((m + 1 : ℕ) : ℝ) (s * r) : ℝ) * Complex.I)) *
          ((Real.cos (((m + 1 : ℕ) : ℝ) * θ) : ℂ) -
            (Real.sin (((m + 1 : ℕ) : ℝ) * θ) : ℂ) * Complex.I)).re =
        Real.pi⁻¹ * c (m + 1) * (Real.besselJ ((m + 1 : ℕ) : ℝ) (s * r) *
          Real.cos (((m + 1 : ℕ) : ℝ) * θ)) +
        Real.pi⁻¹ * d (m + 1) * (Real.besselJ ((m + 1 : ℕ) : ℝ) (s * r) *
          Real.sin (((m + 1 : ℕ) : ℝ) * θ)) := by
      rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl]
      simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im, Complex.add_im,
        Complex.sub_im, Complex.inv_re, Complex.inv_im, Complex.normSq_ofReal]
      push_cast; field_simp [Real.pi_ne_zero]; ring
    simpa [A, B] using hre
  dsimp only [W_unit]
  rw [Finset.sum_range_succ', h0_term, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun m _ ↦ (hk_term m).symm

/-- **Global $H^2(D_0) \cap H^\infty(D_0)$ Sobolev regularity on the 2D disc:** every weak and
classical Dirichlet eigenfunction `W` of `-Δ` on `Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀`
with eigenvalue `ξ ^ 2` (`ξ > 0`) represents an element of `Wkp volume Ω 2 k` for every `k : ℕ`. -/
theorem exists_wkp_value_ae_eq_of_discDirichletEigenfunction {R₀ ξ : ℝ}
    (hR₀ : 0 < R₀) (hξ : 0 < ξ)
    (u : W1p0 volume ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀, Metric.isOpen_ball⟩ 2)
    {W : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hW : ContDiffOn ℝ ∞ W (Metric.ball 0 R₀))
    (huW : W1p.value (u : W1p volume ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀,
        Metric.isOpen_ball⟩ 2) =ᵐ[volume.restrict (Metric.ball 0 R₀)] W)
    (heig : ∀ v : W1p0 volume ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀,
        Metric.isOpen_ball⟩ 2,
      energyFormH1 (fun _ ↦ 1) 0 0
        (u : W1p volume ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀, Metric.isOpen_ball⟩ 2)
        (v : W1p volume ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀, Metric.isOpen_ball⟩ 2) =
        ξ ^ 2 * ⟪W1p.value (u : W1p volume ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀,
            Metric.isOpen_ball⟩ 2),
          W1p.value (v : W1p volume ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀,
            Metric.isOpen_ball⟩ 2)⟫_ℝ)
    (hΔ : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀, -Δ W x = ξ ^ 2 * W x)
    (k : ℕ) :
    ∃ U : Wkp volume ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R₀, Metric.isOpen_ball⟩ 2 k,
      (Wkp.value k U : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
        volume.restrict (Metric.ball 0 R₀)] W := by
  obtain ⟨W_ext, hW_ext, hW_eq⟩ :=
    exists_contDiff_eqOn_ball_of_discDirichletEigenfunction hR₀ hξ u hW huW heig hΔ
  obtain ⟨U, hU⟩ := TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact
    (mu := volume) (Omega := ⟨Metric.ball 0 R₀, Metric.isOpen_ball⟩) (p := 2) k isOpen_univ
    (hW_ext.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn (isCompact_closedBall 0 R₀)
    Metric.ball_subset_closedBall (Set.subset_univ _)
  refine ⟨U, hU.trans ((ae_restrict_iff' Metric.isOpen_ball.measurableSet).2 ?_)⟩
  exact ae_of_all _ fun x hx ↦ hW_eq x hx

end Papers.arxiv_2311_18308

end

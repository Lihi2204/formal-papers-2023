module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zengle Zhang, Jiazu Zhou, "An affine
   isoperimetric inequality for log-concave functions", arXiv:2310.12413,
   https://arxiv.org/abs/2310.12413, DOI: https://doi.org/10.1016/j.aam.2025.102956. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.LpProjectionBody.Basic
public import PaperLib.Geometry.Convex.Polar
public import PaperLib.Geometry.Convex.StarBody
public import PaperLib.Geometry.IsotropicConvex.Isotropic
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import TauCeti.Analysis.Convex.Differentiability
public import TauCeti.Analysis.Convex.FenchelMoreau
public import TauCeti.Analysis.Convex.LogConcave

import PaperLib.Geometry.ConvexBoundary.ConvexPerimeter
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convex.Gauge.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Preliminaries on Convex Bodies and Log-Concave Functions

This module formalizes the foundational definitions and preliminary identities of Sections 1 and 2
of Zengle Zhang and Jiazu Zhou, *An affine isoperimetric inequality for log-concave functions*
(`arXiv:2310.12413`):

- **Convex-body geometry (`\mathcal{K}_o^n`)**: unit-ball volume $\omega_n$ (`unitBallVolume`),
  origin-centered simplices (`IsCenteredSimplex`), linear images of convex bodies
  (`mapLinearEquiv`), duality between Minkowski gauge, support function of the polar body, and
  reciprocal radial function (`gauge_eq_polar_support_and_inv_radial`), polar-body transformation
  under $\mathrm{GL}(n)$ (`polarBody_mapLinearEquiv`), and the classical Lutwak--Yang--Zhang
  ellipsoid $\Gamma_{-2} K$ (`lyzSupportSq`, `lyzEllipsoidBody`).
- **Functional setting (`\mathrm{LC}_n`)**: log-concave potentials and functions
  (`IsLogConcavePotential`, `IsLCFun`), total mass $J(f)$ (`totalMass`), upper level sets $K_t(f)$
  (`upperLevelSet`), Legendre transform $\varphi^*$ (`legendreTransform`), dual log-concave
  function $f^\circ = e^{-\varphi^*}$ (`polarLogConcave`), Asplund sum $\alpha \cdot f \oplus
  \beta \cdot g$ (`asplundSum`), surface area measure $\mu_f$ (`surfaceAreaMeasure`), and first
  variation $\delta J(f, g)$ (`firstVariation`), together with coercivity and Fenchel--Moreau
  biconjugation.

## Main declarations

- `Papers.arxiv_2310_12413.unitBallVolume`, `Papers.arxiv_2310_12413.IsCenteredSimplex`,
  `Papers.arxiv_2310_12413.lyzSupportSq`, `Papers.arxiv_2310_12413.lyzEllipsoidBody`
- `Papers.arxiv_2310_12413.gauge_eq_polar_support_and_inv_radial`,
  `Papers.arxiv_2310_12413.polarBody_mapLinearEquiv`,
  `Papers.arxiv_2310_12413.radialFun_lyzEllipsoidBody_rpow_neg_two`
- `Papers.arxiv_2310_12413.IsLogConcavePotential`, `Papers.arxiv_2310_12413.IsLCFun`,
  `Papers.arxiv_2310_12413.totalMass`, `Papers.arxiv_2310_12413.upperLevelSet`,
  `Papers.arxiv_2310_12413.legendreTransform`, `Papers.arxiv_2310_12413.polarLogConcave`,
  `Papers.arxiv_2310_12413.asplundSum`, `Papers.arxiv_2310_12413.surfaceAreaMeasure`,
  `Papers.arxiv_2310_12413.firstVariation`,
  `Papers.arxiv_2310_12413.locallyLipschitzOn_univ_of_convexOn`,
  `Papers.arxiv_2310_12413.measurable_gradient`

## Source correspondence

Corresponds to `Functional-LYZ-Inequality.tex` (`arXiv:2310.12413`), Sections 1 and 2:

- `\label{radial-LYZ-ellipsoid}`: `lyzSupportSq`, `lyzEllipsoidBody`,
  `radialFun_lyzEllipsoidBody_rpow_neg_two`.
- `\label{Eq.Minkowski-support-radial}`: `gauge_eq_polar_support_and_inv_radial`.
- `\label{Eq.(TK)o}`: `polarBody_mapLinearEquiv`.
- `\label{Fenchel conjugate}`: `legendreTransform`, `legendreTransform_apply`,
  `legendreTransform_gradient_add_self`, `biconjugate_legendreTransform`.
- `\label{definition of the first variation}`: `surfaceAreaMeasure`, `surfaceAreaMeasure_apply`,
  `firstVariation`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_12413

open Bornology Filter MeasureTheory Metric Module PaperLib Set TopologicalSpace
open scoped ENNReal InnerProductSpace Pointwise RealInnerProductSpace Topology

/-! ### 1. Convex bodies, Minkowski/support/radial duality, and the classical LYZ ellipsoid -/

/-- Volume $\omega_n = \pi^{n/2} / \Gamma(n/2 + 1)$ of the Euclidean unit ball in $\mathbb{R}^n$. -/
def unitBallVolume (n : ℕ) : ℝ :=
  Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + 1)

/-- Definitional unfolding of `unitBallVolume`. -/
theorem unitBallVolume_def (n : ℕ) :
    unitBallVolume n = Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + 1) := by
  rfl

/-- Strict positivity of the unit-ball volume $\omega_n$. -/
theorem unitBallVolume_pos (n : ℕ) : 0 < unitBallVolume n := by
  rw [unitBallVolume_def]
  exact div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by positivity))

/-- The Lebesgue volume of the open unit ball in `EuclideanSpace ℝ (Fin n)` equals
`unitBallVolume n`. -/
theorem volume_real_unitBall_eq (n : ℕ) :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) = unitBallVolume n := by
  rw [TauCeti.volume_real_unitBall, finrank_euclideanSpace_fin, unitBallVolume_def]

/-- A convex body $K \subseteq \mathbb{R}^n$ is a **simplex whose centroid is at the origin** if
its underlying set is a full-dimensional simplex with `Convex.barycenter` equal to $0$. -/
def IsCenteredSimplex {n : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin n))) : Prop :=
  Convex.IsSimplex (K : Set (EuclideanSpace ℝ (Fin n))) ∧
    Convex.barycenter (K : Set (EuclideanSpace ℝ (Fin n))) = 0

/-- Definitional unfolding of `IsCenteredSimplex`. -/
theorem isCenteredSimplex_def {n : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    IsCenteredSimplex K =
      (Convex.IsSimplex (K : Set (EuclideanSpace ℝ (Fin n))) ∧
        Convex.barycenter (K : Set (EuclideanSpace ℝ (Fin n))) = 0) := by
  rfl

@[simp]
theorem isCenteredSimplex_iff {n : ℕ} {K : ConvexBody (EuclideanSpace ℝ (Fin n))} :
    IsCenteredSimplex K ↔
      Convex.IsSimplex (K : Set (EuclideanSpace ℝ (Fin n))) ∧
        Convex.barycenter (K : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
  rfl

/-- Image $T K$ of a convex body $K \subseteq \mathbb{R}^n$ under a linear equivalence
$T \in \mathrm{GL}(n)$. -/
def mapLinearEquiv {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) : ConvexBody (EuclideanSpace ℝ (Fin n)) :=
  K.map T.toLinearMap.toContinuousLinearMap

@[simp]
theorem coe_mapLinearEquiv {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    (mapLinearEquiv T K : Set (EuclideanSpace ℝ (Fin n))) = T '' (K : Set _) := by
  rw [mapLinearEquiv, ConvexBody.coe_map]
  rfl

@[simp]
theorem mem_mapLinearEquiv {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ mapLinearEquiv T K ↔ T.symm x ∈ K := by
  change x ∈ (mapLinearEquiv T K : Set _) ↔ _
  rw [coe_mapLinearEquiv]
  exact ⟨fun ⟨y, hy, hxy⟩ ↦ hxy ▸ (T.symm_apply_apply y).symm ▸ hy,
    fun hx ↦ ⟨T.symm x, hx, T.apply_symm_apply x⟩⟩

/-- If $0 \in \mathrm{int}(K)$, then $0 \in \mathrm{int}(T K)$ for every $T \in \mathrm{GL}(n)$. -/
theorem zero_mem_interior_mapLinearEquiv {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hK : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set _)) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (mapLinearEquiv T K : Set _) := by
  let e : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    T.toContinuousLinearEquiv.toHomeomorph
  rw [coe_mapLinearEquiv]
  change (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (e '' (K : Set _))
  rw [← e.image_interior]
  exact ⟨0, hK, map_zero T⟩

/-- Centroid-zero simplices are preserved under invertible linear transformations
$T \in \mathrm{GL}(n)$. -/
theorem IsCenteredSimplex.mapLinearEquiv {n : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hK : IsCenteredSimplex K)
    (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsCenteredSimplex (Papers.arxiv_2310_12413.mapLinearEquiv T K) := by
  rw [isCenteredSimplex_iff] at hK ⊢
  rcases hK with ⟨⟨_, s, hsK⟩, hbar⟩
  refine ⟨?_, ?_⟩
  · rw [coe_mapLinearEquiv, hsK]
    let sT : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n))
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
      { points := T ∘ s.points
        independent := (T.toAffineEquiv.toAffineMap.affineIndependent_iff T.injective).mpr
          s.independent }
    refine ⟨inferInstance, sT, ?_⟩
    simp only [Affine.Simplex.closedSimplex_def, sT, Set.range_comp]
    exact T.toLinearMap.image_convexHull _
  · rw [coe_mapLinearEquiv, Convex.barycenter_image_linearEquiv, hbar, map_zero]

/-- Inverse transpose $T^{-t} = (T^*)^{-1}$ of a linear equivalence $T \in \mathrm{GL}(n)$. -/
def invAdjointEquiv {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  have hinj : Function.Injective (LinearMap.adjoint T.toLinearMap) := fun x y hxy ↦ by
    apply ext_inner_left ℝ
    intro z
    calc ⟪z, x⟫ = ⟪T (T.symm z), x⟫ := by rw [T.apply_symm_apply]
      _ = ⟪T.symm z, LinearMap.adjoint T.toLinearMap x⟫ :=
          (LinearMap.adjoint_inner_right T.toLinearMap (T.symm z) x).symm
      _ = ⟪T.symm z, LinearMap.adjoint T.toLinearMap y⟫ := by rw [hxy]
      _ = ⟪T (T.symm z), y⟫ := LinearMap.adjoint_inner_right T.toLinearMap (T.symm z) y
      _ = ⟪z, y⟫ := by rw [T.apply_symm_apply]
  (LinearEquiv.ofInjectiveEndo (LinearMap.adjoint T.toLinearMap) hinj).symm

@[simp]
theorem inner_apply_invAdjointEquiv {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪T x, invAdjointEquiv T y⟫ = ⟪x, y⟫ := by
  change ⟪T.toLinearMap x, invAdjointEquiv T y⟫ = ⟪x, y⟫
  rw [← LinearMap.adjoint_inner_right]
  change ⟪x, (invAdjointEquiv T).symm (invAdjointEquiv T y)⟫ = ⟪x, y⟫
  rw [LinearEquiv.symm_apply_apply]

/-- Duality between the Minkowski functional, polar support function, and radial function of an
origin-interior convex body: $\|x\|_K = h_{K^\circ}(x) = \rho_K(x)^{-1}$ for all $x \ne 0$. -/
theorem gauge_eq_polar_support_and_inv_radial {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set _))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    gauge (K : Set _) x = (K.polarBody hK).innerSupportFun x ∧
      (K.polarBody hK).innerSupportFun x = (Convex.radialFun (K : Set _) x)⁻¹ := by
  have h1 := K.gauge_eq_innerSupportFun_polarBody hK x
  refine ⟨h1, h1 ▸ ?_⟩
  have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ (K : Set _) := interior_subset hK
  have hstar : StarConvex ℝ (0 : EuclideanSpace ℝ (Fin n)) (K : Set _) := K.convex.starConvex h0_mem
  have hρ_pos : 0 < Convex.radialFun (K : Set _) x :=
    Convex.radialFun_pos_of_zero_mem_interior K.isCompact hK hx
  have hg_pos : 0 < gauge (K : Set _) x := (ConvexBody.gauge_pos_iff hK).mpr hx
  refine le_antisymm ?_ ?_
  · have hmem : Convex.radialFun (K : Set _) x • x ∈ (K : Set _) :=
      Convex.radialFun_smul_mem K.isCompact h0_mem hx
    have hsmul : x ∈ (Convex.radialFun (K : Set _) x)⁻¹ • (K : Set _) :=
      ⟨Convex.radialFun (K : Set _) x • x, hmem, inv_smul_smul₀ hρ_pos.ne' x⟩
    exact (ConvexBody.gauge_le_iff_mem_smul hK (inv_pos.mpr hρ_pos)).mpr hsmul
  · rw [inv_le_comm₀ hρ_pos hg_pos]
    have hmem : gauge (K : Set _) x ≤ gauge (K : Set _) x := le_rfl
    rw [ConvexBody.gauge_le_iff_mem_smul hK hg_pos] at hmem
    obtain ⟨y, hyK, hyx⟩ := hmem
    have hyx' : gauge (K : Set _) x • y = x := hyx
    have hsmul : (gauge (K : Set _) x)⁻¹ • x ∈ (K : Set _) := by
      have heq : (gauge (K : Set _) x)⁻¹ • (gauge (K : Set _) x • y) = y :=
        inv_smul_smul₀ hg_pos.ne' y
      rw [hyx'] at heq
      rwa [heq]
    exact (Convex.smul_mem_iff_le_radialFun K.isCompact hstar h0_mem hx
      (inv_nonneg.mpr hg_pos.le)).mp hsmul

/-- Polar body of a linear image: $(T K)^\circ = T^{-t} K^\circ$ for every $T \in \mathrm{GL}(n)$
and convex body $K$ with $0 \in \mathrm{int}(K)$. -/
theorem polarBody_mapLinearEquiv {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set _)) :
    (mapLinearEquiv T K).polarBody (zero_mem_interior_mapLinearEquiv T hK) =
      mapLinearEquiv (invAdjointEquiv T) (K.polarBody hK) := by
  refine SetLike.ext fun y ↦ ?_
  rw [ConvexBody.mem_polarBody, mem_mapLinearEquiv, ConvexBody.mem_polarBody]
  constructor
  · intro h x hx
    have hTx : T x ∈ mapLinearEquiv T K := by
      rw [mem_mapLinearEquiv, T.symm_apply_apply]
      exact hx
    have hle := h (T x) hTx
    rwa [← inner_apply_invAdjointEquiv T x ((invAdjointEquiv T).symm y),
      LinearEquiv.apply_symm_apply]
  · intro h z hz
    rw [mem_mapLinearEquiv] at hz
    have hle := h (T.symm z) hz
    have heq := inner_apply_invAdjointEquiv T (T.symm z) ((invAdjointEquiv T).symm y)
    rw [T.apply_symm_apply, LinearEquiv.apply_symm_apply] at heq
    rwa [heq]

/-- Quadratic radial-reciprocal functional of the classical LYZ ellipsoid $\Gamma_{-2} K$:
$$Q_{\Gamma_{-2} K}(u) = \frac{1}{|K|} \int_{\partial K} |\langle u, n_K(x) \rangle|^2
  \, h_K(n_K(x))^{-1} \, \mathrm{d}\mathcal{H}^{n-1}(x).$$ -/
def lyzSupportSq {n : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (volume.real (K : Set (EuclideanSpace ℝ (Fin n))))⁻¹ *
    ∫ x in frontier (K : Set (EuclideanSpace ℝ (Fin n))),
      |⟪u, TauCeti.outerNormal volume ⊤ (K : Set _) x⟫| ^ 2 *
        (K.innerSupportFun (TauCeti.outerNormal volume ⊤ (K : Set _) x))⁻¹
      ∂μHE[n - 1]

/-- Definitional unfolding of `lyzSupportSq`. -/
theorem lyzSupportSq_def {n : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n)) :
    lyzSupportSq K u =
      (volume.real (K : Set (EuclideanSpace ℝ (Fin n))))⁻¹ *
        ∫ x in frontier (K : Set (EuclideanSpace ℝ (Fin n))),
          |⟪u, TauCeti.outerNormal volume ⊤ (K : Set _) x⟫| ^ 2 *
            (K.innerSupportFun (TauCeti.outerNormal volume ⊤ (K : Set _) x))⁻¹
          ∂μHE[n - 1] := by
  rfl

/-- Exact identification of `lyzSupportSq K u` with $\frac{2}{|K|} h_{\Pi_2 K}(u)^2$ via De Giorgi's
boundary Hausdorff measure identity for convex sets. -/
theorem lyzSupportSq_eq_two_div_volume_mul_lpProjectionSupport_sq {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set _))
    (u : EuclideanSpace ℝ (Fin n)) :
    lyzSupportSq K u =
      (2 / volume.real (K : Set (EuclideanSpace ℝ (Fin n)))) *
        (K.lpProjectionSupport 2 u) ^ 2 := by
  let E := EuclideanSpace ℝ (Fin n)
  let Ω : Set E := interior (K : Set E)
  have hΩ_conv : Convex ℝ Ω := K.convex.interior
  have hΩ_open : IsOpen Ω := isOpen_interior
  have hcl_Ω : closure Ω = (K : Set E) := by
    rw [K.convex.closure_interior_eq_closure_of_nonempty_interior ⟨0, hK⟩, K.isClosed.closure_eq]
  have hfront_eq : frontier Ω = frontier (K : Set E) := by
    dsimp [Ω]
    rw [frontier, frontier, hcl_Ω, interior_interior, K.isClosed.closure_eq]
  have hae_Ω : Ω =ᵐ[volume] (K : Set E) := by
    have hnull : volume ((K : Set E) \ Ω) = 0 := by
      have hsub : (K : Set E) \ Ω ⊆ frontier (K : Set E) := fun x ⟨hxK, hxI⟩ ↦
        ⟨subset_closure hxK, hxI⟩
      exact measure_mono_null hsub (K.convex.addHaar_frontier volume)
    exact ae_eq_set.mpr ⟨measure_mono_null (fun x ⟨hxI, hxK⟩ ↦ hxK (interior_subset hxI))
      measure_empty, hnull⟩
  have hind_ae : Ω.indicator (1 : E → ℝ) =ᵐ[volume.restrict (⊤ : Opens E)]
      (K : Set E).indicator (1 : E → ℝ) := by
    rw [Measure.restrict_eq_self_of_ae_mem (Filter.Eventually.of_forall fun _ ↦ trivial)]
    filter_upwards [hae_Ω] with x hx
    by_cases hxΩ : x ∈ Ω
    · have hxK : x ∈ (K : Set E) := hx.mp hxΩ
      simp [hxΩ, hxK]
    · have hxK : x ∉ (K : Set E) := fun h ↦ hxΩ (hx.mpr h)
      simp [hxΩ, hxK]
  have hvar_eq : TauCeti.variationMeasure volume (⊤ : Opens E) (Ω.indicator 1) =
      TauCeti.variationMeasure volume (⊤ : Opens E) ((K : Set E).indicator 1) :=
    TauCeti.variationMeasure_congr_ae hind_ae
  have hmap := hΩ_conv.map_variationMeasure_eq_euclideanHausdorffMeasure_restrict_frontier hΩ_open
  rw [finrank_euclideanSpace_fin, hvar_eq, hfront_eq] at hmap
  let g : E → ℝ := fun x ↦
    |⟪u, TauCeti.outerNormal volume ⊤ (K : Set E) x⟫| ^ 2 *
      (K.innerSupportFun (TauCeti.outerNormal volume ⊤ (K : Set E) x))⁻¹
  have hg_meas : AEStronglyMeasurable g
      ((TauCeti.variationMeasure volume (⊤ : Opens E) ((K : Set E).indicator 1)).map
        ((↑) : (⊤ : Opens E) → E)) := by
    have hν : Measurable (fun x : (⊤ : Opens E) ↦
        -TauCeti.polarDensity volume ⊤ ((K : Set E).indicator 1) x) :=
      TauCeti.measurable_polarDensity.neg
    have hcont_supp : Continuous K.innerSupportFun := by
      have hlip : LipschitzWith ⟨sSup ((‖·‖) '' (K : Set E)), K.sSup_norm_image_nonneg⟩
          K.innerSupportFun :=
        LipschitzWith.of_dist_le_mul fun v w ↦ by
          rw [Real.dist_eq, dist_eq_norm, K.innerSupportFun_eq_supportFun_toDual,
            K.innerSupportFun_eq_supportFun_toDual]
          have h := K.abs_supportFun_sub_le (InnerProductSpace.toDual ℝ E v)
            (InnerProductSpace.toDual ℝ E w)
          rwa [← map_sub, LinearIsometryEquiv.norm_map] at h
      exact hlip.continuous
    have hmeas_sub : Measurable (fun x : (⊤ : Opens E) ↦
        |⟪u, -TauCeti.polarDensity volume ⊤ ((K : Set E).indicator 1) x⟫| ^ 2 *
          (K.innerSupportFun (-TauCeti.polarDensity volume ⊤ ((K : Set E).indicator 1) x))⁻¹) :=
      (((continuous_abs.comp (continuous_const.inner continuous_id)).measurable.comp hν).pow_const
        2).mul ((hcont_supp.measurable.comp hν).inv)
    have hae_sub : AEStronglyMeasurable (fun x : (⊤ : Opens E) ↦ g x)
        (TauCeti.variationMeasure volume (⊤ : Opens E) ((K : Set E).indicator 1)) :=
      hmeas_sub.aestronglyMeasurable.congr
        (TauCeti.ae_outerNormal_eq.mono fun x hx ↦ by dsimp [g]; rw [hx])
    exact (MeasurableEmbedding.subtype_coe (⊤ : Opens E).isOpen.measurableSet
      ).aestronglyMeasurable_map_iff.mpr hae_sub
  have hint_eq : ∫ x in frontier (K : Set E), g x ∂μHE[n - 1] =
      ∫ x : (⊤ : Opens E), g x
        ∂(TauCeti.variationMeasure volume (⊤ : Opens E) ((K : Set E).indicator 1)) := by
    rw [← hmap]
    exact integral_map continuous_subtype_val.aemeasurable hg_meas
  have hrpow := K.lpProjectionSupport_rpow hK (by positivity : (0 : ℝ) < 2) u
  have hconv_int : (∫ x : (⊤ : Opens E),
      |⟪u, TauCeti.outerNormal volume ⊤ (K : Set E) x⟫| ^ (2 : ℝ) *
        (K.innerSupportFun (TauCeti.outerNormal volume ⊤ (K : Set E) x)) ^ (1 - (2 : ℝ))
      ∂(TauCeti.variationMeasure volume ⊤ ((K : Set E).indicator 1))) =
      ∫ x : (⊤ : Opens E), g x
        ∂(TauCeti.variationMeasure volume ⊤ ((K : Set E).indicator 1)) := by
    refine integral_congr_ae (TauCeti.ae_mem_reducedBoundary.mono fun x _ ↦ ?_)
    dsimp [g]
    rw [Real.rpow_two, show (1 : ℝ) - 2 = -1 by ring, Real.rpow_neg_one]
  rw [lyzSupportSq_def, show ∫ x in frontier (K : Set E),
      |⟪u, TauCeti.outerNormal volume ⊤ (K : Set E) x⟫| ^ 2 *
        (K.innerSupportFun (TauCeti.outerNormal volume ⊤ (K : Set E) x))⁻¹ ∂μHE[n - 1] =
      ∫ x in frontier (K : Set E), g x ∂μHE[n - 1] from rfl,
    hint_eq, ← hconv_int]
  have h2 : (K.lpProjectionSupport 2 u) ^ 2 = (K.lpProjectionSupport 2 u) ^ (2 : ℝ) :=
    (Real.rpow_two _).symm
  rw [h2, hrpow]
  ring

/-- The classical Lutwak--Yang--Zhang ellipsoid $\Gamma_{-2} K \in \mathcal{K}_o^n$ of an
origin-interior convex body $K \subseteq \mathbb{R}^n$, defined by
$\Gamma_{-2} K = \{u \in \mathbb{R}^n \mid Q_{\Gamma_{-2} K}(u) \le 1\}$. -/
def lyzEllipsoidBody {n : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set _)) :
    ConvexBody (EuclideanSpace ℝ (Fin n)) :=
  Real.sqrt (volume.real (K : Set (EuclideanSpace ℝ (Fin n))) / 2) •
    K.lpProjectionPolarBody hK (by norm_num : (1 : ℝ) ≤ 2)

/-- Volume of an origin-interior convex body in $\mathbb{R}^n$ is strictly positive. -/
theorem volume_real_pos_of_zero_mem_interior {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set _)) :
    0 < volume.real (K : Set (EuclideanSpace ℝ (Fin n))) :=
  ENNReal.toReal_pos
    ((isOpen_interior.measure_pos volume ⟨0, hK⟩).trans_le (measure_mono interior_subset)).ne'
    K.isCompact.measure_lt_top.ne

@[simp]
theorem mem_lyzEllipsoidBody_iff {n : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set _))
    {u : EuclideanSpace ℝ (Fin n)} :
    u ∈ lyzEllipsoidBody K hK ↔ lyzSupportSq K u ≤ 1 := by
  have hvol : 0 < volume.real (K : Set (EuclideanSpace ℝ (Fin n))) :=
    volume_real_pos_of_zero_mem_interior K hK
  change u ∈ (lyzEllipsoidBody K hK : Set _) ↔ _
  unfold lyzEllipsoidBody
  set s : ℝ := Real.sqrt (volume.real (K : Set (EuclideanSpace ℝ (Fin n))) / 2)
  have hs : 0 < s := Real.sqrt_pos.mpr (half_pos hvol)
  rw [ConvexBody.coe_smul, Set.mem_smul_set_iff_inv_smul_mem₀ hs.ne',
    ConvexBody.coe_lpProjectionPolarBody, Set.mem_ofPred_eq,
    K.lpProjectionSupport_smul hK (by positivity) _ u, abs_of_pos (inv_pos.mpr hs),
    lyzSupportSq_eq_two_div_volume_mul_lpProjectionSupport_sq K hK u]
  have hnn : 0 ≤ K.lpProjectionSupport 2 u := K.lpProjectionSupport_nonneg hK 2 u
  have hsq_s : s ^ 2 = volume.real (K : Set (EuclideanSpace ℝ (Fin n))) / 2 :=
    Real.sq_sqrt (half_pos hvol).le
  constructor
  · intro hle
    have hsq := pow_le_pow_left₀ (by positivity) hle 2
    rw [mul_pow, inv_pow, hsq_s, one_pow] at hsq
    calc (2 / volume.real (K : Set (EuclideanSpace ℝ (Fin n)))) * K.lpProjectionSupport 2 u ^ 2
        = (volume.real (K : Set (EuclideanSpace ℝ (Fin n))) / 2)⁻¹ *
            K.lpProjectionSupport 2 u ^ 2 := by rw [inv_div]
      _ ≤ 1 := hsq
  · intro hle
    have h1 : (s⁻¹ * K.lpProjectionSupport 2 u) ^ 2 ≤ 1 ^ 2 := by
      rw [mul_pow, inv_pow, hsq_s, inv_div, one_pow]
      exact hle
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le_one h1

/-- The origin lies in the interior of the LYZ ellipsoid $\Gamma_{-2} K$. -/
theorem zero_mem_interior_lyzEllipsoidBody {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set _)) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (lyzEllipsoidBody K hK : Set _) := by
  have hvol : 0 < volume.real (K : Set (EuclideanSpace ℝ (Fin n))) :=
    volume_real_pos_of_zero_mem_interior K hK
  have hs : 0 < Real.sqrt (volume.real (K : Set (EuclideanSpace ℝ (Fin n))) / 2) :=
    Real.sqrt_pos.mpr (half_pos hvol)
  rw [lyzEllipsoidBody, ConvexBody.coe_smul, interior_smul₀ hs.ne']
  exact ⟨0, K.zero_mem_interior_lpProjectionPolarBody hK (by norm_num), smul_zero _⟩

/-- Squared Minkowski functional of $\Gamma_{-2} K$:
$\|u\|_{\Gamma_{-2} K}^2 = Q_{\Gamma_{-2} K}(u)$ for every $u \in \mathbb{R}^n$. -/
theorem gauge_lyzEllipsoidBody_sq {n : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set _))
    (u : EuclideanSpace ℝ (Fin n)) :
    (gauge (lyzEllipsoidBody K hK : Set _) u) ^ 2 = lyzSupportSq K u := by
  have hvol : 0 < volume.real (K : Set (EuclideanSpace ℝ (Fin n))) :=
    volume_real_pos_of_zero_mem_interior K hK
  have hs : 0 < Real.sqrt (volume.real (K : Set (EuclideanSpace ℝ (Fin n))) / 2) :=
    Real.sqrt_pos.mpr (half_pos hvol)
  rw [lyzEllipsoidBody, ConvexBody.coe_smul]
  have hg_smul : gauge (Real.sqrt (volume.real (K : Set (EuclideanSpace ℝ (Fin n))) / 2) •
      (K.lpProjectionPolarBody hK (by norm_num : (1 : ℝ) ≤ 2) : Set _)) u =
      (Real.sqrt (volume.real (K : Set (EuclideanSpace ℝ (Fin n))) / 2))⁻¹ *
        gauge (K.lpProjectionPolarBody hK (by norm_num : (1 : ℝ) ≤ 2) : Set _) u := by
    have heq : Real.sqrt (volume.real (K : Set (EuclideanSpace ℝ (Fin n))) / 2) •
        (K.lpProjectionPolarBody hK (by norm_num : (1 : ℝ) ≤ 2) : Set _) =
        (LinearMap.lsmul ℝ (EuclideanSpace ℝ (Fin n))
          (Real.sqrt (volume.real (K : Set (EuclideanSpace ℝ (Fin n))) / 2))⁻¹) ⁻¹'
          (K.lpProjectionPolarBody hK (by norm_num : (1 : ℝ) ≤ 2) : Set _) := by
      ext x
      exact Set.mem_smul_set_iff_inv_smul_mem₀ hs.ne' _ x
    rw [heq, LinearMap.gauge_preimage]
    exact gauge_smul_of_nonneg (inv_nonneg.mpr hs.le) u
  rw [hg_smul, K.gauge_lpProjectionPolarBody_eq hK (by norm_num) u, mul_pow, inv_pow,
    Real.sq_sqrt (half_pos hvol).le, inv_div,
    lyzSupportSq_eq_two_div_volume_mul_lpProjectionSupport_sq K hK u]

/-- Radial-function equation of $\Gamma_{-2} K$: for every nonzero
$u \in \mathbb{R}^n$ (in particular every $u \in S^{n-1}$),
$\rho_{\Gamma_{-2} K}(u)^{-2} = Q_{\Gamma_{-2} K}(u)$. -/
theorem radialFun_lyzEllipsoidBody_rpow_neg_two {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set _))
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    (Convex.radialFun (lyzEllipsoidBody K hK : Set _) u) ^ (-2 : ℝ) = lyzSupportSq K u := by
  have h0L := zero_mem_interior_lyzEllipsoidBody K hK
  have hrad := gauge_eq_polar_support_and_inv_radial (lyzEllipsoidBody K hK) h0L hu
  have hg_eq : gauge (lyzEllipsoidBody K hK : Set _) u =
      (Convex.radialFun (lyzEllipsoidBody K hK : Set _) u)⁻¹ := hrad.1.trans hrad.2
  have hρ_pos : 0 < Convex.radialFun (lyzEllipsoidBody K hK : Set _) u :=
    Convex.radialFun_pos_of_zero_mem_interior (lyzEllipsoidBody K hK).isCompact h0L hu
  rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hρ_pos.le, Real.rpow_natCast,
    ← inv_pow, ← hg_eq, gauge_lyzEllipsoidBody_sq K hK u]

/-! ### 2. Functional setting: $\mathrm{LC}_n$, Legendre transform, Asplund sum, and $\mu_f$ -/

/-- A function $\varphi : \mathbb{R}^n \to \mathbb{R}$ is a **log-concave potential** (so that
$f = e^{-\varphi} \in \mathrm{LC}_n$) if $\varphi$ is convex on all of $\mathbb{R}^n$ and
$e^{-\varphi}$ is Lebesgue integrable on $\mathbb{R}^n$. -/
def IsLogConcavePotential {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ConvexOn ℝ Set.univ φ ∧ Integrable (fun x ↦ Real.exp (-φ x)) volume

/-- Definitional unfolding of `IsLogConcavePotential`. -/
theorem isLogConcavePotential_def {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsLogConcavePotential φ =
      (ConvexOn ℝ Set.univ φ ∧ Integrable (fun x ↦ Real.exp (-φ x)) volume) := by
  rfl

@[simp]
theorem isLogConcavePotential_iff {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsLogConcavePotential φ ↔
      ConvexOn ℝ Set.univ φ ∧ Integrable (fun x ↦ Real.exp (-φ x)) volume := by
  rfl

/-- Convexity projection for `IsLogConcavePotential`. -/
theorem IsLogConcavePotential.convexOn {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : IsLogConcavePotential φ) : ConvexOn ℝ Set.univ φ :=
  hφ.1

/-- Integrability projection for `IsLogConcavePotential`. -/
theorem IsLogConcavePotential.integrable {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : IsLogConcavePotential φ) : Integrable (fun x ↦ Real.exp (-φ x)) volume :=
  hφ.2

/-- Total mass $J(f) = \int_{\mathbb{R}^n} f(x) \, \mathrm{d}x$ of a function on $\mathbb{R}^n$. -/
def totalMass {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  ∫ x, f x

/-- Definitional unfolding of `totalMass`. -/
theorem totalMass_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    totalMass f = ∫ x, f x := by
  rfl

/-- Upper level set $K_t(f) = \{x \in \mathbb{R}^n \mid f(x) \ge t\}$ of $f$ at level $t$. -/
def upperLevelSet {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | t ≤ f x}

/-- Definitional unfolding of `upperLevelSet`. -/
theorem upperLevelSet_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) :
    upperLevelSet f t = {x | t ≤ f x} := by
  rfl

@[simp]
theorem mem_upperLevelSet_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {t : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ upperLevelSet f t ↔ t ≤ f x := by
  rfl

/-- Membership in the class $\mathrm{LC}_n$ of upper semi-continuous log-concave functions
$f = e^{-\varphi}$ with $\mathrm{dom}(\varphi) = \mathbb{R}^n$ and $0 < J(f) < \infty$. -/
def IsLCFun {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ,
    IsLogConcavePotential φ ∧ f = fun x ↦ Real.exp (-φ x)

/-- Definitional unfolding of `IsLCFun`. -/
theorem isLCFun_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsLCFun f =
      (∃ φ : EuclideanSpace ℝ (Fin n) → ℝ,
        IsLogConcavePotential φ ∧ f = fun x ↦ Real.exp (-φ x)) := by
  rfl

/-- Every finite-valued convex function on $\mathbb{R}^n$ is continuous. -/
theorem continuous_of_convexOn_univ {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) : Continuous φ := by
  have hc := hφ.continuousOn_interior
  rwa [interior_univ, continuousOn_univ] at hc

/-- Every finite-valued convex function on $\mathbb{R}^n$ is locally Lipschitz on `Set.univ`. -/
theorem locallyLipschitzOn_univ_of_convexOn {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) : LocallyLipschitzOn Set.univ φ := by
  simpa [interior_univ] using hφ.locallyLipschitzOn_interior

/-- Every finite-valued convex function on $\mathbb{R}^n$ is differentiable almost everywhere. -/
theorem ae_differentiableAt_of_convexOn_univ {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, DifferentiableAt ℝ φ x := by
  filter_upwards [hφ.ae_differentiableAt_of_mem (μ := volume)] with x hx
  exact hx trivial

/-- Every log-concave potential gives a positive-mass function $f = e^{-\varphi}$. -/
theorem IsLogConcavePotential.totalMass_pos {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : IsLogConcavePotential φ) :
    0 < totalMass (fun x ↦ Real.exp (-φ x)) := by
  rw [totalMass_def]
  refine (integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hφ.2).mpr ?_
  have hsupp : Function.support (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-φ x)) = Set.univ :=
    Set.ext fun x ↦ by simp [(Real.exp_pos _).ne']
  rw [hsupp]
  exact isOpen_univ.measure_pos volume ⟨0, trivial⟩

/-- Every $f = e^{-\varphi}$ with convex $\varphi$ satisfies `TauCeti.LogConcave` and
`UpperSemicontinuous`. -/
theorem IsLogConcavePotential.logConcave_and_upperSemicontinuous {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : IsLogConcavePotential φ) :
    TauCeti.LogConcave (fun x ↦ ENNReal.ofReal (Real.exp (-φ x))) ∧
      UpperSemicontinuous (fun x ↦ Real.exp (-φ x)) :=
  ⟨TauCeti.logConcave_ofReal_exp_iff.mpr hφ.1.neg,
    (Real.continuous_exp.comp (continuous_of_convexOn_univ hφ.1).neg).upperSemicontinuous⟩

/-- Linear coercivity of any log-concave potential on $\mathbb{R}^n$: if $\varphi$ is convex on
$\mathbb{R}^n$ and $\int_{\mathbb{R}^n} e^{-\varphi(x)} \, \mathrm{d}x < \infty$, then there exist
$a > 0$ and $b \in \mathbb{R}$ such that $\varphi(x) \ge a \|x\| - b$ for all $x$. -/
theorem IsLogConcavePotential.exists_linear_lower_bound {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : IsLogConcavePotential φ) :
    ∃ a b : ℝ, 0 < a ∧ ∀ x : EuclideanSpace ℝ (Fin n), a * ‖x‖ - b ≤ φ x := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := {x | φ x ≤ φ 0 + 1}
  have hS_conv : Convex ℝ S := by simpa [S] using hφ.1.convex_le (φ 0 + 1)
  have h0_int : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior S := by
    rw [mem_interior_iff_mem_nhds]
    exact Filter.mem_of_superset
      ((isOpen_lt (continuous_of_convexOn_univ hφ.1) continuous_const).mem_nhds
        (by linarith : φ 0 < φ 0 + 1))
      fun x hx ↦ le_of_lt hx
  have hS_bdd : Bornology.IsBounded S := by
    by_contra hunbdd
    obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0_int)
    have hvol_S_fin : volume S < ⊤ := by
      have hle_int : ENNReal.ofReal (Real.exp (-(φ 0 + 1))) * volume S ≤
          ∫⁻ x, ENNReal.ofReal (Real.exp (-φ x)) := by
        rw [← setLIntegral_const]
        calc ∫⁻ _ in S, ENNReal.ofReal (Real.exp (-(φ 0 + 1)))
            ≤ ∫⁻ x in S, ENNReal.ofReal (Real.exp (-φ x)) :=
              setLIntegral_mono (Real.continuous_exp.comp
                (continuous_of_convexOn_univ hφ.1).neg).measurable.ennreal_ofReal fun x hx ↦
                ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg hx))
          _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (-φ x)) :=
              lintegral_mono' Measure.restrict_le_self le_rfl
      have hlt_top : (∫⁻ x, ENNReal.ofReal (Real.exp (-φ x))) < ⊤ :=
        (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).mp
          hφ.2.hasFiniteIntegral
      have hc0 : ENNReal.ofReal (Real.exp (-(φ 0 + 1))) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
      have hmul_ne : volume S * ENNReal.ofReal (Real.exp (-(φ 0 + 1))) ≠ ⊤ := by
        rw [mul_comm]
        exact (hle_int.trans_lt hlt_top).ne
      exact ENNReal.lt_top_of_mul_ne_top_left hmul_ne hc0
    have hex_seq : ∀ m : ℕ, ∃ y ∈ S, (2 * (m : ℝ) + 2) * δ ≤ ‖y‖ := by
      intro m
      rw [isBounded_iff_forall_norm_le] at hunbdd
      push Not at hunbdd
      obtain ⟨y, hyS, hy_gt⟩ := hunbdd ((2 * (m : ℝ) + 2) * δ)
      exact ⟨y, hyS, hy_gt.le⟩
    have hb_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (δ / 2)) :=
      Metric.measure_ball_pos volume 0 (half_pos hδ_pos)
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hb_pos.ne' hvol_S_fin.ne
    obtain ⟨y, hyS, hy_norm⟩ := hex_seq N
    have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le (by positivity) hy_norm
    let u : EuclideanSpace ℝ (Fin n) := ‖y‖⁻¹ • y
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
    let B : Fin N → Set (EuclideanSpace ℝ (Fin n)) :=
      fun k ↦ Metric.ball ((((k : ℝ) + 1) * δ) • u) (δ / 2)
    have hB_sub : ∀ k : Fin N, B k ⊆ S := by
      intro k z hz
      let w : EuclideanSpace ℝ (Fin n) := z - (((k : ℝ) + 1) * δ) • u
      have hw : ‖w‖ < δ / 2 := by simpa [B, Metric.mem_ball, dist_eq_norm, w] using hz
      have hkN : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.isLt
      set t := ((k : ℝ) + 1) * δ / ‖y‖
      have ht0 : 0 ≤ t := by positivity
      have ht_half : t ≤ 1 / 2 := by
        dsimp [t]
        rw [div_le_iff₀ hy_pos]
        nlinarith
      have hw_scaled : (1 - t)⁻¹ • w ∈ S := by
        refine hball_sub ?_
        rw [Metric.mem_ball, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
        have hinv_le : (1 - t)⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (by linarith) two_pos]
          linarith
        nlinarith [norm_nonneg w]
      have hcomb : z = (1 - t) • ((1 - t)⁻¹ • w) + t • y := by
        rw [smul_inv_smul₀ (by linarith)]
        have htu : t • y = (((k : ℝ) + 1) * δ) • u := by
          dsimp [t, u]
          rw [smul_smul, div_eq_mul_inv]
        rw [htu]
        dsimp [w]
        abel
      rw [hcomb]
      exact hS_conv hw_scaled hyS (by linarith) ht0 (by ring)
    have hB_disj : (↑(Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint B := by
      intro i _ j _ hij
      rw [Function.onFun, Set.disjoint_left]
      intro z hzi hzj
      rw [Metric.mem_ball, dist_eq_norm] at hzi hzj
      have hij_abs : 1 ≤ |(i : ℝ) - (j : ℝ)| := by
        have hij_val : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
        rcases lt_or_gt_of_ne hij_val with hlt | hgt
        · have hlt_r : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hlt
          rw [abs_of_neg (sub_neg.mpr hlt_r)]
          have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          linarith
        · have hgt_r : (j : ℝ) < (i : ℝ) := Nat.cast_lt.mpr hgt
          rw [abs_of_pos (sub_pos.mpr hgt_r)]
          have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
          linarith
      have hge_δ : δ ≤ ‖(((i : ℝ) + 1) * δ) • u - (((j : ℝ) + 1) * δ) • u‖ := by
        rw [← sub_smul, norm_smul, hu_norm, mul_one, Real.norm_eq_abs,
          show ((i : ℝ) + 1) * δ - ((j : ℝ) + 1) * δ = ((i : ℝ) - (j : ℝ)) * δ by ring,
          abs_mul, abs_of_pos hδ_pos]
        nlinarith
      have hlt_δ : ‖(((i : ℝ) + 1) * δ) • u - (((j : ℝ) + 1) * δ) • u‖ < δ := by
        calc ‖(((i : ℝ) + 1) * δ) • u - (((j : ℝ) + 1) * δ) • u‖
            = ‖((((i : ℝ) + 1) * δ) • u - z) + (z - (((j : ℝ) + 1) * δ) • u)‖ := by abel_nf
          _ ≤ ‖(((i : ℝ) + 1) * δ) • u - z‖ + ‖z - (((j : ℝ) + 1) * δ) • u‖ := norm_add_le _ _
          _ = ‖z - (((i : ℝ) + 1) * δ) • u‖ + ‖z - (((j : ℝ) + 1) * δ) • u‖ := by
              rw [norm_sub_rev]
          _ < δ / 2 + δ / 2 := add_lt_add hzi hzj
          _ = δ := add_halves δ
      linarith
    have hmeas_union :
        (N : ℝ≥0∞) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (δ / 2)) ≤ volume S := by
      have hvol_ball : ∀ k : Fin N, volume (B k) =
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (δ / 2)) := fun k ↦ by
        dsimp [B]
        rw [← add_zero ((((k : ℝ) + 1) * δ) • u), ← vadd_eq_add, ← Metric.vadd_ball, measure_vadd]
      calc (N : ℝ≥0∞) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (δ / 2))
          = ∑ k : Fin N, volume (B k) := by simp [hvol_ball]
        _ = volume (⋃ k ∈ (Finset.univ : Finset (Fin N)), B k) :=
            (measure_biUnion_finset hB_disj fun _ _ ↦ isOpen_ball.measurableSet).symm
        _ ≤ volume S := measure_mono (Set.iUnion₂_subset fun k _ ↦ hB_sub k)
    exact not_le_of_gt hN hmeas_union
  obtain ⟨R, hR_pos, hSR⟩ := hS_bdd.exists_pos_norm_le
  have hcpt : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R + 1)) :=
    isCompact_closedBall 0 (R + 1)
  obtain ⟨x_min, _, hmin⟩ := hcpt.exists_isMinOn ⟨0, Metric.mem_closedBall_self (by positivity)⟩
    (continuous_of_convexOn_univ hφ.1).continuousOn
  refine ⟨(R + 1)⁻¹, max (-φ 0) (1 - φ x_min), by positivity, fun x ↦ ?_⟩
  by_cases hxR : ‖x‖ ≤ R + 1
  · have hle1 : (R + 1)⁻¹ * ‖x‖ ≤ 1 := by
      rw [inv_mul_le_iff₀ (by positivity), mul_one]
      exact hxR
    have hmin_x : φ x_min ≤ φ x := hmin (by simpa using hxR)
    have hmax : 1 - φ x_min ≤ max (-φ 0) (1 - φ x_min) := le_max_right _ _
    linarith
  · push Not at hxR
    have hx_pos : 0 < ‖x‖ := lt_trans (by positivity) hxR
    set lam := (R + 1) / ‖x‖
    have hlam_pos : 0 < lam := by positivity
    have hlam_lt : lam < 1 := (div_lt_one hx_pos).mpr hxR
    have hnotS : lam • x ∉ S := by
      intro hmem
      have hle := hSR (lam • x) hmem
      rw [norm_smul, Real.norm_of_nonneg hlam_pos.le, div_mul_cancel₀ _ hx_pos.ne'] at hle
      linarith
    have hgt : φ 0 + 1 < φ (lam • x) := by
      change ¬ φ (lam • x) ≤ φ 0 + 1 at hnotS
      linarith
    have hconv := hφ.1.2 (x := 0) trivial (y := x) trivial
      (sub_nonneg.mpr hlam_lt.le) hlam_pos.le (sub_add_cancel 1 lam)
    simp only [smul_zero, zero_add] at hconv
    have hineq : φ 0 + 1 < (1 - lam) * φ 0 + lam * φ x := lt_of_lt_of_le hgt hconv
    have hsub : 1 < lam * (φ x - φ 0) := by linarith
    have hdiv : lam⁻¹ < φ x - φ 0 := by
      rw [inv_lt_iff_one_lt_mul₀ hlam_pos]
      linarith
    have hlam_inv : lam⁻¹ = (R + 1)⁻¹ * ‖x‖ := by
      dsimp [lam]
      rw [inv_div, div_eq_inv_mul]
    have hmax : -φ 0 ≤ max (-φ 0) (1 - φ x_min) := le_max_left _ _
    linarith

/-- The Legendre transform $\varphi^* : \mathbb{R}^n \to \overline{\mathbb{R}}$:
$$\varphi^*(y) = \sup_{x \in \mathbb{R}^n} \{\langle x, y \rangle - \varphi(x)\}.$$ -/
def legendreTransform {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    EuclideanSpace ℝ (Fin n) → EReal :=
  TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) (fun x ↦ (φ x : EReal))

/-- Definitional unfolding of `legendreTransform`. -/
theorem legendreTransform_def {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    legendreTransform φ =
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) (fun x ↦ (φ x : EReal)) := by
  rfl

/-- Pointwise supremum formula for `legendreTransform`. -/
theorem legendreTransform_apply {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    legendreTransform φ y = ⨆ x : EuclideanSpace ℝ (Fin n), ((⟪x, y⟫ - φ x : ℝ) : EReal) := by
  unfold legendreTransform
  rw [TauCeti.fenchelConjugate_apply]
  refine iSup_congr fun x ↦ ?_
  rw [innerₗ_apply_apply, EReal.coe_sub]

/-- `legendreTransform φ y` is never `⊥` since $\mathrm{dom}(\varphi) = \mathbb{R}^n$. -/
theorem legendreTransform_ne_bot {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    legendreTransform φ y ≠ ⊥ := by
  unfold legendreTransform
  exact TauCeti.fenchelConjugate_ne_bot (innerₗ (EuclideanSpace ℝ (Fin n)))
    (EReal.coe_ne_top (φ 0)) y

/-- Lower semi-continuity of `legendreTransform φ`. -/
theorem lowerSemicontinuous_legendreTransform {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    LowerSemicontinuous (legendreTransform φ) :=
  TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ _

/-- Fenchel--Young inequality: $\langle x, y \rangle \le \varphi(x) + \varphi^*(y)$ for all
$x, y \in \mathbb{R}^n$. -/
theorem inner_le_add_legendreTransform {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    (⟪x, y⟫ : EReal) ≤ (φ x : EReal) + legendreTransform φ y := by
  unfold legendreTransform
  simpa using TauCeti.le_add_fenchelConjugate (B := innerₗ (EuclideanSpace ℝ (Fin n)))
    (f := fun z ↦ (φ z : EReal)) (EReal.coe_ne_bot (φ x)) (legendreTransform_ne_bot φ y)

/-- Fenchel--Young equality at differentiability points (`L237`): if $\varphi$ is convex on
$\mathbb{R}^n$ and differentiable at $x$, then
$\varphi^*(\nabla \varphi(x)) = \langle x, \nabla \varphi(x) \rangle - \varphi(x)$ (and in
particular $\varphi^*(\nabla \varphi(x)) < \top$). -/
theorem legendreTransform_gradient_eq {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) {x : EuclideanSpace ℝ (Fin n)}
    (hd : DifferentiableAt ℝ φ x) :
    legendreTransform φ (gradient φ x) = ((⟪x, gradient φ x⟫ - φ x : ℝ) : EReal) := by
  have hepi : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | ((φ p.1 : EReal)) ≤ p.2} := by
    rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff] at hx₁ hx₂ ⊢
    calc φ (a • x₁ + b • x₂) ≤ a * φ x₁ + b * φ x₂ := hφ.2 trivial trivial ha hb hab
      _ ≤ a * r₁ + b * r₂ := add_le_add (mul_le_mul_of_nonneg_left hx₁ ha)
          (mul_le_mul_of_nonneg_left hx₂ hb)
  have hmem : gradient φ x ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
      (fun z ↦ (φ z : EReal)) x := by
    simpa using TauCeti.gradient_toReal_mem_subdifferential (f := fun z ↦ (φ z : EReal)) hepi
      (fun z ↦ EReal.coe_ne_bot (φ z)) (EReal.coe_ne_top (φ x)) hd
  unfold legendreTransform
  rw [TauCeti.fenchelConjugate_eq_of_mem_subdifferential
    (innerₗ (EuclideanSpace ℝ (Fin n))) hmem, innerₗ_apply_apply, EReal.coe_sub]

/-- Real-valued Fenchel--Young gradient identity $\varphi^*(\nabla \varphi(x)) + \varphi(x) =
\langle x, \nabla \varphi(x) \rangle$ (`L237`). -/
theorem legendreTransform_gradient_add_self {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) {x : EuclideanSpace ℝ (Fin n)}
    (hd : DifferentiableAt ℝ φ x) :
    (legendreTransform φ (gradient φ x)).toReal + φ x = ⟪x, gradient φ x⟫ := by
  rw [legendreTransform_gradient_eq hφ hd, EReal.toReal_coe, sub_add_cancel]

/-- Fenchel--Moreau biconjugation $\varphi^{**} = \varphi$ for every finite-valued convex function
on $\mathbb{R}^n$ (`L239`). -/
theorem biconjugate_legendreTransform {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ConvexOn ℝ Set.univ φ) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) (legendreTransform φ) =
      fun x ↦ (φ x : EReal) := by
  have hepi : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | ((φ p.1 : EReal)) ≤ p.2} := by
    rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff] at hx₁ hx₂ ⊢
    calc φ (a • x₁ + b • x₂) ≤ a * φ x₁ + b * φ x₂ := hφ.2 trivial trivial ha hb hab
      _ ≤ a * r₁ + b * r₂ := add_le_add (mul_le_mul_of_nonneg_left hx₁ ha)
          (mul_le_mul_of_nonneg_left hx₂ hb)
  have hlsc : LowerSemicontinuous (fun x ↦ (φ x : EReal)) := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro a
    induction a with
    | bot =>
      have : (fun x : EuclideanSpace ℝ (Fin n) ↦ (φ x : EReal)) ⁻¹' Ioi ⊥ = Set.univ :=
        eq_univ_of_forall fun x ↦ EReal.bot_lt_coe (φ x)
      rw [this]
      exact isOpen_univ
    | coe r =>
      have : (fun x : EuclideanSpace ℝ (Fin n) ↦ (φ x : EReal)) ⁻¹' Ioi (r : EReal) =
          {x | r < φ x} := by
        ext x; simp [EReal.coe_lt_coe_iff]
      rw [this]
      exact isOpen_lt continuous_const (continuous_of_convexOn_univ hφ)
    | top =>
      have : (fun x : EuclideanSpace ℝ (Fin n) ↦ (φ x : EReal)) ⁻¹' Ioi ⊤ = ∅ := by
        ext x; simp
      rw [this]
      exact isOpen_empty
  exact TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hepi hlsc
    (fun x ↦ EReal.coe_ne_bot (φ x))

/-- Dual log-concave function $f^\circ(y) = e^{-\varphi^*(y)}$ (`L127`): equals $0$ where
$\varphi^*(y) = +\infty$ and $\exp(-\varphi^*(y))$ where $\varphi^*(y) < +\infty$. -/
def polarLogConcave {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if legendreTransform φ y = ⊤ then 0 else Real.exp (-(legendreTransform φ y).toReal)

/-- Definitional unfolding of `polarLogConcave`. -/
theorem polarLogConcave_def {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    polarLogConcave φ y =
      if legendreTransform φ y = ⊤ then 0 else Real.exp (-(legendreTransform φ y).toReal) := by
  rfl

/-- Nonnegativity of the dual function $f^\circ = e^{-\varphi^*}$. -/
theorem polarLogConcave_nonneg {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ polarLogConcave φ y := by
  rw [polarLogConcave_def]
  split_ifs
  · exact le_rfl
  · exact (Real.exp_pos _).le

/-- Characterization of $K_t(f^\circ)$ for $t > 0$: $y \in K_t(f^\circ)$ iff
$\varphi^*(y) \le -\log t$. -/
theorem mem_upperLevelSet_polarLogConcave_iff {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    {t : ℝ} (ht : 0 < t) {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ upperLevelSet (polarLogConcave φ) t ↔ legendreTransform φ y ≤ (-Real.log t : ℝ) := by
  rw [mem_upperLevelSet_iff, polarLogConcave_def]
  by_cases htop : legendreTransform φ y = ⊤
  · simp [htop, not_le.mpr ht]
  · simp only [htop, ↓reduceIte]
    have hbot := legendreTransform_ne_bot φ y
    lift legendreTransform φ y to ℝ using ⟨htop, hbot⟩ with r hr
    rw [EReal.toReal_coe, EReal.coe_le_coe_iff, ← Real.log_le_log_iff ht (Real.exp_pos _),
      Real.log_exp]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- At level $t = 0$, $K_0(f^\circ) = \mathbb{R}^n$. -/
@[simp]
theorem upperLevelSet_polarLogConcave_zero {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    upperLevelSet (polarLogConcave φ) 0 = Set.univ :=
  eq_univ_of_forall fun y ↦ polarLogConcave_nonneg φ y

/-- For every convex $\varphi : \mathbb{R}^n \to \mathbb{R}$ and $t > 0$, $K_t(f^\circ)$ is closed,
convex, and compact (`volume < ⊤`). -/
theorem isCompact_and_convex_upperLevelSet_polarLogConcave {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ConvexOn ℝ Set.univ φ) {t : ℝ} (ht : 0 < t) :
    IsCompact (upperLevelSet (polarLogConcave φ) t) ∧
      Convex ℝ (upperLevelSet (polarLogConcave φ) t) := by
  have hset : upperLevelSet (polarLogConcave φ) t =
      {y : EuclideanSpace ℝ (Fin n) | legendreTransform φ y ≤ (-Real.log t : ℝ)} :=
    Set.ext fun y ↦ mem_upperLevelSet_polarLogConcave_iff φ ht
  rw [hset]
  have hclosed : IsClosed {y | legendreTransform φ y ≤ (-Real.log t : ℝ)} :=
    (lowerSemicontinuous_legendreTransform φ).isClosed_preimage (-Real.log t)
  have hconv : Convex ℝ {y | legendreTransform φ y ≤ (-Real.log t : ℝ)} := by
    have hepi := TauCeti.convex_epigraph_fenchelConjugate
      (B := innerₗ (EuclideanSpace ℝ (Fin n))) (fun x ↦ (φ x : EReal))
    intro y₁ hy₁ y₂ hy₂ a b ha hb hab
    have hp := hepi (x := (y₁, -Real.log t)) hy₁ (y := (y₂, -Real.log t)) hy₂ ha hb hab
    change legendreTransform φ (a • y₁ + b • y₂) ≤
      ((a * -Real.log t + b * -Real.log t : ℝ) : EReal) at hp
    rwa [← add_mul, hab, one_mul] at hp
  have hcpt_ball : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_closedBall 0 1
  obtain ⟨x_max, _, hmax⟩ := hcpt_ball.exists_isMaxOn ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    (continuous_of_convexOn_univ hφ).continuousOn
  have hbdd : IsBounded {y | legendreTransform φ y ≤ (-Real.log t : ℝ)} := by
    refine isBounded_iff_forall_norm_le.mpr ⟨max 1 (φ x_max - Real.log t), fun y hy ↦ ?_⟩
    by_cases hy0 : y = 0
    · simp [hy0]
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      let u : EuclideanSpace ℝ (Fin n) := ‖y‖⁻¹ • y
      have hu_ball : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
      have hle_phi : φ u ≤ φ x_max := hmax hu_ball
      have hfy := inner_le_add_legendreTransform φ u y
      have hinner : ⟪u, y⟫ = ‖y‖ := by
        dsimp [u]
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hy_pos.ne']
      rw [hinner] at hfy
      have hle_sum : (‖y‖ : EReal) ≤ (φ x_max : EReal) + (-Real.log t : ℝ) :=
        hfy.trans (add_le_add (EReal.coe_le_coe_iff.mpr hle_phi) hy)
      rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hle_sum
      exact le_trans (by linarith) (le_max_right 1 _)
  exact ⟨Metric.isCompact_of_isClosed_isBounded hclosed hbdd, hconv⟩

/-- Asplund sum $(\alpha \cdot f \oplus \beta \cdot g)(x) =
\exp(-(\alpha \varphi^* + \beta \psi^*)^*(x))$ for $\alpha, \beta > 0$ (`L283`). -/
def asplundSum {n : ℕ} (α β : ℝ) (φ ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let h : EuclideanSpace ℝ (Fin n) → EReal := fun y ↦
    (α : EReal) * legendreTransform φ y + (β : EReal) * legendreTransform ψ y
  let hstar := TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) h x
  if hstar = ⊤ ∨ hstar = ⊥ then 0 else Real.exp (-hstar.toReal)

/-- Surface area measure $\mu_f = (\nabla \varphi)_\# (f(x) \, \mathrm{d}x)$ of $f = e^{-\varphi}$
(`L308`). -/
def surfaceAreaMeasure {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  (volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x)))).map (gradient φ)

/-- Definitional unfolding of `surfaceAreaMeasure`. -/
theorem surfaceAreaMeasure_def {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    surfaceAreaMeasure φ =
      (volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-φ x)))).map (gradient φ) := by
  rfl

/-- Measurability of `gradient φ` for any function $\varphi : \mathbb{R}^n \to \mathbb{R}$. -/
theorem measurable_gradient {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    Measurable (gradient φ) := by
  have hfderiv : Measurable (fderiv ℝ φ) := measurable_fderiv ℝ φ
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.measurable.comp
    hfderiv

/-- Explicit formula $\mu_f(A) = \int_{\{\nabla \varphi(x) \in A\}} e^{-\varphi(x)} \, \mathrm{d}x$
for every Borel set $A \subseteq \mathbb{R}^n$ (`L308`). -/
theorem surfaceAreaMeasure_apply {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : IsLogConcavePotential φ) {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) :
    surfaceAreaMeasure φ A =
      ENNReal.ofReal (∫ x in {x | gradient φ x ∈ A}, Real.exp (-φ x)) := by
  have hgrad_meas : Measurable (gradient φ) := measurable_gradient φ
  rw [surfaceAreaMeasure_def, Measure.map_apply hgrad_meas hA,
    withDensity_apply _ (hgrad_meas hA),
    ofReal_integral_eq_lintegral_ofReal hφ.2.integrableOn
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  rfl

/-- `surfaceAreaMeasure φ` is a finite Borel measure with total mass $J(e^{-\varphi})$. -/
theorem isFiniteMeasure_surfaceAreaMeasure {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : IsLogConcavePotential φ) :
    IsFiniteMeasure (surfaceAreaMeasure φ) ∧
      (surfaceAreaMeasure φ Set.univ).toReal = totalMass (fun x ↦ Real.exp (-φ x)) := by
  have h := surfaceAreaMeasure_apply hφ MeasurableSet.univ
  simp only [Set.mem_univ, Set.ofPred_true, Measure.restrict_univ] at h
  refine ⟨⟨by rw [h]; exact ENNReal.ofReal_lt_top⟩, ?_⟩
  rw [h, totalMass_def, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]

/-- Change-of-variables formula $\int_{\mathbb{R}^n} g(x) \, \mathrm{d}\mu_f(x) =
\int_{\mathbb{R}^n} g(\nabla \varphi(y)) e^{-\varphi(y)} \, \mathrm{d}y$ for
`surfaceAreaMeasure`. -/
theorem integral_surfaceAreaMeasure_eq {n : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : IsLogConcavePotential φ)
    {g : EuclideanSpace ℝ (Fin n) → E} (hg : AEStronglyMeasurable g (surfaceAreaMeasure φ)) :
    ∫ x, g x ∂(surfaceAreaMeasure φ) =
      ∫ y, Real.exp (-φ y) • g (gradient φ y) := by
  have hgrad_meas : Measurable (gradient φ) := measurable_gradient φ
  have hw_meas : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (Real.exp (-φ y))) :=
    (Real.continuous_exp.comp (continuous_of_convexOn_univ hφ.1).neg).measurable.ennreal_ofReal
  rw [surfaceAreaMeasure_def, integral_map hgrad_meas.aemeasurable hg,
    integral_withDensity_eq_integral_toReal_smul hw_meas
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- First variation $\delta J(f, g) = \int_{\mathbb{R}^n} \psi^*(x) \, \mathrm{d}\mu_f(x)$. -/
def firstVariation {n : ℕ} (φ ψ : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  ∫ x, (legendreTransform ψ x).toReal ∂(surfaceAreaMeasure φ)

/-- Definitional unfolding of `firstVariation`. -/
theorem firstVariation_def {n : ℕ} (φ ψ : EuclideanSpace ℝ (Fin n) → ℝ) :
    firstVariation φ ψ = ∫ x, (legendreTransform ψ x).toReal ∂(surfaceAreaMeasure φ) := by
  rfl

end Papers.arxiv_2310_12413

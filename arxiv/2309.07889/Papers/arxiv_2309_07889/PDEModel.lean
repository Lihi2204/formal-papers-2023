module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik Blom, Stefan Engblom, "Morphological
   stability for in silico models of avascular tumors", arXiv:2309.07889,
   https://arxiv.org/abs/2309.07889, DOI: https://doi.org/10.1007/s11538-024-01297-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.IncompressibleFluid
public import PaperLib.Analysis.PDE.PolarHarmonic
public import PaperLib.Geometry.Euclidean.PlanarCurve
public import TauCeti.Analysis.BoundedVariation.Perimeter

import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.BoundedVariation.Isoperimetric
import TauCeti.Analysis.Calculus.Gradient

/-!
# Mean-Field PDE Model, Nondimensionalization, Roundness, and Signed Curvature

Formalization of the mean-field avascular tumor PDE model from Erik Blom and Stefan Engblom,
*Morphological stability for in silico models of avascular tumors* (`arXiv:2309.07889`,
`main.tex`), covering:

- The model parameter bundle `TumorParams` and positivity/threshold constraints
  `TumorParams.IsPositive`;
- The piecewise cellular growth/death source `tumorSource`, Darcy's velocity law `darcyVelocity`,
  incompressible continuity `IsContinuityWithVelocity`, tumor pressure PDE `IsPressurePDEOn`,
  harmonic external pressure PDE `IsOuterPressurePDEOn`, stationary oxygen PDE `IsOxygenPDEOn`,
  and Young--Laplace / normal-velocity interface boundary conditions `IsInterfaceBC`;
- Exact nondimensionalization equivalences (`nondimParams`, `nondimPressure`, `nondimOxygen`,
  `nondimDensity`) preserving all PDE and interface boundary predicates under length scaling by `R`
  and characteristic units `eq:characteristic_units`;
- Isoperimetric roundness `roundness` on `EuclideanSpace ℝ (Fin 2)` (`0 ≤ roundness S ≤ 1`,
  attaining `1` on open and closed balls);
- Coordinate, scaling, and circle properties of canonical planar signed curvature
  `EuclideanGeometry.planarSignedCurvature` (`planarSignedCurvature_eq_coord`,
  `planarSignedCurvature_const_smul`, `planarSignedCurvature_polar_circle`);
- Concrete non-degenerate parameter and quadratic ball solution instantiations
  (`standardTableParams`, `scaledExampleParams`, `quadraticBallPressure`).

## Main declarations

- `Papers.«arxiv-2309.07889».TumorParams`, `Papers.«arxiv-2309.07889».TumorParams.IsPositive`: tumor
  PDE parameters and positivity/ordering predicate.
- `Papers.«arxiv-2309.07889».tumorSource`, `Papers.«arxiv-2309.07889».darcyVelocity`,
  `Papers.«arxiv-2309.07889».IsContinuityWithVelocity`,
  `Papers.«arxiv-2309.07889».IsPressurePDEOn`, `Papers.«arxiv-2309.07889».IsOuterPressurePDEOn`,
  `Papers.«arxiv-2309.07889».IsOxygenPDEOn`, `Papers.«arxiv-2309.07889».IsInterfaceBC`: continuous
  planar PDE and interface boundary predicates.
- `Papers.«arxiv-2309.07889».isPressurePDEOn_iff_isContinuityWithVelocity_darcyVelocity`:
  equivalence between Darcy continuity and the elliptic pressure equation on open domains.
- `Papers.«arxiv-2309.07889».nondimParams`, `Papers.«arxiv-2309.07889».nondimPressure`,
  `Papers.«arxiv-2309.07889».nondimOxygen`, `Papers.«arxiv-2309.07889».nondimDensity`:
  characteristic-unit rescalings.
- `Papers.«arxiv-2309.07889».nondimParams_isPositive`,
  `Papers.«arxiv-2309.07889».nondimParams_nondim`,
  `Papers.«arxiv-2309.07889».isPressurePDEOn_iff_nondim`,
  `Papers.«arxiv-2309.07889».isOuterPressurePDEOn_iff_nondim`,
  `Papers.«arxiv-2309.07889».isOxygenPDEOn_iff_nondim`,
  `Papers.«arxiv-2309.07889».isInterfaceBC_iff_nondim`: exact nondimensionalization equivalences.
- `Papers.«arxiv-2309.07889».roundness`, `Papers.«arxiv-2309.07889».roundness_nonneg`,
  `Papers.«arxiv-2309.07889».roundness_le_one`, `Papers.«arxiv-2309.07889».roundness_ball_eq_one`,
  `Papers.«arxiv-2309.07889».roundness_closedBall_eq_one`: 2D isoperimetric roundness metric.
- `Papers.«arxiv-2309.07889».planarSignedCurvature_eq_coord`,
  `Papers.«arxiv-2309.07889».planarSignedCurvature_const_smul`,
  `Papers.«arxiv-2309.07889».planarSignedCurvature_polar_circle`: signed curvature of planar
  curves via `EuclideanGeometry.planarSignedCurvature`.
- `Papers.«arxiv-2309.07889».standardTableParams`, `Papers.«arxiv-2309.07889».scaledExampleParams`,
  `Papers.«arxiv-2309.07889».quadraticBallPressure`,
  `Papers.«arxiv-2309.07889».isPressurePDEOn_quadraticBallPressure`: non-degenerate parameter
  and PDE solution witnesses.

## Source correspondence

- `main.tex`:
  - `eq:PDE_conservation_law`: `Papers.«arxiv-2309.07889».IsContinuityWithVelocity`.
  - `eq:PDE_darcys`: `Papers.«arxiv-2309.07889».darcyVelocity`.
  - `eq:PDE_pressure_law`: `Papers.«arxiv-2309.07889».IsPressurePDEOn`,
    `Papers.«arxiv-2309.07889».isPressurePDEOn_iff_isContinuityWithVelocity_darcyVelocity`.
  - `eq:PDE_source_term`: `Papers.«arxiv-2309.07889».tumorSource`.
  - `eq:PDE_compatability_condition`, `eq:BC_dirichlet_general`, `eq:BC_compatability`:
    `Papers.«arxiv-2309.07889».IsInterfaceBC`.
  - `eq:outer_pressure_finite`: `Papers.«arxiv-2309.07889».IsOuterPressurePDEOn`.
  - `eq:PDE_oxygen_law`: `Papers.«arxiv-2309.07889».IsOxygenPDEOn`.
  - `eq:characteristic_units`: `Papers.«arxiv-2309.07889».nondimParams`,
    `Papers.«arxiv-2309.07889».nondimPressure`, `Papers.«arxiv-2309.07889».nondimOxygen`,
    `Papers.«arxiv-2309.07889».nondimDensity`, and the `*_iff_nondim` theorems (with cell
    area-density scale `ρ_c = R⁻²` matching the `[l⁻²]` units of `c_out` and `λ` in
    `tab:model_parameters`).
  - `tab:PDE_parameters_numerical`: `Papers.«arxiv-2309.07889».standardTableParams`.
  - `eq:roundness`: `Papers.«arxiv-2309.07889».roundness`,
    `Papers.«arxiv-2309.07889».roundness_le_one`,
    `Papers.«arxiv-2309.07889».roundness_ball_eq_one`.
  - `eq:apx_curvature`: `EuclideanGeometry.planarSignedCurvature`,
    `Papers.«arxiv-2309.07889».planarSignedCurvature_eq_coord`,
    `Papers.«arxiv-2309.07889».planarSignedCurvature_polar_circle`.

## Formalization notes

See `README.md#formalization-notes` for statement-level notes across the formalization.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2309_07889

open EuclideanGeometry InnerProductSpace Laplacian MeasureTheory Metric Module Set
open scoped ContDiff ENNReal Gradient RealInnerProductSpace

/-! ### 1. Model Parameters and Positivity Constraints -/

section Parameters

/-- Physical and phenomenological parameters for the mean-field avascular tumor PDE model. -/
@[ext]
structure TumorParams where
  /-- Tumor tissue Darcy coefficient `D` (`[f⁻¹ l³ t⁻¹]`). -/
  d : ℝ
  /-- External tissue Darcy coefficient `D_ext` (`[f⁻¹ l³ t⁻¹]` or ratio `D_ext / D`). -/
  dExt : ℝ
  /-- Ratio `λ` of oxygen consumption rate per cell density to oxygen diffusion rate (`[l⁻²]`). -/
  lam : ℝ
  /-- Ambient oxygen concentration `c_out` at the outer boundary `∂Ω_ext` (`[l⁻²]`). -/
  cOut : ℝ
  /-- Cell proliferation rate `μ_prol` (`[t⁻¹]`). -/
  muProl : ℝ
  /-- Cell death rate `μ_death` (`[t⁻¹]`). -/
  muDeath : ℝ
  /-- Oxygen concentration threshold `κ_prol` required for cell proliferation (`[l⁻²]`). -/
  kappaProl : ℝ
  /-- Oxygen concentration threshold `κ_death` required for cell survival (`[l⁻²]`). -/
  kappaDeath : ℝ
  /-- Surface tension coefficient `σ` at the tumor boundary (`[f]`). -/
  sigma : ℝ

/-- Positivity and threshold ordering constraints on `TumorParams`. -/
def TumorParams.IsPositive (par : TumorParams) : Prop :=
  0 < par.d ∧ 0 < par.dExt ∧ 0 < par.lam ∧ 0 < par.cOut ∧ 0 < par.muProl ∧
    0 ≤ par.muDeath ∧ 0 ≤ par.kappaDeath ∧ par.kappaDeath ≤ par.kappaProl ∧
    par.kappaProl ≤ par.cOut ∧ 0 ≤ par.sigma

@[simp, grind =]
theorem TumorParams.isPositive_iff (par : TumorParams) :
    par.IsPositive ↔
      0 < par.d ∧ 0 < par.dExt ∧ 0 < par.lam ∧ 0 < par.cOut ∧ 0 < par.muProl ∧
        0 ≤ par.muDeath ∧ 0 ≤ par.kappaDeath ∧ par.kappaDeath ≤ par.kappaProl ∧
        par.kappaProl ≤ par.cOut ∧ 0 ≤ par.sigma :=
  Iff.rfl

namespace TumorParams.IsPositive

/-- Strict positivity of the tumor Darcy coefficient `par.d`. -/
theorem d_pos {par : TumorParams} (hpar : par.IsPositive) : 0 < par.d := hpar.1

/-- Nonzero tumor Darcy coefficient `par.d`. -/
theorem d_ne_zero {par : TumorParams} (hpar : par.IsPositive) : par.d ≠ 0 := hpar.1.ne'

/-- Strict positivity of the external Darcy coefficient `par.dExt`. -/
theorem dExt_pos {par : TumorParams} (hpar : par.IsPositive) : 0 < par.dExt := hpar.2.1

/-- Strict positivity of the oxygen consumption ratio `par.lam`. -/
theorem lam_pos {par : TumorParams} (hpar : par.IsPositive) : 0 < par.lam := hpar.2.2.1

/-- Strict positivity of the boundary oxygen level `par.cOut`. -/
theorem cOut_pos {par : TumorParams} (hpar : par.IsPositive) : 0 < par.cOut := hpar.2.2.2.1

/-- Nonzero boundary oxygen level `par.cOut`. -/
theorem cOut_ne_zero {par : TumorParams} (hpar : par.IsPositive) : par.cOut ≠ 0 := hpar.2.2.2.1.ne'

/-- Strict positivity of the proliferation rate `par.muProl`. -/
theorem muProl_pos {par : TumorParams} (hpar : par.IsPositive) : 0 < par.muProl := hpar.2.2.2.2.1

/-- Nonzero proliferation rate `par.muProl`. -/
theorem muProl_ne_zero {par : TumorParams} (hpar : par.IsPositive) : par.muProl ≠ 0 :=
  hpar.2.2.2.2.1.ne'

/-- Nonnegativity of the death rate `par.muDeath`. -/
theorem muDeath_nonneg {par : TumorParams} (hpar : par.IsPositive) : 0 ≤ par.muDeath :=
  hpar.2.2.2.2.2.1

/-- Nonnegativity of the death oxygen threshold `par.kappaDeath`. -/
theorem kappaDeath_nonneg {par : TumorParams} (hpar : par.IsPositive) : 0 ≤ par.kappaDeath :=
  hpar.2.2.2.2.2.2.1

/-- Ordering `par.kappaDeath ≤ par.kappaProl` between death and proliferation thresholds. -/
theorem kappaDeath_le_kappaProl {par : TumorParams} (hpar : par.IsPositive) :
    par.kappaDeath ≤ par.kappaProl := hpar.2.2.2.2.2.2.2.1

/-- Ordering `par.kappaProl ≤ par.cOut` relative to the ambient oxygen level. -/
theorem kappaProl_le_cOut {par : TumorParams} (hpar : par.IsPositive) :
    par.kappaProl ≤ par.cOut := hpar.2.2.2.2.2.2.2.2.1

/-- Nonnegativity of the surface tension coefficient `par.sigma`. -/
theorem sigma_nonneg {par : TumorParams} (hpar : par.IsPositive) : 0 ≤ par.sigma :=
  hpar.2.2.2.2.2.2.2.2.2

end TumorParams.IsPositive

end Parameters

/-! ### 2. Continuous PDE and Interface Boundary Predicates -/

section PDEModel

/-- Piecewise cellular growth/death source term `Γ` (`eq:PDE_source_term`). -/
def tumorSource (par : TumorParams) (c ρ : ℝ) : ℝ :=
  if par.kappaProl ≤ c then par.muProl * ρ
  else if par.kappaDeath ≤ c then 0
  else -par.muDeath * ρ

theorem tumorSource_def (par : TumorParams) (c ρ : ℝ) :
    tumorSource par c ρ =
      if par.kappaProl ≤ c then par.muProl * ρ
      else if par.kappaDeath ≤ c then 0
      else -par.muDeath * ρ :=
  rfl

@[simp, grind =]
theorem tumorSource_of_kappaProl_le (par : TumorParams) {c : ℝ} (hc : par.kappaProl ≤ c)
    (ρ : ℝ) : tumorSource par c ρ = par.muProl * ρ := by
  simp only [tumorSource_def, hc, ↓reduceIte]

@[simp, grind =]
theorem tumorSource_of_kappaDeath_le_lt (par : TumorParams) {c : ℝ} (hc₁ : par.kappaDeath ≤ c)
    (hc₂ : c < par.kappaProl) (ρ : ℝ) : tumorSource par c ρ = 0 := by
  simp only [tumorSource_def, not_le.mpr hc₂, ↓reduceIte, hc₁]

@[simp, grind =]
theorem tumorSource_of_lt_kappaDeath (par : TumorParams) (hκ : par.kappaDeath ≤ par.kappaProl)
    {c : ℝ} (hc : c < par.kappaDeath) (ρ : ℝ) : tumorSource par c ρ = -par.muDeath * ρ := by
  simp only [tumorSource_def, not_le.mpr (hc.trans_le hκ), ↓reduceIte, not_le.mpr hc]

@[simp]
theorem tumorSource_zero_density (par : TumorParams) (c : ℝ) : tumorSource par c 0 = 0 := by
  rw [tumorSource_def]
  split_ifs <;> ring

/-- Scaling of `tumorSource` with respect to cell density `ρ`. -/
theorem tumorSource_mul_density (par : TumorParams) (c a ρ : ℝ) :
    tumorSource par c (a * ρ) = a * tumorSource par c ρ := by
  rw [tumorSource_def, tumorSource_def]
  split_ifs <;> ring

/-- Darcy velocity field `v = -D ∇p` (`eq:PDE_darcys`). -/
def darcyVelocity (d : ℝ) (p : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  -(d • ∇ p x)

@[simp, grind =]
theorem darcyVelocity_apply (d : ℝ) (p : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    darcyVelocity d p x = -(d • ∇ p x) :=
  rfl

/-- Vanishing of `darcyVelocity` when the Darcy permeability coefficient is zero. -/
theorem darcyVelocity_zero_coeff (p : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : darcyVelocity 0 p x = 0 := by
  simp

private lemma trace_fderiv_gradient_eq_laplacian (p : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
        (fderiv ℝ (∇ p) x : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      Δ p x := by
  set b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 2))
  let e : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.toContinuousLinearEquiv
  have hgrad : ∇ p = e ∘ fderiv ℝ p := by
    ext1 y
    rfl
  have hD : fderiv ℝ (∇ p) x = (e : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) →L[ℝ]
      EuclideanSpace ℝ (Fin 2)).comp (fderiv ℝ (fderiv ℝ p) x) := by
    rw [hgrad, e.comp_fderiv]
  rw [LinearMap.trace_eq_sum_inner _ b,
    congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis p b) x, hD]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedFDeriv_two_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    real_inner_comm]
  simp [e]

/-- Pointwise divergence of Darcy's velocity field equals `-d * Δ p x`. -/
theorem pointwiseDiv_darcyVelocity (d : ℝ) (p : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.PDE.pointwiseDiv (darcyVelocity d p) x = -d * Δ p x := by
  have hfn : darcyVelocity d p = (-d) • ∇ p := by
    ext1 y
    simp
  rw [TauCeti.PDE.pointwiseDiv_apply, hfn, fderiv_const_smul_field]
  simp [trace_fderiv_gradient_eq_laplacian]

/-- Spatial incompressible mass conservation `ρ · div v = Γ` (`eq:PDE_conservation_law` when the
material derivative `Dρ/Dt = 0`). -/
def IsContinuityWithVelocity (par : TumorParams) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (c ρ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  DifferentiableOn ℝ v Ω ∧
    ∀ x ∈ Ω, ρ x * TauCeti.PDE.pointwiseDiv v x = tumorSource par (c x) (ρ x)

@[simp, grind =]
theorem isContinuityWithVelocity_iff (par : TumorParams) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (c ρ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    IsContinuityWithVelocity par Ω c ρ v ↔
      DifferentiableOn ℝ v Ω ∧
        ∀ x ∈ Ω, ρ x * TauCeti.PDE.pointwiseDiv v x = tumorSource par (c x) (ρ x) :=
  Iff.rfl

/-- Elliptic tumor pressure PDE `-ρ Δ p = Γ / D` on `Ω` (`eq:PDE_pressure_law`). -/
def IsPressurePDEOn (par : TumorParams) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (p c ρ : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ContDiffOn ℝ 2 p Ω ∧ ∀ x ∈ Ω, -ρ x * Δ p x = tumorSource par (c x) (ρ x) / par.d

@[simp, grind =]
theorem isPressurePDEOn_iff (par : TumorParams) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (p c ρ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsPressurePDEOn par Ω p c ρ ↔
      ContDiffOn ℝ 2 p Ω ∧ ∀ x ∈ Ω, -ρ x * Δ p x = tumorSource par (c x) (ρ x) / par.d :=
  Iff.rfl

/-- Equivalence between `IsPressurePDEOn` and `IsContinuityWithVelocity` with `darcyVelocity` for
`C^2` pressures on open domains. -/
theorem isPressurePDEOn_iff_isContinuityWithVelocity_darcyVelocity
    {par : TumorParams} (hpar : par.IsPositive)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω)
    {p c ρ : EuclideanSpace ℝ (Fin 2) → ℝ} (hp : ContDiffOn ℝ 2 p Ω) :
    IsPressurePDEOn par Ω p c ρ ↔
      IsContinuityWithVelocity par Ω c ρ (darcyVelocity par.d p) := by
  have hdv : DifferentiableOn ℝ (darcyVelocity par.d p) Ω := by
    have hgrad_cd : ContDiffOn ℝ 1 (∇ p) Ω := by
      have hfd : ContDiffOn ℝ 1 (fderiv ℝ p) Ω := hp.fderiv_of_isOpen hΩ (by norm_num)
      have hcomp : (∇ p) = (toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm ∘ (fderiv ℝ p) := by
        ext1 y
        rfl
      rw [hcomp]
      exact (toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.contDiff.contDiffOn.comp hfd
        (Set.mapsTo_univ _ _)
    have hdv_fn : darcyVelocity par.d p = fun y ↦ -(par.d • ∇ p y) := rfl
    rw [hdv_fn]
    exact (hgrad_cd.differentiableOn one_ne_zero).const_smul par.d |>.neg
  rw [isPressurePDEOn_iff, isContinuityWithVelocity_iff]
  refine ⟨fun h ↦ ⟨hdv, fun x hx ↦ ?_⟩, fun h ↦ ⟨hp, fun x hx ↦ ?_⟩⟩
  · have hpx := h.2 x hx
    rw [pointwiseDiv_darcyVelocity]
    calc
      ρ x * (-par.d * Δ p x) = par.d * (-ρ x * Δ p x) := by ring
      _ = par.d * (tumorSource par (c x) (ρ x) / par.d) := by rw [hpx]
      _ = tumorSource par (c x) (ρ x) := mul_div_cancel₀ _ hpar.d_ne_zero
  · have hcx := h.2 x hx
    rw [pointwiseDiv_darcyVelocity] at hcx
    rw [eq_div_iff hpar.d_ne_zero]
    linarith [hcx]

/-- Harmonic external pressure PDE `Δ p_ext = 0` on `Ω_ext` (`eq:outer_pressure_finite`). -/
def IsOuterPressurePDEOn (ΩExt : Set (EuclideanSpace ℝ (Fin 2)))
    (pExt : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ContDiffOn ℝ 2 pExt ΩExt ∧ ∀ x ∈ ΩExt, Δ pExt x = 0

@[simp, grind =]
theorem isOuterPressurePDEOn_iff (ΩExt : Set (EuclideanSpace ℝ (Fin 2)))
    (pExt : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsOuterPressurePDEOn ΩExt pExt ↔
      ContDiffOn ℝ 2 pExt ΩExt ∧ ∀ x ∈ ΩExt, Δ pExt x = 0 :=
  Iff.rfl

/-- On an open domain `ΩExt`, `IsOuterPressurePDEOn` coincides with `HarmonicOnNhd`. -/
theorem harmonicOnNhd_iff_isOuterPressurePDEOn {ΩExt : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsOpen ΩExt) (pExt : EuclideanSpace ℝ (Fin 2) → ℝ) :
    HarmonicOnNhd pExt ΩExt ↔ IsOuterPressurePDEOn ΩExt pExt := by
  rw [isOuterPressurePDEOn_iff]
  refine ⟨fun h ↦ ⟨fun x hx ↦ (h x hx).1.contDiffWithinAt, fun x hx ↦ (h x hx).2.eq_of_nhds⟩,
    fun ⟨hcd, hlap⟩ x hx ↦ ⟨hcd.contDiffAt (hΩ.mem_nhds hx), ?_⟩⟩
  filter_upwards [hΩ.mem_nhds hx] with y hy
  exact hlap y hy

/-- Stationary oxygen reaction--diffusion PDE with outer Dirichlet condition `c = c_out` on
`sphere 0 R` (`eq:PDE_oxygen_law`). -/
def IsOxygenPDEOn (par : TumorParams) (R : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (c ρ : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ContDiffOn ℝ 2 c Ω ∧
    (∀ x ∈ Ω, -Δ c x = if par.kappaDeath ≤ c x then -par.lam * ρ x else 0) ∧
    ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R, c x = par.cOut

@[simp, grind =]
theorem isOxygenPDEOn_iff (par : TumorParams) (R : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (c ρ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsOxygenPDEOn par R Ω c ρ ↔
      ContDiffOn ℝ 2 c Ω ∧
        (∀ x ∈ Ω, -Δ c x = if par.kappaDeath ≤ c x then -par.lam * ρ x else 0) ∧
        ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R, c x = par.cOut :=
  Iff.rfl

/-- Young--Laplace pressure jump, normal Darcy flux continuity, and front velocity compatibility
conditions at an interface point `x` with normal `n` and curvature `curv`
(`eq:BC_dirichlet_general`, `eq:BC_compatability`, `eq:PDE_compatability_condition`). -/
def IsInterfaceBC (par : TumorParams) (p pExt : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x n : EuclideanSpace ℝ (Fin 2)) (curv vFront : ℝ) : Prop :=
  p x = pExt x - par.sigma * curv ∧
    par.d * ⟪∇ p x, n⟫_ℝ = par.dExt * ⟪∇ pExt x, n⟫_ℝ ∧
    vFront = ⟪darcyVelocity par.d p x, n⟫_ℝ

@[simp, grind =]
theorem isInterfaceBC_iff (par : TumorParams) (p pExt : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x n : EuclideanSpace ℝ (Fin 2)) (curv vFront : ℝ) :
    IsInterfaceBC par p pExt x n curv vFront ↔
      p x = pExt x - par.sigma * curv ∧
        par.d * ⟪∇ p x, n⟫_ℝ = par.dExt * ⟪∇ pExt x, n⟫_ℝ ∧
        vFront = ⟪darcyVelocity par.d p x, n⟫_ℝ :=
  Iff.rfl

end PDEModel

/-! ### 3. Nondimensionalization (`eq:characteristic_units`) -/

section Nondimensionalization

/-- Dimensionless tumor parameters obtained from `par` and domain radius `R` via
`eq:characteristic_units`. -/
def nondimParams (par : TumorParams) (R : ℝ) : TumorParams where
  d := 1
  dExt := par.dExt / par.d
  lam := par.lam / par.cOut
  cOut := 1
  muProl := 1
  muDeath := par.muDeath / par.muProl
  kappaProl := par.kappaProl / par.cOut
  kappaDeath := par.kappaDeath / par.cOut
  sigma := par.d / (par.muProl * R ^ 3) * par.sigma

@[simp]
theorem nondimParams_d (par : TumorParams) (R : ℝ) : (nondimParams par R).d = 1 := rfl
@[simp]
theorem nondimParams_dExt (par : TumorParams) (R : ℝ) :
    (nondimParams par R).dExt = par.dExt / par.d := rfl
@[simp]
theorem nondimParams_lam (par : TumorParams) (R : ℝ) :
    (nondimParams par R).lam = par.lam / par.cOut := rfl
@[simp]
theorem nondimParams_cOut (par : TumorParams) (R : ℝ) : (nondimParams par R).cOut = 1 := rfl
@[simp]
theorem nondimParams_muProl (par : TumorParams) (R : ℝ) : (nondimParams par R).muProl = 1 := rfl
@[simp]
theorem nondimParams_muDeath (par : TumorParams) (R : ℝ) :
    (nondimParams par R).muDeath = par.muDeath / par.muProl := rfl
@[simp]
theorem nondimParams_kappaProl (par : TumorParams) (R : ℝ) :
    (nondimParams par R).kappaProl = par.kappaProl / par.cOut := rfl
@[simp]
theorem nondimParams_kappaDeath (par : TumorParams) (R : ℝ) :
    (nondimParams par R).kappaDeath = par.kappaDeath / par.cOut := rfl
@[simp]
theorem nondimParams_sigma (par : TumorParams) (R : ℝ) :
    (nondimParams par R).sigma = par.d / (par.muProl * R ^ 3) * par.sigma := rfl

/-- Nondimensionalization preserves parameter positivity and ordering constraints when `0 < R`. -/
theorem nondimParams_isPositive {par : TumorParams} (hpar : par.IsPositive)
    {R : ℝ} (hR : 0 < R) : (nondimParams par R).IsPositive := by
  refine ⟨one_pos, div_pos hpar.dExt_pos hpar.d_pos, div_pos hpar.lam_pos hpar.cOut_pos,
    one_pos, one_pos, div_nonneg hpar.muDeath_nonneg hpar.muProl_pos.le,
    div_nonneg hpar.kappaDeath_nonneg hpar.cOut_pos.le,
    div_le_div_of_nonneg_right hpar.kappaDeath_le_kappaProl hpar.cOut_pos.le, ?_, ?_⟩
  · rw [nondimParams_kappaProl, nondimParams_cOut, div_le_one hpar.cOut_pos]
    exact hpar.kappaProl_le_cOut
  · exact mul_nonneg (div_nonneg hpar.d_pos.le (mul_nonneg hpar.muProl_pos.le (pow_nonneg hR.le 3)))
      hpar.sigma_nonneg

/-- Parameters already normalized to `d = 1`, `cOut = 1`, `muProl = 1` are fixed by
`nondimParams · 1`. -/
theorem nondimParams_nondim {par : TumorParams} (hd : par.d = 1) (hc : par.cOut = 1)
    (hm : par.muProl = 1) : nondimParams par 1 = par := by
  ext <;> simp [hd, hc, hm]

/-- Dimensionless pressure field `p̂(x̂) = (D / (μ_prol R²)) p(R x̂)`. -/
def nondimPressure (par : TumorParams) (R : ℝ) (p : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  par.d / (par.muProl * R ^ 2) * p (R • x)

@[simp, grind =]
theorem nondimPressure_apply (par : TumorParams) (R : ℝ) (p : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    nondimPressure par R p x = par.d / (par.muProl * R ^ 2) * p (R • x) :=
  rfl

/-- Dimensionless oxygen concentration `ĉ(x̂) = c(R x̂) / c_out`. -/
def nondimOxygen (par : TumorParams) (R : ℝ) (c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  c (R • x) / par.cOut

@[simp, grind =]
theorem nondimOxygen_apply (par : TumorParams) (R : ℝ) (c : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    nondimOxygen par R c x = c (R • x) / par.cOut :=
  rfl

/-- Dimensionless cell area-density `ρ̂(x̂) = R² ρ(R x̂)` (`ρ_c = R⁻²`). -/
def nondimDensity (R : ℝ) (ρ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  R ^ 2 * ρ (R • x)

@[simp, grind =]
theorem nondimDensity_apply (R : ℝ) (ρ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    nondimDensity R ρ x = R ^ 2 * ρ (R • x) :=
  rfl

private lemma contDiffOn_const_mul_comp_smul_iff {a R : ℝ} (ha : a ≠ 0) (hR : R ≠ 0)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ContDiffOn ℝ 2 (fun x ↦ a * f (R • x)) ((fun x ↦ R • x) ⁻¹' Ω) ↔ ContDiffOn ℝ 2 f Ω := by
  let l : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 R hR)
  have hl : (l : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) = fun x ↦ R • x := rfl
  have hls : (l.symm : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
      fun x ↦ R⁻¹ • x := rfl
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 : ContDiffOn ℝ 2 (fun x ↦ a⁻¹ * (a * f (R • x))) ((fun x ↦ R • x) ⁻¹' Ω) :=
      contDiffOn_const.mul h
    have h2 : ContDiffOn ℝ 2 (fun x ↦ f (R • x)) ((fun x ↦ R • x) ⁻¹' Ω) := by
      refine h1.congr fun x _ ↦ ?_
      field_simp [ha]
    have hmaps : MapsTo (l.symm : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        Ω ((fun x ↦ R • x) ⁻¹' Ω) := fun x hx ↦ by
      simp [hls, smul_smul, mul_inv_cancel₀ hR, hx]
    have hcomp := h2.comp l.symm.contDiff.contDiffOn hmaps
    refine hcomp.congr fun x _ ↦ ?_
    simp [hls, smul_smul, mul_inv_cancel₀ hR]
  · have hcomp : ContDiffOn ℝ 2 (fun x ↦ f (R • x)) ((fun x ↦ R • x) ⁻¹' Ω) := by
      have hc := h.comp l.contDiff.contDiffOn (mapsTo_preimage _ Ω)
      exact hc.congr fun x _ ↦ by simp [hl]
    exact contDiffOn_const.mul hcomp

private lemma laplacian_const_mul_comp_smul (a R : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun y ↦ a * f (R • y)) x = a * R ^ 2 * Δ f (R • x) := by
  by_cases ha : a = 0
  · subst a
    simp
  · let la : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 a ha)
    have hla : (fun y ↦ a * f (R • y)) = la ∘ (fun y ↦ f (R • y)) := by
      ext1 y
      simp [la, smul_eq_mul]
    rw [hla, laplacian_CLE_comp_left, Function.comp_apply, TauCeti.laplacian_comp_smul_right]
    simp [la, smul_eq_mul, mul_assoc]

private lemma gradient_comp_smul_right (R : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ (fun y ↦ f (R • y)) x = R • ∇ f (R • x) := by
  by_cases hR : R = 0
  · subst R
    simp [gradient]
  · let l : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearEquiv.smulLeft (Units.mk0 R hR)
    have hcomp : (fun y ↦ f (R • y)) = f ∘ l := rfl
    apply ext_inner_right ℝ
    intro v
    rw [inner_gradient_left, hcomp, ContinuousLinearEquiv.comp_right_fderiv,
      ContinuousLinearMap.comp_apply, real_inner_smul_left, inner_gradient_left]
    change fderiv ℝ f (R • x) (R • v) = R * fderiv ℝ f (R • x) v
    rw [map_smul, smul_eq_mul]

/-- Scaling identity for the Laplacian of `nondimPressure`. -/
theorem laplacian_nondimPressure {par : TumorParams} {R : ℝ} (hR : R ≠ 0)
    (p : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (nondimPressure par R p) x = (par.d / par.muProl) * Δ p (R • x) := by
  have hfn : nondimPressure par R p =
      fun y ↦ (par.d / (par.muProl * R ^ 2)) * p (R • y) := rfl
  rw [hfn, laplacian_const_mul_comp_smul]
  field_simp [hR]

/-- Scaling identity for the Laplacian of `nondimOxygen`. -/
theorem laplacian_nondimOxygen (par : TumorParams) (R : ℝ)
    (c : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (nondimOxygen par R c) x = (R ^ 2 / par.cOut) * Δ c (R • x) := by
  have hfn : nondimOxygen par R c = fun y ↦ par.cOut⁻¹ * c (R • y) := by
    ext1 y
    rw [nondimOxygen_apply, div_eq_inv_mul]
  rw [hfn, laplacian_const_mul_comp_smul]
  ring

/-- Scaling identity for the gradient of `nondimPressure`. -/
theorem gradient_nondimPressure {par : TumorParams} {R : ℝ} (hR : R ≠ 0)
    (p : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ (nondimPressure par R p) x = (par.d / (par.muProl * R)) • ∇ p (R • x) := by
  have hfn : nondimPressure par R p =
      (par.d / (par.muProl * R ^ 2)) • (fun y ↦ p (R • y)) := rfl
  rw [hfn, TauCeti.gradient_const_smul, RCLike.conj_to_real, gradient_comp_smul_right, smul_smul]
  congr 1
  field_simp [hR]

/-- Scaling identity for `tumorSource` under nondimensionalization. -/
theorem tumorSource_nondim {par : TumorParams} (hpar : par.IsPositive) (R c ρ : ℝ) :
    tumorSource (nondimParams par R) (c / par.cOut) (R ^ 2 * ρ) =
      (R ^ 2 / par.muProl) * tumorSource par c ρ := by
  have hcOut : 0 < par.cOut := hpar.cOut_pos
  have hmu : par.muProl ≠ 0 := hpar.muProl_ne_zero
  rw [tumorSource_def, tumorSource_def]
  simp only [nondimParams_kappaProl, nondimParams_kappaDeath, nondimParams_muProl,
    nondimParams_muDeath, div_le_div_iff_of_pos_right hcOut]
  split_ifs
  · field_simp [hmu]
  · ring
  · field_simp [hmu]

/-- Nondimensionalization equivalence for `IsPressurePDEOn` (`eq:PDE_pressure_law`). -/
theorem isPressurePDEOn_iff_nondim {par : TumorParams} (hpar : par.IsPositive)
    {R : ℝ} (hR : 0 < R) {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {p c ρ : EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsPressurePDEOn par Ω p c ρ ↔
      IsPressurePDEOn (nondimParams par R) ((fun x ↦ R • x) ⁻¹' Ω)
        (nondimPressure par R p) (nondimOxygen par R c) (nondimDensity R ρ) := by
  have ha : par.d / (par.muProl * R ^ 2) ≠ 0 :=
    div_ne_zero hpar.d_ne_zero (mul_ne_zero hpar.muProl_ne_zero (pow_ne_zero 2 hR.ne'))
  have hcd := contDiffOn_const_mul_comp_smul_iff ha hR.ne' Ω p
  have hfac : R ^ 2 / par.muProl ≠ 0 := div_ne_zero (pow_ne_zero 2 hR.ne') hpar.muProl_ne_zero
  rw [isPressurePDEOn_iff, isPressurePDEOn_iff]
  refine and_congr hcd.symm ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · have hpx := h (R • x) hx
    simp only [nondimDensity_apply, nondimOxygen_apply, nondimParams_d, div_one]
    rw [laplacian_nondimPressure hR.ne', tumorSource_nondim hpar]
    have hmul : -(R ^ 2 * ρ (R • x)) * (par.d / par.muProl * Δ p (R • x)) =
        R ^ 2 / par.muProl * (par.d * (-ρ (R • x) * Δ p (R • x))) := by ring
    rw [hmul, hpx, mul_div_cancel₀ _ hpar.d_ne_zero]
  · have hpx := h (R⁻¹ • x) (by simpa [smul_smul, mul_inv_cancel₀ hR.ne'] using hx)
    simp only [nondimDensity_apply, nondimOxygen_apply, nondimParams_d, div_one] at hpx
    rw [laplacian_nondimPressure hR.ne', smul_smul, mul_inv_cancel₀ hR.ne', one_smul,
      tumorSource_nondim hpar] at hpx
    have hstep : R ^ 2 / par.muProl * (par.d * (-ρ x * Δ p x)) =
        R ^ 2 / par.muProl * tumorSource par (c x) (ρ x) := by
      calc R ^ 2 / par.muProl * (par.d * (-ρ x * Δ p x))
          = -(R ^ 2 * ρ x) * (par.d / par.muProl * Δ p x) := by ring
        _ = R ^ 2 / par.muProl * tumorSource par (c x) (ρ x) := hpx
    rw [eq_div_iff hpar.d_ne_zero, mul_comm]
    exact mul_left_cancel₀ hfac hstep

/-- Nondimensionalization equivalence for `IsOuterPressurePDEOn` (`eq:outer_pressure_finite`). -/
theorem isOuterPressurePDEOn_iff_nondim {par : TumorParams} (hpar : par.IsPositive)
    {R : ℝ} (hR : 0 < R) {ΩExt : Set (EuclideanSpace ℝ (Fin 2))}
    {pExt : EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsOuterPressurePDEOn ΩExt pExt ↔
      IsOuterPressurePDEOn ((fun x ↦ R • x) ⁻¹' ΩExt) (nondimPressure par R pExt) := by
  have ha : par.d / (par.muProl * R ^ 2) ≠ 0 :=
    div_ne_zero hpar.d_ne_zero (mul_ne_zero hpar.muProl_ne_zero (pow_ne_zero 2 hR.ne'))
  have hcd := contDiffOn_const_mul_comp_smul_iff ha hR.ne' ΩExt pExt
  have hcoeff : par.d / par.muProl ≠ 0 := div_ne_zero hpar.d_ne_zero hpar.muProl_ne_zero
  rw [isOuterPressurePDEOn_iff, isOuterPressurePDEOn_iff]
  refine and_congr hcd.symm ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · rw [laplacian_nondimPressure hR.ne', h (R • x) hx, mul_zero]
  · have hpx := h (R⁻¹ • x) (by simpa [smul_smul, mul_inv_cancel₀ hR.ne'] using hx)
    rw [laplacian_nondimPressure hR.ne', smul_smul, mul_inv_cancel₀ hR.ne', one_smul] at hpx
    exact (mul_eq_zero.mp hpx).resolve_left hcoeff

/-- Nondimensionalization equivalence for `IsOxygenPDEOn` (`eq:PDE_oxygen_law`). -/
theorem isOxygenPDEOn_iff_nondim {par : TumorParams} (hpar : par.IsPositive)
    {R : ℝ} (hR : 0 < R) {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {c ρ : EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsOxygenPDEOn par R Ω c ρ ↔
      IsOxygenPDEOn (nondimParams par R) 1 ((fun x ↦ R • x) ⁻¹' Ω)
        (nondimOxygen par R c) (nondimDensity R ρ) := by
  have ha : par.cOut⁻¹ ≠ 0 := inv_ne_zero hpar.cOut_ne_zero
  have hfn : nondimOxygen par R c = fun x ↦ par.cOut⁻¹ * c (R • x) := by
    ext1 x
    rw [nondimOxygen_apply, div_eq_inv_mul]
  have hcd : ContDiffOn ℝ 2 (nondimOxygen par R c) ((fun x ↦ R • x) ⁻¹' Ω) ↔
      ContDiffOn ℝ 2 c Ω := by
    rw [hfn]
    exact contDiffOn_const_mul_comp_smul_iff ha hR.ne' Ω c
  have hSph : ∀ y : EuclideanSpace ℝ (Fin 2),
      y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔
        R • y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) R := fun y ↦ by
    simp only [mem_sphere_iff_norm, sub_zero, norm_smul, Real.norm_of_nonneg hR.le]
    exact ⟨fun hy ↦ by rw [hy, mul_one], fun hy ↦ mul_left_cancel₀ hR.ne' (by simpa using hy)⟩
  have hcond : ∀ u : ℝ, par.kappaDeath / par.cOut ≤ u / par.cOut ↔ par.kappaDeath ≤ u := fun u ↦
    div_le_div_iff_of_pos_right hpar.cOut_pos
  have hfac : R ^ 2 / par.cOut ≠ 0 := div_ne_zero (pow_ne_zero 2 hR.ne') hpar.cOut_ne_zero
  rw [isOxygenPDEOn_iff, isOxygenPDEOn_iff]
  refine ⟨fun ⟨hc, hpde, hbc⟩ ↦ ⟨hcd.mpr hc, fun x hx ↦ ?_, fun y hy ↦ ?_⟩,
    fun ⟨hc, hpde, hbc⟩ ↦ ⟨hcd.mp hc, fun x hx ↦ ?_, fun x hx ↦ ?_⟩⟩
  · rw [laplacian_nondimOxygen, ← mul_neg, hpde (R • x) hx]
    simp only [nondimOxygen_apply, nondimParams_kappaDeath, nondimParams_lam, nondimDensity_apply,
      hcond]
    split_ifs <;> ring
  · rw [nondimOxygen_apply, nondimParams_cOut, hbc (R • y) ((hSph y).mp hy),
      div_self hpar.cOut_ne_zero]
  · have hpx := hpde (R⁻¹ • x) (by simpa [smul_smul, mul_inv_cancel₀ hR.ne'] using hx)
    rw [laplacian_nondimOxygen, smul_smul, mul_inv_cancel₀ hR.ne', one_smul] at hpx
    simp only [nondimOxygen_apply, nondimParams_kappaDeath, nondimParams_lam, nondimDensity_apply,
      smul_smul, mul_inv_cancel₀ hR.ne', one_smul, hcond] at hpx
    apply mul_left_cancel₀ hfac
    rw [mul_neg, hpx]
    split_ifs <;> ring
  · have hy : R⁻¹ • x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [hSph, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
      exact hx
    have hby := hbc (R⁻¹ • x) hy
    rw [nondimOxygen_apply, nondimParams_cOut, smul_smul, mul_inv_cancel₀ hR.ne', one_smul,
      div_eq_one_iff_eq hpar.cOut_ne_zero] at hby
    exact hby

/-- Nondimensionalization equivalence for `IsInterfaceBC` at point `R • x`
(`eq:BC_dirichlet_general`, `eq:BC_compatability`, `eq:PDE_compatability_condition`). -/
theorem isInterfaceBC_iff_nondim {par : TumorParams} (hpar : par.IsPositive)
    {R : ℝ} (hR : 0 < R) {p pExt : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x n : EuclideanSpace ℝ (Fin 2)} {curv vFront : ℝ} :
    IsInterfaceBC par p pExt (R • x) n curv vFront ↔
      IsInterfaceBC (nondimParams par R) (nondimPressure par R p) (nondimPressure par R pExt)
        x n (R * curv) (vFront / (par.muProl * R)) := by
  have hc1 : par.d / (par.muProl * R ^ 2) ≠ 0 :=
    div_ne_zero hpar.d_ne_zero (mul_ne_zero hpar.muProl_ne_zero (pow_ne_zero 2 hR.ne'))
  have hc2 : par.muProl * R ≠ 0 := mul_ne_zero hpar.muProl_ne_zero hR.ne'
  rw [isInterfaceBC_iff, isInterfaceBC_iff]
  simp only [nondimPressure_apply, nondimParams_sigma, nondimParams_d, nondimParams_dExt,
    darcyVelocity_apply, gradient_nondimPressure hR.ne', inner_neg_left, inner_smul_left,
    conj_trivial, one_mul, one_smul]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨?_, ?_, ?_⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [h1]
    field_simp [hR.ne', hpar.muProl_ne_zero]
  · calc par.d / (par.muProl * R) * ⟪∇ p (R • x), n⟫_ℝ
        = (par.d * ⟪∇ p (R • x), n⟫_ℝ) / (par.muProl * R) := by ring
      _ = (par.dExt * ⟪∇ pExt (R • x), n⟫_ℝ) / (par.muProl * R) := by rw [h2]
      _ = par.dExt / par.d * (par.d / (par.muProl * R) * ⟪∇ pExt (R • x), n⟫_ℝ) := by
        field_simp [hpar.d_ne_zero]
  · rw [h3]
    field_simp [hR.ne', hpar.muProl_ne_zero]
  · refine mul_left_cancel₀ hc1 ?_
    rw [h1]
    field_simp [hR.ne', hpar.muProl_ne_zero]
  · refine (div_left_inj₀ hc2).mp ?_
    calc (par.d * ⟪∇ p (R • x), n⟫_ℝ) / (par.muProl * R)
        = par.d / (par.muProl * R) * ⟪∇ p (R • x), n⟫_ℝ := by ring
      _ = par.dExt / par.d * (par.d / (par.muProl * R) * ⟪∇ pExt (R • x), n⟫_ℝ) := h2
      _ = (par.dExt * ⟪∇ pExt (R • x), n⟫_ℝ) / (par.muProl * R) := by
        field_simp [hpar.d_ne_zero]
  · refine (div_left_inj₀ hc2).mp ?_
    rw [h3]
    ring

end Nondimensionalization

/-! ### 4. Isoperimetric Roundness (`eq:roundness`) -/

section Roundness

/-- Isoperimetric roundness `4 π · Area(S) / Perimeter(S)²` of a planar set `S ⊆ ℝ²`
(`eq:roundness`). -/
def roundness (S : Set (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  4 * Real.pi * MeasureTheory.volume.real S /
    (TauCeti.perimeter MeasureTheory.volume ⊤ S).toReal ^ 2

theorem roundness_def (S : Set (EuclideanSpace ℝ (Fin 2))) :
    roundness S =
      4 * Real.pi * MeasureTheory.volume.real S /
        (TauCeti.perimeter MeasureTheory.volume ⊤ S).toReal ^ 2 :=
  rfl

/-- Roundness is always nonnegative. -/
theorem roundness_nonneg (S : Set (EuclideanSpace ℝ (Fin 2))) : 0 ≤ roundness S := by
  rw [roundness_def]
  exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) Real.pi_nonneg) measureReal_nonneg)
    (sq_nonneg _)

/-- By the planar isoperimetric inequality, every null-measurable set of finite volume and positive
finite perimeter has roundness at most `1`. -/
theorem roundness_le_one {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : NullMeasurableSet S volume) (hvol : volume S ≠ ⊤)
    (hPpos : 0 < TauCeti.perimeter volume ⊤ S) (hPtop : TauCeti.perimeter volume ⊤ S ≠ ⊤) :
    roundness S ≤ 1 := by
  rw [roundness_def]
  have hP_pos_real : 0 < (TauCeti.perimeter volume ⊤ S).toReal :=
    ENNReal.toReal_pos hPpos.ne' hPtop
  rw [div_le_one (sq_pos_of_pos hP_pos_real)]
  rcases eq_or_ne (volume S) 0 with hS0 | hS0
  · simp [measureReal_def, hS0]
  · have hiso := hS.finrank_pow_mul_volume_ball_mul_volume_pow_le_perimeter_pow hvol hS0
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
    rw [hfin, EuclideanSpace.volume_ball_fin_two] at hiso
    have hiso_real := ENNReal.toReal_mono (ENNReal.pow_ne_top hPtop) hiso
    simp only [Nat.reduceSub, pow_one, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal Real.pi_nonneg] at hiso_real
    norm_num at hiso_real
    rw [measureReal_def]
    linarith [hiso_real]

/-- Every open ball of positive radius has roundness `1`. -/
theorem roundness_ball_eq_one (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    roundness (Metric.ball c r) = 1 := by
  rw [roundness_def]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hpow := TauCeti.perimeter_ball_pow (E := EuclideanSpace ℝ (Fin 2)) (μ := volume)
    (c := c) (r := r) (by simp [hfin]) hr
  rw [hfin, EuclideanSpace.volume_ball_fin_two, EuclideanSpace.volume_ball_fin_two] at hpow
  have hreal := congrArg ENNReal.toReal hpow
  simp only [Nat.reduceSub, pow_one, ENNReal.toReal_pow, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal Real.pi_nonneg, ENNReal.toReal_ofReal hr.le] at hreal
  norm_num at hreal
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_two]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le,
    ENNReal.toReal_ofReal Real.pi_nonneg]
  rw [hreal]
  have hden : 4 * Real.pi * (r ^ 2 * Real.pi) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
      (mul_ne_zero (pow_ne_zero 2 hr.ne') Real.pi_ne_zero)
  field_simp [hden]

/-- Every closed ball of positive radius has roundness `1`. -/
theorem roundness_closedBall_eq_one (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    roundness (Metric.closedBall c r) = 1 := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  rw [roundness_def, measureReal_def, EuclideanSpace.volume_closedBall_fin_two,
    TauCeti.perimeter_closedBall hr, hfin, EuclideanSpace.volume_ball_fin_two]
  simp only [Nat.reduceSub, pow_one, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr.le, ENNReal.toReal_ofReal Real.pi_nonneg]
  norm_num
  have hden : 2 * r * Real.pi ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hr.ne') Real.pi_ne_zero
  field_simp [hden]
  norm_num

end Roundness

/-! ### 5. Planar Signed Curvature (`eq:apx_curvature`) -/

section Curvature

/-- Coordinate formula `C = (x' y'' - x'' y') / (x'² + y'²)^(3/2)` (`eq:apx_curvature`) for
canonical planar signed curvature `EuclideanGeometry.planarSignedCurvature`. -/
theorem planarSignedCurvature_eq_coord (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    planarSignedCurvature γ s =
      (deriv γ s 0 * deriv (deriv γ) s 1 - deriv (deriv γ) s 0 * deriv γ s 1) /
        (deriv γ s 0 ^ 2 + deriv γ s 1 ^ 2) ^ ((3 : ℝ) / 2) := by
  rw [planarSignedCurvature_def, planarCross_def]
  congr 1
  · ring
  · have hsq : deriv γ s 0 ^ 2 + deriv γ s 1 ^ 2 = ‖deriv γ s‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hsq, ← Real.rpow_natCast ‖deriv γ s‖ 2, ← Real.rpow_mul (norm_nonneg _)]
    norm_num [Real.rpow_natCast]

/-- Positive homothety scales `planarSignedCurvature` inversely:
`planarSignedCurvature (r • γ) s = planarSignedCurvature γ s / r`. -/
theorem planarSignedCurvature_const_smul {r : ℝ} (hr : 0 < r)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    planarSignedCurvature (fun t ↦ r • γ t) s = planarSignedCurvature γ s / r := by
  have hd1 : deriv (fun t ↦ r • γ t) = fun t ↦ r • deriv γ t := by
    ext1 t
    change deriv (r • γ) t = r • deriv γ t
    rw [deriv_const_smul_field]
  have hd2 : deriv (fun t ↦ r • deriv γ t) s = r • deriv (deriv γ) s := by
    change deriv (r • deriv γ) s = r • deriv (deriv γ) s
    rw [deriv_const_smul_field]
  rw [planarSignedCurvature_def, planarSignedCurvature_def, planarCross_def, planarCross_def,
    hd1, hd2]
  simp only [PiLp.smul_apply, smul_eq_mul, norm_smul, Real.norm_of_nonneg hr.le]
  field_simp [hr.ne']

/-- A circle of radius `r > 0` parameterized counterclockwise by `r • polarUnitVec` has constant
signed curvature `1 / r`. -/
theorem planarSignedCurvature_polar_circle {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    planarSignedCurvature (fun t ↦ r • polarUnitVec t) θ = 1 / r := by
  have hcircle : (fun t ↦ r • polarUnitVec t) =
      fun s ↦ WithLp.toLp 2 ![r * Real.cos s, r * Real.sin s] := by
    ext t i; fin_cases i <;> simp [polarUnitVec_apply]
  rw [hcircle, EuclideanGeometry.planarSignedCurvature_circle hr θ, one_div]

end Curvature

/-! ### 6. Concrete Non-Degenerate Instantiations -/

section Instantiations

/-- Standard effective dimensionless PDE parameters (`tab:PDE_parameters_numerical`) with
`d = cOut = muProl = 1`, `dExt = 1`, and `sigma = 2e-3`. -/
def standardTableParams : TumorParams where
  d := 1
  dExt := 1
  lam := 23 / 20
  cOut := 1
  muProl := 1
  muDeath := 27 / 20
  kappaProl := 47 / 50
  kappaDeath := 93 / 100
  sigma := 1 / 500

@[simp] theorem standardTableParams_d : standardTableParams.d = 1 := rfl
@[simp] theorem standardTableParams_dExt : standardTableParams.dExt = 1 := rfl
@[simp] theorem standardTableParams_lam : standardTableParams.lam = 23 / 20 := rfl
@[simp] theorem standardTableParams_cOut : standardTableParams.cOut = 1 := rfl
@[simp] theorem standardTableParams_muProl : standardTableParams.muProl = 1 := rfl
@[simp] theorem standardTableParams_muDeath : standardTableParams.muDeath = 27 / 20 := rfl
@[simp] theorem standardTableParams_kappaProl : standardTableParams.kappaProl = 47 / 50 := rfl
@[simp] theorem standardTableParams_kappaDeath : standardTableParams.kappaDeath = 93 / 100 := rfl
@[simp] theorem standardTableParams_sigma : standardTableParams.sigma = 1 / 500 := rfl

/-- `standardTableParams` satisfies all positivity and threshold ordering constraints. -/
theorem standardTableParams_isPositive : standardTableParams.IsPositive := by
  rw [TumorParams.isPositive_iff]
  norm_num

/-- `standardTableParams` is fixed by unit nondimensionalization. -/
theorem nondimParams_standardTableParams :
    nondimParams standardTableParams 1 = standardTableParams :=
  nondimParams_nondim rfl rfl rfl

/-- Non-unit dimensional test parameters with `R = 2`, `d = 3`, `muProl = 2`, `cOut = 5`. -/
def scaledExampleParams : TumorParams where
  d := 3
  dExt := 6
  lam := 10
  cOut := 5
  muProl := 2
  muDeath := 3
  kappaProl := 4
  kappaDeath := 2
  sigma := 16

@[simp]
theorem scaledExampleParams_def :
    scaledExampleParams =
      { d := 3
        dExt := 6
        lam := 10
        cOut := 5
        muProl := 2
        muDeath := 3
        kappaProl := 4
        kappaDeath := 2
        sigma := 16 } :=
  rfl

/-- `scaledExampleParams` satisfies `TumorParams.IsPositive`. -/
theorem scaledExampleParams_isPositive : scaledExampleParams.IsPositive := by
  rw [TumorParams.isPositive_iff]
  simp only [scaledExampleParams_def]
  norm_num

/-- Nondimensionalizing `scaledExampleParams` at `R = 2` preserves `IsPositive`. -/
theorem nondimParams_scaledExampleParams_isPositive :
    (nondimParams scaledExampleParams 2).IsPositive :=
  nondimParams_isPositive scaledExampleParams_isPositive (by norm_num)

/-- Quadratic proliferating-ball pressure solution `p(x) = -‖x‖² / 4` in `2D`. -/
def quadraticBallPressure (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(‖x‖ ^ 2) / 4

@[simp, grind =]
theorem quadraticBallPressure_apply (x : EuclideanSpace ℝ (Fin 2)) :
    quadraticBallPressure x = -(‖x‖ ^ 2) / 4 :=
  rfl

/-- `quadraticBallPressure` solves `IsPressurePDEOn` on the unit ball for `standardTableParams`
with constant unit density and uniform proliferating oxygen `c ≡ 1`. -/
theorem isPressurePDEOn_quadraticBallPressure :
    IsPressurePDEOn standardTableParams (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
      quadraticBallPressure (fun _ ↦ 1) (fun _ ↦ 1) := by
  rw [isPressurePDEOn_iff]
  have hfn : quadraticBallPressure = fun x : EuclideanSpace ℝ (Fin 2) ↦ -(‖x‖ ^ 2) / 4 := rfl
  have hcd : ContDiff ℝ 2 quadraticBallPressure := by
    rw [hfn]
    exact (contDiff_norm_sq ℝ).neg.div_const 4
  refine ⟨hcd.contDiffOn, fun x _ ↦ ?_⟩
  have hlap : Δ quadraticBallPressure x = -1 := by
    have hsmul : quadraticBallPressure =
        fun y : EuclideanSpace ℝ (Fin 2) ↦ (-1 / 4 : ℝ) * ‖y‖ ^ 2 := by
      ext1 y
      rw [hfn]
      ring
    rw [hsmul]
    let l : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 (-1 / 4 : ℝ) (by norm_num))
    have hla : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (-1 / 4 : ℝ) * ‖y‖ ^ 2) =
        l ∘ (fun y ↦ ‖y‖ ^ 2) := by
      ext1 y
      simp [l]
    rw [hla, laplacian_CLE_comp_left, Function.comp_apply, TauCeti.laplacian_norm_sq,
      finrank_euclideanSpace_fin]
    simp [l]
    norm_num
  rw [hlap]
  have hc : standardTableParams.kappaProl ≤ 1 := by
    simp only [standardTableParams_kappaProl]
    norm_num
  rw [tumorSource_of_kappaProl_le standardTableParams hc 1]
  simp only [standardTableParams_muProl, standardTableParams_d]
  norm_num

end Instantiations

end Papers.arxiv_2309_07889

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sjors Heefer, Christian Pfeifer, Antonio
   Reggio, Andrea Fuster, "A Cosmological Unicorn Solution to Finsler Gravity", arXiv:2306.00722
   (v2), https://arxiv.org/abs/2306.00722v2, DOI: https://doi.org/10.1103/PhysRevD.108.064051.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Finsler.Cartan

/-!
# Finsler Geometry Connections, Curvatures, and Vacuum Field Equations

Core Finsler-geometric connections, curvatures, Berwald/Landsberg/unicorn predicates, and Pfeifer
and Wohlfarth's vacuum field equations for the formalization of Heefer, Pfeifer, Reggio, and Fuster,
*A Cosmological Unicorn Solution to Finsler Gravity* (`arXiv:2306.00722v2`), Sec. 2--3,
built on canonical `Mathlib` and `FinslerGeometry` carriers on `EuclideanSpace ℝ (Fin 4)`.

## Main declarations

- **Coordinate calculus & Finsler connections**: `coordDerivX`, `coordDerivY`, `geodesicSpray`,
  `geodesicSpray_eq_two_smul_sprayCoeff`, `nonlinearConn_eq_half_fderiv_geodesicSpray`,
  `nonlinearConnCoeff`, `horizDeriv`, `nonlinearCurvature`, `finslerRicciScalar`,
  `finslerRicciTensor`, `IsRicciFlatAt`, `chernRundCoeff`.
- **Berwald, Landsberg, and unicorn predicates**: `sprayThirdVelDeriv`, `IsBerwaldAt`,
  `loweredVel`, `landsbergCurvature`, `meanLandsbergCurvature`, `IsLandsbergAt`,
  `IsWeaklyLandsbergAt`, `IsUnicornAt`, `IsBerwaldAt.isLandsbergAt`,
  `IsLandsbergAt.isWeaklyLandsbergAt`, `isBerwaldAt_of_quadratic_spray`.
- **Pfeifer--Wohlfarth vacuum field equations**: `chernRundCovDerivCovector`,
  `dynamicalCovDerivCovector`, `pfeiferWohlfarthVacuumLHS`, `weaklyLandsbergVacuumLHS`,
  `IsPfeiferWohlfarthVacuumAt`, `IsWeaklyLandsbergVacuumAt`,
  `IsWeaklyLandsbergAt.pfeiferWohlfarthVacuumLHS_eq`,
  `ricciFlat_weaklyLandsberg_solves_pfeiferWohlfarth`.

## Source correspondence

- `Revision4__journal_proofs_corrections_.tex` (`arXiv:2306.00722v2`):
  - Sec. 2, Eqs. (1)--(11) & inclusion chain (lines 146--228): `coordDerivX`, `coordDerivY`,
    `geodesicSpray`, `nonlinearConnCoeff`, `horizDeriv`, `nonlinearCurvature`,
    `finslerRicciScalar`, `finslerRicciTensor`, `IsRicciFlatAt`, `chernRundCoeff`, `IsBerwaldAt`,
    `landsbergCurvature`, `meanLandsbergCurvature`, `IsLandsbergAt`, `IsWeaklyLandsbergAt`,
    `IsUnicornAt`, `IsBerwaldAt.isLandsbergAt`, `IsLandsbergAt.isWeaklyLandsbergAt`,
    `isBerwaldAt_of_quadratic_spray`.
  - Sec. 3, Eqs. (12)--(13) & Proposition 1 (lines 241--270): `pfeiferWohlfarthVacuumLHS`,
    `weaklyLandsbergVacuumLHS`, `IsPfeiferWohlfarthVacuumAt`, `IsWeaklyLandsbergVacuumAt`,
    `IsWeaklyLandsbergAt.pfeiferWohlfarthVacuumLHS_eq`,
    `ricciFlat_weaklyLandsberg_solves_pfeiferWohlfarth`.

## Formalization Notes

None.
-/

public section

open Filter Set Matrix
open scoped Topology

namespace Papers.arxiv_2306_00722

/-! ### 1. Coordinate Partial Derivatives and Geodesic Spray -/

section CoordinateCalculus

variable (ψ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ)
  (μ : Fin 4) (x y : EuclideanSpace ℝ (Fin 4))

/-- Base-space coordinate partial derivative `∂_μ ψ(x, y)` on `EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def coordDerivX : ℝ :=
  fderiv ℝ (fun z ↦ ψ z y) x (EuclideanSpace.single μ 1)

/-- Definitional formula for `coordDerivX`. -/
theorem coordDerivX_def :
    coordDerivX ψ μ x y = fderiv ℝ (fun z ↦ ψ z y) x (EuclideanSpace.single μ 1) := by rfl

/-- Fiber-velocity coordinate partial derivative `∂̄_μ ψ(x, y)` on `EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def coordDerivY : ℝ :=
  fderiv ℝ (fun w ↦ ψ x w) y (EuclideanSpace.single μ 1)

/-- Definitional formula for `coordDerivY`. -/
theorem coordDerivY_def :
    coordDerivY ψ μ x y = fderiv ℝ (fun w ↦ ψ x w) y (EuclideanSpace.single μ 1) := by rfl

/-- If `ψ(·, y)` vanishes near `x`, then `coordDerivX ψ μ x y = 0`. -/
theorem coordDerivX_eq_zero_of_eventually_zero
    {ψ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ}
    {μ : Fin 4} {x y : EuclideanSpace ℝ (Fin 4)}
    (h : ∀ᶠ z in 𝓝 x, ψ z y = 0) :
    coordDerivX ψ μ x y = 0 := by
  have heq : (fun z ↦ ψ z y) =ᶠ[𝓝 x] (0 : EuclideanSpace ℝ (Fin 4) → ℝ) := h
  simp [coordDerivX_def, heq.fderiv_eq]

/-- If `ψ(x, ·)` vanishes near `y`, then `coordDerivY ψ μ x y = 0`. -/
theorem coordDerivY_eq_zero_of_eventually_zero
    {ψ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ}
    {μ : Fin 4} {x y : EuclideanSpace ℝ (Fin 4)}
    (h : ∀ᶠ w in 𝓝 y, ψ x w = 0) :
    coordDerivY ψ μ x y = 0 := by
  have heq : (fun w ↦ ψ x w) =ᶠ[𝓝 y] (0 : EuclideanSpace ℝ (Fin 4) → ℝ) := h
  simp [coordDerivY_def, heq.fderiv_eq]

/-- Local equality in `x` preserves `coordDerivX`. -/
theorem coordDerivX_congr_nhds
    {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ}
    {μ : Fin 4} {x y : EuclideanSpace ℝ (Fin 4)}
    (h : (fun z ↦ ψ₁ z y) =ᶠ[𝓝 x] (fun z ↦ ψ₂ z y)) :
    coordDerivX ψ₁ μ x y = coordDerivX ψ₂ μ x y := by
  rw [coordDerivX_def, coordDerivX_def, h.fderiv_eq]

/-- Local equality in `y` preserves `coordDerivY`. -/
theorem coordDerivY_congr_nhds
    {ψ₁ ψ₂ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ}
    {μ : Fin 4} {x y : EuclideanSpace ℝ (Fin 4)}
    (h : (fun w ↦ ψ₁ x w) =ᶠ[𝓝 y] (fun w ↦ ψ₂ x w)) :
    coordDerivY ψ₁ μ x y = coordDerivY ψ₂ μ x y := by
  rw [coordDerivY_def, coordDerivY_def, h.fderiv_eq]

end CoordinateCalculus

section SprayAndNonlinearConn

variable (F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ)
  (x y : EuclideanSpace ℝ (Fin 4))

/-- Geodesic spray `G^μ(x, y) = 2 * (FinslerGeometry.sprayCoeff F x y)^μ`, matching the convention
`G^μ = (1 / 2) g^{μρ} (y^σ ∂_σ ∂̄_ρ F² - ∂_ρ F²)` so that `N^μ_ν = (1 / 2) ∂̄_ν G^μ`. -/
noncomputable def geodesicSpray : EuclideanSpace ℝ (Fin 4) :=
  (2 : ℝ) • FinslerGeometry.sprayCoeff F x y

/-- Definitional formula for `geodesicSpray`. -/
theorem geodesicSpray_def :
    geodesicSpray F x y = (2 : ℝ) • FinslerGeometry.sprayCoeff F x y := by rfl

/-- Bridge relating `geodesicSpray` to `FinslerGeometry.sprayCoeff`. -/
theorem geodesicSpray_eq_two_smul_sprayCoeff :
    geodesicSpray F x y = (2 : ℝ) • FinslerGeometry.sprayCoeff F x y := by rfl

/-- Component formula for `geodesicSpray` in terms of `FinslerGeometry.fundamentalMatrix` and
`FinslerGeometry.sprayRHS`. -/
theorem geodesicSpray_apply (μ : Fin 4) :
    geodesicSpray F x y μ =
      ∑ ρ : Fin 4, (FinslerGeometry.fundamentalMatrix (F x) y)⁻¹ μ ρ *
        FinslerGeometry.sprayRHS F x y (EuclideanSpace.single ρ 1) := by
  simp only [geodesicSpray_def, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    FinslerGeometry.sprayCoeff_apply]
  ring

/-- `FinslerGeometry.nonlinearConn F x y` equals `(1 / 2) • D_y(geodesicSpray F x)(y)`. -/
theorem nonlinearConn_eq_half_fderiv_geodesicSpray
    (hdiff : DifferentiableAt ℝ (FinslerGeometry.sprayCoeff F x) y) :
    FinslerGeometry.nonlinearConn F x y = (1 / 2 : ℝ) • fderiv ℝ (geodesicSpray F x) y := by
  have hfd :
      fderiv ℝ (geodesicSpray F x) y =
        (2 : ℝ) • fderiv ℝ (FinslerGeometry.sprayCoeff F x) y :=
    fderiv_const_smul hdiff (2 : ℝ)
  rw [hfd, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul,
    FinslerGeometry.nonlinearConn_def]

/-- Component matrix `N^μ_ν(x, y) = (FinslerGeometry.nonlinearConn F x y (e_ν))_μ` of the Cartan
nonlinear connection. -/
noncomputable def nonlinearConnCoeff (μ ν : Fin 4) : ℝ :=
  FinslerGeometry.nonlinearConn F x y (EuclideanSpace.single ν 1) μ

/-- Definitional formula for `nonlinearConnCoeff`. -/
theorem nonlinearConnCoeff_def (μ ν : Fin 4) :
    nonlinearConnCoeff F x y μ ν =
      FinslerGeometry.nonlinearConn F x y (EuclideanSpace.single ν 1) μ := by rfl

/-- Relation `N^μ_ν(x, y) = (1 / 2) ∂̄_ν G^μ(x, y)` (Sec. 2.1, line 178). -/
theorem nonlinearConnCoeff_eq_half_coordDerivY_geodesicSpray
    (hdiff : DifferentiableAt ℝ (FinslerGeometry.sprayCoeff F x) y) (μ ν : Fin 4) :
    nonlinearConnCoeff F x y μ ν =
      (1 / 2 : ℝ) * coordDerivY (fun z w ↦ geodesicSpray F z w μ) ν x y := by
  let projμ : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) μ
  have hproj : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 4) ↦ v μ)
      projμ (geodesicSpray F x y) :=
    projμ.hasFDerivAt
  have hspray : DifferentiableAt ℝ (geodesicSpray F x) y := hdiff.const_smul (2 : ℝ)
  have hcomp : fderiv ℝ (fun w ↦ geodesicSpray F x w μ) y =
      projμ.comp (fderiv ℝ (geodesicSpray F x) y) :=
    (hproj.comp y hspray.hasFDerivAt).fderiv
  rw [nonlinearConnCoeff_def, nonlinearConn_eq_half_fderiv_geodesicSpray F x y hdiff,
    coordDerivY_def, hcomp]
  rfl

/-- Horizontal coordinate derivative `δ_μ ψ = ∂_μ ψ - N^ν_μ ∂̄_ν ψ` (Eq. (4)). -/
noncomputable def horizDeriv (ψ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ)
    (μ : Fin 4) : ℝ :=
  coordDerivX ψ μ x y - ∑ ν : Fin 4, nonlinearConnCoeff F x y ν μ * coordDerivY ψ ν x y

/-- Definitional formula for `horizDeriv`. -/
theorem horizDeriv_def (ψ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ)
    (μ : Fin 4) :
    horizDeriv F x y ψ μ =
      coordDerivX ψ μ x y - ∑ ν : Fin 4, nonlinearConnCoeff F x y ν μ * coordDerivY ψ ν x y := by
  rfl

/-- Nonlinear curvature tensor `R^ρ_{μν} = δ_μ N^ρ_ν - δ_ν N^ρ_μ` (Eq. (7)). -/
noncomputable def nonlinearCurvature (ρ μ ν : Fin 4) : ℝ :=
  horizDeriv F x y (fun z w ↦ nonlinearConnCoeff F z w ρ ν) μ -
    horizDeriv F x y (fun z w ↦ nonlinearConnCoeff F z w ρ μ) ν

/-- Definitional formula for `nonlinearCurvature`. -/
theorem nonlinearCurvature_def (ρ μ ν : Fin 4) :
    nonlinearCurvature F x y ρ μ ν =
      horizDeriv F x y (fun z w ↦ nonlinearConnCoeff F z w ρ ν) μ -
        horizDeriv F x y (fun z w ↦ nonlinearConnCoeff F z w ρ μ) ν := by rfl

/-- Antisymmetry `R^ρ_{μν} = -R^ρ_{νμ}` of the nonlinear curvature tensor. -/
theorem nonlinearCurvature_antisymm (ρ μ ν : Fin 4) :
    nonlinearCurvature F x y ρ μ ν = -nonlinearCurvature F x y ρ ν μ := by
  rw [nonlinearCurvature_def, nonlinearCurvature_def]
  ring

/-- Diagonal vanishing `R^ρ_{μμ} = 0` of the nonlinear curvature tensor. -/
@[simp, grind =]
theorem nonlinearCurvature_self (ρ μ : Fin 4) :
    nonlinearCurvature F x y ρ μ μ = 0 := by
  rw [nonlinearCurvature_def, sub_self]

/-- Finsler Ricci scalar `Ric(x, y) = R^ρ_{ρμ}(x, y) y^μ` (Eq. (8)). -/
noncomputable def finslerRicciScalar : ℝ :=
  ∑ ρ : Fin 4, ∑ μ : Fin 4, nonlinearCurvature F x y ρ ρ μ * y μ

/-- Definitional formula for `finslerRicciScalar`. -/
theorem finslerRicciScalar_def :
    finslerRicciScalar F x y =
      ∑ ρ : Fin 4, ∑ μ : Fin 4, nonlinearCurvature F x y ρ ρ μ * y μ := by rfl

/-- Finsler Ricci tensor `R_{μν}(x, y) = (1 / 2) ∂̄_μ ∂̄_ν Ric(x, y)` (Eq. (8)). -/
noncomputable def finslerRicciTensor (μ ν : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * coordDerivY (fun z w ↦ coordDerivY (finslerRicciScalar F) ν z w) μ x y

/-- Definitional formula for `finslerRicciTensor`. -/
theorem finslerRicciTensor_def (μ ν : Fin 4) :
    finslerRicciTensor F x y μ ν =
      (1 / 2 : ℝ) * coordDerivY (fun z w ↦ coordDerivY (finslerRicciScalar F) ν z w) μ x y := by
  rfl

/-- A Finsler space is *Ricci-flat* at `(x, y)` when `Ric(x, y) = 0` (Sec. 2.1, line 194). -/
def IsRicciFlatAt : Prop :=
  finslerRicciScalar F x y = 0

/-- Definitional formula for `IsRicciFlatAt`. -/
theorem isRicciFlatAt_def : IsRicciFlatAt F x y = (finslerRicciScalar F x y = 0) := by rfl

/-- Unfolding characterization of `IsRicciFlatAt`. -/
@[simp, grind =]
theorem isRicciFlatAt_iff {F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ}
    {x y : EuclideanSpace ℝ (Fin 4)} :
    IsRicciFlatAt F x y ↔ finslerRicciScalar F x y = 0 := by rfl

/-- If all components of `nonlinearCurvature F x y` vanish, then `F` is Ricci-flat at `(x, y)`. -/
theorem isRicciFlatAt_of_nonlinearCurvature_zero
    (hR : ∀ ρ μ ν : Fin 4, nonlinearCurvature F x y ρ μ ν = 0) :
    IsRicciFlatAt F x y := by
  simp [isRicciFlatAt_iff, finslerRicciScalar_def, hR]

/-- If `finslerRicciScalar F x` vanishes identically near `y`, then `finslerRicciTensor F x y`
vanishes for all indices `μ, ν`. -/
theorem finslerRicciTensor_eq_zero_of_eventually_ricci_zero
    (hRic : ∀ᶠ w in 𝓝 y, finslerRicciScalar F x w = 0) (μ ν : Fin 4) :
    finslerRicciTensor F x y μ ν = 0 := by
  have h1 : ∀ᶠ w in 𝓝 y, coordDerivY (finslerRicciScalar F) ν x w = 0 := by
    filter_upwards [eventually_eventually_nhds.mpr hRic] with w hw
    exact coordDerivY_eq_zero_of_eventually_zero hw
  rw [finslerRicciTensor_def, coordDerivY_eq_zero_of_eventually_zero h1, mul_zero]

/-- Chern--Rund linear connection coefficients (Eq. (10)):
`Γ^ρ_{μν} = (1 / 2) g^{ρσ} (δ_μ g_{σν} + δ_ν g_{μσ} - δ_σ g_{μν})`. -/
noncomputable def chernRundCoeff (ρ μ ν : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ σ : Fin 4, (FinslerGeometry.fundamentalMatrix (F x) y)⁻¹ ρ σ *
    (horizDeriv F x y (fun z w ↦ FinslerGeometry.fundamentalMatrix (F z) w σ ν) μ +
     horizDeriv F x y (fun z w ↦ FinslerGeometry.fundamentalMatrix (F z) w μ σ) ν -
     horizDeriv F x y (fun z w ↦ FinslerGeometry.fundamentalMatrix (F z) w μ ν) σ)

/-- Definitional formula for `chernRundCoeff`. -/
theorem chernRundCoeff_def (ρ μ ν : Fin 4) :
    chernRundCoeff F x y ρ μ ν =
      (1 / 2 : ℝ) * ∑ σ : Fin 4, (FinslerGeometry.fundamentalMatrix (F x) y)⁻¹ ρ σ *
        (horizDeriv F x y (fun z w ↦ FinslerGeometry.fundamentalMatrix (F z) w σ ν) μ +
         horizDeriv F x y (fun z w ↦ FinslerGeometry.fundamentalMatrix (F z) w μ σ) ν -
         horizDeriv F x y (fun z w ↦ FinslerGeometry.fundamentalMatrix (F z) w μ ν) σ) := by rfl

/-- Torsion-freeness `Γ^ρ_{μν} = Γ^ρ_{νμ}` of the Chern--Rund connection when `g_{μν}` is
symmetric. -/
theorem chernRundCoeff_symm
    (hsymm : ∀ z w, (FinslerGeometry.fundamentalMatrix (F z) w).IsSymm) (ρ μ ν : Fin 4) :
    chernRundCoeff F x y ρ μ ν = chernRundCoeff F x y ρ ν μ := by
  have hfun : ∀ α β : Fin 4,
      (fun z w ↦ FinslerGeometry.fundamentalMatrix (F z) w α β) =
      (fun z w ↦ FinslerGeometry.fundamentalMatrix (F z) w β α) := by
    intro α β; ext z w; exact (Matrix.IsSymm.apply (hsymm z w) α β).symm
  rw [chernRundCoeff_def, chernRundCoeff_def, hfun ν μ]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [hfun σ μ, hfun ν σ]
  ring

end SprayAndNonlinearConn

/-! ### 2. Berwald, Landsberg, and Unicorn Curvatures -/

section BerwaldAndLandsberg

variable (F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ)
  (x y : EuclideanSpace ℝ (Fin 4))

/-- Third velocity partial derivative `∂̄_μ ∂̄_ν ∂̄_σ G^ρ(x, y)` of the geodesic spray. -/
noncomputable def sprayThirdVelDeriv (ρ μ ν σ : Fin 4) : ℝ :=
  coordDerivY (fun z w₃ ↦
    coordDerivY (fun z' w₂ ↦
      coordDerivY (fun z'' w₁ ↦ geodesicSpray F z'' w₁ ρ) σ z' w₂) ν z w₃) μ x y

/-- Definitional formula for `sprayThirdVelDeriv`. -/
theorem sprayThirdVelDeriv_def (ρ μ ν σ : Fin 4) :
    sprayThirdVelDeriv F x y ρ μ ν σ =
      coordDerivY (fun z w₃ ↦
        coordDerivY (fun z' w₂ ↦
          coordDerivY (fun z'' w₁ ↦ geodesicSpray F z'' w₁ ρ) σ z' w₂) ν z w₃) μ x y := by rfl

/-- A Finsler space is of *Berwald* type at `(x, y)` when `∂̄_μ ∂̄_ν ∂̄_σ G^ρ(x, y) = 0` for all
indices `ρ, μ, ν, σ` (Sec. 2.3, line 213). -/
def IsBerwaldAt : Prop :=
  ∀ ρ μ ν σ : Fin 4, sprayThirdVelDeriv F x y ρ μ ν σ = 0

/-- Definitional formula for `IsBerwaldAt`. -/
theorem isBerwaldAt_def :
    IsBerwaldAt F x y = (∀ ρ μ ν σ : Fin 4, sprayThirdVelDeriv F x y ρ μ ν σ = 0) := by rfl

/-- Unfolding characterization of `IsBerwaldAt`. -/
@[simp, grind =]
theorem isBerwaldAt_iff {F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ}
    {x y : EuclideanSpace ℝ (Fin 4)} :
    IsBerwaldAt F x y ↔ ∀ ρ μ ν σ : Fin 4, sprayThirdVelDeriv F x y ρ μ ν σ = 0 := by rfl

/-- Lowered velocity covector `y_ρ = g_{ρα}(x, y) y^α`. -/
noncomputable def loweredVel (ρ : Fin 4) : ℝ :=
  ∑ α : Fin 4, FinslerGeometry.fundamentalMatrix (F x) y ρ α * y α

/-- Definitional formula for `loweredVel`. -/
theorem loweredVel_def (ρ : Fin 4) :
    loweredVel F x y ρ = ∑ α : Fin 4, FinslerGeometry.fundamentalMatrix (F x) y ρ α * y α := by
  rfl

/-- Landsberg curvature tensor `S_{μνσ}(x, y) = -(1 / 4) y_ρ ∂̄_μ ∂̄_ν ∂̄_σ G^ρ(x, y)`
(Eq. (11)). -/
noncomputable def landsbergCurvature (μ ν σ : Fin 4) : ℝ :=
  -(1 / 4 : ℝ) * ∑ ρ : Fin 4, loweredVel F x y ρ * sprayThirdVelDeriv F x y ρ μ ν σ

/-- Definitional formula for `landsbergCurvature`. -/
theorem landsbergCurvature_def (μ ν σ : Fin 4) :
    landsbergCurvature F x y μ ν σ =
      -(1 / 4 : ℝ) * ∑ ρ : Fin 4, loweredVel F x y ρ * sprayThirdVelDeriv F x y ρ μ ν σ := by rfl

/-- Mean Landsberg curvature `S_σ(x, y) = g^{μν}(x, y) S_{σμν}(x, y)` (Sec. 2.3, line 219). -/
noncomputable def meanLandsbergCurvature (σ : Fin 4) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4,
    (FinslerGeometry.fundamentalMatrix (F x) y)⁻¹ μ ν * landsbergCurvature F x y σ μ ν

/-- Definitional formula for `meanLandsbergCurvature`. -/
theorem meanLandsbergCurvature_def (σ : Fin 4) :
    meanLandsbergCurvature F x y σ =
      ∑ μ : Fin 4, ∑ ν : Fin 4,
        (FinslerGeometry.fundamentalMatrix (F x) y)⁻¹ μ ν * landsbergCurvature F x y σ μ ν := by
  rfl

/-- A Finsler space is *Landsberg* at `(x, y)` when `S_{μνσ}(x, y) = 0` for all `μ, ν, σ`. -/
def IsLandsbergAt : Prop :=
  ∀ μ ν σ : Fin 4, landsbergCurvature F x y μ ν σ = 0

/-- Definitional formula for `IsLandsbergAt`. -/
theorem isLandsbergAt_def :
    IsLandsbergAt F x y = (∀ μ ν σ : Fin 4, landsbergCurvature F x y μ ν σ = 0) := by rfl

/-- Unfolding characterization of `IsLandsbergAt`. -/
@[simp, grind =]
theorem isLandsbergAt_iff {F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ}
    {x y : EuclideanSpace ℝ (Fin 4)} :
    IsLandsbergAt F x y ↔ ∀ μ ν σ : Fin 4, landsbergCurvature F x y μ ν σ = 0 := by rfl

/-- A Finsler space is *weakly Landsberg* at `(x, y)` when `S_σ(x, y) = 0` for all `σ`. -/
def IsWeaklyLandsbergAt : Prop :=
  ∀ σ : Fin 4, meanLandsbergCurvature F x y σ = 0

/-- Definitional formula for `IsWeaklyLandsbergAt`. -/
theorem isWeaklyLandsbergAt_def :
    IsWeaklyLandsbergAt F x y = (∀ σ : Fin 4, meanLandsbergCurvature F x y σ = 0) := by rfl

/-- Unfolding characterization of `IsWeaklyLandsbergAt`. -/
@[simp, grind =]
theorem isWeaklyLandsbergAt_iff {F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ}
    {x y : EuclideanSpace ℝ (Fin 4)} :
    IsWeaklyLandsbergAt F x y ↔ ∀ σ : Fin 4, meanLandsbergCurvature F x y σ = 0 := by rfl

/-- A Finsler space is a *unicorn* at `(x, y)` when it is Landsberg (`S_{μνσ} = 0`) but not
Berwald (`¬IsBerwaldAt F x y`) (Sec. 2.4, line 229). -/
def IsUnicornAt : Prop :=
  IsLandsbergAt F x y ∧ ¬IsBerwaldAt F x y

/-- Definitional formula for `IsUnicornAt`. -/
theorem isUnicornAt_def : IsUnicornAt F x y = (IsLandsbergAt F x y ∧ ¬IsBerwaldAt F x y) := by
  rfl

/-- Unfolding characterization of `IsUnicornAt`. -/
@[simp, grind =]
theorem isUnicornAt_iff {F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ}
    {x y : EuclideanSpace ℝ (Fin 4)} :
    IsUnicornAt F x y ↔ IsLandsbergAt F x y ∧ ¬IsBerwaldAt F x y := by rfl

/-- Every Berwald space is a Landsberg space (Sec. 2.3--2.4, lines 221 & 227). -/
theorem IsBerwaldAt.isLandsbergAt {F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ}
    {x y : EuclideanSpace ℝ (Fin 4)} (hB : IsBerwaldAt F x y) : IsLandsbergAt F x y := by
  rw [isLandsbergAt_iff]
  intro μ ν σ
  rw [landsbergCurvature_def]
  simp [isBerwaldAt_iff.mp hB]

/-- Every Landsberg space is a weakly Landsberg space (Sec. 2.3--2.4). -/
theorem IsLandsbergAt.isWeaklyLandsbergAt
    {F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ}
    {x y : EuclideanSpace ℝ (Fin 4)} (hL : IsLandsbergAt F x y) : IsWeaklyLandsbergAt F x y := by
  rw [isWeaklyLandsbergAt_iff]
  intro σ
  rw [meanLandsbergCurvature_def]
  simp [isLandsbergAt_iff.mp hL]

/-- If the geodesic spray `G^ρ(x, w)` is locally quadratic in `w` near `y` (as holds for every
pseudo-Riemannian metric `G^ρ(x, w) = Γ^ρ_{αβ}(x) w^α w^β`), then `F` is Berwald at `(x, y)`
(Sec. 2.3--2.4, lines 221 & 227). -/
theorem isBerwaldAt_of_quadratic_spray
    {F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ}
    {x y : EuclideanSpace ℝ (Fin 4)}
    (Γ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hG : ∀ ρ : Fin 4, ∀ᶠ w in 𝓝 y,
      geodesicSpray F x w ρ = ∑ α : Fin 4, ∑ β : Fin 4, Γ ρ α β * w α * w β) :
    IsBerwaldAt F x y := by
  rw [isBerwaldAt_iff]
  intro ρ μ ν σ
  let pL : Fin 4 → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := fun α ↦ EuclideanSpace.proj (𝕜 := ℝ) α
  let q : EuclideanSpace ℝ (Fin 4) → ℝ := fun w ↦ ∑ α : Fin 4, ∑ β : Fin 4, Γ ρ α β * w α * w β
  have hq_diff : ∀ w, HasFDerivAt q
      (∑ α : Fin 4, ∑ β : Fin 4,
        Γ ρ α β • ((w β) • pL α + (w α) • pL β)) w := by
    intro w
    have hterm : ∀ α β : Fin 4,
        HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 4) ↦ Γ ρ α β * z α * z β)
          (Γ ρ α β • ((w β) • pL α + (w α) • pL β)) w := by
      intro α β
      have hmul : HasFDerivAt (fun z ↦ pL α z * pL β z) ((w β) • pL α + (w α) • pL β) w := by
        convert ((pL α).hasFDerivAt (x := w)).mul ((pL β).hasFDerivAt (x := w)) using 1
        ext v
        simp only [pL, add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]
        ring
      convert hmul.const_smul (Γ ρ α β) using 1
      ext z
      simp only [pL, PiLp.proj_apply, Pi.smul_apply, smul_eq_mul]
      ring
    exact HasFDerivAt.fun_sum fun α _ ↦ HasFDerivAt.fun_sum fun β _ ↦ hterm α β
  have hp_single : ∀ α τ : Fin 4,
      pL α (EuclideanSpace.single τ (1 : ℝ)) = if α = τ then 1 else 0 := by
    intro α τ
    change (EuclideanSpace.single τ (1 : ℝ) : EuclideanSpace ℝ (Fin 4)) α =
      if α = τ then 1 else 0
    simp
  have hd1 : ∀ᶠ w in 𝓝 y,
      coordDerivY (fun z'' w₁ ↦ geodesicSpray F z'' w₁ ρ) σ x w =
        ∑ α : Fin 4, (Γ ρ α σ + Γ ρ σ α) * w α := by
    filter_upwards [eventually_eventually_nhds.mpr (hG ρ)] with w hw
    have heq : (fun w₁ ↦ geodesicSpray F x w₁ ρ) =ᶠ[𝓝 w] q := hw
    rw [coordDerivY_def, heq.fderiv_eq, (hq_diff w).fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, add_apply, hp_single, smul_eq_mul]
    calc
      ∑ x_1 : Fin 4, ∑ x_2 : Fin 4,
          Γ ρ x_1 x_2 * (w x_2 * (if x_1 = σ then 1 else 0) +
            w x_1 * (if x_2 = σ then 1 else 0)) =
        (∑ α : Fin 4, ∑ β : Fin 4, if α = σ then Γ ρ α β * w β else 0) +
          ∑ α : Fin 4, ∑ β : Fin 4, if β = σ then Γ ρ α β * w α else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        split_ifs <;> ring
      _ = (∑ β : Fin 4, Γ ρ σ β * w β) + ∑ α : Fin 4, Γ ρ α σ * w α := by
        congr 1
        · rw [Finset.sum_comm]
          simp
        · simp
      _ = ∑ α : Fin 4, (Γ ρ α σ + Γ ρ σ α) * w α := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        ring
  have hd2 : ∀ᶠ w in 𝓝 y,
      coordDerivY (fun z' w₂ ↦
        coordDerivY (fun z'' w₁ ↦ geodesicSpray F z'' w₁ ρ) σ z' w₂) ν x w =
        ∑ α : Fin 4, (Γ ρ α σ + Γ ρ σ α) * (if α = ν then 1 else 0) := by
    let lin : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
      ∑ α : Fin 4, (Γ ρ α σ + Γ ρ σ α) • pL α
    filter_upwards [eventually_eventually_nhds.mpr hd1] with w hw
    have heq : (fun w₂ ↦ coordDerivY (fun z'' w₁ ↦ geodesicSpray F z'' w₁ ρ) σ x w₂) =ᶠ[𝓝 w]
        fun w₂ ↦ lin w₂ := by
      filter_upwards [hw] with w₂ hw₂
      rw [hw₂]
      simp only [lin, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
      rfl
    rw [coordDerivY_def, heq.fderiv_eq, lin.fderiv]
    simp [lin, hp_single, smul_eq_mul]
  have hd3 : (fun w₃ ↦
      coordDerivY (fun z' w₂ ↦
        coordDerivY (fun z'' w₁ ↦ geodesicSpray F z'' w₁ ρ) σ z' w₂) ν x w₃) =ᶠ[𝓝 y]
      fun _ ↦ ∑ α : Fin 4, (Γ ρ α σ + Γ ρ σ α) * (if α = ν then 1 else 0) := hd2
  rw [sprayThirdVelDeriv_def, coordDerivY_def, hd3.fderiv_eq]
  simp

end BerwaldAndLandsberg

/-! ### 3. Pfeifer--Wohlfarth Vacuum Field Equations and Proposition 1 -/

section FieldEquations

variable (F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ)
  (x y : EuclideanSpace ℝ (Fin 4))

/-- Chern--Rund horizontal covariant derivative `∇_{δ_μ} θ_ν = δ_μ θ_ν - Γ^ρ_{νμ} θ_ρ` of a
covector field `θ_ν(x, y)`. -/
noncomputable def chernRundCovDerivCovector
    (θ : Fin 4 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ) (μ ν : Fin 4) : ℝ :=
  horizDeriv F x y (θ ν) μ - ∑ ρ : Fin 4, chernRundCoeff F x y ρ ν μ * θ ρ x y

/-- Definitional formula for `chernRundCovDerivCovector`. -/
theorem chernRundCovDerivCovector_def
    (θ : Fin 4 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ) (μ ν : Fin 4) :
    chernRundCovDerivCovector F x y θ μ ν =
      horizDeriv F x y (θ ν) μ - ∑ ρ : Fin 4, chernRundCoeff F x y ρ ν μ * θ ρ x y := by rfl

/-- Dynamical covariant derivative `θ̇_ν = y^ρ ∇_{δ_ρ} θ_ν` of a covector field `θ_ν(x, y)`
(Sec. 3, line 248). -/
noncomputable def dynamicalCovDerivCovector
    (θ : Fin 4 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ) (ν : Fin 4) : ℝ :=
  ∑ ρ : Fin 4, y ρ * chernRundCovDerivCovector F x y θ ρ ν

/-- Definitional formula for `dynamicalCovDerivCovector`. -/
theorem dynamicalCovDerivCovector_def
    (θ : Fin 4 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ) (ν : Fin 4) :
    dynamicalCovDerivCovector F x y θ ν =
      ∑ ρ : Fin 4, y ρ * chernRundCovDerivCovector F x y θ ρ ν := by rfl

/-- Left-hand side of Pfeifer and Wohlfarth's vacuum field equation (Eq. (12)):
`Ric - (F² / 3) g^{μν} R_{μν} - (F² / 3) g^{μν} (∂̄_μ Ṡ_ν - S_μ S_ν + ∇_{δ_μ} S_ν)`. -/
noncomputable def pfeiferWohlfarthVacuumLHS : ℝ :=
  let ginv := (FinslerGeometry.fundamentalMatrix (F x) y)⁻¹
  let S : Fin 4 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ :=
    fun ν z w ↦ meanLandsbergCurvature F z w ν
  let Sdot : Fin 4 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ :=
    fun ν z w ↦ dynamicalCovDerivCovector F z w S ν
  finslerRicciScalar F x y -
    (F x y ^ 2 / 3) * ∑ μ : Fin 4, ∑ ν : Fin 4, ginv μ ν * finslerRicciTensor F x y μ ν -
    (F x y ^ 2 / 3) * ∑ μ : Fin 4, ∑ ν : Fin 4, ginv μ ν *
      (coordDerivY (Sdot ν) μ x y - S μ x y * S ν x y + chernRundCovDerivCovector F x y S μ ν)

/-- Definitional formula for `pfeiferWohlfarthVacuumLHS`. -/
theorem pfeiferWohlfarthVacuumLHS_def :
    pfeiferWohlfarthVacuumLHS F x y =
      let ginv := (FinslerGeometry.fundamentalMatrix (F x) y)⁻¹
      let S : Fin 4 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ :=
        fun ν z w ↦ meanLandsbergCurvature F z w ν
      let Sdot : Fin 4 → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ :=
        fun ν z w ↦ dynamicalCovDerivCovector F z w S ν
      finslerRicciScalar F x y -
        (F x y ^ 2 / 3) * ∑ μ : Fin 4, ∑ ν : Fin 4, ginv μ ν * finslerRicciTensor F x y μ ν -
        (F x y ^ 2 / 3) * ∑ μ : Fin 4, ∑ ν : Fin 4, ginv μ ν *
          (coordDerivY (Sdot ν) μ x y - S μ x y * S ν x y +
            chernRundCovDerivCovector F x y S μ ν) := by rfl

/-- Left-hand side of the simplified weakly Landsberg vacuum field equation (Eq. (13)):
`Ric - (F² / 3) g^{μν} R_{μν}`. -/
noncomputable def weaklyLandsbergVacuumLHS : ℝ :=
  finslerRicciScalar F x y -
    (F x y ^ 2 / 3) * ∑ μ : Fin 4, ∑ ν : Fin 4,
      (FinslerGeometry.fundamentalMatrix (F x) y)⁻¹ μ ν * finslerRicciTensor F x y μ ν

/-- Definitional formula for `weaklyLandsbergVacuumLHS`. -/
theorem weaklyLandsbergVacuumLHS_def :
    weaklyLandsbergVacuumLHS F x y =
      finslerRicciScalar F x y -
        (F x y ^ 2 / 3) * ∑ μ : Fin 4, ∑ ν : Fin 4,
          (FinslerGeometry.fundamentalMatrix (F x) y)⁻¹ μ ν * finslerRicciTensor F x y μ ν := by
  rfl

/-- `F` solves Pfeifer and Wohlfarth's vacuum field equation (Eq. (12)) at `(x, y)`. -/
def IsPfeiferWohlfarthVacuumAt : Prop :=
  pfeiferWohlfarthVacuumLHS F x y = 0

/-- Definitional formula for `IsPfeiferWohlfarthVacuumAt`. -/
theorem isPfeiferWohlfarthVacuumAt_def :
    IsPfeiferWohlfarthVacuumAt F x y = (pfeiferWohlfarthVacuumLHS F x y = 0) := by rfl

/-- Unfolding characterization of `IsPfeiferWohlfarthVacuumAt`. -/
@[simp, grind =]
theorem isPfeiferWohlfarthVacuumAt_iff
    {F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ}
    {x y : EuclideanSpace ℝ (Fin 4)} :
    IsPfeiferWohlfarthVacuumAt F x y ↔ pfeiferWohlfarthVacuumLHS F x y = 0 := by rfl

/-- `F` solves the weakly Landsberg vacuum field equation (Eq. (13)) at `(x, y)`. -/
def IsWeaklyLandsbergVacuumAt : Prop :=
  weaklyLandsbergVacuumLHS F x y = 0

/-- Definitional formula for `IsWeaklyLandsbergVacuumAt`. -/
theorem isWeaklyLandsbergVacuumAt_def :
    IsWeaklyLandsbergVacuumAt F x y = (weaklyLandsbergVacuumLHS F x y = 0) := by rfl

/-- Unfolding characterization of `IsWeaklyLandsbergVacuumAt`. -/
@[simp, grind =]
theorem isWeaklyLandsbergVacuumAt_iff
    {F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ}
    {x y : EuclideanSpace ℝ (Fin 4)} :
    IsWeaklyLandsbergVacuumAt F x y ↔ weaklyLandsbergVacuumLHS F x y = 0 := by rfl

/-- For a weakly Landsberg space (`S_ν = 0` in a neighborhood of `(x, y)`), Pfeifer and
Wohlfarth's vacuum field equation (Eq. (12)) reduces to `Ric - (F² / 3) g^{μν} R_{μν} = 0`
(Eq. (13)). -/
theorem IsWeaklyLandsbergAt.pfeiferWohlfarthVacuumLHS_eq
    {F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ}
    {x y : EuclideanSpace ℝ (Fin 4)}
    (hS : ∀ᶠ p in 𝓝 (x, y), IsWeaklyLandsbergAt F p.1 p.2) :
    pfeiferWohlfarthVacuumLHS F x y = weaklyLandsbergVacuumLHS F x y := by
  obtain ⟨U, hUS, hU_open, hU_mem⟩ := mem_nhds_iff.mp hS
  obtain ⟨P, Q, hP_open, hQ_open, hxP, hyQ, hPQU⟩ := isOpen_prod_iff.mp hU_open x y hU_mem
  have hPQ : ∀ z ∈ P, ∀ w ∈ Q, ∀ α : Fin 4, meanLandsbergCurvature F z w α = 0 :=
    fun z hz w hw α ↦ isWeaklyLandsbergAt_iff.mp (hUS (hPQU (mk_mem_prod hz hw))) α
  have hcov : ∀ z ∈ P, ∀ w ∈ Q, ∀ μ ν : Fin 4,
      chernRundCovDerivCovector F z w (fun α z' w' ↦ meanLandsbergCurvature F z' w' α) μ ν = 0 := by
    intro z hz w hw μ ν
    have hdx : coordDerivX (fun z' w' ↦ meanLandsbergCurvature F z' w' ν) μ z w = 0 := by
      apply coordDerivX_eq_zero_of_eventually_zero
      filter_upwards [hP_open.mem_nhds hz] with z' hz' using hPQ z' hz' w hw ν
    have hdy : ∀ α : Fin 4,
        coordDerivY (fun z' w' ↦ meanLandsbergCurvature F z' w' ν) α z w = 0 := by
      intro α
      apply coordDerivY_eq_zero_of_eventually_zero
      filter_upwards [hQ_open.mem_nhds hw] with w' hw' using hPQ z hz w' hw' ν
    rw [chernRundCovDerivCovector_def, horizDeriv_def, hdx]
    simp [hdy, hPQ z hz w hw]
  have hSdot : ∀ μ ν : Fin 4,
      coordDerivY (fun z w ↦ dynamicalCovDerivCovector F z w
        (fun α z' w' ↦ meanLandsbergCurvature F z' w' α) ν) μ x y = 0 := by
    intro μ ν
    apply coordDerivY_eq_zero_of_eventually_zero
    filter_upwards [hQ_open.mem_nhds hyQ] with w hw
    simp [dynamicalCovDerivCovector_def, hcov x hxP w hw]
  rw [pfeiferWohlfarthVacuumLHS_def, weaklyLandsbergVacuumLHS_def]
  simp [hPQ x hxP y hyQ, hSdot, hcov x hxP y hyQ]

/-- **Proposition 1** (Sec. 3, lines 266--268): Any Ricci-flat (`Ric = 0` near `(x, y)`), weakly
Landsberg space solves Pfeifer and Wohlfarth's vacuum field equations (Eq. (12)). -/
theorem ricciFlat_weaklyLandsberg_solves_pfeiferWohlfarth
    {F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ}
    {x y : EuclideanSpace ℝ (Fin 4)}
    (hRic : ∀ᶠ w in 𝓝 y, IsRicciFlatAt F x w)
    (hS : ∀ᶠ p in 𝓝 (x, y), IsWeaklyLandsbergAt F p.1 p.2) :
    IsPfeiferWohlfarthVacuumAt F x y := by
  rw [isPfeiferWohlfarthVacuumAt_iff, IsWeaklyLandsbergAt.pfeiferWohlfarthVacuumLHS_eq hS,
    weaklyLandsbergVacuumLHS_def]
  have hRic_zero : ∀ᶠ w in 𝓝 y, finslerRicciScalar F x w = 0 := by
    filter_upwards [hRic] with w hw using isRicciFlatAt_iff.mp hw
  have hRic0 : finslerRicciScalar F x y = 0 := hRic_zero.self_of_nhds
  have hRmn : ∀ μ ν : Fin 4, finslerRicciTensor F x y μ ν = 0 :=
    finslerRicciTensor_eq_zero_of_eventually_ricci_zero F x y hRic_zero
  simp [hRic0, hRmn]

end FieldEquations

end Papers.arxiv_2306_00722

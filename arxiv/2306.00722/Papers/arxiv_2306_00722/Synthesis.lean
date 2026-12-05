module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sjors Heefer, Christian Pfeifer, Antonio
   Reggio, Andrea Fuster, "A Cosmological Unicorn Solution to Finsler Gravity", arXiv:2306.00722
   (v1), https://arxiv.org/abs/2306.00722v1, DOI: https://doi.org/10.1103/PhysRevD.108.064051.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00722.Cosmology
public import Papers.arxiv_2306_00722.Defs
public import Papers.arxiv_2306_00722.FundamentalTensor
public import Papers.arxiv_2306_00722.LightCone
public import Papers.arxiv_2306_00722.Signature
public import Papers.arxiv_2306_00722.UnicornMetrics
public import Papers.arxiv_2306_00722.UnicornProperty
public import Papers.arxiv_2306_00722.VacuumSolutions

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.ContDiff.Differentiable

/-!
# Synthesis, Structural Bridges, and Joint Non-Vacuity Witnesses

Cross-section synthesis and structural bridges for the formalization of Heefer, Pfeifer, Reggio,
and Fuster, *A Cosmological Unicorn Solution to Finsler Gravity* (`arXiv:2306.00722v1`), proved
strictly under standard Lean axioms.

## Main declarations

- **Sec. 2 structural bridges**: `geodesicSpray_eq_sum_nonlinearConnCoeff_mul`,
  `geodesicSpray_modifiedUnicornMetric_eq_sum_nonlinearConnCoeff_mul`,
  `finslerRicciScalar_eq_sum_finslerRicciTensor_mul`,
  `isRicciFlatAt_iff_finslerRicciTensor_zero_of_isPosHomogeneous`,
  `isRicciFlatAt_modifiedUnicornMetric_of_finslerRicciTensor_zero`,
  `eventually_isRicciFlatAt_modifiedUnicornMetric_iff`,
  `chernRundCoeff_eq_leviCivita_of_riemannian`, `sprayThirdVelDeriv_eq_two_mul_berwaldCurvature`,
  `isBerwaldAt_iff_berwaldCurvature_eq_zero`, `contDiffAt_three_sprayCoeff_modifiedUnicornMetric`,
  `berwaldCurvature_modifiedUnicornMetric_ne_zero`, `isBerwaldAt_of_riemannian_halfSq`,
  `isLandsbergAt_of_riemannian_halfSq`.
- **Full Pfeifer--Wohlfarth vacuum characterization (Eq. (12))**:
  `isPfeiferWohlfarthVacuumAt_vacuumUnicornMetric`,
  `isPfeiferWohlfarthVacuum_modifiedUnicornMetric_iff`,
  `isPfeiferWohlfarthVacuum_modifiedUnicornMetric_on_smoothDomain_iff`,
  `isWeaklyLandsbergVacuum_modifiedUnicornMetric_on_Ioo_iff`,
  `isPfeiferWohlfarthVacuum_modifiedUnicornMetric_on_Ioo_iff`.
- **Joint intended-domain witnesses**: `cosmologicalVacuumUnicorn_joint_witness`,
  `lorentzianVacuumUnicorn_joint_witness`.

## Source correspondence

- `Revision4__journal_proofs_corrections_.tex` (`arXiv:2306.00722v1`):
  - Sec. 2.1--2.4 (lines 174--228): Euler spray identity (Eq. (5)), Ricci flatness equivalence
    `Ric = 0 ↔ R_{μν} = 0` (line 194), Chern--Rund to Levi-Civita reduction (line 205),
    Berwald curvature equivalence (line 213), and `(pseudo-)Riemannian ⊂ Berwald ⊂ Landsberg`.
  - Sec. 3 & 4.3, Proposition 1 + Proposition 6 (lines 266--270, 513--530): full Eq. (12)
    Pfeifer--Wohlfarth vacuum characterization globally and on open intervals `Ioo a b`.
  - Sec. 4.2--4.4 integration: concrete joint witnesses on `cosmologicalSpatialForm` and
    `lorentzSpatialForm`.

## Formalization Notes

None (individual errata are isolated and documented in `Cosmology.lean`, `Signature.lean`,
`UnicornProperty.lean`, and `VacuumSolutions.lean`).
-/

public section

open Filter Set Matrix PaperLib
open scoped Topology ContDiff

namespace Papers.arxiv_2306_00722

/-! ### 1. Section 2 Structural Identities and Pseudo-Riemannian Bridges -/

section Section2Bridges

private lemma euclideanSpace_eq_sum_single (y : EuclideanSpace ℝ (Fin 4)) :
    y = ∑ ν : Fin 4, y ν • EuclideanSpace.single ν (1 : ℝ) := by
  ext μ
  simp [EuclideanSpace.single, Pi.single_apply]

private lemma single_coord_apply (μ ν : Fin 4) :
    (EuclideanSpace.single μ (1 : ℝ) : EuclideanSpace ℝ (Fin 4)) ν =
      if ν = μ then 1 else 0 := by
  simp [EuclideanSpace.single]

/-- **Eq. (5)** (Sec. 2.1, line 176): for any smooth Finsler metric on an open set `U`, the
geodesic spray satisfies `G^μ(x, y) = ∑ ν, N^μ_ν(x, y) y^ν` for `x ∈ U` and `y ≠ 0`. -/
theorem geodesicSpray_eq_sum_nonlinearConnCoeff_mul
    {F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 4))} (hU : IsOpen U)
    (hF : FinslerGeometry.IsSmoothFinslerMetricOn F U)
    {x y : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ U) (hy : y ≠ 0) (μ : Fin 4) :
    geodesicSpray F x y μ = ∑ ν : Fin 4, nonlinearConnCoeff F x y μ ν * y ν := by
  have heul := hF.nonlinearConn_apply_self hU hx hy
  have hcoord : FinslerGeometry.nonlinearConn F x y y μ = geodesicSpray F x y μ :=
    (congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v μ) heul).trans
      (by simp [geodesicSpray_def])
  have hsum : FinslerGeometry.nonlinearConn F x y y =
      ∑ ν : Fin 4, y ν • FinslerGeometry.nonlinearConn F x y (EuclideanSpace.single ν 1) := by
    conv_lhs => arg 2; rw [euclideanSpace_eq_sum_single y]
    simp only [map_sum, map_smul]
  rw [← hcoord, hsum]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun ν _ ↦ by
    rw [nonlinearConnCoeff_def, mul_comm (y ν)]

/-- **Eq. (5)** for `modifiedUnicornMetric f ϕ` on `unicornSmoothDomain ϕ`:
`G^μ(x, y) = ∑ ν, N^μ_ν(x, y) y^ν`. -/
theorem geodesicSpray_modifiedUnicornMetric_eq_sum_nonlinearConnCoeff_mul {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf_diff : DifferentiableAt ℝ f (x 0)) (hf : f (x 0) ≠ 0) (hϕ : ϕ.Nondegenerate)
    (hy : y ∈ unicornSmoothDomain ϕ) (μ : Fin 4) :
    geodesicSpray (modifiedUnicornMetric f ϕ) x y μ =
      ∑ ν : Fin 4, nonlinearConnCoeff (modifiedUnicornMetric f ϕ) x y μ ν * y ν := by
  have hϕy := (mem_unicornSmoothDomain_iff.mp hy).2.1
  have hC1 := sum_unicornSpatialGrad_mul_spatial hϕy
  rw [Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i ↦ ?_) μ
  · rw [geodesicSpray_modifiedUnicornMetric_zero hf_diff hf hϕ hy,
      nonlinearConnCoeff_modifiedUnicornMetric_zero_zero hf_diff hf hϕ hy]
    simp_rw [nonlinearConnCoeff_modifiedUnicornMetric_zero_succ hf_diff hf hϕ hy]
    have hsum : ∑ j : Fin 3,
          (-(deriv f (x 0) / f (x 0)) * unicornSignedRoot ϕ y * unicornSpatialGrad ϕ y j) *
            y j.succ =
        -(deriv f (x 0) / f (x 0)) * unicornSignedRoot ϕ y ^ 2 := by
      simp only [Fin.sum_univ_three] at hC1 ⊢
      linear_combination -(deriv f (x 0) / f (x 0)) * unicornSignedRoot ϕ y * hC1
    rw [hsum, unicornSignedRoot_sq]
    ring
  · rw [geodesicSpray_modifiedUnicornMetric_succ hf_diff hf hϕ hy i,
      nonlinearConnCoeff_modifiedUnicornMetric_succ_zero hf_diff hf hϕ hy i,
      unicornDenom_eq_abs_add_unicornSignedRoot]
    simp_rw [nonlinearConnCoeff_modifiedUnicornMetric_succ_succ hf_diff hf hϕ hy i]
    have hyi : ∑ j : Fin 3, (if i = j then (1 : ℝ) else 0) * y j.succ = y i.succ := by simp
    have hsum : ∑ j : Fin 3,
          (deriv f (x 0) / f (x 0)) *
            ((y 0 + Real.sign (y 0) * unicornSignedRoot ϕ y) * (if i = j then 1 else 0) +
              Real.sign (y 0) * y i.succ * unicornSpatialGrad ϕ y j) *
            y j.succ =
        (deriv f (x 0) / f (x 0)) *
          ((y 0 + Real.sign (y 0) * unicornSignedRoot ϕ y) * y i.succ +
            Real.sign (y 0) * y i.succ * unicornSignedRoot ϕ y) := by
      simp only [Fin.sum_univ_three] at hC1 hyi ⊢
      linear_combination
        (deriv f (x 0) / f (x 0)) * (y 0 + Real.sign (y 0) * unicornSignedRoot ϕ y) * hyi +
        (deriv f (x 0) / f (x 0)) * Real.sign (y 0) * y i.succ * hC1
    rw [hsum]
    have hsign_abs : Real.sign (y 0) * |y 0| = y 0 := by
      rcases lt_trichotomy (y 0) 0 with h | h0 | h
      · rw [Real.sign_of_neg h, abs_of_neg h]; ring
      · simp [h0]
      · rw [Real.sign_of_pos h, abs_of_pos h]; ring
    linear_combination 2 * (deriv f (x 0) / f (x 0)) * y i.succ * hsign_abs

/-- Euler homogeneity contraction `Ric(x, y) = ∑ μ ν, R_{μν}(x, y) y^μ y^ν` for any `C²`,
positively `2`-homogeneous Ricci scalar on an open positive cone `C` (Sec. 2.1, Eq. (8)). -/
theorem finslerRicciScalar_eq_sum_finslerRicciTensor_mul
    {F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin 4))} (hC_open : IsOpen C)
    (hC_cone : LorentzFinsler.IsPosCone C) {x y : EuclideanSpace ℝ (Fin 4)}
    (hR_cd : ContDiffOn ℝ 2 (finslerRicciScalar F x) C)
    (hR_hom : LorentzFinsler.IsPosHomogeneousOn 2 C (finslerRicciScalar F x)) (hy : y ∈ C) :
    finslerRicciScalar F x y =
      ∑ μ : Fin 4, ∑ ν : Fin 4, finslerRicciTensor F x y μ ν * y μ * y ν := by
  let R := finslerRicciScalar F x
  have hR_diff : DifferentiableOn ℝ R C := hR_cd.differentiableOn two_ne_zero
  have hdR_hom : LorentzFinsler.IsPosHomogeneousOn 1 C (fderiv ℝ R) := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using
      hR_hom.fderiv hC_open hC_cone hR_diff
  have hdR_diff : DifferentiableOn ℝ (fderiv ℝ R) C :=
    (hR_cd.fderiv_of_isOpen hC_open (m := 1) (by norm_num)).differentiableOn one_ne_zero
  have heul1 : fderiv ℝ R y y = 2 * R y := hR_hom.fderiv_apply_self_real hy
    ((hR_diff y hy).differentiableAt (hC_open.mem_nhds hy))
  have heul2 : fderiv ℝ (fderiv ℝ R) y y = fderiv ℝ R y := by
    simpa only [one_smul] using hdR_hom.fderiv_apply_self_of_isOpen hC_open hdR_diff hy
  let B := fderiv ℝ (fderiv ℝ R) y
  have hB_symm : IsSymmSndFDerivAt ℝ R y :=
    (hR_cd.contDiffAt (hC_open.mem_nhds hy)).isSymmSndFDerivAt (by norm_num)
  have hR_eq : ∀ μ ν : Fin 4,
      finslerRicciTensor F x y μ ν =
        (1 / 2 : ℝ) * B (EuclideanSpace.single μ 1) (EuclideanSpace.single ν 1) := by
    intro μ ν
    let pν : (EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single ν 1)
    have hdf : DifferentiableAt ℝ (fderiv ℝ R) y :=
      (hdR_diff y hy).differentiableAt (hC_open.mem_nhds hy)
    have hev : (fun w ↦ coordDerivY (finslerRicciScalar F) ν x w) =ᶠ[𝓝 y] pν ∘ fderiv ℝ R := by
      filter_upwards with w
      simp [coordDerivY_def, pν, R]
    rw [finslerRicciTensor_def, coordDerivY_def, hev.fderiv_eq,
      (pν.hasFDerivAt.comp y hdf.hasFDerivAt).fderiv]
    rfl
  have hbilin : B y y =
      ∑ μ : Fin 4, ∑ ν : Fin 4,
        B (EuclideanSpace.single μ 1) (EuclideanSpace.single ν 1) * y μ * y ν := by
    conv_lhs => rw [euclideanSpace_eq_sum_single y]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
    have hswap : B (EuclideanSpace.single ν 1) (EuclideanSpace.single μ 1) =
        B (EuclideanSpace.single μ 1) (EuclideanSpace.single ν 1) :=
      hB_symm.eq (EuclideanSpace.single ν 1) (EuclideanSpace.single μ 1)
    rw [hswap]; ring
  calc
    R y = (1 / 2 : ℝ) * (2 * R y) := by ring
    _ = (1 / 2 : ℝ) * B y y := by dsimp [B]; rw [← heul1, heul2]
    _ = ∑ μ : Fin 4, ∑ ν : Fin 4, finslerRicciTensor F x y μ ν * y μ * y ν := by
      rw [hbilin, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [hR_eq μ ν]; ring

/-- Equivalence `Ric = 0 ↔ R_{μν} = 0` on an open positive cone `C` for any `C²`, positively
`2`-homogeneous Ricci scalar (Sec. 2.1, line 194). -/
theorem isRicciFlatAt_iff_finslerRicciTensor_zero_of_isPosHomogeneous
    {F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ}
    {C : Set (EuclideanSpace ℝ (Fin 4))} (hC_open : IsOpen C)
    (hC_cone : LorentzFinsler.IsPosCone C) {x : EuclideanSpace ℝ (Fin 4)}
    (hR_cd : ContDiffOn ℝ 2 (finslerRicciScalar F x) C)
    (hR_hom : LorentzFinsler.IsPosHomogeneousOn 2 C (finslerRicciScalar F x)) :
    (∀ y ∈ C, IsRicciFlatAt F x y) ↔ ∀ y ∈ C, ∀ μ ν : Fin 4, finslerRicciTensor F x y μ ν = 0 := by
  constructor
  · intro hRic y hy μ ν
    refine finslerRicciTensor_eq_zero_of_eventually_ricci_zero F x y ?_ μ ν
    filter_upwards [hC_open.mem_nhds hy] with w hw
    exact isRicciFlatAt_iff.mp (hRic w hw)
  · intro hRmn y hy
    rw [isRicciFlatAt_iff, finslerRicciScalar_eq_sum_finslerRicciTensor_mul hC_open hC_cone
      hR_cd hR_hom hy]
    simp [hRmn y hy]

/-- On `unicornSmoothDomain ϕ`, vanishing of `finslerRicciTensor (modifiedUnicornMetric f ϕ) x y`
implies `IsRicciFlatAt (modifiedUnicornMetric f ϕ) x y` (from `R_{00} = -3 ∂₀² log |f|`). -/
theorem isRicciFlatAt_modifiedUnicornMetric_of_finslerRicciTensor_zero {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf_cd : ContDiffAt ℝ 2 f (x 0)) (hf : f (x 0) ≠ 0) (hϕ : ϕ.Nondegenerate)
    (hy : y ∈ unicornSmoothDomain ϕ)
    (hRmn : ∀ μ ν : Fin 4, finslerRicciTensor (modifiedUnicornMetric f ϕ) x y μ ν = 0) :
    IsRicciFlatAt (modifiedUnicornMetric f ϕ) x y := by
  have h00 := hRmn 0 0
  rw [finslerRicciTensor_modifiedUnicornMetric_zero_zero hf_cd hf hϕ hy] at h00
  have hlog : deriv (fun t ↦ deriv (fun s ↦ Real.log |f s|) t) (x 0) = 0 := by linarith
  rw [isRicciFlatAt_iff, finslerRicciScalar_modifiedUnicornMetric hf_cd hf hϕ hy, hlog]
  ring

/-- Local equivalence `Ric = 0 ↔ R_{μν} = 0` near `(x, y)` for `modifiedUnicornMetric f ϕ` on
`unicornSmoothDomain ϕ` (Sec. 2.1, line 194). -/
theorem eventually_isRicciFlatAt_modifiedUnicornMetric_iff {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf_cd : ContDiffAt ℝ 2 f (x 0)) (hf : f (x 0) ≠ 0) (hϕ : ϕ.Nondegenerate)
    (hy : y ∈ unicornSmoothDomain ϕ) :
    (∀ᶠ w in 𝓝 y, IsRicciFlatAt (modifiedUnicornMetric f ϕ) x w) ↔
      ∀ᶠ w in 𝓝 y, ∀ μ ν : Fin 4, finslerRicciTensor (modifiedUnicornMetric f ϕ) x w μ ν = 0 := by
  constructor
  · intro hRic
    filter_upwards [eventually_eventually_nhds.mpr hRic] with w hw
    intro μ ν
    exact finslerRicciTensor_eq_zero_of_eventually_ricci_zero _ x w
      (by filter_upwards [hw] with u hu using isRicciFlatAt_iff.mp hu) μ ν
  · intro hRmn
    filter_upwards [(isOpen_unicornSmoothDomain ϕ).mem_nhds hy, hRmn] with w hw hRw
    exact isRicciFlatAt_modifiedUnicornMetric_of_finslerRicciTensor_zero hf_cd hf hϕ hw hRw

/-- Reduction of the Chern--Rund connection to the Levi-Civita Christoffel symbols when
`fundamentalMatrix` agrees locally near `(x, y)` with a nondegenerate differentiable
(pseudo-)Riemannian metric `g` depending only on `x` (Sec. 2.2, line 205). -/
theorem chernRundCoeff_eq_leviCivita_of_riemannian
    {F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ}
    (g : EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℝ)
    {x y : EuclideanSpace ℝ (Fin 4)} (hg_det : (g x).det ≠ 0)
    (hg_diff : ∀ α β : Fin 4, DifferentiableAt ℝ (fun z ↦ g z α β) x)
    (hg : ∀ᶠ p in 𝓝 (x, y), ∀ μ ν : Fin 4,
      FinslerGeometry.fundamentalMatrix (F p.1) p.2 μ ν = g p.1 μ ν)
    (ρ μ ν : Fin 4) :
    chernRundCoeff F x y ρ μ ν =
      (1 / 2 : ℝ) * ∑ σ : Fin 4, (g x)⁻¹ ρ σ *
        (coordDerivX (fun z _ ↦ g z σ ν) μ x y +
         coordDerivX (fun z _ ↦ g z μ σ) ν x y -
         coordDerivX (fun z _ ↦ g z μ ν) σ x y) := by
  obtain ⟨U, hU_sub, hU_open, hxyU⟩ := mem_nhds_iff.mp hg
  obtain ⟨P, Q, hP_open, hQ_open, hxP, hyQ, hPQU⟩ := isOpen_prod_iff.mp hU_open x y hxyU
  have hPQ : ∀ z ∈ P, ∀ w ∈ Q, ∀ α β : Fin 4,
      FinslerGeometry.fundamentalMatrix (F z) w α β = g z α β :=
    fun z hz w hw α β ↦ hU_sub (hPQU (mk_mem_prod hz hw)) α β
  have hmat : FinslerGeometry.fundamentalMatrix (F x) y = g x := by
    ext α β; exact hPQ x hxP y hyQ α β
  have hinv : (FinslerGeometry.fundamentalMatrix (F x) y)⁻¹ = (g x)⁻¹ :=
    Matrix.inv_eq_right_inv
      (by rw [hmat, Matrix.mul_nonsing_inv (g x) (isUnit_iff_ne_zero.mpr hg_det)])
  have hhoriz : ∀ (α β τ : Fin 4),
      horizDeriv F x y (fun z w ↦ FinslerGeometry.fundamentalMatrix (F z) w α β) τ =
        coordDerivX (fun z _ ↦ g z α β) τ x y := fun α β τ ↦ by
    have hdx : coordDerivX (fun z w ↦ FinslerGeometry.fundamentalMatrix (F z) w α β) τ x y =
        coordDerivX (fun z _ ↦ g z α β) τ x y := by
      have hfd : HasFDerivAt (fun z ↦ FinslerGeometry.fundamentalMatrix (F z) y α β)
          (fderiv ℝ (fun z ↦ g z α β) x) x :=
        (hg_diff α β).hasFDerivAt.congr_of_eventuallyEq
          (Filter.Eventually.mono (hP_open.mem_nhds hxP) fun z hz ↦ hPQ z hz y hyQ α β)
      rw [coordDerivX_def, coordDerivX_def, hfd.fderiv]
    have hdy : ∀ η : Fin 4,
        coordDerivY (fun z w ↦ FinslerGeometry.fundamentalMatrix (F z) w α β) η x y = 0 :=
      fun η ↦ by
        have hcy :
            coordDerivY (fun z w ↦ FinslerGeometry.fundamentalMatrix (F z) w α β) η x y =
              coordDerivY (fun z _ ↦ g z α β) η x y :=
          coordDerivY_congr_nhds
            (Filter.Eventually.mono (hQ_open.mem_nhds hyQ) fun w hw ↦ hPQ x hxP w hw α β)
        rw [hcy]
        simp [coordDerivY_def]
    rw [horizDeriv_def, hdx]
    simp_rw [hdy]
    simp
  rw [chernRundCoeff_def, hinv]
  simp_rw [hhoriz]

/-- Exact bridge relating `sprayThirdVelDeriv` to `FinslerGeometry.berwaldCurvature` when
`sprayCoeff F x` is `C³` at `y`:
`∂̄_μ ∂̄_ν ∂̄_σ G^ρ(x, y) = 2 B(x, y)(e_μ, e_ν, e_σ)^ρ`. -/
theorem sprayThirdVelDeriv_eq_two_mul_berwaldCurvature
    {F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ}
    {x y : EuclideanSpace ℝ (Fin 4)}
    (hcd : ContDiffAt ℝ 3 (FinslerGeometry.sprayCoeff F x) y) (ρ μ ν σ : Fin 4) :
    sprayThirdVelDeriv F x y ρ μ ν σ =
      2 * FinslerGeometry.berwaldCurvature F x y
        (EuclideanSpace.single μ 1) (EuclideanSpace.single ν 1) (EuclideanSpace.single σ 1) ρ := by
  obtain ⟨U, hU_nhds, hU_cd⟩ := hcd.contDiffOn (m := 3) le_rfl (by simp)
  obtain ⟨V, hV_sub, hV_open, hyV⟩ := mem_nhds_iff.mp hU_nhds
  have hcd_V : ContDiffOn ℝ 3 (FinslerGeometry.sprayCoeff F x) V := hU_cd.mono hV_sub
  have hN_cd : ContDiffOn ℝ 2 (FinslerGeometry.nonlinearConn F x) V := by
    simpa only [funext (FinslerGeometry.nonlinearConn_def F x)] using
      hcd_V.fderiv_of_isOpen hV_open (m := 2) (by norm_num)
  have hB_cd : ContDiffOn ℝ 1 (FinslerGeometry.berwaldConn F x) V := by
    simpa only [funext (FinslerGeometry.berwaldConn_def F x)] using
      hN_cd.fderiv_of_isOpen hV_open (m := 1) (by norm_num)
  let pρ : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) ρ
  let ev₁ : (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) →L[ℝ] ℝ :=
    pρ.comp (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace.single σ 1))
  let ev₂ : (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ]
      EuclideanSpace ℝ (Fin 4)) →L[ℝ] ℝ :=
    ev₁.comp (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single ν 1))
  have hd1 : ∀ w ∈ V,
      coordDerivY (fun z'' w₁ ↦ geodesicSpray F z'' w₁ ρ) σ x w =
        2 * ev₁ (FinslerGeometry.nonlinearConn F x w) := fun w hw ↦ by
    have hdf : DifferentiableAt ℝ (FinslerGeometry.sprayCoeff F x) w :=
      ((hcd_V.differentiableOn (by norm_num)) w hw).differentiableAt (hV_open.mem_nhds hw)
    have h := nonlinearConnCoeff_eq_half_coordDerivY_geodesicSpray F x w hdf ρ σ
    rw [nonlinearConnCoeff_def] at h
    change ev₁ (FinslerGeometry.nonlinearConn F x w) = _ at h
    linarith
  have hd2 : ∀ w ∈ V,
      coordDerivY (fun z' w₂ ↦
        coordDerivY (fun z'' w₁ ↦ geodesicSpray F z'' w₁ ρ) σ z' w₂) ν x w =
        2 * ev₂ (FinslerGeometry.berwaldConn F x w) := fun w hw ↦ by
    have hdfN : DifferentiableAt ℝ (FinslerGeometry.nonlinearConn F x) w :=
      ((hN_cd.differentiableOn two_ne_zero) w hw).differentiableAt (hV_open.mem_nhds hw)
    have heq : (fun w₂ ↦ coordDerivY (fun z'' w₁ ↦ geodesicSpray F z'' w₁ ρ) σ x w₂) =ᶠ[𝓝 w]
        fun w₂ ↦ (2 : ℝ) * ev₁ (FinslerGeometry.nonlinearConn F x w₂) :=
      Filter.Eventually.mono (hV_open.mem_nhds hw) fun w₂ hw₂ ↦ hd1 w₂ hw₂
    have hd_ev : fderiv ℝ (fun w₂ ↦ (2 : ℝ) * ev₁ (FinslerGeometry.nonlinearConn F x w₂)) w =
        (2 : ℝ) • ev₁.comp (fderiv ℝ (FinslerGeometry.nonlinearConn F x) w) :=
      ((ev₁.hasFDerivAt.comp w hdfN.hasFDerivAt).const_mul (2 : ℝ)).fderiv
    rw [coordDerivY_def, heq.fderiv_eq, hd_ev]
    rfl
  have hdfB : DifferentiableAt ℝ (FinslerGeometry.berwaldConn F x) y :=
    ((hB_cd.differentiableOn one_ne_zero) y hyV).differentiableAt (hV_open.mem_nhds hyV)
  have heq2 : (fun w₃ ↦ coordDerivY (fun z' w₂ ↦
        coordDerivY (fun z'' w₁ ↦ geodesicSpray F z'' w₁ ρ) σ z' w₂) ν x w₃) =ᶠ[𝓝 y]
      fun w₃ ↦ (2 : ℝ) * ev₂ (FinslerGeometry.berwaldConn F x w₃) :=
    Filter.Eventually.mono (hV_open.mem_nhds hyV) fun w₃ hw₃ ↦ hd2 w₃ hw₃
  have hd_ev2 : fderiv ℝ (fun w₃ ↦ (2 : ℝ) * ev₂ (FinslerGeometry.berwaldConn F x w₃)) y =
      (2 : ℝ) • ev₂.comp (fderiv ℝ (FinslerGeometry.berwaldConn F x) y) :=
    ((ev₂.hasFDerivAt.comp y hdfB.hasFDerivAt).const_mul (2 : ℝ)).fderiv
  rw [sprayThirdVelDeriv_def, coordDerivY_def, heq2.fderiv_eq, hd_ev2]
  rfl

/-- Bridge characterizing `IsBerwaldAt F x y` by vanishing of `FinslerGeometry.berwaldCurvature`
when `sprayCoeff F x` is `C³` at `y` (Sec. 2.3, line 213). -/
theorem isBerwaldAt_iff_berwaldCurvature_eq_zero
    {F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ}
    {x y : EuclideanSpace ℝ (Fin 4)}
    (hcd : ContDiffAt ℝ 3 (FinslerGeometry.sprayCoeff F x) y) :
    IsBerwaldAt F x y ↔ FinslerGeometry.berwaldCurvature F x y = 0 := by
  rw [isBerwaldAt_iff]
  constructor
  · intro hB
    ext u v w ρ
    rw [zero_apply, zero_apply, zero_apply, PiLp.zero_apply]
    conv_lhs =>
      rw [euclideanSpace_eq_sum_single u, euclideanSpace_eq_sum_single v,
        euclideanSpace_eq_sum_single w]
    simp only [map_sum, map_smul, sum_apply, smul_apply, WithLp.ofLp_sum, Finset.sum_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun σ _ ↦ mul_eq_zero_of_right _
      (Finset.sum_eq_zero fun ν _ ↦ mul_eq_zero_of_right _
        (Finset.sum_eq_zero fun μ _ ↦ ?_))
    have h0 := hB ρ μ ν σ
    rw [sprayThirdVelDeriv_eq_two_mul_berwaldCurvature hcd ρ μ ν σ] at h0
    have hb0 : FinslerGeometry.berwaldCurvature F x y (EuclideanSpace.single μ 1)
        (EuclideanSpace.single ν 1) (EuclideanSpace.single σ 1) ρ = 0 := by linarith
    exact mul_eq_zero_of_right _ hb0
  · intro hB ρ μ ν σ
    rw [sprayThirdVelDeriv_eq_two_mul_berwaldCurvature hcd ρ μ ν σ, hB]
    simp

/-- `FinslerGeometry.sprayCoeff (modifiedUnicornMetric f ϕ) x` is `C³` (in fact smooth) at every
velocity `y ∈ unicornSmoothDomain ϕ`. -/
theorem contDiffAt_three_sprayCoeff_modifiedUnicornMetric {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf_diff : DifferentiableAt ℝ f (x 0)) (hf : f (x 0) ≠ 0) (hϕ : ϕ.Nondegenerate)
    (hy : y ∈ unicornSmoothDomain ϕ) :
    ContDiffAt ℝ 3 (FinslerGeometry.sprayCoeff (modifiedUnicornMetric f ϕ) x) y := by
  rcases mem_unicornSmoothDomain_iff.mp hy with ⟨hy0, hϕy, _⟩
  let ε := Real.sign (ϕ (spatialVec y))
  let σ := Real.sign (y 0)
  have hεϕ_pos : 0 < ε * ϕ (spatialVec y) := by
    rcases lt_or_gt_of_ne hϕy with hneg | hpos
    · have : ε = -1 := Real.sign_of_neg hneg
      rw [this]; nlinarith
    · have : ε = 1 := Real.sign_of_pos hpos
      rw [this]; nlinarith
  have hproj_cd : ∀ α : Fin 4, ContDiffAt ℝ 3 (fun w : EuclideanSpace ℝ (Fin 4) ↦ w α) y :=
    fun α ↦ ((EuclideanSpace.proj (𝕜 := ℝ) α).contDiff (𝕜 := ℝ)).contDiffAt
  have hquad_cd : ContDiffAt ℝ 3 (fun w : EuclideanSpace ℝ (Fin 4) ↦ ϕ (spatialVec w)) y := by
    have hrep : (fun w : EuclideanSpace ℝ (Fin 4) ↦ ϕ (spatialVec w)) = fun w ↦
        ∑ i : Fin 3, ∑ j : Fin 3, spatialQuadMatrix ϕ i j * w i.succ * w j.succ := by
      ext w; simpa [spatialVec_apply] using quad_eq_sum_spatialQuadMatrix ϕ (spatialVec w)
    rw [hrep]
    exact ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦
      ((contDiffAt_const.mul (hproj_cd i.succ)).mul (hproj_cd j.succ))
  have hs_cd : ContDiffAt ℝ 3 (unicornSignedRoot ϕ) y := by
    have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin 4) ↦ ϕ (spatialVec w)) :=
      (continuous_quadraticForm_fin3 ϕ).comp continuous_spatialVec
    have hsign : ∀ᶠ w in 𝓝 y, Real.sign (ϕ (spatialVec w)) = ε := by
      rcases lt_or_gt_of_ne hϕy with hneg | hpos
      · filter_upwards [(isOpen_gt' (0 : ℝ)).preimage hcont |>.mem_nhds hneg] with w hw
        rw [Real.sign_of_neg hw]; exact (Real.sign_of_neg hneg).symm
      · filter_upwards [(isOpen_lt' (0 : ℝ)).preimage hcont |>.mem_nhds hpos] with w hw
        rw [Real.sign_of_pos hw]; exact (Real.sign_of_pos hpos).symm
    have heqs : unicornSignedRoot ϕ =ᶠ[𝓝 y] fun w ↦ ε * Real.sqrt (ε * ϕ (spatialVec w)) := by
      filter_upwards [hsign] with w hw
      have hmul : ε * ϕ (spatialVec w) = |ϕ (spatialVec w)| := by
        rw [← hw]
        rcases lt_trichotomy (ϕ (spatialVec w)) 0 with h | h0 | h
        · rw [Real.sign_of_neg h, abs_of_neg h]; ring
        · simp [h0]
        · rw [Real.sign_of_pos h, abs_of_pos h]; ring
      rw [unicornSignedRoot_def, hw, hmul]
    exact (contDiffAt_const.mul ((Real.contDiffAt_sqrt hεϕ_pos.ne').comp y
      (contDiffAt_const.mul hquad_cd))).congr_of_eventuallyEq heqs
  have hsign0 : ∀ᶠ w in 𝓝 y, Real.sign (w 0) = σ := by
    have hcont0 : Continuous (fun w : EuclideanSpace ℝ (Fin 4) ↦ w 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous
    rcases lt_or_gt_of_ne hy0 with hneg | hpos
    · filter_upwards [(isOpen_gt' (0 : ℝ)).preimage hcont0 |>.mem_nhds hneg] with w hw
      rw [Real.sign_of_neg hw]; exact (Real.sign_of_neg hneg).symm
    · filter_upwards [(isOpen_lt' (0 : ℝ)).preimage hcont0 |>.mem_nhds hpos] with w hw
      rw [Real.sign_of_pos hw]; exact (Real.sign_of_pos hpos).symm
  let g_loc : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun w ↦
    ((1 / 2 : ℝ) * (deriv f (x 0) / f (x 0)) * (w 0 ^ 2 - unicornSignedRoot ϕ w ^ 2)) •
        EuclideanSpace.single 0 (1 : ℝ) +
      ∑ i : Fin 3,
        ((deriv f (x 0) / f (x 0)) * (w 0 + σ * unicornSignedRoot ϕ w) * w i.succ) •
          EuclideanSpace.single i.succ (1 : ℝ)
  have hg_cd : ContDiffAt ℝ 3 g_loc y := by
    have h0 : ContDiffAt ℝ 3 (fun w ↦ (1 / 2 : ℝ) * (deriv f (x 0) / f (x 0)) *
        (w 0 ^ 2 - unicornSignedRoot ϕ w ^ 2)) y :=
      contDiffAt_const.mul (((hproj_cd 0).pow 2).sub (hs_cd.pow 2))
    have hs : ∀ i : Fin 3, ContDiffAt ℝ 3 (fun w ↦ (deriv f (x 0) / f (x 0)) *
        (w 0 + σ * unicornSignedRoot ϕ w) * w i.succ) y := fun i ↦
      (contDiffAt_const.mul ((hproj_cd 0).add (contDiffAt_const.mul hs_cd))).mul
        (hproj_cd i.succ)
    exact (h0.smul contDiffAt_const).add
      (ContDiffAt.sum fun i _ ↦ (hs i).smul contDiffAt_const)
  have heq : FinslerGeometry.sprayCoeff (modifiedUnicornMetric f ϕ) x =ᶠ[𝓝 y] g_loc := by
    filter_upwards [(isOpen_unicornSmoothDomain ϕ).mem_nhds hy, hsign0] with w hw hsw0
    ext μ
    have hsp0 : FinslerGeometry.sprayCoeff (modifiedUnicornMetric f ϕ) x w 0 =
        (1 / 2 : ℝ) * (w 0 ^ 2 - unicornSignedRoot ϕ w ^ 2) * (deriv f (x 0) / f (x 0)) := by
      have hg0 := geodesicSpray_modifiedUnicornMetric_zero hf_diff hf hϕ hw
      rw [geodesicSpray_def, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hg0
      rw [unicornSignedRoot_sq]; linarith
    have hsps : ∀ i : Fin 3, FinslerGeometry.sprayCoeff (modifiedUnicornMetric f ϕ) x w i.succ =
        (deriv f (x 0) / f (x 0)) * (w 0 + σ * unicornSignedRoot ϕ w) * w i.succ := fun i ↦ by
      have hgi := geodesicSpray_modifiedUnicornMetric_succ hf_diff hf hϕ hw i
      rw [geodesicSpray_def, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        unicornDenom_eq_abs_add_unicornSignedRoot] at hgi
      have hw0_abs : |w 0| * Real.sign (w 0) = w 0 := by
        rcases lt_trichotomy (w 0) 0 with h | h0 | h
        · rw [abs_of_neg h, Real.sign_of_neg h]; ring
        · simp [h0]
        · rw [abs_of_pos h, Real.sign_of_pos h]; ring
      rw [← hsw0]
      linear_combination (1 / 2 : ℝ) * hgi + (deriv f (x 0) / f (x 0)) * w i.succ * hw0_abs
    refine Fin.cases ?_ (fun i ↦ ?_) μ
    · simp only [g_loc, PiLp.add_apply, WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_sum,
        Finset.sum_apply, smul_eq_mul, hsp0]
      rw [Fin.sum_univ_three]
      simp [EuclideanSpace.single]
      ring
    · simp only [g_loc, PiLp.add_apply, WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_sum,
        Finset.sum_apply, smul_eq_mul, hsps i]
      rw [Fin.sum_univ_three]
      fin_cases i <;> simp [EuclideanSpace.single]
  exact hg_cd.congr_of_eventuallyEq heq

/-- When `deriv f (x 0) ≠ 0`, `FinslerGeometry.berwaldCurvature (modifiedUnicornMetric f ϕ) x y` is
nonzero at every `y ∈ unicornSmoothDomain ϕ` (Sec. 2.3 & Sec. 4.3). -/
theorem berwaldCurvature_modifiedUnicornMetric_ne_zero {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf_diff : DifferentiableAt ℝ f (x 0)) (hf : f (x 0) ≠ 0) (hderiv : deriv f (x 0) ≠ 0)
    (hϕ : ϕ.Nondegenerate) (hy : y ∈ unicornSmoothDomain ϕ) :
    FinslerGeometry.berwaldCurvature (modifiedUnicornMetric f ϕ) x y ≠ 0 := by
  intro h0
  have hB := (isBerwaldAt_iff_berwaldCurvature_eq_zero
    (contDiffAt_three_sprayCoeff_modifiedUnicornMetric hf_diff hf hϕ hy)).mpr h0
  exact not_isBerwaldAt_modifiedUnicornMetric hf_diff hf hderiv hϕ hy hB

/-- Any nondegenerate (pseudo-)Riemannian metric (`(g x).det ≠ 0`) whose local squared energy
near `(x, y)` is a symmetric `x`-dependent quadratic form
`halfSq (F z) w = (1/2) g_{αβ}(z) w^α w^β` has a quadratic geodesic spray and is therefore
Berwald at `(x, y)` (Sec. 2.3--2.4, lines 221 & 227). -/
theorem isBerwaldAt_of_riemannian_halfSq
    {F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ}
    (g : EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℝ)
    {x y : EuclideanSpace ℝ (Fin 4)} (hg_symm : ∀ z, (g z).IsSymm)
    (hg_det : (g x).det ≠ 0)
    (hg_diff : ∀ α β : Fin 4, DifferentiableAt ℝ (fun z ↦ g z α β) x)
    (hF : ∀ᶠ p in 𝓝 (x, y), FinslerGeometry.halfSq (F p.1) p.2 =
      (1 / 2 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4, g p.1 α β * p.2 α * p.2 β) :
    IsBerwaldAt F x y := by
  obtain ⟨U, hU_sub, hU_open, hxyU⟩ := mem_nhds_iff.mp hF
  obtain ⟨P, Q, hP_open, hQ_open, hxP, hyQ, hPQU⟩ := isOpen_prod_iff.mp hU_open x y hxyU
  have hPQ : ∀ z ∈ P, ∀ w ∈ Q, FinslerGeometry.halfSq (F z) w =
      (1 / 2 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4, g z α β * w α * w β :=
    fun z hz w hw ↦ hU_sub (hPQU (mk_mem_prod hz hw))
  let pL : Fin 4 → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := fun α ↦ EuclideanSpace.proj (𝕜 := ℝ) α
  let velQuad :
      EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    fun z w ↦ ∑ α : Fin 4, (∑ β : Fin 4, g z α β * w β) • pL α
  have hvel_at : ∀ z ∈ P, ∀ w ∈ Q, HasFDerivAt (FinslerGeometry.halfSq (F z)) (velQuad z w) w := by
    intro z hz w hw
    have hq_diff : HasFDerivAt
        (fun u : EuclideanSpace ℝ (Fin 4) ↦
          (1 / 2 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4, g z α β * u α * u β)
        (velQuad z w) w := by
      have hterm : ∀ α β : Fin 4,
          HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 4) ↦ g z α β * u α * u β)
            (g z α β • (w β • pL α + w α • pL β)) w := fun α β ↦ by
        have hmul : HasFDerivAt (fun u ↦ pL α u * pL β u) (w β • pL α + w α • pL β) w := by
          convert ((pL α).hasFDerivAt (x := w)).mul ((pL β).hasFDerivAt (x := w)) using 1
          ext v; simp [pL]; ring
        convert hmul.const_smul (g z α β) using 1
        ext v; simp [pL]; ring
      have hsum := (HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 4))) fun α _ ↦
        HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 4))) fun β _ ↦
          hterm α β).const_smul (1 / 2 : ℝ)
      convert hsum using 1
      ext v
      simp only [velQuad, FunLike.coe_smul, Pi.smul_apply, add_apply, pL, PiLp.proj_apply,
        smul_eq_mul, Fin.sum_univ_four]
      have hs : ∀ α β : Fin 4, g z β α = g z α β := fun α β ↦ Matrix.IsSymm.apply (hg_symm z) α β
      rw [hs 1 0, hs 2 0, hs 3 0, hs 2 1, hs 3 1, hs 3 2]
      ring
    refine hq_diff.congr_of_eventuallyEq ?_
    filter_upwards [hQ_open.mem_nhds hw] with u hu
    exact hPQ z hz u hu
  have hfm_at : ∀ w ∈ Q, FinslerGeometry.fundamentalMatrix (F x) w = g x := fun w hw ↦ by
    have heq_vel : fderiv ℝ (FinslerGeometry.halfSq (F x)) =ᶠ[𝓝 w] velQuad x :=
      Filter.Eventually.mono (hQ_open.mem_nhds hw) fun u hu ↦ (hvel_at x hxP u hu).fderiv
    have hvel_d : HasFDerivAt (velQuad x)
        (∑ α : Fin 4, ∑ β : Fin 4, (g x α β • pL β).smulRight (pL α)) w := by
      have hterm : ∀ α : Fin 4, HasFDerivAt
          (fun u : EuclideanSpace ℝ (Fin 4) ↦ (∑ β : Fin 4, g x α β * u β) • pL α)
          (∑ β : Fin 4, (g x α β • pL β).smulRight (pL α)) w := fun α ↦ by
        have hlin : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 4) ↦ ∑ β : Fin 4, g x α β * u β)
            (∑ β : Fin 4, g x α β • pL β) w :=
          HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 4))) fun β _ ↦
            ((pL β).hasFDerivAt (x := w)).const_smul (g x α β)
        convert hlin.smul_const (pL α) using 1
        ext u v
        simp only [ContinuousLinearMap.smulRight_apply, FunLike.coe_sum, Finset.sum_apply,
          FunLike.coe_smul, Pi.smul_apply, pL, PiLp.proj_apply, smul_eq_mul]
        rw [Finset.sum_mul]
      exact HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 4))) fun α _ ↦ hterm α
    have hf2 := heq_vel.hasFDerivAt_iff.mpr hvel_d
    ext μ ν
    rw [FinslerGeometry.fundamentalMatrix_apply, FinslerGeometry.fundamentalTensor_apply,
      hf2.fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
      FunLike.coe_smul, Pi.smul_apply, pL, PiLp.proj_apply, single_coord_apply, smul_eq_mul]
    simp [Matrix.IsSymm.apply (hg_symm x) ν μ]
  let Γ : Fin 4 → Fin 4 → Fin 4 → ℝ := fun ρ α β ↦
    (1 / 2 : ℝ) * ∑ σ : Fin 4, (g x)⁻¹ ρ σ *
      (coordDerivX (fun z _ ↦ g z σ α) β x y +
       coordDerivX (fun z _ ↦ g z σ β) α x y -
       coordDerivX (fun z _ ↦ g z α β) σ x y)
  refine isBerwaldAt_of_quadratic_spray Γ fun ρ ↦ ?_
  filter_upwards [hQ_open.mem_nhds hyQ] with w hw
  have hpos_d : ∀ σ : Fin 4,
      FinslerGeometry.posDerivHalfSq F x w (EuclideanSpace.single σ 1) =
        (1 / 2 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4,
          coordDerivX (fun z _ ↦ g z α β) σ x y * w α * w β := fun σ ↦ by
    have heq_pos : (fun z ↦ FinslerGeometry.halfSq (F z) w) =ᶠ[𝓝 x]
        fun z ↦ (1 / 2 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4, g z α β * w α * w β :=
      Filter.Eventually.mono (hP_open.mem_nhds hxP) fun z hz ↦ hPQ z hz w hw
    have hd_pos : HasFDerivAt
        (fun z ↦ (1 / 2 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4, g z α β * w α * w β)
        ((1 / 2 : ℝ) • ∑ α : Fin 4, ∑ β : Fin 4,
          (w α * w β) • fderiv ℝ (fun z ↦ g z α β) x) x := by
      have hterm : ∀ α β : Fin 4,
          HasFDerivAt (fun z ↦ g z α β * w α * w β)
            ((w α * w β) • fderiv ℝ (fun z ↦ g z α β) x) x := fun α β ↦ by
        convert ((hg_diff α β).hasFDerivAt.mul_const (w α * w β)) using 1
        ext z; ring
      exact (HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 4))) fun α _ ↦
        HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 4))) fun β _ ↦
          hterm α β).const_smul (1 / 2 : ℝ)
    rw [FinslerGeometry.posDerivHalfSq_apply, heq_pos.fderiv_eq, hd_pos.fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul,
      coordDerivX_def]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
  have hvel_x : ∀ σ : Fin 4,
      fderiv ℝ (fun z ↦ FinslerGeometry.velDerivHalfSq F z w) x w (EuclideanSpace.single σ 1) =
        ∑ α : Fin 4, ∑ β : Fin 4, coordDerivX (fun z _ ↦ g z σ β) α x y * w α * w β := fun σ ↦ by
    have heq_v : (fun z ↦ FinslerGeometry.velDerivHalfSq F z w) =ᶠ[𝓝 x] fun z ↦ velQuad z w :=
      Filter.Eventually.mono (hP_open.mem_nhds hxP) fun z hz ↦ (hvel_at z hz w hw).fderiv
    have hd_vel : HasFDerivAt (fun z ↦ velQuad z w)
        (∑ α : Fin 4, ∑ β : Fin 4, (w β • fderiv ℝ (fun z ↦ g z α β) x).smulRight (pL α)) x := by
      have hterm : ∀ α : Fin 4, HasFDerivAt
          (fun z ↦ (∑ β : Fin 4, g z α β * w β) • pL α)
          (∑ β : Fin 4, (w β • fderiv ℝ (fun z ↦ g z α β) x).smulRight (pL α)) x := fun α ↦ by
        have hs : HasFDerivAt (fun z ↦ ∑ β : Fin 4, g z α β * w β)
            (∑ β : Fin 4, w β • fderiv ℝ (fun z ↦ g z α β) x) x :=
          HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 4))) fun β _ ↦
            (hg_diff α β).hasFDerivAt.mul_const (w β)
        convert hs.smul_const (pL α) using 1
        ext z v
        simp only [ContinuousLinearMap.smulRight_apply, FunLike.coe_sum, Finset.sum_apply,
          FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_mul]
      exact HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 4))) fun α _ ↦ hterm α
    have hsum_eval :
        (∑ α : Fin 4, ∑ β : Fin 4,
          (w β • fderiv ℝ (fun z ↦ g z α β) x).smulRight (pL α)) w (EuclideanSpace.single σ 1) =
          ∑ β : Fin 4, w β * fderiv ℝ (fun z ↦ g z σ β) x w := by
      simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
        FunLike.coe_smul, Pi.smul_apply, pL, PiLp.proj_apply, single_coord_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      simp
    rw [heq_v.fderiv_eq, hd_vel.fderiv, hsum_eval]
    have hdw : ∀ β : Fin 4, fderiv ℝ (fun z ↦ g z σ β) x w =
        ∑ α : Fin 4, w α * coordDerivX (fun z _ ↦ g z σ β) α x y := fun β ↦ by
      conv_lhs => rw [euclideanSpace_eq_sum_single w]
      simp [coordDerivX_def]
    simp_rw [hdw, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
  have hsymm_x : ∀ σ : Fin 4,
      (∑ α : Fin 4, ∑ β : Fin 4, coordDerivX (fun z _ ↦ g z σ β) α x y * w α * w β) -
        (1 / 2 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4,
          coordDerivX (fun z _ ↦ g z α β) σ x y * w α * w β =
      ∑ α : Fin 4, ∑ β : Fin 4, (1 / 2 : ℝ) *
        (coordDerivX (fun z _ ↦ g z σ α) β x y +
         coordDerivX (fun z _ ↦ g z σ β) α x y -
         coordDerivX (fun z _ ↦ g z α β) σ x y) * w α * w β := fun σ ↦ by
    have hsw : (∑ α : Fin 4, ∑ β : Fin 4,
          coordDerivX (fun z _ ↦ g z σ α) β x y * w α * w β) =
        ∑ α : Fin 4, ∑ β : Fin 4,
          coordDerivX (fun z _ ↦ g z σ β) α x y * w α * w β := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦ by ring
    calc
      (∑ α : Fin 4, ∑ β : Fin 4, coordDerivX (fun z _ ↦ g z σ β) α x y * w α * w β) -
          (1 / 2 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4,
            coordDerivX (fun z _ ↦ g z α β) σ x y * w α * w β
        = (1 / 2 : ℝ) * ((∑ α : Fin 4, ∑ β : Fin 4,
              coordDerivX (fun z _ ↦ g z σ α) β x y * w α * w β) +
            (∑ α : Fin 4, ∑ β : Fin 4,
              coordDerivX (fun z _ ↦ g z σ β) α x y * w α * w β) -
            ∑ α : Fin 4, ∑ β : Fin 4,
              coordDerivX (fun z _ ↦ g z α β) σ x y * w α * w β) := by
          rw [hsw]; ring
      _ = ∑ α : Fin 4, ∑ β : Fin 4, (1 / 2 : ℝ) *
            (coordDerivX (fun z _ ↦ g z σ α) β x y +
             coordDerivX (fun z _ ↦ g z σ β) α x y -
             coordDerivX (fun z _ ↦ g z α β) σ x y) * w α * w β := by
          simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring
  have hinv : (FinslerGeometry.fundamentalMatrix (F x) w)⁻¹ = (g x)⁻¹ :=
    Matrix.inv_eq_right_inv
      (by rw [hfm_at w hw, Matrix.mul_nonsing_inv (g x) (isUnit_iff_ne_zero.mpr hg_det)])
  rw [geodesicSpray_apply, hinv]
  simp only [FinslerGeometry.sprayRHS_apply, hvel_x, hpos_d, Γ]
  simp_rw [hsymm_x, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ ↦ by ring

/-- Every nondegenerate (pseudo-)Riemannian metric (`(g x).det ≠ 0`) whose local squared energy
near `(x, y)` is a symmetric `x`-dependent quadratic form is Landsberg at `(x, y)`
(Sec. 2.3--2.4, line 221). -/
theorem isLandsbergAt_of_riemannian_halfSq
    {F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ}
    (g : EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℝ)
    {x y : EuclideanSpace ℝ (Fin 4)} (hg_symm : ∀ z, (g z).IsSymm)
    (hg_det : (g x).det ≠ 0)
    (hg_diff : ∀ α β : Fin 4, DifferentiableAt ℝ (fun z ↦ g z α β) x)
    (hF : ∀ᶠ p in 𝓝 (x, y), FinslerGeometry.halfSq (F p.1) p.2 =
      (1 / 2 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4, g p.1 α β * p.2 α * p.2 β) :
    IsLandsbergAt F x y :=
  (isBerwaldAt_of_riemannian_halfSq g hg_symm hg_det hg_diff hF).isLandsbergAt

/-- Non-vacuity witness instantiating the three Section 2 pseudo-Riemannian bridges on the
nondegenerate indefinite Minkowski metric of signature `(+, -, -, -)` at `x = 0`,
`y = (2, 1, 0, 0)`. -/
example :
    let g : EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℝ :=
      fun _ ↦ Matrix.diagonal ![1, -1, -1, -1]
    let F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → ℝ :=
      fun _ w ↦ Real.sqrt (w 0 ^ 2 - w 1 ^ 2 - w 2 ^ 2 - w 3 ^ 2)
    let x : EuclideanSpace ℝ (Fin 4) := 0
    let y : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![2, 1, 0, 0]
    (g x).det = -1 ∧
      sigPos (g x).toQuadraticForm' = 1 ∧
      sigNeg (g x).toQuadraticForm' = 3 ∧
      (∀ ρ μ ν : Fin 4, chernRundCoeff F x y ρ μ ν =
        (1 / 2 : ℝ) * ∑ σ : Fin 4, (g x)⁻¹ ρ σ *
          (coordDerivX (fun z _ ↦ g z σ ν) μ x y +
           coordDerivX (fun z _ ↦ g z μ σ) ν x y -
           coordDerivX (fun z _ ↦ g z μ ν) σ x y)) ∧
      IsBerwaldAt F x y ∧
      IsLandsbergAt F x y := by
  intro g F x y
  let q : EuclideanSpace ℝ (Fin 4) → ℝ := fun w ↦ w 0 ^ 2 - w 1 ^ 2 - w 2 ^ 2 - w 3 ^ 2
  have hq_cont : Continuous q := by
    dsimp only [q]; fun_prop
  have hy_pos : 0 < q y := by
    have hy0 : y 0 = 2 := rfl
    have hy1 : y 1 = 1 := rfl
    have hy2 : y 2 = 0 := rfl
    have hy3 : y 3 = 0 := rfl
    dsimp only [q]
    rw [hy0, hy1, hy2, hy3]
    norm_num
  have hQ_open : IsOpen {w : EuclideanSpace ℝ (Fin 4) | 0 < q w} :=
    isOpen_lt continuous_const hq_cont
  have hq_eq : ∀ z (w : EuclideanSpace ℝ (Fin 4)),
      q w = ∑ α : Fin 4, ∑ β : Fin 4, g z α β * w α * w β := by
    intro z w
    simp [g, q, Fin.sum_univ_four]
    ring
  have hF : ∀ᶠ p in 𝓝 (x, y), FinslerGeometry.halfSq (F p.1) p.2 =
      (1 / 2 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4, g p.1 α β * p.2 α * p.2 β := by
    filter_upwards [continuousAt_snd.preimage_mem_nhds (hQ_open.mem_nhds hy_pos)] with p hp
    rw [FinslerGeometry.halfSq_apply, one_div]
    change (2 : ℝ)⁻¹ * Real.sqrt (q p.2) ^ 2 = _
    rw [Real.sq_sqrt (le_of_lt hp), hq_eq p.1 p.2]
  let pL : Fin 4 → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := fun α ↦ EuclideanSpace.proj (𝕜 := ℝ) α
  let vel : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    fun w ↦ w 0 • pL 0 - w 1 • pL 1 - w 2 • pL 2 - w 3 • pL 3
  let hess : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    (pL 0).smulRight (pL 0) - (pL 1).smulRight (pL 1) -
      (pL 2).smulRight (pL 2) - (pL 3).smulRight (pL 3)
  have hq_deriv : ∀ w, HasFDerivAt (fun u ↦ (1 / 2 : ℝ) * q u) (vel w) w := by
    intro w
    have hsq : ∀ α : Fin 4, HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 4) ↦ u α ^ 2)
        ((2 * w α) • pL α) w := fun α ↦ by
      have hmul := ((pL α).hasFDerivAt (x := w)).mul ((pL α).hasFDerivAt (x := w))
      have hfun : (⇑(pL α) * ⇑(pL α)) = fun u ↦ u α ^ 2 := by
        ext u; simp [pL, pow_two]
      have hL : pL α w • pL α + pL α w • pL α = (2 * w α) • pL α := by
        ext v; simp [pL]; ring
      rwa [hfun, hL] at hmul
    have hqd := (((hsq 0).sub (hsq 1)).sub (hsq 2)).sub (hsq 3)
    convert hqd.const_smul (1 / 2 : ℝ) using 1
    ext v
    simp only [vel, FunLike.coe_smul, Pi.smul_apply, sub_apply, smul_eq_mul, pL, PiLp.proj_apply]
    ring
  have hvel_deriv : ∀ w, HasFDerivAt vel hess w := fun w ↦
    ((((pL 0).hasFDerivAt (x := w)).smul_const (pL 0)).sub
      (((pL 1).hasFDerivAt (x := w)).smul_const (pL 1))).sub
      (((pL 2).hasFDerivAt (x := w)).smul_const (pL 2)) |>.sub
      (((pL 3).hasFDerivAt (x := w)).smul_const (pL 3))
  have hg : ∀ᶠ p in 𝓝 (x, y), ∀ μ ν : Fin 4,
      FinslerGeometry.fundamentalMatrix (F p.1) p.2 μ ν = g p.1 μ ν := by
    filter_upwards [continuousAt_snd.preimage_mem_nhds (hQ_open.mem_nhds hy_pos)] with p hp μ ν
    have heq_vel : fderiv ℝ (FinslerGeometry.halfSq (F p.1)) =ᶠ[𝓝 p.2] vel := by
      filter_upwards [hQ_open.mem_nhds hp] with w hw
      have heq_hs : FinslerGeometry.halfSq (F p.1) =ᶠ[𝓝 w] fun u ↦ (1 / 2 : ℝ) * q u := by
        filter_upwards [hQ_open.mem_nhds hw] with u hu
        rw [FinslerGeometry.halfSq_apply, one_div]
        change (2 : ℝ)⁻¹ * Real.sqrt (q u) ^ 2 = _
        rw [Real.sq_sqrt (le_of_lt hu)]
      rw [heq_hs.fderiv_eq, (hq_deriv w).fderiv]
    have hf2 := heq_vel.hasFDerivAt_iff.mpr (hvel_deriv p.2)
    rw [FinslerGeometry.fundamentalMatrix_apply, FinslerGeometry.fundamentalTensor_apply,
      hf2.fderiv]
    simp only [hess, sub_apply, ContinuousLinearMap.smulRight_apply,
      pL, PiLp.proj_apply, single_coord_apply, g]
    fin_cases μ <;> fin_cases ν <;> norm_num
  have hg_symm : ∀ z, (g z).IsSymm := fun _ ↦ Matrix.isSymm_diagonal _
  have hg_det_eq : (g x).det = -1 := by
    dsimp only [g]
    rw [Matrix.det_diagonal, Fin.prod_univ_four]
    norm_num
  have hg_det : (g x).det ≠ 0 := by rw [hg_det_eq]; norm_num
  have hg_diff : ∀ α β : Fin 4, DifferentiableAt ℝ (fun z ↦ g z α β) x :=
    fun _ _ ↦ differentiableAt_const _
  have hsig_pos : sigPos (g x).toQuadraticForm' = 1 := by
    have hset : {i : Fin 4 | 0 < (![(1 : ℝ), -1, -1, -1] : Fin 4 → ℝ) i} =
        (({0} : Finset (Fin 4)) : Set (Fin 4)) := by ext i; fin_cases i <;> norm_num
    rw [show g x = Matrix.diagonal ![1, -1, -1, -1] from rfl,
      Matrix.toQuadraticForm'_diagonal, QuadraticForm.sigPos_weightedSumSquares,
      hset, Set.ncard_coe_finset]
    decide
  have hsig_neg : sigNeg (g x).toQuadraticForm' = 3 := by
    have hset : {i : Fin 4 | (![(1 : ℝ), -1, -1, -1] : Fin 4 → ℝ) i < 0} =
        (({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) := by ext i; fin_cases i <;> norm_num
    rw [show g x = Matrix.diagonal ![1, -1, -1, -1] from rfl,
      Matrix.toQuadraticForm'_diagonal, QuadraticForm.sigNeg_weightedSumSquares,
      hset, Set.ncard_coe_finset]
    decide
  exact ⟨hg_det_eq, hsig_pos, hsig_neg,
    fun ρ μ ν ↦ chernRundCoeff_eq_leviCivita_of_riemannian g hg_det hg_diff hg ρ μ ν,
    isBerwaldAt_of_riemannian_halfSq g hg_symm hg_det hg_diff hF,
    isLandsbergAt_of_riemannian_halfSq g hg_symm hg_det hg_diff hF⟩

end Section2Bridges

/-! ### 2. Full Pfeifer--Wohlfarth Vacuum Characterization (Eq. (12)) -/

section PfeiferWohlfarthCharacterization

private lemma eventually_isWeaklyLandsbergAt_modifiedUnicornMetric {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf_cd : ContDiffAt ℝ 2 f (x 0)) (hf : f (x 0) ≠ 0) (hϕ : ϕ.Nondegenerate)
    (hy : y ∈ unicornSmoothDomain ϕ) :
    ∀ᶠ p in 𝓝 (x, y), IsWeaklyLandsbergAt (modifiedUnicornMetric f ϕ) p.1 p.2 := by
  have hf_diff : DifferentiableAt ℝ f (x 0) := hf_cd.differentiableAt (by norm_num)
  have hproj0 : ContinuousAt (fun z : EuclideanSpace ℝ (Fin 4) ↦ z 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.continuousAt
  have hx_ev : ∀ᶠ z : EuclideanSpace ℝ (Fin 4) in 𝓝 x,
      DifferentiableAt ℝ f (z 0) ∧ f (z 0) ≠ 0 :=
    (hproj0.tendsto.eventually (hf_cd.eventually_differentiableAt (by norm_num))).and
      (hproj0.tendsto.eventually (hf_diff.continuousAt.eventually_ne hf))
  have hy_ev : ∀ᶠ w in 𝓝 y, w ∈ unicornSmoothDomain ϕ :=
    (isOpen_unicornSmoothDomain ϕ).mem_nhds hy
  rw [nhds_prod_eq, Filter.eventually_prod_iff]
  refine ⟨_, hx_ev, _, hy_ev, ?_⟩
  intro z hz w hw
  exact isWeaklyLandsbergAt_modifiedUnicornMetric hz.1 hz.2 hϕ hw

/-- Every exact `vacuumUnicornMetric c₁ c₂ ϕ` (`c₁ ≠ 0`, `ϕ.Nondegenerate`) solves the full
Pfeifer--Wohlfarth vacuum field equation (Eq. (12)) on `unicornSmoothDomain ϕ` (Sec. 4.3,
Eq. (39)). -/
theorem isPfeiferWohlfarthVacuumAt_vacuumUnicornMetric {c₁ : ℝ} (hc₁ : c₁ ≠ 0) (c₂ : ℝ)
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} (hϕ : ϕ.Nondegenerate)
    (x : EuclideanSpace ℝ (Fin 4)) {y : EuclideanSpace ℝ (Fin 4)}
    (hy : y ∈ unicornSmoothDomain ϕ) :
    IsPfeiferWohlfarthVacuumAt (vacuumUnicornMetric c₁ c₂ ϕ) x y := by
  refine ricciFlat_weaklyLandsberg_solves_pfeiferWohlfarth ?_ ?_
  · filter_upwards [(isOpen_unicornSmoothDomain ϕ).mem_nhds hy] with w hw
    exact isRicciFlatAt_vacuumUnicornMetric hc₁ c₂ hϕ x hw
  · have hy_ev : ∀ᶠ w in 𝓝 y, w ∈ unicornSmoothDomain ϕ :=
      (isOpen_unicornSmoothDomain ϕ).mem_nhds hy
    rw [nhds_prod_eq, Filter.eventually_prod_iff]
    refine ⟨_, Filter.univ_mem, _, hy_ev, ?_⟩
    intro z _ w hw
    exact isWeaklyLandsbergAt_vacuumUnicornMetric hc₁ hϕ hw

/-- Equivalence between `IsPfeiferWohlfarthVacuumAt` (Eq. (12)) and `IsWeaklyLandsbergVacuumAt`
(Eq. (13)) for `modifiedUnicornMetric f ϕ` on `unicornSmoothDomain ϕ`. -/
theorem isPfeiferWohlfarthVacuumAt_modifiedUnicornMetric_iff {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf_cd : ContDiffAt ℝ 2 f (x 0)) (hf : f (x 0) ≠ 0) (hϕ : ϕ.Nondegenerate)
    (hy : y ∈ unicornSmoothDomain ϕ) :
    IsPfeiferWohlfarthVacuumAt (modifiedUnicornMetric f ϕ) x y ↔
      IsWeaklyLandsbergVacuumAt (modifiedUnicornMetric f ϕ) x y := by
  rw [isPfeiferWohlfarthVacuumAt_iff, isWeaklyLandsbergVacuumAt_iff,
    IsWeaklyLandsbergAt.pfeiferWohlfarthVacuumLHS_eq
      (eventually_isWeaklyLandsbergAt_modifiedUnicornMetric hf_cd hf hϕ hy)]

/-- Global **Proposition 6** (Sec. 4.3, lines 513--515) for the full Eq. (12) field equation:
on any nonempty open velocity cone `U ⊆ unicornSmoothDomain ϕ`, `modifiedUnicornMetric f ϕ` solves
Pfeifer--Wohlfarth's vacuum equation (Eq. (12)) if and only if it belongs to the
`vacuumUnicornMetric c₁ c₂ ϕ` family (`c₁ > 0`). -/
theorem isPfeiferWohlfarthVacuum_modifiedUnicornMetric_iff {f : ℝ → ℝ}
    (hf_cd : ContDiff ℝ 2 f) (hf_pos : ∀ t, 0 < f t)
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} (hϕ : ϕ.Nondegenerate)
    {U : Set (EuclideanSpace ℝ (Fin 4))} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hU_sub : U ⊆ unicornSmoothDomain ϕ) :
    (∀ x : EuclideanSpace ℝ (Fin 4), ∀ y ∈ U,
      IsPfeiferWohlfarthVacuumAt (modifiedUnicornMetric f ϕ) x y) ↔
      ∃ c₁ > 0, ∃ c₂ : ℝ, modifiedUnicornMetric f ϕ = vacuumUnicornMetric c₁ c₂ ϕ := by
  have heq : (∀ x : EuclideanSpace ℝ (Fin 4), ∀ y ∈ U,
        IsPfeiferWohlfarthVacuumAt (modifiedUnicornMetric f ϕ) x y) ↔
      (∀ x : EuclideanSpace ℝ (Fin 4), ∀ y ∈ U,
        IsWeaklyLandsbergVacuumAt (modifiedUnicornMetric f ϕ) x y) :=
    forall₂_congr fun x y ↦ forall_congr' fun hy ↦
      isPfeiferWohlfarthVacuumAt_modifiedUnicornMetric_iff hf_cd.contDiffAt (hf_pos (x 0)).ne'
        hϕ (hU_sub hy)
  exact heq.trans (isWeaklyLandsbergVacuum_modifiedUnicornMetric_iff hf_cd hf_pos hϕ
    hU_open hU_ne hU_sub)

/-- Specialization of full **Proposition 6** (Eq. (12)) to `unicornSmoothDomain ϕ`. -/
theorem isPfeiferWohlfarthVacuum_modifiedUnicornMetric_on_smoothDomain_iff {f : ℝ → ℝ}
    (hf_cd : ContDiff ℝ 2 f) (hf_pos : ∀ t, 0 < f t)
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} (hϕ : ϕ.Nondegenerate) :
    (∀ x : EuclideanSpace ℝ (Fin 4), ∀ y ∈ unicornSmoothDomain ϕ,
      IsPfeiferWohlfarthVacuumAt (modifiedUnicornMetric f ϕ) x y) ↔
      ∃ c₁ > 0, ∃ c₂ : ℝ, modifiedUnicornMetric f ϕ = vacuumUnicornMetric c₁ c₂ ϕ :=
  isPfeiferWohlfarthVacuum_modifiedUnicornMetric_iff hf_cd hf_pos hϕ
    (isOpen_unicornSmoothDomain ϕ) (unicornSmoothDomain_nonempty hϕ) Subset.rfl

/-- Local **Proposition 6** on an open time interval `Ioo a b` and nonempty open velocity cone
`U ⊆ unicornSmoothDomain ϕ` for the weakly Landsberg vacuum equation (Eq. (13)). -/
theorem isWeaklyLandsbergVacuum_modifiedUnicornMetric_on_Ioo_iff {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} (hf_cd : ContDiffOn ℝ 2 f (Ioo a b)) (hf_pos : ∀ t ∈ Ioo a b, 0 < f t)
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} (hϕ : ϕ.Nondegenerate)
    {U : Set (EuclideanSpace ℝ (Fin 4))} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hU_sub : U ⊆ unicornSmoothDomain ϕ) :
    (∀ x : EuclideanSpace ℝ (Fin 4), x 0 ∈ Ioo a b → ∀ y ∈ U,
      IsWeaklyLandsbergVacuumAt (modifiedUnicornMetric f ϕ) x y) ↔
      ∃ c₁ > 0, ∃ c₂ : ℝ, ∀ t ∈ Ioo a b, f t = c₁ * Real.exp (c₂ * t) := by
  constructor
  · intro hVac
    refine (contDiffOn_Ioo_pos_log_second_deriv_eq_zero_iff hab hf_cd hf_pos).mp fun t ht ↦ ?_
    rcases hU_ne with ⟨y₀, hy₀U⟩
    rcases mem_unicornSmoothDomain_iff.mp (hU_sub hy₀U) with ⟨hy₀0, hϕy₀, _⟩
    let s₀ := unicornSignedRoot ϕ y₀
    have hs₀_ne : s₀ ≠ 0 := unicornSignedRoot_ne_zero hϕy₀
    let γ : ℝ → EuclideanSpace ℝ (Fin 4) :=
      fun r ↦ y₀ + (r * Real.sign (y₀ 0)) • EuclideanSpace.single 0 1
    have hnhds : γ ⁻¹' U ∈ 𝓝 (0 : ℝ) := (hU_open.preimage (continuous_const.add
      ((continuous_id.mul continuous_const).smul continuous_const))).mem_nhds
      (by simpa [γ] using hy₀U)
    rcases Metric.mem_nhds_iff.mp hnhds with ⟨ε, hε_pos, hball⟩
    let h := ε / 4
    have hh_pos : 0 < h := by positivity
    have hγ_sp : ∀ r : ℝ, unicornSignedRoot ϕ (γ r) = s₀ := fun r ↦ by
      simp [s₀, unicornSignedRoot_def, show spatialVec (γ r) = spatialVec y₀ by
        ext i; simp [γ, spatialVec_apply]]
    have hγ_abs0 : ∀ {r : ℝ}, 0 ≤ r → |(γ r) 0| = |y₀ 0| + r := fun {r} hr0 ↦ by
      have hcoord : (γ r) 0 = Real.sign (y₀ 0) * (|y₀ 0| + r) := by
        simp only [γ, PiLp.add_apply, WithLp.ofLp_smul, Pi.smul_apply, single_coord_apply,
          ite_true, smul_eq_mul, mul_one]
        rcases lt_or_gt_of_ne hy₀0 with hlt | hgt
        · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
        · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring
      rw [hcoord, abs_mul, abs_of_pos (add_pos_of_pos_of_nonneg (abs_pos.mpr hy₀0) hr0)]
      rcases lt_or_gt_of_ne hy₀0 with hlt | hgt
      · rw [Real.sign_of_neg hlt]; simp
      · rw [Real.sign_of_pos hgt]; simp
    let x : EuclideanSpace ℝ (Fin 4) := t • EuclideanSpace.single 0 1
    have hx0 : x 0 = t := by simp [x]
    have hxI : x 0 ∈ Ioo a b := by simpa [hx0] using ht
    have hfx_cd : ContDiffAt ℝ 2 f (x 0) := hf_cd.contDiffAt (isOpen_Ioo.mem_nhds hxI)
    have hfx_ne : f (x 0) ≠ 0 := (hf_pos (x 0) hxI).ne'
    set L := deriv (fun u ↦ deriv (fun s ↦ Real.log |f s|) u) t
    let P : ℝ → ℝ := fun u ↦ -4 * u ^ 3 - 5 * u ^ 2 * s₀ + s₀ ^ 3
    have heval : ∀ {r : ℝ}, 0 ≤ r → r < ε → (-L / (3 * s₀)) * P (|y₀ 0| + r) = 0 :=
      fun {r} hr0 hrε ↦ by
        have hyrU : γ r ∈ U := hball
          (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hr0]; exact hrε)
        have h0 := isWeaklyLandsbergVacuumAt_iff.mp (hVac x hxI (γ r) hyrU)
        rw [weaklyLandsbergVacuumLHS_modifiedUnicornMetric_signedRoot hfx_cd hfx_ne hϕ
          (hU_sub hyrU), hx0, hγ_sp r, ← sq_abs ((γ r) 0), hγ_abs0 hr0] at h0
        exact h0
    have he0 := heval le_rfl hε_pos
    have he1 := heval hh_pos.le (by dsimp [h]; linarith)
    have he2 := heval (by positivity : 0 ≤ 2 * h) (by dsimp [h]; linarith)
    have he3 := heval (by positivity : 0 ≤ 3 * h) (by dsimp [h]; linarith)
    have hdiff : (-L / (3 * s₀)) * (-24 * h ^ 3) = 0 := by
      dsimp only [P] at he0 he1 he2 he3
      linear_combination he3 - 3 * he2 + 3 * he1 - he0
    exact mul_eq_zero.mp (by linear_combination hdiff :
      L * ((-1 / (3 * s₀)) * (-24 * h ^ 3)) = 0) |>.resolve_right (mul_ne_zero
        (div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hs₀_ne))
        (mul_ne_zero (by norm_num) (pow_ne_zero 3 hh_pos.ne')))
  · rintro ⟨c₁, hc₁, c₂, hf_eq⟩ x hx y hyU
    have hlog : deriv (fun u ↦ deriv (fun s ↦ Real.log |f s|) u) (x 0) = 0 :=
      (contDiffOn_Ioo_pos_log_second_deriv_eq_zero_iff hab hf_cd hf_pos).mpr
        ⟨c₁, hc₁, c₂, hf_eq⟩ (x 0) hx
    have hcdx : ContDiffAt ℝ 2 f (x 0) := hf_cd.contDiffAt (isOpen_Ioo.mem_nhds hx)
    rw [isWeaklyLandsbergVacuumAt_iff,
      weaklyLandsbergVacuumLHS_modifiedUnicornMetric hcdx (hf_pos (x 0) hx).ne' hϕ (hU_sub hyU),
      hlog, neg_zero, zero_div, zero_mul]

/-- Local **Proposition 6** on an open time interval `Ioo a b` and nonempty open velocity cone
`U ⊆ unicornSmoothDomain ϕ` for the full Pfeifer--Wohlfarth vacuum equation (Eq. (12)). -/
theorem isPfeiferWohlfarthVacuum_modifiedUnicornMetric_on_Ioo_iff {a b : ℝ} (hab : a < b)
    {f : ℝ → ℝ} (hf_cd : ContDiffOn ℝ 2 f (Ioo a b)) (hf_pos : ∀ t ∈ Ioo a b, 0 < f t)
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} (hϕ : ϕ.Nondegenerate)
    {U : Set (EuclideanSpace ℝ (Fin 4))} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hU_sub : U ⊆ unicornSmoothDomain ϕ) :
    (∀ x : EuclideanSpace ℝ (Fin 4), x 0 ∈ Ioo a b → ∀ y ∈ U,
      IsPfeiferWohlfarthVacuumAt (modifiedUnicornMetric f ϕ) x y) ↔
      ∃ c₁ > 0, ∃ c₂ : ℝ, ∀ t ∈ Ioo a b, f t = c₁ * Real.exp (c₂ * t) := by
  have heq : (∀ x : EuclideanSpace ℝ (Fin 4), x 0 ∈ Ioo a b → ∀ y ∈ U,
        IsPfeiferWohlfarthVacuumAt (modifiedUnicornMetric f ϕ) x y) ↔
      (∀ x : EuclideanSpace ℝ (Fin 4), x 0 ∈ Ioo a b → ∀ y ∈ U,
        IsWeaklyLandsbergVacuumAt (modifiedUnicornMetric f ϕ) x y) :=
    forall₂_congr fun x hx ↦ forall₂_congr fun y hy ↦
      isPfeiferWohlfarthVacuumAt_modifiedUnicornMetric_iff
        (hf_cd.contDiffAt (isOpen_Ioo.mem_nhds hx)) (hf_pos (x 0) hx).ne' hϕ (hU_sub hy)
  exact heq.trans (isWeaklyLandsbergVacuum_modifiedUnicornMetric_on_Ioo_iff hab hf_cd hf_pos hϕ
    hU_open hU_ne hU_sub)

end PfeiferWohlfarthCharacterization

/-! ### 3. Joint Intended-Domain Witnesses -/

section JointWitnesses

/-- Concrete intended-domain witness in cosmological signature `(-, -, -)` showing that all main
properties (`(-ϕ).PosDef`, `unicornSmoothDomain`, positive-definite `fundamentalMatrix`, unicorn
property `IsUnicornAt`, curvature flatness `nonlinearCurvature = 0`, full Pfeifer--Wohlfarth vacuum
`IsPfeiferWohlfarthVacuumAt`, Minkowski light cone, spatial $O(3)$ isotropy, and linear FLRW scale
factor) hold jointly for `vacuumUnicornMetric 1 1 cosmologicalSpatialForm`. -/
theorem cosmologicalVacuumUnicorn_joint_witness :
    let ϕ := cosmologicalSpatialForm
    let F := vacuumUnicornMetric 1 1 ϕ
    let x : EuclideanSpace ℝ (Fin 4) := 0
    let y : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![2, 1, 0, 0]
    (-ϕ).PosDef ∧
      ϕ.Nondegenerate ∧
      y ∈ unicornSmoothDomain ϕ ∧
      0 < unicornDenom ϕ y ∧
      0 < y 0 ^ 2 + ϕ (spatialVec y) ∧
      (FinslerGeometry.fundamentalMatrix (F x) y).PosDef ∧
      sigPos (fundamentalQuadForm (fun t ↦ 1 * Real.exp (1 * t)) ϕ x y) = 4 ∧
      sigNeg (fundamentalQuadForm (fun t ↦ 1 * Real.exp (1 * t)) ϕ x y) = 0 ∧
      IsUnicornAt F x y ∧
      FinslerGeometry.berwaldCurvature F x y ≠ 0 ∧
      (∀ ρ μ ν : Fin 4, nonlinearCurvature F x y ρ μ ν = 0) ∧
      IsRicciFlatAt F x y ∧
      IsWeaklyLandsbergVacuumAt F x y ∧
      IsPfeiferWohlfarthVacuumAt F x y ∧
      unicornLightCone (fun t ↦ 1 * Real.exp (1 * t)) ϕ x =
        {w | w 0 ^ 2 - w 1 ^ 2 - w 2 ^ 2 - w 3 ^ 2 = 0} ∧
      (∀ (R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)),
        FinslerGeometry.pullback (spatialOrthogonalLift R) F x y = F x y) ∧
      vacuumCosmologicalScaleFactor 1 0 1 = 1 := by
  intro ϕ F x y
  have hy0 : y 0 = 2 := rfl
  have hy1 : y 1 = 1 := rfl
  have hy2 : y 2 = 0 := rfl
  have hy3 : y 3 = 0 := rfl
  have hnormSq : spatialNormSq y = 1 := by
    rw [spatialNormSq_def, hy1, hy2, hy3]; norm_num
  have hϕy_val : ϕ (spatialVec y) = -1 := by
    rw [cosmologicalSpatialForm_spatialVec, hnormSq]
  have hden_val : unicornDenom ϕ y = 1 := by
    rw [unicornDenom_cosmologicalSpatialForm, hy0, abs_of_pos two_pos, spatialNorm_def, hnormSq,
      Real.sqrt_one]; norm_num
  have hy_dom : y ∈ unicornSmoothDomain ϕ :=
    mem_unicornSmoothDomain_iff.mpr ⟨by rw [hy0]; norm_num, by rw [hϕy_val]; norm_num,
      by rw [hden_val]; norm_num⟩
  have hsp_ne : spatialVec y ≠ 0 := by
    intro h0
    have := congr_fun h0 0
    simp [spatialVec_apply, hy1] at this
  have hcone_pos : 0 < y 0 ^ 2 + ϕ (spatialVec y) := by rw [hy0, hϕy_val]; norm_num
  have hF_def : F = modifiedUnicornMetric (fun t ↦ 1 * Real.exp (1 * t)) ϕ :=
    funext₂ (vacuumUnicornMetric_def 1 1 ϕ)
  obtain ⟨_, hposdef, hs4, hs0⟩ := posDef_inside_lightCone_of_negDef
    (f := fun t ↦ 1 * Real.exp (1 * t)) (mul_ne_zero one_ne_zero (Real.exp_ne_zero _))
    neg_cosmologicalSpatialForm_posDef hsp_ne hcone_pos
  have hBne : FinslerGeometry.berwaldCurvature F x y ≠ 0 := by
    rw [hF_def]
    have hd : HasDerivAt (fun t : ℝ ↦ 1 * Real.exp (1 * t))
        (1 * (Real.exp (1 * x 0) * 1)) (x 0) :=
      ((Real.hasDerivAt_exp (1 * x 0)).comp (x 0)
        (((hasDerivAt_id (x 0)).const_mul (1 : ℝ)).congr_deriv (mul_one _))).const_mul 1
    have hd_ne : deriv (fun t : ℝ ↦ 1 * Real.exp (1 * t)) (x 0) ≠ 0 := by
      rw [hd.deriv]
      exact mul_ne_zero one_ne_zero (mul_ne_zero (Real.exp_ne_zero _) one_ne_zero)
    exact berwaldCurvature_modifiedUnicornMetric_ne_zero hd.differentiableAt
      (mul_ne_zero one_ne_zero (Real.exp_ne_zero _)) hd_ne
      nondegenerate_cosmologicalSpatialForm hy_dom
  have hcone_eq : unicornLightCone (fun t ↦ 1 * Real.exp (1 * t)) ϕ x =
      {w | w 0 ^ 2 - w 1 ^ 2 - w 2 ^ 2 - w 3 ^ 2 = 0} := by
    rw [unicornLightCone_eq_setOf_sq_add_eq_zero
      (f := fun t ↦ 1 * Real.exp (1 * t)) ϕ (x := x)
      (mul_ne_zero one_ne_zero (Real.exp_ne_zero _))]
    ext w
    have hval : w 0 ^ 2 + ϕ (spatialVec w) = w 0 ^ 2 - w 1 ^ 2 - w 2 ^ 2 - w 3 ^ 2 := by
      dsimp only [ϕ]
      rw [cosmologicalSpatialForm_apply]
      simp [spatialVec_apply]
      ring
    simp only [Set.mem_ofPred_eq, hval]
  refine ⟨neg_cosmologicalSpatialForm_posDef, nondegenerate_cosmologicalSpatialForm, hy_dom,
    by rw [hden_val]; norm_num, hcone_pos, by simpa [hF_def] using hposdef, hs4, hs0,
    isUnicornAt_vacuumUnicornMetric one_ne_zero one_ne_zero nondegenerate_cosmologicalSpatialForm
      hy_dom,
    hBne,
    nonlinearCurvature_vacuumUnicornMetric one_ne_zero 1 nondegenerate_cosmologicalSpatialForm x
      hy_dom,
    isRicciFlatAt_vacuumUnicornMetric one_ne_zero 1 nondegenerate_cosmologicalSpatialForm x hy_dom,
    isWeaklyLandsbergVacuumAt_vacuumUnicornMetric one_ne_zero 1
      nondegenerate_cosmologicalSpatialForm x hy_dom,
    isPfeiferWohlfarthVacuumAt_vacuumUnicornMetric one_ne_zero 1
      nondegenerate_cosmologicalSpatialForm x hy_dom,
    hcone_eq,
    fun R ↦ by simpa [hF_def] using pullback_spatialOrthogonalLift_cosmological R _ x y,
    by simp [vacuumCosmologicalScaleFactor_def]⟩

/-- Concrete intended-domain witness in Lorentzian spatial signature `(+, +, -)` showing that all
main properties (`IsLorentzianSpatialForm lorentzSpatialForm`, spacelike `(+, +, +, -)` vs.
timelike `(+, -, -, +)` signatures and determinants, `IsUnicornAt`, `IsRicciFlatAt`, and
`IsPfeiferWohlfarthVacuumAt`) hold jointly for `vacuumUnicornMetric 1 1 lorentzSpatialForm`. -/
theorem lorentzianVacuumUnicorn_joint_witness :
    let ϕ := lorentzSpatialForm
    let F := vacuumUnicornMetric 1 1 ϕ
    let f : ℝ → ℝ := fun t ↦ 1 * Real.exp (1 * t)
    let x : EuclideanSpace ℝ (Fin 4) := 0
    let y_space : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 2, 0, 0]
    let y_time : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 0, 0, 2]
    IsLorentzianSpatialForm ϕ ∧
      y_space ∈ unicornSmoothDomain ϕ ∧
      spatialVec y_space ∈ lorentzianSpacelikeSet ϕ ∧
      (sigPos (fundamentalQuadForm f ϕ x y_space) = 3 ∧
        sigNeg (fundamentalQuadForm f ϕ x y_space) = 1) ∧
      (FinslerGeometry.fundamentalMatrix (F x) y_space).det < 0 ∧
      y_time ∈ unicornSmoothDomain ϕ ∧
      spatialVec y_time ∈ lorentzianTimelikeSet ϕ ∧
      (sigPos (fundamentalQuadForm f ϕ x y_time) = 2 ∧
        sigNeg (fundamentalQuadForm f ϕ x y_time) = 2) ∧
      0 < (FinslerGeometry.fundamentalMatrix (F x) y_time).det ∧
      IsUnicornAt F x y_space ∧
      IsUnicornAt F x y_time ∧
      IsRicciFlatAt F x y_space ∧
      IsRicciFlatAt F x y_time ∧
      IsPfeiferWohlfarthVacuumAt F x y_space ∧
      IsPfeiferWohlfarthVacuumAt F x y_time := by
  intro ϕ F f x y_space y_time
  have hL := isLorentzianSpatialForm_lorentzSpatialForm
  have hL_unfold := isLorentzianSpatialForm_iff.mp hL
  have hϕ := hL_unfold.1
  have hfx : f (x 0) ≠ 0 := mul_ne_zero one_ne_zero (Real.exp_ne_zero _)
  have hϕ_sp : ϕ (spatialVec y_space) = 4 := by
    simp [ϕ, y_space, lorentzSpatialForm_apply, spatialVec_apply]; norm_num
  have hϕ_tm : ϕ (spatialVec y_time) = -4 := by
    simp [ϕ, y_time, lorentzSpatialForm_apply, spatialVec_apply]; norm_num
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hden_sp : unicornDenom ϕ y_space = 3 := by
    rw [unicornDenom_def, show y_space 0 = 1 from rfl, hϕ_sp,
      Real.sign_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_one, hsqrt4]; norm_num
  have hden_tm : unicornDenom ϕ y_time = -1 := by
    rw [unicornDenom_def, show y_time 0 = 1 from rfl, hϕ_tm,
      Real.sign_of_neg (by norm_num : (-4 : ℝ) < 0), abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_one, hsqrt4]; norm_num
  have hy_sp : y_space ∈ unicornSmoothDomain ϕ :=
    mem_unicornSmoothDomain_iff.mpr ⟨by change (1 : ℝ) ≠ 0; norm_num,
      by rw [hϕ_sp]; norm_num, by rw [hden_sp]; norm_num⟩
  have hy_tm : y_time ∈ unicornSmoothDomain ϕ :=
    mem_unicornSmoothDomain_iff.mpr ⟨by change (1 : ℝ) ≠ 0; norm_num,
      by rw [hϕ_tm]; norm_num, by rw [hden_tm]; norm_num⟩
  have hsig : sigPos ϕ = 2 ∧ sigNeg ϕ = 1 := by
    dsimp only [ϕ]
    refine hL_unfold.2.resolve_right fun h ↦ ?_
    have hp : sigPos lorentzSpatialForm = 2 := by
      have hset : {i : Fin 3 | 0 < (![(1 : ℝ), 1, -1] : Fin 3 → ℝ) i} =
          (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) := by ext i; fin_cases i <;> norm_num
      rw [lorentzSpatialForm_def, QuadraticForm.sigPos_weightedSumSquares, hset,
        Set.ncard_coe_finset]; decide
    omega
  have hmem_sp : spatialVec y_space ∈ lorentzianSpacelikeSet ϕ :=
    mem_lorentzianSpacelikeSet_iff.mpr (Or.inl ⟨hsig.1, by rw [hϕ_sp]; norm_num⟩)
  have hmem_tm : spatialVec y_time ∈ lorentzianTimelikeSet ϕ :=
    mem_lorentzianTimelikeSet_iff.mpr (Or.inl ⟨hsig.1, by rw [hϕ_tm]; norm_num⟩)
  have hF_def : F = modifiedUnicornMetric f ϕ := funext₂ (vacuumUnicornMetric_def 1 1 ϕ)
  have hdet_sp : (FinslerGeometry.fundamentalMatrix (F x) y_space).det < 0 := by
    rw [hF_def]
    exact det_fundamentalMatrix_neg_of_sig_two_one_spacelike hfx hϕ hsig hy_sp
      (by rw [hϕ_sp]; norm_num)
  have hdet_tm : 0 < (FinslerGeometry.fundamentalMatrix (F x) y_time).det := by
    rw [hF_def]
    exact det_fundamentalMatrix_pos_of_sig_two_one_timelike hfx hϕ hsig hy_tm
      (by rw [hϕ_tm]; norm_num)
  refine ⟨hL, hy_sp, hmem_sp,
    (fundamentalQuadForm_of_lorentzian_spacelike hfx hL hy_sp hmem_sp).1, hdet_sp,
    hy_tm, hmem_tm,
    (fundamentalQuadForm_of_lorentzian_timelike hfx hL hy_tm hmem_tm).1, hdet_tm,
    isUnicornAt_vacuumUnicornMetric one_ne_zero one_ne_zero hϕ hy_sp,
    isUnicornAt_vacuumUnicornMetric one_ne_zero one_ne_zero hϕ hy_tm,
    isRicciFlatAt_vacuumUnicornMetric one_ne_zero 1 hϕ x hy_sp,
    isRicciFlatAt_vacuumUnicornMetric one_ne_zero 1 hϕ x hy_tm,
    isPfeiferWohlfarthVacuumAt_vacuumUnicornMetric one_ne_zero 1 hϕ x hy_sp,
    isPfeiferWohlfarthVacuumAt_vacuumUnicornMetric one_ne_zero 1 hϕ x hy_tm⟩

end JointWitnesses

end Papers.arxiv_2306_00722

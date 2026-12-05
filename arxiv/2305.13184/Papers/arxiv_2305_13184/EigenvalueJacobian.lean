module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Francesco Mezzadri and Henry Taylor, "A matrix model of a non-Hermitian beta-ensemble",
arXiv:2305.13184 (v2, published in Random Matrices: Th. Appl. 14(1), 2450027, 2025;
DOI: 10.1142/S2010326324500278), https://arxiv.org/abs/2305.13184. Original paper copyright (c)
2023-2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Function.Jacobian
public import Papers.arxiv_2305_13184.ComplexMomentJacobian
public import Papers.arxiv_2305_13184.LanczosReconstruction
public import Papers.arxiv_2305_13184.MeasureModel

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.LinearAlgebra.Complex.Determinant
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Spectral-to-Tridiagonal Jacobian, Full-Measure Weyl Chamber, and Symmetrization

Formalization of the packed spectral-to-tridiagonal reconstruction map on the open Weyl spectral
chamber (ordered by eigenvalue real parts), the Jacobian theorem (Theorem 3.1: complex, real
Cartesian, and polar Jacobian transformations, plus an `n = 2` `HasFDerivAt` polar Jacobian
comparison), the full-measure image theorem on $\mathbb{C}^{2m+1}$, and the
$S_{m+1}$-symmetrized change-of-variables formula (`arXiv:2305.13184v2`,
`betaEnsembles_revised.tex`).

## Main declarations

- **Weyl spectral chamber**: `specToTriPacked`, `reOrderedComplex`, `isOpen_reOrderedComplex`,
  `measurableSet_reOrderedComplex`, `packedHankelDomain`, `isOpen_packedHankelDomain`,
  `measurableSet_packedHankelDomain`, `packedSpectralChamber`, `isOpen_packedSpectralChamber`,
  `measurableSet_packedSpectralChamber`, `injOn_specToTriPacked`,
  `differentiableOn_specToTriPacked`,
  `differentiableOn_specToTriPacked_real`.
- **Jacobian identities and polar erratum**: `det_fderiv_specToTriPacked`,
  `det_fderiv_specToTriPacked_vandermonde`, `abs_det_fderiv_specToTriPacked_real`,
  `polar_density_factor_specToTriPacked`, `polarPsi2`, `polarSwapCLE`,
  `abs_det_fderiv_polarPsi2_at_witness`, `polar_jacobian_erratum_witness`.
- **Full-measure image and $S_{m+1}$ symmetrization**:
  `volume_compl_image_specToTriPacked_eq_zero`, `lintegral_packed_eq_chamber`, `permPacked`,
  `volume_preserving_permPacked`, `lintegral_hankel_eq_factorial_mul_chamber`,
  `factorial_mul_lintegral_eq_lintegral_hankel`.

## Source correspondence

- `betaEnsembles_revised.tex`: Sec. 3 (Theorem 3.1) ->
  `det_fderiv_specToTriPacked`, `det_fderiv_specToTriPacked_vandermonde`,
  `abs_det_fderiv_specToTriPacked_real`; Sec. 4 (Eq. (4.2)) ->
  `polar_density_factor_specToTriPacked`; `n = 2` polar Jacobian comparison (against v1 polar
  Jacobian; v2 Theorem 3.1 uses Cartesian Lebesgue measure) -> `polarPsi2`,
  `abs_det_fderiv_polarPsi2_at_witness`, `polar_jacobian_erratum_witness`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_13184

open Matrix

open Filter Matrix MeasureTheory Set Topology
open scoped ENNReal Polynomial

/-! ### Packed reconstruction map and open Weyl spectral chamber -/

/-- Packed spectral-to-tridiagonal reconstruction map on `Fin (2 * m + 1) → ℂ`, sending
`u = packRLam m (r', lam)` to `packAB m (reconstructTridiag r' lam)`. -/
def specToTriPacked (m : ℕ) (u : Fin (2 * m + 1) → ℂ) : Fin (2 * m + 1) → ℂ :=
  packAB m (reconstructTridiag ((packRLam m).symm u).1 ((packRLam m).symm u).2)

/-- Definitional expression for `specToTriPacked`. -/
theorem specToTriPacked_def (m : ℕ) (u : Fin (2 * m + 1) → ℂ) :
    specToTriPacked m u =
      packAB m (reconstructTridiag ((packRLam m).symm u).1 ((packRLam m).symm u).2) := rfl

@[simp]
theorem packAB_symm_specToTriPacked (m : ℕ) (u : Fin (2 * m + 1) → ℂ) :
    (packAB m).symm (specToTriPacked m u) =
      reconstructTridiag ((packRLam m).symm u).1 ((packRLam m).symm u).2 := by
  simp [specToTriPacked]

@[simp]
theorem specToTriPacked_packRLam (m : ℕ) (r' : Fin m → ℂ) (lam : Fin (m + 1) → ℂ) :
    specToTriPacked m (packRLam m (r', lam)) = packAB m (reconstructTridiag r' lam) := by
  simp [specToTriPacked]

/-- Open Weyl chamber of complex eigenvalue tuples strictly ordered by real part. -/
def reOrderedComplex (m : ℕ) : Set (Fin (m + 1) → ℂ) :=
  {lam | StrictMono (fun i ↦ (lam i).re)}

/-- Definitional membership characterization for `reOrderedComplex`. -/
theorem mem_reOrderedComplex_iff {m : ℕ} {lam : Fin (m + 1) → ℂ} :
    lam ∈ reOrderedComplex m ↔ StrictMono (fun i ↦ (lam i).re) := Iff.rfl

/-- `reOrderedComplex m` is open in `Fin (m + 1) → ℂ`. -/
theorem isOpen_reOrderedComplex (m : ℕ) : IsOpen (reOrderedComplex m) := by
  have heq : reOrderedComplex m = ⋂ (i : Fin (m + 1)) (j : Fin (m + 1)) (_ : i < j),
      {lam : Fin (m + 1) → ℂ | (lam i).re < (lam j).re} := by
    ext lam; simp only [mem_reOrderedComplex_iff, StrictMono, mem_iInter, mem_ofPred_eq]
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
    isOpen_iInter_of_finite fun _ ↦ isOpen_lt (Complex.continuous_re.comp (continuous_apply i))
      (Complex.continuous_re.comp (continuous_apply j))

/-- `reOrderedComplex m` is Borel measurable. -/
theorem measurableSet_reOrderedComplex (m : ℕ) : MeasurableSet (reOrderedComplex m) :=
  (isOpen_reOrderedComplex m).measurableSet

/-- Packed Hankel-nonvanishing domain in `Fin (2 * m + 1) → ℂ`. -/
def packedHankelDomain (m : ℕ) : Set (Fin (2 * m + 1) → ℂ) :=
  (packRLam m).symm ⁻¹' hankelNonzeroDomain m

/-- Definitional membership characterization for `packedHankelDomain`. -/
theorem mem_packedHankelDomain_iff {m : ℕ} {u : Fin (2 * m + 1) → ℂ} :
    u ∈ packedHankelDomain m ↔ (packRLam m).symm u ∈ hankelNonzeroDomain m := Iff.rfl

/-- `packedHankelDomain m` is open in `Fin (2 * m + 1) → ℂ`. -/
theorem isOpen_packedHankelDomain (m : ℕ) : IsOpen (packedHankelDomain m) :=
  (isOpen_hankelNonzeroDomain m).preimage (packRLam m).symm.continuous

/-- `packedHankelDomain m` is Borel measurable. -/
theorem measurableSet_packedHankelDomain (m : ℕ) : MeasurableSet (packedHankelDomain m) :=
  (isOpen_packedHankelDomain m).measurableSet

/-- Open Weyl spectral chamber in `Fin (2 * m + 1) → ℂ`, where Hankel determinants and weights are
nonzero and eigenvalues are strictly ordered by real part. -/
def packedSpectralChamber (m : ℕ) : Set (Fin (2 * m + 1) → ℂ) :=
  packedHankelDomain m ∩ {u | ((packRLam m).symm u).2 ∈ reOrderedComplex m}

/-- Definitional membership characterization for `packedSpectralChamber`. -/
theorem mem_packedSpectralChamber_iff {m : ℕ} {u : Fin (2 * m + 1) → ℂ} :
    u ∈ packedSpectralChamber m ↔
      u ∈ packedHankelDomain m ∧ ((packRLam m).symm u).2 ∈ reOrderedComplex m := Iff.rfl

/-- `packedSpectralChamber m` is open in `Fin (2 * m + 1) → ℂ`. -/
theorem isOpen_packedSpectralChamber (m : ℕ) : IsOpen (packedSpectralChamber m) :=
  (isOpen_packedHankelDomain m).inter
    ((isOpen_reOrderedComplex m).preimage (continuous_snd.comp (packRLam m).symm.continuous))

/-- `packedSpectralChamber m` is Borel measurable. -/
theorem measurableSet_packedSpectralChamber (m : ℕ) : MeasurableSet (packedSpectralChamber m) :=
  (isOpen_packedSpectralChamber m).measurableSet

/-- `specToTriPacked m` is injective on `packedSpectralChamber m`. -/
theorem injOn_specToTriPacked (m : ℕ) :
    Set.InjOn (specToTriPacked m) (packedSpectralChamber m) := by
  rintro u₁ hu₁ u₂ hu₂ heq
  rw [mem_packedSpectralChamber_iff] at hu₁ hu₂
  have hrec : reconstructTridiag ((packRLam m).symm u₁).1 ((packRLam m).symm u₁).2 =
      reconstructTridiag ((packRLam m).symm u₂).1 ((packRLam m).symm u₂).2 := by
    simpa only [packAB_symm_specToTriPacked] using congrArg (packAB m).symm heq
  obtain ⟨σ, hlam, hfw⟩ := (reconstructTridiag_eq_iff_perm
    (mem_packedHankelDomain_iff.mp hu₁.1) (mem_packedHankelDomain_iff.mp hu₂.1)).mp hrec
  have hs1 : StrictMono (fun i ↦ (((packRLam m).symm u₁).2 i).re) :=
    mem_reOrderedComplex_iff.mp hu₁.2
  have hs2 : StrictMono (fun i ↦ (((packRLam m).symm u₁).2 (σ i)).re) := by
    have hlam_eq : ((packRLam m).symm u₂).2 = ((packRLam m).symm u₁).2 ∘ σ := hlam
    have h2 := hu₂.2; rw [hlam_eq, mem_reOrderedComplex_iff] at h2; exact h2
  have hmono_eq := Tuple.unique_monotone (f := fun i ↦ (((packRLam m).symm u₁).2 i).re)
    (σ := σ) (τ := 1) hs2.monotone hs1.monotone
  have hσ : σ = 1 := Equiv.ext fun i ↦ hs1.injective (congrFun hmono_eq i)
  subst hσ
  have hlam' : ((packRLam m).symm u₂).2 = ((packRLam m).symm u₁).2 := by simpa using hlam
  have hr' : ((packRLam m).symm u₂).1 = ((packRLam m).symm u₁).1 := by
    ext j; simpa [fullWeightsC_castSucc] using congrFun hfw j.castSucc
  exact (packRLam m).symm.injective (Prod.ext hr'.symm hlam'.symm)

/-- `specToTriPacked m` is `ℂ`-differentiable at every point of `packedHankelDomain m`. -/
theorem differentiableAt_specToTriPacked {m : ℕ} {u : Fin (2 * m + 1) → ℂ}
    (hu : u ∈ packedHankelDomain m) : DifferentiableAt ℂ (specToTriPacked m) u :=
  (packAB m).differentiableAt.comp _
    ((differentiableAt_reconstructTridiag (mem_packedHankelDomain_iff.mp hu)).comp u
      (packRLam m).symm.differentiableAt)

/-- `specToTriPacked m` is `ℂ`-differentiable on `packedHankelDomain m`. -/
theorem differentiableOn_specToTriPacked (m : ℕ) :
    DifferentiableOn ℂ (specToTriPacked m) (packedHankelDomain m) :=
  fun _ hu ↦ (differentiableAt_specToTriPacked hu).differentiableWithinAt

/-- `specToTriPacked m` is `ℝ`-differentiable on `packedHankelDomain m`. -/
theorem differentiableOn_specToTriPacked_real (m : ℕ) :
    DifferentiableOn ℝ (specToTriPacked m) (packedHankelDomain m) :=
  (differentiableOn_specToTriPacked m).restrictScalars ℝ

/-! ### Complex, real Cartesian, and polar Jacobian (`\label{thm:jac}`) -/

private lemma reconstructTridiag_spec_packed {m : ℕ} {u : Fin (2 * m + 1) → ℂ}
    (hu : u ∈ packedHankelDomain m) :
    let ab := reconstructTridiag ((packRLam m).symm u).1 ((packRLam m).symm u).2
    (∀ j : Fin m, ab.2 j ≠ 0) ∧ IsSimpleTridiag ab.1 ab.2 ∧
    ∃ R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ, IsCanonicalEigenbasis R ∧
      R 0 = fullWeightsC ((packRLam m).symm u).1 ∧
      tridiagMat ab.1 ab.2 = R * Matrix.diagonal ((packRLam m).symm u).2 * R⁻¹ :=
  reconstructTridiag_spec (r' := ((packRLam m).symm u).1)
    (lam := ((packRLam m).symm u).2) (mem_packedHankelDomain_iff.mp hu)

private lemma triMomentMapC_comp_specToTriPacked_eventuallyEq {m : ℕ} {u : Fin (2 * m + 1) → ℂ}
    (hu : u ∈ packedHankelDomain m) :
    (triMomentMapC m ∘ specToTriPacked m) =ᶠ[𝓝 u] specMomentMapC m := by
  filter_upwards [(isOpen_packedHankelDomain m).mem_nhds hu] with v hv
  obtain ⟨_, _, R, hR, hR0, hT⟩ := reconstructTridiag_spec_packed hv
  have h1 := triMomentMapC_packAB_eq_specMomentMapC hR hT
  have hr : (fun j : Fin m ↦ R 0 j.castSucc) = ((packRLam m).symm v).1 := by
    ext j; rw [hR0, fullWeightsC_castSucc]
  rw [hr, ContinuousLinearEquiv.apply_symm_apply] at h1; exact h1

/-- Complex Jacobian determinant of `specToTriPacked m` on `packedHankelDomain m`
(`\label{thm:jac}`): `(fderiv ℂ (specToTriPacked m) u).det = (∏ j, b_j) / ∏ i, r_i`. -/
theorem det_fderiv_specToTriPacked {m : ℕ} {u : Fin (2 * m + 1) → ℂ}
    (hu : u ∈ packedHankelDomain m) :
    (fderiv ℂ (specToTriPacked m) u).det =
      (∏ j : Fin m, ((packAB m).symm (specToTriPacked m u)).2 j) /
        ∏ i : Fin (m + 1), fullWeightsC ((packRLam m).symm u).1 i := by
  obtain ⟨hb, _, R, hR, hR0, hT⟩ := reconstructTridiag_spec_packed hu
  exact det_fderiv_eq_prod_b_div_prod_r_of_canonical (differentiableAt_specToTriPacked hu)
    (triMomentMapC_comp_specToTriPacked_eventuallyEq hu) (by simpa using hb) hR
    (by simpa using hT) hR0

/-- Moment-map confluent Vandermonde determinant identity (`\label{lem:jac2}`) specialized to
`specToTriPacked m`:
`(fderiv ℂ (specToTriPacked m) u).det = (∏ i, r_i) * Δ(lam)^4 / ∏ j, b_j ^ (2 * j + 1)`. -/
theorem det_fderiv_specToTriPacked_vandermonde {m : ℕ} {u : Fin (2 * m + 1) → ℂ}
    (hu : u ∈ packedHankelDomain m) :
    (fderiv ℂ (specToTriPacked m) u).det =
      (∏ i : Fin (m + 1), fullWeightsC ((packRLam m).symm u).1 i) *
        (Matrix.vandermonde ((packRLam m).symm u).2).det ^ 4 /
          ∏ j : Fin m, (((packAB m).symm (specToTriPacked m u)).2 j) ^ (2 * j.val + 1) := by
  obtain ⟨hb, _, _⟩ := reconstructTridiag_spec_packed hu
  exact det_fderiv_eq_vandermonde_pow_four_div (differentiableAt_specToTriPacked hu)
    (triMomentMapC_comp_specToTriPacked_eventuallyEq hu) (by simpa using hb)

/-- Real Cartesian Jacobian determinant of `specToTriPacked m` on `packedHankelDomain m`:
`|(fderiv ℝ (specToTriPacked m) u).det| = (∏ j, ‖b_j‖^2) / ∏ i, ‖r_i‖^2`. -/
theorem abs_det_fderiv_specToTriPacked_real {m : ℕ} {u : Fin (2 * m + 1) → ℂ}
    (hu : u ∈ packedHankelDomain m) :
    |(fderiv ℝ (specToTriPacked m) u).det| =
      (∏ j : Fin m, ‖((packAB m).symm (specToTriPacked m u)).2 j‖ ^ 2) /
        ∏ i : Fin (m + 1), ‖fullWeightsC ((packRLam m).symm u).1 i‖ ^ 2 := by
  obtain ⟨hb, _, R, hR, hR0, hT⟩ := reconstructTridiag_spec_packed hu
  exact abs_det_fderiv_real_eq_prod_norm_sq_div_of_canonical (differentiableAt_specToTriPacked hu)
    (triMomentMapC_comp_specToTriPacked_eventuallyEq hu) (by simpa using hb) hR
    (by simpa using hT) hR0

/-- Repaired Cartesian density transformation on `packedHankelDomain m` (eq. `eqmes`):
`(∏ j, ‖b_j‖ ^ (β * (j + 1) / 2 - 2)) * |(fderiv ℝ (specToTriPacked m) u).det|`
`= ‖Δ(lam)‖ ^ β * ∏ i, ‖r_i‖ ^ (β / 2 - 2)`. -/
theorem polar_density_factor_specToTriPacked {m : ℕ} {u : Fin (2 * m + 1) → ℂ}
    (hu : u ∈ packedHankelDomain m) (β : ℝ) :
    (∏ j : Fin m, ‖((packAB m).symm (specToTriPacked m u)).2 j‖ ^
        (β * ((j.1 + 1 : ℕ) : ℝ) / 2 - 2)) *
      |(fderiv ℝ (specToTriPacked m) u).det| =
      ‖(Matrix.vandermonde ((packRLam m).symm u).2).det‖ ^ β *
        ∏ i : Fin (m + 1), ‖fullWeightsC ((packRLam m).symm u).1 i‖ ^ (β / 2 - 2) := by
  let b := ((packAB m).symm (specToTriPacked m u)).2
  let r := fullWeightsC ((packRLam m).symm u).1
  let lam := ((packRLam m).symm u).2
  obtain ⟨hb, _, R, hR, hR0, hT⟩ := reconstructTridiag_spec_packed hu
  have hb_pos : ∀ j : Fin m, 0 < ‖b j‖ := fun j ↦ norm_pos_iff.mpr (by simpa [b] using hb j)
  have hr_pos : ∀ i : Fin (m + 1), 0 < ‖r i‖ := fun i ↦
    norm_pos_iff.mpr (((mem_hankelNonzeroDomain_iff _).mp (mem_packedHankelDomain_iff.mp hu)).2.1 i)
  have hvdm_eq : ‖(Matrix.vandermonde lam).det‖ ^ 2 * (∏ i : Fin (m + 1), ‖r i‖) =
      ∏ j : Fin m, ‖b j‖ ^ (j.1 + 1) := by
    simpa [b, r, lam, hR0, norm_mul, norm_pow, norm_prod] using
      congrArg norm (vandermonde_sq_mul_prod_r_eq_prod_b hR hT)
  have hvdm_pow : ‖(Matrix.vandermonde lam).det‖ ^ β * (∏ i : Fin (m + 1), ‖r i‖ ^ (β / 2)) =
      ∏ j : Fin m, ‖b j‖ ^ (β * ((j.1 + 1 : ℕ) : ℝ) / 2) := by
    have hrpow := congrArg (fun x : ℝ ↦ x ^ (β / 2)) hvdm_eq
    have hr_nn : 0 ≤ ∏ i : Fin (m + 1), ‖r i‖ := Finset.prod_nonneg fun i _ ↦ (hr_pos i).le
    rw [Real.mul_rpow (sq_nonneg _) hr_nn, ← Real.rpow_natCast ‖(Matrix.vandermonde lam).det‖ 2,
      ← Real.rpow_mul (norm_nonneg _), show ((2 : ℕ) : ℝ) * (β / 2) = β by norm_num; ring,
      ← Real.finsetProd_rpow _ _ (fun i _ ↦ (hr_pos i).le),
      ← Real.finsetProd_rpow _ _ (fun j _ ↦ pow_nonneg (hb_pos j).le _)] at hrpow
    rw [hrpow]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Real.rpow_natCast (‖b j‖) (j.1 + 1), ← Real.rpow_mul (hb_pos j).le]; congr 1; ring
  rw [abs_det_fderiv_specToTriPacked_real hu]
  change (∏ j : Fin m, ‖b j‖ ^ (β * ((j.1 + 1 : ℕ) : ℝ) / 2 - 2)) *
      ((∏ j : Fin m, ‖b j‖ ^ 2) / ∏ i : Fin (m + 1), ‖r i‖ ^ 2) =
    ‖(Matrix.vandermonde lam).det‖ ^ β * ∏ i : Fin (m + 1), ‖r i‖ ^ (β / 2 - 2)
  have hnum : (∏ j : Fin m, ‖b j‖ ^ (β * ((j.1 + 1 : ℕ) : ℝ) / 2 - 2)) *
      (∏ j : Fin m, ‖b j‖ ^ 2) = ∏ j : Fin m, ‖b j‖ ^ (β * ((j.1 + 1 : ℕ) : ℝ) / 2) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Real.rpow_natCast (‖b j‖) 2, ← Real.rpow_add (hb_pos j)]; congr 1; norm_num
  have hden : (∏ i : Fin (m + 1), ‖r i‖ ^ (β / 2)) / (∏ i : Fin (m + 1), ‖r i‖ ^ 2) =
      ∏ i : Fin (m + 1), ‖r i‖ ^ (β / 2 - 2) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_natCast (‖r i‖) 2, ← Real.rpow_sub (hr_pos i)]; push_cast; rfl
  rw [mul_div_assoc', hnum, ← hvdm_pow, mul_div_assoc, hden]

/-! ### Polar Jacobian erratum witness (`m = 1` / `n = 2`) -/

/-- The `n = 2` (`m = 1`) polar-coordinate spectral-to-tridiagonal map sending
`(|r_1|, φ_{r_1}, λ_1, λ_2)` to `(a_1, a_2, |b_1|, arg b_1)`. -/
def polarPsi2 (p : ℝ × ℝ × ℂ × ℂ) : ℂ × ℂ × ℝ × ℝ :=
  let r₁ : ℂ := Complex.polarCoord.symm (p.1, p.2.1)
  let ab := reconstructTridiag (fun _ : Fin 1 ↦ r₁) ![p.2.2.1, p.2.2.2]
  let bp := Complex.polarCoord (ab.2 0)
  (ab.1 0, ab.1 1, bp.1, bp.2)

/-- Continuous `ℝ`-linear equivalence swapping `(a_1, a_2, |b_1|, φ_{b_1})` to
`(|b_1|, φ_{b_1}, a_1, a_2)` so that `polarSwapCLE ∘ polarPsi2` is an endomorphism of
`ℝ × ℝ × ℂ × ℂ`. -/
def polarSwapCLE : (ℂ × ℂ × ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ × ℂ × ℂ) where
  toFun q := (q.2.2.1, q.2.2.2, q.1, q.2.1)
  invFun p := (p.2.2.1, p.2.2.2, p.1, p.2.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp]
theorem polarSwapCLE_apply (q : ℂ × ℂ × ℝ × ℝ) :
    polarSwapCLE q = (q.2.2.1, q.2.2.2, q.1, q.2.1) := rfl

private lemma det_permLinear {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    LinearMap.det
      ({ toFun := fun v i ↦ v (σ i), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
        (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) = (Equiv.Perm.sign σ : ℂ) := by
  let L : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun v i ↦ v (σ i), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  change L.det = _
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℂ (Fin n)) L]
  have hm : LinearMap.toMatrix (Pi.basisFun ℂ (Fin n)) (Pi.basisFun ℂ (Fin n)) L =
      (1 : Matrix (Fin n) (Fin n) ℂ).submatrix σ id := by
    ext i j; simp [L, Pi.single_apply, Matrix.one_apply, eq_comm]
  rw [hm, Matrix.det_permute, Matrix.det_one, mul_one]

private lemma witness_mem_hankelNonzeroDomain_one :
    (fun _ : Fin 1 ↦ (1 / 3 : ℂ), ![1, 0]) ∈ hankelNonzeroDomain 1 := by
  have hr0 : fullWeightsC (fun _ : Fin 1 ↦ (1 / 3 : ℂ)) 0 = 1 / 3 := by
    rw [← Fin.castSucc_zero, fullWeightsC_castSucc]
  have hr1 : fullWeightsC (fun _ : Fin 1 ↦ (1 / 3 : ℂ)) 1 = 2 / 3 := by
    change fullWeightsC (fun _ : Fin 1 ↦ (1 / 3 : ℂ)) (Fin.last 1) = 2 / 3
    rw [fullWeightsC_last, Fin.sum_univ_one]; norm_num
  refine (mem_hankelNonzeroDomain_iff _).mpr ⟨?_, ?_, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
  · intro k; fin_cases k
    · change fullWeightsC (fun _ : Fin 1 ↦ (1 / 3 : ℂ)) 0 ≠ 0
      rw [hr0]; norm_num
    · change fullWeightsC (fun _ : Fin 1 ↦ (1 / 3 : ℂ)) 1 ≠ 0
      rw [hr1]; norm_num
  · intro k; fin_cases k
    · change hankelDet ![1, 0] (fullWeightsC (fun _ : Fin 1 ↦ (1 / 3 : ℂ))) 1 ≠ 0
      rw [hankelDet_one, sum_fullWeightsC]; exact one_ne_zero
    · change hankelDet ![1, 0] (fullWeightsC (fun _ : Fin 1 ↦ (1 / 3 : ℂ))) 2 ≠ 0
      rw [hankelDet_full_eq_vandermonde_sq_mul_prod, Matrix.det_fin_two, Fin.prod_univ_two,
        hr0, hr1]
      simp only [Matrix.vandermonde_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      norm_num

private lemma witness_reconstructTridiag_one :
    reconstructTridiag (fun _ : Fin 1 ↦ (1 / 3 : ℂ)) ![1, 0] =
      (![(2 / 3 : ℂ), (1 / 3 : ℂ)], ![(2 / 9 : ℂ)]) := by
  let r' : Fin 1 → ℂ := fun _ ↦ 1 / 3
  let lam : Fin 2 → ℂ := ![1, 0]
  have hr0 : fullWeightsC r' 0 = 1 / 3 := by
    rw [← Fin.castSucc_zero, fullWeightsC_castSucc]
  have hr1 : fullWeightsC r' 1 = 2 / 3 := by
    change fullWeightsC r' (Fin.last 1) = 2 / 3
    rw [fullWeightsC_last, Fin.sum_univ_one]; dsimp only [r']; norm_num
  have ha0 : lanczosA (fullWeightsC r') lam 0 = 1 / 3 := by
    rw [lanczosA_def, Fin.sum_univ_two, lanczosRow_zero, lanczosCol_zero, hr0, hr1]
    dsimp only [lam, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hb0 : lanczosB (fullWeightsC r') lam 0 = 2 / 9 := by
    rw [lanczosB_def, Fin.sum_univ_two, lanczosRow_one, lanczosRow_one, lanczosCol_zero,
      hr0, hr1, ha0]
    dsimp only [lam, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have ha1 : lanczosA (fullWeightsC r') lam 1 = 2 / 3 := by
    rw [lanczosA_def, Fin.sum_univ_two, lanczosRow_one, lanczosRow_one, lanczosCol_one,
      lanczosCol_one, hr0, hr1, ha0, hb0]
    dsimp only [lam, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
  · fin_cases i
    · exact ha1
    · exact ha0
  · fin_cases j
    exact hb0

private def assocPolarCLE : (ℝ × ℝ × ℂ × ℂ) ≃L[ℝ] ((ℝ × ℝ) × (ℂ × ℂ)) where
  toFun p := ((p.1, p.2.1), (p.2.2.1, p.2.2.2))
  invFun q := (q.1.1, q.1.2, q.2.1, q.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp]
private lemma assocPolarCLE_apply (p : ℝ × ℝ × ℂ × ℂ) :
    assocPolarCLE p = ((p.1, p.2.1), (p.2.2.1, p.2.2.2)) := rfl

@[simp]
private lemma assocPolarCLE_symm_apply (q : (ℝ × ℝ) × (ℂ × ℂ)) :
    assocPolarCLE.symm q = (q.1.1, q.1.2, q.2.1, q.2.2) := rfl

private def pairToTri3InCLE : ((ℝ × ℝ) × (ℂ × ℂ)) ≃L[ℝ] (Fin 3 → ℂ) where
  toFun q := ![Complex.equivRealProdCLM.symm q.1, q.2.1, q.2.2]
  invFun v := (Complex.equivRealProdCLM (v 0), (v 1, v 2))
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp [Complex.real_smul]
  left_inv q := by ext <;> simp
  right_inv v := by
    ext i; fin_cases i
    · exact Complex.equivRealProdCLM.symm_apply_apply (v 0)
    · rfl
    · rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp]
private lemma pairToTri3InCLE_apply (q : (ℝ × ℝ) × (ℂ × ℂ)) :
    pairToTri3InCLE q = ![Complex.equivRealProdCLM.symm q.1, q.2.1, q.2.2] := rfl

@[simp]
private lemma pairToTri3InCLE_symm_apply (v : Fin 3 → ℂ) :
    pairToTri3InCLE.symm v = (Complex.equivRealProdCLM (v 0), (v 1, v 2)) := rfl

private def cyc3Perm : Equiv.Perm (Fin 3) :=
  ⟨![2, 0, 1], ![1, 2, 0], fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩

private def cyc3CLE : (Fin 3 → ℂ) ≃L[ℝ] (Fin 3 → ℂ) where
  toFun v i := v (cyc3Perm i)
  invFun w i := w (cyc3Perm.symm i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := funext fun i ↦ by simp
  right_inv w := funext fun i ↦ by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp]
private lemma cyc3CLE_apply (v : Fin 3 → ℂ) (i : Fin 3) :
    cyc3CLE v i = v (cyc3Perm i) := rfl

private lemma abs_det_conjCLE {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F) (L : E →L[ℝ] E) :
    (e.toContinuousLinearMap ∘L L ∘L e.symm.toContinuousLinearMap).det = L.det := by
  change LinearMap.det (e.toLinearEquiv.toLinearMap ∘ₗ L.toLinearMap ∘ₗ
    e.toLinearEquiv.symm.toLinearMap) = L.det
  rw [LinearMap.det_conj L.toLinearMap e.toLinearEquiv]

private lemma det_prodMap_diag2 (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (a : ℝ)
    (hA : ∀ x y : ℝ, A (x, y) = (x, a * y)) :
    ((A.prodMap (ContinuousLinearMap.id ℝ (ℂ × ℂ))).toLinearMap).det = a := by
  have heq : A.toLinearMap =
      LinearMap.prodMap (LinearMap.id (R := ℝ) (M := ℝ))
        (a • LinearMap.id (R := ℝ) (M := ℝ)) := by
    apply LinearMap.ext; rintro ⟨x, y⟩; exact hA x y
  change (LinearMap.prodMap A.toLinearMap (LinearMap.id (R := ℝ) (M := ℂ × ℂ))).det = a
  rw [heq, LinearMap.det_prodMap, LinearMap.det_id, mul_one,
    LinearMap.det_prodMap, LinearMap.det_id, one_mul,
    LinearMap.det_smul, Module.finrank_self, pow_one, LinearMap.det_id, mul_one]

/-- At `p₀ = (1/3, 0, 1, 0)` (corresponding to `r₁ = 1/3`, `r₂ = 2/3`, `λ = ![1, 0]`, `b₀ = 2/9`),
`polarSwapCLE ∘ polarPsi2` is `ℝ`-differentiable and its Jacobian determinant has absolute value
`3 / 2`. -/
theorem abs_det_fderiv_polarPsi2_at_witness :
    let p₀ : ℝ × ℝ × ℂ × ℂ := (1 / 3, 0, 1, 0)
    DifferentiableAt ℝ (polarSwapCLE ∘ polarPsi2) p₀ ∧
      |(fderiv ℝ (polarSwapCLE ∘ polarPsi2) p₀).det| = 3 / 2 := by
  intro p₀
  let u₀ : Fin 3 → ℂ := packRLam 1 (fun _ : Fin 1 ↦ (1 / 3 : ℂ), ![1, 0])
  have hu₀ : u₀ ∈ packedHankelDomain 1 := by
    simpa [u₀, packedHankelDomain] using witness_mem_hankelNonzeroDomain_one
  let g₁ : (ℝ × ℝ × ℂ × ℂ) → (Fin 3 → ℂ) := fun p ↦
    pairToTri3InCLE (polarCoord.symm (p.1, p.2.1), (p.2.2.1, p.2.2.2))
  let g₂ : (Fin 3 → ℂ) → (Fin 3 → ℂ) := specToTriPacked 1
  let g₃ : (Fin 3 → ℂ) → (ℝ × ℝ × ℂ × ℂ) := fun v ↦
    assocPolarCLE.symm (Complex.polarCoord (v 2), (v 0, v 1))
  have hcomp : polarSwapCLE ∘ polarPsi2 = g₃ ∘ g₂ ∘ g₁ := by
    funext p
    have hg₁ : g₁ p = packRLam 1 (fun _ : Fin 1 ↦ Complex.polarCoord.symm (p.1, p.2.1),
        ![p.2.2.1, p.2.2.2]) := by
      ext k; fin_cases k <;> simp [g₁, packRLam_apply]
      simp [Complex.equivRealProdCLM_symm_apply]; ring
    have hg₂ : g₂ (g₁ p) =
        packAB 1 (reconstructTridiag (fun _ : Fin 1 ↦ Complex.polarCoord.symm (p.1, p.2.1))
          ![p.2.2.1, p.2.2.2]) := by rw [hg₁]; exact specToTriPacked_packRLam 1 _ _
    simp [g₃, hg₂, polarPsi2, packAB_apply]
  have hg₁_u₀ : g₁ p₀ = u₀ := by
    ext k; fin_cases k <;> simp [g₁, p₀, u₀, packRLam_apply, Complex.equivRealProdCLM_symm_apply]
  have hsp_u₀ : specToTriPacked 1 u₀ =
      packAB 1 (![(2 / 3 : ℂ), (1 / 3 : ℂ)], ![(2 / 9 : ℂ)]) := by
    dsimp only [u₀]; rw [specToTriPacked_packRLam, witness_reconstructTridiag_one]
  let D_in : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((1 / 3 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hD_in : HasFDerivAt polarCoord.symm D_in (1 / 3, 0) := by
    have hfd := hasFDerivAt_polarCoord_symm (1 / 3, 0)
    have heq : fderivPolarCoordSymm (1 / 3, 0) = D_in := by
      apply ContinuousLinearMap.ext; rintro ⟨x, y⟩
      simp [D_in, fderivPolarCoordSymm]
    exact heq ▸ hfd
  let D₁ : (ℝ × ℝ × ℂ × ℂ) →L[ℝ] (Fin 3 → ℂ) :=
    pairToTri3InCLE.toContinuousLinearMap ∘L (D_in.prodMap (ContinuousLinearMap.id ℝ (ℂ × ℂ))) ∘L
      assocPolarCLE.toContinuousLinearMap
  have hg₁_fd : HasFDerivAt g₁ D₁ p₀ := by
    have hprod : HasFDerivAt (fun q : (ℝ × ℝ) × (ℂ × ℂ) ↦ (polarCoord.symm q.1, q.2))
        (D_in.prodMap (ContinuousLinearMap.id ℝ (ℂ × ℂ))) (assocPolarCLE p₀) :=
      (HasFDerivAt.comp (assocPolarCLE p₀) hD_in hasFDerivAt_fst).prodMk hasFDerivAt_snd
    simpa [g₁, D₁, Function.comp_def] using
      pairToTri3InCLE.hasFDerivAt.comp p₀ (hprod.comp p₀ assocPolarCLE.hasFDerivAt)
  let D₂ : (Fin 3 → ℂ) →L[ℝ] (Fin 3 → ℂ) := (fderiv ℂ (specToTriPacked 1) u₀).restrictScalars ℝ
  have hg₂_fd : HasFDerivAt g₂ D₂ (g₁ p₀) := by
    rw [hg₁_u₀]; exact (differentiableAt_specToTriPacked hu₀).hasFDerivAt.restrictScalars ℝ
  let D_out : ℂ →L[ℝ] (ℝ × ℝ) := Complex.reCLM.prod ((9 / 2 : ℝ) • Complex.imCLM)
  have hD_out : HasFDerivAt (fun z : ℂ ↦ Complex.polarCoord z) D_out (2 / 9 : ℂ) := by
    have hnorm : HasFDerivAt (fun z : ℂ ↦ ‖z‖) Complex.reCLM (2 / 9 : ℂ) := by
      have hr2 := (hasDerivAt_pow 2 ((2 / 9 : ℂ).re)).comp_hasFDerivAt (2 / 9 : ℂ)
        Complex.reCLM.hasFDerivAt
      have hi2 := (hasDerivAt_pow 2 ((2 / 9 : ℂ).im)).comp_hasFDerivAt (2 / 9 : ℂ)
        Complex.imCLM.hasFDerivAt
      have hsq : (2 / 9 : ℂ).re ^ 2 + (2 / 9 : ℂ).im ^ 2 = 4 / 81 := by norm_num
      have hrt := (Real.hasDerivAt_sqrt (by norm_num : (4 / 81 : ℝ) ≠ 0)).comp_hasFDerivAt_of_eq
        (2 / 9 : ℂ) (hr2.add hi2) hsq.symm
      have hfun : ((fun x : ℝ ↦ √x) ∘
          (((fun x : ℝ ↦ x ^ 2) ∘ Complex.re) + ((fun x : ℝ ↦ x ^ 2) ∘ Complex.im))) =
          fun z : ℂ ↦ ‖z‖ := by
        funext z; simp [Function.comp_apply, Complex.norm_def, Complex.normSq_apply, sq]
      rw [hfun] at hrt
      have hfd_eq :
          (1 / (2 * √(4 / 81 : ℝ))) •
              (((2 : ℕ) * (2 / 9 : ℂ).re ^ (2 - 1)) • Complex.reCLM +
                ((2 : ℕ) * (2 / 9 : ℂ).im ^ (2 - 1)) • Complex.imCLM) =
            Complex.reCLM := ContinuousLinearMap.ext fun v ↦ by
        simp only [smul_apply, add_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]
        rw [show √(4 / 81 : ℝ) = 2 / 9 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]
        norm_num
        linarith
      exact hfd_eq ▸ hrt
    have harg : HasFDerivAt Complex.arg ((9 / 2 : ℝ) • Complex.imCLM) (2 / 9 : ℂ) := by
      have ha := (hasDerivAt_id (2 / 9 : ℂ)).hasFDerivAt_arg (Or.inl (by norm_num))
      have hfd_eq : Complex.imCLM ∘L
          (ContinuousLinearMap.toSpanSingleton ℂ ((1 : ℂ) / id (2 / 9 : ℂ))).restrictScalars ℝ =
          (9 / 2 : ℝ) • Complex.imCLM := by
        rw [show (1 : ℂ) / id (2 / 9 : ℂ) = ((9 / 2 : ℝ) : ℂ) by simp]
        ext v; simp; ring
      exact hfd_eq ▸ ha
    exact (hnorm.prodMk harg).congr_of_eventuallyEq
      (Filter.Eventually.of_forall Complex.polarCoord_apply)
  let D₃ : (Fin 3 → ℂ) →L[ℝ] (ℝ × ℝ × ℂ × ℂ) :=
    assocPolarCLE.symm.toContinuousLinearMap ∘L
      (D_out.prodMap (ContinuousLinearMap.id ℝ (ℂ × ℂ))) ∘L
      (ContinuousLinearMap.proj 2).prod
        ((ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 1))
  have hg₃_fd : HasFDerivAt g₃ D₃ (g₂ (g₁ p₀)) := by
    have hv2 : g₂ (g₁ p₀) 2 = (2 / 9 : ℂ) := by
      rw [hg₁_u₀]; change specToTriPacked 1 u₀ 2 = 2 / 9; rw [hsp_u₀, packAB_apply]; simp
    have hD_out' : HasFDerivAt (fun z : ℂ ↦ Complex.polarCoord z) D_out (g₂ (g₁ p₀) 2) :=
      hv2.symm ▸ hD_out
    have hpc := HasFDerivAt.comp (f := fun v : Fin 3 → ℂ ↦ v 2) (g₂ (g₁ p₀)) hD_out'
      (hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) (g₂ (g₁ p₀)))
    have hp01 := (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) (g₂ (g₁ p₀))).prodMk
      (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) (g₂ (g₁ p₀)))
    have hraw := assocPolarCLE.symm.hasFDerivAt.comp (g₂ (g₁ p₀)) (hpc.prodMk hp01)
    have hD₃_eq : assocPolarCLE.symm.toContinuousLinearMap ∘L
        ((D_out ∘L ContinuousLinearMap.proj 2).prod
          ((ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 1))) = D₃ :=
      ContinuousLinearMap.ext fun _ ↦ rfl
    exact hD₃_eq ▸ hraw
  have htot := hg₃_fd.comp p₀ (hg₂_fd.comp p₀ hg₁_fd)
  rw [← hcomp] at htot
  refine ⟨htot.differentiableAt, ?_⟩
  rw [htot.fderiv]
  have hconj_e : assocPolarCLE.toContinuousLinearMap ∘L (D₃ ∘L D₂ ∘L D₁) ∘L
      assocPolarCLE.symm.toContinuousLinearMap =
      ((D_out ∘L Complex.equivRealProdCLM.symm.toContinuousLinearMap).prodMap
        (ContinuousLinearMap.id ℝ (ℂ × ℂ))) ∘L
      (pairToTri3InCLE.symm.toContinuousLinearMap ∘L (cyc3CLE.toContinuousLinearMap ∘L D₂) ∘L
        pairToTri3InCLE.toContinuousLinearMap) ∘L
      (D_in.prodMap (ContinuousLinearMap.id ℝ (ℂ × ℂ))) := by
    apply ContinuousLinearMap.ext; rintro ⟨⟨x, y⟩, z₁, z₂⟩
    simp [D₃, D₁, cyc3Perm, Complex.equivRealProdCLM_symm_apply]
  rw [← abs_det_conjCLE assocPolarCLE (D₃ ∘L D₂ ∘L D₁), hconj_e, ContinuousLinearMap.det,
    ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp, LinearMap.det_comp, abs_mul, abs_mul]
  have hdet_in := det_prodMap_diag2 D_in (1 / 3) (fun x y ↦ by simp [D_in])
  have hdet_out := det_prodMap_diag2 (D_out ∘L Complex.equivRealProdCLM.symm.toContinuousLinearMap)
    (9 / 2) (fun x y ↦ by simp [D_out, Complex.equivRealProdCLM_symm_apply])
  have hdet_mid : |(pairToTri3InCLE.symm.toContinuousLinearMap ∘L
      (cyc3CLE.toContinuousLinearMap ∘L D₂) ∘L
      pairToTri3InCLE.toContinuousLinearMap).toLinearMap.det| = 1 := by
    let e := pairToTri3InCLE.symm
    change |(e.toContinuousLinearMap ∘L (cyc3CLE.toContinuousLinearMap ∘L D₂) ∘L
      e.symm.toContinuousLinearMap).det| = 1
    rw [abs_det_conjCLE e _, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp, abs_mul]
    have hD₂ : |D₂.toLinearMap.det| = 1 := by
      have hfd := ((differentiableAt_specToTriPacked hu₀).fderiv_restrictScalars (𝕜 := ℝ)).symm
      change |D₂.det| = 1
      rw [show D₂ = fderiv ℝ (specToTriPacked 1) u₀ from hfd,
        abs_det_fderiv_specToTriPacked_real hu₀, hsp_u₀, ContinuousLinearEquiv.symm_apply_apply]
      have hw0 : fullWeightsC (fun _ : Fin 1 ↦ (1 / 3 : ℂ)) 0 = 1 / 3 := by
        rw [← Fin.castSucc_zero, fullWeightsC_castSucc]
      have hw1 : fullWeightsC (fun _ : Fin 1 ↦ (1 / 3 : ℂ)) 1 = 2 / 3 := by
        change fullWeightsC (fun _ : Fin 1 ↦ (1 / 3 : ℂ)) (Fin.last 1) = 2 / 3
        rw [fullWeightsC_last, Fin.sum_univ_one]; norm_num
      dsimp only [u₀]
      rw [ContinuousLinearEquiv.symm_apply_apply, Fin.prod_univ_one, Fin.prod_univ_two, hw0, hw1]
      dsimp only [Matrix.cons_val_zero]
      norm_num
    let cyc3C : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
      { toFun := fun v i ↦ v (cyc3Perm i), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hcyc : |cyc3CLE.toContinuousLinearMap.toLinearMap.det| = 1 := by
      change |(cyc3C.restrictScalars ℝ).det| = 1
      rw [LinearMap.det_restrictScalars_eq_normSq, det_permLinear cyc3Perm]
      rcases Int.units_eq_one_or (Equiv.Perm.sign cyc3Perm) with h | h <;> simp [h]
    change |cyc3CLE.toContinuousLinearMap.toLinearMap.det| * |D₂.toLinearMap.det| = 1
    rw [hcyc, hD₂, mul_one]
  rw [hdet_out, hdet_mid, hdet_in]; norm_num

/-- Polar Jacobian comparison witness at `n = 2` (`m = 1`): at `r₁ = 1/3`, `r₂ = 2/3`,
`λ = ![1, 0]`, `b₁ = 2/9`, the polar Jacobian `|b₁| / (|r₁| * |r₂|^2) = 3/2` differs from
`|b₁| / (|r₁| * |r₂|) = 1` (the v1 polar-coordinate formula, updated to Cartesian Lebesgue
measure in `betaEnsembles_revised.tex` Theorem 3.1). -/
theorem polar_jacobian_erratum_witness :
    let r₁ : ℂ := 1 / 3
    let r₂ : ℂ := 1 - r₁
    let b₁ : ℂ := (reconstructTridiag (fun _ : Fin 1 ↦ r₁) ![1, 0]).2 0
    ‖b₁‖ / (‖r₁‖ * ‖r₂‖ ^ 2) = 3 / 2 ∧
      ‖b₁‖ / (‖r₁‖ * ‖r₂‖) = 1 ∧
      ‖b₁‖ / (‖r₁‖ * ‖r₂‖ ^ 2) ≠ ‖b₁‖ / (‖r₁‖ * ‖r₂‖) := by
  intro r₁ r₂ b₁
  have hb₁ : b₁ = (2 / 9 : ℂ) := by
    change (reconstructTridiag (fun _ : Fin 1 ↦ (1 / 3 : ℂ)) ![1, 0]).2 0 = 2 / 9
    rw [witness_reconstructTridiag_one]; rfl
  have hr₂ : r₂ = (2 / 3 : ℂ) := by dsimp [r₂, r₁]; norm_num
  have hnb : ‖b₁‖ = 2 / 9 := by rw [hb₁]; norm_num
  have hnr1 : ‖r₁‖ = 1 / 3 := by dsimp [r₁]; norm_num
  have hnr2 : ‖r₂‖ = 2 / 3 := by rw [hr₂]; norm_num
  refine ⟨?_, ?_, ?_⟩ <;> rw [hnb, hnr1, hnr2] <;> norm_num

/-! ### Full-measure image of `packedSpectralChamber m` -/

private def tridiagMatRing {R : Type*} [CommRing R] {m : ℕ} (a : Fin (m + 1) → R)
    (b : Fin m → R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun i j ↦
    if i = j then a i.rev else if _ : i.1 + 1 = j.1 then 1
    else if _ : j.1 + 1 = i.1 then b ⟨m - 1 - j.1, by omega⟩ else 0

private lemma mapMatrix_tridiagMatRing {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {m : ℕ} (a : Fin (m + 1) → R) (b : Fin m → R) :
    φ.mapMatrix (tridiagMatRing a b) = tridiagMatRing (φ ∘ a) (φ ∘ b) := by
  ext i j; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, tridiagMatRing, Matrix.of_apply]
  split_ifs <;> simp

private lemma volume_ker_ne_top_eq_zero {N : ℕ} (L : (Fin N → ℂ) →ₗ[ℝ] ℝ) (hL : L ≠ 0) :
    volume (LinearMap.ker L : Set (Fin N → ℂ)) = 0 := by
  refine Measure.addHaar_submodule volume (LinearMap.ker L) fun htop ↦
    hL (LinearMap.ext fun v ↦ ?_)
  have hv : v ∈ LinearMap.ker L := htop ▸ Submodule.mem_top; simpa using hv

private lemma volume_coord_eq_zero {N : ℕ} (k : Fin N) : volume {v : Fin N → ℂ | v k = 0} = 0 := by
  let L : (Fin N → ℂ) →ₗ[ℝ] ℝ :=
    Complex.reCLM.toLinearMap.comp (((LinearMap.proj k : (Fin N → ℂ) →ₗ[ℂ] ℂ)).restrictScalars ℝ)
  have hL : L ≠ 0 := fun h ↦ by
    have hv := congrArg (fun f : (Fin N → ℂ) →ₗ[ℝ] ℝ ↦ f (Pi.single k (1 : ℂ))) h
    simp [L] at hv
  exact measure_mono_null (fun v hv ↦ by simp [L, show v k = 0 from hv])
    (volume_ker_ne_top_eq_zero L hL)

private lemma volume_re_eq_zero {m : ℕ} {i j : Fin (m + 1)} (hij : i ≠ j) :
    volume {u : Fin (2 * m + 1) → ℂ |
      (((packRLam m).symm u).2 i).re = (((packRLam m).symm u).2 j).re} = 0 := by
  let L : (Fin (2 * m + 1) → ℂ) →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ (((packRLam m).symm u).2 i).re - (((packRLam m).symm u).2 j).re
      map_add' := fun u v ↦ by simp; ring
      map_smul' := fun c u ↦ by simp; ring }
  have hL : L ≠ 0 := fun h ↦ by
    have hv := congrArg (fun f : (Fin (2 * m + 1) → ℂ) →ₗ[ℝ] ℝ ↦
      f (packRLam m (0, Pi.single i (1 : ℂ)))) h
    dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply] at hv
    rw [ContinuousLinearEquiv.symm_apply_apply] at hv; simp [hij.symm] at hv
  exact measure_mono_null (fun u hu ↦ by simpa [L, sub_eq_zero] using hu)
    (volume_ker_ne_top_eq_zero L hL)

private lemma volume_nonsep_tridiag_eq_zero (m : ℕ) :
    volume {v : Fin (2 * m + 1) → ℂ |
      ¬ ((tridiagMat ((packAB m).symm v).1 ((packAB m).symm v).2).charpoly).Separable} = 0 := by
  let aPoly : Fin (m + 1) → MvPolynomial (Fin (2 * m + 1)) ℂ :=
    fun i ↦ MvPolynomial.X (abIndexEquiv m (Sum.inl i))
  let bPoly : Fin m → MvPolynomial (Fin (2 * m + 1)) ℂ :=
    fun j ↦ MvPolynomial.X (abIndexEquiv m (Sum.inr j))
  let TPoly := tridiagMatRing aPoly bPoly
  let discPoly : MvPolynomial (Fin (2 * m + 1)) ℂ := TPoly.charpoly.discr
  have hev_char : ∀ v : Fin (2 * m + 1) → ℂ,
      TPoly.charpoly.map (MvPolynomial.eval v) =
        (tridiagMat ((packAB m).symm v).1 ((packAB m).symm v).2).charpoly := fun v ↦ by
    rw [← Matrix.charpoly_map]
    change (TPoly.map (MvPolynomial.eval v)).charpoly = _
    rw [← RingHom.mapMatrix_apply, mapMatrix_tridiagMatRing]
    congr 1; ext i j
    simp only [tridiagMatRing, tridiagMat_def, genTridiagMat_def, Matrix.of_apply,
      Function.comp_apply, aPoly, bPoly]
    split_ifs <;> simp
  have hev_sep : ∀ v : Fin (2 * m + 1) → ℂ,
      ((tridiagMat ((packAB m).symm v).1 ((packAB m).symm v).2).charpoly).Separable ↔
        MvPolynomial.eval v discPoly ≠ 0 := fun v ↦ by
    rw [← hev_char v]
    refine TPoly.charpoly.separable_map_iff_map_discr_ne_zero (MvPolynomial.eval v) ?_
    rw [(Matrix.charpoly_monic TPoly).leadingCoeff, map_one]; exact one_ne_zero
  let a₀ : Fin (m + 1) → ℂ := fun i ↦ (i.1 : ℂ)
  let v₀ : Fin (2 * m + 1) → ℂ := packAB m (a₀, 0)
  have hsep₀ :
      ((tridiagMat ((packAB m).symm v₀).1 ((packAB m).symm v₀).2).charpoly).Separable := by
    have ha : ((packAB m).symm v₀).1 = a₀ := by simp [v₀]
    have hb : ((packAB m).symm v₀).2 = 0 := by simp [v₀]
    rw [ha, hb]
    have hupper : (Matrix.charmatrix (tridiagMat a₀ 0)).BlockTriangular id := by
      intro i j hij; have hlt : j.1 < i.1 := hij
      have h1 : i ≠ j := fun h ↦ by subst h; omega
      have h2 : i.1 + 1 ≠ j.1 := by omega
      rw [Matrix.charmatrix_apply_ne _ _ _ h1]
      by_cases h3 : j.1 + 1 = i.1
      · simp [tridiagMat_subdiag a₀ 0 h3]
      · simp [tridiagMat_apply_eq_zero a₀ 0 h1 h2 h3]
    have hcp : (tridiagMat a₀ 0).charpoly =
        ∏ i : Fin (m + 1), (Polynomial.X - Polynomial.C (a₀ i.rev)) := by
      rw [Matrix.charpoly, Matrix.det_of_isUpperTriangular hupper]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [Matrix.charmatrix_apply_eq, tridiagMat_diag]
    rw [hcp, Polynomial.separable_prod_X_sub_C_iff]
    intro i j hij
    exact Fin.rev_inj.mp (Fin.ext (Nat.cast_injective (hij : ((i.rev : Fin (m + 1)).1 : ℂ) = _)))
  have hdisc_ne : discPoly ≠ 0 := fun h0 ↦ by
    have hne := (hev_sep v₀).mp hsep₀; rw [h0, map_zero] at hne; exact hne rfl
  rw [show {v : Fin (2 * m + 1) → ℂ |
      ¬ ((tridiagMat ((packAB m).symm v).1 ((packAB m).symm v).2).charpoly).Separable} =
      {v | MvPolynomial.eval v discPoly = 0} from by ext v; simp [hev_sep v]]
  exact MvPolynomial.volume_setOfPred_eval_eq_zero discPoly hdisc_ne

private lemma permConj_canonical {m : ℕ} (R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (lam : Fin (m + 1) → ℂ) (hR : IsCanonicalEigenbasis R) (σ : Equiv.Perm (Fin (m + 1))) :
    let Rσ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.of fun i k ↦ R i (σ k)
    IsCanonicalEigenbasis Rσ ∧ Rσ 0 = R 0 ∘ σ ∧
      Rσ * Matrix.diagonal (lam ∘ σ) * Rσ⁻¹ = R * Matrix.diagonal lam * R⁻¹ := by
  intro Rσ
  let Lσ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.of fun k j ↦ R⁻¹ (σ k) j
  have hRL : Rσ * Lσ = 1 := by
    ext i j; rw [Matrix.mul_apply]
    change ∑ k : Fin (m + 1), R i (σ k) * R⁻¹ (σ k) j = (1 : Matrix _ _ ℂ) i j
    rw [Equiv.sum_comp σ (fun s ↦ R i s * R⁻¹ s j), ← Matrix.mul_apply,
      Matrix.mul_nonsing_inv _ hR.1]
  have hunit : IsUnit Rσ.det := by
    have hdet : Rσ.det * Lσ.det = 1 := by rw [← Matrix.det_mul, hRL, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet)
  have hinv : Rσ⁻¹ = Lσ := Matrix.inv_eq_right_inv hRL
  refine ⟨⟨hunit, fun k ↦ ?_⟩, rfl, ?_⟩
  · rw [hinv]; exact hR.2 (σ k)
  · rw [hinv]; ext i j; rw [Matrix.mul_apply, Matrix.mul_apply]; simp_rw [Matrix.mul_diagonal]
    exact Equiv.sum_comp σ (fun s ↦ R i s * lam s * R⁻¹ s j)

private lemma canonical_mem_packedHankelDomain {m : ℕ} {a : Fin (m + 1) → ℂ} {b : Fin m → ℂ}
    (hb : ∀ j : Fin m, b j ≠ 0) {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    {lam : Fin (m + 1) → ℂ} (hinj : Function.Injective lam)
    (hR : IsCanonicalEigenbasis R) (hT : tridiagMat a b = R * Matrix.diagonal lam * R⁻¹) :
    let u := packRLam m (fun j : Fin m ↦ R 0 j.castSucc, lam)
    u ∈ packedHankelDomain m ∧ specToTriPacked m u = packAB m (a, b) :=
  ⟨by rw [mem_packedHankelDomain_iff, ContinuousLinearEquiv.symm_apply_apply]
      exact mem_hankelNonzeroDomain_of_canonical hb hinj hR hT,
   by rw [specToTriPacked_packRLam, reconstructTridiag_of_canonical hb hinj hR hT]⟩

/-- The complement of `specToTriPacked m '' packedSpectralChamber m` in `Fin (2 * m + 1) → ℂ`
has Lebesgue measure zero. -/
theorem volume_compl_image_specToTriPacked_eq_zero (m : ℕ) :
    volume (Set.univ \ (specToTriPacked m '' packedSpectralChamber m)) = 0 := by
  let B₀ : Set (Fin (2 * m + 1) → ℂ) := {v | ∃ j : Fin m, ((packAB m).symm v).2 j = 0}
  let S_nonsep : Set (Fin (2 * m + 1) → ℂ) :=
    {v | ¬ ((tridiagMat ((packAB m).symm v).1 ((packAB m).symm v).2).charpoly).Separable}
  let S_eqRe : Set (Fin (2 * m + 1) → ℂ) :=
    {v | (∀ j : Fin m, ((packAB m).symm v).2 j ≠ 0) ∧
      ((tridiagMat ((packAB m).symm v).1 ((packAB m).symm v).2).charpoly).Separable ∧
      ∃ z₁ z₂ : ℂ, z₁ ≠ z₂ ∧
        (tridiagMat ((packAB m).symm v).1 ((packAB m).symm v).2).charpoly.IsRoot z₁ ∧
        (tridiagMat ((packAB m).symm v).1 ((packAB m).symm v).2).charpoly.IsRoot z₂ ∧
        z₁.re = z₂.re}
  have hB₀ : volume B₀ = 0 := by
    have heq : B₀ = ⋃ j : Fin m, {v : Fin (2 * m + 1) → ℂ | v ⟨m + 1 + j.1, by omega⟩ = 0} := by
      ext v; simp [B₀]
    rw [heq, measure_iUnion_null_iff]; exact fun j ↦ volume_coord_eq_zero ⟨m + 1 + j.1, by omega⟩
  have hS_nonsep : volume S_nonsep = 0 := volume_nonsep_tridiag_eq_zero m
  let H_eqRe : Set (Fin (2 * m + 1) → ℂ) :=
    ⋃ (i : Fin (m + 1)) (j : Fin (m + 1)) (_ : i ≠ j),
      {u : Fin (2 * m + 1) → ℂ |
        (((packRLam m).symm u).2 i).re = (((packRLam m).symm u).2 j).re}
  have hH_zero : volume H_eqRe = 0 := by
    simp only [H_eqRe, measure_iUnion_null_iff]; exact fun i j hij ↦ volume_re_eq_zero hij
  have hS_eqRe_sub : S_eqRe ⊆ specToTriPacked m '' (packedHankelDomain m ∩ H_eqRe) := by
    intro v ⟨hb, hsep, z₁, z₂, hzne, hz1, hz2, hzre⟩
    let a := ((packAB m).symm v).1; let b := ((packAB m).symm v).2
    obtain ⟨R, lam, hinj, hR, hT⟩ := exists_canonical_diagonalization_of_isSimpleTridiag
      ((isSimpleTridiag_iff_charpoly_separable a hb).mpr hsep)
    obtain ⟨hu_dom, hrec⟩ := canonical_mem_packedHankelDomain hb hinj hR hT
    have hcp : (tridiagMat a b).charpoly =
        ∏ i : Fin (m + 1), (Polynomial.X - Polynomial.C (lam i)) :=
      charpoly_eq_prod_of_conj_diagonal hR.1 hT
    have hroot : ∀ z : ℂ, (tridiagMat a b).charpoly.IsRoot z → ∃ i : Fin (m + 1), lam i = z :=
      fun z hz ↦ by
        rw [Polynomial.IsRoot, hcp, Polynomial.eval_prod] at hz
        obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hz
        exact ⟨i, by simpa [sub_eq_zero, eq_comm] using hi⟩
    obtain ⟨i₁, hi₁⟩ := hroot z₁ hz1; obtain ⟨i₂, hi₂⟩ := hroot z₂ hz2
    refine ⟨packRLam m (fun j ↦ R 0 j.castSucc, lam), ⟨hu_dom, ?_⟩, by simpa [a, b] using hrec⟩
    simp only [H_eqRe, mem_iUnion]
    refine ⟨i₁, i₂, fun h ↦ hzne (by rw [← hi₁, ← hi₂, h]), ?_⟩
    simp only [ContinuousLinearEquiv.symm_apply_apply, mem_ofPred_eq]; rw [hi₁, hi₂, hzre]
  have hS_eqRe : volume S_eqRe = 0 :=
    measure_mono_null hS_eqRe_sub
      (MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        ((differentiableOn_specToTriPacked_real m).mono inter_subset_left)
        (measure_mono_null inter_subset_right hH_zero))
  have hsub : Set.univ \ (specToTriPacked m '' packedSpectralChamber m) ⊆
      B₀ ∪ S_nonsep ∪ S_eqRe := by
    intro v hv; by_contra hnot
    simp only [mem_union, not_or] at hnot
    rcases hnot with ⟨⟨hnb, hnsep⟩, hneqre⟩
    have hb : ∀ j : Fin m, ((packAB m).symm v).2 j ≠ 0 := by simpa [B₀] using hnb
    have hsep : ((tridiagMat ((packAB m).symm v).1 ((packAB m).symm v).2).charpoly).Separable := by
      simpa [S_nonsep] using hnsep
    let a := ((packAB m).symm v).1; let b := ((packAB m).symm v).2
    obtain ⟨R₀, lam₀, hinj₀, hR₀, hT₀⟩ := exists_canonical_diagonalization_of_isSimpleTridiag
      ((isSimpleTridiag_iff_charpoly_separable a hb).mpr hsep)
    have hre_inj : Function.Injective (fun i ↦ (lam₀ i).re) := by
      intro i j hij; by_contra hne; apply hneqre
      refine ⟨hb, hsep, lam₀ i, lam₀ j, fun heq ↦ hne (hinj₀ heq), ?_, ?_, hij⟩
      · rw [Polynomial.IsRoot, charpoly_eq_prod_of_conj_diagonal hR₀.1 hT₀, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      · rw [Polynomial.IsRoot, charpoly_eq_prod_of_conj_diagonal hR₀.1 hT₀, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
    let σ := Tuple.sort (fun i ↦ (lam₀ i).re)
    have hstrict : StrictMono (fun i ↦ (lam₀ (σ i)).re) :=
      (Tuple.monotone_sort (fun i ↦ (lam₀ i).re)).strictMono_of_injective (hre_inj.comp σ.injective)
    obtain ⟨hR_can, _, hT⟩ := permConj_canonical R₀ lam₀ hR₀ σ
    obtain ⟨hu_dom, hrec⟩ :=
      canonical_mem_packedHankelDomain hb (hinj₀.comp σ.injective) hR_can (hT₀ ▸ hT.symm)
    have hu_ch : packRLam m (fun j ↦ (Matrix.of fun i k ↦ R₀ i (σ k)) 0 j.castSucc, lam₀ ∘ σ) ∈
        packedSpectralChamber m := by
      refine ⟨hu_dom, ?_⟩
      change ((packRLam m).symm _).2 ∈ reOrderedComplex m
      rw [ContinuousLinearEquiv.symm_apply_apply]; exact hstrict
    exact hv.2 ⟨_, hu_ch, by simpa [a, b] using hrec⟩
  exact measure_mono_null hsub (measure_union_null (measure_union_null hB₀ hS_nonsep) hS_eqRe)

/-! ### Change of variables and `S_{m+1}` symmetrization -/

/-- Change-of-variables formula for Lebesgue integration over `Fin (2 * m + 1) → ℂ` via
`specToTriPacked m` on `packedSpectralChamber m`. -/
theorem lintegral_packed_eq_chamber (m : ℕ) (F : (Fin (2 * m + 1) → ℂ) → ℝ≥0∞) :
    ∫⁻ v : Fin (2 * m + 1) → ℂ, F v ∂volume =
      ∫⁻ u in packedSpectralChamber m,
        ENNReal.ofReal |(fderiv ℝ (specToTriPacked m) u).det| * F (specToTriPacked m u) ∂volume :=
        by
  have hae : (specToTriPacked m '' packedSpectralChamber m) =ᵐ[volume] Set.univ :=
    ae_eq_set.mpr ⟨by simp, by simpa using volume_compl_image_specToTriPacked_eq_zero m⟩
  rw [← setLIntegral_univ, ← setLIntegral_congr hae,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (measurableSet_packedSpectralChamber m)
      (fun u hu ↦ (((differentiableAt_specToTriPacked hu.1).hasFDerivAt.restrictScalars
        ℝ).differentiableAt).hasFDerivAt.hasFDerivWithinAt)
      (injOn_specToTriPacked m) F]

/-- Permutation action of `S_{m+1}` on packed spectral coordinates `u = packRLam m (r', lam)`,
sending `lam ↦ lam ∘ σ` and `r ↦ fullWeightsC r' ∘ σ`. -/
def permPacked (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))) (u : Fin (2 * m + 1) → ℂ) :
    Fin (2 * m + 1) → ℂ :=
  packRLam m
    (fun j : Fin m ↦ fullWeightsC ((packRLam m).symm u).1 (σ j.castSucc),
      ((packRLam m).symm u).2 ∘ σ)

theorem permPacked_packRLam (m : ℕ) (σ : Equiv.Perm (Fin (m + 1)))
    (r' : Fin m → ℂ) (lam : Fin (m + 1) → ℂ) :
    permPacked m σ (packRLam m (r', lam)) =
      packRLam m (fun j : Fin m ↦ fullWeightsC r' (σ j.castSucc), lam ∘ σ) := by
  simp [permPacked]

theorem fullWeightsC_permPacked (m : ℕ) (σ : Equiv.Perm (Fin (m + 1)))
    (u : Fin (2 * m + 1) → ℂ) :
    fullWeightsC ((packRLam m).symm (permPacked m σ u)).1 =
      fullWeightsC ((packRLam m).symm u).1 ∘ σ := by
  simp only [permPacked, ContinuousLinearEquiv.symm_apply_apply]
  exact fullWeightsC_init_eq_of_sum_eq_one
    (by rw [Equiv.sum_comp σ (fun i ↦ fullWeightsC ((packRLam m).symm u).1 i)]
        exact sum_fullWeightsC _)

@[simp]
theorem permPacked_one (m : ℕ) (u : Fin (2 * m + 1) → ℂ) : permPacked m 1 u = u := by
  rw [permPacked]; simp only [Equiv.Perm.coe_one, id_eq, fullWeightsC_castSucc, Function.comp_id]
  exact (packRLam m).apply_symm_apply u

theorem permPacked_mul (m : ℕ) (σ τ : Equiv.Perm (Fin (m + 1))) (u : Fin (2 * m + 1) → ℂ) :
    permPacked m (σ * τ) u = permPacked m τ (permPacked m σ u) := by
  have hfw := fullWeightsC_permPacked m σ u
  have hsnd : ((packRLam m).symm (permPacked m σ u)).2 = ((packRLam m).symm u).2 ∘ σ := by
    simp only [permPacked, ContinuousLinearEquiv.symm_apply_apply]
  conv_rhs => rw [permPacked]
  rw [hfw, hsnd, permPacked]; rfl

private lemma permPacked_symm_apply (m : ℕ) (σ : Equiv.Perm (Fin (m + 1)))
    (u : Fin (2 * m + 1) → ℂ) : permPacked m σ⁻¹ (permPacked m σ u) = u := by
  rw [← permPacked_mul, mul_inv_cancel, permPacked_one]

private lemma permPacked_apply_symm (m : ℕ) (σ : Equiv.Perm (Fin (m + 1)))
    (u : Fin (2 * m + 1) → ℂ) : permPacked m σ (permPacked m σ⁻¹ u) = u := by
  rw [← permPacked_mul, inv_mul_cancel, permPacked_one]

private def zeroSumWeights (m : ℕ) (r' : Fin m → ℂ) : Fin (m + 1) → ℂ :=
  Fin.snoc r' (- ∑ j : Fin m, r' j)

private lemma zeroSumWeights_add {m : ℕ} (r₁ r₂ : Fin m → ℂ) (i : Fin (m + 1)) :
    zeroSumWeights m (r₁ + r₂) i = zeroSumWeights m r₁ i + zeroSumWeights m r₂ i := by
  refine Fin.lastCases ?_ (fun j ↦ by simp [zeroSumWeights]) i
  simp [zeroSumWeights, Finset.sum_add_distrib]; ring

private lemma zeroSumWeights_smul {m : ℕ} (c : ℂ) (r' : Fin m → ℂ) (i : Fin (m + 1)) :
    zeroSumWeights m (c • r') i = c * zeroSumWeights m r' i := by
  refine Fin.lastCases ?_ (fun j ↦ by simp [zeroSumWeights]) i
  simp [zeroSumWeights, Finset.mul_sum]

private lemma sum_zeroSumWeights {m : ℕ} (r' : Fin m → ℂ) :
    ∑ i : Fin (m + 1), zeroSumWeights m r' i = 0 := by
  rw [Fin.sum_univ_castSucc]; simp [zeroSumWeights]

private def weightsAugmentEquiv (m : ℕ) : ((Fin m → ℂ) × ℂ) ≃ₗ[ℂ] (Fin (m + 1) → ℂ) where
  toFun p i := zeroSumWeights m p.1 i + p.2
  invFun v := let s := ((m + 1 : ℂ))⁻¹ * ∑ i : Fin (m + 1), v i; (fun j ↦ v j.castSucc - s, s)
  map_add' p q := by ext i; dsimp; rw [zeroSumWeights_add]; ring
  map_smul' c p := by ext i; dsimp; rw [zeroSumWeights_smul]; ring
  left_inv p := by
    have hm1 : (m + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero m
    have hs : ((m + 1 : ℂ))⁻¹ * ∑ i : Fin (m + 1), (zeroSumWeights m p.1 i + p.2) = p.2 := by
      rw [Finset.sum_add_distrib, sum_zeroSumWeights, zero_add, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]; push_cast; rw [inv_mul_cancel₀ hm1, one_mul]
    ext j
    · dsimp; rw [hs]; simp [zeroSumWeights]
    · exact hs
  right_inv v := by
    have hm1 : (m + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero m
    let s := ((m + 1 : ℂ))⁻¹ * ∑ i : Fin (m + 1), v i
    ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have hm_sum : ((m : ℂ) + 1) * s = ∑ k : Fin (m + 1), v k := by
        dsimp [s]; rw [← mul_assoc, mul_inv_cancel₀ hm1, one_mul]
      rw [Fin.sum_univ_castSucc] at hm_sum
      dsimp only [zeroSumWeights]; rw [Fin.snoc_last]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      linear_combination hm_sum
    · simp [zeroSumWeights]

private def permRLinear (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))) :
    (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ) where
  toFun r' j := zeroSumWeights m r' (σ j.castSucc)
  map_add' r₁ r₂ := by ext j; dsimp; rw [zeroSumWeights_add]
  map_smul' c r' := by ext j; dsimp; rw [zeroSumWeights_smul]

private lemma det_permRLinear (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))) :
    (permRLinear m σ).det = (Equiv.Perm.sign σ : ℂ) := by
  let permLin : (Fin (m + 1) → ℂ) →ₗ[ℂ] (Fin (m + 1) → ℂ) :=
    { toFun := fun v i ↦ v (σ i), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hm1 : (m + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero m
  have hsum : ∀ (p : (Fin m → ℂ) × ℂ),
      ((m + 1 : ℂ))⁻¹ * ∑ i : Fin (m + 1), (zeroSumWeights m p.1 (σ i) + p.2) = p.2 := fun p ↦ by
    rw [Finset.sum_add_distrib, Equiv.sum_comp σ (zeroSumWeights m p.1), sum_zeroSumWeights,
      zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
    push_cast; rw [inv_mul_cancel₀ hm1, one_mul]
  have hconj : ((weightsAugmentEquiv m).symm : (Fin (m + 1) → ℂ) →ₗ[ℂ] ((Fin m → ℂ) × ℂ)).comp
      (permLin.comp (weightsAugmentEquiv m : ((Fin m → ℂ) × ℂ) →ₗ[ℂ] (Fin (m + 1) → ℂ))) =
      LinearMap.prodMap (permRLinear m σ) LinearMap.id := by
    refine LinearMap.ext fun p ↦ Prod.ext (funext fun j ↦ ?_) ?_
    · change zeroSumWeights m p.1 (σ j.castSucc) + p.2 -
          (((m + 1 : ℂ))⁻¹ * ∑ i : Fin (m + 1), (zeroSumWeights m p.1 (σ i) + p.2)) =
        zeroSumWeights m p.1 (σ j.castSucc)
      rw [hsum p]; ring
    · change ((m + 1 : ℂ))⁻¹ * ∑ i : Fin (m + 1), (zeroSumWeights m p.1 (σ i) + p.2) = p.2
      exact hsum p
  have hdet_conj : (LinearMap.prodMap (permRLinear m σ) (LinearMap.id : ℂ →ₗ[ℂ] ℂ)).det =
      permLin.det := by rw [← hconj]; exact LinearMap.det_conj permLin (weightsAugmentEquiv m).symm
  rw [LinearMap.det_prodMap, LinearMap.det_id, mul_one] at hdet_conj
  exact hdet_conj.trans (det_permLinear σ)

/-- `permPacked m σ` preserves Lebesgue volume on `Fin (2 * m + 1) → ℂ`. -/
theorem volume_preserving_permPacked (m : ℕ) (σ : Equiv.Perm (Fin (m + 1))) :
    MeasurePreserving (permPacked m σ) volume volume := by
  let P_lam : (Fin (m + 1) → ℂ) →ₗ[ℂ] (Fin (m + 1) → ℂ) :=
    { toFun := fun lam i ↦ lam (σ i), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let L_prod : ((Fin m → ℂ) × (Fin (m + 1) → ℂ)) →ₗ[ℂ] ((Fin m → ℂ) × (Fin (m + 1) → ℂ)) :=
    LinearMap.prodMap (permRLinear m σ) P_lam
  let Lσ : (Fin (2 * m + 1) → ℂ) →L[ℂ] (Fin (2 * m + 1) → ℂ) :=
    (packRLam m).toContinuousLinearMap ∘L L_prod.toContinuousLinearMap ∘L
      (packRLam m).symm.toContinuousLinearMap
  let cσ : Fin (2 * m + 1) → ℂ :=
    packRLam m (fun j : Fin m ↦ if σ j.castSucc = Fin.last m then 1 else 0, 0)
  have haff : ∀ u : Fin (2 * m + 1) → ℂ, permPacked m σ u = Lσ u + cσ := fun u ↦ by
    rw [← ContinuousLinearEquiv.apply_symm_apply (packRLam m) (permPacked m σ u)]
    simp only [Lσ, cσ, ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
      Function.comp_apply, LinearMap.coe_toContinuousLinearMap', ← map_add]
    congr 1
    dsimp only [permPacked, L_prod, LinearMap.prodMap_apply, permRLinear, LinearMap.coe_mk,
      AddHom.coe_mk, P_lam]
    rw [ContinuousLinearEquiv.symm_apply_apply]
    refine Prod.ext (funext fun j ↦ ?_) (funext fun i ↦ (add_zero _).symm)
    simp only [Prod.fst_add, Pi.add_apply]
    generalize σ j.castSucc = i
    refine Fin.lastCases ?_ (fun k ↦ ?_) i
    · simp only [zeroSumWeights, fullWeightsC_last, Fin.snoc_last, ↓reduceIte]; ring
    · simp only [zeroSumWeights, fullWeightsC_castSucc, Fin.snoc_castSucc, Fin.castSucc_ne_last,
        ↓reduceIte, add_zero]
  have hLσ_det : Lσ.det = 1 := by
    change ((packRLam m).toLinearEquiv.toLinearMap ∘ₗ
      L_prod ∘ₗ (packRLam m).toLinearEquiv.symm.toLinearMap).det = 1
    rw [LinearMap.det_conj L_prod (packRLam m).toLinearEquiv]
    change (LinearMap.prodMap (permRLinear m σ) P_lam).det = 1
    rw [LinearMap.det_prodMap, det_permRLinear, det_permLinear σ]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hLσ_real_det :
      LinearMap.det ((Lσ : (Fin (2 * m + 1) → ℂ) →ₗ[ℂ] _).restrictScalars ℝ) = 1 := by
    rw [LinearMap.det_restrictScalars_eq_normSq, show Lσ.toLinearMap.det = Lσ.det from rfl,
      hLσ_det, Complex.normSq_one]
  have hmp_L : MeasurePreserving Lσ volume volume := by
    refine ⟨Lσ.continuous.measurable, ?_⟩
    have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar volume
      (f := (Lσ : (Fin (2 * m + 1) → ℂ) →ₗ[ℂ] _).restrictScalars ℝ)
      (by rw [hLσ_real_det]; exact one_ne_zero)
    simpa [hLσ_real_det] using hmap
  rw [show permPacked m σ = (fun v ↦ v + cσ) ∘ Lσ from funext haff]
  exact (measurePreserving_add_right volume cσ).comp hmp_L

private lemma mem_hankel_and_spec_permPacked {m : ℕ} {u : Fin (2 * m + 1) → ℂ}
    (hu : u ∈ packedHankelDomain m) (σ : Equiv.Perm (Fin (m + 1))) :
    permPacked m σ u ∈ packedHankelDomain m ∧
      specToTriPacked m (permPacked m σ u) = specToTriPacked m u := by
  obtain ⟨hb, _, R, hR, hR0, hT⟩ := reconstructTridiag_spec_packed hu
  obtain ⟨hRσ, _, hTσ⟩ := permConj_canonical R ((packRLam m).symm u).2 hR σ
  have hinj_lam : Function.Injective (((packRLam m).symm u).2 ∘ σ) :=
    ((mem_hankelNonzeroDomain_iff _).mp (mem_packedHankelDomain_iff.mp hu)).1.comp σ.injective
  have hcan := canonical_mem_packedHankelDomain hb hinj_lam hRσ (hT ▸ hTσ.symm)
  have hinit : (fun j : Fin m ↦ (Matrix.of fun i k ↦ R i (σ k)) 0 j.castSucc) =
      fun j : Fin m ↦ fullWeightsC ((packRLam m).symm u).1 (σ j.castSucc) := by
    ext j; change R 0 (σ j.castSucc) = _; rw [hR0]
  rw [hinit] at hcan
  exact ⟨by simpa [permPacked] using hcan.1, by simpa [permPacked, specToTriPacked] using hcan.2⟩

/-- For any `S_{m+1}`-invariant integrand `G` on `packedHankelDomain m`, the integral over
`packedHankelDomain m` equals `(m + 1)!` times the integral over `packedSpectralChamber m`. -/
theorem lintegral_hankel_eq_factorial_mul_chamber (m : ℕ)
    (G : (Fin (2 * m + 1) → ℂ) → ℝ≥0∞)
    (hG : ∀ (σ : Equiv.Perm (Fin (m + 1))) (u : Fin (2 * m + 1) → ℂ),
      u ∈ packedHankelDomain m → G (permPacked m σ u) = G u) :
    ∫⁻ u in packedHankelDomain m, G u ∂volume =
      (Nat.factorial (m + 1) : ℝ≥0∞) * ∫⁻ u in packedSpectralChamber m, G u ∂volume := by
  let C : Equiv.Perm (Fin (m + 1)) → Set (Fin (2 * m + 1) → ℂ) :=
    fun σ ↦ packedHankelDomain m ∩ permPacked m σ ⁻¹' packedSpectralChamber m
  have hC_meas : ∀ σ, MeasurableSet (C σ) := fun σ ↦
    (measurableSet_packedHankelDomain m).inter
      ((measurableSet_packedSpectralChamber m).preimage
        (volume_preserving_permPacked m σ).measurable)
  have hC_disj : Pairwise fun σ τ ↦ Disjoint (C σ) (C τ) := by
    intro σ τ hne; rw [Set.disjoint_left]; intro u hσ hτ
    have hsσ : StrictMono (fun i ↦ (((packRLam m).symm u).2 (σ i)).re) := by
      simpa [C, mem_packedSpectralChamber_iff, permPacked] using
        mem_reOrderedComplex_iff.mp hσ.2.2
    have hsτ : StrictMono (fun i ↦ (((packRLam m).symm u).2 (τ i)).re) := by
      simpa [C, mem_packedSpectralChamber_iff, permPacked] using
        mem_reOrderedComplex_iff.mp hτ.2.2
    have hmono := Tuple.unique_monotone (f := fun i ↦ (((packRLam m).symm u).2 i).re)
      hsσ.monotone hsτ.monotone
    have hinj : Function.Injective (fun i ↦ (((packRLam m).symm u).2 i).re) := fun a b hab ↦ by
      obtain ⟨a', rfl⟩ := σ.surjective a; obtain ⟨b', rfl⟩ := σ.surjective b
      exact congrArg σ (hsσ.injective hab)
    exact hne (Equiv.ext fun i ↦ hinj (congrFun hmono i))
  let H : Set (Fin (2 * m + 1) → ℂ) :=
    ⋃ (i : Fin (m + 1)) (j : Fin (m + 1)) (_ : i ≠ j),
      {u | (((packRLam m).symm u).2 i).re = (((packRLam m).symm u).2 j).re}
  have hH_zero : volume H = 0 := by
    simp only [H, measure_iUnion_null_iff]; exact fun i j hij ↦ volume_re_eq_zero hij
  have hdiff_sub : packedHankelDomain m \ (⋃ σ : Equiv.Perm (Fin (m + 1)), C σ) ⊆ H := by
    intro u ⟨hu_dom, hu_not⟩; by_contra hu_H
    have hinj_re : Function.Injective (fun i ↦ (((packRLam m).symm u).2 i).re) :=
      fun i j hij ↦ by_contra fun hne ↦
        hu_H (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hne, hij⟩⟩⟩)
    let σ := Tuple.sort (fun i ↦ (((packRLam m).symm u).2 i).re)
    have hstrict : StrictMono (fun i ↦ (((packRLam m).symm u).2 (σ i)).re) :=
      (Tuple.monotone_sort _).strictMono_of_injective (hinj_re.comp σ.injective)
    refine hu_not (mem_iUnion.mpr ⟨σ, hu_dom, (mem_hankel_and_spec_permPacked hu_dom σ).1, ?_⟩)
    change ((packRLam m).symm _).2 ∈ reOrderedComplex m
    rw [permPacked, ContinuousLinearEquiv.symm_apply_apply]; exact hstrict
  have hae : (⋃ σ : Equiv.Perm (Fin (m + 1)), C σ) =ᵐ[volume] packedHankelDomain m :=
    ae_eq_set.mpr ⟨measure_mono_null (fun u ⟨hu, hnot⟩ ↦ by
      rcases mem_iUnion.mp hu with ⟨_, hdom, _⟩; exact False.elim (hnot hdom)) measure_empty,
      measure_mono_null hdiff_sub hH_zero⟩
  have hC_term : ∀ σ : Equiv.Perm (Fin (m + 1)),
      ∫⁻ u in C σ, G u ∂volume = ∫⁻ u in packedSpectralChamber m, G u ∂volume := by
    intro σ
    have hpre_eq : C σ = permPacked m σ ⁻¹' packedSpectralChamber m := by
      ext u; refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
      simpa [permPacked_symm_apply] using (mem_hankel_and_spec_permPacked h.1 σ⁻¹).1
    rw [hpre_eq]
    have hmp := volume_preserving_permPacked m σ
    let e : (Fin (2 * m + 1) → ℂ) ≃ᵐ (Fin (2 * m + 1) → ℂ) :=
      { toFun := permPacked m σ, invFun := permPacked m σ⁻¹
        left_inv := permPacked_symm_apply m σ, right_inv := permPacked_apply_symm m σ
        measurable_toFun := hmp.measurable
        measurable_invFun := (volume_preserving_permPacked m σ⁻¹).measurable }
    have hcomp := hmp.setLIntegral_comp_preimage_emb e.measurableEmbedding
      (fun v ↦ G (e.symm v)) (packedSpectralChamber m)
    have heq : (fun u ↦ G (e.symm (permPacked m σ u))) = G :=
      funext fun u ↦ congrArg G (permPacked_symm_apply m σ u)
    rw [heq] at hcomp
    rw [hcomp]
    exact setLIntegral_congr_fun (measurableSet_packedSpectralChamber m) fun v hv ↦ hG σ⁻¹ v hv.1
  rw [← setLIntegral_congr hae, lintegral_iUnion hC_meas hC_disj]
  simp_rw [hC_term]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

/-- Symmetrized change-of-variables formula: for any measurable `F : (Fin (2 * m + 1) → ℂ) → ℝ≥0∞`,
`(m + 1)! * ∫⁻ v, F v ∂volume` equals the iterated Lebesgue integral over `(r', lam)` on
`hankelNonzeroDomain m` weighted by the real Jacobian determinant
`|(fderiv ℝ (specToTriPacked m) (packRLam m (r', lam))).det|`. -/
theorem factorial_mul_lintegral_eq_lintegral_hankel (m : ℕ)
    (F : (Fin (2 * m + 1) → ℂ) → ℝ≥0∞) (hF : Measurable F) :
    (Nat.factorial (m + 1) : ℝ≥0∞) * ∫⁻ v : Fin (2 * m + 1) → ℂ, F v ∂volume =
      ∫⁻ r' : Fin m → ℂ,
        ∫⁻ lam in {lam : Fin (m + 1) → ℂ | (r', lam) ∈ hankelNonzeroDomain m},
          ENNReal.ofReal
              |(fderiv ℝ (specToTriPacked m) (packRLam m (r', lam))).det| *
            F (specToTriPacked m (packRLam m (r', lam))) ∂volume ∂volume := by
  let G : (Fin (2 * m + 1) → ℂ) → ℝ≥0∞ := fun u ↦
    ENNReal.ofReal |(fderiv ℝ (specToTriPacked m) u).det| * F (specToTriPacked m u)
  have hG_inv : ∀ (σ : Equiv.Perm (Fin (m + 1))) (u : Fin (2 * m + 1) → ℂ),
      u ∈ packedHankelDomain m → G (permPacked m σ u) = G u := by
    intro σ u hu
    obtain ⟨hu_perm, hrec_eq⟩ := mem_hankel_and_spec_permPacked hu σ
    have hprod : (∏ i : Fin (m + 1), ‖fullWeightsC ((packRLam m).symm u).1 (σ i)‖ ^ 2) =
        ∏ i : Fin (m + 1), ‖fullWeightsC ((packRLam m).symm u).1 i‖ ^ 2 :=
      Equiv.prod_comp σ (fun i ↦ ‖fullWeightsC ((packRLam m).symm u).1 i‖ ^ 2)
    dsimp only [G]
    rw [abs_det_fderiv_specToTriPacked_real hu_perm, abs_det_fderiv_specToTriPacked_real hu,
      hrec_eq, fullWeightsC_permPacked]
    simp only [Function.comp_apply, hprod]
  rw [lintegral_packed_eq_chamber m F, ← lintegral_hankel_eq_factorial_mul_chamber m G hG_inv]
  have hmp := volume_preserving_packRLam m
  have hpre : packRLam m ⁻¹' packedHankelDomain m = hankelNonzeroDomain m := by
    ext p; simp [packedHankelDomain]
  rw [← hmp.setLIntegral_comp_preimage_emb
      (packRLam m).toHomeomorph.toMeasurableEquiv.measurableEmbedding G (packedHankelDomain m),
    hpre]
  have hdet_ae : AEMeasurable (fun u ↦ ENNReal.ofReal |(fderiv ℝ (specToTriPacked m) u).det|)
      (volume.restrict (packedHankelDomain m)) :=
    aemeasurable_ofReal_abs_det_fderivWithin volume (measurableSet_packedHankelDomain m)
      (fun u hu ↦ (((differentiableAt_specToTriPacked hu).hasFDerivAt.restrictScalars
        ℝ).differentiableAt).hasFDerivAt.hasFDerivWithinAt)
  have hspec_ae : AEMeasurable (specToTriPacked m) (volume.restrict (packedHankelDomain m)) :=
    (differentiableOn_specToTriPacked_real m).continuousOn.aemeasurable
      (measurableSet_packedHankelDomain m)
  have hG_comp_ae : AEMeasurable (G ∘ packRLam m) (volume.restrict (hankelNonzeroDomain m)) := by
    have hmp_res := hmp.restrict_preimage (measurableSet_packedHankelDomain m)
    rw [hpre] at hmp_res
    exact (hdet_ae.mul (hF.comp_aemeasurable hspec_ae)).comp_quasiMeasurePreserving
      hmp_res.quasiMeasurePreserving
  rw [← lintegral_indicator (isOpen_hankelNonzeroDomain m).measurableSet]
  change ∫⁻ z, (hankelNonzeroDomain m).indicator (G ∘ packRLam m) z ∂volume = _
  rw [Measure.volume_eq_prod,
    lintegral_prod _ ((aemeasurable_indicator_iff (isOpen_hankelNonzeroDomain m).measurableSet).mpr
      hG_comp_ae)]
  refine lintegral_congr fun r' ↦ ?_
  have hslice : MeasurableSet {lam : Fin (m + 1) → ℂ | (r', lam) ∈ hankelNonzeroDomain m} :=
    (isOpen_hankelNonzeroDomain m).measurableSet.preimage measurable_prodMk_left
  rw [← lintegral_indicator hslice]
  refine lintegral_congr fun lam ↦ ?_
  by_cases h : (r', lam) ∈ hankelNonzeroDomain m
  · simp [h, G]
  · simp [h]

end Papers.arxiv_2305_13184

end

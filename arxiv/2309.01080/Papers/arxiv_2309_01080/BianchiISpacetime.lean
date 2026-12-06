module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manabendra Sharma, Gustavo S. Vicente,
   Leila L. Graef, Rudnei O. Ramos, Anzhong Wang, "Quantum geometric formulation of Brans-Dicke
   theory for Bianchi I spacetime", arXiv:2309.01080 (v1), https://arxiv.org/abs/2309.01080v1,
   DOI: https://doi.org/10.1103/PhysRevD.111.043501. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.MetricLieGroup.BianchiClassification
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2309_01080.HamiltonianBDT
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic
public import TauCeti.Geometry.Symplectic.Cotangent.StrongDual
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic
public import TauCeti.Geometry.Symplectic.Prod.Basic
public import TauCeti.Geometry.Symplectic.Rescale
public import TauCeti.Geometry.Symplectic.SymplecticTransport

import PaperLib.Geometry.Lorentzian.ProductSpacetime
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Signature
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Bianchi I Spacetime Geometry, Symmetry Reduction, and Symplectic Structure

This module formalizes Section 3 and Section 3.1 of Sharma, Vicente, Graef, Ramos,
and Wang, `arXiv:2309.01080v1`:

* The 4D Bianchi I Lorentzian spacetime metric
  `ds² = -N(t)² dt² + ∑_{I=1}^3 a_I(t)² (dx_I)²` on `ℝ × EuclideanSpace ℝ (Fin 3)`, constructed
  as a `TauCeti.Manifold.ContMDiffNondegenerateMetric` and certified to have Lorentzian signature
  `(3, 1)` (`TauCeti.Manifold.IsLorentzianMetric 3`), with three spatial translation Killing
  vector fields `∂_{x_I}` (`ContMDiffNondegenerateMetric.IsKillingField`) and abelian Bianchi type
  (`LieAlgebra.bianchiType ![0, 0, 0] = .abelian`).
* Fiducial metric `ds₀² = dx₁² + dx₂² + dx₃²`, fiducial cell `[0, l₀]³` Lebesgue measure/integral
  (`V₀ = l₀³`), and the diagonal Ashtekar-Barbero parametrization (`Eq. 3.3`).
* Exact vanishing of the Gauss constraint (`Eq. 2.9`) and spatial diffeomorphism constraint
  (`Eq. 2.10`) for the homogeneous diagonal Bianchi I ansatz, and exact symmetry reduction of
  `ashtekarBDTScalarConstraint` (`HamiltonianBDT.lean`) to the local scalar density
  (`Eq. 3.10`) and smeared Hamiltonian (`Eq. 3.11`).
* Canonical Bianchi I symplectic phase space (`BianchiIPhaseSpace`, `BianchiIMatterPhaseSpace`)
  constructed from `TauCeti.strongDualCotangentSymplecticForm`, `.rescale`, `.prod`, and
  `.transport`, proving the canonical Poisson brackets `{c̃_I, p_J} = γ δ_{IJ}`, `{φ, π_φ} = 1`,
  and `{Φ, P_Φ} = 1` (`Eqs. 3.12–3.13`).

## Main declarations

* `Papers.arxiv_2309_01080.BianchiICoords`
* `Papers.arxiv_2309_01080.bianchiIMetric`,
  `Papers.arxiv_2309_01080.bianchiIMetric_apply`,
  `Papers.arxiv_2309_01080.bianchiIMetric_isLorentzian`
* `Papers.arxiv_2309_01080.bianchiITimeOrientation`
* `Papers.arxiv_2309_01080.spatialTranslationField`,
  `Papers.arxiv_2309_01080.spatialTranslationField_isKillingField`
* `Papers.arxiv_2309_01080.bianchiIAbelianType`,
  `Papers.arxiv_2309_01080.bianchiIMilnor_commutator_eq_zero`
* `Papers.arxiv_2309_01080.fiducialCell`,
  `Papers.arxiv_2309_01080.fiducialCell_integral_const`
* `Papers.arxiv_2309_01080.bianchiISpatialMetric`,
  `Papers.arxiv_2309_01080.sqrt_bianchiISpatialMetric_det`,
  `Papers.arxiv_2309_01080.bianchiITriadMatrix`,
  `Papers.arxiv_2309_01080.bianchiIConnection`,
  `Papers.arxiv_2309_01080.bianchiIDensitizedTriad`,
  `Papers.arxiv_2309_01080.bianchiIDiffeomorphismConstraint_eq_zero`,
  `Papers.arxiv_2309_01080.bianchiIGaussConstraint_eq_zero`
* `Papers.arxiv_2309_01080.bianchiIScalarDensity`,
  `Papers.arxiv_2309_01080.bianchiISmearedHamiltonian`,
  `Papers.arxiv_2309_01080.ashtekarBDTScalarConstraint_bianchiI_eq`
* `Papers.arxiv_2309_01080.BianchiIPhaseSpace`,
  `Papers.arxiv_2309_01080.bianchiISymplecticForm`,
  `Papers.arxiv_2309_01080.BianchiIMatterPhaseSpace`,
  `Papers.arxiv_2309_01080.bianchiIMatterSymplecticForm`
* `Papers.arxiv_2309_01080.poissonBracket_conn_area`,
  `Papers.arxiv_2309_01080.poissonBracket_phi_piPhi`,
  `Papers.arxiv_2309_01080.poissonBracket_matterPhi_piMatterPhi`

## Source correspondence

* `BDT_v4.tex` (`arXiv:2309.01080v1`):
  - `Eq. 3.1`: `BianchiICoords`, `bianchiIMetric`, `bianchiIMetric_isLorentzian`,
    `spatialTranslationField_isKillingField`.
  - `Eqs. 3.2–3.3`: `fiducialCell`, `fiducialCell_integral_const`,
    `bianchiIAbelianType`, `bianchiIConnection`, `bianchiIDensitizedTriad`.
  - Gauss & diffeomorphism constraints (`Eqs. 2.9–2.10`):
    `bianchiIGaussConstraint_eq_zero`, `bianchiIDiffeomorphismConstraint_eq_zero`.
  - `Eqs. 3.7–3.11`: `bianchiIScalarDensity`,
    `bianchiISmearedHamiltonian`, `ashtekarBDTScalarConstraint_bianchiI_eq`.
  - Symplectic structure (`Eqs. 3.12–3.13`): `BianchiIPhaseSpace`, `bianchiISymplecticForm`,
    `poissonBracket_conn_area`, `poissonBracket_phi_piPhi`,
    `poissonBracket_matterPhi_piMatterPhi`.

## Formalization Notes

None for the symmetry reduction in Section 3.1 (the time-gauge display inversion in Eq. (3.18)
belongs to Section 3.2 and is formalized in `ClassicalDynamics.lean`).
-/

public section

namespace Papers.arxiv_2309_01080

open Bundle ContDiff Manifold MeasureTheory Matrix TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

/-! ### 1. 4D Bianchi I Lorentzian Metric and Spatial Killing Fields (`Eq. 3.1`) -/

/-- Coordinate space `ℝ × EuclideanSpace ℝ (Fin 3)` (`(t, x)`) for the 4D Bianchi I spacetime. -/
@[nolint defsWithUnderscore]
abbrev BianchiICoords : Type := ℝ × EuclideanSpace ℝ (Fin 3)

private noncomputable def bianchiIBilin (N : ℝ → ℝ) (a : Fin 3 → ℝ → ℝ)
    (p : BianchiICoords) :
    TangentSpace 𝓘(ℝ, BianchiICoords) p →L[ℝ]
      TangentSpace 𝓘(ℝ, BianchiICoords) p →L[ℝ] ℝ :=
  let projT : BianchiICoords →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))
  let projX (i : Fin 3) : BianchiICoords →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3)))
  (-((N p.1) ^ 2)) • projT.smulRight projT +
    ∑ i : Fin 3, ((a i p.1) ^ 2) • (projX i).smulRight (projX i)

@[simp]
private lemma bianchiIBilin_apply (N : ℝ → ℝ) (a : Fin 3 → ℝ → ℝ) (p : BianchiICoords)
    (v w : TangentSpace 𝓘(ℝ, BianchiICoords) p) :
    bianchiIBilin N a p v w =
      -(N p.1) ^ 2 * ((v : BianchiICoords).1 * (w : BianchiICoords).1) +
        ∑ i : Fin 3, (a i p.1) ^ 2 * ((v : BianchiICoords).2 i * (w : BianchiICoords).2 i) := by
  let v' : BianchiICoords := v
  let w' : BianchiICoords := w
  change ((-((N p.1) ^ 2)) •
      (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))).smulRight
        (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))) +
      ∑ i : Fin 3, ((a i p.1) ^ 2) •
        ((EuclideanSpace.proj i).comp
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3)))).smulRight
          ((EuclideanSpace.proj i).comp
            (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3))))) v' w' =
    -(N p.1) ^ 2 * (v'.1 * w'.1) + ∑ i : Fin 3, (a i p.1) ^ 2 * (v'.2 i * w'.2 i)
  simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul, neg_mul, ← mul_assoc]

private lemma contMDiff_bianchiIBilin {N : ℝ → ℝ} {a : Fin 3 → ℝ → ℝ}
    (hN : ContDiff ℝ ∞ N) (ha : ∀ i, ContDiff ℝ ∞ (a i)) :
    ContMDiff 𝓘(ℝ, BianchiICoords)
      (𝓘(ℝ, BianchiICoords).prod 𝓘(ℝ, BianchiICoords →L[ℝ] BianchiICoords →L[ℝ] ℝ)) ∞
      (fun p ↦ TotalSpace.mk' (BianchiICoords →L[ℝ] BianchiICoords →L[ℝ] ℝ) p
        (bianchiIBilin N a p)) := by
  intro p₀
  rw [contMDiffAt_section_iff]
  let projT : BianchiICoords →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3))
  let projX (i : Fin 3) : BianchiICoords →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3)))
  let baseB : BianchiICoords → (BianchiICoords →L[ℝ] BianchiICoords →L[ℝ] ℝ) := fun p ↦
    (-((N p.1) ^ 2)) • projT.smulRight projT +
      ∑ i : Fin 3, ((a i p.1) ^ 2) • (projX i).smulRight (projX i)
  have hDiffBase : ContDiff ℝ ∞ baseB := by
    have hT : ContDiff ℝ ∞ (fun p : BianchiICoords ↦ (-((N p.1) ^ 2)) • projT.smulRight projT) :=
      (((hN.comp contDiff_fst).pow 2).neg).smul contDiff_const
    have hX : ContDiff ℝ ∞ (fun p : BianchiICoords ↦
        ∑ i : Fin 3, ((a i p.1) ^ 2) • (projX i).smulRight (projX i)) :=
      ContDiff.sum fun i _ ↦ (((ha i).comp contDiff_fst).pow 2).smul contDiff_const
    exact hT.add hX
  refine (hDiffBase.contDiffAt.contMDiffAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p ↦ ?_)
  refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
  change ((trivializationAt (BianchiICoords →L[ℝ] BianchiICoords →L[ℝ] ℝ)
      (fun q ↦ TangentSpace 𝓘(ℝ, BianchiICoords) q →L[ℝ]
        TangentSpace 𝓘(ℝ, BianchiICoords) q →L[ℝ] ℝ) p₀)
      ⟨p, bianchiIBilin N a p⟩).2 v w = baseB p v w
  simp only [hom_trivializationAt_apply]
  rw [inCoordinates_apply_eq₂ (by simp) (by simp) (by simp)]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_apply]
  have hsymm (u : BianchiICoords) :
      (trivializationAt BianchiICoords (TangentSpace 𝓘(ℝ, BianchiICoords)) p₀).symm p u = u := by
    have h := (trivializationAt BianchiICoords
      (TangentSpace 𝓘(ℝ, BianchiICoords)) p₀).symm_apply_apply_mk
      (by simp : p ∈ (trivializationAt BianchiICoords
        (TangentSpace 𝓘(ℝ, BianchiICoords)) p₀).baseSet)
      (u : TangentSpace 𝓘(ℝ, BianchiICoords) p)
    rwa [trivializationAt_model_space_apply] at h
  rw [hsymm v, hsymm w]
  rfl

/-- Smooth 4D **Bianchi I Lorentzian metric** (`Eq. 3.1`):
`ds² = -N(t)² dt² + ∑_{I=1}^3 a_I(t)² (dx_I)²` on `ℝ × EuclideanSpace ℝ (Fin 3)` for smooth
nonvanishing lapse `N` and directional scale factors `a_I`. -/
@[nolint defsWithUnderscore]
noncomputable def bianchiIMetric {N : ℝ → ℝ} {a : Fin 3 → ℝ → ℝ}
    (hN : ContDiff ℝ ∞ N) (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (hN0 : ∀ t, N t ≠ 0) (ha0 : ∀ i t, a i t ≠ 0) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, BianchiICoords)) (M := BianchiICoords) where
  toContMDiffSection :=
    { toFun := bianchiIBilin N a
      contMDiff_toFun := contMDiff_bianchiIBilin hN ha }
  symm p := ⟨fun v w ↦ by
    change bianchiIBilin N a p v w = bianchiIBilin N a p w v
    simp only [bianchiIBilin_apply]
    have hsum : (∑ i : Fin 3, (a i p.1) ^ 2 * ((v : BianchiICoords).2 i *
          (w : BianchiICoords).2 i)) =
        ∑ i : Fin 3, (a i p.1) ^ 2 * ((w : BianchiICoords).2 i * (v : BianchiICoords).2 i) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]
    ring⟩
  nondegenerate p := by
    refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · have h0 : (v : BianchiICoords).1 = 0 := by
        let w₀ : TangentSpace 𝓘(ℝ, BianchiICoords) p :=
          ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3)))
        have h := hv w₀
        change bianchiIBilin N a p v w₀ = 0 at h
        rw [bianchiIBilin_apply] at h
        have hw0 : (w₀ : BianchiICoords).1 = 1 := rfl
        have hw2 : ∀ i : Fin 3, (w₀ : BianchiICoords).2 i = 0 := fun _ ↦ rfl
        simp only [hw0, hw2, mul_zero, Finset.sum_const_zero, add_zero, mul_one,
          neg_mul, neg_eq_zero, mul_eq_zero] at h
        exact h.resolve_left (pow_ne_zero 2 (hN0 p.1))
      have hsp : (v : BianchiICoords).2 = 0 := by
        ext i
        let wi : TangentSpace 𝓘(ℝ, BianchiICoords) p :=
          ((0 : ℝ), EuclideanSpace.basisFun (Fin 3) ℝ i)
        have h := hv wi
        change bianchiIBilin N a p v wi = 0 at h
        rw [bianchiIBilin_apply] at h
        have hw0 : (wi : BianchiICoords).1 = 0 := rfl
        have hsum : (∑ j : Fin 3, (a j p.1) ^ 2 *
            ((v : BianchiICoords).2 j * (wi : BianchiICoords).2 j)) =
            (a i p.1) ^ 2 * (v : BianchiICoords).2 i := by
          rw [Finset.sum_eq_single i]
          · change (a i p.1) ^ 2 * ((v : BianchiICoords).2 i *
              (EuclideanSpace.basisFun (Fin 3) ℝ i) i) = _
            simp [EuclideanSpace.basisFun_apply]
          · intro j _ hji
            change (a j p.1) ^ 2 * ((v : BianchiICoords).2 j *
              (EuclideanSpace.basisFun (Fin 3) ℝ i) j) = 0
            simp [EuclideanSpace.basisFun_apply, hji]
          · intro hi
            exact absurd (Finset.mem_univ i) hi
        simp only [hw0, mul_zero, zero_add, hsum] at h
        have hmul : (a i p.1) ^ 2 * (v : BianchiICoords).2 i = 0 := h
        exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 (ha0 i p.1))
      exact Prod.ext h0 hsp
    · have h0 : (v : BianchiICoords).1 = 0 := by
        let w₀ : TangentSpace 𝓘(ℝ, BianchiICoords) p :=
          ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3)))
        have h := hv w₀
        change bianchiIBilin N a p w₀ v = 0 at h
        rw [bianchiIBilin_apply] at h
        have hw0 : (w₀ : BianchiICoords).1 = 1 := rfl
        have hw2 : ∀ i : Fin 3, (w₀ : BianchiICoords).2 i = 0 := fun _ ↦ rfl
        simp only [hw0, hw2, zero_mul, one_mul, neg_mul] at h
        have hmul : (N p.1) ^ 2 * (v : BianchiICoords).1 = 0 := by
          simp only [mul_zero, Finset.sum_const_zero, add_zero] at h
          linarith
        exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 (hN0 p.1))
      have hsp : (v : BianchiICoords).2 = 0 := by
        ext i
        let wi : TangentSpace 𝓘(ℝ, BianchiICoords) p :=
          ((0 : ℝ), EuclideanSpace.basisFun (Fin 3) ℝ i)
        have h := hv wi
        change bianchiIBilin N a p wi v = 0 at h
        rw [bianchiIBilin_apply] at h
        have hw0 : (wi : BianchiICoords).1 = 0 := rfl
        have hsum : (∑ j : Fin 3, (a j p.1) ^ 2 *
            ((wi : BianchiICoords).2 j * (v : BianchiICoords).2 j)) =
            (a i p.1) ^ 2 * (v : BianchiICoords).2 i := by
          rw [Finset.sum_eq_single i]
          · change (a i p.1) ^ 2 *
              ((EuclideanSpace.basisFun (Fin 3) ℝ i) i * (v : BianchiICoords).2 i) = _
            simp [EuclideanSpace.basisFun_apply]
          · intro j _ hji
            change (a j p.1) ^ 2 *
              ((EuclideanSpace.basisFun (Fin 3) ℝ i) j * (v : BianchiICoords).2 j) = 0
            simp [EuclideanSpace.basisFun_apply, hji]
          · intro hi
            exact absurd (Finset.mem_univ i) hi
        simp only [hw0, zero_mul, hsum] at h
        have hmul : (a i p.1) ^ 2 * (v : BianchiICoords).2 i = 0 := by linarith
        exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 (ha0 i p.1))
      exact Prod.ext h0 hsp

@[simp]
theorem bianchiIMetric_apply {N : ℝ → ℝ} {a : Fin 3 → ℝ → ℝ}
    (hN : ContDiff ℝ ∞ N) (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (hN0 : ∀ t, N t ≠ 0) (ha0 : ∀ i t, a i t ≠ 0)
    (p : BianchiICoords) (v w : TangentSpace 𝓘(ℝ, BianchiICoords) p) :
    bianchiIMetric hN ha hN0 ha0 p v w =
      -(N p.1) ^ 2 * ((v : BianchiICoords).1 * (w : BianchiICoords).1) +
        ∑ i : Fin 3, (a i p.1) ^ 2 * ((v : BianchiICoords).2 i * (w : BianchiICoords).2 i) :=
  bianchiIBilin_apply N a p v w

/-- Future time orientation `∂_t = (1, 0)` on the 4D Bianchi I spacetime. -/
@[nolint defsWithUnderscore]
noncomputable def bianchiITimeOrientation {N : ℝ → ℝ} {a : Fin 3 → ℝ → ℝ}
    (hN : ContDiff ℝ ∞ N) (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (hN0 : ∀ t, N t ≠ 0) (ha0 : ∀ i t, a i t ≠ 0) :
    TimeOrientation (bianchiIMetric hN ha hN0 ha0) where
  timeField :=
    { toFun := fun p : BianchiICoords ↦ (((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))) :
        TangentSpace 𝓘(ℝ, BianchiICoords) p)
      contMDiff_toFun := fun p₀ ↦ (contMDiffAt_section_iff p₀).2 <|
        (contMDiffAt_const (c := ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun p ↦ by
            change ((trivializationAt BianchiICoords (TangentSpace 𝓘(ℝ, BianchiICoords)) p₀)
              ⟨p, (((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))) :
                TangentSpace 𝓘(ℝ, BianchiICoords) p)⟩).2 =
              ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3)))
            rw [trivializationAt_model_space_apply]) }
  timelike p := by
    rw [bianchiIMetric_apply]
    change -(N p.1) ^ 2 * ((1 : ℝ) * 1) +
        ∑ i : Fin 3, (a i p.1) ^ 2 * ((0 : EuclideanSpace ℝ (Fin 3)) i *
          (0 : EuclideanSpace ℝ (Fin 3)) i) < 0
    simp only [PiLp.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, mul_one]
    exact neg_lt_zero.mpr (sq_pos_of_ne_zero (hN0 p.1))

/-- **Lorentzian signature `(3, 1)`** of the Bianchi I spacetime metric (`Eq. 3.1`). -/
theorem bianchiIMetric_isLorentzian {N : ℝ → ℝ} {a : Fin 3 → ℝ → ℝ}
    (hN : ContDiff ℝ ∞ N) (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (hN0 : ∀ t, N t ≠ 0) (ha0 : ∀ i t, a i t ≠ 0) :
    IsLorentzianMetric 3 (bianchiIMetric hN ha hN0 ha0) := by
  rw [isLorentzianMetric_iff]
  intro p
  let w : Fin 4 → ℝ := ![-(N p.1) ^ 2, (a 0 p.1) ^ 2, (a 1 p.1) ^ 2, (a 2 p.1) ^ 2]
  let eL : TangentSpace 𝓘(ℝ, BianchiICoords) p ≃ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun v ↦ ![v.1, v.2 0, v.2 1, v.2 2]
      map_add' := fun u v ↦ by
        ext k
        fin_cases k <;> rfl
      map_smul' := fun r v ↦ by
        ext k
        fin_cases k <;> rfl
      invFun := fun f ↦ ((f 0, WithLp.toLp 2 ![f 1, f 2, f 3]) : BianchiICoords)
      left_inv := fun v ↦ by
        change ((v.1, WithLp.toLp 2 ![v.2 0, v.2 1, v.2 2]) : BianchiICoords) = v
        refine Prod.ext rfl ?_
        ext k
        fin_cases k <;> rfl
      right_inv := fun f ↦ by
        ext k
        fin_cases k <;> rfl }
  let e :
      ((bianchiIMetric hN ha hN0 ha0 p).toBilinForm.toQuadraticMap).IsometryEquiv
        (QuadraticMap.weightedSumSquares ℝ w) :=
    { toLinearEquiv := eL
      map_app' := fun v ↦ by
        change bianchiIMetric hN ha hN0 ha0 p v v = QuadraticMap.weightedSumSquares ℝ w (eL v)
        rw [bianchiIMetric_apply, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four,
          Fin.sum_univ_three]
        have he0 : eL v 0 = (v : BianchiICoords).1 := rfl
        have he1 : eL v 1 = (v : BianchiICoords).2 0 := rfl
        have he2 : eL v 2 = (v : BianchiICoords).2 1 := rfl
        have he3 : eL v 3 = (v : BianchiICoords).2 2 := rfl
        have hw0 : w 0 = -(N p.1) ^ 2 := rfl
        have hw1 : w 1 = (a 0 p.1) ^ 2 := rfl
        have hw2 : w 2 = (a 1 p.1) ^ 2 := rfl
        have hw3 : w 3 = (a 2 p.1) ^ 2 := rfl
        simp only [he0, he1, he2, he3, hw0, hw1, hw2, hw3, smul_eq_mul]
        ring }
  refine Prod.ext ?_ ?_
  · rw [ContMDiffNondegenerateMetric.signature_fst,
      QuadraticForm.sigPos_of_equiv_weightedSumSquares ⟨e⟩]
    have hset : {i : Fin 4 | 0 < w i} = {1, 2, 3} := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      fin_cases i
      · simp [w, not_lt.mpr (neg_nonpos.mpr (sq_nonneg (N p.1)))]
      · simp [w, sq_pos_of_ne_zero (ha0 0 p.1)]
      · simp [w, sq_pos_of_ne_zero (ha0 1 p.1)]
      · simp [w, sq_pos_of_ne_zero (ha0 2 p.1)]
    rw [hset, Set.ncard_insert_of_notMem (by decide), Set.ncard_insert_of_notMem (by decide),
      Set.ncard_singleton]
  · rw [ContMDiffNondegenerateMetric.signature_snd,
      QuadraticForm.sigNeg_of_equiv_weightedSumSquares ⟨e⟩]
    have hset : {i : Fin 4 | w i < 0} = {0} := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      fin_cases i
      · simp [w, neg_lt_zero.mpr (sq_pos_of_ne_zero (hN0 p.1))]
      · simp [w, not_lt.mpr (sq_nonneg (a 0 p.1))]
      · simp [w, not_lt.mpr (sq_nonneg (a 1 p.1))]
      · simp [w, not_lt.mpr (sq_nonneg (a 2 p.1))]
    rw [hset, Set.ncard_singleton]

/-- The `i`-th spatial coordinate translation vector field `∂_{x_i} = (0, e_i)` on
`BianchiICoords` (`Eq. 3.1`). -/
@[nolint defsWithUnderscore]
noncomputable def spatialTranslationField (i : Fin 3) (p : BianchiICoords) :
    TangentSpace 𝓘(ℝ, BianchiICoords) p :=
  ((0 : ℝ), EuclideanSpace.basisFun (Fin 3) ℝ i)

theorem spatialTranslationField_contMDiff (i : Fin 3) :
    MDifferentiable 𝓘(ℝ, BianchiICoords) 𝓘(ℝ, BianchiICoords).tangent
      (T% (spatialTranslationField i)) := by
  intro p₀
  rw [mdifferentiableAt_section]
  refine (mdifferentiableAt_const (I := 𝓘(ℝ, BianchiICoords))
    (c := ((0 : ℝ), EuclideanSpace.basisFun (Fin 3) ℝ i))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p ↦ ?_)
  change ((trivializationAt BianchiICoords (TangentSpace 𝓘(ℝ, BianchiICoords)) p₀)
    ⟨p, spatialTranslationField i p⟩).2 = ((0 : ℝ), EuclideanSpace.basisFun (Fin 3) ℝ i)
  rw [trivializationAt_model_space_apply]
  rfl

/-- **Spatial translation Killing fields** (`Sec. 3.1`): each `∂_{x_i}` has vanishing metric Lie
derivative `𝓛_{∂_{x_i}} g = 0` for the Levi-Civita connection of `bianchiIMetric` because `N` and
`a_I` depend only on `t`. -/
theorem spatialTranslationField_isKillingField {N : ℝ → ℝ} {a : Fin 3 → ℝ → ℝ}
    (hN : ContDiff ℝ ∞ N) (ha : ∀ j, ContDiff ℝ ∞ (a j))
    (hN0 : ∀ t, N t ≠ 0) (ha0 : ∀ j t, a j t ≠ 0) (i : Fin 3) :
    (bianchiIMetric hN ha hN0 ha0).IsKillingField
      (bianchiIMetric hN ha hN0 ha0).leviCivitaConnection (spatialTranslationField i) := by
  let g := bianchiIMetric hN ha hN0 ha0
  have hcov : g.IsLeviCivitaConnection g.leviCivitaConnection :=
    g.isLeviCivitaConnection_leviCivitaConnection
  rw [ContMDiffNondegenerateMetric.isKillingField_iff_apply]
  intro p u v
  let U : Π q : BianchiICoords, TangentSpace 𝓘(ℝ, BianchiICoords) q := fun _ ↦ (u : BianchiICoords)
  let V : Π q : BianchiICoords, TangentSpace 𝓘(ℝ, BianchiICoords) q := fun _ ↦ (v : BianchiICoords)
  let X := spatialTranslationField i
  let u0 : BianchiICoords := u
  let v0 : BianchiICoords := v
  have hU : MDifferentiableAt 𝓘(ℝ, BianchiICoords) 𝓘(ℝ, BianchiICoords).tangent (T% U) p := by
    rw [mdifferentiableAt_section]
    refine (mdifferentiableAt_const (I := 𝓘(ℝ, BianchiICoords)) (I' := 𝓘(ℝ, BianchiICoords))
      (c := u0)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ ?_)
    change ((trivializationAt BianchiICoords (TangentSpace 𝓘(ℝ, BianchiICoords)) p)
      ⟨q, U q⟩).2 = u0
    rw [trivializationAt_model_space_apply]
  have hV : MDifferentiableAt 𝓘(ℝ, BianchiICoords) 𝓘(ℝ, BianchiICoords).tangent (T% V) p := by
    rw [mdifferentiableAt_section]
    refine (mdifferentiableAt_const (I := 𝓘(ℝ, BianchiICoords)) (I' := 𝓘(ℝ, BianchiICoords))
      (c := v0)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ ?_)
    change ((trivializationAt BianchiICoords (TangentSpace 𝓘(ℝ, BianchiICoords)) p)
      ⟨q, V q⟩).2 = v0
    rw [trivializationAt_model_space_apply]
  have hX : MDifferentiableAt 𝓘(ℝ, BianchiICoords) 𝓘(ℝ, BianchiICoords).tangent (T% X) p :=
    spatialTranslationField_contMDiff i p
  have hlie := hcov.lieDerivMetric_eq_mvfderiv hX hU hV (x := p)
  have hbrU : VectorField.mlieBracket 𝓘(ℝ, BianchiICoords) X U p = 0 :=
    VectorField.mlieBracket_const_model_space
      ((0 : ℝ), EuclideanSpace.basisFun (Fin 3) ℝ i) (u : BianchiICoords) p
  have hbrV : VectorField.mlieBracket 𝓘(ℝ, BianchiICoords) X V p = 0 :=
    VectorField.mlieBracket_const_model_space
      ((0 : ℝ), EuclideanSpace.basisFun (Fin 3) ℝ i) (v : BianchiICoords) p
  have hconst_deriv : mvfderiv 𝓘(ℝ, BianchiICoords) (fun q ↦ g q (U q) (V q)) p (X p) = 0 := by
    let ψ : ℝ → ℝ := fun t ↦
      -(N t) ^ 2 * ((u : BianchiICoords).1 * (v : BianchiICoords).1) +
        ∑ j : Fin 3, (a j t) ^ 2 * ((u : BianchiICoords).2 j * (v : BianchiICoords).2 j)
    have hfun : (fun q : BianchiICoords ↦ g q (U q) (V q)) = ψ ∘ Prod.fst := by
      ext q
      exact bianchiIMetric_apply hN ha hN0 ha0 q (U q) (V q)
    have hψ : DifferentiableAt ℝ ψ p.1 := by
      refine DifferentiableAt.add ?_ ?_
      · exact (((hN.differentiable (by simp) p.1).pow 2).neg).mul_const _
      · exact DifferentiableAt.fun_sum fun j _ ↦
          ((ha j).differentiable (by simp) p.1).pow 2 |>.mul_const _
    rw [hfun, mvfderiv_eq_fderiv, fderiv_comp p hψ differentiableAt_fst,
      ContinuousLinearMap.comp_apply, fderiv_fst]
    change (fderiv ℝ ψ p.1) ((X p : BianchiICoords).1) = 0
    have hX1 : (X p : BianchiICoords).1 = 0 := rfl
    rw [hX1, map_zero]
  have hZero : g.lieDerivMetric g.leviCivitaConnection X p (U p) (V p) = 0 := by
    rw [hlie, hconst_deriv, hbrU, hbrV, map_zero, map_zero, zero_apply, sub_zero, sub_zero]
  simpa only [ContMDiffNondegenerateMetric.lieDerivMetric_apply] using hZero

/-! ### 2. Abelian Bianchi I Type and Fiducial Cell Integration (`Eq. 3.2`) -/

/-- The spatial symmetry Lie algebra of the Bianchi I model has vanishing structure constants
`C^k_{ij} = 0` (`Sec. 3.1`), hence is of abelian unimodular Bianchi type. -/
theorem bianchiIAbelianType : LieAlgebra.bianchiType ![0, 0, 0] = .abelian := by
  rw [LieAlgebra.bianchiType_eq_abelian_iff]
  intro i
  fin_cases i <;> rfl

/-- All Milnor-basis Lie brackets in `LieAlgebra.Milnor3 0 0 0` vanish identically
(`C^k_{ij} = 0`). -/
theorem bianchiIMilnor_commutator_eq_zero (x y : LieAlgebra.Milnor3 0 0 0) : ⁅x, y⁆ = 0 := by
  refine LieAlgebra.Milnor3.ext fun i ↦ ?_
  fin_cases i
  · change (⁅x, y⁆ : LieAlgebra.Milnor3 0 0 0).toEuclidean 0 =
        (0 : LieAlgebra.Milnor3 0 0 0).toEuclidean 0
    simp [LieAlgebra.Milnor3.toEuclidean_lie_zero]
    rfl
  · change (⁅x, y⁆ : LieAlgebra.Milnor3 0 0 0).toEuclidean 1 =
        (0 : LieAlgebra.Milnor3 0 0 0).toEuclidean 1
    simp [LieAlgebra.Milnor3.toEuclidean_lie_one]
    rfl
  · change (⁅x, y⁆ : LieAlgebra.Milnor3 0 0 0).toEuclidean 2 =
        (0 : LieAlgebra.Milnor3 0 0 0).toEuclidean 2
    simp [LieAlgebra.Milnor3.toEuclidean_lie_two]
    rfl

/-- The cubic **fiducial cell** `[0, l₀]³` (`[0, l₀] × [0, l₀] × [0, l₀]`) in the flat spatial
manifold `EuclideanSpace ℝ (Fin 3)` (`Sec. 3.1`). -/
@[nolint defsWithUnderscore]
def fiducialCell (l₀ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ i : Fin 3, x i ∈ Set.Icc 0 l₀}

theorem mem_fiducialCell_iff (l₀ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ fiducialCell l₀ ↔ ∀ i : Fin 3, x i ∈ Set.Icc 0 l₀ :=
  Iff.rfl

/-- Integration of a spatially homogeneous scalar density `c` over the fiducial cell `[0, l₀]³`
with fiducial flat volume element `√q₀ = 1` yields `V₀ · c = l₀³ · c` (`Eq. 3.11`). -/
theorem fiducialCell_integral_const {l₀ : ℝ} (hl₀ : 0 ≤ l₀) (c : ℝ) :
    (∫ _ in fiducialCell l₀, c) = l₀ ^ 3 * c := by
  rw [MeasureTheory.setIntegral_const, smul_eq_mul]
  congr 1
  let eLp : (EuclideanSpace ℝ (Fin 3)) ≃ᵐ (Fin 3 → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  have hpre : fiducialCell l₀ =
      eLp ⁻¹' (Set.pi Set.univ fun _ : Fin 3 ↦ Set.Icc 0 l₀) := by
    ext x
    simp only [fiducialCell, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_const]
    rfl
  have hmp : MeasureTheory.MeasurePreserving eLp
      MeasureTheory.volume MeasureTheory.volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  rw [MeasureTheory.Measure.real_def, hpre]
  have hmeas : MeasurableSet (Set.pi Set.univ fun _ : Fin 3 ↦ Set.Icc 0 l₀) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  rw [hmp.measure_preimage hmeas.nullMeasurableSet, MeasureTheory.volume_pi,
    MeasureTheory.Measure.pi_pi, Real.volume_Icc]
  have hsub : l₀ - 0 = l₀ := sub_zero l₀
  simp only [hsub, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow hl₀,
    ENNReal.toReal_ofReal (pow_nonneg hl₀ 3)]

/-! ### 3. Diagonal Bianchi I Ashtekar Parametrization & Constraint Reduction (`Eqs. 3.3–3.11`) -/

/-- The diagonal spatial metric `q_{ab} = l₀⁻² diag(p₂ p₃ / p₁, p₁ p₃ / p₂, p₁ p₂ / p₃)` in
coordinates (`Eq. 3.1`, `Eq. 3.3`), consistent with `√q = √(p₁ p₂ p₃) / l₀³` (`BDT_v4.tex:518`)
and `p_I = a_J a_K l₀²`. -/
@[nolint defsWithUnderscore]
noncomputable def bianchiISpatialMetric (l₀ : ℝ) (p : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal
    ![p 1 * p 2 / (p 0 * l₀ ^ 2), p 0 * p 2 / (p 1 * l₀ ^ 2), p 0 * p 1 / (p 2 * l₀ ^ 2)]

theorem bianchiISpatialMetric_def (l₀ : ℝ) (p : Fin 3 → ℝ) :
    bianchiISpatialMetric l₀ p =
      Matrix.diagonal
        ![p 1 * p 2 / (p 0 * l₀ ^ 2), p 0 * p 2 / (p 1 * l₀ ^ 2),
          p 0 * p 1 / (p 2 * l₀ ^ 2)] := by
  rfl

/-- Under `p_I = a_J a_K l₀²` with `l₀ ≠ 0` and `a_I ≠ 0`, `bianchiISpatialMetric` equals
`diag(a₁², a₂², a₃²)` (`Eq. 3.1`). -/
theorem bianchiISpatialMetric_eq_scaleFactors {l₀ : ℝ} (hl₀ : l₀ ≠ 0) {a p : Fin 3 → ℝ}
    (ha : ∀ i, a i ≠ 0) (hp0 : p 0 = a 1 * a 2 * l₀ ^ 2)
    (hp1 : p 1 = a 0 * a 2 * l₀ ^ 2) (hp2 : p 2 = a 0 * a 1 * l₀ ^ 2) :
    bianchiISpatialMetric l₀ p = Matrix.diagonal ![a 0 ^ 2, a 1 ^ 2, a 2 ^ 2] := by
  have h0 : p 1 * p 2 / (p 0 * l₀ ^ 2) = a 0 ^ 2 := by
    rw [hp0, hp1, hp2]; field_simp [hl₀, ha 0, ha 1, ha 2]
  have h1 : p 0 * p 2 / (p 1 * l₀ ^ 2) = a 1 ^ 2 := by
    rw [hp0, hp1, hp2]; field_simp [hl₀, ha 0, ha 1, ha 2]
  have h2 : p 0 * p 1 / (p 2 * l₀ ^ 2) = a 2 ^ 2 := by
    rw [hp0, hp1, hp2]; field_simp [hl₀, ha 0, ha 1, ha 2]
  rw [bianchiISpatialMetric_def, h0, h1, h2]

/-- Determinant of the diagonal Bianchi I spatial metric: `det(q_{ab}) = p₁ p₂ p₃ / l₀⁶`. -/
theorem bianchiISpatialMetric_det {l₀ : ℝ} (hl₀ : l₀ ≠ 0) {p : Fin 3 → ℝ} (hp : ∀ i, p i ≠ 0) :
    (bianchiISpatialMetric l₀ p).det = p 0 * p 1 * p 2 / l₀ ^ 6 := by
  rw [bianchiISpatialMetric_def, Matrix.det_diagonal, Fin.prod_univ_three]
  change (p 1 * p 2 / (p 0 * l₀ ^ 2)) * (p 0 * p 2 / (p 1 * l₀ ^ 2)) *
      (p 0 * p 1 / (p 2 * l₀ ^ 2)) = p 0 * p 1 * p 2 / l₀ ^ 6
  field_simp [hl₀, hp 0, hp 1, hp 2]

/-- Square-root determinant relation `√q = √(p₁ p₂ p₃) / l₀³` (`BDT_v4.tex:518`, with `√q̊ = 1`). -/
theorem sqrt_bianchiISpatialMetric_det {l₀ : ℝ} (hl₀ : 0 < l₀) {p : Fin 3 → ℝ}
    (hp : ∀ i, 0 < p i) :
    Real.sqrt (bianchiISpatialMetric l₀ p).det = Real.sqrt (p 0 * p 1 * p 2) / l₀ ^ 3 := by
  rw [bianchiISpatialMetric_det hl₀.ne' (fun i ↦ (hp i).ne'),
    show l₀ ^ 6 = (l₀ ^ 3) ^ 2 by ring,
    Real.sqrt_div (mul_pos (mul_pos (hp 0) (hp 1)) (hp 2)).le,
    Real.sqrt_sq (pow_pos hl₀ 3).le]

/-- Diagonal Bianchi I cotriad matrix `e^a_i = (p_i l₀ / √(p₁ p₂ p₃)) δ^a_i` (`Eq. 3.3`),
satisfying `q⁻¹ = e * eᵀ` and `E^a_i = √q e^a_i`. -/
@[nolint defsWithUnderscore]
noncomputable def bianchiITriadMatrix (l₀ : ℝ) (p : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let sqrtP := Real.sqrt (p 0 * p 1 * p 2)
  Matrix.diagonal ![p 0 * l₀ / sqrtP, p 1 * l₀ / sqrtP, p 2 * l₀ / sqrtP]

theorem bianchiITriadMatrix_def (l₀ : ℝ) (p : Fin 3 → ℝ) :
    bianchiITriadMatrix l₀ p =
      Matrix.diagonal
        ![p 0 * l₀ / Real.sqrt (p 0 * p 1 * p 2), p 1 * l₀ / Real.sqrt (p 0 * p 1 * p 2),
          p 2 * l₀ / Real.sqrt (p 0 * p 1 * p 2)] := by
  rfl

/-- Inverse spatial metric identity `q⁻¹ = e * eᵀ` for `bianchiISpatialMetric` and
`bianchiITriadMatrix`. -/
theorem bianchiISpatialMetric_inv_eq_triad_mul_transpose {l₀ : ℝ} (hl₀ : l₀ ≠ 0)
    {p : Fin 3 → ℝ} (hp : ∀ i, 0 < p i) :
    (bianchiISpatialMetric l₀ p)⁻¹ = bianchiITriadMatrix l₀ p * (bianchiITriadMatrix l₀ p)ᵀ := by
  have hprod : 0 < p 0 * p 1 * p 2 := mul_pos (mul_pos (hp 0) (hp 1)) (hp 2)
  have hsq : Real.sqrt (p 0 * p 1 * p 2) * Real.sqrt (p 0 * p 1 * p 2) = p 0 * p 1 * p 2 :=
    Real.mul_self_sqrt hprod.le
  have hmul (x : ℝ) :
      (x * l₀ / Real.sqrt (p 0 * p 1 * p 2)) * (x * l₀ / Real.sqrt (p 0 * p 1 * p 2)) =
        (x * l₀) ^ 2 / (p 0 * p 1 * p 2) := by
    rw [div_mul_div_comm, ← sq, hsq]
  have heT : ∀ a b : Fin 3,
      (bianchiITriadMatrix l₀ p * (bianchiITriadMatrix l₀ p)ᵀ) a b =
        if a = b then (p a * l₀) ^ 2 / (p 0 * p 1 * p 2) else 0 := by
    intro a b
    rw [bianchiITriadMatrix_def, Matrix.mul_apply, Fin.sum_univ_three]
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;>
      rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl <;>
      simp [hmul]
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three, bianchiISpatialMetric_def, Matrix.one_apply]
  simp_rw [heT]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · change (p 1 * p 2 / (p 0 * l₀ ^ 2)) * ((p 0 * l₀) ^ 2 / (p 0 * p 1 * p 2)) + 0 * 0 +
        0 * 0 = 1
    field_simp [hl₀, (hp 0).ne', (hp 1).ne', (hp 2).ne']; ring
  · simp
  · simp
  · simp
  · change 0 * 0 + (p 0 * p 2 / (p 1 * l₀ ^ 2)) * ((p 1 * l₀) ^ 2 / (p 0 * p 1 * p 2)) +
        0 * 0 = 1
    field_simp [hl₀, (hp 0).ne', (hp 1).ne', (hp 2).ne']; ring
  · simp
  · simp
  · simp
  · change 0 * 0 + 0 * 0 +
        (p 0 * p 1 / (p 2 * l₀ ^ 2)) * ((p 2 * l₀) ^ 2 / (p 0 * p 1 * p 2)) = 1
    field_simp [hl₀, (hp 0).ne', (hp 1).ne', (hp 2).ne']; ring

/-- Diagonal Bianchi I Ashtekar-Barbero connection `A^i_a = (c̃_i / l₀) δ^i_a`
(`Eq. 3.3`, with `V₀^{1/3} = l₀` and `e̊^i_a = δ^i_a`). -/
@[nolint defsWithUnderscore]
noncomputable def bianchiIConnection (l₀ : ℝ) (ctilde : Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  fun i a ↦ if i = a then ctilde i / l₀ else 0

/-- Diagonal Bianchi I densitized triad `E^a_j = (p_j / l₀²) δ^a_j` (`Eq. 3.3`,
with `V₀^{-2/3} √q₀ = l₀⁻²` in Cartesian coordinates where `√q₀ = 1`). -/
@[nolint defsWithUnderscore]
noncomputable def bianchiIDensitizedTriad (l₀ : ℝ) (p : Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  fun a j ↦ if a = j then p j / l₀ ^ 2 else 0

/-- Compatibility `√q · e^a_j = E^a_j` (`Eq. 3.3`) between `bianchiISpatialMetric`,
`bianchiITriadMatrix`, and `bianchiIDensitizedTriad`. -/
theorem sqrt_det_mul_bianchiITriadMatrix_eq {l₀ : ℝ} (hl₀ : 0 < l₀) {p : Fin 3 → ℝ}
    (hp : ∀ i, 0 < p i) (a j : Fin 3) :
    Real.sqrt (bianchiISpatialMetric l₀ p).det * bianchiITriadMatrix l₀ p a j =
      bianchiIDensitizedTriad l₀ p a j := by
  have hprod : 0 < p 0 * p 1 * p 2 := mul_pos (mul_pos (hp 0) (hp 1)) (hp 2)
  have hsqrtP : Real.sqrt (p 0 * p 1 * p 2) ≠ 0 := (Real.sqrt_pos.mpr hprod).ne'
  rw [sqrt_bianchiISpatialMetric_det hl₀ hp, bianchiITriadMatrix_def, bianchiIDensitizedTriad]
  by_cases haj : a = j
  · subst haj
    rw [Matrix.diagonal_apply_eq, ite_eq_left rfl]
    rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl
    · change (Real.sqrt (p 0 * p 1 * p 2) / l₀ ^ 3) *
          (p 0 * l₀ / Real.sqrt (p 0 * p 1 * p 2)) = p 0 / l₀ ^ 2
      field_simp [hl₀.ne', hsqrtP]
    · change (Real.sqrt (p 0 * p 1 * p 2) / l₀ ^ 3) *
          (p 1 * l₀ / Real.sqrt (p 0 * p 1 * p 2)) = p 1 / l₀ ^ 2
      field_simp [hl₀.ne', hsqrtP]
    · change (Real.sqrt (p 0 * p 1 * p 2) / l₀ ^ 3) *
          (p 2 * l₀ / Real.sqrt (p 0 * p 1 * p 2)) = p 2 / l₀ ^ 2
      field_simp [hl₀.ne', hsqrtP]
  · rw [Matrix.diagonal_apply_ne _ haj, ite_eq_right haj, mul_zero]

/-- Diagonal Bianchi I rescaled extrinsic-curvature 1-form `\tilde{K}^i_a = A^i_a / γ`
(since the spin connection vanishes identically: `Γ^i_a = 0`). -/
@[nolint defsWithUnderscore]
noncomputable def bianchiIRescaledExtCurv (γ l₀ : ℝ) (ctilde : Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  fun i a ↦ if i = a then ctilde i / (γ * l₀) else 0

/-- Diagonal Bianchi I Ashtekar curvature tensor
`F^j_{ab} = γ² ε^j_{kl} \tilde{K}^k_a \tilde{K}^l_b` (`Eq. 3.6`, using `Γ^k_a = 0`). -/
@[nolint defsWithUnderscore]
noncomputable def bianchiICurvature (γ l₀ : ℝ) (ctilde : Fin 3 → ℝ) :
    Fin 3 → Fin 3 → Fin 3 → ℝ :=
  fun j a b ↦ γ ^ 2 * ∑ k : Fin 3, ∑ l : Fin 3,
    Matrix.leviCivita3 j k l * bianchiIRescaledExtCurv γ l₀ ctilde k a *
      bianchiIRescaledExtCurv γ l₀ ctilde l b

/-- Under spatial homogeneity (`∂_a E^a_i = 0`) and vanishing spin connection (`Γ^j_a = 0`), the
Gauss constraint `𝒢_i = ∂_a E^a_i + ε_{ijk} A^j_a E^a_k` vanishes identically (`Sec. 3.1`) because
`A^j_a` and `E^a_k` are diagonal. -/
theorem bianchiIGaussConstraint_eq_zero (l₀ : ℝ) (ctilde p : Fin 3 → ℝ) (i : Fin 3) :
    (∑ j : Fin 3, ∑ k : Fin 3, ∑ a : Fin 3,
      Matrix.leviCivita3 i j k * bianchiIConnection l₀ ctilde j a *
        bianchiIDensitizedTriad l₀ p a k) = 0 := by
  simp only [Fin.sum_univ_three, bianchiIConnection, bianchiIDensitizedTriad]
  fin_cases i <;> simp

/-- Under spatial homogeneity (`∂_a φ = 0`), the spatial diffeomorphism constraint
`𝒱_a = (1/γ) F^i_{ab} E^b_i + p_φ ∂_a φ` vanishes identically (`Sec. 3.1`) because
`F^i_{ab} E^b_i ∝ ε^i_{kl} δ^l_i = 0`. -/
theorem bianchiIDiffeomorphismConstraint_eq_zero (γ l₀ : ℝ) (ctilde p : Fin 3 → ℝ) (a : Fin 3) :
    ((1 / γ) * ∑ i : Fin 3, ∑ b : Fin 3,
      bianchiICurvature γ l₀ ctilde i a b * bianchiIDensitizedTriad l₀ p b i) = 0 := by
  have hsum : (∑ i : Fin 3, ∑ b : Fin 3,
      bianchiICurvature γ l₀ ctilde i a b * bianchiIDensitizedTriad l₀ p b i) = 0 := by
    simp only [Fin.sum_univ_three, bianchiICurvature, bianchiIRescaledExtCurv,
      bianchiIDensitizedTriad]
    fin_cases a <;> simp
  rw [hsum, mul_zero]

/-- **First contraction identity** (`Eqs. 3.7–3.8`): for diagonal Bianchi I triads
and rescaled extrinsic curvatures, `E^a_m E^b_n \tilde{K}^m_{[a} \tilde{K}^n_{b]}` equals
`(c̃₁ c̃₂ p₁ p₂ + c̃₂ c̃₃ p₂ p₃ + c̃₁ c̃₃ p₁ p₃) / (γ² l₀⁶)` (here with `√q₀ = 1`). -/
theorem bianchiI_antisymmTriadExtCurv_eq {γ l₀ : ℝ} (hγ : γ ≠ 0) (hl₀ : l₀ ≠ 0)
    (ctilde p : Fin 3 → ℝ) :
    (1 / 2 : ℝ) * ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3, ∑ n : Fin 3,
      ∑ a : Fin 3, ∑ b : Fin 3,
      Matrix.leviCivita3 j k l * Matrix.leviCivita3 j m n *
        bianchiIDensitizedTriad l₀ p a k * bianchiIDensitizedTriad l₀ p b l *
        bianchiIRescaledExtCurv γ l₀ ctilde m a * bianchiIRescaledExtCurv γ l₀ ctilde n b =
      (ctilde 0 * ctilde 1 * p 0 * p 1 + ctilde 1 * ctilde 2 * p 1 * p 2 +
        ctilde 0 * ctilde 2 * p 0 * p 2) / (γ ^ 2 * l₀ ^ 6) := by
  rw [sum_leviCivita3_triad_extCurv]
  have hKE : (∑ a : Fin 3, ∑ m : Fin 3,
      bianchiIDensitizedTriad l₀ p a m * bianchiIRescaledExtCurv γ l₀ ctilde m a) =
      (ctilde 0 * p 0 + ctilde 1 * p 1 + ctilde 2 * p 2) / (γ * l₀ ^ 3) := by
    simp only [Fin.sum_univ_three, bianchiIDensitizedTriad, bianchiIRescaledExtCurv]
    simp only [ite_true, Fin.reduceEq, ite_false, mul_zero, add_zero, zero_add]
    field_simp [hγ, hl₀]
  have hSq : (∑ a : Fin 3, ∑ b : Fin 3, ∑ m : Fin 3, ∑ n : Fin 3,
      bianchiIDensitizedTriad l₀ p a m * bianchiIDensitizedTriad l₀ p b n *
        bianchiIRescaledExtCurv γ l₀ ctilde m b * bianchiIRescaledExtCurv γ l₀ ctilde n a) =
      ((ctilde 0 * p 0) ^ 2 + (ctilde 1 * p 1) ^ 2 + (ctilde 2 * p 2) ^ 2) / (γ ^ 2 * l₀ ^ 6) := by
    simp only [Fin.sum_univ_three, bianchiIDensitizedTriad, bianchiIRescaledExtCurv]
    simp only [ite_true, Fin.reduceEq, ite_false, mul_zero, zero_mul, add_zero, zero_add]
    field_simp [hγ, hl₀]
  rw [hKE, hSq]
  field_simp [hγ, hl₀]
  ring

/-- **Trace identity** (`Eq. 3.9`):
`\tilde{K}^i_a E^a_i = (c̃₁ p₁ + c̃₂ p₂ + c̃₃ p₃) / (γ l₀³)` (with `√q₀ = 1`). -/
theorem bianchiI_traceExtCurvTriad_eq (γ l₀ : ℝ) (ctilde p : Fin 3 → ℝ) :
    (∑ i : Fin 3, ∑ a : Fin 3,
      bianchiIRescaledExtCurv γ l₀ ctilde i a * bianchiIDensitizedTriad l₀ p a i) =
      (ctilde 0 * p 0 + ctilde 1 * p 1 + ctilde 2 * p 2) / (γ * l₀ ^ 3) := by
  simp only [Fin.sum_univ_three, bianchiIRescaledExtCurv, bianchiIDensitizedTriad]
  simp only [ite_true, Fin.reduceEq, ite_false, mul_zero, add_zero, zero_add]
  ring_nf

/-- The symmetry-reduced **Bianchi I Brans-Dicke scalar Hamiltonian density** `ℋ`
(`Eq. 3.10`, with `√q₀ = 1`):
`-(1 / (l₀³ √(p₁ p₂ p₃) γ² φ)) [c̃₁ c̃₂ p₁ p₂ + c̃₂ c̃₃ p₂ p₃ + c̃₁ c̃₃ p₁ p₃ -
  (1 / (3 + 2ω)) (c̃₁ p₁ + c̃₂ p₂ + c̃₃ p₃ + γ π_φ φ)²]`. -/
@[nolint defsWithUnderscore]
noncomputable def bianchiIScalarDensity (ωBD γ l₀ φ piPhi : ℝ) (ctilde p : Fin 3 → ℝ) : ℝ :=
  -(1 / (l₀ ^ 3 * Real.sqrt (p 0 * p 1 * p 2) * γ ^ 2 * φ)) *
    ((ctilde 0 * ctilde 1 * p 0 * p 1 + ctilde 1 * ctilde 2 * p 1 * p 2 +
        ctilde 0 * ctilde 2 * p 0 * p 2) -
      (1 / (3 + 2 * ωBD)) *
        (ctilde 0 * p 0 + ctilde 1 * p 1 + ctilde 2 * p 2 + γ * piPhi * φ) ^ 2)

theorem bianchiIScalarDensity_def (ωBD γ l₀ φ piPhi : ℝ) (ctilde p : Fin 3 → ℝ) :
    bianchiIScalarDensity ωBD γ l₀ φ piPhi ctilde p =
      -(1 / (l₀ ^ 3 * Real.sqrt (p 0 * p 1 * p 2) * γ ^ 2 * φ)) *
        ((ctilde 0 * ctilde 1 * p 0 * p 1 + ctilde 1 * ctilde 2 * p 1 * p 2 +
            ctilde 0 * ctilde 2 * p 0 * p 2) -
          (1 / (3 + 2 * ωBD)) *
            (ctilde 0 * p 0 + ctilde 1 * p 1 + ctilde 2 * p 2 + γ * piPhi * φ) ^ 2) := by
  rfl

/-- The smeared homogeneous **Bianchi I Brans-Dicke Hamiltonian constraint** `C_ℋ` (`Eq. 3.11`):
`-(N / (√(p₁ p₂ p₃) γ² φ)) [c̃₁ c̃₂ p₁ p₂ + c̃₂ c̃₃ p₂ p₃ + c̃₁ c̃₃ p₁ p₃ -
  (1 / (3 + 2ω)) (c̃₁ p₁ + c̃₂ p₂ + c̃₃ p₃ + γ π_φ φ)²]`. -/
@[nolint defsWithUnderscore]
noncomputable def bianchiISmearedHamiltonian (ωBD γ N φ piPhi : ℝ) (ctilde p : Fin 3 → ℝ) : ℝ :=
  -(N / (Real.sqrt (p 0 * p 1 * p 2) * γ ^ 2 * φ)) *
    ((ctilde 0 * ctilde 1 * p 0 * p 1 + ctilde 1 * ctilde 2 * p 1 * p 2 +
        ctilde 0 * ctilde 2 * p 0 * p 2) -
      (1 / (3 + 2 * ωBD)) *
        (ctilde 0 * p 0 + ctilde 1 * p 1 + ctilde 2 * p 2 + γ * piPhi * φ) ^ 2)

theorem bianchiISmearedHamiltonian_def (ωBD γ N φ piPhi : ℝ) (ctilde p : Fin 3 → ℝ) :
    bianchiISmearedHamiltonian ωBD γ N φ piPhi ctilde p =
      -(N / (Real.sqrt (p 0 * p 1 * p 2) * γ ^ 2 * φ)) *
        ((ctilde 0 * ctilde 1 * p 0 * p 1 + ctilde 1 * ctilde 2 * p 1 * p 2 +
            ctilde 0 * ctilde 2 * p 0 * p 2) -
          (1 / (3 + 2 * ωBD)) *
            (ctilde 0 * p 0 + ctilde 1 * p 1 + ctilde 2 * p 2 + γ * piPhi * φ) ^ 2) := by
  rfl

/-- **Symmetry reduction of the Ashtekar scalar constraint (`Eq. 2.11` → `Eq. 3.10`)**:
Evaluating `ashtekarBDTScalarConstraint` (from Section 2) on the diagonal Bianchi I ansatz
with `√q = √(p₁ p₂ p₃) / l₀³`, homogeneous `φ` (`gradSqPhi = 0, lapPhi = 0`), and
`p_φ = π_φ / l₀³` yields `bianchiIScalarDensity`. -/
theorem ashtekarBDTScalarConstraint_bianchiI_eq {ωBD γ l₀ φ piPhi : ℝ} {ctilde p : Fin 3 → ℝ}
    (hγ : γ ≠ 0) (hl₀ : l₀ ≠ 0) (hφ : φ ≠ 0)
    (hpPos : 0 < p 0 * p 1 * p 2) (hβ : 3 + 2 * ωBD ≠ 0) :
    ashtekarBDTScalarConstraint ωBD γ φ (Real.sqrt (p 0 * p 1 * p 2) / l₀ ^ 3)
        (piPhi / l₀ ^ 3) 0 0 (bianchiICurvature γ l₀ ctilde)
        (bianchiIDensitizedTriad l₀ p) (bianchiIRescaledExtCurv γ l₀ ctilde) =
      bianchiIScalarDensity ωBD γ l₀ φ piPhi ctilde p := by
  let sqrtq : ℝ := Real.sqrt (p 0 * p 1 * p 2) / l₀ ^ 3
  let pPhi : ℝ := piPhi / l₀ ^ 3
  have hsqrtP : Real.sqrt (p 0 * p 1 * p 2) ≠ 0 := (Real.sqrt_pos.mpr hpPos).ne'
  have hsqrtq : sqrtq ≠ 0 := div_ne_zero hsqrtP (pow_ne_zero 3 hl₀)
  let E := bianchiIDensitizedTriad l₀ p
  let Ktilde := bianchiIRescaledExtCurv γ l₀ ctilde
  let F := bianchiICurvature γ l₀ ctilde
  have hF_sub : ∀ j a b,
      F j a b - (γ ^ 2 + 1 / φ ^ 2) *
        ∑ m : Fin 3, ∑ n : Fin 3, Matrix.leviCivita3 j m n * Ktilde m a * Ktilde n b =
      -(1 / φ ^ 2) *
        ∑ m : Fin 3, ∑ n : Fin 3, Matrix.leviCivita3 j m n * Ktilde m a * Ktilde n b := by
    intro j a b
    dsimp only [F, bianchiICurvature, Ktilde]
    have hmn : (∑ m : Fin 3, ∑ n : Fin 3,
        Matrix.leviCivita3 j m n * bianchiIRescaledExtCurv γ l₀ ctilde m a *
          bianchiIRescaledExtCurv γ l₀ ctilde n b) =
        ∑ k : Fin 3, ∑ l : Fin 3,
          Matrix.leviCivita3 j k l * bianchiIRescaledExtCurv γ l₀ ctilde k a *
            bianchiIRescaledExtCurv γ l₀ ctilde l b := rfl
    rw [hmn]
    ring
  have hFirst : (φ / (2 * sqrtq)) *
      (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
        (F j a b - (γ ^ 2 + 1 / φ ^ 2) *
          ∑ m : Fin 3, ∑ n : Fin 3, Matrix.leviCivita3 j m n * Ktilde m a * Ktilde n b) *
          Matrix.leviCivita3 j k l * E a k * E b l) =
      -(ctilde 0 * ctilde 1 * p 0 * p 1 + ctilde 1 * ctilde 2 * p 1 * p 2 +
          ctilde 0 * ctilde 2 * p 0 * p 2) /
        (l₀ ^ 3 * Real.sqrt (p 0 * p 1 * p 2) * γ ^ 2 * φ) := by
    have hsum_eq :
        (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
          (F j a b - (γ ^ 2 + 1 / φ ^ 2) *
            ∑ m : Fin 3, ∑ n : Fin 3, Matrix.leviCivita3 j m n * Ktilde m a * Ktilde n b) *
            Matrix.leviCivita3 j k l * E a k * E b l) =
        -(1 / φ ^ 2) *
          ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3, ∑ n : Fin 3,
            ∑ a : Fin 3, ∑ b : Fin 3,
            Matrix.leviCivita3 j k l * Matrix.leviCivita3 j m n *
              E a k * E b l * Ktilde m a * Ktilde n b := by
      simp_rw [hF_sub]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      calc
        (∑ a : Fin 3, ∑ b : Fin 3,
            -(1 / φ ^ 2) *
              (∑ m : Fin 3, ∑ n : Fin 3, Matrix.leviCivita3 j m n * Ktilde m a * Ktilde n b) *
              Matrix.leviCivita3 j k l * E a k * E b l)
            = -(1 / φ ^ 2) * ∑ a : Fin 3, ∑ b : Fin 3, ∑ m : Fin 3, ∑ n : Fin 3,
                Matrix.leviCivita3 j k l * Matrix.leviCivita3 j m n * E a k * E b l *
                  Ktilde m a * Ktilde n b := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              simp only [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
              ring
        _ = -(1 / φ ^ 2) * ∑ m : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ n : Fin 3,
              Matrix.leviCivita3 j k l * Matrix.leviCivita3 j m n * E a k * E b l *
                Ktilde m a * Ktilde n b := by
            congr 1
            calc
              (∑ a : Fin 3, ∑ b : Fin 3, ∑ m : Fin 3, ∑ n : Fin 3,
                  Matrix.leviCivita3 j k l * Matrix.leviCivita3 j m n * E a k * E b l *
                    Ktilde m a * Ktilde n b)
                  = ∑ a : Fin 3, ∑ m : Fin 3, ∑ b : Fin 3, ∑ n : Fin 3,
                      Matrix.leviCivita3 j k l * Matrix.leviCivita3 j m n * E a k * E b l *
                        Ktilde m a * Ktilde n b := by
                    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
              _ = _ := Finset.sum_comm
        _ = -(1 / φ ^ 2) * ∑ m : Fin 3, ∑ n : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
              Matrix.leviCivita3 j k l * Matrix.leviCivita3 j m n * E a k * E b l *
                Ktilde m a * Ktilde n b := by
            congr 1
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            calc
              (∑ a : Fin 3, ∑ b : Fin 3, ∑ n : Fin 3,
                  Matrix.leviCivita3 j k l * Matrix.leviCivita3 j m n * E a k * E b l *
                    Ktilde m a * Ktilde n b)
                  = ∑ a : Fin 3, ∑ n : Fin 3, ∑ b : Fin 3,
                      Matrix.leviCivita3 j k l * Matrix.leviCivita3 j m n * E a k * E b l *
                        Ktilde m a * Ktilde n b := by
                    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
              _ = _ := Finset.sum_comm
    rw [hsum_eq]
    have hanti := bianchiI_antisymmTriadExtCurv_eq hγ hl₀ ctilde p
    have h7 :
        (1 / 2 : ℝ) * ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3, ∑ n : Fin 3,
          ∑ a : Fin 3, ∑ b : Fin 3,
          Matrix.leviCivita3 j k l * Matrix.leviCivita3 j m n *
            E a k * E b l * Ktilde m a * Ktilde n b =
        (ctilde 0 * ctilde 1 * p 0 * p 1 + ctilde 1 * ctilde 2 * p 1 * p 2 +
          ctilde 0 * ctilde 2 * p 0 * p 2) / (γ ^ 2 * l₀ ^ 6) := hanti
    have hsum7 :
        ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3, ∑ n : Fin 3,
          ∑ a : Fin 3, ∑ b : Fin 3,
          Matrix.leviCivita3 j k l * Matrix.leviCivita3 j m n *
            E a k * E b l * Ktilde m a * Ktilde n b =
        2 * ((ctilde 0 * ctilde 1 * p 0 * p 1 + ctilde 1 * ctilde 2 * p 1 * p 2 +
          ctilde 0 * ctilde 2 * p 0 * p 2) / (γ ^ 2 * l₀ ^ 6)) := by linarith
    rw [hsum7]
    dsimp only [sqrtq]
    field_simp [hγ, hl₀, hφ, hsqrtP]
  have hKE : (∑ i : Fin 3, ∑ a : Fin 3, Ktilde i a * E a i) =
      (ctilde 0 * p 0 + ctilde 1 * p 1 + ctilde 2 * p 2) / (γ * l₀ ^ 3) :=
    bianchiI_traceExtCurvTriad_eq γ l₀ ctilde p
  rw [ashtekarBDTScalarConstraint_def, bianchiIScalarDensity_def]
  change (φ / (2 * sqrtq)) *
      (∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
        (F j a b - (γ ^ 2 + 1 / φ ^ 2) *
          ∑ m : Fin 3, ∑ n : Fin 3, Matrix.leviCivita3 j m n * Ktilde m a * Ktilde n b) *
          Matrix.leviCivita3 j k l * E a k * E b l) +
    (1 / (3 + 2 * ωBD)) *
      ((∑ i : Fin 3, ∑ a : Fin 3, Ktilde i a * E a i) ^ 2 / (φ * sqrtq) +
        2 * (∑ i : Fin 3, ∑ a : Fin 3, Ktilde i a * E a i) * pPhi / sqrtq +
        pPhi ^ 2 * φ / sqrtq) +
    (ωBD / (2 * φ)) * sqrtq * 0 + sqrtq * 0 = _
  rw [hFirst, hKE]
  dsimp only [sqrtq, pPhi]
  field_simp [hγ, hl₀, hφ, hsqrtP, hβ]
  ring

/-- Integrating the smeared local Hamiltonian density `N · ℋ` over the fiducial cell `[0, l₀]³`
gives `C_ℋ` (`Eq. 3.11`). -/
theorem integral_bianchiIScalarDensity_eq {l₀ : ℝ} (hl₀Pos : 0 < l₀)
    (ωBD γ N φ piPhi : ℝ) (ctilde p : Fin 3 → ℝ) :
    (∫ _ in fiducialCell l₀, N * bianchiIScalarDensity ωBD γ l₀ φ piPhi ctilde p) =
      bianchiISmearedHamiltonian ωBD γ N φ piPhi ctilde p := by
  rw [fiducialCell_integral_const hl₀Pos.le, bianchiIScalarDensity_def,
    bianchiISmearedHamiltonian_def]
  have hl₀3 : l₀ ^ 3 ≠ 0 := pow_ne_zero 3 hl₀Pos.ne'
  field_simp [hl₀3]

/-! ### 4. Symplectic Structure & Poisson Brackets (`Eqs. 3.12–3.13`) -/

/-- Canonical Bianchi I Brans-Dicke phase space `((c̃_I, p_I), (φ, π_φ))` modelled on
`(EuclideanSpace ℝ (Fin 3) × StrongDual ℝ (EuclideanSpace ℝ (Fin 3))) × (ℝ × StrongDual ℝ ℝ)`,
where `c̃_I = z.1.1 I`, `p_I = z.1.2 (e_I)`, `φ = z.2.1`, and `π_φ = z.2.2 1`. -/
@[nolint defsWithUnderscore]
abbrev BianchiIPhaseSpace : Type :=
  (EuclideanSpace ℝ (Fin 3) × StrongDual ℝ (EuclideanSpace ℝ (Fin 3))) × (ℝ × StrongDual ℝ ℝ)

/-- Canonical Bianchi I phase space extended with a homogeneous massless scalar matter pair
`(Φ, P_Φ) : ℝ × StrongDual ℝ ℝ` (`Sec. 4.1`, `Eq. 4.3`). -/
@[nolint defsWithUnderscore]
abbrev BianchiIMatterPhaseSpace : Type :=
  BianchiIPhaseSpace × (ℝ × StrongDual ℝ ℝ)

/-- Symplectic form on `BianchiIPhaseSpace` giving `{c̃_I, p_J} = γ δ_{IJ}` and `{φ, π_φ} = 1`
(`Eqs. 3.12–3.13`), built from `TauCeti.strongDualCotangentSymplecticForm`, `.rescale`, and
`.prod` by rescaling the `((c̃, p))` cotangent factor by `γ⁻¹`. -/
@[nolint defsWithUnderscore]
noncomputable def bianchiISymplecticForm {γ : ℝ} (hγ : γ ≠ 0) :
    SymplecticForm BianchiIPhaseSpace :=
  ((strongDualCotangentSymplecticForm (V := EuclideanSpace ℝ (Fin 3))).rescale γ⁻¹
    (inv_ne_zero hγ)).prod (strongDualCotangentSymplecticForm (V := ℝ))

/-- Symplectic form on `BianchiIMatterPhaseSpace` adding the canonical scalar matter sector
`(Φ, P_Φ)` (`Sec. 4.1`). -/
@[nolint defsWithUnderscore]
noncomputable def bianchiIMatterSymplecticForm {γ : ℝ} (hγ : γ ≠ 0) :
    SymplecticForm BianchiIMatterPhaseSpace :=
  (bianchiISymplecticForm hγ).prod (strongDualCotangentSymplecticForm (V := ℝ))

/-- Coordinate projection extracting the `I`-th connection component `c̃_I` on `BianchiIPhaseSpace`.
-/
@[nolint defsWithUnderscore]
noncomputable def coordConn (i : Fin 3) : BianchiIPhaseSpace → ℝ :=
  fun z ↦ z.1.1 i

@[simp]
theorem coordConn_apply (i : Fin 3) (z : BianchiIPhaseSpace) : coordConn i z = z.1.1 i := by
  unfold coordConn
  rfl

/-- Coordinate projection extracting the `I`-th triad area `p_I` on `BianchiIPhaseSpace`. -/
@[nolint defsWithUnderscore]
noncomputable def coordArea (i : Fin 3) : BianchiIPhaseSpace → ℝ :=
  fun z ↦ z.1.2 (EuclideanSpace.basisFun (Fin 3) ℝ i)

@[simp]
theorem coordArea_apply (i : Fin 3) (z : BianchiIPhaseSpace) :
    coordArea i z = z.1.2 (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
  unfold coordArea
  rfl

/-- Coordinate projection extracting the Brans-Dicke scalar `φ` on `BianchiIPhaseSpace`. -/
@[nolint defsWithUnderscore]
noncomputable def coordPhi : BianchiIPhaseSpace → ℝ :=
  fun z ↦ z.2.1

@[simp]
theorem coordPhi_apply (z : BianchiIPhaseSpace) : coordPhi z = z.2.1 := by
  unfold coordPhi
  rfl

/-- Coordinate projection extracting the Brans-Dicke momentum `π_φ` on `BianchiIPhaseSpace`. -/
@[nolint defsWithUnderscore]
noncomputable def coordPiPhi : BianchiIPhaseSpace → ℝ :=
  fun z ↦ z.2.2 1

@[simp]
theorem coordPiPhi_apply (z : BianchiIPhaseSpace) : coordPiPhi z = z.2.2 1 := by
  unfold coordPiPhi
  rfl

/-- Coordinate projection extracting the massless scalar matter field `Φ` on
`BianchiIMatterPhaseSpace`. -/
@[nolint defsWithUnderscore]
noncomputable def coordMatterPhi : BianchiIMatterPhaseSpace → ℝ :=
  fun z ↦ z.2.1

@[simp]
theorem coordMatterPhi_apply (z : BianchiIMatterPhaseSpace) : coordMatterPhi z = z.2.1 := by
  unfold coordMatterPhi
  rfl

/-- Coordinate projection extracting the massless scalar matter momentum `P_Φ` on
`BianchiIMatterPhaseSpace`. -/
@[nolint defsWithUnderscore]
noncomputable def coordPiMatterPhi : BianchiIMatterPhaseSpace → ℝ :=
  fun z ↦ z.2.2 1

@[simp]
theorem coordPiMatterPhi_apply (z : BianchiIMatterPhaseSpace) : coordPiMatterPhi z = z.2.2 1 := by
  unfold coordPiMatterPhi
  rfl

private noncomputable def coordConnCLM (i : Fin 3) : BianchiIPhaseSpace →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp
    ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3))
      (StrongDual ℝ (EuclideanSpace ℝ (Fin 3)))).comp
      (ContinuousLinearMap.fst ℝ
        (EuclideanSpace ℝ (Fin 3) × StrongDual ℝ (EuclideanSpace ℝ (Fin 3)))
        (ℝ × StrongDual ℝ ℝ)))

private noncomputable def coordAreaCLM (i : Fin 3) : BianchiIPhaseSpace →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.basisFun (Fin 3) ℝ i)).comp
    ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3))
      (StrongDual ℝ (EuclideanSpace ℝ (Fin 3)))).comp
      (ContinuousLinearMap.fst ℝ
        (EuclideanSpace ℝ (Fin 3) × StrongDual ℝ (EuclideanSpace ℝ (Fin 3)))
        (ℝ × StrongDual ℝ ℝ)))

private noncomputable def coordPhiCLM : BianchiIPhaseSpace →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (StrongDual ℝ ℝ)).comp
    (ContinuousLinearMap.snd ℝ
      (EuclideanSpace ℝ (Fin 3) × StrongDual ℝ (EuclideanSpace ℝ (Fin 3)))
      (ℝ × StrongDual ℝ ℝ))

private noncomputable def coordPiPhiCLM : BianchiIPhaseSpace →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp
    ((ContinuousLinearMap.snd ℝ ℝ (StrongDual ℝ ℝ)).comp
      (ContinuousLinearMap.snd ℝ
        (EuclideanSpace ℝ (Fin 3) × StrongDual ℝ (EuclideanSpace ℝ (Fin 3)))
        (ℝ × StrongDual ℝ ℝ)))

private noncomputable def coordMatterPhiCLM : BianchiIMatterPhaseSpace →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (StrongDual ℝ ℝ)).comp
    (ContinuousLinearMap.snd ℝ BianchiIPhaseSpace (ℝ × StrongDual ℝ ℝ))

private noncomputable def coordPiMatterPhiCLM : BianchiIMatterPhaseSpace →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp
    ((ContinuousLinearMap.snd ℝ ℝ (StrongDual ℝ ℝ)).comp
      (ContinuousLinearMap.snd ℝ BianchiIPhaseSpace (ℝ × StrongDual ℝ ℝ)))

theorem differentiableAt_coordConn (i : Fin 3) (z : BianchiIPhaseSpace) :
    DifferentiableAt ℝ (coordConn i) z := by
  change DifferentiableAt ℝ (fun x ↦ coordConnCLM i x) z
  exact (coordConnCLM i).differentiableAt

theorem differentiableAt_coordArea (i : Fin 3) (z : BianchiIPhaseSpace) :
    DifferentiableAt ℝ (coordArea i) z := by
  change DifferentiableAt ℝ (fun x ↦ coordAreaCLM i x) z
  exact (coordAreaCLM i).differentiableAt

theorem differentiableAt_coordPhi (z : BianchiIPhaseSpace) :
    DifferentiableAt ℝ coordPhi z := by
  change DifferentiableAt ℝ (fun x ↦ coordPhiCLM x) z
  exact coordPhiCLM.differentiableAt

theorem differentiableAt_coordPiPhi (z : BianchiIPhaseSpace) :
    DifferentiableAt ℝ coordPiPhi z := by
  change DifferentiableAt ℝ (fun x ↦ coordPiPhiCLM x) z
  exact coordPiPhiCLM.differentiableAt

theorem differentiableAt_coordMatterPhi (z : BianchiIMatterPhaseSpace) :
    DifferentiableAt ℝ coordMatterPhi z := by
  change DifferentiableAt ℝ (fun x ↦ coordMatterPhiCLM x) z
  exact coordMatterPhiCLM.differentiableAt

theorem differentiableAt_coordPiMatterPhi (z : BianchiIMatterPhaseSpace) :
    DifferentiableAt ℝ coordPiMatterPhi z := by
  change DifferentiableAt ℝ (fun x ↦ coordPiMatterPhiCLM x) z
  exact coordPiMatterPhiCLM.differentiableAt

@[simp]
theorem fderiv_coordConn_apply (i : Fin 3) (z v : BianchiIPhaseSpace) :
    fderiv ℝ (coordConn i) z v = v.1.1 i := by
  have hfun : coordConn i = fun x ↦ coordConnCLM i x := by
    ext x
    simp [coordConnCLM]
  rw [hfun, ContinuousLinearMap.fderiv]
  rfl

@[simp]
theorem fderiv_coordArea_apply (i : Fin 3) (z v : BianchiIPhaseSpace) :
    fderiv ℝ (coordArea i) z v = v.1.2 (EuclideanSpace.basisFun (Fin 3) ℝ i) := by
  have hfun : coordArea i = fun x ↦ coordAreaCLM i x := by
    ext x
    simp [coordAreaCLM]
  rw [hfun, ContinuousLinearMap.fderiv]
  rfl

@[simp]
theorem fderiv_coordPhi_apply (z v : BianchiIPhaseSpace) :
    fderiv ℝ coordPhi z v = v.2.1 := by
  have hfun : coordPhi = fun x ↦ coordPhiCLM x := by
    ext x
    simp [coordPhiCLM]
  rw [hfun, ContinuousLinearMap.fderiv]
  rfl

@[simp]
theorem fderiv_coordPiPhi_apply (z v : BianchiIPhaseSpace) :
    fderiv ℝ coordPiPhi z v = v.2.2 1 := by
  have hfun : coordPiPhi = fun x ↦ coordPiPhiCLM x := by
    ext x
    simp [coordPiPhiCLM]
  rw [hfun, ContinuousLinearMap.fderiv]
  rfl

@[simp]
theorem fderiv_coordMatterPhi_apply (z v : BianchiIMatterPhaseSpace) :
    fderiv ℝ coordMatterPhi z v = v.2.1 := by
  have hfun : coordMatterPhi = fun x ↦ coordMatterPhiCLM x := by
    ext x
    simp [coordMatterPhiCLM]
  rw [hfun, ContinuousLinearMap.fderiv]
  rfl

@[simp]
theorem fderiv_coordPiMatterPhi_apply (z v : BianchiIMatterPhaseSpace) :
    fderiv ℝ coordPiMatterPhi z v = v.2.2 1 := by
  have hfun : coordPiMatterPhi = fun x ↦ coordPiMatterPhiCLM x := by
    ext x
    simp [coordPiMatterPhiCLM]
  rw [hfun, ContinuousLinearMap.fderiv]
  rfl

@[simp]
theorem bianchiISymplecticForm_apply {γ : ℝ} (hγ : γ ≠ 0) (v w : BianchiIPhaseSpace) :
    bianchiISymplecticForm hγ v w =
      γ⁻¹ * (w.1.2 v.1.1 - v.1.2 w.1.1) + (w.2.2 v.2.1 - v.2.2 w.2.1) := by
  unfold bianchiISymplecticForm
  simp only [SymplecticForm.prod_apply, SymplecticForm.rescale_apply,
    strongDualCotangentSymplecticForm_apply]

@[simp]
theorem bianchiIMatterSymplecticForm_apply {γ : ℝ} (hγ : γ ≠ 0)
    (v w : BianchiIMatterPhaseSpace) :
    bianchiIMatterSymplecticForm hγ v w =
      bianchiISymplecticForm hγ v.1 w.1 + (w.2.2 v.2.1 - v.2.2 w.2.1) := by
  unfold bianchiIMatterSymplecticForm
  simp only [SymplecticForm.prod_apply, strongDualCotangentSymplecticForm_apply]

private lemma hamiltonianVectorField_coordArea {γ : ℝ} (hγ : γ ≠ 0) (j : Fin 3)
    (z : BianchiIPhaseSpace) :
    (bianchiISymplecticForm hγ).hamiltonianVectorField (coordArea j) z =
      ((γ • EuclideanSpace.basisFun (Fin 3) ℝ j, 0), (0, 0)) := by
  symm
  rw [SymplecticForm.eq_hamiltonianVectorField_iff]
  intro v
  rw [fderiv_coordArea_apply, bianchiISymplecticForm_apply]
  have hz0 : (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 3))) v.1.1 = 0 := rfl
  have hz1 : (0 : StrongDual ℝ ℝ) v.2.1 = 0 := rfl
  have hz2 : v.2.2 (0 : ℝ) = 0 := map_zero v.2.2
  change γ⁻¹ * (v.1.2 (γ • EuclideanSpace.basisFun (Fin 3) ℝ j) -
      (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 3))) v.1.1) +
      (v.2.2 (0 : ℝ) - (0 : StrongDual ℝ ℝ) v.2.1) =
    v.1.2 (EuclideanSpace.basisFun (Fin 3) ℝ j)
  rw [hz0, hz1, hz2, sub_zero, sub_zero, add_zero, map_smul, smul_eq_mul]
  field_simp [hγ]

private lemma hamiltonianVectorField_coordPiPhi {γ : ℝ} (hγ : γ ≠ 0) (z : BianchiIPhaseSpace) :
    (bianchiISymplecticForm hγ).hamiltonianVectorField coordPiPhi z =
      ((0, 0), ((1 : ℝ), 0)) := by
  symm
  rw [SymplecticForm.eq_hamiltonianVectorField_iff]
  intro v
  rw [fderiv_coordPiPhi_apply, bianchiISymplecticForm_apply]
  have hz0 : (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 3))) v.1.1 = 0 := rfl
  have hv0 : v.1.2 (0 : EuclideanSpace ℝ (Fin 3)) = 0 := map_zero v.1.2
  have h20 : (0 : StrongDual ℝ ℝ) v.2.1 = 0 := rfl
  simp only [hz0, hv0, h20, sub_zero, mul_zero, zero_add]

private lemma hamiltonianVectorField_coordPiMatterPhi {γ : ℝ} (hγ : γ ≠ 0)
    (z : BianchiIMatterPhaseSpace) :
    (bianchiIMatterSymplecticForm hγ).hamiltonianVectorField coordPiMatterPhi z =
      (((0, 0), (0, 0)), ((1 : ℝ), 0)) := by
  symm
  rw [SymplecticForm.eq_hamiltonianVectorField_iff]
  intro v
  rw [fderiv_coordPiMatterPhi_apply, bianchiIMatterSymplecticForm_apply,
    bianchiISymplecticForm_apply]
  have ha0 : (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 3))) v.1.1.1 = 0 := rfl
  have hb0 : v.1.1.2 (0 : EuclideanSpace ℝ (Fin 3)) = 0 := map_zero v.1.1.2
  have hc0 : (0 : StrongDual ℝ ℝ) v.1.2.1 = 0 := rfl
  have hd0 : v.1.2.2 (0 : ℝ) = 0 := map_zero v.1.2.2
  have he0 : (0 : StrongDual ℝ ℝ) v.2.1 = 0 := rfl
  simp only [ha0, hb0, hc0, hd0, he0, sub_zero, mul_zero, add_zero, zero_add]

/-- **Canonical Ashtekar-Barbero Poisson bracket** `{c̃_I, p_J} = γ δ_{IJ}` (`Eq. 3.12`)
for `bianchiISymplecticForm`. -/
theorem poissonBracket_conn_area {γ : ℝ} (hγ : γ ≠ 0) (i j : Fin 3) (z : BianchiIPhaseSpace) :
    (bianchiISymplecticForm hγ).poissonBracket (coordConn i) (coordArea j) z =
      if i = j then γ else 0 := by
  rw [SymplecticForm.poissonBracket_eq_fderiv, hamiltonianVectorField_coordArea hγ j z,
    fderiv_coordConn_apply]
  change (γ • EuclideanSpace.basisFun (Fin 3) ℝ j) i = if i = j then γ else 0
  simp only [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- **Canonical Brans-Dicke scalar Poisson bracket** `{φ, π_φ} = 1` (`Eq. 3.13`) for
`bianchiISymplecticForm`. -/
theorem poissonBracket_phi_piPhi {γ : ℝ} (hγ : γ ≠ 0) (z : BianchiIPhaseSpace) :
    (bianchiISymplecticForm hγ).poissonBracket coordPhi coordPiPhi z = 1 := by
  rw [SymplecticForm.poissonBracket_eq_fderiv, hamiltonianVectorField_coordPiPhi hγ z,
    fderiv_coordPhi_apply]

/-- **Canonical massless scalar matter Poisson bracket** `{Φ, P_Φ} = 1` (`Sec. 4.1`) for
`bianchiIMatterSymplecticForm`. -/
theorem poissonBracket_matterPhi_piMatterPhi {γ : ℝ} (hγ : γ ≠ 0)
    (z : BianchiIMatterPhaseSpace) :
    (bianchiIMatterSymplecticForm hγ).poissonBracket coordMatterPhi coordPiMatterPhi z = 1 := by
  rw [SymplecticForm.poissonBracket_eq_fderiv, hamiltonianVectorField_coordPiMatterPhi hγ z,
    fderiv_coordMatterPhi_apply]

end Papers.arxiv_2309_01080

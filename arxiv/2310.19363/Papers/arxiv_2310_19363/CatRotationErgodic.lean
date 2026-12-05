module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hangyue Zhang, "Notes on any given number
   of non-hyperbolic physical measures of some partially hyperbolic diffeomorphism",
   arXiv:2310.19363v2, https://arxiv.org/abs/2310.19363v2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.PhysicalMeasure
public import PaperLib.Dynamics.Hyperbolic.PartiallyHyperbolic
public import PaperLib.Dynamics.LinearDynamics.Defs
public import PaperLib.Dynamics.Torus.KroneckerClosure
public import PaperLib.Geometry.Riemannian.FlatTorus
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Instances.AddCircle.Real
public import TauCeti.Geometry.Manifold.Riemannian.Prod.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

import PaperLib.Dynamics.Ergodic.ErgodicBasin
import PaperLib.Dynamics.Hyperbolic.AnosovDiffeo
import PaperLib.Dynamics.Torus.Automorphism
import PaperLib.Dynamics.Torus.KroneckerApprox
import PaperLib.Geometry.Riemannian.ProductSpectrum
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Geometry.Manifold.Instances.AddCircle
import TauCeti.Geometry.Manifold.Instances.AddCircle.Torus
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Ergodicity, Unique Physical Measure, and Transitivity of Cat × Irrational Rotation

This module formalizes the dynamical system `f = A × τ_α` on `UnitAddTorus (Fin 2) × UnitAddCircle`
and its `k`-rotation generalization `A × τ_{α₁} × ... × τ_{α_k}` on
`UnitAddTorus (Fin 2) × UnitAddTorus (Fin k)`, where `A = Dynamics.arnoldCatMap` is Arnold's cat
map:

1. **Fourier-coefficient invariance and ergodicity**: transporting `L²` invariant observables to
   `UnitAddTorus (Fin 2 ⊕ d)` yields the Fourier recurrence
   `mFourier q (torusMk α) * a_{p, q} = a_{catMapᵀ *ᵥ p, q}` (and in 3D,
   `exp (2πiαk) * a_{m, n, k} = a_{2m+n, m+n, k}`). Under irrationality / rational independence,
   every non-constant Fourier coefficient vanishes (`a_{m, n, k} = 0` for `(m, n, k) ≠ (0, 0, 0)`),
   proving ergodicity with respect to Riemannian volume.
2. **Unique physical measure and topological transitivity**: `catRotation α` (for `Irrational α`)
   and `catMultiRotation α` (for `IsRationallyIndependent α`) admit Riemannian volume as their
   unique physical measure with full-volume ergodic basin, and are topologically transitive with
   strictly positive hitting times `1 ≤ N`.
3. **Partial hyperbolicity**: Arnold's cat map is Anosov with unstable contraction rate
   `(3 - √5) / 2`, making `catRotation α` and `catMultiRotation α` partially hyperbolic.

## Main declarations

- `Papers.«arxiv-2310.19363».catRotation`, `Papers.«arxiv-2310.19363».catRotation_def`,
  `Papers.«arxiv-2310.19363».catRotation_apply`,
  `Papers.«arxiv-2310.19363».catRotation_symm_apply`,
  `Papers.«arxiv-2310.19363».contMDiff_catRotation`,
  `Papers.«arxiv-2310.19363».contMDiff_catRotation_symm`: `A × τ_α` on
  `UnitAddTorus (Fin 2) × UnitAddCircle`.
- `Papers.«arxiv-2310.19363».IsRationallyIndependent`,
  `Papers.«arxiv-2310.19363».isRationallyIndependent_iff_isNonResonantModZ`,
  `Papers.«arxiv-2310.19363».isRationallyIndependent_iff_linearIndependent_cons_one`,
  `Papers.«arxiv-2310.19363».catMultiRotation`: rational independence mod `ℤ` and `k`-rotation
  product `A × τ_{α₁} × ... × τ_{α_k}`.
- `Papers.«arxiv-2310.19363».fourierCoeff_catRotation_invariant`,
  `Papers.«arxiv-2310.19363».ergodic_catRotation`,
  `Papers.«arxiv-2310.19363».unique_isPhysicalMeasure_catRotation`,
  `Papers.«arxiv-2310.19363».isTopologicallyTransitive_catRotation`,
  `Papers.«arxiv-2310.19363».isTopologicallyTransitive_pos_catRotation`: Fourier-coefficient
  invariance, ergodicity, unique physical measure, and topological transitivity.
- `Papers.«arxiv-2310.19363».ergodic_catMultiRotation`,
  `Papers.«arxiv-2310.19363».unique_isPhysicalMeasure_catMultiRotation`,
  `Papers.«arxiv-2310.19363».isTopologicallyTransitive_catMultiRotation`,
  `Papers.«arxiv-2310.19363».isTopologicallyTransitive_pos_catMultiRotation`: `k`-rotation
  versions.
- `Papers.«arxiv-2310.19363».isPartiallyHyperbolicWith_catRotation`,
  `Papers.«arxiv-2310.19363».isPartiallyHyperbolicWith_catMultiRotation`: partial hyperbolicity
  witnesses with rate `(3 - Real.sqrt 5) / 2`.

## Source correspondence

Corresponds to `main.tex`, Lemma 0.1, the
rational-independence remark following it, and the topological transitivity Corollary 0.2.
-/

@[expose] public section

noncomputable section

open Bundle Filter Function Manifold Matrix MeasureTheory Set Topology UnitAddTorus
open scoped ContDiff ENNReal FlatTorus Manifold PhysicalMeasure TauCeti Topology

namespace Papers.arxiv_2310_19363

/-! ### 1. Product maps and Riemannian volume identifications -/

/-- The product diffeomorphism `f = A × τ_α` on `UnitAddTorus (Fin 2) × UnitAddCircle`, where
`A` is Arnold's cat map and `τ_α(y) = y + α (mod 1)`. -/
def catRotation (α : ℝ) :
    UnitAddTorus (Fin 2) × UnitAddCircle ≃ₜ UnitAddTorus (Fin 2) × UnitAddCircle :=
  (UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL).toHomeomorph.prodCongr
    (Homeomorph.addRight (α : UnitAddCircle))

/-- Definitional unfolding of `catRotation`. -/
lemma catRotation_def (α : ℝ) :
    catRotation α =
      (UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL).toHomeomorph.prodCongr
        (Homeomorph.addRight (α : UnitAddCircle)) :=
  rfl

/-- Pointwise evaluation of `catRotation α`. -/
@[simp, grind =]
theorem catRotation_apply (α : ℝ) (p : UnitAddTorus (Fin 2) × UnitAddCircle) :
    catRotation α p = (Dynamics.arnoldCatMap p.1, p.2 + (α : UnitAddCircle)) :=
  rfl

/-- Pointwise evaluation of `(catRotation α).symm`. -/
@[simp, grind =]
theorem catRotation_symm_apply (α : ℝ) (p : UnitAddTorus (Fin 2) × UnitAddCircle) :
    (catRotation α).symm p =
      ((UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL).symm p.1,
        p.2 - (α : UnitAddCircle)) := by
  apply (catRotation α).injective
  rw [Homeomorph.apply_symm_apply, catRotation_apply]
  refine Prod.ext ?_ (sub_add_cancel p.2 (α : UnitAddCircle)).symm
  exact ((UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL).apply_symm_apply p.1).symm

/-- Forward iterates of `catRotation α`. -/
@[simp, grind =]
theorem catRotation_iterate (α : ℝ) (n : ℕ) (p : UnitAddTorus (Fin 2) × UnitAddCircle) :
    (catRotation α)^[n] p =
      ((Dynamics.arnoldCatMap)^[n] p.1, p.2 + (n : ℕ) • (α : UnitAddCircle)) := by
  induction n generalizing p with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, catRotation_apply]
    refine Prod.ext (Function.iterate_succ_apply Dynamics.arnoldCatMap k p.1).symm ?_
    rw [succ_nsmul, add_assoc, add_comm (α : UnitAddCircle)]

/-- Smoothness (`C^1`) of `catRotation α`. -/
theorem contMDiff_catRotation (α : ℝ) :
    ContMDiff ((ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod 𝓘(ℝ))
      ((ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod 𝓘(ℝ)) 1 (catRotation α) := by
  have h_eq : (Dynamics.arnoldCatMap : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)) =
      fun x ↦ UnitAddTorus.catMapGL • x := by
    ext x i
    rw [Dynamics.arnoldCatMap_apply, UnitAddTorus.matrixAutomorphism_apply,
      UnitAddTorus.matrixEndomorphism_apply, AddCircle.generalLinearGroup_smul_apply,
      UnitAddTorus.catMapGL_val]
  have h1 : ContMDiff (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) 1 Dynamics.arnoldCatMap := by
    rw [h_eq]
    exact (AddCircle.instContMDiffConstSMulGeneralLinearGroup
      (p := 1) (n := 1)).contMDiff_const_smul UnitAddTorus.catMapGL
  have h2 : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 (fun y : UnitAddCircle ↦ y + (α : UnitAddCircle)) :=
    contMDiff_id.add contMDiff_const
  exact ((h1.comp contMDiff_fst).prodMk (h2.comp contMDiff_snd)).congr fun p ↦
    (catRotation_apply α p).symm

/-- Smoothness (`C^1`) of `(catRotation α).symm`. -/
theorem contMDiff_catRotation_symm (α : ℝ) :
    ContMDiff ((ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod 𝓘(ℝ))
      ((ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod 𝓘(ℝ)) 1 (catRotation α).symm := by
  have h_eq :
      (fun x : UnitAddTorus (Fin 2) ↦
        (UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL).symm x) =
        fun x ↦ (UnitAddTorus.catMapGL⁻¹ : GL (Fin 2) ℤ) • x := by
    ext x i
    rw [UnitAddTorus.matrixAutomorphism_symm_apply, UnitAddTorus.matrixEndomorphism_apply,
      AddCircle.generalLinearGroup_smul_apply]
  have h1 : ContMDiff (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) 1
      (fun x : UnitAddTorus (Fin 2) ↦
        (UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL).symm x) := by
    rw [h_eq]
    exact (AddCircle.instContMDiffConstSMulGeneralLinearGroup
      (p := 1) (n := 1)).contMDiff_const_smul (UnitAddTorus.catMapGL⁻¹ : GL (Fin 2) ℤ)
  have h2 : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 (fun y : UnitAddCircle ↦ y - (α : UnitAddCircle)) :=
    contMDiff_id.sub contMDiff_const
  exact ((h1.comp contMDiff_fst).prodMk (h2.comp contMDiff_snd)).congr fun p ↦
    (catRotation_symm_apply α p).symm

/-- The Riemannian volume on `UnitAddCircle` coincides with Mathlib's `volume`. -/
theorem riemannianVolume_unitAddCircle_eq_volume :
    TauCeti.riemannianVolume 𝓘(ℝ) UnitAddCircle = (volume : Measure UnitAddCircle) := by
  have h1 :
      Measure.map TauCeti.WithMetric.ofWithMetric
          (TauCeti.riemannianVolume 𝓘(ℝ)
            (TauCeti.WithMetric (TauCeti.Manifold.flatAddCircleMetric (1 : ℝ)))) =
        TauCeti.riemannianVolume 𝓘(ℝ) UnitAddCircle :=
    (TauCeti.WithMetric.measurePreserving_ofWithMetric
      (TauCeti.Manifold.flatAddCircleMetric (1 : ℝ))).map_eq
  exact h1.symm.trans (TauCeti.Manifold.map_ofWithMetric_riemannianVolume_flatAddCircle (1 : ℝ))

/-- The Riemannian volume on `UnitAddTorus (Fin 2) × UnitAddCircle` coincides with `volume`. -/
theorem riemannianVolume_catRotation_eq_volume :
    TauCeti.riemannianVolume ((ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod 𝓘(ℝ))
        (UnitAddTorus (Fin 2) × UnitAddCircle) =
      (volume : Measure (UnitAddTorus (Fin 2) × UnitAddCircle)) := by
  rw [TauCeti.Manifold.riemannianVolume_prod, UnitAddTorus.riemannianVolume_flatMetric_eq_volume,
    riemannianVolume_unitAddCircle_eq_volume, Measure.volume_eq_prod]

/-- The `k`-rotation product diffeomorphism `A × τ_{α₁} × ... × τ_{α_k}` on
`UnitAddTorus (Fin 2) × UnitAddTorus (Fin k)`. -/
def catMultiRotation {k : ℕ} (α : Fin k → ℝ) :
    UnitAddTorus (Fin 2) × UnitAddTorus (Fin k) ≃ₜ
      UnitAddTorus (Fin 2) × UnitAddTorus (Fin k) :=
  (UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL).toHomeomorph.prodCongr
    (Homeomorph.addRight (UnitAddTorus.torusMk α))

/-- Definitional unfolding of `catMultiRotation`. -/
lemma catMultiRotation_def {k : ℕ} (α : Fin k → ℝ) :
    catMultiRotation α =
      (UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL).toHomeomorph.prodCongr
        (Homeomorph.addRight (UnitAddTorus.torusMk α)) :=
  rfl

/-- Pointwise evaluation of `catMultiRotation α`. -/
@[simp, grind =]
theorem catMultiRotation_apply {k : ℕ} (α : Fin k → ℝ)
    (p : UnitAddTorus (Fin 2) × UnitAddTorus (Fin k)) :
    catMultiRotation α p = (Dynamics.arnoldCatMap p.1, p.2 + UnitAddTorus.torusMk α) :=
  rfl

/-- Pointwise evaluation of `(catMultiRotation α).symm`. -/
@[simp, grind =]
theorem catMultiRotation_symm_apply {k : ℕ} (α : Fin k → ℝ)
    (p : UnitAddTorus (Fin 2) × UnitAddTorus (Fin k)) :
    (catMultiRotation α).symm p =
      ((UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL).symm p.1,
        p.2 - UnitAddTorus.torusMk α) := by
  apply (catMultiRotation α).injective
  rw [Homeomorph.apply_symm_apply, catMultiRotation_apply]
  refine Prod.ext ?_ (sub_add_cancel p.2 (UnitAddTorus.torusMk α)).symm
  exact ((UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL).apply_symm_apply p.1).symm

/-- Forward iterates of `catMultiRotation α`. -/
@[simp, grind =]
theorem catMultiRotation_iterate {k : ℕ} (α : Fin k → ℝ) (n : ℕ)
    (p : UnitAddTorus (Fin 2) × UnitAddTorus (Fin k)) :
    (catMultiRotation α)^[n] p =
      ((Dynamics.arnoldCatMap)^[n] p.1, p.2 + (n : ℕ) • UnitAddTorus.torusMk α) := by
  induction n generalizing p with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih, catMultiRotation_apply]
    refine Prod.ext (Function.iterate_succ_apply Dynamics.arnoldCatMap m p.1).symm ?_
    rw [succ_nsmul, add_assoc, add_comm (UnitAddTorus.torusMk α)]

/-- Smoothness (`C^1`) of `catMultiRotation α`. -/
theorem contMDiff_catMultiRotation {k : ℕ} (α : Fin k → ℝ) :
    ContMDiff
      ((ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod
        (ModelWithCorners.pi fun _ : Fin k ↦ 𝓘(ℝ)))
      ((ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod
        (ModelWithCorners.pi fun _ : Fin k ↦ 𝓘(ℝ)))
      1 (catMultiRotation α) := by
  have h_eq : (Dynamics.arnoldCatMap : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)) =
      fun x ↦ UnitAddTorus.catMapGL • x := by
    ext x i
    rw [Dynamics.arnoldCatMap_apply, UnitAddTorus.matrixAutomorphism_apply,
      UnitAddTorus.matrixEndomorphism_apply, AddCircle.generalLinearGroup_smul_apply,
      UnitAddTorus.catMapGL_val]
  have h1 : ContMDiff (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) 1 Dynamics.arnoldCatMap := by
    rw [h_eq]
    exact (AddCircle.instContMDiffConstSMulGeneralLinearGroup
      (p := 1) (n := 1)).contMDiff_const_smul UnitAddTorus.catMapGL
  have h2 : ContMDiff (ModelWithCorners.pi fun _ : Fin k ↦ 𝓘(ℝ))
      (ModelWithCorners.pi fun _ : Fin k ↦ 𝓘(ℝ)) 1
      (fun y : UnitAddTorus (Fin k) ↦ y + UnitAddTorus.torusMk α) :=
    contMDiff_pi_iff.2 fun i ↦ (contMDiff_apply.add contMDiff_const)
  exact ((h1.comp contMDiff_fst).prodMk (h2.comp contMDiff_snd)).congr fun p ↦
    (catMultiRotation_apply α p).symm

/-- Smoothness (`C^1`) of `(catMultiRotation α).symm`. -/
theorem contMDiff_catMultiRotation_symm {k : ℕ} (α : Fin k → ℝ) :
    ContMDiff
      ((ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod
        (ModelWithCorners.pi fun _ : Fin k ↦ 𝓘(ℝ)))
      ((ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod
        (ModelWithCorners.pi fun _ : Fin k ↦ 𝓘(ℝ)))
      1 (catMultiRotation α).symm := by
  have h_eq :
      (fun x : UnitAddTorus (Fin 2) ↦
        (UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL).symm x) =
        fun x ↦ (UnitAddTorus.catMapGL⁻¹ : GL (Fin 2) ℤ) • x := by
    ext x i
    rw [UnitAddTorus.matrixAutomorphism_symm_apply, UnitAddTorus.matrixEndomorphism_apply,
      AddCircle.generalLinearGroup_smul_apply]
  have h1 : ContMDiff (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) 1
      (fun x : UnitAddTorus (Fin 2) ↦
        (UnitAddTorus.matrixAutomorphism UnitAddTorus.catMapGL).symm x) := by
    rw [h_eq]
    exact (AddCircle.instContMDiffConstSMulGeneralLinearGroup
      (p := 1) (n := 1)).contMDiff_const_smul (UnitAddTorus.catMapGL⁻¹ : GL (Fin 2) ℤ)
  have h2 : ContMDiff (ModelWithCorners.pi fun _ : Fin k ↦ 𝓘(ℝ))
      (ModelWithCorners.pi fun _ : Fin k ↦ 𝓘(ℝ)) 1
      (fun y : UnitAddTorus (Fin k) ↦ y - UnitAddTorus.torusMk α) :=
    contMDiff_pi_iff.2 fun i ↦ (contMDiff_apply.sub contMDiff_const)
  exact ((h1.comp contMDiff_fst).prodMk (h2.comp contMDiff_snd)).congr fun p ↦
    (catMultiRotation_symm_apply α p).symm

/-- The Riemannian volume on `UnitAddTorus (Fin 2) × UnitAddTorus (Fin k)` equals `volume`. -/
theorem riemannianVolume_catMultiRotation_eq_volume (k : ℕ) :
    TauCeti.riemannianVolume
        ((ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod
          (ModelWithCorners.pi fun _ : Fin k ↦ 𝓘(ℝ)))
        (UnitAddTorus (Fin 2) × UnitAddTorus (Fin k)) =
      (volume : Measure (UnitAddTorus (Fin 2) × UnitAddTorus (Fin k))) := by
  rw [TauCeti.Manifold.riemannianVolume_prod, UnitAddTorus.riemannianVolume_flatMetric_eq_volume,
    UnitAddTorus.riemannianVolume_flatMetric_eq_volume, Measure.volume_eq_prod]

/-! ### 2. Rational independence modulo `ℤ` -/

/-- A tuple `α : Fin k → ℝ` is rationally independent modulo `ℤ` if whenever integers
`C : Fin k → ℤ` satisfy `∑ j, C j * α j = 0 (mod 1)`, all `C j = 0`. -/
def IsRationallyIndependent {k : ℕ} (α : Fin k → ℝ) : Prop :=
  ∀ C : Fin k → ℤ, ((∑ j : Fin k, (C j : ℝ) * α j : ℝ) : UnitAddCircle) = 0 → C = 0

/-- Definitional unfolding of `IsRationallyIndependent`. -/
lemma isRationallyIndependent_def {k : ℕ} (α : Fin k → ℝ) :
    IsRationallyIndependent α =
      (∀ C : Fin k → ℤ, ((∑ j : Fin k, (C j : ℝ) * α j : ℝ) : UnitAddCircle) = 0 → C = 0) :=
  rfl

/-- Characterization of `IsRationallyIndependent`. -/
@[simp, grind =]
lemma isRationallyIndependent_iff {k : ℕ} {α : Fin k → ℝ} :
    IsRationallyIndependent α ↔
      ∀ C : Fin k → ℤ, ((∑ j : Fin k, (C j : ℝ) * α j : ℝ) : UnitAddCircle) = 0 → C = 0 :=
  Iff.rfl

/-- Rational independence modulo `ℤ` coincides with `UnitAddTorus.IsNonResonantModZ`. -/
theorem isRationallyIndependent_iff_isNonResonantModZ {k : ℕ} {α : Fin k → ℝ} :
    IsRationallyIndependent α ↔ UnitAddTorus.IsNonResonantModZ α := by
  rw [isRationallyIndependent_iff, UnitAddTorus.isNonResonantModZ_iff]
  constructor
  · intro h C hC m hm
    apply hC (h C ?_)
    rw [hm, ← zsmul_one m, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
  · intro h C hC
    by_contra hC0
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp ((QuotientAddGroup.eq_zero_iff _).mp hC)
    rw [zsmul_eq_mul, mul_one] at hm
    exact h C hC0 m hm.symm

/-- Rational independence modulo `ℤ` is equivalent to `ℚ`-linear independence of
`Fin.cons 1 α`. -/
theorem isRationallyIndependent_iff_linearIndependent_cons_one {k : ℕ} {α : Fin k → ℝ} :
    IsRationallyIndependent α ↔ LinearIndependent ℚ (Fin.cons (1 : ℝ) α) :=
  isRationallyIndependent_iff_isNonResonantModZ.trans
    UnitAddTorus.isNonResonantModZ_iff_linearIndependent_cons_one

/-- For a single real number `α`, irrationality is equivalent to `IsRationallyIndependent ![α]`.
-/
theorem irrational_iff_isRationallyIndependent_single {α : ℝ} :
    Irrational α ↔ IsRationallyIndependent (fun _ : Fin 1 ↦ α) := by
  rw [isRationallyIndependent_iff_isNonResonantModZ, UnitAddTorus.isNonResonantModZ_iff]
  constructor
  · intro hα γ hγ m hm
    simp only [Fin.sum_univ_one] at hm
    have hγ0 : γ 0 ≠ 0 := fun h0 ↦ hγ (funext fun i ↦ Fin.eq_zero i ▸ h0)
    exact hα.ne_rational m (γ 0) (eq_div_of_mul_eq (Int.cast_ne_zero.mpr hγ0) (by linarith))
  · intro h
    rw [irrational_iff_ne_rational]
    intro a b hb hab
    have hne : (fun _ : Fin 1 ↦ b) ≠ 0 := fun h0 ↦ hb (congrFun h0 0)
    refine h (fun _ ↦ b) hne a ?_
    simp only [Fin.sum_univ_one]
    have hbR : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
    have h1 : α * (b : ℝ) = a := by
      have : (a : ℝ) / (b : ℝ) = α := by exact_mod_cast hab.symm
      rw [← this]
      field_simp [hbR]
    linarith

private lemma isNonResonantModZ_unit_of_irrational {α : ℝ} (hα : Irrational α) :
    UnitAddTorus.IsNonResonantModZ (fun _ : Unit ↦ α) := by
  intro γ hγ m hm
  simp only [Fintype.sum_unique] at hm
  have hγ0 : γ () ≠ 0 := fun h0 ↦ hγ (funext fun u ↦ by cases u; exact h0)
  exact hα.ne_rational m (γ ()) (eq_div_of_mul_eq (Int.cast_ne_zero.mpr hγ0) (by linarith))

/-! ### 3. Explicit Fourier-coefficient invariance proof of ergodicity -/

private abbrev piHaarMeasure (d : Type*) [Fintype d] : Measure (UnitAddTorus d) :=
  Measure.pi fun _ : d ↦ AddCircle.haarAddCircle

private lemma piHaarMeasure_eq_volume (d : Type*) [Fintype d] :
    piHaarMeasure d = (volume : Measure (UnitAddTorus d)) :=
  TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle.symm

private def torusSumEquiv (d : Type*) :
    UnitAddTorus (Fin 2 ⊕ d) ≃ᵐ UnitAddTorus (Fin 2) × UnitAddTorus d :=
  MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ d ↦ UnitAddCircle)

private lemma measurePreserving_torusSumEquiv (d : Type*) [Fintype d] :
    MeasurePreserving (torusSumEquiv d)
      (volume : Measure (UnitAddTorus (Fin 2 ⊕ d)))
      (volume : Measure (UnitAddTorus (Fin 2) × UnitAddTorus d)) := by
  rw [Measure.volume_eq_prod]
  exact volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin 2 ⊕ d ↦ UnitAddCircle)

private def catProdTorMap {d : Type*} (α : d → ℝ)
    (x : UnitAddTorus (Fin 2 ⊕ d)) : UnitAddTorus (Fin 2 ⊕ d) :=
  (torusSumEquiv d).symm
    (Dynamics.arnoldCatMap ((torusSumEquiv d x).1),
      (torusSumEquiv d x).2 + UnitAddTorus.torusMk α)

private lemma measurePreserving_catProdTorMap {d : Type*} [Fintype d] (α : d → ℝ) :
    MeasurePreserving (catProdTorMap α)
      (volume : Measure (UnitAddTorus (Fin 2 ⊕ d)))
      (volume : Measure (UnitAddTorus (Fin 2 ⊕ d))) := by
  have he := measurePreserving_torusSumEquiv d
  have h1 : MeasurePreserving Dynamics.arnoldCatMap
      (volume : Measure (UnitAddTorus (Fin 2))) (volume : Measure (UnitAddTorus (Fin 2))) :=
    UnitAddTorus.measurePreserving_matrixAutomorphism UnitAddTorus.catMapGL
  have h2 : MeasurePreserving (· + UnitAddTorus.torusMk α)
      (volume : Measure (UnitAddTorus d)) (volume : Measure (UnitAddTorus d)) :=
    measurePreserving_add_right volume (UnitAddTorus.torusMk α)
  have hprod : MeasurePreserving
      (Prod.map Dynamics.arnoldCatMap (· + UnitAddTorus.torusMk α))
      (volume : Measure (UnitAddTorus (Fin 2) × UnitAddTorus d))
      (volume : Measure (UnitAddTorus (Fin 2) × UnitAddTorus d)) := by
    rw [Measure.volume_eq_prod]
    exact h1.prod h2
  exact (he.symm.comp hprod).comp he

private lemma measurePreserving_catProdTorMap_piHaar {d : Type*} [Fintype d] (α : d → ℝ) :
    MeasurePreserving (catProdTorMap α)
      (piHaarMeasure (Fin 2 ⊕ d)) (piHaarMeasure (Fin 2 ⊕ d)) := by
  rw [piHaarMeasure_eq_volume]
  exact measurePreserving_catProdTorMap α

private lemma mFourier_sumElim {d : Type*} [Fintype d]
    (p : Fin 2 → ℤ) (q : d → ℤ) (x : UnitAddTorus (Fin 2 ⊕ d)) :
    mFourier (Sum.elim p q) x =
      mFourier p (torusSumEquiv d x).1 * mFourier q (torusSumEquiv d x).2 := by
  simp only [mFourier, ContinuousMap.coe_mk, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl

private lemma mFourier_catProdTorMap {d : Type*} [Fintype d] (α : d → ℝ)
    (p : Fin 2 → ℤ) (q : d → ℤ) (x : UnitAddTorus (Fin 2 ⊕ d)) :
    mFourier (Sum.elim p q) (catProdTorMap α x) =
      mFourier q (UnitAddTorus.torusMk α) *
        mFourier (Sum.elim (TauCeti.catMapᵀ *ᵥ p) q) x := by
  have h1 : (torusSumEquiv d (catProdTorMap α x)).1 =
      Dynamics.arnoldCatMap (torusSumEquiv d x).1 := by
    simp [catProdTorMap]
  have h2 : (torusSumEquiv d (catProdTorMap α x)).2 =
      (torusSumEquiv d x).2 + UnitAddTorus.torusMk α := by
    simp [catProdTorMap]
  rw [mFourier_sumElim, h1, h2, Dynamics.arnoldCatMap_apply, UnitAddTorus.matrixAutomorphism_apply,
    UnitAddTorus.catMapGL_val, UnitAddTorus.mFourier_matrixEndomorphism,
    UnitAddTorus.mFourier_apply_add, mFourier_sumElim]
  ring

private lemma mFourierCoeff_catProdTorMap_of_ae_invariant {d : Type*} [Fintype d] (α : d → ℝ)
    (φ : Lp ℂ 2 (piHaarMeasure (Fin 2 ⊕ d)))
    (hinv : (fun x ↦ φ (catProdTorMap α x)) =ᵐ[piHaarMeasure (Fin 2 ⊕ d)] φ)
    (p : Fin 2 → ℤ) (q : d → ℤ) :
    mFourier q (UnitAddTorus.torusMk α) * UnitAddTorus.mFourierCoeff φ (Sum.elim p q) =
      UnitAddTorus.mFourierCoeff φ (Sum.elim (TauCeti.catMapᵀ *ᵥ p) q) := by
  have hmp := measurePreserving_catProdTorMap_piHaar α
  have hint_eq : ∀ u : Fin 2 ⊕ d → ℤ,
      UnitAddTorus.mFourierCoeff φ u = ∫ x, mFourier (-u) x * φ x ∂(piHaarMeasure (Fin 2 ⊕ d)) := by
    intro u
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    simp_rw [smul_eq_mul]
    exact congrArg (fun m ↦ ∫ x, mFourier (-u) x * φ x ∂m)
      (piHaarMeasure_eq_volume (Fin 2 ⊕ d)).symm
  have hmap_int :
      ∫ y, mFourier (-Sum.elim p q) y * φ y ∂(piHaarMeasure (Fin 2 ⊕ d)) =
        ∫ x, mFourier (-Sum.elim p q) (catProdTorMap α x) * φ (catProdTorMap α x)
          ∂(piHaarMeasure (Fin 2 ⊕ d)) := by
    have hg : AEStronglyMeasurable
        (fun y : UnitAddTorus (Fin 2 ⊕ d) ↦ mFourier (-Sum.elim p q) y * φ y)
        (Measure.map (catProdTorMap α) (piHaarMeasure (Fin 2 ⊕ d))) := by
      rw [hmp.map_eq]
      exact (mFourier _).continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable φ)
    have h1 := integral_map hmp.measurable.aemeasurable hg
    rw [hmp.map_eq] at h1
    exact h1
  have hshift :
      UnitAddTorus.mFourierCoeff φ (Sum.elim p q) =
        mFourier (-q) (UnitAddTorus.torusMk α) *
          UnitAddTorus.mFourierCoeff φ (Sum.elim (TauCeti.catMapᵀ *ᵥ p) q) := by
    rw [hint_eq (Sum.elim p q), hmap_int]
    have hae :
        (fun x ↦ mFourier (-Sum.elim p q) (catProdTorMap α x) * φ (catProdTorMap α x))
          =ᵐ[piHaarMeasure (Fin 2 ⊕ d)]
          fun x ↦ mFourier (-q) (UnitAddTorus.torusMk α) *
            (mFourier (-Sum.elim (TauCeti.catMapᵀ *ᵥ p) q) x * φ x) := by
      filter_upwards [hinv] with x hx
      have hneg1 : -Sum.elim p q = Sum.elim (-p) (-q) := by
        ext i; cases i <;> rfl
      have hneg2 : -Sum.elim (TauCeti.catMapᵀ *ᵥ p) q =
          Sum.elim (TauCeti.catMapᵀ *ᵥ (-p)) (-q) := by
        ext i; cases i <;> simp [Matrix.mulVec_neg]
      rw [hneg1, mFourier_catProdTorMap, ← hneg2, hx]
      ring
    rw [integral_congr_ae hae, integral_const_mul, ← hint_eq]
  have hmul := congrArg (mFourier q (UnitAddTorus.torusMk α) * ·) hshift
  have hcancel : mFourier q (UnitAddTorus.torusMk α) * mFourier (-q) (UnitAddTorus.torusMk α) =
      1 := by
    rw [← mFourier_add, add_neg_cancel, mFourier_zero, ContinuousMap.one_apply]
  rw [← mul_assoc, hcancel, one_mul] at hmul
  exact hmul

/-- **Fourier-coefficient invariance identity (`e^{2πiαk} a_{m,n,k} = a_{2m+n, m+n, k}`).**
For any `f = A × τ_α`-invariant `L²` function on `UnitAddTorus (Fin 2) × UnitAddCircle`, its
`(m, n, k)`-th Fourier coefficient satisfies `exp (2πiαk) * a_{m,n,k} = a_{2m+n, m+n, k}`. -/
theorem fourierCoeff_catRotation_invariant (α : ℝ)
    (φ : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin 2) × UnitAddCircle)))
    (hinv : (fun p ↦ φ (catRotation α p)) =ᵐ[volume] φ)
    (m n k : ℤ) :
    let a : ℤ → ℤ → ℤ → ℂ := fun m' n' k' ↦
      ∫ p : UnitAddTorus (Fin 2) × UnitAddCircle,
        UnitAddTorus.mFourier ![-m', -n'] p.1 * fourier (-k') p.2 * φ p
    Complex.exp (2 * Real.pi * Complex.I * α * k) * a m n k = a (2 * m + n) (m + n) k := by
  intro a
  have hmp : MeasurePreserving (catRotation α)
      (volume : Measure (UnitAddTorus (Fin 2) × UnitAddCircle))
      (volume : Measure (UnitAddTorus (Fin 2) × UnitAddCircle)) := by
    rw [Measure.volume_eq_prod]
    exact (UnitAddTorus.measurePreserving_matrixAutomorphism UnitAddTorus.catMapGL).prod
      (measurePreserving_add_right volume (α : UnitAddCircle))
  have hmat : TauCeti.catMapᵀ *ᵥ ![-m, -n] = ![-(2 * m + n), -(m + n)] := by
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, TauCeti.catMap_def] <;> ring
  have hg : AEStronglyMeasurable
      (fun q : UnitAddTorus (Fin 2) × UnitAddCircle ↦
        UnitAddTorus.mFourier ![-m, -n] q.1 * fourier (-k) q.2 * φ q)
      (Measure.map (catRotation α) volume) := by
    rw [hmp.map_eq]
    exact (((UnitAddTorus.mFourier ![-m, -n]).continuous.comp continuous_fst).mul
      ((fourier (-k)).continuous.comp continuous_snd)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable φ)
  have hmap_int : a m n k =
      ∫ q : UnitAddTorus (Fin 2) × UnitAddCircle,
        UnitAddTorus.mFourier ![-m, -n] (catRotation α q).1 *
          fourier (-k) (catRotation α q).2 * φ (catRotation α q) := by
    dsimp [a]
    have h1 := integral_map hmp.measurable.aemeasurable hg
    rw [hmp.map_eq] at h1
    exact h1
  have hae :
      (fun q : UnitAddTorus (Fin 2) × UnitAddCircle ↦
        UnitAddTorus.mFourier ![-m, -n] (catRotation α q).1 *
          fourier (-k) (catRotation α q).2 * φ (catRotation α q)) =ᵐ[volume]
        fun q ↦ fourier (-k) (α : UnitAddCircle) *
          (UnitAddTorus.mFourier ![-(2 * m + n), -(m + n)] q.1 * fourier (-k) q.2 * φ q) := by
    filter_upwards [hinv] with q hq
    rw [hq, catRotation_apply, Dynamics.arnoldCatMap_apply, UnitAddTorus.matrixAutomorphism_apply,
      UnitAddTorus.catMapGL_val, UnitAddTorus.mFourier_matrixEndomorphism, hmat,
      TauCeti.fourier_apply_add]
    ring
  have hshift : a m n k = fourier (-k) (α : UnitAddCircle) * a (2 * m + n) (m + n) k := by
    rw [hmap_int, integral_congr_ae hae, integral_const_mul]
  have hmul := congrArg (fourier k (α : UnitAddCircle) * ·) hshift
  have hcancel : fourier k (α : UnitAddCircle) * fourier (-k) (α : UnitAddCircle) = 1 := by
    rw [← fourier_add, add_neg_cancel, fourier_zero]
  have hexp : fourier k (α : UnitAddCircle) = Complex.exp (2 * Real.pi * Complex.I * α * k) := by
    rw [fourier_coe_apply]
    congr 1
    push_cast
    ring
  rw [← mul_assoc, hcancel, one_mul, hexp] at hmul
  exact hmul

private lemma catMapGL_transpose_inv_pow_mul (r : ℕ) :
    (UnitAddTorus.catMapGL⁻¹ : GL (Fin 2) ℤ).valᵀ ^ r * TauCeti.catMapᵀ ^ r = 1 := by
  have h1 : (UnitAddTorus.catMapGL⁻¹ : GL (Fin 2) ℤ).valᵀ * TauCeti.catMapᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← UnitAddTorus.catMapGL_val, Units.mul_inv, Matrix.transpose_one]
  induction r with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ', Matrix.mul_assoc, ← Matrix.mul_assoc _ TauCeti.catMapᵀ, h1,
      Matrix.one_mul, ih]

private lemma catMap_no_periodic_shift {p : Fin 2 → ℤ}
    (hno : ∀ m : ℕ, 0 < m → (TauCeti.catMapᵀ ^ m) *ᵥ p ≠ p)
    {r₁ r₂ : ℕ} (hlt : r₁ < r₂)
    (hp_eq : (TauCeti.catMapᵀ ^ r₁) *ᵥ p = (TauCeti.catMapᵀ ^ r₂) *ᵥ p) : False := by
  let m := r₂ - r₁
  have hm : 0 < m := Nat.sub_pos_of_lt hlt
  have hsum : r₁ + m = r₂ := Nat.add_sub_cancel' hlt.le
  have hmul : (TauCeti.catMapᵀ ^ r₁) *ᵥ ((TauCeti.catMapᵀ ^ m) *ᵥ p) =
      (TauCeti.catMapᵀ ^ r₁) *ᵥ p := by
    rw [Matrix.mulVec_mulVec, ← pow_add, hsum, hp_eq]
  have hfix : (TauCeti.catMapᵀ ^ m) *ᵥ p = p := calc
    (TauCeti.catMapᵀ ^ m) *ᵥ p
        = 1 *ᵥ ((TauCeti.catMapᵀ ^ m) *ᵥ p) := (Matrix.one_mulVec _).symm
    _ = (((UnitAddTorus.catMapGL⁻¹ : GL (Fin 2) ℤ).valᵀ ^ r₁) * TauCeti.catMapᵀ ^ r₁) *ᵥ
          ((TauCeti.catMapᵀ ^ m) *ᵥ p) := by rw [catMapGL_transpose_inv_pow_mul r₁]
    _ = ((UnitAddTorus.catMapGL⁻¹ : GL (Fin 2) ℤ).valᵀ ^ r₁) *ᵥ
          ((TauCeti.catMapᵀ ^ r₁) *ᵥ ((TauCeti.catMapᵀ ^ m) *ᵥ p)) := by
        rw [← Matrix.mulVec_mulVec]
    _ = ((UnitAddTorus.catMapGL⁻¹ : GL (Fin 2) ℤ).valᵀ ^ r₁) *ᵥ
          ((TauCeti.catMapᵀ ^ r₁) *ᵥ p) := by rw [hmul]
    _ = (((UnitAddTorus.catMapGL⁻¹ : GL (Fin 2) ℤ).valᵀ ^ r₁) * TauCeti.catMapᵀ ^ r₁) *ᵥ
          p := by rw [Matrix.mulVec_mulVec]
    _ = p := by rw [catMapGL_transpose_inv_pow_mul r₁, Matrix.one_mulVec]
  exact hno m hm hfix

private lemma mFourierCoeff_eq_zero_of_ae_invariant {d : Type*} [Fintype d] {α : d → ℝ}
    (hα : UnitAddTorus.IsNonResonantModZ α)
    (φ : Lp ℂ 2 (piHaarMeasure (Fin 2 ⊕ d)))
    (hinv : (fun x ↦ φ (catProdTorMap α x)) =ᵐ[piHaarMeasure (Fin 2 ⊕ d)] φ)
    {v : Fin 2 ⊕ d → ℤ} (hv : v ≠ 0) :
    UnitAddTorus.mFourierCoeff φ v = 0 := by
  let p : Fin 2 → ℤ := v ∘ Sum.inl
  let q : d → ℤ := v ∘ Sum.inr
  have hv_eq : v = Sum.elim p q := by ext i; cases i <;> rfl
  rw [hv_eq]
  by_cases hp : p = 0
  · have hq : q ≠ 0 := fun h0 ↦ hv (by rw [hv_eq, hp, h0]; ext i; cases i <;> rfl)
    have hrec := mFourierCoeff_catProdTorMap_of_ae_invariant α φ hinv 0 q
    rw [Matrix.mulVec_zero] at hrec
    have hne : mFourier q (UnitAddTorus.torusMk α) ≠ 1 :=
      UnitAddTorus.isNonResonantModZ_iff_mFourier_torusMk_ne_one.mp hα q hq
    have hmul : (mFourier q (UnitAddTorus.torusMk α) - 1) *
        UnitAddTorus.mFourierCoeff φ (Sum.elim 0 q) = 0 := by
      rw [sub_mul, one_mul, hrec, sub_self]
    rw [hp]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
  · have hno : ∀ m : ℕ, 0 < m → (TauCeti.catMapᵀ ^ m) *ᵥ p ≠ p := by
      have h0 := (UnitAddTorus.ergodic_matrixAutomorphism_iff_no_periodic_dual
        UnitAddTorus.catMapGL).mp UnitAddTorus.ergodic_catMap p hp
      simpa only [UnitAddTorus.catMapGL_val] using h0
    let orb : ℕ → Fin 2 ⊕ d → ℤ := fun r ↦ Sum.elim ((TauCeti.catMapᵀ ^ r) *ᵥ p) q
    have hinj : Function.Injective orb := by
      intro r₁ r₂ heq
      have hp_eq : (TauCeti.catMapᵀ ^ r₁) *ᵥ p = (TauCeti.catMapᵀ ^ r₂) *ᵥ p := by
        ext i
        exact congrFun heq (Sum.inl i)
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact catMap_no_periodic_shift hno hlt hp_eq
      · exact catMap_no_periodic_shift hno hgt hp_eq.symm
    have hnorm_const : ∀ r : ℕ,
        ‖UnitAddTorus.mFourierCoeff φ (orb r)‖ =
          ‖UnitAddTorus.mFourierCoeff φ (Sum.elim p q)‖ := by
      intro r
      induction r with
      | zero => simp [orb]
      | succ k ih =>
        have hstep : orb (k + 1) =
            Sum.elim (TauCeti.catMapᵀ *ᵥ ((TauCeti.catMapᵀ ^ k) *ᵥ p)) q := by
          dsimp [orb]
          rw [pow_succ', Matrix.mulVec_mulVec]
        rw [hstep, ← mFourierCoeff_catProdTorMap_of_ae_invariant α φ hinv, norm_mul,
          UnitAddTorus.norm_mFourier_apply, one_mul]
        exact ih
    have hsumm : Summable (fun u : Fin 2 ⊕ d → ℤ ↦ ‖UnitAddTorus.mFourierCoeff φ u‖ ^ 2) :=
      (UnitAddTorus.hasSum_sq_mFourierCoeff φ).summable
    have htend : Tendsto (fun r : ℕ ↦ ‖UnitAddTorus.mFourierCoeff φ (orb r)‖ ^ 2) atTop (𝓝 0) :=
      (hsumm.comp_injective hinj).tendsto_atTop_zero
    have hconst : Tendsto (fun _ : ℕ ↦ ‖UnitAddTorus.mFourierCoeff φ (Sum.elim p q)‖ ^ 2)
        atTop (𝓝 (‖UnitAddTorus.mFourierCoeff φ (Sum.elim p q)‖ ^ 2)) :=
      tendsto_const_nhds
    have htend' : Tendsto (fun _ : ℕ ↦ ‖UnitAddTorus.mFourierCoeff φ (Sum.elim p q)‖ ^ 2)
        atTop (𝓝 0) :=
      htend.congr (fun r ↦ by rw [hnorm_const r])
    have hsq0 : ‖UnitAddTorus.mFourierCoeff φ (Sum.elim p q)‖ ^ 2 = 0 :=
      tendsto_nhds_unique hconst htend'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

private lemma ergodic_catProdTorMap_piHaar {d : Type*} [Fintype d] {α : d → ℝ}
    (hα : UnitAddTorus.IsNonResonantModZ α) :
    Ergodic (catProdTorMap α) (piHaarMeasure (Fin 2 ⊕ d)) := by
  have hmp := measurePreserving_catProdTorMap_piHaar α
  refine Ergodic.of_preimage_eq hmp fun s hs hpre ↦ ?_
  let μ₀ := piHaarMeasure (Fin 2 ⊕ d)
  let φ : Lp ℂ 2 μ₀ := indicatorConstLp 2 hs (measure_ne_top μ₀ s) (1 : ℂ)
  have hφ_coe : (φ : UnitAddTorus (Fin 2 ⊕ d) → ℂ) =ᵐ[μ₀] s.indicator (fun _ ↦ (1 : ℂ)) :=
    indicatorConstLp_coeFn
  have hinv : (fun x ↦ φ (catProdTorMap α x)) =ᵐ[μ₀] φ := by
    have h1 : (fun x ↦ φ (catProdTorMap α x)) =ᵐ[μ₀]
        fun x ↦ s.indicator (fun _ ↦ (1 : ℂ)) (catProdTorMap α x) :=
      hmp.quasiMeasurePreserving.ae_eq_comp hφ_coe
    have h2 : (fun x ↦ s.indicator (fun _ ↦ (1 : ℂ)) (catProdTorMap α x)) =ᵐ[μ₀]
        s.indicator (fun _ ↦ (1 : ℂ)) := by
      refine Eventually.of_forall fun x ↦ ?_
      by_cases hx : x ∈ s
      · have hfx : catProdTorMap α x ∈ s := by rwa [← Set.mem_preimage, hpre]
        simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hfx]
      · have hfx : catProdTorMap α x ∉ s := by rwa [← Set.mem_preimage, hpre]
        simp only [Set.indicator_of_notMem hx, Set.indicator_of_notMem hfx]
    exact h1.trans (h2.trans hφ_coe.symm)
  let c : ℂ := UnitAddTorus.mFourierCoeff φ 0
  have hdiff : φ - c • UnitAddTorus.mFourierLp 2 0 = 0 := by
    apply UnitAddTorus.mFourierBasis.repr.injective
    ext v
    rw [map_sub, map_smul, map_zero]
    change (UnitAddTorus.mFourierBasis.repr φ) v -
        c * (UnitAddTorus.mFourierBasis.repr (UnitAddTorus.mFourierLp 2 0)) v = 0
    rw [UnitAddTorus.mFourierBasis_repr, UnitAddTorus.mFourierBasis_repr,
      UnitAddTorus.mFourierCoeff_toLp]
    have hcoeff0 :
        UnitAddTorus.mFourierCoeff (UnitAddTorus.mFourier (d := Fin 2 ⊕ d) 0) v =
          if v = 0 then (1 : ℂ) else 0 := by
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
      have h1 : (fun z : UnitAddTorus (Fin 2 ⊕ d) ↦
          UnitAddTorus.mFourier (-v) z • UnitAddTorus.mFourier (d := Fin 2 ⊕ d) 0 z) =
          UnitAddTorus.mFourier (-v) := by
        ext z
        rw [UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, smul_eq_mul, mul_one]
      rw [h1, TauCeti.UnitAddTorus.integral_mFourier]
      simp only [neg_eq_zero]
    rw [hcoeff0]
    by_cases hv : v = 0
    · subst hv; simp [c]
    · rw [mFourierCoeff_eq_zero_of_ae_invariant hα φ hinv hv, ite_eq_right fun h ↦ absurd h hv,
        mul_zero, sub_zero]
  have hφ_eq : φ = c • UnitAddTorus.mFourierLp 2 0 := sub_eq_zero.mp hdiff
  have hae_const : (φ : UnitAddTorus (Fin 2 ⊕ d) → ℂ) =ᵐ[μ₀] fun _ ↦ c := by
    have hcoe0 : (UnitAddTorus.mFourierLp (d := Fin 2 ⊕ d) 2 0 :
        UnitAddTorus (Fin 2 ⊕ d) → ℂ) =ᵐ[μ₀] UnitAddTorus.mFourier 0 :=
      UnitAddTorus.coeFn_mFourierLp 2 0
    have hsm : ((c • UnitAddTorus.mFourierLp (d := Fin 2 ⊕ d) 2 0 :
        Lp ℂ 2 μ₀) : UnitAddTorus (Fin 2 ⊕ d) → ℂ) =ᵐ[μ₀]
        c • (UnitAddTorus.mFourierLp (d := Fin 2 ⊕ d) 2 0 :
          UnitAddTorus (Fin 2 ⊕ d) → ℂ) :=
      Lp.coeFn_smul c (UnitAddTorus.mFourierLp (d := Fin 2 ⊕ d) 2 0)
    have h0 : ((c • UnitAddTorus.mFourierLp (d := Fin 2 ⊕ d) 2 0 :
        Lp ℂ 2 μ₀) : UnitAddTorus (Fin 2 ⊕ d) → ℂ) =ᵐ[μ₀] fun _ ↦ c * (1 : ℂ) :=
      hsm.trans (hcoe0.mono fun x hx ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, hx, UnitAddTorus.mFourier_zero,
          ContinuousMap.one_apply])
    have hc_eq : (φ : UnitAddTorus (Fin 2 ⊕ d) → ℂ) =ᵐ[μ₀]
        ((c • UnitAddTorus.mFourierLp (d := Fin 2 ⊕ d) 2 0 :
          Lp ℂ 2 μ₀) : UnitAddTorus (Fin 2 ⊕ d) → ℂ) := by
      rw [hφ_eq]
    simpa only [mul_one] using hc_eq.trans h0
  have hind_const : (fun x ↦ s.indicator (fun _ ↦ (1 : ℂ)) x) =ᵐ[μ₀] fun _ ↦ c :=
    hφ_coe.symm.trans hae_const
  rw [Filter.eventuallyEmptyOrUniv_iff']
  by_cases hc : c = 0
  · rw [hc] at hind_const
    left
    filter_upwards [hind_const] with x hx
    simp only [Set.mem_empty_iff_false]
    refine ⟨fun hxs ↦ ?_, False.elim⟩
    simp only [Set.indicator_of_mem hxs] at hx
    exact one_ne_zero hx
  · have h_ind_idem : ∀ x, s.indicator (fun _ ↦ (1 : ℂ)) x *
        (1 - s.indicator (fun _ ↦ (1 : ℂ)) x) = 0 := fun x ↦ by
      by_cases hx : x ∈ s <;> simp [hx]
    have hc1 : c * (1 - c) = 0 := by
      have h_zero : (fun _ : UnitAddTorus (Fin 2 ⊕ d) ↦ c * (1 - c)) =ᵐ[μ₀] 0 := by
        filter_upwards [hind_const] with x hx
        simpa [hx] using h_ind_idem x
      have huniv : μ₀ Set.univ = 1 := by
        dsimp [μ₀, piHaarMeasure]
        rw [Measure.pi_univ]
        simp
      by_contra hne
      have hsub : (Set.univ : Set (UnitAddTorus (Fin 2 ⊕ d))) ⊆ {x | c * (1 - c) ≠ 0} :=
        fun _ _ ↦ hne
      have h0 : μ₀ Set.univ = 0 := measure_mono_null hsub (ae_iff.mp h_zero)
      rw [huniv] at h0
      exact one_ne_zero h0
    have hc_one : c = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hc1).resolve_left hc) |>.symm
    rw [hc_one] at hind_const
    right
    filter_upwards [hind_const] with x hx
    simp only [Set.mem_univ]
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    by_contra hxs
    simp only [Set.indicator_of_notMem hxs] at hx
    exact zero_ne_one hx

private lemma ergodic_catProdTorMap {d : Type*} [Fintype d] {α : d → ℝ}
    (hα : UnitAddTorus.IsNonResonantModZ α) :
    Ergodic (catProdTorMap α) (volume : Measure (UnitAddTorus (Fin 2 ⊕ d))) := by
  rw [← piHaarMeasure_eq_volume]
  exact ergodic_catProdTorMap_piHaar hα

/-- **Ergodicity of `catMultiRotation α`.** When `α : Fin k → ℝ` is rationally independent modulo
`ℤ`, `catMultiRotation α` is ergodic for `volume` on `UnitAddTorus (Fin 2) × UnitAddTorus (Fin k)`.
-/
theorem ergodic_catMultiRotation {k : ℕ} {α : Fin k → ℝ} (hα : IsRationallyIndependent α) :
    Ergodic (catMultiRotation α)
      (volume : Measure (UnitAddTorus (Fin 2) × UnitAddTorus (Fin k))) := by
  have hnon : UnitAddTorus.IsNonResonantModZ α :=
    isRationallyIndependent_iff_isNonResonantModZ.mp hα
  have herg := ergodic_catProdTorMap hnon
  have hconj := (measurePreserving_torusSumEquiv (Fin k)).ergodic_conjugate_iff.mpr herg
  have hfn : ((torusSumEquiv (Fin k) : UnitAddTorus (Fin 2 ⊕ Fin k) → _) ∘
      catProdTorMap α ∘ (torusSumEquiv (Fin k)).symm) = catMultiRotation α := by
    funext p
    simp only [Function.comp_apply, catProdTorMap, MeasurableEquiv.apply_symm_apply,
      catMultiRotation_apply]
  rwa [hfn] at hconj

/-- **Ergodicity of `catRotation α` (Lemma 1).** For irrational `α`, `catRotation α = A × τ_α`
is ergodic with respect to `volume` on `UnitAddTorus (Fin 2) × UnitAddCircle`. -/
theorem ergodic_catRotation {α : ℝ} (hα : Irrational α) :
    Ergodic (catRotation α) (volume : Measure (UnitAddTorus (Fin 2) × UnitAddCircle)) := by
  have herg := ergodic_catProdTorMap (isNonResonantModZ_unit_of_irrational hα)
  let eUnit : UnitAddTorus (Fin 2 ⊕ Unit) ≃ᵐ UnitAddTorus (Fin 2) × UnitAddCircle :=
    (torusSumEquiv Unit).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
        (MeasurableEquiv.funUnique Unit UnitAddCircle))
  have hmp : MeasurePreserving eUnit
      (volume : Measure (UnitAddTorus (Fin 2 ⊕ Unit)))
      (volume : Measure (UnitAddTorus (Fin 2) × UnitAddCircle)) := by
    rw [Measure.volume_eq_prod]
    exact ((MeasurePreserving.id _).prod
      (volume_preserving_funUnique Unit UnitAddCircle)).comp (measurePreserving_torusSumEquiv Unit)
  have hconj := hmp.ergodic_conjugate_iff.mpr herg
  have hfn : ((eUnit : UnitAddTorus (Fin 2 ⊕ Unit) → _) ∘
      catProdTorMap (fun _ : Unit ↦ α) ∘ eUnit.symm) = catRotation α := by
    funext p
    simp only [Function.comp_apply, eUnit, catProdTorMap, MeasurableEquiv.trans_apply,
      MeasurableEquiv.trans_symm, MeasurableEquiv.apply_symm_apply, catRotation_apply]
    refine Prod.ext rfl ?_
    change (fun _ : Unit ↦ p.2) () + UnitAddTorus.torusMk (fun _ : Unit ↦ α) () =
      p.2 + (α : UnitAddCircle)
    simp only [UnitAddTorus.torusMk_apply]
  rwa [hfn] at hconj

/-! ### 4. Unique physical measure and topological transitivity (Lemma 1 & Corollary) -/

private lemma nontrivial_catRotation_space : Nontrivial (UnitAddTorus (Fin 2) × UnitAddCircle) := by
  refine ⟨⟨(0, 0), (0, ((1 / 2 : ℝ) : UnitAddCircle)), fun h ↦ ?_⟩⟩
  have h2 : (0 : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) := congrArg Prod.snd h
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp ((QuotientAddGroup.eq_zero_iff _).mp h2.symm)
  rw [zsmul_eq_mul, mul_one] at hk
  have hk2 : (2 * k : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * (k : ℝ) = 1)
  omega

private lemma nontrivial_catMultiRotation_space (k : ℕ) :
    Nontrivial (UnitAddTorus (Fin 2) × UnitAddTorus (Fin k)) := by
  refine ⟨⟨(0, 0), (fun _ ↦ ((1 / 2 : ℝ) : UnitAddCircle), 0), fun h ↦ ?_⟩⟩
  have h1 : (0 : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) := congrFun (congrArg Prod.fst h) 0
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp ((QuotientAddGroup.eq_zero_iff _).mp h1.symm)
  rw [zsmul_eq_mul, mul_one] at hm
  have hm2 : (2 * m : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * (m : ℝ) = 1)
  omega

/-- **Unique physical measure for `catRotation α`.** For irrational `α`, `catRotation α` admits
Riemannian volume on `UnitAddTorus (Fin 2) × UnitAddCircle` as its unique physical measure, and
its ergodic basin has full Riemannian volume. -/
theorem unique_isPhysicalMeasure_catRotation {α : ℝ} (hα : Irrational α) :
    let I := (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod 𝓘(ℝ)
    let vol := TauCeti.riemannianVolume I (UnitAddTorus (Fin 2) × UnitAddCircle)
    (∃! ν, IsPhysicalMeasure I (catRotation α) ν) ∧
      physicalMeasures I (catRotation α) = {vol} ∧
      vol (ergodicBasin (catRotation α) vol)ᶜ = 0 := by
  intro I vol
  have hvol_eq : vol = (volume : Measure (UnitAddTorus (Fin 2) × UnitAddCircle)) :=
    riemannianVolume_catRotation_eq_volume
  have _ : IsProbabilityMeasure vol := by
    rw [hvol_eq, Measure.volume_eq_prod]
    infer_instance
  have herg : Ergodic (catRotation α) vol := by
    rw [hvol_eq]
    exact ergodic_catRotation hα
  exact unique_isPhysicalMeasure_of_ergodic_riemannianVolume I (catRotation α).continuous herg

/-- **Topological transitivity of `catRotation α`.** -/
theorem isTopologicallyTransitive_catRotation {α : ℝ} (hα : Irrational α) :
    Dynamics.IsTopologicallyTransitive (catRotation α) := by
  have hprob : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin 2) × UnitAddCircle)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  exact isTopologicallyTransitive_of_ergodic (catRotation α).continuous (ergodic_catRotation hα)

/-- **Positive-time topological transitivity of `catRotation α`.** For any nonempty open sets
`U, V` in `UnitAddTorus (Fin 2) × UnitAddCircle`, there exists `N ≥ 1` such that
`((catRotation α)^[N] '' U ∩ V).Nonempty`. -/
theorem isTopologicallyTransitive_pos_catRotation {α : ℝ} (hα : Irrational α)
    {U V : Set (UnitAddTorus (Fin 2) × UnitAddCircle)}
    (hU : IsOpen U) (hUne : U.Nonempty) (hV : IsOpen V) (hVne : V.Nonempty) :
    ∃ N : ℕ, 1 ≤ N ∧ ((catRotation α)^[N] '' U ∩ V).Nonempty := by
  let I := (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod 𝓘(ℝ)
  let vol := TauCeti.riemannianVolume I (UnitAddTorus (Fin 2) × UnitAddCircle)
  have _ : NullSingletonClass vol := nullSingletonClass_riemannianVolume I
  have _ : Measure.IsOpenPosMeasure vol := by
    rw [show vol = volume from riemannianVolume_catRotation_eq_volume]
    infer_instance
  exact (isTopologicallyTransitive_iff_exists_pos (f := catRotation α) (μ := vol)).mp
    (isTopologicallyTransitive_catRotation hα) U V hU hUne hV hVne

/-- **Unique physical measure for `catMultiRotation α`.** When `α : Fin k → ℝ` is rationally
independent modulo `ℤ`, `catMultiRotation α` admits Riemannian volume as its unique physical
measure with full-volume ergodic basin. -/
theorem unique_isPhysicalMeasure_catMultiRotation {k : ℕ} {α : Fin k → ℝ}
    (hα : IsRationallyIndependent α) :
    let I := (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod
      (ModelWithCorners.pi fun _ : Fin k ↦ 𝓘(ℝ))
    let vol := TauCeti.riemannianVolume I (UnitAddTorus (Fin 2) × UnitAddTorus (Fin k))
    (∃! ν, IsPhysicalMeasure I (catMultiRotation α) ν) ∧
      physicalMeasures I (catMultiRotation α) = {vol} ∧
      vol (ergodicBasin (catMultiRotation α) vol)ᶜ = 0 := by
  intro I vol
  have hvol_eq : vol = (volume : Measure (UnitAddTorus (Fin 2) × UnitAddTorus (Fin k))) :=
    riemannianVolume_catMultiRotation_eq_volume k
  have _ : IsProbabilityMeasure vol := by
    rw [hvol_eq, Measure.volume_eq_prod]
    infer_instance
  have herg : Ergodic (catMultiRotation α) vol := by
    rw [hvol_eq]
    exact ergodic_catMultiRotation hα
  exact unique_isPhysicalMeasure_of_ergodic_riemannianVolume I
    (catMultiRotation α).continuous herg

/-- **Topological transitivity of `catMultiRotation α`.** -/
theorem isTopologicallyTransitive_catMultiRotation {k : ℕ} {α : Fin k → ℝ}
    (hα : IsRationallyIndependent α) :
    Dynamics.IsTopologicallyTransitive (catMultiRotation α) := by
  have hprob :
      IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin 2) × UnitAddTorus (Fin k))) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  exact isTopologicallyTransitive_of_ergodic (catMultiRotation α).continuous
    (ergodic_catMultiRotation hα)

/-- **Positive-time topological transitivity of `catMultiRotation α`.** -/
theorem isTopologicallyTransitive_pos_catMultiRotation {k : ℕ} {α : Fin k → ℝ}
    (hα : IsRationallyIndependent α)
    {U V : Set (UnitAddTorus (Fin 2) × UnitAddTorus (Fin k))}
    (hU : IsOpen U) (hUne : U.Nonempty) (hV : IsOpen V) (hVne : V.Nonempty) :
    ∃ N : ℕ, 1 ≤ N ∧ ((catMultiRotation α)^[N] '' U ∩ V).Nonempty := by
  let I := (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod
    (ModelWithCorners.pi fun _ : Fin k ↦ 𝓘(ℝ))
  let vol := TauCeti.riemannianVolume I (UnitAddTorus (Fin 2) × UnitAddTorus (Fin k))
  have _ : NullSingletonClass vol := nullSingletonClass_riemannianVolume I
  have _ : Measure.IsOpenPosMeasure vol := by
    rw [show vol = volume from riemannianVolume_catMultiRotation_eq_volume k]
    infer_instance
  exact (isTopologicallyTransitive_iff_exists_pos (f := catMultiRotation α) (μ := vol)).mp
    (isTopologicallyTransitive_catMultiRotation hα) U V hU hUne hV hVne

/-! ### 5. Anosov structure of Arnold's cat map and partial hyperbolicity of `catRotation` -/

private def catPhi : ℝ := (1 + Real.sqrt 5) / 2
private def catLam : ℝ := (3 - Real.sqrt 5) / 2
private def catDenom : ℝ := 1 + catPhi ^ 2
private def catVecS : Fin 2 → ℝ := ![1, -catPhi]
private def catVecU : Fin 2 → ℝ := ![catPhi, 1]

private lemma catLam_mem_Ioo : 0 < catLam ∧ catLam < 1 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  dsimp [catLam]
  constructor <;> nlinarith

private lemma catPhi_sq : catPhi ^ 2 = catPhi + 1 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  dsimp [catPhi]
  nlinarith

private lemma catLam_eq : catLam = 2 - catPhi := by
  dsimp [catLam, catPhi]
  ring

private lemma catDenom_pos : 0 < catDenom := by
  dsimp [catDenom]
  positivity

private def catProj : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ ((v 0 - catPhi * v 1) / catDenom) • catVecS
      map_add' := fun v w ↦ by ext i; dsimp [catVecS]; ring
      map_smul' := fun c v ↦ by ext i; dsimp [catVecS]; ring }

private lemma catProj_apply (v : Fin 2 → ℝ) :
    catProj v = ((v 0 - catPhi * v 1) / catDenom) • catVecS :=
  rfl

private lemma catProj_comp_self : catProj.comp catProj = catProj := by
  ext v i
  change catProj (catProj v) i = catProj v i
  rw [catProj_apply, catProj_apply]
  dsimp [catVecS]
  fin_cases i <;> (dsimp; field_simp [catDenom_pos.ne']; dsimp [catDenom]; ring)

private def catMatR : Matrix (Fin 2) (Fin 2) ℝ :=
  TauCeti.catMap.map ((↑) : ℤ → ℝ)

private def catInvMatR : Matrix (Fin 2) (Fin 2) ℝ :=
  (UnitAddTorus.catMapGL⁻¹ : GL (Fin 2) ℤ).val.map ((↑) : ℤ → ℝ)

private lemma catMatR_mulVec_catVecS : catMatR *ᵥ catVecS = catLam • catVecS := by
  have h00 : catMatR 0 0 = 2 := by rw [catMatR, Matrix.map_apply, TauCeti.catMap_def]; norm_num
  have h01 : catMatR 0 1 = 1 := by rw [catMatR, Matrix.map_apply, TauCeti.catMap_def]; norm_num
  have h10 : catMatR 1 0 = 1 := by rw [catMatR, Matrix.map_apply, TauCeti.catMap_def]; norm_num
  have h11 : catMatR 1 1 = 1 := by rw [catMatR, Matrix.map_apply, TauCeti.catMap_def]; norm_num
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Pi.smul_apply, smul_eq_mul, catLam_eq, catVecS]
    rw [h00, h01]
    norm_num
    ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Pi.smul_apply, smul_eq_mul, catLam_eq, catVecS]
    rw [h10, h11]
    norm_num
    ring_nf
    rw [catPhi_sq]
    ring

private lemma catInvMatR_mulVec_catVecU : catInvMatR *ᵥ catVecU = catLam • catVecU := by
  have h00 : catInvMatR 0 0 = 1 := by
    rw [catInvMatR, Matrix.map_apply, UnitAddTorus.catMapGL_def]; simp
  have h01 : catInvMatR 0 1 = -1 := by
    rw [catInvMatR, Matrix.map_apply, UnitAddTorus.catMapGL_def]; simp
  have h10 : catInvMatR 1 0 = -1 := by
    rw [catInvMatR, Matrix.map_apply, UnitAddTorus.catMapGL_def]; simp
  have h11 : catInvMatR 1 1 = 2 := by
    rw [catInvMatR, Matrix.map_apply, UnitAddTorus.catMapGL_def]; simp
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Pi.smul_apply, smul_eq_mul, catLam_eq, catVecU]
    rw [h00, h01]
    norm_num
    ring_nf
    rw [catPhi_sq]
    ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Pi.smul_apply, smul_eq_mul, catLam_eq, catVecU]
    rw [h10, h11]
    norm_num
    ring

private lemma sub_catProj_eq (v : Fin 2 → ℝ) :
    v - catProj v = ((catPhi * v 0 + v 1) / catDenom) • catVecU := by
  ext i
  change v i - catProj v i = _
  rw [catProj_apply]
  dsimp [catVecS, catVecU]
  fin_cases i <;> (dsimp; field_simp [catDenom_pos.ne']; dsimp [catDenom]; ring)

private lemma catProj_mulVec_catMatR (v : Fin 2 → ℝ) :
    catProj (catMatR *ᵥ v) = catLam • catProj v := by
  have h00 : catMatR 0 0 = 2 := by rw [catMatR, Matrix.map_apply, TauCeti.catMap_def]; norm_num
  have h01 : catMatR 0 1 = 1 := by rw [catMatR, Matrix.map_apply, TauCeti.catMap_def]; norm_num
  have h10 : catMatR 1 0 = 1 := by rw [catMatR, Matrix.map_apply, TauCeti.catMap_def]; norm_num
  have h11 : catMatR 1 1 = 1 := by rw [catMatR, Matrix.map_apply, TauCeti.catMap_def]; norm_num
  ext i
  have hnum : (catMatR *ᵥ v) 0 - catPhi * (catMatR *ᵥ v) 1 = catLam * (v 0 - catPhi * v 1) := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, h00, h01, h10, h11,
      catLam_eq]
    ring_nf
    rw [catPhi_sq]
    ring
  rw [catProj_apply, catProj_apply, hnum]
  dsimp [catVecS]
  fin_cases i <;> (dsimp; ring)

private lemma matR_pow_mulVec_of_mulVec {A : Matrix (Fin 2) (Fin 2) ℝ} {μ : ℝ} {u : Fin 2 → ℝ}
    (hu : A *ᵥ u = μ • u) (n : ℕ) : (A ^ n) *ᵥ u = (μ ^ n) • u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hu, smul_smul, ← pow_succ]

private lemma gl_pow_map (g : GL (Fin 2) ℤ) (n : ℕ) :
    ((g ^ n : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ).map ((↑) : ℤ → ℝ) =
      (((g : Matrix (Fin 2) (Fin 2) ℤ).map ((↑) : ℤ → ℝ)) ^ n) := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, Units.val_mul, show ∀ A B : Matrix (Fin 2) (Fin 2) ℤ,
      (A * B).map ((↑) : ℤ → ℝ) = A.map ((↑) : ℤ → ℝ) * B.map ((↑) : ℤ → ℝ) from
      fun A B ↦ by ext i j; simp [Matrix.mul_apply, Int.cast_mul], ih, ← pow_succ]

private def catProjBundle (x : UnitAddTorus (Fin 2)) :
    TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) x →L[ℝ]
      TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) x :=
  catProj

private abbrev catTsVec (y : UnitAddTorus (Fin 2)) (w : Fin 2 → ℝ) :
    TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) y :=
  w

private lemma trivializationAt_torus_apply (x₀ x : UnitAddTorus (Fin 2))
    (hx : x ∈ (chartAt (ModelPi fun _ : Fin 2 ↦ ℝ) x₀).source)
    (v : TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) x) :
    (trivializationAt (Fin 2 → ℝ)
      (fun z : UnitAddTorus (Fin 2) ↦
        TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) z) x₀).continuousLinearMapAt
      ℝ x v = (v : Fin 2 → ℝ) := by
  let I₂ := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)
  rw [TangentBundle.continuousLinearMapAt_trivializationAt (I := I₂) (x₀ := x₀) (x := x) hx]
  have hmf_eq : mfderiv I₂ 𝓘(ℝ, Fin 2 → ℝ) (extChartAt I₂ x₀) x =
      ContinuousLinearMap.id ℝ (Fin 2 → ℝ) := by
    ext v'; funext i
    have hmd : MDifferentiableAt I₂ 𝓘(ℝ, Fin 2 → ℝ) (extChartAt I₂ x₀) x :=
      ((contMDiffOn_extChartAt (I := I₂) (x := x₀)).mdifferentiableOn one_ne_zero x
        hx).mdifferentiableAt ((chartAt (ModelPi fun _ : Fin 2 ↦ ℝ) x₀).open_source.mem_nhds hx)
    have hproj := (ContinuousLinearMap.proj (R := ℝ) i).hasMFDerivAt.comp x hmd.hasMFDerivAt
    have hcomp_i : ((mfderiv I₂ 𝓘(ℝ, Fin 2 → ℝ) (extChartAt I₂ x₀) x) v') i =
        mfderiv I₂ 𝓘(ℝ) (fun z : UnitAddTorus (Fin 2) ↦ extChartAt 𝓘(ℝ) (x₀ i) (z i)) x v' :=
      (congrArg (· v') hproj.mfderiv).symm
    rw [hcomp_i]
    have hxi : x i ∈ (chartAt ℝ (x₀ i)).source := hx i (Set.mem_univ i)
    have hchart : mfderiv 𝓘(ℝ) 𝓘(ℝ) (chartAt ℝ (x₀ i)) (x i) = ContinuousLinearMap.id ℝ ℝ :=
      AddCircle.mfderiv_of_coe_apply
        (fun _ hy ↦ AddCircle.coe_apply_of_mem_atlas (chart_mem_atlas ℝ (x₀ i)) hy) hxi
    have h1 : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (chartAt ℝ (x₀ i)) (x i)
        (ContinuousLinearMap.id ℝ ℝ) := by
      rw [← hchart]
      exact (((contMDiffOn_extChartAt (I := 𝓘(ℝ)) (x := x₀ i)).mdifferentiableOn one_ne_zero
        (x i) hxi).mdifferentiableAt
        ((chartAt ℝ (x₀ i)).open_source.mem_nhds hxi)).hasMFDerivAt
    have h2 : HasMFDerivAt I₂ 𝓘(ℝ) (fun z : UnitAddTorus (Fin 2) ↦ z i) x
        (ContinuousLinearMap.proj (R := ℝ) i) :=
      TauCeti.hasMFDerivAt_apply (M := fun _ : Fin 2 ↦ AddCircle (1 : ℝ))
        (I := fun _ : Fin 2 ↦ 𝓘(ℝ)) i x
    change mfderiv I₂ 𝓘(ℝ) (chartAt ℝ (x₀ i) ∘ fun z : UnitAddTorus (Fin 2) ↦ z i) x v' =
      (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) v' i
    rw [((h1.comp x h2).congr_mfderiv (ContinuousLinearMap.id_comp _)).mfderiv]
    rfl
  rw [hmf_eq]
  rfl

private lemma continuous_catProjBundle :
    Continuous (fun x : UnitAddTorus (Fin 2) ↦
      TotalSpace.mk' ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) x (catProjBundle x)) := by
  let I₂ := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [continuousAt_hom_bundle]
  refine ⟨continuousAt_id, (continuousAt_const (y := catProj)).congr ?_⟩
  filter_upwards [(chartAt (ModelPi fun _ : Fin 2 ↦ ℝ) x₀).open_source.mem_nhds
    (mem_chart_source (ModelPi fun _ : Fin 2 ↦ ℝ) x₀)] with x hx
  have hbase : x ∈ (trivializationAt (Fin 2 → ℝ) (TangentSpace I₂) x₀).baseSet := hx
  ext v i
  rw [ContinuousLinearMap.inCoordinates_eq hbase hbase]
  let J := (trivializationAt (Fin 2 → ℝ) (TangentSpace I₂) x₀).continuousLinearEquivAt ℝ x hbase
  have hJ_apply : ∀ w : TangentSpace I₂ x, J w = (w : Fin 2 → ℝ) := fun w ↦
    (congrFun (Trivialization.coe_continuousLinearEquivAt_eq
      (trivializationAt (Fin 2 → ℝ) (TangentSpace I₂) x₀) hbase) w).trans
      (trivializationAt_torus_apply x₀ x hx w)
  have hJ_symm : ∀ w : Fin 2 → ℝ, J.symm w = catTsVec x w := fun w ↦ by
    apply J.injective
    rw [J.apply_symm_apply, hJ_apply]
  change catProj v i = (J (catProjBundle x (J.symm v))) i
  rw [hJ_symm, show catProjBundle x (catTsVec x v) = catTsVec x (catProj v) from rfl, hJ_apply]

private lemma norm_flatTorus_smul {x y : UnitAddTorus (Fin 2)} {a : ℝ} (ha : 0 ≤ a)
    (w : Fin 2 → ℝ) : ‖catTsVec y (a • w)‖ = a * ‖catTsVec x w‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg ha (norm_nonneg _)),
    UnitAddTorus.norm_sq_flatTorus, mul_pow, UnitAddTorus.norm_sq_flatTorus, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by dsimp [catTsVec]; ring

private lemma cat_gl_pow_norm_le (g : GL (Fin 2) ℤ) (x : UnitAddTorus (Fin 2)) (n : ℕ)
    (u : Fin 2 → ℝ)
    (hu : ((g : Matrix (Fin 2) (Fin 2) ℤ).map ((↑) : ℤ → ℝ)) *ᵥ u = catLam • u) :
    ‖mfderiv (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
        (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
        ((fun y : UnitAddTorus (Fin 2) ↦ g • y)^[n]) x u‖ ≤
      1 * catLam ^ n * ‖catTsVec x u‖ := by
  have hiter : ((fun y : UnitAddTorus (Fin 2) ↦ g • y)^[n]) =
      fun y : UnitAddTorus (Fin 2) ↦ (g ^ n) • y := by
    funext y
    induction n generalizing y with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ih, ← mul_smul, pow_succ']
  have hmf : mfderiv (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      ((fun y : UnitAddTorus (Fin 2) ↦ g • y)^[n]) x u =
      catTsVec (((fun y : UnitAddTorus (Fin 2) ↦ g • y)^[n]) x) (catLam ^ n • u) := by
    rw [hiter, AddCircle.mfderiv_generalLinearGroup_smul_apply 1 (g ^ n) x u,
      gl_pow_map g n, matR_pow_mulVec_of_mulVec hu n]
  rw [hmf, norm_flatTorus_smul (x := x) (pow_nonneg catLam_mem_Ioo.1.le n) u, one_mul]

private def catHomeo : UnitAddTorus (Fin 2) ≃ₜ UnitAddTorus (Fin 2) where
  toFun z := UnitAddTorus.catMapGL • z
  invFun z := (UnitAddTorus.catMapGL⁻¹ : GL (Fin 2) ℤ) • z
  left_inv z := by dsimp; rw [← mul_smul, inv_mul_cancel, one_smul]
  right_inv z := by dsimp; rw [← mul_smul, mul_inv_cancel, one_smul]
  continuous_toFun :=
    (AddCircle.instContMDiffConstSMulGeneralLinearGroup (p := 1) (n := 1)).contMDiff_const_smul
      UnitAddTorus.catMapGL |>.continuous
  continuous_invFun :=
    (AddCircle.instContMDiffConstSMulGeneralLinearGroup (p := 1) (n := 1)).contMDiff_const_smul
      (UnitAddTorus.catMapGL⁻¹ : GL (Fin 2) ℤ) |>.continuous

private lemma catHomeo_eq_arnoldCatMap : (catHomeo : UnitAddTorus (Fin 2) → _) =
    Dynamics.arnoldCatMap := by
  ext x i
  change (UnitAddTorus.catMapGL • x) i = (Dynamics.arnoldCatMap x) i
  rw [Dynamics.arnoldCatMap_apply, UnitAddTorus.matrixAutomorphism_apply,
    UnitAddTorus.matrixEndomorphism_apply, AddCircle.generalLinearGroup_smul_apply,
    UnitAddTorus.catMapGL_val]

private lemma catHomeo_inv (x : UnitAddTorus (Fin 2)) :
    (mfderiv (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
        (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) catHomeo x).comp (catProjBundle x) =
      (catProjBundle (catHomeo x)).comp
        (mfderiv (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
          (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) catHomeo x) := by
  let I₂ := ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)
  ext v
  let v' : Fin 2 → ℝ := v
  change mfderiv I₂ I₂ (fun y ↦ UnitAddTorus.catMapGL • y) x (catProj v') =
    catProj (mfderiv I₂ I₂ (fun y ↦ UnitAddTorus.catMapGL • y) x v')
  rw [AddCircle.mfderiv_generalLinearGroup_smul_apply 1 UnitAddTorus.catMapGL x (catProj v'),
    AddCircle.mfderiv_generalLinearGroup_smul_apply 1 UnitAddTorus.catMapGL x v',
    UnitAddTorus.catMapGL_val]
  change catMatR *ᵥ catProj v' = catProj (catMatR *ᵥ v')
  rw [catProj_apply v', Matrix.mulVec_smul, catMatR_mulVec_catVecS, smul_comm]
  exact (catProj_mulVec_catMatR v').symm

private lemma catHomeo_fwd (x : UnitAddTorus (Fin 2)) (n : ℕ)
    (v : TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) x) :
    ‖mfderiv (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
        (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) (catHomeo^[n]) x (catProjBundle x v)‖ ≤
      1 * catLam ^ n * ‖catProjBundle x v‖ := by
  let v₀ : Fin 2 → ℝ := v
  change ‖mfderiv (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      ((fun y : UnitAddTorus (Fin 2) ↦ UnitAddTorus.catMapGL • y)^[n]) x (catProj v₀)‖ ≤
    1 * catLam ^ n * ‖catTsVec x (catProj v₀)‖
  exact cat_gl_pow_norm_le UnitAddTorus.catMapGL x n (catProj v₀) (by
    rw [UnitAddTorus.catMapGL_val]
    change catMatR *ᵥ catProj v₀ = catLam • catProj v₀
    rw [catProj_apply v₀, Matrix.mulVec_smul, catMatR_mulVec_catVecS, smul_comm])

private lemma catHomeo_bwd (x : UnitAddTorus (Fin 2)) (n : ℕ)
    (v : TangentSpace (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) x) :
    ‖mfderiv (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
        (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) (catHomeo.symm^[n]) x
        (v - catProjBundle x v)‖ ≤
      1 * catLam ^ n * ‖v - catProjBundle x v‖ := by
  let v₀ : Fin 2 → ℝ := v
  change ‖mfderiv (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ))
      ((fun y : UnitAddTorus (Fin 2) ↦ (UnitAddTorus.catMapGL⁻¹ : GL (Fin 2) ℤ) • y)^[n]) x
      (v₀ - catProj v₀)‖ ≤
    1 * catLam ^ n * ‖catTsVec x (v₀ - catProj v₀)‖
  exact cat_gl_pow_norm_le UnitAddTorus.catMapGL⁻¹ x n (v₀ - catProj v₀) (by
    change catInvMatR *ᵥ (v₀ - catProj v₀) = catLam • (v₀ - catProj v₀)
    rw [sub_catProj_eq v₀, Matrix.mulVec_smul, catInvMatR_mulVec_catVecU, smul_comm])

private lemma isAnosovDiffeoWith_catHomeo :
    Dynamics.IsAnosovDiffeoWith (ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)) catHomeo 1 catLam :=
  ⟨le_rfl, catLam_mem_Ioo.1, catLam_mem_Ioo.2,
    (AddCircle.instContMDiffConstSMulGeneralLinearGroup (p := 1) (n := 1)).contMDiff_const_smul
      UnitAddTorus.catMapGL,
    (AddCircle.instContMDiffConstSMulGeneralLinearGroup (p := 1) (n := 1)).contMDiff_const_smul
      UnitAddTorus.catMapGL⁻¹,
    catProjBundle, fun _ ↦ catProj_comp_self, catHomeo_inv, continuous_catProjBundle,
    catHomeo_fwd, catHomeo_bwd⟩

private lemma catHomeo_ker_ne_bot (x : UnitAddTorus (Fin 2)) :
    LinearMap.ker (catProjBundle x).toLinearMap ≠ ⊥ :=
  (Submodule.ne_bot_iff _).mpr ⟨catTsVec x catVecU, by
    rw [LinearMap.mem_ker]
    change catProj catVecU = 0
    ext i
    rw [catProj_apply]
    dsimp [catVecU]
    fin_cases i <;> (dsimp; ring),
    fun h0 ↦ one_ne_zero (congrFun h0 1)⟩

private lemma norm_tangentSpace_unitAddCircle (θ : UnitAddCircle) (v : TangentSpace 𝓘(ℝ) θ) :
    ‖v‖ = |tangentSpaceCastModel 𝓘(ℝ) θ v| := by
  have hsq : ‖v‖ ^ 2 = |tangentSpaceCastModel 𝓘(ℝ) θ v| ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    change (TauCeti.Manifold.flatAddCircleMetric 1).inner θ v v =
      |tangentSpaceCastModel 𝓘(ℝ) θ v| ^ 2
    rw [TauCeti.Manifold.flatAddCircleMetric_inner, sq_abs, sq]
  nlinarith [norm_nonneg v, abs_nonneg (tangentSpaceCastModel 𝓘(ℝ) θ v)]

private lemma norm_mfderiv_addRight_unitAddCircle_iterate (a : UnitAddCircle) (n : ℕ)
    (y : UnitAddCircle) (v : TangentSpace 𝓘(ℝ) y) :
    ‖mfderiv 𝓘(ℝ) 𝓘(ℝ) ((Homeomorph.addRight a)^[n]) y v‖ = ‖v‖ := by
  have hiter : ((Homeomorph.addRight a : UnitAddCircle → UnitAddCircle)^[n]) =
      (· + n • a) := by
    funext z
    induction n generalizing z with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      change (z + k • a) + a = z + (k + 1) • a
      rw [succ_nsmul, add_assoc]
  rw [hiter]
  have hmf : mfderiv 𝓘(ℝ) 𝓘(ℝ) (· + n • a) y v =
      (tangentSpaceCastModel 𝓘(ℝ) (y + n • a)).symm (tangentSpaceCastModel 𝓘(ℝ) y v) :=
    AddCircle.mfderiv_add_right (1 : ℝ) (n • a) y ▸ rfl
  rw [hmf, norm_tangentSpace_unitAddCircle, norm_tangentSpace_unitAddCircle,
    ContinuousLinearEquiv.apply_symm_apply]

private lemma norm_mfderiv_addRight_unitAddTorus_iterate {k : ℕ} (a : UnitAddTorus (Fin k))
    (n : ℕ) (y : UnitAddTorus (Fin k))
    (v : TangentSpace (ModelWithCorners.pi fun _ : Fin k ↦ 𝓘(ℝ)) y) :
    ‖mfderiv (ModelWithCorners.pi fun _ : Fin k ↦ 𝓘(ℝ))
        (ModelWithCorners.pi fun _ : Fin k ↦ 𝓘(ℝ)) ((Homeomorph.addRight a)^[n]) y v‖ =
      ‖v‖ := by
  let Ik := ModelWithCorners.pi fun _ : Fin k ↦ 𝓘(ℝ)
  have hiter : ((Homeomorph.addRight a : UnitAddTorus (Fin k) → UnitAddTorus (Fin k))^[n]) =
      (· + n • a) := by
    funext z
    induction n generalizing z with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih]
      change (z + m • a) + a = z + (m + 1) • a
      rw [succ_nsmul, add_assoc]
  have hpi : HasMFDerivAt Ik Ik (· + n • a) y
      (ContinuousLinearMap.pi fun j : Fin k ↦
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) j) := by
    refine TauCeti.hasMFDerivAt_pi (M := fun _ : Fin k ↦ AddCircle (1 : ℝ))
      (I := fun _ : Fin k ↦ 𝓘(ℝ)) (f := fun z ↦ z + n • a)
      (f' := fun j ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) j) fun j ↦ ?_
    have hproj := TauCeti.hasMFDerivAt_apply (M := fun _ : Fin k ↦ AddCircle (1 : ℝ))
      (I := fun _ : Fin k ↦ 𝓘(ℝ)) j y
    have hrot : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (· + (n • a) j) (y j) (ContinuousLinearMap.id ℝ ℝ) := by
      rw [← AddCircle.mfderiv_add_right (1 : ℝ) ((n • a) j) (y j)]
      exact ((contMDiff_id.add contMDiff_const).mdifferentiableAt one_ne_zero).hasMFDerivAt
    exact (hrot.comp y hproj).congr_mfderiv (ContinuousLinearMap.id_comp _)
  rw [hiter, hpi.mfderiv, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    UnitAddTorus.norm_sq_flatTorus, UnitAddTorus.norm_sq_flatTorus]
  rfl

/-- **Partial hyperbolicity of `catRotation α`.** For every `α : ℝ`, `catRotation α` is partially
hyperbolic on `UnitAddTorus (Fin 2) × UnitAddCircle` with constant `1` and rate `(3 - √5) / 2`.
-/
theorem isPartiallyHyperbolicWith_catRotation (α : ℝ) :
    Dynamics.IsPartiallyHyperbolicWith
      ((ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod 𝓘(ℝ))
      (catRotation α) 1 ((3 - Real.sqrt 5) / 2) := by
  have h2symm : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 (Homeomorph.addRight (α : UnitAddCircle)).symm :=
    (contMDiff_id.sub contMDiff_const :
      ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 (fun y : UnitAddCircle ↦ y - (α : UnitAddCircle))).congr fun y ↦ by
      apply (Homeomorph.addRight (α : UnitAddCircle)).injective
      rw [Homeomorph.apply_symm_apply]
      change y = (y - (α : UnitAddCircle)) + (α : UnitAddCircle)
      exact (sub_add_cancel y (α : UnitAddCircle)).symm
  have hph :=
    isAnosovDiffeoWith_catHomeo.prodCongr_isPartiallyHyperbolicWith
      (fun _ ↦ catProj_comp_self) catHomeo_inv catHomeo_fwd catHomeo_bwd
      catHomeo_ker_ne_bot
      (f₂ := Homeomorph.addRight (α : UnitAddCircle))
      (contMDiff_id.add contMDiff_const) h2symm
      (C₂ := 1) (mu := 1) le_rfl catLam_mem_Ioo.2.le le_rfl (by simpa using catLam_mem_Ioo.2)
      (fun y n v₂ ↦ by
        rw [norm_mfderiv_addRight_unitAddCircle_iterate, one_pow, mul_one, one_mul])
      (Or.inl inferInstance)
  have h_eq : catHomeo.prodCongr (Homeomorph.addRight (α : UnitAddCircle)) = catRotation α :=
    Homeomorph.ext fun p ↦ Prod.ext (congrFun catHomeo_eq_arnoldCatMap p.1) rfl
  rw [h_eq] at hph
  simpa only [catLam, max_self, one_mul, mul_one] using hph

/-- **Partial hyperbolicity of `catMultiRotation α`.** For every `k : ℕ` and `α : Fin k → ℝ`,
`catMultiRotation α` is partially hyperbolic on `UnitAddTorus (Fin 2) × UnitAddTorus (Fin k)`
with constant `1` and rate `(3 - √5) / 2`. -/
theorem isPartiallyHyperbolicWith_catMultiRotation {k : ℕ} (α : Fin k → ℝ) :
    Dynamics.IsPartiallyHyperbolicWith
      ((ModelWithCorners.pi fun _ : Fin 2 ↦ 𝓘(ℝ)).prod
        (ModelWithCorners.pi fun _ : Fin k ↦ 𝓘(ℝ)))
      (catMultiRotation α) 1 ((3 - Real.sqrt 5) / 2) := by
  have h2cont : ContMDiff (ModelWithCorners.pi fun _ : Fin k ↦ 𝓘(ℝ))
      (ModelWithCorners.pi fun _ : Fin k ↦ 𝓘(ℝ)) 1
      (Homeomorph.addRight (UnitAddTorus.torusMk α)) :=
    contMDiff_pi_iff.2 fun i ↦ (contMDiff_apply.add contMDiff_const)
  have h2symm : ContMDiff (ModelWithCorners.pi fun _ : Fin k ↦ 𝓘(ℝ))
      (ModelWithCorners.pi fun _ : Fin k ↦ 𝓘(ℝ)) 1
      (Homeomorph.addRight (UnitAddTorus.torusMk α)).symm :=
    (contMDiff_pi_iff.2 fun i ↦ (contMDiff_apply.sub contMDiff_const)).congr fun y ↦ by
      apply (Homeomorph.addRight (UnitAddTorus.torusMk α)).injective
      rw [Homeomorph.apply_symm_apply]
      change y = (y - UnitAddTorus.torusMk α) + UnitAddTorus.torusMk α
      exact (sub_add_cancel y (UnitAddTorus.torusMk α)).symm
  have hph :=
    isAnosovDiffeoWith_catHomeo.prodCongr_isPartiallyHyperbolicWith
      (fun _ ↦ catProj_comp_self) catHomeo_inv catHomeo_fwd catHomeo_bwd
      catHomeo_ker_ne_bot
      (f₂ := Homeomorph.addRight (UnitAddTorus.torusMk α))
      h2cont h2symm (C₂ := 1) (mu := 1) le_rfl catLam_mem_Ioo.2.le le_rfl
      (by simpa using catLam_mem_Ioo.2)
      (fun y n v₂ ↦ by
        rw [norm_mfderiv_addRight_unitAddTorus_iterate, one_pow, mul_one, one_mul])
      (Or.inr fun x ↦ (Submodule.ne_bot_iff _).mpr ⟨catTsVec x catVecS, by
        refine ⟨catTsVec x catVecS, ?_⟩
        change catProj catVecS = catVecS
        ext i
        rw [catProj_apply]
        dsimp [catVecS]
        fin_cases i <;> (dsimp; field_simp [catDenom_pos.ne']; dsimp [catDenom]; ring),
        fun h0 ↦ one_ne_zero (congrFun h0 0)⟩)
  have h_eq : catHomeo.prodCongr (Homeomorph.addRight (UnitAddTorus.torusMk α)) =
      catMultiRotation α :=
    Homeomorph.ext fun p ↦ Prod.ext (congrFun catHomeo_eq_arnoldCatMap p.1) rfl
  rw [h_eq] at hph
  simpa only [catLam, max_self, one_mul, mul_one] using hph

end Papers.arxiv_2310_19363

end

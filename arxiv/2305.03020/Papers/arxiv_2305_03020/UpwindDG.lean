module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastian Zapf, Johannes Haubner, Lukas
   Baumgärtner, Stephan Schmidt, "Medical Image Registration Using Optimal Control of a Linear
   Hyperbolic Transport Equation with a DG Discretization", arXiv:2305.03020,
   https://arxiv.org/abs/2305.03020, DOI: https://doi.org/10.1137/23m1570727. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.BrokenPolynomials
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.AEDisjoint
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.RingTheory.MvPolynomial.Basic

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Upwind Discontinuous Galerkin Scheme and Smoothed Upwind Flux

Formalizes Section 3.2 of Zapf, Haubner, Baumgärtner, and Schmidt (`arXiv:2305.03020`):

1. **DG operators and broken polynomial spaces**: `dgAverage`, `dgJump`, `dgJump_mul`,
   `dgMassMatrix_blockDiagonal`, `brokenPolySpace` (`\eqref{discrete_space_Vh}`, via
   `MvPolynomial.restrictTotalDegree`), `mem_brokenPolySpace_mvPolynomial`, `brokenPolyAESpace`
   (`brokenPolySpace_le_brokenPolyAESpace`, `memLp_of_mem_brokenPolyAESpace`), `L^2(Ω)` embeddings
   `brokenPolyToLp` and `brokenPolyAEToLp`, the 1D witness `brokenPolySpace_witness_unitInterval`
   bridged to `NumericalAnalysis.DiscontinuousGalerkin.IsBrokenPoly`
   (`evalBrokenPoly_mem_brokenPolySpace`, `brokenPolySpace_witness_unitInterval_isBrokenPoly`), and
   `gradient_eq_mvPolynomial_of_eqOn_open`.
2. **Spatial divergence, upwind flux, and semi-discrete form**: `spatialDiv` (`spatialDiv_add`,
   `spatialDiv_smul`, `spatialDiv_witness_divFree`, `spatialDiv_witness_identity`,
   `spatialDiv_eq_deriv_one`), `upwindFlux` (`upwindFlux_eq_max_min`, `upwindFlux_eq_max_neg`,
   `upwindFlux_consistent`, `upwindFlux_skew`, `upwindFlux_eq_centered_add_jump`),
   `upwindDGSemidiscreteForm` (`\eqref{eq::final_weak_form}`),
   `upwindDGSemidiscreteForm_eq_centered_add_jump`, and `upwindDGSemidiscreteForm_witness` (with
   `ψ, φ ∈ brokenPolySpace 1 0 Ω cellSet`).
3. **Smoothed upwind flux (`\eqref{eq::smoothed-flux}`)**: `not_differentiableAt_upwindFlux`,
   `scaledSigmoid`, `scaledSigmoid_eq`, `scaledSigmoid_add_neg`, `smoothedMax`,
   `smoothedUpwindFlux`, `smoothedUpwindFlux_consistent`, `contDiff_smoothedUpwindFlux`,
   `abs_smoothedMax_sub_max_le_uniform`, `abs_smoothedUpwindFlux_sub_upwindFlux_le_uniform`, and
   `tendsto_smoothedUpwindFlux`.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2305_03020

open Filter MeasureTheory Set
open scoped Polynomial RealInnerProductSpace
section JumpsAndAverages

/-- Interior facet average `{{v}} = (v₁ + v₂) / 2` across neighboring cells `E₁, E₂`. -/
@[expose] def dgAverage {α : Type*} [Add α] [SMul ℝ α] (v₁ v₂ : α) : α :=
  ((1 : ℝ) / 2) • (v₁ + v₂)

/-- Interior facet jump `[[v]] = v₁ - v₂` across neighboring cells `E₁, E₂`. -/
@[expose] def dgJump {α : Type*} [Sub α] (v₁ v₂ : α) : α := v₁ - v₂

theorem dgAverage_def {α : Type*} [Add α] [SMul ℝ α] (v₁ v₂ : α) :
    dgAverage v₁ v₂ = ((1 : ℝ) / 2) • (v₁ + v₂) := rfl

theorem dgJump_def {α : Type*} [Sub α] (v₁ v₂ : α) : dgJump v₁ v₂ = v₁ - v₂ := rfl

@[simp, grind =]
theorem dgAverage_self {α : Type*} [AddCommGroup α] [Module ℝ α] (v : α) :
    dgAverage v v = v := by simp only [dgAverage_def, ← two_smul ℝ v, smul_smul]; norm_num

@[simp, grind =]
theorem dgJump_self {α : Type*} [AddGroup α] (v : α) : dgJump v v = 0 := sub_self v

theorem dgAverage_comm {α : Type*} [AddCommSemigroup α] [SMul ℝ α] (v₁ v₂ : α) :
    dgAverage v₁ v₂ = dgAverage v₂ v₁ := by simp [dgAverage_def, add_comm]

theorem dgJump_swap {α : Type*} [AddGroup α] (v₁ v₂ : α) :
    dgJump v₂ v₁ = -dgJump v₁ v₂ := (neg_sub v₁ v₂).symm

/-- Algebraic product identity `[[ψ φ]] = {{ψ}} [[φ]] + [[ψ]] {{φ}}`. -/
theorem dgJump_mul (ψ₁ ψ₂ φ₁ φ₂ : ℝ) :
    dgJump (ψ₁ * φ₁) (ψ₂ * φ₂) =
      dgAverage ψ₁ ψ₂ * dgJump φ₁ φ₂ + dgJump ψ₁ ψ₂ * dgAverage φ₁ φ₂ := by
  simp only [dgJump_def, dgAverage_def, smul_eq_mul]; ring

end JumpsAndAverages

section BrokenPolynomialSpace

private theorem continuous_mvPolynomial_eval {d : ℕ} (p : MvPolynomial (Fin d) ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval (fun i ↦ x i) p) :=
  (MvPolynomial.continuous_eval p).comp
    (continuous_pi fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)

private theorem unitInterval_isFiniteMeasure :
    IsFiniteMeasure
      (volume.restrict {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Ioo (0 : ℝ) 1}) := by
  have hsub : {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Ioo (0 : ℝ) 1} ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 := fun x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
      sq_abs, Real.sqrt_sq_eq_abs]
    exact abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
  have hlt : volume {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Ioo (0 : ℝ) 1} < ⊤ :=
    (Metric.isBounded_ball.subset hsub).measure_lt_top
  exact ⟨by rw [Measure.restrict_apply_univ]; exact hlt⟩

/-- Broken polynomial finite element space `ℙ_d^k(ℰ_h)` (`\eqref{discrete_space_Vh}`):
functions `u ∈ L^2(Ω)` whose restriction to each cell `E : Elem` agrees on `cellSet E` with
a polynomial in `MvPolynomial.restrictTotalDegree (Fin d) ℝ k`. -/
@[expose] def brokenPolySpace (d k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) {Elem : Type*}
    (cellSet : Elem → Set (EuclideanSpace ℝ (Fin d))) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) where
  carrier := {u | MemLp u 2 (volume.restrict Ω) ∧
    ∀ E : Elem, ∃ p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ k,
      ∀ x ∈ cellSet E, u x = MvPolynomial.eval (fun i ↦ x i) p}
  zero_mem' := ⟨MemLp.zero, fun _ ↦ ⟨0, Submodule.zero_mem _, fun _ _ ↦ by simp⟩⟩
  add_mem' {u w} hu hw := ⟨hu.1.add hw.1, fun E ↦ by
    obtain ⟨pu, hpu, hequ⟩ := hu.2 E; obtain ⟨pw, hpw, heqw⟩ := hw.2 E
    exact ⟨pu + pw, Submodule.add_mem _ hpu hpw, fun x hx ↦ by simp [hequ x hx, heqw x hx]⟩⟩
  smul_mem' c {u} hu := ⟨hu.1.const_smul c, fun E ↦ by
    obtain ⟨pu, hpu, hequ⟩ := hu.2 E
    exact ⟨c • pu, Submodule.smul_mem _ c hpu, fun x hx ↦ by simp [hequ x hx]⟩⟩

@[simp]
theorem mem_brokenPolySpace (d k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) {Elem : Type*}
    (cellSet : Elem → Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    u ∈ brokenPolySpace d k Ω cellSet ↔
      MemLp u 2 (volume.restrict Ω) ∧
        ∀ E : Elem, ∃ p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ k,
          ∀ x ∈ cellSet E, u x = MvPolynomial.eval (fun i ↦ x i) p := Iff.rfl

/-- Explicit multivariate-polynomial degree characterization of `brokenPolySpace`. -/
theorem mem_brokenPolySpace_mvPolynomial (d k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {Elem : Type*} (cellSet : Elem → Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    u ∈ brokenPolySpace d k Ω cellSet ↔
      MemLp u 2 (volume.restrict Ω) ∧
        ∀ E : Elem, ∃ p : MvPolynomial (Fin d) ℝ,
          p.totalDegree ≤ k ∧ ∀ x ∈ cellSet E, u x = MvPolynomial.eval (fun i ↦ x i) p := by
  simp only [mem_brokenPolySpace, MvPolynomial.mem_restrictTotalDegree]

/-- Almost-everywhere broken polynomial space on `Ω`: functions agreeing cellwise
`(volume.restrict Ω).restrict (cellSet E)`-a.e. with a polynomial in
`MvPolynomial.restrictTotalDegree (Fin d) ℝ k`. -/
@[expose] def brokenPolyAESpace (d k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) {Elem : Type*}
    (cellSet : Elem → Set (EuclideanSpace ℝ (Fin d))) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) where
  carrier := {u | ∀ E : Elem, ∃ p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ k,
    u =ᵐ[(volume.restrict Ω).restrict (cellSet E)]
      fun x ↦ MvPolynomial.eval (fun i ↦ x i) p}
  zero_mem' _ := ⟨0, Submodule.zero_mem _, Filter.Eventually.of_forall fun _ ↦ by simp⟩
  add_mem' {u w} hu hw E := by
    obtain ⟨pu, hpu, hequ⟩ := hu E; obtain ⟨pw, hpw, heqw⟩ := hw E
    exact ⟨pu + pw, Submodule.add_mem _ hpu hpw,
      hequ.mp (heqw.mono fun x hxw hxu ↦ by simp [hxu, hxw])⟩
  smul_mem' c {u} hu E := by
    obtain ⟨pu, hpu, hequ⟩ := hu E
    exact ⟨c • pu, Submodule.smul_mem _ c hpu, hequ.mono fun x hx ↦ by simp [hx]⟩

@[simp]
theorem mem_brokenPolyAESpace (d k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) {Elem : Type*}
    (cellSet : Elem → Set (EuclideanSpace ℝ (Fin d))) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    u ∈ brokenPolyAESpace d k Ω cellSet ↔
      ∀ E : Elem, ∃ p ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ k,
        u =ᵐ[(volume.restrict Ω).restrict (cellSet E)]
          fun x ↦ MvPolynomial.eval (fun i ↦ x i) p := Iff.rfl

/-- Every function in `brokenPolySpace d k Ω cellSet` belongs to
`brokenPolyAESpace d k Ω cellSet`. -/
theorem brokenPolySpace_le_brokenPolyAESpace (d k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {Elem : Type*} (cellSet : Elem → Set (EuclideanSpace ℝ (Fin d))) :
    brokenPolySpace d k Ω cellSet ≤ brokenPolyAESpace d k Ω cellSet := by
  intro u hu E; obtain ⟨p, hp, heq⟩ := (mem_brokenPolySpace _ _ _ _ _).mp hu |>.2 E
  refine ⟨p, hp, ?_⟩
  rw [Filter.EventuallyEq, Filter.eventually_iff, mem_ae_iff]
  change ((volume.restrict Ω).restrict (cellSet E))
    {x | u x ≠ MvPolynomial.eval (fun i ↦ x i) p} = 0
  have hinter : {x | u x ≠ MvPolynomial.eval (fun i ↦ x i) p} ∩ cellSet E = ∅ := by
    ext x; exact ⟨fun ⟨hne, hx⟩ ↦ hne (heq x hx), False.elim⟩
  refine (Measure.restrict_apply_eq_zero ?_).mpr (by rw [hinter, measure_empty])
  exact (hu.1.aestronglyMeasurable.nullMeasurableSet_eq_fun
    (continuous_mvPolynomial_eval p).aestronglyMeasurable).compl

/-- Canonical `L^2(Ω)` linear embedding of `brokenPolySpace d k Ω cellSet`. -/
@[expose] def brokenPolyToLp (d k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) {Elem : Type*}
    (cellSet : Elem → Set (EuclideanSpace ℝ (Fin d))) :
    brokenPolySpace d k Ω cellSet →ₗ[ℝ] MeasureTheory.Lp ℝ 2 (volume.restrict Ω) where
  toFun u := MemLp.toLp u.1 u.2.1
  map_add' u w := (MemLp.toLp_add u.2.1 w.2.1).symm
  map_smul' c u := (MemLp.toLp_const_smul c u.2.1).symm

theorem brokenPolyToLp_def (d k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) {Elem : Type*}
    (cellSet : Elem → Set (EuclideanSpace ℝ (Fin d))) (u : brokenPolySpace d k Ω cellSet) :
    brokenPolyToLp d k Ω cellSet u = MemLp.toLp (u : EuclideanSpace ℝ (Fin d) → ℝ) u.2.1 :=
  rfl

/-- Almost-everywhere agreement on `Ω` between `brokenPolyToLp d k Ω cellSet u` and `u`. -/
theorem brokenPolyToLp_apply (d k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) {Elem : Type*}
    (cellSet : Elem → Set (EuclideanSpace ℝ (Fin d))) (u : brokenPolySpace d k Ω cellSet) :
    (brokenPolyToLp d k Ω cellSet u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω] u :=
  MemLp.coeFn_toLp u.2.1

/-- `L^2(Ω)` equality under `brokenPolyToLp` equals `volume.restrict Ω`-a.e. equality. -/
theorem brokenPolyToLp_eq_iff (d k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) {Elem : Type*}
    (cellSet : Elem → Set (EuclideanSpace ℝ (Fin d)))
    (u w : brokenPolySpace d k Ω cellSet) :
    brokenPolyToLp d k Ω cellSet u = brokenPolyToLp d k Ω cellSet w ↔
      (u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω] w :=
  MemLp.toLp_eq_toLp_iff u.2.1 w.2.1

/-- Every element of `brokenPolyAESpace d k Ω cellSet` lies in `L^2(Ω)` whenever `Ω` is bounded
and covered almost everywhere by finitely many cells. -/
theorem memLp_of_mem_brokenPolyAESpace {d k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Elem : Type*} [Finite Elem] {cellSet : Elem → Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded Ω) (hcover : ∀ᵐ x ∂(volume.restrict Ω), ∃ E : Elem, x ∈ cellSet E)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : u ∈ brokenPolyAESpace d k Ω cellSet) :
    MemLp u 2 (volume.restrict Ω) := by
  classical
  have _ : Fintype Elem := Fintype.ofFinite Elem
  have hΩ_lt : volume Ω < ⊤ :=
    (measure_mono subset_closure).trans_lt hΩ.isCompact_closure.measure_lt_top
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hΩ_lt]⟩
  have hu_meas : AEStronglyMeasurable u (volume.restrict Ω) := by
    rw [← Measure.restrict_eq_self_of_ae_mem (hcover.mono fun _ ↦ mem_iUnion.mpr),
      aestronglyMeasurable_iUnion_iff]
    intro E; obtain ⟨p, _, hae⟩ := hu E
    exact (continuous_mvPolynomial_eval p).aestronglyMeasurable.congr hae.symm
  choose p _ hp_ae using (mem_brokenPolyAESpace _ _ _ _ _).mp hu
  have hp_bdd : ∀ E : Elem, ∃ M ≥ 0,
      ∀ x ∈ closure Ω, |MvPolynomial.eval (fun i ↦ x i) (p E)| ≤ M := fun E ↦ by
    obtain ⟨M, hM⟩ := hΩ.isCompact_closure.exists_bound_of_continuousOn
      (continuous_mvPolynomial_eval (p E)).continuousOn
    exact ⟨max M 0, le_max_right _ _, fun x hx ↦
      by rw [← Real.norm_eq_abs]; exact (hM x hx).trans (le_max_left M 0)⟩
  choose M hM_nn hM_le using hp_bdd
  have h_ae_eq : ∀ᵐ x ∂(volume.restrict Ω),
      ∀ E : Elem, x ∈ cellSet E → u x = MvPolynomial.eval (fun i ↦ x i) (p E) := by
    rw [ae_all_iff]; intro E
    have hnull : (volume.restrict Ω)
        ({x | u x ≠ MvPolynomial.eval (fun i ↦ x i) (p E)} ∩ cellSet E) = 0 := by
      have hns : NullMeasurableSet
          {x | u x ≠ MvPolynomial.eval (fun i ↦ x i) (p E)} (volume.restrict Ω) :=
        (hu_meas.nullMeasurableSet_eq_fun
          (continuous_mvPolynomial_eval (p E)).aestronglyMeasurable).compl
      rw [← Measure.restrict_apply_eq_zero hns]; exact ae_iff.mp (hp_ae E)
    filter_upwards [compl_mem_ae_iff.mpr (by simpa using hnull)] with x hx hmem
    by_contra hne; exact hx ⟨hne, hmem⟩
  have h_ae_cl : ∀ᵐ x ∂(volume.restrict Ω), x ∈ closure Ω := by
    rw [ae_iff]; change (volume.restrict Ω) (closure Ω)ᶜ = 0
    rw [Measure.restrict_apply isClosed_closure.measurableSet.compl,
      Set.disjoint_iff_inter_eq_empty.mp (disjoint_compl_left.mono_right subset_closure),
      measure_empty]
  refine MemLp.of_bound hu_meas (∑ E : Elem, M E) ?_
  filter_upwards [hcover, h_ae_eq, h_ae_cl] with x ⟨E, hxE⟩ heq hcl
  rw [Real.norm_eq_abs, heq E hxE]
  exact (hM_le E x hcl).trans (Finset.single_le_sum (fun j _ ↦ hM_nn j) (Finset.mem_univ E))

/-- Canonical `L^2(Ω)` linear embedding of `brokenPolyAESpace d k Ω cellSet` on a bounded domain
`Ω` covered almost everywhere by finitely many cells. -/
@[expose] def brokenPolyAEToLp (d k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) {Elem : Type*}
    [Finite Elem] (cellSet : Elem → Set (EuclideanSpace ℝ (Fin d))) (hΩ : Bornology.IsBounded Ω)
    (hcover : ∀ᵐ x ∂(volume.restrict Ω), ∃ E : Elem, x ∈ cellSet E) :
    brokenPolyAESpace d k Ω cellSet →ₗ[ℝ] MeasureTheory.Lp ℝ 2 (volume.restrict Ω) where
  toFun u := MemLp.toLp u.1 (memLp_of_mem_brokenPolyAESpace hΩ hcover u.2)
  map_add' u w := (MemLp.toLp_add (memLp_of_mem_brokenPolyAESpace hΩ hcover u.2)
    (memLp_of_mem_brokenPolyAESpace hΩ hcover w.2)).symm
  map_smul' c u := (MemLp.toLp_const_smul c (memLp_of_mem_brokenPolyAESpace hΩ hcover u.2)).symm

/-- Almost-everywhere agreement on `Ω` between `brokenPolyAEToLp` and its underlying function. -/
theorem brokenPolyAEToLp_apply (d k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) {Elem : Type*}
    [Finite Elem] (cellSet : Elem → Set (EuclideanSpace ℝ (Fin d))) (hΩ : Bornology.IsBounded Ω)
    (hcover : ∀ᵐ x ∂(volume.restrict Ω), ∃ E : Elem, x ∈ cellSet E)
    (u : brokenPolyAESpace d k Ω cellSet) :
    (brokenPolyAEToLp d k Ω cellSet hΩ hcover u :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω] u :=
  MemLp.coeFn_toLp (memLp_of_mem_brokenPolyAESpace hΩ hcover u.2)

/-- Compatibility of `brokenPolyToLp` and `brokenPolyAEToLp` along the submodule inclusion
`brokenPolySpace_le_brokenPolyAESpace`. -/
theorem brokenPolyAEToLp_inclusion (d k : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d))) {Elem : Type*}
    [Finite Elem] (cellSet : Elem → Set (EuclideanSpace ℝ (Fin d))) (hΩ : Bornology.IsBounded Ω)
    (hcover : ∀ᵐ x ∂(volume.restrict Ω), ∃ E : Elem, x ∈ cellSet E)
    (u : brokenPolySpace d k Ω cellSet) :
    brokenPolyAEToLp d k Ω cellSet hΩ hcover
        (Submodule.inclusion (brokenPolySpace_le_brokenPolyAESpace d k Ω cellSet) u) =
      brokenPolyToLp d k Ω cellSet u :=
  MemLp.toLp_congr (memLp_of_mem_brokenPolyAESpace hΩ hcover
    (brokenPolySpace_le_brokenPolyAESpace d k Ω cellSet u.2)) u.2.1 Filter.EventuallyEq.rfl

private theorem poly_eval_continuous (p : ℝ[X]) : Continuous (fun r : ℝ ↦ p.eval r) := by
  have h : (fun r : ℝ ↦ p.eval r) =
      fun r ↦ MvPolynomial.eval (fun _ : Fin 1 ↦ r) (p.toMvPolynomial (0 : Fin 1)) := by
    ext r; rw [MvPolynomial.eval_toMvPolynomial]
  rw [h]; exact (MvPolynomial.continuous_eval _).comp (continuous_pi fun _ ↦ continuous_id)

section
open NumericalAnalysis.DiscontinuousGalerkin

/-- Bridge from 1D `IsBrokenPoly` to `brokenPolySpace 1 k`: evaluating any `IsBrokenPoly k v`
along an interval mesh `mesh` yields a member of `brokenPolySpace 1 k` on
`{y | y 0 ∈ Ioo (mesh 0) (mesh (Fin.last N))}`. -/
theorem evalBrokenPoly_mem_brokenPolySpace {N k : ℕ} {mesh : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh mesh) {v : Fin N → ℝ[X]} (hv : IsBrokenPoly k v) :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {y | y 0 ∈ Ioo (mesh 0) (mesh (Fin.last N))}
    let cellSet : Fin N → Set (EuclideanSpace ℝ (Fin 1)) :=
      fun j ↦ {y | y 0 ∈ meshOpenCell mesh j}
    (fun y : EuclideanSpace ℝ (Fin 1) ↦ evalBrokenPoly mesh v (y 0)) ∈
      brokenPolySpace 1 k Ω cellSet := by
  intro Ω cellSet
  rw [mem_brokenPolySpace_mvPolynomial]
  have hcoord : Continuous (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
  refine ⟨?_, fun j ↦ ?_⟩
  · have hsub : Ω ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 1))
        (max |mesh 0| |mesh (Fin.last N)| + 1) := fun y hy ↦ by
      rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
        sq_abs, Real.sqrt_sq_eq_abs]
      exact abs_lt.mpr
        ⟨by linarith [hy.1, neg_abs_le (mesh 0), le_max_left |mesh 0| |mesh (Fin.last N)|],
         by linarith [hy.2, le_abs_self (mesh (Fin.last N)),
           le_max_right |mesh 0| |mesh (Fin.last N)|]⟩
    have hΩ_lt : volume Ω < ⊤ := (Metric.isBounded_ball.subset hsub).measure_lt_top
    have : IsFiniteMeasure (volume.restrict Ω) := ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_lt⟩
    have hu_meas : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin 1) ↦
        evalBrokenPoly mesh v (y 0)) (volume.restrict Ω) := by
      refine Measurable.aestronglyMeasurable ?_
      simp only [evalBrokenPoly_def]
      refine Finset.measurable_sum (Finset.univ : Finset (Fin N)) fun j _ ↦ ?_
      have hm : MeasurableSet (meshHalfOpenCell mesh j) := by
        rw [meshHalfOpenCell_apply]
        split_ifs <;> [exact measurableSet_Icc; exact measurableSet_Ico]
      exact ((poly_eval_continuous (v j)).measurable.indicator hm).comp hcoord.measurable
    have hcell_bdd : ∀ j : Fin N, ∃ M ≥ 0, ∀ r ∈ meshHalfOpenCell mesh j, |(v j).eval r| ≤ M :=
      fun j ↦ by
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (poly_eval_continuous (v j)).continuousOn
        exact ⟨max M 0, le_max_right _ _, fun r hr ↦ by
          rw [← Real.norm_eq_abs]
          exact (hM r (meshHalfOpenCell_subset_meshCell mesh j hr)).trans (le_max_left M 0)⟩
    choose M hM_nn hM_le using hcell_bdd
    refine MemLp.of_bound hu_meas (∑ j : Fin N, M j) (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [evalBrokenPoly_apply]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    by_cases hyj : y 0 ∈ meshHalfOpenCell mesh j
    · rw [indicator_of_mem hyj, Real.norm_eq_abs]; exact hM_le j (y 0) hyj
    · rw [indicator_of_notMem hyj, norm_zero]; exact hM_nn j
  · refine ⟨(v j).toMvPolynomial (0 : Fin 1), ?_, fun y hy ↦ ?_⟩
    · have hsum : ∀ s : Finset ℕ, (∀ n ∈ s, n ≤ (v j).natDegree) →
          (∑ n ∈ s, MvPolynomial.C ((v j).coeff n) *
            MvPolynomial.X (R := ℝ) (0 : Fin 1) ^ n).totalDegree ≤ (v j).natDegree := by
        intro s; induction s using Finset.induction_on with
        | empty => intro _; simp
        | @insert n s hns ih =>
          intro hs; rw [Finset.sum_insert hns]
          refine (MvPolynomial.totalDegree_add _ _).trans
            (max_le ?_ (ih fun m hm ↦ hs m (Finset.mem_insert_of_mem hm)))
          have hn := hs n (Finset.mem_insert_self n s)
          have h1 : (MvPolynomial.C (σ := Fin 1) ((v j).coeff n)).totalDegree ≤ 0 :=
            (MvPolynomial.totalDegree_C _).le
          have h2 : (MvPolynomial.X (R := ℝ) (0 : Fin 1) ^ n).totalDegree ≤ n :=
            (MvPolynomial.totalDegree_X_pow (0 : Fin 1) n).le
          exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
      have hdeg : ((v j).toMvPolynomial (0 : Fin 1)).totalDegree ≤ (v j).natDegree := by
        nth_rw 1 [Polynomial.as_sum_support_C_mul_X_pow (v j)]
        simp only [map_sum, map_mul, map_pow, Polynomial.toMvPolynomial_C,
          Polynomial.toMvPolynomial_X]
        exact hsum _ fun n hn ↦ Polynomial.le_natDegree_of_mem_supp n hn
      exact hdeg.trans (hv.natDegree_le j)
    · rw [MvPolynomial.eval_toMvPolynomial]; exact evalBrokenPoly_eq_eval_of_mem_Ioo hx v hy

/-- Direct bridge of `brokenPolySpace_witness_unitInterval` to `IsBrokenPoly`: on the 2-cell
interval mesh `mesh = ![0, 1/2, 1]`, `v = ![X + 1, 2 * X + 2]` satisfies `IsBrokenPoly 1 v`,
its open cells match `cellSet`, and `evalBrokenPoly mesh v (· 0)` equals `u` on `Ω`. -/
theorem brokenPolySpace_witness_unitInterval_isBrokenPoly :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Ioo (0 : ℝ) 1}
    let cellSet : Bool → Set (EuclideanSpace ℝ (Fin 1)) := fun b ↦
      if b then {x | x 0 ∈ Ioo (1 / 2 : ℝ) 1} else {x | x 0 ∈ Ioo (0 : ℝ) (1 / 2)}
    let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦
      if x 0 < 1 / 2 then x 0 + 1 else 2 * x 0 + 2
    let mesh : Fin 3 → ℝ := ![0, 1 / 2, 1]
    let v : Fin 2 → ℝ[X] := ![Polynomial.X + 1, Polynomial.C 2 * Polynomial.X + Polynomial.C 2]
    IsIntervalMesh mesh ∧ IsBrokenPoly 1 v ∧
      {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ meshOpenCell mesh 0} = cellSet false ∧
      {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈ meshOpenCell mesh 1} = cellSet true ∧
      EqOn u (fun y ↦ evalBrokenPoly mesh v (y 0)) Ω := by
  intro Ω cellSet u mesh v
  have hx : IsIntervalMesh mesh := by
    rw [isIntervalMesh_iff]; intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [mesh]; norm_num
  refine ⟨hx, ?_, ?_, ?_, ?_⟩
  · intro j; rw [Polynomial.mem_degreeLE]; fin_cases j
    · exact (Polynomial.degree_add_le _ _).trans
        (max_le Polynomial.degree_X_le (Polynomial.degree_one_le.trans (by norm_num)))
    · exact (Polynomial.degree_add_le _ _).trans (max_le ((Polynomial.degree_mul_le _ _).trans
        (by grw [Polynomial.degree_C_le, Polynomial.degree_X_le]; norm_num))
        (Polynomial.degree_C_le.trans (by norm_num)))
  · ext y; simp [meshOpenCell_apply, mesh, cellSet]
  · ext y; simp [meshOpenCell_apply, mesh, cellSet]
  · intro y hy; by_cases hlt : y 0 < 1 / 2
    · have hm0 : y 0 ∈ meshHalfOpenCell mesh 0 := by
        rw [meshHalfOpenCell_apply]; norm_num [mesh]; exact ⟨hy.1.le, hlt⟩
      dsimp only; rw [evalBrokenPoly_eq_eval_of_mem_meshHalfOpenCell hx v hm0]
      dsimp only [u]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]; simp [v]
    · have hm1 : y 0 ∈ meshHalfOpenCell mesh 1 := by
        rw [meshHalfOpenCell_apply]; norm_num [mesh]; exact ⟨not_lt.mp hlt, hy.2.le⟩
      dsimp only; rw [evalBrokenPoly_eq_eval_of_mem_meshHalfOpenCell hx v hm1]
      dsimp only [u]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt]; simp [v]

/-- Non-degenerate witness in `brokenPolySpace 1 1` on `Ω = (0, 1)`: the discontinuous
piecewise-linear function equal to `x₀ + 1` on `(0, 1/2)` and `2 x₀ + 2` on `(1/2, 1)`
belongs to `ℙ_1^1(ℰ_h)` and is not continuous on `Ω`. -/
theorem brokenPolySpace_witness_unitInterval :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Ioo (0 : ℝ) 1}
    let cellSet : Bool → Set (EuclideanSpace ℝ (Fin 1)) := fun b ↦
      if b then {x | x 0 ∈ Ioo (1 / 2 : ℝ) 1} else {x | x 0 ∈ Ioo (0 : ℝ) (1 / 2)}
    let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦
      if x 0 < 1 / 2 then x 0 + 1 else 2 * x 0 + 2
    u ∈ brokenPolySpace 1 1 Ω cellSet ∧ ¬ContinuousOn u Ω := by
  intro Ω cellSet u
  obtain ⟨hx, hv, hc0, hc1, heq⟩ := brokenPolySpace_witness_unitInterval_isBrokenPoly
  dsimp only at hx hv hc0 hc1 heq
  have hΩ_meas : MeasurableSet Ω := measurableSet_Ioo.preimage
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
  have hbridge := evalBrokenPoly_mem_brokenPolySpace hx hv; dsimp only at hbridge
  have hΩ_eq : Ω = {y : EuclideanSpace ℝ (Fin 1) | y 0 ∈
      Ioo ((![0, 1 / 2, 1] : Fin 3 → ℝ) 0) ((![0, 1 / 2, 1] : Fin 3 → ℝ) (Fin.last 2))} := by
    ext y; simp [Ω]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [← hΩ_eq] at hbridge
    exact hbridge.1.ae_eq (ae_restrict_of_forall_mem hΩ_meas fun _ hy ↦ (heq hy).symm)
  · rintro (_ | _) <;> [obtain ⟨p, hp, hpeq⟩ := hbridge.2 0; obtain ⟨p, hp, hpeq⟩ := hbridge.2 1]
    · refine ⟨p, hp, fun x hx ↦ ?_⟩
      have hx' : x 0 ∈ Ioo (0 : ℝ) (1 / 2) := by simpa [cellSet] using hx
      exact (heq ⟨hx'.1, hx'.2.trans (by norm_num)⟩).trans
        (hpeq x (by dsimp only; rw [hc0]; exact hx))
    · refine ⟨p, hp, fun x hx ↦ ?_⟩
      have hx' : x 0 ∈ Ioo (1 / 2 : ℝ) 1 := by simpa [cellSet] using hx
      exact (heq ⟨hx'.1.trans' (by norm_num), hx'.2⟩).trans
        (hpeq x (by dsimp only; rw [hc1]; exact hx))
  · intro hcont
    let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2)
    have hx₀ : x₀ ∈ Ω := by simp [Ω, x₀]; norm_num
    let a : ℕ → EuclideanSpace ℝ (Fin 1) :=
      fun n ↦ EuclideanSpace.single 0 (1 / 2 - 1 / ((n : ℝ) + 4))
    have ha_mem : ∀ n : ℕ, a n ∈ Ω := fun n ↦ by
      have hn : (0 : ℝ) < (n : ℝ) + 4 := by positivity
      have hle : 1 / ((n : ℝ) + 4) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      simp only [Ω, a, mem_ofPred_eq, PiLp.single_apply, ↓reduceIte, mem_Ioo]
      constructor <;> linarith [one_div_pos.mpr hn]
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 4)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have ha_tendsto : Tendsto a atTop (nhds x₀) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hnorm : (fun n : ℕ ↦ ‖a n - x₀‖) = fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 4) := by
        ext n
        rw [show a n - x₀ = EuclideanSpace.single (0 : Fin 1) (-1 / ((n : ℝ) + 4)) by
          ext i; fin_cases i; simp [a, x₀]; ring, PiLp.norm_single, Real.norm_eq_abs, neg_div,
          abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 4))]
      rw [hnorm]; exact hinv
    have h1 : Tendsto (u ∘ a) atTop (nhds 3) := by
      have hux₀ : u x₀ = 3 := by simp [u, x₀]; norm_num
      simpa [hux₀] using (hcont.continuousWithinAt hx₀).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within a ha_tendsto
          (Eventually.of_forall ha_mem))
    have h2 : Tendsto (u ∘ a) atTop (nhds ((3 : ℝ) / 2)) := by
      have heq' : (u ∘ a) = fun n : ℕ ↦ (3 : ℝ) / 2 - 1 / ((n : ℝ) + 4) := by
        ext n
        have hlt : a n 0 < 1 / 2 := by
          simp only [a, PiLp.single_apply, ↓reduceIte]
          linarith [one_div_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 4)]
        dsimp only [Function.comp_apply, u]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
        simp only [a, PiLp.single_apply, ↓reduceIte]; ring
      rw [heq']; simpa using (tendsto_const_nhds (x := (3 : ℝ) / 2)).sub hinv
    have hcontr : (3 : ℝ) = 3 / 2 := tendsto_nhds_unique h1 h2; norm_num at hcontr

end

/-- If `ψ` agrees with a multivariate polynomial `p` on an open set `U`, then `gradient ψ` agrees
with `gradient (fun y ↦ MvPolynomial.eval (fun i ↦ y i) p)` at every point of `U`. -/
theorem gradient_eq_mvPolynomial_of_eqOn_open {d : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U)
    (p : MvPolynomial (Fin d) ℝ) (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (heq : EqOn ψ (fun y ↦ MvPolynomial.eval (fun i ↦ y i) p) U) :
    ∀ x ∈ U, gradient ψ x = gradient (fun y ↦ MvPolynomial.eval (fun i ↦ y i) p) x :=
  fun _ hx ↦ (heq.eventuallyEq_of_mem (hU.mem_nhds hx)).gradient_eq

/-- Block-diagonal structure of the DG mass matrix (Section 3.2.1): if `cellSet` is `μΩ`-a.e.
pairwise disjoint and local basis functions `φ e i` vanish outside `cellSet e`, then entries
between distinct cells `e₁ ≠ e₂` vanish. -/
theorem dgMassMatrix_blockDiagonal {E Elem : Type*} {Idx : Elem → Type*} [MeasurableSpace E]
    {μΩ : Measure E} {cellSet : Elem → Set E}
    (hdisj : Pairwise (Function.onFun (AEDisjoint μΩ) cellSet))
    {φ : ∀ e : Elem, Idx e → E → ℝ}
    (hsupp : ∀ e (i : Idx e) x, x ∉ cellSet e → φ e i x = 0)
    {e₁ e₂ : Elem} (he : e₁ ≠ e₂) (i : Idx e₁) (j : Idx e₂) :
    ∫ x, φ e₁ i x * φ e₂ j x ∂μΩ = 0 := by
  refine integral_eq_zero_of_ae ?_
  have hae : ∀ᵐ x ∂μΩ, x ∉ cellSet e₁ ∩ cellSet e₂ := by
    rw [ae_iff]; simpa [AEDisjoint] using hdisj he
  filter_upwards [hae] with x hx
  rw [mem_inter_iff, not_and_or] at hx
  rcases hx with h₁ | h₂ <;> [simp [hsupp e₁ i x h₁]; simp [hsupp e₂ j x h₂]]

end BrokenPolynomialSpace

section UpwindFlux

/-- Spatial divergence `div v(x) = ∑_{i=1}^d ∂_i v_i(x)` of a vector field
`v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)`. -/
@[expose] def spatialDiv {d : ℕ} (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, fderiv ℝ v x (EuclideanSpace.single i 1) i

theorem spatialDiv_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv v x = ∑ i : Fin d, fderiv ℝ v x (EuclideanSpace.single i 1) i := rfl

/-- Additivity of `spatialDiv` at points of differentiability. -/
theorem spatialDiv_add {d : ℕ}
    {v₁ v₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hv₁ : DifferentiableAt ℝ v₁ x) (hv₂ : DifferentiableAt ℝ v₂ x) :
    spatialDiv (v₁ + v₂) x = spatialDiv v₁ x + spatialDiv v₂ x := by
  simp only [spatialDiv_def, fderiv_add hv₁ hv₂, add_apply, PiLp.add_apply, Finset.sum_add_distrib]

/-- Scalar homogeneity of `spatialDiv` at points of differentiability. -/
theorem spatialDiv_smul {d : ℕ} (c : ℝ)
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} (hv : DifferentiableAt ℝ v x) :
    spatialDiv (c • v) x = c * spatialDiv v x := by
  simp only [spatialDiv_def, fderiv_const_smul hv c, smul_apply, PiLp.smul_apply, smul_eq_mul,
    Finset.mul_sum]

/-- Divergence-free 2D rotational velocity witness `v(x) = (-x₁, x₀)` (`div v = 0` everywhere,
matching Section 3.2.2's divergence-free velocity setting). -/
theorem spatialDiv_witness_divFree (x : EuclideanSpace ℝ (Fin 2)) :
    spatialDiv (fun y : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![-(y 1), y 0]) x = 0 := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun y ↦ WithLp.toLp 2 ![-(y 1), y 0]
        map_add' := fun y z ↦ by ext i; fin_cases i <;> simp [PiLp.add_apply]; ring
        map_smul' := fun c y ↦ by ext i; fin_cases i <;> simp [PiLp.smul_apply, smul_eq_mul] }
  change spatialDiv L x = 0
  rw [spatialDiv_def, L.fderiv]; simp [L, Fin.sum_univ_two, PiLp.single_apply]

/-- Spatial divergence of the identity vector field `id` on `ℝ^d` equals `d` everywhere. -/
theorem spatialDiv_witness_identity {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) x = (d : ℝ) := by
  simp [spatialDiv_def, fderiv_id]

/-- In dimension `d = 1`, `spatialDiv v x` reduces to the 1D derivative of
`t ↦ v (EuclideanSpace.single 0 t) 0` at `x 0`. -/
theorem spatialDiv_eq_deriv_one (v : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    (x : EuclideanSpace ℝ (Fin 1)) :
    spatialDiv v x = deriv (fun t : ℝ ↦ v (EuclideanSpace.single 0 t) 0) (x 0) := by
  rw [spatialDiv_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  let iso : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).trans (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)
  have hiso_apply : ∀ y : EuclideanSpace ℝ (Fin 1), iso y = y 0 := fun _ ↦ rfl
  have hiso_symm : ∀ t : ℝ, iso.symm t = EuclideanSpace.single (0 : Fin 1) t :=
    fun t ↦ by ext i; fin_cases i; rfl
  have hx_eq : iso.symm (x 0) = x := by rw [hiso_symm]; ext i; fin_cases i; simp
  let g : ℝ → ℝ := fun t ↦ v (EuclideanSpace.single 0 t) 0
  have hg_eq : g = fun t ↦ iso (v (iso.symm t)) := by ext t; rw [hiso_apply, hiso_symm]
  change fderiv ℝ v x (EuclideanSpace.single 0 1) 0 = deriv g (x 0)
  by_cases hv : DifferentiableAt ℝ v x
  · have hv' : DifferentiableAt ℝ v (iso.symm (x 0)) := hx_eq.symm ▸ hv
    have hg_fderiv : HasFDerivAt g ((iso : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
        ((fderiv ℝ v x).comp (iso.symm : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)))) (x 0) := by
      rw [hg_eq, ← hx_eq]
      exact iso.hasFDerivAt.comp (x 0) (hv'.hasFDerivAt.comp (x 0) iso.symm.hasFDerivAt)
    have hval : ((iso : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
        ((fderiv ℝ v x).comp (iso.symm : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)))) 1 =
        fderiv ℝ v x (EuclideanSpace.single 0 1) 0 := by simp [hiso_apply, hiso_symm]
    rw [← hval]; exact hg_fderiv.hasDerivAt.deriv.symm
  · have hg_not : ¬DifferentiableAt ℝ g (x 0) := fun hg ↦ hv (by
      rw [show v = iso.symm ∘ (g ∘ iso) by ext y i; simp [hg_eq]]
      exact DifferentiableAt.comp x iso.symm.differentiableAt
        (DifferentiableAt.comp x (by rw [hiso_apply]; exact hg) iso.differentiableAt))
    rw [fderiv_zero_of_not_differentiableAt hv, deriv_zero_of_not_differentiableAt hg_not,
      zero_apply, PiLp.zero_apply]

section FluxOperators
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Upwind numerical flux across an interior facet with normal `n_F`:
`f(φ₁, φ₂, v, n_F) = φ₁ (v · n_F)` if `v · n_F ≥ 0`, and `φ₂ (v · n_F)` otherwise. -/
@[expose] def upwindFlux (φ₁ φ₂ : ℝ) (v nF : E) : ℝ :=
  if 0 ≤ ⟪v, nF⟫ then φ₁ * ⟪v, nF⟫ else φ₂ * ⟪v, nF⟫

theorem upwindFlux_def (φ₁ φ₂ : ℝ) (v nF : E) :
    upwindFlux φ₁ φ₂ v nF = if 0 ≤ ⟪v, nF⟫ then φ₁ * ⟪v, nF⟫ else φ₂ * ⟪v, nF⟫ := rfl

/-- Equivalent `max`/`min` splitting
`f(φ₁, φ₂, v, n_F) = φ₁ max(0, v · n_F) + φ₂ min(0, v · n_F)`. -/
theorem upwindFlux_eq_max_min (φ₁ φ₂ : ℝ) (v nF : E) :
    upwindFlux φ₁ φ₂ v nF = φ₁ * max 0 ⟪v, nF⟫ + φ₂ * min 0 ⟪v, nF⟫ := by
  simp only [upwindFlux_def]; split_ifs with h
  · rw [max_eq_right h, min_eq_left h, mul_zero, add_zero]
  · push Not at h; rw [max_eq_left h.le, min_eq_right h.le, mul_zero, zero_add]

/-- Positive-part difference `f(φ₁, φ₂, v, n_F) = φ₁ max(0, v · n_F) - φ₂ max(0, v · (-n_F))`. -/
theorem upwindFlux_eq_max_neg (φ₁ φ₂ : ℝ) (v nF : E) :
    upwindFlux φ₁ φ₂ v nF = φ₁ * max 0 ⟪v, nF⟫ - φ₂ * max 0 ⟪v, -nF⟫ := by
  rw [upwindFlux_eq_max_min, inner_neg_right, sub_eq_add_neg]; congr 1
  rcases le_total 0 ⟪v, nF⟫ with h | h
  · rw [min_eq_left h, max_eq_left (neg_nonpos.mpr h), mul_zero]; ring
  · rw [min_eq_right h, max_eq_right (neg_nonneg.mpr h)]; ring

/-- Consistency of the upwind numerical flux: `f(φ̄, φ̄, v, n_F) = φ̄ (v · n_F)`. -/
@[simp, grind =]
theorem upwindFlux_consistent (φ : ℝ) (v nF : E) :
    upwindFlux φ φ v nF = φ * ⟪v, nF⟫ := by simp only [upwindFlux_def, ite_self]

/-- Orientation skew-symmetry `f(φ₂, φ₁, v, -n_F) = -f(φ₁, φ₂, v, n_F)`. -/
theorem upwindFlux_skew (φ₁ φ₂ : ℝ) (v nF : E) :
    upwindFlux φ₂ φ₁ v (-nF) = -upwindFlux φ₁ φ₂ v nF := by
  rw [upwindFlux_eq_max_neg, upwindFlux_eq_max_neg, neg_neg]; ring

/-- Centered-flux plus upwind jump dissipation:
`f(φ₁, φ₂, v, n_F) = {{φ}} (v · n_F) + (1/2) |v · n_F| [[φ]]`. -/
theorem upwindFlux_eq_centered_add_jump (φ₁ φ₂ : ℝ) (v nF : E) :
    upwindFlux φ₁ φ₂ v nF =
      dgAverage φ₁ φ₂ * ⟪v, nF⟫ + ((1 : ℝ) / 2) * |⟪v, nF⟫| * dgJump φ₁ φ₂ := by
  simp only [upwindFlux_def, dgAverage_def, dgJump_def, smul_eq_mul]; split_ifs with h
  · rw [abs_of_nonneg h]; ring
  · push Not at h; rw [abs_of_neg h]; ring
end FluxOperators

/-- Semi-discrete upwind DG weak residual (`\eqref{eq::final_weak_form}`):
`∫_Ω ∂_t φ · ψ dx - ∑_E ∫_E div(v) ψ φ dx - ∑_E ∫_E φ (v · ∇ψ) dx`
`+ ∑_F ∫_F [[ψ]] f(φ|_{E₁}, φ|_{E₂}, v, n_F) dS = 0`. -/
@[expose] def upwindDGSemidiscreteForm {d : ℕ} {Elem Facet : Type*}
    [Fintype Elem] [Fintype Facet]
    (μΩ : Measure (EuclideanSpace ℝ (Fin d)))
    (μE : Elem → Measure (EuclideanSpace ℝ (Fin d)))
    (μF : Facet → Measure (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (nF : Facet → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (dtφ φ ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ₁ φ₂ ψ₁ ψ₂ : Facet → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∫ x, dtφ x * ψ x ∂μΩ) -
    (∑ e : Elem, ∫ x, spatialDiv v x * ψ x * φ x ∂(μE e)) -
    (∑ e : Elem, ∫ x, φ x * ⟪v x, gradient ψ x⟫ ∂(μE e)) +
    (∑ f : Facet, ∫ x, dgJump (ψ₁ f x) (ψ₂ f x) *
      upwindFlux (φ₁ f x) (φ₂ f x) (v x) (nF f x) ∂(μF f)) = 0

theorem upwindDGSemidiscreteForm_def {d : ℕ} {Elem Facet : Type*} [Fintype Elem] [Fintype Facet]
    (μΩ : Measure (EuclideanSpace ℝ (Fin d)))
    (μE : Elem → Measure (EuclideanSpace ℝ (Fin d)))
    (μF : Facet → Measure (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (nF : Facet → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (dtφ φ ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ₁ φ₂ ψ₁ ψ₂ : Facet → EuclideanSpace ℝ (Fin d) → ℝ) :
    upwindDGSemidiscreteForm μΩ μE μF v nF dtφ φ ψ φ₁ φ₂ ψ₁ ψ₂ ↔
      (∫ x, dtφ x * ψ x ∂μΩ) -
        (∑ e : Elem, ∫ x, spatialDiv v x * ψ x * φ x ∂(μE e)) -
        (∑ e : Elem, ∫ x, φ x * ⟪v x, gradient ψ x⟫ ∂(μE e)) +
        (∑ f : Facet, ∫ x, dgJump (ψ₁ f x) (ψ₂ f x) *
          upwindFlux (φ₁ f x) (φ₂ f x) (v x) (nF f x) ∂(μF f)) = 0 := Iff.rfl

/-- Equivalence of the semi-discrete upwind DG formulation (`\eqref{eq::final_weak_form}`) with
the centered-flux spatial weak form augmented by upwind jump penalization `(1/2)|v · n_F|[[φ]]`.
-/
theorem upwindDGSemidiscreteForm_eq_centered_add_jump {d : ℕ} {Elem Facet : Type*}
    [Fintype Elem] [Fintype Facet]
    (μΩ : Measure (EuclideanSpace ℝ (Fin d)))
    (μE : Elem → Measure (EuclideanSpace ℝ (Fin d)))
    (μF : Facet → Measure (EuclideanSpace ℝ (Fin d)))
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (nF : Facet → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (dtφ φ ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ₁ φ₂ ψ₁ ψ₂ : Facet → EuclideanSpace ℝ (Fin d) → ℝ) :
    upwindDGSemidiscreteForm μΩ μE μF v nF dtφ φ ψ φ₁ φ₂ ψ₁ ψ₂ ↔
      (∫ x, dtφ x * ψ x ∂μΩ) -
        (∑ e : Elem, ∫ x, spatialDiv v x * ψ x * φ x ∂(μE e)) -
        (∑ e : Elem, ∫ x, φ x * ⟪v x, gradient ψ x⟫ ∂(μE e)) +
        (∑ f : Facet, ∫ x, dgJump (ψ₁ f x) (ψ₂ f x) *
          (dgAverage (φ₁ f x) (φ₂ f x) * ⟪v x, nF f x⟫ +
            ((1 : ℝ) / 2) * |⟪v x, nF f x⟫| * dgJump (φ₁ f x) (φ₂ f x)) ∂(μF f)) = 0 := by
  simp only [upwindDGSemidiscreteForm_def, upwindFlux_eq_centered_add_jump]

/-- Concrete non-degenerate 1D 2-cell upwind DG witness (`\eqref{eq::final_weak_form}`): on
`Ω = (0, 1)` split at `x = 1/2` into `(0, 1/2)` and `(1/2, 1)` with velocity `v = 1`, facet
normal `n_F = 1`, piecewise-constant test/trial states `ψ, φ ∈ brokenPolySpace 1 0 Ω cellSet`
(`ψ = 1_{(0, 1/2)}`, `φ = 1`), and time derivative `∂_t φ = -2 · 1_{(0, 1/2)}`, the semi-discrete
DG equation holds with non-zero time derivative, facet jump, and upwind flux. -/
theorem upwindDGSemidiscreteForm_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Ioo (0 : ℝ) 1}
    let cellSet : Bool → Set (EuclideanSpace ℝ (Fin 1)) := fun b ↦
      if b then {x | x 0 ∈ Ioo (1 / 2 : ℝ) 1} else {x | x 0 ∈ Ioo (0 : ℝ) (1 / 2)}
    let μΩ : Measure (EuclideanSpace ℝ (Fin 1)) := volume.restrict Ω
    let μE : Bool → Measure (EuclideanSpace ℝ (Fin 1)) := fun b ↦ volume.restrict (cellSet b)
    let xF : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 2 : ℝ)
    let μF : Unit → Measure (EuclideanSpace ℝ (Fin 1)) := fun _ ↦ Measure.dirac xF
    let v : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ EuclideanSpace.single 0 (1 : ℝ)
    let nF : Unit → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ ↦ EuclideanSpace.single 0 (1 : ℝ)
    let ψ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ if x 0 < 1 / 2 then 1 else 0
    let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
    let dtφ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ if x 0 < 1 / 2 then (-2 : ℝ) else 0
    let φ₁ : Unit → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 1
    let φ₂ : Unit → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 1
    let ψ₁ : Unit → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 1
    let ψ₂ : Unit → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 0
    upwindDGSemidiscreteForm μΩ μE μF v nF dtφ φ ψ φ₁ φ₂ ψ₁ ψ₂ ∧
      ψ ∈ brokenPolySpace 1 0 Ω cellSet ∧
      φ ∈ brokenPolySpace 1 0 Ω cellSet ∧
      dtφ ≠ 0 ∧
      (∫ x, dtφ x * ψ x ∂μΩ) ≠ 0 ∧
      dgJump (ψ₁ () xF) (ψ₂ () xF) ≠ 0 ∧
      upwindFlux (φ₁ () xF) (φ₂ () xF) (v xF) (nF () xF) ≠ 0 := by
  intro Ω cellSet μΩ μE xF μF v nF ψ φ dtφ φ₁ φ₂ ψ₁ ψ₂
  have hcoord : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
    PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
  have hΩ_meas : MeasurableSet Ω := measurableSet_Ioo.preimage hcoord.measurable
  have hE_open : ∀ b : Bool, IsOpen (cellSet b) := fun b ↦ by
    cases b <;> exact isOpen_Ioo.preimage hcoord
  have hE_meas : ∀ b : Bool, MeasurableSet (cellSet b) := fun b ↦ (hE_open b).measurableSet
  have hfin : IsFiniteMeasure μΩ := unitInterval_isFiniteMeasure
  let iso : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have hiso_mp : MeasurePreserving iso volume volume :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
  have hE1_vol : volume (cellSet false) = ENNReal.ofReal (1 / 2) := by
    rw [show cellSet false = iso ⁻¹' Ioo (0 : ℝ) (1 / 2) by ext x; simp [cellSet, iso],
      hiso_mp.measure_preimage measurableSet_Ioo.nullMeasurableSet, Real.volume_Ioo]; norm_num
  have hdt_int : ∫ x, dtφ x * ψ x ∂μΩ = -1 := by
    have hcongr : ∀ x ∈ Ω, dtφ x * ψ x = (cellSet false).indicator (fun _ ↦ (-2 : ℝ)) x := by
      intro x hx; by_cases hlt : x 0 < 1 / 2
      · have hxE : x ∈ cellSet false := by simpa [cellSet] using And.intro hx.1 hlt
        simp only [dtφ, ψ, hlt, ↓reduceIte, mul_one, Set.indicator_of_mem hxE]
      · have hxE : x ∉ cellSet false := fun hm ↦
          hlt (by simpa [cellSet] using hm : x 0 ∈ Ioo (0 : ℝ) (1 / 2)).2
        simp only [dtφ, ψ, hlt, ↓reduceIte, mul_zero, Set.indicator_of_notMem hxE]
    have hinter : Ω ∩ cellSet false = cellSet false := inter_eq_right.mpr fun x hx ↦ by
      have hx' : x 0 ∈ Ioo (0 : ℝ) (1 / 2) := by simpa [cellSet] using hx
      exact ⟨hx'.1, hx'.2.trans (by norm_num)⟩
    calc ∫ x, dtφ x * ψ x ∂μΩ
        = ∫ x in Ω, (cellSet false).indicator (fun _ ↦ (-2 : ℝ)) x :=
          setIntegral_congr_fun hΩ_meas hcongr
      _ = volume.real (cellSet false) * (-2 : ℝ) := by
          rw [setIntegral_indicator (hE_meas false), hinter, setIntegral_const, smul_eq_mul]
      _ = -1 := by simp [Measure.real, hE1_vol]
  have hdiv_zero : ∀ e : Bool, ∫ x, spatialDiv v x * ψ x * φ x ∂(μE e) = 0 := fun e ↦ by
    simp [spatialDiv_def, v]
  have hgrad_zero : ∀ e : Bool, ∫ x, φ x * ⟪v x, gradient ψ x⟫ ∂(μE e) = 0 := fun e ↦ by
    refine integral_eq_zero_of_ae (ae_restrict_of_forall_mem (hE_meas e) fun x hx ↦ ?_)
    have hgrad_eq : gradient ψ x = 0 := by
      cases e
      · have hloc : ψ =ᶠ[nhds x] fun _ ↦ (1 : ℝ) :=
          Filter.eventuallyEq_of_mem ((hE_open false).mem_nhds hx) fun y hy ↦ by
            have hy' : y 0 < 1 / 2 := (by simpa [cellSet] using hy : y 0 ∈ Ioo (0 : ℝ) (1 / 2)).2
            simp only [ψ, hy', ↓reduceIte]
        rw [hloc.gradient_eq]; exact gradient_const x (1 : ℝ)
      · have hloc : ψ =ᶠ[nhds x] fun _ ↦ (0 : ℝ) :=
          Filter.eventuallyEq_of_mem ((hE_open true).mem_nhds hx) fun y hy ↦ by
            have hy' : 1 / 2 < y 0 := (by simpa [cellSet] using hy : y 0 ∈ Ioo (1 / 2 : ℝ) 1).1
            simp only [ψ, not_lt.mpr hy'.le, ↓reduceIte]
        rw [hloc.gradient_eq]; exact gradient_const x (0 : ℝ)
    dsimp only; rw [hgrad_eq, inner_zero_right, mul_zero]; rfl
  have hψ_mem : ψ ∈ brokenPolySpace 1 0 Ω cellSet := by
    rw [mem_brokenPolySpace_mvPolynomial]
    refine ⟨MemLp.of_bound (Measurable.ite (measurableSet_lt hcoord.measurable measurable_const)
        measurable_const measurable_const).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by dsimp only [ψ]; split_ifs <;> norm_num), ?_⟩
    rintro (_ | _)
    · refine ⟨MvPolynomial.C 1, by simp, fun x hx ↦ ?_⟩
      have hx' : x 0 < 1 / 2 := (by simpa [cellSet] using hx : x 0 ∈ Ioo (0 : ℝ) (1 / 2)).2
      dsimp only [ψ]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hx' h]; simp
    · refine ⟨0, by simp, fun x hx ↦ ?_⟩
      have hx' : 1 / 2 < x 0 := (by simpa [cellSet] using hx : x 0 ∈ Ioo (1 / 2 : ℝ) 1).1
      dsimp only [ψ]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx'.asymm]; simp
  have hφ_mem : φ ∈ brokenPolySpace 1 0 Ω cellSet :=
    (mem_brokenPolySpace_mvPolynomial _ _ _ _ _).mpr
      ⟨memLp_const 1, fun _ ↦ ⟨MvPolynomial.C 1, by simp, fun _ _ ↦ by simp [φ]⟩⟩
  have hfacet_val : (∑ f : Unit, ∫ x, dgJump (ψ₁ f x) (ψ₂ f x) *
      upwindFlux (φ₁ f x) (φ₂ f x) (v x) (nF f x) ∂(μF f)) = 1 := by
    simp [μF, dgJump_def, upwindFlux_consistent, ψ₁, ψ₂, φ₁, φ₂, v, nF]
  refine ⟨?_, hψ_mem, hφ_mem, ?_, ?_, ?_, ?_⟩
  · rw [upwindDGSemidiscreteForm_def, hdt_int, Fintype.sum_bool, hdiv_zero, hdiv_zero,
      Fintype.sum_bool, hgrad_zero, hgrad_zero, hfacet_val]; norm_num
  · intro h0; have hval := congrFun h0 (EuclideanSpace.single 0 (0 : ℝ)); simp [dtφ] at hval
  · rw [hdt_int]; norm_num
  · simp [dgJump_def, ψ₁, ψ₂]
  · simp [φ₁, φ₂, v, nF, upwindFlux_consistent]

end UpwindFlux

section SmoothedUpwinding

/-- Scaled sigmoid function `σ_ε(x) = (1 + exp(-x / ε))⁻¹ = Real.sigmoid (x / ε)` for `ε > 0`. -/
@[expose] def scaledSigmoid (ε x : ℝ) : ℝ := Real.sigmoid (x / ε)

theorem scaledSigmoid_def (ε x : ℝ) : scaledSigmoid ε x = Real.sigmoid (x / ε) := rfl

/-- Explicit exponential formula `σ_ε(x) = (1 + exp(-x / ε))⁻¹` (Section 3.2.3). -/
theorem scaledSigmoid_eq (ε x : ℝ) :
    scaledSigmoid ε x = (1 + Real.exp (-x / ε))⁻¹ := by
  rw [scaledSigmoid_def, Real.sigmoid_def, neg_div]

/-- Symmetry identity `σ_ε(x) + σ_ε(-x) = 1` (Section 3.2.3). -/
@[simp, grind =]
theorem scaledSigmoid_add_neg (ε x : ℝ) : scaledSigmoid ε x + scaledSigmoid ε (-x) = 1 := by
  simp only [scaledSigmoid_def, neg_div, Real.sigmoid_neg]; ring

theorem scaledSigmoid_nonneg (ε x : ℝ) : 0 ≤ scaledSigmoid ε x := Real.sigmoid_nonneg _
theorem scaledSigmoid_le_one (ε x : ℝ) : scaledSigmoid ε x ≤ 1 := Real.sigmoid_le_one _

/-- Smoothed maximum operator `max_ε(0, x) := σ_ε(x) x` (Section 3.2.3). -/
@[expose] def smoothedMax (ε x : ℝ) : ℝ := scaledSigmoid ε x * x

theorem smoothedMax_def (ε x : ℝ) : smoothedMax ε x = scaledSigmoid ε x * x := rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Non-differentiability of the exact upwind flux (`\eqref{eq::final_weak_form}`, Section 3.2.3):
whenever `φ₁ ≠ φ₂` and `n_F ≠ 0`, `u ↦ upwindFlux φ₁ φ₂ u n_F` is not Fréchet differentiable at
any `v` satisfying `v · n_F = 0`. -/
theorem not_differentiableAt_upwindFlux {φ₁ φ₂ : ℝ} (hφ : φ₁ ≠ φ₂) {v nF : E}
    (hnF : nF ≠ 0) (hzero : ⟪v, nF⟫ = 0) :
    ¬ DifferentiableAt ℝ (fun u : E ↦ upwindFlux φ₁ φ₂ u nF) v := by
  intro hdiff
  let γ : ℝ → E := fun t ↦ v + t • nF
  have hγ : HasDerivAt γ nF 0 := by
    simpa [γ] using ((hasDerivAt_id (0 : ℝ)).smul_const nF).const_add v
  let g : ℝ → ℝ := fun t ↦ upwindFlux φ₁ φ₂ (γ t) nF
  let d : ℝ := fderiv ℝ (fun u : E ↦ upwindFlux φ₁ φ₂ u nF) v nF
  have hg : HasDerivAt g d 0 := by
    have hf : HasFDerivAt (fun u : E ↦ upwindFlux φ₁ φ₂ u nF)
        (fderiv ℝ (fun u : E ↦ upwindFlux φ₁ φ₂ u nF) v) (γ 0) := by
      simpa [γ] using hdiff.hasFDerivAt
    exact hf.comp_hasDerivAt 0 hγ
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (g (0 + t) - g 0)) (nhdsWithin 0 {0}ᶜ) (nhds d) :=
    hasDerivAt_iff_tendsto_slope_zero.mp hg
  have hnF2 : 0 < ‖nF‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hnF)
  have hinner : ∀ t : ℝ, ⟪γ t, nF⟫ = t * ‖nF‖ ^ 2 := fun t ↦ by
    simp only [γ, inner_add_left, hzero, zero_add, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
  have hg0 : g 0 = 0 := by
    simp [g, upwindFlux_def, hinner 0]
  have hslope_pos : ∀ t ∈ Ioi (0 : ℝ), t⁻¹ • (g (0 + t) - g 0) = φ₁ * ‖nF‖ ^ 2 := by
    intro t ht
    rw [mem_Ioi] at ht
    have hnn : 0 ≤ t * ‖nF‖ ^ 2 := mul_nonneg ht.le hnF2.le
    rw [hg0, sub_zero, zero_add]
    simp only [g, upwindFlux_def, hinner t, hnn, ↓reduceIte, smul_eq_mul]
    rw [mul_left_comm t⁻¹ φ₁ _, ← mul_assoc t⁻¹, inv_mul_cancel₀ ht.ne', one_mul]
  have hslope_neg : ∀ t ∈ Iio (0 : ℝ), t⁻¹ • (g (0 + t) - g 0) = φ₂ * ‖nF‖ ^ 2 := by
    intro t ht
    rw [mem_Iio] at ht
    have hlt : ¬ (0 ≤ t * ‖nF‖ ^ 2) := not_le.mpr (mul_neg_of_neg_of_pos ht hnF2)
    rw [hg0, sub_zero, zero_add]
    simp only [g, upwindFlux_def, hinner t, hlt, ↓reduceIte, smul_eq_mul]
    rw [mul_left_comm t⁻¹ φ₂ _, ← mul_assoc t⁻¹, inv_mul_cancel₀ ht.ne, one_mul]
  have h1 : d = φ₁ * ‖nF‖ ^ 2 := tendsto_nhds_unique
    (hslope.mono_left (nhdsWithin_mono 0 fun _ h ↦ ne_of_gt h))
    (tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun t ht ↦ (hslope_pos t ht).symm))
  have h2 : d = φ₂ * ‖nF‖ ^ 2 := tendsto_nhds_unique
    (hslope.mono_left (nhdsWithin_mono 0 fun _ h ↦ ne_of_lt h))
    (tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun t ht ↦ (hslope_neg t ht).symm))
  exact hφ (mul_right_cancel₀ hnF2.ne' (h1.symm.trans h2))

/-- Sigmoid-smoothed upwind numerical flux (`\eqref{eq::smoothed-flux}`):
`f_ε(φ₁, φ₂, v, n_F) := φ₁ max_ε(0, v · n_F) - φ₂ max_ε(0, v · (-n_F))`. -/
@[expose] def smoothedUpwindFlux (ε φ₁ φ₂ : ℝ) (v nF : E) : ℝ :=
  φ₁ * smoothedMax ε ⟪v, nF⟫ - φ₂ * smoothedMax ε ⟪v, -nF⟫

theorem smoothedUpwindFlux_def (ε φ₁ φ₂ : ℝ) (v nF : E) :
    smoothedUpwindFlux ε φ₁ φ₂ v nF =
      φ₁ * smoothedMax ε ⟪v, nF⟫ - φ₂ * smoothedMax ε ⟪v, -nF⟫ := rfl

/-- Consistency of the smoothed upwind flux: `f_ε(φ̄, φ̄, v, n_F) = φ̄ (v · n_F)`. -/
@[simp, grind =]
theorem smoothedUpwindFlux_consistent (ε φ : ℝ) (v nF : E) :
    smoothedUpwindFlux ε φ φ v nF = φ * ⟪v, nF⟫ := by
  have hs := scaledSigmoid_add_neg ε ⟪v, nF⟫
  simp only [smoothedUpwindFlux_def, smoothedMax_def, inner_neg_right]
  calc φ * (scaledSigmoid ε ⟪v, nF⟫ * ⟪v, nF⟫) - φ * (scaledSigmoid ε (-⟪v, nF⟫) * -⟪v, nF⟫)
      = φ * (scaledSigmoid ε ⟪v, nF⟫ + scaledSigmoid ε (-⟪v, nF⟫)) * ⟪v, nF⟫ := by ring
    _ = φ * ⟪v, nF⟫ := by rw [hs, mul_one]

/-- `C^∞` smoothness of `scaledSigmoid ε` on `ℝ`. -/
theorem contDiff_scaledSigmoid (ε : ℝ) : ContDiff ℝ ⊤ (scaledSigmoid ε) :=
  (contDiff_id.div_const ε).sigmoid

/-- `C^∞` smoothness of `smoothedMax ε` on `ℝ`. -/
theorem contDiff_smoothedMax (ε : ℝ) : ContDiff ℝ ⊤ (smoothedMax ε) :=
  (contDiff_scaledSigmoid ε).mul contDiff_id

/-- `C^∞` differentiability of `smoothedUpwindFlux` with respect to `v` (Section 3.2.3). -/
theorem contDiff_smoothedUpwindFlux (ε φ₁ φ₂ : ℝ) (nF : E) :
    ContDiff ℝ ⊤ (fun v : E ↦ smoothedUpwindFlux ε φ₁ φ₂ v nF) := by
  have h1 : ContDiff ℝ ⊤ (fun v : E ↦ ⟪v, nF⟫) := ContDiff.inner ℝ contDiff_id contDiff_const
  have h2 : ContDiff ℝ ⊤ (fun v : E ↦ ⟪v, -nF⟫) := ContDiff.inner ℝ contDiff_id contDiff_const
  exact (contDiff_const.mul ((contDiff_smoothedMax ε).comp h1)).sub
    (contDiff_const.mul ((contDiff_smoothedMax ε).comp h2))

/-- Pointwise bound `|max_ε(0, x) - max(0, x)| ≤ |x| * Real.sigmoid (-|x| / ε)`. -/
theorem abs_smoothedMax_sub_max_le (ε x : ℝ) :
    |smoothedMax ε x - max 0 x| ≤ |x| * Real.sigmoid (-|x| / ε) := by
  rcases le_total 0 x with hx | hx
  · have hs : 1 - Real.sigmoid (x / ε) = Real.sigmoid (-x / ε) := by
      have := scaledSigmoid_add_neg ε x; simp only [scaledSigmoid_def] at this; linarith
    rw [smoothedMax_def, scaledSigmoid_def, max_eq_right hx,
      show Real.sigmoid (x / ε) * x - x = -(x * Real.sigmoid (-x / ε)) by rw [← hs]; ring,
      abs_neg, abs_mul, abs_of_nonneg hx, abs_of_nonneg (Real.sigmoid_nonneg _)]
  · simp only [smoothedMax_def, scaledSigmoid_def, max_eq_left hx, sub_zero, abs_of_nonpos hx,
      neg_neg, abs_mul, abs_of_nonneg (Real.sigmoid_nonneg _)]
    rw [mul_comm]

private theorem abs_mul_sigmoid_neg_div_le {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    |x| * Real.sigmoid (-|x| / ε) ≤ ε / Real.exp 1 := by
  set u : ℝ := |x| / ε
  have hu : 0 ≤ u := div_nonneg (abs_nonneg x) hε.le
  have hexp_pos : 0 < Real.exp u := Real.exp_pos u
  have hsig : Real.sigmoid (-u) ≤ (Real.exp u)⁻¹ := by
    simp only [Real.sigmoid, neg_neg]; exact inv_anti₀ hexp_pos (by linarith)
  have hu_exp : u ≤ Real.exp u / Real.exp 1 := by
    have h1 := Real.add_one_le_exp (u - 1); rw [Real.exp_sub] at h1; linarith
  rw [neg_div]; nth_rw 1 [show |x| = ε * u from (mul_div_cancel₀ |x| hε.ne').symm]; rw [mul_assoc]
  calc ε * (u * Real.sigmoid (-u)) ≤ ε * (u * (Real.exp u)⁻¹) := by gcongr
    _ ≤ ε * ((Real.exp u / Real.exp 1) / Real.exp u) := by rw [← div_eq_mul_inv]; gcongr
    _ = ε / Real.exp 1 := by field_simp [hexp_pos.ne', (Real.exp_pos 1).ne']

/-- Uniform `O(ε)` bound `|max_ε(0, x) - max(0, x)| ≤ ε / exp 1` for `ε > 0`. -/
theorem abs_smoothedMax_sub_max_le_uniform {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    |smoothedMax ε x - max 0 x| ≤ ε / Real.exp 1 :=
  (abs_smoothedMax_sub_max_le ε x).trans (abs_mul_sigmoid_neg_div_le hε x)

/-- Quantitative approximation bound between `f_ε` and the exact upwind flux `f`. -/
theorem abs_smoothedUpwindFlux_sub_upwindFlux_le (ε φ₁ φ₂ : ℝ) (v nF : E) :
    |smoothedUpwindFlux ε φ₁ φ₂ v nF - upwindFlux φ₁ φ₂ v nF| ≤
      (|φ₁| + |φ₂|) * (|⟪v, nF⟫| * Real.sigmoid (-|⟪v, nF⟫| / ε)) := by
  rw [smoothedUpwindFlux_def, upwindFlux_eq_max_neg, inner_neg_right]
  have h1 := abs_smoothedMax_sub_max_le ε ⟪v, nF⟫
  have h2 := abs_smoothedMax_sub_max_le ε ⟪v, -nF⟫; rw [inner_neg_right, abs_neg] at h2
  calc |(φ₁ * smoothedMax ε ⟪v, nF⟫ - φ₂ * smoothedMax ε (-⟪v, nF⟫)) -
          (φ₁ * max 0 ⟪v, nF⟫ - φ₂ * max 0 (-⟪v, nF⟫))|
      = |φ₁ * (smoothedMax ε ⟪v, nF⟫ - max 0 ⟪v, nF⟫) -
          φ₂ * (smoothedMax ε (-⟪v, nF⟫) - max 0 (-⟪v, nF⟫))| := by ring_nf
    _ ≤ |φ₁| * |smoothedMax ε ⟪v, nF⟫ - max 0 ⟪v, nF⟫| +
          |φ₂| * |smoothedMax ε (-⟪v, nF⟫) - max 0 (-⟪v, nF⟫)| := by
        simpa [abs_mul] using abs_sub (φ₁ * (smoothedMax ε ⟪v, nF⟫ - max 0 ⟪v, nF⟫))
          (φ₂ * (smoothedMax ε (-⟪v, nF⟫) - max 0 (-⟪v, nF⟫)))
    _ ≤ |φ₁| * (|⟪v, nF⟫| * Real.sigmoid (-|⟪v, nF⟫| / ε)) +
          |φ₂| * (|⟪v, nF⟫| * Real.sigmoid (-|⟪v, nF⟫| / ε)) := by gcongr
    _ = (|φ₁| + |φ₂|) * (|⟪v, nF⟫| * Real.sigmoid (-|⟪v, nF⟫| / ε)) := by ring

/-- Uniform `O(ε)` approximation bound between `f_ε` and `f` for `ε > 0`. -/
theorem abs_smoothedUpwindFlux_sub_upwindFlux_le_uniform {ε : ℝ} (hε : 0 < ε)
    (φ₁ φ₂ : ℝ) (v nF : E) :
    |smoothedUpwindFlux ε φ₁ φ₂ v nF - upwindFlux φ₁ φ₂ v nF| ≤
      (|φ₁| + |φ₂|) * (ε / Real.exp 1) :=
  (abs_smoothedUpwindFlux_sub_upwindFlux_le ε φ₁ φ₂ v nF).trans
    (mul_le_mul_of_nonneg_left (abs_mul_sigmoid_neg_div_le hε ⟪v, nF⟫)
      (add_nonneg (abs_nonneg φ₁) (abs_nonneg φ₂)))

/-- Convergence `f_ε(φ₁, φ₂, v, n_F) → f(φ₁, φ₂, v, n_F)` as `ε → 0⁺`. -/
theorem tendsto_smoothedUpwindFlux (φ₁ φ₂ : ℝ) (v nF : E) :
    Filter.Tendsto (fun ε ↦ smoothedUpwindFlux ε φ₁ φ₂ v nF)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (upwindFlux φ₁ φ₂ v nF)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0),
      ‖smoothedUpwindFlux ε φ₁ φ₂ v nF - upwindFlux φ₁ φ₂ v nF‖ ≤
        (|φ₁| + |φ₂|) * (ε / Real.exp 1) :=
    eventually_nhdsWithin_of_forall fun ε hε ↦ by
      rw [Real.norm_eq_abs]; exact abs_smoothedUpwindFlux_sub_upwindFlux_le_uniform hε φ₁ φ₂ v nF
  have hcont : Continuous (fun ε : ℝ ↦ (|φ₁| + |φ₂|) * (ε / Real.exp 1)) := by fun_prop
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound
    (by simpa using (hcont.continuousWithinAt (x := (0 : ℝ)) (s := Ioi 0)).tendsto)

end SmoothedUpwinding
end Papers.arxiv_2305_03020

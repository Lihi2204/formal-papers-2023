module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianci Huang, Charles Naudet, Matthew J.
   Zahr, "High-order implicit shock tracking boundary conditions for flows with parametrized
   shocks", arXiv:2304.11427 (v1), https://arxiv.org/abs/2304.11427v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.BrokenPolynomial
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
public import Papers.arxiv_2304_11427.TransformedConservation
public import TauCeti.MeasureTheory.Integral.DivergenceTheorem.Box

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Calculus.FDeriv.Adjugate

/-!
# High-Order Discontinuous Galerkin Function Spaces and Reference Weak Form

This module formalizes, under standard Lean axioms, the high-order discontinuous Galerkin (DG)
trial/test spaces, continuous Galerkin (CG) domain-mapping spaces, consistent/conservative
reference numerical fluxes, and the elemental DG weak form of the transformed conservation law
from `arXiv:2304.11427v1` (Section 2.3).

## Main declarations

* **DG trial/test spaces and CG domain-mapping spaces**:
  `dgDomainMeasure`, `dgFnSpace`, `dgFnSpace_def`, `mem_dgFnSpace_iff`, `dgFnSpace_mono`,
  `mem_dgFnSpace_of_mem_brokenPolySubmodule`, `const_mem_dgFnSpace`, `dgSpace`, `dgSpace_def`,
  `mem_dgSpace_iff`, `dgSpace_mono`, `toDgSpace`, `const_mem_dgSpace`, `dgElemPolySpace`,
  `dgElemPolySpace_def`, `finrank_dgElemPolySpace`, `finrank_dgElemPolySpace_lt`,
  `finrank_dgElemPolySpace_lt_succ`, `dgCellRep`, `dgFnAssemble`, `dgAssemble`,
  `dgCellRep_dgAssemble`, `dgAssemble_dgCellRep`, `dgAssemble_injective`, `dgSpaceEquiv`,
  `moduleFinite_dgSpace`, `finrank_dgSpace`, `finrank_dgSpace_lt`, `finrank_dgSpace_lt_succ`,
  `cgSpace`, `cgCellRep`, `cgCellRep_injective`, `moduleFinite_cgSpace`, `finrank_cgSpace_le`,
  `domainMapSpace`, `domainMapSpaceEquiv`, `moduleFinite_domainMapSpace`, `finrank_domainMapSpace`,
  `restrictToDomainMap`, `affine_mem_domainMapSpace`, `quadraticShear2D_mem_domainMapSpace`.
* **Transformed numerical fluxes and elemental DG weak form**:
  `IsConsistentRefNumFlux`, `IsConservativeRefNumFlux`, `refLaxFriedrichsFlux`,
  `directBoundaryRefFlux`, `elemDGVolumeIntegral`, `elemDGSourceIntegral`,
  `elemDGBoundaryIntegral`, `elemDGWeakResidual`, `IsElemDGWeakSol`,
  `elemDGVolumeIntegral_const_test`, `elemDGWeakResidual_congr_UMinus`,
  `interval1DFaceMeasure`, `interval1DFaceNormal`, `isElemDGWeakSol_interval1D`, `BoxFace`,
  `boxFaceMeasure`, `boxFaceNormal`, `elemDGBoundaryIntegral_box_eq_sum`,
  `elemDGBoundaryIntegral_box_eq_boxBoundarySum`, `isElemDGWeakSol_box`,
  `isElemDGWeakSol_box_freeStream`, `integral_dotProduct_conservativeRefNumFlux_add_eq_zero`,
  `elemDGBoundaryIntegral_sharedFace_add_eq_zero`,
  `integral_dotProduct_conservativeRefNumFlux_const_add_eq_zero`.

## Source correspondence

* `govern.tex` (`arXiv:2304.11427v1`, ):
  - Equations (8)–(9): `dgDomainMeasure`, `dgFnSpace`, `dgSpace`,
    `toDgSpace`, `dgElemPolySpace`, `finrank_dgElemPolySpace`, `dgCellRep`, `dgAssemble`,
    `dgSpaceEquiv`, `moduleFinite_dgSpace`, `finrank_dgSpace`, `cgSpace`, `cgCellRep`,
    `moduleFinite_cgSpace`, `domainMapSpace`, `domainMapSpaceEquiv`, `finrank_domainMapSpace`.
  - Equation (10): `IsConsistentRefNumFlux`,
    `IsConservativeRefNumFlux`, `refLaxFriedrichsFlux`, `directBoundaryRefFlux`,
    `elemDGVolumeIntegral`, `elemDGSourceIntegral`, `elemDGBoundaryIntegral`,
    `elemDGWeakResidual`, `IsElemDGWeakSol`, `isElemDGWeakSol_interval1D`,
    `isElemDGWeakSol_box`, `isElemDGWeakSol_box_freeStream`,
    `integral_dotProduct_conservativeRefNumFlux_add_eq_zero`.

## Formalization Notes

None.
-/

public section

open Filter Matrix MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace Papers.arxiv_2304_11427

/-! ### 1. DG Trial/Test Spaces $\mathcal{V}_h^p$ and CG Domain-Mapping Spaces -/

section Spaces

/-- Lebesgue measure restricted to the union `⋃ κ : K, cell κ` of reference mesh cells. -/
noncomputable abbrev dgDomainMeasure {d : ℕ} {K : Type*} (cell : K → Set (Fin d → ℝ)) :
    Measure (Fin d → ℝ) :=
  MeasureTheory.volume.restrict (⋃ κ : K, cell κ)

/-- Pointwise broken-polynomial discontinuous Galerkin function space of vector fields
`v : (Fin d → ℝ) → (Fin m → ℝ)` whose components lie in
`FiniteElement.brokenPolySubmodule volume p cell` and belong to $L^2(\bigcup_\kappa K_\kappa)$. -/
noncomputable def dgFnSpace (d m p : ℕ) {K : Type*} (cell : K → Set (Fin d → ℝ)) :
    Submodule ℝ ((Fin d → ℝ) → (Fin m → ℝ)) where
  carrier := {v | ∀ i : Fin m,
    (fun X ↦ v X i) ∈ FiniteElement.brokenPolySubmodule MeasureTheory.volume p cell ∧
      MeasureTheory.MemLp (fun X ↦ v X i) 2 (dgDomainMeasure cell)}
  zero_mem' _ := ⟨Submodule.zero_mem _, MeasureTheory.MemLp.zero⟩
  add_mem' {v₁ v₂} hv₁ hv₂ i := ⟨by
    change (fun X ↦ v₁ X i) + (fun X ↦ v₂ X i) ∈ _
    exact Submodule.add_mem _ (hv₁ i).1 (hv₂ i).1, (hv₁ i).2.add (hv₂ i).2⟩
  smul_mem' c {v} hv i := ⟨by
    change c • (fun X ↦ v X i) ∈ _
    exact Submodule.smul_mem _ c (hv i).1, (hv i).2.const_smul c⟩

theorem dgFnSpace_def (d m p : ℕ) {K : Type*} (cell : K → Set (Fin d → ℝ)) :
    (dgFnSpace d m p cell : Set ((Fin d → ℝ) → (Fin m → ℝ))) =
      {v | ∀ i : Fin m,
        (fun X ↦ v X i) ∈ FiniteElement.brokenPolySubmodule MeasureTheory.volume p cell ∧
          MeasureTheory.MemLp (fun X ↦ v X i) 2 (dgDomainMeasure cell)} := by rfl

@[simp, grind =]
theorem mem_dgFnSpace_iff {d m p : ℕ} {K : Type*} {cell : K → Set (Fin d → ℝ)}
    {v : (Fin d → ℝ) → (Fin m → ℝ)} :
    v ∈ dgFnSpace d m p cell ↔ ∀ i : Fin m,
      (fun X ↦ v X i) ∈ FiniteElement.brokenPolySubmodule MeasureTheory.volume p cell ∧
        MeasureTheory.MemLp (fun X ↦ v X i) 2 (dgDomainMeasure cell) := by rfl

/-- Monotonicity of `dgFnSpace d m p cell` with respect to polynomial degree `p`. -/
theorem dgFnSpace_mono {d m p p' : ℕ} {K : Type*} (cell : K → Set (Fin d → ℝ)) (hle : p ≤ p') :
    dgFnSpace d m p cell ≤ dgFnSpace d m p' cell := fun _ hv i ↦ by
  obtain ⟨hbp, hlp⟩ := mem_dgFnSpace_iff.mp hv i
  refine ⟨FiniteElement.mem_brokenPolySubmodule_iff.mpr fun κ ↦ ?_, hlp⟩
  obtain ⟨q, hq, hae⟩ := FiniteElement.mem_brokenPolySubmodule_iff.mp hbp κ
  exact ⟨q, Module.polyFunSubmodule_mono hle hq, hae⟩

private theorem ae_cell_of_ae_dgDomainMeasure {d : ℕ} {K : Type*} {cell : K → Set (Fin d → ℝ)}
    (κ : K) {p : (Fin d → ℝ) → Prop} (h : ∀ᵐ X ∂(dgDomainMeasure cell), p X) :
    ∀ᵐ X ∂(MeasureTheory.volume.restrict (cell κ)), p X :=
  h.filter_mono (ae_mono (Measure.restrict_mono (Set.subset_iUnion cell κ) le_rfl))

/-- Canonical discontinuous Galerkin trial/test space $\mathcal{V}_h^p \subseteq [L^2(\Omega_0)]^m$
of $L^2(\bigcup_\kappa K_\kappa)$ equivalence-class tuples whose components agree
`volume.restrict (cell κ)`-almost everywhere with a degree-`≤ p` polynomial on each `cell κ`. -/
noncomputable def dgSpace (d m p : ℕ) {K : Type*} (cell : K → Set (Fin d → ℝ)) :
    Submodule ℝ (Fin m → MeasureTheory.Lp ℝ 2 (dgDomainMeasure cell)) where
  carrier := {v | ∀ i : Fin m, ∀ κ : K,
    ∃ q ∈ Module.polyFunSubmodule (Fin d → ℝ) p,
      (v i : (Fin d → ℝ) → ℝ) =ᵐ[MeasureTheory.volume.restrict (cell κ)] q}
  zero_mem' _ κ :=
    ⟨0, Submodule.zero_mem _,
      ae_cell_of_ae_dgDomainMeasure κ (Lp.coeFn_zero ℝ 2 (dgDomainMeasure cell))⟩
  add_mem' {v₁ v₂} hv₁ hv₂ i κ := by
    obtain ⟨q₁, hq₁, hae₁⟩ := hv₁ i κ; obtain ⟨q₂, hq₂, hae₂⟩ := hv₂ i κ
    refine ⟨q₁ + q₂, Submodule.add_mem _ hq₁ hq₂, ?_⟩
    filter_upwards [ae_cell_of_ae_dgDomainMeasure κ (Lp.coeFn_add (v₁ i) (v₂ i)), hae₁, hae₂]
      with X hadd h₁ h₂
    exact hadd.trans (congrArg₂ (· + ·) h₁ h₂)
  smul_mem' c {v} hv i κ := by
    obtain ⟨q, hq, hae⟩ := hv i κ
    refine ⟨c • q, Submodule.smul_mem _ c hq, ?_⟩
    filter_upwards [ae_cell_of_ae_dgDomainMeasure κ (Lp.coeFn_smul c (v i)), hae] with X hsm h₁
    exact hsm.trans (congrArg (c • ·) h₁)

theorem dgSpace_def (d m p : ℕ) {K : Type*} (cell : K → Set (Fin d → ℝ)) :
    (dgSpace d m p cell : Set (Fin m → MeasureTheory.Lp ℝ 2 (dgDomainMeasure cell))) =
      {v | ∀ i : Fin m, ∀ κ : K,
        ∃ q ∈ Module.polyFunSubmodule (Fin d → ℝ) p,
          (v i : (Fin d → ℝ) → ℝ) =ᵐ[MeasureTheory.volume.restrict (cell κ)] q} := by rfl

@[simp, grind =]
theorem mem_dgSpace_iff {d m p : ℕ} {K : Type*} {cell : K → Set (Fin d → ℝ)}
    {v : Fin m → MeasureTheory.Lp ℝ 2 (dgDomainMeasure cell)} :
    v ∈ dgSpace d m p cell ↔ ∀ i : Fin m, ∀ κ : K,
      ∃ q ∈ Module.polyFunSubmodule (Fin d → ℝ) p,
        (v i : (Fin d → ℝ) → ℝ) =ᵐ[MeasureTheory.volume.restrict (cell κ)] q := by rfl

/-- Monotonicity of `dgSpace d m p cell` with respect to polynomial degree `p`. -/
theorem dgSpace_mono {d m p p' : ℕ} {K : Type*} (cell : K → Set (Fin d → ℝ)) (hle : p ≤ p') :
    dgSpace d m p cell ≤ dgSpace d m p' cell := fun _ hv i κ ↦ by
  obtain ⟨q, hq, hae⟩ := mem_dgSpace_iff.mp hv i κ
  exact ⟨q, Module.polyFunSubmodule_mono hle hq, hae⟩

/-- Quotient projection linear map `dgFnSpace d m p cell →ₗ[ℝ] dgSpace d m p cell` sending each
pointwise broken-polynomial $L^2$ vector field to its componentwise $L^2(\bigcup_\kappa K_\kappa)$
equivalence class. -/
noncomputable def toDgSpace (d m p : ℕ) {K : Type*} (cell : K → Set (Fin d → ℝ)) :
    dgFnSpace d m p cell →ₗ[ℝ] dgSpace d m p cell where
  toFun v := ⟨fun i ↦ (mem_dgFnSpace_iff.mp v.2 i).2.toLp (fun X ↦ v.1 X i), fun i κ ↦ by
    obtain ⟨q, hq, hae⟩ :=
      FiniteElement.mem_brokenPolySubmodule_iff.mp (mem_dgFnSpace_iff.mp v.2 i).1 κ
    exact ⟨q, hq, Filter.EventuallyEq.trans
      (ae_cell_of_ae_dgDomainMeasure κ (mem_dgFnSpace_iff.mp v.2 i).2.coeFn_toLp) hae⟩⟩
  map_add' v₁ v₂ := by
    ext i : 2
    change (mem_dgFnSpace_iff.mp (v₁ + v₂).2 i).2.toLp (fun X ↦ (v₁ + v₂).1 X i) =
      (mem_dgFnSpace_iff.mp v₁.2 i).2.toLp (fun X ↦ v₁.1 X i) +
        (mem_dgFnSpace_iff.mp v₂.2 i).2.toLp (fun X ↦ v₂.1 X i)
    rw [Lp.ext_iff]
    filter_upwards [(mem_dgFnSpace_iff.mp (v₁ + v₂).2 i).2.coeFn_toLp,
      Lp.coeFn_add ((mem_dgFnSpace_iff.mp v₁.2 i).2.toLp _)
        ((mem_dgFnSpace_iff.mp v₂.2 i).2.toLp _),
      (mem_dgFnSpace_iff.mp v₁.2 i).2.coeFn_toLp,
      (mem_dgFnSpace_iff.mp v₂.2 i).2.coeFn_toLp] with X h₁₂ hadd h₁ h₂
    exact h₁₂.trans <| (congrArg₂ (· + ·) h₁.symm h₂.symm).trans hadd.symm
  map_smul' c v := by
    ext i : 2
    change (mem_dgFnSpace_iff.mp (c • v).2 i).2.toLp (fun X ↦ (c • v).1 X i) =
      c • (mem_dgFnSpace_iff.mp v.2 i).2.toLp (fun X ↦ v.1 X i)
    rw [Lp.ext_iff]
    filter_upwards [(mem_dgFnSpace_iff.mp (c • v).2 i).2.coeFn_toLp,
      Lp.coeFn_smul c ((mem_dgFnSpace_iff.mp v.2 i).2.toLp _),
      (mem_dgFnSpace_iff.mp v.2 i).2.coeFn_toLp] with X hcv hsm hv
    exact hcv.trans <| (congrArg (c • ·) hv.symm).trans hsm.symm

@[simp, grind =]
theorem toDgSpace_apply (d m p : ℕ) {K : Type*} (cell : K → Set (Fin d → ℝ))
    (v : dgFnSpace d m p cell) (i : Fin m) :
    (toDgSpace d m p cell v).1 i = (mem_dgFnSpace_iff.mp v.2 i).2.toLp (fun X ↦ v.1 X i) := by rfl

private theorem restrict_biUnion_finset_le_sum {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) (f : ι → Set α) :
    μ.restrict (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, μ.restrict (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Measure.restrict_union_le _ _).trans (add_le_add le_rfl ih)

private theorem memLp_finset_sum_measure {α E ι : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {f : α → E} {p : ℝ≥0∞} (s : Finset ι) (ν : ι → Measure α)
    (hf : ∀ i ∈ s, MemLp f p (ν i)) : MemLp f p (∑ i ∈ s, ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add_measure
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem memLp_of_mem_brokenPolySubmodule {d p : ℕ} {K : Type*} [Finite K]
    {cell : K → Set (Fin d → ℝ)} (hmeas : ∀ κ : K, MeasurableSet (cell κ))
    (hcomp : ∀ κ : K, IsCompact (cell κ)) {f : (Fin d → ℝ) → ℝ}
    (hf : f ∈ FiniteElement.brokenPolySubmodule MeasureTheory.volume p cell) :
    MeasureTheory.MemLp f 2 (dgDomainMeasure cell) := by
  have _ : Fintype K := Fintype.ofFinite K
  have hcell : ∀ κ : K, MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (cell κ)) := by
    intro κ
    obtain ⟨q, hq, hae⟩ := FiniteElement.mem_brokenPolySubmodule_iff.mp hf κ
    have hq_cont : Continuous q :=
      (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hq).1.continuous
    obtain ⟨C, hC⟩ := (hcomp κ).exists_bound_of_continuousOn hq_cont.continuousOn
    have _ : IsFiniteMeasure (MeasureTheory.volume.restrict (cell κ)) :=
      ⟨by simp [(hcomp κ).measure_lt_top]⟩
    exact (MemLp.of_bound hq_cont.aestronglyMeasurable C
      ((ae_restrict_mem (hmeas κ)).mono fun x hx ↦ hC x hx)).ae_eq hae.symm
  have hle : dgDomainMeasure cell ≤ ∑ κ : K, MeasureTheory.volume.restrict (cell κ) := by
    simpa only [Finset.mem_univ, Set.iUnion_true] using
      restrict_biUnion_finset_le_sum (MeasureTheory.volume : Measure (Fin d → ℝ)) Finset.univ cell
  exact (memLp_finset_sum_measure Finset.univ _ fun κ _ ↦ hcell κ).mono_measure hle

/-- On a finite mesh of compact measurable cells, any componentwise broken-polynomial vector field
automatically satisfies the $L^2$ regularity condition and belongs to `dgFnSpace d m p cell`. -/
theorem mem_dgFnSpace_of_mem_brokenPolySubmodule {d m p : ℕ} {K : Type*} [Finite K]
    {cell : K → Set (Fin d → ℝ)} (hmeas : ∀ κ : K, MeasurableSet (cell κ))
    (hcomp : ∀ κ : K, IsCompact (cell κ)) {v : (Fin d → ℝ) → (Fin m → ℝ)}
    (hv : ∀ i : Fin m,
      (fun X ↦ v X i) ∈ FiniteElement.brokenPolySubmodule MeasureTheory.volume p cell) :
    v ∈ dgFnSpace d m p cell :=
  mem_dgFnSpace_iff.mpr fun i ↦ ⟨hv i, memLp_of_mem_brokenPolySubmodule hmeas hcomp (hv i)⟩

/-- Every global constant vector field belongs to `dgFnSpace d m p cell`. -/
theorem const_mem_dgFnSpace {d m p : ℕ} {K : Type*} [Finite K] {cell : K → Set (Fin d → ℝ)}
    (hmeas : ∀ κ : K, MeasurableSet (cell κ)) (hcomp : ∀ κ : K, IsCompact (cell κ))
    (c : Fin m → ℝ) : (fun _ : Fin d → ℝ ↦ c) ∈ dgFnSpace d m p cell :=
  mem_dgFnSpace_of_mem_brokenPolySubmodule hmeas hcomp fun i ↦
    FiniteElement.const_mem_brokenPolySubmodule MeasureTheory.volume p cell (c i)

/-- Every constant vector field projects into `dgSpace d m p cell`. -/
theorem const_mem_dgSpace {d m p : ℕ} {K : Type*} [Finite K] {cell : K → Set (Fin d → ℝ)}
    (hmeas : ∀ κ : K, MeasurableSet (cell κ)) (hcomp : ∀ κ : K, IsCompact (cell κ))
    (c : Fin m → ℝ) :
    (toDgSpace d m p cell ⟨fun _ ↦ c, const_mem_dgFnSpace hmeas hcomp c⟩).1 ∈
      dgSpace d m p cell :=
  (toDgSpace d m p cell ⟨fun _ ↦ c, const_mem_dgFnSpace hmeas hcomp c⟩).2

/-- Product of elementwise degree-`≤ p` vector polynomial spaces `K → Fin m → 𝒫_p(ℝ^d)`. -/
abbrev dgElemPolySpace (K : Type*) (d m p : ℕ) : Type _ :=
  K → Fin m → Module.polyFunSubmodule (Fin d → ℝ) p

theorem dgElemPolySpace_def (K : Type*) (d m p : ℕ) :
    dgElemPolySpace K d m p = (K → Fin m → Module.polyFunSubmodule (Fin d → ℝ) p) := by rfl

/-- Exact dimension `N_u = |K| · m · (d + p).choose p` of `dgElemPolySpace K d m p`. -/
theorem finrank_dgElemPolySpace (K : Type*) [Fintype K] (d m p : ℕ) :
    Module.finrank ℝ (dgElemPolySpace K d m p) = Fintype.card K * m * (d + p).choose p := by
  change Module.finrank ℝ (K → Fin m → Module.polyFunSubmodule (Fin d → ℝ) p) = _
  rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype]
  simp [Module.finrank_polyFunSubmodule, Finset.sum_const, smul_eq_mul, mul_assoc]

private theorem choose_add_strictMono {d : ℕ} (hd : 0 < d) {p p' : ℕ} (hlt : p < p') :
    (d + p).choose p < (d + p').choose p' := by
  have step : ∀ q : ℕ, (d + q).choose q < (d + (q + 1)).choose (q + 1) := fun q ↦ by
    rw [show d + (q + 1) = (d + q) + 1 by omega, Nat.choose_succ_succ']
    exact Nat.lt_add_of_pos_right (Nat.choose_pos (by omega))
  induction p' with
  | zero => exact (Nat.not_lt_zero p hlt).elim
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | rfl
    · exact (ih hlt').trans (step k)
    · exact step p

/-- Strict degree-of-freedom enrichment for `dgElemPolySpace`. -/
theorem finrank_dgElemPolySpace_lt (K : Type*) [Finite K] [Nonempty K] {d m p p' : ℕ}
    (hd : 0 < d) (hm : 0 < m) (hlt : p < p') :
    Module.finrank ℝ (dgElemPolySpace K d m p) < Module.finrank ℝ (dgElemPolySpace K d m p') := by
  have _ : Fintype K := Fintype.ofFinite K
  rw [finrank_dgElemPolySpace, finrank_dgElemPolySpace]
  exact Nat.mul_lt_mul_of_pos_left (choose_add_strictMono hd hlt) (Nat.mul_pos Fintype.card_pos hm)

/-- Enriched degree `p' = p + 1` strictly increases the DG DoF count $N_u < N_u'$. -/
theorem finrank_dgElemPolySpace_lt_succ (K : Type*) [Finite K] [Nonempty K] {d m : ℕ}
    (hd : 0 < d) (hm : 0 < m) (p : ℕ) :
    Module.finrank ℝ (dgElemPolySpace K d m p) <
      Module.finrank ℝ (dgElemPolySpace K d m (p + 1)) :=
  finrank_dgElemPolySpace_lt K hd hm (Nat.lt_succ_self p)

/-- Cellwise polynomial representation linear map `dgSpace d m p cell →ₗ[ℝ] dgElemPolySpace`. -/
noncomputable def dgCellRep (d m p : ℕ) {K : Type*} (cell : K → Set (Fin d → ℝ))
    (hint : ∀ κ : K, (interior (cell κ)).Nonempty) :
    dgSpace d m p cell →ₗ[ℝ] dgElemPolySpace K d m p where
  toFun v κ i :=
    FiniteElement.cellPolyRep MeasureTheory.volume p cell κ (hint κ)
      ⟨(v.1 i : (Fin d → ℝ) → ℝ), FiniteElement.mem_brokenPolySubmodule_iff.mpr (v.2 i)⟩
  map_add' v₁ v₂ := by
    ext κ i X
    let u₁ : FiniteElement.brokenPolySubmodule MeasureTheory.volume p cell :=
      ⟨(v₁.1 i : (Fin d → ℝ) → ℝ), FiniteElement.mem_brokenPolySubmodule_iff.mpr (v₁.2 i)⟩
    let u₂ : FiniteElement.brokenPolySubmodule MeasureTheory.volume p cell :=
      ⟨(v₂.1 i : (Fin d → ℝ) → ℝ), FiniteElement.mem_brokenPolySubmodule_iff.mpr (v₂.2 i)⟩
    have heq : FiniteElement.cellPolyRep MeasureTheory.volume p cell κ (hint κ)
        ⟨((v₁ + v₂).1 i : (Fin d → ℝ) → ℝ),
          FiniteElement.mem_brokenPolySubmodule_iff.mpr ((v₁ + v₂).2 i)⟩ =
        FiniteElement.cellPolyRep MeasureTheory.volume p cell κ (hint κ) u₁ +
          FiniteElement.cellPolyRep MeasureTheory.volume p cell κ (hint κ) u₂ := by
      refine FiniteElement.cellPolyRep_unique (hint κ) ?_
      filter_upwards [ae_cell_of_ae_dgDomainMeasure κ (Lp.coeFn_add (v₁.1 i) (v₂.1 i)),
        FiniteElement.ae_eq_cellPolyRep MeasureTheory.volume p cell κ (hint κ) u₁,
        FiniteElement.ae_eq_cellPolyRep MeasureTheory.volume p cell κ (hint κ) u₂]
        with Y hadd h₁ h₂
      exact hadd.trans (congrArg₂ (· + ·) h₁ h₂)
    exact congrFun (congrArg Subtype.val heq) X
  map_smul' c v := by
    ext κ i X
    let u : FiniteElement.brokenPolySubmodule MeasureTheory.volume p cell :=
      ⟨(v.1 i : (Fin d → ℝ) → ℝ), FiniteElement.mem_brokenPolySubmodule_iff.mpr (v.2 i)⟩
    have heq : FiniteElement.cellPolyRep MeasureTheory.volume p cell κ (hint κ)
        ⟨((c • v).1 i : (Fin d → ℝ) → ℝ),
          FiniteElement.mem_brokenPolySubmodule_iff.mpr ((c • v).2 i)⟩ =
        c • FiniteElement.cellPolyRep MeasureTheory.volume p cell κ (hint κ) u := by
      refine FiniteElement.cellPolyRep_unique (hint κ) ?_
      filter_upwards [ae_cell_of_ae_dgDomainMeasure κ (Lp.coeFn_smul c (v.1 i)),
        FiniteElement.ae_eq_cellPolyRep MeasureTheory.volume p cell κ (hint κ) u]
        with Y hsm h₁
      exact hsm.trans (congrArg (c • ·) h₁)
    exact congrFun (congrArg Subtype.val heq) X

@[simp, grind =]
theorem dgCellRep_apply (d m p : ℕ) {K : Type*} (cell : K → Set (Fin d → ℝ))
    (hint : ∀ κ : K, (interior (cell κ)).Nonempty) (v : dgSpace d m p cell) (κ : K) (i : Fin m) :
    dgCellRep d m p cell hint v κ i =
      FiniteElement.cellPolyRep MeasureTheory.volume p cell κ (hint κ)
        ⟨(v.1 i : (Fin d → ℝ) → ℝ),
          FiniteElement.mem_brokenPolySubmodule_iff.mpr (mem_dgSpace_iff.mp v.2 i)⟩ := by rfl

theorem dgCellRep_toDgSpace (d m p : ℕ) {K : Type*} (cell : K → Set (Fin d → ℝ))
    (hint : ∀ κ : K, (interior (cell κ)).Nonempty) (v : dgFnSpace d m p cell)
    (κ : K) (i : Fin m) :
    dgCellRep d m p cell hint (toDgSpace d m p cell v) κ i =
      FiniteElement.cellPolyRep MeasureTheory.volume p cell κ (hint κ)
        ⟨fun X ↦ v.1 X i, (mem_dgFnSpace_iff.mp v.2 i).1⟩ := by
  rw [dgCellRep_apply]
  exact FiniteElement.cellPolyRep_unique (hint κ) <| Filter.EventuallyEq.trans
    (ae_cell_of_ae_dgDomainMeasure κ (mem_dgFnSpace_iff.mp v.2 i).2.coeFn_toLp)
    (FiniteElement.ae_eq_cellPolyRep MeasureTheory.volume p cell κ (hint κ)
      ⟨fun X ↦ v.1 X i, (mem_dgFnSpace_iff.mp v.2 i).1⟩)

section FiniteMeshDG

variable (d m p : ℕ) {K : Type*} [Finite K] (cell : K → Set (Fin d → ℝ))
  (hmeas : ∀ κ : K, MeasurableSet (cell κ)) (hcomp : ∀ κ : K, IsCompact (cell κ))
  (hdisj : Pairwise (Function.onFun (MeasureTheory.AEDisjoint MeasureTheory.volume) cell))

/-- Pointwise cellwise assembly linear map `dgElemPolySpace K d m p →ₗ[ℝ] dgFnSpace d m p cell`. -/
noncomputable def dgFnAssemble : dgElemPolySpace K d m p →ₗ[ℝ] dgFnSpace d m p cell where
  toFun P :=
    ⟨fun X i ↦ (FiniteElement.assembleBrokenPoly MeasureTheory.volume p cell hmeas hdisj
        (fun κ ↦ P κ i) : (Fin d → ℝ) → ℝ) X,
      mem_dgFnSpace_of_mem_brokenPolySubmodule hmeas hcomp fun i ↦
        (FiniteElement.assembleBrokenPoly MeasureTheory.volume p cell hmeas hdisj
          (fun κ ↦ P κ i)).2⟩
  map_add' P₁ P₂ := by
    ext X i
    exact congrFun (congrArg Subtype.val
      ((FiniteElement.assembleBrokenPoly MeasureTheory.volume p cell hmeas hdisj).map_add
        (fun κ ↦ P₁ κ i) (fun κ ↦ P₂ κ i))) X
  map_smul' c P := by
    ext X i
    exact congrFun (congrArg Subtype.val
      ((FiniteElement.assembleBrokenPoly MeasureTheory.volume p cell hmeas hdisj).map_smul
        c (fun κ ↦ P κ i))) X

@[simp, grind =]
theorem dgFnAssemble_apply (P : dgElemPolySpace K d m p) (X : Fin d → ℝ) (i : Fin m) :
    (dgFnAssemble d m p cell hmeas hcomp hdisj P : (Fin d → ℝ) → (Fin m → ℝ)) X i =
      (FiniteElement.assembleBrokenPoly MeasureTheory.volume p cell hmeas hdisj
        (fun κ ↦ P κ i) : (Fin d → ℝ) → ℝ) X := by rfl

/-- Cellwise assembly linear map `dgElemPolySpace K d m p →ₗ[ℝ] dgSpace d m p cell`. -/
noncomputable def dgAssemble : dgElemPolySpace K d m p →ₗ[ℝ] dgSpace d m p cell :=
  (toDgSpace d m p cell).comp (dgFnAssemble d m p cell hmeas hcomp hdisj)

theorem dgAssemble_def : dgAssemble d m p cell hmeas hcomp hdisj =
    (toDgSpace d m p cell).comp (dgFnAssemble d m p cell hmeas hcomp hdisj) := by rfl

/-- `dgCellRep` is a left inverse to `dgAssemble`. -/
@[simp, grind =]
theorem dgCellRep_dgAssemble (hint : ∀ κ : K, (interior (cell κ)).Nonempty)
    (P : dgElemPolySpace K d m p) :
    dgCellRep d m p cell hint (dgAssemble d m p cell hmeas hcomp hdisj P) = P := by
  ext κ i X; rw [dgAssemble_def, LinearMap.comp_apply, dgCellRep_toDgSpace]
  have hsub : (⟨fun Y ↦ (dgFnAssemble d m p cell hmeas hcomp hdisj P).1 Y i,
      (mem_dgFnSpace_iff.mp (dgFnAssemble d m p cell hmeas hcomp hdisj P).2 i).1⟩ :
      FiniteElement.brokenPolySubmodule MeasureTheory.volume p cell) =
      FiniteElement.assembleBrokenPoly MeasureTheory.volume p cell hmeas hdisj
        (fun κ ↦ P κ i) := by ext Y; rfl
  rw [hsub, FiniteElement.cellPolyRep_assembleBrokenPoly]

/-- `dgAssemble` is a left inverse to `dgCellRep`. -/
@[simp, grind =]
theorem dgAssemble_dgCellRep (hint : ∀ κ : K, (interior (cell κ)).Nonempty)
    (v : dgSpace d m p cell) :
    dgAssemble d m p cell hmeas hcomp hdisj (dgCellRep d m p cell hint v) = v := by
  let P := dgCellRep d m p cell hint v
  ext i : 2; rw [dgAssemble_def, LinearMap.comp_apply, toDgSpace_apply, Lp.ext_iff]
  refine (mem_dgFnSpace_iff.mp (dgFnAssemble d m p cell hmeas hcomp hdisj P).2 i).2.coeFn_toLp.trans
    ((ae_eq_restrict_iUnion_iff cell _ _).mpr fun κ ↦ ?_)
  exact (FiniteElement.ae_eq_assembleBrokenPolyFun hmeas hdisj (fun κ' ↦ P κ' i) κ).trans
    (FiniteElement.ae_eq_cellPolyRep MeasureTheory.volume p cell κ (hint κ)
      ⟨(v.1 i : (Fin d → ℝ) → ℝ), FiniteElement.mem_brokenPolySubmodule_iff.mpr (v.2 i)⟩).symm

/-- Injectivity of `dgAssemble`. -/
theorem dgAssemble_injective (hint : ∀ κ : K, (interior (cell κ)).Nonempty) :
    Function.Injective (dgAssemble d m p cell hmeas hcomp hdisj) :=
  Function.LeftInverse.injective (dgCellRep_dgAssemble d m p cell hmeas hcomp hdisj hint)

/-- Exact linear isomorphism `dgSpace d m p cell ≃ₗ[ℝ] dgElemPolySpace K d m p`. -/
noncomputable def dgSpaceEquiv (hint : ∀ κ : K, (interior (cell κ)).Nonempty) :
    dgSpace d m p cell ≃ₗ[ℝ] dgElemPolySpace K d m p :=
  LinearEquiv.ofLinearMap (dgCellRep d m p cell hint) (dgAssemble d m p cell hmeas hcomp hdisj)
    (LinearMap.ext <| dgCellRep_dgAssemble d m p cell hmeas hcomp hdisj hint)
    (LinearMap.ext <| dgAssemble_dgCellRep d m p cell hmeas hcomp hdisj hint)

@[simp, grind =]
theorem dgSpaceEquiv_apply (hint : ∀ κ : K, (interior (cell κ)).Nonempty) (v : dgSpace d m p cell) :
    dgSpaceEquiv d m p cell hmeas hcomp hdisj hint v = dgCellRep d m p cell hint v := by rfl

@[simp, grind =]
theorem dgSpaceEquiv_symm_apply (hint : ∀ κ : K, (interior (cell κ)).Nonempty)
    (P : dgElemPolySpace K d m p) :
    (dgSpaceEquiv d m p cell hmeas hcomp hdisj hint).symm P =
      dgAssemble d m p cell hmeas hcomp hdisj P := by rfl

end FiniteMeshDG

/-- Unconditional finite-dimensionality of `dgSpace d m p cell`. -/
theorem moduleFinite_dgSpace (d m p : ℕ) {K : Type*} [Finite K] (cell : K → Set (Fin d → ℝ))
    (hmeas : ∀ κ : K, MeasurableSet (cell κ)) (hcomp : ∀ κ : K, IsCompact (cell κ))
    (hdisj : Pairwise (Function.onFun (MeasureTheory.AEDisjoint MeasureTheory.volume) cell))
    (hint : ∀ κ : K, (interior (cell κ)).Nonempty) : Module.Finite ℝ (dgSpace d m p cell) :=
  Module.Finite.equiv (dgSpaceEquiv d m p cell hmeas hcomp hdisj hint).symm

/-- Unconditional exact dimension `N_u = |K| · m · (d + p).choose p` of `dgSpace d m p cell`. -/
theorem finrank_dgSpace (d m p : ℕ) {K : Type*} [Fintype K] (cell : K → Set (Fin d → ℝ))
    (hmeas : ∀ κ : K, MeasurableSet (cell κ)) (hcomp : ∀ κ : K, IsCompact (cell κ))
    (hdisj : Pairwise (Function.onFun (MeasureTheory.AEDisjoint MeasureTheory.volume) cell))
    (hint : ∀ κ : K, (interior (cell κ)).Nonempty) :
    Module.finrank ℝ (dgSpace d m p cell) = Fintype.card K * m * (d + p).choose p := by
  rw [(dgSpaceEquiv d m p cell hmeas hcomp hdisj hint).finrank_eq, finrank_dgElemPolySpace]

/-- Strict DoF increase $N_u < N_u'$ of `dgSpace` under degree enrichment `p < p'`. -/
theorem finrank_dgSpace_lt {d m p p' : ℕ} {K : Type*} [Finite K] [Nonempty K]
    (cell : K → Set (Fin d → ℝ)) (hmeas : ∀ κ : K, MeasurableSet (cell κ))
    (hcomp : ∀ κ : K, IsCompact (cell κ))
    (hdisj : Pairwise (Function.onFun (MeasureTheory.AEDisjoint MeasureTheory.volume) cell))
    (hint : ∀ κ : K, (interior (cell κ)).Nonempty) (hd : 0 < d) (hm : 0 < m) (hlt : p < p') :
    Module.finrank ℝ (dgSpace d m p cell) < Module.finrank ℝ (dgSpace d m p' cell) := by
  rw [(dgSpaceEquiv d m p cell hmeas hcomp hdisj hint).finrank_eq,
    (dgSpaceEquiv d m p' cell hmeas hcomp hdisj hint).finrank_eq]
  exact finrank_dgElemPolySpace_lt K hd hm hlt

/-- Enriched degree `p' = p + 1` strictly increases the dimension of `dgSpace`. -/
theorem finrank_dgSpace_lt_succ {d m : ℕ} (p : ℕ) {K : Type*} [Finite K] [Nonempty K]
    (cell : K → Set (Fin d → ℝ)) (hmeas : ∀ κ : K, MeasurableSet (cell κ))
    (hcomp : ∀ κ : K, IsCompact (cell κ))
    (hdisj : Pairwise (Function.onFun (MeasureTheory.AEDisjoint MeasureTheory.volume) cell))
    (hint : ∀ κ : K, (interior (cell κ)).Nonempty) (hd : 0 < d) (hm : 0 < m) :
    Module.finrank ℝ (dgSpace d m p cell) < Module.finrank ℝ (dgSpace d m (p + 1) cell) :=
  finrank_dgSpace_lt cell hmeas hcomp hdisj hint hd hm (Nat.lt_succ_self p)

/-- Continuous Galerkin scalar space $\mathcal{W}_h \subseteq C^0(\Omega_0)$ of continuous maps on
`⋃ κ, cell κ` agreeing on every cell `cell κ` with a polynomial of degree at most `q`. -/
noncomputable def cgSpace (d q : ℕ) {K : Type*} (cell : K → Set (Fin d → ℝ)) :
    Submodule ℝ C(⋃ κ : K, cell κ, ℝ) where
  carrier := {w | ∀ κ : K, ∃ P ∈ Module.polyFunSubmodule (Fin d → ℝ) q,
    ∀ X : ⋃ κ' : K, cell κ', X.1 ∈ cell κ → w X = P X.1}
  zero_mem' _ := ⟨0, Submodule.zero_mem _, fun _ _ ↦ rfl⟩
  add_mem' {_ _} hw₁ hw₂ κ := by
    obtain ⟨P₁, hP₁, heq₁⟩ := hw₁ κ; obtain ⟨P₂, hP₂, heq₂⟩ := hw₂ κ
    exact ⟨P₁ + P₂, Submodule.add_mem _ hP₁ hP₂, fun X hX ↦ by simp [heq₁ X hX, heq₂ X hX]⟩
  smul_mem' c {_} hw κ := by
    obtain ⟨P, hP, heq⟩ := hw κ
    exact ⟨c • P, Submodule.smul_mem _ c hP, fun X hX ↦ by simp [heq X hX]⟩

theorem cgSpace_def (d q : ℕ) {K : Type*} (cell : K → Set (Fin d → ℝ)) :
    (cgSpace d q cell : Set C(⋃ κ : K, cell κ, ℝ)) =
      {w | ∀ κ : K, ∃ P ∈ Module.polyFunSubmodule (Fin d → ℝ) q,
        ∀ X : ⋃ κ' : K, cell κ', X.1 ∈ cell κ → w X = P X.1} := by rfl

@[simp, grind =]
theorem mem_cgSpace_iff {d q : ℕ} {K : Type*} {cell : K → Set (Fin d → ℝ)}
    {w : C(⋃ κ : K, cell κ, ℝ)} :
    w ∈ cgSpace d q cell ↔ ∀ κ : K, ∃ P ∈ Module.polyFunSubmodule (Fin d → ℝ) q,
      ∀ X : ⋃ κ' : K, cell κ', X.1 ∈ cell κ → w X = P X.1 := by rfl

/-- Monotonicity of `cgSpace d q cell` in polynomial degree `q`. -/
theorem cgSpace_mono {d q q' : ℕ} {K : Type*} (cell : K → Set (Fin d → ℝ)) (hle : q ≤ q') :
    cgSpace d q cell ≤ cgSpace d q' cell := fun _ hw κ ↦ by
  obtain ⟨P, hP, heq⟩ := mem_cgSpace_iff.mp hw κ
  exact ⟨P, Module.polyFunSubmodule_mono hle hP, heq⟩

private theorem polyFunSubmodule_eq_of_eqOn {d q : ℕ} {C : Set (Fin d → ℝ)}
    (hint : (interior C).Nonempty) {p₁ p₂ : (Fin d → ℝ) → ℝ}
    (hp₁ : p₁ ∈ Module.polyFunSubmodule (Fin d → ℝ) q)
    (hp₂ : p₂ ∈ Module.polyFunSubmodule (Fin d → ℝ) q)
    (heq : ∀ x ∈ C, p₁ x = p₂ x) : p₁ = p₂ :=
  sub_eq_zero.mp <| FiniteElement.polyFunSubmodule_eq_zero_of_eqOn_zero hint
    (Submodule.sub_mem _ hp₁ hp₂) fun x hx ↦ sub_eq_zero.mpr (heq x hx)

/-- Cellwise polynomial restriction linear map on `cgSpace d q cell`. -/
noncomputable def cgCellRep (d q : ℕ) {K : Type*} (cell : K → Set (Fin d → ℝ))
    (hint : ∀ κ : K, (interior (cell κ)).Nonempty) :
    cgSpace d q cell →ₗ[ℝ] (K → Module.polyFunSubmodule (Fin d → ℝ) q) where
  toFun w κ := ⟨(w.2 κ).choose, (w.2 κ).choose_spec.1⟩
  map_add' w₁ w₂ := by
    ext κ x
    have h₁ := (w₁.2 κ).choose_spec; have h₂ := (w₂.2 κ).choose_spec
    have h₁₂ := ((w₁ + w₂).2 κ).choose_spec
    refine congrFun (polyFunSubmodule_eq_of_eqOn (hint κ) h₁₂.1 (Submodule.add_mem _ h₁.1 h₂.1)
      fun y hy ↦ ?_) x
    let Y : ⋃ κ' : K, cell κ' := ⟨y, Set.mem_iUnion_of_mem κ hy⟩
    change ((w₁ + w₂).2 κ).choose Y.1 = _
    rw [← h₁₂.2 Y hy, show (w₁ + w₂).1 Y = w₁.1 Y + w₂.1 Y from rfl, h₁.2 Y hy, h₂.2 Y hy]; rfl
  map_smul' c w := by
    ext κ x
    have hw := (w.2 κ).choose_spec; have hcw := ((c • w).2 κ).choose_spec
    refine congrFun (polyFunSubmodule_eq_of_eqOn (hint κ) hcw.1 (Submodule.smul_mem _ c hw.1)
      fun y hy ↦ ?_) x
    let Y : ⋃ κ' : K, cell κ' := ⟨y, Set.mem_iUnion_of_mem κ hy⟩
    change ((c • w).2 κ).choose Y.1 = _
    rw [← hcw.2 Y hy, show (c • w).1 Y = c * w.1 Y from rfl, hw.2 Y hy]; rfl

theorem cgCellRep_eq_apply {d q : ℕ} {K : Type*} {cell : K → Set (Fin d → ℝ)}
    (hint : ∀ κ : K, (interior (cell κ)).Nonempty) (w : cgSpace d q cell) {κ : K}
    (X : ⋃ κ' : K, cell κ') (hX : X.1 ∈ cell κ) :
    w.1 X = (cgCellRep d q cell hint w κ).1 X.1 := (w.2 κ).choose_spec.2 X hX

/-- `cgCellRep` is injective whenever every cell has nonempty interior. -/
theorem cgCellRep_injective (d q : ℕ) {K : Type*} (cell : K → Set (Fin d → ℝ))
    (hint : ∀ κ : K, (interior (cell κ)).Nonempty) :
    Function.Injective (cgCellRep d q cell hint) := fun w₁ w₂ h ↦ by
  ext X; obtain ⟨κ, hX⟩ := Set.mem_iUnion.mp X.2
  rw [cgCellRep_eq_apply hint w₁ X hX, cgCellRep_eq_apply hint w₂ X hX, h]

/-- Unconditional finite-dimensionality of `cgSpace d q cell`. -/
theorem moduleFinite_cgSpace (d q : ℕ) {K : Type*} [Finite K] (cell : K → Set (Fin d → ℝ))
    (hint : ∀ κ : K, (interior (cell κ)).Nonempty) : Module.Finite ℝ (cgSpace d q cell) :=
  Module.Finite.of_injective (cgCellRep d q cell hint) (cgCellRep_injective d q cell hint)

/-- Dimension upper bound `dim(cgSpace d q cell) ≤ |K| · (d + q).choose q`. -/
theorem finrank_cgSpace_le (d q : ℕ) {K : Type*} [Fintype K] (cell : K → Set (Fin d → ℝ))
    (hint : ∀ κ : K, (interior (cell κ)).Nonempty) :
    Module.finrank ℝ (cgSpace d q cell) ≤ Fintype.card K * (d + q).choose q :=
  (LinearMap.finrank_le_finrank_of_injective (cgCellRep_injective d q cell hint)).trans_eq <| by
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_polyFunSubmodule, Finset.sum_const, smul_eq_mul]

/-- Vector-valued CG domain-mapping space $[\mathcal{W}_h]^d \subseteq [C^0(\Omega_0)]^d$. -/
noncomputable def domainMapSpace (d q : ℕ) {K : Type*} (cell : K → Set (Fin d → ℝ)) :
    Submodule ℝ (Fin d → C(⋃ κ : K, cell κ, ℝ)) where
  carrier := {Gmap | ∀ i : Fin d, Gmap i ∈ cgSpace d q cell}
  zero_mem' _ := Submodule.zero_mem _
  add_mem' {_ _} hG₁ hG₂ i := Submodule.add_mem _ (hG₁ i) (hG₂ i)
  smul_mem' c {_} hG i := Submodule.smul_mem _ c (hG i)

theorem domainMapSpace_def (d q : ℕ) {K : Type*} (cell : K → Set (Fin d → ℝ)) :
    (domainMapSpace d q cell : Set (Fin d → C(⋃ κ : K, cell κ, ℝ))) =
      {Gmap | ∀ i : Fin d, Gmap i ∈ cgSpace d q cell} := by rfl

@[simp, grind =]
theorem mem_domainMapSpace_iff {d q : ℕ} {K : Type*} {cell : K → Set (Fin d → ℝ)}
    {Gmap : Fin d → C(⋃ κ : K, cell κ, ℝ)} :
    Gmap ∈ domainMapSpace d q cell ↔ ∀ i : Fin d, Gmap i ∈ cgSpace d q cell := by rfl

/-- Monotonicity of `domainMapSpace d q cell` in polynomial degree `q`. -/
theorem domainMapSpace_mono {d q q' : ℕ} {K : Type*} (cell : K → Set (Fin d → ℝ)) (hle : q ≤ q') :
    domainMapSpace d q cell ≤ domainMapSpace d q' cell := fun _ hG i ↦ cgSpace_mono cell hle (hG i)

/-- Coordinatewise linear equivalence `domainMapSpace d q cell ≃ₗ[ℝ] (Fin d → cgSpace d q cell)`. -/
def domainMapSpaceEquiv (d q : ℕ) {K : Type*} (cell : K → Set (Fin d → ℝ)) :
    domainMapSpace d q cell ≃ₗ[ℝ] (Fin d → cgSpace d q cell) where
  toFun G i := ⟨G.1 i, G.2 i⟩
  invFun W := ⟨fun i ↦ (W i).1, fun i ↦ (W i).2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp, grind =]
theorem domainMapSpaceEquiv_apply (d q : ℕ) {K : Type*} (cell : K → Set (Fin d → ℝ))
    (G : domainMapSpace d q cell) (i : Fin d) : (domainMapSpaceEquiv d q cell G i).1 = G.1 i :=
  by rfl

@[simp, grind =]
theorem domainMapSpaceEquiv_symm_apply (d q : ℕ) {K : Type*} (cell : K → Set (Fin d → ℝ))
    (W : Fin d → cgSpace d q cell) (i : Fin d) :
    ((domainMapSpaceEquiv d q cell).symm W).1 i = (W i).1 := by rfl

/-- Unconditional finite-dimensionality of `domainMapSpace d q cell`. -/
theorem moduleFinite_domainMapSpace (d q : ℕ) {K : Type*} [Finite K]
    (cell : K → Set (Fin d → ℝ)) (hint : ∀ κ : K, (interior (cell κ)).Nonempty) :
    Module.Finite ℝ (domainMapSpace d q cell) := by
  have _ : Module.Finite ℝ (cgSpace d q cell) := moduleFinite_cgSpace d q cell hint
  exact Module.Finite.equiv (domainMapSpaceEquiv d q cell).symm

/-- Exact mesh DoF count formula $N_x = \dim([\mathcal{W}_h]^d) = d \cdot \dim(\mathcal{W}_h)$. -/
theorem finrank_domainMapSpace (d q : ℕ) {K : Type*} [Finite K]
    (cell : K → Set (Fin d → ℝ)) (hint : ∀ κ : K, (interior (cell κ)).Nonempty) :
    Module.finrank ℝ (domainMapSpace d q cell) = d * Module.finrank ℝ (cgSpace d q cell) := by
  have _ : Module.Finite ℝ (cgSpace d q cell) := moduleFinite_cgSpace d q cell hint
  rw [(domainMapSpaceEquiv d q cell).finrank_eq, Module.finrank_pi_fintype]
  simp [Finset.sum_const, smul_eq_mul]

/-- Restricts a continuous map `G : (Fin d → ℝ) → (Fin d → ℝ)` on `⋃ κ : K, cell κ` to its
coordinate tuple in `Fin d → C(⋃ κ : K, cell κ, ℝ)`. -/
def restrictToDomainMap {d : ℕ} {K : Type*} (cell : K → Set (Fin d → ℝ))
    (G : (Fin d → ℝ) → (Fin d → ℝ)) (hG : ContinuousOn G (⋃ κ : K, cell κ)) :
    Fin d → C(⋃ κ : K, cell κ, ℝ) :=
  fun i ↦ ⟨fun X ↦ G X.1 i, (continuous_apply i).comp hG.domRestrict⟩

theorem restrictToDomainMap_def {d : ℕ} {K : Type*} (cell : K → Set (Fin d → ℝ))
    (G : (Fin d → ℝ) → (Fin d → ℝ)) (hG : ContinuousOn G (⋃ κ : K, cell κ)) :
    restrictToDomainMap cell G hG =
      fun i ↦ ⟨fun X ↦ G X.1 i, (continuous_apply i).comp hG.domRestrict⟩ := by rfl

@[simp, grind =]
theorem restrictToDomainMap_apply {d : ℕ} {K : Type*} (cell : K → Set (Fin d → ℝ))
    (G : (Fin d → ℝ) → (Fin d → ℝ)) (hG : ContinuousOn G (⋃ κ : K, cell κ))
    (i : Fin d) (X : ⋃ κ : K, cell κ) : restrictToDomainMap cell G hG i X = G X.1 i := by rfl

/-- Every affine map `X ↦ p₀ + L X` restricts into `domainMapSpace d q cell` for every `1 ≤ q`. -/
theorem affine_mem_domainMapSpace {d q : ℕ} {K : Type*} (cell : K → Set (Fin d → ℝ))
    (hq : 1 ≤ q) (p₀ : Fin d → ℝ) (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) :
    restrictToDomainMap cell (fun X ↦ p₀ + L X)
      (continuous_const.add L.continuous_of_finiteDimensional).continuousOn ∈
      domainMapSpace d q cell := by
  intro i; refine mem_cgSpace_iff.mpr fun _ ↦ ?_
  let P : MvPolynomial (Fin d) ℝ :=
    MvPolynomial.C (p₀ i) + ∑ j : Fin d, MvPolynomial.C (L (Pi.single j 1) i) * MvPolynomial.X j
  have hdeg : P ∈ MvPolynomial.restrictTotalDegree (Fin d) ℝ 1 :=
    (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr <| (MvPolynomial.totalDegree_add _ _).trans <|
      max_le (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le 1)
        (MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ (MvPolynomial.totalDegree_mul _ _).trans
          (by rw [MvPolynomial.totalDegree_C, zero_add]; exact (MvPolynomial.totalDegree_X j).le))
  have hmem1 : (fun X : Fin d → ℝ ↦ p₀ i + L X i) ∈ Module.polyFunSubmodule (Fin d → ℝ) 1 :=
    (Module.mem_polyFunSubmodule_iff_of_linearEquiv (LinearEquiv.refl ℝ (Fin d → ℝ))).mpr
      ⟨P, hdeg, fun X ↦ by
        have hLX : L X = ∑ j : Fin d, X j • L (Pi.single j 1) := by
          conv_lhs => rw [show X = ∑ j : Fin d, X j • Pi.single j (1 : ℝ) by
            ext k; simp [Finset.sum_apply, Pi.single_apply], map_sum]
          exact Finset.sum_congr rfl fun j _ ↦ map_smul L _ _
        simp only [P, LinearEquiv.refl_apply, map_add, MvPolynomial.eval_C, map_sum, map_mul,
          MvPolynomial.eval_X, hLX, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact congrArg (p₀ i + ·) (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)⟩
  exact ⟨fun X ↦ p₀ i + L X i, Module.polyFunSubmodule_mono hq hmem1, fun _ _ ↦ rfl⟩

/-- The nonlinear curvilinear `quadraticShear2D c` mapping restricts into `domainMapSpace 2 q cell`
for every `2 ≤ q`. -/
theorem quadraticShear2D_mem_domainMapSpace {q : ℕ} {K : Type*} (cell : K → Set (Fin 2 → ℝ))
    (hq : 2 ≤ q) (c : ℝ) :
    restrictToDomainMap cell (quadraticShear2D c)
      (contDiff_quadraticShear2D c (n := 2)).continuous.continuousOn ∈
      domainMapSpace 2 q cell := by
  intro i; refine mem_cgSpace_iff.mpr fun _ ↦ ?_
  let P0 : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 + MvPolynomial.C c * (MvPolynomial.X 1 ^ 2)
  let P1 : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1
  have hdeg0 : P0 ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 2 :=
    (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr <| (MvPolynomial.totalDegree_add _ _).trans <|
      max_le ((MvPolynomial.totalDegree_X (R := ℝ) (0 : Fin 2)).le.trans (by norm_num))
        ((MvPolynomial.totalDegree_mul _ _).trans (by
          rw [MvPolynomial.totalDegree_C, zero_add]
          exact (MvPolynomial.totalDegree_pow _ 2).trans (by
            simp only [MvPolynomial.totalDegree_X]; omega)))
  have hdeg1 : P1 ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 2 :=
    (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr
      ((MvPolynomial.totalDegree_X (R := ℝ) (1 : Fin 2)).le.trans (by norm_num))
  have hmem2 : (fun X : Fin 2 → ℝ ↦ quadraticShear2D c X i) ∈
      Module.polyFunSubmodule (Fin 2 → ℝ) 2 :=
    (Module.mem_polyFunSubmodule_iff_of_linearEquiv (LinearEquiv.refl ℝ (Fin 2 → ℝ))).mpr <| by
      fin_cases i
      · exact ⟨P0, hdeg0, fun X ↦ by simp [P0]⟩
      · exact ⟨P1, hdeg1, fun X ↦ by simp [P1]⟩
  exact ⟨fun X ↦ quadraticShear2D c X i, Module.polyFunSubmodule_mono hq hmem2, fun _ _ ↦ rfl⟩

end Spaces

/-! ### 2. Transformed Reference Numerical Fluxes and Elemental DG Weak Form -/

section FluxesAndWeakForm

section FluxPredicates

variable {m d : ℕ} (F : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ)
  (Hbar : (Fin m → ℝ) → (Fin m → ℝ) → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ → (Fin m → ℝ))

/-- Consistency of a reference numerical flux `Hbar` with `transformedFlux F`. -/
def IsConsistentRefNumFlux : Prop :=
  ∀ W N Θ, Hbar W W N Θ = (transformedFlux F W Θ).mulVec N

theorem isConsistentRefNumFlux_def :
    IsConsistentRefNumFlux F Hbar =
      (∀ W N Θ, Hbar W W N Θ = (transformedFlux F W Θ).mulVec N) := by rfl

theorem isConsistentRefNumFlux_iff :
    IsConsistentRefNumFlux F Hbar ↔
      ∀ W N Θ, Hbar W W N Θ = (transformedFlux F W Θ).mulVec N := by rfl

/-- Conservativity (skew-symmetry under normal reversal and state swap) of `Hbar`. -/
def IsConservativeRefNumFlux : Prop :=
  ∀ uPlus uMinus N Θ, Hbar uMinus uPlus (-N) Θ = -Hbar uPlus uMinus N Θ

theorem isConservativeRefNumFlux_def :
    IsConservativeRefNumFlux Hbar =
      (∀ uPlus uMinus N Θ, Hbar uMinus uPlus (-N) Θ = -Hbar uPlus uMinus N Θ) := by rfl

theorem isConservativeRefNumFlux_iff :
    IsConservativeRefNumFlux Hbar ↔
      ∀ uPlus uMinus N Θ, Hbar uMinus uPlus (-N) Θ = -Hbar uPlus uMinus N Θ := by rfl

/-- Reference Lax–Friedrichs / Rusanov numerical flux with dissipation parameter `α : ℝ`. -/
noncomputable def refLaxFriedrichsFlux (α : ℝ)
    (uPlus uMinus : Fin m → ℝ) (N : Fin d → ℝ) (Θ : Matrix (Fin d) (Fin d) ℝ) : Fin m → ℝ :=
  (1 / 2 : ℝ) • ((transformedFlux F uPlus Θ + transformedFlux F uMinus Θ).mulVec N) +
    (α / 2 : ℝ) • (uPlus - uMinus)

theorem refLaxFriedrichsFlux_def (α : ℝ)
    (uPlus uMinus : Fin m → ℝ) (N : Fin d → ℝ) (Θ : Matrix (Fin d) (Fin d) ℝ) :
    refLaxFriedrichsFlux F α uPlus uMinus N Θ =
      (1 / 2 : ℝ) • ((transformedFlux F uPlus Θ + transformedFlux F uMinus Θ).mulVec N) +
        (α / 2 : ℝ) • (uPlus - uMinus) := by rfl

@[simp, grind =]
theorem refLaxFriedrichsFlux_apply (α : ℝ)
    (uPlus uMinus : Fin m → ℝ) (N : Fin d → ℝ) (Θ : Matrix (Fin d) (Fin d) ℝ) :
    refLaxFriedrichsFlux F α uPlus uMinus N Θ =
      (1 / 2 : ℝ) • ((transformedFlux F uPlus Θ + transformedFlux F uMinus Θ).mulVec N) +
        (α / 2 : ℝ) • (uPlus - uMinus) := by rfl

/-- `refLaxFriedrichsFlux F α` is consistent for every dissipation parameter `α : ℝ`. -/
theorem isConsistentRefNumFlux_refLaxFriedrichsFlux (α : ℝ) :
    IsConsistentRefNumFlux F (refLaxFriedrichsFlux F α) := fun _ _ _ ↦ by
  rw [refLaxFriedrichsFlux_apply, sub_self, smul_zero, add_zero, Matrix.add_mulVec, ← two_smul ℝ,
    smul_smul]; norm_num

/-- `refLaxFriedrichsFlux F α` is conservative for every dissipation parameter `α : ℝ`. -/
theorem isConservativeRefNumFlux_refLaxFriedrichsFlux (α : ℝ) :
    IsConservativeRefNumFlux (refLaxFriedrichsFlux F α) := fun uPlus uMinus _ _ ↦ by
  rw [refLaxFriedrichsFlux_apply, refLaxFriedrichsFlux_apply, add_comm (transformedFlux F uMinus _),
    Matrix.mulVec_neg, smul_neg, ← neg_sub uPlus uMinus, smul_neg, ← neg_add]

/-- Direct physical-flux boundary evaluation `H_bnd(uInf, N; Θ) = F̄(uInf; Θ) N`. -/
noncomputable def directBoundaryRefFlux (uInf : Fin m → ℝ)
    (N : Fin d → ℝ) (Θ : Matrix (Fin d) (Fin d) ℝ) : Fin m → ℝ :=
  (transformedFlux F uInf Θ).mulVec N

theorem directBoundaryRefFlux_def (uInf : Fin m → ℝ) (N : Fin d → ℝ)
    (Θ : Matrix (Fin d) (Fin d) ℝ) :
    directBoundaryRefFlux F uInf N Θ = (transformedFlux F uInf Θ).mulVec N := by rfl

@[simp, grind =]
theorem directBoundaryRefFlux_apply (uInf : Fin m → ℝ) (N : Fin d → ℝ)
    (Θ : Matrix (Fin d) (Fin d) ℝ) :
    directBoundaryRefFlux F uInf N Θ = (transformedFlux F uInf Θ).mulVec N := by rfl

end FluxPredicates

section WeakIntegrals

variable {m d : ℕ} {Face : Type*} [Fintype Face]
  (F : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ) (S : (Fin m → ℝ) → (Fin m → ℝ))
  (Hface : Face → (Fin m → ℝ) → (Fin m → ℝ) → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ →
    (Fin m → ℝ))
  (K_set : Set (Fin d → ℝ)) (σFace : Face → Measure (Fin d → ℝ))
  (NFace : Face → (Fin d → ℝ) → (Fin d → ℝ)) (UPlus : (Fin d → ℝ) → (Fin m → ℝ))
  (UMinus : Face → (Fin d → ℝ) → (Fin m → ℝ)) (Gmap : (Fin d → ℝ) → (Fin d → ℝ))

/-- Elemental DG volume flux integral `∫_{K} F̄(U⁺; ∇̄ Gmap) : ∇̄ ψ⁺ dV`. -/
noncomputable def elemDGVolumeIntegral (ψPlus : (Fin d → ℝ) → (Fin m → ℝ)) : ℝ :=
  ∫ X in K_set, frobInner (transformedFlux F (UPlus X) (defGrad Gmap X)) (vecGrad ψPlus X)

theorem elemDGVolumeIntegral_def (ψPlus : (Fin d → ℝ) → (Fin m → ℝ)) :
    elemDGVolumeIntegral F K_set UPlus Gmap ψPlus =
      ∫ X in K_set, frobInner (transformedFlux F (UPlus X) (defGrad Gmap X)) (vecGrad ψPlus X) :=
  by rfl

@[simp]
theorem elemDGVolumeIntegral_zero : elemDGVolumeIntegral F K_set UPlus Gmap 0 = 0 := by
  simp [elemDGVolumeIntegral_def, vecGrad_zero]

theorem elemDGVolumeIntegral_smul (c : ℝ) (ψPlus : (Fin d → ℝ) → (Fin m → ℝ)) :
    elemDGVolumeIntegral F K_set UPlus Gmap (c • ψPlus) =
      c * elemDGVolumeIntegral F K_set UPlus Gmap ψPlus := by
  simp only [elemDGVolumeIntegral_def, vecGrad_smul, frobInner_smul_right, integral_const_mul]

theorem elemDGVolumeIntegral_add (hK : MeasurableSet K_set) {ψ₁ ψ₂ : (Fin d → ℝ) → (Fin m → ℝ)}
    (hd₁ : ∀ X ∈ K_set, DifferentiableAt ℝ ψ₁ X) (hd₂ : ∀ X ∈ K_set, DifferentiableAt ℝ ψ₂ X)
    (hi₁ : IntegrableOn (fun X ↦
      frobInner (transformedFlux F (UPlus X) (defGrad Gmap X)) (vecGrad ψ₁ X)) K_set)
    (hi₂ : IntegrableOn (fun X ↦
      frobInner (transformedFlux F (UPlus X) (defGrad Gmap X)) (vecGrad ψ₂ X)) K_set) :
    elemDGVolumeIntegral F K_set UPlus Gmap (ψ₁ + ψ₂) =
      elemDGVolumeIntegral F K_set UPlus Gmap ψ₁ + elemDGVolumeIntegral F K_set UPlus Gmap ψ₂ := by
  rw [elemDGVolumeIntegral_def, elemDGVolumeIntegral_def, elemDGVolumeIntegral_def,
    ← integral_add hi₁ hi₂]
  exact setIntegral_congr_fun hK fun X hX ↦ by rw [vecGrad_add (hd₁ X hX) (hd₂ X hX),
    frobInner_add_right]

/-- Elemental DG source integral `∫_{K} ψ⁺ · S̄(U⁺; det(∇̄ Gmap)) dV`. -/
noncomputable def elemDGSourceIntegral (ψPlus : (Fin d → ℝ) → (Fin m → ℝ)) : ℝ :=
  ∫ X in K_set, dotProduct (ψPlus X) (transformedSource S (UPlus X) (jacobianDet Gmap X))

theorem elemDGSourceIntegral_def (ψPlus : (Fin d → ℝ) → (Fin m → ℝ)) :
    elemDGSourceIntegral S K_set UPlus Gmap ψPlus =
      ∫ X in K_set, dotProduct (ψPlus X) (transformedSource S (UPlus X) (jacobianDet Gmap X)) :=
  by rfl

@[simp]
theorem elemDGSourceIntegral_zero : elemDGSourceIntegral S K_set UPlus Gmap 0 = 0 := by
  simp [elemDGSourceIntegral_def]

theorem elemDGSourceIntegral_smul (c : ℝ) (ψPlus : (Fin d → ℝ) → (Fin m → ℝ)) :
    elemDGSourceIntegral S K_set UPlus Gmap (c • ψPlus) =
      c * elemDGSourceIntegral S K_set UPlus Gmap ψPlus := by
  simp only [elemDGSourceIntegral_def, Pi.smul_apply, smul_dotProduct, smul_eq_mul,
    integral_const_mul]

theorem elemDGSourceIntegral_add {ψ₁ ψ₂ : (Fin d → ℝ) → (Fin m → ℝ)}
    (hi₁ : IntegrableOn (fun X ↦
      dotProduct (ψ₁ X) (transformedSource S (UPlus X) (jacobianDet Gmap X))) K_set)
    (hi₂ : IntegrableOn (fun X ↦
      dotProduct (ψ₂ X) (transformedSource S (UPlus X) (jacobianDet Gmap X))) K_set) :
    elemDGSourceIntegral S K_set UPlus Gmap (ψ₁ + ψ₂) =
      elemDGSourceIntegral S K_set UPlus Gmap ψ₁ + elemDGSourceIntegral S K_set UPlus Gmap ψ₂ := by
  rw [elemDGSourceIntegral_def, elemDGSourceIntegral_def, elemDGSourceIntegral_def,
    ← integral_add hi₁ hi₂]
  exact integral_congr_ae (Eventually.of_forall fun X ↦ add_dotProduct (ψ₁ X) (ψ₂ X) _)

/-- Elemental DG boundary integral `∑_{f : Face} ∫ ψ⁺ · H_f(U⁺, U⁻, N_f; ∇̄ Gmap) dσ_f`. -/
noncomputable def elemDGBoundaryIntegral (ψPlus : (Fin d → ℝ) → (Fin m → ℝ)) : ℝ :=
  ∑ f : Face, ∫ X,
    dotProduct (ψPlus X) (Hface f (UPlus X) (UMinus f X) (NFace f X) (defGrad Gmap X)) ∂(σFace f)

theorem elemDGBoundaryIntegral_def (ψPlus : (Fin d → ℝ) → (Fin m → ℝ)) :
    elemDGBoundaryIntegral Hface σFace NFace UPlus UMinus Gmap ψPlus =
      ∑ f : Face, ∫ X,
        dotProduct (ψPlus X) (Hface f (UPlus X) (UMinus f X) (NFace f X) (defGrad Gmap X))
          ∂(σFace f) := by rfl

@[simp]
theorem elemDGBoundaryIntegral_zero :
    elemDGBoundaryIntegral Hface σFace NFace UPlus UMinus Gmap 0 = 0 := by
  simp [elemDGBoundaryIntegral_def]

theorem elemDGBoundaryIntegral_smul (c : ℝ) (ψPlus : (Fin d → ℝ) → (Fin m → ℝ)) :
    elemDGBoundaryIntegral Hface σFace NFace UPlus UMinus Gmap (c • ψPlus) =
      c * elemDGBoundaryIntegral Hface σFace NFace UPlus UMinus Gmap ψPlus := by
  simp only [elemDGBoundaryIntegral_def, Pi.smul_apply, smul_dotProduct, smul_eq_mul,
    integral_const_mul, Finset.mul_sum]

theorem elemDGBoundaryIntegral_add {ψ₁ ψ₂ : (Fin d → ℝ) → (Fin m → ℝ)}
    (hi₁ : ∀ f : Face, Integrable (fun X ↦
      dotProduct (ψ₁ X) (Hface f (UPlus X) (UMinus f X) (NFace f X) (defGrad Gmap X))) (σFace f))
    (hi₂ : ∀ f : Face, Integrable (fun X ↦
      dotProduct (ψ₂ X) (Hface f (UPlus X) (UMinus f X) (NFace f X) (defGrad Gmap X))) (σFace f)) :
    elemDGBoundaryIntegral Hface σFace NFace UPlus UMinus Gmap (ψ₁ + ψ₂) =
      elemDGBoundaryIntegral Hface σFace NFace UPlus UMinus Gmap ψ₁ +
        elemDGBoundaryIntegral Hface σFace NFace UPlus UMinus Gmap ψ₂ := by
  simp only [elemDGBoundaryIntegral_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [← integral_add (hi₁ f) (hi₂ f)]
  exact integral_congr_ae (Eventually.of_forall fun X ↦ add_dotProduct (ψ₁ X) (ψ₂ X) _)

/-- Elemental DG weak residual `bdry - vol - src`. -/
noncomputable def elemDGWeakResidual (ψPlus : (Fin d → ℝ) → (Fin m → ℝ)) : ℝ :=
  elemDGBoundaryIntegral Hface σFace NFace UPlus UMinus Gmap ψPlus -
    elemDGVolumeIntegral F K_set UPlus Gmap ψPlus -
    elemDGSourceIntegral S K_set UPlus Gmap ψPlus

theorem elemDGWeakResidual_def (ψPlus : (Fin d → ℝ) → (Fin m → ℝ)) :
    elemDGWeakResidual F S Hface K_set σFace NFace UPlus UMinus Gmap ψPlus =
      elemDGBoundaryIntegral Hface σFace NFace UPlus UMinus Gmap ψPlus -
        elemDGVolumeIntegral F K_set UPlus Gmap ψPlus -
        elemDGSourceIntegral S K_set UPlus Gmap ψPlus := by rfl

@[simp]
theorem elemDGWeakResidual_zero :
    elemDGWeakResidual F S Hface K_set σFace NFace UPlus UMinus Gmap 0 = 0 := by
  simp [elemDGWeakResidual_def]

theorem elemDGWeakResidual_smul (c : ℝ) (ψPlus : (Fin d → ℝ) → (Fin m → ℝ)) :
    elemDGWeakResidual F S Hface K_set σFace NFace UPlus UMinus Gmap (c • ψPlus) =
      c * elemDGWeakResidual F S Hface K_set σFace NFace UPlus UMinus Gmap ψPlus := by
  rw [elemDGWeakResidual_def, elemDGBoundaryIntegral_smul, elemDGVolumeIntegral_smul,
    elemDGSourceIntegral_smul, elemDGWeakResidual_def]; ring

theorem elemDGWeakResidual_add (hK : MeasurableSet K_set) {ψ₁ ψ₂ : (Fin d → ℝ) → (Fin m → ℝ)}
    (hd₁ : ∀ X ∈ K_set, DifferentiableAt ℝ ψ₁ X) (hd₂ : ∀ X ∈ K_set, DifferentiableAt ℝ ψ₂ X)
    (hv₁ : IntegrableOn (fun X ↦
      frobInner (transformedFlux F (UPlus X) (defGrad Gmap X)) (vecGrad ψ₁ X)) K_set)
    (hv₂ : IntegrableOn (fun X ↦
      frobInner (transformedFlux F (UPlus X) (defGrad Gmap X)) (vecGrad ψ₂ X)) K_set)
    (hs₁ : IntegrableOn (fun X ↦
      dotProduct (ψ₁ X) (transformedSource S (UPlus X) (jacobianDet Gmap X))) K_set)
    (hs₂ : IntegrableOn (fun X ↦
      dotProduct (ψ₂ X) (transformedSource S (UPlus X) (jacobianDet Gmap X))) K_set)
    (hb₁ : ∀ f : Face, Integrable (fun X ↦
      dotProduct (ψ₁ X) (Hface f (UPlus X) (UMinus f X) (NFace f X) (defGrad Gmap X))) (σFace f))
    (hb₂ : ∀ f : Face, Integrable (fun X ↦
      dotProduct (ψ₂ X) (Hface f (UPlus X) (UMinus f X) (NFace f X) (defGrad Gmap X))) (σFace f)) :
    elemDGWeakResidual F S Hface K_set σFace NFace UPlus UMinus Gmap (ψ₁ + ψ₂) =
      elemDGWeakResidual F S Hface K_set σFace NFace UPlus UMinus Gmap ψ₁ +
        elemDGWeakResidual F S Hface K_set σFace NFace UPlus UMinus Gmap ψ₂ := by
  rw [elemDGWeakResidual_def,
    elemDGBoundaryIntegral_add Hface σFace NFace UPlus UMinus Gmap hb₁ hb₂,
    elemDGVolumeIntegral_add F K_set UPlus Gmap hK hd₁ hd₂ hv₁ hv₂,
    elemDGSourceIntegral_add S K_set UPlus Gmap hs₁ hs₂,
    elemDGWeakResidual_def, elemDGWeakResidual_def]; ring

/-- Elemental DG weak-solution predicate asserting vanishing of `elemDGWeakResidual`. -/
def IsElemDGWeakSol (ψPlus : (Fin d → ℝ) → (Fin m → ℝ)) : Prop :=
  elemDGWeakResidual F S Hface K_set σFace NFace UPlus UMinus Gmap ψPlus = 0

theorem isElemDGWeakSol_def (ψPlus : (Fin d → ℝ) → (Fin m → ℝ)) :
    IsElemDGWeakSol F S Hface K_set σFace NFace UPlus UMinus Gmap ψPlus =
      (elemDGWeakResidual F S Hface K_set σFace NFace UPlus UMinus Gmap ψPlus = 0) := by rfl

@[simp, grind =]
theorem isElemDGWeakSol_iff (ψPlus : (Fin d → ℝ) → (Fin m → ℝ)) :
    IsElemDGWeakSol F S Hface K_set σFace NFace UPlus UMinus Gmap ψPlus ↔
      elemDGWeakResidual F S Hface K_set σFace NFace UPlus UMinus Gmap ψPlus = 0 := by rfl

@[simp]
theorem elemDGVolumeIntegral_const_test (c : Fin m → ℝ) :
    elemDGVolumeIntegral F K_set UPlus Gmap (fun _ ↦ c) = 0 := by
  simp [elemDGVolumeIntegral_def, vecGrad_const]

theorem elemDGWeakResidual_const_test_source_zero (c : Fin m → ℝ) :
    elemDGWeakResidual F 0 Hface K_set σFace NFace UPlus UMinus Gmap (fun _ ↦ c) =
      elemDGBoundaryIntegral Hface σFace NFace UPlus UMinus Gmap (fun _ ↦ c) := by
  simp [elemDGWeakResidual_def, elemDGSourceIntegral_def, transformedSource_apply]

theorem elemDGWeakResidual_congr_UMinus {UMinus₁ UMinus₂ : Face → (Fin d → ℝ) → (Fin m → ℝ)}
    (hUM : ∀ f : Face, ∀ᵐ X ∂(σFace f), UMinus₁ f X = UMinus₂ f X)
    (ψPlus : (Fin d → ℝ) → (Fin m → ℝ)) :
    elemDGWeakResidual F S Hface K_set σFace NFace UPlus UMinus₁ Gmap ψPlus =
      elemDGWeakResidual F S Hface K_set σFace NFace UPlus UMinus₂ Gmap ψPlus := by
  simp only [elemDGWeakResidual_def, elemDGBoundaryIntegral_def]; congr 2
  exact Finset.sum_congr rfl fun f _ ↦ integral_congr_ae <| (hUM f).mono fun _ hX ↦ by simp [hX]

end WeakIntegrals

/-- Endpoint Dirac face measures for a 1D interval `[a, b]` on `Fin 1 → ℝ`. -/
noncomputable def interval1DFaceMeasure (a b : ℝ) : Fin 2 → Measure (Fin 1 → ℝ) :=
  ![Measure.dirac (fun _ ↦ a), Measure.dirac (fun _ ↦ b)]

theorem interval1DFaceMeasure_def (a b : ℝ) :
    interval1DFaceMeasure a b = ![Measure.dirac (fun _ ↦ a), Measure.dirac (fun _ ↦ b)] := by rfl

@[simp, grind =] theorem interval1DFaceMeasure_zero (a b : ℝ) :
    interval1DFaceMeasure a b 0 = Measure.dirac (fun _ ↦ a) := by rfl

@[simp, grind =] theorem interval1DFaceMeasure_one (a b : ℝ) :
    interval1DFaceMeasure a b 1 = Measure.dirac (fun _ ↦ b) := by rfl

/-- Outward unit normals for a 1D interval `[a, b]` on `Fin 1 → ℝ`. -/
def interval1DFaceNormal : Fin 2 → (Fin 1 → ℝ) → (Fin 1 → ℝ) := ![fun _ _ ↦ -1, fun _ _ ↦ 1]

theorem interval1DFaceNormal_def :
    interval1DFaceNormal = ![fun _ _ ↦ -1, fun _ _ ↦ 1] := by rfl

@[simp, grind =] theorem interval1DFaceNormal_zero (X : Fin 1 → ℝ) :
    interval1DFaceNormal 0 X = fun _ ↦ -1 := by rfl

@[simp, grind =] theorem interval1DFaceNormal_one (X : Fin 1 → ℝ) :
    interval1DFaceNormal 1 X = fun _ ↦ 1 := by rfl

private theorem setIntegral_Icc_fin_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (hab : a ≤ b) (g : (Fin 1 → ℝ) → E) :
    (∫ X in Set.Icc (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b), g X) = ∫ t in a..b, g (fun _ ↦ t) := by
  have hpre : ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm ⁻¹'
      Set.Icc (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b)) = Set.Icc a b := by
    ext t; simp [MeasurableEquiv.funUnique, Pi.le_def]
  have heq : (∫ X in Set.Icc (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b), g X) =
      ∫ t in Set.Icc a b, g (fun _ ↦ t) := by
    have h := (((volume_preserving_funUnique (Fin 1) ℝ).symm _).setIntegral_preimage_emb
      (MeasurableEquiv.measurableEmbedding _) g
      (Set.Icc (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b))).symm
    rwa [hpre] at h
  rw [heq, intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc]

/-- **1D Exact Variational Consistency via the Fundamental Theorem of Calculus**: on any interval
`Icc (fun _ ↦ a) (fun _ ↦ b)` (`a < b`) inside an open set `Ω₀ ⊆ ℝ¹`, any transformed
conservation-law solution `UPlus` with differentiable transformed flux, matching endpoint traces,
consistent numerical flux `Hbar`, and differentiable test function `ψPlus` satisfies
`IsElemDGWeakSol` whenever the volume and source integrands are integrable on the interval. -/
theorem isElemDGWeakSol_interval1D {m : ℕ}
    {F : (Fin m → ℝ) → Matrix (Fin m) (Fin 1) ℝ} {S : (Fin m → ℝ) → (Fin m → ℝ)}
    {Hbar : (Fin m → ℝ) → (Fin m → ℝ) → (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ → (Fin m → ℝ)}
    (hcons : IsConsistentRefNumFlux F Hbar) {Ω₀ : Set (Fin 1 → ℝ)} (hΩ₀ : IsOpen Ω₀)
    {a b : ℝ} (hab : a < b) (hsub : Set.Icc (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b) ⊆ Ω₀)
    {UPlus ψPlus : (Fin 1 → ℝ) → (Fin m → ℝ)} {UMinus : Fin 2 → (Fin 1 → ℝ) → (Fin m → ℝ)}
    {Gmap : (Fin 1 → ℝ) → (Fin 1 → ℝ)} (hsol : IsTransformedConservationSol F S Ω₀ Gmap UPlus)
    (hUM₀ : UMinus 0 (fun _ ↦ a) = UPlus (fun _ ↦ a))
    (hUM₁ : UMinus 1 (fun _ ↦ b) = UPlus (fun _ ↦ b))
    (hFbar : DifferentiableOn ℝ (fun Y ↦ transformedFlux F (UPlus Y) (defGrad Gmap Y)) Ω₀)
    (hψ : DifferentiableOn ℝ ψPlus Ω₀)
    (hvol : IntegrableOn (fun Y ↦
      frobInner (transformedFlux F (UPlus Y) (defGrad Gmap Y)) (vecGrad ψPlus Y))
      (Set.Icc (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b)))
    (hsrc : IntegrableOn (fun Y ↦
      dotProduct (ψPlus Y) (transformedSource S (UPlus Y) (jacobianDet Gmap Y)))
      (Set.Icc (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b))) :
    IsElemDGWeakSol F S (fun _ ↦ Hbar) (Set.Icc (fun _ ↦ a) (fun _ ↦ b))
      (interval1DFaceMeasure a b) interval1DFaceNormal UPlus UMinus Gmap ψPlus := by
  rw [isElemDGWeakSol_iff, elemDGWeakResidual_def]
  let K_set : Set (Fin 1 → ℝ) := Set.Icc (fun _ ↦ a) (fun _ ↦ b)
  let Fbar : (Fin 1 → ℝ) → Matrix (Fin m) (Fin 1) ℝ :=
    fun Y ↦ transformedFlux F (UPlus Y) (defGrad Gmap Y)
  let Φ : (Fin 1 → ℝ) → ℝ := fun Y ↦ ∑ i : Fin m, ψPlus Y i * Fbar Y i 0
  let φ : ℝ → ℝ := fun t ↦ Φ (fun _ ↦ t)
  let emb : ℝ →L[ℝ] (Fin 1 → ℝ) :=
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hΦ_diff : ∀ Y ∈ Ω₀, DifferentiableAt ℝ Φ Y := fun Y hY ↦
    DifferentiableAt.fun_sum fun i _ ↦
      ((differentiableAt_pi.mp (hψ.differentiableAt (hΩ₀.mem_nhds hY))) i).mul
        (differentiableAt_pi.mp (differentiableAt_pi.mp
          (hFbar.differentiableAt (hΩ₀.mem_nhds hY)) i) 0)
  have hderiv : ∀ t ∈ Set.Icc a b,
      HasDerivAt φ (frobInner (Fbar (fun _ ↦ t)) (vecGrad ψPlus (fun _ ↦ t)) +
        dotProduct (ψPlus (fun _ ↦ t))
          (transformedSource S (UPlus (fun _ ↦ t)) (jacobianDet Gmap (fun _ ↦ t)))) t := by
    intro t ht
    have hY_Ω : (fun _ : Fin 1 ↦ t) ∈ Ω₀ := hsub ⟨fun _ ↦ ht.1, fun _ ↦ ht.2⟩
    have hid := hsol.div_vecMul_sub_frobInner_eq hY_Ω (hFbar.differentiableAt (hΩ₀.mem_nhds hY_Ω))
      (hψ.differentiableAt (hΩ₀.mem_nhds hY_Ω))
    have hsum1 : (fderiv ℝ Φ (fun _ ↦ t) (Pi.single 0 1) : ℝ) =
        frobInner (Fbar (fun _ ↦ t)) (vecGrad ψPlus (fun _ ↦ t)) +
          dotProduct (ψPlus (fun _ ↦ t))
            (transformedSource S (UPlus (fun _ ↦ t)) (jacobianDet Gmap (fun _ ↦ t))) := by
      have h1 : (∑ l : Fin 1, fderiv ℝ
          (fun Y ↦ ∑ i : Fin m, ψPlus Y i * Fbar Y i l) (fun _ ↦ t) (Pi.single l 1)) =
          fderiv ℝ Φ (fun _ ↦ t) (Pi.single 0 1) := by simp [Φ]
      linarith [hid, h1]
    have h1_eq : (fun _ : Fin 1 ↦ (1 : ℝ)) = Pi.single (0 : Fin 1) (1 : ℝ) := by
      ext j; fin_cases j; simp
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      show ∀ s : ℝ, emb s = fun _ : Fin 1 ↦ s from fun _ ↦ rfl, h1_eq, hsum1] using
      ((hΦ_diff _ hY_Ω).hasFDerivAt.comp t emb.hasFDerivAt).hasDerivAt
  have hsum_int : IntervalIntegrable (fun t : ℝ ↦
      frobInner (Fbar (fun _ ↦ t)) (vecGrad ψPlus (fun _ ↦ t)) +
        dotProduct (ψPlus (fun _ ↦ t))
          (transformedSource S (UPlus (fun _ ↦ t)) (jacobianDet Gmap (fun _ ↦ t))))
      MeasureTheory.volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
    have hpre : ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm ⁻¹' K_set) = Set.Icc a b := by
      ext t; simp [K_set, MeasurableEquiv.funUnique, Pi.le_def]
    have hIcc := ((volume_preserving_funUnique (Fin 1) ℝ).symm _).integrableOn_comp_preimage
      (MeasurableEquiv.measurableEmbedding _) (s := K_set) |>.mpr (hvol.add hsrc)
    rw [hpre] at hIcc; exact hIcc.mono_set Ioc_subset_Icc_self
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hderiv t (by simpa [Set.uIcc_of_le hab.le] using ht)) hsum_int
  have hvol_src : elemDGVolumeIntegral F K_set UPlus Gmap ψPlus +
      elemDGSourceIntegral S K_set UPlus Gmap ψPlus = φ b - φ a := by
    rw [elemDGVolumeIntegral_def, elemDGSourceIntegral_def, ← integral_add hvol hsrc,
      setIntegral_Icc_fin_one a b hab.le]; exact hftc
  have hbdry : elemDGBoundaryIntegral (fun _ ↦ Hbar) (interval1DFaceMeasure a b)
      interval1DFaceNormal UPlus UMinus Gmap ψPlus = φ b - φ a := by
    rw [elemDGBoundaryIntegral_def, Fin.sum_univ_two]
    simp only [interval1DFaceMeasure_zero, interval1DFaceMeasure_one, interval1DFaceNormal_zero,
      interval1DFaceNormal_one, integral_dirac, hUM₀, hUM₁]
    rw [hcons, hcons]
    have h0 : dotProduct (ψPlus (fun _ ↦ a))
        ((transformedFlux F (UPlus (fun _ ↦ a)) (defGrad Gmap (fun _ ↦ a))).mulVec
          (fun _ ↦ (-1 : ℝ))) = -φ a := by simp [φ, Φ, Fbar, dotProduct, Matrix.mulVec]
    have h1 : dotProduct (ψPlus (fun _ ↦ b))
        ((transformedFlux F (UPlus (fun _ ↦ b)) (defGrad Gmap (fun _ ↦ b))).mulVec
          (fun _ ↦ (1 : ℝ))) = φ b := by simp [φ, Φ, Fbar, dotProduct, Matrix.mulVec]
    rw [h0, h1]; ring
  linarith

/-- Box face index type `Fin (n + 1) × Bool`. -/
abbrev BoxFace (n : ℕ) : Type := Fin (n + 1) × Bool

/-- Codimension-1 face measures for `Icc a b ⊆ ℝ^{n+1}`. -/
noncomputable def boxFaceMeasure {n : ℕ} (a b : Fin (n + 1) → ℝ) :
    BoxFace n → Measure (Fin (n + 1) → ℝ)
  | (i, true) =>
    (MeasureTheory.volume.restrict (Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove))).map
      (fun x : Fin n → ℝ ↦ i.insertNth (b i) x)
  | (i, false) =>
    (MeasureTheory.volume.restrict (Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove))).map
      (fun x : Fin n → ℝ ↦ i.insertNth (a i) x)

theorem boxFaceMeasure_true {n : ℕ} (a b : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    boxFaceMeasure a b (i, true) =
      (MeasureTheory.volume.restrict (Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove))).map
        (fun x : Fin n → ℝ ↦ i.insertNth (b i) x) := by rfl
theorem boxFaceMeasure_false {n : ℕ} (a b : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    boxFaceMeasure a b (i, false) =
      (MeasureTheory.volume.restrict (Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove))).map
        (fun x : Fin n → ℝ ↦ i.insertNth (a i) x) := by rfl

/-- Outward unit normals on the `2 * (n + 1)` faces of a rectangular box in `ℝ^{n+1}`. -/
def boxFaceNormal {n : ℕ} : BoxFace n → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)
  | (i, true), _ => Pi.single i 1
  | (i, false), _ => -Pi.single i 1

@[simp, grind =] theorem boxFaceNormal_true {n : ℕ} (i : Fin (n + 1)) (X : Fin (n + 1) → ℝ) :
    boxFaceNormal (i, true) X = Pi.single i 1 := by rfl
@[simp, grind =] theorem boxFaceNormal_false {n : ℕ} (i : Fin (n + 1)) (X : Fin (n + 1) → ℝ) :
    boxFaceNormal (i, false) X = -Pi.single i 1 := by rfl

private theorem continuousOn_finset_sum {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} {t : Set α} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem insertNth_mem_Icc {n : ℕ} {a b : Fin (n + 1) → ℝ} (i : Fin (n + 1))
    {c : ℝ} (hc : c ∈ Set.Icc (a i) (b i))
    {x : Fin n → ℝ} (hx : x ∈ Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) :
    (i.insertNth c x : Fin (n + 1) → ℝ) ∈ Set.Icc a b := by
  refine ⟨?_, ?_⟩ <;> rw [Pi.le_def, Fin.forall_iff_succAbove i]
  · exact ⟨by simpa [Fin.insertNth_apply_same] using hc.1,
      fun k ↦ by simpa [Fin.insertNth_apply_succAbove] using hx.1 k⟩
  · exact ⟨by simpa [Fin.insertNth_apply_same] using hc.2,
      fun k ↦ by simpa [Fin.insertNth_apply_succAbove] using hx.2 k⟩

private theorem continuous_insertNth {n : ℕ} (i : Fin (n + 1)) (c : ℝ) :
    Continuous (fun x : Fin n → ℝ ↦ (i.insertNth c x : Fin (n + 1) → ℝ)) := by
  rw [continuous_pi_iff]; intro j
  by_cases hji : j = i
  · subst hji; simpa [Fin.insertNth_apply_same] using continuous_const
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
    simpa [Fin.insertNth_apply_succAbove] using continuous_apply k

private theorem aestronglyMeasurable_boxFaceMeasure {n : ℕ} {a b : Fin (n + 1) → ℝ}
    (i : Fin (n + 1)) {c : ℝ} (hc : c ∈ Set.Icc (a i) (b i))
    {g : (Fin (n + 1) → ℝ) → ℝ} (hg : ContinuousOn g (Set.Icc a b)) :
    AEStronglyMeasurable g
      ((MeasureTheory.volume.restrict (Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove))).map
        (fun x : Fin n → ℝ ↦ i.insertNth c x)) := by
  let S := Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove)
  let ins : (Fin n → ℝ) → (Fin (n + 1) → ℝ) := fun x ↦ i.insertNth c x
  let μ := (MeasureTheory.volume.restrict S).map ins
  have hcont_ins : Continuous ins := continuous_insertNth i c
  have hae : Set.Icc a b ∈ ae μ := by
    rw [mem_ae_iff, Measure.map_apply hcont_ins.measurable isClosed_Icc.measurableSet.compl,
      Measure.restrict_apply (hcont_ins.measurable isClosed_Icc.measurableSet.compl)]
    have hemp : (ins ⁻¹' (Set.Icc a b)ᶜ) ∩ S = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      exact fun hnot hx ↦ hnot (insertNth_mem_Icc i hc hx)
    rw [hemp, measure_empty]
  have hrest : μ.restrict (Set.Icc a b) = μ := Measure.restrict_eq_self_of_ae_mem hae
  change AEStronglyMeasurable g μ
  rw [← hrest]
  exact hg.aestronglyMeasurable isClosed_Icc.measurableSet

/-- Evaluates `elemDGBoundaryIntegral` on `boxFaceMeasure a b` as the explicit sum of front and
back `n`-dimensional box face integrals for any face numerical flux `Hface`. -/
theorem elemDGBoundaryIntegral_box_eq_sum {m n : ℕ} {a b : Fin (n + 1) → ℝ} (hab : a ≤ b)
    (Hface : BoxFace n → (Fin m → ℝ) → (Fin m → ℝ) → (Fin (n + 1) → ℝ) →
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ → (Fin m → ℝ))
    (UPlus : (Fin (n + 1) → ℝ) → (Fin m → ℝ)) (UMinus : BoxFace n → (Fin (n + 1) → ℝ) → (Fin m → ℝ))
    (Gmap : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)) (ψPlus : (Fin (n + 1) → ℝ) → (Fin m → ℝ))
    (hcont : ∀ f : BoxFace n, ContinuousOn (fun X ↦
      dotProduct (ψPlus X)
        (Hface f (UPlus X) (UMinus f X) (boxFaceNormal f X) (defGrad Gmap X))) (Set.Icc a b)) :
    elemDGBoundaryIntegral Hface (boxFaceMeasure a b) boxFaceNormal UPlus UMinus Gmap ψPlus =
      ∑ i : Fin (n + 1),
        ((∫ x in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            dotProduct (ψPlus (i.insertNth (b i) x))
              (Hface (i, true) (UPlus (i.insertNth (b i) x))
                (UMinus (i, true) (i.insertNth (b i) x))
                (Pi.single i 1) (defGrad Gmap (i.insertNth (b i) x)))) +
          ∫ x in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
            dotProduct (ψPlus (i.insertNth (a i) x))
              (Hface (i, false) (UPlus (i.insertNth (a i) x))
                (UMinus (i, false) (i.insertNth (a i) x))
                (-Pi.single i 1) (defGrad Gmap (i.insertNth (a i) x)))) := by
  rw [elemDGBoundaryIntegral_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Fintype.sum_bool]; congr 1
  · rw [boxFaceMeasure_true]
    exact integral_map (continuous_insertNth i (b i)).aemeasurable
      (aestronglyMeasurable_boxFaceMeasure i ⟨hab i, le_rfl⟩ (hcont (i, true)))
  · rw [boxFaceMeasure_false]
    exact integral_map (continuous_insertNth i (a i)).aemeasurable
      (aestronglyMeasurable_boxFaceMeasure i ⟨le_rfl, hab i⟩ (hcont (i, false)))

/-- Connects `elemDGBoundaryIntegral` for any consistent numerical flux `Hbar` with matching traces
across the `2 * (n + 1)` codimension-1 faces of `Icc a b` directly to `TauCeti.boxBoundarySum`. -/
theorem elemDGBoundaryIntegral_box_eq_boxBoundarySum {m n : ℕ}
    {F : (Fin m → ℝ) → Matrix (Fin m) (Fin (n + 1)) ℝ}
    {Hbar : (Fin m → ℝ) → (Fin m → ℝ) → (Fin (n + 1) → ℝ) →
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ → (Fin m → ℝ)}
    (hcons : IsConsistentRefNumFlux F Hbar) {a b : Fin (n + 1) → ℝ} (hab : a ≤ b)
    {UPlus ψPlus : (Fin (n + 1) → ℝ) → (Fin m → ℝ)}
    {UMinus : BoxFace n → (Fin (n + 1) → ℝ) → (Fin m → ℝ)}
    {Gmap : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)}
    (hUM_true : ∀ i : Fin (n + 1), ∀ x ∈ Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      UMinus (i, true) (i.insertNth (b i) x) = UPlus (i.insertNth (b i) x))
    (hUM_false : ∀ i : Fin (n + 1), ∀ x ∈ Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      UMinus (i, false) (i.insertNth (a i) x) = UPlus (i.insertNth (a i) x))
    (hcont : ∀ f : BoxFace n, ContinuousOn (fun X ↦
      dotProduct (ψPlus X)
        (Hbar (UPlus X) (UMinus f X) (boxFaceNormal f X) (defGrad Gmap X))) (Set.Icc a b)) :
    elemDGBoundaryIntegral (fun _ ↦ Hbar) (boxFaceMeasure a b) boxFaceNormal
        UPlus UMinus Gmap ψPlus =
      TauCeti.boxBoundarySum a b (fun i Y ↦
        ∑ k : Fin m, ψPlus Y k * transformedFlux F (UPlus Y) (defGrad Gmap Y) k i) := by
  rw [elemDGBoundaryIntegral_box_eq_sum hab (fun _ ↦ Hbar) UPlus UMinus Gmap ψPlus hcont,
    TauCeti.boxBoundarySum_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfront : (∫ x in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      dotProduct (ψPlus (i.insertNth (b i) x))
        (Hbar (UPlus (i.insertNth (b i) x)) (UMinus (i, true) (i.insertNth (b i) x))
          (Pi.single i 1) (defGrad Gmap (i.insertNth (b i) x)))) =
      ∫ x in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        ∑ k : Fin m, ψPlus (i.insertNth (b i) x) k *
          transformedFlux F (UPlus (i.insertNth (b i) x))
            (defGrad Gmap (i.insertNth (b i) x)) k i :=
    setIntegral_congr_fun isClosed_Icc.measurableSet fun x hx ↦ by
      rw [hUM_true i x hx, hcons]; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hback : (∫ x in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      dotProduct (ψPlus (i.insertNth (a i) x))
        (Hbar (UPlus (i.insertNth (a i) x)) (UMinus (i, false) (i.insertNth (a i) x))
          (-Pi.single i 1) (defGrad Gmap (i.insertNth (a i) x)))) =
      -∫ x in Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        ∑ k : Fin m, ψPlus (i.insertNth (a i) x) k *
          transformedFlux F (UPlus (i.insertNth (a i) x))
            (defGrad Gmap (i.insertNth (a i) x)) k i := by
    rw [← integral_neg]
    exact setIntegral_congr_fun isClosed_Icc.measurableSet fun x hx ↦ by
      rw [hUM_false i x hx, hcons, Matrix.mulVec_neg, dotProduct_neg]
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hfront, hback, sub_eq_add_neg]

/-- **Multidimensional Box Exact Variational Consistency**: on `Icc a b` (`a ≤ b`) in `ℝ^{n+1}`,
any transformed conservation-law solution `UPlus` with consistent numerical flux `Hbar` and
matching exterior face traces satisfies `IsElemDGWeakSol`. -/
theorem isElemDGWeakSol_box {m n : ℕ}
    {F : (Fin m → ℝ) → Matrix (Fin m) (Fin (n + 1)) ℝ} {S : (Fin m → ℝ) → (Fin m → ℝ)}
    {Hbar : (Fin m → ℝ) → (Fin m → ℝ) → (Fin (n + 1) → ℝ) →
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ → (Fin m → ℝ)}
    (hcons : IsConsistentRefNumFlux F Hbar) {a b : Fin (n + 1) → ℝ} (hab : a ≤ b)
    {Ω₀ : Set (Fin (n + 1) → ℝ)} (hsub : Set.univ.pi (fun i ↦ Set.Ioo (a i) (b i)) ⊆ Ω₀)
    {UPlus ψPlus : (Fin (n + 1) → ℝ) → (Fin m → ℝ)}
    {UMinus : BoxFace n → (Fin (n + 1) → ℝ) → (Fin m → ℝ)}
    {Gmap : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)}
    (hsol : IsTransformedConservationSol F S Ω₀ Gmap UPlus)
    (hUM_true : ∀ i : Fin (n + 1), ∀ x ∈ Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      UMinus (i, true) (i.insertNth (b i) x) = UPlus (i.insertNth (b i) x))
    (hUM_false : ∀ i : Fin (n + 1), ∀ x ∈ Set.Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
      UMinus (i, false) (i.insertNth (a i) x) = UPlus (i.insertNth (a i) x))
    (hFbar_cont : ContinuousOn (fun Y ↦ transformedFlux F (UPlus Y) (defGrad Gmap Y)) (Set.Icc a b))
    (hψ_cont : ContinuousOn ψPlus (Set.Icc a b))
    (hbdry_cont : ∀ f : BoxFace n, ContinuousOn (fun X ↦
      dotProduct (ψPlus X)
        (Hbar (UPlus X) (UMinus f X) (boxFaceNormal f X) (defGrad Gmap X))) (Set.Icc a b))
    (hFbar_diff : ∀ X ∈ Set.univ.pi (fun i ↦ Set.Ioo (a i) (b i)),
      DifferentiableAt ℝ (fun Y ↦ transformedFlux F (UPlus Y) (defGrad Gmap Y)) X)
    (hψ_diff : ∀ X ∈ Set.univ.pi (fun i ↦ Set.Ioo (a i) (b i)), DifferentiableAt ℝ ψPlus X)
    (hvol : IntegrableOn (fun X ↦
      frobInner (transformedFlux F (UPlus X) (defGrad Gmap X)) (vecGrad ψPlus X)) (Set.Icc a b))
    (hsrc : IntegrableOn (fun X ↦
      dotProduct (ψPlus X) (transformedSource S (UPlus X) (jacobianDet Gmap X))) (Set.Icc a b)) :
    IsElemDGWeakSol F S (fun _ ↦ Hbar) (Set.Icc a b) (boxFaceMeasure a b) boxFaceNormal
      UPlus UMinus Gmap ψPlus := by
  rw [isElemDGWeakSol_iff, elemDGWeakResidual_def,
    elemDGBoundaryIntegral_box_eq_boxBoundarySum hcons hab hUM_true hUM_false hbdry_cont,
    TauCeti.boxBoundarySum_def]
  let Fbar : (Fin (n + 1) → ℝ) → Matrix (Fin m) (Fin (n + 1)) ℝ :=
    fun Y ↦ transformedFlux F (UPlus Y) (defGrad Gmap Y)
  let Φ : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ := fun l Y ↦ ∑ k : Fin m, ψPlus Y k * Fbar Y k l
  let D : Fin (n + 1) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ := fun l X ↦ fderiv ℝ (Φ l) X
  have hc : ∀ l : Fin (n + 1), ContinuousOn (Φ l) (Set.Icc a b) := fun l ↦
    continuousOn_finset_sum Finset.univ fun k _ ↦
      ((continuous_apply k).comp_continuousOn hψ_cont).mul
        ((continuous_apply l).comp_continuousOn ((continuous_apply k).comp_continuousOn hFbar_cont))
  have hd : ∀ X ∈ (Set.univ.pi fun i ↦ Set.Ioo (a i) (b i)) \ ∅, ∀ l : Fin (n + 1),
      HasFDerivAt (Φ l) (D l X) X := by
    rintro X ⟨hX, _⟩ l
    exact (DifferentiableAt.fun_sum fun k _ ↦ ((differentiableAt_pi.mp (hψ_diff X hX)) k).mul
      (differentiableAt_pi.mp (differentiableAt_pi.mp (hFbar_diff X hX) k) l)).hasFDerivAt
  have hsum_eq : ∀ X ∈ Set.univ.pi (fun i ↦ Set.Ioo (a i) (b i)),
      (∑ l : Fin (n + 1), D l X (Pi.single l 1)) =
        frobInner (Fbar X) (vecGrad ψPlus X) +
          dotProduct (ψPlus X) (transformedSource S (UPlus X) (jacobianDet Gmap X)) := fun X hX ↦
    (hsol.div_vecMul_sub_frobInner_eq (hsub hX) (hFbar_diff X hX) (hψ_diff X hX)).symm ▸ by ring
  have hae : (fun X ↦ ∑ l : Fin (n + 1), D l X (Pi.single l 1)) =ᵐ[volume.restrict (Set.Icc a b)]
      (fun X ↦ frobInner (Fbar X) (vecGrad ψPlus X) +
        dotProduct (ψPlus X) (transformedSource S (UPlus X) (jacobianDet Gmap X))) := by
    rw [volume_pi, ← Measure.restrict_congr_set Measure.univ_pi_Ioo_ae_eq_Icc]
    exact (ae_restrict_mem (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo).measurableSet).mono
      hsum_eq
  have hdiv := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable' a b hab Φ D ∅
    countable_empty hc hd ((hvol.add hsrc).congr_fun_ae hae.symm)
  rw [integral_congr_ae hae, integral_add hvol hsrc] at hdiv
  rw [← hdiv, elemDGVolumeIntegral_def, elemDGSourceIntegral_def]; ring

private lemma differentiableAt_defGrad_entry_of_contDiffOn {d : ℕ} {Ω₀ : Set (Fin d → ℝ)}
    (hΩ₀ : IsOpen Ω₀) {Gmap : (Fin d → ℝ) → (Fin d → ℝ)} (hG : ContDiffOn ℝ 2 Gmap Ω₀)
    {X : Fin d → ℝ} (hX : X ∈ Ω₀) (i j : Fin d) :
    DifferentiableAt ℝ (fun Y ↦ defGrad Gmap Y i j) X :=
  (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).contDiff.contDiffAt.comp X
    (hG.contDiffAt (hΩ₀.mem_nhds hX))).fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero |>.clm_apply (differentiableAt_const (Pi.single j 1))

private lemma differentiableAt_transformedFlux_const {m d : ℕ}
    (F : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ) (W₀ : Fin m → ℝ) {Ω₀ : Set (Fin d → ℝ)}
    (hΩ₀ : IsOpen Ω₀) {Gmap : (Fin d → ℝ) → (Fin d → ℝ)} (hG : ContDiffOn ℝ 2 Gmap Ω₀)
    {X : Fin d → ℝ} (hX : X ∈ Ω₀) (hdet : jacobianDet Gmap X ≠ 0) :
    DifferentiableAt ℝ (fun Y ↦ transformedFlux F W₀ (defGrad Gmap Y)) X := by
  have hdet_diff : DifferentiableAt ℝ (jacobianDet Gmap) X := by
    have hfn : jacobianDet Gmap = fun Y ↦ ∑ σ : Equiv.Perm (Fin d),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin d, defGrad Gmap Y (σ i) i := by
      ext Y; simp only [jacobianDet_apply, Matrix.det_apply]
      exact Finset.sum_congr rfl fun σ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]
    rw [hfn]; refine DifferentiableAt.fun_sum fun σ _ ↦ DifferentiableAt.const_mul ?_ _
    clear hfn; induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (differentiableAt_defGrad_entry_of_contDiffOn hΩ₀ hG hX (σ a) a).mul ih
  have hfeq : (fun Y ↦ transformedFlux F W₀ (defGrad Gmap Y)) =ᶠ[nhds X]
      fun Y ↦ F W₀ * (defGrad Gmap Y).adjugateᵀ :=
    (hdet_diff.continuousAt.eventually_ne hdet).mono fun _ hY ↦
      transformedFlux_eq_mul_adjugate_transpose F W₀ hY
  refine hfeq.differentiableAt_iff.mpr ?_
  have hdentry := differentiableAt_defGrad_entry_of_contDiffOn hΩ₀ hG hX
  change DifferentiableAt ℝ (fun Y i j ↦ (F W₀ * (defGrad Gmap Y).adjugateᵀ) i j) X
  rw [differentiableAt_pi]; intro i; rw [differentiableAt_pi]; intro j
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact DifferentiableAt.fun_sum fun k _ ↦ DifferentiableAt.const_mul
    (Matrix.differentiableAt_adjugate_apply (defGrad Gmap) X hdentry j k) _

/-- **Curved-Mesh Free-Stream Preservation**: for any constant state `W₀` with `S W₀ = 0`, any
`C²` curved domain mapping `Gmap` on an open neighborhood `Ω₀` of `Icc a b` (`a ≤ b`) with
`jacobianDet Gmap X ≠ 0` on `Icc a b`, any consistent numerical flux `Hbar`, and any componentwise
polynomial test function `ψPlus`, `IsElemDGWeakSol` holds on the box `Icc a b`. -/
theorem isElemDGWeakSol_box_freeStream {m n p' : ℕ}
    (F : (Fin m → ℝ) → Matrix (Fin m) (Fin (n + 1)) ℝ) {S : (Fin m → ℝ) → (Fin m → ℝ)}
    {Hbar : (Fin m → ℝ) → (Fin m → ℝ) → (Fin (n + 1) → ℝ) →
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ → (Fin m → ℝ)}
    (hcons : IsConsistentRefNumFlux F Hbar) {a b : Fin (n + 1) → ℝ} (hab : a ≤ b)
    {Ω₀ : Set (Fin (n + 1) → ℝ)} (hΩ₀ : IsOpen Ω₀) (hsub : Set.Icc a b ⊆ Ω₀)
    {Gmap : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)} (hG : ContDiffOn ℝ 2 Gmap Ω₀)
    (hdet : ∀ X ∈ Set.Icc a b, jacobianDet Gmap X ≠ 0) {W₀ : Fin m → ℝ} (hS : S W₀ = 0)
    {ψPlus : (Fin (n + 1) → ℝ) → (Fin m → ℝ)}
    (hψ : ∀ i : Fin m, (fun X ↦ ψPlus X i) ∈ Module.polyFunSubmodule (Fin (n + 1) → ℝ) p') :
    IsElemDGWeakSol F S (fun _ ↦ Hbar) (Set.Icc a b) (boxFaceMeasure a b) boxFaceNormal
      (fun _ ↦ W₀) (fun _ _ ↦ W₀) Gmap ψPlus := by
  have hIoo_sub : Set.univ.pi (fun i ↦ Set.Ioo (a i) (b i)) ⊆ Set.Icc a b :=
    fun _ hX ↦ ⟨fun i ↦ (hX i trivial).1.le, fun i ↦ (hX i trivial).2.le⟩
  have hsol : IsTransformedConservationSol F S (Set.univ.pi fun i ↦ Set.Ioo (a i) (b i))
      Gmap (fun _ ↦ W₀) := fun X hX ↦ by
    have hXIcc := hIoo_sub hX
    rw [matrixDiv_transformedFlux_const_eq_zero F W₀ (hG.contDiffAt (hΩ₀.mem_nhds (hsub hXIcc)))
      (hdet X hXIcc), transformedSource_apply, hS, smul_zero]
  have hFbar_cont : ContinuousOn (fun Y ↦ transformedFlux F W₀ (defGrad Gmap Y)) (Set.Icc a b) :=
    fun X hX ↦ (differentiableAt_transformedFlux_const F W₀ hΩ₀ hG (hsub hX)
      (hdet X hX)).continuousAt.continuousWithinAt
  have hψ_cont_all : Continuous ψPlus := continuous_pi fun i ↦
    (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule (hψ i)).1.continuous
  have hψ_diff_all : Differentiable ℝ ψPlus := differentiable_pi.mpr fun i ↦
    (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule (hψ i)).1
  have hvecGrad_cont : Continuous (vecGrad ψPlus) := by
    change Continuous (fun X i j ↦ vecGrad ψPlus X i j)
    rw [continuous_pi_iff]; intro i; rw [continuous_pi_iff]; intro j
    rw [show (fun X ↦ vecGrad ψPlus X i j) = fun X ↦ fderiv ℝ (fun Y ↦ ψPlus Y i) X (Pi.single j 1)
      from funext fun _ ↦ by simp [vecGrad_apply]]
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)).continuous.comp
      (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule (hψ i)).2
  have hbdry_cont : ∀ f : BoxFace n, ContinuousOn (fun X ↦
      dotProduct (ψPlus X) (Hbar W₀ W₀ (boxFaceNormal f X) (defGrad Gmap X))) (Set.Icc a b) := by
    intro f
    have hnorm_const : ∀ X, boxFaceNormal f X = boxFaceNormal f 0 := by
      rcases f with ⟨i, b'⟩; cases b' <;> intro X <;> rfl
    have heq : ContinuousOn (fun X ↦ dotProduct (ψPlus X)
        ((transformedFlux F W₀ (defGrad Gmap X)).mulVec (boxFaceNormal f 0))) (Set.Icc a b) :=
      continuousOn_finset_sum Finset.univ fun i _ ↦
        ((continuous_apply i).comp hψ_cont_all).continuousOn.mul <|
          continuousOn_finset_sum Finset.univ fun j _ ↦ ((continuous_apply j).comp_continuousOn
            ((continuous_apply i).comp_continuousOn hFbar_cont)).mul continuousOn_const
    exact heq.congr fun X _ ↦ by rw [hcons, hnorm_const X]
  have hvol_cont : ContinuousOn (fun X ↦
      frobInner (transformedFlux F W₀ (defGrad Gmap X)) (vecGrad ψPlus X)) (Set.Icc a b) :=
    continuousOn_finset_sum Finset.univ fun i _ ↦ continuousOn_finset_sum Finset.univ fun j _ ↦
      ((continuous_apply j).comp_continuousOn
        ((continuous_apply i).comp_continuousOn hFbar_cont)).mul
        ((continuous_apply j).comp ((continuous_apply i).comp hvecGrad_cont)).continuousOn
  have hsrc_cont : ContinuousOn (fun X ↦
      dotProduct (ψPlus X) (transformedSource S W₀ (jacobianDet Gmap X))) (Set.Icc a b) := by
    simpa [transformedSource_apply, hS] using continuousOn_const
  exact isElemDGWeakSol_box hcons hab Subset.rfl hsol (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    hFbar_cont hψ_cont_all.continuousOn hbdry_cont
    (fun X hX ↦ differentiableAt_transformedFlux_const F W₀ hΩ₀ hG (hsub (hIoo_sub hX))
      (hdet X (hIoo_sub hX)))
    (fun X _ ↦ hψ_diff_all X) (hvol_cont.integrableOn_compact isCompact_Icc)
    (hsrc_cont.integrableOn_compact isCompact_Icc)

/-- **Interior-Face Conservation Cancellation** across a shared interior face with measure `σ` for
any conservative numerical flux `Hbar`. -/
theorem integral_dotProduct_conservativeRefNumFlux_add_eq_zero {m d : ℕ}
    {Hbar : (Fin m → ℝ) → (Fin m → ℝ) → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ → (Fin m → ℝ)}
    (hcons : IsConservativeRefNumFlux Hbar) (σ : Measure (Fin d → ℝ))
    (NPlus : (Fin d → ℝ) → (Fin d → ℝ)) (UPlus UMinus : (Fin d → ℝ) → (Fin m → ℝ))
    (Gmap : (Fin d → ℝ) → (Fin d → ℝ)) (ψ : (Fin d → ℝ) → (Fin m → ℝ)) :
    (∫ X, dotProduct (ψ X) (Hbar (UPlus X) (UMinus X) (NPlus X) (defGrad Gmap X)) ∂σ) +
      (∫ X, dotProduct (ψ X) (Hbar (UMinus X) (UPlus X) (-NPlus X) (defGrad Gmap X)) ∂σ) = 0 := by
  rw [show (fun X ↦ dotProduct (ψ X) (Hbar (UMinus X) (UPlus X) (-NPlus X) (defGrad Gmap X))) =
      fun X ↦ -dotProduct (ψ X) (Hbar (UPlus X) (UMinus X) (NPlus X) (defGrad Gmap X)) from
    funext fun _ ↦ by rw [hcons, dotProduct_neg], integral_neg, add_neg_cancel]

/-- Shared-face cancellation phrased via `elemDGBoundaryIntegral` over a single shared face. -/
theorem elemDGBoundaryIntegral_sharedFace_add_eq_zero {m d : ℕ}
    {Hbar : (Fin m → ℝ) → (Fin m → ℝ) → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ → (Fin m → ℝ)}
    (hcons : IsConservativeRefNumFlux Hbar) (σ : Measure (Fin d → ℝ))
    (NPlus : (Fin d → ℝ) → (Fin d → ℝ)) (UPlus UMinus : (Fin d → ℝ) → (Fin m → ℝ))
    (Gmap : (Fin d → ℝ) → (Fin d → ℝ)) (ψ : (Fin d → ℝ) → (Fin m → ℝ)) :
    elemDGBoundaryIntegral (fun _ : Unit ↦ Hbar) (fun _ ↦ σ) (fun _ ↦ NPlus) UPlus
        (fun _ ↦ UMinus) Gmap ψ +
      elemDGBoundaryIntegral (fun _ : Unit ↦ Hbar) (fun _ ↦ σ) (fun _ X ↦ -NPlus X) UMinus
        (fun _ ↦ UPlus) Gmap ψ = 0 := by
  simp only [elemDGBoundaryIntegral_def, Fintype.sum_unique]
  exact integral_dotProduct_conservativeRefNumFlux_add_eq_zero hcons σ NPlus UPlus UMinus Gmap ψ

/-- Constant-test-function specialization of interior-face conservation cancellation. -/
theorem integral_dotProduct_conservativeRefNumFlux_const_add_eq_zero {m d : ℕ}
    {Hbar : (Fin m → ℝ) → (Fin m → ℝ) → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ → (Fin m → ℝ)}
    (hcons : IsConservativeRefNumFlux Hbar) (σ : Measure (Fin d → ℝ))
    (NPlus : (Fin d → ℝ) → (Fin d → ℝ)) (UPlus UMinus : (Fin d → ℝ) → (Fin m → ℝ))
    (Gmap : (Fin d → ℝ) → (Fin d → ℝ)) (c : Fin m → ℝ) :
    (∫ X, dotProduct c (Hbar (UPlus X) (UMinus X) (NPlus X) (defGrad Gmap X)) ∂σ) +
      (∫ X, dotProduct c (Hbar (UMinus X) (UPlus X) (-NPlus X) (defGrad Gmap X)) ∂σ) = 0 :=
  integral_dotProduct_conservativeRefNumFlux_add_eq_zero hcons σ NPlus UPlus UMinus Gmap (fun _ ↦ c)

end FluxesAndWeakForm

end Papers.arxiv_2304_11427

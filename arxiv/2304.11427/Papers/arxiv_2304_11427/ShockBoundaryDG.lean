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

public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialLagrange
public import Papers.arxiv_2304_11427.DiscontinuousGalerkin
public import Papers.arxiv_2304_11427.HoistOptimization

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FinCases

/-!
# Algebraic DG Residuals, Upstream Element Removal, and Shock-Alignment Witness

This module formalizes, under standard Lean axioms, Sections 2.3, 4.2, and 5 of
`arXiv:2304.11427v1`, building on `DiscontinuousGalerkin` and `HoistOptimization`:

1. **Algebraic DG residuals and HOIST feasibility**: trial-field reconstruction
   `reconstructTrialField`, mesh-DoF domain-map parametrization `meshMapOfDofs`, cellwise
   polynomial trace extraction `polyInteriorTraceLM` (with `PrincipalLattice` Lagrange node
   uniqueness), assembled residuals `meshDGWeakResidual`, `algDGResidual`, and
   `algEnrichedDGResidual`, the span-inclusion implication `R(u, x) = 0 → r(u, x) = 0`, and
   exact zero-residual HOIST global optimality.
2. **Upstream element removal and shock-boundary flux remark**: DoF count additivity and strict
   reduction across the four Section 5 benchmarks (`229 → 172`, `491 → 159`, `681 → 576`,
   `82 → 42`), exact downstream residual preservation, vanishing of upstream constant-state box
   residuals, and the stationary-shock discrepancy between `directBoundaryRefFlux` and
   `refLaxFriedrichsFlux`.
3. **Concrete 2-cell space-time advection shock-alignment vs. misalignment witness**: a genuine
   2-cell (`p = 0` trial vs. `p' = 1` enriched test) 2D space-time advection system on a $C^0$
   piecewise-bilinear shock-tracking mesh `shearMeshMap y`, with unique standard-DG feasibility
   for all `y ∈ (-1, 1)` and global HOIST optimality iff `y = 1 / 2`.

## Source correspondence

* `govern.tex` (`arXiv:2304.11427v1`, ):
  Equations (11)–(12): `reconstructTrialField`,
  `meshMapOfDofs`, `polyInteriorTraceLM`, `polyInteriorTraceLM_affineSimplex_lagrange`,
  `meshDGWeakResidual`, `algDGResidual`, `algEnrichedDGResidual`,
  `algDGResidual_eq_zero_of_algEnrichedDGResidual_eq_zero`.
* `bndmov_solve.tex`:
  `finrank_dgElemPolySpace_sum`, `finrank_dgElemPolySpace_sum_lt`, `finrank_dgSpace_sum_lt`,
  `elemDGWeakResidual_downstream_eq_of_upstream_const`,
  `algDGResidual_downstream_eq_of_upstream_const`, `elemDGWeakResidual_upstream_const_eq_zero_box`.
* `numexp.tex`:
  Section 5.1 Remark 2 (`directBoundaryRefFlux_eq_of_isSteadyRankineHugoniot`,
  `refLaxFriedrichsFlux_sub_interior_of_isSteadyRankineHugoniot`,
  `refLaxFriedrichsFlux_ne_directBoundaryRefFlux_of_isSteadyRankineHugoniot`) and
  `upstreamRemoval_benchmark_dof_reductions`.

## Formalization Notes

None.
-/

public section

open Filter Matrix MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2304_11427

/-! ### 1. Algebraic DG Residuals, Trace Extraction, and HOIST Bridge -/

section AlgebraicDG

/-- Reconstructs a global DG vector field `(Fin d → ℝ) → (Fin m → ℝ)` from `u` and basis `φ`. -/
def reconstructTrialField {d m Nu : ℕ} (φ : Fin Nu → (Fin d → ℝ) → (Fin m → ℝ))
    (u : EuclideanSpace ℝ (Fin Nu)) (X : Fin d → ℝ) : Fin m → ℝ := ∑ a : Fin Nu, u a • φ a X
theorem reconstructTrialField_def {d m Nu : ℕ} (φ : Fin Nu → (Fin d → ℝ) → (Fin m → ℝ))
    (u : EuclideanSpace ℝ (Fin Nu)) (X : Fin d → ℝ) :
    reconstructTrialField φ u X = ∑ a : Fin Nu, u a • φ a X := by rfl
@[simp, grind =] theorem reconstructTrialField_apply {d m Nu : ℕ}
    (φ : Fin Nu → (Fin d → ℝ) → (Fin m → ℝ)) (u : EuclideanSpace ℝ (Fin Nu)) (X : Fin d → ℝ)
    (i : Fin m) : reconstructTrialField φ u X i = ∑ a : Fin Nu, u a * φ a X i := by
  simp [reconstructTrialField_def, Finset.sum_apply]
@[simp] theorem reconstructTrialField_zero {d m Nu : ℕ} (φ : Fin Nu → (Fin d → ℝ) → (Fin m → ℝ)) :
    reconstructTrialField φ 0 = 0 := by ext X i; simp

theorem reconstructTrialField_mem_dgFnSpace {d m p Nu : ℕ} {K : Type*}
    {cell : K → Set (Fin d → ℝ)} (φ : Fin Nu → (Fin d → ℝ) → (Fin m → ℝ))
    (hφ : ∀ a : Fin Nu, φ a ∈ dgFnSpace d m p cell) (u : EuclideanSpace ℝ (Fin Nu)) :
    reconstructTrialField φ u ∈ dgFnSpace d m p cell := by
  rw [show reconstructTrialField φ u = ∑ a : Fin Nu, u a • φ a by ext X i; simp [Finset.sum_apply]]
  exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ (u a) (hφ a)

/-- Parametrizes a domain mapping `(Fin d → ℝ) → (Fin d → ℝ)` from `x` and CG basis `χ`. -/
def meshMapOfDofs {d Nx : ℕ} (χ : Fin Nx → (Fin d → ℝ) → (Fin d → ℝ))
    (x : EuclideanSpace ℝ (Fin Nx)) (X : Fin d → ℝ) : Fin d → ℝ := ∑ b : Fin Nx, x b • χ b X
theorem meshMapOfDofs_def {d Nx : ℕ} (χ : Fin Nx → (Fin d → ℝ) → (Fin d → ℝ))
    (x : EuclideanSpace ℝ (Fin Nx)) (X : Fin d → ℝ) :
    meshMapOfDofs χ x X = ∑ b : Fin Nx, x b • χ b X := by rfl
@[simp, grind =] theorem meshMapOfDofs_apply {d Nx : ℕ} (χ : Fin Nx → (Fin d → ℝ) → (Fin d → ℝ))
    (x : EuclideanSpace ℝ (Fin Nx)) (X : Fin d → ℝ) (i : Fin d) :
    meshMapOfDofs χ x X i = ∑ b : Fin Nx, x b * χ b X i := by
  simp [meshMapOfDofs_def, Finset.sum_apply]

theorem continuousOn_meshMapOfDofs {d Nx : ℕ} {s : Set (Fin d → ℝ)}
    (χ : Fin Nx → (Fin d → ℝ) → (Fin d → ℝ)) (hcont : ∀ b : Fin Nx, ContinuousOn (χ b) s)
    (x : EuclideanSpace ℝ (Fin Nx)) : ContinuousOn (meshMapOfDofs χ x) s := by
  change ContinuousOn (fun X ↦ ∑ b ∈ (Finset.univ : Finset (Fin Nx)), x b • χ b X) s
  induction (Finset.univ : Finset (Fin Nx)) using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a t ha ih =>
    simpa only [Finset.sum_insert ha] using (continuousOn_const.fun_smul (hcont a)).fun_add ih

theorem meshMapOfDofs_mem_domainMapSpace {d q Nx : ℕ} {K : Type*}
    {cell : K → Set (Fin d → ℝ)} (χ : Fin Nx → (Fin d → ℝ) → (Fin d → ℝ))
    (hcont : ∀ b : Fin Nx, ContinuousOn (χ b) (⋃ κ : K, cell κ))
    (hχ : ∀ b : Fin Nx, restrictToDomainMap cell (χ b) (hcont b) ∈ domainMapSpace d q cell)
    (x : EuclideanSpace ℝ (Fin Nx)) :
    restrictToDomainMap cell (meshMapOfDofs χ x) (continuousOn_meshMapOfDofs χ hcont x) ∈
      domainMapSpace d q cell := by
  have heq : restrictToDomainMap cell (meshMapOfDofs χ x)
      (continuousOn_meshMapOfDofs χ hcont x) =
      ∑ b : Fin Nx, x b • restrictToDomainMap cell (χ b) (hcont b) := by
    ext i X; rw [restrictToDomainMap_apply, meshMapOfDofs_apply]
    simp [Finset.sum_apply, ContinuousMap.coe_sum]
  rw [heq]; exact Submodule.sum_mem _ fun b _ ↦ Submodule.smul_mem _ (x b) (hχ b)

/-- Interior polynomial trace extraction linear map on `dgSpace d m p cell`. -/
noncomputable def polyInteriorTraceLM {d m p : ℕ} {K : Type*}
    (cell : K → Set (Fin d → ℝ)) (hint : ∀ κ : K, (interior (cell κ)).Nonempty) (κ : K) :
    dgSpace d m p cell →ₗ[ℝ] ((Fin d → ℝ) → (Fin m → ℝ)) where
  toFun v X i := (dgCellRep d m p cell hint v κ i : (Fin d → ℝ) → ℝ) X
  map_add' v₁ v₂ := by ext X i; rw [map_add]; rfl
  map_smul' c v := by ext X i; rw [map_smul]; rfl
@[simp, grind =] theorem polyInteriorTraceLM_apply {d m p : ℕ} {K : Type*}
    (cell : K → Set (Fin d → ℝ)) (hint : ∀ κ : K, (interior (cell κ)).Nonempty) (κ : K)
    (v : dgSpace d m p cell) (X : Fin d → ℝ) (i : Fin m) :
    polyInteriorTraceLM cell hint κ v X i =
      (dgCellRep d m p cell hint v κ i : (Fin d → ℝ) → ℝ) X := by rfl

/-- On each element `cell κ`, `polyInteriorTraceLM` agrees `volume`-a.e. with `v.1 i`. -/
theorem polyInteriorTraceLM_ae_eq {d m p : ℕ} {K : Type*}
    (cell : K → Set (Fin d → ℝ)) (hint : ∀ κ : K, (interior (cell κ)).Nonempty) (κ : K)
    (v : dgSpace d m p cell) (i : Fin m) :
    (fun X ↦ polyInteriorTraceLM cell hint κ v X i) =ᵐ[MeasureTheory.volume.restrict (cell κ)]
      (v.1 i : (Fin d → ℝ) → ℝ) := by
  simp only [polyInteriorTraceLM_apply, dgCellRep_apply]
  exact (FiniteElement.ae_eq_cellPolyRep MeasureTheory.volume p cell κ (hint κ)
    ⟨(v.1 i : (Fin d → ℝ) → ℝ),
      FiniteElement.mem_brokenPolySubmodule_iff.mpr (mem_dgSpace_iff.mp v.2 i)⟩).symm

/-- On global constant vector fields `c`, `polyInteriorTraceLM` reproduces `c` everywhere. -/
theorem polyInteriorTraceLM_const {d m : ℕ} (p : ℕ) {K : Type*} [Finite K]
    (cell : K → Set (Fin d → ℝ)) (hint : ∀ κ : K, (interior (cell κ)).Nonempty)
    (hmeas : ∀ κ : K, MeasurableSet (cell κ)) (hcomp : ∀ κ : K, IsCompact (cell κ))
    (κ : K) (c : Fin m → ℝ) (X : Fin d → ℝ) :
    polyInteriorTraceLM (p := p) cell hint κ
      (toDgSpace d m p cell ⟨fun _ ↦ c, const_mem_dgFnSpace hmeas hcomp c⟩) X = c := by
  ext i; rw [polyInteriorTraceLM_apply, dgCellRep_toDgSpace]
  have hconst : (⟨fun _ : Fin d → ℝ ↦ c i,
      FiniteElement.const_mem_brokenPolySubmodule MeasureTheory.volume p cell (c i)⟩ :
      FiniteElement.brokenPolySubmodule MeasureTheory.volume p cell) =
      ⟨fun Y ↦ (fun _ ↦ c) Y i, (mem_dgFnSpace_iff.mp (const_mem_dgFnSpace hmeas hcomp c) i).1⟩ :=
    rfl
  rw [← hconst, FiniteElement.cellPolyRep_const]

/-- Uniqueness of `polyInteriorTraceLM` from mapped `PrincipalLattice d p` simplex Lagrange nodes
`A (MvPolynomial.refSimplexNode α)`. -/
theorem polyInteriorTraceLM_affineSimplex_lagrange {d m p : ℕ} {K : Type*}
    (cell : K → Set (Fin d → ℝ)) (hint : ∀ κ : K, (interior (cell κ)).Nonempty) (κ : K)
    (A : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ)) {v₁ v₂ : dgSpace d m p cell}
    (hnodes : ∀ α : MvPolynomial.PrincipalLattice d p,
      polyInteriorTraceLM cell hint κ v₁ (A (MvPolynomial.refSimplexNode α)) =
        polyInteriorTraceLM cell hint κ v₂ (A (MvPolynomial.refSimplexNode α))) :
    polyInteriorTraceLM cell hint κ v₁ = polyInteriorTraceLM cell hint κ v₂ := by
  ext X i
  obtain ⟨q₁, hq₁, hval₁⟩ :=
    (Module.mem_polyFunSubmodule_iff_of_linearEquiv (LinearEquiv.refl ℝ (Fin d → ℝ))).mp
      (FiniteElement.comp_affineEquiv_mem_polyFunSubmodule A (dgCellRep d m p cell hint v₁ κ i).2)
  obtain ⟨q₂, hq₂, hval₂⟩ :=
    (Module.mem_polyFunSubmodule_iff_of_linearEquiv (LinearEquiv.refl ℝ (Fin d → ℝ))).mp
      (FiniteElement.comp_affineEquiv_mem_polyFunSubmodule A (dgCellRep d m p cell hint v₂ κ i).2)
  have hqeq : q₁ = q₂ :=
    (MvPolynomial.isUnisolvent_restrictTotalDegree_refSimplexNode d p).eq_of_forall_apply_eq
      hq₁ hq₂ fun α ↦ by
      have hnode := congrFun (hnodes α) i; simp only [polyInteriorTraceLM_apply] at hnode
      have h1 := hval₁ (MvPolynomial.refSimplexNode α)
      have h2 := hval₂ (MvPolynomial.refSimplexNode α)
      simp only [LinearEquiv.refl_apply, Function.comp_apply] at h1 h2
      exact h1.symm.trans (hnode.trans h2)
  have hX := congrArg (fun q : MvPolynomial (Fin d) ℝ ↦ MvPolynomial.eval (A.symm X) q) hqeq
  have h1 := hval₁ (A.symm X); have h2 := hval₂ (A.symm X)
  simp only [LinearEquiv.refl_apply, Function.comp_apply, AffineEquiv.apply_symm_apply] at h1 h2
  rw [polyInteriorTraceLM_apply, polyInteriorTraceLM_apply]; exact h1.trans (hX.trans h2.symm)

/-- Reconstructs elementwise interior polynomial fields `K → (Fin d → ℝ) → (Fin m → ℝ)` from `u`. -/
def reconstructCellField {K : Type*} {d m Nu : ℕ} (φ : Fin Nu → K → (Fin d → ℝ) → (Fin m → ℝ))
    (u : EuclideanSpace ℝ (Fin Nu)) (κ : K) (X : Fin d → ℝ) : Fin m → ℝ :=
  ∑ a : Fin Nu, u a • φ a κ X
@[simp, grind =] theorem reconstructCellField_apply {K : Type*} {d m Nu : ℕ}
    (φ : Fin Nu → K → (Fin d → ℝ) → (Fin m → ℝ)) (u : EuclideanSpace ℝ (Fin Nu)) (κ : K)
    (X : Fin d → ℝ) (i : Fin m) :
    reconstructCellField φ u κ X i = ∑ a : Fin Nu, u a * φ a κ X i := by
  simp [reconstructCellField, Finset.sum_apply]

/-- `polyInteriorTraceLM` maps linear combinations in `dgSpace` to `reconstructCellField`. -/
theorem polyInteriorTraceLM_sum_smul {d m p Nu : ℕ} {K : Type*}
    (cell : K → Set (Fin d → ℝ)) (hint : ∀ κ : K, (interior (cell κ)).Nonempty)
    (v : Fin Nu → dgSpace d m p cell) (u : EuclideanSpace ℝ (Fin Nu)) (κ : K) :
    polyInteriorTraceLM cell hint κ (∑ a : Fin Nu, u a • v a) =
      reconstructCellField (fun a κ' ↦ polyInteriorTraceLM cell hint κ' (v a)) u κ := by
  rw [map_sum]; simp_rw [map_smul]; ext X i; simp [reconstructCellField_apply, Finset.sum_apply]

/-- Parametrizes elementwise smooth domain mappings `K → (Fin d → ℝ) → (Fin d → ℝ)` from `x`. -/
def cellMapOfDofs {K : Type*} {d Nx : ℕ} (χ : Fin Nx → K → (Fin d → ℝ) → (Fin d → ℝ))
    (x : EuclideanSpace ℝ (Fin Nx)) (κ : K) (X : Fin d → ℝ) : Fin d → ℝ :=
  ∑ b : Fin Nx, x b • χ b κ X
@[simp, grind =] theorem cellMapOfDofs_apply {K : Type*} {d Nx : ℕ}
    (χ : Fin Nx → K → (Fin d → ℝ) → (Fin d → ℝ)) (x : EuclideanSpace ℝ (Fin Nx)) (κ : K)
    (X : Fin d → ℝ) (i : Fin d) : cellMapOfDofs χ x κ X i = ∑ b : Fin Nx, x b * χ b κ X i := by
  simp [cellMapOfDofs, Finset.sum_apply]

section MeshResidual
variable {m d Nu Nx : ℕ} {K : Type*} [Fintype K] {Face : K → Type*} [∀ κ : K, Fintype (Face κ)]
  (F : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ) (S : (Fin m → ℝ) → (Fin m → ℝ))
  (Hface : ∀ κ : K, Face κ → (Fin m → ℝ) → (Fin m → ℝ) → (Fin d → ℝ) →
    Matrix (Fin d) (Fin d) ℝ → (Fin m → ℝ))
  (K_set : K → Set (Fin d → ℝ)) (σFace : ∀ κ : K, Face κ → Measure (Fin d → ℝ))
  (NFace : ∀ κ : K, Face κ → (Fin d → ℝ) → (Fin d → ℝ))

/-- Mesh-summed DG weak residual `∑ κ, elemDGWeakResidual ... (ψ κ)` evaluated on elementwise
interior polynomial test traces `ψ : K → (Fin d → ℝ) → (Fin m → ℝ)`. -/
noncomputable def meshDGWeakResidual (UPlus : K → (Fin d → ℝ) → (Fin m → ℝ))
    (UMinus : ∀ κ : K, Face κ → (Fin d → ℝ) → (Fin m → ℝ))
    (Gmap : K → (Fin d → ℝ) → (Fin d → ℝ)) (ψ : K → (Fin d → ℝ) → (Fin m → ℝ)) : ℝ :=
  ∑ κ : K, elemDGWeakResidual F S (Hface κ) (K_set κ) (σFace κ) (NFace κ)
    (UPlus κ) (UMinus κ) (Gmap κ) (ψ κ)
theorem meshDGWeakResidual_def (UPlus : K → (Fin d → ℝ) → (Fin m → ℝ))
    (UMinus : ∀ κ : K, Face κ → (Fin d → ℝ) → (Fin m → ℝ))
    (Gmap : K → (Fin d → ℝ) → (Fin d → ℝ)) (ψ : K → (Fin d → ℝ) → (Fin m → ℝ)) :
    meshDGWeakResidual F S Hface K_set σFace NFace UPlus UMinus Gmap ψ =
      ∑ κ : K, elemDGWeakResidual F S (Hface κ) (K_set κ) (σFace κ) (NFace κ)
        (UPlus κ) (UMinus κ) (Gmap κ) (ψ κ) := by rfl
@[simp] theorem meshDGWeakResidual_zero (UPlus : K → (Fin d → ℝ) → (Fin m → ℝ))
    (UMinus : ∀ κ : K, Face κ → (Fin d → ℝ) → (Fin m → ℝ))
    (Gmap : K → (Fin d → ℝ) → (Fin d → ℝ)) :
    meshDGWeakResidual F S Hface K_set σFace NFace UPlus UMinus Gmap 0 = 0 := by
  simp [meshDGWeakResidual_def]
theorem meshDGWeakResidual_smul (UPlus : K → (Fin d → ℝ) → (Fin m → ℝ))
    (UMinus : ∀ κ : K, Face κ → (Fin d → ℝ) → (Fin m → ℝ))
    (Gmap : K → (Fin d → ℝ) → (Fin d → ℝ)) (c : ℝ) (ψ : K → (Fin d → ℝ) → (Fin m → ℝ)) :
    meshDGWeakResidual F S Hface K_set σFace NFace UPlus UMinus Gmap (c • ψ) =
      c * meshDGWeakResidual F S Hface K_set σFace NFace UPlus UMinus Gmap ψ := by
  simp only [meshDGWeakResidual_def, Pi.smul_apply, elemDGWeakResidual_smul, Finset.mul_sum]

theorem meshDGWeakResidual_add (hK : ∀ κ : K, MeasurableSet (K_set κ))
    (UPlus : K → (Fin d → ℝ) → (Fin m → ℝ))
    (UMinus : ∀ κ : K, Face κ → (Fin d → ℝ) → (Fin m → ℝ))
    (Gmap : K → (Fin d → ℝ) → (Fin d → ℝ)) {ψ₁ ψ₂ : K → (Fin d → ℝ) → (Fin m → ℝ)}
    (hd₁ : ∀ κ : K, ∀ X ∈ K_set κ, DifferentiableAt ℝ (ψ₁ κ) X)
    (hd₂ : ∀ κ : K, ∀ X ∈ K_set κ, DifferentiableAt ℝ (ψ₂ κ) X)
    (hv₁ : ∀ κ : K, IntegrableOn (fun X ↦
      frobInner (transformedFlux F (UPlus κ X) (defGrad (Gmap κ) X)) (vecGrad (ψ₁ κ) X)) (K_set κ))
    (hv₂ : ∀ κ : K, IntegrableOn (fun X ↦
      frobInner (transformedFlux F (UPlus κ X) (defGrad (Gmap κ) X)) (vecGrad (ψ₂ κ) X)) (K_set κ))
    (hs₁ : ∀ κ : K, IntegrableOn (fun X ↦
      dotProduct (ψ₁ κ X) (transformedSource S (UPlus κ X) (jacobianDet (Gmap κ) X))) (K_set κ))
    (hs₂ : ∀ κ : K, IntegrableOn (fun X ↦
      dotProduct (ψ₂ κ X) (transformedSource S (UPlus κ X) (jacobianDet (Gmap κ) X))) (K_set κ))
    (hb₁ : ∀ κ : K, ∀ f : Face κ, Integrable (fun X ↦ dotProduct (ψ₁ κ X)
      (Hface κ f (UPlus κ X) (UMinus κ f X) (NFace κ f X) (defGrad (Gmap κ) X))) (σFace κ f))
    (hb₂ : ∀ κ : K, ∀ f : Face κ, Integrable (fun X ↦ dotProduct (ψ₂ κ X)
      (Hface κ f (UPlus κ X) (UMinus κ f X) (NFace κ f X) (defGrad (Gmap κ) X))) (σFace κ f)) :
    meshDGWeakResidual F S Hface K_set σFace NFace UPlus UMinus Gmap (ψ₁ + ψ₂) =
      meshDGWeakResidual F S Hface K_set σFace NFace UPlus UMinus Gmap ψ₁ +
        meshDGWeakResidual F S Hface K_set σFace NFace UPlus UMinus Gmap ψ₂ := by
  simp only [meshDGWeakResidual_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun κ _ ↦ elemDGWeakResidual_add F S (Hface κ) (K_set κ)
    (σFace κ) (NFace κ) (UPlus κ) (UMinus κ) (Gmap κ) (hK κ) (hd₁ κ) (hd₂ κ) (hv₁ κ) (hv₂ κ)
    (hs₁ κ) (hs₂ κ) (hb₁ κ) (hb₂ κ)

private theorem meshDGWeakResidual_eq_zero_of_mem_span
    (hK : ∀ κ : K, MeasurableSet (K_set κ)) (UPlus : K → (Fin d → ℝ) → (Fin m → ℝ))
    (UMinus : ∀ κ : K, Face κ → (Fin d → ℝ) → (Fin m → ℝ)) (Gmap : K → (Fin d → ℝ) → (Fin d → ℝ))
    {Ntest : ℕ} {ψ' : Fin Ntest → K → (Fin d → ℝ) → (Fin m → ℝ)}
    (hd : ∀ a : Fin Ntest, ∀ κ : K, ∀ X ∈ K_set κ, DifferentiableAt ℝ (ψ' a κ) X)
    (hv : ∀ a : Fin Ntest, ∀ κ : K, IntegrableOn (fun X ↦ frobInner
      (transformedFlux F (UPlus κ X) (defGrad (Gmap κ) X)) (vecGrad (ψ' a κ) X)) (K_set κ))
    (hs : ∀ a : Fin Ntest, ∀ κ : K, IntegrableOn (fun X ↦
      dotProduct (ψ' a κ X) (transformedSource S (UPlus κ X) (jacobianDet (Gmap κ) X))) (K_set κ))
    (hb : ∀ a : Fin Ntest, ∀ κ : K, ∀ f : Face κ, Integrable (fun X ↦ dotProduct (ψ' a κ X)
      (Hface κ f (UPlus κ X) (UMinus κ f X) (NFace κ f X) (defGrad (Gmap κ) X))) (σFace κ f))
    (hzero : ∀ a : Fin Ntest,
      meshDGWeakResidual F S Hface K_set σFace NFace UPlus UMinus Gmap (ψ' a) = 0)
    {φ : K → (Fin d → ℝ) → (Fin m → ℝ)} (hmem : φ ∈ Submodule.span ℝ (Set.range ψ')) :
    meshDGWeakResidual F S Hface K_set σFace NFace UPlus UMinus Gmap φ = 0 := by
  let P : (K → (Fin d → ℝ) → (Fin m → ℝ)) → Prop := fun ψ ↦
    (∀ κ : K, ∀ X ∈ K_set κ, DifferentiableAt ℝ (ψ κ) X) ∧
    (∀ κ : K, IntegrableOn (fun X ↦
      frobInner (transformedFlux F (UPlus κ X) (defGrad (Gmap κ) X)) (vecGrad (ψ κ) X)) (K_set κ)) ∧
    (∀ κ : K, IntegrableOn (fun X ↦
      dotProduct (ψ κ X) (transformedSource S (UPlus κ X) (jacobianDet (Gmap κ) X))) (K_set κ)) ∧
    (∀ κ : K, ∀ f : Face κ, Integrable (fun X ↦ dotProduct (ψ κ X)
      (Hface κ f (UPlus κ X) (UMinus κ f X) (NFace κ f X) (defGrad (Gmap κ) X))) (σFace κ f)) ∧
    meshDGWeakResidual F S Hface K_set σFace NFace UPlus UMinus Gmap ψ = 0
  have hP : P φ := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro ψ ⟨a, rfl⟩; exact ⟨hd a, hv a, hs a, hb a, hzero a⟩
    · refine ⟨fun _ _ _ ↦ differentiableAt_const 0, fun κ ↦ ?_, fun κ ↦ ?_, fun κ f ↦ ?_,
        meshDGWeakResidual_zero F S Hface K_set σFace NFace UPlus UMinus Gmap⟩ <;>
        simp [vecGrad_zero]
    · rintro ψ₁ ψ₂ _ _ ⟨hd₁, hv₁, hs₁, hb₁, hz₁⟩ ⟨hd₂, hv₂, hs₂, hb₂, hz₂⟩
      refine ⟨fun κ X hX ↦ (hd₁ κ X hX).add (hd₂ κ X hX), fun κ ↦ ?_, fun κ ↦ ?_, fun κ f ↦ ?_, ?_⟩
      · have hae : (fun X ↦ frobInner (transformedFlux F (UPlus κ X) (defGrad (Gmap κ) X))
            (vecGrad ((ψ₁ + ψ₂) κ) X)) =ᵐ[MeasureTheory.volume.restrict (K_set κ)] fun X ↦
            frobInner (transformedFlux F (UPlus κ X) (defGrad (Gmap κ) X)) (vecGrad (ψ₁ κ) X) +
              frobInner (transformedFlux F (UPlus κ X) (defGrad (Gmap κ) X)) (vecGrad (ψ₂ κ) X) :=
          (ae_restrict_mem (hK κ)).mono fun X hX ↦ by
            dsimp only
            rw [Pi.add_apply, vecGrad_add (hd₁ κ X hX) (hd₂ κ X hX), frobInner_add_right]
        exact ((hv₁ κ).add (hv₂ κ)).congr_fun_ae hae.symm
      · rw [show (fun X ↦ dotProduct ((ψ₁ + ψ₂) κ X)
            (transformedSource S (UPlus κ X) (jacobianDet (Gmap κ) X))) = fun X ↦
            dotProduct (ψ₁ κ X) (transformedSource S (UPlus κ X) (jacobianDet (Gmap κ) X)) +
              dotProduct (ψ₂ κ X) (transformedSource S (UPlus κ X) (jacobianDet (Gmap κ) X)) from
            funext fun X ↦ add_dotProduct (ψ₁ κ X) (ψ₂ κ X) _]
        exact (hs₁ κ).add (hs₂ κ)
      · rw [show (fun X ↦ dotProduct ((ψ₁ + ψ₂) κ X)
            (Hface κ f (UPlus κ X) (UMinus κ f X) (NFace κ f X) (defGrad (Gmap κ) X))) =
            fun X ↦ dotProduct (ψ₁ κ X)
                (Hface κ f (UPlus κ X) (UMinus κ f X) (NFace κ f X) (defGrad (Gmap κ) X)) +
              dotProduct (ψ₂ κ X)
                (Hface κ f (UPlus κ X) (UMinus κ f X) (NFace κ f X) (defGrad (Gmap κ) X)) from
            funext fun X ↦ add_dotProduct (ψ₁ κ X) (ψ₂ κ X) _]
        exact (hb₁ κ f).add (hb₂ κ f)
      · rw [meshDGWeakResidual_add F S Hface K_set σFace NFace hK UPlus UMinus Gmap hd₁ hd₂ hv₁ hv₂
          hs₁ hs₂ hb₁ hb₂, hz₁, hz₂, add_zero]
    · rintro c ψ _ ⟨hdψ, hvψ, hsψ, hbψ, hzψ⟩
      refine ⟨fun κ X hX ↦ (hdψ κ X hX).const_smul c, fun κ ↦ ?_, fun κ ↦ ?_, fun κ f ↦ ?_, ?_⟩
      · simp only [Pi.smul_apply, vecGrad_smul, frobInner_smul_right]; exact (hvψ κ).const_mul c
      · simp only [Pi.smul_apply, smul_dotProduct, smul_eq_mul]; exact (hsψ κ).const_mul c
      · simp only [Pi.smul_apply, smul_dotProduct, smul_eq_mul]; exact (hbψ κ f).const_mul c
      · rw [meshDGWeakResidual_smul, hzψ, mul_zero]
  exact hP.2.2.2.2

section AlgebraicResiduals
variable (φ : Fin Nu → K → (Fin d → ℝ) → (Fin m → ℝ))
  (UMinus : (K → (Fin d → ℝ) → (Fin m → ℝ)) → ∀ κ : K, Face κ → (Fin d → ℝ) → (Fin m → ℝ))
  (χ : Fin Nx → K → (Fin d → ℝ) → (Fin d → ℝ))

/-- Algebraic DG residual vector `r(u, x) ∈ ℝ^{Nu}`. -/
noncomputable def algDGResidual (u : EuclideanSpace ℝ (Fin Nu)) (x : EuclideanSpace ℝ (Fin Nx)) :
    EuclideanSpace ℝ (Fin Nu) :=
  WithLp.toLp 2 (fun a : Fin Nu ↦ meshDGWeakResidual F S Hface K_set σFace NFace
    (reconstructCellField φ u) (UMinus (reconstructCellField φ u)) (cellMapOfDofs χ x) (φ a))
theorem algDGResidual_def (u : EuclideanSpace ℝ (Fin Nu)) (x : EuclideanSpace ℝ (Fin Nx)) :
    algDGResidual F S Hface K_set σFace NFace φ UMinus χ u x =
      WithLp.toLp 2 (fun a : Fin Nu ↦ meshDGWeakResidual F S Hface K_set σFace NFace
        (reconstructCellField φ u) (UMinus (reconstructCellField φ u))
        (cellMapOfDofs χ x) (φ a)) := by rfl
@[simp, grind =] theorem algDGResidual_apply
    (u : EuclideanSpace ℝ (Fin Nu)) (x : EuclideanSpace ℝ (Fin Nx)) (a : Fin Nu) :
    algDGResidual F S Hface K_set σFace NFace φ UMinus χ u x a =
      meshDGWeakResidual F S Hface K_set σFace NFace (reconstructCellField φ u)
        (UMinus (reconstructCellField φ u)) (cellMapOfDofs χ x) (φ a) := by rfl

/-- Algebraic enriched DG residual vector `R(u, x) ∈ ℝ^{Nu'}`. -/
noncomputable def algEnrichedDGResidual {Nu' : ℕ}
    (ψ' : Fin Nu' → K → (Fin d → ℝ) → (Fin m → ℝ))
    (u : EuclideanSpace ℝ (Fin Nu)) (x : EuclideanSpace ℝ (Fin Nx)) :
    EuclideanSpace ℝ (Fin Nu') :=
  WithLp.toLp 2 (fun b : Fin Nu' ↦ meshDGWeakResidual F S Hface K_set σFace NFace
    (reconstructCellField φ u) (UMinus (reconstructCellField φ u)) (cellMapOfDofs χ x) (ψ' b))
theorem algEnrichedDGResidual_def {Nu' : ℕ} (ψ' : Fin Nu' → K → (Fin d → ℝ) → (Fin m → ℝ))
    (u : EuclideanSpace ℝ (Fin Nu)) (x : EuclideanSpace ℝ (Fin Nx)) :
    algEnrichedDGResidual F S Hface K_set σFace NFace φ UMinus χ ψ' u x =
      WithLp.toLp 2 (fun b : Fin Nu' ↦ meshDGWeakResidual F S Hface K_set σFace NFace
        (reconstructCellField φ u) (UMinus (reconstructCellField φ u))
        (cellMapOfDofs χ x) (ψ' b)) := by rfl
@[simp, grind =] theorem algEnrichedDGResidual_apply {Nu' : ℕ}
    (ψ' : Fin Nu' → K → (Fin d → ℝ) → (Fin m → ℝ))
    (u : EuclideanSpace ℝ (Fin Nu)) (x : EuclideanSpace ℝ (Fin Nx)) (b : Fin Nu') :
    algEnrichedDGResidual F S Hface K_set σFace NFace φ UMinus χ ψ' u x b =
      meshDGWeakResidual F S Hface K_set σFace NFace (reconstructCellField φ u)
        (UMinus (reconstructCellField φ u)) (cellMapOfDofs χ x) (ψ' b) := by rfl

/-- Exact variational equivalence: `r(u, x) = 0` iff `meshDGWeakResidual ... ψ = 0` for every
`ψ ∈ Submodule.span ℝ (Set.range φ)`. -/
theorem algDGResidual_eq_zero_iff (hK : ∀ κ : K, MeasurableSet (K_set κ))
    (u : EuclideanSpace ℝ (Fin Nu)) (x : EuclideanSpace ℝ (Fin Nx))
    (hd : ∀ a : Fin Nu, ∀ κ : K, ∀ X ∈ K_set κ, DifferentiableAt ℝ (φ a κ) X)
    (hv : ∀ a : Fin Nu, ∀ κ : K, IntegrableOn (fun X ↦
      frobInner (transformedFlux F (reconstructCellField φ u κ X)
        (defGrad (cellMapOfDofs χ x κ) X)) (vecGrad (φ a κ) X)) (K_set κ))
    (hs : ∀ a : Fin Nu, ∀ κ : K, IntegrableOn (fun X ↦
      dotProduct (φ a κ X) (transformedSource S (reconstructCellField φ u κ X)
        (jacobianDet (cellMapOfDofs χ x κ) X))) (K_set κ))
    (hb : ∀ a : Fin Nu, ∀ κ : K, ∀ f : Face κ, Integrable (fun X ↦
      dotProduct (φ a κ X) (Hface κ f (reconstructCellField φ u κ X)
        (UMinus (reconstructCellField φ u) κ f X) (NFace κ f X)
        (defGrad (cellMapOfDofs χ x κ) X))) (σFace κ f)) :
    algDGResidual F S Hface K_set σFace NFace φ UMinus χ u x = 0 ↔
      ∀ ψ ∈ Submodule.span ℝ (Set.range φ),
        meshDGWeakResidual F S Hface K_set σFace NFace
          (reconstructCellField φ u) (UMinus (reconstructCellField φ u))
          (cellMapOfDofs χ x) ψ = 0 := by
  refine ⟨fun hr ψ hψ ↦ meshDGWeakResidual_eq_zero_of_mem_span F S Hface K_set σFace NFace hK
      (reconstructCellField φ u) (UMinus (reconstructCellField φ u)) (cellMapOfDofs χ x)
      hd hv hs hb (fun a ↦ ?_) hψ, fun hall ↦ ?_⟩
  · simpa [algDGResidual_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin Nu) ↦ v a) hr
  · ext a; simpa [algDGResidual_apply] using hall (φ a) (Submodule.subset_span ⟨a, rfl⟩)

/-- **Span-inclusion theorem (`R(u, x) = 0 → r(u, x) = 0`)**. -/
theorem algDGResidual_eq_zero_of_algEnrichedDGResidual_eq_zero {Nu' : ℕ}
    (hK : ∀ κ : K, MeasurableSet (K_set κ)) (ψ' : Fin Nu' → K → (Fin d → ℝ) → (Fin m → ℝ))
    (hspan : ∀ a : Fin Nu, φ a ∈ Submodule.span ℝ (Set.range ψ'))
    (u : EuclideanSpace ℝ (Fin Nu)) (x : EuclideanSpace ℝ (Fin Nx))
    (hd : ∀ b : Fin Nu', ∀ κ : K, ∀ X ∈ K_set κ, DifferentiableAt ℝ (ψ' b κ) X)
    (hv : ∀ b : Fin Nu', ∀ κ : K, IntegrableOn (fun X ↦
      frobInner (transformedFlux F (reconstructCellField φ u κ X)
        (defGrad (cellMapOfDofs χ x κ) X)) (vecGrad (ψ' b κ) X)) (K_set κ))
    (hs : ∀ b : Fin Nu', ∀ κ : K, IntegrableOn (fun X ↦
      dotProduct (ψ' b κ X) (transformedSource S (reconstructCellField φ u κ X)
        (jacobianDet (cellMapOfDofs χ x κ) X))) (K_set κ))
    (hb : ∀ b : Fin Nu', ∀ κ : K, ∀ f : Face κ, Integrable (fun X ↦
      dotProduct (ψ' b κ X) (Hface κ f (reconstructCellField φ u κ X)
        (UMinus (reconstructCellField φ u) κ f X) (NFace κ f X)
        (defGrad (cellMapOfDofs χ x κ) X))) (σFace κ f))
    (hR : algEnrichedDGResidual F S Hface K_set σFace NFace φ UMinus χ ψ' u x = 0) :
    algDGResidual F S Hface K_set σFace NFace φ UMinus χ u x = 0 := by
  ext a; rw [algDGResidual_apply]
  refine meshDGWeakResidual_eq_zero_of_mem_span F S Hface K_set σFace NFace hK
    (reconstructCellField φ u) (UMinus (reconstructCellField φ u)) (cellMapOfDofs χ x)
    hd hv hs hb (fun b ↦ ?_) (hspan a)
  simpa [algEnrichedDGResidual_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin Nu') ↦ v b) hR

/-- **HOIST Feasibility from Vanishing Enriched Residual**. -/
theorem mem_hoistFeasibleSet_of_hoistErrObj_eq_zero {Ny Nu' : ℕ}
    (hK : ∀ κ : K, MeasurableSet (K_set κ)) (ψ' : Fin Nu' → K → (Fin d → ℝ) → (Fin m → ℝ))
    (hspan : ∀ a : Fin Nu, φ a ∈ Submodule.span ℝ (Set.range ψ'))
    (ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx))
    {u : EuclideanSpace ℝ (Fin Nu)} {y : EuclideanSpace ℝ (Fin Ny)}
    (hd : ∀ b : Fin Nu', ∀ κ : K, ∀ X ∈ K_set κ, DifferentiableAt ℝ (ψ' b κ) X)
    (hv : ∀ b : Fin Nu', ∀ κ : K, IntegrableOn (fun X ↦
      frobInner (transformedFlux F (reconstructCellField φ u κ X)
        (defGrad (cellMapOfDofs χ (ϕ y) κ) X)) (vecGrad (ψ' b κ) X)) (K_set κ))
    (hs : ∀ b : Fin Nu', ∀ κ : K, IntegrableOn (fun X ↦
      dotProduct (ψ' b κ X) (transformedSource S (reconstructCellField φ u κ X)
        (jacobianDet (cellMapOfDofs χ (ϕ y) κ) X))) (K_set κ))
    (hb : ∀ b : Fin Nu', ∀ κ : K, ∀ f : Face κ, Integrable (fun X ↦
      dotProduct (ψ' b κ X) (Hface κ f (reconstructCellField φ u κ X)
        (UMinus (reconstructCellField φ u) κ f X) (NFace κ f X)
        (defGrad (cellMapOfDofs χ (ϕ y) κ) X))) (σFace κ f))
    (herr : hoistErrObj (algEnrichedDGResidual F S Hface K_set σFace NFace φ UMinus χ ψ')
      u (ϕ y) = 0) :
    (u, y) ∈ hoistFeasibleSet (algDGResidual F S Hface K_set σFace NFace φ UMinus χ) ϕ := by
  rw [mem_hoistFeasibleSet_iff]; rw [hoistErrObj_eq_zero_iff] at herr
  exact algDGResidual_eq_zero_of_algEnrichedDGResidual_eq_zero F S Hface K_set σFace NFace φ
    UMinus χ hK ψ' hspan u (ϕ y) hd hv hs hb herr

/-- **HOIST Global Optimality Certificate** at `κ = 0` from vanishing enriched residual. -/
theorem isHoistGlobalMin_of_hoistErrObj_eq_zero {Ny Nu' Ne : ℕ}
    (hK : ∀ κ : K, MeasurableSet (K_set κ)) (ψ' : Fin Nu' → K → (Fin d → ℝ) → (Fin m → ℝ))
    (hspan : ∀ a : Fin Nu, φ a ∈ Submodule.span ℝ (Set.range ψ'))
    (Rmsh : EuclideanSpace ℝ (Fin Nx) → EuclideanSpace ℝ (Fin Ne))
    (ϕ : EuclideanSpace ℝ (Fin Ny) → EuclideanSpace ℝ (Fin Nx))
    {uStar : EuclideanSpace ℝ (Fin Nu)} {yStar : EuclideanSpace ℝ (Fin Ny)}
    (hd : ∀ b : Fin Nu', ∀ κ : K, ∀ X ∈ K_set κ, DifferentiableAt ℝ (ψ' b κ) X)
    (hv : ∀ b : Fin Nu', ∀ κ : K, IntegrableOn (fun X ↦
      frobInner (transformedFlux F (reconstructCellField φ uStar κ X)
        (defGrad (cellMapOfDofs χ (ϕ yStar) κ) X)) (vecGrad (ψ' b κ) X)) (K_set κ))
    (hs : ∀ b : Fin Nu', ∀ κ : K, IntegrableOn (fun X ↦
      dotProduct (ψ' b κ X) (transformedSource S (reconstructCellField φ uStar κ X)
        (jacobianDet (cellMapOfDofs χ (ϕ yStar) κ) X))) (K_set κ))
    (hb : ∀ b : Fin Nu', ∀ κ : K, ∀ f : Face κ, Integrable (fun X ↦
      dotProduct (ψ' b κ X) (Hface κ f (reconstructCellField φ uStar κ X)
        (UMinus (reconstructCellField φ uStar) κ f X) (NFace κ f X)
        (defGrad (cellMapOfDofs χ (ϕ yStar) κ) X))) (σFace κ f))
    (herr : hoistErrObj (algEnrichedDGResidual F S Hface K_set σFace NFace φ UMinus χ ψ')
      uStar (ϕ yStar) = 0) :
    IsHoistGlobalMin (algDGResidual F S Hface K_set σFace NFace φ UMinus χ)
      (algEnrichedDGResidual F S Hface K_set σFace NFace φ UMinus χ ψ') Rmsh ϕ 0 (uStar, yStar) :=
  (isHoistGlobalMin_of_zero_residuals
    (mem_hoistFeasibleSet_iff.mp (mem_hoistFeasibleSet_of_hoistErrObj_eq_zero
      F S Hface K_set σFace NFace φ UMinus χ hK ψ' hspan ϕ hd hv hs hb herr))
    ((hoistErrObj_eq_zero_iff _ _ _).mp herr) (Or.inl rfl)).1

end AlgebraicResiduals
end MeshResidual
end AlgebraicDG

/-! ### 2. Upstream Element Removal and Shock-Boundary Flux Remark -/

section UpstreamRemoval

/-- Additivity of the DG element polynomial DoF count across `K_up ⊕ K_down`. -/
theorem finrank_dgElemPolySpace_sum (K_up K_down : Type*) [Finite K_up] [Finite K_down]
    (d m p : ℕ) :
    Module.finrank ℝ (dgElemPolySpace (K_up ⊕ K_down) d m p) =
      Module.finrank ℝ (dgElemPolySpace K_up d m p) +
        Module.finrank ℝ (dgElemPolySpace K_down d m p) := by
  have _ : Fintype K_up := Fintype.ofFinite K_up; have _ : Fintype K_down := Fintype.ofFinite K_down
  simp only [finrank_dgElemPolySpace, Fintype.card_sum, add_mul]

/-- Strict DoF reduction when removing any nonempty collection of upstream elements `K_up`. -/
theorem finrank_dgElemPolySpace_sum_lt (K_up K_down : Type*) [Finite K_up] [Finite K_down]
    [Nonempty K_up] (d : ℕ) {m : ℕ} (hm : 0 < m) (p : ℕ) :
    Module.finrank ℝ (dgElemPolySpace K_down d m p) <
      Module.finrank ℝ (dgElemPolySpace (K_up ⊕ K_down) d m p) := by
  have _ : Fintype K_up := Fintype.ofFinite K_up; have _ : Fintype K_down := Fintype.ofFinite K_down
  rw [finrank_dgElemPolySpace_sum, finrank_dgElemPolySpace K_up d m p]
  exact Nat.lt_add_of_pos_left (Nat.mul_pos (Nat.mul_pos Fintype.card_pos hm)
    (Nat.choose_pos (Nat.le_add_left p d)))

/-- Strict DoF reduction on `dgSpace` when removing any nonempty upstream collection `K_up`. -/
theorem finrank_dgSpace_sum_lt {K_up K_down : Type*} [Finite K_up] [Finite K_down]
    [Nonempty K_up] {d m : ℕ} (hm : 0 < m) (p : ℕ) (cell : (K_up ⊕ K_down) → Set (Fin d → ℝ))
    (hmeas : ∀ κ, MeasurableSet (cell κ)) (hcomp : ∀ κ, IsCompact (cell κ))
    (hdisj : Pairwise (Function.onFun (MeasureTheory.AEDisjoint MeasureTheory.volume) cell))
    (hint : ∀ κ, (interior (cell κ)).Nonempty) :
    Module.finrank ℝ (dgSpace d m p (cell ∘ Sum.inr)) < Module.finrank ℝ (dgSpace d m p cell) := by
  have _ : Fintype K_up := Fintype.ofFinite K_up; have _ : Fintype K_down := Fintype.ofFinite K_down
  have hdisj_r : Pairwise
      (Function.onFun (MeasureTheory.AEDisjoint MeasureTheory.volume) (cell ∘ Sum.inr)) :=
    fun _ _ hne ↦ hdisj (Sum.inr_injective.ne hne)
  rw [finrank_dgSpace d m p (cell ∘ Sum.inr) (fun κ ↦ hmeas (Sum.inr κ))
      (fun κ ↦ hcomp (Sum.inr κ)) hdisj_r (fun κ ↦ hint (Sum.inr κ)),
    finrank_dgSpace d m p cell hmeas hcomp hdisj hint, ← finrank_dgElemPolySpace,
    ← finrank_dgElemPolySpace]
  exact finrank_dgElemPolySpace_sum_lt K_up K_down d hm p

/-- Strict DG DoF reductions across all four upstream-removal benchmarks (`229 → 172`, `491 → 159`,
`681 → 576`, `82 → 42`) for every polynomial degree `p : ℕ`, together with the exact `p = 2`
space-time Riemann DoF counts (`1476 → 756`). -/
theorem upstreamRemoval_benchmark_dof_reductions :
    (∀ p : ℕ, Module.finrank ℝ (dgElemPolySpace (Fin 172) 2 4 p) <
        Module.finrank ℝ (dgElemPolySpace (Fin 229) 2 4 p)) ∧
    (∀ p : ℕ, Module.finrank ℝ (dgElemPolySpace (Fin 159) 3 5 p) <
        Module.finrank ℝ (dgElemPolySpace (Fin 491) 3 5 p)) ∧
    (∀ p : ℕ, Module.finrank ℝ (dgElemPolySpace (Fin 576) 2 4 p) <
        Module.finrank ℝ (dgElemPolySpace (Fin 681) 2 4 p)) ∧
    ((∀ p : ℕ, Module.finrank ℝ (dgElemPolySpace (Fin 42) 2 3 p) <
        Module.finrank ℝ (dgElemPolySpace (Fin 82) 2 3 p)) ∧
      Module.finrank ℝ (dgElemPolySpace (Fin 82) 2 3 2) = 1476 ∧
      Module.finrank ℝ (dgElemPolySpace (Fin 42) 2 3 2) = 756) := by
  refine ⟨fun p ↦ ?_, fun p ↦ ?_, fun p ↦ ?_, fun p ↦ ?_, ?_, ?_⟩ <;>
    simp only [finrank_dgElemPolySpace, Fintype.card_fin]
  · exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.choose_pos (Nat.le_add_left p 2))
  · exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.choose_pos (Nat.le_add_left p 3))
  · exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.choose_pos (Nat.le_add_left p 2))
  · exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.choose_pos (Nat.le_add_left p 2))
  · decide
  · decide

/-- **Exact Downstream Elemental Residual Preservation** under constant farfield shock trace. -/
theorem elemDGWeakResidual_downstream_eq_of_upstream_const {m d : ℕ} {Face : Type*} [Fintype Face]
    (F : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ) (S : (Fin m → ℝ) → (Fin m → ℝ))
    (Hface : Face → (Fin m → ℝ) → (Fin m → ℝ) → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ →
      (Fin m → ℝ)) (K_set : Set (Fin d → ℝ)) (σFace : Face → Measure (Fin d → ℝ))
    (NFace : Face → (Fin d → ℝ) → (Fin d → ℝ)) (UPlus : (Fin d → ℝ) → (Fin m → ℝ))
    (UMinus_full UMinus_red : Face → (Fin d → ℝ) → (Fin m → ℝ)) (uInf : Fin m → ℝ)
    (isShockFace : Face → Prop)
    (hfull : ∀ f : Face, isShockFace f → ∀ᵐ X ∂(σFace f), UMinus_full f X = uInf)
    (hred : ∀ f : Face, isShockFace f → ∀ᵐ X ∂(σFace f), UMinus_red f X = uInf)
    (hother : ∀ f : Face, ¬isShockFace f → ∀ᵐ X ∂(σFace f), UMinus_full f X = UMinus_red f X)
    (Gmap : (Fin d → ℝ) → (Fin d → ℝ)) (ψ : (Fin d → ℝ) → (Fin m → ℝ)) :
    elemDGWeakResidual F S Hface K_set σFace NFace UPlus UMinus_full Gmap ψ =
      elemDGWeakResidual F S Hface K_set σFace NFace UPlus UMinus_red Gmap ψ := by
  refine elemDGWeakResidual_congr_UMinus F S Hface K_set σFace NFace UPlus Gmap (fun f ↦ ?_) ψ
  by_cases hf : isShockFace f
  · exact (hfull f hf).mp ((hred f hf).mono fun _ h1 h2 ↦ h2.trans h1.symm)
  · exact hother f hf

/-- **Exact Downstream Algebraic Residual Preservation** across `K_up ⊕ K_down`. -/
theorem algDGResidual_downstream_eq_of_upstream_const {m d : ℕ}
    {K_up K_down : Type*} [Fintype K_up] [Fintype K_down]
    {Face : (K_up ⊕ K_down) → Type*} [∀ κ, Fintype (Face κ)]
    (F : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ) (S : (Fin m → ℝ) → (Fin m → ℝ))
    (Hface : ∀ κ, Face κ → (Fin m → ℝ) → (Fin m → ℝ) → (Fin d → ℝ) →
      Matrix (Fin d) (Fin d) ℝ → (Fin m → ℝ))
    (K_set : (K_up ⊕ K_down) → Set (Fin d → ℝ)) (σFace : ∀ κ, Face κ → Measure (Fin d → ℝ))
    (NFace : ∀ κ, Face κ → (Fin d → ℝ) → (Fin d → ℝ))
    (UPlus_full : (K_up ⊕ K_down) → (Fin d → ℝ) → (Fin m → ℝ))
    (UMinus_full : ∀ κ, Face κ → (Fin d → ℝ) → (Fin m → ℝ))
    (UMinus_red : ∀ κd : K_down, Face (Sum.inr κd) → (Fin d → ℝ) → (Fin m → ℝ))
    (Gmap_full : (K_up ⊕ K_down) → (Fin d → ℝ) → (Fin d → ℝ))
    (ψ : (K_up ⊕ K_down) → (Fin d → ℝ) → (Fin m → ℝ))
    (hup_zero : ∀ κu : K_up, elemDGWeakResidual F S (Hface (Sum.inl κu)) (K_set (Sum.inl κu))
      (σFace (Sum.inl κu)) (NFace (Sum.inl κu)) (UPlus_full (Sum.inl κu))
      (UMinus_full (Sum.inl κu)) (Gmap_full (Sum.inl κu)) (ψ (Sum.inl κu)) = 0)
    (hdown_trace : ∀ κd : K_down, ∀ f : Face (Sum.inr κd),
      ∀ᵐ X ∂(σFace (Sum.inr κd) f), UMinus_full (Sum.inr κd) f X = UMinus_red κd f X) :
    meshDGWeakResidual F S Hface K_set σFace NFace UPlus_full UMinus_full Gmap_full ψ =
      meshDGWeakResidual F S (fun κd ↦ Hface (Sum.inr κd)) (fun κd ↦ K_set (Sum.inr κd))
        (fun κd ↦ σFace (Sum.inr κd)) (fun κd ↦ NFace (Sum.inr κd))
        (fun κd ↦ UPlus_full (Sum.inr κd)) UMinus_red (fun κd ↦ Gmap_full (Sum.inr κd))
        (fun κd ↦ ψ (Sum.inr κd)) := by
  rw [meshDGWeakResidual_def, meshDGWeakResidual_def, Fintype.sum_sum_type]
  have hzero_up : ∑ κu : K_up, elemDGWeakResidual F S (Hface (Sum.inl κu)) (K_set (Sum.inl κu))
      (σFace (Sum.inl κu)) (NFace (Sum.inl κu)) (UPlus_full (Sum.inl κu))
      (UMinus_full (Sum.inl κu)) (Gmap_full (Sum.inl κu)) (ψ (Sum.inl κu)) = 0 :=
    Finset.sum_eq_zero fun κu _ ↦ hup_zero κu
  rw [hzero_up, zero_add]
  exact Finset.sum_congr rfl fun κd _ ↦ elemDGWeakResidual_congr_UMinus F S
    (Hface (Sum.inr κd)) (K_set (Sum.inr κd)) (σFace (Sum.inr κd)) (NFace (Sum.inr κd))
    (UPlus_full (Sum.inr κd)) (Gmap_full (Sum.inr κd)) (hdown_trace κd) (ψ (Sum.inr κd))

/-- **Vanishing of Upstream Constant-State Box Residuals** for any polynomial test `ψ`. -/
theorem elemDGWeakResidual_upstream_const_eq_zero_box {m n p' : ℕ}
    (F : (Fin m → ℝ) → Matrix (Fin m) (Fin (n + 1)) ℝ) {S : (Fin m → ℝ) → (Fin m → ℝ)}
    {Hbar : (Fin m → ℝ) → (Fin m → ℝ) → (Fin (n + 1) → ℝ) →
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ → (Fin m → ℝ)}
    (hcons : IsConsistentRefNumFlux F Hbar) {a b : Fin (n + 1) → ℝ} (hab : a ≤ b)
    {Ω₀ : Set (Fin (n + 1) → ℝ)} (hΩ₀ : IsOpen Ω₀) (hsub : Set.Icc a b ⊆ Ω₀)
    {Gmap : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)}
    (hG : ContDiffOn ℝ 2 Gmap Ω₀) (hdet : ∀ X ∈ Set.Icc a b, jacobianDet Gmap X ≠ 0)
    {uInf : Fin m → ℝ} (hS : S uInf = 0) {ψ : (Fin (n + 1) → ℝ) → (Fin m → ℝ)}
    (hψ : ∀ i : Fin m, (fun X ↦ ψ X i) ∈ Module.polyFunSubmodule (Fin (n + 1) → ℝ) p') :
    elemDGWeakResidual F S (fun _ ↦ Hbar) (Set.Icc a b) (boxFaceMeasure a b) boxFaceNormal
      (fun _ ↦ uInf) (fun _ _ ↦ uInf) Gmap ψ = 0 :=
  (isElemDGWeakSol_iff _ _ _ _ _ _ _ _ _ _).mp
    (isElemDGWeakSol_box_freeStream F hcons hab hΩ₀ hsub hG hdet hS hψ)

/-- **Direct Physical-Flux Shock Boundary**: under `IsSteadyRankineHugoniot F uInf uPlus n`,
`directBoundaryRefFlux F uInf n 1 = (F uPlus).mulVec n`. -/
theorem directBoundaryRefFlux_eq_of_isSteadyRankineHugoniot {m d : ℕ}
    {F : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ} {uInf uPlus : Fin m → ℝ} {n : Fin d → ℝ}
    (hrh : IsSteadyRankineHugoniot F uInf uPlus n) :
    directBoundaryRefFlux F uInf n 1 = (F uPlus).mulVec n := by
  rw [directBoundaryRefFlux_apply, transformedFlux_one]
  exact (isSteadyRankineHugoniot_iff_mulVec_eq F uInf uPlus n).mp hrh

/-- **Riemann-Solver Dissipation Perturbation**: across a stationary shock,
`refLaxFriedrichsFlux F α uPlus uInf n 1 - (F uPlus).mulVec n = (α / 2 : ℝ) • (uPlus - uInf)`. -/
theorem refLaxFriedrichsFlux_sub_interior_of_isSteadyRankineHugoniot {m d : ℕ}
    {F : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ} {uInf uPlus : Fin m → ℝ} {n : Fin d → ℝ}
    (α : ℝ) (hrh : IsSteadyRankineHugoniot F uInf uPlus n) :
    refLaxFriedrichsFlux F α uPlus uInf n 1 - (F uPlus).mulVec n =
      (α / 2 : ℝ) • (uPlus - uInf) := by
  have heq := (isSteadyRankineHugoniot_iff_mulVec_eq F uInf uPlus n).mp hrh
  rw [refLaxFriedrichsFlux_apply, transformedFlux_one, transformedFlux_one, Matrix.add_mulVec,
    heq, ← two_smul ℝ ((F uPlus).mulVec n), smul_smul]; norm_num

/-- **Strict Discrepancy for Any Nonzero Dissipation**: when `uPlus ≠ uInf` and `α ≠ 0`,
`refLaxFriedrichsFlux F α uPlus uInf n 1 ≠ directBoundaryRefFlux F uInf n 1`. -/
theorem refLaxFriedrichsFlux_ne_directBoundaryRefFlux_of_isSteadyRankineHugoniot {m d : ℕ}
    {F : (Fin m → ℝ) → Matrix (Fin m) (Fin d) ℝ} {uInf uPlus : Fin m → ℝ} {n : Fin d → ℝ}
    {α : ℝ} (hα : α ≠ 0) (hne : uPlus ≠ uInf) (hrh : IsSteadyRankineHugoniot F uInf uPlus n) :
    refLaxFriedrichsFlux F α uPlus uInf n 1 ≠ directBoundaryRefFlux F uInf n 1 := by
  intro heq; rw [directBoundaryRefFlux_eq_of_isSteadyRankineHugoniot hrh] at heq
  have hsub := refLaxFriedrichsFlux_sub_interior_of_isSteadyRankineHugoniot α hrh
  rw [heq, sub_self] at hsub
  rcases smul_eq_zero.mp hsub.symm with hα0 | hu0
  · exact absurd (by linarith) hα
  · exact hne (sub_eq_zero.mp hu0)

end UpstreamRemoval

/-! ### 3. Concrete 2-Cell Space-Time Advection Shock-Alignment vs. Misalignment Witness -/

section AdvectionWitness

/-- Physical 2D space-time linear advection flux `F(u) = [s * u₀, u₀]`. -/
def advectFlux (s : ℝ) (W : Fin 1 → ℝ) : Matrix (Fin 1) (Fin 2) ℝ := !![s * W 0, W 0]
@[simp, grind =] theorem advectFlux_apply (s : ℝ) (W : Fin 1 → ℝ) :
    advectFlux s W = !![s * W 0, W 0] := by rfl

/-- Two-cell reference mesh partition of `[0, 2] × [0, 1]`. -/
def advectCell (κ : Fin 2) : Set (Fin 2 → ℝ) :=
  if κ = 0 then Set.Icc ![0, 0] ![1, 1] else Set.Icc ![1, 0] ![2, 1]
@[simp, grind =] theorem advectCell_zero : advectCell 0 = Set.Icc ![0, 0] ![1, 1] := by rfl
@[simp, grind =] theorem advectCell_one : advectCell 1 = Set.Icc ![1, 0] ![2, 1] := by rfl
private theorem advectCell_measurable (κ : Fin 2) : MeasurableSet (advectCell κ) := by
  fin_cases κ <;> simp [advectCell, isClosed_Icc.measurableSet]
private theorem advectCell_compact (κ : Fin 2) : IsCompact (advectCell κ) := by
  fin_cases κ <;> simp [advectCell, isCompact_Icc]

/-- Left-cell (`K_L`) bilinear domain mapping `(X₀, X₁) ↦ (X₀ (1 + y X₁), X₁)`. -/
def shearLeftMap (y : ℝ) (X : Fin 2 → ℝ) : Fin 2 → ℝ := ![X 0 * (1 + y * X 1), X 1]
/-- Right-cell (`K_R`) bilinear domain mapping `(X₀, X₁) ↦ (X₀ + y (2 - X₀) X₁, X₁)`. -/
def shearRightMap (y : ℝ) (X : Fin 2 → ℝ) : Fin 2 → ℝ := ![X 0 + y * (2 - X 0) * X 1, X 1]
/-- Globally continuous piecewise-bilinear shock-tracking mesh mapping on `[0, 2] × [0, 1]`. -/
noncomputable def shearMeshMap (y : ℝ) (X : Fin 2 → ℝ) : Fin 2 → ℝ :=
  if X 0 ≤ 1 then shearLeftMap y X else shearRightMap y X
/-- Elementwise smooth domain-mapping selection for the 2-cell mesh. -/
def advectElemMap (y : ℝ) : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ)
  | 0 => shearLeftMap y | 1 => shearRightMap y
@[simp, grind =] theorem advectElemMap_zero (y : ℝ) : advectElemMap y 0 = shearLeftMap y := by rfl
@[simp, grind =] theorem advectElemMap_one (y : ℝ) : advectElemMap y 1 = shearRightMap y := by rfl

private theorem continuous_shearLeftMap (y : ℝ) : Continuous (shearLeftMap y) := by
  rw [continuous_pi_iff]; intro i; fin_cases i
  · exact (continuous_apply 0).mul
      (continuous_const.add (continuous_const.mul (continuous_apply 1)))
  · exact continuous_apply 1

private theorem continuous_shearRightMap (y : ℝ) : Continuous (shearRightMap y) := by
  rw [continuous_pi_iff]; intro i; fin_cases i
  · exact (continuous_apply 0).add
      ((continuous_const.mul (continuous_const.sub (continuous_apply 0))).mul (continuous_apply 1))
  · exact continuous_apply 1

/-- Global continuity of the piecewise-bilinear `shearMeshMap y`. -/
theorem continuous_shearMeshMap (y : ℝ) : Continuous (shearMeshMap y) := by
  have hglue : ∀ X : Fin 2 → ℝ, X 0 = 1 → shearLeftMap y X = shearRightMap y X := fun X hX ↦ by
    ext i; fin_cases i <;> [ (dsimp [shearLeftMap, shearRightMap]; rw [hX]; ring); rfl ]
  refine Continuous.if (fun X hX ↦ ?_) (continuous_shearLeftMap y) (continuous_shearRightMap y)
  have hp0 : Continuous (fun Z : Fin 2 → ℝ ↦ Z 0) := continuous_apply 0
  have hcl : closure {Z : Fin 2 → ℝ | Z 0 ≤ 1} = {Z : Fin 2 → ℝ | Z 0 ≤ 1} :=
    (isClosed_le hp0 continuous_const).closure_eq
  have hle : X 0 ≤ 1 := by have hmem := hX.1; rw [hcl] at hmem; exact hmem
  have hge : 1 ≤ X 0 := by
    by_contra hlt; push Not at hlt
    exact hX.2 (mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      ((isOpen_lt hp0 continuous_const).mem_nhds hlt) fun _ h ↦ le_of_lt h))
  exact hglue X (le_antisymm hle hge)

/-- Membership of `shearMeshMap y` in `domainMapSpace 2 2 advectCell`. -/
theorem shearMeshMap_mem_domainMapSpace (y : ℝ) :
    restrictToDomainMap advectCell (shearMeshMap y) (continuous_shearMeshMap y).continuousOn ∈
      domainMapSpace 2 2 advectCell := by
  have hglue : ∀ X : Fin 2 → ℝ, X 0 = 1 → shearLeftMap y X = shearRightMap y X := fun X hX ↦ by
    ext i; fin_cases i <;> [ (dsimp [shearLeftMap, shearRightMap]; rw [hX]; ring); rfl ]
  rw [mem_domainMapSpace_iff]; intro i; refine mem_cgSpace_iff.mpr fun κ ↦ ?_
  let P_L0 : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.X 0 + MvPolynomial.C y * (MvPolynomial.X 0 * MvPolynomial.X 1)
  let P_R0 : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 + MvPolynomial.C (2 * y) * MvPolynomial.X 1
    + MvPolynomial.C (-y) * (MvPolynomial.X 0 * MvPolynomial.X 1)
  let P1 : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 1
  have hXdeg : ∀ j : Fin 2, (MvPolynomial.X j : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 1 :=
    fun j ↦ (MvPolynomial.totalDegree_X (R := ℝ) j).le
  have hX01 : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (hXdeg 0) (hXdeg 1))
  have hCmul : ∀ c : ℝ, ∀ q : MvPolynomial (Fin 2) ℝ, q.totalDegree ≤ 2 →
      (MvPolynomial.C c * q).totalDegree ≤ 2 := fun c q hq ↦
    (MvPolynomial.totalDegree_mul _ _).trans
      (by rw [MvPolynomial.totalDegree_C, zero_add]; exact hq)
  have hPL0 : P_L0 ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 2 :=
    (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr <| (MvPolynomial.totalDegree_add _ _).trans
      (max_le ((hXdeg 0).trans (by norm_num)) (hCmul y _ hX01))
  have hPR0 : P_R0 ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 2 :=
    (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr <| (MvPolynomial.totalDegree_add _ _).trans
      (max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le ((hXdeg 0).trans (by norm_num))
        (hCmul (2 * y) _ ((hXdeg 1).trans (by norm_num))))) (hCmul (-y) _ hX01))
  have hP1 : P1 ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 2 :=
    (MvPolynomial.mem_restrictTotalDegree _ _ _).mpr ((hXdeg 1).trans (by norm_num))
  fin_cases κ
  · refine ⟨fun X ↦ shearLeftMap y X i, (Module.mem_polyFunSubmodule_iff_of_linearEquiv
        (LinearEquiv.refl ℝ (Fin 2 → ℝ))).mpr ?_, fun X hX ↦ ?_⟩
    · fin_cases i <;> [exact ⟨P_L0, hPL0, fun X ↦ by simp [P_L0, shearLeftMap]; ring⟩;
        exact ⟨P1, hP1, fun X ↦ by simp [P1, shearLeftMap]⟩]
    · simp [restrictToDomainMap_apply, shearMeshMap,
        show X.1 0 ≤ 1 by simpa [advectCell_zero] using hX.2 0]
  · refine ⟨fun X ↦ shearRightMap y X i, (Module.mem_polyFunSubmodule_iff_of_linearEquiv
        (LinearEquiv.refl ℝ (Fin 2 → ℝ))).mpr ?_, fun X hX ↦ ?_⟩
    · fin_cases i <;> [exact ⟨P_R0, hPR0, fun X ↦ by simp [P_R0, shearRightMap]; ring⟩;
        exact ⟨P1, hP1, fun X ↦ by simp [P1, shearRightMap]⟩]
    · rcases lt_or_eq_of_le (show 1 ≤ X.1 0 by simpa [advectCell_one] using hX.1 0) with hlt | heq
      · simp [restrictToDomainMap_apply, shearMeshMap, not_le.mpr hlt]
      · simp [restrictToDomainMap_apply, shearMeshMap, le_of_eq heq.symm,
          congrFun (hglue X.1 heq.symm) i]

private theorem defGrad_shearLeftMap (y : ℝ) (X : Fin 2 → ℝ) :
    defGrad (shearLeftMap y) X = !![1 + y * X 1, y * X 0; 0, 1] := by
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) 1
  have h0 : HasFDerivAt (fun Y ↦ shearLeftMap y Y 0) ((1 + y * X 1) • p0 + (y * X 0) • p1) X :=
    (p0.hasFDerivAt.mul ((hasFDerivAt_const 1 X).add (p1.hasFDerivAt.const_mul y))).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [p0, p1]; ring)
  have h1 : HasFDerivAt (fun Y ↦ shearLeftMap y Y 1) p1 X := p1.hasFDerivAt
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [defGrad_apply, h0.fderiv, show (fun Y ↦ shearLeftMap y Y 1) = _ from rfl, h1.fderiv,
      p0, p1]

private theorem defGrad_shearRightMap (y : ℝ) (X : Fin 2 → ℝ) :
    defGrad (shearRightMap y) X = !![1 - y * X 1, y * (2 - X 0); 0, 1] := by
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) 1
  have h0 : HasFDerivAt (fun Y ↦ shearRightMap y Y 0)
      ((1 - y * X 1) • p0 + (y * (2 - X 0)) • p1) X :=
    (p0.hasFDerivAt.add
      ((((hasFDerivAt_const 2 X).sub p0.hasFDerivAt).const_mul y).mul p1.hasFDerivAt)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [p0, p1]; ring)
  have h1 : HasFDerivAt (fun Y ↦ shearRightMap y Y 1) p1 X := p1.hasFDerivAt
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [defGrad_apply, h0.fderiv, show (fun Y ↦ shearRightMap y Y 1) = _ from rfl, h1.fderiv,
      p0, p1]

theorem jacobianDet_shearLeftMap (y : ℝ) (X : Fin 2 → ℝ) :
    jacobianDet (shearLeftMap y) X = 1 + y * X 1 := by
  rw [jacobianDet_apply, defGrad_shearLeftMap, Matrix.det_fin_two_of]; ring

theorem jacobianDet_shearRightMap (y : ℝ) (X : Fin 2 → ℝ) :
    jacobianDet (shearRightMap y) X = 1 - y * X 1 := by
  rw [jacobianDet_apply, defGrad_shearRightMap, Matrix.det_fin_two_of]; ring

private theorem transformedFlux_advectFlux_shearLeft {s y : ℝ} {X : Fin 2 → ℝ}
    (hy : y ∈ Set.Ioo (-1 : ℝ) 1) (hX1 : X 1 ∈ Set.Icc (0 : ℝ) 1) (W : Fin 1 → ℝ) :
    transformedFlux (advectFlux s) W (defGrad (shearLeftMap y) X) =
      !![(s - y * X 0) * W 0, (1 + y * X 1) * W 0] := by
  have hdet : (defGrad (shearLeftMap y) X).det ≠ 0 := by
    rw [← jacobianDet_apply, jacobianDet_shearLeftMap]; nlinarith [hy.1, hy.2, hX1.1, hX1.2]
  rw [transformedFlux_eq_mul_adjugate_transpose _ _ hdet, defGrad_shearLeftMap, advectFlux_apply]
  ext i j; fin_cases i; fin_cases j <;> simp [Matrix.mul_apply, Matrix.adjugate_fin_two_of] <;> ring

private theorem transformedFlux_advectFlux_shearRight {s y : ℝ} {X : Fin 2 → ℝ}
    (hy : y ∈ Set.Ioo (-1 : ℝ) 1) (hX1 : X 1 ∈ Set.Icc (0 : ℝ) 1) (W : Fin 1 → ℝ) :
    transformedFlux (advectFlux s) W (defGrad (shearRightMap y) X) =
      !![(s - y * (2 - X 0)) * W 0, (1 - y * X 1) * W 0] := by
  have hdet : (defGrad (shearRightMap y) X).det ≠ 0 := by
    rw [← jacobianDet_apply, jacobianDet_shearRightMap]; nlinarith [hy.1, hy.2, hX1.1, hX1.2]
  rw [transformedFlux_eq_mul_adjugate_transpose _ _ hdet, defGrad_shearRightMap, advectFlux_apply]
  ext i j; fin_cases i; fin_cases j <;> simp [Matrix.mul_apply, Matrix.adjugate_fin_two_of] <;> ring

/-- Unified upwind reference numerical flux built from `refLaxFriedrichsFlux`. -/
noncomputable def advectUpwindRefFlux (s : ℝ)
    (uPlus uMinus : Fin 1 → ℝ) (N : Fin 2 → ℝ) (Θ : Matrix (Fin 2) (Fin 2) ℝ) : Fin 1 → ℝ :=
  refLaxFriedrichsFlux (advectFlux s)
    |((transformedFlux (advectFlux s) ![1] Θ).mulVec N) 0| uPlus uMinus N Θ

theorem isConsistentRefNumFlux_advectUpwindRefFlux (s : ℝ) :
    IsConsistentRefNumFlux (advectFlux s) (advectUpwindRefFlux s) := by
  rw [isConsistentRefNumFlux_iff]; intro W N Θ
  exact (isConsistentRefNumFlux_iff _ _).mp
    (isConsistentRefNumFlux_refLaxFriedrichsFlux (advectFlux s) _) W N Θ

theorem isConservativeRefNumFlux_advectUpwindRefFlux (s : ℝ) :
    IsConservativeRefNumFlux (advectUpwindRefFlux s) := by
  rw [isConservativeRefNumFlux_iff]; intro uPlus uMinus N Θ
  have hneg : |((transformedFlux (advectFlux s) ![1] Θ).mulVec (-N)) 0| =
      |((transformedFlux (advectFlux s) ![1] Θ).mulVec N) 0| := by
    rw [Matrix.mulVec_neg, Pi.neg_apply, abs_neg]
  simpa [advectUpwindRefFlux, hneg] using (isConservativeRefNumFlux_iff _).mp
    (isConservativeRefNumFlux_refLaxFriedrichsFlux (advectFlux s)
      |((transformedFlux (advectFlux s) ![1] Θ).mulVec N) 0|) uPlus uMinus N Θ

private theorem mat12_mulVec_apply (a b : ℝ) (N : Fin 2 → ℝ) :
    ((!![a, b] : Matrix (Fin 1) (Fin 2) ℝ).mulVec N) 0 = a * N 0 + b * N 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Face-normal flux continuity across the shared interface `X₀ = 1`. -/
theorem advectUpwindRefFlux_interface_congr {s y : ℝ} (hy : y ∈ Set.Ioo (-1 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (uPlus uMinus : Fin 1 → ℝ) (n₀ : ℝ) :
    advectUpwindRefFlux s uPlus uMinus ![n₀, 0] (defGrad (shearLeftMap y) ![1, t]) =
      advectUpwindRefFlux s uPlus uMinus ![n₀, 0] (defGrad (shearRightMap y) ![1, t]) := by
  have hL : ∀ W : Fin 1 → ℝ,
      (transformedFlux (advectFlux s) W (defGrad (shearLeftMap y) ![1, t])).mulVec ![n₀, 0] =
      (transformedFlux (advectFlux s) W (defGrad (shearRightMap y) ![1, t])).mulVec ![n₀, 0] := by
    intro W; ext i; fin_cases i
    change ((transformedFlux _ _ _).mulVec _) 0 = ((transformedFlux _ _ _).mulVec _) 0
    rw [transformedFlux_advectFlux_shearLeft hy ht, transformedFlux_advectFlux_shearRight hy ht,
      mat12_mulVec_apply, mat12_mulVec_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  simp only [advectUpwindRefFlux, refLaxFriedrichsFlux_apply, Matrix.add_mulVec, hL]

private theorem advectUpwindRefFlux_eq_singleton (s : ℝ) (uPlus uMinus : Fin 1 → ℝ)
    (N : Fin 2 → ℝ) (Θ : Matrix (Fin 2) (Fin 2) ℝ) :
    advectUpwindRefFlux s uPlus uMinus N Θ =
      ![(1 / 2 : ℝ) * (((transformedFlux (advectFlux s) uPlus Θ).mulVec N) 0 +
          ((transformedFlux (advectFlux s) uMinus Θ).mulVec N) 0) +
        (|((transformedFlux (advectFlux s) ![1] Θ).mulVec N) 0| / 2 : ℝ) *
          (uPlus 0 - uMinus 0)] := by
  ext i; fin_cases i; change advectUpwindRefFlux s uPlus uMinus N Θ 0 = _
  simp [advectUpwindRefFlux, refLaxFriedrichsFlux_apply, Matrix.add_mulVec]; ring

private theorem snd_mem_Icc (a b : ℝ) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    (![a, b] : Fin 2 → ℝ) 1 ∈ Set.Icc (0 : ℝ) 1 := hb

private theorem advectUpwindRefFlux_shearLeft_faces {s y : ℝ} (hs : s = 1 / 2)
    (hy : y ∈ Set.Ioo (-1 : ℝ) 1) (uL uR : Fin 1 → ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    advectUpwindRefFlux s uL (fun _ ↦ 1) (-Pi.single 0 1) (defGrad (shearLeftMap y) ![0, t]) =
        ![-s] ∧
      advectUpwindRefFlux s uL (fun _ ↦ 1) (-Pi.single 1 1) (defGrad (shearLeftMap y) ![t, 0]) =
        ![-1] ∧
      advectUpwindRefFlux s uL uL (Pi.single 1 1) (defGrad (shearLeftMap y) ![t, 1]) =
        ![(1 + y) * uL 0] ∧
      advectUpwindRefFlux s uL uR (Pi.single 0 1) (defGrad (shearLeftMap y) ![1, t]) =
        ![if y ≤ s then (s - y) * uL 0 else (s - y) * uR 0] := by
  have hs0 : 0 ≤ s := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [advectUpwindRefFlux_eq_singleton]
    simp_rw [transformedFlux_advectFlux_shearLeft hy (snd_mem_Icc 0 t ht)]
    simp [mat12_mulVec_apply, abs_neg, abs_of_nonneg hs0]; ring
  · rw [advectUpwindRefFlux_eq_singleton]
    simp_rw [transformedFlux_advectFlux_shearLeft hy (snd_mem_Icc t 0 (by norm_num))]
    simp [mat12_mulVec_apply]; ring
  · rw [advectUpwindRefFlux_eq_singleton]
    simp_rw [transformedFlux_advectFlux_shearLeft hy (snd_mem_Icc t 1 (by norm_num))]
    simp [mat12_mulVec_apply]; ring
  · rw [advectUpwindRefFlux_eq_singleton]
    simp_rw [transformedFlux_advectFlux_shearLeft hy (snd_mem_Icc 1 t ht)]
    simp only [mat12_mulVec_apply, Pi.single_apply, Matrix.cons_val_zero]; norm_num
    split_ifs with hle <;> [rw [abs_of_nonneg (sub_nonneg.mpr hle)];
      rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hle))]] <;> ring_nf

private theorem advectUpwindRefFlux_shearRight_faces {s y : ℝ}
    (hy : y ∈ Set.Ioo (-1 : ℝ) 1) (uL uR : Fin 1 → ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    advectUpwindRefFlux s uR uL (-Pi.single 0 1) (defGrad (shearRightMap y) ![1, t]) =
        ![if y ≤ s then -(s - y) * uL 0 else -(s - y) * uR 0] ∧
      advectUpwindRefFlux s uR uR (Pi.single 0 1) (defGrad (shearRightMap y) ![2, t]) =
        ![s * uR 0] ∧
      advectUpwindRefFlux s uR 0 (-Pi.single 1 1) (defGrad (shearRightMap y) ![1 + t, 0]) = ![0] ∧
      advectUpwindRefFlux s uR uR (Pi.single 1 1) (defGrad (shearRightMap y) ![1 + t, 1]) =
        ![(1 - y) * uR 0] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [advectUpwindRefFlux_eq_singleton]
    simp_rw [transformedFlux_advectFlux_shearRight hy (snd_mem_Icc 1 t ht)]
    simp only [mat12_mulVec_apply, Pi.neg_apply, Pi.single_apply, Matrix.cons_val_zero]; norm_num
    split_ifs with hle <;> [rw [abs_of_nonpos (by linarith)]; rw [abs_of_nonneg (by linarith)]] <;>
      ring_nf
  · rw [advectUpwindRefFlux_eq_singleton]
    simp_rw [transformedFlux_advectFlux_shearRight hy (snd_mem_Icc 2 t ht)]
    simp [mat12_mulVec_apply]; ring
  · rw [advectUpwindRefFlux_eq_singleton]
    simp_rw [transformedFlux_advectFlux_shearRight hy (snd_mem_Icc (1 + t) 0 (by norm_num))]
    simp [mat12_mulVec_apply]
  · rw [advectUpwindRefFlux_eq_singleton]
    simp_rw [transformedFlux_advectFlux_shearRight hy (snd_mem_Icc (1 + t) 1 (by norm_num))]
    simp [mat12_mulVec_apply]; ring

/-- Elementwise trial polynomial tuple for `p = 0` on `Fin 2`. -/
def advectElemTrialPoly (u : EuclideanSpace ℝ (Fin 2)) : Fin 2 → (Fin 2 → ℝ) → (Fin 1 → ℝ)
  | 0, _ => fun _ ↦ u 0 | 1, _ => fun _ ↦ u 1

/-- Elementwise exterior trace on the four box faces of cell `κ ∈ Fin 2`. -/
def advectElemUMinus (u : EuclideanSpace ℝ (Fin 2)) :
    Fin 2 → BoxFace 1 → (Fin 2 → ℝ) → (Fin 1 → ℝ)
  | 0, (0, false), _ => fun _ ↦ 1 | 0, (0, true), _ => fun _ ↦ u 1
  | 0, (1, false), _ => fun _ ↦ 1 | 0, (1, true), _ => fun _ ↦ u 0
  | 1, (0, false), _ => fun _ ↦ u 0 | 1, (0, true), _ => fun _ ↦ u 1
  | 1, (1, false), _ => fun _ ↦ 0 | 1, (1, true), _ => fun _ ↦ u 1

/-- Face surface-measure family on the 2-cell reference mesh `advectCell`. -/
noncomputable def advectFaceMeasure : Fin 2 → BoxFace 1 → Measure (Fin 2 → ℝ)
  | 0 => boxFaceMeasure ![0, 0] ![1, 1] | 1 => boxFaceMeasure ![1, 0] ![2, 1]

/-- Exterior face-trace operator coupling the 2 cells and inflow/initial/outflow boundaries. -/
def advectUMinusOp (UPlus : Fin 2 → (Fin 2 → ℝ) → (Fin 1 → ℝ)) :
    Fin 2 → BoxFace 1 → (Fin 2 → ℝ) → (Fin 1 → ℝ)
  | 0, (0, false), _ => fun _ ↦ 1 | 0, (0, true), X => UPlus 1 X
  | 0, (1, false), _ => fun _ ↦ 1 | 0, (1, true), X => UPlus 0 X
  | 1, (0, false), X => UPlus 0 X | 1, (0, true), X => UPlus 1 X
  | 1, (1, false), _ => fun _ ↦ 0 | 1, (1, true), X => UPlus 1 X

/-- Cellwise `p = 0` DG trial/test basis traces on `advectCell`. -/
def advectCellTrialBasis : Fin 2 → Fin 2 → (Fin 2 → ℝ) → (Fin 1 → ℝ)
  | 0, 0 => fun _ _ ↦ 1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => fun _ _ ↦ 1

/-- Cellwise `p' = 1` enriched DG test basis traces on `advectCell`. -/
def advectCellEnrichBasis : Fin 4 → Fin 2 → (Fin 2 → ℝ) → (Fin 1 → ℝ)
  | 0, κ => advectCellTrialBasis 0 κ | 1, κ => advectCellTrialBasis 1 κ
  | 2, 0 => fun X _ ↦ X 1 | 2, 1 => 0 | 3, 0 => 0 | 3, 1 => fun X _ ↦ X 1

theorem advectCellTrialBasis_mem_span_enrich (a : Fin 2) :
    advectCellTrialBasis a ∈ Submodule.span ℝ (Set.range advectCellEnrichBasis) := by
  fin_cases a <;> [exact Submodule.subset_span ⟨0, by ext κ X i; fin_cases κ <;> rfl⟩;
    exact Submodule.subset_span ⟨1, by ext κ X i; fin_cases κ <;> rfl⟩]

/-- Cellwise bilinear domain-mapping basis traces generating `advectElemMap y`. -/
def advectCellMeshBasis : Fin 2 → Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ)
  | 0, _, X => ![X 0, X 1] | 1, 0, X => ![X 0 * X 1, 0] | 1, 1, X => ![(2 - X 0) * X 1, 0]

/-- Affine mesh-DoF parametrization `y ↦ ![1, y 0]` for `shearMeshMap`. -/
noncomputable def advectMeshParam (v : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, v 0]

/-- Standard `p = 0` DG trial basis functions in `dgFnSpace 2 1 0 advectCell`. -/
noncomputable def advectTrialBasis (a : Fin 2) (X : Fin 2 → ℝ) : Fin 1 → ℝ :=
  if a = 0 then (if X 0 ≤ 1 then ![1] else 0) else (if 1 < X 0 then ![1] else 0)

/-- Enriched `p' = 1` DG test basis functions in `dgFnSpace 2 1 1 advectCell`. -/
noncomputable def advectEnrichBasis (b : Fin 4) (X : Fin 2 → ℝ) : Fin 1 → ℝ :=
  match b with
  | 0 => advectTrialBasis 0 X | 1 => advectTrialBasis 1 X
  | 2 => if X 0 ≤ 1 then ![X 1] else 0 | 3 => if 1 < X 0 then ![X 1] else 0

theorem advectTrialBasis_mem_span_enrich (a : Fin 2) :
    advectTrialBasis a ∈ Submodule.span ℝ (Set.range advectEnrichBasis) := by
  fin_cases a <;> [exact Submodule.subset_span ⟨0, rfl⟩; exact Submodule.subset_span ⟨1, rfl⟩]

private theorem advect_ae_le_one_left :
    ∀ᵐ X : Fin 2 → ℝ ∂(MeasureTheory.volume.restrict (advectCell 0)), X 0 ≤ 1 :=
  (ae_restrict_mem isClosed_Icc.measurableSet).mono fun X hX ↦ by
    simpa [advectCell_zero] using hX.2 0

private theorem advect_ae_gt_one_right :
    ∀ᵐ X : Fin 2 → ℝ ∂(MeasureTheory.volume.restrict (advectCell 1)), 1 < X 0 := by
  rw [advectCell_one, volume_pi, ← Measure.restrict_congr_set Measure.univ_pi_Ioo_ae_eq_Icc]
  exact (ae_restrict_mem (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo).measurableSet).mono
    fun X hX ↦ (hX 0 trivial).1

private theorem x1_mem_polyFunSubmodule_one :
    (fun X : Fin 2 → ℝ ↦ X 1) ∈ Module.polyFunSubmodule (Fin 2 → ℝ) 1 :=
  (Module.mem_polyFunSubmodule_iff_of_linearEquiv (LinearEquiv.refl ℝ (Fin 2 → ℝ))).mpr
    ⟨MvPolynomial.X 1, (MvPolynomial.mem_restrictTotalDegree (Fin 2) 1 _).mpr
      (MvPolynomial.totalDegree_X 1).le, fun _ ↦ by simp⟩

theorem advectEnrichBasis_mem_dgFnSpace (b : Fin 4) :
    advectEnrichBasis b ∈ dgFnSpace 2 1 1 advectCell := by
  refine mem_dgFnSpace_of_mem_brokenPolySubmodule advectCell_measurable advectCell_compact
    fun i ↦ FiniteElement.mem_brokenPolySubmodule_iff.mpr fun κ ↦ ?_
  have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
  have h1 := FiniteElement.const_mem_polyFunSubmodule (E := Fin 2 → ℝ) 1 1
  have h0 : (fun _ : Fin 2 → ℝ ↦ (0 : ℝ)) ∈ Module.polyFunSubmodule (Fin 2 → ℝ) 1 :=
    Submodule.zero_mem _
  let hL := advect_ae_le_one_left; let hR := advect_ae_gt_one_right
  let hx1 := x1_mem_polyFunSubmodule_one; fin_cases b <;> fin_cases κ
  · exact ⟨_, h1, hL.mono fun _ h ↦ by simp [advectEnrichBasis, advectTrialBasis, h]⟩
  · exact ⟨_, h0, hR.mono fun _ h ↦ by simp [advectEnrichBasis, advectTrialBasis, not_le.mpr h]⟩
  · exact ⟨_, h0, hL.mono fun _ h ↦ by simp [advectEnrichBasis, advectTrialBasis, not_lt.mpr h]⟩
  · exact ⟨_, h1, hR.mono fun _ h ↦ by simp [advectEnrichBasis, advectTrialBasis, h]⟩
  · exact ⟨_, hx1, hL.mono fun _ h ↦ by simp [advectEnrichBasis, h]⟩
  · exact ⟨_, h0, hR.mono fun _ h ↦ by simp [advectEnrichBasis, not_le.mpr h]⟩
  · exact ⟨_, h0, hL.mono fun _ h ↦ by simp [advectEnrichBasis, not_lt.mpr h]⟩
  · exact ⟨_, hx1, hR.mono fun _ h ↦ by simp [advectEnrichBasis, h]⟩

theorem advectTrialBasis_mem_dgFnSpace (a : Fin 2) :
    advectTrialBasis a ∈ dgFnSpace 2 1 0 advectCell := by
  refine mem_dgFnSpace_of_mem_brokenPolySubmodule advectCell_measurable advectCell_compact
    fun i ↦ FiniteElement.mem_brokenPolySubmodule_iff.mpr fun κ ↦ ?_
  have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
  have h1 := FiniteElement.const_mem_polyFunSubmodule (E := Fin 2 → ℝ) 0 1
  have h0 : (fun _ : Fin 2 → ℝ ↦ (0 : ℝ)) ∈ Module.polyFunSubmodule (Fin 2 → ℝ) 0 :=
    Submodule.zero_mem _
  fin_cases a <;> fin_cases κ
  · exact ⟨_, h1, advect_ae_le_one_left.mono fun _ h ↦ by simp [advectTrialBasis, h]⟩
  · exact ⟨_, h0, advect_ae_gt_one_right.mono fun _ h ↦ by simp [advectTrialBasis, not_le.mpr h]⟩
  · exact ⟨_, h0, advect_ae_le_one_left.mono fun _ h ↦ by simp [advectTrialBasis, not_lt.mpr h]⟩
  · exact ⟨_, h1, advect_ae_gt_one_right.mono fun _ h ↦ by simp [advectTrialBasis, h]⟩

/-- Standard `p = 0` DG residual `r(u, y) ∈ ℝ²` specialized from `algDGResidual`. -/
noncomputable def advectDGResidual (u : EuclideanSpace ℝ (Fin 2)) (y : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  algDGResidual (advectFlux (1 / 2)) 0 (fun _ _ ↦ advectUpwindRefFlux (1 / 2)) advectCell
    advectFaceMeasure (fun _ ↦ boxFaceNormal) advectCellTrialBasis advectUMinusOp
    advectCellMeshBasis u (advectMeshParam (WithLp.toLp 2 ![y]))

/-- Enriched `p' = 1` DG residual `R(u, y) ∈ ℝ⁴` specialized from `algEnrichedDGResidual`. -/
noncomputable def advectEnrichedDGResidual (u : EuclideanSpace ℝ (Fin 2)) (y : ℝ) :
    EuclideanSpace ℝ (Fin 4) :=
  algEnrichedDGResidual (advectFlux (1 / 2)) 0 (fun _ _ ↦ advectUpwindRefFlux (1 / 2)) advectCell
    advectFaceMeasure (fun _ ↦ boxFaceNormal) advectCellTrialBasis advectUMinusOp
    advectCellMeshBasis advectCellEnrichBasis u (advectMeshParam (WithLp.toLp 2 ![y]))

private theorem intervalIntegral_affine (c₀ c₁ a b : ℝ) :
    (∫ t in c₀..c₁, a + b * t) = a * (c₁ - c₀) + b * ((c₁ ^ 2 - c₀ ^ 2) / 2) := by
  have hid : IntervalIntegrable (fun t : ℝ ↦ b * t) volume c₀ c₁ :=
    (continuous_const.mul continuous_id).intervalIntegrable c₀ c₁
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable c₀ c₁) hid,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
    smul_eq_mul]; ring

private theorem setIntegral_Icc_fin_one_affine (c₀ c₁ a b : ℝ) (h : c₀ ≤ c₁) :
    (∫ x : Fin 1 → ℝ in Set.Icc (fun _ ↦ c₀) (fun _ ↦ c₁), a + b * x 0) =
      a * (c₁ - c₀) + b * ((c₁ ^ 2 - c₀ ^ 2) / 2) := by
  have hpre : ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm ⁻¹'
      Set.Icc (fun _ : Fin 1 ↦ c₀) (fun _ ↦ c₁)) = Set.Icc c₀ c₁ := by
    ext t; simp [MeasurableEquiv.funUnique, Pi.le_def]
  have hmp := (((volume_preserving_funUnique (Fin 1) ℝ).symm _).setIntegral_preimage_emb
    (MeasurableEquiv.measurableEmbedding _) (fun x : Fin 1 → ℝ ↦ a + b * x 0)
    (Set.Icc (fun _ : Fin 1 ↦ c₀) (fun _ ↦ c₁))).symm
  rw [hpre] at hmp; refine hmp.trans ?_
  rw [show (∫ t in Set.Icc c₀ c₁, a + b * ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm t) 0) =
    ∫ t in c₀..c₁, a + b * t by
    rw [intervalIntegral.integral_of_le h, setIntegral_congr_set Ioc_ae_eq_Icc]; rfl,
    intervalIntegral_affine]

private theorem setIntegral_box_finTwo_affine (a₀ b₀ a₁ b₁ c d : ℝ) (h0 : a₀ ≤ b₀) (h1 : a₁ ≤ b₁) :
    (∫ X : Fin 2 → ℝ in Set.Icc ![a₀, a₁] ![b₀, b₁], c + d * X 1) =
      (b₀ - a₀) * (c * (b₁ - a₁) + d * ((b₁ ^ 2 - a₁ ^ 2) / 2)) := by
  have hpre : (MeasurableEquiv.finTwoArrow.symm ⁻¹' Set.Icc ![a₀, a₁] ![b₀, b₁]) =
      Set.Icc a₀ b₀ ×ˢ Set.Icc a₁ b₁ := by
    ext ⟨x₀, x₁⟩; simp [MeasurableEquiv.finTwoArrow, Pi.le_def, Fin.forall_fin_two]
  have hmp := (((volume_preserving_finTwoArrow ℝ).symm _).setIntegral_preimage_emb
    (MeasurableEquiv.measurableEmbedding _) (fun X : Fin 2 → ℝ ↦ c + d * X 1)
    (Set.Icc ![a₀, a₁] ![b₀, b₁])).symm
  rw [hpre] at hmp; refine hmp.trans ?_
  change (∫ p : ℝ × ℝ in Set.Icc a₀ b₀ ×ˢ Set.Icc a₁ b₁, c + d * p.2) = _
  have hint : IntegrableOn (fun p : ℝ × ℝ ↦ c + d * p.2) (Set.Icc a₀ b₀ ×ˢ Set.Icc a₁ b₁)
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact ((continuous_const.add (continuous_const.mul
      continuous_snd)).continuousOn).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hint]
  refine (setIntegral_congr_fun isClosed_Icc.measurableSet fun _ _ ↦ by
    rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le h1,
      intervalIntegral_affine]).trans ?_
  rw [setIntegral_const, Real.volume_real_Icc_of_le h0, smul_eq_mul]

private theorem continuousOn_advectFace {y : ℝ} (hy : y ∈ Set.Ioo (-1 : ℝ) 1)
    (isLeft : Bool) (uPlus : Fin 1 → ℝ) (uMinus : BoxFace 1 → (Fin 2 → ℝ) → (Fin 1 → ℝ))
    (ψ : (Fin 2 → ℝ) → (Fin 1 → ℝ)) (hψ : Continuous ψ)
    (hUM : ∀ f : BoxFace 1, Continuous (uMinus f)) (f : BoxFace 1) :
    ContinuousOn (fun X ↦ dotProduct (ψ X)
      (advectUpwindRefFlux (1 / 2) uPlus (uMinus f X) (boxFaceNormal f X)
        (defGrad (if isLeft then shearLeftMap y else shearRightMap y) X)))
      (if isLeft then Set.Icc ![0, 0] ![1, 1] else Set.Icc ![1, 0] ![2, 1]) := by
  have hnorm : ∀ X, boxFaceNormal f X = boxFaceNormal f 0 := by
    rcases f with ⟨i, b⟩; cases b <;> intro X <;> simp
  let N := boxFaceNormal f 0; let sgn : ℝ := if isLeft then 1 else -1
  let coord : (Fin 2 → ℝ) → ℝ := fun X ↦ if isLeft then X 0 else 2 - X 0
  have hcoord : Continuous coord := by
    cases isLeft <;> [exact continuous_const.sub (continuous_apply 0); exact continuous_apply 0]
  let fluxFn : (Fin 2 → ℝ) → (Fin 1 → ℝ) → Fin 1 → ℝ := fun X W ↦
    (!![(1 / 2 - y * coord X) * W 0, (1 + sgn * y * X 1) * W 0] : Matrix (Fin 1) (Fin 2) ℝ).mulVec N
  have hflux_cont : ∀ {g : (Fin 2 → ℝ) → Fin 1 → ℝ}, Continuous g →
      Continuous (fun X ↦ fluxFn X (g X)) := by
    intro g hg; rw [continuous_pi_iff]; intro i; fin_cases i
    simp only [fluxFn, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact (((continuous_const.sub (continuous_const.mul hcoord)).mul
      (Continuous.comp (continuous_apply 0) hg)).mul continuous_const).add
      ((((continuous_const.add (continuous_const.mul (continuous_apply 1))).mul
        (Continuous.comp (continuous_apply 0) hg))).mul continuous_const)
  have hc0 : Continuous (fun _ : Fin 2 → ℝ ↦ (1 / 2 : ℝ)) := continuous_const
  have hcPlus : Continuous (fun _ : Fin 2 → ℝ ↦ uPlus) := continuous_const
  have hc2 : Continuous (fun X : Fin 2 → ℝ ↦ |(fluxFn X ![1]) 0| / 2) :=
    (Continuous.comp (continuous_apply 0) (hflux_cont continuous_const)).abs.div_const 2
  refine (hψ.dotProduct ((hc0.smul ((hflux_cont hcPlus).add (hflux_cont (hUM f)))).add
      (hc2.smul (hcPlus.sub (hUM f))))).continuousOn.congr fun X hX ↦ ?_
  have hX1 : X 1 ∈ Set.Icc (0 : ℝ) 1 := by
    cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hX <;>
      exact ⟨by simpa using hX.1 1, by simpa using hX.2 1⟩
  have hfn : ∀ W, (transformedFlux (advectFlux (1 / 2)) W
      (defGrad (if isLeft then shearLeftMap y else shearRightMap y) X)).mulVec
      (boxFaceNormal f X) = fluxFn X W := fun W ↦ by
    cases isLeft <;> [simpa [fluxFn, sgn, coord, hnorm X, sub_eq_add_neg] using
        congrArg (·.mulVec N) (transformedFlux_advectFlux_shearRight hy hX1 W);
      simpa [fluxFn, sgn, coord, hnorm X] using
        congrArg (·.mulVec N) (transformedFlux_advectFlux_shearLeft hy hX1 W)]
  simp only [advectUpwindRefFlux, refLaxFriedrichsFlux_apply, Matrix.add_mulVec, hfn]; rfl

private theorem vecGrad_affine_time (a b : ℝ) (X : Fin 2 → ℝ) :
    vecGrad (fun Y : Fin 2 → ℝ ↦ fun _ : Fin 1 ↦ a + b * Y 1) X = !![0, b] := by
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) 1
  have hd : HasFDerivAt (fun Y : Fin 2 → ℝ ↦ a + b * Y 1) (b • p1) X :=
    ((hasFDerivAt_const a X).add (p1.hasFDerivAt.const_mul b)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [p1])
  ext i j; fin_cases i; fin_cases j <;> simp [vecGrad_apply, hd.fderiv, p1]

private theorem setIntegral_face01_affine (a b val : ℝ) {g : (Fin 1 → ℝ) → ℝ}
    (hg : Set.EqOn g (fun x ↦ (a + b * x 0) * val) (Set.Icc (fun _ ↦ 0) (fun _ ↦ 1))) :
    (∫ x : Fin 1 → ℝ in Set.Icc (fun _ ↦ 0) (fun _ ↦ 1), g x) = (a + b / 2) * val := by
  rw [setIntegral_congr_fun isClosed_Icc.measurableSet hg, MeasureTheory.integral_mul_const,
    setIntegral_Icc_fin_one_affine 0 1 a b (by norm_num)]; ring

private theorem setIntegral_face_const (c₀ c₁ val : ℝ) (hc : c₀ ≤ c₁) {g : (Fin 1 → ℝ) → ℝ}
    (hg : Set.EqOn g (fun _ ↦ val) (Set.Icc (fun _ ↦ c₀) (fun _ ↦ c₁))) :
    (∫ x : Fin 1 → ℝ in Set.Icc (fun _ ↦ c₀) (fun _ ↦ c₁), g x) = (c₁ - c₀) * val := by
  rw [setIntegral_congr_fun isClosed_Icc.measurableSet hg]
  have h := setIntegral_Icc_fin_one_affine c₀ c₁ val 0 hc
  simp only [zero_mul, add_zero] at h; exact h.trans (mul_comm _ _)

private theorem Icc_comp_succAbove_zero (a₀ a₁ b₀ b₁ : ℝ) :
    Set.Icc ((![a₀, a₁] : Fin (1 + 1) → ℝ) ∘ (0 : Fin (1 + 1)).succAbove)
      ((![b₀, b₁] : Fin (1 + 1) → ℝ) ∘ (0 : Fin (1 + 1)).succAbove) =
      Set.Icc (fun _ : Fin 1 ↦ a₁) (fun _ : Fin 1 ↦ b₁) := by
  ext x; constructor <;> rintro ⟨h1, h2⟩ <;>
    exact ⟨fun j ↦ by fin_cases j; exact h1 0, fun j ↦ by fin_cases j; exact h2 0⟩

private theorem Icc_comp_succAbove_one (a₀ a₁ b₀ b₁ : ℝ) :
    Set.Icc ((![a₀, a₁] : Fin (1 + 1) → ℝ) ∘ (1 : Fin (1 + 1)).succAbove)
      ((![b₀, b₁] : Fin (1 + 1) → ℝ) ∘ (1 : Fin (1 + 1)).succAbove) =
      Set.Icc (fun _ : Fin 1 ↦ a₀) (fun _ : Fin 1 ↦ b₀) := by
  ext x; constructor <;> rintro ⟨h1, h2⟩ <;>
    exact ⟨fun j ↦ by fin_cases j; exact h1 0, fun j ↦ by fin_cases j; exact h2 0⟩

private theorem insertNth_zero_eq (v : ℝ) (x : Fin 1 → ℝ) :
    (0 : Fin 2).insertNth v x = ![v, x 0] := by ext i; fin_cases i <;> simp
private theorem insertNth_one_eq (v : ℝ) (x : Fin 1 → ℝ) :
    (1 : Fin 2).insertNth v x = ![x 0, v] := by ext i; fin_cases i <;> rfl
private theorem four_face_eval {A₁ B₁ C₁ D₁ V₁ V₂ R : ℝ} (A₂ B₂ C₂ D₂ : ℝ)
    (hA : A₁ = A₂) (hB : B₁ = B₂) (hC : C₁ = C₂) (hD : D₁ = D₂) (hV : V₁ = V₂)
    (hR : (A₂ + B₂) + (C₂ + D₂) - V₂ = R) : (A₁ + B₁) + (C₁ + D₁) - V₁ = R := by subst_vars; rfl

private theorem elemDGWeakResidual_advect_left {y : ℝ} (hy : y ∈ Set.Ioo (-1 : ℝ) 1)
    (u : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    elemDGWeakResidual (advectFlux (1 / 2)) 0 (fun _ ↦ advectUpwindRefFlux (1 / 2))
        (advectCell 0) (boxFaceMeasure ![0, 0] ![1, 1]) boxFaceNormal
        (advectElemTrialPoly u 0) (advectElemUMinus u 0) (advectElemMap y 0)
        (fun X _ ↦ a + b * X 1) =
      (a + b / 2) * (if y ≤ 1 / 2 then (1 / 2 - y) * u 0 - 1 / 2 else (1 / 2 - y) * u 1 - 1 / 2) +
        (a + b) * (1 + y) * u 0 - a - b * (1 + y / 2) * u 0 := by
  have hle : (![0, 0] : Fin 2 → ℝ) ≤ ![1, 1] := by intro i; fin_cases i <;> norm_num
  let ψ : (Fin 2 → ℝ) → (Fin 1 → ℝ) := fun X _ ↦ a + b * X 1
  have hψ : Continuous ψ :=
    continuous_pi fun _ ↦ continuous_const.add (continuous_const.mul (continuous_apply 1))
  have hUM : ∀ f : BoxFace 1, Continuous (advectElemUMinus u 0 f) := fun ⟨i, bl⟩ ↦ by
    cases bl <;> fin_cases i <;> exact continuous_const
  have hbdry := elemDGBoundaryIntegral_box_eq_sum hle
    (fun _ : BoxFace 1 ↦ advectUpwindRefFlux (1 / 2)) (advectElemTrialPoly u 0)
    (advectElemUMinus u 0) (advectElemMap y 0) ψ fun f ↦ by
      simpa [advectElemTrialPoly, advectElemMap_zero] using
        continuousOn_advectFace hy true (fun _ ↦ u 0) _ ψ hψ hUM f
  have hvol : elemDGVolumeIntegral (advectFlux (1 / 2)) (advectCell 0)
      (advectElemTrialPoly u 0) (advectElemMap y 0) ψ = b * (1 + y / 2) * u 0 := by
    rw [elemDGVolumeIntegral_def, advectCell_zero, advectElemMap_zero]
    have heq : Set.EqOn (fun X ↦ frobInner (transformedFlux (advectFlux (1 / 2))
        (advectElemTrialPoly u 0 X) (defGrad (shearLeftMap y) X)) (vecGrad ψ X))
        (fun X ↦ b * u 0 + (b * y * u 0) * X 1) (Set.Icc ![0, 0] ![1, 1]) := fun X hX ↦ by
      dsimp only [advectElemTrialPoly]
      rw [transformedFlux_advectFlux_shearLeft hy ⟨by simpa using hX.1 1, by simpa using hX.2 1⟩,
        vecGrad_affine_time]
      simp [frobInner_apply, Fin.sum_univ_two]; ring
    rw [setIntegral_congr_fun isClosed_Icc.measurableSet heq,
      setIntegral_box_finTwo_affine 0 1 0 1 (b * u 0) (b * y * u 0) (by norm_num) (by norm_num)]
    ring
  rw [elemDGWeakResidual_def, elemDGSourceIntegral_def]
  simp only [transformedSource_apply, Pi.zero_apply, smul_zero, dotProduct_zero, integral_zero,
    sub_zero]
  rw [hbdry, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, advectElemMap_zero]
  rw [Icc_comp_succAbove_zero, Icc_comp_succAbove_one]
  refine four_face_eval
    ((a + b / 2) * if y ≤ 1 / 2 then (1 / 2 - y) * u 0 else (1 / 2 - y) * u 1)
    ((a + b / 2) * (-1 / 2)) ((1 - 0) * ((a + b) * (1 + y) * u 0)) ((1 - 0) * (-a))
    ?_ ?_ ?_ ?_ hvol (by by_cases hle : y ≤ 1 / 2 <;> simp only [hle, ↓reduceIte] <;> ring)
  · refine setIntegral_face01_affine a b _ fun x hx ↦ ?_
    have hfl := (advectUpwindRefFlux_shearLeft_faces rfl hy (fun _ ↦ u 0) (fun _ ↦ u 1)
      ⟨by simpa using hx.1 0, by simpa using hx.2 0⟩).2.2.2
    dsimp only; rw [insertNth_zero_eq, advectElemTrialPoly, advectElemUMinus, hfl]
    simp [ψ, dotProduct]
  · refine setIntegral_face01_affine a b (-1 / 2) fun x hx ↦ ?_
    have hfl := (advectUpwindRefFlux_shearLeft_faces rfl hy (fun _ ↦ u 0) (fun _ ↦ u 1)
      ⟨by simpa using hx.1 0, by simpa using hx.2 0⟩).1
    dsimp only; rw [insertNth_zero_eq, advectElemTrialPoly, advectElemUMinus, hfl]
    simp [ψ, dotProduct]; ring
  · refine setIntegral_face_const 0 1 _ (by norm_num) fun x hx ↦ ?_
    have hfl := (advectUpwindRefFlux_shearLeft_faces rfl hy (fun _ ↦ u 0) (fun _ ↦ u 1)
      ⟨by simpa using hx.1 0, by simpa using hx.2 0⟩).2.2.1
    dsimp only; rw [insertNth_one_eq, advectElemTrialPoly, advectElemUMinus, hfl]
    simp [ψ, dotProduct]; ring
  · refine setIntegral_face_const 0 1 (-a) (by norm_num) fun x hx ↦ ?_
    have hfl := (advectUpwindRefFlux_shearLeft_faces rfl hy (fun _ ↦ u 0) (fun _ ↦ u 1)
      ⟨by simpa using hx.1 0, by simpa using hx.2 0⟩).2.1
    dsimp only; rw [insertNth_one_eq, advectElemTrialPoly, advectElemUMinus, hfl]
    simp [ψ, dotProduct]

private theorem elemDGWeakResidual_advect_right {y : ℝ} (hy : y ∈ Set.Ioo (-1 : ℝ) 1)
    (u : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    elemDGWeakResidual (advectFlux (1 / 2)) 0 (fun _ ↦ advectUpwindRefFlux (1 / 2))
        (advectCell 1) (boxFaceMeasure ![1, 0] ![2, 1]) boxFaceNormal
        (advectElemTrialPoly u 1) (advectElemUMinus u 1) (advectElemMap y 1)
        (fun X _ ↦ a + b * X 1) =
      (a + b / 2) * ((1 / 2 : ℝ) * u 1 +
          if y ≤ 1 / 2 then -(1 / 2 - y) * u 0 else -(1 / 2 - y) * u 1) +
        (a + b) * (1 - y) * u 1 - b * (1 - y / 2) * u 1 := by
  have hle : (![1, 0] : Fin 2 → ℝ) ≤ ![2, 1] := by intro i; fin_cases i <;> norm_num
  let ψ : (Fin 2 → ℝ) → (Fin 1 → ℝ) := fun X _ ↦ a + b * X 1
  have hψ : Continuous ψ :=
    continuous_pi fun _ ↦ continuous_const.add (continuous_const.mul (continuous_apply 1))
  have hUM : ∀ f : BoxFace 1, Continuous (advectElemUMinus u 1 f) := fun ⟨i, bl⟩ ↦ by
    cases bl <;> fin_cases i <;> exact continuous_const
  have hbdry := elemDGBoundaryIntegral_box_eq_sum hle
    (fun _ : BoxFace 1 ↦ advectUpwindRefFlux (1 / 2)) (advectElemTrialPoly u 1)
    (advectElemUMinus u 1) (advectElemMap y 1) ψ fun f ↦ by
      simpa [advectElemTrialPoly, advectElemMap_one] using
        continuousOn_advectFace hy false (fun _ ↦ u 1) _ ψ hψ hUM f
  have hvol : elemDGVolumeIntegral (advectFlux (1 / 2)) (advectCell 1)
      (advectElemTrialPoly u 1) (advectElemMap y 1) ψ = b * (1 - y / 2) * u 1 := by
    rw [elemDGVolumeIntegral_def, advectCell_one, advectElemMap_one]
    have heq : Set.EqOn (fun X ↦ frobInner (transformedFlux (advectFlux (1 / 2))
        (advectElemTrialPoly u 1 X) (defGrad (shearRightMap y) X)) (vecGrad ψ X))
        (fun X ↦ b * u 1 + (-(b * y * u 1)) * X 1) (Set.Icc ![1, 0] ![2, 1]) := fun X hX ↦ by
      dsimp only [advectElemTrialPoly]
      rw [transformedFlux_advectFlux_shearRight hy ⟨by simpa using hX.1 1, by simpa using hX.2 1⟩,
        vecGrad_affine_time]
      simp [frobInner_apply, Fin.sum_univ_two]; ring
    rw [setIntegral_congr_fun isClosed_Icc.measurableSet heq,
      setIntegral_box_finTwo_affine 1 2 0 1 (b * u 1) (-(b * y * u 1)) (by norm_num) (by norm_num)]
    ring
  rw [elemDGWeakResidual_def, elemDGSourceIntegral_def]
  simp only [transformedSource_apply, Pi.zero_apply, smul_zero, dotProduct_zero, integral_zero,
    sub_zero]
  rw [hbdry, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, advectElemMap_one]
  rw [Icc_comp_succAbove_zero, Icc_comp_succAbove_one]
  refine four_face_eval ((a + b / 2) * ((1 / 2 : ℝ) * u 1))
    ((a + b / 2) * if y ≤ 1 / 2 then -(1 / 2 - y) * u 0 else -(1 / 2 - y) * u 1)
    ((2 - 1) * ((a + b) * (1 - y) * u 1)) ((2 - 1) * 0) ?_ ?_ ?_ ?_ hvol
    (by by_cases hle : y ≤ 1 / 2 <;> simp only [hle, ↓reduceIte] <;> ring)
  · refine setIntegral_face01_affine a b ((1 / 2 : ℝ) * u 1) fun x hx ↦ ?_
    have hfl := (advectUpwindRefFlux_shearRight_faces (s := 1 / 2) hy (fun _ ↦ u 0)
      (fun _ ↦ u 1) ⟨by simpa using hx.1 0, by simpa using hx.2 0⟩).2.1
    dsimp only; rw [insertNth_zero_eq, advectElemTrialPoly, advectElemUMinus, hfl]
    simp [ψ, dotProduct]
  · refine setIntegral_face01_affine a b _ fun x hx ↦ ?_
    have hfl := (advectUpwindRefFlux_shearRight_faces (s := 1 / 2) hy (fun _ ↦ u 0)
      (fun _ ↦ u 1) ⟨by simpa using hx.1 0, by simpa using hx.2 0⟩).1
    dsimp only; rw [insertNth_zero_eq, advectElemTrialPoly, advectElemUMinus, hfl]
    simp [ψ, dotProduct]
  · refine setIntegral_face_const 1 2 _ (by norm_num) fun x hx ↦ ?_
    have hfl := (advectUpwindRefFlux_shearRight_faces (s := 1 / 2) (t := x 0 - 1) hy (fun _ ↦ u 0)
      (fun _ ↦ u 1) ⟨by linarith [hx.1 0], by linarith [hx.2 0]⟩).2.2.2
    rw [show ![1 + (x 0 - 1), 1] = ![x 0, 1] by ext i; fin_cases i <;> [dsimp; rfl]; ring] at hfl
    dsimp only; rw [insertNth_one_eq, advectElemTrialPoly, advectElemUMinus, hfl]
    simp [ψ, dotProduct]; ring
  · refine setIntegral_face_const 1 2 0 (by norm_num) fun x hx ↦ ?_
    have hfl := (advectUpwindRefFlux_shearRight_faces (s := 1 / 2) (t := x 0 - 1) hy (fun _ ↦ u 0)
      (fun _ ↦ u 1) ⟨by linarith [hx.1 0], by linarith [hx.2 0]⟩).2.2.1
    rw [show ![1 + (x 0 - 1), 0] = ![x 0, 0] by ext i; fin_cases i <;> [dsimp; rfl]; ring] at hfl
    dsimp only; rw [insertNth_one_eq, advectElemTrialPoly, advectElemUMinus]
    rw [show (fun _ : Fin 1 ↦ (0 : ℝ)) = (0 : Fin 1 → ℝ) from rfl, hfl]; simp [ψ, dotProduct]

private theorem reconstructCellField_advect (u : EuclideanSpace ℝ (Fin 2)) :
    reconstructCellField advectCellTrialBasis u = advectElemTrialPoly u := by
  ext κ X i; fin_cases i; fin_cases κ <;>
    simp [reconstructCellField_apply, advectCellTrialBasis, advectElemTrialPoly, Fin.sum_univ_two]
private theorem advectUMinusOp_elemTrialPoly (u : EuclideanSpace ℝ (Fin 2)) :
    advectUMinusOp (advectElemTrialPoly u) = advectElemUMinus u := by
  ext κ f X i; rcases f with ⟨j, bl⟩; fin_cases κ <;> fin_cases j <;> cases bl <;> rfl
private theorem cellMapOfDofs_advect (y : ℝ) :
    cellMapOfDofs advectCellMeshBasis (advectMeshParam (WithLp.toLp 2 ![y])) = advectElemMap y := by
  ext κ X i; fin_cases κ <;> fin_cases i <;>
    simp [cellMapOfDofs_apply, advectCellMeshBasis, advectMeshParam, advectElemMap,
      shearLeftMap, shearRightMap, Fin.sum_univ_two] <;> ring

/-- Closed-form characterization of the standard `p = 0` DG residual `advectDGResidual u y`. -/
theorem advectDGResidual_formulas {y : ℝ} (hy : y ∈ Set.Ioo (-1 : ℝ) 1)
    (u : EuclideanSpace ℝ (Fin 2)) :
    advectDGResidual u y 0 =
        (if y ≤ 1 / 2 then (3 / 2 : ℝ) * u 0 - 3 / 2
          else (1 + y) * u 0 + (1 / 2 - y) * u 1 - 3 / 2) ∧
      advectDGResidual u y 1 =
        (if y ≤ 1 / 2 then (3 / 2 - y) * u 1 - (1 / 2 - y) * u 0 else u 1) := by
  have h0 := elemDGWeakResidual_advect_left hy u 1 0
  have h1 := elemDGWeakResidual_advect_right hy u 1 0
  rw [show (fun (X : Fin 2 → ℝ) (_ : Fin 1) ↦ (1 : ℝ) + (0 : ℝ) * X 1) = fun _ _ ↦ 1 from
    by ext; simp] at h0 h1
  simp only [advectDGResidual, algDGResidual_apply, reconstructCellField_advect,
    advectUMinusOp_elemTrialPoly, cellMapOfDofs_advect, meshDGWeakResidual_def, Fin.sum_univ_two,
    advectCellTrialBasis, advectFaceMeasure, elemDGWeakResidual_zero, add_zero, zero_add]
  rw [h0, h1]; constructor <;> by_cases hle : y ≤ 1 / 2 <;> simp only [hle, ↓reduceIte] <;> ring

/-- Closed-form characterization of the enriched `p' = 1` residual components `2` and `3`. -/
theorem advectEnrichedDGResidual_formulas {y : ℝ} (hy : y ∈ Set.Ioo (-1 : ℝ) 1)
    (u : EuclideanSpace ℝ (Fin 2)) :
    advectEnrichedDGResidual u y 2 =
        (if y ≤ 1 / 2 then (1 / 4 : ℝ) * u 0 - 1 / 4
          else (y / 2) * u 0 + (1 / 4 - y / 2) * u 1 - 1 / 4) ∧
      advectEnrichedDGResidual u y 3 =
        (if y ≤ 1 / 2 then (1 / 4 - y / 2) * (u 1 - u 0) else 0) := by
  have h2 := elemDGWeakResidual_advect_left hy u 0 1
  have h3 := elemDGWeakResidual_advect_right hy u 0 1
  rw [show (fun (X : Fin 2 → ℝ) (_ : Fin 1) ↦ (0 : ℝ) + (1 : ℝ) * X 1) = fun X _ ↦ X 1 from
    by ext; simp] at h2 h3
  simp only [advectEnrichedDGResidual, algEnrichedDGResidual_apply, reconstructCellField_advect,
    advectUMinusOp_elemTrialPoly, cellMapOfDofs_advect, meshDGWeakResidual_def, Fin.sum_univ_two,
    advectCellEnrichBasis, advectFaceMeasure, elemDGWeakResidual_zero, add_zero, zero_add]
  rw [h2, h3]; constructor <;> by_cases hle : y ≤ 1 / 2 <;> simp only [hle, ↓reduceIte] <;> ring

/-- Unique standard `p = 0` DG flow solution `u*(y) ∈ ℝ²` on `shearMeshMap y`. -/
noncomputable def advectUniqueFlow (y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦
    if y ≤ 1 / 2 then (if i = 0 then 1 else (1 / 2 - y) / (3 / 2 - y))
    else (if i = 0 then (3 / 2) / (1 + y) else 0)

private theorem advectUniqueFlow_apply_zero_le {y : ℝ} (h : y ≤ 1 / 2) :
    advectUniqueFlow y 0 = 1 := by simp only [advectUniqueFlow, h, ↓reduceIte]
private theorem advectUniqueFlow_apply_one_le {y : ℝ} (h : y ≤ 1 / 2) :
    advectUniqueFlow y 1 = (1 / 2 - y) / (3 / 2 - y) := by
  simp only [advectUniqueFlow, h, ↓reduceIte]; split_ifs <;> [contradiction; rfl]
private theorem advectUniqueFlow_apply_zero_gt {y : ℝ} (h : ¬ y ≤ 1 / 2) :
    advectUniqueFlow y 0 = (3 / 2) / (1 + y) := by simp only [advectUniqueFlow, h, ↓reduceIte]
private theorem advectUniqueFlow_apply_one_gt {y : ℝ} (h : ¬ y ≤ 1 / 2) :
    advectUniqueFlow y 1 = 0 := by
  simp only [advectUniqueFlow, h, ↓reduceIte]; split_ifs <;> [contradiction; rfl]

private theorem advectUniqueFlow_residual_eq_zero {y : ℝ} (hy : y ∈ Set.Ioo (-1 : ℝ) 1) :
    advectDGResidual (advectUniqueFlow y) y = 0 := by
  have hy1 : (1 + y) ≠ 0 := by linarith [hy.1]
  have hy2 : (3 / 2 - y) ≠ 0 := by linarith [hy.2]
  have h01 := advectDGResidual_formulas hy (advectUniqueFlow y); ext i; fin_cases i
  · change advectDGResidual (advectUniqueFlow y) y 0 = 0; rw [h01.1]
    by_cases hle : y ≤ 1 / 2
    · simp only [hle, ↓reduceIte, advectUniqueFlow_apply_zero_le hle]; ring
    · simp only [hle, ↓reduceIte, advectUniqueFlow_apply_zero_gt hle,
        advectUniqueFlow_apply_one_gt hle]; rw [mul_div_cancel₀ _ hy1]; ring
  · change advectDGResidual (advectUniqueFlow y) y 1 = 0; rw [h01.2]
    by_cases hle : y ≤ 1 / 2
    · simp only [hle, ↓reduceIte, advectUniqueFlow_apply_zero_le hle,
        advectUniqueFlow_apply_one_le hle]; rw [mul_div_cancel₀ _ hy2]; ring
    · simp only [hle, ↓reduceIte, advectUniqueFlow_apply_one_gt hle]

/-- **Unique Standard-DG Feasibility Across Every Mesh Configuration `y ∈ (-1, 1)`**. -/
theorem existsUnique_advectDGResidual_eq_zero {y : ℝ} (hy : y ∈ Set.Ioo (-1 : ℝ) 1) :
    ∃! u : EuclideanSpace ℝ (Fin 2), advectDGResidual u y = 0 := by
  have hy1 : (1 + y) ≠ 0 := by linarith [hy.1]
  have hy2 : (3 / 2 - y) ≠ 0 := by linarith [hy.2]
  refine ⟨advectUniqueFlow y, advectUniqueFlow_residual_eq_zero hy, fun u hu ↦ ?_⟩
  have h0 : advectDGResidual u y 0 = 0 := congrArg (fun v ↦ v 0) hu
  have h1 : advectDGResidual u y 1 = 0 := congrArg (fun v ↦ v 1) hu
  have h01 := advectDGResidual_formulas hy u; rw [h01.1] at h0; rw [h01.2] at h1; ext i
  by_cases hle : y ≤ 1 / 2
  · simp only [hle, ↓reduceIte] at h0 h1
    have hu0 : u 0 = 1 := by linarith
    have hu1 : u 1 = (1 / 2 - y) / (3 / 2 - y) := eq_div_of_mul_eq hy2 (by rw [hu0] at h1; linarith)
    fin_cases i <;> [exact hu0.trans (advectUniqueFlow_apply_zero_le hle).symm;
      exact hu1.trans (advectUniqueFlow_apply_one_le hle).symm]
  · simp only [hle, ↓reduceIte] at h0 h1
    have hu0 : u 0 = (3 / 2) / (1 + y) := eq_div_of_mul_eq hy1 (by rw [h1] at h0; linarith)
    fin_cases i <;> [exact hu0.trans (advectUniqueFlow_apply_zero_gt hle).symm;
      exact h1.trans (advectUniqueFlow_apply_one_gt hle).symm]

/-- **Shock Alignment iff Zero Enriched Residual**. -/
theorem advectHoistErrObj_eq_zero_iff (u : EuclideanSpace ℝ (Fin 2)) {y : ℝ}
    (hy : y ∈ Set.Ioo (-1 : ℝ) 1) :
    hoistErrObj (fun w (v : EuclideanSpace ℝ (Fin 1)) ↦ advectEnrichedDGResidual w (v 0)) u
        (WithLp.toLp 2 ![y]) = 0 ↔ u = advectUniqueFlow (1 / 2) ∧ y = 1 / 2 := by
  rw [hoistErrObj_eq_zero_iff]
  change advectEnrichedDGResidual u y = 0 ↔ u = advectUniqueFlow (1 / 2) ∧ y = 1 / 2
  constructor
  · intro hR
    have hr : advectDGResidual u y = 0 := by
      ext i; fin_cases i <;> [exact congrArg (fun v ↦ v 0) hR; exact congrArg (fun v ↦ v 1) hR]
    have hR2 : advectEnrichedDGResidual u y 2 = 0 := congrArg (fun v ↦ v 2) hR
    have hR3 : advectEnrichedDGResidual u y 3 = 0 := congrArg (fun v ↦ v 3) hR
    have hu : u = advectUniqueFlow y :=
      (existsUnique_advectDGResidual_eq_zero hy).unique hr (advectUniqueFlow_residual_eq_zero hy)
    have he := advectEnrichedDGResidual_formulas hy u; rw [he.1] at hR2; rw [he.2] at hR3
    by_cases hle : y ≤ 1 / 2
    · simp only [hle, ↓reduceIte] at hR2 hR3
      have hu0 : u 0 = 1 := by linarith
      have hu1 : u 1 = (1 / 2 - y) / (3 / 2 - y) := hu ▸ advectUniqueFlow_apply_one_le hle
      have hy_eq : y = 1 / 2 := by
        have h32 : (3 / 2 - y) ≠ 0 := by linarith [hy.2]
        rw [show u 1 - u 0 = -1 / (3 / 2 - y) by rw [hu0, hu1, div_sub_one h32]; ring,
          mul_eq_zero] at hR3
        rcases hR3 with h14 | hneg
        · linarith
        · rw [neg_div, neg_eq_zero, div_eq_zero_iff] at hneg; exact (hneg.elim one_ne_zero h32).elim
      subst hy_eq; exact ⟨hu, rfl⟩
    · simp only [hle, ↓reduceIte] at hR2
      have hy1 : (1 + y) ≠ 0 := by linarith [hy.1]
      rw [hu, advectUniqueFlow_apply_zero_gt hle, advectUniqueFlow_apply_one_gt hle] at hR2
      have hcontra : (y - 1 / 2) / (2 * (1 + y)) = 0 := by rw [← hR2]; field_simp [hy1]; ring
      linarith [div_pos (by linarith : 0 < y - 1 / 2) (by linarith [hy.1] : 0 < 2 * (1 + y))]
  · rintro ⟨rfl, rfl⟩
    have hy0 : (1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
    have h01 := advectDGResidual_formulas hy0 (advectUniqueFlow (1 / 2))
    have h23 := advectEnrichedDGResidual_formulas hy0 (advectUniqueFlow (1 / 2))
    have hu0 : advectUniqueFlow (1 / 2) 0 = 1 := advectUniqueFlow_apply_zero_le (le_refl _)
    have hu1 : advectUniqueFlow (1 / 2) 1 = 0 := by
      rw [advectUniqueFlow_apply_one_le (le_refl _)]; norm_num
    ext i; fin_cases i
    · change advectDGResidual _ _ 0 = 0; rw [h01.1, hu0]; norm_num
    · change advectDGResidual _ _ 1 = 0; rw [h01.2, hu0, hu1]; norm_num
    · change advectEnrichedDGResidual _ _ 2 = 0; rw [h23.1, hu0]; norm_num
    · change advectEnrichedDGResidual _ _ 3 = 0; rw [h23.2, hu0, hu1]; norm_num

/-- **HOIST Global Minimization Iff Shock Alignment** over `y ∈ (-1, 1)`. -/
theorem isHoistGlobalMin_advect_iff (u : EuclideanSpace ℝ (Fin 2)) {y : ℝ}
    (hy : y ∈ Set.Ioo (-1 : ℝ) 1) :
    (advectDGResidual u y = 0 ∧
      ∀ w : EuclideanSpace ℝ (Fin 2), ∀ y' ∈ Set.Ioo (-1 : ℝ) 1, advectDGResidual w y' = 0 →
        hoistErrObj (fun a (v : EuclideanSpace ℝ (Fin 1)) ↦ advectEnrichedDGResidual a (v 0))
            u (WithLp.toLp 2 ![y]) ≤
          hoistErrObj (fun a (v : EuclideanSpace ℝ (Fin 1)) ↦ advectEnrichedDGResidual a (v 0))
            w (WithLp.toLp 2 ![y'])) ↔ u = advectUniqueFlow (1 / 2) ∧ y = 1 / 2 := by
  let err := fun a b ↦ hoistErrObj
    (fun z (v : EuclideanSpace ℝ (Fin 1)) ↦ advectEnrichedDGResidual z (v 0)) a (WithLp.toLp 2 ![b])
  have halgn_err : err (advectUniqueFlow (1 / 2)) (1 / 2) = 0 :=
    (advectHoistErrObj_eq_zero_iff (advectUniqueFlow (1 / 2)) (by norm_num)).mpr ⟨rfl, rfl⟩
  have halgn_r : advectDGResidual (advectUniqueFlow (1 / 2)) (1 / 2) = 0 :=
    advectUniqueFlow_residual_eq_zero (by norm_num)
  constructor
  · rintro ⟨_, hmin⟩
    have hle := hmin (advectUniqueFlow (1 / 2)) (1 / 2) (by norm_num) halgn_r
    change err u y ≤ err _ _ at hle; rw [halgn_err] at hle
    exact (advectHoistErrObj_eq_zero_iff u hy).mp (le_antisymm hle (hoistErrObj_nonneg _ _ _))
  · rintro ⟨rfl, rfl⟩
    exact ⟨halgn_r, fun w y' _ _ ↦ by
      change err _ _ ≤ err w y'; rw [halgn_err]; exact hoistErrObj_nonneg _ _ _⟩

/-- **Strict Misalignment Penalty**: for any `y ∈ (-1, 1)` with `y ≠ 1 / 2`,
`(advectUniqueFlow y, y)` is feasible yet suffers `0 < hoistErrObj`. -/
theorem advect_misaligned_feasible_pos_err {y : ℝ} (hy : y ∈ Set.Ioo (-1 : ℝ) 1) (hne : y ≠ 1 / 2) :
    advectDGResidual (advectUniqueFlow y) y = 0 ∧
      0 < hoistErrObj (fun a (v : EuclideanSpace ℝ (Fin 1)) ↦ advectEnrichedDGResidual a (v 0))
        (advectUniqueFlow y) (WithLp.toLp 2 ![y]) :=
  ⟨advectUniqueFlow_residual_eq_zero hy, lt_of_le_of_ne (hoistErrObj_nonneg _ _ _) fun h0 ↦
    hne ((advectHoistErrObj_eq_zero_iff (advectUniqueFlow y) hy).mp h0.symm).2⟩

end AdvectionWitness
end Papers.arxiv_2304_11427

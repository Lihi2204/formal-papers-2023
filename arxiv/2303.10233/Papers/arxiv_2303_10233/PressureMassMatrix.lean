module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Pestana, David J. Silvester, "Fast
   solution of incompressible flow problems with two-level pressure approximation",
   arXiv:2303.10233, https://arxiv.org/abs/2303.10233, DOI:
   https://doi.org/10.1007/s00211-024-01420-z. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Separation.Basic

/-!
# Enriched Taylor--Hood Two-Level Pressure Mass Matrix and Nullspaces

This module formalizes the finite element pressure frame, pressure mass matrix, divergence matrix,
and saddle-point nullspace structure for enriched Taylor--Hood mixed approximations on bounded
connected open domains in Euclidean space, using standard Lean axioms.

## Main results

- `IsElementDecomposition`, `IsLagrangePressureBasis`: mesh decomposition and continuous Lagrange
  pressure basis predicates on `EuclideanSpace ℝ (Fin d)`.
- `enrichedPressureFrame`, `pressureExpansion`, `pressureNullVec`,
  `pressureExpansion_pressureNullVec_ae_zero`: the two-level pressure frame and canonical zero
  representation.
- `pressureMassMatrix`, `pressureMassMatrix_eq_fromBlocks`,
  `discontinuousPressureMassMatrix_eq_diagonal`, `dotProduct_pressureMassMatrix_mulVec`,
  `pressureMassMatrix_posSemidef`, `ker_pressureMassMatrix_eq_span_pressureNullVec`: $2 \times 2$
  block decomposition, diagonal structure of the discontinuous mass block, positive
  semidefiniteness, and exact one-dimensional kernel characterization on connected domains.
- `divergenceMatrix_eq_fromRows`, `pressureNullVec_mem_ker_divergenceMatrix_transpose`,
  `enclosedFlow_twoDim_ker_divergenceMatrix_transpose`,
  `norm_sq_discontinuousDivergenceMatrix_mulVec`: row block splitting of the divergence matrix,
  general and enclosed-flow nullspaces, and local incompressibility identity.
- `stokesSaddleMatrix`, `stokesBlockPrecond`, `stokesBlockPrecond_posSemidef_and_ker`: null
  vectors and positive semidefiniteness of the saddle-point matrix and block diagonal
  preconditioner.

## Source correspondence

Corresponds to `two_level_pressure.tex` (`arXiv:2303.10233`):
- Section 2.1: `IsElementDecomposition`,
  `IsLagrangePressureBasis`, `enrichedPressureFrame`, `pressureExpansion`, `pressureNullVec`.
- Proposition 1: `pressureMassMatrix_mulVec_eq_zero_iff`,
  `ker_pressureMassMatrix_eq_span_pressureNullVec`.
- Remark 2 and `\label{eq:anull}`:
  `pressureNullVec_mem_ker_divergenceMatrix_transpose`, `stokesSaddleMatrix_mulVec_saddleNullVec`,
  `stokesBlockPrecond_posSemidef_and_ker`.
- Section 2.3 and Section 3.1 (`\label{ex.cavity}`, line 1428):
  `pressureMassMatrix_eq_fromBlocks`, `discontinuousPressureMassMatrix_eq_diagonal`,
  `enclosedFlow_twoDim_ker_divergenceMatrix_transpose`,
  `norm_sq_discontinuousDivergenceMatrix_mulVec`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_10233

open scoped BigOperators Matrix
open MeasureTheory

section Predicates

variable {d : ℕ} {ι₀ ι_k : Type*}

/-- A collection of measurable elements `T : ι₀ → Set (EuclideanSpace ℝ (Fin d))` decomposing a
domain `Ω` up to measure-zero inter-element interfaces, with nonempty pairwise disjoint interiors
contained in `Ω`. -/
def IsElementDecomposition
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (T : ι₀ → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ j, MeasurableSet (T j)) ∧ (∀ j, (interior (T j)).Nonempty) ∧
  (∀ j, interior (T j) ⊆ Ω) ∧ (∀ j, volume (T j \ interior (T j)) = 0) ∧
  Pairwise (fun j₁ j₂ ↦ Disjoint (interior (T j₁)) (interior (T j₂))) ∧
  volume (Ω \ ⋃ j, interior (T j)) = 0

/-- Definitional unfolding of `IsElementDecomposition`. -/
theorem isElementDecomposition_def
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ι₀ → Set (EuclideanSpace ℝ (Fin d))) :
    IsElementDecomposition Ω T =
      ((∀ j, MeasurableSet (T j)) ∧ (∀ j, (interior (T j)).Nonempty) ∧
       (∀ j, interior (T j) ⊆ Ω) ∧ (∀ j, volume (T j \ interior (T j)) = 0) ∧
       Pairwise (fun j₁ j₂ ↦ Disjoint (interior (T j₁)) (interior (T j₂))) ∧
       volume (Ω \ ⋃ j, interior (T j)) = 0) := by
  rfl

/-- Logical equivalence characterization of `IsElementDecomposition`. -/
theorem isElementDecomposition_iff
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ι₀ → Set (EuclideanSpace ℝ (Fin d))) :
    IsElementDecomposition Ω T ↔
      (∀ j, MeasurableSet (T j)) ∧ (∀ j, (interior (T j)).Nonempty) ∧
      (∀ j, interior (T j) ⊆ Ω) ∧ (∀ j, volume (T j \ interior (T j)) = 0) ∧
      Pairwise (fun j₁ j₂ ↦ Disjoint (interior (T j₁)) (interior (T j₂))) ∧
      volume (Ω \ ⋃ j, interior (T j)) = 0 := by
  rfl

/-- Each element in an element decomposition is measurable. -/
theorem IsElementDecomposition.measurableSet
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ι₀ → Set (EuclideanSpace ℝ (Fin d))}
    (hT : IsElementDecomposition Ω T) (j : ι₀) : MeasurableSet (T j) := hT.1 j

/-- Each element in an element decomposition has nonempty interior. -/
theorem IsElementDecomposition.interior_nonempty
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ι₀ → Set (EuclideanSpace ℝ (Fin d))}
    (hT : IsElementDecomposition Ω T) (j : ι₀) : (interior (T j)).Nonempty := hT.2.1 j

/-- The interior of each element lies inside `Ω`. -/
theorem IsElementDecomposition.interior_subset
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ι₀ → Set (EuclideanSpace ℝ (Fin d))}
    (hT : IsElementDecomposition Ω T) (j : ι₀) : interior (T j) ⊆ Ω := hT.2.2.1 j

/-- Each element's boundary difference `T j \ interior (T j)` has zero Lebesgue measure. -/
theorem IsElementDecomposition.volume_diff_interior
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ι₀ → Set (EuclideanSpace ℝ (Fin d))}
    (hT : IsElementDecomposition Ω T) (j : ι₀) : volume (T j \ interior (T j)) = 0 := hT.2.2.2.1 j

/-- Distinct elements in an element decomposition have disjoint interiors. -/
theorem IsElementDecomposition.pairwise_disjoint_interior
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ι₀ → Set (EuclideanSpace ℝ (Fin d))}
    (hT : IsElementDecomposition Ω T) :
    Pairwise (fun j₁ j₂ ↦ Disjoint (interior (T j₁)) (interior (T j₂))) := hT.2.2.2.2.1

/-- The complement of the union of element interiors in `Ω` has zero Lebesgue measure. -/
theorem IsElementDecomposition.volume_diff_iUnion_interior
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ι₀ → Set (EuclideanSpace ℝ (Fin d))}
    (hT : IsElementDecomposition Ω T) : volume (Ω \ ⋃ j, interior (T j)) = 0 := hT.2.2.2.2.2

/-- A finite collection of continuous Lagrange pressure basis functions on `closure Ω` forming a
partition of unity on `Ω` and linearly independent on `Ω`. -/
def IsLagrangePressureBasis [Fintype ι_k]
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (φ : ι_k → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  (∀ i, ContinuousOn (φ i) (closure Ω)) ∧
  (∀ x ∈ Ω, ∑ i : ι_k, φ i x = 1) ∧
  (∀ c : ι_k → ℝ, (∀ x ∈ Ω, ∑ i : ι_k, c i * φ i x = 0) → c = 0)

/-- Definitional unfolding of `IsLagrangePressureBasis`. -/
theorem isLagrangePressureBasis_def [Fintype ι_k]
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (φ : ι_k → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsLagrangePressureBasis Ω φ =
      ((∀ i, ContinuousOn (φ i) (closure Ω)) ∧
       (∀ x ∈ Ω, ∑ i : ι_k, φ i x = 1) ∧
       (∀ c : ι_k → ℝ, (∀ x ∈ Ω, ∑ i : ι_k, c i * φ i x = 0) → c = 0)) := by
  rfl

/-- Logical equivalence characterization of `IsLagrangePressureBasis`. -/
theorem isLagrangePressureBasis_iff [Fintype ι_k]
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (φ : ι_k → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsLagrangePressureBasis Ω φ ↔
      (∀ i, ContinuousOn (φ i) (closure Ω)) ∧
      (∀ x ∈ Ω, ∑ i : ι_k, φ i x = 1) ∧
      (∀ c : ι_k → ℝ, (∀ x ∈ Ω, ∑ i : ι_k, c i * φ i x = 0) → c = 0) := by
  rfl

/-- Every Lagrange pressure basis function is continuous on `closure Ω`. -/
theorem IsLagrangePressureBasis.continuousOn [Fintype ι_k]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {φ : ι_k → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsLagrangePressureBasis Ω φ) (i : ι_k) : ContinuousOn (φ i) (closure Ω) := hφ.1 i

/-- The Lagrange pressure basis functions sum to `1` at every point of `Ω`. -/
theorem IsLagrangePressureBasis.sum_eq_one [Fintype ι_k]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {φ : ι_k → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsLagrangePressureBasis Ω φ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    ∑ i : ι_k, φ i x = 1 := hφ.2.1 x hx

/-- Linear independence of the Lagrange pressure basis on `Ω`. -/
theorem IsLagrangePressureBasis.eq_zero_of_sum_eq_zero [Fintype ι_k]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {φ : ι_k → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : IsLagrangePressureBasis Ω φ) {c : ι_k → ℝ}
    (hc : ∀ x ∈ Ω, ∑ i : ι_k, c i * φ i x = 0) : c = 0 := hφ.2.2 c hc

end Predicates

section FrameAndExpansion

variable {d : ℕ} {ι_k ι₀ : Type*}

/-- The two-level enriched Taylor--Hood pressure frame combining continuous Lagrange basis
functions `φ_k` with piecewise constant element indicator functions on `T`. -/
noncomputable def enrichedPressureFrame
    (φ_k : ι_k → EuclideanSpace ℝ (Fin d) → ℝ)
    (T : ι₀ → Set (EuclideanSpace ℝ (Fin d))) :
    ι_k ⊕ ι₀ → EuclideanSpace ℝ (Fin d) → ℝ :=
  Sum.elim φ_k (fun j ↦ (T j).indicator (fun _ ↦ (1 : ℝ)))

/-- Definitional unfolding of `enrichedPressureFrame`. -/
theorem enrichedPressureFrame_def
    (φ_k : ι_k → EuclideanSpace ℝ (Fin d) → ℝ) (T : ι₀ → Set (EuclideanSpace ℝ (Fin d))) :
    enrichedPressureFrame φ_k T =
      Sum.elim φ_k (fun j ↦ (T j).indicator (fun _ ↦ (1 : ℝ))) := by rfl

/-- Evaluation of `enrichedPressureFrame` on a continuous basis index. -/
@[simp]
theorem enrichedPressureFrame_inl
    (φ_k : ι_k → EuclideanSpace ℝ (Fin d) → ℝ) (T : ι₀ → Set (EuclideanSpace ℝ (Fin d)))
    (i : ι_k) : enrichedPressureFrame φ_k T (Sum.inl i) = φ_k i := by rfl

/-- Evaluation of `enrichedPressureFrame` on a discontinuous element index. -/
@[simp]
theorem enrichedPressureFrame_inr
    (φ_k : ι_k → EuclideanSpace ℝ (Fin d) → ℝ) (T : ι₀ → Set (EuclideanSpace ℝ (Fin d)))
    (j : ι₀) :
    enrichedPressureFrame φ_k T (Sum.inr j) = (T j).indicator (fun _ ↦ (1 : ℝ)) := by rfl

/-- Expansion of a coefficient vector `p : ι_k ⊕ ι₀ → ℝ` in the enriched two-level pressure
frame. -/
noncomputable def pressureExpansion [Fintype ι_k] [Fintype ι₀]
    (φ_k : ι_k → EuclideanSpace ℝ (Fin d) → ℝ) (T : ι₀ → Set (EuclideanSpace ℝ (Fin d)))
    (p : ι_k ⊕ ι₀ → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : ι_k, p (Sum.inl i) * φ_k i x +
    ∑ j : ι₀, p (Sum.inr j) * (T j).indicator (fun _ ↦ (1 : ℝ)) x

/-- Definitional unfolding of `pressureExpansion`. -/
theorem pressureExpansion_def [Fintype ι_k] [Fintype ι₀]
    (φ_k : ι_k → EuclideanSpace ℝ (Fin d) → ℝ) (T : ι₀ → Set (EuclideanSpace ℝ (Fin d))) :
    pressureExpansion φ_k T = fun p x ↦
      ∑ i : ι_k, p (Sum.inl i) * φ_k i x +
        ∑ j : ι₀, p (Sum.inr j) * (T j).indicator (fun _ ↦ (1 : ℝ)) x := by rfl

/-- Pointwise evaluation of `pressureExpansion`. -/
@[simp]
theorem pressureExpansion_apply [Fintype ι_k] [Fintype ι₀]
    (φ_k : ι_k → EuclideanSpace ℝ (Fin d) → ℝ) (T : ι₀ → Set (EuclideanSpace ℝ (Fin d)))
    (p : ι_k ⊕ ι₀ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    pressureExpansion φ_k T p x =
      ∑ i : ι_k, p (Sum.inl i) * φ_k i x +
        ∑ j : ι₀, p (Sum.inr j) * (T j).indicator (fun _ ↦ (1 : ℝ)) x := by rfl

/-- The two-level pressure expansion equals the single sum over the enriched pressure frame. -/
theorem pressureExpansion_eq_sum [Fintype ι_k] [Fintype ι₀]
    (φ_k : ι_k → EuclideanSpace ℝ (Fin d) → ℝ) (T : ι₀ → Set (EuclideanSpace ℝ (Fin d)))
    (p : ι_k ⊕ ι₀ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    pressureExpansion φ_k T p x = ∑ i : ι_k ⊕ ι₀, p i * enrichedPressureFrame φ_k T i x := by
  simp [pressureExpansion_apply, Fintype.sum_sum_type]

/-- The canonical null vector `[1, -1]ᵀ` representing the zero function in the enriched
two-level pressure frame. -/
def pressureNullVec (ι_k ι₀ : Type*) : ι_k ⊕ ι₀ → ℝ :=
  Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ (-1 : ℝ))

/-- Definitional unfolding of `pressureNullVec`. -/
theorem pressureNullVec_def (ι_k ι₀ : Type*) :
    pressureNullVec ι_k ι₀ = Sum.elim (fun _ ↦ (1 : ℝ)) (fun _ ↦ (-1 : ℝ)) := by rfl

/-- Evaluation of `pressureNullVec` on a continuous index. -/
@[simp]
theorem pressureNullVec_inl (ι_k ι₀ : Type*) (i : ι_k) :
    pressureNullVec ι_k ι₀ (Sum.inl i) = 1 := by rfl

/-- Evaluation of `pressureNullVec` on a discontinuous index. -/
@[simp]
theorem pressureNullVec_inr (ι_k ι₀ : Type*) (j : ι₀) :
    pressureNullVec ι_k ι₀ (Sum.inr j) = -1 := by rfl

/-- The canonical null vector is nonzero whenever the pressure frame is nonempty. -/
theorem pressureNullVec_ne_zero [Nonempty (ι_k ⊕ ι₀)] : pressureNullVec ι_k ι₀ ≠ 0 := by
  intro h
  rcases ‹Nonempty (ι_k ⊕ ι₀)› with ⟨i | j⟩
  · have h1 := congr_fun h (Sum.inl i); simp at h1
  · have h1 := congr_fun h (Sum.inr j); simp at h1

private theorem ae_mem_iUnion_interior
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ι₀ → Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) (hT : IsElementDecomposition Ω T) :
    ∀ᵐ x ∂volume.restrict Ω, x ∈ ⋃ j, interior (T j) := by
  have hmem : ∀ᵐ x ∂volume.restrict Ω, x ∈ Ω := ae_restrict_mem hΩ_open.measurableSet
  have hnull : volume.restrict Ω (Ω \ ⋃ j, interior (T j)) = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans hT.volume_diff_iUnion_interior.le) zero_le
  have hnot : ∀ᵐ x ∂volume.restrict Ω, x ∉ Ω \ ⋃ j, interior (T j) := by
    rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using hnull
  filter_upwards [hmem, hnot] with x hxΩ hxnot
  by_contra hx; exact hxnot ⟨hxΩ, hx⟩

private theorem ae_not_mem_diff_interior [Countable ι₀]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ι₀ → Set (EuclideanSpace ℝ (Fin d))}
    (hT : IsElementDecomposition Ω T) :
    ∀ᵐ x ∂volume.restrict Ω, ∀ j : ι₀, x ∉ T j \ interior (T j) := by
  rw [ae_all_iff]
  intro j
  have hnull : volume.restrict Ω (T j \ interior (T j)) = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans (hT.volume_diff_interior j).le) zero_le
  rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using hnull

private theorem sum_indicator_ae_one [Fintype ι₀]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ι₀ → Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) (hT : IsElementDecomposition Ω T) :
    ∀ᵐ x ∂volume.restrict Ω, ∑ j : ι₀, (T j).indicator (fun _ ↦ (1 : ℝ)) x = 1 := by
  classical
  filter_upwards [ae_mem_iUnion_interior hΩ_open hT, ae_not_mem_diff_interior hT] with x hU hdiff
  rcases Set.mem_iUnion.mp hU with ⟨j₀, hj₀⟩
  rw [Finset.sum_eq_single j₀]
  · exact Set.indicator_of_mem (interior_subset hj₀) _
  · intro j _ hne
    have hnotint : x ∉ interior (T j) :=
      Set.disjoint_left.mp (hT.pairwise_disjoint_interior hne.symm) hj₀
    exact Set.indicator_of_notMem (fun hmem ↦ hdiff j ⟨hmem, hnotint⟩) _
  · intro h; exact absurd (Finset.mem_univ j₀) h

/-- The expansion of `pressureNullVec` in the enriched pressure frame vanishes almost everywhere
on `Ω`. -/
theorem pressureExpansion_pressureNullVec_ae_zero [Fintype ι_k] [Fintype ι₀]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {φ_k : ι_k → EuclideanSpace ℝ (Fin d) → ℝ}
    {T : ι₀ → Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) (hT : IsElementDecomposition Ω T) (hφ : IsLagrangePressureBasis Ω φ_k) :
    ∀ᵐ x ∂volume.restrict Ω, pressureExpansion φ_k T (pressureNullVec ι_k ι₀) x = 0 := by
  filter_upwards [ae_restrict_mem hΩ_open.measurableSet, sum_indicator_ae_one hΩ_open hT]
    with x hxΩ hsum
  simp only [pressureExpansion_apply, pressureNullVec_inl, pressureNullVec_inr, one_mul,
    neg_one_mul, Finset.sum_neg_distrib]
  rw [hφ.sum_eq_one hxΩ, hsum, add_neg_cancel]

end FrameAndExpansion

section PressureMassMatrix

variable {d : ℕ} {ι_k ι₀ : Type*}

/-- The enriched two-level pressure mass matrix with entries `∫ x in Ω, φ_i(x) φ_j(x)`. -/
noncomputable def pressureMassMatrix
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (φ_k : ι_k → EuclideanSpace ℝ (Fin d) → ℝ)
    (T : ι₀ → Set (EuclideanSpace ℝ (Fin d))) : Matrix (ι_k ⊕ ι₀) (ι_k ⊕ ι₀) ℝ :=
  Matrix.of fun i j ↦
    ∫ x in Ω, enrichedPressureFrame φ_k T i x * enrichedPressureFrame φ_k T j x

/-- Definitional unfolding of `pressureMassMatrix`. -/
theorem pressureMassMatrix_def
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (φ_k : ι_k → EuclideanSpace ℝ (Fin d) → ℝ)
    (T : ι₀ → Set (EuclideanSpace ℝ (Fin d))) :
    pressureMassMatrix Ω φ_k T = Matrix.of fun i j ↦
      ∫ x in Ω, enrichedPressureFrame φ_k T i x * enrichedPressureFrame φ_k T j x := by rfl

/-- Entrywise evaluation of `pressureMassMatrix`. -/
@[simp]
theorem pressureMassMatrix_apply
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (φ_k : ι_k → EuclideanSpace ℝ (Fin d) → ℝ)
    (T : ι₀ → Set (EuclideanSpace ℝ (Fin d))) (i j : ι_k ⊕ ι₀) :
    pressureMassMatrix Ω φ_k T i j =
      ∫ x in Ω, enrichedPressureFrame φ_k T i x * enrichedPressureFrame φ_k T j x := by rfl

/-- The continuous Taylor--Hood pressure mass block `Q_k`. -/
noncomputable def continuousPressureMassMatrix
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (φ_k : ι_k → EuclideanSpace ℝ (Fin d) → ℝ) :
    Matrix ι_k ι_k ℝ :=
  Matrix.of fun i j ↦ ∫ x in Ω, φ_k i x * φ_k j x

/-- Definitional unfolding of `continuousPressureMassMatrix`. -/
theorem continuousPressureMassMatrix_def
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (φ_k : ι_k → EuclideanSpace ℝ (Fin d) → ℝ) :
    continuousPressureMassMatrix Ω φ_k = Matrix.of fun i j ↦ ∫ x in Ω, φ_k i x * φ_k j x := by
  rfl

/-- Entrywise evaluation of `continuousPressureMassMatrix`. -/
@[simp]
theorem continuousPressureMassMatrix_apply
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (φ_k : ι_k → EuclideanSpace ℝ (Fin d) → ℝ) (i j : ι_k) :
    continuousPressureMassMatrix Ω φ_k i j = ∫ x in Ω, φ_k i x * φ_k j x := by rfl

/-- The discontinuous piecewise-constant pressure mass block `Q_0`. -/
noncomputable def discontinuousPressureMassMatrix
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ι₀ → Set (EuclideanSpace ℝ (Fin d))) :
    Matrix ι₀ ι₀ ℝ :=
  Matrix.of fun i j ↦
    ∫ x in Ω, (T i).indicator (fun _ ↦ (1 : ℝ)) x * (T j).indicator (fun _ ↦ (1 : ℝ)) x

/-- Definitional unfolding of `discontinuousPressureMassMatrix`. -/
theorem discontinuousPressureMassMatrix_def
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ι₀ → Set (EuclideanSpace ℝ (Fin d))) :
    discontinuousPressureMassMatrix Ω T = Matrix.of fun i j ↦
      ∫ x in Ω, (T i).indicator (fun _ ↦ (1 : ℝ)) x * (T j).indicator (fun _ ↦ (1 : ℝ)) x := by
  rfl

/-- Entrywise evaluation of `discontinuousPressureMassMatrix`. -/
@[simp]
theorem discontinuousPressureMassMatrix_apply
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ι₀ → Set (EuclideanSpace ℝ (Fin d))) (i j : ι₀) :
    discontinuousPressureMassMatrix Ω T i j =
      ∫ x in Ω, (T i).indicator (fun _ ↦ (1 : ℝ)) x * (T j).indicator (fun _ ↦ (1 : ℝ)) x := by
  rfl

/-- The cross-term mass block `R` coupling piecewise constant indicators and continuous Lagrange
pressure basis functions. -/
noncomputable def crossPressureMassMatrix
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (φ_k : ι_k → EuclideanSpace ℝ (Fin d) → ℝ)
    (T : ι₀ → Set (EuclideanSpace ℝ (Fin d))) : Matrix ι₀ ι_k ℝ :=
  Matrix.of fun i j ↦ ∫ x in Ω, (T i).indicator (fun _ ↦ (1 : ℝ)) x * φ_k j x

/-- Definitional unfolding of `crossPressureMassMatrix`. -/
theorem crossPressureMassMatrix_def
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (φ_k : ι_k → EuclideanSpace ℝ (Fin d) → ℝ)
    (T : ι₀ → Set (EuclideanSpace ℝ (Fin d))) :
    crossPressureMassMatrix Ω φ_k T =
      Matrix.of fun i j ↦ ∫ x in Ω, (T i).indicator (fun _ ↦ (1 : ℝ)) x * φ_k j x := by rfl

/-- Entrywise evaluation of `crossPressureMassMatrix`. -/
@[simp]
theorem crossPressureMassMatrix_apply
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (φ_k : ι_k → EuclideanSpace ℝ (Fin d) → ℝ)
    (T : ι₀ → Set (EuclideanSpace ℝ (Fin d))) (i : ι₀) (j : ι_k) :
    crossPressureMassMatrix Ω φ_k T i j =
      ∫ x in Ω, (T i).indicator (fun _ ↦ (1 : ℝ)) x * φ_k j x := by rfl

/-- The enriched pressure mass matrix has the symmetric $2 \times 2$ block structure
`[[Q_k, Rᵀ], [R, Q_0]]`. -/
theorem pressureMassMatrix_eq_fromBlocks
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (φ_k : ι_k → EuclideanSpace ℝ (Fin d) → ℝ)
    (T : ι₀ → Set (EuclideanSpace ℝ (Fin d))) :
    pressureMassMatrix Ω φ_k T =
      Matrix.fromBlocks
        (continuousPressureMassMatrix Ω φ_k) (crossPressureMassMatrix Ω φ_k T)ᵀ
        (crossPressureMassMatrix Ω φ_k T) (discontinuousPressureMassMatrix Ω T) := by
  ext i j
  cases i <;> cases j
  · simp
  · simp [mul_comm]
  · simp
  · simp

/-- The enriched pressure mass matrix is symmetric. -/
theorem pressureMassMatrix_isSymm
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (φ_k : ι_k → EuclideanSpace ℝ (Fin d) → ℝ)
    (T : ι₀ → Set (EuclideanSpace ℝ (Fin d))) :
    (pressureMassMatrix Ω φ_k T).IsSymm := by
  ext i j; simp [mul_comm]

private theorem inter_element_ae_eq_element
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ι₀ → Set (EuclideanSpace ℝ (Fin d))}
    (hT : IsElementDecomposition Ω T) (j : ι₀) :
    (Ω ∩ T j : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[volume] T j := by
  rw [MeasureTheory.ae_eq_set]
  refine ⟨by simp [show (Ω ∩ T j) \ T j = ∅ by ext x; simp], le_antisymm ?_ zero_le⟩
  calc
    volume (T j \ (Ω ∩ T j))
      ≤ volume (T j \ interior (T j)) := measure_mono fun x hx ↦
          ⟨hx.1, fun hxint ↦ hx.2 ⟨hT.interior_subset j hxint, hx.1⟩⟩
    _ = 0 := hT.volume_diff_interior j

/-- Every element in a decomposition of a bounded domain has finite Lebesgue measure. -/
theorem IsElementDecomposition.volume_lt_top
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ι₀ → Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded Ω) (hT : IsElementDecomposition Ω T) (j : ι₀) :
    volume (T j) < ⊤ := by
  rw [(measure_congr (inter_element_ae_eq_element hT j)).symm]
  exact lt_of_le_of_lt (measure_mono Set.inter_subset_left) hΩ_bdd.measure_lt_top

/-- Every element in a decomposition of a bounded domain has strictly positive real Lebesgue
measure. -/
theorem IsElementDecomposition.toReal_volume_pos
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ι₀ → Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded Ω) (hT : IsElementDecomposition Ω T) (j : ι₀) :
    0 < (volume (T j)).toReal := by
  refine ENNReal.toReal_pos ?_ (hT.volume_lt_top hΩ_bdd j).ne
  have hpos : 0 < volume (interior (T j)) :=
    isOpen_interior.measure_pos volume (hT.interior_nonempty j)
  exact (lt_of_lt_of_le hpos (measure_mono _root_.interior_subset)).ne'

/-- The discontinuous pressure mass block `Q_0` is diagonal with entries equal to the element
measures `|T_j|`. -/
theorem discontinuousPressureMassMatrix_eq_diagonal [DecidableEq ι₀]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ι₀ → Set (EuclideanSpace ℝ (Fin d))}
    (hT : IsElementDecomposition Ω T) :
    discontinuousPressureMassMatrix Ω T = Matrix.diagonal (fun j ↦ (volume (T j)).toReal) := by
  ext i j
  simp only [discontinuousPressureMassMatrix_apply, Matrix.diagonal_apply]
  have hind : (fun x ↦ (T i).indicator (fun _ ↦ (1 : ℝ)) x * (T j).indicator (fun _ ↦ (1 : ℝ)) x) =
      (T i ∩ T j).indicator (fun _ ↦ (1 : ℝ)) := by
    ext x; by_cases hi : x ∈ T i <;> by_cases hj : x ∈ T j <;> simp [hi, hj]
  rw [hind, setIntegral_indicator ((hT.measurableSet i).inter (hT.measurableSet j))]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Set.inter_self,
      setIntegral_congr_set (inter_element_ae_eq_element hT i),
      setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
    have hnull : volume (Ω ∩ (T i ∩ T j)) = 0 := by
      refine le_antisymm ?_ zero_le
      have hsub : Ω ∩ (T i ∩ T j) ⊆ (T i \ interior (T i)) ∪ (T j \ interior (T j)) := by
        intro x ⟨_, hxi, hxj⟩
        by_cases hint : x ∈ interior (T i)
        · exact Or.inr ⟨hxj, Set.disjoint_left.mp (hT.pairwise_disjoint_interior hij) hint⟩
        · exact Or.inl ⟨hxi, hint⟩
      calc
        volume (Ω ∩ (T i ∩ T j))
          ≤ volume ((T i \ interior (T i)) ∪ (T j \ interior (T j))) := measure_mono hsub
        _ ≤ volume (T i \ interior (T i)) + volume (T j \ interior (T j)) := measure_union_le _ _
        _ = 0 := by rw [hT.volume_diff_interior i, hT.volume_diff_interior j, add_zero]
    rw [Measure.restrict_eq_zero.mpr hnull, integral_zero_measure]

/-- The discontinuous pressure mass block `Q_0` is positive definite on a bounded domain. -/
theorem discontinuousPressureMassMatrix_posDef
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ι₀ → Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : Bornology.IsBounded Ω) (hT : IsElementDecomposition Ω T) :
    (discontinuousPressureMassMatrix Ω T).PosDef := by
  classical
  rw [discontinuousPressureMassMatrix_eq_diagonal hT]
  exact Matrix.PosDef.diagonal fun j ↦ hT.toReal_volume_pos hΩ_bdd j

private theorem enrichedPressureFrame_aestronglyMeasurable [Fintype ι_k]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {φ_k : ι_k → EuclideanSpace ℝ (Fin d) → ℝ}
    {T : ι₀ → Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) (hT : IsElementDecomposition Ω T) (hφ : IsLagrangePressureBasis Ω φ_k)
    (i : ι_k ⊕ ι₀) :
    AEStronglyMeasurable (enrichedPressureFrame φ_k T i) (volume.restrict Ω) := by
  cases i with
  | inl a =>
    exact ((hφ.continuousOn a).mono subset_closure).aestronglyMeasurable hΩ_open.measurableSet
  | inr j => exact (measurable_const.indicator (hT.measurableSet j)).aestronglyMeasurable

private theorem enrichedPressureFrame_exists_bound [Fintype ι_k]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {φ_k : ι_k → EuclideanSpace ℝ (Fin d) → ℝ}
    {T : ι₀ → Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hφ : IsLagrangePressureBasis Ω φ_k)
    (i : ι_k ⊕ ι₀) :
    ∃ C : ℝ, ∀ᵐ x ∂volume.restrict Ω, ‖enrichedPressureFrame φ_k T i x‖ ≤ C := by
  cases i with
  | inl a =>
    obtain ⟨C, hC⟩ :=
      (hΩ_bdd.isCompact_closure.image_of_continuousOn (hφ.continuousOn a).norm).bddAbove
    refine ⟨C, ?_⟩
    filter_upwards [ae_restrict_mem hΩ_open.measurableSet] with x hx
    exact hC ⟨x, subset_closure hx, rfl⟩
  | inr j =>
    refine ⟨1, Filter.Eventually.of_forall fun x ↦ ?_⟩
    by_cases hx : x ∈ T j <;> simp [hx]

private theorem enrichedPressureFrame_mul_integrableOn [Fintype ι_k]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {φ_k : ι_k → EuclideanSpace ℝ (Fin d) → ℝ}
    {T : ι₀ → Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hT : IsElementDecomposition Ω T) (hφ : IsLagrangePressureBasis Ω φ_k) (i j : ι_k ⊕ ι₀) :
    IntegrableOn (fun x ↦ enrichedPressureFrame φ_k T i x * enrichedPressureFrame φ_k T j x)
      Ω volume := by
  obtain ⟨Ci, hCi⟩ := enrichedPressureFrame_exists_bound hΩ_open hΩ_bdd hφ i
  obtain ⟨Cj, hCj⟩ := enrichedPressureFrame_exists_bound hΩ_open hΩ_bdd hφ j
  have h1 : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) Ω volume :=
    integrableOn_const hΩ_bdd.measure_lt_top.ne
  have hj : IntegrableOn (enrichedPressureFrame φ_k T j) Ω volume := by
    simpa [IntegrableOn, mul_one] using
      h1.bdd_mul (enrichedPressureFrame_aestronglyMeasurable hΩ_open hT hφ j) hCj
  exact hj.bdd_mul (enrichedPressureFrame_aestronglyMeasurable hΩ_open hT hφ i) hCi

/-- The quadratic form `pᵀ M_Q p` of the enriched pressure mass matrix equals the squared `L²(Ω)`
norm of the corresponding pressure expansion. -/
theorem dotProduct_pressureMassMatrix_mulVec [Fintype ι_k] [Fintype ι₀]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {φ_k : ι_k → EuclideanSpace ℝ (Fin d) → ℝ}
    {T : ι₀ → Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hT : IsElementDecomposition Ω T) (hφ : IsLagrangePressureBasis Ω φ_k) (p : ι_k ⊕ ι₀ → ℝ) :
    p ⬝ᵥ (pressureMassMatrix Ω φ_k T *ᵥ p) = ∫ x in Ω, (pressureExpansion φ_k T p x) ^ 2 := by
  have hint : ∀ i j : ι_k ⊕ ι₀,
      IntegrableOn (fun x ↦ p i * (p j * (enrichedPressureFrame φ_k T i x *
        enrichedPressureFrame φ_k T j x))) Ω volume := fun i j ↦
    ((enrichedPressureFrame_mul_integrableOn hΩ_open hΩ_bdd hT hφ i j).const_mul (p j)).const_mul
      (p i)
  have hsum_j : ∀ i : ι_k ⊕ ι₀,
      IntegrableOn (fun x ↦ ∑ j : ι_k ⊕ ι₀, p i * (p j * (enrichedPressureFrame φ_k T i x *
        enrichedPressureFrame φ_k T j x))) Ω volume := fun i ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint i j
  calc
    p ⬝ᵥ (pressureMassMatrix Ω φ_k T *ᵥ p)
      = ∑ i : ι_k ⊕ ι₀, p i * ∑ j : ι_k ⊕ ι₀,
          (∫ x in Ω, enrichedPressureFrame φ_k T i x * enrichedPressureFrame φ_k T j x) * p j := by
          simp [dotProduct, Matrix.mulVec]
    _ = ∑ i : ι_k ⊕ ι₀, ∑ j : ι_k ⊕ ι₀,
          ∫ x in Ω, p i * (p j * (enrichedPressureFrame φ_k T i x *
            enrichedPressureFrame φ_k T j x)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_comm (∫ x in Ω, enrichedPressureFrame φ_k T i x *
            enrichedPressureFrame φ_k T j x) (p j), ← integral_const_mul, ← integral_const_mul]
    _ = ∑ i : ι_k ⊕ ι₀, ∫ x in Ω, ∑ j : ι_k ⊕ ι₀,
          p i * (p j * (enrichedPressureFrame φ_k T i x *
            enrichedPressureFrame φ_k T j x)) :=
          Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum Finset.univ fun j _ ↦ hint i j).symm
    _ = ∫ x in Ω, ∑ i : ι_k ⊕ ι₀, ∑ j : ι_k ⊕ ι₀,
          p i * (p j * (enrichedPressureFrame φ_k T i x *
            enrichedPressureFrame φ_k T j x)) :=
          (integral_finsetSum Finset.univ fun i _ ↦ hsum_j i).symm
    _ = ∫ x in Ω, (pressureExpansion φ_k T p x) ^ 2 := by
          congr 1; ext x
          rw [pressureExpansion_eq_sum, sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The enriched two-level pressure mass matrix is symmetric positive semidefinite. -/
theorem pressureMassMatrix_posSemidef [Fintype ι_k] [Finite ι₀]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {φ_k : ι_k → EuclideanSpace ℝ (Fin d) → ℝ}
    {T : ι₀ → Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hT : IsElementDecomposition Ω T) (hφ : IsLagrangePressureBasis Ω φ_k) :
    (pressureMassMatrix Ω φ_k T).PosSemidef := by
  have : Fintype ι₀ := Fintype.ofFinite ι₀
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (pressureMassMatrix_isSymm Ω φ_k T)
    fun p ↦ ?_
  simp only [star_trivial]
  rw [dotProduct_pressureMassMatrix_mulVec hΩ_open hΩ_bdd hT hφ p]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- The canonical null vector lies in the kernel of the enriched pressure mass matrix. -/
theorem pressureMassMatrix_mulVec_pressureNullVec [Fintype ι_k] [Fintype ι₀]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {φ_k : ι_k → EuclideanSpace ℝ (Fin d) → ℝ}
    {T : ι₀ → Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hT : IsElementDecomposition Ω T) (hφ : IsLagrangePressureBasis Ω φ_k) :
    pressureMassMatrix Ω φ_k T *ᵥ pressureNullVec ι_k ι₀ = 0 := by
  rw [← (pressureMassMatrix_posSemidef hΩ_open hΩ_bdd hT hφ).dotProduct_mulVec_zero_iff]
  simp only [star_trivial]
  rw [dotProduct_pressureMassMatrix_mulVec hΩ_open hΩ_bdd hT hφ]
  have hae : (fun x ↦ (pressureExpansion φ_k T (pressureNullVec ι_k ι₀) x) ^ 2)
      =ᵐ[volume.restrict Ω] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [pressureExpansion_pressureNullVec_ae_zero hΩ_open hT hφ] with x hx
    rw [hx, zero_pow two_ne_zero]
  rw [integral_congr_ae hae, integral_zero]

private theorem pressureExpansion_sq_integrableOn [Fintype ι_k] [Fintype ι₀]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {φ_k : ι_k → EuclideanSpace ℝ (Fin d) → ℝ}
    {T : ι₀ → Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hT : IsElementDecomposition Ω T) (hφ : IsLagrangePressureBasis Ω φ_k) (p : ι_k ⊕ ι₀ → ℝ) :
    IntegrableOn (fun x ↦ (pressureExpansion φ_k T p x) ^ 2) Ω volume := by
  have hsum : IntegrableOn (fun x ↦ ∑ i : ι_k ⊕ ι₀, ∑ j : ι_k ⊕ ι₀,
      p i * (p j * (enrichedPressureFrame φ_k T i x *
        enrichedPressureFrame φ_k T j x))) Ω volume :=
    integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      ((enrichedPressureFrame_mul_integrableOn hΩ_open hΩ_bdd hT hφ i j).const_mul (p j)).const_mul
        (p i)
  refine hsum.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [pressureExpansion_eq_sum, sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Characterization of the nullspace of the enriched pressure mass matrix on a bounded connected
open domain: a vector lies in `ker M_Q` if and only if it is a scalar multiple of
`pressureNullVec`. -/
theorem pressureMassMatrix_mulVec_eq_zero_iff [Fintype ι_k] [Fintype ι₀]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {φ_k : ι_k → EuclideanSpace ℝ (Fin d) → ℝ}
    {T : ι₀ → Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hT : IsElementDecomposition Ω T) (hφ : IsLagrangePressureBasis Ω φ_k) (p : ι_k ⊕ ι₀ → ℝ) :
    pressureMassMatrix Ω φ_k T *ᵥ p = 0 ↔ ∃ α : ℝ, p = α • pressureNullVec ι_k ι₀ := by
  constructor
  · intro hp
    have hdot : p ⬝ᵥ (pressureMassMatrix Ω φ_k T *ᵥ p) = 0 := by simp [hp]
    rw [dotProduct_pressureMassMatrix_mulVec hΩ_open hΩ_bdd hT hφ p] at hdot
    have hsq_ae : (fun x ↦ (pressureExpansion φ_k T p x) ^ 2) =ᵐ[volume.restrict Ω] 0 :=
      (setIntegral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (pressureExpansion_sq_integrableOn hΩ_open hΩ_bdd hT hφ p)).mp hdot
    have hp_ae : ∀ᵐ x ∂volume.restrict Ω, pressureExpansion φ_k T p x = 0 := by
      filter_upwards [hsq_ae] with x hx; exact sq_eq_zero_iff.mp hx
    set qk : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑ i : ι_k, p (Sum.inl i) * φ_k i x
    have hqk_cont : ContinuousOn qk Ω := by
      have h : ContinuousOn (∑ i : ι_k, fun x ↦ p (Sum.inl i) * φ_k i x) Ω :=
        Finset.sum_induction (fun i x ↦ p (Sum.inl i) * φ_k i x)
          (fun f ↦ ContinuousOn f Ω) (fun _ _ hf hg ↦ hf.add hg) continuousOn_const fun i _ ↦
            continuousOn_const.mul ((hφ.continuousOn i).mono subset_closure)
      have hfun : (∑ i : ι_k, fun x ↦ p (Sum.inl i) * φ_k i x) = qk := by ext x; simp [qk]
      rwa [hfun] at h
    have hqk_elem : ∀ j : ι₀, Set.EqOn qk (fun _ ↦ -p (Sum.inr j)) (interior (T j)) := by
      intro j
      have hsub : interior (T j) ⊆ Ω := hT.interior_subset j
      have hae_eq : qk =ᵐ[volume.restrict (interior (T j))] (fun _ ↦ -p (Sum.inr j)) := by
        classical
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hp_ae,
          ae_restrict_of_ae_restrict_of_subset hsub (ae_not_mem_diff_interior hT),
          ae_restrict_mem isOpen_interior.measurableSet] with x hpx hdiff hxint
        have hsum0 : ∑ j' : ι₀, p (Sum.inr j') * (T j').indicator (fun _ ↦ (1 : ℝ)) x =
            p (Sum.inr j) := by
          rw [Finset.sum_eq_single j]
          · simp [Set.indicator_of_mem (interior_subset hxint)]
          · intro j' _ hne
            have hnotint : x ∉ interior (T j') :=
              Set.disjoint_left.mp (hT.pairwise_disjoint_interior hne.symm) hxint
            simp [Set.indicator_of_notMem (fun hmem ↦ hdiff j' ⟨hmem, hnotint⟩)]
          · intro h; exact absurd (Finset.mem_univ j) h
        have hpx' : qk x + p (Sum.inr j) = 0 := by
          simpa [qk, pressureExpansion_apply, hsum0] using hpx
        linarith
      refine MeasureTheory.Measure.eqOn_of_ae_eq hae_eq (hqk_cont.mono hsub) continuousOn_const ?_
      rw [isOpen_interior.interior_eq]; exact subset_closure
    set S : Set ℝ := Set.range (fun j : ι₀ ↦ -p (Sum.inr j))
    have hS_fin : S.Finite := Set.finite_range _
    have hmaps : Set.MapsTo qk Ω S := by
      intro x hxΩ
      by_contra hxS
      have hopen : IsOpen (Ω ∩ qk ⁻¹' Sᶜ) :=
        hqk_cont.isOpen_inter_preimage hΩ_open hS_fin.isClosed.isOpen_compl
      have hpos : 0 < volume (Ω ∩ qk ⁻¹' Sᶜ) := hopen.measure_pos volume ⟨x, hxΩ, hxS⟩
      have hsub : Ω ∩ qk ⁻¹' Sᶜ ⊆ Ω \ ⋃ j, interior (T j) := by
        intro y ⟨hyΩ, hyS⟩
        refine ⟨hyΩ, fun hyU ↦ ?_⟩
        rcases Set.mem_iUnion.mp hyU with ⟨j, hyj⟩
        exact hyS ⟨j, (hqk_elem j hyj).symm⟩
      exact hpos.ne' (le_antisymm ((measure_mono hsub).trans hT.volume_diff_iUnion_interior.le)
        zero_le)
    obtain ⟨x₀, hx₀⟩ := hΩ_conn.nonempty
    set α : ℝ := qk x₀
    have hqk_const : ∀ x ∈ Ω, qk x = α := fun x hx ↦
      hΩ_conn.isPreconnected.constant_of_mapsTo hS_fin.isDiscrete hqk_cont hmaps hx hx₀
    refine ⟨α, ?_⟩
    funext u
    cases u with
    | inl i =>
      have hdiff_zero : ∀ x ∈ Ω, ∑ i' : ι_k, (p (Sum.inl i') - α) * φ_k i' x = 0 := by
        intro x hx
        have h1 : ∑ i' : ι_k, (p (Sum.inl i') - α) * φ_k i' x =
            qk x - α * ∑ i' : ι_k, φ_k i' x := by
          simp only [qk, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
        rw [h1, hqk_const x hx, hφ.sum_eq_one hx, mul_one, sub_self]
      have hi : p (Sum.inl i) - α = 0 := congr_fun (hφ.eq_zero_of_sum_eq_zero hdiff_zero) i
      simp only [Pi.smul_apply, pressureNullVec_inl, smul_eq_mul, mul_one]; linarith
    | inr j =>
      obtain ⟨xj, hxj⟩ := hT.interior_nonempty j
      have h1 : qk xj = α := hqk_const xj (hT.interior_subset j hxj)
      have h2 : qk xj = -p (Sum.inr j) := hqk_elem j hxj
      simp only [Pi.smul_apply, pressureNullVec_inr, smul_eq_mul, mul_neg, mul_one]; linarith
  · rintro ⟨α, rfl⟩
    rw [Matrix.mulVec_smul, pressureMassMatrix_mulVec_pressureNullVec hΩ_open hΩ_bdd hT hφ,
      smul_zero]

/-- On a bounded connected open domain, the kernel of the enriched Taylor--Hood pressure mass
matrix is precisely the one-dimensional subspace spanned by `pressureNullVec`. -/
theorem ker_pressureMassMatrix_eq_span_pressureNullVec [Fintype ι_k] [Fintype ι₀]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {φ_k : ι_k → EuclideanSpace ℝ (Fin d) → ℝ}
    {T : ι₀ → Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hT : IsElementDecomposition Ω T) (hφ : IsLagrangePressureBasis Ω φ_k) :
    LinearMap.ker (pressureMassMatrix Ω φ_k T).mulVecLin =
      Submodule.span ℝ {pressureNullVec ι_k ι₀} := by
  ext p
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply,
    pressureMassMatrix_mulVec_eq_zero_iff hΩ_open hΩ_conn hΩ_bdd hT hφ,
    Submodule.mem_span_singleton]
  exact ⟨fun ⟨α, h⟩ ↦ ⟨α, h.symm⟩, fun ⟨α, h⟩ ↦ ⟨α, h.symm⟩⟩

end PressureMassMatrix

section DivergenceMatrix

variable {d : ℕ} {ι_k ι₀ ι_u : Type*}

/-- The discrete divergence matrix `B` associated with the enriched two-level pressure frame and
velocity basis divergences `divVel m = ∇ · v_m`. -/
noncomputable def divergenceMatrix
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (φ_k : ι_k → EuclideanSpace ℝ (Fin d) → ℝ)
    (T : ι₀ → Set (EuclideanSpace ℝ (Fin d))) (divVel : ι_u → EuclideanSpace ℝ (Fin d) → ℝ) :
    Matrix (ι_k ⊕ ι₀) ι_u ℝ :=
  Matrix.of fun i m ↦ -∫ x in Ω, enrichedPressureFrame φ_k T i x * divVel m x

/-- Definitional unfolding of `divergenceMatrix`. -/
theorem divergenceMatrix_def
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (φ_k : ι_k → EuclideanSpace ℝ (Fin d) → ℝ)
    (T : ι₀ → Set (EuclideanSpace ℝ (Fin d))) (divVel : ι_u → EuclideanSpace ℝ (Fin d) → ℝ) :
    divergenceMatrix Ω φ_k T divVel =
      Matrix.of fun i m ↦ -∫ x in Ω, enrichedPressureFrame φ_k T i x * divVel m x := by rfl

/-- Entrywise evaluation of `divergenceMatrix`. -/
@[simp]
theorem divergenceMatrix_apply
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (φ_k : ι_k → EuclideanSpace ℝ (Fin d) → ℝ)
    (T : ι₀ → Set (EuclideanSpace ℝ (Fin d))) (divVel : ι_u → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : ι_k ⊕ ι₀) (m : ι_u) :
    divergenceMatrix Ω φ_k T divVel i m =
      -∫ x in Ω, enrichedPressureFrame φ_k T i x * divVel m x := by rfl

/-- The continuous-pressure block `B_1` of the discrete divergence matrix. -/
noncomputable def continuousDivergenceMatrix
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (φ_k : ι_k → EuclideanSpace ℝ (Fin d) → ℝ)
    (divVel : ι_u → EuclideanSpace ℝ (Fin d) → ℝ) : Matrix ι_k ι_u ℝ :=
  Matrix.of fun i m ↦ -∫ x in Ω, φ_k i x * divVel m x

/-- Definitional unfolding of `continuousDivergenceMatrix`. -/
theorem continuousDivergenceMatrix_def
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (φ_k : ι_k → EuclideanSpace ℝ (Fin d) → ℝ)
    (divVel : ι_u → EuclideanSpace ℝ (Fin d) → ℝ) :
    continuousDivergenceMatrix Ω φ_k divVel =
      Matrix.of fun i m ↦ -∫ x in Ω, φ_k i x * divVel m x := by rfl

/-- Entrywise evaluation of `continuousDivergenceMatrix`. -/
@[simp]
theorem continuousDivergenceMatrix_apply
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (φ_k : ι_k → EuclideanSpace ℝ (Fin d) → ℝ)
    (divVel : ι_u → EuclideanSpace ℝ (Fin d) → ℝ) (i : ι_k) (m : ι_u) :
    continuousDivergenceMatrix Ω φ_k divVel i m = -∫ x in Ω, φ_k i x * divVel m x := by rfl

/-- The discontinuous-pressure block `B_0` of the discrete divergence matrix. -/
noncomputable def discontinuousDivergenceMatrix
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ι₀ → Set (EuclideanSpace ℝ (Fin d)))
    (divVel : ι_u → EuclideanSpace ℝ (Fin d) → ℝ) : Matrix ι₀ ι_u ℝ :=
  Matrix.of fun j m ↦ -∫ x in Ω, (T j).indicator (fun _ ↦ (1 : ℝ)) x * divVel m x

/-- Definitional unfolding of `discontinuousDivergenceMatrix`. -/
theorem discontinuousDivergenceMatrix_def
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ι₀ → Set (EuclideanSpace ℝ (Fin d)))
    (divVel : ι_u → EuclideanSpace ℝ (Fin d) → ℝ) :
    discontinuousDivergenceMatrix Ω T divVel =
      Matrix.of fun j m ↦ -∫ x in Ω, (T j).indicator (fun _ ↦ (1 : ℝ)) x * divVel m x := by rfl

/-- Entrywise evaluation of `discontinuousDivergenceMatrix`. -/
@[simp]
theorem discontinuousDivergenceMatrix_apply
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (T : ι₀ → Set (EuclideanSpace ℝ (Fin d)))
    (divVel : ι_u → EuclideanSpace ℝ (Fin d) → ℝ) (j : ι₀) (m : ι_u) :
    discontinuousDivergenceMatrix Ω T divVel j m =
      -∫ x in Ω, (T j).indicator (fun _ ↦ (1 : ℝ)) x * divVel m x := by rfl

/-- The discrete divergence matrix partitions by rows into its continuous and discontinuous
blocks `B = [B_1; B_0]`. -/
theorem divergenceMatrix_eq_fromRows
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (φ_k : ι_k → EuclideanSpace ℝ (Fin d) → ℝ)
    (T : ι₀ → Set (EuclideanSpace ℝ (Fin d))) (divVel : ι_u → EuclideanSpace ℝ (Fin d) → ℝ) :
    divergenceMatrix Ω φ_k T divVel =
      Matrix.fromRows (continuousDivergenceMatrix Ω φ_k divVel)
        (discontinuousDivergenceMatrix Ω T divVel) := by
  ext i m; cases i <;> simp

private theorem enrichedPressureFrame_mul_div_integrableOn [Fintype ι_k]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {φ_k : ι_k → EuclideanSpace ℝ (Fin d) → ℝ}
    {T : ι₀ → Set (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hT : IsElementDecomposition Ω T) (hφ : IsLagrangePressureBasis Ω φ_k)
    (hg : IntegrableOn g Ω volume) (i : ι_k ⊕ ι₀) :
    IntegrableOn (fun x ↦ enrichedPressureFrame φ_k T i x * g x) Ω volume := by
  obtain ⟨C, hC⟩ := enrichedPressureFrame_exists_bound hΩ_open hΩ_bdd hφ i
  exact hg.bdd_mul (enrichedPressureFrame_aestronglyMeasurable hΩ_open hT hφ i) hC

/-- The canonical null vector satisfies `Bᵀ k = 0` for the enriched discrete divergence matrix. -/
theorem divergenceMatrix_transpose_mulVec_pressureNullVec [Fintype ι_k] [Fintype ι₀]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {φ_k : ι_k → EuclideanSpace ℝ (Fin d) → ℝ}
    {T : ι₀ → Set (EuclideanSpace ℝ (Fin d))} {divVel : ι_u → EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hT : IsElementDecomposition Ω T) (hφ : IsLagrangePressureBasis Ω φ_k)
    (hdiv : ∀ m : ι_u, IntegrableOn (divVel m) Ω volume) :
    (divergenceMatrix Ω φ_k T divVel)ᵀ *ᵥ pressureNullVec ι_k ι₀ = 0 := by
  ext m
  have hint : ∀ i : ι_k ⊕ ι₀,
      IntegrableOn (fun x ↦ (pressureNullVec ι_k ι₀ i * enrichedPressureFrame φ_k T i x) *
        divVel m x) Ω volume := fun i ↦
    ((enrichedPressureFrame_mul_div_integrableOn hΩ_open hΩ_bdd hT hφ (hdiv m) i).const_mul
      (pressureNullVec ι_k ι₀ i)).congr (Filter.Eventually.of_forall fun _ ↦ by ring)
  have hzero : (fun x ↦ pressureExpansion φ_k T (pressureNullVec ι_k ι₀) x * divVel m x)
      =ᵐ[volume.restrict Ω] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [pressureExpansion_pressureNullVec_ae_zero hΩ_open hT hφ] with x hx
    rw [hx, zero_mul]
  calc
    ((divergenceMatrix Ω φ_k T divVel)ᵀ *ᵥ pressureNullVec ι_k ι₀) m
      = ∑ i : ι_k ⊕ ι₀, (-∫ x in Ω, enrichedPressureFrame φ_k T i x * divVel m x) *
          pressureNullVec ι_k ι₀ i := by simp [Matrix.mulVec, dotProduct]
    _ = -∑ i : ι_k ⊕ ι₀, ∫ x in Ω,
          (pressureNullVec ι_k ι₀ i * enrichedPressureFrame φ_k T i x) * divVel m x := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [neg_mul, neg_inj, mul_comm, ← integral_const_mul]
          congr 1; ext x; ring
    _ = -∫ x in Ω, ∑ i : ι_k ⊕ ι₀,
          (pressureNullVec ι_k ι₀ i * enrichedPressureFrame φ_k T i x) * divVel m x := by
          rw [integral_finsetSum Finset.univ fun i _ ↦ hint i]
    _ = -∫ x in Ω, pressureExpansion φ_k T (pressureNullVec ι_k ι₀) x * divVel m x := by
          congr 1; congr 1; ext x; rw [pressureExpansion_eq_sum, Finset.sum_mul]
    _ = 0 := by rw [integral_congr_ae hzero, integral_zero, neg_zero]

/-- The canonical null vector belongs to `ker Bᵀ` for the enriched discrete divergence matrix. -/
theorem pressureNullVec_mem_ker_divergenceMatrix_transpose [Fintype ι_k] [Fintype ι₀]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {φ_k : ι_k → EuclideanSpace ℝ (Fin d) → ℝ}
    {T : ι₀ → Set (EuclideanSpace ℝ (Fin d))} {divVel : ι_u → EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hT : IsElementDecomposition Ω T) (hφ : IsLagrangePressureBasis Ω φ_k)
    (hdiv : ∀ m : ι_u, IntegrableOn (divVel m) Ω volume) :
    pressureNullVec ι_k ι₀ ∈ LinearMap.ker (divergenceMatrix Ω φ_k T divVel)ᵀ.mulVecLin := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  exact divergenceMatrix_transpose_mulVec_pressureNullVec hΩ_open hΩ_bdd hT hφ hdiv

/-- For enclosed flows (where every velocity basis function has zero net divergence over `Ω`),
both the constant continuous-pressure vector and the constant discontinuous-pressure vector lie in
`ker Bᵀ`. -/
theorem enclosedFlow_twoDim_ker_divergenceMatrix_transpose [Fintype ι_k] [Fintype ι₀]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {φ_k : ι_k → EuclideanSpace ℝ (Fin d) → ℝ}
    {T : ι₀ → Set (EuclideanSpace ℝ (Fin d))} {divVel : ι_u → EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hT : IsElementDecomposition Ω T) (hφ : IsLagrangePressureBasis Ω φ_k)
    (hdiv : ∀ m : ι_u, IntegrableOn (divVel m) Ω volume)
    (henclosed : ∀ m : ι_u, ∫ x in Ω, divVel m x = 0) :
    Sum.elim (fun _ : ι_k ↦ (1 : ℝ)) (fun _ : ι₀ ↦ (0 : ℝ)) ∈
        LinearMap.ker (divergenceMatrix Ω φ_k T divVel)ᵀ.mulVecLin ∧
      Sum.elim (fun _ : ι_k ↦ (0 : ℝ)) (fun _ : ι₀ ↦ (1 : ℝ)) ∈
        LinearMap.ker (divergenceMatrix Ω φ_k T divVel)ᵀ.mulVecLin := by
  constructor
  · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext m
    have hint : ∀ i : ι_k, IntegrableOn (fun x ↦ φ_k i x * divVel m x) Ω volume := fun i ↦
      enrichedPressureFrame_mul_div_integrableOn hΩ_open hΩ_bdd hT hφ (hdiv m) (Sum.inl i)
    have hcongr : ∫ x in Ω, (∑ i : ι_k, φ_k i x) * divVel m x = ∫ x in Ω, divVel m x :=
      setIntegral_congr_fun hΩ_open.measurableSet fun x hx ↦ by rw [hφ.sum_eq_one hx, one_mul]
    calc
      ((divergenceMatrix Ω φ_k T divVel)ᵀ *ᵥ
          Sum.elim (fun _ : ι_k ↦ (1 : ℝ)) (fun _ : ι₀ ↦ (0 : ℝ))) m
        = ∑ i : ι_k, -∫ x in Ω, φ_k i x * divVel m x := by
            simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      _ = -∑ i : ι_k, ∫ x in Ω, φ_k i x * divVel m x := by rw [Finset.sum_neg_distrib]
      _ = -∫ x in Ω, ∑ i : ι_k, φ_k i x * divVel m x := by
            rw [integral_finsetSum Finset.univ fun i _ ↦ hint i]
      _ = -∫ x in Ω, (∑ i : ι_k, φ_k i x) * divVel m x := by
            congr 1; congr 1; ext x; rw [Finset.sum_mul]
      _ = 0 := by rw [hcongr, henclosed m, neg_zero]
  · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    ext m
    have hint : ∀ j : ι₀,
        IntegrableOn (fun x ↦ (T j).indicator (fun _ ↦ (1 : ℝ)) x * divVel m x) Ω volume :=
      fun j ↦ enrichedPressureFrame_mul_div_integrableOn hΩ_open hΩ_bdd hT hφ (hdiv m) (Sum.inr j)
    have hae : (fun x ↦ (∑ j : ι₀, (T j).indicator (fun _ ↦ (1 : ℝ)) x) * divVel m x)
        =ᵐ[volume.restrict Ω] divVel m := by
      filter_upwards [sum_indicator_ae_one hΩ_open hT] with x hx; rw [hx, one_mul]
    calc
      ((divergenceMatrix Ω φ_k T divVel)ᵀ *ᵥ
          Sum.elim (fun _ : ι_k ↦ (0 : ℝ)) (fun _ : ι₀ ↦ (1 : ℝ))) m
        = ∑ j : ι₀, -∫ x in Ω, (T j).indicator (fun _ ↦ (1 : ℝ)) x * divVel m x := by
            simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      _ = -∑ j : ι₀, ∫ x in Ω, (T j).indicator (fun _ ↦ (1 : ℝ)) x * divVel m x := by
            rw [Finset.sum_neg_distrib]
      _ = -∫ x in Ω, ∑ j : ι₀, (T j).indicator (fun _ ↦ (1 : ℝ)) x * divVel m x := by
            rw [integral_finsetSum Finset.univ fun j _ ↦ hint j]
      _ = -∫ x in Ω, (∑ j : ι₀, (T j).indicator (fun _ ↦ (1 : ℝ)) x) * divVel m x := by
            congr 1; congr 1; ext x; rw [Finset.sum_mul]
      _ = 0 := by rw [integral_congr_ae hae, henclosed m, neg_zero]

/-- Each entry of `B_0 u` equals the negated element integral of the discrete velocity
divergence over `T_j`. -/
theorem discontinuousDivergenceMatrix_mulVec_apply [Fintype ι_u]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ι₀ → Set (EuclideanSpace ℝ (Fin d))}
    {divVel : ι_u → EuclideanSpace ℝ (Fin d) → ℝ}
    (hT : IsElementDecomposition Ω T) (hdiv : ∀ m : ι_u, IntegrableOn (divVel m) Ω volume)
    (u : ι_u → ℝ) (j : ι₀) :
    (discontinuousDivergenceMatrix Ω T divVel *ᵥ u) j =
      -∫ x in T j, ∑ m : ι_u, u m * divVel m x := by
  have hdiv_T : ∀ m : ι_u, IntegrableOn (fun x ↦ u m * divVel m x) (T j) volume := fun m ↦
    (((hdiv m).mono_set Set.inter_subset_left).congr_set_ae
      (inter_element_ae_eq_element hT j).symm).const_mul (u m)
  have hterm : ∀ m : ι_u,
      ∫ x in Ω, (T j).indicator (fun _ ↦ (1 : ℝ)) x * divVel m x = ∫ x in T j, divVel m x := by
    intro m
    have hind : (fun x ↦ (T j).indicator (fun _ ↦ (1 : ℝ)) x * divVel m x) =
        (T j).indicator (divVel m) := by ext x; by_cases hx : x ∈ T j <;> simp [hx]
    rw [hind, setIntegral_indicator (hT.measurableSet j),
      setIntegral_congr_set (inter_element_ae_eq_element hT j)]
  calc
    (discontinuousDivergenceMatrix Ω T divVel *ᵥ u) j
      = ∑ m : ι_u, (-∫ x in Ω, (T j).indicator (fun _ ↦ (1 : ℝ)) x * divVel m x) * u m := by
          simp [Matrix.mulVec, dotProduct]
    _ = -∑ m : ι_u, ∫ x in T j, u m * divVel m x := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [hterm m, neg_mul, neg_inj, mul_comm, ← integral_const_mul]
    _ = -∫ x in T j, ∑ m : ι_u, u m * divVel m x := by
          rw [integral_finsetSum Finset.univ fun m _ ↦ hdiv_T m]

/-- Local incompressibility identity: the squared Euclidean norm of `B_0 u` equals the sum over
all elements of the squared elementwise divergence integrals. -/
theorem norm_sq_discontinuousDivergenceMatrix_mulVec [Fintype ι₀] [Fintype ι_u]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {T : ι₀ → Set (EuclideanSpace ℝ (Fin d))}
    {divVel : ι_u → EuclideanSpace ℝ (Fin d) → ℝ}
    (hT : IsElementDecomposition Ω T) (hdiv : ∀ m : ι_u, IntegrableOn (divVel m) Ω volume)
    (u : ι_u → ℝ) :
    ‖WithLp.toLp 2 (discontinuousDivergenceMatrix Ω T divVel *ᵥ u)‖ ^ 2 =
      ∑ j : ι₀, (∫ x in T j, ∑ m : ι_u, u m * divVel m x) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [discontinuousDivergenceMatrix_mulVec_apply hT hdiv u j,
    Real.norm_eq_abs, abs_neg, sq_abs]

end DivergenceMatrix

section SaddlePoint

variable {ι_u ι_p : Type*}

/-- The Stokes saddle-point block matrix `[[A, Bᵀ], [B, 0]]`. -/
def stokesSaddleMatrix (A : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ) :
    Matrix (ι_u ⊕ ι_p) (ι_u ⊕ ι_p) ℝ :=
  Matrix.fromBlocks A Bᵀ B 0

/-- Definitional unfolding of `stokesSaddleMatrix`. -/
theorem stokesSaddleMatrix_def (A : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ) :
    stokesSaddleMatrix A B = Matrix.fromBlocks A Bᵀ B 0 := by rfl

/-- Top-left block entry of `stokesSaddleMatrix`. -/
@[simp]
theorem stokesSaddleMatrix_inl_inl (A : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ) (i j : ι_u) :
    stokesSaddleMatrix A B (Sum.inl i) (Sum.inl j) = A i j := by rfl

/-- Top-right block entry of `stokesSaddleMatrix`. -/
@[simp]
theorem stokesSaddleMatrix_inl_inr (A : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ)
    (i : ι_u) (j : ι_p) :
    stokesSaddleMatrix A B (Sum.inl i) (Sum.inr j) = B j i := by rfl

/-- Bottom-left block entry of `stokesSaddleMatrix`. -/
@[simp]
theorem stokesSaddleMatrix_inr_inl (A : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ)
    (i : ι_p) (j : ι_u) :
    stokesSaddleMatrix A B (Sum.inr i) (Sum.inl j) = B i j := by rfl

/-- Bottom-right block entry of `stokesSaddleMatrix`. -/
@[simp]
theorem stokesSaddleMatrix_inr_inr (A : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ) (i j : ι_p) :
    stokesSaddleMatrix A B (Sum.inr i) (Sum.inr j) = 0 := by rfl

/-- The block diagonal preconditioner `[[M, 0], [0, M_S]]` for the Stokes saddle-point system. -/
def stokesBlockPrecond (M : Matrix ι_u ι_u ℝ) (M_S : Matrix ι_p ι_p ℝ) :
    Matrix (ι_u ⊕ ι_p) (ι_u ⊕ ι_p) ℝ :=
  Matrix.fromBlocks M 0 0 M_S

/-- Definitional unfolding of `stokesBlockPrecond`. -/
theorem stokesBlockPrecond_def (M : Matrix ι_u ι_u ℝ) (M_S : Matrix ι_p ι_p ℝ) :
    stokesBlockPrecond M M_S = Matrix.fromBlocks M 0 0 M_S := by rfl

/-- Top-left block entry of `stokesBlockPrecond`. -/
@[simp]
theorem stokesBlockPrecond_inl_inl (M : Matrix ι_u ι_u ℝ) (M_S : Matrix ι_p ι_p ℝ) (i j : ι_u) :
    stokesBlockPrecond M M_S (Sum.inl i) (Sum.inl j) = M i j := by rfl

/-- Top-right block entry of `stokesBlockPrecond`. -/
@[simp]
theorem stokesBlockPrecond_inl_inr (M : Matrix ι_u ι_u ℝ) (M_S : Matrix ι_p ι_p ℝ)
    (i : ι_u) (j : ι_p) :
    stokesBlockPrecond M M_S (Sum.inl i) (Sum.inr j) = 0 := by rfl

/-- Bottom-left block entry of `stokesBlockPrecond`. -/
@[simp]
theorem stokesBlockPrecond_inr_inl (M : Matrix ι_u ι_u ℝ) (M_S : Matrix ι_p ι_p ℝ)
    (i : ι_p) (j : ι_u) :
    stokesBlockPrecond M M_S (Sum.inr i) (Sum.inl j) = 0 := by rfl

/-- Bottom-right block entry of `stokesBlockPrecond`. -/
@[simp]
theorem stokesBlockPrecond_inr_inr (M : Matrix ι_u ι_u ℝ) (M_S : Matrix ι_p ι_p ℝ) (i j : ι_p) :
    stokesBlockPrecond M M_S (Sum.inr i) (Sum.inr j) = M_S i j := by rfl

/-- Embedding of a pressure null vector `k` as the saddle-point vector `[0, k]ᵀ`. -/
def saddleNullVec (k : ι_p → ℝ) : ι_u ⊕ ι_p → ℝ :=
  Sum.elim (0 : ι_u → ℝ) k

/-- Definitional unfolding of `saddleNullVec`. -/
theorem saddleNullVec_def (k : ι_p → ℝ) :
    saddleNullVec (ι_u := ι_u) k = Sum.elim (0 : ι_u → ℝ) k := by rfl

/-- Velocity-block entry of `saddleNullVec`. -/
@[simp]
theorem saddleNullVec_inl (k : ι_p → ℝ) (i : ι_u) :
    saddleNullVec (ι_u := ι_u) k (Sum.inl i) = 0 := by rfl

/-- Pressure-block entry of `saddleNullVec`. -/
@[simp]
theorem saddleNullVec_inr (k : ι_p → ℝ) (j : ι_p) :
    saddleNullVec (ι_u := ι_u) k (Sum.inr j) = k j := by rfl

/-- Any vector in `ker Bᵀ` lifts via `[0, k]ᵀ` into the kernel of the Stokes saddle-point
matrix. -/
theorem stokesSaddleMatrix_mulVec_saddleNullVec [Fintype ι_u] [Fintype ι_p]
    (A : Matrix ι_u ι_u ℝ) (B : Matrix ι_p ι_u ℝ) (k : ι_p → ℝ) (hk : Bᵀ *ᵥ k = 0) :
    stokesSaddleMatrix A B *ᵥ saddleNullVec k = 0 := by
  rw [stokesSaddleMatrix_def, saddleNullVec_def, Matrix.fromBlocks_mulVec]
  ext x; cases x <;> simp [hk]

/-- Any vector in `ker M_S` lifts via `[0, k]ᵀ` into the kernel of the block diagonal
preconditioner. -/
theorem stokesBlockPrecond_mulVec_saddleNullVec [Fintype ι_u] [Fintype ι_p]
    (M : Matrix ι_u ι_u ℝ) (M_S : Matrix ι_p ι_p ℝ) (k : ι_p → ℝ) (hk : M_S *ᵥ k = 0) :
    stokesBlockPrecond M M_S *ᵥ saddleNullVec k = 0 := by
  rw [stokesBlockPrecond_def, saddleNullVec_def, Matrix.fromBlocks_mulVec]
  ext x; cases x <;> simp [hk]

/-- If the velocity block `M` is positive definite and the pressure block `M_S` is positive
semidefinite with kernel spanned by `k`, then the block diagonal preconditioner is positive
semidefinite with kernel spanned by `[0, k]ᵀ`. -/
theorem stokesBlockPrecond_posSemidef_and_ker [Fintype ι_u] [Fintype ι_p]
    {M : Matrix ι_u ι_u ℝ} {M_S : Matrix ι_p ι_p ℝ} {k : ι_p → ℝ}
    (hM : M.PosDef) (hMS : M_S.PosSemidef)
    (hker : LinearMap.ker M_S.mulVecLin = Submodule.span ℝ {k}) :
    (stokesBlockPrecond M M_S).PosSemidef ∧
      LinearMap.ker (stokesBlockPrecond M M_S).mulVecLin =
        Submodule.span ℝ {saddleNullVec (ι_u := ι_u) k} := by
  constructor
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · rw [stokesBlockPrecond_def, Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose,
        Matrix.conjTranspose_zero, Matrix.conjTranspose_zero, hM.posSemidef.isHermitian,
        hMS.isHermitian]
    · simp only [star_trivial]
      have hx : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by ext a; cases a <;> rfl
      rw [hx, stokesBlockPrecond_def, Matrix.fromBlocks_mulVec]
      simp only [Matrix.zero_mulVec, add_zero, zero_add, dotProduct, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr]
      have h1 : 0 ≤ (x ∘ Sum.inl) ⬝ᵥ (M *ᵥ (x ∘ Sum.inl)) := by
        simpa [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
      have h2 : 0 ≤ (x ∘ Sum.inr) ⬝ᵥ (M_S *ᵥ (x ∘ Sum.inr)) := by
        simpa [star_trivial] using hMS.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
      exact add_nonneg h1 h2
  · ext x
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
    have hx : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by ext a; cases a <;> rfl
    constructor
    · intro h0
      rw [hx, stokesBlockPrecond_def, Matrix.fromBlocks_mulVec] at h0
      have hMu : M *ᵥ (x ∘ Sum.inl) = 0 := by ext i; simpa using congr_fun h0 (Sum.inl i)
      have hMSp : M_S *ᵥ (x ∘ Sum.inr) = 0 := by ext j; simpa using congr_fun h0 (Sum.inr j)
      have hu : x ∘ Sum.inl = 0 := by
        by_contra hne
        have hpos := hM.dotProduct_mulVec_pos hne
        simp [hMu] at hpos
      have hp : x ∘ Sum.inr ∈ Submodule.span ℝ {k} := by
        rw [← hker, LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hMSp
      obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp hp
      refine ⟨α, ?_⟩
      ext a
      cases a with
      | inl i =>
        have hi : x (Sum.inl i) = 0 := congr_fun hu i
        simp [hi]
      | inr j => simpa using congr_fun hα j
    · rintro ⟨α, rfl⟩
      have hk : M_S *ᵥ k = 0 := by
        have hmem : k ∈ LinearMap.ker M_S.mulVecLin := by
          rw [hker]; exact Submodule.subset_span (Set.mem_singleton k)
        simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hmem
      rw [Matrix.mulVec_smul, stokesBlockPrecond_mulVec_saddleNullVec M M_S k hk, smul_zero]

end SaddlePoint

end Papers.arxiv_2303_10233

end

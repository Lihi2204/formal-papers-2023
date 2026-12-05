module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muzaffar M. Rahmatullaev, Obid Sh.
   Karshiboev, "The phase transition for the three-state SOS model with one-level competing
   interactions on the binary tree", arXiv:2307.02235 (v1), https://arxiv.org/abs/2307.02235.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02235.CayleyTree
public import PaperLib.Analysis.GibbsMeasuresAs.FreeEnergy
public import PaperLib.Probability.StatisticalMechanics.GibbsExistence

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Instances.Discrete

/-!
# Three-State SOS Hamiltonian and DLR Local Specification

This module formalizes the three-state SOS Hamiltonian, finite-volume Gibbs specification
(Sections 2–3, eqs. `\eqref{eq1}`–`\eqref{eq3}`), bridges to `MeasureTheory.gibbsPartition` and
`MeasureTheory.gibbsMeasure`, and the canonical DLR finite-volume Markov kernel specification on
the binary tree (`arXiv:2307.02235v1`):

1. **Finite-volume Hamiltonians** (`internalHamiltonian`, `conditionalHamiltonian`,
   `fullConditionalHamiltonian`): formalizes eq. `\eqref{eq2}` together with the full DLR
   conditional energy of eq. `\eqref{eq1}` (including one-level next-nearest-neighbor boundary
   couplings), and proves exact coincidence `fullConditionalHamiltonian_ball_eq` on every ball
   `ball k n` (because one-level pairs preserve vertex depth).
2. **Partition functions, Gibbs probabilities, and `FreeEnergy` bridges**: formalizes
   `finiteVolumePartitionFunction` (`\eqref{eq3}`), `finiteVolumeGibbsProb`, their full-DLR
   counterparts `fullPartitionFunction` and `fullFiniteVolumeGibbsProb`, and exact identifications
   with `MeasureTheory.gibbsPartition` and `MeasureTheory.gibbsMeasure` over counting measure.
3. **Canonical DLR local specification (`sosVolKernel`)**: constructs the finite-volume Markov
   kernel specification on `BinaryTreeVertex → SOSState`, proves `IsBoundaryOnlyVolKernel` and
   `IsFellerVolKernel`, and establishes explicit finite-sum integration `integral_sosVolKernel`.

## Main declarations

- `internalHamiltonian`, `conditionalHamiltonian`, `fullConditionalHamiltonian`,
  `fullConditionalHamiltonian_ball_eq`, `boundaryNeighbors`.
- `finiteVolumeHamiltonian`, `finiteVolumePartitionFunction`, `fullPartitionFunction`,
  `finiteVolumeGibbsProb`, `fullFiniteVolumeGibbsProb`,
  `finiteVolumePartitionFunction_eq_gibbsPartition`,
  `finiteVolumeGibbsProb_eq_gibbsMeasure_singleton`.
- `extendZero`, `sosVolKernel`, `instIsMarkovKernelSosVolKernel`,
  `isBoundaryOnlyVolKernel_sosVolKernel`, `integral_sosVolKernel`, `isFellerVolKernel_sosVolKernel`.

## Source correspondence

- Section 2 (`\eqref{eq1}`) and Section 3 (`\label{recur}`, eqs. `\eqref{eq2}`–`\eqref{eq3}`):
  `internalHamiltonian`, `conditionalHamiltonian`, `fullConditionalHamiltonian`,
  `finiteVolumePartitionFunction`, `finiteVolumeGibbsProb`, `sosVolKernel`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2307_02235

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

section Hamiltonians

public section

/-- Finite boundary neighborhood of `Λ` consisting of all nearest neighbors and one-level
next-nearest-neighbors of vertices in `Λ` that lie outside `Λ`. -/
def boundaryNeighbors (k : ℕ) (Λ : Finset (SemiInfiniteCayleyVertex k)) :
    Finset (SemiInfiniteCayleyVertex k) :=
  (Λ.biUnion finsetNeighbors ∪ Λ.biUnion (finsetOneLevelNeighbors k)) \ Λ

theorem mem_boundaryNeighbors_iff {k : ℕ} {Λ : Finset (SemiInfiniteCayleyVertex k)}
    {y : SemiInfiniteCayleyVertex k} :
    y ∈ boundaryNeighbors k Λ ↔
      y ∉ Λ ∧ ∃ x ∈ Λ, IsNearestNeighbor k x y ∨ IsOneLevelSecondNeighbor k x y := by
  simp only [boundaryNeighbors, mem_sdiff, mem_union, mem_biUnion, mem_finsetNeighbors_iff,
    mem_finsetOneLevelNeighbors_iff]
  constructor
  · rintro ⟨⟨x, hx, h⟩ | ⟨x, hx, h⟩, hy⟩
    · exact ⟨hy, x, hx, Or.inl h⟩
    · exact ⟨hy, x, hx, Or.inr h⟩
  · rintro ⟨hy, x, hx, h | h⟩
    · exact ⟨Or.inl ⟨x, hx, h⟩, hy⟩
    · exact ⟨Or.inr ⟨x, hx, h⟩, hy⟩

/-- Internal interaction energy of `σ : Λ → SOSState` within finite volume `Λ` (nearest-neighbor
and one-level next-nearest-neighbor terms inside `Λ`). -/
noncomputable def internalHamiltonian (k : ℕ) (J J₁ : ℝ)
    (Λ : Finset (SemiInfiniteCayleyVertex k)) (σ : Λ → SOSState) : ℝ :=
  let ext : SemiInfiniteCayleyVertex k → SOSState :=
    fun x ↦ if hx : x ∈ Λ then σ ⟨x, hx⟩ else 0;
  -(J / 2) * (∑ p ∈ Λ ×ˢ Λ with IsNearestNeighbor k p.1 p.2, spinDiff (ext p.1) (ext p.2))
    - (J₁ / 2) *
        (∑ p ∈ Λ ×ˢ Λ with IsOneLevelSecondNeighbor k p.1 p.2, spinDiff (ext p.1) (ext p.2))

theorem internalHamiltonian_def (k : ℕ) (J J₁ : ℝ)
    (Λ : Finset (SemiInfiniteCayleyVertex k)) (σ : Λ → SOSState) :
    internalHamiltonian k J J₁ Λ σ =
      let ext : SemiInfiniteCayleyVertex k → SOSState :=
        fun x ↦ if hx : x ∈ Λ then σ ⟨x, hx⟩ else 0;
      -(J / 2) * (∑ p ∈ Λ ×ˢ Λ with IsNearestNeighbor k p.1 p.2, spinDiff (ext p.1) (ext p.2))
        - (J₁ / 2) *
            (∑ p ∈ Λ ×ˢ Λ with IsOneLevelSecondNeighbor k p.1 p.2,
              spinDiff (ext p.1) (ext p.2)) := by
  rw [internalHamiltonian]

/-- Conditional finite-volume Hamiltonian `H(σ(Λ) | σ̄(V \ Λ))` (eq. `\eqref{eq2}`) on a finite
volume `Λ ⊂ V` with exterior boundary configuration `σBar`, nearest-neighbor coupling `J`, and
one-level next-nearest-neighbor coupling `J₁`. -/
noncomputable def conditionalHamiltonian (k : ℕ) (J J₁ : ℝ)
    (Λ : Finset (SemiInfiniteCayleyVertex k))
    (σ : Λ → SOSState) (σBar : SemiInfiniteCayleyVertex k → SOSState) : ℝ :=
  let ext : SemiInfiniteCayleyVertex k → SOSState :=
    fun x ↦ if hx : x ∈ Λ then σ ⟨x, hx⟩ else σBar x;
  -(J / 2) * (∑ p ∈ Λ ×ˢ Λ with IsNearestNeighbor k p.1 p.2, spinDiff (ext p.1) (ext p.2))
    - (J₁ / 2) *
        (∑ p ∈ Λ ×ˢ Λ with IsOneLevelSecondNeighbor k p.1 p.2, spinDiff (ext p.1) (ext p.2))
    - J * (∑ x ∈ Λ, ∑ y ∈ (finsetNeighbors x).filter (fun y ↦ y ∉ Λ), spinDiff (ext x) (σBar y))

theorem conditionalHamiltonian_def (k : ℕ) (J J₁ : ℝ)
    (Λ : Finset (SemiInfiniteCayleyVertex k))
    (σ : Λ → SOSState) (σBar : SemiInfiniteCayleyVertex k → SOSState) :
    conditionalHamiltonian k J J₁ Λ σ σBar =
      let ext : SemiInfiniteCayleyVertex k → SOSState :=
        fun x ↦ if hx : x ∈ Λ then σ ⟨x, hx⟩ else σBar x;
      -(J / 2) * (∑ p ∈ Λ ×ˢ Λ with IsNearestNeighbor k p.1 p.2, spinDiff (ext p.1) (ext p.2))
        - (J₁ / 2) *
            (∑ p ∈ Λ ×ˢ Λ with IsOneLevelSecondNeighbor k p.1 p.2,
              spinDiff (ext p.1) (ext p.2))
        - J * (∑ x ∈ Λ, ∑ y ∈ (finsetNeighbors x).filter (fun y ↦ y ∉ Λ),
            spinDiff (ext x) (σBar y)) := by
  rw [conditionalHamiltonian]

theorem conditionalHamiltonian_eq_internalHamiltonian_sub (k : ℕ) (J J₁ : ℝ)
    (Λ : Finset (SemiInfiniteCayleyVertex k))
    (σ : Λ → SOSState) (σBar : SemiInfiniteCayleyVertex k → SOSState) :
    conditionalHamiltonian k J J₁ Λ σ σBar =
      internalHamiltonian k J J₁ Λ σ -
        J * (∑ x ∈ Λ, ∑ y ∈ (finsetNeighbors x).filter (fun y ↦ y ∉ Λ),
          spinDiff (if hx : x ∈ Λ then σ ⟨x, hx⟩ else 0) (σBar y)) := by
  rw [conditionalHamiltonian_def, internalHamiltonian_def]
  dsimp only
  have h1 :
      (∑ p ∈ Λ ×ˢ Λ with IsNearestNeighbor k p.1 p.2,
          spinDiff (if hx : p.1 ∈ Λ then σ ⟨p.1, hx⟩ else σBar p.1)
            (if hy : p.2 ∈ Λ then σ ⟨p.2, hy⟩ else σBar p.2)) =
        (∑ p ∈ Λ ×ˢ Λ with IsNearestNeighbor k p.1 p.2,
          spinDiff (if hx : p.1 ∈ Λ then σ ⟨p.1, hx⟩ else 0)
            (if hy : p.2 ∈ Λ then σ ⟨p.2, hy⟩ else 0)) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [mem_filter, mem_product] at hp
    simp only [hp.1.1, hp.1.2, ↓reduceDIte]
  have h2 :
      (∑ p ∈ Λ ×ˢ Λ with IsOneLevelSecondNeighbor k p.1 p.2,
          spinDiff (if hx : p.1 ∈ Λ then σ ⟨p.1, hx⟩ else σBar p.1)
            (if hy : p.2 ∈ Λ then σ ⟨p.2, hy⟩ else σBar p.2)) =
        (∑ p ∈ Λ ×ˢ Λ with IsOneLevelSecondNeighbor k p.1 p.2,
          spinDiff (if hx : p.1 ∈ Λ then σ ⟨p.1, hx⟩ else 0)
            (if hy : p.2 ∈ Λ then σ ⟨p.2, hy⟩ else 0)) := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [mem_filter, mem_product] at hp
    simp only [hp.1.1, hp.1.2, ↓reduceDIte]
  have h3 :
      (∑ x ∈ Λ, ∑ y ∈ (finsetNeighbors x).filter (fun y ↦ y ∉ Λ),
          spinDiff (if hx : x ∈ Λ then σ ⟨x, hx⟩ else σBar x) (σBar y)) =
        (∑ x ∈ Λ, ∑ y ∈ (finsetNeighbors x).filter (fun y ↦ y ∉ Λ),
          spinDiff (if hx : x ∈ Λ then σ ⟨x, hx⟩ else 0) (σBar y)) := by
    refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [hx, ↓reduceDIte]
  rw [h1, h2, h3]

/-- Full DLR conditional Hamiltonian for the SOS Hamiltonian `\eqref{eq1}` on an arbitrary finite
volume `Λ`, including one-level next-nearest-neighbor interactions across `Λ \ V`. On any ball
`ball k n`, this coincides identically with `conditionalHamiltonian` (`\eqref{eq2}`). -/
noncomputable def fullConditionalHamiltonian (k : ℕ) (J J₁ : ℝ)
    (Λ : Finset (SemiInfiniteCayleyVertex k))
    (σ : Λ → SOSState) (σBar : SemiInfiniteCayleyVertex k → SOSState) : ℝ :=
  conditionalHamiltonian k J J₁ Λ σ σBar -
    J₁ * (∑ x ∈ Λ, ∑ y ∈ (finsetOneLevelNeighbors k x).filter (fun y ↦ y ∉ Λ),
      spinDiff (if hx : x ∈ Λ then σ ⟨x, hx⟩ else 0) (σBar y))

theorem fullConditionalHamiltonian_def (k : ℕ) (J J₁ : ℝ)
    (Λ : Finset (SemiInfiniteCayleyVertex k))
    (σ : Λ → SOSState) (σBar : SemiInfiniteCayleyVertex k → SOSState) :
    fullConditionalHamiltonian k J J₁ Λ σ σBar =
      conditionalHamiltonian k J J₁ Λ σ σBar -
        J₁ * (∑ x ∈ Λ, ∑ y ∈ (finsetOneLevelNeighbors k x).filter (fun y ↦ y ∉ Λ),
          spinDiff (if hx : x ∈ Λ then σ ⟨x, hx⟩ else 0) (σBar y)) := by
  rw [fullConditionalHamiltonian]

theorem fullConditionalHamiltonian_eq_internalHamiltonian_sub (k : ℕ) (J J₁ : ℝ)
    (Λ : Finset (SemiInfiniteCayleyVertex k))
    (σ : Λ → SOSState) (σBar : SemiInfiniteCayleyVertex k → SOSState) :
    fullConditionalHamiltonian k J J₁ Λ σ σBar =
      internalHamiltonian k J J₁ Λ σ -
        J * (∑ x ∈ Λ, ∑ y ∈ (finsetNeighbors x).filter (fun y ↦ y ∉ Λ),
          spinDiff (if hx : x ∈ Λ then σ ⟨x, hx⟩ else 0) (σBar y)) -
        J₁ * (∑ x ∈ Λ, ∑ y ∈ (finsetOneLevelNeighbors k x).filter (fun y ↦ y ∉ Λ),
          spinDiff (if hx : x ∈ Λ then σ ⟨x, hx⟩ else 0) (σBar y)) := by
  rw [fullConditionalHamiltonian_def, conditionalHamiltonian_eq_internalHamiltonian_sub]

/-- On every ball `ball k n`, `fullConditionalHamiltonian` equals `conditionalHamiltonian`
(eq. `\eqref{eq2}`), because one-level neighbors have identical vertex depth. -/
theorem fullConditionalHamiltonian_ball_eq (k : ℕ) (J J₁ : ℝ) (n : ℕ)
    (σ : ball k n → SOSState) (σBar : SemiInfiniteCayleyVertex k → SOSState) :
    fullConditionalHamiltonian k J J₁ (ball k n) σ σBar =
      conditionalHamiltonian k J J₁ (ball k n) σ σBar := by
  rw [fullConditionalHamiltonian_def]
  have hzero :
      (∑ x ∈ ball k n, ∑ y ∈ (finsetOneLevelNeighbors k x).filter (fun y ↦ y ∉ ball k n),
        spinDiff (if hx : x ∈ ball k n then σ ⟨x, hx⟩ else 0) (σBar y)) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y hy ↦ ?_
    simp only [mem_filter, mem_finsetOneLevelNeighbors_iff] at hy
    exact absurd (isOneLevelSecondNeighbor_mem_ball hx hy.1) hy.2
  rw [hzero, mul_zero, sub_zero]

theorem fullConditionalHamiltonian_congr_boundaryNeighbors {k : ℕ} (J J₁ : ℝ)
    {Λ : Finset (SemiInfiniteCayleyVertex k)} (σ : Λ → SOSState)
    {η ζ : SemiInfiniteCayleyVertex k → SOSState}
    (heq : ∀ y ∈ boundaryNeighbors k Λ, η y = ζ y) :
    fullConditionalHamiltonian k J J₁ Λ σ η = fullConditionalHamiltonian k J J₁ Λ σ ζ := by
  rw [fullConditionalHamiltonian_eq_internalHamiltonian_sub,
    fullConditionalHamiltonian_eq_internalHamiltonian_sub]
  have h1 :
      (∑ x ∈ Λ, ∑ y ∈ (finsetNeighbors x).filter (fun y ↦ y ∉ Λ),
          spinDiff (if hx : x ∈ Λ then σ ⟨x, hx⟩ else 0) (η y)) =
        (∑ x ∈ Λ, ∑ y ∈ (finsetNeighbors x).filter (fun y ↦ y ∉ Λ),
          spinDiff (if hx : x ∈ Λ then σ ⟨x, hx⟩ else 0) (ζ y)) := by
    refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ ?_
    simp only [mem_filter, mem_finsetNeighbors_iff] at hy
    rw [heq y (mem_boundaryNeighbors_iff.mpr ⟨hy.2, x, hx, Or.inl hy.1⟩)]
  have h2 :
      (∑ x ∈ Λ, ∑ y ∈ (finsetOneLevelNeighbors k x).filter (fun y ↦ y ∉ Λ),
          spinDiff (if hx : x ∈ Λ then σ ⟨x, hx⟩ else 0) (η y)) =
        (∑ x ∈ Λ, ∑ y ∈ (finsetOneLevelNeighbors k x).filter (fun y ↦ y ∉ Λ),
          spinDiff (if hx : x ∈ Λ then σ ⟨x, hx⟩ else 0) (ζ y)) := by
    refine Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun y hy ↦ ?_
    simp only [mem_filter, mem_finsetOneLevelNeighbors_iff] at hy
    rw [heq y (mem_boundaryNeighbors_iff.mpr ⟨hy.2, x, hx, Or.inr hy.1⟩)]
  rw [h1, h2]

theorem fullConditionalHamiltonian_congr_outside {k : ℕ} (J J₁ : ℝ)
    {Λ : Finset (SemiInfiniteCayleyVertex k)} (σ : Λ → SOSState)
    {η ζ : SemiInfiniteCayleyVertex k → SOSState} (heq : ∀ y, y ∉ Λ → η y = ζ y) :
    fullConditionalHamiltonian k J J₁ Λ σ η = fullConditionalHamiltonian k J J₁ Λ σ ζ :=
  fullConditionalHamiltonian_congr_boundaryNeighbors J J₁ σ fun y hy ↦
    heq y (mem_boundaryNeighbors_iff.mp hy).1

/-- Global-configuration form of `H(σ(Λ) | σ̄(V \ Λ))` (eq. `\eqref{eq2}`). -/
noncomputable def finiteVolumeHamiltonian (k : ℕ) (J J₁ : ℝ)
    (Λ : Finset (SemiInfiniteCayleyVertex k))
    (σ σBar : SemiInfiniteCayleyVertex k → SOSState) : ℝ :=
  conditionalHamiltonian k J J₁ Λ (fun x ↦ σ x.1) σBar

theorem finiteVolumeHamiltonian_def (k : ℕ) (J J₁ : ℝ)
    (Λ : Finset (SemiInfiniteCayleyVertex k))
    (σ σBar : SemiInfiniteCayleyVertex k → SOSState) :
    finiteVolumeHamiltonian k J J₁ Λ σ σBar =
      conditionalHamiltonian k J J₁ Λ (fun x ↦ σ x.1) σBar := by
  rw [finiteVolumeHamiltonian]

/-- Partition function `Z_Λ(σ̄(V \ Λ))` (eq. `\eqref{eq3}`) using `conditionalHamiltonian`. -/
noncomputable def finiteVolumePartitionFunction (k : ℕ) (β J J₁ : ℝ)
    (Λ : Finset (SemiInfiniteCayleyVertex k)) (σBar : SemiInfiniteCayleyVertex k → SOSState) : ℝ :=
  ∑ σ : Λ → SOSState, Real.exp (-(β * conditionalHamiltonian k J J₁ Λ σ σBar))

theorem finiteVolumePartitionFunction_def (k : ℕ) (β J J₁ : ℝ)
    (Λ : Finset (SemiInfiniteCayleyVertex k)) (σBar : SemiInfiniteCayleyVertex k → SOSState) :
    finiteVolumePartitionFunction k β J J₁ Λ σBar =
      ∑ σ : Λ → SOSState, Real.exp (-(β * conditionalHamiltonian k J J₁ Λ σ σBar)) := by
  rw [finiteVolumePartitionFunction]

/-- Full DLR partition function over `Λ → SOSState` using `fullConditionalHamiltonian`. -/
noncomputable def fullPartitionFunction (k : ℕ) (β J J₁ : ℝ)
    (Λ : Finset (SemiInfiniteCayleyVertex k)) (σBar : SemiInfiniteCayleyVertex k → SOSState) : ℝ :=
  ∑ σ : Λ → SOSState, Real.exp (-(β * fullConditionalHamiltonian k J J₁ Λ σ σBar))

theorem fullPartitionFunction_def (k : ℕ) (β J J₁ : ℝ)
    (Λ : Finset (SemiInfiniteCayleyVertex k)) (σBar : SemiInfiniteCayleyVertex k → SOSState) :
    fullPartitionFunction k β J J₁ Λ σBar =
      ∑ σ : Λ → SOSState, Real.exp (-(β * fullConditionalHamiltonian k J J₁ Λ σ σBar)) := by
  rw [fullPartitionFunction]

theorem fullPartitionFunction_ball_eq (k : ℕ) (β J J₁ : ℝ) (n : ℕ)
    (σBar : SemiInfiniteCayleyVertex k → SOSState) :
    fullPartitionFunction k β J J₁ (ball k n) σBar =
      finiteVolumePartitionFunction k β J J₁ (ball k n) σBar := by
  simp only [fullPartitionFunction_def, finiteVolumePartitionFunction_def,
    fullConditionalHamiltonian_ball_eq]

theorem fullPartitionFunction_pos (k : ℕ) (β J J₁ : ℝ)
    (Λ : Finset (SemiInfiniteCayleyVertex k)) (σBar : SemiInfiniteCayleyVertex k → SOSState) :
    0 < fullPartitionFunction k β J J₁ Λ σBar := by
  rw [fullPartitionFunction_def]
  exact Finset.sum_pos (fun σ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Conditional finite-volume Gibbs probability `μ_Λ(σ(Λ) | σ̄(V \ Λ))` (eq. `\eqref{eq3}`). -/
noncomputable def finiteVolumeGibbsProb (k : ℕ) (β J J₁ : ℝ)
    (Λ : Finset (SemiInfiniteCayleyVertex k)) (σBar : SemiInfiniteCayleyVertex k → SOSState)
    (σ : Λ → SOSState) : ℝ :=
  Real.exp (-(β * conditionalHamiltonian k J J₁ Λ σ σBar)) /
    finiteVolumePartitionFunction k β J J₁ Λ σBar

theorem finiteVolumeGibbsProb_def (k : ℕ) (β J J₁ : ℝ)
    (Λ : Finset (SemiInfiniteCayleyVertex k)) (σBar : SemiInfiniteCayleyVertex k → SOSState)
    (σ : Λ → SOSState) :
    finiteVolumeGibbsProb k β J J₁ Λ σBar σ =
      Real.exp (-(β * conditionalHamiltonian k J J₁ Λ σ σBar)) /
        finiteVolumePartitionFunction k β J J₁ Λ σBar := by
  rw [finiteVolumeGibbsProb]

/-- Full DLR conditional finite-volume Gibbs probability over `Λ → SOSState`. -/
noncomputable def fullFiniteVolumeGibbsProb (k : ℕ) (β J J₁ : ℝ)
    (Λ : Finset (SemiInfiniteCayleyVertex k)) (σBar : SemiInfiniteCayleyVertex k → SOSState)
    (σ : Λ → SOSState) : ℝ :=
  Real.exp (-(β * fullConditionalHamiltonian k J J₁ Λ σ σBar)) /
    fullPartitionFunction k β J J₁ Λ σBar

theorem fullFiniteVolumeGibbsProb_def (k : ℕ) (β J J₁ : ℝ)
    (Λ : Finset (SemiInfiniteCayleyVertex k)) (σBar : SemiInfiniteCayleyVertex k → SOSState)
    (σ : Λ → SOSState) :
    fullFiniteVolumeGibbsProb k β J J₁ Λ σBar σ =
      Real.exp (-(β * fullConditionalHamiltonian k J J₁ Λ σ σBar)) /
        fullPartitionFunction k β J J₁ Λ σBar := by
  rw [fullFiniteVolumeGibbsProb]

theorem fullFiniteVolumeGibbsProb_ball_eq (k : ℕ) (β J J₁ : ℝ) (n : ℕ)
    (σBar : SemiInfiniteCayleyVertex k → SOSState) (σ : ball k n → SOSState) :
    fullFiniteVolumeGibbsProb k β J J₁ (ball k n) σBar σ =
      finiteVolumeGibbsProb k β J J₁ (ball k n) σBar σ := by
  rw [fullFiniteVolumeGibbsProb_def, finiteVolumeGibbsProb_def,
    fullConditionalHamiltonian_ball_eq, fullPartitionFunction_ball_eq]

theorem fullFiniteVolumeGibbsProb_pos (k : ℕ) (β J J₁ : ℝ)
    (Λ : Finset (SemiInfiniteCayleyVertex k)) (σBar : SemiInfiniteCayleyVertex k → SOSState)
    (σ : Λ → SOSState) :
    0 < fullFiniteVolumeGibbsProb k β J J₁ Λ σBar σ :=
  div_pos (Real.exp_pos _) (fullPartitionFunction_pos k β J J₁ Λ σBar)

theorem sum_fullFiniteVolumeGibbsProb_eq_one (k : ℕ) (β J J₁ : ℝ)
    (Λ : Finset (SemiInfiniteCayleyVertex k)) (σBar : SemiInfiniteCayleyVertex k → SOSState) :
    ∑ σ : Λ → SOSState, fullFiniteVolumeGibbsProb k β J J₁ Λ σBar σ = 1 := by
  simp only [fullFiniteVolumeGibbsProb_def, ← Finset.sum_div, ← fullPartitionFunction_def]
  exact div_self (fullPartitionFunction_pos k β J J₁ Λ σBar).ne'

theorem fullFiniteVolumeGibbsProb_congr_boundaryNeighbors {k : ℕ} (β J J₁ : ℝ)
    {Λ : Finset (SemiInfiniteCayleyVertex k)} {η ζ : SemiInfiniteCayleyVertex k → SOSState}
    (heq : ∀ y ∈ boundaryNeighbors k Λ, η y = ζ y) (σ : Λ → SOSState) :
    fullFiniteVolumeGibbsProb k β J J₁ Λ η σ = fullFiniteVolumeGibbsProb k β J J₁ Λ ζ σ := by
  simp only [fullFiniteVolumeGibbsProb_def, fullPartitionFunction_def]
  have hcongr :
      ∀ τ : Λ → SOSState,
        fullConditionalHamiltonian k J J₁ Λ τ η = fullConditionalHamiltonian k J J₁ Λ τ ζ :=
    fun τ ↦ fullConditionalHamiltonian_congr_boundaryNeighbors J J₁ τ heq
  simp_rw [hcongr]

/-- Bridge between `finiteVolumePartitionFunction` and `MeasureTheory.gibbsPartition`. -/
theorem finiteVolumePartitionFunction_eq_gibbsPartition (k : ℕ) (β J J₁ : ℝ)
    (Λ : Finset (SemiInfiniteCayleyVertex k)) (σBar : SemiInfiniteCayleyVertex k → SOSState) :
    finiteVolumePartitionFunction k β J J₁ Λ σBar =
      gibbsPartition (Measure.count : Measure (Λ → SOSState)) β
        (fun σ ↦ conditionalHamiltonian k J J₁ Λ σ σBar) := by
  rw [finiteVolumePartitionFunction_def, gibbsPartition_def, integral_count]

/-- Bridge between `finiteVolumeGibbsProb` and `MeasureTheory.gibbsMeasure` singletons. -/
theorem finiteVolumeGibbsProb_eq_gibbsMeasure_singleton (k : ℕ) (β J J₁ : ℝ)
    (Λ : Finset (SemiInfiniteCayleyVertex k)) (σBar : SemiInfiniteCayleyVertex k → SOSState)
    (σ : Λ → SOSState) :
    ENNReal.ofReal (finiteVolumeGibbsProb k β J J₁ Λ σBar σ) =
      gibbsMeasure (Measure.count : Measure (Λ → SOSState)) β
        (fun τ ↦ conditionalHamiltonian k J J₁ Λ τ σBar) {σ} := by
  rw [gibbsMeasure_singleton, finiteVolumeGibbsProb_def,
    ← finiteVolumePartitionFunction_eq_gibbsPartition]
  simp

/-- Bridge between `fullPartitionFunction` and `MeasureTheory.gibbsPartition`. -/
theorem fullPartitionFunction_eq_gibbsPartition (k : ℕ) (β J J₁ : ℝ)
    (Λ : Finset (SemiInfiniteCayleyVertex k)) (σBar : SemiInfiniteCayleyVertex k → SOSState) :
    fullPartitionFunction k β J J₁ Λ σBar =
      gibbsPartition (Measure.count : Measure (Λ → SOSState)) β
        (fun σ ↦ fullConditionalHamiltonian k J J₁ Λ σ σBar) := by
  rw [fullPartitionFunction_def, gibbsPartition_def, integral_count]

/-- Bridge between `fullFiniteVolumeGibbsProb` and `MeasureTheory.gibbsMeasure` singletons. -/
theorem fullFiniteVolumeGibbsProb_eq_gibbsMeasure_singleton (k : ℕ) (β J J₁ : ℝ)
    (Λ : Finset (SemiInfiniteCayleyVertex k)) (σBar : SemiInfiniteCayleyVertex k → SOSState)
    (σ : Λ → SOSState) :
    ENNReal.ofReal (fullFiniteVolumeGibbsProb k β J J₁ Λ σBar σ) =
      gibbsMeasure (Measure.count : Measure (Λ → SOSState)) β
        (fun τ ↦ fullConditionalHamiltonian k J J₁ Λ τ σBar) {σ} := by
  rw [gibbsMeasure_singleton, fullFiniteVolumeGibbsProb_def,
    ← fullPartitionFunction_eq_gibbsPartition]
  simp

end

end Hamiltonians

section LocalSpecification

public section

/-- Zero-extension of a finite-volume configuration `τ : Γ → SOSState` to the whole binary tree. -/
@[expose] def extendZero (Γ : Finset BinaryTreeVertex) (τ : Γ → SOSState) :
    BinaryTreeVertex → SOSState :=
  fun x ↦ if hx : x ∈ Γ then τ ⟨x, hx⟩ else 0

theorem extendZero_def (Γ : Finset BinaryTreeVertex) (τ : Γ → SOSState) :
    extendZero Γ τ = fun x ↦ if hx : x ∈ Γ then τ ⟨x, hx⟩ else 0 := rfl

@[simp]
theorem extendZero_of_mem {Γ : Finset BinaryTreeVertex} (τ : Γ → SOSState)
    {x : BinaryTreeVertex} (hx : x ∈ Γ) :
    extendZero Γ τ x = τ ⟨x, hx⟩ := by
  simp [extendZero_def, hx]

theorem spliceConfig_extendZero_of_mem {Γ : Finset BinaryTreeVertex} (τ : Γ → SOSState)
    (ξ : BinaryTreeVertex → SOSState) {x : BinaryTreeVertex} (hx : x ∈ Γ) :
    spliceConfig Γ (extendZero Γ τ) ξ x = τ ⟨x, hx⟩ := by
  rw [spliceConfig_of_mem hx, extendZero_of_mem τ hx]

theorem spliceConfig_extendZero_of_notMem {Γ : Finset BinaryTreeVertex} (τ : Γ → SOSState)
    (ξ : BinaryTreeVertex → SOSState) {x : BinaryTreeVertex} (hx : x ∉ Γ) :
    spliceConfig Γ (extendZero Γ τ) ξ x = ξ x :=
  spliceConfig_of_notMem hx

private lemma continuous_of_depends_on_finset {W : Finset BinaryTreeVertex}
    {f : (BinaryTreeVertex → SOSState) → ℝ}
    (hdep : ∀ η ζ, (∀ y ∈ W, η y = ζ y) → f η = f ζ) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro ξ₀
  have hopen : IsOpen ((W : Set BinaryTreeVertex).pi fun y ↦ ({ξ₀ y} : Set SOSState)) :=
    (isClopen_finset_pi_of_discrete W _).isOpen
  refine ContinuousAt.congr (f := fun _ ↦ f ξ₀) continuousAt_const ?_
  filter_upwards [hopen.mem_nhds (fun y _ ↦ rfl)] with ξ hξ
  exact (hdep ξ ξ₀ hξ).symm

theorem continuous_fullFiniteVolumeGibbsProb (β J J₁ : ℝ) (Γ : Finset BinaryTreeVertex)
    (τ : Γ → SOSState) :
    Continuous fun ξ ↦ fullFiniteVolumeGibbsProb 2 β J J₁ Γ ξ τ :=
  continuous_of_depends_on_finset (W := boundaryNeighbors 2 Γ) fun _ _ heq ↦
    fullFiniteVolumeGibbsProb_congr_boundaryNeighbors β J J₁ heq τ

private lemma measurable_splice_extendZero (Γ : Finset BinaryTreeVertex)
    (ξ : BinaryTreeVertex → SOSState) :
    Measurable fun τ : Γ → SOSState ↦ spliceConfig Γ (extendZero Γ τ) ξ := by
  rw [measurable_pi_iff]
  intro x
  by_cases hx : x ∈ Γ
  · simp only [spliceConfig_extendZero_of_mem _ _ hx]
    exact measurable_pi_apply (⟨x, hx⟩ : Γ)
  · simp [spliceConfig_extendZero_of_notMem _ _ hx]

private noncomputable def sosVolBase (β J J₁ : ℝ) (Γ : Finset BinaryTreeVertex)
    (ξ : BinaryTreeVertex → SOSState) : Measure (Γ → SOSState) :=
  gibbsMeasure (Measure.count : Measure (Γ → SOSState)) β
    (fun τ ↦ fullConditionalHamiltonian 2 J J₁ Γ τ ξ)

private lemma isProbabilityMeasure_sosVolBase (β J J₁ : ℝ) (Γ : Finset BinaryTreeVertex)
    (ξ : BinaryTreeVertex → SOSState) :
    IsProbabilityMeasure (sosVolBase β J J₁ Γ ξ) :=
  isProbabilityMeasure_gibbsMeasure Integrable.of_finite

private lemma sosVolMeasure_apply (β J J₁ : ℝ) (Γ : Finset BinaryTreeVertex)
    (ξ : BinaryTreeVertex → SOSState) {s : Set (BinaryTreeVertex → SOSState)}
    (hs : MeasurableSet s) :
    ((gibbsMeasure (Measure.count : Measure (Γ → SOSState)) β
        (fun τ ↦ fullConditionalHamiltonian 2 J J₁ Γ τ ξ)).map
        (fun τ ↦ spliceConfig Γ (extendZero Γ τ) ξ)) s =
      ∑ τ : Γ → SOSState,
        ENNReal.ofReal (fullFiniteVolumeGibbsProb 2 β J J₁ Γ ξ τ) *
          s.indicator (1 : (BinaryTreeVertex → SOSState) → ℝ≥0∞)
            (spliceConfig Γ (extendZero Γ τ) ξ) := by
  classical
  have hΦ := measurable_splice_extendZero Γ ξ
  rw [Measure.map_apply hΦ hs,
    gibbsMeasure_apply (Measure.count : Measure (Γ → SOSState)) β
      (fun τ ↦ fullConditionalHamiltonian 2 J J₁ Γ τ ξ) _]
  rw [← lintegral_indicator (hs.preimage hΦ), lintegral_count, tsum_fintype]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [← fullPartitionFunction_eq_gibbsPartition]
  by_cases hmem : spliceConfig Γ (extendZero Γ τ) ξ ∈ s
  · simp [hmem, fullFiniteVolumeGibbsProb_def]
  · simp [hmem]

private lemma measurable_sosVolMap (β J J₁ : ℝ) (Γ : Finset BinaryTreeVertex) :
    Measurable fun ξ : BinaryTreeVertex → SOSState ↦
      (gibbsMeasure (Measure.count : Measure (Γ → SOSState)) β
          (fun τ ↦ fullConditionalHamiltonian 2 J J₁ Γ τ ξ)).map
        (fun τ ↦ spliceConfig Γ (extendZero Γ τ) ξ) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp_rw [sosVolMeasure_apply β J J₁ Γ _ hs]
  refine Finset.measurable_sum _ fun τ _ ↦ ?_
  have hprob_meas : Measurable fun ξ ↦
      ENNReal.ofReal (fullFiniteVolumeGibbsProb 2 β J J₁ Γ ξ τ) :=
    ENNReal.measurable_ofReal.comp (continuous_fullFiniteVolumeGibbsProb β J J₁ Γ τ).measurable
  have hind_meas : Measurable fun ξ ↦
      s.indicator (1 : (BinaryTreeVertex → SOSState) → ℝ≥0∞)
        (spliceConfig Γ (extendZero Γ τ) ξ) :=
    (measurable_const.indicator hs).comp
      ((measurable_uncurry_spliceConfig Γ).comp (measurable_const.prodMk measurable_id))
  exact hprob_meas.mul hind_meas

/-- Canonical finite-volume DLR Gibbs Markov kernel specification `γ_Γ(· | ξ)` for the
three-state SOS model `\eqref{eq1}` on the binary tree. -/
noncomputable def sosVolKernel (β J J₁ : ℝ) :
    Finset BinaryTreeVertex →
      Kernel (BinaryTreeVertex → SOSState) (BinaryTreeVertex → SOSState) :=
  fun Γ ↦
    { toFun := fun ξ ↦
        (gibbsMeasure (Measure.count : Measure (Γ → SOSState)) β
            (fun τ ↦ fullConditionalHamiltonian 2 J J₁ Γ τ ξ)).map
          (fun τ ↦ spliceConfig Γ (extendZero Γ τ) ξ)
      measurable' := measurable_sosVolMap β J J₁ Γ }

theorem sosVolKernel_apply (β J J₁ : ℝ) (Γ : Finset BinaryTreeVertex)
    (ξ : BinaryTreeVertex → SOSState) :
    sosVolKernel β J J₁ Γ ξ =
      (gibbsMeasure (Measure.count : Measure (Γ → SOSState)) β
          (fun τ ↦ fullConditionalHamiltonian 2 J J₁ Γ τ ξ)).map
        (fun τ ↦ spliceConfig Γ (extendZero Γ τ) ξ) := by
  rw [sosVolKernel, Kernel.coe_mk]

instance instIsMarkovKernelSosVolKernel (β J J₁ : ℝ) (Γ : Finset BinaryTreeVertex) :
    IsMarkovKernel (sosVolKernel β J J₁ Γ) where
  isProbabilityMeasure ξ := by
    have hprob := isProbabilityMeasure_sosVolBase β J J₁ Γ ξ
    refine ⟨?_⟩
    rw [sosVolKernel_apply,
      Measure.map_apply (measurable_splice_extendZero Γ ξ) MeasurableSet.univ,
      Set.preimage_univ]
    exact hprob.measure_univ

/-- `sosVolKernel β J J₁` is boundary-only (`IsBoundaryOnlyVolKernel`). -/
theorem isBoundaryOnlyVolKernel_sosVolKernel (β J J₁ : ℝ) :
    IsBoundaryOnlyVolKernel (sosVolKernel β J J₁) := by
  intro Γ η ζ heq
  rw [sosVolKernel_apply, sosVolKernel_apply]
  have hH :
      (fun τ : Γ → SOSState ↦ fullConditionalHamiltonian 2 J J₁ Γ τ η) =
        fun τ : Γ → SOSState ↦ fullConditionalHamiltonian 2 J J₁ Γ τ ζ := by
    ext τ
    exact fullConditionalHamiltonian_congr_outside J J₁ τ heq
  have hmap :
      (fun τ : Γ → SOSState ↦ spliceConfig Γ (extendZero Γ τ) η) =
        fun τ : Γ → SOSState ↦ spliceConfig Γ (extendZero Γ τ) ζ := by
    ext τ x
    by_cases hx : x ∈ Γ
    · simp [spliceConfig_extendZero_of_mem _ _ hx]
    · rw [spliceConfig_extendZero_of_notMem _ _ hx, spliceConfig_extendZero_of_notMem _ _ hx,
        heq x hx]
  rw [hH, hmap]

/-- Finite-sum evaluation of `∫ ξ', g (spliceConfig Γ ξ' ξ) ∂(sosVolKernel β J J₁ Γ ξ)` for any
measurable observable `g`. -/
theorem integral_sosVolKernel (β J J₁ : ℝ) (Γ : Finset BinaryTreeVertex)
    (ξ : BinaryTreeVertex → SOSState) {g : (BinaryTreeVertex → SOSState) → ℝ}
    (hg : Measurable g) :
    ∫ ξ', g (spliceConfig Γ ξ' ξ) ∂(sosVolKernel β J J₁ Γ ξ) =
      ∑ τ : Γ → SOSState,
        fullFiniteVolumeGibbsProb 2 β J J₁ Γ ξ τ * g (spliceConfig Γ (extendZero Γ τ) ξ) := by
  have hΦ : Measurable fun τ : Γ → SOSState ↦ spliceConfig Γ (extendZero Γ τ) ξ :=
    measurable_splice_extendZero Γ ξ
  have hsp : Measurable fun ξ' ↦ g (spliceConfig Γ ξ' ξ) :=
    hg.comp ((measurable_uncurry_spliceConfig Γ).comp (measurable_id.prodMk measurable_const))
  rw [sosVolKernel_apply, integral_map hΦ.aemeasurable hsp.aestronglyMeasurable]
  have hsimp :
      (fun τ : Γ → SOSState ↦
          g (spliceConfig Γ (spliceConfig Γ (extendZero Γ τ) ξ) ξ)) =
        fun τ : Γ → SOSState ↦ g (spliceConfig Γ (extendZero Γ τ) ξ) := by
    ext τ
    congr 1
    ext x
    by_cases hx : x ∈ Γ <;> simp [hx]
  rw [hsimp, integral_gibbsMeasure, integral_count]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [fullFiniteVolumeGibbsProb_def, fullPartitionFunction_eq_gibbsPartition, smul_eq_mul]

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuous_const]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- `sosVolKernel β J J₁` satisfies the Feller property `IsFellerVolKernel`. -/
theorem isFellerVolKernel_sosVolKernel (β J J₁ : ℝ) :
    IsFellerVolKernel (sosVolKernel β J J₁) := by
  intro Γ f
  have hfun :
      (fun ξ ↦ ∫ ξ', f (spliceConfig Γ ξ' ξ) ∂(sosVolKernel β J J₁ Γ ξ)) =
        fun ξ ↦ ∑ τ : Γ → SOSState,
          fullFiniteVolumeGibbsProb 2 β J J₁ Γ ξ τ *
            f (spliceConfig Γ (extendZero Γ τ) ξ) := by
    ext ξ
    exact integral_sosVolKernel β J J₁ Γ ξ f.continuous.measurable
  rw [hfun]
  refine continuous_sum_finset Finset.univ _ fun τ _ ↦ ?_
  exact (continuous_fullFiniteVolumeGibbsProb β J J₁ Γ τ).mul
    (f.continuous.comp (continuous_spliceConfig_right Γ (extendZero Γ τ)))

/-- Rescaling inverse temperature `β` into the couplings `(β * J, β * J₁)` leaves the DLR
kernel invariant: `sosVolKernel β J J₁ = sosVolKernel 1 (β * J) (β * J₁)`. -/
theorem sosVolKernel_eq_one_mul (β J J₁ : ℝ) :
    sosVolKernel β J J₁ = sosVolKernel 1 (β * J) (β * J₁) := by
  ext Γ ξ s hs
  rw [sosVolKernel_apply, sosVolKernel_apply]
  have hH :
      (fun τ : Γ → SOSState ↦ β * fullConditionalHamiltonian 2 J J₁ Γ τ ξ) =
        fun τ : Γ → SOSState ↦ fullConditionalHamiltonian 2 (β * J) (β * J₁) Γ τ ξ := by
    ext τ
    simp only [fullConditionalHamiltonian_eq_internalHamiltonian_sub, internalHamiltonian_def]
    ring
  have hg :
      gibbsMeasure (Measure.count : Measure (Γ → SOSState)) β
          (fun τ ↦ fullConditionalHamiltonian 2 J J₁ Γ τ ξ) =
        gibbsMeasure (Measure.count : Measure (Γ → SOSState)) 1
          (fun τ ↦ fullConditionalHamiltonian 2 (β * J) (β * J₁) Γ τ ξ) := by
    calc
      gibbsMeasure (Measure.count : Measure (Γ → SOSState)) β
          (fun τ ↦ fullConditionalHamiltonian 2 J J₁ Γ τ ξ)
        = gibbsMeasure (Measure.count : Measure (Γ → SOSState)) (β * 1)
            (fun τ ↦ fullConditionalHamiltonian 2 J J₁ Γ τ ξ) := by rw [mul_one]
      _ = gibbsMeasure (Measure.count : Measure (Γ → SOSState)) 1
            (fun τ ↦ β * fullConditionalHamiltonian 2 J J₁ Γ τ ξ) :=
          gibbsMeasure_smul_temp _ β 1 _
      _ = gibbsMeasure (Measure.count : Measure (Γ → SOSState)) 1
            (fun τ ↦ fullConditionalHamiltonian 2 (β * J) (β * J₁) Γ τ ξ) := by rw [hH]
  rw [hg]

end

end LocalSpecification

end Papers.arxiv_2307_02235

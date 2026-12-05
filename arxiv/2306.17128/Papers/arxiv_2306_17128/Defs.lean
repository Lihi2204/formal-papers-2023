/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory J. Galloway, "A note on null
   distance and causality encoding", arXiv:2306.17128 (v1), https://arxiv.org/abs/2306.17128v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lorentzian.AcausalSurface
public import PaperLib.Geometry.Lorentzian.Chronology

/-!
# Future and Past Causal Completeness Definitions

Formalizes Galloway's notions of future and past causal completeness for acausal `C⁰` spacelike
hypersurfaces (`IsFutureCausallyComplete`, `IsPastCausallyComplete`), together with their basic
unfolding API, ambient-space closure characterization, time-reversal duality, subsequence
extraction in `S`, and the fact that every compact acausal hypersurface is both future and past
causally complete.

## Source correspondence

* `main.tex` (arXiv:2306.17128v1, lines 363–366):
  - `IsFutureCausallyComplete`, `IsPastCausallyComplete`: definition of future and past causal
    completeness (`J⁻(p) ∩ S` has compact closure in `S` for all `p ∈ J⁺(S)`, and time-dually).
  - `isFutureCausallyComplete_of_isCompact`, `isPastCausallyComplete_of_isCompact`: every compact
    acausal `C⁰` hypersurface is future and past causally complete.
-/

public section

open Filter Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2306_17128

open Manifold TauCeti TauCeti.Manifold

section CausalCompleteness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {g : ContMDiffNondegenerateMetric (I := I) (M := X)}

private theorem reverseTimeOrientation_reverseTimeOrientation (τ_or : TimeOrientation g) :
    reverseTimeOrientation (reverseTimeOrientation τ_or) = τ_or := by
  refine TimeOrientation.ext (ContMDiffSection.ext fun x ↦ ?_)
  change (reverseTimeOrientation (reverseTimeOrientation τ_or)) x = τ_or x
  simp only [reverseTimeOrientation_apply, neg_neg]

/-- An acausal hypersurface `S ⊆ X` is **future causally complete** if for every `p ∈ J⁺(S)`, the
subset `J⁻(p) ∩ S` has compact closure in the subspace topology of `S`. -/
def IsFutureCausallyComplete (τ_or : TimeOrientation g) (S : Set X) : Prop :=
  IsAcausalHypersurface τ_or S ∧
    ∀ p ∈ lipCausalFutureSet τ_or S,
      IsCompact (closure ((Subtype.val : S → X) ⁻¹' lipCausalPast τ_or p))

/-- An acausal hypersurface `S ⊆ X` is **past causally complete** if for every `p ∈ J⁻(S)`, the
subset `J⁺(p) ∩ S` has compact closure in the subspace topology of `S`. -/
def IsPastCausallyComplete (τ_or : TimeOrientation g) (S : Set X) : Prop :=
  IsAcausalHypersurface τ_or S ∧
    ∀ p ∈ lipCausalPastSet τ_or S,
      IsCompact (closure ((Subtype.val : S → X) ⁻¹' lipCausalFuture τ_or p))

theorem isFutureCausallyComplete_def (τ_or : TimeOrientation g) (S : Set X) :
    IsFutureCausallyComplete τ_or S ↔
      IsAcausalHypersurface τ_or S ∧
        ∀ p ∈ lipCausalFutureSet τ_or S,
          IsCompact (closure ((Subtype.val : S → X) ⁻¹' lipCausalPast τ_or p)) := Iff.rfl

theorem isPastCausallyComplete_def (τ_or : TimeOrientation g) (S : Set X) :
    IsPastCausallyComplete τ_or S ↔
      IsAcausalHypersurface τ_or S ∧
        ∀ p ∈ lipCausalPastSet τ_or S,
          IsCompact (closure ((Subtype.val : S → X) ⁻¹' lipCausalFuture τ_or p)) := Iff.rfl

@[simp, grind =]
theorem isFutureCausallyComplete_iff (τ_or : TimeOrientation g) (S : Set X) :
    IsFutureCausallyComplete τ_or S ↔
      IsAcausalHypersurface τ_or S ∧
        ∀ p ∈ lipCausalFutureSet τ_or S,
          IsCompact (closure ((Subtype.val : S → X) ⁻¹' lipCausalPast τ_or p)) := Iff.rfl

@[simp, grind =]
theorem isPastCausallyComplete_iff (τ_or : TimeOrientation g) (S : Set X) :
    IsPastCausallyComplete τ_or S ↔
      IsAcausalHypersurface τ_or S ∧
        ∀ p ∈ lipCausalPastSet τ_or S,
          IsCompact (closure ((Subtype.val : S → X) ⁻¹' lipCausalFuture τ_or p)) := Iff.rfl

theorem IsFutureCausallyComplete.isAcausalHypersurface {τ_or : TimeOrientation g} {S : Set X}
    (h : IsFutureCausallyComplete τ_or S) : IsAcausalHypersurface τ_or S := h.1

theorem IsFutureCausallyComplete.isCompact_closure {τ_or : TimeOrientation g} {S : Set X}
    (h : IsFutureCausallyComplete τ_or S) {p : X} (hp : p ∈ lipCausalFutureSet τ_or S) :
    IsCompact (closure ((Subtype.val : S → X) ⁻¹' lipCausalPast τ_or p)) :=
  h.2 p hp

theorem IsPastCausallyComplete.isAcausalHypersurface {τ_or : TimeOrientation g} {S : Set X}
    (h : IsPastCausallyComplete τ_or S) : IsAcausalHypersurface τ_or S := h.1

theorem IsPastCausallyComplete.isCompact_closure {τ_or : TimeOrientation g} {S : Set X}
    (h : IsPastCausallyComplete τ_or S) {p : X} (hp : p ∈ lipCausalPastSet τ_or S) :
    IsCompact (closure ((Subtype.val : S → X) ⁻¹' lipCausalFuture τ_or p)) :=
  h.2 p hp

/-- Compactness of the closure of `J⁻(p) ∩ S` in the subspace topology of `S` is equivalent to
compactness of `closure (J⁻(p) ∩ S) ∩ S` in `X`. -/
theorem isCompact_closure_preimage_iff (S A : Set X) :
    IsCompact (closure ((Subtype.val : S → X) ⁻¹' A)) ↔ IsCompact (closure (A ∩ S) ∩ S) := by
  have himg : (Subtype.val : S → X) '' closure ((Subtype.val : S → X) ⁻¹' A) =
      closure (A ∩ S) ∩ S := by
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,
      Subtype.image_preimage_coe, Subtype.image_preimage_coe, inter_comm S A,
      inter_comm S (closure (A ∩ S))]
  rw [← himg]
  exact Topology.IsEmbedding.subtypeVal.isCompact_iff

theorem isFutureCausallyComplete_iff_ambient (τ_or : TimeOrientation g) (S : Set X) :
    IsFutureCausallyComplete τ_or S ↔
      IsAcausalHypersurface τ_or S ∧
        ∀ p ∈ lipCausalFutureSet τ_or S, IsCompact (closure (lipCausalPast τ_or p ∩ S) ∩ S) := by
  simp only [isFutureCausallyComplete_iff, isCompact_closure_preimage_iff]

theorem isPastCausallyComplete_iff_ambient (τ_or : TimeOrientation g) (S : Set X) :
    IsPastCausallyComplete τ_or S ↔
      IsAcausalHypersurface τ_or S ∧
        ∀ p ∈ lipCausalPastSet τ_or S, IsCompact (closure (lipCausalFuture τ_or p ∩ S) ∩ S) := by
  simp only [isPastCausallyComplete_iff, isCompact_closure_preimage_iff]

theorem isFutureCausallyComplete_reverseTimeOrientation_iff (τ_or : TimeOrientation g)
    (S : Set X) :
    IsFutureCausallyComplete (reverseTimeOrientation τ_or) S ↔ IsPastCausallyComplete τ_or S := by
  have hrev_past :
      ∀ p : X, lipCausalPast (reverseTimeOrientation τ_or) p = lipCausalFuture τ_or p :=
    fun p ↦ by
      ext x
      simp only [mem_lipCausalPast_iff, mem_lipCausalFuture_iff,
        lipCausalLe_reverseTimeOrientation_iff]
  simp only [isFutureCausallyComplete_iff, isPastCausallyComplete_iff, isAcausalHypersurface_iff,
    isAcausal_reverseTimeOrientation_iff, edgeSet_reverseTimeOrientation,
    lipCausalFutureSet_reverseTimeOrientation, hrev_past]

theorem isPastCausallyComplete_reverseTimeOrientation_iff (τ_or : TimeOrientation g) (S : Set X) :
    IsPastCausallyComplete (reverseTimeOrientation τ_or) S ↔ IsFutureCausallyComplete τ_or S := by
  have h := isFutureCausallyComplete_reverseTimeOrientation_iff (reverseTimeOrientation τ_or) S
  rw [reverseTimeOrientation_reverseTimeOrientation] at h
  exact h.symm

/-- Every sequence inside `J⁻(p) ∩ S` for a future causally complete hypersurface `S` and
`p ∈ J⁺(S)` has a subsequence converging in `X` to a point of `S`. -/
theorem IsFutureCausallyComplete.exists_tendsto_of_mem_lipCausalPast [SecondCountableTopology X]
    {τ_or : TimeOrientation g} {S : Set X} (hS : IsFutureCausallyComplete τ_or S) {p : X}
    (hp : p ∈ lipCausalFutureSet τ_or S) {r : ℕ → X} (hrS : ∀ k, r k ∈ S)
    (hr_past : ∀ k, LipCausalLe τ_or (r k) p) :
    ∃ r₀ ∈ S, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ r (φ k)) atTop (𝓝 r₀) := by
  let K : Set S := closure ((Subtype.val : S → X) ⁻¹' lipCausalPast τ_or p)
  have hK : IsCompact K := hS.isCompact_closure hp
  let r' : ℕ → S := fun k ↦ ⟨r k, hrS k⟩
  have hr'_mem : ∀ k, r' k ∈ K :=
    fun k ↦ subset_closure ((mem_lipCausalPast_iff τ_or p (r k)).mpr (hr_past k))
  obtain ⟨r₀', _, φ, hφ, hr'_tend⟩ := hK.isSeqCompact hr'_mem
  exact ⟨r₀'.1, r₀'.2, φ, hφ, (continuous_subtype_val.tendsto r₀').comp hr'_tend⟩

/-- Every compact acausal hypersurface is future causally complete. -/
theorem isFutureCausallyComplete_of_isCompact {τ_or : TimeOrientation g} {S : Set X}
    (hS_ac : IsAcausalHypersurface τ_or S) (hS_comp : IsCompact S) :
    IsFutureCausallyComplete τ_or S := by
  refine ⟨hS_ac, fun p _ ↦ ?_⟩
  have _ : CompactSpace S := isCompact_iff_compactSpace.mp hS_comp
  exact isClosed_closure.isCompact

/-- Every compact acausal hypersurface is past causally complete. -/
theorem isPastCausallyComplete_of_isCompact {τ_or : TimeOrientation g} {S : Set X}
    (hS_ac : IsAcausalHypersurface τ_or S) (hS_comp : IsCompact S) :
    IsPastCausallyComplete τ_or S :=
  (isFutureCausallyComplete_reverseTimeOrientation_iff τ_or S).mp <|
    isFutureCausallyComplete_of_isCompact
      ((isAcausalHypersurface_iff (reverseTimeOrientation τ_or) S).mpr
        ⟨(isAcausal_reverseTimeOrientation_iff τ_or S).mpr hS_ac.isAcausal, by
          rw [edgeSet_reverseTimeOrientation]; exact hS_ac.disjoint_edgeSet⟩)
      hS_comp

end CausalCompleteness

end Papers.arxiv_2306_17128

end

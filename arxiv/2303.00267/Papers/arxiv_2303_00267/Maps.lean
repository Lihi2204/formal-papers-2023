module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amartya Goswami, "Some classes of
   subsemimodule spaces", arXiv:2303.00267, https://arxiv.org/abs/2303.00267. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.TopologicalSpace.Bases.ClosedSubbasis.Maps
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Papers.arxiv_2303_00267.Locus

import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Pullback Maps, Closed Embeddings, Dense Ranges, and Quotient Homeomorphisms

This module develops functorial mapping properties of subsemimodule spaces `SubsemimoduleSpace D`
along `R`-linear maps `φ : M →ₗ[R] M'` satisfying contraction (`∀ N' ∈ D', N'.comap φ ∈ D`):

1. **Continuity** (`continuous_pullbackMap`): `pullbackMap φ hcon` is unconditionally continuous
   over any semiring.
2. **Closed embeddings and locus homeomorphisms**:
   - Over a semiring under surjectivity, push-forward stability on `vLocus D (LinearMap.ker φ)`,
     and fiber saturation (`(L.map φ).comap φ = L`): `range_pullbackMap_eq_vLocus_ker`,
     `image_vLocus_pullbackMap`, `isClosedEmbedding_pullbackMap_of_surjective_saturated`, and
     `homeomorphVLocusKer_of_surjective_saturated`.
   - Over a ring, fiber saturation holds automatically:
     `isClosedEmbedding_pullbackMap_of_surjective_ring` and
     `homeomorphVLocusKer_of_surjective_ring`.
3. **Dense-range criteria**:
   - `ker_le_sInf_of_denseRange_pullbackMap` (unconditional necessity) and
     `denseRange_pullbackMap_iff_closedBasis` (general closed-basis characterization).
   - Sufficient conditions yielding `DenseRange (pullbackMap φ hcon) ↔ LinearMap.ker φ ≤ sInf D`:
     `denseRange_pullbackMap_iff_ker_le_sInf_of_bot_mem` (when `⊥ ∈ D'`),
     `denseRange_pullbackMap_iff_ker_le_sInf_of_saturated` (with push-forward and saturation),
     and `denseRange_pullbackMap_iff_ker_le_sInf_of_ring` (over a ring with push-forward).
4. **Quotient homeomorphisms**:
   - `quotientHomeomorphVLocus`: `SubsemimoduleSpace D' ≃ₜ vLocus D N` for quotients `M ⧸ N`
     over rings under contraction and push-forward stability.
   - Specializations to `properSubmodules`, `subtractiveSubmodules`, `maximalSubmodules`,
     `irreducibleSubmodules`, `completelyIrreducibleSubmodules`, `primeSubmodules`,
     `primarySubmodules`, `primalSubmodules`, and `semiprimeSubmodules`.

## Source correspondence

- `sass.tex` (arXiv:2303.00267v1):
  - Proposition `\label{conmap}` (1)–(3) and Corollary 3.20 (with sharp push-forward,
    fiber-saturation, ring, or zero-submodule hypotheses where required).
-/

public section

namespace Papers.arxiv_2303_00267

open PaperLib

/-! ### Pullback continuity, closed embeddings, dense ranges, and quotient homeomorphisms -/

section PullbackMaps

section Semiring

variable {R M M' : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid M']
  [Module R M] [Module R M']

/-- The pullback map `pullbackMap φ hcon : SubsemimoduleSpace D' → SubsemimoduleSpace D` induced
by an `R`-linear map `φ` satisfying the contraction property is continuous. -/
theorem continuous_pullbackMap {D : Set (Submodule R M)} {D' : Set (Submodule R M')}
    (φ : M →ₗ[R] M') (hcon : ∀ N' ∈ D', N'.comap φ ∈ D) :
    Continuous (pullbackMap φ hcon) := by
  refine TopologicalSpace.continuous_of_preimage_mem_closedSubbasis
    (topology_eq_closedSubbasisTopology D') (topology_eq_closedSubbasisTopology D) fun S hS ↦ ?_
  obtain ⟨N, rfl⟩ := mem_subsemimoduleClosedSubbasis_iff.mp hS
  exact mem_subsemimoduleClosedSubbasis_iff.mpr
    ⟨N.map φ, (preimage_vLocus_pullbackMap φ hcon N).symm⟩

/-- Under push-forward stability for subsemimodules containing `ker φ` and fiber saturation, the
range of `pullbackMap φ hcon` equals `vLocus D (LinearMap.ker φ)`. -/
theorem range_pullbackMap_eq_vLocus_ker {D : Set (Submodule R M)} {D' : Set (Submodule R M')}
    {φ : M →ₗ[R] M'} (hcon : ∀ N' ∈ D', N'.comap φ ∈ D)
    (hpush : ∀ L ∈ D, LinearMap.ker φ ≤ L → L.map φ ∈ D')
    (hsat : ∀ L ∈ D, LinearMap.ker φ ≤ L → (L.map φ).comap φ = L) :
    Set.range (pullbackMap φ hcon) = vLocus D (LinearMap.ker φ) := by
  ext L
  refine ⟨?_, fun hL ↦ ?_⟩
  · rintro ⟨L', rfl⟩
    rw [mem_vLocus_iff, pullbackMap_toSubmodule, ← Submodule.comap_bot φ]
    exact Submodule.comap_mono bot_le
  · have hker : LinearMap.ker φ ≤ L.toSubmodule := mem_vLocus_iff.mp hL
    refine ⟨⟨L.toSubmodule.map φ, hpush L.toSubmodule L.mem hker⟩, ?_⟩
    exact SubsemimoduleSpace.ext
      ((pullbackMap_toSubmodule _ _ _).trans (hsat L.toSubmodule L.mem hker))

/-- Under surjectivity, push-forward stability on `vLocus D (ker φ)`, and fiber saturation, the
image of `vLocus D' N'` under `pullbackMap φ hcon` equals `vLocus D (N'.comap φ)`. -/
theorem image_vLocus_pullbackMap {D : Set (Submodule R M)} {D' : Set (Submodule R M')}
    {φ : M →ₗ[R] M'} (hφ : Function.Surjective φ) (hcon : ∀ N' ∈ D', N'.comap φ ∈ D)
    (hpush : ∀ L ∈ D, LinearMap.ker φ ≤ L → L.map φ ∈ D')
    (hsat : ∀ L ∈ D, LinearMap.ker φ ≤ L → (L.map φ).comap φ = L) (N' : Submodule R M') :
    pullbackMap φ hcon '' vLocus D' N' = vLocus D (N'.comap φ) := by
  ext L
  refine ⟨?_, fun hL ↦ ?_⟩
  · rintro ⟨L', hL', rfl⟩
    rw [mem_vLocus_iff, pullbackMap_toSubmodule]
    exact Submodule.comap_mono (mem_vLocus_iff.mp hL')
  · have hker : LinearMap.ker φ ≤ L.toSubmodule := by
      rw [← Submodule.comap_bot φ]
      exact (Submodule.comap_mono bot_le).trans (mem_vLocus_iff.mp hL)
    refine ⟨⟨L.toSubmodule.map φ, hpush L.toSubmodule L.mem hker⟩, ?_, ?_⟩
    · rw [mem_vLocus_iff, ← Submodule.map_comap_eq_of_surjective hφ N']
      exact Submodule.map_mono (mem_vLocus_iff.mp hL)
    · exact SubsemimoduleSpace.ext
        ((pullbackMap_toSubmodule _ _ _).trans (hsat L.toSubmodule L.mem hker))

/-- If `φ : M →ₗ[R] M'` is surjective, pushes forward members of `D` containing `ker φ` into `D'`,
and satisfies fiber saturation `(L.map φ).comap φ = L` for such `L ∈ D`, then `pullbackMap φ hcon`
is a closed embedding. -/
theorem isClosedEmbedding_pullbackMap_of_surjective_saturated {D : Set (Submodule R M)}
    {D' : Set (Submodule R M')} {φ : M →ₗ[R] M'} (hφ : Function.Surjective φ)
    (hcon : ∀ N' ∈ D', N'.comap φ ∈ D)
    (hpush : ∀ L ∈ D, LinearMap.ker φ ≤ L → L.map φ ∈ D')
    (hsat : ∀ L ∈ D, LinearMap.ker φ ≤ L → (L.map φ).comap φ = L) :
    Topology.IsClosedEmbedding (pullbackMap φ hcon) := by
  refine TopologicalSpace.isClosedEmbedding_of_closedSubbasis
    (topology_eq_closedSubbasisTopology D') (topology_eq_closedSubbasisTopology D)
    (pullbackMap_injective_of_surjective hφ hcon) ?_ ?_ ?_
  · intro S hS
    obtain ⟨N, rfl⟩ := mem_subsemimoduleClosedSubbasis_iff.mp hS
    rw [preimage_vLocus_pullbackMap]
    exact isClosed_vLocus D' (N.map φ)
  · intro S' hS'
    obtain ⟨N', rfl⟩ := mem_subsemimoduleClosedSubbasis_iff.mp hS'
    rw [image_vLocus_pullbackMap hφ hcon hpush hsat N']
    exact isClosed_vLocus D (N'.comap φ)
  · rw [range_pullbackMap_eq_vLocus_ker hcon hpush hsat]
    exact isClosed_vLocus D (LinearMap.ker φ)

/-- If `φ : M →ₗ[R] M'` is surjective, pushes forward members of `D` containing `ker φ` into `D'`,
and satisfies fiber saturation `(L.map φ).comap φ = L` for such `L ∈ D`, then `pullbackMap φ hcon`
induces a homeomorphism `SubsemimoduleSpace D' ≃ₜ vLocus D (LinearMap.ker φ)`. -/
def homeomorphVLocusKer_of_surjective_saturated {D : Set (Submodule R M)}
    {D' : Set (Submodule R M')} {φ : M →ₗ[R] M'} (hφ : Function.Surjective φ)
    (hcon : ∀ N' ∈ D', N'.comap φ ∈ D)
    (hpush : ∀ L ∈ D, LinearMap.ker φ ≤ L → L.map φ ∈ D')
    (hsat : ∀ L ∈ D, LinearMap.ker φ ≤ L → (L.map φ).comap φ = L) :
    SubsemimoduleSpace D' ≃ₜ vLocus D (LinearMap.ker φ) :=
  let e : SubsemimoduleSpace D' ≃ vLocus D (LinearMap.ker φ) :=
    { toFun := fun L' ↦ ⟨pullbackMap φ hcon L', by
        rw [mem_vLocus_iff, pullbackMap_toSubmodule, ← Submodule.comap_bot φ]
        exact Submodule.comap_mono bot_le⟩
      invFun := fun L ↦
        ⟨L.1.toSubmodule.map φ, hpush L.1.toSubmodule L.1.mem (mem_vLocus_iff.mp L.2)⟩
      left_inv := fun L' ↦ SubsemimoduleSpace.ext
        ((congrArg (Submodule.map φ) (pullbackMap_toSubmodule φ hcon L')).trans
          (Submodule.map_comap_eq_of_surjective hφ L'.toSubmodule))
      right_inv := fun L ↦ Subtype.ext (SubsemimoduleSpace.ext
        ((pullbackMap_toSubmodule _ _ _).trans
          (hsat L.1.toSubmodule L.1.mem (mem_vLocus_iff.mp L.2)))) }
  let his := isClosedEmbedding_pullbackMap_of_surjective_saturated hφ hcon hpush hsat
  e.toHomeomorphOfIsInducing (Topology.IsInducing.subtypeVal.of_comp_iff.mp his.isInducing)

/-- Underlying point of `homeomorphVLocusKer_of_surjective_saturated` in `SubsemimoduleSpace D`. -/
@[simp]
theorem homeomorphVLocusKer_of_surjective_saturated_apply_coe {D : Set (Submodule R M)}
    {D' : Set (Submodule R M')} {φ : M →ₗ[R] M'} (hφ : Function.Surjective φ)
    (hcon : ∀ N' ∈ D', N'.comap φ ∈ D)
    (hpush : ∀ L ∈ D, LinearMap.ker φ ≤ L → L.map φ ∈ D')
    (hsat : ∀ L ∈ D, LinearMap.ker φ ≤ L → (L.map φ).comap φ = L)
    (L' : SubsemimoduleSpace D') :
    (homeomorphVLocusKer_of_surjective_saturated hφ hcon hpush hsat L' : SubsemimoduleSpace D) =
      pullbackMap φ hcon L' := by
  rfl

/-- Underlying submodule of `(homeomorphVLocusKer_of_surjective_saturated ...).symm L`. -/
@[simp]
theorem homeomorphVLocusKer_of_surjective_saturated_symm_toSubmodule {D : Set (Submodule R M)}
    {D' : Set (Submodule R M')} {φ : M →ₗ[R] M'} (hφ : Function.Surjective φ)
    (hcon : ∀ N' ∈ D', N'.comap φ ∈ D)
    (hpush : ∀ L ∈ D, LinearMap.ker φ ≤ L → L.map φ ∈ D')
    (hsat : ∀ L ∈ D, LinearMap.ker φ ≤ L → (L.map φ).comap φ = L)
    (L : vLocus D (LinearMap.ker φ)) :
    ((homeomorphVLocusKer_of_surjective_saturated hφ hcon hpush hsat).symm L).toSubmodule =
      L.1.toSubmodule.map φ := by
  rfl

/-- If `pullbackMap φ hcon` has dense range, then `LinearMap.ker φ ≤ sInf D`. -/
theorem ker_le_sInf_of_denseRange_pullbackMap {D : Set (Submodule R M)}
    {D' : Set (Submodule R M')} {φ : M →ₗ[R] M'} {hcon : ∀ N' ∈ D', N'.comap φ ∈ D}
    (hdense : DenseRange (pullbackMap φ hcon)) : LinearMap.ker φ ≤ sInf D := by
  refine le_sInf fun L hL ↦ ?_
  have hsub : Set.range (pullbackMap φ hcon) ⊆ vLocus D (LinearMap.ker φ) := by
    rintro _ ⟨L', rfl⟩
    rw [mem_vLocus_iff, pullbackMap_toSubmodule, ← Submodule.comap_bot φ]
    exact Submodule.comap_mono bot_le
  have hmem : (⟨L, hL⟩ : SubsemimoduleSpace D) ∈ vLocus D (LinearMap.ker φ) := by
    have hcl : closure (Set.range (pullbackMap φ hcon)) ⊆ vLocus D (LinearMap.ker φ) :=
      (isClosed_vLocus D (LinearMap.ker φ)).closure_subset_iff.mpr hsub
    exact hcl (hdense ⟨L, hL⟩)
  exact mem_vLocus_iff.mp hmem

/-- Closed-basis criterion for `pullbackMap φ hcon` to have dense range. -/
theorem denseRange_pullbackMap_iff_closedBasis {D : Set (Submodule R M)}
    {D' : Set (Submodule R M')} (φ : M →ₗ[R] M') (hcon : ∀ N' ∈ D', N'.comap φ ∈ D) :
    DenseRange (pullbackMap φ hcon) ↔
      ∀ W ∈ TopologicalSpace.closedBasisOfSubbasis (subsemimoduleClosedSubbasis D),
        Set.range (pullbackMap φ hcon) ⊆ W → W = Set.univ :=
  TopologicalSpace.dense_range_iff_of_closedSubbasis (topology_eq_closedSubbasisTopology D)
    (pullbackMap φ hcon)

/-- When the zero subsemimodule `⊥` belongs to `D'`, `pullbackMap φ hcon` has dense range if and
only if `LinearMap.ker φ ≤ sInf D`. -/
theorem denseRange_pullbackMap_iff_ker_le_sInf_of_bot_mem {D : Set (Submodule R M)}
    {D' : Set (Submodule R M')} (φ : M →ₗ[R] M') (hcon : ∀ N' ∈ D', N'.comap φ ∈ D)
    (hbot' : (⊥ : Submodule R M') ∈ D') :
    DenseRange (pullbackMap φ hcon) ↔ LinearMap.ker φ ≤ sInf D := by
  refine ⟨ker_le_sInf_of_denseRange_pullbackMap, fun hker ↦ ?_⟩
  rw [denseRange_iff_closure_range]
  refine Set.eq_univ_of_forall fun L ↦ ?_
  let L₀ : SubsemimoduleSpace D := pullbackMap φ hcon ⟨⊥, hbot'⟩
  have hL₀_sub : L₀.toSubmodule = LinearMap.ker φ := by
    rw [pullbackMap_toSubmodule, Submodule.comap_bot]
  have hmem_v : L ∈ closure ({L₀} : Set (SubsemimoduleSpace D)) := by
    rw [closure_singleton_eq_vLocus, hL₀_sub, mem_vLocus_iff]
    exact hker.trans (sInf_le L.mem)
  have hL₀_mem : L₀ ∈ Set.range (pullbackMap φ hcon) := ⟨⟨⊥, hbot'⟩, rfl⟩
  exact closure_mono (Set.singleton_subset_iff.mpr hL₀_mem) hmem_v

/-- Under push-forward stability on `vLocus D (ker φ)` and fiber saturation over any semiring,
`pullbackMap φ hcon` has dense range if and only if `LinearMap.ker φ ≤ sInf D`. -/
theorem denseRange_pullbackMap_iff_ker_le_sInf_of_saturated {D : Set (Submodule R M)}
    {D' : Set (Submodule R M')} {φ : M →ₗ[R] M'} (hcon : ∀ N' ∈ D', N'.comap φ ∈ D)
    (hpush : ∀ L ∈ D, LinearMap.ker φ ≤ L → L.map φ ∈ D')
    (hsat : ∀ L ∈ D, LinearMap.ker φ ≤ L → (L.map φ).comap φ = L) :
    DenseRange (pullbackMap φ hcon) ↔ LinearMap.ker φ ≤ sInf D := by
  refine ⟨ker_le_sInf_of_denseRange_pullbackMap, fun hker ↦ ?_⟩
  refine Function.Surjective.denseRange fun L ↦ ?_
  have hkerL : LinearMap.ker φ ≤ L.toSubmodule := hker.trans (sInf_le L.mem)
  exact ⟨⟨L.toSubmodule.map φ, hpush L.toSubmodule L.mem hkerL⟩,
    SubsemimoduleSpace.ext
      ((pullbackMap_toSubmodule _ _ _).trans (hsat L.toSubmodule L.mem hkerL))⟩

end Semiring

section Ring

variable {R M M' : Type*} [Ring R] [AddCommGroup M] [AddCommGroup M']
  [Module R M] [Module R M']

/-- Over a ring, any surjective `R`-linear map `φ` satisfying contraction and push-forward on
`vLocus D (ker φ)` induces a closed embedding `pullbackMap φ hcon`. -/
theorem isClosedEmbedding_pullbackMap_of_surjective_ring {D : Set (Submodule R M)}
    {D' : Set (Submodule R M')} {φ : M →ₗ[R] M'} (hφ : Function.Surjective φ)
    (hcon : ∀ N' ∈ D', N'.comap φ ∈ D)
    (hpush : ∀ L ∈ D, LinearMap.ker φ ≤ L → L.map φ ∈ D') :
    Topology.IsClosedEmbedding (pullbackMap φ hcon) :=
  isClosedEmbedding_pullbackMap_of_surjective_saturated hφ hcon hpush fun L _ hker ↦
    (Submodule.comap_map_eq φ L).trans (sup_eq_left.mpr hker)

/-- Over a ring, any surjective `R`-linear map `φ` satisfying contraction and push-forward on
`vLocus D (ker φ)` induces a homeomorphism
`SubsemimoduleSpace D' ≃ₜ vLocus D (LinearMap.ker φ)`. -/
def homeomorphVLocusKer_of_surjective_ring {D : Set (Submodule R M)} {D' : Set (Submodule R M')}
    {φ : M →ₗ[R] M'} (hφ : Function.Surjective φ) (hcon : ∀ N' ∈ D', N'.comap φ ∈ D)
    (hpush : ∀ L ∈ D, LinearMap.ker φ ≤ L → L.map φ ∈ D') :
    SubsemimoduleSpace D' ≃ₜ vLocus D (LinearMap.ker φ) :=
  homeomorphVLocusKer_of_surjective_saturated hφ hcon hpush fun L _ hker ↦
    (Submodule.comap_map_eq φ L).trans (sup_eq_left.mpr hker)

/-- Underlying point of `homeomorphVLocusKer_of_surjective_ring` in `SubsemimoduleSpace D`. -/
@[simp]
theorem homeomorphVLocusKer_of_surjective_ring_apply_coe {D : Set (Submodule R M)}
    {D' : Set (Submodule R M')} {φ : M →ₗ[R] M'} (hφ : Function.Surjective φ)
    (hcon : ∀ N' ∈ D', N'.comap φ ∈ D)
    (hpush : ∀ L ∈ D, LinearMap.ker φ ≤ L → L.map φ ∈ D')
    (L' : SubsemimoduleSpace D') :
    (homeomorphVLocusKer_of_surjective_ring hφ hcon hpush L' : SubsemimoduleSpace D) =
      pullbackMap φ hcon L' := by
  rfl

/-- Underlying submodule of `(homeomorphVLocusKer_of_surjective_ring ...).symm L`. -/
@[simp]
theorem homeomorphVLocusKer_of_surjective_ring_symm_toSubmodule {D : Set (Submodule R M)}
    {D' : Set (Submodule R M')} {φ : M →ₗ[R] M'} (hφ : Function.Surjective φ)
    (hcon : ∀ N' ∈ D', N'.comap φ ∈ D)
    (hpush : ∀ L ∈ D, LinearMap.ker φ ≤ L → L.map φ ∈ D')
    (L : vLocus D (LinearMap.ker φ)) :
    ((homeomorphVLocusKer_of_surjective_ring hφ hcon hpush).symm L).toSubmodule =
      L.1.toSubmodule.map φ := by
  rfl

/-- Over a ring, when `φ` satisfies contraction and push-forward on `vLocus D (ker φ)`,
`pullbackMap φ hcon` has dense range if and only if `LinearMap.ker φ ≤ sInf D`. -/
theorem denseRange_pullbackMap_iff_ker_le_sInf_of_ring {D : Set (Submodule R M)}
    {D' : Set (Submodule R M')} {φ : M →ₗ[R] M'} (hcon : ∀ N' ∈ D', N'.comap φ ∈ D)
    (hpush : ∀ L ∈ D, LinearMap.ker φ ≤ L → L.map φ ∈ D') :
    DenseRange (pullbackMap φ hcon) ↔ LinearMap.ker φ ≤ sInf D :=
  denseRange_pullbackMap_iff_ker_le_sInf_of_saturated hcon hpush fun L _ hker ↦
    (Submodule.comap_map_eq φ L).trans (sup_eq_left.mpr hker)

/-- Over a ring, the subsemimodule space `SubsemimoduleSpace D'` of a quotient `M ⧸ N` is
homeomorphic to `vLocus D N` whenever `N.mkQ` satisfies contraction and push-forward on
`vLocus D N`. -/
def quotientHomeomorphVLocus {D : Set (Submodule R M)} (N : Submodule R M)
    {D' : Set (Submodule R (M ⧸ N))} (hcon : ∀ L' ∈ D', L'.comap N.mkQ ∈ D)
    (hpush : ∀ L ∈ D, N ≤ L → L.map N.mkQ ∈ D') :
    SubsemimoduleSpace D' ≃ₜ vLocus D N :=
  (homeomorphVLocusKer_of_surjective_ring (N.mkQ_surjective) hcon
    (fun L hL hker ↦ hpush L hL (N.ker_mkQ.symm.le.trans hker))).trans
    (Homeomorph.setCongr (congrArg (vLocus D) N.ker_mkQ))

/-- Underlying point of `quotientHomeomorphVLocus` in `SubsemimoduleSpace D`. -/
@[simp]
theorem quotientHomeomorphVLocus_apply_coe {D : Set (Submodule R M)} (N : Submodule R M)
    {D' : Set (Submodule R (M ⧸ N))} (hcon : ∀ L' ∈ D', L'.comap N.mkQ ∈ D)
    (hpush : ∀ L ∈ D, N ≤ L → L.map N.mkQ ∈ D') (L' : SubsemimoduleSpace D') :
    (quotientHomeomorphVLocus N hcon hpush L' : SubsemimoduleSpace D) =
      pullbackMap N.mkQ hcon L' := by
  rfl

/-- Underlying submodule of `(quotientHomeomorphVLocus N hcon hpush).symm L`. -/
@[simp]
theorem quotientHomeomorphVLocus_symm_toSubmodule {D : Set (Submodule R M)} (N : Submodule R M)
    {D' : Set (Submodule R (M ⧸ N))} (hcon : ∀ L' ∈ D', L'.comap N.mkQ ∈ D)
    (hpush : ∀ L ∈ D, N ≤ L → L.map N.mkQ ∈ D') (L : vLocus D N) :
    ((quotientHomeomorphVLocus N hcon hpush).symm L).toSubmodule =
      L.1.toSubmodule.map N.mkQ := by
  rfl

/-- Quotient homeomorphism specialization for `properSubmodules`. -/
def quotientHomeomorphVLocus_proper (N : Submodule R M) :
    SubsemimoduleSpace (properSubmodules R (M ⧸ N)) ≃ₜ vLocus (properSubmodules R M) N :=
  quotientHomeomorphVLocus N
    (fun L' hL' ↦ mem_properSubmodules_iff.mpr fun htop ↦
      ne_top_of_mem_properSubmodules hL'
        (by
          rw [← Submodule.map_comap_eq_of_surjective N.mkQ_surjective L', htop,
            Submodule.map_top, LinearMap.range_eq_top.mpr N.mkQ_surjective]))
    (fun L hL hNL ↦ mem_properSubmodules_iff.mpr fun htop ↦
      ne_top_of_mem_properSubmodules hL
        (by
          rw [← (Submodule.comap_map_eq N.mkQ L).trans (sup_eq_left.mpr (N.ker_mkQ.le.trans hNL)),
            htop, Submodule.comap_top]))

/-- Quotient homeomorphism specialization for `subtractiveSubmodules` over a ring. -/
def quotientHomeomorphVLocus_subtractive (N : Submodule R M) :
    SubsemimoduleSpace (subtractiveSubmodules R (M ⧸ N)) ≃ₜ
      vLocus (subtractiveSubmodules R M) N :=
  quotientHomeomorphVLocus N
    (fun L' hL' ↦ mem_subtractiveSubmodules_iff.mpr ⟨fun htop ↦
      ne_top_of_mem_subtractiveSubmodules hL'
        (by
          rw [← Submodule.map_comap_eq_of_surjective N.mkQ_surjective L', htop,
            Submodule.map_top, LinearMap.range_eq_top.mpr N.mkQ_surjective]),
      Submodule.instIsSubtractiveOfRing _⟩)
    (fun L hL hNL ↦ mem_subtractiveSubmodules_iff.mpr ⟨fun htop ↦
      ne_top_of_mem_subtractiveSubmodules hL
        (by
          rw [← (Submodule.comap_map_eq N.mkQ L).trans (sup_eq_left.mpr (N.ker_mkQ.le.trans hNL)),
            htop, Submodule.comap_top]),
      Submodule.instIsSubtractiveOfRing _⟩)

/-- Quotient homeomorphism specialization for `maximalSubmodules`. -/
def quotientHomeomorphVLocus_maximal (N : Submodule R M) :
    SubsemimoduleSpace (maximalSubmodules R (M ⧸ N)) ≃ₜ vLocus (maximalSubmodules R M) N :=
  quotientHomeomorphVLocus N
    (fun L' hL' ↦ by
      rw [mem_maximalSubmodules_iff] at hL' ⊢
      refine ⟨fun htop ↦ hL'.ne_top ?_, fun K hK ↦ ?_⟩
      · rw [← Submodule.map_comap_eq_of_surjective N.mkQ_surjective L', htop, Submodule.map_top,
          LinearMap.range_eq_top.mpr N.mkQ_surjective]
      · have hNK : N ≤ K := by
          have hker : LinearMap.ker N.mkQ ≤ L'.comap N.mkQ := by
            rw [← Submodule.comap_bot N.mkQ]
            exact Submodule.comap_mono bot_le
          exact (N.ker_mkQ.symm.le.trans hker).trans hK.le
        have hlt' : L' < K.map N.mkQ := by
          refine lt_of_le_of_ne ?_ fun heq ↦ hK.ne ?_
          · rw [← Submodule.map_comap_eq_of_surjective N.mkQ_surjective L']
            exact Submodule.map_mono hK.le
          · rw [← (Submodule.comap_map_eq N.mkQ K).trans
              (sup_eq_left.mpr (N.ker_mkQ.le.trans hNK)), ← heq]
        have hmap_top : K.map N.mkQ = ⊤ := hL'.2 _ hlt'
        rw [← (Submodule.comap_map_eq N.mkQ K).trans (sup_eq_left.mpr (N.ker_mkQ.le.trans hNK)),
          hmap_top, Submodule.comap_top])
    (fun L hL hNL ↦ by
      rw [mem_maximalSubmodules_iff] at hL ⊢
      refine ⟨fun htop ↦ hL.ne_top ?_, fun K' hK' ↦ ?_⟩
      · rw [← (Submodule.comap_map_eq N.mkQ L).trans (sup_eq_left.mpr (N.ker_mkQ.le.trans hNL)),
          htop, Submodule.comap_top]
      · have hlt : L < K'.comap N.mkQ := by
          refine lt_of_le_of_ne ?_ fun heq ↦ hK'.ne ?_
          · rw [← (Submodule.comap_map_eq N.mkQ L).trans
              (sup_eq_left.mpr (N.ker_mkQ.le.trans hNL))]
            exact Submodule.comap_mono hK'.le
          · rw [← Submodule.map_comap_eq_of_surjective N.mkQ_surjective K', heq]
        have hcomap_top : K'.comap N.mkQ = ⊤ := hL.2 _ hlt
        rw [← Submodule.map_comap_eq_of_surjective N.mkQ_surjective K', hcomap_top,
          Submodule.map_top, LinearMap.range_eq_top.mpr N.mkQ_surjective])

/-- Quotient homeomorphism specialization for `irreducibleSubmodules`. -/
def quotientHomeomorphVLocus_irreducible (N : Submodule R M) :
    SubsemimoduleSpace (irreducibleSubmodules R (M ⧸ N)) ≃ₜ
      vLocus (irreducibleSubmodules R M) N :=
  quotientHomeomorphVLocus N
    (fun L' hL' ↦ by
      rw [mem_irreducibleSubmodules_iff, InfIrred, not_isMax_iff_ne_top] at hL' ⊢
      refine ⟨fun htop ↦ hL'.1 ?_, fun A B hAB ↦ ?_⟩
      · rw [← Submodule.map_comap_eq_of_surjective N.mkQ_surjective L', htop, Submodule.map_top,
          LinearMap.range_eq_top.mpr N.mkQ_surjective]
      · have hNA : N ≤ A := by
          have hker : LinearMap.ker N.mkQ ≤ L'.comap N.mkQ :=
            Submodule.comap_bot N.mkQ ▸ Submodule.comap_mono bot_le
          exact (N.ker_mkQ.symm.le.trans hker).trans (hAB ▸ inf_le_left)
        have hNB : N ≤ B := by
          have hker : LinearMap.ker N.mkQ ≤ L'.comap N.mkQ :=
            Submodule.comap_bot N.mkQ ▸ Submodule.comap_mono bot_le
          exact (N.ker_mkQ.symm.le.trans hker).trans (hAB ▸ inf_le_right)
        have hmap_inf : A.map N.mkQ ⊓ B.map N.mkQ = L' := by
          apply Submodule.comap_injective_of_surjective N.mkQ_surjective
          rw [Submodule.comap_inf,
            (Submodule.comap_map_eq N.mkQ A).trans (sup_eq_left.mpr (N.ker_mkQ.le.trans hNA)),
            (Submodule.comap_map_eq N.mkQ B).trans (sup_eq_left.mpr (N.ker_mkQ.le.trans hNB)), hAB]
        rcases hL'.2 hmap_inf with hA' | hB'
        · exact Or.inl
            (((Submodule.comap_map_eq N.mkQ A).trans
              (sup_eq_left.mpr (N.ker_mkQ.le.trans hNA))).symm.trans
              (congrArg (Submodule.comap N.mkQ) hA'))
        · exact Or.inr
            (((Submodule.comap_map_eq N.mkQ B).trans
              (sup_eq_left.mpr (N.ker_mkQ.le.trans hNB))).symm.trans
              (congrArg (Submodule.comap N.mkQ) hB')))
    (fun L hL hNL ↦ by
      rw [mem_irreducibleSubmodules_iff, InfIrred, not_isMax_iff_ne_top] at hL ⊢
      refine ⟨fun htop ↦ hL.1 ?_, fun A' B' hAB' ↦ ?_⟩
      · rw [← (Submodule.comap_map_eq N.mkQ L).trans (sup_eq_left.mpr (N.ker_mkQ.le.trans hNL)),
          htop, Submodule.comap_top]
      · have hcomap_inf : A'.comap N.mkQ ⊓ B'.comap N.mkQ = L := by
          rw [← Submodule.comap_inf, hAB']
          exact (Submodule.comap_map_eq N.mkQ L).trans (sup_eq_left.mpr (N.ker_mkQ.le.trans hNL))
        rcases hL.2 hcomap_inf with hA | hB
        · exact Or.inl
            ((Submodule.map_comap_eq_of_surjective N.mkQ_surjective A').symm.trans
              (congrArg (Submodule.map N.mkQ) hA))
        · exact Or.inr
            ((Submodule.map_comap_eq_of_surjective N.mkQ_surjective B').symm.trans
              (congrArg (Submodule.map N.mkQ) hB)))

/-- Quotient homeomorphism specialization for `completelyIrreducibleSubmodules`. -/
def quotientHomeomorphVLocus_completelyIrreducible (N : Submodule R M) :
    SubsemimoduleSpace (completelyIrreducibleSubmodules R (M ⧸ N)) ≃ₜ
      vLocus (completelyIrreducibleSubmodules R M) N :=
  quotientHomeomorphVLocus N
    (fun L' hL' ↦ by
      rw [mem_completelyIrreducibleSubmodules_iff] at hL' ⊢
      intro S hS
      have hNK : ∀ K ∈ S, N ≤ K := fun K hK ↦ by
        have hker : LinearMap.ker N.mkQ ≤ L'.comap N.mkQ :=
          Submodule.comap_bot N.mkQ ▸ Submodule.comap_mono bot_le
        exact (N.ker_mkQ.symm.le.trans hker).trans (hS ▸ sInf_le hK)
      have hsInf' : sInf (Submodule.map N.mkQ '' S) = L' := by
        apply Submodule.comap_injective_of_surjective N.mkQ_surjective
        rw [← hS]
        ext x
        simp only [Submodule.mem_comap, Submodule.mem_sInf, Set.mem_image, forall_exists_index,
          and_imp, forall_apply_eq_imp_iff₂]
        refine ⟨fun h K hKS ↦ ?_, fun h K hKS ↦ ?_⟩
        · have hmem := h K hKS
          rwa [← Submodule.mem_comap,
            (Submodule.comap_map_eq N.mkQ K).trans
              (sup_eq_left.mpr (N.ker_mkQ.le.trans (hNK K hKS)))] at hmem
        · rw [← Submodule.mem_comap,
            (Submodule.comap_map_eq N.mkQ K).trans
              (sup_eq_left.mpr (N.ker_mkQ.le.trans (hNK K hKS)))]
          exact h K hKS
      obtain ⟨K, hKS, hKe⟩ := hL' (Submodule.map N.mkQ '' S) hsInf'
      have hEq : K = L'.comap N.mkQ :=
        ((Submodule.comap_map_eq N.mkQ K).trans
          (sup_eq_left.mpr (N.ker_mkQ.le.trans (hNK K hKS)))).symm.trans
          (congrArg (Submodule.comap N.mkQ) hKe)
      exact hEq ▸ hKS)
    (fun L hL hNL ↦ by
      rw [mem_completelyIrreducibleSubmodules_iff] at hL ⊢
      intro S' hS'
      have hsInf : sInf (Submodule.comap N.mkQ '' S') = L := by
        rw [← (Submodule.comap_map_eq N.mkQ L).trans (sup_eq_left.mpr (N.ker_mkQ.le.trans hNL)),
          ← hS']
        ext x
        simp only [Submodule.mem_sInf, Set.mem_image, forall_exists_index, and_imp,
          forall_apply_eq_imp_iff₂, Submodule.mem_comap]
      obtain ⟨K', hKS', hKe⟩ := hL (Submodule.comap N.mkQ '' S') hsInf
      have hEq : K' = L.map N.mkQ :=
        (Submodule.map_comap_eq_of_surjective N.mkQ_surjective K').symm.trans
          (congrArg (Submodule.map N.mkQ) hKe)
      exact hEq ▸ hKS')

end Ring

section CommRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Quotient homeomorphism specialization for `primeSubmodules`. -/
def quotientHomeomorphVLocus_prime (N : Submodule R M) :
    SubsemimoduleSpace (primeSubmodules R (M ⧸ N)) ≃ₜ vLocus (primeSubmodules R M) N :=
  quotientHomeomorphVLocus N
    (fun _ hL' ↦ mem_primeSubmodules_iff.mpr
      (Submodule.isPrime_comap_mkQ_iff.mpr (mem_primeSubmodules_iff.mp hL')))
    (fun _ hL hNL ↦ mem_primeSubmodules_iff.mpr
      ((Submodule.isPrime_map_mkQ_iff hNL).mpr (mem_primeSubmodules_iff.mp hL)))

/-- Quotient homeomorphism specialization for `primarySubmodules`. -/
def quotientHomeomorphVLocus_primary (N : Submodule R M) :
    SubsemimoduleSpace (primarySubmodules R (M ⧸ N)) ≃ₜ vLocus (primarySubmodules R M) N :=
  quotientHomeomorphVLocus N
    (fun _ hL' ↦ mem_primarySubmodules_iff.mpr
      (Submodule.isPrimary_comap_mkQ_iff.mpr (mem_primarySubmodules_iff.mp hL')))
    (fun _ hL hNL ↦ mem_primarySubmodules_iff.mpr
      ((Submodule.isPrimary_map_mkQ_iff hNL).mpr (mem_primarySubmodules_iff.mp hL)))

/-- Quotient homeomorphism specialization for `primalSubmodules`. -/
def quotientHomeomorphVLocus_primal (N : Submodule R M) :
    SubsemimoduleSpace (primalSubmodules R (M ⧸ N)) ≃ₜ vLocus (primalSubmodules R M) N :=
  quotientHomeomorphVLocus N
    (fun L' hL' ↦ by
      rw [mem_primalSubmodules_iff, Submodule.isPrimal_iff_add_notMem] at hL' ⊢
      have hprm : (L'.comap N.mkQ).primeToSet = L'.primeToSet := by
        ext r
        simp only [Submodule.mem_primeToSet_iff, Submodule.mem_comap, map_smul]
        exact ⟨fun h y ↦ by obtain ⟨x, rfl⟩ := N.mkQ_surjective y; exact h x,
          fun h x ↦ h (N.mkQ x)⟩
      refine ⟨fun htop ↦ hL'.1 ?_, fun a b ha hb ↦ ?_⟩
      · rw [← Submodule.map_comap_eq_of_surjective N.mkQ_surjective L', htop, Submodule.map_top,
          LinearMap.range_eq_top.mpr N.mkQ_surjective]
      · rw [hprm] at ha hb ⊢
        exact hL'.2 ha hb)
    (fun L hL hNL ↦ by
      rw [mem_primalSubmodules_iff, Submodule.isPrimal_iff_add_notMem] at hL ⊢
      have hprm : (L.map N.mkQ).primeToSet = L.primeToSet := by
        have hmap_mem : ∀ x : M, N.mkQ x ∈ L.map N.mkQ ↔ x ∈ L := fun x ↦ by
          rw [← Submodule.mem_comap,
            (Submodule.comap_map_eq N.mkQ L).trans (sup_eq_left.mpr (N.ker_mkQ.le.trans hNL))]
        ext r
        simp only [Submodule.mem_primeToSet_iff]
        refine ⟨fun h x hrx ↦ ?_, fun h y hry ↦ ?_⟩
        · exact (hmap_mem x).mp (h (N.mkQ x) (by rw [← map_smul]; exact (hmap_mem _).mpr hrx))
        · obtain ⟨x, rfl⟩ := N.mkQ_surjective y
          rw [← map_smul, hmap_mem] at hry
          exact (hmap_mem x).mpr (h x hry)
      refine ⟨fun htop ↦ hL.1 ?_, fun a b ha hb ↦ ?_⟩
      · rw [← (Submodule.comap_map_eq N.mkQ L).trans (sup_eq_left.mpr (N.ker_mkQ.le.trans hNL)),
          htop, Submodule.comap_top]
      · rw [hprm] at ha hb ⊢
        exact hL.2 ha hb)

/-- Quotient homeomorphism specialization for `semiprimeSubmodules`. -/
def quotientHomeomorphVLocus_semiprime (N : Submodule R M) :
    SubsemimoduleSpace (semiprimeSubmodules R (M ⧸ N)) ≃ₜ vLocus (semiprimeSubmodules R M) N :=
  quotientHomeomorphVLocus N
    (fun L' hL' ↦ by
      rw [mem_semiprimeSubmodules_iff] at hL' ⊢
      refine ⟨fun htop ↦ hL'.1 ?_, ?_⟩
      · rw [← Submodule.map_comap_eq_of_surjective N.mkQ_surjective L', htop, Submodule.map_top,
          LinearMap.range_eq_top.mpr N.mkQ_surjective]
      · obtain ⟨S', hS'_prime, hS'_eq⟩ :=
          Submodule.isPrimeIntersection_iff_exists_sInf_isPrime.mp hL'.2
        rw [Submodule.isPrimeIntersection_iff_exists_sInf_isPrime]
        refine ⟨(fun P' : Submodule R (M ⧸ N) ↦ P'.comap N.mkQ) '' S', ?_, ?_⟩
        · rintro _ ⟨P', hP', rfl⟩
          exact Submodule.isPrime_comap_mkQ_iff.mpr (hS'_prime P' hP')
        · ext x
          rw [Submodule.mem_sInf, Submodule.mem_comap, ← hS'_eq, Submodule.mem_sInf]
          exact ⟨fun h P' hP' ↦ h (P'.comap N.mkQ) ⟨P', hP', rfl⟩,
            fun h _ ⟨P', hP', hEq⟩ ↦ hEq ▸ h P' hP'⟩)
    (fun L hL hNL ↦ by
      rw [mem_semiprimeSubmodules_iff] at hL ⊢
      refine ⟨fun htop ↦ hL.1 ?_, ?_⟩
      · rw [← (Submodule.comap_map_eq N.mkQ L).trans (sup_eq_left.mpr (N.ker_mkQ.le.trans hNL)),
          htop, Submodule.comap_top]
      · obtain ⟨S, hS_prime, hS_eq⟩ :=
          Submodule.isPrimeIntersection_iff_exists_sInf_isPrime.mp hL.2
        rw [Submodule.isPrimeIntersection_iff_exists_sInf_isPrime]
        refine ⟨(fun P : Submodule R M ↦ P.map N.mkQ) '' S, ?_, ?_⟩
        · rintro _ ⟨P, hP, rfl⟩
          have hNP : N ≤ P := hNL.trans (hS_eq ▸ sInf_le hP)
          exact (Submodule.isPrime_map_mkQ_iff hNP).mpr (hS_prime P hP)
        · ext y
          obtain ⟨x, rfl⟩ := N.mkQ_surjective y
          rw [Submodule.mem_sInf]
          have hmap_mem : ∀ K : Submodule R M, N ≤ K → (N.mkQ x ∈ K.map N.mkQ ↔ x ∈ K) :=
            fun K hNK ↦ by
              rw [← Submodule.mem_comap, (Submodule.comap_map_eq N.mkQ K).trans
                (sup_eq_left.mpr (N.ker_mkQ.le.trans hNK))]
          rw [hmap_mem L hNL, ← hS_eq, Submodule.mem_sInf]
          refine ⟨fun h P hP ↦ ?_, fun h _ ⟨P, hP, hEq⟩ ↦ ?_⟩
          · have hNP : N ≤ P := hNL.trans (hS_eq ▸ sInf_le hP)
            exact (hmap_mem P hNP).mp (h (P.map N.mkQ) ⟨P, hP, rfl⟩)
          · have hNP : N ≤ P := hNL.trans (hS_eq ▸ sInf_le hP)
            exact hEq ▸ (hmap_mem P hNP).mpr (h P hP))

end CommRing

end PullbackMaps

end Papers.arxiv_2303_00267

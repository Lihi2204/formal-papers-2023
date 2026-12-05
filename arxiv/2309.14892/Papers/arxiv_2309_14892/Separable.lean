module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Legat, Julien M. Hendrickx,
   "Combinatorial Characterization for Global Identifiability of Separable Networks with Partial
   Excitation and Measurement", arXiv:2309.14892 (v1), https://arxiv.org/abs/2309.14892v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_14892.Identifiability
public import Papers.arxiv_2309_14892.PathCollections

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Logic.Equiv.Sum

/-!
# Separable Networks and Global Identifiability Characterization

This module formalizes separable dynamical networks, their explicit block construction generalizing
the decoupled network, the block upper-triangular cancellation making the global transfer matrix
affine in the unknown edges, the resulting equivalence between local and global identifiability,
the determinant characterization of generic global identifiability, and a counterexample to the
determinant-equals-`m_∘` formula slip under standard Lean axioms.

## Main declarations

* `DynamicalNetwork.IsSeparablePartition`, `DynamicalNetwork.IsSeparable`: vertex bipartitions
  isolating measured nodes in `S` and excited nodes outside `S`, with known edges internal to each
  part and unknown edges directed from `Sᶜ` to `S`.
* `DynamicalNetwork.separableNetwork`, `DynamicalNetwork.decoupledNetwork_eq_separableNetwork`,
  `DynamicalNetwork.separableNetwork_globalTransferMatrix_eq`: explicit two-subgraph network
  constructor on `VC ⊕ VB`, its identification with `decoupledNetwork`, and the explicit block
  transfer formula `C^\dag T(G_C) G^\odot T(G_B) B^\dag`.
* `DynamicalNetwork.IsUnknownSupported.mul_closedLoopMatrix_mul_eq_zero`,
  `DynamicalNetwork.IsSeparable.closedLoopMatrix_sub_eq`,
  `DynamicalNetwork.IsSeparable.globalTransferMatrix_sub_eq`: exact vanishing of second-order
  unknown-perturbation terms and stability invariance on separable networks.
* `DynamicalNetwork.IsSeparable.isLocallyIdentifiableAt_iff_isGloballyIdentifiableAt`,
  `IsSeparable.isGenericallyLocallyIdentifiable_iff_isGenericallyGloballyIdentifiable`:
  equivalence of local and global identifiability (pointwise and generically) on separable networks.
* `DynamicalNetwork.IsSeparable.separable_global_identifiability_dichotomy`,
  `DynamicalNetwork.IsSeparable.isGenericallyGloballyIdentifiable_iff_ae_det_ne_zero`,
  `DynamicalNetwork.IsSeparable.isGenericallyGloballyIdentifiable_iff_exists_det_ne_zero`,
  `DynamicalNetwork.det_sensitivitySquareMatrix_ne_zero_iff_separable_implication`: generic
  global identifiability dichotomy and repaired `det K ≠ 0` characterization.
* `detEqNumUnknownCounterexampleNet`, `detEqNumUnknownCounterexampleMat`,
  `detEqNumUnknownCounterexample`: Schur-stable separable network with `m_∘ = n_B n_C = 1` where
  the block implication holds and `det K(G) = 2 ≠ 1 = m_∘`.

## Source correspondence

From `arXiv:2309.14892v1`:

* Section III (`3-separable.tex`), Definition 3.1 (`def:separable_net`, `eq:def_separable_net`):
  `DynamicalNetwork.IsSeparablePartition`, `DynamicalNetwork.IsSeparable`,
  `DynamicalNetwork.separableNetwork`, `DynamicalNetwork.isSeparablePartition_separableNetwork`,
  `DynamicalNetwork.isSeparable_separableNetwork`,
  `DynamicalNetwork.decoupledNetwork_eq_separableNetwork`,
  `DynamicalNetwork.isSeparable_decoupledNetwork`.
* Section III (`3-separable.tex`), Proposition 3.1 (`prop:separable_global_decoupled`):
  `DynamicalNetwork.IsUnknownSupported.mul_closedLoopMatrix_mul_eq_zero`,
  `DynamicalNetwork.IsSeparable.globalTransferMatrix_sub_eq`,
  `DynamicalNetwork.IsSeparable.isLocallyIdentifiableAt_iff_isGloballyIdentifiableAt`,
  `IsSeparable.isGenericallyLocallyIdentifiable_iff_isGenericallyGloballyIdentifiable`,
  `DynamicalNetwork.separableNetwork_globalTransferMatrix_eq`.
* Section III (`3-separable.tex`), Theorem 3.1 (`thm:identif_separable_detK`):
  `DynamicalNetwork.IsSeparable.separable_global_identifiability_dichotomy`,
  `DynamicalNetwork.IsSeparable.isGenericallyGloballyIdentifiable_iff_ae_det_ne_zero`,
  `DynamicalNetwork.IsSeparable.isGenericallyGloballyIdentifiable_iff_exists_det_ne_zero`,
  `DynamicalNetwork.det_sensitivitySquareMatrix_ne_zero_iff_separable_implication`.

## Formalization Notes

* `arXiv:2309.14892v1`, Section III (`3-separable.tex`, line 154, Theorem 3.1): the concluding
  sentence states that `\det K = m_∘` is equivalent to the implication
  `C^\dag T(G_C) Δ T(G_B) B^\dag = 0 ⇒ Δ = 0` (`eq:CTDeltaTB_Delta_net_separable`). In fact the
  implication is equivalent to `rank K = m_∘`, i.e. `\det K ≠ 0` when `m_∘ = n_B n_C`.
  Formalized in `detEqNumUnknownCounterexample`, where `det K(G) = 2 ≠ 0` and the implication
  holds while `m_∘ = 1`, refuting `\det K = m_∘` on a Schur-stable separable network.
-/

@[expose] public section

open Filter Matrix MeasureTheory Metric Set Topology
open scoped Kronecker Matrix.Norms.Operator

namespace Papers.arxiv_2309_14892

/-! ### 1. Separable Network Definitions and Block Construction -/

namespace DynamicalNetwork

section SeparableDefinitions

variable {V : Type*} [Fintype V] [DecidableEq V] (net : DynamicalNetwork V)

/-- A vertex subset `S` defines a separable partition of `net` if all measured nodes lie in `S`,
all excited nodes lie outside `S`, no known edge crosses between `S` and `Sᶜ`, and every unknown
edge is directed from outside `S` into `S`. -/
def IsSeparablePartition (S : Finset V) : Prop :=
  (∀ c ∈ net.measuredNodes, c ∈ S) ∧
  (∀ b ∈ net.excitedNodes, b ∉ S) ∧
  (∀ e ∈ net.knownEdges, (e.1 ∈ S → e.2 ∈ S) ∧ (e.1 ∉ S → e.2 ∉ S)) ∧
  (∀ e ∈ net.unknownEdges, e.1 ∉ S ∧ e.2 ∈ S)

theorem isSeparablePartition_def (S : Finset V) :
    net.IsSeparablePartition S ↔
      (∀ c ∈ net.measuredNodes, c ∈ S) ∧
      (∀ b ∈ net.excitedNodes, b ∉ S) ∧
      (∀ e ∈ net.knownEdges, (e.1 ∈ S → e.2 ∈ S) ∧ (e.1 ∉ S → e.2 ∉ S)) ∧
      (∀ e ∈ net.unknownEdges, e.1 ∉ S ∧ e.2 ∈ S) :=
  Iff.rfl

/-- A dynamical network is separable if its vertices admit a separable partition isolating the
measured subgraph from the excited subgraph. -/
def IsSeparable : Prop :=
  ∃ S : Finset V, net.IsSeparablePartition S

theorem isSeparable_def :
    net.IsSeparable ↔ ∃ S : Finset V, net.IsSeparablePartition S :=
  Iff.rfl

section PartitionLemmas

variable {net} {S : Finset V} (hS : net.IsSeparablePartition S)

include hS in
theorem IsSeparablePartition.mem_of_mem_measuredNodes {c : V} (hc : c ∈ net.measuredNodes) :
    c ∈ S :=
  hS.1 c hc

include hS in
theorem IsSeparablePartition.notMem_of_mem_excitedNodes {b : V} (hb : b ∈ net.excitedNodes) :
    b ∉ S :=
  hS.2.1 b hb

include hS in
theorem IsSeparablePartition.mem_snd_of_mem_knownEdges {e : V × V}
    (he : e ∈ net.knownEdges) (h1 : e.1 ∈ S) : e.2 ∈ S :=
  (hS.2.2.1 e he).1 h1

include hS in
theorem IsSeparablePartition.notMem_snd_of_mem_knownEdges {e : V × V}
    (he : e ∈ net.knownEdges) (h1 : e.1 ∉ S) : e.2 ∉ S :=
  (hS.2.2.1 e he).2 h1

include hS in
theorem IsSeparablePartition.notMem_fst_of_mem_unknownEdges {e : V × V}
    (he : e ∈ net.unknownEdges) : e.1 ∉ S :=
  (hS.2.2.2 e he).1

include hS in
theorem IsSeparablePartition.mem_snd_of_mem_unknownEdges {e : V × V}
    (he : e ∈ net.unknownEdges) : e.2 ∈ S :=
  (hS.2.2.2 e he).2

include hS in
theorem IsSeparablePartition.notMem_allEdges_of_notMem_of_mem {i j : V}
    (hi : i ∉ S) (hj : j ∈ S) : (j, i) ∉ net.allEdges := by
  rw [allEdges_def, Finset.mem_union]
  rintro (hk | hu)
  · exact hi (hS.mem_snd_of_mem_knownEdges hk hj)
  · exact hS.notMem_fst_of_mem_unknownEdges hu hj

include hS in
theorem IsSeparablePartition.entry_eq_zero_of_isSupported {G : Matrix V V ℂ}
    (hG : net.IsSupported G) {i j : V} (hi : i ∉ S) (hj : j ∈ S) :
    G i j = 0 :=
  hG i j (hS.notMem_allEdges_of_notMem_of_mem hi hj)

include hS in
theorem IsSeparablePartition.mem_and_notMem_of_isUnknownSupported {Δ : Matrix V V ℂ}
    (hΔ : net.IsUnknownSupported Δ) {i j : V} (hij : Δ i j ≠ 0) :
    i ∈ S ∧ j ∉ S := by
  have hu : (j, i) ∈ net.unknownEdges := by
    by_contra hnot
    exact hij (hΔ i j hnot)
  exact ⟨hS.mem_snd_of_mem_unknownEdges hu, hS.notMem_fst_of_mem_unknownEdges hu⟩

end PartitionLemmas

end SeparableDefinitions

section SeparableBlockConstructor

/-- Excitation selection matrix `B^\dag` on the excited subgraph `VB`. -/
def subExcitationMatrix {VB : Type*} [DecidableEq VB] (excB : Finset VB) :
    Matrix VB excB ℂ :=
  Matrix.of fun v b ↦ if v = b.1 then 1 else 0

theorem subExcitationMatrix_def {VB : Type*} [DecidableEq VB] (excB : Finset VB) :
    subExcitationMatrix excB = Matrix.of fun v b ↦ if v = b.1 then 1 else 0 := rfl

@[simp, grind =]
theorem subExcitationMatrix_apply {VB : Type*} [DecidableEq VB]
    (excB : Finset VB) (v : VB) (b : excB) :
    subExcitationMatrix excB v b = if v = b.1 then 1 else 0 := rfl

/-- Measurement selection matrix `C^\dag` on the measured subgraph `VC`. -/
def subMeasurementMatrix {VC : Type*} [DecidableEq VC] (measC : Finset VC) :
    Matrix measC VC ℂ :=
  Matrix.of fun c v ↦ if v = c.1 then 1 else 0

theorem subMeasurementMatrix_def {VC : Type*} [DecidableEq VC] (measC : Finset VC) :
    subMeasurementMatrix measC = Matrix.of fun c v ↦ if v = c.1 then 1 else 0 := rfl

@[simp, grind =]
theorem subMeasurementMatrix_apply {VC : Type*} [DecidableEq VC]
    (measC : Finset VC) (c : measC) (v : VC) :
    subMeasurementMatrix measC c v = if v = c.1 then 1 else 0 := rfl

/-- Explicit block construction of a separable network on `VC ⊕ VB` with known edges `knownC` in
the measured subgraph `VC`, known edges `knownB` in the excited subgraph `VB`, unknown edges
`unknownCB` from `VB` to `VC`, excited nodes `excB ⊆ VB`, and measured nodes `measC ⊆ VC`. -/
def separableNetwork {VC VB : Type*} [Fintype VC] [DecidableEq VC]
    [Fintype VB] [DecidableEq VB]
    (knownC : Finset (VC × VC)) (knownB : Finset (VB × VB))
    (unknownCB : Finset (VB × VC)) (excB : Finset VB) (measC : Finset VC) :
    DynamicalNetwork (VC ⊕ VB) where
  knownEdges :=
    knownC.map ⟨fun e ↦ (Sum.inl e.1, Sum.inl e.2), by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      simp only [Prod.mk.injEq, Sum.inl.injEq] at h
      exact Prod.ext h.1 h.2⟩ ∪
    knownB.map ⟨fun e ↦ (Sum.inr e.1, Sum.inr e.2), by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      simp only [Prod.mk.injEq, Sum.inr.injEq] at h
      exact Prod.ext h.1 h.2⟩
  unknownEdges :=
    unknownCB.map ⟨fun e ↦ (Sum.inr e.1, Sum.inl e.2), by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      simp only [Prod.mk.injEq, Sum.inr.injEq, Sum.inl.injEq] at h
      exact Prod.ext h.1 h.2⟩
  disjoint_edges := by
    rw [Finset.disjoint_left]
    intro e hek heu
    simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk] at hek heu
    rcases heu with ⟨⟨j, i⟩, _, rfl⟩
    rcases hek with ⟨⟨a, b⟩, _, h⟩ | ⟨⟨a, b⟩, _, h⟩ <;> simp at h
  excitedNodes := excB.image Sum.inr
  measuredNodes := measC.image Sum.inl

section SeparableNetworkAPI

variable {VC VB : Type*} [Fintype VC] [DecidableEq VC] [Fintype VB] [DecidableEq VB]
  (knownC : Finset (VC × VC)) (knownB : Finset (VB × VB))
  (unknownCB : Finset (VB × VC)) (excB : Finset VB) (measC : Finset VC)

private theorem mem_separableNetwork_knownEdges_iff {e : (VC ⊕ VB) × (VC ⊕ VB)} :
    e ∈ (separableNetwork knownC knownB unknownCB excB measC).knownEdges ↔
      (∃ a ∈ knownC, (Sum.inl a.1, Sum.inl a.2) = e) ∨
      (∃ a ∈ knownB, (Sum.inr a.1, Sum.inr a.2) = e) := by
  change e ∈ knownC.map _ ∪ knownB.map _ ↔ _
  simp

private theorem mem_separableNetwork_unknownEdges_iff {e : (VC ⊕ VB) × (VC ⊕ VB)} :
    e ∈ (separableNetwork knownC knownB unknownCB excB measC).unknownEdges ↔
      ∃ a ∈ unknownCB, (Sum.inr a.1, Sum.inl a.2) = e := by
  change e ∈ unknownCB.map _ ↔ _
  simp

private theorem mem_separableNetwork_knownEdges_inl_inl {i j : VC} :
    (Sum.inl j, Sum.inl i) ∈
        (separableNetwork knownC knownB unknownCB excB measC).knownEdges ↔
      (j, i) ∈ knownC := by
  simp [mem_separableNetwork_knownEdges_iff]

private theorem mem_separableNetwork_knownEdges_inr_inr {i j : VB} :
    (Sum.inr j, Sum.inr i) ∈
        (separableNetwork knownC knownB unknownCB excB measC).knownEdges ↔
      (j, i) ∈ knownB := by
  simp [mem_separableNetwork_knownEdges_iff]

private theorem mem_separableNetwork_unknownEdges_inr_inl {i : VC} {j : VB} :
    (Sum.inr j, Sum.inl i) ∈
        (separableNetwork knownC knownB unknownCB excB measC).unknownEdges ↔
      (j, i) ∈ unknownCB := by
  simp [mem_separableNetwork_unknownEdges_iff]

/-- Canonical equivalence between `excB` and the excited nodes of `separableNetwork`. -/
def separableExcitedEquiv :
    excB ≃ (separableNetwork knownC knownB unknownCB excB measC).excitedNodes where
  toFun b := ⟨Sum.inr b.1, Finset.mem_image_of_mem Sum.inr b.2⟩
  invFun
    | ⟨Sum.inr v, h⟩ => ⟨v, by
        have hv : Sum.inr v ∈ excB.image Sum.inr := h
        simpa using hv⟩
    | ⟨Sum.inl v, h⟩ => False.elim (by
        have hv : Sum.inl v ∈ excB.image Sum.inr := h
        simp at hv)
  left_inv _ := rfl
  right_inv b := by
    rcases b with ⟨x, hx⟩
    have hmem : x ∈ excB.image Sum.inr := hx
    rcases Finset.mem_image.mp hmem with ⟨v, _, rfl⟩
    rfl

@[simp, grind =]
theorem separableExcitedEquiv_apply_val (b : excB) :
    (separableExcitedEquiv knownC knownB unknownCB excB measC b).1 = Sum.inr b.1 := rfl

/-- Canonical equivalence between `measC` and the measured nodes of `separableNetwork`. -/
def separableMeasuredEquiv :
    measC ≃ (separableNetwork knownC knownB unknownCB excB measC).measuredNodes where
  toFun c := ⟨Sum.inl c.1, Finset.mem_image_of_mem Sum.inl c.2⟩
  invFun
    | ⟨Sum.inl v, h⟩ => ⟨v, by
        have hv : Sum.inl v ∈ measC.image Sum.inl := h
        simpa using hv⟩
    | ⟨Sum.inr v, h⟩ => False.elim (by
        have hv : Sum.inr v ∈ measC.image Sum.inl := h
        simp at hv)
  left_inv _ := rfl
  right_inv c := by
    rcases c with ⟨x, hx⟩
    have hmem : x ∈ measC.image Sum.inl := hx
    rcases Finset.mem_image.mp hmem with ⟨v, _, rfl⟩
    rfl

@[simp, grind =]
theorem separableMeasuredEquiv_apply_val (c : measC) :
    (separableMeasuredEquiv knownC knownB unknownCB excB measC c).1 = Sum.inl c.1 := rfl

@[simp]
theorem numUnknown_separableNetwork :
    (separableNetwork knownC knownB unknownCB excB measC).numUnknown = unknownCB.card := by
  change (unknownCB.map _).card = unknownCB.card
  simp

@[simp]
theorem numExcited_separableNetwork :
    (separableNetwork knownC knownB unknownCB excB measC).numExcited = excB.card := by
  change (excB.image Sum.inr).card = excB.card
  exact Finset.card_image_of_injective _ Sum.inr_injective

@[simp]
theorem numMeasured_separableNetwork :
    (separableNetwork knownC knownB unknownCB excB measC).numMeasured = measC.card := by
  change (measC.image Sum.inl).card = measC.card
  exact Finset.card_image_of_injective _ Sum.inl_injective

theorem isSeparablePartition_separableNetwork :
    (separableNetwork knownC knownB unknownCB excB measC).IsSeparablePartition
      (Finset.univ.image Sum.inl) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc
    change c ∈ measC.image Sum.inl at hc
    rcases Finset.mem_image.mp hc with ⟨c₀, _, rfl⟩
    exact Finset.mem_image_of_mem Sum.inl (Finset.mem_univ c₀)
  · intro b hb
    change b ∈ excB.image Sum.inr at hb
    rcases Finset.mem_image.mp hb with ⟨b₀, _, rfl⟩
    simp
  · intro e he
    rw [mem_separableNetwork_knownEdges_iff] at he
    rcases he with ⟨⟨j, i⟩, _, rfl⟩ | ⟨⟨j, i⟩, _, rfl⟩
    · simp
    · simp
  · intro e he
    rw [mem_separableNetwork_unknownEdges_iff] at he
    rcases he with ⟨⟨j, i⟩, _, rfl⟩
    simp

theorem isSeparable_separableNetwork :
    (separableNetwork knownC knownB unknownCB excB measC).IsSeparable :=
  ⟨Finset.univ.image Sum.inl,
    isSeparablePartition_separableNetwork knownC knownB unknownCB excB measC⟩

theorem isSupported_separableNetwork_fromBlocks_iff
    (G_C : Matrix VC VC ℂ) (G_B : Matrix VB VB ℂ) (G_unk : Matrix VC VB ℂ) :
    (separableNetwork knownC knownB unknownCB excB measC).IsSupported
        (Matrix.fromBlocks G_C G_unk 0 G_B) ↔
      (∀ i j, (j, i) ∉ knownC → G_C i j = 0) ∧
      (∀ i j, (j, i) ∉ knownB → G_B i j = 0) ∧
      (∀ i j, (j, i) ∉ unknownCB → G_unk i j = 0) := by
  constructor
  · intro hsupp
    refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · simpa using hsupp (Sum.inl i) (Sum.inl j) (by
        rw [allEdges_def, Finset.mem_union,
          mem_separableNetwork_knownEdges_inl_inl, mem_separableNetwork_unknownEdges_iff]
        simp [hij])
    · simpa using hsupp (Sum.inr i) (Sum.inr j) (by
        rw [allEdges_def, Finset.mem_union,
          mem_separableNetwork_knownEdges_inr_inr, mem_separableNetwork_unknownEdges_iff]
        simp [hij])
    · simpa using hsupp (Sum.inl i) (Sum.inr j) (by
        rw [allEdges_def, Finset.mem_union, mem_separableNetwork_knownEdges_iff,
          mem_separableNetwork_unknownEdges_inr_inl]
        simp [hij])
  · rintro ⟨hC, hB, hunk⟩ (i | i) (j | j) hij
    · refine hC i j fun hmem ↦ hij ?_
      exact Finset.mem_union_left _ ((mem_separableNetwork_knownEdges_inl_inl _ _ _ _ _).mpr hmem)
    · refine hunk i j fun hmem ↦ hij ?_
      exact Finset.mem_union_right _
        ((mem_separableNetwork_unknownEdges_inr_inl _ _ _ _ _).mpr hmem)
    · simp
    · refine hB i j fun hmem ↦ hij ?_
      exact Finset.mem_union_left _ ((mem_separableNetwork_knownEdges_inr_inr _ _ _ _ _).mpr hmem)

theorem isUnknownSupported_separableNetwork_fromBlocks_iff
    (A : Matrix VC VC ℂ) (B : Matrix VC VB ℂ) (C : Matrix VB VC ℂ) (D : Matrix VB VB ℂ) :
    (separableNetwork knownC knownB unknownCB excB measC).IsUnknownSupported
        (Matrix.fromBlocks A B C D) ↔
      A = 0 ∧ C = 0 ∧ D = 0 ∧ ∀ i j, (j, i) ∉ unknownCB → B i j = 0 := by
  constructor
  · intro hunk
    refine ⟨?_, ?_, ?_, fun i j hij ↦ ?_⟩
    · ext i j
      simpa using hunk (Sum.inl i) (Sum.inl j) (by
        rw [mem_separableNetwork_unknownEdges_iff]; simp)
    · ext i j
      simpa using hunk (Sum.inr i) (Sum.inl j) (by
        rw [mem_separableNetwork_unknownEdges_iff]; simp)
    · ext i j
      simpa using hunk (Sum.inr i) (Sum.inr j) (by
        rw [mem_separableNetwork_unknownEdges_iff]; simp)
    · simpa using hunk (Sum.inl i) (Sum.inr j) (by
        rw [mem_separableNetwork_unknownEdges_inr_inl]; exact hij)
  · rintro ⟨rfl, rfl, rfl, hB⟩ (i | i) (j | j) hij
    · simp
    · exact hB i j (by
        simpa [mem_separableNetwork_unknownEdges_inr_inl] using hij)
    · simp
    · simp

theorem excitationMatrix_separableNetwork_inl (v : VC)
    (b : (separableNetwork knownC knownB unknownCB excB measC).excitedNodes) :
    (separableNetwork knownC knownB unknownCB excB measC).excitationMatrix (Sum.inl v) b = 0 := by
  have hb : b.1 ∈ excB.image Sum.inr := b.2
  rcases Finset.mem_image.mp hb with ⟨b₀, _, hb₀⟩
  simp [excitationMatrix_apply, ← hb₀]

theorem excitationMatrix_separableNetwork_inr (v : VB) (b : excB) :
    (separableNetwork knownC knownB unknownCB excB measC).excitationMatrix (Sum.inr v)
        (separableExcitedEquiv knownC knownB unknownCB excB measC b) =
      subExcitationMatrix excB v b := by
  simp [excitationMatrix_apply, subExcitationMatrix_apply]

theorem measurementMatrix_separableNetwork_inr
    (c : (separableNetwork knownC knownB unknownCB excB measC).measuredNodes) (v : VB) :
    (separableNetwork knownC knownB unknownCB excB measC).measurementMatrix c (Sum.inr v) = 0 := by
  have hc : c.1 ∈ measC.image Sum.inl := c.2
  rcases Finset.mem_image.mp hc with ⟨c₀, _, hc₀⟩
  simp [measurementMatrix_apply, ← hc₀]

theorem measurementMatrix_separableNetwork_inl (c : measC) (v : VC) :
    (separableNetwork knownC knownB unknownCB excB measC).measurementMatrix
        (separableMeasuredEquiv knownC knownB unknownCB excB measC c) (Sum.inl v) =
      subMeasurementMatrix measC c v := by
  simp [measurementMatrix_apply, subMeasurementMatrix_apply]

private theorem separableNetwork_fromBlocks_sandwich_apply
    (A : Matrix VC VC ℂ) (M : Matrix VC VB ℂ) (D : Matrix VB VB ℂ) (c : measC) (b : excB) :
    ((separableNetwork knownC knownB unknownCB excB measC).measurementMatrix *
        Matrix.fromBlocks A M 0 D *
        (separableNetwork knownC knownB unknownCB excB measC).excitationMatrix)
        (separableMeasuredEquiv knownC knownB unknownCB excB measC c)
        (separableExcitedEquiv knownC knownB unknownCB excB measC b) =
      (subMeasurementMatrix measC * M * subExcitationMatrix excB) c b := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [excitationMatrix_separableNetwork_inl, excitationMatrix_separableNetwork_inr,
    mul_zero, Finset.sum_const_zero, zero_add]
  conv_lhs => enter [2, x, 1]; rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [measurementMatrix_separableNetwork_inl, measurementMatrix_separableNetwork_inr,
    zero_mul, Finset.sum_const_zero, add_zero, Matrix.fromBlocks_apply₁₂]
  conv_rhs =>
    rw [Matrix.mul_apply]
    enter [2, x, 1]
    rw [Matrix.mul_apply]

theorem separableNetwork_globalTransferMatrix_apply
    {G_C : Matrix VC VC ℂ} {G_B : Matrix VB VB ℂ} (G_unk : Matrix VC VB ℂ)
    (hGC : IsUnit (1 - G_C)) (hGB : IsUnit (1 - G_B)) (c : measC) (b : excB) :
    (separableNetwork knownC knownB unknownCB excB measC).globalTransferMatrix
        (Matrix.fromBlocks G_C G_unk 0 G_B)
        (separableMeasuredEquiv knownC knownB unknownCB excB measC c)
        (separableExcitedEquiv knownC knownB unknownCB excB measC b) =
      (subMeasurementMatrix measC * closedLoopMatrix G_C * G_unk * closedLoopMatrix G_B *
        subExcitationMatrix excB) c b := by
  rw [globalTransferMatrix_def, closedLoopMatrix_fromBlocks_zero₂₁ hGC hGB]
  simpa only [Matrix.mul_assoc] using
    separableNetwork_fromBlocks_sandwich_apply knownC knownB unknownCB excB measC
      (closedLoopMatrix G_C) (closedLoopMatrix G_C * G_unk * closedLoopMatrix G_B)
      (closedLoopMatrix G_B) c b

/-- Explicit block form of the global transfer matrix of `separableNetwork` as
`C^\dag T(G_C) G^\odot T(G_B) B^\dag`. -/
theorem separableNetwork_globalTransferMatrix_eq
    {G_C : Matrix VC VC ℂ} {G_B : Matrix VB VB ℂ} (G_unk : Matrix VC VB ℂ)
    (hGC : IsUnit (1 - G_C)) (hGB : IsUnit (1 - G_B)) :
    ((separableNetwork knownC knownB unknownCB excB measC).globalTransferMatrix
        (Matrix.fromBlocks G_C G_unk 0 G_B)).submatrix
        (separableMeasuredEquiv knownC knownB unknownCB excB measC)
        (separableExcitedEquiv knownC knownB unknownCB excB measC) =
      subMeasurementMatrix measC * closedLoopMatrix G_C * G_unk * closedLoopMatrix G_B *
        subExcitationMatrix excB := by
  ext c b
  exact separableNetwork_globalTransferMatrix_apply knownC knownB unknownCB excB measC
    G_unk hGC hGB c b

end SeparableNetworkAPI

theorem decoupledNetwork_eq_separableNetwork {V : Type*} [Fintype V] [DecidableEq V]
    (net : DynamicalNetwork V) :
    net.decoupledNetwork =
      separableNetwork net.allEdges net.allEdges net.unknownEdges
        net.excitedNodes net.measuredNodes :=
  rfl

theorem isSeparable_decoupledNetwork {V : Type*} [Fintype V] [DecidableEq V]
    (net : DynamicalNetwork V) :
    net.decoupledNetwork.IsSeparable := by
  rw [net.decoupledNetwork_eq_separableNetwork]
  exact isSeparable_separableNetwork _ _ _ _ _

end SeparableBlockConstructor

end DynamicalNetwork

/-! ### 2. Block Upper-Triangular Decomposition and Exact Bilinearity -/

section BlockUpperTriangular

private theorem isStableMatrix_submatrix_equiv {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : W ≃ V) (G : Matrix V V ℂ) :
    IsStableMatrix (G.submatrix e e) ↔ IsStableMatrix G := by
  simp only [isStableMatrix_iff_charpoly_isRoot]
  have hchar : (G.submatrix e e).charpoly = G.charpoly := by
    change (Matrix.reindex e.symm e.symm G).charpoly = G.charpoly
    exact Matrix.charpoly_reindex e.symm G
  rw [hchar]

private theorem isUnit_one_sub_submatrix_equiv {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : W ≃ V) (G : Matrix V V ℂ) :
    IsUnit (1 - G.submatrix e e) ↔ IsUnit (1 - G) := by
  have hsub : (1 : Matrix W W ℂ) - G.submatrix e e = (1 - G).submatrix e e := by
    ext i j
    simp [Matrix.one_apply]
  rw [hsub]
  exact Matrix.isUnit_submatrix_equiv e e

private theorem closedLoopMatrix_submatrix_equiv {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : W ≃ V) (G : Matrix V V ℂ) :
    closedLoopMatrix (G.submatrix e e) = (closedLoopMatrix G).submatrix e e := by
  have hsub : (1 : Matrix W W ℂ) - G.submatrix e e = (1 - G).submatrix e e := by
    ext i j
    simp [Matrix.one_apply]
  rw [closedLoopMatrix_def, hsub, Matrix.inv_submatrix_equiv, closedLoopMatrix_def]

end BlockUpperTriangular

namespace DynamicalNetwork

section SeparableBilinear

variable {V : Type*} [Fintype V] [DecidableEq V] (net : DynamicalNetwork V)

omit [Fintype V] in
private theorem submatrix_sumCompl_eq_fromBlocks {S : Finset V} (M : Matrix V V ℂ) :
    M.submatrix (Equiv.sumCompl (· ∈ S)) (Equiv.sumCompl (· ∈ S)) =
      Matrix.fromBlocks
        (M.submatrix (Subtype.val : {v // v ∈ S} → V) (Subtype.val : {v // v ∈ S} → V))
        (M.submatrix (Subtype.val : {v // v ∈ S} → V) (Subtype.val : {v // v ∉ S} → V))
        (M.submatrix (Subtype.val : {v // v ∉ S} → V) (Subtype.val : {v // v ∈ S} → V))
        (M.submatrix (Subtype.val : {v // v ∉ S} → V) (Subtype.val : {v // v ∉ S} → V)) := by
  ext (i | i) (j | j) <;> rfl

private theorem isSeparablePartition_bottomLeft_zero {S : Finset V}
    (hS : net.IsSeparablePartition S) {G : Matrix V V ℂ} (hG : net.IsSupported G) :
    (G.submatrix (Subtype.val : {v // v ∉ S} → V) (Subtype.val : {v // v ∈ S} → V)) = 0 := by
  ext i j
  exact hS.entry_eq_zero_of_isSupported hG i.2 j.2

private theorem isSeparablePartition_submatrix_fromBlocks {S : Finset V}
    (hS : net.IsSeparablePartition S) {G : Matrix V V ℂ} (hG : net.IsSupported G) :
    G.submatrix (Equiv.sumCompl (· ∈ S)) (Equiv.sumCompl (· ∈ S)) =
      Matrix.fromBlocks
        (G.submatrix (Subtype.val : {v // v ∈ S} → V) (Subtype.val : {v // v ∈ S} → V))
        (G.submatrix (Subtype.val : {v // v ∈ S} → V) (Subtype.val : {v // v ∉ S} → V))
        0
        (G.submatrix (Subtype.val : {v // v ∉ S} → V) (Subtype.val : {v // v ∉ S} → V)) := by
  rw [submatrix_sumCompl_eq_fromBlocks, isSeparablePartition_bottomLeft_zero net hS hG]

private theorem isSeparablePartition_unknown_submatrix_fromBlocks {S : Finset V}
    (hS : net.IsSeparablePartition S) {Δ : Matrix V V ℂ} (hΔ : net.IsUnknownSupported Δ) :
    Δ.submatrix (Equiv.sumCompl (· ∈ S)) (Equiv.sumCompl (· ∈ S)) =
      Matrix.fromBlocks
        0
        (Δ.submatrix (Subtype.val : {v // v ∈ S} → V) (Subtype.val : {v // v ∉ S} → V))
        0
        0 := by
  ext (i | i) (j | j)
  · by_contra hne
    exact (hS.mem_and_notMem_of_isUnknownSupported hΔ hne).2 j.2
  · rfl
  · by_contra hne
    exact i.2 (hS.mem_and_notMem_of_isUnknownSupported hΔ hne).1
  · by_contra hne
    exact i.2 (hS.mem_and_notMem_of_isUnknownSupported hΔ hne).1

private theorem isUnit_diagBlocks_of_isSeparablePartition {S : Finset V}
    (hS : net.IsSeparablePartition S) {G : Matrix V V ℂ} (hG : net.IsSupported G)
    (hunit : IsUnit (1 - G)) :
    IsUnit (1 - G.submatrix (Subtype.val : {v // v ∈ S} → V) (Subtype.val : {v // v ∈ S} → V)) ∧
      IsUnit (1 - G.submatrix (Subtype.val : {v // v ∉ S} → V)
        (Subtype.val : {v // v ∉ S} → V)) := by
  let e := Equiv.sumCompl (· ∈ S)
  have hu : IsUnit (1 - G.submatrix e e) := (isUnit_one_sub_submatrix_equiv e G).mpr hunit
  have hsub : (1 : Matrix ({v // v ∈ S} ⊕ {v // v ∉ S}) ({v // v ∈ S} ⊕ {v // v ∉ S}) ℂ) -
      G.submatrix e e =
      Matrix.fromBlocks
        (1 - G.submatrix (Subtype.val : {v // v ∈ S} → V) (Subtype.val : {v // v ∈ S} → V))
        (-(G.submatrix (Subtype.val : {v // v ∈ S} → V) (Subtype.val : {v // v ∉ S} → V)))
        0
        (1 - G.submatrix (Subtype.val : {v // v ∉ S} → V)
          (Subtype.val : {v // v ∉ S} → V)) := by
    rw [isSeparablePartition_submatrix_fromBlocks net hS hG]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  rw [hsub, Matrix.isUnit_iff_isUnit_det, Matrix.det_fromBlocks_zero₂₁, isUnit_iff_ne_zero,
    mul_ne_zero_iff] at hu
  exact ⟨(Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hu.1),
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hu.2)⟩

theorem IsSeparablePartition.closedLoopMatrix_entry_eq_zero {net : DynamicalNetwork V}
    {S : Finset V} (hS : net.IsSeparablePartition S) {G : Matrix V V ℂ}
    (hG : net.IsSupported G) (hunit : IsUnit (1 - G)) {i j : V} (hi : i ∉ S) (hj : j ∈ S) :
    closedLoopMatrix G i j = 0 := by
  let e := Equiv.sumCompl (· ∈ S)
  obtain ⟨hA, hD⟩ := isUnit_diagBlocks_of_isSeparablePartition net hS hG hunit
  have hcl : (closedLoopMatrix G).submatrix e e =
      closedLoopMatrix (G.submatrix e e) := (closedLoopMatrix_submatrix_equiv e G).symm
  have hpt := congrFun (congrFun hcl (Sum.inr ⟨i, hi⟩)) (Sum.inl ⟨j, hj⟩)
  rw [isSeparablePartition_submatrix_fromBlocks net hS hG,
    closedLoopMatrix_fromBlocks_zero₂₁ hA hD] at hpt
  simpa [e] using hpt

theorem IsSeparablePartition.mul_closedLoopMatrix_mul_eq_zero {net : DynamicalNetwork V}
    {S : Finset V} (hS : net.IsSeparablePartition S) {Δ₁ Δ₂ G : Matrix V V ℂ}
    (hΔ₁ : net.IsUnknownSupported Δ₁) (hΔ₂ : net.IsUnknownSupported Δ₂)
    (hG : net.IsSupported G) (hunit : IsUnit (1 - G)) :
    Δ₁ * closedLoopMatrix G * Δ₂ = 0 := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hl : l ∈ S
  · refine mul_eq_zero_of_left ?_ (Δ₂ l c)
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k ∈ S
    · have hΔ1 : Δ₁ r k = 0 := by
        by_contra hne
        exact (hS.mem_and_notMem_of_isUnknownSupported hΔ₁ hne).2 hk
      simp [hΔ1]
    · have hT : closedLoopMatrix G k l = 0 :=
        hS.closedLoopMatrix_entry_eq_zero hG hunit hk hl
      simp [hT]
  · have hΔ2 : Δ₂ l c = 0 := by
      by_contra hne
      exact hl (hS.mem_and_notMem_of_isUnknownSupported hΔ₂ hne).1
    simp [hΔ2]

theorem IsUnknownSupported.mul_closedLoopMatrix_mul_eq_zero {net : DynamicalNetwork V}
    {Δ₁ Δ₂ G : Matrix V V ℂ} (hΔ₁ : net.IsUnknownSupported Δ₁)
    (hΔ₂ : net.IsUnknownSupported Δ₂) (hsep : net.IsSeparable) (hG : net.IsSupported G)
    (hunit : IsUnit (1 - G)) :
    Δ₁ * closedLoopMatrix G * Δ₂ = 0 := by
  obtain ⟨S, hS⟩ := hsep
  exact hS.mul_closedLoopMatrix_mul_eq_zero hΔ₁ hΔ₂ hG hunit

theorem knownPart_add_of_isUnknownSupported {G Δ : Matrix V V ℂ}
    (hΔ : net.IsUnknownSupported Δ) :
    net.knownPart (G + Δ) = net.knownPart G := by
  ext i j
  by_cases hk : (j, i) ∈ net.knownEdges
  · have hu : (j, i) ∉ net.unknownEdges := Finset.disjoint_left.mp net.disjoint_edges hk
    simp [knownPart_apply, hk, hΔ i j hu]
  · simp [knownPart_apply, hk]

theorem IsSeparable.isUnit_one_sub_add_iff_of_isUnknownSupported {net : DynamicalNetwork V}
    (hsep : net.IsSeparable) {G Δ : Matrix V V ℂ} (hG : net.IsSupported G)
    (hΔ : net.IsUnknownSupported Δ) :
    IsUnit (1 - (G + Δ)) ↔ IsUnit (1 - G) := by
  obtain ⟨S, hS⟩ := hsep
  let e := Equiv.sumCompl (· ∈ S)
  rw [← isUnit_one_sub_submatrix_equiv e (G + Δ), ← isUnit_one_sub_submatrix_equiv e G]
  have hadd_sub : (G + Δ).submatrix e e = G.submatrix e e + Δ.submatrix e e := rfl
  have hsub₁ : (1 : Matrix ({v // v ∈ S} ⊕ {v // v ∉ S}) ({v // v ∈ S} ⊕ {v // v ∉ S}) ℂ) -
      (G + Δ).submatrix e e =
      Matrix.fromBlocks
        (1 - G.submatrix (Subtype.val : {v // v ∈ S} → V) (Subtype.val : {v // v ∈ S} → V))
        (-(G.submatrix (Subtype.val : {v // v ∈ S} → V) (Subtype.val : {v // v ∉ S} → V) +
          Δ.submatrix (Subtype.val : {v // v ∈ S} → V) (Subtype.val : {v // v ∉ S} → V)))
        0
        (1 - G.submatrix (Subtype.val : {v // v ∉ S} → V)
          (Subtype.val : {v // v ∉ S} → V)) := by
    rw [hadd_sub, isSeparablePartition_submatrix_fromBlocks net hS hG,
      isSeparablePartition_unknown_submatrix_fromBlocks net hS hΔ]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  have hsub₂ : (1 : Matrix ({v // v ∈ S} ⊕ {v // v ∉ S}) ({v // v ∈ S} ⊕ {v // v ∉ S}) ℂ) -
      G.submatrix e e =
      Matrix.fromBlocks
        (1 - G.submatrix (Subtype.val : {v // v ∈ S} → V) (Subtype.val : {v // v ∈ S} → V))
        (-(G.submatrix (Subtype.val : {v // v ∈ S} → V) (Subtype.val : {v // v ∉ S} → V)))
        0
        (1 - G.submatrix (Subtype.val : {v // v ∉ S} → V)
          (Subtype.val : {v // v ∉ S} → V)) := by
    rw [isSeparablePartition_submatrix_fromBlocks net hS hG]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  rw [hsub₁, hsub₂, Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁]

theorem IsSeparable.isUnit_one_sub_iff_of_knownPart_eq {net : DynamicalNetwork V}
    (hsep : net.IsSeparable) {G G' : Matrix V V ℂ} (hG : net.IsSupported G)
    (hG' : net.IsSupported G') (hk : net.knownPart G' = net.knownPart G) :
    IsUnit (1 - G') ↔ IsUnit (1 - G) := by
  have hΔ : net.IsUnknownSupported (G' - G) := by
    rw [hG.sub_eq_unknownPart_sub hG' hk]
    exact (net.isUnknownSupported_unknownPart G').sub (net.isUnknownSupported_unknownPart G)
  have hadd : G + (G' - G) = G' := by abel
  simpa [hadd] using hsep.isUnit_one_sub_add_iff_of_isUnknownSupported hG hΔ

theorem IsSeparable.isStableMatrix_add_iff_of_isUnknownSupported {net : DynamicalNetwork V}
    (hsep : net.IsSeparable) {G Δ : Matrix V V ℂ} (hG : net.IsSupported G)
    (hΔ : net.IsUnknownSupported Δ) :
    IsStableMatrix (G + Δ) ↔ IsStableMatrix G := by
  obtain ⟨S, hS⟩ := hsep
  let e := Equiv.sumCompl (· ∈ S)
  rw [← isStableMatrix_submatrix_equiv e (G + Δ), ← isStableMatrix_submatrix_equiv e G]
  have hadd_sub : (G + Δ).submatrix e e = G.submatrix e e + Δ.submatrix e e := rfl
  have hblk₁ : (G + Δ).submatrix e e =
      Matrix.fromBlocks
        (G.submatrix (Subtype.val : {v // v ∈ S} → V) (Subtype.val : {v // v ∈ S} → V))
        (G.submatrix (Subtype.val : {v // v ∈ S} → V) (Subtype.val : {v // v ∉ S} → V) +
          Δ.submatrix (Subtype.val : {v // v ∈ S} → V) (Subtype.val : {v // v ∉ S} → V))
        0
        (G.submatrix (Subtype.val : {v // v ∉ S} → V) (Subtype.val : {v // v ∉ S} → V)) := by
    rw [hadd_sub, isSeparablePartition_submatrix_fromBlocks net hS hG,
      isSeparablePartition_unknown_submatrix_fromBlocks net hS hΔ, Matrix.fromBlocks_add]
    simp
  have hblk₂ : G.submatrix e e =
      Matrix.fromBlocks
        (G.submatrix (Subtype.val : {v // v ∈ S} → V) (Subtype.val : {v // v ∈ S} → V))
        (G.submatrix (Subtype.val : {v // v ∈ S} → V) (Subtype.val : {v // v ∉ S} → V))
        0
        (G.submatrix (Subtype.val : {v // v ∉ S} → V) (Subtype.val : {v // v ∉ S} → V)) :=
    isSeparablePartition_submatrix_fromBlocks net hS hG
  rw [hblk₁, hblk₂, isStableMatrix_fromBlocks_iff, isStableMatrix_fromBlocks_iff]

theorem IsSeparable.isStableMatrix_add_smul_iff_of_isUnknownSupported {net : DynamicalNetwork V}
    (hsep : net.IsSeparable) {G Δ : Matrix V V ℂ} (hG : net.IsSupported G)
    (hΔ : net.IsUnknownSupported Δ) (t : ℂ) :
    IsStableMatrix (G + t • Δ) ↔ IsStableMatrix G :=
  hsep.isStableMatrix_add_iff_of_isUnknownSupported hG (hΔ.smul t)

theorem IsSeparable.isStableMatrix_iff_of_knownPart_eq {net : DynamicalNetwork V}
    (hsep : net.IsSeparable) {G G' : Matrix V V ℂ} (hG : net.IsSupported G)
    (hG' : net.IsSupported G') (hk : net.knownPart G' = net.knownPart G) :
    IsStableMatrix G' ↔ IsStableMatrix G := by
  have hΔ : net.IsUnknownSupported (G' - G) := by
    rw [hG.sub_eq_unknownPart_sub hG' hk]
    exact (net.isUnknownSupported_unknownPart G').sub (net.isUnknownSupported_unknownPart G)
  have hadd : G + (G' - G) = G' := by abel
  simpa [hadd] using hsep.isStableMatrix_add_iff_of_isUnknownSupported hG hΔ

theorem IsSeparable.closedLoopMatrix_sub_eq {net : DynamicalNetwork V}
    (hsep : net.IsSeparable) {G G' : Matrix V V ℂ} (hG : net.IsSupported G)
    (hG' : net.IsSupported G') (hunit : IsUnit (1 - G)) (hk : net.knownPart G' = net.knownPart G) :
    closedLoopMatrix G' - closedLoopMatrix G =
      closedLoopMatrix G * (G' - G) * closedLoopMatrix G := by
  have hunit' : IsUnit (1 - G') := (hsep.isUnit_one_sub_iff_of_knownPart_eq hG hG' hk).mpr hunit
  have hΔ : net.IsUnknownSupported (G' - G) := by
    rw [hG.sub_eq_unknownPart_sub hG' hk]
    exact (net.isUnknownSupported_unknownPart G').sub (net.isUnknownSupported_unknownPart G)
  have h2 := closedLoopMatrix_second_order_identity hunit hunit'
  have h0 : (G' - G) * closedLoopMatrix G' * (G' - G) = 0 :=
    hΔ.mul_closedLoopMatrix_mul_eq_zero hΔ hsep hG' hunit'
  have hkill : closedLoopMatrix G * (G' - G) * closedLoopMatrix G' * (G' - G) *
      closedLoopMatrix G = 0 := by
    calc closedLoopMatrix G * (G' - G) * closedLoopMatrix G' * (G' - G) * closedLoopMatrix G
        = closedLoopMatrix G * ((G' - G) * closedLoopMatrix G' * (G' - G)) *
            closedLoopMatrix G := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]
  rw [h2, hkill, add_zero]

theorem IsSeparable.closedLoopMatrix_add_eq {net : DynamicalNetwork V}
    (hsep : net.IsSeparable) {G Δ : Matrix V V ℂ} (hG : net.IsSupported G)
    (hΔ : net.IsUnknownSupported Δ) (hunit : IsUnit (1 - G)) :
    closedLoopMatrix (G + Δ) =
      closedLoopMatrix G + closedLoopMatrix G * Δ * closedLoopMatrix G := by
  have hsub := hsep.closedLoopMatrix_sub_eq hG (hG.add hΔ.isSupported) hunit
    (net.knownPart_add_of_isUnknownSupported hΔ)
  have hadd : G + Δ - G = Δ := by abel
  rw [hadd] at hsub
  exact eq_add_of_sub_eq' hsub

theorem IsSeparable.globalTransferMatrix_sub_eq {net : DynamicalNetwork V}
    (hsep : net.IsSeparable) {G G' : Matrix V V ℂ} (hG : net.IsSupported G)
    (hG' : net.IsSupported G') (hunit : IsUnit (1 - G)) (hk : net.knownPart G' = net.knownPart G) :
    net.globalTransferMatrix G' - net.globalTransferMatrix G =
      net.measurementMatrix * closedLoopMatrix G * (G' - G) * closedLoopMatrix G *
        net.excitationMatrix := by
  have hcl := hsep.closedLoopMatrix_sub_eq hG hG' hunit hk
  calc net.globalTransferMatrix G' - net.globalTransferMatrix G
      = net.measurementMatrix * (closedLoopMatrix G' - closedLoopMatrix G) *
          net.excitationMatrix := by
          simp only [globalTransferMatrix_def, Matrix.mul_sub, Matrix.sub_mul]
    _ = net.measurementMatrix * (closedLoopMatrix G * (G' - G) * closedLoopMatrix G) *
          net.excitationMatrix := by rw [hcl]
    _ = net.measurementMatrix * closedLoopMatrix G * (G' - G) * closedLoopMatrix G *
          net.excitationMatrix := by simp only [Matrix.mul_assoc]

theorem IsSeparable.globalTransferMatrix_add_eq {net : DynamicalNetwork V}
    (hsep : net.IsSeparable) {G Δ : Matrix V V ℂ} (hG : net.IsSupported G)
    (hΔ : net.IsUnknownSupported Δ) (hunit : IsUnit (1 - G)) :
    net.globalTransferMatrix (G + Δ) =
      net.globalTransferMatrix G +
        net.measurementMatrix * closedLoopMatrix G * Δ * closedLoopMatrix G *
          net.excitationMatrix := by
  have hsub := hsep.globalTransferMatrix_sub_eq hG (hG.add hΔ.isSupported) hunit
    (net.knownPart_add_of_isUnknownSupported hΔ)
  have hadd : G + Δ - G = Δ := by abel
  rw [hadd] at hsub
  exact eq_add_of_sub_eq' hsub

end SeparableBilinear

/-! ### 3. Proposition 3.1: Equivalence of Local and Global Identifiability -/

section Proposition31

variable {V : Type*} [Fintype V] [DecidableEq V] {net : DynamicalNetwork V}

theorem IsSeparable.isGloballyIdentifiableAt_iff_rank_eq (hsep : net.IsSeparable)
    {G : Matrix V V ℂ} (hG : net.IsSupported G) (hstab : IsStableMatrix G) :
    net.IsGloballyIdentifiableAt G ↔ (net.sensitivityMatrix G).rank = net.numUnknown := by
  rw [net.rank_sensitivityMatrix_eq_iff G]
  constructor
  · intro hglob Δ hΔ hmul
    have hadd_supp : net.IsSupported (G + Δ) := hG.add hΔ.isSupported
    have hadd_stab : IsStableMatrix (G + Δ) :=
      (hsep.isStableMatrix_add_iff_of_isUnknownSupported hG hΔ).mpr hstab
    have hadd_known : net.knownPart (G + Δ) = net.knownPart G :=
      net.knownPart_add_of_isUnknownSupported hΔ
    have hadd_T : net.globalTransferMatrix (G + Δ) = net.globalTransferMatrix G := by
      rw [hsep.globalTransferMatrix_add_eq hG hΔ hstab.isUnit_one_sub, hmul, add_zero]
    have hunk_eq := hglob (G + Δ) hadd_supp hadd_stab hadd_known hadd_T
    have hΔ_eq : net.unknownPart (G + Δ) - net.unknownPart G = 0 := sub_eq_zero.mpr hunk_eq
    have hsub : (G + Δ) - G = net.unknownPart (G + Δ) - net.unknownPart G :=
      hG.sub_eq_unknownPart_sub hadd_supp hadd_known
    rw [← hsub] at hΔ_eq
    simpa using hΔ_eq
  · intro hinj G' hG' _ hk' hT'
    have hΔ : net.IsUnknownSupported (G' - G) := by
      rw [hG.sub_eq_unknownPart_sub hG' hk']
      exact (net.isUnknownSupported_unknownPart G').sub (net.isUnknownSupported_unknownPart G)
    have hmul : net.measurementMatrix * closedLoopMatrix G * (G' - G) * closedLoopMatrix G *
        net.excitationMatrix = 0 := by
      rw [← hsep.globalTransferMatrix_sub_eq hG hG' hstab.isUnit_one_sub hk', hT', sub_self]
    have hzero : G' - G = 0 := hinj (G' - G) hΔ hmul
    rw [hG.sub_eq_unknownPart_sub hG' hk'] at hzero
    exact sub_eq_zero.mp hzero

theorem IsSeparable.isLocallyIdentifiableAt_iff_rank_eq (hsep : net.IsSeparable)
    {G : Matrix V V ℂ} (hG : net.IsSupported G) (hstab : IsStableMatrix G) :
    net.IsLocallyIdentifiableAt G ↔ (net.sensitivityMatrix G).rank = net.numUnknown := by
  constructor
  · intro hloc
    obtain ⟨ε, hε, hloc_eps⟩ := hloc
    rw [net.rank_sensitivityMatrix_eq_iff G]
    intro Δ hΔ hmul
    by_cases hΔ0 : Δ = 0
    · exact hΔ0
    · have hnorm_pos : 0 < ‖Δ‖ := norm_pos_iff.mpr hΔ0
      let t : ℝ := ε / (2 * ‖Δ‖)
      have ht_pos : 0 < t := by positivity
      have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
      let G' : Matrix V V ℂ := G + (t : ℂ) • Δ
      have hΔt : net.IsUnknownSupported ((t : ℂ) • Δ) := hΔ.smul (t : ℂ)
      have hG'_supp : net.IsSupported G' := hG.add hΔt.isSupported
      have hG'_stab : IsStableMatrix G' :=
        (hsep.isStableMatrix_add_smul_iff_of_isUnknownSupported hG hΔ (t : ℂ)).mpr hstab
      have hG'_known : net.knownPart G' = net.knownPart G :=
        net.knownPart_add_of_isUnknownSupported hΔt
      have hG'_norm : ‖G' - G‖ < ε := by
        have hsub : G' - G = (t : ℂ) • Δ := by dsimp [G']; abel
        rw [hsub, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
        have heq : t * ‖Δ‖ = ε / 2 := by
          dsimp [t]
          field_simp [hnorm_pos.ne']
        rw [heq]
        linarith
      have hG'_T : net.globalTransferMatrix G' = net.globalTransferMatrix G := by
        have hmul_t : net.measurementMatrix * closedLoopMatrix G * ((t : ℂ) • Δ) *
            closedLoopMatrix G * net.excitationMatrix = 0 := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, hmul, smul_zero]
        rw [hsep.globalTransferMatrix_add_eq hG hΔt hstab.isUnit_one_sub, hmul_t, add_zero]
      have hunk_eq := hloc_eps G' hG'_supp hG'_stab hG'_known hG'_norm hG'_T
      have hsub : G' - G = net.unknownPart G' - net.unknownPart G :=
        hG.sub_eq_unknownPart_sub hG'_supp hG'_known
      rw [hunk_eq, sub_self] at hsub
      have htΔ : (t : ℂ) • Δ = 0 := by
        simpa [G'] using hsub
      exact (smul_eq_zero.mp htΔ).resolve_left ht_ne
  · exact net.isLocallyIdentifiableAt_of_rank_eq hG hstab

/-- On a separable network, local identifiability at any stable supported matrix is equivalent to
global identifiability at that matrix. -/
theorem IsSeparable.isLocallyIdentifiableAt_iff_isGloballyIdentifiableAt
    (hsep : net.IsSeparable) {G : Matrix V V ℂ} (hG : net.IsSupported G)
    (hstab : IsStableMatrix G) :
    net.IsLocallyIdentifiableAt G ↔ net.IsGloballyIdentifiableAt G :=
  (hsep.isLocallyIdentifiableAt_iff_rank_eq hG hstab).trans
    (hsep.isGloballyIdentifiableAt_iff_rank_eq hG hstab).symm

/-- On a separable network, generic local identifiability is equivalent to generic global
identifiability. -/
theorem IsSeparable.isGenericallyLocallyIdentifiable_iff_isGenericallyGloballyIdentifiable
    (hsep : net.IsSeparable) :
    net.IsGenericallyLocallyIdentifiable ↔ net.IsGenericallyGloballyIdentifiable := by
  rw [isGenericallyLocallyIdentifiable_def, isGenericallyGloballyIdentifiable_def,
    holdsForAlmostAll_def, holdsForAlmostAll_def]
  have hae_mem : ∀ᵐ p ∂(volume.restrict net.stableParamSet), p ∈ net.stableParamSet :=
    ae_restrict_mem net.isOpen_stableParamSet.measurableSet
  constructor
  · intro hloc
    filter_upwards [hae_mem, hloc] with p hp hploc
    exact (hsep.isLocallyIdentifiableAt_iff_isGloballyIdentifiableAt
      (net.isSupported_matrixOfParam p) (net.mem_stableParamSet_iff.mp hp)).mp hploc
  · intro hglob
    filter_upwards [hae_mem, hglob] with p hp hpglob
    exact (hsep.isLocallyIdentifiableAt_iff_isGloballyIdentifiableAt
      (net.isSupported_matrixOfParam p) (net.mem_stableParamSet_iff.mp hp)).mpr hpglob

end Proposition31

/-! ### 4. Theorem 3.1: Determinant Characterization for Separable Networks -/

section Theorem31

variable {V : Type*} [Fintype V] [DecidableEq V] (net : DynamicalNetwork V)

/-- Construct a bijective assignation between unknown edges and excitation-measurement pairs from
the cardinality equality `m_∘ = n_B * n_C`. -/
noncomputable def assignationOfCardEq
    (hm : net.numUnknown = net.numExcited * net.numMeasured) :
    net.Assignation :=
  Fintype.equivOfCardEq (by
    simp only [Fintype.card_prod, Fintype.card_coe, ← numUnknown_def, ← numExcited_def,
      ← numMeasured_def, hm])

theorem det_sensitivitySquareMatrix_ne_zero_iff_implication
    (e : net.Assignation) (G : Matrix V V ℂ) :
    (net.sensitivitySquareMatrix e G).det ≠ 0 ↔
      ∀ Δ, net.IsUnknownSupported Δ →
        net.measurementMatrix * closedLoopMatrix G * Δ * closedLoopMatrix G *
          net.excitationMatrix = 0 → Δ = 0 :=
  (net.det_sensitivitySquareMatrix_ne_zero_iff_rank_eq e G).trans
    (net.rank_sensitivityMatrix_eq_iff G)

theorem IsSeparablePartition.det_sensitivitySquareMatrix_ne_zero_iff_block_implication
    {net : DynamicalNetwork V} {S : Finset V} (hS : net.IsSeparablePartition S)
    (e : net.Assignation) {G : Matrix V V ℂ} (hG : net.IsSupported G) (hunit : IsUnit (1 - G)) :
    (net.sensitivitySquareMatrix e G).det ≠ 0 ↔
      ∀ Δ : Matrix {v // v ∈ S} {v // v ∉ S} ℂ,
        (∀ (i : {v // v ∈ S}) (j : {v // v ∉ S}), (j.1, i.1) ∉ net.unknownEdges → Δ i j = 0) →
        (net.measurementMatrix.submatrix id (Subtype.val : {v // v ∈ S} → V)) *
            closedLoopMatrix (G.submatrix (Subtype.val : {v // v ∈ S} → V)
              (Subtype.val : {v // v ∈ S} → V)) *
            Δ *
            closedLoopMatrix (G.submatrix (Subtype.val : {v // v ∉ S} → V)
              (Subtype.val : {v // v ∉ S} → V)) *
            (net.excitationMatrix.submatrix (Subtype.val : {v // v ∉ S} → V) id) = 0 →
          Δ = 0 := by
  let eS := Equiv.sumCompl (· ∈ S)
  obtain ⟨hA, hD⟩ := isUnit_diagBlocks_of_isSeparablePartition net hS hG hunit
  let T_C := closedLoopMatrix (G.submatrix (Subtype.val : {v // v ∈ S} → V)
    (Subtype.val : {v // v ∈ S} → V))
  let T_B := closedLoopMatrix (G.submatrix (Subtype.val : {v // v ∉ S} → V)
    (Subtype.val : {v // v ∉ S} → V))
  let T_CB := T_C * (G.submatrix (Subtype.val : {v // v ∈ S} → V)
    (Subtype.val : {v // v ∉ S} → V)) * T_B
  have hcl : (closedLoopMatrix G).submatrix eS eS =
      Matrix.fromBlocks T_C T_CB 0 T_B := by
    rw [← closedLoopMatrix_submatrix_equiv eS G,
      isSeparablePartition_submatrix_fromBlocks net hS hG,
      closedLoopMatrix_fromBlocks_zero₂₁ hA hD]
  have hprod_entry : ∀ (Δ : Matrix {v // v ∈ S} {v // v ∉ S} ℂ)
      (c : net.measuredNodes) (b : net.excitedNodes),
      let Δblk : Matrix ({v // v ∈ S} ⊕ {v // v ∉ S}) ({v // v ∈ S} ⊕ {v // v ∉ S}) ℂ :=
        Matrix.fromBlocks 0 Δ 0 0
      let Δfull : Matrix V V ℂ := Δblk.submatrix eS.symm eS.symm
      (net.measurementMatrix * closedLoopMatrix G * Δfull * closedLoopMatrix G *
        net.excitationMatrix) c b =
      ((net.measurementMatrix.submatrix id (Subtype.val : {v // v ∈ S} → V)) * T_C * Δ * T_B *
        (net.excitationMatrix.submatrix (Subtype.val : {v // v ∉ S} → V) id)) c b := by
    intro Δ c b Δblk Δfull
    have hcS : c.1 ∈ S := hS.mem_of_mem_measuredNodes c.2
    have hbS : b.1 ∉ S := hS.notMem_of_mem_excitedNodes b.2
    have hΔfull_eq : Δfull.submatrix eS eS = Δblk := by
      ext (i | i) (j | j) <;> simp [Δfull, Δblk]
    have hmid_sub : (closedLoopMatrix G * Δfull * closedLoopMatrix G).submatrix eS eS =
        Matrix.fromBlocks 0 (T_C * Δ * T_B) 0 0 := by
      have hmul_sub : ∀ P Q : Matrix V V ℂ,
          (P * Q).submatrix eS eS = P.submatrix eS eS * Q.submatrix eS eS := by
        intro P Q
        ext i j
        simp only [Matrix.submatrix_apply, Matrix.mul_apply]
        exact (eS.sum_comp fun x ↦ P (eS i) x * Q x (eS j)).symm
      rw [hmul_sub, hmul_sub, hcl, hΔfull_eq]
      dsimp only [Δblk]
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp [T_C, T_B]
    have hLHS : (net.measurementMatrix * closedLoopMatrix G * Δfull * closedLoopMatrix G *
        net.excitationMatrix) c b =
        (closedLoopMatrix G * Δfull * closedLoopMatrix G) c.1 b.1 := by
      have hassoc : net.measurementMatrix * closedLoopMatrix G * Δfull * closedLoopMatrix G *
          net.excitationMatrix =
          net.measurementMatrix * (closedLoopMatrix G * Δfull * closedLoopMatrix G) *
            net.excitationMatrix := by
        simp only [Matrix.mul_assoc]
      rw [hassoc]
      simp only [Matrix.mul_apply, measurementMatrix_apply, excitationMatrix_apply,
        ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hLHS_blk : (closedLoopMatrix G * Δfull * closedLoopMatrix G) c.1 b.1 =
        (T_C * Δ * T_B) ⟨c.1, hcS⟩ ⟨b.1, hbS⟩ := by
      have hpt := congrFun (congrFun hmid_sub (Sum.inl ⟨c.1, hcS⟩)) (Sum.inr ⟨b.1, hbS⟩)
      simpa [eS] using hpt
    have hRHS : ((net.measurementMatrix.submatrix id (Subtype.val : {v // v ∈ S} → V)) *
        T_C * Δ * T_B *
        (net.excitationMatrix.submatrix (Subtype.val : {v // v ∉ S} → V) id)) c b =
        (T_C * Δ * T_B) ⟨c.1, hcS⟩ ⟨b.1, hbS⟩ := by
      have hassoc : (net.measurementMatrix.submatrix id (Subtype.val : {v // v ∈ S} → V)) *
          T_C * Δ * T_B *
          (net.excitationMatrix.submatrix (Subtype.val : {v // v ∉ S} → V) id) =
          (net.measurementMatrix.submatrix id (Subtype.val : {v // v ∈ S} → V)) *
            (T_C * Δ * T_B) *
            (net.excitationMatrix.submatrix (Subtype.val : {v // v ∉ S} → V) id) := by
        simp only [Matrix.mul_assoc]
      rw [hassoc, Matrix.mul_apply]
      conv_lhs => enter [2, x, 1]; rw [Matrix.mul_apply]
      simp only [Matrix.submatrix_apply, id_eq, measurementMatrix_apply,
        excitationMatrix_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero]
      have h1 : ∀ j : {v // v ∉ S},
          (∑ i : {v // v ∈ S}, if i.1 = c.1 then (T_C * Δ * T_B) i j else 0) =
            (T_C * Δ * T_B) ⟨c.1, hcS⟩ j := by
        intro j
        rw [Finset.sum_eq_single ⟨c.1, hcS⟩]
        · simp
        · intro i _ hi
          have hne : i.1 ≠ c.1 := fun heq ↦ hi (Subtype.ext heq)
          simp [hne]
        · simp
      simp_rw [h1]
      rw [Finset.sum_eq_single ⟨b.1, hbS⟩]
      · simp
      · intro j _ hj
        have hne : j.1 ≠ b.1 := fun heq ↦ hj (Subtype.ext heq)
        simp [hne]
      · simp
    rw [hLHS, hLHS_blk, hRHS]
  rw [net.det_sensitivitySquareMatrix_ne_zero_iff_implication e G]
  constructor
  · intro himp Δ hΔ hmul
    let Δblk : Matrix ({v // v ∈ S} ⊕ {v // v ∉ S}) ({v // v ∈ S} ⊕ {v // v ∉ S}) ℂ :=
      Matrix.fromBlocks 0 Δ 0 0
    let Δfull : Matrix V V ℂ := Δblk.submatrix eS.symm eS.symm
    have hΔfull_supp : net.IsUnknownSupported Δfull := by
      intro i j hij
      change Δblk (eS.symm i) (eS.symm j) = 0
      by_cases hi : i ∈ S
      · by_cases hj : j ∈ S
        · have hei : eS.symm i = Sum.inl ⟨i, hi⟩ := Equiv.sumCompl_symm_apply_of_pos hi
          have hej : eS.symm j = Sum.inl ⟨j, hj⟩ := Equiv.sumCompl_symm_apply_of_pos hj
          simp [Δblk, hei, hej]
        · have hei : eS.symm i = Sum.inl ⟨i, hi⟩ := Equiv.sumCompl_symm_apply_of_pos hi
          have hej : eS.symm j = Sum.inr ⟨j, hj⟩ := Equiv.sumCompl_symm_apply_of_neg hj
          rw [hei, hej]
          exact hΔ ⟨i, hi⟩ ⟨j, hj⟩ hij
      · have hei : eS.symm i = Sum.inr ⟨i, hi⟩ := Equiv.sumCompl_symm_apply_of_neg hi
        cases hej : eS.symm j <;> simp [Δblk, hei]
    have hmul_full : net.measurementMatrix * closedLoopMatrix G * Δfull * closedLoopMatrix G *
        net.excitationMatrix = 0 := by
      ext c b
      rw [hprod_entry Δ c b, hmul]
    have hzero := himp Δfull hΔfull_supp hmul_full
    ext i j
    have hpt := congrFun (congrFun hzero i.1) j.1
    have hei : eS.symm i.1 = Sum.inl i := Equiv.sumCompl_symm_apply_of_pos i.2
    have hej : eS.symm j.1 = Sum.inr j := Equiv.sumCompl_symm_apply_of_neg j.2
    simpa [Δfull, Δblk, hei, hej] using hpt
  · intro himp Δfull hΔfull hmul
    let Δ : Matrix {v // v ∈ S} {v // v ∉ S} ℂ :=
      Δfull.submatrix (Subtype.val : {v // v ∈ S} → V) (Subtype.val : {v // v ∉ S} → V)
    have hΔ_supp : ∀ (i : {v // v ∈ S}) (j : {v // v ∉ S}),
        (j.1, i.1) ∉ net.unknownEdges → Δ i j = 0 :=
      fun i j hij ↦ hΔfull i.1 j.1 hij
    let Δblk : Matrix ({v // v ∈ S} ⊕ {v // v ∉ S}) ({v // v ∈ S} ⊕ {v // v ∉ S}) ℂ :=
      Matrix.fromBlocks 0 Δ 0 0
    have hΔfull_eq : Δblk.submatrix eS.symm eS.symm = Δfull := by
      have hsub := isSeparablePartition_unknown_submatrix_fromBlocks net hS hΔfull
      have hre := congrArg (fun M : Matrix _ _ ℂ ↦ M.submatrix eS.symm eS.symm) hsub
      have hL : (Δfull.submatrix eS eS).submatrix eS.symm eS.symm = Δfull := by
        ext i j; simp
      rw [hL] at hre
      exact hre.symm
    have hmul_blk : (net.measurementMatrix.submatrix id (Subtype.val : {v // v ∈ S} → V)) *
        T_C * Δ * T_B *
        (net.excitationMatrix.submatrix (Subtype.val : {v // v ∉ S} → V) id) = 0 := by
      ext c b
      rw [← hprod_entry Δ c b]
      change (net.measurementMatrix * closedLoopMatrix G * (Δblk.submatrix eS.symm eS.symm) *
        closedLoopMatrix G * net.excitationMatrix) c b = 0
      rw [hΔfull_eq, hmul]
      rfl
    have hΔ_zero := himp Δ hΔ_supp hmul_blk
    rw [← hΔfull_eq]
    have hΔblk0 : Δblk = 0 := by
      dsimp only [Δblk]
      rw [hΔ_zero, Matrix.fromBlocks_zero]
    ext i j
    simp [hΔblk0]

/-- Repaired block implication characterization of `det K ≠ 0` on `separableNetwork`. -/
theorem det_sensitivitySquareMatrix_ne_zero_iff_separable_implication
    {VC VB : Type*} [Fintype VC] [DecidableEq VC] [Fintype VB] [DecidableEq VB]
    (knownC : Finset (VC × VC)) (knownB : Finset (VB × VB))
    (unknownCB : Finset (VB × VC)) (excB : Finset VB) (measC : Finset VC)
    (e : (separableNetwork knownC knownB unknownCB excB measC).Assignation)
    {G_C : Matrix VC VC ℂ} {G_B : Matrix VB VB ℂ} (G_unk : Matrix VC VB ℂ)
    (hGC : IsUnit (1 - G_C)) (hGB : IsUnit (1 - G_B)) :
    ((separableNetwork knownC knownB unknownCB excB measC).sensitivitySquareMatrix e
      (Matrix.fromBlocks G_C G_unk 0 G_B)).det ≠ 0 ↔
      ∀ Δ : Matrix VC VB ℂ, (∀ i j, (j, i) ∉ unknownCB → Δ i j = 0) →
        subMeasurementMatrix measC * closedLoopMatrix G_C * Δ * closedLoopMatrix G_B *
          subExcitationMatrix excB = 0 → Δ = 0 := by
  let net := separableNetwork knownC knownB unknownCB excB measC
  let G : Matrix (VC ⊕ VB) (VC ⊕ VB) ℂ := Matrix.fromBlocks G_C G_unk 0 G_B
  have hcl : closedLoopMatrix G =
      Matrix.fromBlocks (closedLoopMatrix G_C)
        (closedLoopMatrix G_C * G_unk * closedLoopMatrix G_B) 0 (closedLoopMatrix G_B) :=
    closedLoopMatrix_fromBlocks_zero₂₁ hGC hGB
  have hprod : ∀ (Δ : Matrix VC VB ℂ) (c : measC) (b : excB),
      let Δfull : Matrix (VC ⊕ VB) (VC ⊕ VB) ℂ := Matrix.fromBlocks 0 Δ 0 0
      (net.measurementMatrix * closedLoopMatrix G * Δfull * closedLoopMatrix G *
        net.excitationMatrix)
        (separableMeasuredEquiv knownC knownB unknownCB excB measC c)
        (separableExcitedEquiv knownC knownB unknownCB excB measC b) =
      (subMeasurementMatrix measC * closedLoopMatrix G_C * Δ * closedLoopMatrix G_B *
        subExcitationMatrix excB) c b := by
    intro Δ c b Δfull
    have hmid : closedLoopMatrix G * Δfull * closedLoopMatrix G =
        Matrix.fromBlocks 0 (closedLoopMatrix G_C * Δ * closedLoopMatrix G_B) 0 0 := by
      rw [hcl]
      dsimp only [Δfull]
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp
    have hassoc : net.measurementMatrix * closedLoopMatrix G * Δfull *
        closedLoopMatrix G * net.excitationMatrix =
        net.measurementMatrix * (closedLoopMatrix G * Δfull * closedLoopMatrix G) *
          net.excitationMatrix := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, hmid]
    simpa only [Matrix.mul_assoc] using
      separableNetwork_fromBlocks_sandwich_apply knownC knownB unknownCB excB measC
        0 (closedLoopMatrix G_C * Δ * closedLoopMatrix G_B) 0 c b
  rw [net.det_sensitivitySquareMatrix_ne_zero_iff_implication e G]
  constructor
  · intro himp Δ hΔ hmul
    let Δfull : Matrix (VC ⊕ VB) (VC ⊕ VB) ℂ := Matrix.fromBlocks 0 Δ 0 0
    have hfull_supp : net.IsUnknownSupported Δfull :=
      (isUnknownSupported_separableNetwork_fromBlocks_iff knownC knownB unknownCB excB measC
        0 Δ 0 0).mpr ⟨rfl, rfl, rfl, hΔ⟩
    have hfull_mul : net.measurementMatrix * closedLoopMatrix G * Δfull *
        closedLoopMatrix G * net.excitationMatrix = 0 := by
      ext c' b'
      let c := (separableMeasuredEquiv knownC knownB unknownCB excB measC).symm c'
      let b := (separableExcitedEquiv knownC knownB unknownCB excB measC).symm b'
      have hc : separableMeasuredEquiv knownC knownB unknownCB excB measC c = c' :=
        Equiv.apply_symm_apply _ _
      have hb : separableExcitedEquiv knownC knownB unknownCB excB measC b = b' :=
        Equiv.apply_symm_apply _ _
      rw [← hc, ← hb, hprod Δ c b, hmul]
      rfl
    have hzero := himp Δfull hfull_supp hfull_mul
    ext i j
    have hpt := congrFun (congrFun hzero (Sum.inl i)) (Sum.inr j)
    simpa [Δfull] using hpt
  · intro himp Δfull hΔfull hmul
    let M : Matrix VC VB ℂ := Δfull.toBlocks₁₂
    have hblk : Δfull = Matrix.fromBlocks Δfull.toBlocks₁₁ M
        Δfull.toBlocks₂₁ Δfull.toBlocks₂₂ := (Matrix.fromBlocks_toBlocks Δfull).symm
    rw [hblk] at hΔfull
    obtain ⟨h11, h21, h22, h12⟩ :=
      (isUnknownSupported_separableNetwork_fromBlocks_iff knownC knownB unknownCB excB measC
        Δfull.toBlocks₁₁ M Δfull.toBlocks₂₁ Δfull.toBlocks₂₂).mp hΔfull
    have hΔfull_eq : Δfull =
        (Matrix.fromBlocks (0 : Matrix VC VC ℂ) M
          (0 : Matrix VB VC ℂ) (0 : Matrix VB VB ℂ)) := by
      rw [hblk, h11, h21, h22]
    have hmul_blk : subMeasurementMatrix measC * closedLoopMatrix G_C * M *
        closedLoopMatrix G_B * subExcitationMatrix excB = 0 := by
      ext c b
      rw [← hprod M c b]
      change (net.measurementMatrix * closedLoopMatrix G *
          (Matrix.fromBlocks (0 : Matrix VC VC ℂ) M
            (0 : Matrix VB VC ℂ) (0 : Matrix VB VB ℂ)) *
          closedLoopMatrix G * net.excitationMatrix)
        (separableMeasuredEquiv knownC knownB unknownCB excB measC c)
        (separableExcitedEquiv knownC knownB unknownCB excB measC b) = 0
      rw [← hΔfull_eq, hmul]
      rfl
    have hzero := himp M h12 hmul_blk
    rw [hΔfull_eq, hzero, Matrix.fromBlocks_zero]

/-- On a separable network with `m_∘ = n_B n_C`, generic global identifiability obeys a sharp
dichotomy in terms of `det K(G)`. -/
theorem IsSeparable.separable_global_identifiability_dichotomy
    {net : DynamicalNetwork V} (hsep : net.IsSeparable) (e : net.Assignation) :
    Xor
      (net.HoldsForAlmostAll (fun G ↦ (net.sensitivitySquareMatrix e G).det ≠ 0) ∧
        net.IsGenericallyGloballyIdentifiable)
      ((∀ G, net.IsSupported G → IsStableMatrix G →
          (net.sensitivitySquareMatrix e G).det = 0) ∧
        (∀ G, net.IsSupported G → IsStableMatrix G → ¬ net.IsGloballyIdentifiableAt G)) := by
  have hcontra :
      net.HoldsForAlmostAll (fun G ↦ (net.sensitivitySquareMatrix e G).det ≠ 0) →
      (∀ G, net.IsSupported G → IsStableMatrix G →
        (net.sensitivitySquareMatrix e G).det = 0) → False := by
    intro hae_det hdet0
    have hae_mem : ∀ᵐ p ∂(volume.restrict net.stableParamSet), p ∈ net.stableParamSet :=
      ae_restrict_mem net.isOpen_stableParamSet.measurableSet
    have hfalse : ∀ᵐ p ∂(volume.restrict net.stableParamSet), False := by
      filter_upwards [hae_mem, hae_det] with p hp hne
      exact hne (hdet0 (net.matrixOfParam p) (net.isSupported_matrixOfParam p)
        (net.mem_stableParamSet_iff.mp hp))
    have hvol0 : volume net.stableParamSet = 0 := by
      simpa [ae_iff, Measure.restrict_apply_univ] using hfalse
    exact net.stableParamSet_volume_pos.ne' hvol0
  rcases net.network_local_identifiability_dichotomy with
    ⟨⟨hae_rank, hloc⟩, _⟩ | ⟨⟨hrank_lt, _, hnot_glob⟩, _⟩
  · have hae_det : net.HoldsForAlmostAll (fun G ↦ (net.sensitivitySquareMatrix e G).det ≠ 0) :=
      hae_rank.mono fun p hp ↦ (net.det_sensitivitySquareMatrix_ne_zero_iff_rank_eq e _).mpr hp
    exact Or.inl ⟨⟨hae_det,
      hsep.isGenericallyLocallyIdentifiable_iff_isGenericallyGloballyIdentifiable.mp hloc⟩,
      fun ⟨hdet0, _⟩ ↦ hcontra hae_det hdet0⟩
  · have hdet0 : ∀ G, net.IsSupported G → IsStableMatrix G →
        (net.sensitivitySquareMatrix e G).det = 0 := fun G hG hstab ↦ by
      by_contra hne
      exact (hrank_lt G hG hstab).ne
        ((net.det_sensitivitySquareMatrix_ne_zero_iff_rank_eq e G).mp hne)
    exact Or.inr ⟨⟨hdet0, hnot_glob⟩, fun ⟨hae_det, _⟩ ↦ hcontra hae_det hdet0⟩

/-- Cardinality-equality form of the separable global identifiability dichotomy assuming
`m_∘ = n_B n_C`. -/
theorem IsSeparable.separable_global_identifiability_dichotomy_of_card_eq
    {net : DynamicalNetwork V} (hsep : net.IsSeparable)
    (hm : net.numUnknown = net.numExcited * net.numMeasured) :
    let e := net.assignationOfCardEq hm
    Xor
      (net.HoldsForAlmostAll (fun G ↦ (net.sensitivitySquareMatrix e G).det ≠ 0) ∧
        net.IsGenericallyGloballyIdentifiable)
      ((∀ G, net.IsSupported G → IsStableMatrix G →
          (net.sensitivitySquareMatrix e G).det = 0) ∧
        (∀ G, net.IsSupported G → IsStableMatrix G → ¬ net.IsGloballyIdentifiableAt G)) :=
  hsep.separable_global_identifiability_dichotomy (net.assignationOfCardEq hm)

theorem IsSeparable.isGenericallyGloballyIdentifiable_iff_ae_det_ne_zero
    {net : DynamicalNetwork V} (hsep : net.IsSeparable) (e : net.Assignation) :
    net.IsGenericallyGloballyIdentifiable ↔
      net.HoldsForAlmostAll (fun G ↦ (net.sensitivitySquareMatrix e G).det ≠ 0) := by
  rw [← hsep.isGenericallyLocallyIdentifiable_iff_isGenericallyGloballyIdentifiable,
    net.isGenericallyLocallyIdentifiable_iff_ae_rank_eq]
  refine ⟨fun hae ↦ hae.mono fun p hp ↦ ?_, fun hae ↦ hae.mono fun p hp ↦ ?_⟩
  · exact (net.det_sensitivitySquareMatrix_ne_zero_iff_rank_eq e _).mpr hp
  · exact (net.det_sensitivitySquareMatrix_ne_zero_iff_rank_eq e _).mp hp

theorem IsSeparable.isGenericallyGloballyIdentifiable_iff_ae_det_ne_zero_of_card_eq
    {net : DynamicalNetwork V} (hsep : net.IsSeparable)
    (hm : net.numUnknown = net.numExcited * net.numMeasured) :
    net.IsGenericallyGloballyIdentifiable ↔
      net.HoldsForAlmostAll
        (fun G ↦ (net.sensitivitySquareMatrix (net.assignationOfCardEq hm) G).det ≠ 0) :=
  hsep.isGenericallyGloballyIdentifiable_iff_ae_det_ne_zero (net.assignationOfCardEq hm)

theorem IsSeparable.isGenericallyGloballyIdentifiable_iff_exists_det_ne_zero
    {net : DynamicalNetwork V} (hsep : net.IsSeparable) (e : net.Assignation) :
    net.IsGenericallyGloballyIdentifiable ↔
      ∃ G, net.IsSupported G ∧ IsStableMatrix G ∧ (net.sensitivitySquareMatrix e G).det ≠ 0 := by
  rw [← hsep.isGenericallyLocallyIdentifiable_iff_isGenericallyGloballyIdentifiable,
    net.isGenericallyLocallyIdentifiable_iff_exists_rank_eq]
  refine ⟨fun ⟨G, hG, hstab, hrank⟩ ↦ ⟨G, hG, hstab, ?_⟩,
    fun ⟨G, hG, hstab, hdet⟩ ↦ ⟨G, hG, hstab, ?_⟩⟩
  · exact (net.det_sensitivitySquareMatrix_ne_zero_iff_rank_eq e G).mpr hrank
  · exact (net.det_sensitivitySquareMatrix_ne_zero_iff_rank_eq e G).mp hdet

theorem IsSeparable.isGenericallyGloballyIdentifiable_iff_exists_det_ne_zero_of_card_eq
    {net : DynamicalNetwork V} (hsep : net.IsSeparable)
    (hm : net.numUnknown = net.numExcited * net.numMeasured) :
    net.IsGenericallyGloballyIdentifiable ↔
      ∃ G, net.IsSupported G ∧ IsStableMatrix G ∧
        (net.sensitivitySquareMatrix (net.assignationOfCardEq hm) G).det ≠ 0 :=
  hsep.isGenericallyGloballyIdentifiable_iff_exists_det_ne_zero (net.assignationOfCardEq hm)

end Theorem31

end DynamicalNetwork

/-! ### 5. Non-Vacuity Witnesses and Determinant Erratum Counterexample -/

section CounterexampleAndNonVacuity

/-- Two-node separable network witnessing that `det K = m_∘` can fail even when the network is
Schur stable, `m_∘ = n_B n_C`, and the sensitivity implication holds. -/
def detEqNumUnknownCounterexampleNet : DynamicalNetwork (Fin 2) where
  knownEdges := {(0, 0)}
  unknownEdges := {(0, 1)}
  disjoint_edges := by simp
  excitedNodes := {0}
  measuredNodes := {1}

/-- Schur-stable supported network matrix for `detEqNumUnknownCounterexampleNet`. -/
noncomputable def detEqNumUnknownCounterexampleMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(1 / 2 : ℂ), 0], ![1, 0]]

theorem isSeparable_detEqNumUnknownCounterexampleNet :
    detEqNumUnknownCounterexampleNet.IsSeparable := by
  refine ⟨{1}, fun c hc ↦ by simpa [detEqNumUnknownCounterexampleNet] using hc,
    fun b hb ↦ by simp [detEqNumUnknownCounterexampleNet] at hb; simp [hb], ?_, ?_⟩
  · rintro e he
    simp only [detEqNumUnknownCounterexampleNet, Finset.mem_singleton] at he; subst he; simp
  · rintro e he
    simp only [detEqNumUnknownCounterexampleNet, Finset.mem_singleton] at he; subst he; simp

@[simp] theorem numExcited_detEqNumUnknownCounterexampleNet :
    detEqNumUnknownCounterexampleNet.numExcited = 1 := by
  simp [detEqNumUnknownCounterexampleNet, DynamicalNetwork.numExcited_def]

@[simp] theorem numMeasured_detEqNumUnknownCounterexampleNet :
    detEqNumUnknownCounterexampleNet.numMeasured = 1 := by
  simp [detEqNumUnknownCounterexampleNet, DynamicalNetwork.numMeasured_def]

@[simp] theorem numUnknown_detEqNumUnknownCounterexampleNet :
    detEqNumUnknownCounterexampleNet.numUnknown = 1 := by
  simp [detEqNumUnknownCounterexampleNet, DynamicalNetwork.numUnknown_def]

theorem isSupported_detEqNumUnknownCounterexampleMat :
    detEqNumUnknownCounterexampleNet.IsSupported detEqNumUnknownCounterexampleMat := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp [detEqNumUnknownCounterexampleNet, DynamicalNetwork.allEdges_def,
      detEqNumUnknownCounterexampleMat] at hij ⊢

theorem entry_ne_zero_detEqNumUnknownCounterexampleMat :
    ∀ e ∈ detEqNumUnknownCounterexampleNet.allEdges,
      detEqNumUnknownCounterexampleMat e.2 e.1 ≠ 0 := by
  intro e he
  simp only [detEqNumUnknownCounterexampleNet, DynamicalNetwork.allEdges_def, Finset.mem_union,
    Finset.mem_singleton] at he
  rcases he with rfl | rfl <;> norm_num [detEqNumUnknownCounterexampleMat]

theorem isStableMatrix_detEqNumUnknownCounterexampleMat :
    IsStableMatrix detEqNumUnknownCounterexampleMat := by
  rw [isStableMatrix_iff_charpoly_isRoot]
  intro μ hμ
  rw [Polynomial.IsRoot.def, Matrix.charpoly, Matrix.det_fin_two] at hμ
  have hroot : (μ - 1 / 2) * μ = 0 := by simpa [detEqNumUnknownCounterexampleMat] using hμ
  rcases mul_eq_zero.mp hroot with h | rfl
  · rw [sub_eq_zero.mp h]; norm_num
  · norm_num

theorem closedLoopMatrix_detEqNumUnknownCounterexampleMat :
    closedLoopMatrix detEqNumUnknownCounterexampleMat = Matrix.of ![![(2 : ℂ), 0], ![2, 1]] := by
  rw [closedLoopMatrix_def]
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [detEqNumUnknownCounterexampleMat, Matrix.mul_apply, Fin.sum_univ_two]

theorem det_sensitivitySquareMatrix_detEqNumUnknownCounterexampleMat
    (e : detEqNumUnknownCounterexampleNet.Assignation) :
    (detEqNumUnknownCounterexampleNet.sensitivitySquareMatrix e
      detEqNumUnknownCounterexampleMat).det = 2 := by
  have _ : Unique detEqNumUnknownCounterexampleNet.unknownEdges :=
    ⟨⟨⟨(0, 1), by simp [detEqNumUnknownCounterexampleNet]⟩⟩, fun α ↦ by
      ext : 1; simpa [detEqNumUnknownCounterexampleNet] using α.2⟩
  rw [Matrix.det_unique, DynamicalNetwork.sensitivitySquareMatrix_apply,
    closedLoopMatrix_detEqNumUnknownCounterexampleMat]
  have hα : (default : detEqNumUnknownCounterexampleNet.unknownEdges).1 = (0, 1) :=
    Finset.mem_singleton.mp (default : detEqNumUnknownCounterexampleNet.unknownEdges).2
  have h1 : (e default).1.1 = 0 := Finset.mem_singleton.mp (e default).1.2
  have h2 : (e default).2.1 = 1 := Finset.mem_singleton.mp (e default).2.2
  rw [hα, h1, h2]; norm_num

theorem detEqNumUnknownCounterexample_implication :
    ∀ Δ, detEqNumUnknownCounterexampleNet.IsUnknownSupported Δ →
      detEqNumUnknownCounterexampleNet.measurementMatrix *
          closedLoopMatrix detEqNumUnknownCounterexampleMat * Δ *
          closedLoopMatrix detEqNumUnknownCounterexampleMat *
          detEqNumUnknownCounterexampleNet.excitationMatrix = 0 →
        Δ = 0 := by
  have hm : detEqNumUnknownCounterexampleNet.numUnknown =
      detEqNumUnknownCounterexampleNet.numExcited *
        detEqNumUnknownCounterexampleNet.numMeasured := by simp
  let e := detEqNumUnknownCounterexampleNet.assignationOfCardEq hm
  rw [← detEqNumUnknownCounterexampleNet.det_sensitivitySquareMatrix_ne_zero_iff_implication e
    detEqNumUnknownCounterexampleMat,
    det_sensitivitySquareMatrix_detEqNumUnknownCounterexampleMat e]
  norm_num

/-- Compiling counterexample showing that the `det K = m_∘` condition fails on a valid
Schur-stable separable network with `m_∘ = n_B n_C = 1`, where the sensitivity implication holds
and `det K(G) = 2 ≠ 0`, yet `det K(G) ≠ m_∘`. -/
theorem detEqNumUnknownCounterexample (e : detEqNumUnknownCounterexampleNet.Assignation) :
    detEqNumUnknownCounterexampleNet.IsSeparable ∧
      detEqNumUnknownCounterexampleNet.numUnknown =
        detEqNumUnknownCounterexampleNet.numExcited *
          detEqNumUnknownCounterexampleNet.numMeasured ∧
      detEqNumUnknownCounterexampleNet.IsSupported detEqNumUnknownCounterexampleMat ∧
      IsStableMatrix detEqNumUnknownCounterexampleMat ∧
      (∀ ed ∈ detEqNumUnknownCounterexampleNet.allEdges,
        detEqNumUnknownCounterexampleMat ed.2 ed.1 ≠ 0) ∧
      (∀ Δ, detEqNumUnknownCounterexampleNet.IsUnknownSupported Δ →
        detEqNumUnknownCounterexampleNet.measurementMatrix *
            closedLoopMatrix detEqNumUnknownCounterexampleMat * Δ *
            closedLoopMatrix detEqNumUnknownCounterexampleMat *
            detEqNumUnknownCounterexampleNet.excitationMatrix = 0 →
          Δ = 0) ∧
      (detEqNumUnknownCounterexampleNet.sensitivitySquareMatrix e
        detEqNumUnknownCounterexampleMat).det = 2 ∧
      (detEqNumUnknownCounterexampleNet.sensitivitySquareMatrix e
        detEqNumUnknownCounterexampleMat).det ≠ 0 ∧
      (detEqNumUnknownCounterexampleNet.sensitivitySquareMatrix e
        detEqNumUnknownCounterexampleMat).det ≠
        (detEqNumUnknownCounterexampleNet.numUnknown : ℂ) := by
  refine ⟨isSeparable_detEqNumUnknownCounterexampleNet, by simp,
    isSupported_detEqNumUnknownCounterexampleMat, isStableMatrix_detEqNumUnknownCounterexampleMat,
    entry_ne_zero_detEqNumUnknownCounterexampleMat, detEqNumUnknownCounterexample_implication,
    det_sensitivitySquareMatrix_detEqNumUnknownCounterexampleMat e, ?_, ?_⟩
  · rw [det_sensitivitySquareMatrix_detEqNumUnknownCounterexampleMat e]; norm_num
  · rw [det_sensitivitySquareMatrix_detEqNumUnknownCounterexampleMat e,
      numUnknown_detEqNumUnknownCounterexampleNet]
    norm_num

theorem detEqNumUnknownCounterexample_refutes_iff
    (e : detEqNumUnknownCounterexampleNet.Assignation) :
    ¬ (((detEqNumUnknownCounterexampleNet.sensitivitySquareMatrix e
          detEqNumUnknownCounterexampleMat).det =
          (detEqNumUnknownCounterexampleNet.numUnknown : ℂ)) ↔
        ∀ Δ, detEqNumUnknownCounterexampleNet.IsUnknownSupported Δ →
          detEqNumUnknownCounterexampleNet.measurementMatrix *
              closedLoopMatrix detEqNumUnknownCounterexampleMat * Δ *
              closedLoopMatrix detEqNumUnknownCounterexampleMat *
              detEqNumUnknownCounterexampleNet.excitationMatrix = 0 →
            Δ = 0) :=
  fun hiff ↦ (detEqNumUnknownCounterexample e).2.2.2.2.2.2.2.2
    (hiff.mpr detEqNumUnknownCounterexample_implication)

theorem detEqNumUnknownCounterexampleNet_isGenericallyGloballyIdentifiable :
    detEqNumUnknownCounterexampleNet.IsGenericallyGloballyIdentifiable := by
  have hm : detEqNumUnknownCounterexampleNet.numUnknown =
      detEqNumUnknownCounterexampleNet.numExcited *
        detEqNumUnknownCounterexampleNet.numMeasured := by simp
  let e := detEqNumUnknownCounterexampleNet.assignationOfCardEq hm
  rw [DynamicalNetwork.IsSeparable.isGenericallyGloballyIdentifiable_iff_exists_det_ne_zero
    isSeparable_detEqNumUnknownCounterexampleNet e]
  refine ⟨detEqNumUnknownCounterexampleMat, isSupported_detEqNumUnknownCounterexampleMat,
    isStableMatrix_detEqNumUnknownCounterexampleMat, ?_⟩
  rw [det_sensitivitySquareMatrix_detEqNumUnknownCounterexampleMat e]; norm_num

end CounterexampleAndNonVacuity

end Papers.arxiv_2309_14892

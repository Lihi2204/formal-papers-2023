module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahito Hayashi, "Secure network coding
   with adaptive and active attack", arXiv:2311.10297 (v1), https://arxiv.org/abs/2311.10297v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_10297.CausalLinearActive
public import Papers.arxiv_2311_10297.ConditionalShearerHan
public import Papers.arxiv_2311_10297.SystematicMDS
public import TauCeti.Combinatorics.Network.ShortestAugmentation
public import TauCeti.Combinatorics.Network.Decomposition
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Operational $r$-Wiretap Network Coding Capacities and Active-to-Passive Simulation

Formalization of Sections 2, 3, and 4 of Masahito Hayashi, *"Secure network coding with adaptive
and active attack"*, `arXiv:2311.10297v1`, proved in Lean with standard axioms. Re-exports
Section 4 (`CausalLinearActive`), proves the $C_2$ and $C_1$ converses (interactive hybrid
rectangle theorem), and proves operational achievability of $\mathrm{mincut}_2 - r$ via
`TauCeti.Flow` and `SystematicMDS`.
-/

public section
noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2311_10297

/-! ## Section 1: $r$-Wiretap Networks, Pseudo-Source Nodes, and Minimum Cuts -/

/-- An acyclic single-source single-terminal directed wiretap network. -/
structure WiretapNetwork (V E : Type*) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] where
  /-- Tail (source) vertex of each directed edge. -/
  src : E → V
  /-- Head (destination) vertex of each directed edge. -/
  dst : E → V
  /-- Distinguished source vertex (Alice). -/
  source : V
  /-- Distinguished terminal vertex (Bob). -/
  terminal : V
  source_ne_terminal : source ≠ terminal
  no_in_source : ∀ e : E, dst e ≠ source
  no_out_terminal : ∀ e : E, src e ≠ terminal
  /-- Topological ordering witnessing acyclicity of the network. -/
  topo : V → ℕ
  acyclic : ∀ e : E, topo (src e) < topo (dst e)

namespace WiretapNetwork
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Intermediate node with no incoming edges (`v ≠ source`, `v ≠ terminal`, `∀ e, dst e ≠ v`). -/
@[expose] def IsPseudoSource (N : WiretapNetwork V E) (v : V) : Prop :=
  v ≠ N.source ∧ v ≠ N.terminal ∧ ∀ e : E, N.dst e ≠ v
instance instDecidableIsPseudoSource (N : WiretapNetwork V E) (v : V) :
    Decidable (N.IsPseudoSource v) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
/-- Finset of all pseudo-source nodes in `N`. -/
@[expose] def pseudoSources (N : WiretapNetwork V E) : Finset V :=
  Finset.univ.filter N.IsPseudoSource
@[simp, grind =] theorem mem_pseudoSources (N : WiretapNetwork V E) (v : V) :
    v ∈ N.pseudoSources ↔ N.IsPseudoSource v := by simp [pseudoSources]
theorem source_notMem_pseudoSources (N : WiretapNetwork V E) : N.source ∉ N.pseudoSources := by
  simp [IsPseudoSource]
theorem terminal_notMem_pseudoSources (N : WiretapNetwork V E) : N.terminal ∉ N.pseudoSources := by
  simp [IsPseudoSource]
/-- General source-terminal vertex cut `U ⊆ V` with `source ∈ U` and `terminal ∉ U`. -/
@[expose] def IsSTCut (N : WiretapNetwork V E) (U : Finset V) : Prop :=
  N.source ∈ U ∧ N.terminal ∉ U
instance instDecidableIsSTCut (N : WiretapNetwork V E) (U : Finset V) :
    Decidable (N.IsSTCut U) := inferInstanceAs (Decidable (_ ∧ _))
/-- Formulation-1 cut: `source ∈ U`, `terminal ∉ U`, all pseudo-sources in `U`. -/
@[expose] def IsCut1 (N : WiretapNetwork V E) (U : Finset V) : Prop :=
  N.source ∈ U ∧ N.terminal ∉ U ∧ ∀ v : V, N.IsPseudoSource v → v ∈ U
instance instDecidableIsCut1 (N : WiretapNetwork V E) (U : Finset V) :
    Decidable (N.IsCut1 U) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
/-- Formulation-2 cut: `source ∈ U`, `terminal ∉ U`, no pseudo-source in `U`. -/
@[expose] def IsCut2 (N : WiretapNetwork V E) (U : Finset V) : Prop :=
  N.source ∈ U ∧ N.terminal ∉ U ∧ ∀ v : V, N.IsPseudoSource v → v ∉ U
instance instDecidableIsCut2 (N : WiretapNetwork V E) (U : Finset V) :
    Decidable (N.IsCut2 U) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
/-- Directed edges crossing from `U` to `V \ U`. -/
@[expose] def cutEdges (N : WiretapNetwork V E) (U : Finset V) : Finset E :=
  Finset.univ.filter fun e ↦ N.src e ∈ U ∧ N.dst e ∉ U
/-- Alias for `cutEdges` used in Formulation 1. -/
abbrev cutEdges1 (N : WiretapNetwork V E) (U : Finset V) : Finset E := N.cutEdges U
/-- Bidirectional edges crossing between `U` and `V \ U`. -/
@[expose] def crossCutEdges (N : WiretapNetwork V E) (U : Finset V) : Finset E :=
  Finset.univ.filter fun e ↦ (N.src e ∈ U) ≠ (N.dst e ∈ U)
/-- Directed edges whose source vertex is not a pseudo-source node. -/
@[expose] def nonPseudoEdges (N : WiretapNetwork V E) : Finset E :=
  Finset.univ.filter fun e ↦ ¬ N.IsPseudoSource (N.src e)
/-- Directed edges crossing from `U` to `V \ U` with non-pseudo-source origin. -/
@[expose] def nonPseudoCutEdges (N : WiretapNetwork V E) (U : Finset V) : Finset E :=
  (N.cutEdges U).filter fun e ↦ ¬ N.IsPseudoSource (N.src e)
@[simp] theorem mem_cutEdges (N : WiretapNetwork V E) (U : Finset V) (e : E) :
    e ∈ N.cutEdges U ↔ N.src e ∈ U ∧ N.dst e ∉ U := by simp [cutEdges]
@[simp] theorem mem_crossCutEdges (N : WiretapNetwork V E) (U : Finset V) (e : E) :
    e ∈ N.crossCutEdges U ↔ (N.src e ∈ U) ≠ (N.dst e ∈ U) := by simp [crossCutEdges]
@[simp] theorem mem_nonPseudoCutEdges (N : WiretapNetwork V E) (U : Finset V) (e : E) :
    e ∈ N.nonPseudoCutEdges U ↔ N.src e ∈ U ∧ N.dst e ∉ U ∧ ¬ N.IsPseudoSource (N.src e) := by
  simp [nonPseudoCutEdges, cutEdges, and_assoc]
theorem nonPseudoCutEdges_eq_cutEdges_sdiff (N : WiretapNetwork V E) (U : Finset V) :
    N.nonPseudoCutEdges U = N.cutEdges (U \ N.pseudoSources) := by
  ext e; simp only [mem_nonPseudoCutEdges, mem_cutEdges, Finset.mem_sdiff, mem_pseudoSources]
  exact ⟨fun ⟨hs, hd, hnp⟩ ↦ ⟨⟨hs, hnp⟩, fun h ↦ hd h.1⟩,
    fun ⟨⟨hs, hnp⟩, hd⟩ ↦ ⟨hs, fun h ↦ hd ⟨h, fun hp ↦ hp.2.2 e rfl⟩, hnp⟩⟩
theorem nonPseudoCutEdges_eq_cutEdges_of_isCut2 (N : WiretapNetwork V E) {U : Finset V}
    (hU : N.IsCut2 U) : N.nonPseudoCutEdges U = N.cutEdges U := by
  rw [N.nonPseudoCutEdges_eq_cutEdges_sdiff, Finset.sdiff_eq_self_iff_disjoint.mpr]
  exact Finset.disjoint_left.mpr fun v hvU hvp ↦ hU.2.2 v ((N.mem_pseudoSources v).mp hvp) hvU
/-- Finset of all general source-terminal cuts of `N`. -/
@[expose] def stCuts (N : WiretapNetwork V E) : Finset (Finset V) := Finset.univ.filter N.IsSTCut
/-- Finset of all Formulation-1 source-terminal cuts of `N`. -/
@[expose] def cuts1 (N : WiretapNetwork V E) : Finset (Finset V) := Finset.univ.filter N.IsCut1
/-- Finset of all Formulation-2 source-terminal cuts of `N`. -/
@[expose] def cuts2 (N : WiretapNetwork V E) : Finset (Finset V) := Finset.univ.filter N.IsCut2
/-- Canonical Formulation-1 cut `{source} ∪ pseudoSources`. -/
@[expose] def baseCut1 (N : WiretapNetwork V E) : Finset V := insert N.source N.pseudoSources
/-- Canonical Formulation-2 cut `{source}`. -/
@[expose] def baseCut2 (N : WiretapNetwork V E) : Finset V := {N.source}
theorem isCut1_baseCut1 (N : WiretapNetwork V E) : N.IsCut1 N.baseCut1 :=
  ⟨Finset.mem_insert_self _ _, by simp [baseCut1, Ne.symm N.source_ne_terminal, IsPseudoSource],
    fun v hv ↦ Finset.mem_insert_of_mem ((N.mem_pseudoSources v).mpr hv)⟩
theorem isCut2_baseCut2 (N : WiretapNetwork V E) : N.IsCut2 N.baseCut2 :=
  ⟨Finset.mem_singleton_self _, by simp [baseCut2, Ne.symm N.source_ne_terminal],
    fun v hv ↦ by simp [baseCut2, hv.1]⟩
theorem cuts1_nonempty (N : WiretapNetwork V E) : N.cuts1.Nonempty :=
  ⟨N.baseCut1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, N.isCut1_baseCut1⟩⟩
theorem cuts2_nonempty (N : WiretapNetwork V E) : N.cuts2.Nonempty :=
  ⟨N.baseCut2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, N.isCut2_baseCut2⟩⟩
theorem stCuts_nonempty (N : WiretapNetwork V E) : N.stCuts.Nonempty :=
  ⟨N.baseCut2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, N.isCut2_baseCut2.1,
    N.isCut2_baseCut2.2.1⟩⟩
/-- **First kind of minimum cut** ($\mathrm{mincut}_1$). -/
@[expose] def mincut1 (N : WiretapNetwork V E) : ℕ :=
  N.cuts1.inf' N.cuts1_nonempty fun U ↦ (N.cutEdges U).card
/-- **Standard directed $s$-$t$ minimum cut** without pseudo-source restriction. -/
@[expose] def mincutDirectedST (N : WiretapNetwork V E) : ℕ :=
  N.stCuts.inf' N.stCuts_nonempty fun U ↦ (N.cutEdges U).card
theorem mincutDirectedST_def (N : WiretapNetwork V E) :
    N.mincutDirectedST = N.stCuts.inf' N.stCuts_nonempty fun U ↦ (N.cutEdges U).card := rfl
/-- **Second kind of minimum cut** ($\mathrm{mincut}_2$). -/
@[expose] def mincut2 (N : WiretapNetwork V E) : ℕ :=
  N.cuts2.inf' N.cuts2_nonempty fun U ↦ (N.cutEdges U).card
/-- **Bidirectional minimum cut** ($\mathrm{mincut}_{\mathrm{cross}}$). -/
@[expose] def mincutCross (N : WiretapNetwork V E) : ℕ :=
  N.stCuts.inf' N.stCuts_nonempty fun U ↦ (N.crossCutEdges U).card
theorem mincut1_le_card_cutEdges (N : WiretapNetwork V E) {U : Finset V} (hU : N.IsCut1 U) :
    N.mincut1 ≤ (N.cutEdges U).card :=
      Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU⟩)
theorem mincutDirectedST_le_card_cutEdges (N : WiretapNetwork V E) {U : Finset V}
    (hU : N.IsSTCut U) : N.mincutDirectedST ≤ (N.cutEdges U).card :=
  Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU⟩)
theorem mincut2_le_card_cutEdges (N : WiretapNetwork V E) {U : Finset V} (hU : N.IsCut2 U) :
    N.mincut2 ≤ (N.cutEdges U).card :=
      Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU⟩)
theorem mincutCross_le_card_crossCutEdges (N : WiretapNetwork V E) {U : Finset V}
    (hU : N.IsSTCut U) : N.mincutCross ≤ (N.crossCutEdges U).card :=
  Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU⟩)
private lemma isCut2_sdiff_pseudoSources (N : WiretapNetwork V E) {U : Finset V}
    (hU : N.IsSTCut U) : N.IsCut2 (U \ N.pseudoSources) :=
  ⟨Finset.mem_sdiff.mpr ⟨hU.1, N.source_notMem_pseudoSources⟩,
    fun ht ↦ hU.2 (Finset.mem_sdiff.mp ht).1,
    fun v hv hm ↦ (Finset.mem_sdiff.mp hm).2 ((N.mem_pseudoSources v).mpr hv)⟩
theorem mincut2_eq_inf_nonPseudoCutEdges (N : WiretapNetwork V E) :
    N.mincut2 = N.stCuts.inf' N.stCuts_nonempty fun U ↦ (N.nonPseudoCutEdges U).card := by
  refine le_antisymm (Finset.le_inf' _ _ fun U hU ↦ ?_) (Finset.le_inf' _ _ fun U hU ↦ ?_)
  · rw [N.nonPseudoCutEdges_eq_cutEdges_sdiff]
    exact N.mincut2_le_card_cutEdges (N.isCut2_sdiff_pseudoSources (Finset.mem_filter.mp hU).2)
  · have hc2 := (Finset.mem_filter.mp hU).2; rw [← N.nonPseudoCutEdges_eq_cutEdges_of_isCut2 hc2]
    exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2.1, hc2.2.1⟩)
theorem mincut2_eq_cuts1_inf_nonPseudoCutEdges (N : WiretapNetwork V E) :
    N.mincut2 = N.cuts1.inf' N.cuts1_nonempty fun U ↦ (N.nonPseudoCutEdges U).card := by
  refine le_antisymm (Finset.le_inf' _ _ fun U hU ↦ ?_) (Finset.le_inf' _ _ fun U hU ↦ ?_)
  · have hc1 := (Finset.mem_filter.mp hU).2; rw [N.nonPseudoCutEdges_eq_cutEdges_sdiff]
    exact N.mincut2_le_card_cutEdges (N.isCut2_sdiff_pseudoSources ⟨hc1.1, hc1.2.1⟩)
  · have hc2 := (Finset.mem_filter.mp hU).2
    have hEq : N.nonPseudoCutEdges (U ∪ N.pseudoSources) = N.cutEdges U := by
      rw [N.nonPseudoCutEdges_eq_cutEdges_sdiff, Finset.union_sdiff_cancel_right]
      exact Finset.disjoint_left.mpr fun v hvU hvp ↦ hc2.2.2 v ((N.mem_pseudoSources v).mp hvp) hvU
    have hc1 : N.IsCut1 (U ∪ N.pseudoSources) := ⟨Finset.mem_union_left _ hc2.1,
      by rw [Finset.mem_union, not_or]; exact ⟨hc2.2.1, N.terminal_notMem_pseudoSources⟩,
      fun v hv ↦ Finset.mem_union_right _ ((N.mem_pseudoSources v).mpr hv)⟩
    rw [← hEq]; exact Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1⟩)
theorem mincut2_le_mincutDirectedST (N : WiretapNetwork V E) :
    N.mincut2 ≤ N.mincutDirectedST := by
  rw [N.mincut2_eq_inf_nonPseudoCutEdges, N.mincutDirectedST_def]
  exact Finset.le_inf' _ _ fun U hU ↦
    (Finset.inf'_le _ hU).trans (Finset.card_le_card (Finset.filter_subset _ _))
theorem mincutDirectedST_le_mincut1 (N : WiretapNetwork V E) :
    N.mincutDirectedST ≤ N.mincut1 := by
  rw [N.mincutDirectedST_def]
  exact Finset.le_inf' _ _ fun U hU ↦
    have hc1 := (Finset.mem_filter.mp hU).2
    Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1.1, hc1.2.1⟩)
theorem mincut2_le_mincut1 (N : WiretapNetwork V E) : N.mincut2 ≤ N.mincut1 :=
  N.mincut2_le_mincutDirectedST.trans N.mincutDirectedST_le_mincut1
theorem mincut2_le_mincutCross (N : WiretapNetwork V E) : N.mincut2 ≤ N.mincutCross := by
  rw [N.mincut2_eq_inf_nonPseudoCutEdges]
  refine Finset.le_inf' _ _ fun U hU ↦
    (Finset.inf'_le _ hU).trans (Finset.card_le_card fun e he ↦ ?_)
  simp only [mem_nonPseudoCutEdges, mem_crossCutEdges] at he ⊢; simp [he.1, he.2.1]
theorem cuts2_eq_cuts1_of_pseudoSources_empty (N : WiretapNetwork V E) (h : N.pseudoSources = ∅) :
    N.cuts2 = N.cuts1 := by
  ext U; have hno : ∀ v : V, ¬ N.IsPseudoSource v := fun v hv ↦ by
    have : v ∈ N.pseudoSources := (N.mem_pseudoSources v).mpr hv; simp [h] at this
  simp [cuts1, cuts2, IsCut1, IsCut2, hno]
theorem stCuts_eq_cuts1_of_pseudoSources_empty (N : WiretapNetwork V E) (h : N.pseudoSources = ∅) :
    N.stCuts = N.cuts1 := by
  ext U; have hno : ∀ v : V, ¬ N.IsPseudoSource v := fun v hv ↦ by
    have : v ∈ N.pseudoSources := (N.mem_pseudoSources v).mpr hv; simp [h] at this
  simp [stCuts, cuts1, IsSTCut, IsCut1, hno]
theorem mincutDirectedST_eq_mincut1_of_pseudoSources_empty (N : WiretapNetwork V E)
    (h : N.pseudoSources = ∅) : N.mincutDirectedST = N.mincut1 := by
  dsimp [mincutDirectedST, mincut1]; congr 1; exact N.stCuts_eq_cuts1_of_pseudoSources_empty h
theorem mincut2_eq_mincut1_of_pseudoSources_empty (N : WiretapNetwork V E)
    (h : N.pseudoSources = ∅) : N.mincut2 = N.mincut1 := by
  dsimp [mincut1, mincut2]; congr 1; exact N.cuts2_eq_cuts1_of_pseudoSources_empty h

end WiretapNetwork

/-! ## Section 2: Operational $r$-Wiretap Network Codes and Capacities -/

/-- An $n$-shot operational $r$-wiretap network code on `N` over edge symbol alphabet `A`. -/
structure WiretapCode {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (N : WiretapNetwork V E) (A : Type) (n : ℕ) where
  /-- Finite message alphabet. -/
  Msg : Type
  /-- Finiteness instance on the message alphabet. -/
  fintypeMsg : Fintype Msg
  nonemptyMsg : Nonempty Msg
  /-- Local randomness alphabet at each vertex. -/
  Rand : V → Type
  /-- Finiteness instance on each vertex's local randomness alphabet. -/
  fintypeRand : ∀ v, Fintype (Rand v)
  nonemptyRand : ∀ v, Nonempty (Rand v)
  /-- Probability mass function of the secret message. -/
  msgPMF : PMF Msg
  /-- Independent local randomness probability mass function at each vertex. -/
  randPMF : ∀ v : V, PMF (Rand v)
  /-- Local encoding function on edge `e` given source message (at source), local randomness,
  and incoming edge signals. -/
  encEdge (e : E) : (if N.src e = N.source then Msg else Unit) → Rand (N.src e) →
    ({e' : E // N.dst e' = N.src e} → Fin n → A) → (Fin n → A)
  /-- Terminal decoding function recovering the message from incoming terminal edge signals. -/
  dec : ({e' : E // N.dst e' = N.terminal} → Fin n → A) → Msg

namespace WiretapCode
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {N : WiretapNetwork V E} {A : Type} {n : ℕ}

/-- Joint sample space `(m, r)` combining message `m` and local randomness `r`. -/
abbrev SampleSpace (C : WiretapCode N A n) := C.Msg × (∀ v, C.Rand v)
private lemma sum_prod_randPMF_eq_one (C : WiretapCode N A n) :
    let _ := C.fintypeRand; ∑ r : (∀ v : V, C.Rand v), ∏ v : V, C.randPMF v (r v) = 1 := by
  dsimp only; let _ := C.fintypeRand; rw [← Fintype.prod_sum fun v x ↦ C.randPMF v x]
  exact Finset.prod_eq_one fun v _ ↦ (tsum_fintype (C.randPMF v)).symm.trans (C.randPMF v).tsum_coe
/-- Independent product PMF on `C.SampleSpace`. -/
@[expose] def jointPMF (C : WiretapCode N A n) : PMF C.SampleSpace :=
  let _ := C.fintypeMsg; let _ := C.fintypeRand
  PMF.ofFintype (fun ω : C.SampleSpace ↦ C.msgPMF ω.1 * ∏ v : V, C.randPMF v (ω.2 v)) <| by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, C.sum_prod_randPMF_eq_one, mul_one]
    exact (tsum_fintype C.msgPMF).symm.trans C.msgPMF.tsum_coe
@[simp] theorem jointPMF_apply (C : WiretapCode N A n) (ω : C.SampleSpace) :
    C.jointPMF ω = C.msgPMF ω.1 * ∏ v : V, C.randPMF v (ω.2 v) := by
  let _ := C.fintypeMsg; let _ := C.fintypeRand; rfl
theorem jointPMF_ne_zero_iff (C : WiretapCode N A n) (ω : C.SampleSpace) :
    C.jointPMF ω ≠ 0 ↔ C.msgPMF ω.1 ≠ 0 ∧ ∀ v : V, C.randPMF v (ω.2 v) ≠ 0 := by
  rw [jointPMF_apply, mul_ne_zero_iff, and_congr_right_iff]
  exact fun _ ↦ by rw [Finset.prod_ne_zero_iff]; simp
/-- Discrete probability measure on `C.SampleSpace` associated with `C.jointPMF`. -/
@[expose] def measure (C : WiretapCode N A n) : @Measure C.SampleSpace ⊤ :=
  let _ : MeasurableSpace C.SampleSpace := ⊤; C.jointPMF.toMeasure
theorem measure_def (C : WiretapCode N A n) :
    C.measure = let _ : MeasurableSpace C.SampleSpace := ⊤; C.jointPMF.toMeasure := rfl
theorem isProbabilityMeasure_measure (C : WiretapCode N A n) :
    @IsProbabilityMeasure C.SampleSpace ⊤ C.measure :=
  let _ : MeasurableSpace C.SampleSpace := ⊤; PMF.toMeasure.isProbabilityMeasure C.jointPMF
/-- Deterministic edge signal computed recursively in topological order of `N.src e`. -/
@[expose] def edgeSignal (C : WiretapCode N A n) (m : C.Msg) (r : ∀ v, C.Rand v) :
    E → (Fin n → A) :=
  WellFounded.fix (InvImage.wf (fun e : E ↦ N.topo (N.src e)) Nat.lt_wfRel.wf) fun e ih ↦
    C.encEdge e (if h : N.src e = N.source then
        cast (ite_eq_left_of_eq_true C.Msg Unit (eq_true h)).symm m
      else cast (ite_eq_right_of_eq_false C.Msg Unit (eq_false h)).symm ())
      (r (N.src e)) fun e' ↦ ih e'.1 (Nat.lt_of_lt_of_eq (N.acyclic e'.1) (congrArg N.topo e'.2))
theorem edgeSignal_apply (C : WiretapCode N A n) (m : C.Msg) (r : ∀ v, C.Rand v) (e : E) :
    C.edgeSignal m r e = C.encEdge e (if h : N.src e = N.source then
        cast (ite_eq_left_of_eq_true C.Msg Unit (eq_true h)).symm m
      else cast (ite_eq_right_of_eq_false C.Msg Unit (eq_false h)).symm ())
      (r (N.src e)) (fun e' ↦ C.edgeSignal m r e'.1) := by rw [edgeSignal, WellFounded.fix_eq]
theorem edgeSignal_apply_of_source (C : WiretapCode N A n) (m : C.Msg) (r : ∀ v, C.Rand v)
    {e : E} (hs : N.src e = N.source) : C.edgeSignal m r e = C.encEdge e
      (cast (ite_eq_left_of_eq_true C.Msg Unit (eq_true hs)).symm m)
      (r (N.src e)) (fun e' ↦ C.edgeSignal m r e'.1) := by
  rw [C.edgeSignal_apply, dite_eq_left_of_eq_true (eq_true hs)]
theorem edgeSignal_apply_of_ne_source (C : WiretapCode N A n) (m : C.Msg) (r : ∀ v, C.Rand v)
    {e : E} (hns : N.src e ≠ N.source) : C.edgeSignal m r e = C.encEdge e
      (cast (ite_eq_right_of_eq_false C.Msg Unit (eq_false hns)).symm ())
      (r (N.src e)) (fun e' ↦ C.edgeSignal m r e'.1) := by
  rw [C.edgeSignal_apply, dite_eq_right_of_eq_false (eq_false hns)]
/-- Source message random variable on `C.SampleSpace`. -/
@[expose] def msgRV (C : WiretapCode N A n) (ω : C.SampleSpace) : C.Msg := ω.1
@[simp] theorem msgRV_apply (C : WiretapCode N A n) (ω : C.SampleSpace) : C.msgRV ω = ω.1 := rfl
/-- Joint observation random variable on an edge subset `S : Finset E`. -/
@[expose] def subsetObsRV (C : WiretapCode N A n) (S : Finset E) (ω : C.SampleSpace) :
    ↥S → Fin n → A := fun e ↦ C.edgeSignal ω.1 ω.2 e.1
@[simp] theorem subsetObsRV_apply (C : WiretapCode N A n) (S : Finset E) (ω : C.SampleSpace)
    (e : ↥S) : C.subsetObsRV S ω e = C.edgeSignal ω.1 ω.2 e.1 := rfl
/-- Observation tuple arriving at `N.terminal`. -/
@[expose] def terminalObsRV (C : WiretapCode N A n) (ω : C.SampleSpace) :
    {e : E // N.dst e = N.terminal} → Fin n → A := fun e ↦ C.edgeSignal ω.1 ω.2 e.1
@[simp] theorem terminalObsRV_apply (C : WiretapCode N A n) (ω : C.SampleSpace)
    (e : {e : E // N.dst e = N.terminal}) : C.terminalObsRV ω e = C.edgeSignal ω.1 ω.2 e.1 := rfl
/-- Correctness on the support of `C.jointPMF`. -/
@[expose] def IsCorrect (C : WiretapCode N A n) : Prop :=
  ∀ ω : C.SampleSpace, C.jointPMF ω ≠ 0 → C.dec (C.terminalObsRV ω) = ω.1
theorem isCorrect_def (C : WiretapCode N A n) : C.IsCorrect ↔
    ∀ ω : C.SampleSpace, C.jointPMF ω ≠ 0 → C.dec (C.terminalObsRV ω) = ω.1 := Iff.rfl
/-- Formulation 2 constraint: no intermediate node has non-trivial randomness. -/
@[expose] def NoIntermediateRand (C : WiretapCode N A n) : Prop :=
  ∀ v : V, v ≠ N.source → v ≠ N.terminal → Subsingleton (C.Rand v)
theorem noIntermediateRand_def (C : WiretapCode N A n) : C.NoIntermediateRand ↔
    ∀ v : V, v ≠ N.source → v ≠ N.terminal → Subsingleton (C.Rand v) := Iff.rfl
/-- Perfect $r$-wiretap secrecy: $H(M \mid Y_S) = H(M)$ for all $|S| \le r$. -/
@[expose] def IsPerfectlySecret (C : WiretapCode N A n) [Fintype A] (r : ℕ) : Prop :=
  let _ : MeasurableSpace C.SampleSpace := ⊤; let _ : MeasurableSpace C.Msg := ⊤
  let _ : MeasurableSpace A := ⊤; let _ := C.fintypeMsg
  ∀ S : Finset E, S.card ≤ r → InformationTheory.condEntropyRVReal C.msgRV (C.subsetObsRV S)
    C.measure = InformationTheory.shannonEntropyRVReal C.msgRV C.measure
theorem isPerfectlySecret_def (C : WiretapCode N A n) [Fintype A] (r : ℕ) :
    C.IsPerfectlySecret r ↔
      let _ : MeasurableSpace C.SampleSpace := ⊤; let _ : MeasurableSpace C.Msg := ⊤
      let _ : MeasurableSpace A := ⊤; let _ := C.fintypeMsg
      ∀ S : Finset E, S.card ≤ r → InformationTheory.condEntropyRVReal C.msgRV (C.subsetObsRV S)
        C.measure = InformationTheory.shannonEntropyRVReal C.msgRV C.measure := Iff.rfl
/-- Normalized operational transmission rate $H(M) / (n \log |A|)$. -/
@[expose] def rate (C : WiretapCode N A n) [Fintype A] : ℝ :=
  let _ : MeasurableSpace C.SampleSpace := ⊤; let _ : MeasurableSpace C.Msg := ⊤
  let _ := C.fintypeMsg
  InformationTheory.shannonEntropyRVReal C.msgRV C.measure / ((n : ℝ) * Real.log (Fintype.card A))
theorem rate_def (C : WiretapCode N A n) [Fintype A] : C.rate =
    let _ : MeasurableSpace C.SampleSpace := ⊤; let _ : MeasurableSpace C.Msg := ⊤
    let _ := C.fintypeMsg
    InformationTheory.shannonEntropyRVReal C.msgRV C.measure /
      ((n : ℝ) * Real.log (Fintype.card A)) := rfl
theorem jointPMF_eq_uniformFintype (C : WiretapCode N A n)
    (hm : let _ := C.fintypeMsg; let _ := C.nonemptyMsg; C.msgPMF = PMF.uniformFintype C.Msg)
    (hr : ∀ v : V, let _ := C.fintypeRand v; let _ := C.nonemptyRand v
      C.randPMF v = PMF.uniformFintype (C.Rand v)) :
    let _ := C.fintypeMsg; let _ := C.fintypeRand
    let _ := C.nonemptyMsg; let _ := C.nonemptyRand
    C.jointPMF = PMF.uniformFintype C.SampleSpace := by
  let _ := C.fintypeMsg; let _ := C.fintypeRand; let _ := C.nonemptyMsg; let _ := C.nonemptyRand
  dsimp only; ext ω; rw [C.jointPMF_apply, hm, PMF.uniformFintype_apply, PMF.uniformFintype_apply]
  simp_rw [hr, PMF.uniformFintype_apply]
  rw [Fintype.card_prod, Fintype.card_pi, Nat.cast_mul, Nat.cast_prod,
    ENNReal.mul_inv (Or.inr (ENNReal.prod_ne_top fun _ _ ↦ ENNReal.natCast_ne_top _))
      (Or.inl (ENNReal.natCast_ne_top _)),
    ENNReal.prod_inv_distrib fun _ _ _ _ _ ↦ Or.inr (ENNReal.natCast_ne_top _)]
private lemma map_measure_singleton (C : WiretapCode N A n) {β : Type*} [DecidableEq β]
    [MeasurableSpace β] [MeasurableSingletonClass β] (f : C.SampleSpace → β) (y : β) :
    let _ : MeasurableSpace C.SampleSpace := ⊤; let _ := C.fintypeMsg; let _ := C.fintypeRand
    (C.measure.map f) {y} = ∑ m : C.Msg, C.msgPMF m *
      ∑ rv : ∀ v, C.Rand v, if f (m, rv) = y then ∏ v, C.randPMF v (rv v) else 0 := by
  dsimp only
  let _ : MeasurableSpace C.SampleSpace := ⊤
  let _ := C.fintypeMsg; let _ := C.fintypeRand
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton y), C.measure_def]
  change (PMF.toMeasure C.jointPMF) (f ⁻¹' {y}) = _
  rw [PMF.toMeasure_apply_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun rv _ ↦ ?_
  by_cases h : f (m, rv) = y
  · have hmem : (m, rv) ∈ f ⁻¹' {y} := h
    rw [Set.indicator_of_mem hmem, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn), C.jointPMF_apply]
  · have hnmem : (m, rv) ∉ f ⁻¹' {y} := h
    rw [Set.indicator_of_notMem hnmem, ite_eq_right_iff.mpr (fun hp ↦ absurd hp h), mul_zero]
theorem map_msgRV_eq_toMeasure (C : WiretapCode N A n) :
    let _ : MeasurableSpace C.SampleSpace := ⊤; let _ : MeasurableSpace C.Msg := ⊤
    C.measure.map C.msgRV = C.msgPMF.toMeasure := by
  dsimp only
  let _ : MeasurableSpace C.SampleSpace := ⊤
  let _ : MeasurableSpace C.Msg := ⊤; let _ := C.fintypeMsg; let _ := C.fintypeRand
  let _ := Classical.decEq C.Msg
  rw [Measure.ext_iff_singleton]; intro m
  rw [C.map_measure_singleton C.msgRV m,
    C.msgPMF.toMeasure_apply_singleton m (measurableSet_singleton m)]
  have hsum : (∑ m' : C.Msg, C.msgPMF m' *
      ∑ r : ∀ v, C.Rand v, if C.msgRV (m', r) = m then ∏ v, C.randPMF v (r v) else 0) =
      ∑ m' : C.Msg, if m' = m then C.msgPMF m else 0 := by
    refine Finset.sum_congr rfl fun m' _ ↦ ?_
    change C.msgPMF m' * (∑ r : ∀ v, C.Rand v, if m' = m then ∏ v, C.randPMF v (r v) else 0) = _
    by_cases h : m' = m
    · have hs : (∑ r : ∀ v, C.Rand v, if m' = m then ∏ v, C.randPMF v (r v) else 0) = 1 :=
        (Finset.sum_congr rfl fun r _ ↦ ite_eq_left_iff.mpr fun hn ↦ absurd h hn).trans
          C.sum_prod_randPMF_eq_one
      rw [hs, ite_eq_left_iff.mpr (fun hn ↦ absurd h hn), h, mul_one]
    · have hs : (∑ r : ∀ v, C.Rand v, if m' = m then ∏ v, C.randPMF v (r v) else 0) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ ite_eq_right_iff.mpr fun hp ↦ absurd hp h
      rw [hs, ite_eq_right_iff.mpr (fun hp ↦ absurd hp h), mul_zero]
  rw [hsum, Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun hn ↦ absurd (Finset.mem_univ m) hn)]
theorem rate_eq_of_uniform (C : WiretapCode N A n) [Fintype A]
    (hm : let _ := C.fintypeMsg; let _ := C.nonemptyMsg; C.msgPMF = PMF.uniformFintype C.Msg) :
    let _ := C.fintypeMsg; C.rate =
      Real.log (Fintype.card C.Msg : ℝ) / ((n : ℝ) * Real.log (Fintype.card A : ℝ)) := by
  dsimp only; let _ := C.fintypeMsg; let _ := C.nonemptyMsg
  let _ : MeasurableSpace C.SampleSpace := ⊤; let _ : MeasurableSpace C.Msg := ⊤
  rw [C.rate_def]; dsimp only
  rw [InformationTheory.shannonEntropyRVReal_def, C.map_msgRV_eq_toMeasure,
    InformationTheory.shannonEntropyReal_toMeasure,
    (InformationTheory.pmfShannonEntropyReal_eq_log_card_iff C.msgPMF).mpr hm]
theorem isPerfectlySecret_of_map_eq_prod (C : WiretapCode N A n) [Fintype A] {r : ℕ}
    (hprod : ∀ S : Finset E, S.card ≤ r →
      let _ : MeasurableSpace C.SampleSpace := ⊤; let _ : MeasurableSpace C.Msg := ⊤
      let _ : MeasurableSpace A := ⊤
      (C.measure.map fun ω ↦ (C.msgRV ω, C.subsetObsRV S ω)) =
        (C.measure.map C.msgRV).prod (C.measure.map (C.subsetObsRV S))) :
    C.IsPerfectlySecret r := by
  let _ : MeasurableSpace C.SampleSpace := ⊤; let _ : MeasurableSpace C.Msg := ⊤
  let _ : MeasurableSpace A := ⊤; let _ := C.fintypeMsg; let _ := C.fintypeRand
  have _ : IsProbabilityMeasure C.measure := C.isProbabilityMeasure_measure
  intro S hS
  have _ : IsProbabilityMeasure (C.measure.map C.msgRV) :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (C.measure.map (C.subsetObsRV S)) :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  rw [InformationTheory.condEntropyRVReal_def, hprod S hS, InformationTheory.condEntropyReal_prod,
    InformationTheory.shannonEntropyRVReal_def]
private lemma map_msgRV_pair_eq_prod (C : WiretapCode N A n) {β : Type*} [Countable β]
    [DecidableEq β] [MeasurableSpace β] [MeasurableSingletonClass β] (Z : C.SampleSpace → β)
    (q : β → ℝ≥0∞) (hq : let _ := C.fintypeRand; ∀ m y, (∑ rv : ∀ v, C.Rand v,
      if Z (m, rv) = y then ∏ v, C.randPMF v (rv v) else 0) = q y) :
    let _ : MeasurableSpace C.SampleSpace := ⊤; let _ : MeasurableSpace C.Msg := ⊤
    let _ := C.fintypeMsg
    (C.measure.map fun ω ↦ (C.msgRV ω, Z ω)) = (C.measure.map C.msgRV).prod (C.measure.map Z) := by
  dsimp only; let _ : MeasurableSpace C.SampleSpace := ⊤
  let _ : MeasurableSpace C.Msg := ⊤; let _ := C.fintypeMsg; let _ := C.fintypeRand; dsimp at hq
  let _ := Classical.decEq C.Msg
  rw [Measure.ext_iff_singleton]; rintro ⟨m, y⟩
  have hjoint : (C.measure.map fun ω ↦ (C.msgRV ω, Z ω)) {(m, y)} = C.msgPMF m * q y := by
    rw [C.map_measure_singleton (fun ω ↦ (C.msgRV ω, Z ω)) (m, y)]
    have hrow : ∀ m', (∑ rv : ∀ v, C.Rand v, if (C.msgRV (m', rv), Z (m', rv)) = (m, y) then
        ∏ v, C.randPMF v (rv v) else 0) = if m' = m then q y else 0 := by
      intro m'; by_cases hm : m' = m
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hm hn)]
        subst hm
        have hiff : ∀ rv : ∀ v, C.Rand v,
            ((C.msgRV (m', rv), Z (m', rv)) = (m', y)) ↔ (Z (m', rv) = y) :=
          fun rv ↦ by simp
        refine (Finset.sum_congr rfl fun rv _ ↦ ?_).trans (hq m' y)
        by_cases hZ : Z (m', rv) = y
        · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ((hiff rv).mpr hZ) hn),
            ite_eq_left_iff.mpr (fun hn ↦ absurd hZ hn)]
        · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd ((hiff rv).mp hp) hZ),
            ite_eq_right_iff.mpr (fun hp ↦ absurd hp hZ)]
      · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hm)]
        refine Finset.sum_eq_zero fun rv _ ↦ ite_eq_right_iff.mpr fun hp ↦ ?_
        exact False.elim (hm (Prod.mk.inj hp).1)
    have hsum : (∑ m' : C.Msg, C.msgPMF m' *
        ∑ rv : ∀ v, C.Rand v, if (C.msgRV (m', rv), Z (m', rv)) = (m, y) then
          ∏ v, C.randPMF v (rv v) else 0) =
        ∑ m' : C.Msg, if m' = m then C.msgPMF m * q y else 0 := by
      refine Finset.sum_congr rfl fun m' _ ↦ ?_
      rw [hrow m']
      by_cases hm : m' = m
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hm hn),
          ite_eq_left_iff.mpr (fun hn ↦ absurd hm hn), hm]
      · rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hm),
          ite_eq_right_iff.mpr (fun hp ↦ absurd hp hm), mul_zero]
    rw [hsum, Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun hn ↦ absurd (Finset.mem_univ m) hn)]
  have hmarg : (C.measure.map Z) {y} = q y := by
    rw [C.map_measure_singleton Z y]
    simp_rw [hq, ← Finset.sum_mul, (tsum_fintype C.msgPMF).symm.trans C.msgPMF.tsum_coe, one_mul]
  rw [hjoint, ← Set.singleton_prod_singleton, Measure.prod_prod, C.map_msgRV_eq_toMeasure,
    C.msgPMF.toMeasure_apply_singleton m (measurableSet_singleton m), hmarg]
theorem isPerfectlySecret_of_uniform_randEquiv (C : WiretapCode N A n) [Fintype A] {r : ℕ}
    (hrand : ∀ v : V, let _ := C.fintypeRand v; let _ := C.nonemptyRand v
      C.randPMF v = PMF.uniformFintype (C.Rand v))
    (heq : ∀ S : Finset E, S.card ≤ r → ∀ m₁ m₂ : C.Msg,
      ∃ e : (∀ v, C.Rand v) ≃ (∀ v, C.Rand v),
        ∀ rv, C.subsetObsRV S (m₁, rv) = C.subsetObsRV S (m₂, e rv)) :
    C.IsPerfectlySecret r := by
  let _ : MeasurableSpace C.SampleSpace := ⊤; let _ : MeasurableSpace C.Msg := ⊤
  let _ : MeasurableSpace A := ⊤; let _ := C.fintypeMsg; let _ := C.fintypeRand
  let _ := C.nonemptyMsg; let _ := C.nonemptyRand
  classical
  refine C.isPerfectlySecret_of_map_eq_prod fun S hS ↦ ?_
  let cR : ℝ≥0∞ := (Fintype.card (∀ v, C.Rand v) : ℝ≥0∞)⁻¹
  have hrc : ∀ rv : (∀ v, C.Rand v), (∏ v, C.randPMF v (rv v)) = cR := fun rv ↦ by
    simp_rw [hrand, PMF.uniformFintype_apply]
    rw [← ENNReal.prod_inv_distrib fun _ _ _ _ _ ↦ Or.inr (ENNReal.natCast_ne_top _),
      ← Nat.cast_prod, ← Fintype.card_pi]
  let m₀ : C.Msg := Classical.arbitrary C.Msg
  let q : (↥S → Fin n → A) → ℝ≥0∞ :=
    fun y ↦ ∑ rv : ∀ v, C.Rand v, if C.subsetObsRV S (m₀, rv) = y then cR else 0
  have hq : ∀ m y, (∑ rv : ∀ v, C.Rand v,
      if C.subsetObsRV S (m, rv) = y then ∏ v, C.randPMF v (rv v) else 0) = q y := fun m y ↦ by
    obtain ⟨e, he⟩ := heq S hS m m₀; simp_rw [hrc, he]
    exact e.sum_comp fun rv ↦ if C.subsetObsRV S (m₀, rv) = y then cR else 0
  exact C.map_msgRV_pair_eq_prod (C.subsetObsRV S) q hq

end WiretapCode

namespace WiretapNetwork
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Operational achievable rates under Formulation 1 (intermediate randomness allowed). -/
@[expose] def achievableRates1 (N : WiretapNetwork V E) (r : ℕ) : Set ℝ :=
  {R | ∃ (A : Type) (_ : Fintype A) (_ : 2 ≤ Fintype.card A) (n : ℕ) (_ : 0 < n)
    (C : WiretapCode N A n), C.IsCorrect ∧ C.IsPerfectlySecret r ∧ C.rate = R}
/-- Operational achievable rates under Formulation 2 (no intermediate randomness allowed). -/
@[expose] def achievableRates2 (N : WiretapNetwork V E) (r : ℕ) : Set ℝ :=
  {R | ∃ (A : Type) (_ : Fintype A) (_ : 2 ≤ Fintype.card A) (n : ℕ) (_ : 0 < n)
    (C : WiretapCode N A n),
    C.NoIntermediateRand ∧ C.IsCorrect ∧ C.IsPerfectlySecret r ∧ C.rate = R}
/-- **First $r$-wiretap secrecy capacity $C_1$** (intermediate randomness allowed). -/
@[expose] def wiretapCapacity1 (N : WiretapNetwork V E) (r : ℕ) : ℝ := sSup (N.achievableRates1 r)
/-- **Second $r$-wiretap secrecy capacity $C_2$** (no intermediate randomness). -/
@[expose] def wiretapCapacity2 (N : WiretapNetwork V E) (r : ℕ) : ℝ := sSup (N.achievableRates2 r)
theorem achievableRates1_def (N : WiretapNetwork V E) (r : ℕ) : N.achievableRates1 r =
    {R | ∃ (A : Type) (_ : Fintype A) (_ : 2 ≤ Fintype.card A) (n : ℕ) (_ : 0 < n)
      (C : WiretapCode N A n), C.IsCorrect ∧ C.IsPerfectlySecret r ∧ C.rate = R} := rfl
theorem achievableRates2_def (N : WiretapNetwork V E) (r : ℕ) : N.achievableRates2 r =
    {R | ∃ (A : Type) (_ : Fintype A) (_ : 2 ≤ Fintype.card A) (n : ℕ) (_ : 0 < n)
      (C : WiretapCode N A n),
      C.NoIntermediateRand ∧ C.IsCorrect ∧ C.IsPerfectlySecret r ∧ C.rate = R} := rfl
theorem wiretapCapacity1_def (N : WiretapNetwork V E) (r : ℕ) :
    N.wiretapCapacity1 r = sSup (N.achievableRates1 r) := rfl
theorem wiretapCapacity2_def (N : WiretapNetwork V E) (r : ℕ) :
    N.wiretapCapacity2 r = sSup (N.achievableRates2 r) := rfl
theorem achievableRates2_subset_achievableRates1 (N : WiretapNetwork V E) (r : ℕ) :
    N.achievableRates2 r ⊆ N.achievableRates1 r := by
  rintro R ⟨A, hA, hcard, n, hn, C, _, hcorr, hsec, rfl⟩
  exact ⟨A, hA, hcard, n, hn, C, hcorr, hsec, rfl⟩

end WiretapNetwork

/-! ## Section 3: Operational Converses for Formulations 1 and 2 -/

private lemma condEntropyRVReal_eq_zero_of_eq_on_support
    {Ω X Y : Type*} [Finite Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (p : PMF Ω) (U : Ω → X) (V : Ω → Y)
    (hdet : ∀ ω₁ ω₂ : Ω, p ω₁ ≠ 0 → p ω₂ ≠ 0 → V ω₁ = V ω₂ → U ω₁ = U ω₂) :
    InformationTheory.condEntropyRVReal U V p.toMeasure = 0 := by
  let _ := Fintype.ofFinite Ω
  classical
  have _ : IsProbabilityMeasure p.toMeasure := PMF.toMeasure.isProbabilityMeasure p
  rw [InformationTheory.condEntropyRVReal_eq_zero_iff
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
  intro y hy
  have hne : ∃ ω₀ : Ω, p ω₀ ≠ 0 ∧ V ω₀ = y := by
    by_contra hno; apply hy
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton y),
      PMF.toMeasure_apply_fintype]
    refine Finset.sum_eq_zero fun ω _ ↦ ?_
    simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff]
    split_ifs with hV; exacts [by_contra fun h ↦ hno ⟨ω, h, hV⟩, rfl]
  obtain ⟨ω₀, hp₀, hV₀⟩ := hne; refine ⟨U ω₀, ?_⟩
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton (U ω₀, y)),
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton y),
    PMF.toMeasure_apply_fintype, PMF.toMeasure_apply_fintype]
  simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hV : V ω = y
  · by_cases hp : p ω = 0
    · simp [hV, hp]
    · simp [hV, hdet ω ω₀ hp hp₀ (hV.trans hV₀.symm)]
  · simp [hV]

private lemma condEntropyRVReal_subset_compl_le
    {Ω E A : Type*} [MeasurableSpace Ω] [DecidableEq E] [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {n r : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : E → Ω → (Fin n → A)} (hY : ∀ e, AEMeasurable (Y e) P)
    {K S : Finset E} (hSK : S ⊆ K) (hScard : S.card = min r K.card) :
    InformationTheory.condEntropyRVReal (fun ω (e : ↥K) ↦ Y e.1 ω)
      (fun ω (e : ↥S) ↦ Y e.1 ω) P ≤
      (n : ℝ) * ((K.card - r : ℕ) : ℝ) * Real.log (Fintype.card A : ℝ) := by
  let S' : Finset ↥K := S.subtype (· ∈ K)
  have hS'card : S'.card = min r K.card := by
    rw [Finset.card_subtype, Finset.filter_mem_eq_inter, Finset.inter_eq_left.mpr hSK, hScard]
  let ePi : (↥S → Fin n → A) ≃ᵐ (↥S' → Fin n → A) :=
    { toEquiv :=
        { toFun := fun g e ↦ g ⟨e.1.1, Finset.mem_subtype.mp e.2⟩
          invFun := fun g e ↦ g ⟨⟨e.1, hSK e.2⟩, Finset.mem_subtype.mpr e.2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      measurable_toFun := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
      measurable_invFun := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _ }
  have hb := condEntropyRVReal_compl_le_mul_log_general (Y := fun e : ↥K ↦ Y e.1) (P := P)
    (fun e ↦ hY e.1) S' hS'card
  have hobsK : AEMeasurable (fun ω (e : ↥K) ↦ Y e.1 ω) P := AEMeasurable.of_eval fun e ↦ hY e.1
  have hobsS : AEMeasurable (fun ω (e : ↥S) ↦ Y e.1 ω) P := AEMeasurable.of_eval fun e ↦ hY e.1
  have hcomp : (fun ω (e : ↥S') ↦ Y e.1.1 ω) = ePi ∘ fun ω (e : ↥S) ↦ Y e.1 ω := rfl
  rwa [hcomp, InformationTheory.condEntropyRVReal_comp_equiv_right ePi hobsK hobsS,
    Fintype.card_coe, show K.card - min r K.card = K.card - r by omega] at hb

private lemma shannonEntropyRVReal_le_condEntropy_of_cond_eq_zero
    {Ω Msg αK αS : Type*} [MeasurableSpace Ω] [Fintype Msg] [MeasurableSpace Msg]
    [MeasurableSingletonClass Msg] [Fintype αK] [MeasurableSpace αK] [MeasurableSingletonClass αK]
    [Fintype αS] [MeasurableSpace αS] [MeasurableSingletonClass αS]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : Ω → Msg} (hM : AEMeasurable M P)
    {YK : Ω → αK} (hYK : AEMeasurable YK P) {g : αK → αS} (hg : Measurable g)
    (hdec : InformationTheory.condEntropyRVReal M YK P = 0)
    (hsec : InformationTheory.condEntropyRVReal M (g ∘ YK) P =
      InformationTheory.shannonEntropyRVReal M P) :
    InformationTheory.shannonEntropyRVReal M P ≤
      InformationTheory.condEntropyRVReal YK (g ∘ YK) P := by
  have hYS : AEMeasurable (g ∘ YK) P := hg.comp_aemeasurable hYK
  have hcomp := InformationTheory.shannonEntropyRVReal_comp_le (hM.prodMk hYK)
    (Measurable.prodMk measurable_fst (hg.comp measurable_snd))
  have hdetS : InformationTheory.condEntropyRVReal (g ∘ YK) YK P = 0 :=
    InformationTheory.condEntropyRVReal_comp_self hg hYK
  have h1 := InformationTheory.shannonEntropyRVReal_prod_eq_right hM hYS
  have h2 := InformationTheory.shannonEntropyRVReal_prod_eq_right hM hYK
  have h3 := InformationTheory.shannonEntropyRVReal_prod_eq_right hYK hYS
  have h4 := InformationTheory.shannonEntropyRVReal_prod_eq_left hYK hYS
  change InformationTheory.shannonEntropyRVReal (fun ω ↦ (M ω, (g ∘ YK) ω)) P ≤ _ at hcomp
  linarith

private lemma condEntropyRVReal_msg_le_of_subset_zero
    {Ω Msg E A : Type*} [MeasurableSpace Ω] [Fintype Msg] [MeasurableSpace Msg]
    [MeasurableSingletonClass Msg] [DecidableEq E] [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {n r : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Ω → Msg} (hM : AEMeasurable M P) {Y : E → Ω → (Fin n → A)}
    (hY : ∀ e, AEMeasurable (Y e) P) (K : Finset E)
    (hdec : InformationTheory.condEntropyRVReal M (fun ω (e : ↥K) ↦ Y e.1 ω) P = 0)
    (hsec : ∀ S : Finset E, S.card ≤ r → InformationTheory.condEntropyRVReal M
      (fun ω (e : ↥S) ↦ Y e.1 ω) P = InformationTheory.shannonEntropyRVReal M P) :
    InformationTheory.shannonEntropyRVReal M P ≤
      ((K.card - r : ℕ) : ℝ) * ((n : ℝ) * Real.log (Fintype.card A : ℝ)) := by
  obtain ⟨S, hSK, hScard⟩ := Finset.exists_subset_card_eq (Nat.min_le_right r K.card)
  have hbound := condEntropyRVReal_subset_compl_le hY hSK hScard
  have hg : Measurable (fun (p : ↥K → Fin n → A) (e : ↥S) ↦ p ⟨e.1, hSK e.2⟩) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have hle := shannonEntropyRVReal_le_condEntropy_of_cond_eq_zero hM
    (AEMeasurable.of_eval fun e : ↥K ↦ hY e.1) hg hdec
    (hsec S (hScard.trans_le (Nat.min_le_left r K.card)))
  exact hle.trans (hbound.trans_eq (by rw [mul_left_comm, mul_assoc]))

section OperationalConverses
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {N : WiretapNetwork V E} {A : Type} {n : ℕ}

private lemma rate_le_card_sub_of_condEntropy_eq_zero [Fintype A] (C : WiretapCode N A n)
    {r : ℕ} (K : Finset E)
    (hdec : let _ : MeasurableSpace C.SampleSpace := ⊤; let _ : MeasurableSpace C.Msg := ⊤
      let _ : MeasurableSpace A := ⊤; let _ := C.fintypeMsg
      InformationTheory.condEntropyRVReal C.msgRV (C.subsetObsRV K) C.measure = 0)
    (hsec : C.IsPerfectlySecret r) (hA : 2 ≤ Fintype.card A) (hn : 0 < n) :
    C.rate ≤ ((K.card - r : ℕ) : ℝ) := by
  let _ : MeasurableSpace C.SampleSpace := ⊤; let _ : MeasurableSpace C.Msg := ⊤
  let _ : MeasurableSpace A := ⊤; let _ := C.fintypeMsg
  have _ : IsProbabilityMeasure C.measure := C.isProbabilityMeasure_measure
  have hH := condEntropyRVReal_msg_le_of_subset_zero (M := C.msgRV)
    (Y := fun e ω ↦ C.edgeSignal ω.1 ω.2 e) Measurable.of_discrete.aemeasurable
    (fun _ ↦ Measurable.of_discrete.aemeasurable) K hdec fun S hS ↦ hsec S hS
  have hden_pos : 0 < (n : ℝ) * Real.log (Fintype.card A : ℝ) := mul_pos (Nat.cast_pos.mpr hn)
    (Real.log_pos (by exact_mod_cast (by omega : 1 < Fintype.card A)))
  rw [WiretapCode.rate_def, div_le_iff₀ hden_pos]; exact hH

/-- Under Formulation 2 (`C.NoIntermediateRand`), edges outside `U` depend only on `cutEdges U`. -/
theorem WiretapCode.exists_fun_edgeSignal_of_isCut2 (C : WiretapCode N A n)
    (hNo : C.NoIntermediateRand) {U : Finset V} (hU : N.IsCut2 U) {e : E} (he : N.src e ∉ U) :
    ∃ f : (↥(N.cutEdges U) → Fin n → A) → (Fin n → A),
      ∀ m r, C.edgeSignal m r e = f (fun e' ↦ C.edgeSignal m r e'.1) := by
  classical
  induction htopo : N.topo (N.src e) using Nat.strong_induction_on generalizing e with
  | _ k ih =>
    have hns : N.src e ≠ N.source := fun h ↦ he (h ▸ hU.1)
    have _ : Subsingleton (C.Rand (N.src e)) := hNo (N.src e) hns (N.no_out_terminal e)
    let r₀ : C.Rand (N.src e) := Classical.choice (C.nonemptyRand (N.src e))
    have hin : ∀ e' : {e' : E // N.dst e' = N.src e}, ∃ g : (↥(N.cutEdges U) → Fin n → A) →
        (Fin n → A), ∀ m r, C.edgeSignal m r e'.1 = g (fun x ↦ C.edgeSignal m r x.1) := by
      intro ⟨e', he'⟩; by_cases hsrc' : N.src e' ∈ U
      · exact ⟨fun y ↦ y ⟨e', (N.mem_cutEdges U e').mpr ⟨hsrc', he' ▸ he⟩⟩, fun _ _ ↦ rfl⟩
      · exact ih (N.topo (N.src e')) (by rw [← htopo, ← he']; exact N.acyclic e') hsrc' rfl
    choose g hg using hin
    refine ⟨fun y ↦ C.encEdge e (cast (ite_eq_right_of_eq_false _ _ (eq_false hns)).symm ()) r₀
      (fun e' ↦ g e' y), fun m r ↦ ?_⟩
    rw [C.edgeSignal_apply_of_ne_source m r hns, Subsingleton.elim (r (N.src e)) r₀]
    congr 1; funext e'; exact hg e' m r

theorem WiretapCode.condEntropyRVReal_cutEdges_eq_zero_of_isCut2 [Fintype A]
    (C : WiretapCode N A n) (hNo : C.NoIntermediateRand) (hcorr : C.IsCorrect)
    {U : Finset V} (hU : N.IsCut2 U) :
    let _ : MeasurableSpace C.SampleSpace := ⊤; let _ : MeasurableSpace C.Msg := ⊤
    let _ : MeasurableSpace A := ⊤; let _ := C.fintypeMsg
    InformationTheory.condEntropyRVReal C.msgRV (C.subsetObsRV (N.cutEdges U)) C.measure = 0 := by
  classical
  have hin : ∀ e : {e : E // N.dst e = N.terminal}, ∃ f : (↥(N.cutEdges U) → Fin n → A) →
      (Fin n → A), ∀ m r, C.edgeSignal m r e.1 = f (fun x ↦ C.edgeSignal m r x.1) := by
    intro ⟨e, he⟩; by_cases hsrc : N.src e ∈ U
    · exact ⟨fun y ↦ y ⟨e, (N.mem_cutEdges U e).mpr ⟨hsrc, he ▸ hU.2.1⟩⟩, fun _ _ ↦ rfl⟩
    · exact C.exists_fun_edgeSignal_of_isCut2 hNo hU hsrc
  choose f hf using hin
  let _ : MeasurableSpace C.SampleSpace := ⊤; let _ : MeasurableSpace C.Msg := ⊤
  let _ : MeasurableSpace A := ⊤; let _ := C.fintypeMsg; let _ := C.fintypeRand
  refine condEntropyRVReal_eq_zero_of_eq_on_support C.jointPMF C.msgRV
    (C.subsetObsRV (N.cutEdges U)) fun ω₁ ω₂ h₁ h₂ hobs ↦ ?_
  have hterm : C.terminalObsRV ω₁ = C.terminalObsRV ω₂ := by
    ext ⟨e, he⟩ j; exact (congrFun (hf ⟨e, he⟩ ω₁.1 ω₁.2) j).trans
      ((congrArg (fun z ↦ f ⟨e, he⟩ z j) hobs).trans (congrFun (hf ⟨e, he⟩ ω₂.1 ω₂.2) j).symm)
  change ω₁.1 = ω₂.1; rw [← hcorr ω₁ h₁, ← hcorr ω₂ h₂, hterm]

theorem WiretapCode.rate_le_mincut2_sub [Fintype A] (C : WiretapCode N A n) {r : ℕ}
    (hNo : C.NoIntermediateRand) (hcorr : C.IsCorrect) (hsec : C.IsPerfectlySecret r)
    (hA : 2 ≤ Fintype.card A) (hn : 0 < n) : C.rate ≤ ((N.mincut2 - r : ℕ) : ℝ) := by
  obtain ⟨U, hU, hmin⟩ := Finset.exists_mem_eq_inf' N.cuts2_nonempty fun U ↦ (N.cutEdges U).card
  have hle := rate_le_card_sub_of_condEntropy_eq_zero C (N.cutEdges U)
    (C.condEntropyRVReal_cutEdges_eq_zero_of_isCut2 hNo hcorr (Finset.mem_filter.mp hU).2)
    hsec hA hn
  rwa [WiretapNetwork.mincut2, hmin]

/-- **Hybrid cut-switching lemma (Formulation 1 interactive rectangle property)**. -/
theorem WiretapCode.edgeSignal_hybrid_eq (C : WiretapCode N A n) {U : Finset V} (hU : N.IsSTCut U)
    {ω₁ ω₂ : C.SampleSpace}
    (hcross : C.subsetObsRV (N.crossCutEdges U) ω₁ = C.subsetObsRV (N.crossCutEdges U) ω₂)
    (e : E) : let rMix : ∀ v, C.Rand v := fun v ↦ if v ∈ U then ω₁.2 v else ω₂.2 v
    C.edgeSignal ω₁.1 rMix e =
      if N.src e ∈ U then C.edgeSignal ω₁.1 ω₁.2 e else C.edgeSignal ω₂.1 ω₂.2 e := by
  dsimp only
  induction htopo : N.topo (N.src e) using Nat.strong_induction_on generalizing e with
  | _ k ih =>
    have hagree : ∀ e' ∈ N.crossCutEdges U, C.edgeSignal ω₁.1 ω₁.2 e' =
        C.edgeSignal ω₂.1 ω₂.2 e' := fun e' he' ↦ congrFun hcross ⟨e', he'⟩
    by_cases hsU : N.src e ∈ U
    · simp only [hsU, ↓reduceIte]; rw [C.edgeSignal_apply, C.edgeSignal_apply]; congr 1
      · simp [hsU]
      · funext ⟨e', he'⟩; rw [ih (N.topo (N.src e'))
          (by rw [← htopo, ← he']; exact N.acyclic e') e' rfl]
        by_cases hs'U : N.src e' ∈ U <;> simp only [hs'U, ↓reduceIte]
        exact (hagree e' ((N.mem_crossCutEdges U e').mpr (by simp [hs'U, he', hsU]))).symm
    · have hns : N.src e ≠ N.source := fun h ↦ hsU (h ▸ hU.1)
      simp only [hsU, ↓reduceIte]
      rw [C.edgeSignal_apply_of_ne_source _ _ hns, C.edgeSignal_apply_of_ne_source _ _ hns]; congr 1
      · simp [hsU]
      · funext ⟨e', he'⟩; rw [ih (N.topo (N.src e'))
          (by rw [← htopo, ← he']; exact N.acyclic e') e' rfl]
        by_cases hs'U : N.src e' ∈ U <;> simp only [hs'U, ↓reduceIte]
        exact hagree e' ((N.mem_crossCutEdges U e').mpr (by simp [hs'U, he', hsU]))

/-- **Rectangle Theorem**: support samples agreeing on `crossCutEdges U` share `ω₁.1 = ω₂.1`. -/
theorem WiretapCode.msg_eq_of_crossCutEdges_eq (C : WiretapCode N A n) (hcorr : C.IsCorrect)
    {U : Finset V} (hU : N.IsSTCut U) {ω₁ ω₂ : C.SampleSpace}
    (h₁ : C.jointPMF ω₁ ≠ 0) (h₂ : C.jointPMF ω₂ ≠ 0)
    (hcross : C.subsetObsRV (N.crossCutEdges U) ω₁ = C.subsetObsRV (N.crossCutEdges U) ω₂) :
    ω₁.1 = ω₂.1 := by
  let ωMix : C.SampleSpace := (ω₁.1, fun v ↦ if v ∈ U then ω₁.2 v else ω₂.2 v)
  have h1' := (C.jointPMF_ne_zero_iff ω₁).mp h₁; have h2' := (C.jointPMF_ne_zero_iff ω₂).mp h₂
  have hmix : C.jointPMF ωMix ≠ 0 := (C.jointPMF_ne_zero_iff ωMix).mpr ⟨h1'.1, fun v ↦ by
    by_cases hv : v ∈ U <;> simp [ωMix, hv, h1'.2 v, h2'.2 v]⟩
  have hterm : C.terminalObsRV ωMix = C.terminalObsRV ω₂ := by
    ext ⟨e, he⟩ j; have hy := C.edgeSignal_hybrid_eq hU hcross e
    change C.edgeSignal ω₁.1 ωMix.2 e = _ at hy
    change C.edgeSignal ω₁.1 ωMix.2 e j = C.edgeSignal ω₂.1 ω₂.2 e j; rw [hy]
    by_cases hsU : N.src e ∈ U <;> simp only [hsU, ↓reduceIte]
    exact congrFun
      (congrFun hcross ⟨e, (N.mem_crossCutEdges U e).mpr (by simp [hsU, he, hU.2])⟩) j
  calc ω₁.1 = C.dec (C.terminalObsRV ωMix) := (hcorr ωMix hmix).symm
    _ = C.dec (C.terminalObsRV ω₂) := by rw [hterm]
    _ = ω₂.1 := hcorr ω₂ h₂

theorem WiretapCode.condEntropyRVReal_crossCutEdges_eq_zero [Fintype A] (C : WiretapCode N A n)
    (hcorr : C.IsCorrect) {U : Finset V} (hU : N.IsSTCut U) :
    let _ : MeasurableSpace C.SampleSpace := ⊤; let _ : MeasurableSpace C.Msg := ⊤
    let _ : MeasurableSpace A := ⊤; let _ := C.fintypeMsg
    InformationTheory.condEntropyRVReal C.msgRV (C.subsetObsRV (N.crossCutEdges U)) C.measure =
      0 := by
  let _ : MeasurableSpace C.SampleSpace := ⊤; let _ : MeasurableSpace C.Msg := ⊤
  let _ : MeasurableSpace A := ⊤; let _ := C.fintypeMsg; let _ := C.fintypeRand
  exact condEntropyRVReal_eq_zero_of_eq_on_support C.jointPMF C.msgRV
    (C.subsetObsRV (N.crossCutEdges U)) fun _ _ h₁ h₂ hcross ↦
    C.msg_eq_of_crossCutEdges_eq hcorr hU h₁ h₂ hcross

theorem WiretapCode.rate_le_mincutCross_sub [Fintype A] (C : WiretapCode N A n) {r : ℕ}
    (hcorr : C.IsCorrect) (hsec : C.IsPerfectlySecret r)
    (hA : 2 ≤ Fintype.card A) (hn : 0 < n) : C.rate ≤ ((N.mincutCross - r : ℕ) : ℝ) := by
  obtain ⟨U, hU, hmin⟩ :=
    Finset.exists_mem_eq_inf' N.stCuts_nonempty fun U ↦ (N.crossCutEdges U).card
  have hle := rate_le_card_sub_of_condEntropy_eq_zero C (N.crossCutEdges U)
    (C.condEntropyRVReal_crossCutEdges_eq_zero hcorr (Finset.mem_filter.mp hU).2) hsec hA hn
  rwa [WiretapNetwork.mincutCross, hmin]

private lemma edgeSignal_eq_of_cutEdges_and_compl (C : WiretapCode N A n) {U : Finset V}
    (hU : N.IsSTCut U) {ω₁ ω₂ : C.SampleSpace}
    (hcut : C.subsetObsRV (N.cutEdges U) ω₁ = C.subsetObsRV (N.cutEdges U) ω₂)
    (hrc : (fun v : ↥Uᶜ ↦ ω₁.2 v.1) = (fun v : ↥Uᶜ ↦ ω₂.2 v.1)) {e : E} (he : N.src e ∉ U) :
    C.edgeSignal ω₁.1 ω₁.2 e = C.edgeSignal ω₂.1 ω₂.2 e := by
  induction htopo : N.topo (N.src e) using Nat.strong_induction_on generalizing e with
  | _ k ih =>
    have hns : N.src e ≠ N.source := fun h ↦ he (h ▸ hU.1)
    rw [C.edgeSignal_apply_of_ne_source _ _ hns, C.edgeSignal_apply_of_ne_source _ _ hns,
      congrFun hrc ⟨N.src e, Finset.mem_compl.mpr he⟩]; congr 1; funext ⟨e', he'⟩
    by_cases hs'U : N.src e' ∈ U
    · exact congrFun hcut ⟨e', (N.mem_cutEdges U e').mpr ⟨hs'U, he' ▸ he⟩⟩
    · exact ih (N.topo (N.src e')) (by rw [← htopo, ← he']; exact N.acyclic e') hs'U rfl

private lemma condEntropyRVReal_msg_compl_eq_shannon
    (C : WiretapCode N A n) (U : Finset V) [Fintype (∀ v : ↥Uᶜ, C.Rand v.1)] :
    let _ : MeasurableSpace C.SampleSpace := ⊤; let _ : MeasurableSpace C.Msg := ⊤
    let _ := C.fintypeMsg; let _ : MeasurableSpace (∀ v : ↥Uᶜ, C.Rand v.1) := ⊤
    InformationTheory.condEntropyRVReal C.msgRV (fun ω : C.SampleSpace ↦ (fun v : ↥Uᶜ ↦ ω.2 v.1))
      C.measure = InformationTheory.shannonEntropyRVReal C.msgRV C.measure := by
  dsimp only
  let _ : MeasurableSpace C.SampleSpace := ⊤; let _ : MeasurableSpace C.Msg := ⊤
  let _ := C.fintypeMsg; let _ := C.fintypeRand
  have _ : IsProbabilityMeasure C.measure := C.isProbabilityMeasure_measure
  let Rc : C.SampleSpace → (∀ v : ↥Uᶜ, C.Rand v.1) := fun ω v ↦ ω.2 v.1
  let _ : MeasurableSpace (∀ v : ↥Uᶜ, C.Rand v.1) := ⊤
  let _ := Classical.decEq (∀ v : ↥Uᶜ, C.Rand v.1)
  let q : (∀ v : ↥Uᶜ, C.Rand v.1) → ℝ≥0∞ := fun rc ↦
    ∑ rv : ∀ v, C.Rand v, if (fun v : ↥Uᶜ ↦ rv v.1) = rc then ∏ v, C.randPMF v (rv v) else 0
  have hprod := C.map_msgRV_pair_eq_prod Rc q (fun _ _ ↦ rfl)
  have _ : IsProbabilityMeasure (C.measure.map C.msgRV) :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (C.measure.map Rc) :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  rw [InformationTheory.condEntropyRVReal_def, hprod, InformationTheory.condEntropyReal_prod,
    InformationTheory.shannonEntropyRVReal_def]

private lemma condEntropyRVReal_fst_le_shannon
    {Ω α β : Type*} [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    InformationTheory.condEntropyRVReal (fun ω ↦ (X ω, Y ω)) Y P ≤
      InformationTheory.shannonEntropyRVReal X P := by
  have h1 := InformationTheory.shannonEntropyRVReal_prod_eq_right (hX.prodMk hY) hY
  have h2 := InformationTheory.shannonEntropyRVReal_prod_eq_left (hX.prodMk hY) hY
  have h3 := InformationTheory.shannonEntropyRVReal_prod_le_add hX hY
  have hdet : InformationTheory.condEntropyRVReal (Prod.snd ∘ fun ω ↦ (X ω, Y ω))
      (fun ω ↦ (X ω, Y ω)) P = 0 :=
    InformationTheory.condEntropyRVReal_comp_self measurable_snd (hX.prodMk hY)
  have h2' : InformationTheory.shannonEntropyRVReal (fun ω ↦ ((X ω, Y ω), Y ω)) P =
      InformationTheory.shannonEntropyRVReal (fun ω ↦ (X ω, Y ω)) P :=
    h2.trans (congrArg (InformationTheory.shannonEntropyRVReal (fun ω ↦ (X ω, Y ω)) P + ·) hdet
      |>.trans (add_zero _))
  exact le_of_add_le_add_left ((h1.symm.trans_le (h2'.trans_le h3)).trans_eq (add_comm _ _))

private lemma rate_le_card_of_prod_cond_eq_zero [Fintype A]
    (C : WiretapCode N A n) (K : Finset E) {γ : Type*}
    [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (Rc : C.SampleSpace → γ) (hA : 2 ≤ Fintype.card A) (hn : 0 < n)
    (hdec : let _ : MeasurableSpace C.SampleSpace := ⊤; let _ : MeasurableSpace C.Msg := ⊤
      let _ : MeasurableSpace A := ⊤; let _ := C.fintypeMsg
      InformationTheory.condEntropyRVReal C.msgRV
        (fun ω ↦ (C.subsetObsRV K ω, Rc ω)) C.measure = 0)
    (hM_indep : let _ : MeasurableSpace C.SampleSpace := ⊤; let _ : MeasurableSpace C.Msg := ⊤
      let _ := C.fintypeMsg
      InformationTheory.condEntropyRVReal C.msgRV Rc C.measure =
        InformationTheory.shannonEntropyRVReal C.msgRV C.measure) :
    C.rate ≤ (K.card : ℝ) := by
  let _ : MeasurableSpace C.SampleSpace := ⊤; let _ : MeasurableSpace C.Msg := ⊤
  let _ : MeasurableSpace A := ⊤; let _ := C.fintypeMsg
  have _ : IsProbabilityMeasure C.measure := C.isProbabilityMeasure_measure
  have hM : AEMeasurable C.msgRV C.measure := Measurable.of_discrete.aemeasurable
  have hYK : AEMeasurable (C.subsetObsRV K) C.measure := Measurable.of_discrete.aemeasurable
  have hRc : AEMeasurable Rc C.measure := Measurable.of_discrete.aemeasurable
  have hle := shannonEntropyRVReal_le_condEntropy_of_cond_eq_zero hM (hYK.prodMk hRc)
    measurable_snd hdec hM_indep
  have hcond_le := condEntropyRVReal_fst_le_shannon hYK hRc
  have hlog := InformationTheory.shannonEntropyReal_le_log_card (C.measure.map (C.subsetObsRV K))
  have hcard : (Fintype.card (↥K → Fin n → A) : ℝ) = (Fintype.card A : ℝ) ^ (K.card * n) := by
    simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
      Fintype.card_fin, ← pow_mul, mul_comm n K.card]; exact_mod_cast rfl
  rw [← InformationTheory.shannonEntropyRVReal_def, hcard, Real.log_pow, Nat.cast_mul] at hlog
  have hden_pos : 0 < (n : ℝ) * Real.log (Fintype.card A : ℝ) := mul_pos (Nat.cast_pos.mpr hn)
    (Real.log_pos (by exact_mod_cast (by omega : 1 < Fintype.card A)))
  rw [WiretapCode.rate_def, div_le_iff₀ hden_pos]
  exact (hle.trans hcond_le).trans (by rw [← mul_assoc]; exact hlog)

theorem WiretapCode.rate_le_mincut2_of_isCorrect [Fintype A] (C : WiretapCode N A n)
    (hcorr : C.IsCorrect) (hA : 2 ≤ Fintype.card A) (hn : 0 < n) :
    C.rate ≤ (N.mincut2 : ℝ) := by
  obtain ⟨U, hU, hmin⟩ := Finset.exists_mem_eq_inf' N.cuts2_nonempty fun U ↦ (N.cutEdges U).card
  have hc2 := (Finset.mem_filter.mp hU).2; have hst : N.IsSTCut U := ⟨hc2.1, hc2.2.1⟩
  have hle : C.rate ≤ ((N.cutEdges U).card : ℝ) := by
    have _ : ∀ v : ↥Uᶜ, Fintype (C.Rand v.1) := fun v ↦ C.fintypeRand v.1
    let _ : MeasurableSpace C.SampleSpace := ⊤; let _ : MeasurableSpace C.Msg := ⊤
    let _ : MeasurableSpace A := ⊤; let _ := C.fintypeMsg; let _ := C.fintypeRand
    let _ : MeasurableSpace (∀ v : ↥Uᶜ, C.Rand v.1) := ⊤
    refine rate_le_card_of_prod_cond_eq_zero C (N.cutEdges U)
      (fun ω : C.SampleSpace ↦ (fun v : ↥Uᶜ ↦ ω.2 v.1)) hA hn ?_
      (condEntropyRVReal_msg_compl_eq_shannon C U)
    refine condEntropyRVReal_eq_zero_of_eq_on_support C.jointPMF C.msgRV
      (fun ω ↦ (C.subsetObsRV (N.cutEdges U) ω, (fun v : ↥Uᶜ ↦ ω.2 v.1)))
      fun ω₁ ω₂ h₁ h₂ hEq ↦ ?_
    rcases Prod.mk.inj hEq with ⟨hcut, hrc⟩
    have hterm : C.terminalObsRV ω₁ = C.terminalObsRV ω₂ := by
      ext ⟨e, he⟩ j
      change C.edgeSignal ω₁.1 ω₁.2 e j = C.edgeSignal ω₂.1 ω₂.2 e j
      by_cases hsU : N.src e ∈ U
      · exact congrFun (congrFun hcut ⟨e, (N.mem_cutEdges U e).mpr ⟨hsU, he ▸ hst.2⟩⟩) j
      · exact congrFun (edgeSignal_eq_of_cutEdges_and_compl C hst hcut hrc hsU) j
    have h1 : C.dec (C.terminalObsRV ω₁) = ω₁.1 := hcorr ω₁ h₁
    have h2 : C.dec (C.terminalObsRV ω₂) = ω₂.1 := hcorr ω₂ h₂
    exact h1.symm.trans ((congrArg C.dec hterm).trans h2)
  rwa [WiretapNetwork.mincut2, hmin]

end OperationalConverses

namespace WiretapNetwork
variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

private lemma sSup_le_of_forall_mem {S : Set ℝ} {b : ℝ} (hb : 0 ≤ b) (h : ∀ x ∈ S, x ≤ b) :
    sSup S ≤ b := by
  by_cases hne : S.Nonempty; · exact csSup_le hne h
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]; exact hb
theorem achievableRates2_bddAbove (N : WiretapNetwork V E) (r : ℕ) :
    BddAbove (N.achievableRates2 r) :=
  ⟨((N.mincut2 - r : ℕ) : ℝ), fun _ ⟨_, _, hcard, _, hn, C, hNo, hcorr, hsec, hR⟩ ↦
    hR ▸ C.rate_le_mincut2_sub hNo hcorr hsec hcard hn⟩
theorem achievableRates1_bddAbove (N : WiretapNetwork V E) (r : ℕ) :
    BddAbove (N.achievableRates1 r) :=
  ⟨((N.mincutCross - r : ℕ) : ℝ), fun _ ⟨_, _, hcard, _, hn, C, hcorr, hsec, hR⟩ ↦
    hR ▸ C.rate_le_mincutCross_sub hcorr hsec hcard hn⟩
theorem wiretapCapacity2_le_mincut2_sub (N : WiretapNetwork V E) (r : ℕ) :
    N.wiretapCapacity2 r ≤ ((N.mincut2 - r : ℕ) : ℝ) :=
  sSup_le_of_forall_mem (Nat.cast_nonneg _) fun _ ⟨_, _, hc, _, hn, C, hNo, hco, hse, hR⟩ ↦
    hR ▸ C.rate_le_mincut2_sub hNo hco hse hc hn
theorem wiretapCapacity1_le_mincutCross_sub (N : WiretapNetwork V E) (r : ℕ) :
    N.wiretapCapacity1 r ≤ ((N.mincutCross - r : ℕ) : ℝ) :=
  sSup_le_of_forall_mem (Nat.cast_nonneg _) fun _ ⟨_, _, hc, _, hn, C, hco, hse, hR⟩ ↦
    hR ▸ C.rate_le_mincutCross_sub hco hse hc hn
theorem wiretapCapacity1_le_mincut2 (N : WiretapNetwork V E) (r : ℕ) :
    N.wiretapCapacity1 r ≤ (N.mincut2 : ℝ) :=
  sSup_le_of_forall_mem (Nat.cast_nonneg _) fun _ ⟨_, _, hc, _, hn, C, hco, _, hR⟩ ↦
    hR ▸ C.rate_le_mincut2_of_isCorrect hco hc hn

/-! ## Section 4: Operational Achievability and Headline Capacity Theorems -/

/-- Quiver on `V` retaining all edges whose source is not a pseudo-source node. -/
abbrev nonPseudoQuiver (N : WiretapNetwork V E) : Quiver V where
  Hom x y := {e : E // N.src e = x ∧ N.dst e = y ∧ ¬ N.IsPseudoSource x}

/-- Finiteness instance for edges between two vertices in `nonPseudoQuiver`. -/
scoped instance instFintypeNonPseudoHom (N : WiretapNetwork V E) (x y : V) :
    Fintype (N.nonPseudoQuiver.Hom x y) := Subtype.fintype _

theorem arrowSum_one_nonPseudoQuiver (N : WiretapNetwork V E) (U : Finset V) :
    TauCeti.arrowSum (1 : TauCeti.Assignment N.nonPseudoQuiver.Hom ℤ) U Uᶜ =
      ((N.nonPseudoCutEdges U).card : ℤ) := by
  rw [TauCeti.arrowSum_one]; congr 1
  refine Finset.card_bij (fun a _ ↦ a.2.2.1) ?_ ?_ ?_
  · rintro ⟨x, y, ⟨e, rfl, rfl, hnp⟩⟩ ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl] at ha
    exact (N.mem_nonPseudoCutEdges U e).mpr ⟨ha.1, ha.2, hnp⟩
  · rintro ⟨x₁, y₁, ⟨e₁, rfl, rfl, _⟩⟩ _ ⟨x₂, y₂, ⟨e₂, rfl, rfl, _⟩⟩ _ hEq
    dsimp at hEq; subst hEq; rfl
  · intro e he; rcases (N.mem_nonPseudoCutEdges U e).mp he with ⟨hs, hd, hnp⟩
    exact ⟨⟨N.src e, N.dst e, ⟨e, rfl, rfl, hnp⟩⟩, by simp [hs, hd], rfl⟩

/-- **Menger / Max-Flow Path Extraction**: `N.mincut2` edge-disjoint source-terminal paths. -/
theorem exists_mincut2_paths (N : WiretapNetwork V E) :
    ∃ P : Fin N.mincut2 → TauCeti.ArrowWalk N.nonPseudoQuiver.Hom N.source N.terminal,
      (∀ i, (P i).IsPath) ∧ Pairwise fun i j ↦ (P i).arrows.Disjoint (P j).arrows := by
  let Q := N.nonPseudoQuiver.Hom
  obtain ⟨f, S, hSs, hSt, hval⟩ := TauCeti.Flow.exists_val_eq_arrowSum (Q := Q)
    N.source_ne_terminal (cap := (1 : TauCeti.Assignment Q ℤ)) (fun _ _ _ ↦ zero_le_one)
  obtain ⟨k, P, _, hP_path, _, hP_disj⟩ :=
    TauCeti.Flow.exists_paths_card_eq_val f (fun _ _ e ↦ f.le_upper e)
  have hmin_le : (N.mincut2 : ℤ) ≤ f.val := by
    rw [hval, N.arrowSum_one_nonPseudoQuiver, N.mincut2_eq_inf_nonPseudoCutEdges]
    have hinf : (N.stCuts.inf' N.stCuts_nonempty fun U ↦ (N.nonPseudoCutEdges U).card) ≤
        (N.nonPseudoCutEdges S).card :=
      Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hSs, hSt⟩)
    exact_mod_cast hinf
  obtain ⟨U, hU, hminU⟩ := Finset.exists_mem_eq_inf' N.cuts2_nonempty fun U ↦ (N.cutEdges U).card
  have hc2 : N.IsCut2 U := (Finset.mem_filter.mp hU).2
  have hle_min : f.val ≤ (N.mincut2 : ℤ) := by
    have hv := TauCeti.Flow.val_le_arrowSum f hc2.1 hc2.2.1
    rwa [N.arrowSum_one_nonPseudoQuiver, N.nonPseudoCutEdges_eq_cutEdges_of_isCut2 hc2,
      ← hminU, ← mincut2] at hv
  have hk_eq : k = N.mincut2 := by omega
  subst hk_eq; exact ⟨P, hP_path, hP_disj⟩

theorem zero_mem_achievableRates2 (N : WiretapNetwork V E) (r : ℕ) :
    (0 : ℝ) ∈ N.achievableRates2 r := by
  let C : WiretapCode N (Fin 2) 1 :=
    { Msg := Unit, fintypeMsg := inferInstance, nonemptyMsg := ⟨()⟩
      Rand := fun _ ↦ Unit, fintypeRand := fun _ ↦ inferInstance, nonemptyRand := fun _ ↦ ⟨()⟩
      msgPMF := PMF.uniformFintype Unit, randPMF := fun _ ↦ PMF.uniformFintype Unit
      encEdge := fun _ _ _ _ _ ↦ 0, dec := fun _ ↦ () }
  refine ⟨Fin 2, inferInstance, le_rfl, 1, one_pos, C, fun _ _ _ ↦ inferInstance,
    fun _ _ ↦ rfl, C.isPerfectlySecret_of_uniform_randEquiv (fun _ ↦ rfl) ?_, ?_⟩
  · intro _ _ _ _; exact ⟨Equiv.refl _, fun _ ↦ rfl⟩
  · rw [C.rate_eq_of_uniform rfl, Fintype.card_unit]; simp

theorem achievableRates2_nonempty (N : WiretapNetwork V E) (r : ℕ) :
    (N.achievableRates2 r).Nonempty := ⟨0, N.zero_mem_achievableRates2 r⟩
theorem achievableRates1_nonempty (N : WiretapNetwork V E) (r : ℕ) :
    (N.achievableRates1 r).Nonempty :=
  ⟨0, N.achievableRates2_subset_achievableRates1 r (N.zero_mem_achievableRates2 r)⟩

private lemma arrow_unique_path {N : WiretapNetwork V E} {k : ℕ}
    {P : Fin k → TauCeti.ArrowWalk N.nonPseudoQuiver.Hom N.source N.terminal}
    (hP_disj : Pairwise fun i j ↦ (P i).arrows.Disjoint (P j).arrows)
    {i j : Fin k} {a₁ a₂ : Σ x y, N.nonPseudoQuiver.Hom x y}
    (ha₁ : a₁ ∈ (P i).arrows) (ha₂ : a₂ ∈ (P j).arrows) (hEq : a₁.2.2.1 = a₂.2.2.1) : i = j := by
  by_contra hij
  have he : a₁ = a₂ := by
    rcases a₁ with ⟨x₁, y₁, ⟨e₁, rfl, rfl, _⟩⟩; rcases a₂ with ⟨x₂, y₂, ⟨e₂, rfl, rfl, _⟩⟩
    dsimp at hEq; subst hEq; rfl
  exact hP_disj hij (he ▸ ha₁) ha₂

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private lemma arrowWalk_cons_of_ne {Q : V → V → Type*} {s t : V}
    (q : TauCeti.ArrowWalk Q s t) (hst : t ≠ s) :
    ∃ (z : V) (q' : TauCeti.ArrowWalk Q s z) (e : Q z t), q = TauCeti.ArrowWalk.cons q' e := by
  cases q with
  | nil => exact absurd rfl hst
  | cons q' e => exact ⟨_, q', e, rfl⟩

private lemma exists_predEdge_on_path {N : WiretapNetwork V E} {k : ℕ}
    {P : Fin k → TauCeti.ArrowWalk N.nonPseudoQuiver.Hom N.source N.terminal}
    {i : Fin k} {e : E} (h : ∃ a ∈ (P i).arrows, a.2.2.1 = e) (hns : N.src e ≠ N.source) :
    ∃ e' : {e' : E // N.dst e' = N.src e}, ∃ a' ∈ (P i).arrows, a'.2.2.1 = e'.1 := by
  rcases h with ⟨⟨x, y, ⟨e₀, rfl, rfl, _⟩⟩, ha, he⟩; dsimp at he; subst he
  obtain ⟨p₁, _, hp⟩ := TauCeti.ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows ha
  obtain ⟨z, _, e_prev, rfl⟩ := arrowWalk_cons_of_ne p₁ hns
  refine ⟨⟨e_prev.1, e_prev.2.2.1⟩, ⟨z, N.src e₀, e_prev⟩, ?_, rfl⟩
  rw [hp, TauCeti.ArrowWalk.arrows_comp, TauCeti.ArrowWalk.arrows_cons]; simp

private lemma exists_termEdge_on_path {N : WiretapNetwork V E} {k : ℕ}
    (P : Fin k → TauCeti.ArrowWalk N.nonPseudoQuiver.Hom N.source N.terminal) (i : Fin k) :
    ∃ e : {e : E // N.dst e = N.terminal}, ∃ a ∈ (P i).arrows, a.2.2.1 = e.1 := by
  obtain ⟨z, _, e_last, hPi⟩ := arrowWalk_cons_of_ne (P i) N.source_ne_terminal.symm
  refine ⟨⟨e_last.1, e_last.2.2.1⟩, ⟨z, N.terminal, e_last⟩, ?_, rfl⟩
  rw [hPi, TauCeti.ArrowWalk.arrows_cons]; simp

/-- **Formulation 2 MDS Routing Achievability** for `r < N.mincut2`. -/
theorem mds_mem_achievableRates2 (N : WiretapNetwork V E) {r : ℕ} (hr : r < N.mincut2) :
    ((N.mincut2 - r : ℕ) : ℝ) ∈ N.achievableRates2 r := by
  obtain ⟨P, _, hP_disj⟩ := N.exists_mincut2_paths
  have : NeZero (N.mincut2 + 1) := ⟨Nat.succ_ne_zero N.mincut2⟩
  let A := GaloisField 2 (N.mincut2 + 1)
  let _ : Fintype A := Fintype.ofFinite A
  have hcardA : Fintype.card A = 2 ^ (N.mincut2 + 1) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 (N.mincut2 + 1) (Nat.succ_ne_zero N.mincut2)]
  have h2le : 2 ≤ Fintype.card A := by
    rw [hcardA]; exact Nat.le_self_pow (Nat.succ_ne_zero N.mincut2) 2
  have hkle : Fintype.card (Fin N.mincut2) ≤ Fintype.card A := by
    rw [Fintype.card_fin, hcardA]
    exact (Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _))).le
  obtain ⟨α⟩ := Function.Embedding.nonempty_of_card_le hkle
  let Rand : V → Type := fun v ↦ if v = N.source then (Fin r → A) else Unit
  let instFR : ∀ v, Fintype (Rand v) := fun v ↦ by dsimp [Rand]; split_ifs <;> infer_instance
  let instNR : ∀ v, Nonempty (Rand v) := fun v ↦ by dsimp [Rand]; split_ifs <;> infer_instance
  let eSrcAt : ∀ {v : V}, v = N.source → Rand v ≃ (Fin r → A) :=
    fun hv ↦ Equiv.cast (ite_eq_left_of_eq_true (Fin r → A) Unit (eq_true hv))
  let eSrc := eSrcAt rfl
  let C : WiretapCode N A 1 :=
    { Msg := Fin (N.mincut2 - r) → A, fintypeMsg := inferInstance, nonemptyMsg := inferInstance
      Rand := Rand, fintypeRand := instFR, nonemptyRand := instNR
      msgPMF := PMF.uniformFintype (Fin (N.mincut2 - r) → A)
      randPMF := fun v ↦ @PMF.uniformFintype (Rand v) (instFR v) (instNR v)
      encEdge := fun e msgOpt rv incoming _ ↦ by
        classical
        exact if h : ∃ i : Fin N.mincut2, ∃ a ∈ (P i).arrows, a.2.2.1 = e then
          if hs : N.src e = N.source then
            let msg := cast (ite_eq_left_of_eq_true (Fin (N.mincut2 - r) → A) Unit
              (eq_true hs)) msgOpt
            unicastLayerLinearEncode hr α msg (eSrcAt hs rv) h.choose
          else
            let pe := (exists_predEdge_on_path h.choose_spec hs).choose
            incoming pe 0
        else 0
      dec := fun incoming ↦
        unicastLayerLinearDecode hr α fun i ↦ incoming (exists_termEdge_on_path P i).choose 0 }
  have hmask_eq : ∀ (rv : ∀ v, C.Rand v) (v : V) (hv : v = N.source),
      eSrcAt hv (rv v) = eSrc (rv N.source) := fun rv v hv ↦ by subst hv; rfl
  have hcast_id : ∀ {α β : Type} (h₁ : α = β) (h₂ : β = α) (x : α),
      cast h₂ (cast h₁ x) = x := fun h₁ _ _ ↦ by subst h₁; rfl
  have hsig_none : ∀ m rv e, (¬ ∃ i : Fin N.mincut2, ∃ a ∈ (P i).arrows, a.2.2.1 = e) →
      C.edgeSignal m rv e = 0 := fun m rv e hno ↦ by
    ext j; rw [C.edgeSignal_apply]; dsimp [C]; rw [dite_eq_right_of_eq_false (eq_false hno)]
  have hsig_some : ∀ m rv e i (a : Σ x y, N.nonPseudoQuiver.Hom x y),
      a ∈ (P i).arrows → a.2.2.1 = e →
      C.edgeSignal m rv e = fun _ ↦ unicastLayerLinearEncode hr α m (eSrc (rv N.source)) i := by
    intro m rv e i a ha he
    induction htopo : N.topo (N.src e) using Nat.strong_induction_on generalizing e i a with
    | _ t ih =>
      have hex : ∃ j : Fin N.mincut2, ∃ b ∈ (P j).arrows, b.2.2.1 = e := ⟨i, a, ha, he⟩
      rcases hex.choose_spec with ⟨b, hb, hbe⟩
      have hi : hex.choose = i := arrow_unique_path hP_disj hb ha (hbe.trans he.symm)
      by_cases hs : N.src e = N.source
      · ext j; rw [C.edgeSignal_apply_of_source m rv hs]; dsimp [C]
        rw [dite_eq_left_of_eq_true (eq_true hex), dite_eq_left_of_eq_true (eq_true hs),
          hcast_id _ _ m, hmask_eq rv (N.src e) hs, hi]
      · ext j; rw [C.edgeSignal_apply_of_ne_source m rv hs]; dsimp [C]
        rw [dite_eq_left_of_eq_true (eq_true hex), dite_eq_right_of_eq_false (eq_false hs)]
        have hpred := exists_predEdge_on_path hex.choose_spec hs
        let pe := hpred.choose
        have hps := hpred.choose_spec
        rcases hps with ⟨a', ha', ha'e⟩
        have hlt : N.topo (N.src pe.1) < t := by
          rw [← htopo]; exact (N.acyclic pe.1).trans_eq (congrArg N.topo pe.2)
        have hih := ih _ hlt pe.1 hex.choose a' ha' ha'e rfl
        rw [hi] at hih; exact congrFun hih 0
  have hNo : C.NoIntermediateRand := fun v hv _ ↦
    (Equiv.cast (ite_eq_right_of_eq_false _ _ (eq_false hv))).subsingleton
  have hcorr : C.IsCorrect := fun ⟨m, rv⟩ _ ↦ by
    dsimp [C, WiretapCode.terminalObsRV]
    have harg : (fun i : Fin N.mincut2 ↦
        C.edgeSignal m rv (exists_termEdge_on_path P i).choose.1 0) =
        unicastLayerLinearEncode hr α m (eSrc (rv N.source)) := by
      ext i; obtain ⟨a, ha, hae⟩ := (exists_termEdge_on_path P i).choose_spec
      rw [hsig_some m rv _ i a ha hae]
    rw [harg]; exact unicastLayerLinearDecode_encode hr α.injective m (eSrc (rv N.source))
  have hsec : C.IsPerfectlySecret r := by
    classical
    refine C.isPerfectlySecret_of_uniform_randEquiv (fun _ ↦ rfl) fun S hS m₁ m₂ ↦ ?_
    let T : Finset (Fin N.mincut2) :=
      S.biUnion fun e ↦ Finset.univ.filter fun i : Fin N.mincut2 ↦
        ∃ a ∈ (P i).arrows, a.2.2.1 = e
    have hT_card : T.card ≤ r := (Finset.card_biUnion_le.trans (by
      calc ∑ e ∈ S, (Finset.univ.filter fun i : Fin N.mincut2 ↦
              ∃ a ∈ (P i).arrows, a.2.2.1 = e).card
          ≤ ∑ _ ∈ S, 1 := Finset.sum_le_sum fun e _ ↦ Finset.card_le_one.mpr fun i hi j hj ↦ by
            rcases Finset.mem_filter.mp hi with ⟨_, a₁, ha₁, he₁⟩
            rcases Finset.mem_filter.mp hj with ⟨_, a₂, ha₂, he₂⟩
            exact arrow_unique_path hP_disj ha₁ ha₂ (he₁.trans he₂.symm)
        _ = S.card := by simp)).trans hS
    obtain ⟨T', hTT', hT'card⟩ := Finset.exists_superset_card_eq hT_card (by simpa using hr.le)
    let eT' : Fin r ≃ ↥T' := (Fintype.equivFinOfCardEq (by simp [hT'card])).symm
    let s : Fin r → Fin N.mincut2 := fun j ↦ (eT' j).1
    have hs_inj : Function.Injective s := Subtype.val_injective.comp eT'.injective
    let eq₁ := Equiv.ofBijective _
      (unicastLayerLinearEncode_wiretap_bijective hr α.injective hs_inj m₁)
    let eq₂ := Equiv.ofBijective _
      (unicastLayerLinearEncode_wiretap_bijective hr α.injective hs_inj m₂)
    let σ : (Fin r → A) ≃ (Fin r → A) := eq₁.trans eq₂.symm
    let eRand : (∀ v, C.Rand v) ≃ (∀ v, C.Rand v) :=
      { toFun := fun rv v ↦ if hv : v = N.source then
          (eSrcAt hv).symm (σ (eSrcAt hv (rv v))) else rv v
        invFun := fun rv v ↦ if hv : v = N.source then
          (eSrcAt hv).symm (σ.symm (eSrcAt hv (rv v))) else rv v
        left_inv := fun rv ↦ by ext v; by_cases hv : v = N.source <;> simp [hv]
        right_inv := fun rv ↦ by ext v; by_cases hv : v = N.source <;> simp [hv] }
    refine ⟨eRand, fun rv ↦ ?_⟩
    ext ⟨e, he⟩ _; simp only [WiretapCode.subsetObsRV_apply]
    by_cases hex : ∃ i : Fin N.mincut2, ∃ a ∈ (P i).arrows, a.2.2.1 = e
    · rcases hex with ⟨i, a, ha, hae⟩
      have hiT' : i ∈ T' :=
        hTT' (Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ha, hae⟩⟩)
      let j : Fin r := eT'.symm ⟨i, hiT'⟩
      have hsj : s j = i := congrArg Subtype.val (eT'.apply_symm_apply ⟨i, hiT'⟩)
      have heSrc : eSrc (eRand rv N.source) = σ (eSrc (rv N.source)) := by simp [eRand, eSrc]
      rw [hsig_some m₁ rv e i a ha hae, hsig_some m₂ (eRand rv) e i a ha hae, heSrc, ← hsj]
      change unicastLayerLinearEncode hr α m₁ (eSrc (rv N.source)) (s j) =
        (eq₂ (σ (eSrc (rv N.source)))) j
      simp [σ, eq₁]
    · rw [hsig_none m₁ rv e hex, hsig_none m₂ (eRand rv) e hex]
  have hrate : C.rate = ((N.mincut2 - r : ℕ) : ℝ) := by
    rw [C.rate_eq_of_uniform rfl]
    have hcardM : @Fintype.card C.Msg C.fintypeMsg = (Fintype.card A) ^ (N.mincut2 - r) := by
      dsimp [C]; simp
    rw [hcardM, Nat.cast_pow, Real.log_pow, Nat.cast_one, one_mul]
    have hlog_ne : Real.log (Fintype.card A : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < Fintype.card A))).ne'
    field_simp [hlog_ne]
  exact ⟨A, inferInstance, h2le, 1, one_pos, C, hNo, hcorr, hsec, hrate⟩

theorem mincut2_sub_mem_achievableRates2 (N : WiretapNetwork V E) (r : ℕ) :
    ((N.mincut2 - r : ℕ) : ℝ) ∈ N.achievableRates2 r := by
  by_cases hr : r < N.mincut2
  · exact N.mds_mem_achievableRates2 hr
  · have : N.mincut2 - r = 0 := Nat.sub_eq_zero_of_le (not_lt.mp hr)
    simp only [this, Nat.cast_zero]; exact N.zero_mem_achievableRates2 r

/-- **Operational Capacity of Formulation 2**: $C_2 = \max(\mathrm{mincut}_2 - r, 0)$. -/
theorem wiretapCapacity2_eq_mincut2_sub (N : WiretapNetwork V E) (r : ℕ) :
    N.wiretapCapacity2 r = ((N.mincut2 - r : ℕ) : ℝ) :=
  le_antisymm (N.wiretapCapacity2_le_mincut2_sub r)
    (le_csSup (N.achievableRates2_bddAbove r) (N.mincut2_sub_mem_achievableRates2 r))

/-- Lower bound on Formulation 1 capacity: $\max(\mathrm{mincut}_2 - r, 0) \le C_1$. -/
theorem mincut2_sub_le_wiretapCapacity1 (N : WiretapNetwork V E) (r : ℕ) :
    ((N.mincut2 - r : ℕ) : ℝ) ≤ N.wiretapCapacity1 r :=
  le_csSup (N.achievableRates1_bddAbove r)
    (N.achievableRates2_subset_achievableRates1 r (N.mincut2_sub_mem_achievableRates2 r))

/-- **Operational Capacity Theorem for $r$-Wiretap Networks** (`\Label{E9-2}`, `\Label{E9-2B}`). -/
theorem wiretapCapacity1_bounds (N : WiretapNetwork V E) (r : ℕ) :
    N.wiretapCapacity2 r = ((N.mincut2 - r : ℕ) : ℝ) ∧
      ((N.mincut2 - r : ℕ) : ℝ) ≤ N.wiretapCapacity1 r ∧
      N.wiretapCapacity1 r ≤ ((N.mincutCross - r : ℕ) : ℝ) :=
  ⟨N.wiretapCapacity2_eq_mincut2_sub r,
    N.mincut2_sub_le_wiretapCapacity1 r,
    N.wiretapCapacity1_le_mincutCross_sub r⟩

/-- **Special Case Equality Theorem** (cf. Corollary 1 `\Label{Cor}`): whenever
$\mathrm{mincut}_{\mathrm{cross}} = \mathrm{mincut}_2$, $C_2 = C_1 = \mathrm{mincut}_2 - r$. -/
theorem wiretapCapacity_eq_of_mincutCross_eq_mincut2 (N : WiretapNetwork V E)
    (h : N.mincutCross = N.mincut2) (r : ℕ) :
    N.wiretapCapacity2 r = N.wiretapCapacity1 r ∧
      N.wiretapCapacity1 r = ((N.mincut2 - r : ℕ) : ℝ) := by
  obtain ⟨h2, hlo, hhi⟩ := N.wiretapCapacity1_bounds r
  rw [h] at hhi
  have h1 : N.wiretapCapacity1 r = ((N.mincut2 - r : ℕ) : ℝ) := le_antisymm hhi hlo
  exact ⟨h2.trans h1.symm, h1⟩

end WiretapNetwork

end Papers.arxiv_2311_10297

end

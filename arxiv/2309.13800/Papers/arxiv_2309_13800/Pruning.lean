module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mircea Marin, Temur Kutsia, Cleo Pau,
   Mikheil Rukhaia, "Enumerating All Maximal Clique-Partitions of an Undirected Graph",
   arXiv:2309.13800, https://arxiv.org/abs/2309.13800, DOI: https://doi.org/10.4204/EPTCS.389.6.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13800.Prelims

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.TakeDrop

/-!
# Search-Tree Pruning and Incremental Detection for Maximal Clique-Partitions

This module formalizes Sections 3, 4, and 5 (together with the nested-loop check of Section 6)
of Marin, Kutsia, Pau, and Rukhaia, *Enumerating All Maximal Clique-Partitions of an Undirected
Graph* (`arXiv:2309.13800`):

1. **Section 3 (Avoiding nonmaximal clique-partitions)**:
   - `IsT1Node`: property `T1` on a search-tree node `(decs, cfg)`.
   - `InT1Tree` and `IsLeafT1Tree`: the pruned search tree `\mathbb{T}^S_{!(T1)}(G)` and its
     leaves at depth `S.length`.
   - `proposition1_no_maxCliquePartition_below_T1` and `proposition1_not_inPiMCP_below_T1`:
     no leaf descendant of a `T1`-node represents a maximal clique-partition.
   - `corollary2_leafT1Tree_eq_inPiMCP` and `corollary2_literal_counterexample`: characterization
     of `IsLeafT1Tree` as `inPiMCP` together with `IsPairwiseDisjointCfg`, plus the `P_5`
     counterexample showing why pairwise component disjointness is required.
2. **Section 4 (Avoiding repeated maximal clique-partitions)**:
   - `lemma4_exists_swap_eq_empty_of_inPiMCP` and `lemma4_exists_swap_eq_empty`: structural
     swap-and-empty property for distinct leaves representing the same maximal clique-partition.
   - `IsT2Node`, `InT12Tree`, and `IsLeafT12Tree`: property `T2` and the doubly pruned search
     tree `\mathbb{T}^S_{!(T1,T2)}(G)`.
   - `inPiMCPBang`: canonical representative subset `\Pi^!_{\mathrm{mcp}}(G)`, automatically
     satisfying `IsPairwiseDisjointCfg`.
   - `lemma5_existsUnique_inPiMCPBang`: every maximal clique-partition is represented by a
     unique configuration in `\Pi^!_{\mathrm{mcp}}(G)`.
   - `not_inPiMCPBang_below_T2` and `lemma6_leafT12Tree_eq_inPiMCPBang`: ancestor-exclusion for
     `T2`-nodes and exact equality
     `\mathrm{Leaf}(\mathbb{T}^S_{!(T1,T2)}(G)) = \Pi^!_{\mathrm{mcp}}(G)`.
   - `corollary3_existsUnique_leafT12Tree`: every maximal clique-partition is produced by a
     unique leaf of `\mathbb{T}^S_{!(T1,T2)}(G)`.
3. **Section 5 (Combined incremental detection of `T1` and `T2`)**:
   - `IsIncrementalT1OrT2` and `isT1orT2`: incremental predicate and nested-loop procedure from
     Sections 5 and 6.
   - `isIncrementalT1OrT2_iff_isT1_or_isT2` and `isT1orT2_iff_isT1_or_isT2`: full equivalence
     with `IsT1Node ∨ IsT2Node` at every step from a valid non-`T1`, non-`T2` parent.

## Main declarations

- `IsT1Node`, `InT1Tree`, `IsLeafT1Tree`, `proposition1_no_maxCliquePartition_below_T1`,
  `corollary2_leafT1Tree_eq_inPiMCP`, `corollary2_literal_counterexample`
- `lemma4_exists_swap_eq_empty`, `IsT2Node`, `InT12Tree`, `IsLeafT12Tree`, `inPiMCPBang`,
  `lemma5_existsUnique_inPiMCPBang`, `not_inPiMCPBang_below_T2`,
  `lemma6_leafT12Tree_eq_inPiMCPBang`, `corollary3_existsUnique_leafT12Tree`
- `IsIncrementalT1OrT2`, `isT1orT2`, `isIncrementalT1OrT2_iff_isT1_or_isT2`,
  `isT1orT2_iff_isT1_or_isT2`

## Source correspondence

- `FROM_Marin.tex`, Section 3 (`sect:nonmax`, Proposition `forbid2`, Corollary 2),
  Section 4 (`sect:norepeat`, Lemma `lema4`, Lemma `lema6`, Lemma `lemi3`, Corollary 3),
  Section 5 (`sect:combo`), and Section 6 (`isT1orT2`).
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2309_13800

section Helpers

variable {V : Type*}

private theorem validDecisions_take {m : ℕ} {clq : Fin m → Finset V} {vs : List V}
    {decs : List (Fin m)} (hval : ValidDecisions clq vs decs) (k : ℕ) :
    ValidDecisions clq (vs.take k) (decs.take k) := by
  rw [validDecisions_iff] at hval ⊢
  induction hval generalizing k with
  | nil => simp
  | cons hvd _ ih =>
    cases k with
    | zero => simp
    | succ k => exact List.Forall₂.cons hvd (ih k)

private theorem validDecisions_append {m : ℕ} {clq : Fin m → Finset V} {vs₁ vs₂ : List V}
    {decs₁ decs₂ : List (Fin m)} (hval₁ : ValidDecisions clq vs₁ decs₁)
    (hval₂ : ValidDecisions clq vs₂ decs₂) :
    ValidDecisions clq (vs₁ ++ vs₂) (decs₁ ++ decs₂) := by
  rw [validDecisions_iff] at hval₁ hval₂ ⊢
  induction hval₁ with
  | nil => simpa using hval₂
  | cons hvd _ ih => exact List.Forall₂.cons hvd ih

private theorem runDecisions_append_prefix [DecidableEq V] {m : ℕ} {clq : Fin m → Finset V}
    {vs₁ vs₂ : List V} {decs₁ decs₂ : List (Fin m)} (hval₁ : ValidDecisions clq vs₁ decs₁)
    (hpref_v : vs₁ <+: vs₂) (hpref_d : decs₁ <+: decs₂) :
    ∀ a : Fin m, runDecisions vs₂ decs₂ clq a ⊆ runDecisions vs₁ decs₁ clq a := by
  obtain ⟨vt, rfl⟩ := hpref_v
  obtain ⟨dt, rfl⟩ := hpref_d
  intro a
  rw [runDecisions_append hval₁.length_eq clq]
  exact runDecisions_subset vt dt (runDecisions vs₁ decs₁ clq) a

/-- If `w` is a vertex unique to maximal clique `a`, then `w` persists in component `a` along
any valid decision sequence. -/
theorem mem_runDecisions_of_cliquesOfVertex_eq_singleton [DecidableEq V] {m : ℕ}
    {clq : Fin m → Finset V} {vs : List V} {decs : List (Fin m)}
    (hval : ValidDecisions clq vs decs) {a : Fin m} {w : V}
    (hw : cliquesOfVertex clq w = {a}) :
    w ∈ runDecisions vs decs clq a := by
  have hw_init : w ∈ clq a := by
    rw [← mem_cliquesOfVertex_iff, hw]
    exact Finset.mem_singleton_self a
  suffices hgen : ∀ (cfg : Fin m → Finset V),
      w ∈ cfg a → w ∈ runDecisions vs decs cfg a from hgen clq hw_init
  rw [validDecisions_iff] at hval
  induction hval with
  | nil =>
    intro cfg hmem
    simpa [runDecisions_nil] using hmem
  | @cons v d vs' decs' hvd _ ih =>
    intro cfg hmem
    rw [runDecisions_cons]
    refine ih (applyDecision v d cfg) ?_
    rw [mem_applyDecision_iff]
    split_ifs with had
    · exact hmem
    · refine ⟨?_, hmem⟩
      intro hwv
      subst hwv
      rw [hw, Finset.mem_singleton] at hvd
      exact had hvd.symm

/-- Along any valid decision sequence, the set of maximal cliques containing component `a` of a
rigid clique index `a` is the singleton `{a}`. -/
theorem cliquesOfSet_eq_singleton_of_mem_rigid [DecidableEq V] {m : ℕ}
    {clq : Fin m → Finset V} {vs : List V} {decs : List (Fin m)}
    (hval : ValidDecisions clq vs decs) {a : Fin m} (ha : a ∈ rigidCliques clq) :
    cliquesOfSet clq (runDecisions vs decs clq a) = {a} := by
  obtain ⟨w, hw⟩ := mem_rigidCliques_iff.mp ha
  exact cliquesOfSet_eq_singleton_of_witness (runDecisions_subset vs decs clq a)
    ⟨w, mem_runDecisions_of_cliquesOfVertex_eq_singleton hval hw, hw⟩

/-- At any leaf of the unpruned search tree, every nonempty component index either appears in
the decision list or belongs to `rigidCliques`. -/
theorem isLeafSearchTree_mem_decs_or_rigid [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {m : ℕ} {clq : Fin m → Finset V} (hclq : IsMaximalCliqueEnum G clq) {S : List V}
    (hS : IsSharedVertList clq S) {decs : List (Fin m)} (hval : ValidDecisions clq S decs)
    {a : Fin m} (ha : (runDecisions S decs clq a).Nonempty) :
    a ∈ decs ∨ a ∈ rigidCliques clq := by
  obtain ⟨v, hva⟩ := ha
  by_cases hvS : v ∈ S
  · obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hvS
    have hlen := hval.length_eq
    have hinit : S[r] ∈ clq (decs[r]'(hlen ▸ hr)) := by
      rw [← mem_cliquesOfVertex_iff]
      exact (List.forall₂_iff_get.mp (validDecisions_iff.mp hval)).2 r hr (hlen ▸ hr)
    have ha_eq : a = decs[r]'(hlen ▸ hr) :=
      (mem_runDecisions_iff_of_nodup hS.1 hlen clq (r := ⟨r, hr⟩) hinit a).mp hva
    left
    rw [ha_eq]
    exact List.getElem_mem (hlen ▸ hr)
  · obtain ⟨k, hk, hkrgd⟩ := existsUnique_cliquesOfVertex_of_notMem_shared hclq hS hvS
    have hv_clq : v ∈ clq a := runDecisions_subset S decs clq a hva
    have ha_k : a = k := by
      rw [← mem_cliquesOfVertex_iff, hk, Finset.mem_singleton] at hv_clq
      exact hv_clq
    right
    exact ha_k ▸ hkrgd

end Helpers

section Section3_T1Pruning

variable {V : Type*}

/-- Property `T1` on a search-tree node `(decs, cfg)`: either some non-rigid decision index
`a ∈ decs` has `cfg a` contained in a rigid maximal clique, or two distinct decision indices
`a, b ∈ decs` have `cfg a ∪ cfg b` contained in a common maximal clique. -/
def IsT1Node {m : ℕ} (clq : Fin m → Finset V) (decs : List (Fin m)) (cfg : Fin m → Finset V) :
    Prop :=
  (∃ a ∈ decs, a ∉ rigidCliques clq ∧
    ((cliquesOfSet clq (cfg a)) ∩ rigidCliques clq).Nonempty) ∨
  (∃ a ∈ decs, ∃ b ∈ decs, a ≠ b ∧
    ((cliquesOfSet clq (cfg a)) ∩ (cliquesOfSet clq (cfg b))).Nonempty)

/-- Definitional expansion of `IsT1Node`. -/
lemma isT1Node_def {m : ℕ} (clq : Fin m → Finset V) (decs : List (Fin m))
    (cfg : Fin m → Finset V) :
    IsT1Node clq decs cfg =
      ((∃ a ∈ decs, a ∉ rigidCliques clq ∧
        ((cliquesOfSet clq (cfg a)) ∩ rigidCliques clq).Nonempty) ∨
      (∃ a ∈ decs, ∃ b ∈ decs, a ≠ b ∧
        ((cliquesOfSet clq (cfg a)) ∩ (cliquesOfSet clq (cfg b))).Nonempty)) := rfl

@[simp, grind =]
theorem isT1Node_iff {m : ℕ} {clq : Fin m → Finset V} {decs : List (Fin m)}
    {cfg : Fin m → Finset V} :
    IsT1Node clq decs cfg ↔
      (∃ a ∈ decs, a ∉ rigidCliques clq ∧
        ((cliquesOfSet clq (cfg a)) ∩ rigidCliques clq).Nonempty) ∨
      (∃ a ∈ decs, ∃ b ∈ decs, a ≠ b ∧
        ((cliquesOfSet clq (cfg a)) ∩ (cliquesOfSet clq (cfg b))).Nonempty) := Iff.rfl

/-- The root configuration (`decs = []`) is never a `T1`-node. -/
theorem not_isT1Node_nil {m : ℕ} (clq : Fin m → Finset V) (cfg : Fin m → Finset V) :
    ¬ IsT1Node clq [] cfg := by
  simp [isT1Node_iff]

/-- A configuration `cfg` belongs to the `T1`-pruned search tree `\mathbb{T}^S_{!(T1)}(G)` if
it is reached at some depth `ℓ ≤ S.length` by valid decisions `decs` such that no prefix
`k ≤ ℓ` yields a `T1`-node. -/
def InT1Tree [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V) (S : List V)
    (cfg : Fin m → Finset V) : Prop :=
  ∃ (ℓ : ℕ) (decs : List (Fin m)),
    ℓ ≤ S.length ∧ ValidDecisions clq (S.take ℓ) decs ∧
      cfg = runDecisions (S.take ℓ) decs clq ∧
      ∀ k ≤ ℓ, ¬ IsT1Node clq (decs.take k) (runDecisions (S.take k) (decs.take k) clq)

/-- Definitional expansion of `InT1Tree`. -/
lemma inT1Tree_def [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V) (S : List V)
    (cfg : Fin m → Finset V) :
    InT1Tree clq S cfg =
      ∃ (ℓ : ℕ) (decs : List (Fin m)),
        ℓ ≤ S.length ∧ ValidDecisions clq (S.take ℓ) decs ∧
          cfg = runDecisions (S.take ℓ) decs clq ∧
          ∀ k ≤ ℓ,
            ¬ IsT1Node clq (decs.take k) (runDecisions (S.take k) (decs.take k) clq) := rfl

@[simp, grind =]
theorem inT1Tree_iff [DecidableEq V] {m : ℕ} {clq : Fin m → Finset V} {S : List V}
    {cfg : Fin m → Finset V} :
    InT1Tree clq S cfg ↔
      ∃ (ℓ : ℕ) (decs : List (Fin m)),
        ℓ ≤ S.length ∧ ValidDecisions clq (S.take ℓ) decs ∧
          cfg = runDecisions (S.take ℓ) decs clq ∧
          ∀ k ≤ ℓ,
            ¬ IsT1Node clq (decs.take k) (runDecisions (S.take k) (decs.take k) clq) := Iff.rfl

/-- Every node in `\mathbb{T}^S_{!(T1)}(G)` belongs to `\mathbb{T}^S(G)`. -/
theorem InT1Tree.inSearchTree [DecidableEq V] {m : ℕ} {clq : Fin m → Finset V} {S : List V}
    {cfg : Fin m → Finset V} (h : InT1Tree clq S cfg) :
    InSearchTree clq S cfg := by
  obtain ⟨ℓ, decs, hℓ, hval, hcfg, _⟩ := h
  exact ⟨ℓ, decs, hℓ, hval, hcfg⟩

/-- A leaf configuration in `\mathbb{T}^S_{!(T1)}(G)` occurs at full depth `S.length`. -/
def IsLeafT1Tree [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V) (S : List V)
    (cfg : Fin m → Finset V) : Prop :=
  ∃ decs : List (Fin m), ValidDecisions clq S decs ∧ cfg = runDecisions S decs clq ∧
    ∀ k ≤ S.length, ¬ IsT1Node clq (decs.take k) (runDecisions (S.take k) (decs.take k) clq)

/-- Definitional expansion of `IsLeafT1Tree`. -/
lemma isLeafT1Tree_def [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V) (S : List V)
    (cfg : Fin m → Finset V) :
    IsLeafT1Tree clq S cfg =
      ∃ decs : List (Fin m), ValidDecisions clq S decs ∧ cfg = runDecisions S decs clq ∧
        ∀ k ≤ S.length,
          ¬ IsT1Node clq (decs.take k) (runDecisions (S.take k) (decs.take k) clq) := rfl

@[simp, grind =]
theorem isLeafT1Tree_iff [DecidableEq V] {m : ℕ} {clq : Fin m → Finset V} {S : List V}
    {cfg : Fin m → Finset V} :
    IsLeafT1Tree clq S cfg ↔
      ∃ decs : List (Fin m), ValidDecisions clq S decs ∧ cfg = runDecisions S decs clq ∧
        ∀ k ≤ S.length,
          ¬ IsT1Node clq (decs.take k) (runDecisions (S.take k) (decs.take k) clq) := Iff.rfl

/-- Every leaf in `\mathbb{T}^S_{!(T1)}(G)` belongs to `\mathbb{T}^S_{!(T1)}(G)`. -/
theorem IsLeafT1Tree.inT1Tree [DecidableEq V] {m : ℕ} {clq : Fin m → Finset V} {S : List V}
    {cfg : Fin m → Finset V} (h : IsLeafT1Tree clq S cfg) :
    InT1Tree clq S cfg := by
  obtain ⟨decs, hval, hcfg, hno⟩ := h
  exact ⟨S.length, decs, le_rfl, by simpa using hval, by simpa using hcfg, hno⟩

/-- Every leaf in `\mathbb{T}^S_{!(T1)}(G)` is a leaf in `\mathbb{T}^S(G)`. -/
theorem IsLeafT1Tree.isLeafSearchTree [DecidableEq V] {m : ℕ} {clq : Fin m → Finset V}
    {S : List V} {cfg : Fin m → Finset V} (h : IsLeafT1Tree clq S cfg) :
    IsLeafSearchTree clq S cfg := by
  obtain ⟨decs, hval, hcfg, _⟩ := h
  exact ⟨decs, hval, hcfg⟩

/-- Characterization of leaves of `\mathbb{T}^S_{!(T1)}(G)` as leaves of `\mathbb{T}^S(G)` that
remain in `\mathbb{T}^S_{!(T1)}(G)`. -/
theorem isLeafT1Tree_iff_isLeafSearchTree_and_inT1Tree [DecidableEq V] {m : ℕ}
    {clq : Fin m → Finset V} {S : List V} (hS : IsSharedVertList clq S)
    {cfg : Fin m → Finset V} :
    IsLeafT1Tree clq S cfg ↔ IsLeafSearchTree clq S cfg ∧ InT1Tree clq S cfg := by
  constructor
  · intro h
    exact ⟨h.isLeafSearchTree, h.inT1Tree⟩
  · rintro ⟨⟨decs₁, hval₁, hcfg₁⟩, ⟨ℓ, decs₂, hℓ, hval₂, hcfg₂, hno⟩⟩
    have hval₁' : ValidDecisions clq (S.take S.length) decs₁ := by simpa using hval₁
    have hcfg₁' : cfg = runDecisions (S.take S.length) decs₁ clq := by simpa using hcfg₁
    obtain ⟨hℓ_eq, hdecs_eq⟩ := validDecisions_runDecisions_injective hS le_rfl hℓ hval₁' hval₂
      (hcfg₁'.symm.trans hcfg₂)
    subst hℓ_eq
    subst hdecs_eq
    exact ⟨decs₁, hval₁, hcfg₁, hno⟩

/-- If a node `(decs₁, cfg₁)` at depth `ℓ₁ ≤ S.length` is a `T1`-node, then no leaf descendant
`cfg₂` below or equal to it represents a maximal clique-partition of `G`. -/
theorem proposition1_no_maxCliquePartition_below_T1 [DecidableEq V] {G : SimpleGraph V} {m : ℕ}
    {clq : Fin m → Finset V} (hclq : IsMaximalCliqueEnum G clq) {S : List V}
    (hS : IsSharedVertList clq S) {ℓ₁ : ℕ} (hℓ₁ : ℓ₁ ≤ S.length) {decs₁ : List (Fin m)}
    (hval₁ : ValidDecisions clq (S.take ℓ₁) decs₁)
    (ht1 : IsT1Node clq decs₁ (runDecisions (S.take ℓ₁) decs₁ clq))
    {decs₂ : List (Fin m)} (hval₂ : ValidDecisions clq S decs₂) (hpref : decs₁ <+: decs₂) :
    ¬ IsMaximalCliquePartition G (cfgRepr (runDecisions S decs₂ clq)) := by
  intro hmax
  let cfg₁ := runDecisions (S.take ℓ₁) decs₁ clq
  let cfg₂ := runDecisions S decs₂ clq
  have hleaf : IsLeafSearchTree clq S cfg₂ := ⟨decs₂, hval₂, rfl⟩
  have hdisj : IsPairwiseDisjointCfg cfg₂ := hleaf.isPairwiseDisjointCfg hS
  have hsub : ∀ k : Fin m, cfg₂ k ⊆ cfg₁ k :=
    runDecisions_append_prefix hval₁ (List.take_prefix ℓ₁ S) hpref
  have hval₂' : ValidDecisions clq (S.take S.length) decs₂ := by simpa using hval₂
  rcases isT1Node_iff.mp ht1 with
    ⟨a, ha_dec, ha_nrgd, b, hb⟩ | ⟨a, ha_dec, b, hb_dec, hab, p, hp⟩
  · rw [Finset.mem_inter, mem_cliquesOfSet_iff, mem_rigidCliques_iff] at hb
    obtain ⟨ha_clq_b, v, hv⟩ := hb
    have hb_rgd : b ∈ rigidCliques clq := mem_rigidCliques_iff.mpr ⟨v, hv⟩
    have hne_a : (cfg₂ a).Nonempty := by
      simpa [cfg₂] using lemma2_nonempty_of_mem_rgd_or_decisions hS hℓ₁ le_rfl hval₁ hval₂' hpref
        (Or.inr ha_dec)
    have hne_b : (cfg₂ b).Nonempty := by
      simpa [cfg₂] using lemma2_nonempty_of_mem_rgd_or_decisions hS hℓ₁ le_rfl hval₁ hval₂' hpref
        (Or.inl hb_rgd)
    have hab : a ≠ b := fun heq ↦ ha_nrgd (heq ▸ hb_rgd)
    have hneq : cfg₂ a ≠ cfg₂ b := fun heq ↦ by
      obtain ⟨x, hx⟩ := hne_a
      exact Finset.disjoint_left.mp (hdisj a b hab) hx (heq ▸ hx)
    have hunion_clq : G.IsClique ((cfg₂ a : Set V) ∪ (cfg₂ b : Set V)) := by
      have hsub_a : cfg₂ a ⊆ clq b := (hsub a).trans ha_clq_b
      have hsub_b : cfg₂ b ⊆ clq b := runDecisions_subset S decs₂ clq b
      exact ((hclq.isMaximalClique b).2.prop).subset
        (Set.union_subset (Finset.coe_subset.mpr hsub_a) (Finset.coe_subset.mpr hsub_b))
    exact hmax.2 (cfg₂ a) (mem_cfgRepr_iff.mpr ⟨hne_a, a, rfl⟩)
      (cfg₂ b) (mem_cfgRepr_iff.mpr ⟨hne_b, b, rfl⟩) hneq hunion_clq
  · rw [Finset.mem_inter, mem_cliquesOfSet_iff, mem_cliquesOfSet_iff] at hp
    obtain ⟨ha_clq_p, hb_clq_p⟩ := hp
    have hne_a : (cfg₂ a).Nonempty := by
      simpa [cfg₂] using lemma2_nonempty_of_mem_rgd_or_decisions hS hℓ₁ le_rfl hval₁ hval₂' hpref
        (Or.inr ha_dec)
    have hne_b : (cfg₂ b).Nonempty := by
      simpa [cfg₂] using lemma2_nonempty_of_mem_rgd_or_decisions hS hℓ₁ le_rfl hval₁ hval₂' hpref
        (Or.inr hb_dec)
    have hneq : cfg₂ a ≠ cfg₂ b := fun heq ↦ by
      obtain ⟨x, hx⟩ := hne_a
      exact Finset.disjoint_left.mp (hdisj a b hab) hx (heq ▸ hx)
    have hunion_clq : G.IsClique ((cfg₂ a : Set V) ∪ (cfg₂ b : Set V)) :=
      ((hclq.isMaximalClique p).2.prop).subset
        (Set.union_subset (Finset.coe_subset.mpr ((hsub a).trans ha_clq_p))
          (Finset.coe_subset.mpr ((hsub b).trans hb_clq_p)))
    exact hmax.2 (cfg₂ a) (mem_cfgRepr_iff.mpr ⟨hne_a, a, rfl⟩)
      (cfg₂ b) (mem_cfgRepr_iff.mpr ⟨hne_b, b, rfl⟩) hneq hunion_clq

/-- Variant of `proposition1_no_maxCliquePartition_below_T1` phrased in terms of `inPiMCP`. -/
theorem proposition1_not_inPiMCP_below_T1 [DecidableEq V] {G : SimpleGraph V} {m : ℕ}
    {clq : Fin m → Finset V} (hclq : IsMaximalCliqueEnum G clq) {S : List V}
    (hS : IsSharedVertList clq S) {ℓ₁ : ℕ} (hℓ₁ : ℓ₁ ≤ S.length) {decs₁ : List (Fin m)}
    (hval₁ : ValidDecisions clq (S.take ℓ₁) decs₁)
    (ht1 : IsT1Node clq decs₁ (runDecisions (S.take ℓ₁) decs₁ clq))
    {decs₂ : List (Fin m)} (hval₂ : ValidDecisions clq S decs₂) (hpref : decs₁ <+: decs₂) :
    ¬ inPiMCP G clq (runDecisions S decs₂ clq) := fun hpi ↦
  proposition1_no_maxCliquePartition_below_T1 hclq hS hℓ₁ hval₁ ht1 hval₂ hpref hpi.2

/-- Every leaf of the unpruned search tree `\mathbb{T}^S(G)` that fails to belong to
`\Pi_{\mathrm{mcp}}(G)` is itself a `T1`-node. -/
theorem isT1Node_of_isLeafSearchTree_not_inPiMCP [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {m : ℕ} {clq : Fin m → Finset V} (hclq : IsMaximalCliqueEnum G clq) {S : List V}
    (hS : IsSharedVertList clq S) {decs : List (Fin m)} (hval : ValidDecisions clq S decs)
    (hnot : ¬ inPiMCP G clq (runDecisions S decs clq)) :
    IsT1Node clq decs (runDecisions S decs clq) := by
  let cfg := runDecisions S decs clq
  have hleaf : IsLeafSearchTree clq S cfg := ⟨decs, hval, rfl⟩
  have hcp : inPiCP G clq cfg := hleaf.inPiCP hclq hS
  have hnmax : ¬ IsMaximalCliquePartition G (cfgRepr cfg) := fun hmax ↦ hnot ⟨hcp.1, hmax⟩
  rw [isMaximalCliquePartition_iff] at hnmax
  push Not at hnmax
  obtain ⟨C₁, hC₁, C₂, hC₂, hCne, hcl⟩ := hnmax hcp.2
  obtain ⟨hne₁, a, rfl⟩ := mem_cfgRepr_iff.mp hC₁
  obtain ⟨hne₂, b, rfl⟩ := mem_cfgRepr_iff.mp hC₂
  have hab : a ≠ b := fun h ↦ hCne (congrArg cfg h)
  have hunion_ne : (cfg a ∪ cfg b).Nonempty := hne₁.mono Finset.subset_union_left
  have hp_ex : (cliquesOfSet clq (cfg a ∪ cfg b)).Nonempty :=
    (isClique_iff_cliquesOfSet_nonempty hclq hunion_ne).mp (by simpa [Finset.coe_union] using hcl)
  obtain ⟨p, hp⟩ := hp_ex
  rw [mem_cliquesOfSet_iff, Finset.union_subset_iff] at hp
  obtain ⟨hpa, hpb⟩ := hp
  have hp_a : p ∈ cliquesOfSet clq (cfg a) := mem_cliquesOfSet_iff.mpr hpa
  have hp_b : p ∈ cliquesOfSet clq (cfg b) := mem_cliquesOfSet_iff.mpr hpb
  have ha_or := isLeafSearchTree_mem_decs_or_rigid hclq hS hval hne₁
  have hb_or := isLeafSearchTree_mem_decs_or_rigid hclq hS hval hne₂
  by_cases ha_rgd : a ∈ rigidCliques clq <;> by_cases hb_rgd : b ∈ rigidCliques clq
  · have hsing_a := cliquesOfSet_eq_singleton_of_mem_rigid hval ha_rgd
    have hsing_b := cliquesOfSet_eq_singleton_of_mem_rigid hval hb_rgd
    rw [hsing_a, Finset.mem_singleton] at hp_a
    rw [hsing_b, Finset.mem_singleton] at hp_b
    exact False.elim (hab (hp_a.symm.trans hp_b))
  · have hb_dec : b ∈ decs := hb_or.resolve_right hb_rgd
    have hsing_a := cliquesOfSet_eq_singleton_of_mem_rigid hval ha_rgd
    rw [hsing_a, Finset.mem_singleton] at hp_a
    exact Or.inl ⟨b, hb_dec, hb_rgd, a, Finset.mem_inter.mpr ⟨hp_a ▸ hp_b, ha_rgd⟩⟩
  · have ha_dec : a ∈ decs := ha_or.resolve_right ha_rgd
    have hsing_b := cliquesOfSet_eq_singleton_of_mem_rigid hval hb_rgd
    rw [hsing_b, Finset.mem_singleton] at hp_b
    exact Or.inl ⟨a, ha_dec, ha_rgd, b, Finset.mem_inter.mpr ⟨hp_b ▸ hp_a, hb_rgd⟩⟩
  · have ha_dec : a ∈ decs := ha_or.resolve_right ha_rgd
    have hb_dec : b ∈ decs := hb_or.resolve_right hb_rgd
    right
    exact ⟨a, ha_dec, b, hb_dec, hab, p, Finset.mem_inter.mpr ⟨hp_a, hp_b⟩⟩

/-- Leaves of the `T1`-pruned search tree `\mathbb{T}^S_{!(T1)}(G)` coincide exactly with the
configurations in `\Pi_{\mathrm{mcp}}(G)` having pairwise disjoint components. -/
theorem corollary2_leafT1Tree_eq_inPiMCP [Finite V] [DecidableEq V] {G : SimpleGraph V} {m : ℕ}
    {clq : Fin m → Finset V} (hclq : IsMaximalCliqueEnum G clq) {S : List V}
    (hS : IsSharedVertList clq S) {cfg : Fin m → Finset V} :
    IsLeafT1Tree clq S cfg ↔ inPiMCP G clq cfg ∧ IsPairwiseDisjointCfg cfg := by
  constructor
  · intro hleaf
    have hsearch : IsLeafSearchTree clq S cfg := hleaf.isLeafSearchTree
    have hdisj : IsPairwiseDisjointCfg cfg := hsearch.isPairwiseDisjointCfg hS
    refine ⟨?_, hdisj⟩
    by_contra hnot
    obtain ⟨decs, hval, rfl, hno⟩ := hleaf
    have htake_d : decs.take S.length = decs := List.take_of_length_le hval.length_eq.symm.le
    exact hno S.length le_rfl (by
      simpa [htake_d] using isT1Node_of_isLeafSearchTree_not_inPiMCP hclq hS hval hnot)
  · rintro ⟨hpi, hdisj⟩
    obtain ⟨decs, hval, rfl⟩ := lemma3_inPiMCP_subset_leafSearchTree hclq hS hpi hdisj
    refine ⟨decs, hval, rfl, fun k hk ht1 ↦ ?_⟩
    have hval_k : ValidDecisions clq (S.take k) (decs.take k) := validDecisions_take hval k
    exact proposition1_not_inPiMCP_below_T1 hclq hS hk hval_k ht1 hval (List.take_prefix k decs)
      hpi

/-- Counterexample on the 5-vertex path graph `P_5` showing that dropping pairwise component
disjointness breaks the literal equality
`\mathrm{Leaf}(\mathbb{T}^S_{!(T1)}(G)) = \Pi_{\mathrm{mcp}}(G)`. -/
theorem corollary2_literal_counterexample :
    ∃ (m : ℕ) (G : SimpleGraph (Fin 5)) (clq : Fin m → Finset (Fin 5))
      (S : List (Fin 5)) (cfg : Fin m → Finset (Fin 5)),
      IsMaximalCliqueEnum G clq ∧ IsSharedVertList clq S ∧
        inPiMCP G clq cfg ∧ ¬ IsLeafT1Tree clq S cfg := by
  obtain ⟨m, G, clq, S, cfg, hclq, hS, hpi, hnot⟩ := lemma3_literal_counterexample
  exact ⟨m, G, clq, S, cfg, hclq, hS, hpi, fun hleaf ↦ hnot hleaf.isLeafSearchTree⟩

end Section3_T1Pruning

section Section4_T2Pruning

variable {V : Type*}

private lemma swap_empty_aux [DecidableEq V] {G : SimpleGraph V} {m : ℕ}
    {clq cfg cfg' : Fin m → Finset V} (hclq : IsMaximalCliqueEnum G clq)
    (hpi : inPiMCP G clq cfg) (hpi' : inPiMCP G clq cfg')
    (hdisj : IsPairwiseDisjointCfg cfg) (hdisj' : IsPairwiseDisjointCfg cfg')
    {j i : Fin m} (hji : j ≠ i) (heq : cfg i = cfg' j) (hne : (cfg i).Nonempty) :
    cfg' i = ∅ ∧ cfg j = ∅ := by
  have hne' : (cfg' j).Nonempty := heq ▸ hne
  constructor
  · by_contra hne_ci'
    have hci'_ne : (cfg' i).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne_ci'
    have hneq' : cfg' i ≠ cfg' j := fun h ↦ by
      obtain ⟨x, hx⟩ := hci'_ne
      exact Finset.disjoint_left.mp (hdisj' i j hji.symm) hx (h ▸ hx)
    have hclq' : G.IsClique ((cfg' i : Set V) ∪ (cfg' j : Set V)) :=
      ((hclq.isMaximalClique i).2.prop).subset
        (Set.union_subset (Finset.coe_subset.mpr (hpi'.1.2.2 i))
          (Finset.coe_subset.mpr (heq ▸ hpi.1.2.2 i)))
    exact hpi'.2.2 (cfg' i) (mem_cfgRepr_iff.mpr ⟨hci'_ne, i, rfl⟩)
      (cfg' j) (mem_cfgRepr_iff.mpr ⟨hne', j, rfl⟩) hneq' hclq'
  · by_contra hne_cj
    have hcj_ne : (cfg j).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne_cj
    have hneq : cfg j ≠ cfg i := fun h ↦ by
      obtain ⟨x, hx⟩ := hcj_ne
      exact Finset.disjoint_left.mp (hdisj j i hji) hx (h ▸ hx)
    have hclq_j : G.IsClique ((cfg j : Set V) ∪ (cfg i : Set V)) :=
      ((hclq.isMaximalClique j).2.prop).subset
        (Set.union_subset (Finset.coe_subset.mpr (hpi.1.2.2 j))
          (Finset.coe_subset.mpr (heq.symm ▸ hpi'.1.2.2 j)))
    exact hpi.2.2 (cfg j) (mem_cfgRepr_iff.mpr ⟨hcj_ne, j, rfl⟩)
      (cfg i) (mem_cfgRepr_iff.mpr ⟨hne, i, rfl⟩) hneq hclq_j

/-- If two distinct configurations with pairwise disjoint components lie in `\Pi_{\mathrm{mcp}}(G)`
and have equal `cfgRepr`, then some nonempty component `cfg i = cfg' j` swaps with empty
components `cfg' i = ∅ = cfg j` for `j ≠ i`. -/
theorem lemma4_exists_swap_eq_empty_of_inPiMCP [DecidableEq V] {G : SimpleGraph V} {m : ℕ}
    {clq cfg cfg' : Fin m → Finset V} (hclq : IsMaximalCliqueEnum G clq)
    (hpi : inPiMCP G clq cfg) (hpi' : inPiMCP G clq cfg')
    (hdisj : IsPairwiseDisjointCfg cfg) (hdisj' : IsPairwiseDisjointCfg cfg')
    (hne : cfg ≠ cfg') (hrepr : cfgRepr cfg = cfgRepr cfg') :
    ∃ j i : Fin m, j ≠ i ∧ cfg i = cfg' j ∧ (cfg i).Nonempty ∧ cfg' i = ∅ ∧ cfg j = ∅ := by
  have hk_ex : ∃ k : Fin m, cfg k ≠ cfg' k := by
    by_contra! hall
    exact hne (funext hall)
  obtain ⟨k, hk⟩ := hk_ex
  by_cases hkne : (cfg k).Nonempty
  · have hk_mem : cfg k ∈ cfgRepr cfg' := hrepr ▸ mem_cfgRepr_iff.mpr ⟨hkne, k, rfl⟩
    obtain ⟨_, j, hj⟩ := mem_cfgRepr_iff.mp hk_mem
    have hjk : j ≠ k := fun heq ↦ hk (hj.symm.trans (congrArg cfg' heq))
    obtain ⟨hci', hcj⟩ := swap_empty_aux hclq hpi hpi' hdisj hdisj' hjk hj.symm hkne
    exact ⟨j, k, hjk, hj.symm, hkne, hci', hcj⟩
  · have hkne' : (cfg' k).Nonempty := by
      by_contra hnot
      exact hk ((Finset.not_nonempty_iff_eq_empty.mp hkne).trans
        (Finset.not_nonempty_iff_eq_empty.mp hnot).symm)
    have hk_mem : cfg' k ∈ cfgRepr cfg := hrepr.symm ▸ mem_cfgRepr_iff.mpr ⟨hkne', k, rfl⟩
    obtain ⟨_, i, hi⟩ := mem_cfgRepr_iff.mp hk_mem
    have hki : k ≠ i := fun heq ↦ hk ((congrArg cfg heq).trans hi)
    have hine : (cfg i).Nonempty := hi.symm ▸ hkne'
    obtain ⟨hci', hck⟩ := swap_empty_aux hclq hpi hpi' hdisj hdisj' hki hi hine
    exact ⟨k, i, hki, hi, hine, hci', hck⟩

/-- For distinct leaves of `\mathbb{T}^S_{!(T1)}(G)` representing the same maximal
clique-partition, some nonempty component `cfg i = cfg' j` swaps with empty components
`cfg' i = ∅ = cfg j` (`j ≠ i`). -/
theorem lemma4_exists_swap_eq_empty [Finite V] [DecidableEq V] {G : SimpleGraph V} {m : ℕ}
    {clq : Fin m → Finset V} (hclq : IsMaximalCliqueEnum G clq) {S : List V}
    (hS : IsSharedVertList clq S) {cfg cfg' : Fin m → Finset V}
    (hcfg : IsLeafT1Tree clq S cfg) (hcfg' : IsLeafT1Tree clq S cfg')
    (hne : cfg ≠ cfg') (hrepr : cfgRepr cfg = cfgRepr cfg') :
    ∃ j i : Fin m, j ≠ i ∧ cfg i = cfg' j ∧ (cfg i).Nonempty ∧ cfg' i = ∅ ∧ cfg j = ∅ := by
  obtain ⟨hpi, hdisj⟩ := (corollary2_leafT1Tree_eq_inPiMCP hclq hS).mp hcfg
  obtain ⟨hpi', hdisj'⟩ := (corollary2_leafT1Tree_eq_inPiMCP hclq hS).mp hcfg'
  exact lemma4_exists_swap_eq_empty_of_inPiMCP hclq hpi hpi' hdisj hdisj' hne hrepr

/-- Property `T2` on a search-tree node `(decs, cfg)`: some non-rigid decision index
`j ∈ decs` has `cfg j ⊆ clq i` for some larger index `i > j`. -/
def IsT2Node {m : ℕ} (clq : Fin m → Finset V) (decs : List (Fin m)) (cfg : Fin m → Finset V) :
    Prop :=
  ∃ j ∈ decs, j ∉ rigidCliques clq ∧ ∃ i : Fin m, j < i ∧ i ∈ cliquesOfSet clq (cfg j)

/-- Definitional expansion of `IsT2Node`. -/
lemma isT2Node_def {m : ℕ} (clq : Fin m → Finset V) (decs : List (Fin m))
    (cfg : Fin m → Finset V) :
    IsT2Node clq decs cfg =
      (∃ j ∈ decs, j ∉ rigidCliques clq ∧ ∃ i : Fin m, j < i ∧ i ∈ cliquesOfSet clq (cfg j)) :=
  rfl

@[simp, grind =]
theorem isT2Node_iff {m : ℕ} {clq : Fin m → Finset V} {decs : List (Fin m)}
    {cfg : Fin m → Finset V} :
    IsT2Node clq decs cfg ↔
      ∃ j ∈ decs, j ∉ rigidCliques clq ∧ ∃ i : Fin m, j < i ∧ i ∈ cliquesOfSet clq (cfg j) :=
  Iff.rfl

/-- The root configuration (`decs = []`) is never a `T2`-node. -/
theorem not_isT2Node_nil {m : ℕ} (clq : Fin m → Finset V) (cfg : Fin m → Finset V) :
    ¬ IsT2Node clq [] cfg := by
  simp [isT2Node_iff]

/-- A configuration `cfg` belongs to the doubly pruned search tree `\mathbb{T}^S_{!(T1,T2)}(G)`
if it is reached at some depth `ℓ ≤ S.length` by valid decisions `decs` such that no prefix
`k ≤ ℓ` yields a `T1`-node or a `T2`-node. -/
def InT12Tree [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V) (S : List V)
    (cfg : Fin m → Finset V) : Prop :=
  ∃ (ℓ : ℕ) (decs : List (Fin m)),
    ℓ ≤ S.length ∧ ValidDecisions clq (S.take ℓ) decs ∧
      cfg = runDecisions (S.take ℓ) decs clq ∧
      ∀ k ≤ ℓ,
        ¬ IsT1Node clq (decs.take k) (runDecisions (S.take k) (decs.take k) clq) ∧
        ¬ IsT2Node clq (decs.take k) (runDecisions (S.take k) (decs.take k) clq)

/-- Definitional expansion of `InT12Tree`. -/
lemma inT12Tree_def [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V) (S : List V)
    (cfg : Fin m → Finset V) :
    InT12Tree clq S cfg =
      ∃ (ℓ : ℕ) (decs : List (Fin m)),
        ℓ ≤ S.length ∧ ValidDecisions clq (S.take ℓ) decs ∧
          cfg = runDecisions (S.take ℓ) decs clq ∧
          ∀ k ≤ ℓ,
            ¬ IsT1Node clq (decs.take k) (runDecisions (S.take k) (decs.take k) clq) ∧
            ¬ IsT2Node clq (decs.take k) (runDecisions (S.take k) (decs.take k) clq) := rfl

@[simp, grind =]
theorem inT12Tree_iff [DecidableEq V] {m : ℕ} {clq : Fin m → Finset V} {S : List V}
    {cfg : Fin m → Finset V} :
    InT12Tree clq S cfg ↔
      ∃ (ℓ : ℕ) (decs : List (Fin m)),
        ℓ ≤ S.length ∧ ValidDecisions clq (S.take ℓ) decs ∧
          cfg = runDecisions (S.take ℓ) decs clq ∧
          ∀ k ≤ ℓ,
            ¬ IsT1Node clq (decs.take k) (runDecisions (S.take k) (decs.take k) clq) ∧
            ¬ IsT2Node clq (decs.take k) (runDecisions (S.take k) (decs.take k) clq) := Iff.rfl

/-- Every node in `\mathbb{T}^S_{!(T1,T2)}(G)` belongs to `\mathbb{T}^S_{!(T1)}(G)`. -/
theorem InT12Tree.inT1Tree [DecidableEq V] {m : ℕ} {clq : Fin m → Finset V} {S : List V}
    {cfg : Fin m → Finset V} (h : InT12Tree clq S cfg) :
    InT1Tree clq S cfg := by
  obtain ⟨ℓ, decs, hℓ, hval, hcfg, hno⟩ := h
  exact ⟨ℓ, decs, hℓ, hval, hcfg, fun k hk ↦ (hno k hk).1⟩

/-- Every node in `\mathbb{T}^S_{!(T1,T2)}(G)` belongs to `\mathbb{T}^S(G)`. -/
theorem InT12Tree.inSearchTree [DecidableEq V] {m : ℕ} {clq : Fin m → Finset V} {S : List V}
    {cfg : Fin m → Finset V} (h : InT12Tree clq S cfg) :
    InSearchTree clq S cfg :=
  h.inT1Tree.inSearchTree

/-- A leaf configuration in `\mathbb{T}^S_{!(T1,T2)}(G)` occurs at full depth `S.length`. -/
def IsLeafT12Tree [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V) (S : List V)
    (cfg : Fin m → Finset V) : Prop :=
  ∃ decs : List (Fin m), ValidDecisions clq S decs ∧ cfg = runDecisions S decs clq ∧
    ∀ k ≤ S.length,
      ¬ IsT1Node clq (decs.take k) (runDecisions (S.take k) (decs.take k) clq) ∧
      ¬ IsT2Node clq (decs.take k) (runDecisions (S.take k) (decs.take k) clq)

/-- Definitional expansion of `IsLeafT12Tree`. -/
lemma isLeafT12Tree_def [DecidableEq V] {m : ℕ} (clq : Fin m → Finset V) (S : List V)
    (cfg : Fin m → Finset V) :
    IsLeafT12Tree clq S cfg =
      ∃ decs : List (Fin m), ValidDecisions clq S decs ∧ cfg = runDecisions S decs clq ∧
        ∀ k ≤ S.length,
          ¬ IsT1Node clq (decs.take k) (runDecisions (S.take k) (decs.take k) clq) ∧
          ¬ IsT2Node clq (decs.take k) (runDecisions (S.take k) (decs.take k) clq) := rfl

@[simp, grind =]
theorem isLeafT12Tree_iff [DecidableEq V] {m : ℕ} {clq : Fin m → Finset V} {S : List V}
    {cfg : Fin m → Finset V} :
    IsLeafT12Tree clq S cfg ↔
      ∃ decs : List (Fin m), ValidDecisions clq S decs ∧ cfg = runDecisions S decs clq ∧
        ∀ k ≤ S.length,
          ¬ IsT1Node clq (decs.take k) (runDecisions (S.take k) (decs.take k) clq) ∧
          ¬ IsT2Node clq (decs.take k) (runDecisions (S.take k) (decs.take k) clq) := Iff.rfl

/-- Every leaf in `\mathbb{T}^S_{!(T1,T2)}(G)` belongs to `\mathbb{T}^S_{!(T1,T2)}(G)`. -/
theorem IsLeafT12Tree.inT12Tree [DecidableEq V] {m : ℕ} {clq : Fin m → Finset V} {S : List V}
    {cfg : Fin m → Finset V} (h : IsLeafT12Tree clq S cfg) :
    InT12Tree clq S cfg := by
  obtain ⟨decs, hval, hcfg, hno⟩ := h
  exact ⟨S.length, decs, le_rfl, by simpa using hval, by simpa using hcfg, hno⟩

/-- Every leaf in `\mathbb{T}^S_{!(T1,T2)}(G)` is a leaf in `\mathbb{T}^S_{!(T1)}(G)`. -/
theorem IsLeafT12Tree.isLeafT1Tree [DecidableEq V] {m : ℕ} {clq : Fin m → Finset V} {S : List V}
    {cfg : Fin m → Finset V} (h : IsLeafT12Tree clq S cfg) :
    IsLeafT1Tree clq S cfg := by
  obtain ⟨decs, hval, hcfg, hno⟩ := h
  exact ⟨decs, hval, hcfg, fun k hk ↦ (hno k hk).1⟩

/-- Every leaf in `\mathbb{T}^S_{!(T1,T2)}(G)` is a leaf in `\mathbb{T}^S(G)`. -/
theorem IsLeafT12Tree.isLeafSearchTree [DecidableEq V] {m : ℕ} {clq : Fin m → Finset V}
    {S : List V} {cfg : Fin m → Finset V} (h : IsLeafT12Tree clq S cfg) :
    IsLeafSearchTree clq S cfg :=
  h.isLeafT1Tree.isLeafSearchTree

/-- Characterization of leaves of `\mathbb{T}^S_{!(T1,T2)}(G)` as leaves of `\mathbb{T}^S(G)`
that remain in `\mathbb{T}^S_{!(T1,T2)}(G)`. -/
theorem isLeafT12Tree_iff_isLeafSearchTree_and_inT12Tree [DecidableEq V] {m : ℕ}
    {clq : Fin m → Finset V} {S : List V} (hS : IsSharedVertList clq S)
    {cfg : Fin m → Finset V} :
    IsLeafT12Tree clq S cfg ↔ IsLeafSearchTree clq S cfg ∧ InT12Tree clq S cfg := by
  constructor
  · intro h
    exact ⟨h.isLeafSearchTree, h.inT12Tree⟩
  · rintro ⟨⟨decs₁, hval₁, hcfg₁⟩, ⟨ℓ, decs₂, hℓ, hval₂, hcfg₂, hno⟩⟩
    have hval₁' : ValidDecisions clq (S.take S.length) decs₁ := by simpa using hval₁
    have hcfg₁' : cfg = runDecisions (S.take S.length) decs₁ clq := by simpa using hcfg₁
    obtain ⟨hℓ_eq, hdecs_eq⟩ := validDecisions_runDecisions_injective hS le_rfl hℓ hval₁' hval₂
      (hcfg₁'.symm.trans hcfg₂)
    subst hℓ_eq
    subst hdecs_eq
    exact ⟨decs₁, hval₁, hcfg₁, hno⟩

/-- Canonical representative set `\Pi^!_{\mathrm{mcp}}(G)` of configurations in
`\Pi_{\mathrm{mcp}}(G)` whose nonempty components `cfg j` are not contained in any `clq i` with
`j < i`. -/
def inPiMCPBang [DecidableEq V] (G : SimpleGraph V) {m : ℕ} (clq cfg : Fin m → Finset V) :
    Prop :=
  inPiMCP G clq cfg ∧ ∀ j i : Fin m, j < i → (cfg j).Nonempty → i ∉ cliquesOfSet clq (cfg j)

/-- Definitional expansion of `inPiMCPBang`. -/
lemma inPiMCPBang_def [DecidableEq V] (G : SimpleGraph V) {m : ℕ} (clq cfg : Fin m → Finset V) :
    inPiMCPBang G clq cfg =
      (inPiMCP G clq cfg ∧
        ∀ j i : Fin m, j < i → (cfg j).Nonempty → i ∉ cliquesOfSet clq (cfg j)) := rfl

@[simp, grind =]
theorem inPiMCPBang_iff [DecidableEq V] {G : SimpleGraph V} {m : ℕ} {clq cfg : Fin m → Finset V} :
    inPiMCPBang G clq cfg ↔
      inPiMCP G clq cfg ∧
        ∀ j i : Fin m, j < i → (cfg j).Nonempty → i ∉ cliquesOfSet clq (cfg j) := Iff.rfl

/-- Every configuration in `\Pi^!_{\mathrm{mcp}}(G)` automatically has pairwise disjoint
components across indices `Fin m`. -/
theorem inPiMCPBang.isPairwiseDisjointCfg [DecidableEq V] {G : SimpleGraph V} {m : ℕ}
    {clq cfg : Fin m → Finset V} (h : inPiMCPBang G clq cfg) :
    IsPairwiseDisjointCfg cfg := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro v hvi hvj
  have hne_i : (cfg i).Nonempty := ⟨v, hvi⟩
  have hne_j : (cfg j).Nonempty := ⟨v, hvj⟩
  have heq : cfg i = cfg j := by
    by_contra hCne
    have hdisj := h.1.2.1.2 (mem_cfgRepr_iff.mpr ⟨hne_i, i, rfl⟩)
      (mem_cfgRepr_iff.mpr ⟨hne_j, j, rfl⟩) hCne
    exact Finset.disjoint_left.mp hdisj hvi hvj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact h.2 i j hlt hne_i (mem_cliquesOfSet_iff.mpr (heq ▸ h.1.1.2.2 j))
  · exact h.2 j i hgt hne_j (mem_cliquesOfSet_iff.mpr (heq.symm ▸ h.1.1.2.2 i))

/-- Every maximal clique-partition of `G` is represented by a unique configuration in
`\Pi^!_{\mathrm{mcp}}(G)`. -/
theorem lemma5_existsUnique_inPiMCPBang [Finite V] [DecidableEq V] {G : SimpleGraph V} {m : ℕ}
    {clq : Fin m → Finset V} (hclq : IsMaximalCliqueEnum G clq) {P : Finset (Finset V)}
    (hP : IsMaximalCliquePartition G P) :
    ∃! cfg : Fin m → Finset V, inPiMCPBang G clq cfg ∧ cfgRepr cfg = P := by
  classical
  let weight (c : Fin m → Finset V) : ℕ := ∑ k : Fin m, if c k = ∅ then k.val else 0
  have hex : ∀ (n : ℕ) (cfg : Fin m → Finset V),
      weight cfg = n → inPiMCP G clq cfg → IsPairwiseDisjointCfg cfg → cfgRepr cfg = P →
        ∃ cfg' : Fin m → Finset V, inPiMCPBang G clq cfg' ∧ cfgRepr cfg' = P := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro cfg hn hpi hdisj hrepr
      by_cases hcond : ∀ j i : Fin m, j < i → (cfg j).Nonempty → i ∉ cliquesOfSet clq (cfg j)
      · exact ⟨cfg, ⟨hpi, hcond⟩, hrepr⟩
      · push Not at hcond
        obtain ⟨j, i, hji, hj_ne, hi_mem⟩ := hcond
        have hji_ne : j ≠ i := ne_of_lt hji
        have hi_empty : cfg i = ∅ := by
          by_contra hci_ne
          have hci : (cfg i).Nonempty := Finset.nonempty_iff_ne_empty.mpr hci_ne
          have hneq : cfg j ≠ cfg i := fun heq ↦ by
            obtain ⟨x, hx⟩ := hj_ne
            exact Finset.disjoint_left.mp (hdisj j i hji_ne) hx (heq ▸ hx)
          have hcl_union : G.IsClique ((cfg j : Set V) ∪ (cfg i : Set V)) :=
            ((hclq.isMaximalClique i).2.prop).subset
              (Set.union_subset (Finset.coe_subset.mpr (mem_cliquesOfSet_iff.mp hi_mem))
                (Finset.coe_subset.mpr (hpi.1.2.2 i)))
          exact hpi.2.2 (cfg j) (mem_cfgRepr_iff.mpr ⟨hj_ne, j, rfl⟩)
            (cfg i) (mem_cfgRepr_iff.mpr ⟨hci, i, rfl⟩) hneq hcl_union
        let cfg' : Fin m → Finset V := fun k ↦
          if k = i then cfg j else if k = j then ∅ else cfg k
        have hcfg'_i : cfg' i = cfg j := by simp [cfg']
        have hcfg'_j : cfg' j = ∅ := by simp [cfg', hji_ne]
        have hcfg'_other : ∀ k : Fin m, k ≠ i → k ≠ j → cfg' k = cfg k := fun k hki hkj ↦ by
          simp [cfg', hki, hkj]
        have hrepr' : cfgRepr cfg' = cfgRepr cfg := by
          ext C
          simp only [mem_cfgRepr_iff]
          constructor
          · rintro ⟨hCne, k, rfl⟩
            by_cases hki : k = i
            · exact ⟨hCne, j, by simp [hki, hcfg'_i]⟩
            · by_cases hkj : k = j
              · rw [hkj, hcfg'_j] at hCne
                exact False.elim (hCne.ne_empty rfl)
              · exact ⟨hCne, k, (hcfg'_other k hki hkj).symm⟩
          · rintro ⟨hCne, k, rfl⟩
            by_cases hki : k = i
            · rw [hki, hi_empty] at hCne
              exact False.elim (hCne.ne_empty rfl)
            · by_cases hkj : k = j
              · exact ⟨hCne, i, by simp [hkj, hcfg'_i]⟩
              · exact ⟨hCne, k, hcfg'_other k hki hkj⟩
        have hconfig' : IsConfiguration G clq cfg' := by
          refine ⟨fun k ↦ ?_, fun v ↦ ?_, fun k ↦ ?_⟩
          · by_cases hki : k = i
            · rw [hki, hcfg'_i]
              exact hpi.1.1 j
            · by_cases hkj : k = j
              · rw [hkj, hcfg'_j]
                exact Or.inl rfl
              · rw [hcfg'_other k hki hkj]
                exact hpi.1.1 k
          · obtain ⟨k, hvk⟩ := hpi.1.2.1 v
            by_cases hki : k = i
            · rw [hki, hi_empty] at hvk
              simp at hvk
            · by_cases hkj : k = j
              · exact ⟨i, hcfg'_i.symm ▸ hkj ▸ hvk⟩
              · exact ⟨k, (hcfg'_other k hki hkj).symm ▸ hvk⟩
          · by_cases hki : k = i
            · rw [hki, hcfg'_i]
              exact mem_cliquesOfSet_iff.mp hi_mem
            · by_cases hkj : k = j
              · rw [hkj, hcfg'_j]
                exact Finset.empty_subset _
              · rw [hcfg'_other k hki hkj]
                exact hpi.1.2.2 k
        have hpi' : inPiMCP G clq cfg' := ⟨hconfig', hrepr'.symm ▸ hpi.2⟩
        have hdisj' : IsPairwiseDisjointCfg cfg' := by
          intro a b hab
          by_cases hai : a = i <;> by_cases hbi : b = i
          · exact False.elim (hab (hai.trans hbi.symm))
          · subst hai
            rw [hcfg'_i]
            by_cases hbj : b = j
            · rw [hbj, hcfg'_j]; exact Finset.disjoint_empty_right _
            · rw [hcfg'_other b hbi hbj]; exact hdisj j b (fun h ↦ hbj h.symm)
          · subst hbi
            rw [hcfg'_i]
            by_cases haj : a = j
            · rw [haj, hcfg'_j]; exact Finset.disjoint_empty_left _
            · rw [hcfg'_other a hai haj]; exact hdisj a j haj
          · by_cases haj : a = j
            · rw [haj, hcfg'_j]; exact Finset.disjoint_empty_left _
            · by_cases hbj : b = j
              · rw [hbj, hcfg'_j]; exact Finset.disjoint_empty_right _
              · rw [hcfg'_other a hai haj, hcfg'_other b hbi hbj]
                exact hdisj a b hab
        have hdrop : weight cfg' < n := by
          rw [← hn]
          let f (c : Fin m → Finset V) (k : Fin m) : ℕ := if c k = ∅ then k.val else 0
          have hsum : ∀ c : Fin m → Finset V,
              weight c = f c i + f c j + ∑ k ∈ (Finset.univ.erase i).erase j, f c k := by
            intro c
            change ∑ k : Fin m, f c k = _
            rw [← Finset.add_sum_erase Finset.univ (f c) (Finset.mem_univ i)]
            rw [← Finset.add_sum_erase (Finset.univ.erase i) (f c)
              (Finset.mem_erase.mpr ⟨hji_ne, Finset.mem_univ j⟩)]
            omega
          have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, f cfg' k =
              ∑ k ∈ (Finset.univ.erase i).erase j, f cfg k := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [Finset.mem_erase, Finset.mem_erase] at hk
            simp [f, hcfg'_other k hk.2.1 hk.1]
          have hfi : f cfg i = i.val := by simp [f, hi_empty]
          have hfj : f cfg j = 0 := by simp [f, hj_ne.ne_empty]
          have hfi' : f cfg' i = 0 := by simp [f, hcfg'_i, hj_ne.ne_empty]
          have hfj' : f cfg' j = j.val := by simp [f, hcfg'_j]
          have hval_lt : j.val < i.val := hji
          rw [hsum cfg', hsum cfg, hrest, hfi, hfj, hfi', hfj']
          omega
        exact ih (weight cfg') hdrop cfg' rfl hpi' hdisj' (hrepr'.trans hrepr)
  obtain ⟨cfg₀, hpi₀, hdisj₀, hrepr₀⟩ :=
    lemma1_exists_repr_eq_of_isMaximalCliquePartition hclq hP
  obtain ⟨cfg', hbang, hrepr'⟩ := hex (weight cfg₀) cfg₀ rfl hpi₀ hdisj₀ hrepr₀
  refine ⟨cfg', ⟨hbang, hrepr'⟩, fun cfg₂ ⟨hbang₂, hrepr₂⟩ ↦ ?_⟩
  by_contra hne
  obtain ⟨j, i, hji_ne, heq, hne_i, hci', hcj⟩ :=
    lemma4_exists_swap_eq_empty_of_inPiMCP hclq hbang.1 hbang₂.1
      hbang.isPairwiseDisjointCfg hbang₂.isPairwiseDisjointCfg (Ne.symm hne)
        (hrepr'.trans hrepr₂.symm)
  rcases lt_or_gt_of_ne hji_ne with hji | hij
  · have hne_j' : (cfg₂ j).Nonempty := heq ▸ hne_i
    exact hbang₂.2 j i hji hne_j' (mem_cliquesOfSet_iff.mpr (heq ▸ hbang.1.1.2.2 i))
  · exact hbang.2 i j hij hne_i (mem_cliquesOfSet_iff.mpr (heq.trans_subset (hbang₂.1.1.2.2 j)))

/-- No leaf descendant of a `T2`-node belongs to `\Pi^!_{\mathrm{mcp}}(G)`. -/
theorem not_inPiMCPBang_below_T2 [DecidableEq V] {G : SimpleGraph V} {m : ℕ}
    {clq : Fin m → Finset V} {S : List V} (hS : IsSharedVertList clq S) {ℓ₁ : ℕ}
    (hℓ₁ : ℓ₁ ≤ S.length) {decs₁ : List (Fin m)} (hval₁ : ValidDecisions clq (S.take ℓ₁) decs₁)
    (ht2 : IsT2Node clq decs₁ (runDecisions (S.take ℓ₁) decs₁ clq))
    {decs₂ : List (Fin m)} (hval₂ : ValidDecisions clq S decs₂) (hpref : decs₁ <+: decs₂) :
    ¬ inPiMCPBang G clq (runDecisions S decs₂ clq) := by
  intro hbang
  obtain ⟨j, hj_dec, _, i, hji, hi_mem⟩ := isT2Node_iff.mp ht2
  have hval₂' : ValidDecisions clq (S.take S.length) decs₂ := by simpa using hval₂
  have hne_j : (runDecisions S decs₂ clq j).Nonempty := by
    simpa using lemma2_nonempty_of_mem_rgd_or_decisions hS hℓ₁ le_rfl hval₁ hval₂' hpref
      (Or.inr hj_dec)
  have hsub_j : runDecisions S decs₂ clq j ⊆ runDecisions (S.take ℓ₁) decs₁ clq j :=
    runDecisions_append_prefix hval₁ (List.take_prefix ℓ₁ S) hpref j
  have hi_mem' : i ∈ cliquesOfSet clq (runDecisions S decs₂ clq j) :=
    cliquesOfSet_anti clq hsub_j hi_mem
  exact hbang.2 j i hji hne_j hi_mem'

/-- Leaves of the doubly pruned search tree `\mathbb{T}^S_{!(T1,T2)}(G)` coincide exactly with
`\Pi^!_{\mathrm{mcp}}(G)`. -/
theorem lemma6_leafT12Tree_eq_inPiMCPBang [Finite V] [DecidableEq V] {G : SimpleGraph V} {m : ℕ}
    {clq : Fin m → Finset V} (hclq : IsMaximalCliqueEnum G clq) {S : List V}
    (hS : IsSharedVertList clq S) {cfg : Fin m → Finset V} :
    IsLeafT12Tree clq S cfg ↔ inPiMCPBang G clq cfg := by
  constructor
  · intro hleaf
    have hpi : inPiMCP G clq cfg :=
      ((corollary2_leafT1Tree_eq_inPiMCP hclq hS).mp hleaf.isLeafT1Tree).1
    refine ⟨hpi, fun j i hji hne_j hi_mem ↦ ?_⟩
    obtain ⟨decs, hval, rfl, hno⟩ := hleaf
    have hnot2 : ¬ IsT2Node clq decs (runDecisions S decs clq) := by
      have htake_d : decs.take S.length = decs := List.take_of_length_le hval.length_eq.symm.le
      simpa [htake_d] using (hno S.length le_rfl).2
    have hj_or := isLeafSearchTree_mem_decs_or_rigid hclq hS hval hne_j
    have hj_nrgd : j ∉ rigidCliques clq := by
      intro hj_rgd
      have hsing := cliquesOfSet_eq_singleton_of_mem_rigid hval hj_rgd
      have hij : i = j := by rw [hsing, Finset.mem_singleton] at hi_mem; exact hi_mem
      exact absurd hij (ne_of_gt hji)
    have hj_dec : j ∈ decs := hj_or.resolve_right hj_nrgd
    exact hnot2 ⟨j, hj_dec, hj_nrgd, i, hji, hi_mem⟩
  · intro hbang
    have hleaf1 : IsLeafT1Tree clq S cfg :=
      (corollary2_leafT1Tree_eq_inPiMCP hclq hS).mpr ⟨hbang.1, hbang.isPairwiseDisjointCfg⟩
    obtain ⟨decs, hval, hcfg, hno1⟩ := hleaf1
    refine ⟨decs, hval, hcfg, fun k hk ↦ ⟨hno1 k hk, fun ht2 ↦ ?_⟩⟩
    have hval_k : ValidDecisions clq (S.take k) (decs.take k) := validDecisions_take hval k
    exact not_inPiMCPBang_below_T2 hS hk hval_k ht2 hval (List.take_prefix k decs)
      (hcfg ▸ hbang)

/-- Every maximal clique-partition of `G` is produced by a unique leaf configuration in
`\mathbb{T}^S_{!(T1,T2)}(G)`. -/
theorem corollary3_existsUnique_leafT12Tree [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {m : ℕ} {clq : Fin m → Finset V} (hclq : IsMaximalCliqueEnum G clq) {S : List V}
    (hS : IsSharedVertList clq S) {P : Finset (Finset V)}
    (hP : IsMaximalCliquePartition G P) :
    ∃! cfg : Fin m → Finset V, IsLeafT12Tree clq S cfg ∧ cfgRepr cfg = P := by
  obtain ⟨cfg, ⟨hbang, hrepr⟩, huniq⟩ := lemma5_existsUnique_inPiMCPBang hclq hP
  refine ⟨cfg, ⟨(lemma6_leafT12Tree_eq_inPiMCPBang hclq hS).mpr hbang, hrepr⟩, ?_⟩
  rintro cfg' ⟨hleaf', hrepr'⟩
  exact huniq cfg' ⟨(lemma6_leafT12Tree_eq_inPiMCPBang hclq hS).mp hleaf', hrepr'⟩

end Section4_T2Pruning

section Section5_CombinedDetection

variable {V : Type*}

/-- Incremental combined `T1`/`T2` test at a step assigning `v` (with decision list `decs` and
resulting configuration `cfg`): letting `I := decs.toFinset \ rigidCliques clq` and
`J := cliquesOfVertex clq v ∩ I`, checks whether some `j ∈ J` has `cfg j` contained in a rigid
maximal clique (`T1(a)`), contained in a larger maximal clique `i > j` (`T2`), or compatible
with another `i ∈ I \ {j}` (`T1(b)`). -/
def IsIncrementalT1OrT2 {m : ℕ} (clq : Fin m → Finset V) (v : V)
    (decs : List (Fin m)) (cfg : Fin m → Finset V) : Prop :=
  let I := decs.toFinset \ rigidCliques clq
  let J := cliquesOfVertex clq v ∩ I
  ∃ j ∈ J,
    ((cliquesOfSet clq (cfg j) ∩ rigidCliques clq).Nonempty ∨
      ∃ i : Fin m, j < i ∧ i ∈ cliquesOfSet clq (cfg j)) ∨
    ∃ i ∈ I, i ≠ j ∧ (cliquesOfSet clq (cfg i) ∩ cliquesOfSet clq (cfg j)).Nonempty

/-- Definitional expansion of `IsIncrementalT1OrT2`. -/
lemma isIncrementalT1OrT2_def {m : ℕ} (clq : Fin m → Finset V) (v : V)
    (decs : List (Fin m)) (cfg : Fin m → Finset V) :
    IsIncrementalT1OrT2 clq v decs cfg =
      (∃ j ∈ cliquesOfVertex clq v ∩ (decs.toFinset \ rigidCliques clq),
        ((cliquesOfSet clq (cfg j) ∩ rigidCliques clq).Nonempty ∨
          ∃ i : Fin m, j < i ∧ i ∈ cliquesOfSet clq (cfg j)) ∨
        ∃ i ∈ decs.toFinset \ rigidCliques clq,
          i ≠ j ∧ (cliquesOfSet clq (cfg i) ∩ cliquesOfSet clq (cfg j)).Nonempty) := rfl

@[simp, grind =]
theorem isIncrementalT1OrT2_iff {m : ℕ} {clq : Fin m → Finset V} {v : V}
    {decs : List (Fin m)} {cfg : Fin m → Finset V} :
    IsIncrementalT1OrT2 clq v decs cfg ↔
      ∃ j ∈ cliquesOfVertex clq v ∩ (decs.toFinset \ rigidCliques clq),
        ((cliquesOfSet clq (cfg j) ∩ rigidCliques clq).Nonempty ∨
          ∃ i : Fin m, j < i ∧ i ∈ cliquesOfSet clq (cfg j)) ∨
        ∃ i ∈ decs.toFinset \ rigidCliques clq,
          i ≠ j ∧ (cliquesOfSet clq (cfg i) ∩ cliquesOfSet clq (cfg j)).Nonempty := Iff.rfl

/-- Nested-loop Boolean procedure `isT1orT2` for combined incremental detection of `T1`- and
`T2`-nodes. -/
noncomputable def isT1orT2 {m : ℕ} (clq : Fin m → Finset V) (v : V)
    (decs : List (Fin m)) (cfg : Fin m → Finset V) : Bool := by
  classical
  let I : Finset (Fin m) := decs.toFinset \ rigidCliques clq
  let J : Finset (Fin m) := I ∩ cliquesOfVertex clq v
  exact decide <|
    ∃ j ∈ J,
      ((cliquesOfSet clq (cfg j) ∩ rigidCliques clq).Nonempty ∨
        (cliquesOfSet clq (cfg j) ∩ Finset.univ.filter (fun i ↦ j < i)).Nonempty) ∨
      ∃ i ∈ I,
        if i ∈ J then j < i ∧ (cliquesOfSet clq (cfg i) ∩ cliquesOfSet clq (cfg j)).Nonempty
        else (cliquesOfSet clq (cfg i) ∩ cliquesOfSet clq (cfg j)).Nonempty

/-- Definitional expansion of `isT1orT2`. -/
lemma isT1orT2_def {m : ℕ} (clq : Fin m → Finset V) (v : V)
    (decs : List (Fin m)) (cfg : Fin m → Finset V) :
    isT1orT2 clq v decs cfg = by
      classical
      let I : Finset (Fin m) := decs.toFinset \ rigidCliques clq
      let J : Finset (Fin m) := I ∩ cliquesOfVertex clq v
      exact decide <|
        ∃ j ∈ J,
          ((cliquesOfSet clq (cfg j) ∩ rigidCliques clq).Nonempty ∨
            (cliquesOfSet clq (cfg j) ∩ Finset.univ.filter (fun i ↦ j < i)).Nonempty) ∨
          ∃ i ∈ I,
            if i ∈ J then j < i ∧ (cliquesOfSet clq (cfg i) ∩ cliquesOfSet clq (cfg j)).Nonempty
            else (cliquesOfSet clq (cfg i) ∩ cliquesOfSet clq (cfg j)).Nonempty := rfl

/-- Acceptance characterization of the nested-loop procedure `isT1orT2`. -/
theorem isT1orT2_eq_true_iff {m : ℕ} {clq : Fin m → Finset V} {v : V}
    {decs : List (Fin m)} {cfg : Fin m → Finset V} :
    isT1orT2 clq v decs cfg = true ↔
      ∃ j ∈ (decs.toFinset \ rigidCliques clq) ∩ cliquesOfVertex clq v,
        ((cliquesOfSet clq (cfg j) ∩ rigidCliques clq).Nonempty ∨
          (cliquesOfSet clq (cfg j) ∩ Finset.univ.filter (fun i ↦ j < i)).Nonempty) ∨
        ∃ i ∈ decs.toFinset \ rigidCliques clq,
          if i ∈ (decs.toFinset \ rigidCliques clq) ∩ cliquesOfVertex clq v then
            j < i ∧ (cliquesOfSet clq (cfg i) ∩ cliquesOfSet clq (cfg j)).Nonempty
          else (cliquesOfSet clq (cfg i) ∩ cliquesOfSet clq (cfg j)).Nonempty := by
  classical
  rw [isT1orT2_def]
  exact decide_eq_true_iff

/-- The nested-loop Boolean procedure `isT1orT2` accepts iff `IsIncrementalT1OrT2` holds. -/
theorem isT1orT2_eq_true_iff_isIncrementalT1OrT2 {m : ℕ} {clq : Fin m → Finset V} {v : V}
    {decs : List (Fin m)} {cfg : Fin m → Finset V} :
    isT1orT2 clq v decs cfg = true ↔ IsIncrementalT1OrT2 clq v decs cfg := by
  rw [isT1orT2_eq_true_iff, isIncrementalT1OrT2_iff]
  let I := decs.toFinset \ rigidCliques clq
  let J := cliquesOfVertex clq v ∩ I
  have hJI : I ∩ cliquesOfVertex clq v = J := Finset.inter_comm _ _
  change (∃ j ∈ I ∩ cliquesOfVertex clq v, _) ↔ (∃ j ∈ J, _)
  rw [hJI]
  constructor
  · rintro ⟨j, hjJ, hbody⟩
    rcases hbody with (hrgd | ⟨i, hi⟩) | ⟨i, hiI, hbranch⟩
    · exact ⟨j, hjJ, Or.inl (Or.inl hrgd)⟩
    · rw [Finset.mem_inter, Finset.mem_filter] at hi
      exact ⟨j, hjJ, Or.inl (Or.inr ⟨i, hi.2.2, hi.1⟩)⟩
    · split_ifs at hbranch with hiJ
      · exact ⟨j, hjJ, Or.inr ⟨i, hiI, ne_of_gt hbranch.1, hbranch.2⟩⟩
      · have hij : i ≠ j := fun heq ↦ hiJ (heq ▸ hjJ)
        exact ⟨j, hjJ, Or.inr ⟨i, hiI, hij, hbranch⟩⟩
  · rintro ⟨j, hjJ, hbody⟩
    rcases hbody with (hrgd | ⟨i, hji, hi⟩) | ⟨i, hiI, hij, hinter⟩
    · exact ⟨j, hjJ, Or.inl (Or.inl hrgd)⟩
    · exact ⟨j, hjJ, Or.inl (Or.inr ⟨i, Finset.mem_inter.mpr
        ⟨hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩⟩⟩)⟩
    · by_cases hiJ : i ∈ J
      · rcases lt_or_gt_of_ne hij with hij_lt | hji_lt
        · have hjI : j ∈ I := (Finset.mem_inter.mp hjJ).2
          refine ⟨i, hiJ, Or.inr ⟨j, hjI, ?_⟩⟩
          rw [ite_eq_left hjJ, Finset.inter_comm]
          exact ⟨hij_lt, hinter⟩
        · refine ⟨j, hjJ, Or.inr ⟨i, hiI, ?_⟩⟩
          rw [ite_eq_left hiJ]
          exact ⟨hji_lt, hinter⟩
      · refine ⟨j, hjJ, Or.inr ⟨i, hiI, ?_⟩⟩
        rw [ite_eq_right hiJ]
        exact hinter

/-- Soundness of `IsIncrementalT1OrT2`: an incremental witness always implies `IsT1Node` or
`IsT2Node`. -/
theorem IsIncrementalT1OrT2.isT1_or_isT2 {m : ℕ} {clq : Fin m → Finset V} {v : V}
    {decs : List (Fin m)} {cfg : Fin m → Finset V}
    (h : IsIncrementalT1OrT2 clq v decs cfg) :
    IsT1Node clq decs cfg ∨ IsT2Node clq decs cfg := by
  rw [isIncrementalT1OrT2_iff] at h
  obtain ⟨j, hjJ, hbody⟩ := h
  rw [Finset.mem_inter, Finset.mem_sdiff, List.mem_toFinset] at hjJ
  obtain ⟨_, hj_dec, hj_nrgd⟩ := hjJ
  rcases hbody with (hrgd | ⟨i, hji, hi⟩) | ⟨i, hiI, hij, hinter⟩
  · left
    exact isT1Node_iff.mpr (Or.inl ⟨j, hj_dec, hj_nrgd, hrgd⟩)
  · right
    exact isT2Node_iff.mpr ⟨j, hj_dec, hj_nrgd, i, hji, hi⟩
  · rw [Finset.mem_sdiff, List.mem_toFinset] at hiI
    left
    exact isT1Node_iff.mpr (Or.inr ⟨i, hiI.1, j, hj_dec, hij, hinter⟩)

/-- Full equivalence between `IsIncrementalT1OrT2` and `IsT1Node ∨ IsT2Node` at a valid step
`(v, dec)` extending `vs` and `decs_prev` from a non-`T1`, non-`T2` parent. -/
theorem isIncrementalT1OrT2_iff_isT1_or_isT2_of_valid [DecidableEq V] {m : ℕ}
    {clq : Fin m → Finset V} {vs : List V} {v : V} {decs_prev : List (Fin m)}
    (hval_prev : ValidDecisions clq vs decs_prev) {dec : Fin m}
    (hdec : dec ∈ cliquesOfVertex clq v)
    (hnot1 : ¬ IsT1Node clq decs_prev (runDecisions vs decs_prev clq))
    (hnot2 : ¬ IsT2Node clq decs_prev (runDecisions vs decs_prev clq)) :
    IsIncrementalT1OrT2 clq v (decs_prev ++ [dec])
        (applyDecision v dec (runDecisions vs decs_prev clq)) ↔
      IsT1Node clq (decs_prev ++ [dec])
          (applyDecision v dec (runDecisions vs decs_prev clq)) ∨
        IsT2Node clq (decs_prev ++ [dec])
          (applyDecision v dec (runDecisions vs decs_prev clq)) := by
  refine ⟨IsIncrementalT1OrT2.isT1_or_isT2, fun h12 ↦ ?_⟩
  let cfg_prev := runDecisions vs decs_prev clq
  let decs := decs_prev ++ [dec]
  let cfg := applyDecision v dec cfg_prev
  have hval : ValidDecisions clq (vs ++ [v]) decs :=
    validDecisions_append hval_prev
      (validDecisions_iff.mpr (List.forall₂_cons.mpr ⟨hdec, List.Forall₂.nil⟩))
  have hcfg_eq : cfg = runDecisions (vs ++ [v]) decs clq := by
    change applyDecision v dec (runDecisions vs decs_prev clq) =
      runDecisions (vs ++ [v]) (decs_prev ++ [dec]) clq
    rw [runDecisions_append hval_prev.length_eq clq, runDecisions_cons, runDecisions_nil]
  have hunchanged : ∀ k : Fin m, k ∉ cliquesOfVertex clq v →
      applyDecision v dec (runDecisions vs decs_prev clq) k = runDecisions vs decs_prev clq k := by
    intro k hk_nclq
    have hk_ndec : k ≠ dec := fun heq ↦ hk_nclq (heq ▸ hdec)
    rw [applyDecision_apply, ite_eq_right hk_ndec]
    refine Finset.erase_eq_of_notMem fun hvk ↦ hk_nclq ?_
    exact mem_cliquesOfVertex_iff.mpr (runDecisions_subset vs decs_prev clq k hvk)
  have hmem_prev_of_not_clq : ∀ k ∈ decs, k ∉ cliquesOfVertex clq v → k ∈ decs_prev := by
    intro k hk_dec hk_nclq
    rw [List.mem_append, List.mem_singleton] at hk_dec
    exact hk_dec.resolve_right (fun heq ↦ hk_nclq (heq ▸ hdec))
  rw [isIncrementalT1OrT2_iff]
  rcases h12 with ht1 | ht2
  · rcases isT1Node_iff.mp ht1 with
      ⟨a, ha_dec, ha_nrgd, hrgd⟩ | ⟨a, ha_dec, b, hb_dec, hab, p, hp⟩
    · by_cases ha_v : a ∈ cliquesOfVertex clq v
      · exact ⟨a, Finset.mem_inter.mpr ⟨ha_v, Finset.mem_sdiff.mpr
          ⟨List.mem_toFinset.mpr ha_dec, ha_nrgd⟩⟩, Or.inl (Or.inl hrgd)⟩
      · exfalso
        have ha_prev : a ∈ decs_prev := hmem_prev_of_not_clq a ha_dec ha_v
        rw [hunchanged a ha_v] at hrgd
        exact hnot1 (isT1Node_iff.mpr (Or.inl ⟨a, ha_prev, ha_nrgd, hrgd⟩))
    · rw [Finset.mem_inter] at hp
      obtain ⟨hp_a, hp_b⟩ := hp
      by_cases ha_rgd : a ∈ rigidCliques clq <;> by_cases hb_rgd : b ∈ rigidCliques clq
      · have hsing_a : cliquesOfSet clq (cfg a) = {a} := by
          simpa [hcfg_eq] using cliquesOfSet_eq_singleton_of_mem_rigid hval ha_rgd
        have hsing_b : cliquesOfSet clq (cfg b) = {b} := by
          simpa [hcfg_eq] using cliquesOfSet_eq_singleton_of_mem_rigid hval hb_rgd
        rw [hsing_a, Finset.mem_singleton] at hp_a
        rw [hsing_b, Finset.mem_singleton] at hp_b
        exact False.elim (hab (hp_a.symm.trans hp_b))
      · have hsing_a : cliquesOfSet clq (cfg a) = {a} := by
          simpa [hcfg_eq] using cliquesOfSet_eq_singleton_of_mem_rigid hval ha_rgd
        rw [hsing_a, Finset.mem_singleton] at hp_a
        by_cases hb_v : b ∈ cliquesOfVertex clq v
        · exact ⟨b, Finset.mem_inter.mpr ⟨hb_v, Finset.mem_sdiff.mpr
            ⟨List.mem_toFinset.mpr hb_dec, hb_rgd⟩⟩,
            Or.inl (Or.inl ⟨a, Finset.mem_inter.mpr ⟨hp_a ▸ hp_b, ha_rgd⟩⟩)⟩
        · exfalso
          have hb_prev : b ∈ decs_prev := hmem_prev_of_not_clq b hb_dec hb_v
          rw [hunchanged b hb_v] at hp_b
          exact hnot1 (isT1Node_iff.mpr
            (Or.inl ⟨b, hb_prev, hb_rgd, a, Finset.mem_inter.mpr ⟨hp_a ▸ hp_b, ha_rgd⟩⟩))
      · have hsing_b : cliquesOfSet clq (cfg b) = {b} := by
          simpa [hcfg_eq] using cliquesOfSet_eq_singleton_of_mem_rigid hval hb_rgd
        rw [hsing_b, Finset.mem_singleton] at hp_b
        by_cases ha_v : a ∈ cliquesOfVertex clq v
        · exact ⟨a, Finset.mem_inter.mpr ⟨ha_v, Finset.mem_sdiff.mpr
            ⟨List.mem_toFinset.mpr ha_dec, ha_rgd⟩⟩,
            Or.inl (Or.inl ⟨b, Finset.mem_inter.mpr ⟨hp_b ▸ hp_a, hb_rgd⟩⟩)⟩
        · exfalso
          have ha_prev : a ∈ decs_prev := hmem_prev_of_not_clq a ha_dec ha_v
          rw [hunchanged a ha_v] at hp_a
          exact hnot1 (isT1Node_iff.mpr
            (Or.inl ⟨a, ha_prev, ha_rgd, b, Finset.mem_inter.mpr ⟨hp_b ▸ hp_a, hb_rgd⟩⟩))
      · by_cases ha_v : a ∈ cliquesOfVertex clq v
        · refine ⟨a, Finset.mem_inter.mpr ⟨ha_v, Finset.mem_sdiff.mpr
            ⟨List.mem_toFinset.mpr ha_dec, ha_rgd⟩⟩, Or.inr ⟨b, Finset.mem_sdiff.mpr
            ⟨List.mem_toFinset.mpr hb_dec, hb_rgd⟩, hab.symm, p, Finset.mem_inter.mpr ⟨hp_b, hp_a⟩⟩⟩
        · by_cases hb_v : b ∈ cliquesOfVertex clq v
          · refine ⟨b, Finset.mem_inter.mpr ⟨hb_v, Finset.mem_sdiff.mpr
              ⟨List.mem_toFinset.mpr hb_dec, hb_rgd⟩⟩, Or.inr ⟨a, Finset.mem_sdiff.mpr
              ⟨List.mem_toFinset.mpr ha_dec, ha_rgd⟩, hab, p, Finset.mem_inter.mpr ⟨hp_a, hp_b⟩⟩⟩
          · exfalso
            have ha_prev : a ∈ decs_prev := hmem_prev_of_not_clq a ha_dec ha_v
            have hb_prev : b ∈ decs_prev := hmem_prev_of_not_clq b hb_dec hb_v
            rw [hunchanged a ha_v] at hp_a
            rw [hunchanged b hb_v] at hp_b
            exact hnot1 (isT1Node_iff.mpr
              (Or.inr ⟨a, ha_prev, b, hb_prev, hab, p, Finset.mem_inter.mpr ⟨hp_a, hp_b⟩⟩))
  · obtain ⟨j, hj_dec, hj_nrgd, i, hji, hi_mem⟩ := isT2Node_iff.mp ht2
    by_cases hj_v : j ∈ cliquesOfVertex clq v
    · exact ⟨j, Finset.mem_inter.mpr ⟨hj_v, Finset.mem_sdiff.mpr
        ⟨List.mem_toFinset.mpr hj_dec, hj_nrgd⟩⟩, Or.inl (Or.inr ⟨i, hji, hi_mem⟩)⟩
    · exfalso
      have hj_prev : j ∈ decs_prev := hmem_prev_of_not_clq j hj_dec hj_v
      rw [hunchanged j hj_v] at hi_mem
      exact hnot2 (isT2Node_iff.mpr ⟨j, hj_prev, hj_nrgd, i, hji, hi_mem⟩)

/-- Combined detection equivalence along a shared-vertex list `S` at depth `r < S.length`:
given a valid non-`T1`, non-`T2` parent `(decs_prev, cfg_prev)` at `S.take r`, the incremental
check `IsIncrementalT1OrT2` on step `(S[r], dec)` agrees with `IsT1Node ∨ IsT2Node`. -/
theorem isIncrementalT1OrT2_iff_isT1_or_isT2 [DecidableEq V] {m : ℕ}
    {clq : Fin m → Finset V} {S : List V} {r : ℕ} (hr : r < S.length)
    {decs_prev : List (Fin m)} (hval_prev : ValidDecisions clq (S.take r) decs_prev)
    {dec : Fin m} (hdec : dec ∈ cliquesOfVertex clq S[r])
    (hnot1 : ¬ IsT1Node clq decs_prev (runDecisions (S.take r) decs_prev clq))
    (hnot2 : ¬ IsT2Node clq decs_prev (runDecisions (S.take r) decs_prev clq)) :
    IsIncrementalT1OrT2 clq S[r] (decs_prev ++ [dec])
        (applyDecision S[r] dec (runDecisions (S.take r) decs_prev clq)) ↔
      IsT1Node clq (decs_prev ++ [dec])
          (applyDecision S[r] dec (runDecisions (S.take r) decs_prev clq)) ∨
        IsT2Node clq (decs_prev ++ [dec])
          (applyDecision S[r] dec (runDecisions (S.take r) decs_prev clq)) :=
  isIncrementalT1OrT2_iff_isT1_or_isT2_of_valid hval_prev hdec hnot1 hnot2

/-- Acceptance of the nested-loop Boolean procedure `isT1orT2` coincides with `IsT1Node ∨ IsT2Node`
at every step from a valid non-`T1`, non-`T2` parent. -/
theorem isT1orT2_iff_isT1_or_isT2 [DecidableEq V] {m : ℕ}
    {clq : Fin m → Finset V} {S : List V} {r : ℕ} (hr : r < S.length)
    {decs_prev : List (Fin m)} (hval_prev : ValidDecisions clq (S.take r) decs_prev)
    {dec : Fin m} (hdec : dec ∈ cliquesOfVertex clq S[r])
    (hnot1 : ¬ IsT1Node clq decs_prev (runDecisions (S.take r) decs_prev clq))
    (hnot2 : ¬ IsT2Node clq decs_prev (runDecisions (S.take r) decs_prev clq)) :
    isT1orT2 clq S[r] (decs_prev ++ [dec])
        (applyDecision S[r] dec (runDecisions (S.take r) decs_prev clq)) = true ↔
      IsT1Node clq (decs_prev ++ [dec])
          (applyDecision S[r] dec (runDecisions (S.take r) decs_prev clq)) ∨
        IsT2Node clq (decs_prev ++ [dec])
          (applyDecision S[r] dec (runDecisions (S.take r) decs_prev clq)) :=
  isT1orT2_eq_true_iff_isIncrementalT1OrT2.trans
    (isIncrementalT1OrT2_iff_isT1_or_isT2 hr hval_prev hdec hnot1 hnot2)

end Section5_CombinedDetection

end Papers.arxiv_2309_13800

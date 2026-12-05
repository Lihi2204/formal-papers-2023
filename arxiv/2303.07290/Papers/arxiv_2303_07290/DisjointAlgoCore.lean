module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark de Berg, Andrés López Martínez, Frits
   Spieksma, "Finding Diverse Minimum s-t Cuts", arXiv:2303.07290,
   https://arxiv.org/abs/2303.07290. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_07290.DisjointCuts
import CslibFrontier.Algorithms.Lean.MaxFlow.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Section 4 Algorithmic Core: Unit-Capacity Max-Flow Bridge and Pruned Path Graphs

Pure mathematical bridge supporting the Section 4 Word-RAM algorithms of Mark de Berg, Andrés
López Martínez, and Frits Spieksma, *"Finding Diverse Minimum s-t Cuts"* (`arXiv:2303.07290`):

* `IsUnitFlow`, `unitFlowVal`, `IsMaxUnitFlow`, `resRelFlow`, `resClosureFlow`: `0/1` feasible and
  maximum `s`–`t` flows on `Digraph V` and their residual relation.
* `isMinCut_iff_resRelFlow_closed`, `isMaxUnitFlow_of_not_resReach`,
  `sweepVertSetFlow_eq_sweepVertSet`, `lemma_algorithmCorrectness_flow`: Picard–Queyranne residual
  closure equivalence for arbitrary maximum `0/1` flows, proving that residual-closure sweeping
  from any maximum unit flow produces the exact same sequence as `disjointSweep`.
* `prunedAugPathGraph_same_minCuts`: any sparse subgraph of `augmentedPathGraph G P` retaining the
  rightmost reachable vertex on each path of `P` has the exact same set of minimum `s`–`t` cuts as
  `G` (structural foundation for Lemma 4.10).

## Main definitions

* `Papers.arxiv_2303_07290.unitNetOut`, `unitFlowVal`, `IsUnitFlow`, `IsMaxUnitFlow`,
  `resRelFlow`, `resClosureFlow`, `sweepVertSetFlow`, `sweepLenFlow`.

## Main results

* `Papers.arxiv_2303_07290.isMinCut_iff_resRelFlow_closed`: Picard–Queyranne characterization
  for any maximum `0/1` flow.
* `Papers.arxiv_2303_07290.isMaxUnitFlow_of_not_resReach`: residual unreachability certificate.
* `Papers.arxiv_2303_07290.pathArcSet_isMaxUnitFlow`: Menger path families define max `0/1` flows.
* `Papers.arxiv_2303_07290.lemma_algorithmCorrectness_flow`: flow-based sweeping satisfies
  Properties (i)–(iv) of Lemma 4.5.
* `Papers.arxiv_2303_07290.prunedAugPathGraph_same_minCuts`: rightmost-shortcut pruning preserves
  all minimum `s`–`t` cuts.
-/

public section

namespace Papers.arxiv_2303_07290

open Cslib.Algorithms.Lean.MaxFlow

section UnitFlows

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Net outflow of an arc subset `F ⊆ V × V` at vertex `u`: `outdeg_F(u) - indeg_F(u)`. -/
def unitNetOut (F : Finset (V × V)) (u : V) : ℤ :=
  ((F.filter fun e => e.1 = u).card : ℤ) - ((F.filter fun e => e.2 = u).card : ℤ)

/-- Value of a unit-capacity `s`–`t` flow `F`: its net outflow at `s`. -/
def unitFlowVal (F : Finset (V × V)) (s : V) : ℤ :=
  unitNetOut F s

omit [Fintype V] in
theorem unitFlowVal_eq_unitNetOut (F : Finset (V × V)) (s : V) :
    unitFlowVal F s = unitNetOut F s := by rfl

/-- A feasible unit-capacity (`0/1`) `s`–`t` flow on `G`: a subset `F ⊆ arcSet G` satisfying flow
conservation at every vertex `v ≠ s, t`. -/
def IsUnitFlow (G : Digraph V) [DecidableRel G.Adj] (s t : V) (F : Finset (V × V)) : Prop :=
  F ⊆ arcSet G ∧ ∀ v : V, v ≠ s → v ≠ t → unitNetOut F v = 0

theorem isUnitFlow_iff {G : Digraph V} [DecidableRel G.Adj] {s t : V} {F : Finset (V × V)} :
    IsUnitFlow G s t F ↔ F ⊆ arcSet G ∧ ∀ v : V, v ≠ s → v ≠ t → unitNetOut F v = 0 := by rfl

theorem IsUnitFlow.subset_arcSet {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    {F : Finset (V × V)} (h : IsUnitFlow G s t F) : F ⊆ arcSet G := h.1

theorem IsUnitFlow.conserve {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    {F : Finset (V × V)} (h : IsUnitFlow G s t F) {v : V} (hvs : v ≠ s) (hvt : v ≠ t) :
    unitNetOut F v = 0 := h.2 v hvs hvt

/-- A maximum unit-capacity (`0/1`) `s`–`t` flow on `G`: a feasible unit flow of value
`minCutSize G s t`. -/
def IsMaxUnitFlow (G : Digraph V) [DecidableRel G.Adj] (s t : V) (F : Finset (V × V)) : Prop :=
  IsUnitFlow G s t F ∧ unitFlowVal F s = (minCutSize G s t : ℤ)

theorem isMaxUnitFlow_iff {G : Digraph V} [DecidableRel G.Adj] {s t : V} {F : Finset (V × V)} :
    IsMaxUnitFlow G s t F ↔ IsUnitFlow G s t F ∧ unitFlowVal F s = (minCutSize G s t : ℤ) := by rfl

theorem IsMaxUnitFlow.isUnitFlow {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    {F : Finset (V × V)} (h : IsMaxUnitFlow G s t F) : IsUnitFlow G s t F := h.1

theorem IsMaxUnitFlow.value_eq {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    {F : Finset (V × V)} (h : IsMaxUnitFlow G s t F) :
    unitFlowVal F s = (minCutSize G s t : ℤ) := h.2

/-- The empty arc set is a feasible unit flow of value `0`. -/
theorem isUnitFlow_empty (G : Digraph V) [DecidableRel G.Adj] (s t : V) :
    IsUnitFlow G s t ∅ :=
  ⟨Finset.empty_subset _, fun _ _ _ => by simp [unitNetOut]⟩

omit [Fintype V] in
@[simp] theorem unitFlowVal_empty (s : V) : unitFlowVal (∅ : Finset (V × V)) s = 0 := by
  simp [unitFlowVal, unitNetOut]

omit [Fintype V] in
/-- Inserting an arc `(u, v) ∉ F` changes `unitNetOut` by `+1` at `u`, `-1` at `v`, and `0`
elsewhere. -/
theorem unitNetOut_insert {F : Finset (V × V)} {u v : V} (hnot : (u, v) ∉ F) (x : V) :
    unitNetOut (insert (u, v) F) x =
      unitNetOut F x + (if x = u then 1 else 0) - (if x = v then 1 else 0) := by
  unfold unitNetOut
  have h1 : ((insert (u, v) F).filter fun e => e.1 = x).card =
      (F.filter fun e => e.1 = x).card + (if x = u then 1 else 0) := by
    rw [Finset.filter_insert]
    by_cases hx : x = u
    · subst hx
      simp [Finset.card_insert_of_notMem (fun h => hnot (Finset.mem_filter.mp h).1)]
    · have hne : u ≠ x := Ne.symm hx
      simp [hx, hne]
  have h2 : ((insert (u, v) F).filter fun e => e.2 = x).card =
      (F.filter fun e => e.2 = x).card + (if x = v then 1 else 0) := by
    rw [Finset.filter_insert]
    by_cases hx : x = v
    · subst hx
      simp [Finset.card_insert_of_notMem (fun h => hnot (Finset.mem_filter.mp h).1)]
    · have hne : v ≠ x := Ne.symm hx
      simp [hx, hne]
  rw [h1, h2]
  split_ifs <;> push_cast <;> omega

omit [Fintype V] in
/-- Erasing an arc `(v, u) ∈ F` changes `unitNetOut` by `+1` at `u`, `-1` at `v`, and `0`
elsewhere. -/
theorem unitNetOut_erase {F : Finset (V × V)} {u v : V} (hmem : (v, u) ∈ F) (x : V) :
    unitNetOut (F.erase (v, u)) x =
      unitNetOut F x + (if x = u then 1 else 0) - (if x = v then 1 else 0) := by
  have hins : insert (v, u) (F.erase (v, u)) = F := Finset.insert_erase hmem
  have hnot : (v, u) ∉ F.erase (v, u) := Finset.notMem_erase _ _
  have h := unitNetOut_insert hnot x
  rw [hins] at h
  omega

private theorem card_filter_snd_eq (F : Finset (V × V)) (v : V) :
    (∑ u : V, if (u, v) ∈ F then (1 : ℕ) else 0) = (F.filter fun e => e.2 = v).card := by
  rw [← Finset.card_filter]
  refine Finset.card_bij (fun u _ => (u, v)) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact ⟨hu, trivial⟩
  · intro u₁ _ u₂ _ h; exact congrArg Prod.fst h
  · intro e he
    simp only [Finset.mem_filter] at he
    refine ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext rfl he.2.symm⟩
    have : (e.1, v) = e := Prod.ext rfl he.2.symm
    exact this ▸ he.1

private theorem card_filter_fst_eq (F : Finset (V × V)) (v : V) :
    (∑ w : V, if (v, w) ∈ F then (1 : ℕ) else 0) = (F.filter fun e => e.1 = v).card := by
  rw [← Finset.card_filter]
  refine Finset.card_bij (fun w _ => (v, w)) ?_ ?_ ?_
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact ⟨hw, trivial⟩
  · intro w₁ _ w₂ _ h; exact congrArg Prod.snd h
  · intro e he
    simp only [Finset.mem_filter] at he
    refine ⟨e.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext he.2.symm rfl⟩
    have : (v, e.2) = e := Prod.ext he.2.symm rfl
    exact this ▸ he.1

/-- Convert a feasible `0/1` flow `F` into a `Network.Flow` on `unitNetwork G s t`. -/
def IsUnitFlow.toNetworkFlow {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    {F : Finset (V × V)} (hF : IsUnitFlow G s t F) : (unitNetwork G s t).Flow where
  toFun u v := if (u, v) ∈ F then 1 else 0
  le_cap u v := by
    rw [unitNetwork_cap]
    by_cases hmem : (u, v) ∈ F
    · have hadj : G.Adj u v := mem_arcSet.mp (hF.1 hmem)
      simp [hmem, hadj]
    · simp [hmem]
  conserve v hvs hvt := by
    have hnet := hF.2 v hvs hvt
    unfold unitNetOut at hnet
    rw [card_filter_snd_eq, card_filter_fst_eq]
    omega

theorem IsUnitFlow.toNetworkFlow_value {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    {F : Finset (V × V)} (hF : IsUnitFlow G s t F) :
    hF.toNetworkFlow.value = unitFlowVal F s := by
  unfold Network.Flow.value Network.Flow.netOut unitFlowVal unitNetOut
  simp only [unitNetwork_s, toNetworkFlow]
  have h1 : (∑ w : V, ((if (s, w) ∈ F then 1 else 0 : ℕ) : ℤ)) =
      ((F.filter fun e => e.1 = s).card : ℤ) := by
    exact_mod_cast card_filter_fst_eq F s
  have h2 : (∑ u : V, ((if (u, s) ∈ F then 1 else 0 : ℕ) : ℤ)) =
      ((F.filter fun e => e.2 = s).card : ℤ) := by
    exact_mod_cast card_filter_snd_eq F s
  rw [h1, h2]

/-- Cut-flow identity for unit flows: `unitFlowVal F s` equals the number of `F`-arcs leaving `S`
minus the number of `F`-arcs entering `S`. -/
theorem unitFlowVal_eq_cut_diff {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    {F : Finset (V × V)} (hF : IsUnitFlow G s t F) {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) :
    unitFlowVal F s =
      ((F.filter fun e => e.1 ∈ S ∧ e.2 ∉ S).card : ℤ) -
        ((F.filter fun e => e.1 ∉ S ∧ e.2 ∈ S).card : ℤ) := by
  rw [← hF.toNetworkFlow_value, hF.toNetworkFlow.value_eq_netFlow_across_cut ⟨hs, ht⟩]
  have hout : (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, (hF.toNetworkFlow u v : ℤ)) =
      ((F.filter fun e => e.1 ∈ S ∧ e.2 ∉ S).card : ℤ) := by
    have hnat : (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, hF.toNetworkFlow u v) =
        (F.filter fun e => e.1 ∈ S ∧ e.2 ∉ S).card := by
      dsimp [IsUnitFlow.toNetworkFlow]
      rw [← Finset.sum_product']
      simp only [Finset.sum_boole, Nat.cast_id]
      congr 1
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and]
      tauto
    exact_mod_cast hnat
  have hin : (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, (hF.toNetworkFlow v u : ℤ)) =
      ((F.filter fun e => e.1 ∉ S ∧ e.2 ∈ S).card : ℤ) := by
    have hnat : (∑ u ∈ S, ∑ v ∈ Finset.univ \ S, hF.toNetworkFlow v u) =
        (F.filter fun e => e.1 ∉ S ∧ e.2 ∈ S).card := by
      dsimp [IsUnitFlow.toNetworkFlow]
      rw [← Finset.sum_product']
      simp only [Finset.sum_boole, Nat.cast_id]
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ,
          true_and] at hp ⊢
        exact ⟨hp.2, hp.1.2, hp.1.1⟩
      · intro p₁ _ p₂ _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro e he
        simp only [Finset.mem_filter] at he
        exact ⟨(e.2, e.1), by
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ,
            true_and]
          exact ⟨⟨he.2.2, he.2.1⟩, he.1⟩, Prod.ext rfl rfl⟩
    exact_mod_cast hnat
  rw [hout, hin]

/-- Weak duality for unit flows: `unitFlowVal F s ≤ (G.outArcs S).card`. -/
theorem unitFlowVal_le_card_outArcs {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    {F : Finset (V × V)} (hF : IsUnitFlow G s t F) {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) :
    unitFlowVal F s ≤ ((G.outArcs S).card : ℤ) := by
  rw [unitFlowVal_eq_cut_diff hF hs ht]
  have hsub : (F.filter fun e => e.1 ∈ S ∧ e.2 ∉ S) ⊆ G.outArcs S := by
    intro e he
    rw [Finset.mem_filter] at he
    exact Digraph.mem_outArcs.mpr ⟨he.2.1, he.2.2, mem_arcSet.mp (hF.1 he.1)⟩
  have hle : (F.filter fun e => e.1 ∈ S ∧ e.2 ∉ S).card ≤ (G.outArcs S).card :=
    Finset.card_le_card hsub
  omega

/-- Weak duality: every unit flow has value at most `minCutSize G s t`. -/
theorem unitFlowVal_le_minCutSize {G : Digraph V} [DecidableRel G.Adj] {s t : V} (hst : s ≠ t)
    {F : Finset (V × V)} (hF : IsUnitFlow G s t F) :
    unitFlowVal F s ≤ (minCutSize G s t : ℤ) := by
  obtain ⟨X, hX⟩ := exists_isMinSTCut G hst
  have hS := isMinCut_reachSet hX
  have hle := unitFlowVal_le_card_outArcs hF hS.1.1 hS.1.2
  rw [outArcs_reachSet_eq hX, hX.card_eq_minCutSize] at hle
  exact hle

/-- Residual step relation of a unit flow `F` on `G`: either a forward non-saturated arc
`(u, v) ∈ E(G) \ F`, or a backward saturated arc `(v, u) ∈ F`. -/
def resRelFlow (G : Digraph V) (F : Finset (V × V)) (u v : V) : Prop :=
  (G.Adj u v ∧ (u, v) ∉ F) ∨ (v, u) ∈ F

omit [Fintype V] [DecidableEq V] in
theorem resRelFlow_iff {G : Digraph V} {F : Finset (V × V)} {u v : V} :
    resRelFlow G F u v ↔ (G.Adj u v ∧ (u, v) ∉ F) ∨ (v, u) ∈ F := by rfl

/-- Residual closure of `A` under `resRelFlow G F`. -/
noncomputable def resClosureFlow (G : Digraph V) (F : Finset (V × V)) (A : Finset V) : Finset V :=
  by
    classical
    exact Finset.univ.filter fun v => ∃ u ∈ A, Relation.ReflTransGen (resRelFlow G F) u v

omit [DecidableEq V] in
theorem mem_resClosureFlow {G : Digraph V} {F : Finset (V × V)} {A : Finset V} {v : V} :
    v ∈ resClosureFlow G F A ↔ ∃ u ∈ A, Relation.ReflTransGen (resRelFlow G F) u v := by
  classical
  simp [resClosureFlow]

omit [DecidableEq V] in
theorem subset_resClosureFlow (G : Digraph V) (F : Finset (V × V)) (A : Finset V) :
    A ⊆ resClosureFlow G F A := fun u hu =>
  mem_resClosureFlow.mpr ⟨u, hu, Relation.ReflTransGen.refl⟩

omit [DecidableEq V] in
theorem resClosureFlow_closed {G : Digraph V} {F : Finset (V × V)} {A : Finset V} {u v : V}
    (hu : u ∈ resClosureFlow G F A) (huv : resRelFlow G F u v) :
    v ∈ resClosureFlow G F A := by
  obtain ⟨w, hw, hwu⟩ := mem_resClosureFlow.mp hu
  exact mem_resClosureFlow.mpr ⟨w, hw, hwu.tail huv⟩

omit [DecidableEq V] in
theorem resClosureFlow_subset_of_closed {G : Digraph V} {F : Finset (V × V)} {A T : Finset V}
    (hAT : A ⊆ T) (hT : ∀ u ∈ T, ∀ v, resRelFlow G F u v → v ∈ T) :
    resClosureFlow G F A ⊆ T := by
  intro v hv
  obtain ⟨u, hu, huv⟩ := mem_resClosureFlow.mp hv
  have huT : u ∈ T := hAT hu
  clear hv
  induction huv with
  | refl => exact huT
  | @tail a b _ hab ih => exact hT a ih b hab

/-- **Flow-cut optimality certificate**: if `F` is a feasible unit flow and `t` is not reachable
from `s` in the residual graph `resRelFlow G F`, then `F` is a maximum unit flow of value
`minCutSize G s t`. -/
theorem isMaxUnitFlow_of_not_resReach {G : Digraph V} [DecidableRel G.Adj] {s t : V} (hst : s ≠ t)
    {F : Finset (V × V)} (hF : IsUnitFlow G s t F)
    (hno : ¬ Relation.ReflTransGen (resRelFlow G F) s t) :
    IsMaxUnitFlow G s t F := by
  refine ⟨hF, ?_⟩
  let S := resClosureFlow G F {s}
  have hs : s ∈ S := subset_resClosureFlow G F {s} (Finset.mem_singleton_self s)
  have ht : t ∉ S := by
    intro hmem
    obtain ⟨u, hu, hut⟩ := mem_resClosureFlow.mp hmem
    rw [Finset.mem_singleton] at hu; subst hu
    exact hno hut
  have hout_eq : (F.filter fun e => e.1 ∈ S ∧ e.2 ∉ S) = G.outArcs S := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Digraph.mem_outArcs]
    constructor
    · rintro ⟨hmem, hu, hv⟩; exact ⟨hu, hv, mem_arcSet.mp (hF.1 hmem)⟩
    · rintro ⟨hu, hv, hadj⟩
      refine ⟨?_, hu, hv⟩
      by_contra hnot
      exact hv (resClosureFlow_closed hu (Or.inl ⟨hadj, hnot⟩))
  have hin_eq : (F.filter fun e => e.1 ∉ S ∧ e.2 ∈ S) = ∅ := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
    rintro ⟨hmem, hu, hv⟩
    exact hu (resClosureFlow_closed hv (Or.inr hmem))
  have hval_eq : unitFlowVal F s = ((G.outArcs S).card : ℤ) := by
    rw [unitFlowVal_eq_cut_diff hF hs ht, hout_eq, hin_eq]; simp
  have hle1 : unitFlowVal F s ≤ (minCutSize G s t : ℤ) := unitFlowVal_le_minCutSize hst hF
  have hle2 : minCutSize G s t ≤ (G.outArcs S).card :=
    minCutSize_le_card (isSTCut_outArcs G hs ht)
  omega

/-- **Picard–Queyranne characterization for any maximum `0/1` flow `F`**: for any vertex set `S`
with `s ∈ S` and `t ∉ S`, `S` is a minimum `s`–`t` vertex cut if and only if `S` is closed under
`resRelFlow G F`. -/
theorem isMinCut_iff_resRelFlow_closed {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    {F : Finset (V × V)} (hF : IsMaxUnitFlow G s t F)
    {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) :
    (unitNetwork G s t).IsMinCut S ↔ ∀ u ∈ S, ∀ v, resRelFlow G F u v → v ∈ S := by
  have hdiff := unitFlowVal_eq_cut_diff hF.1 hs ht
  rw [hF.2] at hdiff
  have hsub : (F.filter fun e => e.1 ∈ S ∧ e.2 ∉ S) ⊆ G.outArcs S := by
    intro e he
    rw [Finset.mem_filter] at he
    exact Digraph.mem_outArcs.mpr ⟨he.2.1, he.2.2, mem_arcSet.mp (hF.1.1 he.1)⟩
  have hcard_le : (F.filter fun e => e.1 ∈ S ∧ e.2 ∉ S).card ≤ (G.outArcs S).card :=
    Finset.card_le_card hsub
  have hmin_iff : (unitNetwork G s t).IsMinCut S ↔ (G.outArcs S).card = minCutSize G s t := by
    rw [← isMinSTCut_outArcs_iff_isMinCut]
    constructor
    · intro h; exact h.1.card_eq_minCutSize
    · intro hcard
      refine ⟨isMinSTCut_iff_card_eq.mpr ⟨isSTCut_outArcs G hs ht, hcard⟩, hs, ht⟩
  rw [hmin_iff]
  constructor
  · intro hcard u hu v huv
    have hout_eq : (F.filter fun e => e.1 ∈ S ∧ e.2 ∉ S) = G.outArcs S :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hin_zero : (F.filter fun e => e.1 ∉ S ∧ e.2 ∈ S).card = 0 := by omega
    have hin_empty : (F.filter fun e => e.1 ∉ S ∧ e.2 ∈ S) = ∅ :=
      Finset.card_eq_zero.mp hin_zero
    rcases huv with ⟨hadj, hnotF⟩ | hback
    · by_contra hv
      have hmem : (u, v) ∈ G.outArcs S := Digraph.mem_outArcs.mpr ⟨hu, hv, hadj⟩
      rw [← hout_eq, Finset.mem_filter] at hmem
      exact hnotF hmem.1
    · by_contra hv
      have hmem : (v, u) ∈ F.filter fun e => e.1 ∉ S ∧ e.2 ∈ S :=
        Finset.mem_filter.mpr ⟨hback, hv, hu⟩
      rw [hin_empty] at hmem
      exact Finset.notMem_empty _ hmem
  · intro hcl
    have hout_eq : (F.filter fun e => e.1 ∈ S ∧ e.2 ∉ S) = G.outArcs S := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Digraph.mem_outArcs]
      constructor
      · rintro ⟨hmem, hu, hv⟩; exact ⟨hu, hv, mem_arcSet.mp (hF.1.1 hmem)⟩
      · rintro ⟨hu, hv, hadj⟩
        refine ⟨?_, hu, hv⟩
        by_contra hnotF
        exact hv (hcl u hu v (Or.inl ⟨hadj, hnotF⟩))
    have hin_empty : (F.filter fun e => e.1 ∉ S ∧ e.2 ∈ S) = ∅ := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨hmem, hu, hv⟩
      exact hu (hcl v hv u (Or.inr hmem))
    rw [hout_eq, hin_empty] at hdiff
    simp only [Finset.card_empty, Nat.cast_zero, sub_zero] at hdiff
    omega

/-- Any maximum arc-disjoint family `P : Fin (minCutSize G s t) → List V` of simple `s`–`t`
dipaths defines a maximum unit flow `pathArcSet P`. -/
theorem pathArcSet_isMaxUnitFlow {G : Digraph V} [DecidableRel G.Adj] {s t : V} (hst : s ≠ t)
    {P : Fin (minCutSize G s t) → List V}
    (hP : ∀ i, G.IsDipath s t (P i)) (hdisj : Digraph.ArcDisjoint P) :
    IsMaxUnitFlow G s t (pathArcSet P) := by
  have hEP_sub : pathArcSet P ⊆ arcSet G := by
    intro e he
    obtain ⟨i, hi⟩ := mem_pathArcSet.mp he
    exact mem_arcSet.mpr ((Digraph.isChain_iff_forall_mem_zip_tail.mp (hP i).2.2.2) e hi)
  have hzip_eq : ∀ l : List V, l.zip l.tail = pathArcs l := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      cases l with
      | nil => rfl
      | cons b rest =>
        simp only [List.tail_cons, List.zip_cons_cons, pathArcs_cons_cons]
        congr 1
  have hnet_eq : ∀ u : V, unitNetOut (pathArcSet P) u =
      ∑ i : Fin (minCutSize G s t), unitNetOut ((P i).zip (P i).tail).toFinset u := by
    intro u
    have hdisj_fin : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (minCutSize G s t))) :
        Set (Fin (minCutSize G s t))) (fun i => ((P i).zip (P i).tail).toFinset) := by
      intro i _ j _ hij
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e hei hej
      rw [List.mem_toFinset] at hei hej
      exact hdisj hij e hei hej
    have hfilt1 : (pathArcSet P).filter (fun e => e.1 = u) =
        Finset.univ.biUnion fun i => (((P i).zip (P i).tail).toFinset).filter (fun e => e.1 = u) :=
      by ext e; simp [mem_pathArcSet]
    have hfilt2 : (pathArcSet P).filter (fun e => e.2 = u) =
        Finset.univ.biUnion fun i => (((P i).zip (P i).tail).toFinset).filter (fun e => e.2 = u) :=
      by ext e; simp [mem_pathArcSet]
    have hc1 : ((pathArcSet P).filter fun e => e.1 = u).card =
        ∑ i, ((((P i).zip (P i).tail).toFinset).filter fun e => e.1 = u).card := by
      rw [hfilt1, Finset.card_biUnion]
      intro i hi j hj hij
      exact (hdisj_fin hi hj hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hc2 : ((pathArcSet P).filter fun e => e.2 = u).card =
        ∑ i, ((((P i).zip (P i).tail).toFinset).filter fun e => e.2 = u).card := by
      rw [hfilt2, Finset.card_biUnion]
      intro i hi j hj hij
      exact (hdisj_fin hi hj hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    unfold unitNetOut
    rw [hc1, hc2, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  have hsingle : ∀ (i : Fin (minCutSize G s t)) (u : V),
      unitNetOut ((P i).zip (P i).tail).toFinset u =
        (if u = s then 1 else 0) - (if u = t then 1 else 0) := by
    intro i u
    have hsign := sum_pathArcs_sign (hP i).1 (hP i).2.1 (hP i).2.2.1 u
    have h1 : (∑ v : V, if (u, v) ∈ pathArcs (P i) then (1 : ℤ) else 0) =
        ((((P i).zip (P i).tail).toFinset.filter fun e => e.1 = u).card : ℤ) := by
      have hnat := card_filter_fst_eq ((P i).zip (P i).tail).toFinset u
      have hconv : (∑ v : V, if (u, v) ∈ pathArcs (P i) then (1 : ℕ) else 0) =
          (((P i).zip (P i).tail).toFinset.filter fun e => e.1 = u).card := by
        simpa only [List.mem_toFinset, hzip_eq] using hnat
      simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using
        congrArg (Nat.cast (R := ℤ)) hconv
    have h2 : (∑ v : V, if (v, u) ∈ pathArcs (P i) then (1 : ℤ) else 0) =
        ((((P i).zip (P i).tail).toFinset.filter fun e => e.2 = u).card : ℤ) := by
      have hnat := card_filter_snd_eq ((P i).zip (P i).tail).toFinset u
      have hconv : (∑ v : V, if (v, u) ∈ pathArcs (P i) then (1 : ℕ) else 0) =
          (((P i).zip (P i).tail).toFinset.filter fun e => e.2 = u).card := by
        simpa only [List.mem_toFinset, hzip_eq] using hnat
      simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using
        congrArg (Nat.cast (R := ℤ)) hconv
    rw [Finset.sum_sub_distrib, h1, h2] at hsign
    unfold unitNetOut
    have hs_eq : (s = u) ↔ (u = s) := eq_comm
    have ht_eq : (t = u) ↔ (u = t) := eq_comm
    simpa only [hs_eq, ht_eq] using hsign
  refine ⟨⟨hEP_sub, fun v hvs hvt => ?_⟩, ?_⟩
  · rw [hnet_eq v]
    simp [hsingle, hvs, hvt]
  · unfold unitFlowVal
    rw [hnet_eq s]
    simp [hsingle, hst]

/-- Equivalence of closures under ANY maximum unit flow `F` and ANY maximum arc-disjoint path
family `P`: for every seed `A` with `s ∈ A`, `t` belongs to `resClosureFlow G F A` iff `t` belongs
to `resClosure G P A`, and whenever `t` is absent both closures are identical. -/
theorem resClosureFlow_eq_resClosure {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    {F : Finset (V × V)} (hF : IsMaxUnitFlow G s t F)
    {P : Fin (minCutSize G s t) → List V}
    (hP : ∀ i, G.IsDipath s t (P i)) (hdisj : Digraph.ArcDisjoint P)
    {A : Finset V} (hs : s ∈ A) :
    (t ∈ resClosureFlow G F A ↔ t ∈ resClosure G P A) ∧
      (t ∉ resClosureFlow G F A → resClosureFlow G F A = resClosure G P A) := by
  have h1 : t ∉ resClosureFlow G F A → resClosure G P A ⊆ resClosureFlow G F A := by
    intro ht
    have hsF : s ∈ resClosureFlow G F A := subset_resClosureFlow G F A hs
    have hmin : (unitNetwork G s t).IsMinCut (resClosureFlow G F A) :=
      (isMinCut_iff_resRelFlow_closed hF hsF ht).mpr fun u hu v huv =>
        resClosureFlow_closed hu huv
    have hclP := (isMinCut_iff_resRel_closed hP hdisj hsF ht).mp hmin
    exact resClosure_subset_of_closed (subset_resClosureFlow G F A) hclP
  have h2 : t ∉ resClosure G P A → resClosureFlow G F A ⊆ resClosure G P A := by
    intro ht
    have hsP : s ∈ resClosure G P A := subset_resClosure G P A hs
    have hmin : (unitNetwork G s t).IsMinCut (resClosure G P A) :=
      (isMinCut_iff_resRel_closed hP hdisj hsP ht).mpr fun u hu v huv =>
        resClosure_closed hu huv
    have hclF := (isMinCut_iff_resRelFlow_closed hF hsP ht).mp hmin
    exact resClosureFlow_subset_of_closed (subset_resClosure G P A) hclF
  have hiff : t ∈ resClosureFlow G F A ↔ t ∈ resClosure G P A := by
    constructor
    · intro htF; by_contra htP; exact htP (h2 htP htF)
    · intro htP; by_contra htF; exact htF (h1 htF htP)
  refine ⟨hiff, fun htF => ?_⟩
  have htP : t ∉ resClosure G P A := fun h => htF (hiff.mpr h)
  exact Finset.Subset.antisymm (h2 htP) (h1 htF)

/-- Flow-based sweeping sequence `S_0, S_1, …`: identical to `sweepVertSet` for all `i < sweepLen`
and having the exact same termination index `sweepLen`. -/
noncomputable def sweepVertSetFlow (G : Digraph V) [DecidableRel G.Adj]
    (F : Finset (V × V)) (s : V) : ℕ → Finset V
  | 0 => resClosureFlow G F {s}
  | i + 1 =>
    let S := sweepVertSetFlow G F s i
    resClosureFlow G F (S ∪ (G.outArcs S).image Prod.snd)

theorem sweepVertSetFlow_zero (G : Digraph V) [DecidableRel G.Adj] (F : Finset (V × V)) (s : V) :
    sweepVertSetFlow G F s 0 = resClosureFlow G F {s} := by rfl

theorem sweepVertSetFlow_succ (G : Digraph V) [DecidableRel G.Adj] (F : Finset (V × V)) (s : V)
    (i : ℕ) :
    sweepVertSetFlow G F s (i + 1) =
      resClosureFlow G F
        (sweepVertSetFlow G F s i ∪ (G.outArcs (sweepVertSetFlow G F s i)).image Prod.snd) :=
  by rfl

theorem source_mem_sweepVertSetFlow (G : Digraph V) [DecidableRel G.Adj]
    (F : Finset (V × V)) (s : V) (i : ℕ) : s ∈ sweepVertSetFlow G F s i := by
  induction i with
  | zero => exact subset_resClosureFlow G F {s} (Finset.mem_singleton_self s)
  | succ i ih => exact subset_resClosureFlow G F _ (Finset.mem_union_left _ ih)

theorem sweepVertSetFlow_closed (G : Digraph V) [DecidableRel G.Adj]
    (F : Finset (V × V)) (s : V) (i : ℕ) {u v : V}
    (hu : u ∈ sweepVertSetFlow G F s i) (huv : resRelFlow G F u v) :
    v ∈ sweepVertSetFlow G F s i := by
  cases i with
  | zero => exact resClosureFlow_closed hu huv
  | succ i => exact resClosureFlow_closed hu huv

theorem sweepVertSetFlow_mono (G : Digraph V) [DecidableRel G.Adj]
    (F : Finset (V × V)) (s : V) {i j : ℕ} (hij : i ≤ j) :
    sweepVertSetFlow G F s i ⊆ sweepVertSetFlow G F s j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  clear hij
  induction d with
  | zero => exact Finset.Subset.refl _
  | succ d ih =>
    exact ih.trans (Finset.subset_union_left.trans (subset_resClosureFlow G F _))

/-- Step equivalence: for a `resRelFlow`-closed set `S`, advancing by `(G.outArcs S).image Prod.snd`
is identical to advancing by the heads of all saturated `F`-arcs whose tail lies in `S`. -/
theorem union_image_outArcs_eq_union_flow_heads {G : Digraph V} [DecidableRel G.Adj]
    {F : Finset (V × V)} (hF_sub : F ⊆ arcSet G) {S : Finset V}
    (hcl : ∀ u ∈ S, ∀ v, resRelFlow G F u v → v ∈ S) :
    S ∪ (G.outArcs S).image Prod.snd = S ∪ (F.filter fun e => e.1 ∈ S).image Prod.snd := by
  ext v
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Digraph.mem_outArcs]
  constructor
  · rintro (hv | ⟨⟨u, w⟩, ⟨hu, hw, hadj⟩, rfl⟩)
    · exact Or.inl hv
    · by_cases hmem : (u, w) ∈ F
      · exact Or.inr ⟨(u, w), ⟨hmem, hu⟩, rfl⟩
      · exact Or.inl (hcl u hu w (Or.inl ⟨hadj, hmem⟩))
  · rintro (hv | ⟨⟨u, w⟩, ⟨hmem, hu⟩, rfl⟩)
    · exact Or.inl hv
    · by_cases hw : w ∈ S
      · exact Or.inl hw
      · exact Or.inr ⟨(u, w), ⟨hu, hw, mem_arcSet.mp (hF_sub hmem)⟩, rfl⟩

/-- Exact equality of `sweepVertSetFlow` and `sweepVertSet` up to termination. -/
theorem sweepVertSetFlow_eq_sweepVertSet {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    (hlam : 0 < minCutSize G s t) {F : Finset (V × V)} (hF : IsMaxUnitFlow G s t F)
    {P : Fin (minCutSize G s t) → List V}
    (hP : ∀ i, G.IsDipath s t (P i)) (hdisj : Digraph.ArcDisjoint P) :
    ∀ i, (i < sweepLen G hlam P hP hdisj → sweepVertSetFlow G F s i = sweepVertSet G P s i) ∧
      (i = sweepLen G hlam P hP hdisj → t ∈ sweepVertSetFlow G F s i) := by
  intro i
  induction i with
  | zero =>
    have h0 := resClosureFlow_eq_resClosure hF hP hdisj (Finset.mem_singleton_self s)
    refine ⟨fun hlt => ?_, fun heq => ?_⟩
    · have htP := target_not_mem_sweepVertSet_of_lt G hlam hP hdisj hlt
      rw [sweepVertSet_zero] at htP
      rw [sweepVertSetFlow_zero, sweepVertSet_zero]
      exact h0.2 (fun htF => htP (h0.1.mp htF))
    · have htP := target_mem_sweepVertSet_sweepLen G hlam hP hdisj
      rw [← heq, sweepVertSet_zero] at htP
      rw [sweepVertSetFlow_zero]
      exact h0.1.mpr htP
  | succ i ih =>
    refine ⟨fun hlt => ?_, fun heq => ?_⟩
    · have hprev : sweepVertSetFlow G F s i = sweepVertSet G P s i := ih.1 (by omega)
      have hsA : s ∈ sweepVertSet G P s i ∪ (G.outArcs (sweepVertSet G P s i)).image Prod.snd :=
        Finset.mem_union_left _ (source_mem_sweepVertSet G P s i)
      have hstep := resClosureFlow_eq_resClosure hF hP hdisj hsA
      have htP := target_not_mem_sweepVertSet_of_lt G hlam hP hdisj hlt
      rw [sweepVertSet_succ] at htP
      rw [sweepVertSetFlow_succ, sweepVertSet_succ, hprev]
      exact hstep.2 (fun htF => htP (hstep.1.mp htF))
    · have hprev : sweepVertSetFlow G F s i = sweepVertSet G P s i := ih.1 (by omega)
      have hsA : s ∈ sweepVertSet G P s i ∪ (G.outArcs (sweepVertSet G P s i)).image Prod.snd :=
        Finset.mem_union_left _ (source_mem_sweepVertSet G P s i)
      have hstep := resClosureFlow_eq_resClosure hF hP hdisj hsA
      have htP := target_mem_sweepVertSet_sweepLen G hlam hP hdisj
      rw [← heq, sweepVertSet_succ] at htP
      rw [sweepVertSetFlow_succ, hprev]
      exact hstep.1.mpr htP

theorem exists_target_mem_sweepVertSetFlow (G : Digraph V) [DecidableRel G.Adj] {s t : V}
    (hst : s ≠ t) (hlam : 0 < minCutSize G s t) {F : Finset (V × V)}
    (hF : IsMaxUnitFlow G s t F) :
    ∃ i, t ∈ sweepVertSetFlow G F s i := by
  obtain ⟨P, hP, hdisj⟩ := exists_menger_paths G hst
  exact ⟨sweepLen G hlam P hP hdisj,
    (sweepVertSetFlow_eq_sweepVertSet hlam hF hP hdisj _).2 rfl⟩

/-- Termination index `ℓ = k_max` of flow-based residual-closure sweeping. -/
noncomputable def sweepLenFlow (G : Digraph V) [DecidableRel G.Adj] {s t : V} (hst : s ≠ t)
    (hlam : 0 < minCutSize G s t) {F : Finset (V × V)} (hF : IsMaxUnitFlow G s t F) : ℕ := by
  classical
  exact Nat.find (exists_target_mem_sweepVertSetFlow G hst hlam hF)

theorem target_not_mem_sweepVertSetFlow_of_lt (G : Digraph V) [DecidableRel G.Adj] {s t : V}
    (hst : s ≠ t) (hlam : 0 < minCutSize G s t) {F : Finset (V × V)}
    (hF : IsMaxUnitFlow G s t F) {i : ℕ} (hi : i < sweepLenFlow G hst hlam hF) :
    t ∉ sweepVertSetFlow G F s i := by
  classical
  exact Nat.find_min (exists_target_mem_sweepVertSetFlow G hst hlam hF) hi

theorem target_mem_sweepVertSetFlow_sweepLenFlow (G : Digraph V) [DecidableRel G.Adj] {s t : V}
    (hst : s ≠ t) (hlam : 0 < minCutSize G s t) {F : Finset (V × V)}
    (hF : IsMaxUnitFlow G s t F) :
    t ∈ sweepVertSetFlow G F s (sweepLenFlow G hst hlam hF) := by
  classical
  exact Nat.find_spec (exists_target_mem_sweepVertSetFlow G hst hlam hF)

theorem sweepLenFlow_eq_sweepLen {G : Digraph V} [DecidableRel G.Adj] {s t : V} (hst : s ≠ t)
    (hlam : 0 < minCutSize G s t) {F : Finset (V × V)} (hF : IsMaxUnitFlow G s t F)
    {P : Fin (minCutSize G s t) → List V}
    (hP : ∀ i, G.IsDipath s t (P i)) (hdisj : Digraph.ArcDisjoint P) :
    sweepLenFlow G hst hlam hF = sweepLen G hlam P hP hdisj := by
  classical
  apply le_antisymm
  · exact Nat.find_min' (exists_target_mem_sweepVertSetFlow G hst hlam hF)
      ((sweepVertSetFlow_eq_sweepVertSet hlam hF hP hdisj _).2 rfl)
  · by_contra hlt
    push Not at hlt
    have hspec := target_mem_sweepVertSetFlow_sweepLenFlow G hst hlam hF
    rw [(sweepVertSetFlow_eq_sweepVertSet hlam hF hP hdisj _).1 hlt] at hspec
    exact target_not_mem_sweepVertSet_of_lt G hlam hP hdisj hlt hspec

/-- **Flow-based Algorithm 1 Correctness**: for ANY maximum `0/1` flow `F`, the sequence of vertex
sets `sweepVertSetFlow G F s i` (`i < ℓ`) yields `ℓ = k_max` pairwise-disjoint minimum `s`–`t` cuts
satisfying Properties (i)–(iv) of Lemma 4.5. -/
theorem lemma_algorithmCorrectness_flow (G : Digraph V) [DecidableRel G.Adj] {s t : V}
    (hst : s ≠ t) (hlam : 0 < minCutSize G s t) {F : Finset (V × V)}
    (hF : IsMaxUnitFlow G s t F) :
    let ℓ := sweepLenFlow G hst hlam hF
    0 < ℓ ∧
    (∀ i : Fin ℓ, IsMinSTCut G s t (G.outArcs (sweepVertSetFlow G F s i.1))) ∧
    (Pairwise fun i j : Fin ℓ =>
      Disjoint (G.outArcs (sweepVertSetFlow G F s i.1))
        (G.outArcs (sweepVertSetFlow G F s j.1))) ∧
    (∀ (r : ℕ) (C : Fin r → MinCut G s t),
      (Pairwise fun a b => Disjoint (C a).edges (C b).edges) → r ≤ ℓ) ∧
    (∀ i j : Fin ℓ, i ≤ j →
      CutLE G s t (G.outArcs (sweepVertSetFlow G F s i.1))
        (G.outArcs (sweepVertSetFlow G F s j.1))) ∧
    G.outArcs (sweepVertSetFlow G F s 0) = (leftmostMinCut G hst).edges ∧
    (G.outArcs (sweepVertSetFlow G F s (ℓ - 1)) ∩ (rightmostMinCut G hst).edges).Nonempty := by
  obtain ⟨P, hP, hdisj⟩ := exists_menger_paths G hst
  have hlen := sweepLenFlow_eq_sweepLen hst hlam hF hP hdisj
  have hmain := lemma_algorithmCorrectness G hst hlam hP hdisj
  have hset : ∀ i < sweepLenFlow G hst hlam hF,
      sweepVertSetFlow G F s i = sweepVertSet G P s i := fun i hi =>
    (sweepVertSetFlow_eq_sweepVertSet hlam hF hP hdisj i).1 (hlen ▸ hi)
  dsimp only at hmain ⊢
  obtain ⟨hpos, hpair, hmax, hmono, hfirst, hlast⟩ := hmain
  refine ⟨hlen ▸ hpos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [hset i.1 i.2, ← disjointSweep_edges G hlam hP hdisj ⟨i.1, hlen ▸ i.2⟩]
    exact (disjointSweep G hlam P hP hdisj ⟨i.1, hlen ▸ i.2⟩).isMin
  · intro i j hij
    rw [hset i.1 i.2, hset j.1 j.2]
    have hne : (⟨i.1, hlen ▸ i.2⟩ : Fin (sweepLen G hlam P hP hdisj)) ≠ ⟨j.1, hlen ▸ j.2⟩ := by
      intro h; exact hij (Fin.ext (Fin.mk.inj h))
    simpa only [disjointSweep_edges] using hpair hne
  · intro r C hC; rw [hlen]; exact hmax r C hC
  · intro i j hij
    rw [hset i.1 i.2, hset j.1 j.2]
    have hle : (⟨i.1, hlen ▸ i.2⟩ : Fin (sweepLen G hlam P hP hdisj)) ≤ ⟨j.1, hlen ▸ j.2⟩ := hij
    have hcut := (minCut_le_iff_cutLE).mp (hmono.monotone hle)
    simpa only [disjointSweep_edges] using hcut
  · have h0 : 0 < sweepLenFlow G hst hlam hF := hlen ▸ hpos
    rw [hset 0 h0, ← disjointSweep_edges G hlam hP hdisj ⟨0, hpos⟩]
    exact congrArg MinCut.edges hfirst
  · have h0 : 0 < sweepLenFlow G hst hlam hF := hlen ▸ hpos
    rw [hset (sweepLenFlow G hst hlam hF - 1) (by omega), hlen,
      ← disjointSweep_edges G hlam hP hdisj ⟨sweepLen G hlam P hP hdisj - 1, by omega⟩]
    exact hlast

/-! ### Part 2: Pruned Augmented Path Graph Equivalence (Foundation for Lemma 4.10) -/

/-- **Rightmost-shortcut pruning preserves all minimum `s`–`t` cuts**: let `P` be a maximum family
of arc-disjoint `s`–`t` dipaths in `G`, and let `H'` be an `AugmentedPathGraph` with the same
paths `P` whose `nonPathArcs` is a subset of `(augmentedPathGraph G P).nonPathArcs` such that for
every `(u, v) ∈ (augmentedPathGraph G P).nonPathArcs` and every path `i` containing `v`, `H'`
contains some arc `(u, v')` to a vertex `v'` at or after `v` on `P i`. Then `H'` has the exact
same set of minimum `s`–`t` cuts as `G`. -/
theorem prunedAugPathGraph_same_minCuts {G : Digraph V} [DecidableRel G.Adj] {s t : V}
    {P : Fin (minCutSize G s t) → List V}
    (hP : ∀ i, G.IsDipath s t (P i)) (hdisj : Digraph.ArcDisjoint P)
    (H' : AugmentedPathGraph V)
    (hverts : H'.verts = pathVertSet P)
    (hs : H'.s = s) (ht : H'.t = t) (hht : H'.height = minCutSize G s t)
    (hpaths : HEq H'.paths P)
    (hsub_np : H'.nonPathArcs ⊆ (augmentedPathGraph G P).nonPathArcs)
    (hright : ∀ (u v : V), (u, v) ∈ (augmentedPathGraph G P).nonPathArcs →
      ∀ (i : Fin (minCutSize G s t)) (kv : ℕ) (hkv : kv < (P i).length),
        (P i)[kv]'hkv = v →
        ∃ (kv' : ℕ) (hkv' : kv' < (P i).length),
          kv ≤ kv' ∧ (u, (P i)[kv']'hkv') ∈ H'.nonPathArcs) :
    ∀ X : Finset (V × V), IsMinSTCut G s t X ↔ H'.IsMinCut X := by
  rcases H' with ⟨verts', s', t', height', paths', np'⟩
  dsimp only at hverts hs ht hht hpaths hsub_np hright
  subst verts' s' t' height'
  cases hpaths
  intro X
  rw [claim_pathGraphSameSet G hP hdisj X, AugmentedPathGraph.isMinCut_iff,
    AugmentedPathGraph.isMinCut_iff, augmentedPathGraph_pathArcSet, augmentedPathGraph_s,
    augmentedPathGraph_t, augmentedPathGraph_height]
  dsimp only
  constructor
  · rintro ⟨hXsub, hXcard, hno⟩
    refine ⟨hXsub, hXcard, fun hreach => hno ?_⟩
    have hlift : ∀ v,
        Relation.ReflTransGen
          (fun a b => ((a, b) ∈ pathArcSet P ∧ (a, b) ∉ X) ∨ (a, b) ∈ np') s v →
        Relation.ReflTransGen
          (fun a b => ((a, b) ∈ pathArcSet P ∧ (a, b) ∉ X) ∨
            (a, b) ∈ (augmentedPathGraph G P).nonPathArcs) s v := by
      intro v hv
      induction hv with
      | refl => exact Relation.ReflTransGen.refl
      | @tail a b _ hab ih => exact ih.tail (hab.imp id fun h => hsub_np h)
    exact hlift t hreach
  · rintro ⟨hXsub, hXcard, hno⟩
    refine ⟨hXsub, hXcard, fun hreach => ?_⟩
    let stepH' : V → V → Prop := fun a b =>
      ((a, b) ∈ pathArcSet P ∧ (a, b) ∉ X) ∨ (a, b) ∈ np'
    let stepH : V → V → Prop := fun a b =>
      ((a, b) ∈ pathArcSet P ∧ (a, b) ∉ X) ∨ (a, b) ∈ (augmentedPathGraph G P).nonPathArcs
    let S' : V → Prop := fun v => Relation.ReflTransGen stepH' s v
    have hsS' : S' s := Relation.ReflTransGen.refl
    have htS' : ¬ S' t := hno
    have hhit : ∀ i : Fin (minCutSize G s t),
        ∃ e ∈ (P i).zip (P i).tail, e ∈ X ∧ S' e.1 ∧ ¬ S' e.2 := by
      intro i
      have hzip_eq : (P i).zip (P i).tail = pathArcs (P i) := by
        clear hno hreach hright hsub_np
        induction (P i) with
        | nil => rfl
        | cons a l ih =>
          cases l with
          | nil => rfl
          | cons b rest =>
            simp only [List.tail_cons, List.zip_cons_cons, pathArcs_cons_cons]
            congr 1
      obtain ⟨e, he, hSa, hSb⟩ := exists_mem_pathArcs_boundary S' (hP i).2.1 (hP i).2.2.1 hsS' htS'
      rw [← hzip_eq] at he
      refine ⟨e, he, ?_, hSa, hSb⟩
      by_contra hnotX
      exact hSb (hSa.tail (Or.inl ⟨mem_pathArcSet.mpr ⟨i, he⟩, hnotX⟩))
    choose f hf_mem hfX hf1 hf2 using hhit
    have hf_inj : Function.Injective f := by
      intro i j hij
      by_contra hne
      exact hdisj hne (f i) (hf_mem i) (hij ▸ hf_mem j)
    have hX_eq_img : Finset.univ.image f = X := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro e he
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
        exact hfX i
      · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin, hXcard]
    have hprefix : ∀ (i : Fin (minCutSize G s t)) (a b : ℕ)
        (ha : a < (P i).length) (hb : b < (P i).length),
        a ≤ b → S' ((P i)[b]'hb) → S' ((P i)[a]'ha) := by
      intro i a b ha hb hab hSb
      by_contra hnotSa
      obtain ⟨r, hr, hgetr⟩ := List.getElem_of_mem (hf_mem i)
      have hzip_len : ((P i).zip (P i).tail).length = (P i).length - 1 := by
        rw [List.length_zip, List.length_tail]; omega
      have hget_pair : ∀ (k : ℕ) (hk : k < ((P i).zip (P i).tail).length),
          ((P i).zip (P i).tail)[k]'hk =
            ((P i)[k]'(by omega), (P i)[k + 1]'(by omega)) := fun k hk => by
        simp [List.getElem_zip, List.getElem_tail]
      have hnotX_of_ne : ∀ (k : ℕ) (hk : k < ((P i).zip (P i).tail).length),
          k ≠ r → ((P i).zip (P i).tail)[k]'hk ∉ X := by
        intro k hk hne hmemX
        rw [← hX_eq_img, Finset.mem_image] at hmemX
        obtain ⟨j, _, hj⟩ := hmemX
        have hij : j = i := by
          by_contra hji
          exact hdisj hji _ (hf_mem j) (hj ▸ List.getElem_mem hk)
        subst j
        rw [← hgetr] at hj
        have h1 := congrArg Prod.fst hj
        rw [hget_pair r hr, hget_pair k hk] at h1
        dsimp only at h1
        exact hne ((List.Nodup.getElem_inj_iff (hP i).1).mp h1.symm)
      have hle_r_in : ∀ k (hk : k < (P i).length), k ≤ r → S' ((P i)[k]'hk) := by
        intro k
        induction k with
        | zero =>
          intro hk _
          have h0 : (P i)[0]'hk = s := by
            have := (hP i).2.1
            rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hk, Option.some.injEq] at this
            exact this
          exact h0.symm ▸ hsS'
        | succ k ihk =>
          intro hk hkr
          have hprev := ihk (by omega) (by omega)
          have hkl : k < ((P i).zip (P i).tail).length := by omega
          have hstep_arc : ((P i)[k]'(by omega), (P i)[k + 1]'hk) ∈ pathArcSet P :=
            mem_pathArcSet.mpr ⟨i, (hget_pair k hkl) ▸ List.getElem_mem hkl⟩
          have hnotX' : ((P i)[k]'(by omega), (P i)[k + 1]'hk) ∉ X :=
            (hget_pair k hkl) ▸ hnotX_of_ne k hkl (by omega)
          exact hprev.tail (Or.inl ⟨hstep_arc, hnotX'⟩)
      have hgt_r_not : ∀ k (hk : k < (P i).length), r < k → ¬ S' ((P i)[k]'hk) := by
        intro k hk hrk hSk
        have hprop : ∀ d (hd : k + d < (P i).length), S' ((P i)[k + d]'hd) := by
          intro d
          induction d with
          | zero => intro _; exact hSk
          | succ d ihd =>
            intro hd
            have hprev := ihd (by omega)
            have hkl : k + d < ((P i).zip (P i).tail).length := by omega
            have hstep_arc : ((P i)[k + d]'(by omega), (P i)[k + d + 1]'hd) ∈ pathArcSet P :=
              mem_pathArcSet.mpr ⟨i, (hget_pair (k + d) hkl) ▸ List.getElem_mem hkl⟩
            have hnotX' : ((P i)[k + d]'(by omega), (P i)[k + d + 1]'hd) ∉ X :=
              (hget_pair (k + d) hkl) ▸ hnotX_of_ne (k + d) hkl (by omega)
            exact hprev.tail (Or.inl ⟨hstep_arc, hnotX'⟩)
        have hlast : (P i)[(P i).length - 1]'(by omega) = t := by
          have := (hP i).2.2.1
          rw [List.getLast?_eq_getElem?,
            List.getElem?_eq_getElem (show (P i).length - 1 < (P i).length by omega),
            Option.some.injEq] at this
          exact this
        have hSt : S' t := by
          have := hprop ((P i).length - 1 - k) (by omega)
          have heq : k + ((P i).length - 1 - k) = (P i).length - 1 := by omega
          simp only [heq, hlast] at this
          exact this
        exact htS' hSt
      by_cases har : a ≤ r
      · exact hnotSa (hle_r_in a ha har)
      · exact hgt_r_not b hb (by omega) hSb
    have hS'_closed : ∀ u v, S' u → stepH u v → S' v := by
      intro u v hSu huv
      rcases huv with h1 | hnp
      · exact hSu.tail (Or.inl h1)
      · have hv_mem : v ∈ pathVertSet P :=
          ((mem_augmentedPathGraph_nonPathArcs G P (u, v)).mp hnp).2.1
        obtain ⟨i, hi⟩ := mem_pathVertSet.mp hv_mem
        obtain ⟨kv, hkv, hgetv⟩ := List.getElem_of_mem hi
        obtain ⟨kv', hkv', hle, hnp'⟩ := hright u v hnp i kv hkv hgetv
        have hSv' : S' ((P i)[kv']'hkv') := hSu.tail (Or.inr hnp')
        exact hgetv ▸ hprefix i kv kv' hkv hkv' hle hSv'
    have hSt : S' t := by
      have hgen : ∀ v, Relation.ReflTransGen stepH s v → S' v := by
        intro v hv
        induction hv with
        | refl => exact hsS'
        | @tail a b _ hab ih => exact hS'_closed a b ih hab
      exact hgen t hreach
    exact htS' hSt

end UnitFlows

end Papers.arxiv_2303_07290

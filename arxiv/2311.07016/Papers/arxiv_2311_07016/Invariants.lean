module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juntong Luo, Scott Sallinen, Matei Ripeanu,
   "Maximum Flow on Highly Dynamic Graphs", arXiv:2311.07016, https://arxiv.org/abs/2311.07016.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_07016.Defs
public import Mathlib.Data.Finset.Lattice.Fold

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vertex-Local Invariants, Dynamic Updates, and Local Operations

This module proves the core mathematical results of Sections 4.1, 4.2, and 4.5 of
Juntong Luo, Scott Sallinen, and Matei Ripeanu, *"Maximum Flow on Highly Dynamic Graphs"*
(`arXiv:2311.07016`):

## Main results

- `Papers.arxiv_2311_07016.no_augmentingPath_of_vertexLocalInvariants` and
  `Papers.arxiv_2311_07016.isMaxFlow_of_vertexLocalInvariants`: the Section 4.1 proof that
  vertex-local Invariants 1a, 1b, 2a, and 2b imply a valid maximum flow (`main.tex:235-240`).
- `Papers.arxiv_2311_07016.cutCapacity_eq_of_agree_relevant`,
  `Papers.arxiv_2311_07016.maxFlow_value_eq_of_agree_relevant`, and
  `Papers.arxiv_2311_07016.isMaxFlow_liftFlowFromEffective`: ignoring self-loops, edges into
  `s`, and edges out of `t` preserves all `s`-`t` cut capacities and the maximum flow value
  (`main.tex:397,408`).
- `Papers.arxiv_2311_07016.capacity_decrease_forced_return`: forced reverse flow restores
  Invariant 1a after a capacity decrease (`main.tex:252`).
- `Papers.arxiv_2311_07016.sum_excess_eq_zero_of_disconnected`,
  `Papers.arxiv_2311_07016.exists_neg_excess_resReachable_in_disconnected`, and
  `Papers.arxiv_2311_07016.height_lt_card_of_disconnected_pos_excess`: exact positive/negative
  excess balance and residual reachability to negative-excess vertices inside subgraphs
  disconnected from `s` and `t` (`main.tex:258-260`).
- `Papers.arxiv_2311_07016.sum_pos_resCap_out_ge_excess` and
  `Papers.arxiv_2311_07016.sum_pos_resCap_in_ge_neg_excess`: every active vertex has sufficient
  residual capacity to unload all its positive or negative excess (`main.tex:323`).
- `Papers.arxiv_2311_07016.pushPos_preserves_invariants`,
  `Papers.arxiv_2311_07016.pushNeg_preserves_invariants`,
  `Papers.arxiv_2311_07016.liftPos_preserves_invariant2b`,
  `Papers.arxiv_2311_07016.liftNeg_preserves_negHeightInvariant`, and
  `Papers.arxiv_2311_07016.restoreHeight_restores_local`: invariant preservation for local push,
  lift, and height-restoration operations (`main.tex:305-367`).
-/

public section

namespace Papers.arxiv_2311_07016

open Cslib.Algorithms.Lean.MaxFlow

section PathBound

variable {V : Type*}

/-- Along any residual walk `p` from `u` to `w`, Invariant 2b bounds the height difference by
the path length: `h(u) ≤ h(w) + len(p)` (`main.tex:239`). -/
theorem height_le_add_length_of_path {N : Network V} {f : DynamicPreflow N} {h : V → ℕ∞}
    (h2b : Invariant2b f h) :
    ∀ {p : List V} {u w : V},
      p.head? = some u → p.getLast? = some w →
      (∀ e ∈ pathArcs p, 0 < f.resCap e.1 e.2) →
      h u ≤ h w + ((pathArcs p).length : ℕ∞)
  | [], _, _, hu, _, _ => by simp at hu
  | [x], u, w, hu, hw, _ => by
      simp only [List.head?_cons, Option.some.injEq] at hu
      simp only [List.getLast?_singleton, Option.some.injEq] at hw
      subst hu; subst hw
      simp [pathArcs]
  | a :: b :: rest, u, w, hu, hw, hp => by
      simp only [List.head?_cons, Option.some.injEq] at hu
      subst hu
      have hw' : (b :: rest).getLast? = some w := by
        simpa only [List.getLast?_cons_cons] using hw
      have hab : 0 < f.resCap a b := hp (a, b) (by simp [pathArcs])
      have hrest : ∀ e ∈ pathArcs (b :: rest), 0 < f.resCap e.1 e.2 :=
        fun e he => hp e (by simp [pathArcs, he])
      have ih := height_le_add_length_of_path h2b rfl hw' hrest
      have hstep : h a ≤ h b + 1 := (invariant2b_iff.mp h2b) a b hab
      have hlen : (pathArcs (a :: b :: rest)).length = (pathArcs (b :: rest)).length + 1 := by
        simp [pathArcs]
      rw [hlen, Nat.cast_add, Nat.cast_one]
      calc h a ≤ h b + 1 := hstep
        _ ≤ (h w + ((pathArcs (b :: rest)).length : ℕ∞)) + 1 := add_le_add_left ih 1
        _ = h w + (((pathArcs (b :: rest)).length : ℕ∞) + 1) := add_assoc _ _ _

end PathBound

section GlobalCorrectness

variable {V : Type*} [Fintype V]

/-- Under Invariant 2b, residual reachability from `u` to `w` implies
`h(u) + 1 ≤ h(w) + |V|` (`main.tex:239`). -/
theorem height_le_add_card_of_resReachable {N : Network V} {f : DynamicPreflow N} {h : V → ℕ∞}
    (h2b : Invariant2b f h) {u w : V} (hr : f.ResReachable u w) :
    h u + 1 ≤ h w + (Fintype.card V : ℕ∞) := by
  classical
  have hr' : Relation.ReflTransGen (fun x y => 0 < f.resCap x y) u w :=
    (f.resReachable_iff u w).mp hr
  obtain ⟨p, hnodup, hhead, hlast, harcs⟩ := exists_nodup_list_of_reflTransGen hr'
  have hpne : p ≠ [] := by
    intro hnil
    simp [hnil] at hhead
  have hbound := height_le_add_length_of_path h2b hhead hlast harcs
  have hlen_nat : (pathArcs p).length + 1 ≤ Fintype.card V := by
    rw [length_pathArcs_add_one hpne]
    exact hnodup.length_le_card
  have hlen_enat : ((pathArcs p).length : ℕ∞) + 1 ≤ (Fintype.card V : ℕ∞) := by
    rw [← Nat.cast_one, ← Nat.cast_add]
    exact Nat.cast_le.mpr hlen_nat
  calc h u + 1 ≤ (h w + ((pathArcs p).length : ℕ∞)) + 1 := add_le_add_left hbound 1
    _ = h w + (((pathArcs p).length : ℕ∞) + 1) := add_assoc _ _ _
    _ ≤ h w + (Fintype.card V : ℕ∞) := add_le_add_right hlen_enat (h w)

/-- Under Invariants 2a and 2b, the sink `t` is not residually reachable from the source `s`
(`main.tex:239`). -/
theorem not_resReachable_source_sink_of_invariants {N : Network V} {f : DynamicPreflow N}
    {h : V → ℕ∞} (h2a : Invariant2a N h) (h2b : Invariant2b f h) :
    ¬ f.ResReachable N.s N.t := by
  intro hr
  have hle := height_le_add_card_of_resReachable h2b hr
  rw [h2a.sink, zero_add] at hle
  have hlt : (Fintype.card V : ℕ∞) < (Fintype.card V : ℕ∞) + 1 := by
    rw [← Nat.cast_one, ← Nat.cast_add]
    exact WithTop.coe_lt_coe.mpr (Nat.lt_succ_self _)
  have hcontra : (Fintype.card V : ℕ∞) + 1 ≤ (Fintype.card V : ℕ∞) :=
    (add_le_add_left h2a.source 1).trans hle
  exact not_lt_of_ge hcontra hlt

/-- **Section 4.1 (Maximum Flow, no augmenting path)** (`main.tex:239`):
Under Vertex-Local Invariants 1a, 1b, 2a, and 2b, the induced flow admits no augmenting path in
its residual graph `G_f`. -/
theorem no_augmentingPath_of_vertexLocalInvariants {N : Network V} {f : DynamicPreflow N}
    {h : V → ℕ∞} (H : VertexLocalInvariants f h) :
    ¬ ∃ p, (f.toFlow H.invar1a H.invar1b).IsAugmentingPath p := by
  rw [Network.Flow.exists_augmentingPath_iff_resReachable,
    f.resReachable_toFlow_iff H.invar1a H.invar1b]
  exact not_resReachable_source_sink_of_invariants H.invar2a H.invar2b

/-- **Section 4.1 Main Theorem (Local Invariants Imply Global Maximum Flow)** (`main.tex:235-240`):
Any dynamic preflow and height labeling satisfying vertex-local Invariants 1a, 1b, 2a, and 2b
induces a valid maximum flow on `N`. -/
theorem isMaxFlow_of_vertexLocalInvariants {N : Network V} {f : DynamicPreflow N} {h : V → ℕ∞}
    (H : VertexLocalInvariants f h) :
    (f.toFlow H.invar1a H.invar1b).IsMaxFlow := by
  have hst : N.s ≠ N.t := source_ne_sink_of_invariant2a H.invar2a
  rw [Network.Flow.isMaxFlow_iff_not_exists_augmentingPath _ hst]
  exact no_augmentingPath_of_vertexLocalInvariants H

/-- Under Vertex-Local Invariants 1a, 1b, 2a, and 2b, the induced maximum flow witnesses a
matching minimum `s`-`t` cut (`main.tex:102,235-240`). -/
theorem exists_minCut_of_vertexLocalInvariants [DecidableEq V] {N : Network V}
    {f : DynamicPreflow N} {h : V → ℕ∞} (H : VertexLocalInvariants f h) :
    ∃ S : Finset V, N.IsCut S ∧ N.IsMinCut S ∧
      (f.toFlow H.invar1a H.invar1b).value = (N.cutCapacity S : ℤ) := by
  have hst : N.s ≠ N.t := source_ne_sink_of_invariant2a H.invar2a
  have hmax := isMaxFlow_of_vertexLocalInvariants H
  obtain ⟨S, hS, hval⟩ := (Network.Flow.isMaxFlow_iff_exists_cut_value_eq _ hst).mp hmax
  exact ⟨S, hS, Network.Flow.isMinCut_of_value_eq_cutCapacity _ hS hval, hval⟩

/-- Specialization of `isMaxFlow_of_vertexLocalInvariants` to finite `ℕ`-valued heights
(`main.tex:230-239`). -/
theorem isMaxFlow_of_nat_vertexLocalInvariants {N : Network V} {f : DynamicPreflow N}
    {h : V → ℕ} (h1a : Invariant1a f) (h1b : Invariant1b f)
    (ht : h N.t = 0) (hs : Fintype.card V ≤ h N.s)
    (h2b : ∀ v w, 0 < f.resCap v w → h v ≤ h w + 1) :
    (f.toFlow h1a h1b).IsMaxFlow := by
  refine isMaxFlow_of_vertexLocalInvariants (h := fun v => (h v : ℕ∞)) ?_
  refine ⟨h1a, h1b, invariant2a_iff.mpr ⟨?_, ?_⟩, invariant2b_iff.mpr ?_⟩
  · simp [ht]
  · exact Nat.cast_le.mpr hs
  · intro v w hpos
    rw [← Nat.cast_one, ← Nat.cast_add]
    exact Nat.cast_le.mpr (h2b v w hpos)

/-- **Projected Vertex Count** (`main.tex:244,478-479`, Section 4.6 `Projected Vertex Count`):
Setting `h(s) = N_p` for any overestimate `N_p ≥ N_max ≥ |V|` (such as `N_p = ⌈α N_max⌉` with
`α > 1`) preserves Invariant 2a. -/
theorem projected_vertex_count_invariant2a {N : Network V} {h : V → ℕ∞} {nMax nProj : ℕ}
    (hcard : Fintype.card V ≤ nMax) (hproj : nMax ≤ nProj)
    (ht : h N.t = 0) (hs : h N.s = (nProj : ℕ∞)) :
    Invariant2a N h := by
  refine invariant2a_iff.mpr ⟨ht, ?_⟩
  rw [hs]
  exact Nat.cast_le.mpr (hcard.trans hproj)

end GlobalCorrectness

section IrrelevantEdges

variable {V : Type*} [Fintype V]

/-- Two networks whose capacities agree off self-loops, edges into `N₁.s`, and edges out of `N₁.t`
have the exact same cut capacity on every `N₁`-cut `S` (`main.tex:397,408`). -/
theorem cutCapacity_eq_of_agree_relevant [DecidableEq V] {N₁ N₂ : Network V}
    (hcap : ∀ u v, ¬ IsIgnoredEdge N₁ u v → N₁.cap u v = N₂.cap u v)
    {S : Finset V} (hS : N₁.IsCut S) :
    N₁.cutCapacity S = N₂.cutCapacity S := by
  unfold Network.cutCapacity
  refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
  have hvnot : v ∉ S := (Finset.mem_sdiff.mp hv).2
  have hnotign : ¬ IsIgnoredEdge N₁ u v := by
    rw [isIgnoredEdge_iff]
    rintro (rfl | rfl | rfl)
    · exact hvnot hu
    · exact hvnot hS.1
    · exact hS.2 hu
  exact hcap u v hnotign

/-- Every `s`-`t` cut has the exact same capacity in `effectiveNetwork N` as in `N`
(`main.tex:397`). -/
theorem cutCapacity_effectiveNetwork [DecidableEq V] (N : Network V) {S : Finset V}
    (hS : N.IsCut S) :
    (effectiveNetwork N).cutCapacity S = N.cutCapacity S := by
  symm
  refine cutCapacity_eq_of_agree_relevant (fun u v hnot => ?_) hS
  simp [effectiveNetwork_cap, hnot]

/-- Ignoring self-loops, edges into `s`, and edges out of `t` does not change the maximum flow
value (`main.tex:397`, Section 4.5 `onEdgeChanged`). -/
theorem maxFlow_value_eq_of_agree_relevant {N₁ N₂ : Network V}
    (hs : N₁.s = N₂.s) (ht : N₁.t = N₂.t) (hst : N₁.s ≠ N₁.t)
    (hcap : ∀ u v, ¬ IsIgnoredEdge N₁ u v → N₁.cap u v = N₂.cap u v)
    {f₁ : N₁.Flow} (hf₁ : f₁.IsMaxFlow) {f₂ : N₂.Flow} (hf₂ : f₂.IsMaxFlow) :
    f₁.value = f₂.value := by
  classical
  have hst₂ : N₂.s ≠ N₂.t := by rw [← hs, ← ht]; exact hst
  have hcut_iff : ∀ S : Finset V, N₁.IsCut S ↔ N₂.IsCut S := by
    intro S
    simp [Network.IsCut, hs, ht]
  obtain ⟨S₁, hS₁, hval₁⟩ := (Network.Flow.isMaxFlow_iff_exists_cut_value_eq f₁ hst).mp hf₁
  obtain ⟨S₂, hS₂, hval₂⟩ := (Network.Flow.isMaxFlow_iff_exists_cut_value_eq f₂ hst₂).mp hf₂
  have hle1 : f₁.value ≤ f₂.value := by
    have hS₂' : N₁.IsCut S₂ := (hcut_iff S₂).mpr hS₂
    calc f₁.value ≤ (N₁.cutCapacity S₂ : ℤ) := f₁.value_le_cutCapacity hS₂'
      _ = (N₂.cutCapacity S₂ : ℤ) := by
            exact_mod_cast cutCapacity_eq_of_agree_relevant hcap hS₂'
      _ = f₂.value := hval₂.symm
  have hle2 : f₂.value ≤ f₁.value := by
    have hS₁' : N₂.IsCut S₁ := (hcut_iff S₁).mp hS₁
    calc f₂.value ≤ (N₂.cutCapacity S₁ : ℤ) := f₂.value_le_cutCapacity hS₁'
      _ = (N₁.cutCapacity S₁ : ℤ) := by
            exact_mod_cast (cutCapacity_eq_of_agree_relevant hcap hS₁).symm
      _ = f₁.value := hval₁.symm
  omega

/-- Lift a valid flow on `effectiveNetwork N` to a valid flow on `N`. -/
def liftFlowFromEffective [DecidableEq V] {N : Network V}
    (g : (effectiveNetwork N).Flow) : N.Flow where
  toFun := g.toFun
  le_cap u v := (g.le_cap u v).trans (effectiveNetwork_cap_le N u v)
  conserve v hvs hvt := by
    have hvs' : v ≠ (effectiveNetwork N).s := by simpa only [effectiveNetwork_s] using hvs
    have hvt' : v ≠ (effectiveNetwork N).t := by simpa only [effectiveNetwork_t] using hvt
    exact g.conserve v hvs' hvt'

/-- Lifting a flow from `effectiveNetwork N` to `N` preserves its flow value. -/
theorem value_liftFlowFromEffective [DecidableEq V] {N : Network V}
    (g : (effectiveNetwork N).Flow) :
    (liftFlowFromEffective g).value = g.value := by
  simp only [Network.Flow.value, Network.Flow.netOut, effectiveNetwork_s]
  rfl

/-- Any maximum flow on `effectiveNetwork N` lifts to a maximum flow on `N` (`main.tex:397`). -/
theorem isMaxFlow_liftFlowFromEffective [DecidableEq V] {N : Network V} (hst : N.s ≠ N.t)
    {g : (effectiveNetwork N).Flow} (hg : g.IsMaxFlow) :
    (liftFlowFromEffective g).IsMaxFlow := by
  have hst' : (effectiveNetwork N).s ≠ (effectiveNetwork N).t := by
    simpa only [effectiveNetwork_s, effectiveNetwork_t] using hst
  obtain ⟨S, hS, hval⟩ := (Network.Flow.isMaxFlow_iff_exists_cut_value_eq g hst').mp hg
  have hSN : N.IsCut S := (effectiveNetwork_isCut_iff N S).mp hS
  rw [Network.Flow.isMaxFlow_iff_exists_cut_value_eq _ hst]
  refine ⟨S, hSN, ?_⟩
  rw [value_liftFlowFromEffective, hval, cutCapacity_effectiveNetwork N hSN]

end IrrelevantEdges

section DynamicUpdatesAndDisconnected

variable {V : Type*} [Fintype V]

/-- **Capacity Decrease Restoration** (`main.tex:252`, Section 4.2 `Capacity Decrease`):
If a capacity decrease on `(v, w)` (`v ≠ w`) produces negative residual capacity `c_f(v, w) < 0`,
forcing `w` to send `δ = -c_f(v, w)` units of flow to `v` restores `c_f'(v, w) = 0`, increases
`e(v)` by `δ`, and decreases `e(w)` by `δ`. -/
theorem capacity_decrease_forced_return [DecidableEq V] {N : Network V}
    (f : DynamicPreflow N) {v w : V} (hvw : v ≠ w) (hneg : f.resCap v w < 0) :
    let δ := -f.resCap v w
    let f' := f.addFlow w v δ
    0 < δ ∧ f'.resCap v w = 0 ∧
      f'.excess v = f.excess v + δ ∧ f'.excess w = f.excess w - δ ∧
      ∀ x y, ¬(x = w ∧ y = v) → ¬(x = v ∧ y = w) → f'.resCap x y = f.resCap x y := by
  refine ⟨by omega, ?_, ?_, ?_, ?_⟩
  · rw [f.resCap_addFlow_swap hvw.symm]
    ring
  · exact f.excess_addFlow_target hvw.symm (-f.resCap v w)
  · exact f.excess_addFlow_self hvw.symm (-f.resCap v w)
  · intro x y h1 h2
    exact f.resCap_addFlow_of_ne h1 h2 (-f.resCap v w)

/-- **Disconnected Subgraph Excess Conservation** (`main.tex:258`, Section 4.2):
In any vertex subset `C` with zero boundary flow (`f(u, w) = 0` for `u ∈ C, w ∉ C`), the sum of
all vertex excesses in `C` is `0`, so total positive excess in `C` equals total negative excess
in `C`. -/
theorem sum_excess_eq_zero_of_disconnected {N : Network V}
    (f : DynamicPreflow N) (C : Finset V)
    (hdisc : ∀ u ∈ C, ∀ w ∉ C, f u w = 0) :
    ∑ v ∈ C, f.excess v = 0 ∧
      ∑ v ∈ C.filter (fun v => 0 < f.excess v), f.excess v =
        ∑ v ∈ C.filter (fun v => f.excess v < 0), (-f.excess v) := by
  have hsumC : ∑ v ∈ C, f.excess v = 0 := by
    have hstep : ∑ v ∈ C, f.excess v = ∑ v ∈ C, ∑ u ∈ C, f u v := by
      refine Finset.sum_congr rfl fun v hv => ?_
      rw [f.excess_eq_sum_in]
      symm
      refine Finset.sum_subset (Finset.subset_univ C) fun u _ hu => ?_
      have h0 := hdisc v hv u hu
      have hs := f.skew_symm v u
      linarith
    have hneg : ∑ v ∈ C, ∑ u ∈ C, f u v = -∑ v ∈ C, ∑ u ∈ C, f u v := by
      calc ∑ v ∈ C, ∑ u ∈ C, f u v
          = ∑ u ∈ C, ∑ v ∈ C, f u v := Finset.sum_comm
        _ = ∑ u ∈ C, ∑ v ∈ C, -f v u := by
              refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
              have hs := f.skew_symm u v
              linarith
        _ = -∑ u ∈ C, ∑ v ∈ C, f v u := by simp_rw [Finset.sum_neg_distrib]
    omega
  refine ⟨hsumC, ?_⟩
  have hsplit : ∑ v ∈ C, f.excess v =
      (∑ v ∈ C.filter (fun v => 0 < f.excess v), f.excess v) +
      (∑ v ∈ C.filter (fun v => ¬ 0 < f.excess v), f.excess v) :=
    (Finset.sum_filter_add_sum_filter_not C (fun v => 0 < f.excess v) f.excess).symm
  have hnonpos : ∑ v ∈ C.filter (fun v => ¬ 0 < f.excess v), f.excess v =
      ∑ v ∈ C.filter (fun v => f.excess v < 0), f.excess v := by
    symm
    refine Finset.sum_subset ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter] at hv ⊢
      exact ⟨hv.1, by omega⟩
    · intro v hv hvnot
      simp only [Finset.mem_filter] at hv hvnot
      have hnotlt : ¬ f.excess v < 0 := fun hlt => hvnot ⟨hv.1, hlt⟩
      omega
  rw [hnonpos] at hsplit
  have hnegsum : ∑ v ∈ C.filter (fun v => f.excess v < 0), (-f.excess v) =
      -∑ v ∈ C.filter (fun v => f.excess v < 0), f.excess v :=
    Finset.sum_neg_distrib (f := fun v => f.excess v)
  omega

/-- Residual reachability restricted to a vertex subset `C`. -/
def ResReachableIn {N : Network V} (f : DynamicPreflow N) (C : Finset V) (u w : V) : Prop :=
  Relation.ReflTransGen (fun x y => x ∈ C ∧ y ∈ C ∧ 0 < f.resCap x y) u w

omit [Fintype V] in
/-- A single positive-residual arc inside `C` yields `ResReachableIn`. -/
theorem resReachableIn_single {N : Network V} {f : DynamicPreflow N} {C : Finset V} {u w : V}
    (hu : u ∈ C) (hw : w ∈ C) (hrc : 0 < f.resCap u w) :
    ResReachableIn f C u w :=
  Relation.ReflTransGen.single ⟨hu, hw, hrc⟩

/-- **Disconnected Subgraph Positive-to-Negative Cancellation Reachability** (`main.tex:258-260`):
Under Invariant 1a, in any vertex subset `C` with zero boundary flow, every vertex `u ∈ C` with
positive excess `e(u) > 0` has a residual path inside `C` to some vertex `w ∈ C` with negative
excess `e(w) < 0`. -/
theorem exists_neg_excess_resReachable_in_disconnected {N : Network V}
    {f : DynamicPreflow N} (h1a : Invariant1a f) (C : Finset V)
    (hdisc : ∀ u ∈ C, ∀ w ∉ C, f u w = 0)
    {u : V} (huC : u ∈ C) (huPos : 0 < f.excess u) :
    ∃ w ∈ C, f.excess w < 0 ∧ ResReachableIn f C u w := by
  classical
  let S : Finset V := C.filter (fun x => ResReachableIn f C u x)
  have huS : u ∈ S := Finset.mem_filter.mpr ⟨huC, Relation.ReflTransGen.refl⟩
  have hSC : S ⊆ C := Finset.filter_subset _ _
  have hsum_le : ∑ y ∈ S, f.excess y ≤ 0 := by
    have hsplit : ∑ y ∈ S, f.excess y =
        (∑ y ∈ S, ∑ x ∈ S, f x y) + ∑ y ∈ S, ∑ x ∈ Finset.univ \ S, f x y := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [f.excess_eq_sum_in, ← Finset.sum_sdiff (Finset.subset_univ S), add_comm]
    have hinner : ∑ y ∈ S, ∑ x ∈ S, f x y = 0 := by
      have hneg : ∑ y ∈ S, ∑ x ∈ S, f x y = -∑ y ∈ S, ∑ x ∈ S, f x y := by
        calc ∑ y ∈ S, ∑ x ∈ S, f x y
            = ∑ x ∈ S, ∑ y ∈ S, f x y := Finset.sum_comm
          _ = ∑ x ∈ S, ∑ y ∈ S, -f y x := by
                refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
                have hs := f.skew_symm x y
                linarith
          _ = -∑ x ∈ S, ∑ y ∈ S, f y x := by simp_rw [Finset.sum_neg_distrib]
      omega
    rw [hinner, zero_add] at hsplit
    rw [hsplit]
    refine Finset.sum_nonpos fun y hy => Finset.sum_nonpos fun x hx => ?_
    have hyC : y ∈ C := hSC hy
    have hyReach : ResReachableIn f C u y := (Finset.mem_filter.mp hy).2
    have hxnotS : x ∉ S := (Finset.mem_sdiff.mp hx).2
    by_cases hxC : x ∈ C
    · have hnotpos : ¬ 0 < f.resCap y x := by
        intro hpos
        have hxReach : ResReachableIn f C u x :=
          Relation.ReflTransGen.tail hyReach ⟨hyC, hxC, hpos⟩
        exact hxnotS (Finset.mem_filter.mpr ⟨hxC, hxReach⟩)
      have hres0 : f.resCap y x = 0 := by
        have hge := (invariant1a_iff.mp h1a) y x
        omega
      have hfyx : f y x = (N.cap y x : ℤ) := by
        have hdef := f.resCap_eq y x
        omega
      have hs := f.skew_symm y x
      omega
    · have h0 := hdisc y hyC x hxC
      have hs := f.skew_symm y x
      linarith
  by_contra hnone
  push Not at hnone
  have hall_nonneg : ∀ y ∈ S, 0 ≤ f.excess y := by
    intro y hy
    by_contra hlt
    push Not at hlt
    exact hnone y (hSC hy) hlt (Finset.mem_filter.mp hy).2
  have hsum_pos : 0 < ∑ y ∈ S, f.excess y := by
    rw [← Finset.add_sum_erase _ _ huS]
    have hrest_nonneg : 0 ≤ ∑ y ∈ S.erase u, f.excess y :=
      Finset.sum_nonneg fun y hy => hall_nonneg y (Finset.mem_of_mem_erase hy)
    omega
  omega

/-- **Height Bound Pulling Positive Flow to Negative Excess in Disconnected Subgraphs**
(`main.tex:260`, Section 4.2):
When `h(v) = 0` for vertices with negative excess (`e(v) < 0`) and Invariants 1a and 2b hold,
every positive-excess vertex `u` in a disconnected component `C` has finite height strictly below
`|C|`, ensuring positive flow is pulled toward the stationary negative-excess vertices. -/
theorem height_lt_card_of_disconnected_pos_excess {N : Network V}
    {f : DynamicPreflow N} {h : V → ℕ∞}
    (h1a : Invariant1a f) (h2b : Invariant2b f h) (C : Finset V)
    (hdisc : ∀ u ∈ C, ∀ w ∉ C, f u w = 0)
    (hnegZero : ∀ x ∈ C, f.excess x < 0 → h x = 0)
    {u : V} (huC : u ∈ C) (huPos : 0 < f.excess u) :
    h u < (C.card : ℕ∞) := by
  classical
  obtain ⟨w, hwC, hwNeg, hwReach⟩ :=
    exists_neg_excess_resReachable_in_disconnected h1a C hdisc huC huPos
  obtain ⟨p, hnodup, hhead, hlast, harcs⟩ := exists_nodup_list_of_reflTransGen hwReach
  have hpne : p ≠ [] := by
    intro hnil
    simp [hnil] at hhead
  have hres_arcs : ∀ e ∈ pathArcs p, 0 < f.resCap e.1 e.2 :=
    fun e he => (harcs e he).2.2
  have hbound := height_le_add_length_of_path h2b hhead hlast hres_arcs
  rw [hnegZero w hwC hwNeg, zero_add] at hbound
  have hsubC : ∀ x ∈ p, x ∈ C := by
    intro x hx
    cases p with
    | nil => cases hx
    | cons a rest =>
        have hau : a = u := Option.some.inj (by simpa using hhead)
        subst hau
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact huC
        · cases rest with
          | nil => cases hmem
          | cons b tail =>
              by_cases hxa : x = a
              · exact hxa ▸ huC
              · have hnehead : (a :: b :: tail).head? ≠ some x := by
                  simp [Ne.symm hxa]
                obtain ⟨pred, hpred⟩ := exists_mem_pathArcs_snd_eq hx hnehead
                exact (harcs (pred, x) hpred).2.1
  have hplen : p.length ≤ C.card := by
    have hsub : p.toFinset ⊆ C := fun x hx => hsubC x (List.mem_toFinset.mp hx)
    calc p.length = p.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
      _ ≤ C.card := Finset.card_le_card hsub
  have harclen : (pathArcs p).length < C.card := by
    have hadd := length_pathArcs_add_one hpne
    omega
  exact lt_of_le_of_lt hbound (WithTop.coe_lt_coe.mpr harclen)

end DynamicUpdatesAndDisconnected

section LocalOperations

variable {V : Type*} [Fintype V]

/-- **Sufficient Outgoing Residual Capacity** (`main.tex:323`, Section 4.5 `lift`):
Under Invariant 1a, the sum of positive outgoing residual capacities at any vertex `v` is at least
`e(v)` (in fact `∑ w, c_f(v, w) = ∑ w, c(v, w) + e(v) ≥ e(v)`). -/
theorem sum_pos_resCap_out_ge_excess {N : Network V} {f : DynamicPreflow N}
    (h1a : Invariant1a f) (v : V) :
    f.excess v ≤ ∑ w ∈ Finset.univ.filter (fun w => 0 < f.resCap v w), f.resCap v w := by
  have hsum_all : ∑ w : V, f.resCap v w = (∑ w : V, (N.cap v w : ℤ)) + f.excess v := by
    have h1 : ∀ w : V, f.resCap v w = (N.cap v w : ℤ) - f v w := fun w => f.resCap_eq v w
    simp_rw [h1, Finset.sum_sub_distrib]
    rw [f.excess_eq_neg_sum_out v]
    ring
  have hsum_eq : ∑ w : V, f.resCap v w =
      ∑ w ∈ Finset.univ.filter (fun w => 0 < f.resCap v w), f.resCap v w := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    have hge := (invariant1a_iff.mp h1a) v w
    omega
  have hcap_nonneg : 0 ≤ ∑ w : V, (N.cap v w : ℤ) :=
    Finset.sum_nonneg fun w _ => Int.natCast_nonneg _
  omega

/-- Every vertex with positive excess has an outgoing edge of positive residual capacity
(`main.tex:323`). -/
theorem exists_pos_resCap_out_of_excess_pos {N : Network V} {f : DynamicPreflow N}
    (h1a : Invariant1a f) {v : V} (hv : 0 < f.excess v) :
    ∃ w : V, 0 < f.resCap v w := by
  have hsum := sum_pos_resCap_out_ge_excess h1a v
  by_contra hnone
  push Not at hnone
  have hempty : Finset.univ.filter (fun w => 0 < f.resCap v w) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro w _
    exact not_lt.mpr (hnone w)
  rw [hempty, Finset.sum_empty] at hsum
  omega

/-- **Sufficient Incoming Residual Capacity** (`main.tex:323`, Section 4.5 `liftNeg`):
Under Invariant 1a, the sum of positive incoming residual capacities at any vertex `v` is at least
`-e(v)`. -/
theorem sum_pos_resCap_in_ge_neg_excess {N : Network V} {f : DynamicPreflow N}
    (h1a : Invariant1a f) (v : V) :
    -f.excess v ≤ ∑ w ∈ Finset.univ.filter (fun w => 0 < f.resCap w v), f.resCap w v := by
  have hsum_all : ∑ w : V, f.resCap w v = (∑ w : V, (N.cap w v : ℤ)) - f.excess v := by
    have h1 : ∀ w : V, f.resCap w v = (N.cap w v : ℤ) - f w v := fun w => f.resCap_eq w v
    simp_rw [h1, Finset.sum_sub_distrib, f.excess_eq_sum_in]
  have hsum_eq : ∑ w : V, f.resCap w v =
      ∑ w ∈ Finset.univ.filter (fun w => 0 < f.resCap w v), f.resCap w v := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    have hge := (invariant1a_iff.mp h1a) w v
    omega
  have hcap_nonneg : 0 ≤ ∑ w : V, (N.cap w v : ℤ) :=
    Finset.sum_nonneg fun w _ => Int.natCast_nonneg _
  omega

/-- Every vertex with negative excess has an incoming edge of positive residual capacity
(`main.tex:323`). -/
theorem exists_pos_resCap_in_of_excess_neg {N : Network V} {f : DynamicPreflow N}
    (h1a : Invariant1a f) {v : V} (hv : f.excess v < 0) :
    ∃ w : V, 0 < f.resCap w v := by
  have hsum := sum_pos_resCap_in_ge_neg_excess h1a v
  by_contra hnone
  push Not at hnone
  have hempty : Finset.univ.filter (fun w => 0 < f.resCap w v) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro w _
    exact not_lt.mpr (hnone w)
  rw [hempty, Finset.sum_empty] at hsum
  omega

/-- **Positive Push Preserves Invariants 1a and 2b** (`main.tex:308-319`, Algorithm 3 `push`):
Pushing `amount = min(e(v), c_f(v, w))` downhill (`h(v) > h(w)`) when `e(v) > 0` and
`c_f(v, w) > 0` preserves Invariants 1a and 2b and reduces `e(v)` without making it negative. -/
theorem pushPos_preserves_invariants [DecidableEq V] {N : Network V} {f : DynamicPreflow N}
    {h : V → ℕ∞} (h1a : Invariant1a f) (h2b : Invariant2b f h)
    {v w : V} (hex : 0 < f.excess v) (hrc : 0 < f.resCap v w) (hgt : h w < h v) :
    let amt := min (f.excess v) (f.resCap v w)
    let f' := f.addFlow v w amt
    0 < amt ∧ 0 ≤ f'.excess v ∧ Invariant1a f' ∧ Invariant2b f' h := by
  have hvw : v ≠ w := by
    intro heq
    subst heq
    exact lt_irrefl _ hgt
  refine ⟨lt_min hex hrc, ?_, invariant1a_iff.mpr ?_, invariant2b_iff.mpr ?_⟩
  · rw [f.excess_addFlow_self hvw]
    have := min_le_left (f.excess v) (f.resCap v w)
    omega
  · intro x y
    rw [f.resCap_addFlow hvw]
    have hxy := (invariant1a_iff.mp h1a) x y
    have hle := min_le_right (f.excess v) (f.resCap v w)
    have hpos : 0 < min (f.excess v) (f.resCap v w) := lt_min hex hrc
    split_ifs with h1 h2
    · exfalso; exact hvw (h1.1.symm.trans h2.1)
    · rw [h1.1, h1.2]; omega
    · omega
    · omega
  · intro x y hpos
    by_cases h1 : x = w ∧ y = v
    · rw [h1.1, h1.2]
      exact (le_of_lt hgt).trans le_self_add
    · have hpos_old : 0 < f.resCap x y := by
        rw [f.resCap_addFlow hvw] at hpos
        have hpos_amt : 0 < min (f.excess v) (f.resCap v w) := lt_min hex hrc
        simp only [h1, ↓reduceIte, add_zero] at hpos
        split_ifs at hpos <;> omega
      exact (invariant2b_iff.mp h2b) x y hpos_old

/-- **Negative Push Preserves Invariants 1a, Negative-Height, and 2b**
(`main.tex:256,260,312-319`, Algorithm 3 `push`):
Pushing negative flow `-d` from `v` to `w` (equivalently `d = min(-e(v), c_f(w, v))` from `w` to
`v`) downhill in negative height (`h_-(v) > h_-(w)`) preserves Invariant 1a and
`NegHeightInvariant`; when additionally `h(v) = 0` (as enforced at `main.tex:260,463-464`),
it also preserves Invariant 2b. -/
theorem pushNeg_preserves_invariants [DecidableEq V] {N : Network V} {f : DynamicPreflow N}
    {h hNeg : V → ℕ∞} (h1a : Invariant1a f) (h2b : Invariant2b f h)
    (hNegInv : NegHeightInvariant f hNeg)
    {v w : V} (hex : f.excess v < 0) (hrc : 0 < f.resCap w v)
    (hgt : hNeg w < hNeg v) (hv0 : h v = 0) :
    let d := min (-f.excess v) (f.resCap w v)
    let f' := f.addFlow w v d
    0 < d ∧ f'.excess v ≤ 0 ∧ Invariant1a f' ∧ NegHeightInvariant f' hNeg ∧ Invariant2b f' h := by
  have hwv : w ≠ v := by
    intro heq
    subst heq
    exact lt_irrefl _ hgt
  have hdpos : 0 < min (-f.excess v) (f.resCap w v) := lt_min (by omega) hrc
  refine ⟨hdpos, ?_, invariant1a_iff.mpr ?_, ?_, invariant2b_iff.mpr ?_⟩
  · rw [f.excess_addFlow_target hwv]
    have := min_le_left (-f.excess v) (f.resCap w v)
    omega
  · intro x y
    rw [f.resCap_addFlow hwv]
    have hxy := (invariant1a_iff.mp h1a) x y
    have hle := min_le_right (-f.excess v) (f.resCap w v)
    split_ifs with h1 h2
    · exfalso; exact hwv (h1.1.symm.trans h2.1)
    · rw [h1.1, h1.2]; omega
    · omega
    · omega
  · refine ⟨hNegInv.source_zero, hNegInv.sink_ge_card, fun x hxt y hpos => ?_⟩
    by_cases h1 : y = v ∧ x = w
    · rw [h1.1, h1.2]
      exact (le_of_lt hgt).trans le_self_add
    · have hpos_old : 0 < f.resCap y x := by
        rw [f.resCap_addFlow hwv] at hpos
        simp only [h1, ↓reduceIte, add_zero] at hpos
        split_ifs at hpos <;> omega
      exact hNegInv.le_add_one x hxt y hpos_old
  · intro x y hpos
    by_cases h1 : x = v ∧ y = w
    · rw [h1.1, hv0]
      exact zero_le
    · have hpos_old : 0 < f.resCap x y := by
        rw [f.resCap_addFlow hwv] at hpos
        simp only [h1, ↓reduceIte, add_zero] at hpos
        split_ifs at hpos <;> omega
      exact (invariant2b_iff.mp h2b) x y hpos_old

/-- Target height computed by `liftPos(v)` (`main.tex:327-335`, Algorithm 4):
`1 + min { h(w) | c_f(v, w) > 0 }` (with `⊤` if no residual neighbor exists). -/
noncomputable def liftPosHeight {N : Network V} (f : DynamicPreflow N) (h : V → ℕ∞)
    (v : V) : ℕ∞ :=
  (Finset.univ.filter (fun w => 0 < f.resCap v w)).inf h + 1

/-- Updated positive height function after executing `liftPos(v)` (`main.tex:334`). -/
noncomputable def liftPos [DecidableEq V] {N : Network V} (f : DynamicPreflow N) (h : V → ℕ∞)
    (v : V) : V → ℕ∞ :=
  Function.update h v (liftPosHeight f h v)

/-- **Positive Lift Preserves Invariants 2a and 2b** (`main.tex:323-335`, Algorithm 4 `liftPos`):
When a normal vertex `v` cannot push downhill (`∀ w, c_f(v, w) > 0 → h(v) ≤ h(w)`), lifting `v`
to `liftPosHeight f h v` preserves Invariants 2a and 2b, never decreases `h(v)`, and strictly
increases `h(v)` whenever `h(v) < ⊤`. -/
theorem liftPos_preserves_invariant2b [DecidableEq V] {N : Network V} {f : DynamicPreflow N}
    {h : V → ℕ∞} (h2a : Invariant2a N h) (h2b : Invariant2b f h)
    {v : V} (hv : IsNormal N v)
    (hno : ∀ w, 0 < f.resCap v w → h v ≤ h w) :
    Invariant2a N (liftPos f h v) ∧ Invariant2b f (liftPos f h v) ∧
      h v ≤ liftPos f h v v ∧ (h v < ⊤ → h v < liftPos f h v v) := by
  have hmin_ge : h v ≤ (Finset.univ.filter (fun w => 0 < f.resCap v w)).inf h :=
    Finset.le_inf fun w hw => hno w (Finset.mem_filter.mp hw).2
  have hle_self : h v ≤ liftPosHeight f h v := hmin_ge.trans le_self_add
  have hlt_self : h v < ⊤ → h v < liftPosHeight f h v := by
    intro hfin
    unfold liftPosHeight
    cases hmv : (Finset.univ.filter (fun w => 0 < f.resCap v w)).inf h with
    | top =>
        simpa using hfin
    | coe m =>
        cases hvv : h v with
        | top => simp [hvv] at hfin
        | coe k =>
            have hkm : k ≤ m := by
              rw [hvv, hmv] at hmin_ge
              exact WithTop.coe_le_coe.mp hmin_ge
            rw [← Nat.cast_one, ← Nat.cast_add]
            exact WithTop.coe_lt_coe.mpr (by omega)
  have h2a' : Invariant2a N (liftPos f h v) := by
    refine invariant2a_iff.mpr ⟨?_, ?_⟩
    · simp only [liftPos, Function.update_of_ne hv.ne_sink.symm, h2a.sink]
    · simp only [liftPos, Function.update_of_ne hv.ne_source.symm, h2a.source]
  have h2b' : Invariant2b f (liftPos f h v) := by
    refine invariant2b_iff.mpr fun x y hpos => ?_
    by_cases hx : x = v
    · subst hx
      by_cases hy : y = x
      · subst hy
        exact le_self_add
      · simp only [liftPos, Function.update_self, Function.update_of_ne hy]
        have hmem : y ∈ Finset.univ.filter (fun w => 0 < f.resCap x w) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ y, hpos⟩
        exact add_le_add_left (Finset.inf_le hmem) 1
    · by_cases hy : y = v
      · subst hy
        simp only [liftPos, Function.update_of_ne hx, Function.update_self]
        exact ((invariant2b_iff.mp h2b) x y hpos).trans (add_le_add_left hle_self 1)
      · simp only [liftPos, Function.update_of_ne hx, Function.update_of_ne hy]
        exact (invariant2b_iff.mp h2b) x y hpos
  refine ⟨h2a', h2b', ?_, ?_⟩
  · simpa [liftPos] using hle_self
  · simpa [liftPos] using hlt_self

/-- Target height computed by `liftNeg(v)` (`main.tex:325-335`, Algorithm 4):
`1 + min { h_-(w) | c_f(w, v) > 0 }`. -/
noncomputable def liftNegHeight {N : Network V} (f : DynamicPreflow N) (hNeg : V → ℕ∞)
    (v : V) : ℕ∞ :=
  (Finset.univ.filter (fun w => 0 < f.resCap w v)).inf hNeg + 1

/-- Updated negative height function after executing `liftNeg(v)` (`main.tex:325-335`). -/
noncomputable def liftNeg [DecidableEq V] {N : Network V} (f : DynamicPreflow N) (hNeg : V → ℕ∞)
    (v : V) : V → ℕ∞ :=
  Function.update hNeg v (liftNegHeight f hNeg v)

/-- **Negative Lift Preserves `NegHeightInvariant`** (`main.tex:325-335`, Algorithm 4 `liftNeg`):
When a normal vertex `v` cannot push negative excess downhill
(`∀ w, c_f(w, v) > 0 → h_-(v) ≤ h_-(w)`), lifting `v` to `liftNegHeight f hNeg v` preserves
`NegHeightInvariant` and strictly increases `h_-(v)` whenever `h_-(v) < ⊤`. -/
theorem liftNeg_preserves_negHeightInvariant [DecidableEq V] {N : Network V} {f : DynamicPreflow N}
    {hNeg : V → ℕ∞} (hInv : NegHeightInvariant f hNeg)
    {v : V} (hv : IsNormal N v)
    (hno : ∀ w, 0 < f.resCap w v → hNeg v ≤ hNeg w) :
    NegHeightInvariant f (liftNeg f hNeg v) ∧
      hNeg v ≤ liftNeg f hNeg v v ∧ (hNeg v < ⊤ → hNeg v < liftNeg f hNeg v v) := by
  have hmin_ge : hNeg v ≤ (Finset.univ.filter (fun w => 0 < f.resCap w v)).inf hNeg :=
    Finset.le_inf fun w hw => hno w (Finset.mem_filter.mp hw).2
  have hle_self : hNeg v ≤ liftNegHeight f hNeg v := hmin_ge.trans le_self_add
  have hlt_self : hNeg v < ⊤ → hNeg v < liftNegHeight f hNeg v := by
    intro hfin
    unfold liftNegHeight
    cases hmv : (Finset.univ.filter (fun w => 0 < f.resCap w v)).inf hNeg with
    | top =>
        simpa using hfin
    | coe m =>
        cases hvv : hNeg v with
        | top => simp [hvv] at hfin
        | coe k =>
            have hkm : k ≤ m := by
              rw [hvv, hmv] at hmin_ge
              exact WithTop.coe_le_coe.mp hmin_ge
            rw [← Nat.cast_one, ← Nat.cast_add]
            exact WithTop.coe_lt_coe.mpr (by omega)
  have hInv' : NegHeightInvariant f (liftNeg f hNeg v) := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [liftNeg, Function.update_of_ne hv.ne_source.symm, hInv.source_zero]
    · simp only [liftNeg, Function.update_of_ne hv.ne_sink.symm, hInv.sink_ge_card]
    · intro x hxt y hpos
      by_cases hx : x = v
      · subst hx
        by_cases hy : y = x
        · subst hy
          exact le_self_add
        · simp only [liftNeg, Function.update_self, Function.update_of_ne hy]
          have hmem : y ∈ Finset.univ.filter (fun w => 0 < f.resCap w x) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ y, hpos⟩
          exact add_le_add_left (Finset.inf_le hmem) 1
      · by_cases hy : y = v
        · subst hy
          simp only [liftNeg, Function.update_of_ne hx, Function.update_self]
          exact (hInv.le_add_one x hxt y hpos).trans (add_le_add_left hle_self 1)
        · simp only [liftNeg, Function.update_of_ne hx, Function.update_of_ne hy]
          exact hInv.le_add_one x hxt y hpos
  refine ⟨hInv', ?_, ?_⟩
  · simpa [liftNeg] using hle_self
  · simpa [liftNeg] using hlt_self

end LocalOperations

section RestoreHeight

variable {V : Type*}

/-- Positive height adjustment step of `restoreHeightInvariant(v, w)` (`main.tex:360-362`):
for a normal vertex `v`, lowers `h(v)` to `min(h(v), h(w) + 1)` when `c_f(v, w) > 0`. -/
noncomputable def restoreHeightPos [DecidableEq V] {N : Network V} (f : DynamicPreflow N)
    (h : V → ℕ∞) (v w : V) : V → ℕ∞ :=
  if IsNormal N v ∧ 0 < f.resCap v w then Function.update h v (min (h v) (h w + 1)) else h

/-- Negative height adjustment step of `restoreHeightInvariant(v, w)` (`main.tex:363-365`):
for a normal vertex `v`, lowers `h_-(v)` to `min(h_-(v), h_-(w) + 1)` when `c_f(w, v) > 0`. -/
noncomputable def restoreHeightNeg [DecidableEq V] {N : Network V} (f : DynamicPreflow N)
    (hNeg : V → ℕ∞) (v w : V) : V → ℕ∞ :=
  if IsNormal N v ∧ 0 < f.resCap w v then Function.update hNeg v (min (hNeg v) (hNeg w + 1))
  else hNeg

/-- **Correctness of `restoreHeightInvariant(v, w)`** (`main.tex:353-367`, Algorithm 6):
For any normal vertex `v`, `restoreHeightPos` restores `0 < c_f(v, w) → h'(v) ≤ h'(w) + 1`
(never increasing any height), and `restoreHeightNeg` restores
`0 < c_f(w, v) → h'_-(v) ≤ h'_-(w) + 1` (never increasing any negative height). -/
theorem restoreHeight_restores_local [DecidableEq V] {N : Network V} (f : DynamicPreflow N)
    (h hNeg : V → ℕ∞) {v : V} (hv : IsNormal N v) (w : V) :
    (0 < f.resCap v w → restoreHeightPos f h v w v ≤ restoreHeightPos f h v w w + 1) ∧
      (∀ x, restoreHeightPos f h v w x ≤ h x) ∧
      (0 < f.resCap w v → restoreHeightNeg f hNeg v w v ≤ restoreHeightNeg f hNeg v w w + 1) ∧
      (∀ x, restoreHeightNeg f hNeg v w x ≤ hNeg x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hpos
    simp only [restoreHeightPos, hv, hpos, and_self, ↓reduceIte, Function.update_self]
    by_cases hvw : w = v
    · subst hvw
      simp only [Function.update_self]
      exact le_self_add
    · simp only [Function.update_of_ne hvw]
      exact min_le_right _ _
  · intro x
    unfold restoreHeightPos
    split_ifs
    · by_cases hxv : x = v
      · subst hxv
        simp only [Function.update_self]
        exact min_le_left _ _
      · simp [Function.update_of_ne hxv]
    · exact le_rfl
  · intro hpos
    simp only [restoreHeightNeg, hv, hpos, and_self, ↓reduceIte, Function.update_self]
    by_cases hvw : w = v
    · subst hvw
      simp only [Function.update_self]
      exact le_self_add
    · simp only [Function.update_of_ne hvw]
      exact min_le_right _ _
  · intro x
    unfold restoreHeightNeg
    split_ifs
    · by_cases hxv : x = v
      · subst hxv
        simp only [Function.update_self]
        exact min_le_left _ _
      · simp [Function.update_of_ne hxv]
    · exact le_rfl

end RestoreHeight

end Papers.arxiv_2311_07016

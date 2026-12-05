module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zirou Qiu, Chen Chen, Madhav V. Marathe, S.
   S. Ravi, Daniel J. Rosenkrantz, Richard E. Stearns, Anil Vullikanti, "Finding Nontrivial
   Minimum Fixed Points in Discrete Dynamical Systems", arXiv:2301.04090,
   https://arxiv.org/abs/2301.04090. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Parameterized
public import Papers.arxiv_2301_04090.Defs
import CslibFrontier.Computability.Complexity.Classes.P
import CslibFrontier.Computability.Complexity.FineGrained.ExhaustiveSearch
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Papers.arxiv_2301_04090.SpecialCases

/-!
# Fixed-Parameter Tractability w.r.t. Number of Threshold-`> 1` Vertices (Theorem 5.2)

This module formalizes Theorem 5.2 (`thm:fpt`, `main.tex:625-645`):
- `threshOneSubgraph`, `threshOne_component_all_one`, `threshOne_component_evolve_correct`:
  connected components `CC_i` of threshold-`1` vertices activate all-or-nothing in any fixed point,
  and evolving from `CC_i` equals evolving from any singleton `u ∈ CC_i` and dominates every fixed
  point intersecting `CC_i`.
- `highThreshInduced`, `extendHighThresh`, `highThresh_induced_fixedPoint_iff`: fixed points
  supported strictly on `V_{>1}` correspond 1:1 to nontrivial fixed points of the induced subgraph
  `G' = G[V_{>1}]` satisfying the zero-neighbor boundary constraint against `V_1`.
- `fpt_decomposition_iff`: complete three-case decomposition (`A₀ ∪ A₁ ∪ A₂`).
- `nmin_fpe_mem_FPT`: `NMinFPE ∈ FPT encNMinFPE NMinFPEInstance.numHighThresh` on
  `Cslib.Complexity`.
-/

public section

namespace Papers.arxiv_2301_04090

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Abstract FPT Structural Theory (`main.tex:634-642`) -/

section FPTAbstract

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Induced subgraph on the threshold-`1` vertices `V_1 = {v : τ_v = 1}` (`main.tex:634`). -/
@[expose]
def threshOneSubgraph (S : ThreshSyDS V) : SimpleGraph {v : V // S.threshold v = 1} :=
  S.graph.induce {v : V | S.threshold v = 1}

/-- **Threshold-`1` connected-component propagation (`main.tex:634`)**: in any fixed point `C` of
`S`, if `u` and `v` lie in the same connected component of `threshOneSubgraph S` and `C u = true`,
then `C v = true`. -/
theorem threshOne_component_all_one (S : ThreshSyDS V) [DecidableRel S.graph.Adj]
    {C : V → Bool} (hfp : S.IsFixedPoint C)
    {u v : {w : V // S.threshold w = 1}} (hreach : (threshOneSubgraph S).Reachable u v)
    (hu : C u.1 = true) : C v.1 = true := by
  obtain ⟨p⟩ := hreach
  induction p with
  | nil => exact hu
  | @cons a b c hab _ ih =>
    apply ih
    have hadj : S.graph.Adj a.1 b.1 := hab
    have hact : 1 ≤ S.activeCount C b.1 := by
      rw [ThreshSyDS.activeCount_eq_card_filter]
      refine Finset.card_pos.2 ⟨a.1, Finset.mem_filter.2 ⟨?_, hu⟩⟩
      rw [ThreshSyDS.mem_closedNbhd]
      exact Or.inr hadj
    exact ((ThreshSyDS.isFixedPoint_iff S C).1 hfp b.1).2 (by rw [b.2]; exact hact)

/-- Indicator configuration `I_i` of the connected component of `u` in `threshOneSubgraph S`
(`main.tex:634`). -/
noncomputable def threshOneComponentConfig (S : ThreshSyDS V)
    (u : {w : V // S.threshold w = 1}) : V → Bool :=
  fun w =>
    if h : S.threshold w = 1 then
      @decide ((threshOneSubgraph S).Reachable u ⟨w, h⟩) (Classical.propDecidable _)
    else false

/-- **Connected-component evolution equivalence (`main.tex:634`)**: for any threshold-`1` vertex
`u`, evolving from its threshold-`1` connected component `I_i` yields the same nontrivial fixed
point `C_i` as evolving from the singleton `{u}`, and `C_i ≤ C` for every fixed point `C`
activating any vertex in `u`'s component. -/
theorem threshOne_component_evolve_correct (S : ThreshSyDS V) [DecidableRel S.graph.Adj]
    (u : {w : V // S.threshold w = 1}) :
    let I_cc := threshOneComponentConfig S u
    let C_cc := (S.successor)^[Fintype.card V] I_cc
    let C_u := (S.successor)^[Fintype.card V] (fun w => decide (w = u.1))
    S.IsNontrivialFixedPoint C_cc ∧
    C_cc = C_u ∧
    (∀ C, S.IsFixedPoint C →
      (∃ v : {w : V // S.threshold w = 1},
        (threshOneSubgraph S).Reachable u v ∧ C v.1 = true) → C_cc ≤ C) := by
  classical
  intro I_cc C_cc C_u
  have hsing_le_succ : (fun w => decide (w = u.1)) ≤ S.successor (fun w => decide (w = u.1)) := by
    intro w
    by_cases hw : w = u.1
    · subst hw
      have hact : 1 ≤ S.activeCount (fun w => decide (w = u.1)) u.1 := by
        rw [ThreshSyDS.activeCount_eq_card_filter]
        refine Finset.card_pos.2 ⟨u.1, Finset.mem_filter.2 ⟨?_, by simp⟩⟩
        rw [ThreshSyDS.mem_closedNbhd]; exact Or.inl rfl
      rw [ThreshSyDS.successor_apply, u.2]
      simp only [decide_true]
      exact decide_eq_true hact ▸ le_rfl
    · simp [hw]
  have hCu_fp : S.IsFixedPoint C_u :=
    iterate_isFixedPoint_of_le S.successor_monotone hsing_le_succ
  have hCu_u : C_u u.1 = true := by
    have := le_iterate_of_le S.successor_monotone hsing_le_succ (Fintype.card V) u.1
    simp only [decide_true] at this
    exact Bool.eq_true_of_true_le this
  have hIcc_le_succ : I_cc ≤ S.successor I_cc := by
    intro w
    by_cases hw : I_cc w = true
    · have htw : S.threshold w = 1 := by
        dsimp only [I_cc, threshOneComponentConfig] at hw
        split_ifs at hw with h
        exact h
      have hact : 1 ≤ S.activeCount I_cc w := by
        rw [ThreshSyDS.activeCount_eq_card_filter]
        refine Finset.card_pos.2 ⟨w, Finset.mem_filter.2 ⟨?_, hw⟩⟩
        rw [ThreshSyDS.mem_closedNbhd]; exact Or.inl rfl
      rw [hw, ThreshSyDS.successor_apply, htw]
      exact decide_eq_true hact ▸ le_rfl
    · have hw' : I_cc w = false := Bool.eq_false_iff.2 hw
      rw [hw']; exact Bool.false_le _
  have hCcc_fp : S.IsFixedPoint C_cc :=
    iterate_isFixedPoint_of_le S.successor_monotone hIcc_le_succ
  have hsing_le_Icc : (fun w => decide (w = u.1)) ≤ I_cc := by
    intro w
    by_cases hw : w = u.1
    · subst hw
      simp only [decide_true, I_cc, threshOneComponentConfig, u.2, ↓reduceDIte]
      rw [decide_eq_true (SimpleGraph.Reachable.refl u)]
    · simp [hw]
  have hIcc_le_Cu : I_cc ≤ C_u := by
    intro w
    by_cases hw : I_cc w = true
    · dsimp only [I_cc, threshOneComponentConfig] at hw
      split_ifs at hw with htw
      have hreach : (threshOneSubgraph S).Reachable u ⟨w, htw⟩ := of_decide_eq_true hw
      have hCu_w : C_u w = true := threshOne_component_all_one S hCu_fp hreach hCu_u
      simp [I_cc, threshOneComponentConfig, htw, hreach, hCu_w]
    · rw [Bool.eq_false_iff.2 hw]; exact Bool.false_le _
  have hCu_le_Ccc : C_u ≤ C_cc :=
    S.successor_monotone.iterate (Fintype.card V) hsing_le_Icc
  have hCcc_le_Cu : C_cc ≤ C_u :=
    iterate_le_of_isFixedPoint S.successor_monotone hIcc_le_Cu hCu_fp (Fintype.card V)
  have heq : C_cc = C_u := le_antisymm hCcc_le_Cu hCu_le_Ccc
  have hnt : IsNontrivial C_cc := by
    rw [heq]
    exact (isNontrivial_iff_exists C_u).2 ⟨u.1, hCu_u⟩
  refine ⟨⟨hCcc_fp, hnt⟩, heq, fun C hC ⟨v, hreach, hCv⟩ => ?_⟩
  have hCu_v : C u.1 = true := threshOne_component_all_one S hC hreach.symm hCv
  have hI_le_C : I_cc ≤ C := by
    intro w
    by_cases hw : I_cc w = true
    · dsimp only [I_cc, threshOneComponentConfig] at hw
      split_ifs at hw with htw
      have hr : (threshOneSubgraph S).Reachable u ⟨w, htw⟩ := of_decide_eq_true hw
      have hCw : C w = true := threshOne_component_all_one S hC hr hCu_v
      simp [I_cc, threshOneComponentConfig, htw, hr, hCw]
    · rw [Bool.eq_false_iff.2 hw]; exact Bool.false_le _
  exact iterate_le_of_isFixedPoint S.successor_monotone hI_le_C hC (Fintype.card V)

/-- Induced threshold SyDS `S'` on the subgraph `G' = G[V_{>1}]` of vertices with threshold `> 1`
(`main.tex:639`). -/
@[expose]
def highThreshInduced (S : ThreshSyDS V) : ThreshSyDS {v : V // 1 < S.threshold v} where
  graph := S.graph.induce {v : V | 1 < S.threshold v}
  threshold v := S.threshold v.1

/-- Decidability of adjacency in `(highThreshInduced S).graph`. -/
instance instDecidableRelHighThreshInduced (S : ThreshSyDS V) [DecidableRel S.graph.Adj] :
    DecidableRel (highThreshInduced S).graph.Adj := fun u v =>
  inferInstanceAs (Decidable (S.graph.Adj u.1 v.1))

/-- Extend a configuration `C'` on `V_{>1}` to `V` by setting all vertices outside `V_{>1}` to
`false`. -/
@[expose]
def extendHighThresh (S : ThreshSyDS V) (C' : {v : V // 1 < S.threshold v} → Bool) : V → Bool :=
  fun v => if h : 1 < S.threshold v then C' ⟨v, h⟩ else false

omit [DecidableEq V] in
/-- `hammingWeight (extendHighThresh S C') = hammingWeight C'`. -/
theorem hammingWeight_extendHighThresh (S : ThreshSyDS V)
    (C' : {v : V // 1 < S.threshold v} → Bool) :
    hammingWeight (extendHighThresh S C') = hammingWeight C' := by
  rw [hammingWeight_eq_card_filter, hammingWeight_eq_card_filter]
  refine Finset.card_bij (fun v hv => ⟨v, ?_⟩) ?_ ?_ ?_
  · have h2 := (Finset.mem_filter.1 hv).2
    dsimp only [extendHighThresh] at h2
    split_ifs at h2 with h
    exact h
  · intro v hv
    have h2 := (Finset.mem_filter.1 hv).2
    dsimp only [extendHighThresh] at h2
    split_ifs at h2 with h
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩
  · intro _ _ _ _ h
    exact congrArg Subtype.val h
  · intro ⟨v, hv⟩ hC
    refine ⟨v, ?_, rfl⟩
    rw [Finset.mem_filter] at hC ⊢
    exact ⟨Finset.mem_univ v, by simp [extendHighThresh, hv, hC.2]⟩

/-- **Induced-subgraph characterization (`main.tex:638-641`)**: assuming no zero-threshold vertex,
`extendHighThresh S C'` is a nontrivial fixed point of `S` iff `C'` is a nontrivial fixed point
of `highThreshInduced S` such that no active vertex of `C'` is adjacent to any threshold-`1`
vertex. -/
theorem highThresh_induced_fixedPoint_iff (S : ThreshSyDS V) [DecidableRel S.graph.Adj]
    (hno0 : ¬S.HasZeroThreshold) (C' : {v : V // 1 < S.threshold v} → Bool) :
    S.IsNontrivialFixedPoint (extendHighThresh S C') ↔
      IsNontrivial C' ∧
      (∀ v : {v : V // 1 < S.threshold v}, C' v = true →
        ∀ u : V, S.graph.Adj v.1 u → S.threshold u ≠ 1) ∧
      (highThreshInduced S).IsFixedPoint C' := by
  have hpos : ∀ v : V, 1 ≤ S.threshold v := fun v => by
    by_contra hlt
    exact hno0 ⟨v, by omega⟩
  have hact_hi : ∀ v : {v : V // 1 < S.threshold v},
      S.activeCount (extendHighThresh S C') v.1 = (highThreshInduced S).activeCount C' v := by
    intro v
    rw [ThreshSyDS.activeCount_eq_card_filter, ThreshSyDS.activeCount_eq_card_filter]
    refine Finset.card_bij (fun u hu => ⟨u, ?_⟩) ?_ ?_ ?_
    · have h2 := (Finset.mem_filter.1 hu).2
      dsimp only [extendHighThresh] at h2
      split_ifs at h2 with h
      exact h
    · intro u hu
      have hu' := Finset.mem_filter.1 hu
      have hnb := (ThreshSyDS.mem_closedNbhd S).1 hu'.1
      have h2 := hu'.2
      dsimp only [extendHighThresh] at h2
      split_ifs at h2 with h
      rw [Finset.mem_filter, ThreshSyDS.mem_closedNbhd]
      refine ⟨?_, h2⟩
      rcases hnb with rfl | hadj
      · exact Or.inl rfl
      · exact Or.inr hadj
    · intro _ _ _ _ h
      exact congrArg Subtype.val h
    · intro ⟨u, hu⟩ hmem
      rw [Finset.mem_filter, ThreshSyDS.mem_closedNbhd] at hmem
      refine ⟨u, ?_, rfl⟩
      rw [Finset.mem_filter, ThreshSyDS.mem_closedNbhd]
      refine ⟨?_, by simp [extendHighThresh, hu, hmem.2]⟩
      rcases hmem.1 with heq | hadj
      · exact Or.inl (congrArg Subtype.val heq)
      · exact Or.inr hadj
  simp only [ThreshSyDS.isNontrivialFixedPoint_iff, isNontrivial_iff_one_le,
    hammingWeight_extendHighThresh, ThreshSyDS.isFixedPoint_iff]
  constructor
  · rintro ⟨hfp, hnt⟩
    refine ⟨hnt, ?_, ?_⟩
    · intro v hCv u hadj hu1
      have hnot : extendHighThresh S C' u = false := by
        simp [extendHighThresh, hu1]
      have hlt : S.activeCount (extendHighThresh S C') u < S.threshold u := by
        by_contra hge
        push Not at hge
        have htrue := (hfp u).2 hge
        rw [hnot] at htrue
        exact Bool.false_ne_true htrue
      have hpos_act : 1 ≤ S.activeCount (extendHighThresh S C') u := by
        rw [ThreshSyDS.activeCount_eq_card_filter]
        refine Finset.card_pos.2 ⟨v.1, Finset.mem_filter.2 ⟨?_, ?_⟩⟩
        · rw [ThreshSyDS.mem_closedNbhd]; exact Or.inr hadj
        · simp [extendHighThresh, v.2, hCv]
      omega
    · intro v
      have := hfp v.1
      rw [hact_hi v] at this
      simpa [extendHighThresh, v.2, highThreshInduced] using this
  · rintro ⟨hnt, hbound, hfp'⟩
    refine ⟨fun u => ?_, hnt⟩
    by_cases hu : 1 < S.threshold u
    · have := hfp' ⟨u, hu⟩
      rw [← hact_hi ⟨u, hu⟩] at this
      simpa [extendHighThresh, hu, highThreshInduced] using this
    · have hu1 : S.threshold u = 1 := by have := hpos u; omega
      simp only [extendHighThresh, hu, ↓reduceDIte, Bool.false_eq_true, false_iff, not_le]
      have hzero : S.activeCount (extendHighThresh S C') u = 0 := by
        rw [ThreshSyDS.activeCount_eq_card_filter, Finset.card_eq_zero,
          Finset.eq_empty_iff_forall_notMem]
        intro w hw
        have hw' := Finset.mem_filter.1 hw
        have hnb := (ThreshSyDS.mem_closedNbhd S).1 hw'.1
        have h2 := hw'.2
        dsimp only [extendHighThresh] at h2
        split_ifs at h2 with htw
        rcases hnb with rfl | hadj
        · omega
        · exact hbound ⟨w, htw⟩ h2 u hadj hu1
      omega

/-- **Complete three-case FPT decomposition (`main.tex:634-642`)**: `S` admits a nontrivial fixed
point of Hamming weight `≤ q` iff one of (A₀) zero-threshold evolution, (A₁) threshold-`1`
singleton/component evolution, or (A₂) high-threshold induced-subgraph fixed point holds. -/
theorem fpt_decomposition_iff (S : ThreshSyDS V) [DecidableRel S.graph.Adj] (q : ℕ) :
    (∃ C, S.IsNontrivialFixedPoint C ∧ hammingWeight C ≤ q) ↔
      (S.HasZeroThreshold ∧
        hammingWeight ((S.successor)^[Fintype.card V] (fun _ => false)) ≤ q) ∨
      (¬S.HasZeroThreshold ∧
        ∃ v : V, S.threshold v = 1 ∧
          hammingWeight ((S.successor)^[Fintype.card V] (fun u => decide (u = v))) ≤ q) ∨
      (¬S.HasZeroThreshold ∧
        ∃ C' : {v : V // 1 < S.threshold v} → Bool,
          IsNontrivial C' ∧
          (∀ v, C' v = true → ∀ u, S.graph.Adj v.1 u → S.threshold u ≠ 1) ∧
          (highThreshInduced S).IsFixedPoint C' ∧
          hammingWeight C' ≤ q) := by
  constructor
  · rintro ⟨C, hC, hCle⟩
    by_cases h0 : S.HasZeroThreshold
    · left
      obtain ⟨_, hmin, _⟩ := zeroThresh_least_nontrivialFixedPoint S h0
      exact ⟨h0, (hammingWeight_mono (hmin C hC.1)).trans hCle⟩
    · right
      have hpos : ∀ v : V, 1 ≤ S.threshold v := fun v => by
        by_contra hlt; exact h0 ⟨v, by omega⟩
      by_cases h1 : ∃ v : V, S.threshold v = 1 ∧ C v = true
      · left
        obtain ⟨v, hv1, hCv⟩ := h1
        refine ⟨h0, v, hv1, ?_⟩
        obtain ⟨_, heq, hdom⟩ := threshOne_component_evolve_correct S ⟨v, hv1⟩
        have hle := hdom C hC.1 ⟨⟨v, hv1⟩, SimpleGraph.Reachable.refl _, hCv⟩
        rw [heq] at hle
        exact (hammingWeight_mono hle).trans hCle
      · right
        push Not at h1
        let C' : {v : V // 1 < S.threshold v} → Bool := fun v => C v.1
        have hext : extendHighThresh S C' = C := by
          funext v
          by_cases hv : 1 < S.threshold v
          · simp [extendHighThresh, hv, C']
          · have hv1 : S.threshold v = 1 := by have := hpos v; omega
            have hCv : C v = false := Bool.eq_false_iff.2 (h1 v hv1)
            simp [extendHighThresh, hv, hCv]
        rw [← hext] at hC hCle
        obtain ⟨hnt, hbound, hfp'⟩ := (highThresh_induced_fixedPoint_iff S h0 C').1 hC
        rw [hammingWeight_extendHighThresh] at hCle
        exact ⟨h0, C', hnt, hbound, hfp', hCle⟩
  · rintro (⟨h0, hle⟩ | ⟨_, v, hv1, hle⟩ | ⟨h0, C', hnt, hbound, hfp', hle⟩)
    · obtain ⟨hC0, _, _⟩ := zeroThresh_least_nontrivialFixedPoint S h0
      exact ⟨_, hC0, hle⟩
    · obtain ⟨hCcc, heq, _⟩ := threshOne_component_evolve_correct S ⟨v, hv1⟩
      rw [heq] at hCcc
      exact ⟨_, hCcc, hle⟩
    · refine ⟨extendHighThresh S C',
        (highThresh_induced_fixedPoint_iff S h0 C').2 ⟨hnt, hbound, hfp'⟩, ?_⟩
      rwa [hammingWeight_extendHighThresh]

end FPTAbstract

/-! ### Encoded `FPT` Membership (Theorem 5.2, `thm:fpt`) -/

/-- Branch A₀: instances with a zero-threshold vertex whose least fixed point has weight `≤ q`. -/
private def fptBranch0 : Set NMinFPEInstance :=
  {x | x.syds.toThreshSyDS.HasZeroThreshold ∧
    hammingWeight ((x.syds.toThreshSyDS.successor)^[Fintype.card
      {v // v ∈ x.syds.graph.vertices}] (fun _ => false)) ≤ x.q}

/-- Branch A₁: instances with no zero-threshold vertex where some threshold-`1` singleton evolution
has weight `≤ q`. -/
private def fptBranch1 : Set NMinFPEInstance :=
  {x | ¬x.syds.toThreshSyDS.HasZeroThreshold ∧
    ∃ v : {v // v ∈ x.syds.graph.vertices},
      x.syds.toThreshSyDS.threshold v = 1 ∧
      hammingWeight ((x.syds.toThreshSyDS.successor)^[Fintype.card
        {u // u ∈ x.syds.graph.vertices}] (fun u => decide (u = v))) ≤ x.q}

/-- Branch A₂: instances with no zero-threshold vertex admitting a nontrivial fixed point of weight
`≤ q` supported strictly on vertices with threshold `> 1`. -/
private def fptBranch2 : Set NMinFPEInstance :=
  {x | ¬x.syds.toThreshSyDS.HasZeroThreshold ∧
    ∃ C : {v // v ∈ x.syds.graph.vertices} → Bool,
      x.syds.toThreshSyDS.IsNontrivialFixedPoint C ∧
      hammingWeight C ≤ x.q ∧
      ∀ v, C v = true → 1 < x.syds.toThreshSyDS.threshold v}

private theorem nmin_fpe_eq_union_branches :
    NMinFPE = fptBranch0 ∪ (fptBranch1 ∪ fptBranch2) := by
  ext x
  rw [mem_NMinFPE_iff]
  simp only [fptBranch0, fptBranch1, fptBranch2, Set.mem_union, Set.mem_ofPred_eq]
  rw [fpt_decomposition_iff x.syds.toThreshSyDS x.q]
  refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
  constructor
  · rintro ⟨h0, C', hnt, hbound, hfp', hle⟩
    refine ⟨h0, extendHighThresh x.syds.toThreshSyDS C',
      (highThresh_induced_fixedPoint_iff x.syds.toThreshSyDS h0 C').2 ⟨hnt, hbound, hfp'⟩, ?_, ?_⟩
    · rwa [hammingWeight_extendHighThresh]
    · intro v hv
      simp only [extendHighThresh] at hv
      split_ifs at hv with h
      exact h
  · rintro ⟨h0, C, hC, hCle, hhi⟩
    let C' : {v : {u // u ∈ x.syds.graph.vertices} // 1 < x.syds.toThreshSyDS.threshold v} →
        Bool := fun v => C v.1
    have hext : extendHighThresh x.syds.toThreshSyDS C' = C := by
      funext v
      by_cases hv : 1 < x.syds.toThreshSyDS.threshold v
      · simp [extendHighThresh, hv, C']
      · have hCv : C v = false := Bool.eq_false_iff.2 fun h => hv (hhi v h)
        simp [extendHighThresh, hv, hCv]
    rw [← hext] at hC hCle
    obtain ⟨hnt, hbound, hfp'⟩ := (highThresh_induced_fixedPoint_iff x.syds.toThreshSyDS h0 C').1 hC
    rw [hammingWeight_extendHighThresh] at hCle
    exact ⟨h0, C', hnt, hbound, hfp', hCle⟩

private theorem hasZeroThreshold_iff_any (S : SyDSInstance) :
    S.toThreshSyDS.HasZeroThreshold ↔
      S.graph.distinctVertices.any (fun v => decide (S.threshOf v = 0)) = true := by
  rw [ThreshSyDS.hasZeroThreshold_iff]
  simp only [List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨v, hv⟩, h0⟩
    exact ⟨v, (S.graph.mem_distinctVertices).2 hv, h0⟩
  · rintro ⟨v, hv, h0⟩
    exact ⟨⟨v, (S.graph.mem_distinctVertices).1 hv⟩, h0⟩

private theorem computableInPolyTime_hasZero :
    ComputableInPolyTime
      (fun x : NMinFPEInstance =>
        x.syds.graph.distinctVertices.any fun v => decide (x.syds.threshOf v = 0))
      encNMinFPE encBool := by
  refine ComputableInPolyTime.anyWithInput (encA := encNat) (by fun_prop) ?_
  exact (SyDSInstance.computableInPolyTime_threshOf (by fun_prop) (by fun_prop)).decide_eq'
    (ComputableInPolyTime.const 0)

private theorem fptBranch0_mem_P : fptBranch0 ∈ Cslib.Complexity.P encNMinFPE := by
  let dec : NMinFPEInstance → Bool := fun x =>
    let n := x.syds.graph.distinctVertices.length
    (x.syds.graph.distinctVertices.any fun v => decide (x.syds.threshOf v = 0)) &&
      decide ((x.syds.evolveUndir ((List.range n).map fun _ => false)).count true ≤ x.q)
  refine ⟨dec, ?_, ?_⟩
  · unfold dec
    have hn : ComputableInPolyTime
        (fun x : NMinFPEInstance => x.syds.graph.distinctVertices.length)
        encNMinFPE encUnary := by fun_prop
    have hzeros : ComputableInPolyTime
        (fun x : NMinFPEInstance =>
          (List.range x.syds.graph.distinctVertices.length).map fun _ => false)
        encNMinFPE encBits :=
      ComputableInPolyTime.mapToBitsWithInput (enc := encUnary)
        (ComputableInPolyTime.range.comp hn) (ComputableInPolyTime.const false)
    have hev : ComputableInPolyTime
        (fun x : NMinFPEInstance =>
          x.syds.evolveUndir
            ((List.range x.syds.graph.distinctVertices.length).map fun _ => false))
        encNMinFPE encBits :=
      SyDSInstance.computableInPolyTime_evolveUndir.comp
        ((by fun_prop : ComputableInPolyTime (·.syds) encNMinFPE encSyDS).prod hzeros)
    have hcnt : ComputableInPolyTime
        (fun x : NMinFPEInstance =>
          (x.syds.evolveUndir
            ((List.range x.syds.graph.distinctVertices.length).map fun _ => false)).count true)
        encNMinFPE encUnary :=
      ComputableInPolyTime.bitsCountWithInput hev (ComputableInPolyTime.const true)
    exact ComputableInPolyTime.bool_and' computableInPolyTime_hasZero
      (ComputableInPolyTime.binary_le' (ComputableInPolyTime.unary_to_binary.comp hcnt)
        (by fun_prop))
  · intro x
    simp only [fptBranch0, Set.mem_ofPred_eq, dec, Bool.and_eq_true, decide_eq_true_eq,
      hasZeroThreshold_iff_any]
    refine and_congr Iff.rfl ?_
    let zeros := (List.range x.syds.graph.distinctVertices.length).map fun _ => false
    have hzeros_cfg : x.syds.configOfBits zeros = fun _ => false := by
      funext v
      have hi := (x.syds.graph.vertexEquiv.symm v).2
      have hv := x.syds.graph.vertexEquiv.apply_symm_apply v
      rw [← hv, x.syds.configOfBits_vertexEquiv]
      simp [zeros, hi]
    have hlen : (x.syds.evolveUndir zeros).length = x.syds.numVertices :=
      x.syds.length_evolveUndir (by simp [zeros, SyDSInstance.numVertices_eq])
    rw [← x.syds.hammingWeight_configOfBits hlen, x.syds.configOfBits_evolveUndir, hzeros_cfg]

private theorem fptBranch1_mem_P : fptBranch1 ∈ Cslib.Complexity.P encNMinFPE := by
  let dec : NMinFPEInstance → Bool := fun x =>
    let n := x.syds.graph.distinctVertices.length
    (!(x.syds.graph.distinctVertices.any fun v => decide (x.syds.threshOf v = 0))) &&
      (List.range n).any fun i =>
        decide (x.syds.threshOf (x.syds.graph.distinctVertices.getD i 0) = 1) &&
          decide ((x.syds.evolveUndir (SyDSInstance.singletonBits n i)).count true ≤ x.q)
  refine ⟨dec, ?_, ?_⟩
  · unfold dec
    have hn : ComputableInPolyTime
        (fun x : NMinFPEInstance => x.syds.graph.distinctVertices.length)
        encNMinFPE encUnary := by fun_prop
    have hloop : ComputableInPolyTime
        (fun x : NMinFPEInstance =>
          (List.range x.syds.graph.distinctVertices.length).any fun i =>
            decide (x.syds.threshOf (x.syds.graph.distinctVertices.getD i 0) = 1) &&
              decide ((x.syds.evolveUndir
                (SyDSInstance.singletonBits x.syds.graph.distinctVertices.length i)).count true ≤
                x.q))
        encNMinFPE encBool := by
      refine ComputableInPolyTime.anyWithInput (encA := encUnary)
        (ComputableInPolyTime.range.comp hn) ?_
      have hv : ComputableInPolyTime
          (fun p : NMinFPEInstance × ℕ => p.1.syds.graph.distinctVertices.getD p.2 0)
          (encPair encNMinFPE encUnary) encNat := by fun_prop
      have ht1 : ComputableInPolyTime
          (fun p : NMinFPEInstance × ℕ =>
            decide (p.1.syds.threshOf (p.1.syds.graph.distinctVertices.getD p.2 0) = 1))
          (encPair encNMinFPE encUnary) encBool :=
        (SyDSInstance.computableInPolyTime_threshOf (by fun_prop) hv).decide_eq'
          (ComputableInPolyTime.const 1)
      have hsing : ComputableInPolyTime
          (fun p : NMinFPEInstance × ℕ =>
            SyDSInstance.singletonBits p.1.syds.graph.distinctVertices.length p.2)
          (encPair encNMinFPE encUnary) encBits :=
        SyDSInstance.computableInPolyTime_singletonBits.comp
          ((hn.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))
      have hev : ComputableInPolyTime
          (fun p : NMinFPEInstance × ℕ =>
            p.1.syds.evolveUndir
              (SyDSInstance.singletonBits p.1.syds.graph.distinctVertices.length p.2))
          (encPair encNMinFPE encUnary) encBits :=
        SyDSInstance.computableInPolyTime_evolveUndir.comp
          ((by fun_prop : ComputableInPolyTime (fun p : NMinFPEInstance × ℕ => p.1.syds)
            (encPair encNMinFPE encUnary) encSyDS).prod hsing)
      have hcnt : ComputableInPolyTime
          (fun p : NMinFPEInstance × ℕ =>
            (p.1.syds.evolveUndir
              (SyDSInstance.singletonBits p.1.syds.graph.distinctVertices.length p.2)).count true)
          (encPair encNMinFPE encUnary) encUnary :=
        ComputableInPolyTime.bitsCountWithInput hev (ComputableInPolyTime.const true)
      have hle := ComputableInPolyTime.binary_le'
        (ComputableInPolyTime.unary_to_binary.comp hcnt)
        (by fun_prop : ComputableInPolyTime (fun p : NMinFPEInstance × ℕ => p.1.q)
          (encPair encNMinFPE encUnary) encNat)
      exact ComputableInPolyTime.bool_and' ht1 hle
    exact ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_not.comp computableInPolyTime_hasZero) hloop
  · intro x
    simp only [fptBranch1, Set.mem_ofPred_eq, dec, Bool.and_eq_true, Bool.not_eq_true',
      hasZeroThreshold_iff_any, Bool.not_eq_true]
    refine and_congr Iff.rfl ?_
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    have hstep : ∀ (i : ℕ) (hi : i < x.syds.graph.distinctVertices.length),
        (x.syds.evolveUndir
            (SyDSInstance.singletonBits x.syds.graph.distinctVertices.length i)).count true =
          hammingWeight ((x.syds.toThreshSyDS.successor)^[Fintype.card
            {u // u ∈ x.syds.graph.vertices}]
              (fun u => decide (u = x.syds.graph.vertexEquiv ⟨i, hi⟩))) := by
      intro i hi
      have hlen : (x.syds.evolveUndir
            (SyDSInstance.singletonBits x.syds.graph.distinctVertices.length i)).length =
          x.syds.numVertices :=
        x.syds.length_evolveUndir (by rw [SyDSInstance.length_singletonBits,
          SyDSInstance.numVertices_eq])
      rw [← x.syds.hammingWeight_configOfBits hlen, x.syds.configOfBits_evolveUndir,
        x.syds.configOfBits_singletonBits hi]
    constructor
    · rintro ⟨v, hv1, hle⟩
      let i := x.syds.graph.vertexEquiv.symm v
      refine ⟨i.1, i.2, ?_, ?_⟩
      · have hval : x.syds.graph.distinctVertices.getD i.1 0 = v.1 := by
          have := congrArg Subtype.val (x.syds.graph.vertexEquiv.apply_symm_apply v)
          rwa [Cslib.Complexity.Graph.vertexEquiv_apply] at this
        rwa [hval]
      · rw [hstep i.1 i.2]
        simpa [i] using hle
    · rintro ⟨i, hi, ht1, hle⟩
      refine ⟨x.syds.graph.vertexEquiv ⟨i, hi⟩, ?_, ?_⟩
      · change x.syds.threshOf (x.syds.graph.vertexEquiv ⟨i, hi⟩).1 = 1
        rwa [Cslib.Complexity.Graph.vertexEquiv_apply]
      · rwa [← hstep i hi]

/-- Elementary binary-encoding witness: any boolean vector `p : Fin k → Bool` is realized as the
low `k` bits `((r >>> i) &&& 1) = 1` of some `r < 2 ^ k`. -/
private theorem exists_lt_two_pow_bitMask :
    ∀ (k : ℕ) (p : Fin k → Bool),
      ∃ r < 2 ^ k, ∀ i : Fin k, decide (((r >>> i.1) &&& 1) = 1) = p i
  | 0, _ => ⟨0, by norm_num, fun i => Fin.elim0 i⟩
  | k + 1, p => by
    obtain ⟨r', hr', hspec⟩ := exists_lt_two_pow_bitMask k fun j => p j.succ
    let b : ℕ := if p 0 = true then 1 else 0
    refine ⟨2 * r' + b, ?_, fun i => ?_⟩
    · have hb : b ≤ 1 := by dsimp only [b]; split_ifs <;> omega
      rw [pow_succ']
      omega
    · refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.val_zero, Nat.shiftRight_zero, Nat.and_one_is_mod]
        have hmod : (2 * r' + b) % 2 = b := by dsimp only [b]; split_ifs <;> omega
        rw [hmod]
        dsimp only [b]
        rcases Bool.eq_false_or_eq_true (p 0) with hp0 | hp0 <;> simp [hp0]
      · simp only [Fin.val_succ, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
        have hdiv : (2 * r' + b) / 2 ^ (j.1 + 1) = r' / 2 ^ j.1 := by
          rw [pow_succ', ← Nat.div_div_eq_div_mul]
          have h2 : (2 * r' + b) / 2 = r' := by dsimp only [b]; split_ifs <;> omega
          rw [h2]
        rw [hdiv]
        have hj := hspec j
        simpa only [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod] using hj

/-- Candidate bitstring on all `distinctVertices` reconstructed from the `k`-bit mask `r` for the
vertices with threshold `> 1`. -/
private def highThreshMaskBits (x : NMinFPEInstance) (r : ℕ) : List Bool :=
  let vs := x.syds.graph.distinctVertices
  (List.range vs.length).map fun i =>
    let v := vs.getD i 0
    if decide (1 < x.syds.threshOf v) then
      let pos := (vs.take i).countP fun u => decide (1 < x.syds.threshOf u)
      decide (((r >>> pos) &&& 1) = 1)
    else
      false

private def fptBranch2Check (p : NMinFPEInstance × ℕ) : Bool :=
  let x := p.1
  let cfg := highThreshMaskBits x p.2
  (!(x.syds.graph.distinctVertices.any fun v => decide (x.syds.threshOf v = 0))) &&
    decide (x.syds.stepUndir cfg = cfg) &&
    decide (1 ≤ cfg.count true) &&
    decide (cfg.count true ≤ x.q)

private theorem computableInPolyTime_numHighThresh :
    ComputableInPolyTime NMinFPEInstance.numHighThresh encNMinFPE encUnary := by
  have heq : NMinFPEInstance.numHighThresh =
      fun x : NMinFPEInstance =>
        (x.syds.graph.distinctVertices.filter fun v => decide (1 < x.syds.threshOf v)).length :=
    funext fun x => by rw [NMinFPEInstance.numHighThresh_eq, SyDSInstance.numHighThresh_eq]
  rw [heq]
  refine (ComputableInPolyTime.length_list encNat).comp
    (ComputableInPolyTime.filterWithInput (encA := encNat)
      (by fun_prop : ComputableInPolyTime
        (fun x : NMinFPEInstance => x.syds.graph.distinctVertices) encNMinFPE (encList encNat)) ?_)
  exact ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 1)
    (SyDSInstance.computableInPolyTime_threshOf (by fun_prop) (by fun_prop))

private theorem computableInPolyTime_fptBranch2Check :
    ComputableInPolyTime fptBranch2Check (encPair encNMinFPE encNat) encBool := by
  have hcfg : ComputableInPolyTime (fun p : NMinFPEInstance × ℕ => highThreshMaskBits p.1 p.2)
      (encPair encNMinFPE encNat) encBits := by
    unfold highThreshMaskBits
    have hn : ComputableInPolyTime
        (fun p : NMinFPEInstance × ℕ => p.1.syds.graph.distinctVertices.length)
        (encPair encNMinFPE encNat) encUnary := by fun_prop
    refine ComputableInPolyTime.mapToBitsWithInput (enc := encUnary)
      (ComputableInPolyTime.range.comp hn) ?_
    have hv : ComputableInPolyTime
        (fun q : (NMinFPEInstance × ℕ) × ℕ => q.1.1.syds.graph.distinctVertices.getD q.2 0)
        (encPair (encPair encNMinFPE encNat) encUnary) encNat := by fun_prop
    have hcond : ComputableInPolyTime
        (fun q : (NMinFPEInstance × ℕ) × ℕ =>
          decide (1 < q.1.1.syds.threshOf (q.1.1.syds.graph.distinctVertices.getD q.2 0)))
        (encPair (encPair encNMinFPE encNat) encUnary) encBool :=
      ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 1)
        (SyDSInstance.computableInPolyTime_threshOf (by fun_prop) hv)
    have htake : ComputableInPolyTime
        (fun q : (NMinFPEInstance × ℕ) × ℕ =>
          q.1.1.syds.graph.distinctVertices.take q.2)
        (encPair (encPair encNMinFPE encNat) encUnary) (encList encNat) :=
      ComputableInPolyTime.listTakeWithInput (by fun_prop) (by fun_prop)
    have hpos : ComputableInPolyTime
        (fun q : (NMinFPEInstance × ℕ) × ℕ =>
          (q.1.1.syds.graph.distinctVertices.take q.2).countP fun u =>
            decide (1 < q.1.1.syds.threshOf u))
        (encPair (encPair encNMinFPE encNat) encUnary) encUnary := by
      refine ComputableInPolyTime.countPWithInput (encA := encNat) htake ?_
      exact ComputableInPolyTime.binary_lt' (ComputableInPolyTime.const 1)
        (SyDSInstance.computableInPolyTime_threshOf (by fun_prop) (by fun_prop))
    have hbit : ComputableInPolyTime
        (fun q : (NMinFPEInstance × ℕ) × ℕ =>
          decide (((q.1.2 >>> ((q.1.1.syds.graph.distinctVertices.take q.2).countP fun u =>
            decide (1 < q.1.1.syds.threshOf u))) &&& 1) = 1))
        (encPair (encPair encNMinFPE encNat) encUnary) encBool := by
      have hsh := ComputableInPolyTime.binary_shiftRight'
        (by fun_prop : ComputableInPolyTime (fun q : (NMinFPEInstance × ℕ) × ℕ => q.1.2)
          (encPair (encPair encNMinFPE encNat) encUnary) encNat)
        (ComputableInPolyTime.unary_to_binary.comp hpos)
      exact (ComputableInPolyTime.binary_and' hsh (ComputableInPolyTime.const 1)).decide_eq'
        (ComputableInPolyTime.const 1)
    exact ComputableInPolyTime.ite' hcond hbit (ComputableInPolyTime.const false)
  unfold fptBranch2Check
  have hno0 : ComputableInPolyTime
      (fun p : NMinFPEInstance × ℕ =>
        !(p.1.syds.graph.distinctVertices.any fun v => decide (p.1.syds.threshOf v = 0)))
      (encPair encNMinFPE encNat) encBool :=
    ComputableInPolyTime.bool_not.comp
      (computableInPolyTime_hasZero.comp (ComputableInPolyTime.fst _ _))
  have hstep : ComputableInPolyTime
      (fun p : NMinFPEInstance × ℕ => p.1.syds.stepUndir (highThreshMaskBits p.1 p.2))
      (encPair encNMinFPE encNat) encBits :=
    SyDSInstance.computableInPolyTime_stepUndir.comp
      ((by fun_prop : ComputableInPolyTime (fun p : NMinFPEInstance × ℕ => p.1.syds)
        (encPair encNMinFPE encNat) encSyDS).prod hcfg)
  have hcnt : ComputableInPolyTime
      (fun p : NMinFPEInstance × ℕ => (highThreshMaskBits p.1 p.2).count true)
      (encPair encNMinFPE encNat) encUnary :=
    ComputableInPolyTime.bitsCountWithInput hcfg (ComputableInPolyTime.const true)
  have hfp := hstep.decide_eq' hcfg
  have h1 := ComputableInPolyTime.unary_le.comp ((ComputableInPolyTime.const 1).prod hcnt)
  have hq := ComputableInPolyTime.binary_le' (ComputableInPolyTime.unary_to_binary.comp hcnt)
    (by fun_prop : ComputableInPolyTime (fun p : NMinFPEInstance × ℕ => p.1.q)
      (encPair encNMinFPE encNat) encNat)
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hno0 hfp) h1) hq

private theorem fptBranch2_mem_FPT :
    fptBranch2 ∈ Cslib.Complexity.FPT encNMinFPE NMinFPEInstance.numHighThresh := by
  have hexp : DecidableInExpTime fptBranch2 encNMinFPE NMinFPEInstance.numHighThresh
      (1 / (1 : ℕ) + (0 : ℕ) * (0 : ℝ)) := by
    refine DecidableInExpTime.of_exhaustiveSearch (B := ({true} : Set Bool))
      (encB := encBool) (μB := fun _ => 0)
      computableInPolyTime_fptBranch2Check computableInPolyTime_numHighThresh
      ?_ (c := 0) (fun _ _ => Nat.zero_le _) (M := 1) (K := 0) (fun _ => by simp) (δ := 0) le_rfl
      (DecidableInExpTime.of_computableInPolyTime ComputableInPolyTime.id' fun _ => Iff.rfl)
    intro x
    simp only [fptBranch2, Set.mem_ofPred_eq, Set.mem_singleton_iff, fptBranch2Check,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, hasZeroThreshold_iff_any,
      Bool.not_eq_true]
    let vs := x.syds.graph.distinctVertices
    let pred : ℕ → Bool := fun u => decide (1 < x.syds.threshOf u)
    have hlen_mask : ∀ r, (highThreshMaskBits x r).length = vs.length := fun r => by
      simp [highThreshMaskBits, vs]
    constructor
    · rintro ⟨hno0, C, ⟨hfp, hnt⟩, hCle, hhi⟩
      -- Map each position `p < numHighThresh` to the `p`-th high-threshold vertex index in `vs`.
      let hiIndices : List ℕ := (List.range vs.length).filter fun i => pred (vs.getD i 0)
      have hhi_len : hiIndices.length = x.numHighThresh := by
        rw [NMinFPEInstance.numHighThresh_eq, SyDSInstance.numHighThresh_eq]
        dsimp only [hiIndices, pred, vs]
        have hmap : vs.filter (fun v => decide (1 < x.syds.threshOf v)) =
            ((List.range vs.length).filter fun i =>
              decide (1 < x.syds.threshOf (vs.getD i 0))).map fun i => vs.getD i 0 := by
          have hvs_eq : vs = (List.range vs.length).map fun i => vs.getD i 0 := by
            refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
            simp [hi1]
          conv_lhs => rw [hvs_eq]
          rw [List.filter_map]
          rfl
        rw [hmap, List.length_map]
      have hhi_lt : ∀ j : Fin hiIndices.length, hiIndices[j.1] < vs.length := fun j => by
        have hmem : hiIndices[j.1] ∈ hiIndices := List.getElem_mem j.2
        simp only [hiIndices, List.mem_filter, List.mem_range] at hmem
        exact hmem.1
      have hhi_pos : ∀ (i : ℕ) (hi : i < vs.length), pred (vs.getD i 0) = true →
          ∃ j : Fin hiIndices.length, hiIndices[j.1] = i ∧
            (vs.take i).countP pred = j.1 := by
        intro i hi hpred
        have htake_eq : vs.take i = (List.range i).map fun t => vs.getD t 0 := by
          refine List.ext_getElem (by simp; omega) fun t ht1 ht2 => ?_
          simp only [List.getElem_take, List.getElem_map, List.getElem_range]
          have htvs : t < vs.length := by simp at ht2; omega
          simp [htvs]
        have hsplit : List.range vs.length =
            List.range i ++ i :: ((List.range (vs.length - i - 1)).map (fun t => i + 1 + t)) := by
          refine List.ext_getElem (by simp; omega) fun t ht1 ht2 => ?_
          simp only [List.getElem_range]
          by_cases hti : t < i
          · rw [List.getElem_append_left (by simp only [List.length_range]; exact hti),
              List.getElem_range]
          · rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_range]
            by_cases hteq : t = i
            · subst hteq; simp
            · have hne0 : ¬(t - i = 0) := by omega
              simp only [List.getElem_cons, hne0, ↓reduceDIte, List.getElem_map, List.getElem_range]
              omega
        have hfilt_split : hiIndices =
            ((List.range i).filter fun t => pred (vs.getD t 0)) ++
            i :: (((List.range (vs.length - i - 1)).map (fun t => i + 1 + t)).filter
              fun t => pred (vs.getD t 0)) := by
          dsimp only [hiIndices]
          rw [hsplit, List.filter_append, List.filter_cons, hpred]
          simp
        let p := ((List.range i).filter fun t => pred (vs.getD t 0)).length
        have hp_lt : p < hiIndices.length := by
          rw [hfilt_split, List.length_append, List.length_cons]; omega
        refine ⟨⟨p, hp_lt⟩, ?_, ?_⟩
        · simp only [hfilt_split]
          rw [List.getElem_append_right (le_refl p)]
          simp [p]
        · rw [htake_eq, List.countP_map, List.countP_eq_length_filter]
          rfl
      let target : Fin hiIndices.length → Bool := fun j =>
        C (x.syds.graph.vertexEquiv ⟨hiIndices[j.1], hhi_lt j⟩)
      obtain ⟨r, hr, hbits⟩ := exists_lt_two_pow_bitMask hiIndices.length target
      refine ⟨r, hhi_len ▸ hr, ?_⟩
      have hmask_eq : highThreshMaskBits x r = x.syds.bitsOfConfig C := by
        refine List.ext_getElem
          (by rw [hlen_mask, x.syds.length_bitsOfConfig]; rfl) fun i hi1 hi2 => ?_
        have hi : i < vs.length := hlen_mask r ▸ hi1
        rw [x.syds.getElem_bitsOfConfig C i hi2]
        simp only [highThreshMaskBits, List.getElem_map, List.getElem_range]
        by_cases hp : 1 < x.syds.threshOf (vs.getD i 0)
        · have hp' : pred (vs.getD i 0) = true := decide_eq_true hp
          obtain ⟨j, hj_eq, hj_pos⟩ := hhi_pos i hi hp'
          dsimp only [vs] at hp
          simp only [hp, decide_true, ↓reduceIte]
          have hpos_eq : ((vs.take i).countP fun u => decide (1 < x.syds.threshOf u)) = j.1 :=
            hj_pos
          dsimp only [vs] at hpos_eq
          rw [hpos_eq, hbits j]
          dsimp only [target]
          have hfin : (⟨hiIndices[j.1], hhi_lt j⟩ : Fin vs.length) = ⟨i, hi⟩ := Fin.ext hj_eq
          rw [hfin]
        · dsimp only [vs] at hp
          simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]
          symm
          apply Bool.eq_false_iff.2
          intro hCtrue
          have hlt := hhi _ hCtrue
          have hthr_eq : x.syds.toThreshSyDS.threshold (x.syds.graph.vertexEquiv ⟨i, hi⟩) =
              x.syds.threshOf (x.syds.graph.distinctVertices.getD i 0) := by
            rw [SyDSInstance.toThreshSyDS_threshold, Cslib.Complexity.Graph.vertexEquiv_apply]
          exact hp (hthr_eq ▸ hlt)
      have hcfg : x.syds.configOfBits (highThreshMaskBits x r) = C := by
        rw [hmask_eq, x.syds.configOfBits_bitsOfConfig]
      have hstep_eq : x.syds.stepUndir (highThreshMaskBits x r) = highThreshMaskBits x r := by
        refine List.ext_getElem
          (by rw [x.syds.length_stepUndir, hlen_mask]; rfl) fun i hi1 hi2 => ?_
        have hi : i < vs.length := hlen_mask r ▸ hi2
        have h1 := congrFun (x.syds.configOfBits_stepUndir (highThreshMaskBits x r))
          (x.syds.graph.vertexEquiv ⟨i, hi⟩)
        rw [x.syds.configOfBits_vertexEquiv, hcfg, hfp, ← hcfg,
          x.syds.configOfBits_vertexEquiv] at h1
        dsimp only [Fin.val_mk] at h1
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at h1
        exact h1
      have hcnt : (highThreshMaskBits x r).count true = hammingWeight C := by
        rw [← x.syds.hammingWeight_configOfBits (hlen_mask r), hcfg]
      exact ⟨⟨⟨hno0, hstep_eq⟩, hcnt ▸ hnt⟩, hcnt ▸ hCle⟩
    · rintro ⟨r, _, ⟨⟨hno0, hstep⟩, h1⟩, hq⟩
      refine ⟨hno0, x.syds.configOfBits (highThreshMaskBits x r), ⟨?_, ?_⟩, ?_, ?_⟩
      · rw [ThreshSyDS.isFixedPoint_iff_successor, ← x.syds.configOfBits_stepUndir, hstep]
      · rw [isNontrivial_iff_one_le, x.syds.hammingWeight_configOfBits (hlen_mask r)]
        exact h1
      · rw [x.syds.hammingWeight_configOfBits (hlen_mask r)]
        exact hq
      · intro v hCv
        set i := x.syds.graph.vertexEquiv.symm v
        have hv : x.syds.graph.vertexEquiv i = v := x.syds.graph.vertexEquiv.apply_symm_apply v
        rw [← hv, x.syds.configOfBits_vertexEquiv] at hCv
        simp only [highThreshMaskBits] at hCv
        rw [List.getD_eq_getElem _ _ (by simp [i.2]), List.getElem_map, List.getElem_range] at hCv
        have hval : x.syds.graph.distinctVertices.getD i.1 0 = v.1 := by
          have := congrArg Subtype.val hv
          rwa [Cslib.Complexity.Graph.vertexEquiv_apply] at this
        rw [hval] at hCv
        split_ifs at hCv with h
        exact of_decide_eq_true h
  exact hexp.mem_FPT

/-- **Theorem 5.2** (`thm:fpt`, `main.tex:625-628`): `NMIN-FPE` for `(Bool, Thresh)`-SyDSs is
fixed-parameter tractable with respect to the number `k` of vertices having threshold strictly
greater than `1`. -/
theorem nmin_fpe_mem_FPT :
    NMinFPE ∈ Cslib.Complexity.FPT encNMinFPE NMinFPEInstance.numHighThresh := by
  rw [nmin_fpe_eq_union_branches]
  exact union_mem_FPT (P_subset_FPT fptBranch0_mem_P)
    (union_mem_FPT (P_subset_FPT fptBranch1_mem_P) fptBranch2_mem_FPT)

end Papers.arxiv_2301_04090

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alice Paul, Susan Martonosi, "The All-Pairs
   Vitality-Maximization (VIMAX) Problem", arXiv:2302.01227, https://arxiv.org/abs/2302.01227v1,
   DOI: https://doi.org/10.1007/s10479-024-06022-4. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Combinatorics.Network.MinimumCut.Residual
public import TauCeti.Combinatorics.Network.ShortestAugmentation

import Mathlib.Algebra.BigOperators.Fin

/-!
# Network Flow Capacity, All-Pairs Vitality, and the VIMAX Optimization Problem

Foundational definitions and structural lemmas for the All-Pairs Vitality-Maximization (VIMAX)
problem on finite directed general-capacity networks (`arXiv:2302.01227v1`, Section 3.1,
Section 3.2.2, Section 6.2, and Appendix A):

1. **Maximum `s`–`t` flow value (`maxFlowVal`)**: defined directly from maximum ordinary flows
   (`TauCeti.Flow.IsMaximum`) over any linearly ordered additive commutative group `K`, with
   max-flow/min-cut characterization via `TauCeti.TerminalCut.pairMinimumValue`, capacity
   monotonicity, and preservation under monotone additive homomorphisms.
2. **Vertex deletion (`deleteVertsCap`)**: deleting a vertex set `S` by zeroing capacities on
   incident arrows, with algebraic union/commutativity/monotonicity lemmas and boundary vanishing.
3. **Flow capacity, pairwise vitality, all-pairs vitality, and vitality effect**:
   - $Z_k(G)$ (`flowCapacity`, Equation 1) and deletion monotonicity
     `Z_k(G \ S) ≤ Z_k(G)`;
   - $\mathcal{L}_k^{s,t}(G)$ (`pairVitality`, Appendix A) and $\mathcal{L}_k(G)$
     (`allPairsVitality`, Equation 2);
   - vitality effect $\mathcal{L}_k(G \setminus S) - \mathcal{L}_k(G)$ (`vitalityEffect`);
   - unconstrained and cardinality-constrained VIMAX optimal values (`vimaxValue`, Equation 3, and
     `vimaxCardValue`, Section 3.2.2);
   - vertex-multiplicity-weighted vitality (`weightedAllPairsVitality`, Section 6.2).

## Main declarations

- **Maximum flow value**: `maxFlowVal`, `maxFlowVal_def`, `val_eq_maxFlowVal`,
  `exists_isMaximum_val_eq_maxFlowVal`, `maxFlowVal_eq_pairMinimumValue`,
  `maxFlowVal_eq_iff_forall_le_and_exists_le`, `maxFlowVal_mono`, `map_maxFlowVal`.
- **Vertex deletion**: `deleteVertsCap`, `deleteVertsCap_apply`, `deleteVertsCap_deleteVertsCap`,
  `deleteVertsCap_nonneg`, `deleteVertsCap_le`, `deleteVertsCap_anti`,
  `maxFlowVal_deleteVertsCap_of_mem_left`, `maxFlowVal_deleteVertsCap_of_mem_right`.
- **Vitality & VIMAX**: `flowCapacity`, `flowCapacity_deleteVertsCap_le`, `pairVitality`,
  `allPairsVitality`, `allPairsVitality_eq_sum_pairVitality`, `vitalityEffect`, `vimaxValue`,
  `vimaxCardValue`, `vimaxAdmissibleSets`, `weightedAllPairsVitality`.

## Source correspondence

- `Networks.tex` (`arXiv:2302.01227v1`, Section 3.1):
  -  (Equation 1, line 238): `flowCapacity`,
    `flowCapacity_deleteVertsCap_le`.
  -  (Equation 2, line 247): `allPairsVitality`,
    `allPairsVitality_eq_sum_pairVitality`, `vitalityEffect`.
  -  (Equation 3, line 255): `vimaxValue`, `vimaxCardValue`,
    `vimaxCardValue_eq_vimaxValue`.
  - Section 6.2 (line 674): `weightedAllPairsVitality`.
  - Appendix A (line 753): `pairVitality`.

## Formalization Notes

None in Section 3.1 definitions.
-/

public section

namespace Papers.arxiv_2302_01227

open TauCeti Finset

universe u v w

/-! ### 1. Maximum `s`–`t` Flow Value and Max-Flow / Min-Cut Calculus -/

section MaxFlowVal

variable {V : Type u} {Q : V → V → Type v} {K : Type w}
variable [Fintype V] [∀ v w, Fintype (Q v w)] [AddCommGroup K] [LinearOrder K]

/-- Value $z_{st}(G)$ of a maximum `s`–`t` flow for capacities `cap` (`0` if no maximum flow
exists; for nonnegative capacities in an ordered additive group, `Flow.exists_isMaximum` guarantees
existence). -/
noncomputable def maxFlowVal (cap : Assignment Q K) (s t : V) : K := by
  classical
  exact if h : ∃ f : Flow cap s t, f.IsMaximum then h.choose.val else 0

theorem maxFlowVal_def (cap : Assignment Q K) (s t : V) :
    maxFlowVal cap s t =
      have := Classical.propDecidable (∃ f : Flow cap s t, f.IsMaximum)
      if h : ∃ f : Flow cap s t, f.IsMaximum then h.choose.val else 0 := by rfl

/-- Every maximum ordinary `s`–`t` flow has value equal to `maxFlowVal cap s t`. -/
theorem val_eq_maxFlowVal {cap : Assignment Q K} {s t : V}
    {f : Flow cap s t} (hf : f.IsMaximum) :
    f.val = maxFlowVal cap s t := by
  classical
  rw [maxFlowVal_def]
  split_ifs with hex
  · have hfB : f.toBoundedFlow.IsMaximum := (Flow.isMaximum_toBoundedFlow f).2 hf
    have hgB : hex.choose.toBoundedFlow.IsMaximum :=
      (Flow.isMaximum_toBoundedFlow _).2 hex.choose_spec
    exact hfB.val_eq hgB
  · exact False.elim (hex ⟨f, hf⟩)

/-- At coinciding terminals `s = t`, `maxFlowVal cap s s = 0`. -/
@[simp, grind =]
theorem maxFlowVal_self (cap : Assignment Q K) (s : V) :
    maxFlowVal cap s s = 0 := by
  classical
  rw [maxFlowVal_def]
  split_ifs with hex
  · exact hex.choose.toBoundedFlow.val_eq_zero_of_eq rfl
  · rfl

/-- `maxFlowVal cap s t` is always nonnegative. -/
theorem maxFlowVal_nonneg (cap : Assignment Q K) (s t : V) :
    0 ≤ maxFlowVal cap s t := by
  classical
  rw [maxFlowVal_def]
  split_ifs with hex
  · exact hex.choose.val_nonneg
  · exact le_rfl

section OrderedAdd

variable [IsOrderedAddMonoid K]

/-- For nonnegative capacities `0 ≤ cap`, there exists a maximum `s`–`t` flow attaining
`maxFlowVal cap s t`. -/
theorem exists_isMaximum_val_eq_maxFlowVal {cap : Assignment Q K} (hcap : 0 ≤ cap) (s t : V) :
    ∃ f : Flow cap s t, f.IsMaximum ∧ f.val = maxFlowVal cap s t := by
  obtain ⟨f, hf⟩ := Flow.exists_isMaximum (s := s) (t := t) hcap
  exact ⟨f, hf, val_eq_maxFlowVal hf⟩

/-- For nonnegative capacities `0 ≤ cap` in an additive subgroup `H`, there exists an `H`-valued
maximum `s`–`t` flow attaining `maxFlowVal cap s t`. -/
theorem exists_isMaximum_mem_val_eq_maxFlowVal {cap : Assignment Q K} (hcap : 0 ≤ cap)
    (H : AddSubgroup K) (hcapH : ∀ ⦃v w⦄ (e : Q v w), cap e ∈ H) (s t : V) :
    ∃ f : Flow cap s t, f.IsMaximum ∧ (∀ ⦃v w⦄ (e : Q v w), f.toFun e ∈ H) ∧
      f.val = maxFlowVal cap s t := by
  obtain ⟨f, hf, hmem⟩ := Flow.exists_isMaximum_mem (s := s) (t := t) hcap H hcapH
  exact ⟨f, hf, hmem, val_eq_maxFlowVal hf⟩

/-- Every feasible ordinary `s`–`t` flow has value at most `maxFlowVal cap s t`. -/
theorem le_maxFlowVal_of_flow {cap : Assignment Q K} (hcap : 0 ≤ cap) {s t : V}
    (f : Flow cap s t) :
    f.val ≤ maxFlowVal cap s t := by
  obtain ⟨g, hg, hval⟩ := exists_isMaximum_val_eq_maxFlowVal hcap s t
  exact hval ▸ Flow.isMaximum_iff.1 hg f

/-- **Max-Flow / Min-Cut Theorem (`maxFlowVal` form)**: for nonnegative capacities `0 ≤ cap`,
`maxFlowVal cap s t` equals the directed minimum-cut value
`TerminalCut.pairMinimumValue (fun S ↦ arrowSum cap S Sᶜ) s t`. -/
theorem maxFlowVal_eq_pairMinimumValue [DecidableEq V] {cap : Assignment Q K}
    (hcap : 0 ≤ cap) (s t : V) :
    maxFlowVal cap s t =
      TerminalCut.pairMinimumValue (fun S : Finset V ↦ arrowSum cap S Sᶜ) s t := by
  obtain ⟨f, hf, hval⟩ := exists_isMaximum_val_eq_maxFlowVal hcap s t
  have hfB : f.toBoundedFlow.IsMaximum := (Flow.isMaximum_toBoundedFlow f).2 hf
  have hcut : cutBound (0 : Assignment Q K) cap = fun S : Finset V ↦ arrowSum cap S Sᶜ :=
    funext (cutBound_zero_left cap)
  rw [← hval, hfB.val_eq_pairMinimumValue, hcut]

/-- **Weak Duality (`maxFlowVal` form)**: for `0 ≤ cap` and any cut `S` with `s ∈ S` and `t ∉ S`,
`maxFlowVal cap s t ≤ arrowSum cap S Sᶜ`. -/
theorem maxFlowVal_le_arrowSum [DecidableEq V] {cap : Assignment Q K} (hcap : 0 ≤ cap)
    {s t : V} {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) :
    maxFlowVal cap s t ≤ arrowSum cap S Sᶜ := by
  obtain ⟨f, _, hval⟩ := exists_isMaximum_val_eq_maxFlowVal hcap s t
  exact hval ▸ f.val_le_arrowSum hs ht

/-- For distinct terminals `s ≠ t` and `0 ≤ cap`, some `s`–`t` cut attains `maxFlowVal cap s t`. -/
theorem exists_cut_arrowSum_eq_maxFlowVal [DecidableEq V] {cap : Assignment Q K}
    {s t : V} (hst : s ≠ t) (hcap : 0 ≤ cap) :
    ∃ S : Finset V, s ∈ S ∧ t ∉ S ∧ maxFlowVal cap s t = arrowSum cap S Sᶜ := by
  obtain ⟨f, hf, hval⟩ := exists_isMaximum_val_eq_maxFlowVal hcap s t
  obtain ⟨S, hs, ht, hS⟩ := hf.exists_val_eq_arrowSum hst
  exact ⟨S, hs, ht, hval.symm.trans hS⟩

/-- Min-cut characterization of `maxFlowVal`: for distinct terminals `s ≠ t` and `0 ≤ cap`,
`maxFlowVal cap s t = c` iff every `s`–`t` cut has capacity at least `c` and some `s`–`t` cut has
capacity at most `c`. -/
theorem maxFlowVal_eq_iff_forall_le_and_exists_le [DecidableEq V] {cap : Assignment Q K}
    (hcap : 0 ≤ cap) {s t : V} (hst : s ≠ t) (c : K) :
    maxFlowVal cap s t = c ↔
      (∀ S : Finset V, s ∈ S → t ∉ S → c ≤ arrowSum cap S Sᶜ) ∧
      (∃ S : Finset V, s ∈ S ∧ t ∉ S ∧ arrowSum cap S Sᶜ ≤ c) := by
  constructor
  · rintro rfl
    obtain ⟨S, hs, ht, hEq⟩ := exists_cut_arrowSum_eq_maxFlowVal hst hcap
    exact ⟨fun T hsT htT ↦ maxFlowVal_le_arrowSum hcap hsT htT, ⟨S, hs, ht, hEq.symm.le⟩⟩
  · rintro ⟨hLow, ⟨S, hs, ht, hUp⟩⟩
    obtain ⟨T, hsT, htT, hEq⟩ := exists_cut_arrowSum_eq_maxFlowVal hst hcap
    exact le_antisymm ((maxFlowVal_le_arrowSum hcap hs ht).trans hUp)
      (hEq.symm ▸ hLow T hsT htT)

omit [Fintype V] in
/-- Any single arrow `e : Q u w` crossing from `S` to `T` contributes at least `cap e` to
`arrowSum cap S T` when `0 ≤ cap`. -/
theorem single_le_arrowSum {cap : Assignment Q K} (hcap : 0 ≤ cap) {S T : Finset V}
    {u w : V} (hu : u ∈ S) (hw : w ∈ T) (e : Q u w) :
    cap e ≤ arrowSum cap S T := by
  rw [arrowSum_def]
  calc
    cap e ≤ ∑ e' : Q u w, cap e' :=
      single_le_sum (fun e' _ ↦ hcap u w e') (mem_univ e)
    _ ≤ ∑ w' ∈ T, ∑ e' : Q u w', cap e' :=
      single_le_sum (f := fun w' ↦ ∑ e' : Q u w', cap e')
        (fun w' _ ↦ sum_nonneg fun e' _ ↦ hcap u w' e') hw
    _ ≤ ∑ u' ∈ S, ∑ w' ∈ T, ∑ e' : Q u' w', cap e' :=
      single_le_sum (f := fun u' ↦ ∑ w' ∈ T, ∑ e' : Q u' w', cap e')
        (fun u' _ ↦ sum_nonneg fun w' _ ↦ sum_nonneg fun e' _ ↦ hcap u' w' e') hu

/-- Every `s`–`t` cut `(S, Sᶜ)` is crossed by at least one arrow of any directed walk
`p : ArrowWalk Q s t`, so `arrowSum cap S Sᶜ` is at least any lower bound `b` on `p`'s arrows. -/
theorem le_arrowSum_of_arrowWalk [DecidableEq V] {cap : Assignment Q K} (hcap : 0 ≤ cap)
    {s t : V} (p : ArrowWalk Q s t) {b : K} (hp : ∀ a ∈ p.arrows, b ≤ cap a.2.2)
    {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) :
    b ≤ arrowSum cap S Sᶜ := by
  induction p with
  | nil => exact False.elim (ht hs)
  | @cons y z q e ih =>
    by_cases hy : y ∈ S
    · have hb : b ≤ cap e := hp ⟨y, z, e⟩ (by simp)
      exact hb.trans (single_le_arrowSum hcap hy (mem_compl.mpr ht) e)
    · exact ih (fun a ha ↦ hp a (by simp [ha])) hy

/-- Along any directed walk `p : ArrowWalk Q s t` (`s ≠ t`, `0 ≤ cap`) whose traversed arrows all
have capacity at least `b`, the maximum `s`–`t` flow value is at least `b`. -/
theorem le_maxFlowVal_of_arrowWalk {cap : Assignment Q K} (hcap : 0 ≤ cap) {s t : V}
    (hst : s ≠ t) {b : K} (p : ArrowWalk Q s t) (hp : ∀ a ∈ p.arrows, b ≤ cap a.2.2) :
    b ≤ maxFlowVal cap s t := by
  classical
  obtain ⟨S, hs, ht, hEq⟩ := exists_cut_arrowSum_eq_maxFlowVal hst hcap
  exact hEq.symm ▸ le_arrowSum_of_arrowWalk hcap p hp hs ht

/-- Capacity monotonicity of `maxFlowVal`: enlarging nonnegative capacities never decreases the
maximum `s`–`t` flow value. -/
theorem maxFlowVal_mono {cap₁ cap₂ : Assignment Q K} (hcap₁ : 0 ≤ cap₁)
    (hle : cap₁ ≤ cap₂) (s t : V) :
    maxFlowVal cap₁ s t ≤ maxFlowVal cap₂ s t := by
  obtain ⟨f, _, hval⟩ := exists_isMaximum_val_eq_maxFlowVal hcap₁ s t
  have hcap₂ : 0 ≤ cap₂ := hcap₁.trans hle
  let f₂ : Flow cap₂ s t :=
    { toFun := f.toFun
      mem_Icc := ⟨f.mem_Icc.1, f.mem_Icc.2.trans hle⟩
      conserve := f.conserve
      excessAt_sink_nonneg := f.excessAt_sink_nonneg }
  have hfval : f₂.val = f.val := by
    rw [BoundedFlow.val_def, BoundedFlow.val_def]
  rw [← hval, ← hfval]
  exact le_maxFlowVal_of_flow hcap₂ f₂

/-- Monotone additive homomorphisms preserve `maxFlowVal` on nonnegative-capacity networks. -/
theorem map_maxFlowVal {L : Type*} [AddCommGroup L] [LinearOrder L] [IsOrderedAddMonoid L]
    (φ : K →+ L) (hmono : Monotone φ) {cap : Assignment Q K} (hcap : 0 ≤ cap) (s t : V) :
    φ (maxFlowVal cap s t) = maxFlowVal (cap.map φ) s t := by
  classical
  have hcap' : 0 ≤ cap.map φ := fun x y e ↦ by
    simpa using hmono (hcap x y e)
  rcases eq_or_ne s t with rfl | hst
  · simp
  · obtain ⟨S, hs, ht, hS⟩ := exists_cut_arrowSum_eq_maxFlowVal hst hcap
    refine le_antisymm ?_ ?_
    · obtain ⟨T, hsT, htT, hT⟩ := exists_cut_arrowSum_eq_maxFlowVal hst hcap'
      calc
        φ (maxFlowVal cap s t) ≤ φ (arrowSum cap T Tᶜ) :=
          hmono (maxFlowVal_le_arrowSum hcap hsT htT)
        _ = arrowSum (cap.map φ) T Tᶜ := map_arrowSum φ cap T Tᶜ
        _ = maxFlowVal (cap.map φ) s t := hT.symm
    · calc
        maxFlowVal (cap.map φ) s t ≤ arrowSum (cap.map φ) S Sᶜ :=
          maxFlowVal_le_arrowSum hcap' hs ht
        _ = φ (arrowSum cap S Sᶜ) := (map_arrowSum φ cap S Sᶜ).symm
        _ = φ (maxFlowVal cap s t) := congrArg φ hS.symm

end OrderedAdd

end MaxFlowVal

/-! ### 2. Vertex Deletion on Capacities -/

section DeleteVertsCap

variable {V : Type u} {Q : V → V → Type v} {K : Type w}

/-- Capacity assignment representing the vertex-deleted graph $G \setminus S$: every arrow with at
least one endpoint in `S` receives capacity `0`, and all remaining arrows keep capacity `cap e`. -/
noncomputable def deleteVertsCap [Zero K] (cap : Assignment Q K) (S : Set V) :
    Assignment Q K :=
  fun x y e ↦ by
    classical
    exact if x ∈ S ∨ y ∈ S then 0 else cap e

theorem deleteVertsCap_apply [Zero K] (cap : Assignment Q K) (S : Set V) {x y : V}
    [Decidable (x ∈ S ∨ y ∈ S)] (e : Q x y) :
    deleteVertsCap cap S e = if x ∈ S ∨ y ∈ S then 0 else cap e := by
  unfold deleteVertsCap
  split_ifs <;> rfl

@[simp, grind =]
theorem deleteVertsCap_apply_of_mem_left [Zero K] (cap : Assignment Q K) {S : Set V}
    {x y : V} (hx : x ∈ S) (e : Q x y) :
    deleteVertsCap cap S e = 0 := by
  classical
  rw [deleteVertsCap_apply]
  split_ifs with h
  · rfl
  · exact False.elim (h (Or.inl hx))

@[simp, grind =]
theorem deleteVertsCap_apply_of_mem_right [Zero K] (cap : Assignment Q K) {S : Set V}
    {x y : V} (hy : y ∈ S) (e : Q x y) :
    deleteVertsCap cap S e = 0 := by
  classical
  rw [deleteVertsCap_apply]
  split_ifs with h
  · rfl
  · exact False.elim (h (Or.inr hy))

theorem deleteVertsCap_apply_of_notMem [Zero K] (cap : Assignment Q K) {S : Set V}
    {x y : V} (hx : x ∉ S) (hy : y ∉ S) (e : Q x y) :
    deleteVertsCap cap S e = cap e := by
  classical
  rw [deleteVertsCap_apply]
  split_ifs with h
  · exact False.elim ((not_or.mpr ⟨hx, hy⟩) h)
  · rfl

@[simp, grind =]
theorem deleteVertsCap_empty [Zero K] (cap : Assignment Q K) :
    deleteVertsCap cap ∅ = cap := by
  funext x y e
  exact deleteVertsCap_apply_of_notMem cap (Set.notMem_empty x) (Set.notMem_empty y) e

@[simp, grind =]
theorem deleteVertsCap_deleteVertsCap [Zero K] (cap : Assignment Q K) (S T : Set V) :
    deleteVertsCap (deleteVertsCap cap S) T = deleteVertsCap cap (S ∪ T) := by
  funext x y e
  by_cases hT : x ∈ T ∨ y ∈ T
  · rcases hT with hx | hy
    · simp [hx]
    · simp [hy]
  · simp only [not_or] at hT
    rw [deleteVertsCap_apply_of_notMem _ hT.1 hT.2]
    by_cases hS : x ∈ S ∨ y ∈ S
    · rcases hS with hx | hy
      · simp [hx]
      · simp [hy]
    · simp only [not_or] at hS
      rw [deleteVertsCap_apply_of_notMem _ hS.1 hS.2,
        deleteVertsCap_apply_of_notMem _ (by simp [hS.1, hT.1]) (by simp [hS.2, hT.2])]

theorem deleteVertsCap_comm [Zero K] (cap : Assignment Q K) (S T : Set V) :
    deleteVertsCap (deleteVertsCap cap S) T = deleteVertsCap (deleteVertsCap cap T) S := by
  rw [deleteVertsCap_deleteVertsCap, deleteVertsCap_deleteVertsCap, Set.union_comm]

theorem deleteVertsCap_nonneg [Zero K] [Preorder K] {cap : Assignment Q K} (hcap : 0 ≤ cap)
    (S : Set V) :
    0 ≤ deleteVertsCap cap S := by
  classical
  intro x y e
  rw [deleteVertsCap_apply]
  split_ifs
  · exact le_rfl
  · exact hcap x y e

theorem deleteVertsCap_le [Zero K] [Preorder K] {cap : Assignment Q K} (hcap : 0 ≤ cap)
    (S : Set V) :
    deleteVertsCap cap S ≤ cap := by
  classical
  intro x y e
  rw [deleteVertsCap_apply]
  split_ifs
  · exact hcap x y e
  · exact le_rfl

theorem deleteVertsCap_anti [Zero K] [Preorder K] {cap : Assignment Q K} (hcap : 0 ≤ cap)
    {S T : Set V} (hST : S ⊆ T) :
    deleteVertsCap cap T ≤ deleteVertsCap cap S := by
  intro x y e
  by_cases hS : x ∈ S ∨ y ∈ S
  · rcases hS with hx | hy
    · simp [hx, hST hx]
    · simp [hy, hST hy]
  · simp only [not_or] at hS
    rw [deleteVertsCap_apply_of_notMem _ hS.1 hS.2]
    exact deleteVertsCap_le hcap T x y e

theorem map_deleteVertsCap {L : Type*} [Zero K] [Zero L] (φ : K → L) (hφ : φ 0 = 0)
    (cap : Assignment Q K) (S : Set V) :
    (deleteVertsCap cap S).map φ = deleteVertsCap (cap.map φ) S := by
  classical
  funext x y e
  simp only [Assignment.map_apply, deleteVertsCap_apply]
  split_ifs <;> simp [hφ]

section FlowDeleted

variable [Fintype V] [∀ v w, Fintype (Q v w)] [AddCommGroup K] [LinearOrder K]
  [IsOrderedAddMonoid K]

/-- If the source `s` is deleted (`s ∈ S`), the maximum `s`–`t` flow value is `0`. -/
@[simp]
theorem maxFlowVal_deleteVertsCap_of_mem_left {cap : Assignment Q K} (hcap : 0 ≤ cap)
    {S : Set V} {s : V} (hs : s ∈ S) (t : V) :
    maxFlowVal (deleteVertsCap cap S) s t = 0 := by
  classical
  rcases eq_or_ne s t with rfl | hst
  · simp
  · refine le_antisymm ?_ (maxFlowVal_nonneg _ _ _)
    calc
      maxFlowVal (deleteVertsCap cap S) s t
          ≤ arrowSum (deleteVertsCap cap S) {s} {s}ᶜ :=
            maxFlowVal_le_arrowSum (deleteVertsCap_nonneg hcap S) (mem_singleton_self s)
              (by simp [hst.symm])
      _ = 0 := by
        rw [arrowSum_def]
        refine sum_eq_zero fun u hu ↦ sum_eq_zero fun w _ ↦ sum_eq_zero fun e _ ↦ ?_
        obtain rfl := mem_singleton.mp hu
        exact deleteVertsCap_apply_of_mem_left cap hs e

/-- If the sink `t` is deleted (`t ∈ S`), the maximum `s`–`t` flow value is `0`. -/
@[simp]
theorem maxFlowVal_deleteVertsCap_of_mem_right {cap : Assignment Q K} (hcap : 0 ≤ cap)
    {S : Set V} (s : V) {t : V} (ht : t ∈ S) :
    maxFlowVal (deleteVertsCap cap S) s t = 0 := by
  classical
  rcases eq_or_ne s t with rfl | hst
  · simp
  · refine le_antisymm ?_ (maxFlowVal_nonneg _ _ _)
    calc
      maxFlowVal (deleteVertsCap cap S) s t
          ≤ arrowSum (deleteVertsCap cap S) ({t}ᶜ : Finset V) ({t}ᶜ)ᶜ :=
            maxFlowVal_le_arrowSum (deleteVertsCap_nonneg hcap S) (by simp [hst]) (by simp)
      _ = 0 := by
        rw [compl_compl, arrowSum_def]
        refine sum_eq_zero fun u _ ↦ sum_eq_zero fun w hw ↦ sum_eq_zero fun e _ ↦ ?_
        obtain rfl := mem_singleton.mp hw
        exact deleteVertsCap_apply_of_mem_right cap ht e

end FlowDeleted

end DeleteVertsCap

/-! ### 3. Flow Capacity, All-Pairs Vitality, Vitality Effect, and VIMAX -/

section Vitality

variable {V : Type u} {Q : V → V → Type v} {K : Type w}
variable [Fintype V] [∀ v w, Fintype (Q v w)] [AddCommGroup K] [LinearOrder K]

/-- **Flow capacity of a graph with respect to key vertex `k`** (`arXiv:2302.01227v1`, Equation 1):
$$Z_k(G) = \sum_{\substack{s, t \in V \setminus \{k\} \\ s \neq t}} z_{st}(G).$$ -/
noncomputable def flowCapacity (cap : Assignment Q K) (k : V) : K := by
  classical
  exact ∑ s ∈ univ.erase k, ∑ t ∈ (univ.erase k).erase s, maxFlowVal cap s t

theorem flowCapacity_eq_sum [DecidableEq V] (cap : Assignment Q K) (k : V) :
    flowCapacity cap k =
      ∑ s ∈ univ.erase k, ∑ t ∈ (univ.erase k).erase s, maxFlowVal cap s t := by
  unfold flowCapacity
  refine sum_congr (by ext x; simp) fun s _ ↦ sum_congr (by ext t; simp) fun _ _ ↦ rfl

/-- Since `maxFlowVal cap s s = 0`, `flowCapacity cap k` equals the unrestricted double sum over
`univ.erase k`. -/
theorem flowCapacity_eq_sum_erase [DecidableEq V] (cap : Assignment Q K) (k : V) :
    flowCapacity cap k = ∑ s ∈ univ.erase k, ∑ t ∈ univ.erase k, maxFlowVal cap s t := by
  rw [flowCapacity_eq_sum]
  refine sum_congr rfl fun s hs ↦ ?_
  rw [← sum_erase_add (s := univ.erase k) (a := s) (f := maxFlowVal cap s) hs]
  simp

/-- **Pairwise vitality of `k` between `s` and `t`** (`arXiv:2302.01227v1`, Appendix A, line 753):
$$\mathcal{L}_k^{s,t}(G) = z_{st}(G) - z_{st}(G \setminus \{k\}).$$ -/
noncomputable def pairVitality (cap : Assignment Q K) (k s t : V) : K :=
  maxFlowVal cap s t - maxFlowVal (deleteVertsCap cap {k}) s t

theorem pairVitality_def (cap : Assignment Q K) (k s t : V) :
    pairVitality cap k s t = maxFlowVal cap s t - maxFlowVal (deleteVertsCap cap {k}) s t := by rfl

@[simp, grind =]
theorem pairVitality_self (cap : Assignment Q K) (k s : V) :
    pairVitality cap k s s = 0 := by
  simp [pairVitality_def]

/-- **All-pairs vitality of key vertex `k`** (`arXiv:2302.01227v1`, Equation 2):
$$\mathcal{L}_k(G) = Z_k(G) - Z_k(G \setminus \{k\}).$$ -/
noncomputable def allPairsVitality (cap : Assignment Q K) (k : V) : K :=
  flowCapacity cap k - flowCapacity (deleteVertsCap cap {k}) k

theorem allPairsVitality_def (cap : Assignment Q K) (k : V) :
    allPairsVitality cap k = flowCapacity cap k - flowCapacity (deleteVertsCap cap {k}) k := by rfl

/-- Decomposition of all-pairs vitality into pairwise vitalities (`arXiv:2302.01227v1`, line 757):
$\mathcal{L}_k(G) = \sum_{s, t \in V \setminus \{k\},\, s \neq t} \mathcal{L}_k^{s,t}(G)$. -/
theorem allPairsVitality_eq_sum_pairVitality [DecidableEq V] (cap : Assignment Q K) (k : V) :
    allPairsVitality cap k =
      ∑ s ∈ univ.erase k, ∑ t ∈ (univ.erase k).erase s, pairVitality cap k s t := by
  rw [allPairsVitality_def, flowCapacity_eq_sum_erase, flowCapacity_eq_sum_erase, ← sum_sub_distrib]
  refine sum_congr rfl fun s hs ↦ ?_
  rw [← sum_sub_distrib, ← sum_erase_add (s := univ.erase k) (a := s) (f := fun t ↦
    maxFlowVal cap s t - maxFlowVal (deleteVertsCap cap {k}) s t) hs]
  simp [pairVitality_def]

theorem allPairsVitality_eq_sum_erase [DecidableEq V] (cap : Assignment Q K) (k : V) :
    allPairsVitality cap k =
      ∑ s ∈ univ.erase k, ∑ t ∈ univ.erase k, pairVitality cap k s t := by
  rw [allPairsVitality_def, flowCapacity_eq_sum_erase, flowCapacity_eq_sum_erase, ← sum_sub_distrib]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [← sum_sub_distrib]
  rfl

/-- If `k ∈ S`, then $(G \setminus S) \setminus \{k\} = G \setminus S$, so
$\mathcal{L}_k(G \setminus S) = 0$. -/
@[simp]
theorem allPairsVitality_deleteVertsCap_of_mem (cap : Assignment Q K) {k : V} {S : Set V}
    (hk : k ∈ S) :
    allPairsVitality (deleteVertsCap cap S) k = 0 := by
  have hEq : S ∪ {k} = S := Set.union_eq_self_of_subset_right (Set.singleton_subset_iff.mpr hk)
  rw [allPairsVitality_def, deleteVertsCap_deleteVertsCap, hEq, sub_self]

/-- **Vitality effect of vertex subset `S` on key vertex `k`** (`arXiv:2302.01227v1`, Section 3.1,
line 252): $\mathcal{L}_k(G \setminus S) - \mathcal{L}_k(G)$. -/
noncomputable def vitalityEffect (cap : Assignment Q K) (k : V) (S : Set V) : K :=
  allPairsVitality (deleteVertsCap cap S) k - allPairsVitality cap k

theorem vitalityEffect_def (cap : Assignment Q K) (k : V) (S : Set V) :
    vitalityEffect cap k S =
      allPairsVitality (deleteVertsCap cap S) k - allPairsVitality cap k := by rfl

@[simp, grind =]
theorem vitalityEffect_empty (cap : Assignment Q K) (k : V) :
    vitalityEffect cap k ∅ = 0 := by
  simp [vitalityEffect_def]

/-- Comparing vitality effects of two removal subsets `S` and `T` is equivalent to comparing the
resulting all-pairs vitalities $\mathcal{L}_k(G \setminus S)$ and $\mathcal{L}_k(G \setminus T)$
(`arXiv:2302.01227v1`, line 255). -/
theorem vitalityEffect_le_vitalityEffect_iff [IsOrderedAddMonoid K] (cap : Assignment Q K)
    (k : V) (S T : Set V) :
    vitalityEffect cap k S ≤ vitalityEffect cap k T ↔
      allPairsVitality (deleteVertsCap cap S) k ≤ allPairsVitality (deleteVertsCap cap T) k :=
  sub_le_sub_iff_right (allPairsVitality cap k)

/-- **Unconstrained VIMAX optimal value** (`arXiv:2302.01227v1`, Equation 3):
$$\max_{S \subseteq V} \mathcal{L}_k(G \setminus S).$$ -/
noncomputable def vimaxValue (cap : Assignment Q K) (k : V) : K :=
  univ.sup' ⟨∅, mem_univ ∅⟩ fun S : Finset V ↦
    allPairsVitality (deleteVertsCap cap (S : Set V)) k

theorem vimaxValue_def (cap : Assignment Q K) (k : V) :
    vimaxValue cap k =
      univ.sup' ⟨∅, mem_univ ∅⟩ fun S : Finset V ↦
        allPairsVitality (deleteVertsCap cap (S : Set V)) k := by rfl

/-- Every vertex subset `S : Set V` has all-pairs vitality bounded above by `vimaxValue cap k`. -/
theorem le_vimaxValue (cap : Assignment Q K) (k : V) (S : Set V) :
    allPairsVitality (deleteVertsCap cap S) k ≤ vimaxValue cap k := by
  classical
  let Sfin : Finset V := univ.filter (· ∈ S)
  have hSetEq : (Sfin : Set V) = S := by ext x; simp [Sfin]
  rw [← hSetEq, vimaxValue_def]
  exact le_sup' (fun T : Finset V ↦ allPairsVitality (deleteVertsCap cap (T : Set V)) k)
    (mem_univ Sfin)

/-- Finite family of admissible cardinality-constrained vertex removal sets
`{S : Finset V | k ∉ S ∧ S.card ≤ m}` (`arXiv:2302.01227v1`, Section 3.2.2). -/
noncomputable def vimaxAdmissibleSets (k : V) (m : ℕ) : Finset (Finset V) := by
  classical
  exact univ.filter fun S : Finset V ↦ k ∉ S ∧ S.card ≤ m

@[simp, grind =]
theorem mem_vimaxAdmissibleSets {k : V} {m : ℕ} {S : Finset V} :
    S ∈ vimaxAdmissibleSets k m ↔ k ∉ S ∧ S.card ≤ m := by
  unfold vimaxAdmissibleSets
  simp

theorem empty_mem_vimaxAdmissibleSets (k : V) (m : ℕ) :
    (∅ : Finset V) ∈ vimaxAdmissibleSets k m :=
  mem_vimaxAdmissibleSets.mpr ⟨notMem_empty k, Nat.zero_le m⟩

/-- **Cardinality-constrained VIMAX optimal value** (`arXiv:2302.01227v1`, Section 3.2.2):
maximizing $\mathcal{L}_k(G \setminus S)$ over subsets $S \subseteq V \setminus \{k\}$ of size at
most `m`. -/
noncomputable def vimaxCardValue (cap : Assignment Q K) (k : V) (m : ℕ) : K :=
  (vimaxAdmissibleSets k m).sup' ⟨∅, empty_mem_vimaxAdmissibleSets k m⟩ fun S ↦
    allPairsVitality (deleteVertsCap cap (S : Set V)) k

/-- Every subset `S : Finset V` with `k ∉ S` and `S.card ≤ m` has vitality at most
`vimaxCardValue cap k m`. -/
theorem le_vimaxCardValue (cap : Assignment Q K) {k : V} {m : ℕ} {S : Finset V}
    (hk : k ∉ S) (hm : S.card ≤ m) :
    allPairsVitality (deleteVertsCap cap (S : Set V)) k ≤ vimaxCardValue cap k m :=
  le_sup' (fun T : Finset V ↦ allPairsVitality (deleteVertsCap cap (T : Set V)) k)
    (mem_vimaxAdmissibleSets.mpr ⟨hk, hm⟩)

/-- Attainment of `vimaxCardValue cap k m` by a feasible subset `S ⊆ V \ {k}` with `S.card ≤ m`. -/
theorem exists_eq_vimaxCardValue (cap : Assignment Q K) (k : V) (m : ℕ) :
    ∃ S : Finset V, k ∉ S ∧ S.card ≤ m ∧
      allPairsVitality (deleteVertsCap cap (S : Set V)) k = vimaxCardValue cap k m := by
  obtain ⟨S, hS, hEq⟩ := exists_mem_eq_sup' ⟨∅, empty_mem_vimaxAdmissibleSets k m⟩
    (fun T : Finset V ↦ allPairsVitality (deleteVertsCap cap (T : Set V)) k)
  rcases mem_vimaxAdmissibleSets.mp hS with ⟨hk, hm⟩
  exact ⟨S, hk, hm, hEq.symm⟩

/-- At `m = 0`, `vimaxCardValue cap k 0 = allPairsVitality cap k`. -/
@[simp, grind =]
theorem vimaxCardValue_zero (cap : Assignment Q K) (k : V) :
    vimaxCardValue cap k 0 = allPairsVitality cap k := by
  obtain ⟨S, -, hm, hEq⟩ := exists_eq_vimaxCardValue cap k 0
  obtain rfl : S = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hm)
  simpa using hEq.symm

/-- Monotonicity of `vimaxCardValue` in the removal budget `m`. -/
theorem vimaxCardValue_mono (cap : Assignment Q K) (k : V) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    vimaxCardValue cap k m₁ ≤ vimaxCardValue cap k m₂ := by
  obtain ⟨S, hk, hcard, hEq⟩ := exists_eq_vimaxCardValue cap k m₁
  exact hEq ▸ le_vimaxCardValue cap hk (hcard.trans hm)

/-- **Vertex-weighted all-pairs vitality** (`arXiv:2302.01227v1`, Section 6.2, line 674): each
ordered distinct pair `(s, t)` in `V \ {k}` is weighted by `w s * w t`. -/
noncomputable def weightedAllPairsVitality (cap : Assignment Q K) (w : V → ℕ) (k : V) : K := by
  classical
  exact ∑ s ∈ univ.erase k, ∑ t ∈ (univ.erase k).erase s, (w s * w t) • pairVitality cap k s t

theorem weightedAllPairsVitality_eq_sum [DecidableEq V] (cap : Assignment Q K) (w : V → ℕ)
    (k : V) :
    weightedAllPairsVitality cap w k =
      ∑ s ∈ univ.erase k, ∑ t ∈ (univ.erase k).erase s, (w s * w t) • pairVitality cap k s t := by
  unfold weightedAllPairsVitality
  refine sum_congr (by ext x; simp) fun s _ ↦ sum_congr (by ext t; simp) fun _ _ ↦ rfl

/-- Unit vertex weights recover `allPairsVitality`. -/
@[simp, grind =]
theorem weightedAllPairsVitality_ones (cap : Assignment Q K) (k : V) :
    weightedAllPairsVitality cap (fun _ ↦ 1) k = allPairsVitality cap k := by
  classical
  rw [weightedAllPairsVitality_eq_sum, allPairsVitality_eq_sum_pairVitality]
  simp only [mul_one, one_nsmul]

section OrderedVitality

variable [IsOrderedAddMonoid K]

/-- `flowCapacity cap k` is always nonnegative. -/
theorem flowCapacity_nonneg (cap : Assignment Q K) (k : V) :
    0 ≤ flowCapacity cap k := by
  classical
  rw [flowCapacity_eq_sum]
  exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ maxFlowVal_nonneg _ _ _

/-- **Flow-Capacity Deletion Monotonicity** (`arXiv:2302.01227v1`, Section 3.1, line 259): removing
any subset `S` of vertices never increases the flow capacity $Z_k$, i.e.
$Z_k(G \setminus S) \le Z_k(G)$. -/
theorem flowCapacity_deleteVertsCap_le {cap : Assignment Q K} (hcap : 0 ≤ cap) (k : V)
    (S : Set V) :
    flowCapacity (deleteVertsCap cap S) k ≤ flowCapacity cap k := by
  classical
  rw [flowCapacity_eq_sum, flowCapacity_eq_sum]
  refine sum_le_sum fun s _ ↦ sum_le_sum fun t _ ↦ ?_
  exact maxFlowVal_mono (deleteVertsCap_nonneg hcap S) (deleteVertsCap_le hcap S) s t

/-- Pairwise vitality $\mathcal{L}_k^{s,t}(G)$ is nonnegative whenever `0 ≤ cap`. -/
theorem pairVitality_nonneg {cap : Assignment Q K} (hcap : 0 ≤ cap) (k s t : V) :
    0 ≤ pairVitality cap k s t := by
  rw [pairVitality_def, sub_nonneg]
  exact maxFlowVal_mono (deleteVertsCap_nonneg hcap {k}) (deleteVertsCap_le hcap {k}) s t

/-- All-pairs vitality $\mathcal{L}_k(G)$ is nonnegative whenever `0 ≤ cap`. -/
theorem allPairsVitality_nonneg {cap : Assignment Q K} (hcap : 0 ≤ cap) (k : V) :
    0 ≤ allPairsVitality cap k := by
  rw [allPairsVitality_def, sub_nonneg]
  exact flowCapacity_deleteVertsCap_le hcap k {k}

theorem pairVitality_deleteVertsCap_of_mem_left {cap : Assignment Q K} (hcap : 0 ≤ cap)
    (k : V) {S : Set V} {s : V} (hs : s ∈ S) (t : V) :
    pairVitality (deleteVertsCap cap S) k s t = 0 := by
  rw [pairVitality_def, deleteVertsCap_deleteVertsCap,
    maxFlowVal_deleteVertsCap_of_mem_left hcap hs,
    maxFlowVal_deleteVertsCap_of_mem_left hcap (Set.mem_union_left _ hs), sub_self]

theorem pairVitality_deleteVertsCap_of_mem_right {cap : Assignment Q K} (hcap : 0 ≤ cap)
    (k : V) {S : Set V} (s : V) {t : V} (ht : t ∈ S) :
    pairVitality (deleteVertsCap cap S) k s t = 0 := by
  rw [pairVitality_def, deleteVertsCap_deleteVertsCap,
    maxFlowVal_deleteVertsCap_of_mem_right hcap s ht,
    maxFlowVal_deleteVertsCap_of_mem_right hcap s (Set.mem_union_left _ ht), sub_self]

/-- Decomposition of $\mathcal{L}_k(G \setminus S)$ over surviving non-key vertices
`V \ (S ∪ {k})` (`arXiv:2302.01227v1`, Appendix A, line 757). -/
theorem allPairsVitality_deleteVertsCap_eq_sum_surviving [DecidableEq V] {cap : Assignment Q K}
    (hcap : 0 ≤ cap) (k : V) (S : Finset V) :
    allPairsVitality (deleteVertsCap cap (S : Set V)) k =
      ∑ s ∈ univ \ insert k S, ∑ t ∈ (univ \ insert k S).erase s,
        pairVitality (deleteVertsCap cap (S : Set V)) k s t := by
  rw [allPairsVitality_eq_sum_erase]
  have hSub : univ \ insert k S ⊆ univ.erase k := fun x hx ↦ by
    simp only [mem_sdiff, mem_univ, true_and, mem_insert, not_or] at hx
    exact mem_erase.mpr ⟨hx.1, mem_univ x⟩
  rw [← sum_subset hSub]
  · refine sum_congr rfl fun s hs ↦ ?_
    have hsNotS : s ∉ S := by
      simp only [mem_sdiff, mem_univ, true_and, mem_insert, not_or] at hs
      exact hs.2
    have hSubT : (univ \ insert k S).erase s ⊆ univ.erase k :=
      (erase_subset s _).trans hSub
    rw [← sum_subset hSubT]
    intro t htK htNot
    by_cases hts : t = s
    · subst hts
      exact pairVitality_self _ _ _
    · have htInS : t ∈ S := by
        by_contra htS
        apply htNot
        exact mem_erase.mpr ⟨hts, mem_sdiff.mpr ⟨mem_univ t, by simp [mem_erase.mp htK, htS]⟩⟩
      exact pairVitality_deleteVertsCap_of_mem_right hcap k s htInS
  · intro s hsK hsNot
    have hsInS : s ∈ S := by
      by_contra hsS
      exact hsNot (mem_sdiff.mpr ⟨mem_univ s, by simp [mem_erase.mp hsK, hsS]⟩)
    exact sum_eq_zero fun t _ ↦ pairVitality_deleteVertsCap_of_mem_left hcap k hsInS t

/-- Attainment of `vimaxValue cap k` by a subset `S : Finset V` avoiding `k`. -/
theorem exists_notMem_eq_vimaxValue {cap : Assignment Q K} (hcap : 0 ≤ cap) (k : V) :
    ∃ S : Finset V, k ∉ S ∧
      allPairsVitality (deleteVertsCap cap (S : Set V)) k = vimaxValue cap k := by
  classical
  rw [vimaxValue_def]
  obtain ⟨S, -, hS⟩ := exists_mem_eq_sup' ⟨∅, mem_univ ∅⟩
    (fun T : Finset V ↦ allPairsVitality (deleteVertsCap cap (T : Set V)) k)
  by_cases hk : k ∈ S
  · have h0 : allPairsVitality (deleteVertsCap cap (S : Set V)) k = 0 :=
      allPairsVitality_deleteVertsCap_of_mem cap hk
    have hEmptyNonneg : 0 ≤ allPairsVitality (deleteVertsCap cap ((∅ : Finset V) : Set V)) k := by
      simpa using allPairsVitality_nonneg hcap k
    have hEmptyLe : allPairsVitality (deleteVertsCap cap ((∅ : Finset V) : Set V)) k ≤
        allPairsVitality (deleteVertsCap cap (S : Set V)) k := by
      rw [← hS]
      exact le_sup' (fun T : Finset V ↦ allPairsVitality (deleteVertsCap cap (T : Set V)) k)
        (mem_univ ∅)
    refine ⟨∅, notMem_empty k, ?_⟩
    rw [hS]
    exact le_antisymm hEmptyLe (h0.symm ▸ hEmptyNonneg)
  · exact ⟨S, hk, hS.symm⟩

/-- When `Fintype.card V - 1 ≤ m`, the cardinality-constrained VIMAX value coincides with the
unconstrained VIMAX value `vimaxValue cap k`. -/
theorem vimaxCardValue_eq_vimaxValue {cap : Assignment Q K} (hcap : 0 ≤ cap) (k : V) {m : ℕ}
    (hm : Fintype.card V - 1 ≤ m) :
    vimaxCardValue cap k m = vimaxValue cap k := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨S, -, -, hEq⟩ := exists_eq_vimaxCardValue cap k m
    exact hEq ▸ le_vimaxValue cap k (S : Set V)
  · obtain ⟨S, hk, hEq⟩ := exists_notMem_eq_vimaxValue hcap k
    have hSub : S ⊆ univ.erase k := fun x hx ↦
      mem_erase.mpr ⟨fun h ↦ hk (h ▸ hx), mem_univ x⟩
    have hCard : S.card ≤ m :=
      (card_le_card hSub).trans (by rw [card_erase_of_mem (mem_univ k), card_univ]; exact hm)
    exact hEq ▸ le_vimaxCardValue cap hk hCard

end OrderedVitality

end Vitality

end Papers.arxiv_2302_01227

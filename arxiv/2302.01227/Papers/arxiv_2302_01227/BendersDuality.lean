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

public import Papers.arxiv_2302_01227.Formulations

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Appendix C Benders Dual Subproblem Strong Duality and Master Cut Optimality

Formalizes strong duality of the Benders dual linear subproblem, ray-cut non-occurrence, and
exact VIMAX optimality recovery for the Benders decomposition of VIMAX (`arXiv:2302.01227v1`,
Appendix C, `Networks.tex`, lines 818–880) under standard Lean axioms, building on
`BendersMasterFeasible`, `BendersPrimalSubFeasible`, `BendersDualSubFeasible`,
`bendersWeakDuality`, and `bendersOptimalityCut_valid` from
`Papers.arxiv_2302_01227.Formulations`.

## Main declarations

- **Dual subproblem strong duality**:
  - `exists_optimal_bendersDualSub_eq`: for any `0 ≤ cap`, `k`, and `S : Finset V`, constructs a
    feasible dual subproblem solution `dsol : BendersDualSubFeasible cap k` attaining
    `bendersDualObj cap k wS dsol = allPairsVitality (deleteVertsCap cap (S : Set V)) k`
    using minimum `s`–`t` cuts on $G \setminus S$ and maximum `s`–`t` flows on
    $G \setminus (S \cup \{k\})$.
  - `exists_optimal_bendersDualSub_eq_of_master`: master-variable form for any
    `BendersMasterFeasible` vector `(z, w)`.
  - `exists_bendersPrimalDual_eq`: simultaneous primal and dual subproblem attainment with zero
    duality gap.
  - `forall_le_bendersDualObj_iff`, `bendersDualObj_eq_allPairsVitality_witness`: exact
    characterization and minimizing witness for the Benders optimality cut family in terms of
    `allPairsVitality (deleteVertsCap cap (S : Set V)) k`.
- **Ray-cut non-occurrence**:
  - `zero_le_bendersDualObj_of_master`: for every binary master solution `(z, w)` and dual
    feasible `dsol`, `0 ≤ bendersDualObj cap k w dsol`, so no unboundedness ray occurs.
- **Master + optimality cuts and VIMAX recovery**:
  - `BendersMasterCutFeasible`, `bendersMasterCutFeasible_def`: master feasibility coupled with
    all Benders optimality cuts.
  - `bendersMasterCutFeasible_iff_le_allPairsVitality`: exact characterization via the removal
    set $S = \{i \in V \mid z_i = 0\}$.
  - `bendersMasterCut_le_vimaxCardValue`, `exists_bendersMasterCut_eq_vimaxCardValue`,
    `bendersMasterCut_optimal_eq_vimaxCardValue`, `bendersMaster_termination_eq_vimaxCardValue`:
    exact upper bound, attainment, and optimality/termination recovery of `vimaxCardValue`.

## Source correspondence

- `Networks.tex` (`arXiv:2302.01227v1`, Appendix C):
  - Lines 822 & 870–876 (dual boundedness / ray-cut non-occurrence):
    `zero_le_bendersDualObj_of_master`.
  -  (lines 849–866, subproblem strong duality):
    `exists_optimal_bendersDualSub_eq`, `exists_bendersPrimalDual_eq`,
    `forall_le_bendersDualObj_iff`, `bendersDualObj_eq_allPairsVitality_witness`.
  -  & lines 868–878 (master + optimality cuts & termination):
    `BendersMasterCutFeasible`, `bendersMasterCut_le_vimaxCardValue`,
    `exists_bendersMasterCut_eq_vimaxCardValue`, `bendersMasterCut_optimal_eq_vimaxCardValue`,
    `bendersMaster_termination_eq_vimaxCardValue`.

## Formalization Notes

None in the mathematical dual strong duality and cut optimality arguments of Appendix C (note
that in the prose at lines 874–878, cutting occurs when the subproblem upper bound is strictly
less than the incumbent `eta`, and termination occurs when no violated cut remains).
-/

public section

namespace Papers.arxiv_2302_01227

open TauCeti Finset

universe u v w

/-! ### Private Helpers for Flow Conservation and Master Binary Extraction -/

section Helpers

variable {V : Type u} {Q : V → V → Type v} {K : Type w}
variable [Fintype V] [DecidableEq V] [∀ a b, Fintype (Q a b)] [CommRing K] [LinearOrder K]

/-- Outflow-minus-inflow balance for any `TauCeti.Flow` between distinct terminals `s ≠ t`. -/
private lemma flow_out_sub_in_eq {cap : Assignment Q K} {s t : V} (hst : s ≠ t)
    (f : Flow cap s t) (i : V) :
    (∑ j : V, ∑ e : Q i j, f.toFun e) - (∑ j : V, ∑ e : Q j i, f.toFun e) =
      if i = s then f.val else if i = t then -f.val else 0 := by
  by_cases his : i = s
  · subst his
    simp only [↓reduceIte]
    have h := f.excessAt_source
    rw [excessAt_def] at h
    calc
      (∑ j : V, ∑ e : Q i j, f.toFun e) - (∑ j : V, ∑ e : Q j i, f.toFun e)
          = -((∑ j : V, ∑ e : Q j i, f.toFun e) - (∑ j : V, ∑ e : Q i j, f.toFun e)) := by ring
      _ = -(-f.val) := by rw [h]
      _ = f.val := neg_neg _
  · by_cases hit : i = t
    · subst hit
      simp only [his, ↓reduceIte]
      have h := f.val_def
      rw [excessAt_def] at h
      calc
        (∑ j : V, ∑ e : Q i j, f.toFun e) - (∑ j : V, ∑ e : Q j i, f.toFun e)
            = -((∑ j : V, ∑ e : Q j i, f.toFun e) - (∑ j : V, ∑ e : Q i j, f.toFun e)) := by ring
        _ = -f.val := by rw [← h]
    · simp only [his, hit, ↓reduceIte]
      have h := f.conserve i his hit
      rw [excessAt_def] at h
      calc
        (∑ j : V, ∑ e : Q i j, f.toFun e) - (∑ j : V, ∑ e : Q j i, f.toFun e)
            = -((∑ j : V, ∑ e : Q j i, f.toFun e) - (∑ j : V, ∑ e : Q i j, f.toFun e)) := by ring
        _ = -0 := by rw [h]
        _ = 0 := neg_zero

omit [∀ a b, Fintype (Q a b)] in
/-- Extract the removal set `S = {i ∈ V | z i = 0}` properties from a `BendersMasterFeasible`
solution. -/
private lemma bendersMaster_removalSet_spec [IsStrictOrderedRing K]
    {k : V} {m : ℕ} {z : V → K} {w : ∀ a b, Q a b → K} {eta : K}
    (hMaster : BendersMasterFeasible k m z w eta) :
    let S : Finset V := univ.filter fun i ↦ z i = 0
    k ∉ S ∧ S.card ≤ m ∧
      w = fun a b (_ : Q a b) ↦ if a ∉ S ∧ b ∉ S then (1 : K) else 0 := by
  intro S
  have hk : k ∉ S := by
    intro hkS
    have hzk0 : z k = 0 := (mem_filter.mp hkS).2
    exact zero_ne_one (hzk0.symm.trans hMaster.z_key)
  have hm : S.card ≤ m := by
    let Skeep : Finset V := univ.filter fun i ↦ z i = 1
    have hDisj : Disjoint S Skeep :=
      disjoint_filter.mpr fun i _ h0 h1 ↦ zero_ne_one (h0.symm.trans h1)
    have hUnion : S ∪ Skeep = univ := by
      ext i
      simp [S, Skeep, hMaster.z_binary i]
    have hPart : S.card + Skeep.card = Fintype.card V := by
      rw [← card_union_of_disjoint hDisj, hUnion, card_univ]
    have hSum : ∑ i : V, z i = (Skeep.card : K) := by
      have hEq : ∑ i : V, z i = ∑ i : V, if i ∈ Skeep then (1 : K) else 0 := by
        refine sum_congr rfl fun i _ ↦ ?_
        rcases hMaster.z_binary i with h0 | h1
        · simp [Skeep, h0]
        · simp [Skeep, h1]
      rw [hEq, sum_boole]
      simp
    have hBound : (Fintype.card V : K) - (m : K) ≤ (Skeep.card : K) := hSum ▸ hMaster.card_bound
    have hCardK : ((S.card : ℕ) : K) ≤ (m : K) := by
      have hPartK : (S.card : K) + (Skeep.card : K) = (Fintype.card V : K) := by
        exact_mod_cast hPart
      linarith
    exact (Nat.cast_le (α := K)).mp hCardK
  have hwEq : w = fun a b (_ : Q a b) ↦ if a ∉ S ∧ b ∉ S then (1 : K) else 0 := by
    funext a b e
    have hw0 := hMaster.w_nonneg a b e
    have hwl := hMaster.w_le_left a b e
    have hwr := hMaster.w_le_right a b e
    have hwg := hMaster.w_ge_sub a b e
    rcases hMaster.z_binary a with ha | ha <;> rcases hMaster.z_binary b with hb | hb
    · have hEq : w a b e = 0 := le_antisymm (ha ▸ hwl) hw0
      simp [S, ha, hEq]
    · have hEq : w a b e = 0 := le_antisymm (ha ▸ hwl) hw0
      simp [S, ha, hEq]
    · have hEq : w a b e = 0 := le_antisymm (hb ▸ hwr) hw0
      simp [S, hb, hEq]
    · have h1 : w a b e ≤ 1 := ha ▸ hwl
      have h2 : 1 ≤ w a b e := by
        rw [ha, hb] at hwg
        linarith
      simp [S, ha, hb, le_antisymm h1 h2]
  exact ⟨hk, hm, hwEq⟩

end Helpers

/-! ### 1. Benders Dual Subproblem Strong Duality and Ray-Cut Non-Occurrence -/

section DualStrongDuality

variable {V : Type u} {Q : V → V → Type v} {K : Type w}
variable [Fintype V] [DecidableEq V] [∀ a b, Fintype (Q a b)]
variable [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Benders Dual Subproblem Strong Duality** (`arXiv:2302.01227v1`, Appendix C,
, lines 849–866): for any nonnegative capacity assignment `cap`, key
vertex `k`, and removal set `S : Finset V`, there exists a feasible dual subproblem solution
`dsol : BendersDualSubFeasible cap k` attaining
`allPairsVitality (deleteVertsCap cap (S : Set V)) k` at edge retention
$w_{i,j} = \mathbf{1}_{i \notin S \wedge j \notin S}$. -/
theorem exists_optimal_bendersDualSub_eq {cap : Assignment Q K} (hcap : 0 ≤ cap) (k : V)
    (S : Finset V) :
    ∃ dsol : BendersDualSubFeasible cap k,
      bendersDualObj cap k
        (fun a b (_ : Q a b) ↦ if a ∉ S ∧ b ∉ S then (1 : K) else 0) dsol =
      allPairsVitality (deleteVertsCap cap (S : Set V)) k := by
  let capS : Assignment Q K := deleteVertsCap cap (S : Set V)
  have hcapS : 0 ≤ capS := deleteVertsCap_nonneg hcap (S : Set V)
  let capSK : Assignment Q K := deleteVertsCap capS {k}
  have hcapSK : 0 ≤ capSK := deleteVertsCap_nonneg hcapS {k}
  let cutChoice : V → V → Finset V := fun s t ↦
    if h : s ≠ t then (exists_cut_arrowSum_eq_maxFlowVal h hcapS).choose else ∅
  have hcutS : ∀ {s t : V}, s ≠ t → s ∈ cutChoice s t := fun hst ↦ by
    dsimp only [cutChoice]
    split_ifs
    exact (exists_cut_arrowSum_eq_maxFlowVal hst hcapS).choose_spec.1
  have hcutT : ∀ {s t : V}, s ≠ t → t ∉ cutChoice s t := fun hst ↦ by
    dsimp only [cutChoice]
    split_ifs
    exact (exists_cut_arrowSum_eq_maxFlowVal hst hcapS).choose_spec.2.1
  have hcutEq : ∀ {s t : V}, s ≠ t →
      maxFlowVal capS s t = arrowSum capS (cutChoice s t) (cutChoice s t)ᶜ := fun hst ↦ by
    dsimp only [cutChoice]
    split_ifs
    exact (exists_cut_arrowSum_eq_maxFlowVal hst hcapS).choose_spec.2.2
  let gChoice : ∀ s t : V, Flow capSK s t := fun s t ↦
    (exists_isMaximum_val_eq_maxFlowVal hcapSK s t).choose
  have hgVal : ∀ s t : V, (gChoice s t).val = maxFlowVal capSK s t := fun s t ↦
    (exists_isMaximum_val_eq_maxFlowVal hcapSK s t).choose_spec.2
  have hgKLeft : ∀ s t b (e : Q k b), (gChoice s t).toFun e = 0 := fun s t b e ↦ by
    have h0 : capSK e = 0 := deleteVertsCap_apply_of_mem_left capS (Set.mem_singleton k) e
    exact le_antisymm (h0 ▸ (gChoice s t).le_upper e) ((gChoice s t).nonneg e)
  have hgKRight : ∀ s t a (e : Q a k), (gChoice s t).toFun e = 0 := fun s t a e ↦ by
    have h0 : capSK e = 0 := deleteVertsCap_apply_of_mem_right capS (Set.mem_singleton k) e
    exact le_antisymm (h0 ▸ (gChoice s t).le_upper e) ((gChoice s t).nonneg e)
  have hgSLeft : ∀ s t {a b} (_ : a ∈ S) (e : Q a b), (gChoice s t).toFun e = 0 :=
    fun s t {a b} ha e ↦ by
      have hS0 : capS e = 0 := deleteVertsCap_apply_of_mem_left cap ha e
      have hSK0 : capSK e ≤ 0 := hS0 ▸ deleteVertsCap_le hcapS {k} a b e
      exact le_antisymm ((gChoice s t).le_upper e |>.trans hSK0) ((gChoice s t).nonneg e)
  have hgSRight : ∀ s t {a b} (_ : b ∈ S) (e : Q a b), (gChoice s t).toFun e = 0 :=
    fun s t {a b} hb e ↦ by
      have hS0 : capS e = 0 := deleteVertsCap_apply_of_mem_right cap hb e
      have hSK0 : capSK e ≤ 0 := hS0 ▸ deleteVertsCap_le hcapS {k} a b e
      exact le_antisymm ((gChoice s t).le_upper e |>.trans hSK0) ((gChoice s t).nonneg e)
  let dsol : BendersDualSubFeasible cap k :=
    { xPot := fun i s t ↦ if i ∈ cutChoice s t then 0 else 1
      xEdge := fun a b _ s t ↦ if a ∈ cutChoice s t ∧ b ∉ cutChoice s t then 1 else 0
      ySt := fun s t ↦ -(gChoice s t).val
      yEdge := fun a b e s t ↦ -(gChoice s t).toFun e
      x_dual_edge := fun a b _ s _ t _ ↦ by
        by_cases ha : a ∈ cutChoice s t <;> by_cases hb : b ∈ cutChoice s t <;> simp [ha, hb]
      x_dual_st := fun s _ t ht ↦ by
        have hst : s ≠ t := (mem_erase.mp ht).1.symm
        simp [hcutS hst, hcutT hst]
      y_conserve := fun s _ t ht i _ ↦ by
        have hst : s ≠ t := (mem_erase.mp ht).1.symm
        have hOut :
            (∑ j ∈ univ.erase k, ∑ e : Q i j, -(gChoice s t).toFun e) =
              -(∑ j : V, ∑ e : Q i j, (gChoice s t).toFun e) := by
          simp only [sum_neg_distrib]
          congr 1
          rw [← sum_erase_add (s := univ) (a := k) (h := mem_univ k)]
          simp [hgKRight]
        have hIn :
            (∑ r ∈ univ.erase k, ∑ e : Q r i, -(gChoice s t).toFun e) =
              -(∑ r : V, ∑ e : Q r i, (gChoice s t).toFun e) := by
          simp only [sum_neg_distrib]
          congr 1
          rw [← sum_erase_add (s := univ) (a := k) (h := mem_univ k)]
          simp [hgKLeft]
        have hFlow := flow_out_sub_in_eq hst (gChoice s t) i
        rw [hOut, hIn]
        have hNeg :
            -(∑ j : V, ∑ e : Q i j, (gChoice s t).toFun e) -
                -(∑ r : V, ∑ e : Q r i, (gChoice s t).toFun e) =
              -((∑ j : V, ∑ e : Q i j, (gChoice s t).toFun e) -
                (∑ r : V, ∑ e : Q r i, (gChoice s t).toFun e)) := by ring
        rw [hNeg, hFlow]
        split_ifs <;> ring
      y_ge_neg_cap := fun a _ b _ e s _ t _ ↦ by
        have hle : (gChoice s t).toFun e ≤ cap e :=
          ((gChoice s t).le_upper e).trans
            ((deleteVertsCap_le hcapS {k} a b e).trans (deleteVertsCap_le hcap (S : Set V) a b e))
        linarith
      xEdge_nonneg := fun a b _ s _ t _ ↦ by split_ifs <;> simp
      ySt_nonpos := fun s _ t _ ↦ neg_nonpos.mpr (gChoice s t).val_nonneg
      yEdge_nonpos := fun a _ b _ e s _ t _ ↦ neg_nonpos.mpr ((gChoice s t).nonneg e) }
  refine ⟨dsol, ?_⟩
  rw [bendersDualObj_def, allPairsVitality_eq_sum_pairVitality]
  have hxSum :
      (∑ s ∈ univ.erase k, ∑ t ∈ (univ.erase k).erase s,
          ∑ a : V, ∑ b : V, ∑ e : Q a b,
            cap e * (if a ∉ S ∧ b ∉ S then (1 : K) else 0) * dsol.xEdge a b e s t) =
        ∑ s ∈ univ.erase k, ∑ t ∈ (univ.erase k).erase s, maxFlowVal capS s t := by
    refine sum_congr rfl fun s _ ↦ sum_congr rfl fun t ht ↦ ?_
    have hst : s ≠ t := (mem_erase.mp ht).1.symm
    rw [hcutEq hst, arrowSum_eq_sum_ite]
    refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ sum_congr rfl fun e _ ↦ ?_
    dsimp only [dsol]
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
    · simp [capS, ha, deleteVertsCap_apply_of_mem_left]
    · simp [capS, ha, deleteVertsCap_apply_of_mem_left]
    · simp [capS, hb, deleteVertsCap_apply_of_mem_right]
    · dsimp only [capS]
      rw [deleteVertsCap_apply_of_notMem cap ha hb e]
      by_cases haC : a ∈ cutChoice s t <;> by_cases hbC : b ∈ cutChoice s t <;>
        simp [ha, hb, haC, hbC]
  have hyStSum :
      (∑ s ∈ univ.erase k, ∑ t ∈ (univ.erase k).erase s, dsol.ySt s t) =
        ∑ s ∈ univ.erase k, ∑ t ∈ (univ.erase k).erase s, -maxFlowVal capSK s t := by
    refine sum_congr rfl fun s _ ↦ sum_congr rfl fun t _ ↦ ?_
    dsimp only [dsol]
    rw [hgVal s t]
  have hyEdgeZero :
      (∑ s ∈ univ.erase k, ∑ t ∈ (univ.erase k).erase s,
          ∑ a ∈ univ.erase k, ∑ b ∈ univ.erase k, ∑ e : Q a b,
            (1 - if a ∉ S ∧ b ∉ S then (1 : K) else 0) * dsol.yEdge a b e s t) = 0 := by
    refine sum_eq_zero fun s _ ↦ sum_eq_zero fun t _ ↦
      sum_eq_zero fun a _ ↦ sum_eq_zero fun b _ ↦ sum_eq_zero fun e _ ↦ ?_
    dsimp only [dsol]
    by_cases ha : a ∈ S
    · simp [hgSLeft s t ha e]
    · by_cases hb : b ∈ S
      · simp [hgSRight s t hb e]
      · simp [ha, hb]
  rw [hxSum, hyStSum, hyEdgeZero, sub_zero, ← sum_add_distrib]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [pairVitality_def, sub_eq_add_neg]

/-- Master-variable form of `exists_optimal_bendersDualSub_eq`: for any binary Benders master
solution `(z, w)` with removal set $S = \{i \in V \mid z_i = 0\}$, there exists a dual
subproblem solution attaining $\mathcal{L}_k(G \setminus S)$. -/
theorem exists_optimal_bendersDualSub_eq_of_master {cap : Assignment Q K} (hcap : 0 ≤ cap) {k : V}
    {m : ℕ} {z : V → K} {w : ∀ a b, Q a b → K} {eta : K}
    (hMaster : BendersMasterFeasible k m z w eta) :
    ∃ dsol : BendersDualSubFeasible cap k,
      bendersDualObj cap k w dsol =
        allPairsVitality (deleteVertsCap cap ((univ.filter fun i ↦ z i = 0 : Finset V) : Set V))
          k := by
  obtain ⟨-, -, hwEq⟩ := bendersMaster_removalSet_spec hMaster
  rw [hwEq]
  exact exists_optimal_bendersDualSub_eq hcap k (univ.filter fun i ↦ z i = 0)

/-- **Simultaneous Primal–Dual Subproblem Strong Duality** (`arXiv:2302.01227v1`, Appendix C):
for any `0 ≤ cap`, `k`, and removal set `S : Finset V`, there exist primal and dual subproblem
feasible solutions with zero duality gap, both attaining
`allPairsVitality (deleteVertsCap cap (S : Set V)) k`. -/
theorem exists_bendersPrimalDual_eq {cap : Assignment Q K} (hcap : 0 ≤ cap) (k : V)
    (S : Finset V) :
    let wS : ∀ a b, Q a b → K := fun a b _ ↦ if a ∉ S ∧ b ∉ S then (1 : K) else 0
    ∃ (psol : BendersPrimalSubFeasible cap k wS) (dsol : BendersDualSubFeasible cap k),
      bendersPrimalSubObj cap k psol = bendersDualObj cap k wS dsol ∧
      bendersDualObj cap k wS dsol = allPairsVitality (deleteVertsCap cap (S : Set V)) k := by
  obtain ⟨psol, hpEq⟩ := exists_bendersPrimalSubFeasible_of_set hcap k S
  obtain ⟨dsol, hdEq⟩ := exists_optimal_bendersDualSub_eq hcap k S
  exact ⟨psol, dsol, hpEq.trans hdEq.symm, hdEq⟩

/-- Tight characterization of the Benders optimality cut family: `c` is a lower bound on
`bendersDualObj cap k wS dsol` over all `dsol : BendersDualSubFeasible cap k` iff
`c ≤ allPairsVitality (deleteVertsCap cap (S : Set V)) k`. -/
theorem forall_le_bendersDualObj_iff {cap : Assignment Q K} (hcap : 0 ≤ cap) (k : V)
    (S : Finset V) (c : K) :
    (∀ dsol : BendersDualSubFeasible cap k,
        c ≤ bendersDualObj cap k
          (fun a b (_ : Q a b) ↦ if a ∉ S ∧ b ∉ S then (1 : K) else 0) dsol) ↔
      c ≤ allPairsVitality (deleteVertsCap cap (S : Set V)) k := by
  constructor
  · intro hAll
    obtain ⟨dsol, hdEq⟩ := exists_optimal_bendersDualSub_eq hcap k S
    exact hdEq ▸ hAll dsol
  · intro hLe dsol
    exact hLe.trans (bendersOptimalityCut_valid hcap k S dsol)

/-- Tight weak+strong duality witness (`arXiv:2302.01227v1`, Appendix C): for any `0 ≤ cap`,
`k`, and `S : Finset V`, there exists a dual subproblem solution attaining
`allPairsVitality (deleteVertsCap cap (S : Set V)) k` that minimizes `bendersDualObj` over all
feasible dual subproblem solutions. -/
theorem bendersDualObj_eq_allPairsVitality_witness {cap : Assignment Q K} (hcap : 0 ≤ cap)
    (k : V) (S : Finset V) :
    ∃ dsol : BendersDualSubFeasible cap k,
      bendersDualObj cap k
          (fun a b (_ : Q a b) ↦ if a ∉ S ∧ b ∉ S then (1 : K) else 0) dsol =
        allPairsVitality (deleteVertsCap cap (S : Set V)) k ∧
      ∀ dsol' : BendersDualSubFeasible cap k,
        bendersDualObj cap k
            (fun a b (_ : Q a b) ↦ if a ∉ S ∧ b ∉ S then (1 : K) else 0) dsol ≤
          bendersDualObj cap k
            (fun a b (_ : Q a b) ↦ if a ∉ S ∧ b ∉ S then (1 : K) else 0) dsol' := by
  obtain ⟨dsol, hdEq⟩ := exists_optimal_bendersDualSub_eq hcap k S
  exact ⟨dsol, hdEq, fun dsol' ↦ hdEq.symm ▸ bendersOptimalityCut_valid hcap k S dsol'⟩

/-- **Ray-Cut Non-Occurrence** (`arXiv:2302.01227v1`, Appendix C, lines 822 & 870–876): for any
`0 ≤ cap`, any binary master solution `(z, w)` satisfying `BendersMasterFeasible`, and any dual
feasible solution `dsol`, the Benders dual subproblem objective is nonnegative. Thus no
unboundedness ray cut can occur for any master integer solution. -/
theorem zero_le_bendersDualObj_of_master {cap : Assignment Q K} (hcap : 0 ≤ cap) {k : V}
    {m : ℕ} {z : V → K} {w : ∀ a b, Q a b → K} {eta : K}
    (hMaster : BendersMasterFeasible k m z w eta) (dsol : BendersDualSubFeasible cap k) :
    0 ≤ bendersDualObj cap k w dsol :=
  (allPairsVitality_nonneg (deleteVertsCap_nonneg hcap _) k).trans
    (bendersOptimalityCut_valid_of_master hcap hMaster dsol)

end DualStrongDuality

/-! ### 2. Benders Master Problem with Optimality Cuts and Exact VIMAX Recovery -/

section MasterCutOptimality

variable {V : Type u} {Q : V → V → Type v} {K : Type w}
variable [Fintype V] [DecidableEq V] [∀ a b, Fintype (Q a b)]

/-- Feasible solution `(z, w, eta)` to the Benders integer master problem augmented with all
Benders optimality cuts (`arXiv:2302.01227v1`, Appendix C,  & line 876). -/
def BendersMasterCutFeasible [CommRing K] [LinearOrder K] (cap : Assignment Q K) (k : V)
    (m : ℕ) (z : V → K) (w : ∀ a b, Q a b → K) (eta : K) : Prop :=
  BendersMasterFeasible k m z w eta ∧
    ∀ dsol : BendersDualSubFeasible cap k, eta ≤ bendersDualObj cap k w dsol

theorem bendersMasterCutFeasible_def [CommRing K] [LinearOrder K] (cap : Assignment Q K)
    (k : V) (m : ℕ) (z : V → K) (w : ∀ a b, Q a b → K) (eta : K) :
    BendersMasterCutFeasible cap k m z w eta ↔
      BendersMasterFeasible k m z w eta ∧
        ∀ dsol : BendersDualSubFeasible cap k, eta ≤ bendersDualObj cap k w dsol := by
  rw [BendersMasterCutFeasible]

section OrderedMasterCut

variable [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A tuple `(z, w, eta)` satisfies `BendersMasterCutFeasible` iff it is master-feasible and
`eta ≤ allPairsVitality (deleteVertsCap cap (S : Set V)) k` for $S = \{i \in V \mid z_i = 0\}$. -/
theorem bendersMasterCutFeasible_iff_le_allPairsVitality {cap : Assignment Q K} (hcap : 0 ≤ cap)
    (k : V) (m : ℕ) (z : V → K) (w : ∀ a b, Q a b → K) (eta : K) :
    BendersMasterCutFeasible cap k m z w eta ↔
      BendersMasterFeasible k m z w eta ∧
        eta ≤
          allPairsVitality
            (deleteVertsCap cap ((univ.filter fun i ↦ z i = 0 : Finset V) : Set V)) k := by
  rw [bendersMasterCutFeasible_def]
  constructor
  · rintro ⟨hMaster, hAll⟩
    obtain ⟨dsol, hdEq⟩ := exists_optimal_bendersDualSub_eq_of_master hcap hMaster
    exact ⟨hMaster, hdEq ▸ hAll dsol⟩
  · rintro ⟨hMaster, hLe⟩
    refine ⟨hMaster, fun dsol ↦ hLe.trans (bendersOptimalityCut_valid_of_master hcap hMaster dsol)⟩

/-- **Benders Master + Cuts Upper Bound** (`arXiv:2302.01227v1`, Appendix C, lines 868–878): every
cut-feasible master solution `(z, w, eta)` satisfies `eta ≤ vimaxCardValue cap k m`. -/
theorem bendersMasterCut_le_vimaxCardValue {cap : Assignment Q K} (hcap : 0 ≤ cap) {k : V}
    {m : ℕ} {z : V → K} {w : ∀ a b, Q a b → K} {eta : K}
    (hCut : BendersMasterCutFeasible cap k m z w eta) :
    eta ≤ vimaxCardValue cap k m := by
  obtain ⟨hMaster, hLe⟩ :=
    (bendersMasterCutFeasible_iff_le_allPairsVitality hcap k m z w eta).mp hCut
  obtain ⟨hk, hm, -⟩ := bendersMaster_removalSet_spec hMaster
  exact hLe.trans (le_vimaxCardValue cap hk hm)

/-- **Benders Master + Cuts Attainment** (`arXiv:2302.01227v1`, Appendix C, lines 868–878): for
any `0 ≤ cap`, key vertex `k`, and removal budget `m`, there exist binary master retention
vectors `(z, w)` achieving `BendersMasterCutFeasible cap k m z w (vimaxCardValue cap k m)`. -/
theorem exists_bendersMasterCut_eq_vimaxCardValue {cap : Assignment Q K} (hcap : 0 ≤ cap) (k : V)
    (m : ℕ) :
    ∃ z w, BendersMasterCutFeasible cap k m z w (vimaxCardValue cap k m) := by
  obtain ⟨S, hk, hm, hOpt⟩ := exists_eq_vimaxCardValue cap k m
  let z0 : V → K := fun i ↦ if i ∈ S then 0 else 1
  let w0 : ∀ a b, Q a b → K := fun a b _ ↦ if a ∉ S ∧ b ∉ S then 1 else 0
  have heta0 : 0 ≤ vimaxCardValue cap k m := by
    rw [← hOpt]
    exact allPairsVitality_nonneg (deleteVertsCap_nonneg hcap _) k
  refine ⟨z0, w0, (bendersMasterCutFeasible_def cap k m z0 w0 _).mpr ⟨?_, ?_⟩⟩
  · exact bendersMasterFeasible_of_set k hk hm heta0
  · intro dsol
    rw [← hOpt]
    exact bendersOptimalityCut_valid hcap k S dsol

/-- **Benders Master + Cuts Exact VIMAX Recovery** (`arXiv:2302.01227v1`, Appendix C,
lines 868–878): any optimal `BendersMasterCutFeasible` solution `(z, w, eta)` has
`eta = vimaxCardValue cap k m`, and its induced removal set $S = \{i \in V \mid z_i = 0\}$ is
admissible and attains `vimaxCardValue cap k m`. -/
theorem bendersMasterCut_optimal_eq_vimaxCardValue {cap : Assignment Q K} (hcap : 0 ≤ cap)
    {k : V} {m : ℕ} {z : V → K} {w : ∀ a b, Q a b → K} {eta : K}
    (hCut : BendersMasterCutFeasible cap k m z w eta)
    (hMax : ∀ z' w' eta', BendersMasterCutFeasible cap k m z' w' eta' → eta' ≤ eta) :
    let S : Finset V := univ.filter fun i ↦ z i = 0
    eta = vimaxCardValue cap k m ∧
      k ∉ S ∧ S.card ≤ m ∧
      allPairsVitality (deleteVertsCap cap (S : Set V)) k = vimaxCardValue cap k m := by
  intro S
  have hLe : eta ≤ vimaxCardValue cap k m := bendersMasterCut_le_vimaxCardValue hcap hCut
  obtain ⟨z', w', hCut'⟩ := exists_bendersMasterCut_eq_vimaxCardValue hcap k m
  have hGe : vimaxCardValue cap k m ≤ eta := hMax z' w' (vimaxCardValue cap k m) hCut'
  have hetaEq : eta = vimaxCardValue cap k m := le_antisymm hLe hGe
  obtain ⟨hMaster, hEtaLeVit⟩ :=
    (bendersMasterCutFeasible_iff_le_allPairsVitality hcap k m z w eta).mp hCut
  obtain ⟨hk, hm, -⟩ := bendersMaster_removalSet_spec hMaster
  have hVitEq : allPairsVitality (deleteVertsCap cap (S : Set V)) k = vimaxCardValue cap k m :=
    le_antisymm (le_vimaxCardValue cap hk hm) (hetaEq ▸ hEtaLeVit)
  exact ⟨hetaEq, hk, hm, hVitEq⟩

/-- **Single-Cut Termination Recovery** (`arXiv:2302.01227v1`, Appendix C, lines 874–878): if an
incumbent master solution `(z, w, eta)` with `vimaxCardValue cap k m ≤ eta` (as holds when
`eta` maximizes a master relaxation containing all cut-feasible solutions) satisfies the
optimality cut for an optimal dual subproblem solution `dsol` at `(z, w)`, then `eta`, the
dual objective, and $\mathcal{L}_k(G \setminus S)$ all equal `vimaxCardValue cap k m`. -/
theorem bendersMaster_termination_eq_vimaxCardValue {cap : Assignment Q K}
    {k : V} {m : ℕ} {z : V → K} {w : ∀ a b, Q a b → K} {eta : K}
    (hMaster : BendersMasterFeasible k m z w eta)
    (dsol : BendersDualSubFeasible cap k)
    (hdOpt :
      bendersDualObj cap k w dsol =
        allPairsVitality (deleteVertsCap cap ((univ.filter fun i ↦ z i = 0 : Finset V) : Set V))
          k)
    (hCut : eta ≤ bendersDualObj cap k w dsol)
    (hRelax : vimaxCardValue cap k m ≤ eta) :
    let S : Finset V := univ.filter fun i ↦ z i = 0
    eta = vimaxCardValue cap k m ∧
      bendersDualObj cap k w dsol = vimaxCardValue cap k m ∧
      allPairsVitality (deleteVertsCap cap (S : Set V)) k = vimaxCardValue cap k m := by
  intro S
  obtain ⟨hk, hm, -⟩ := bendersMaster_removalSet_spec hMaster
  have hVitLe : allPairsVitality (deleteVertsCap cap (S : Set V)) k ≤ vimaxCardValue cap k m :=
    le_vimaxCardValue cap hk hm
  have hEtaLe : eta ≤ vimaxCardValue cap k m :=
    hCut.trans (hdOpt.symm ▸ hVitLe)
  have hetaEq : eta = vimaxCardValue cap k m := le_antisymm hEtaLe hRelax
  have hVitEq : allPairsVitality (deleteVertsCap cap (S : Set V)) k = vimaxCardValue cap k m :=
    le_antisymm hVitLe (hRelax.trans (hCut.trans hdOpt.le))
  exact ⟨hetaEq, hdOpt.trans hVitEq, hVitEq⟩

end OrderedMasterCut

end MasterCutOptimality

end Papers.arxiv_2302_01227

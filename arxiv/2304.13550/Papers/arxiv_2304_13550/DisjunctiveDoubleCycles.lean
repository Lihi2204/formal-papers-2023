module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pacôme Perrotin, Sylvain Sené, "Turning
   block-sequential automata networks into smaller parallel networks with isomorphic limit
   dynamics", arXiv:2304.13550, https://arxiv.org/abs/2304.13550. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_13550.DisjunctiveDoubleCyclesDefs
public import Papers.arxiv_2304_13550.TangentialCycleReduction
public import Papers.arxiv_2304_13550.TangentialCycleCounterexamples

import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Disjunctive Double Cycles under Block-Sequential Schedules (Section 5, Theorem 5)

This module proves **Theorem 5** (`main.tex:1192-1201`) of Pacôme Perrotin and Sylvain Sené,
*Turning block-sequential automata networks into smaller parallel networks with isomorphic limit
dynamics* (`arXiv:2304.13550`), together with its unconditional boundary extension and boundary
witness.

## Main results

* `theorem_disjunctive_double_cycle`: **Theorem 5** (`main.tex:1192-1201`) — whenever
  `¬(a - A = 1 ∧ b - B = 1)`, the limit dynamics of `D_Δ` is isomorphic to the parallel limit
  dynamics of any realization `D' = DC(s, s', a - A, b - B)` (and `canonicalDC`).
* `theorem_disjunctive_double_cycle_unconditional`: Unconditional version valid for *every*
  block-sequential schedule `Δ` (including `a - A = 1 ∧ b - B = 1`), showing
  `LimitDynamicsIso (scheduleUpdate F Δ.blocks) (canonicalDC s s' (a - A) (b - B))`.
* `dcTwoTwoPosNeg_dc` & `theorem_disjunctive_double_cycle_boundary_witness`: Concrete boundary
  witness `DC(+, -, 2, 2)` under `bareTwoCycleSchedule` (`A = B = 1`, `a - A = b - B = 1`).
-/

public section

namespace Papers.arxiv_2304_13550

universe u w

/-! ### **Theorem 5** (`main.tex:1192-1201`) -/

/-- **Theorem 5 (Non-Degenerate Case, `¬(a - A = 1 ∧ b - B = 1)`)** (`main.tex:1192-1201`):
Let `D = DC(s, s', a, b)` be a disjunctive double cycle and `Δ` a block-sequential update schedule
with `A` (resp. `B`) `<`-edges on cycle `0` (resp. cycle `1`). Whenever `¬(a - A = 1 ∧ b - B = 1)`,
the limit dynamics of `D_Δ` is isomorphic to the parallel limit dynamics of any realization
`D' = DC(s, s', a - A, b - B)` (in particular `canonicalDC s s' (a - A) (b - B)`). -/
theorem theorem_disjunctive_double_cycle {S : Type u} [Finite S] [DecidableEq S]
    {F : AutomataNetwork S Bool} {s s' : Bool} {a b : ℕ}
    (D : DisjunctiveDoubleCycle F s s' a b) (Δ : BlockSequentialSchedule S)
    (hne : ¬ (a - D.tc.cycleLtCount Δ ⟨0, by have := D.numCycles_eq; omega⟩ = 1 ∧
      b - D.tc.cycleLtCount Δ ⟨1, by have := D.numCycles_eq; omega⟩ = 1)) :
    LimitDynamicsIso (scheduleUpdate F Δ.blocks)
      (canonicalDC s s' (a - D.tc.cycleLtCount Δ ⟨0, by have := D.numCycles_eq; omega⟩)
        (b - D.tc.cycleLtCount Δ ⟨1, by have := D.numCycles_eq; omega⟩)) ∧
    ∀ {S' : Type w} [Finite S'] {F' : AutomataNetwork S' Bool},
      DisjunctiveDoubleCycle F' s s'
        (a - D.tc.cycleLtCount Δ ⟨0, by have := D.numCycles_eq; omega⟩)
        (b - D.tc.cycleLtCount Δ ⟨1, by have := D.numCycles_eq; omega⟩) →
      LimitDynamicsIso (scheduleUpdate F Δ.blocks) F' := by
  classical
  have : Fintype S := Fintype.ofFinite S
  have hnum := D.numCycles_eq
  let i0 : Fin D.tc.numCycles := ⟨0, by omega⟩
  let i1 : Fin D.tc.numCycles := ⟨1, by omega⟩
  have htan0 : D.tc.tangentLtCount Δ = 0 := by
    have hle := pathLtCount_le Δ D.tc.tangent
    have ht0 := D.tangentLength_eq
    rw [TangentialCycle.tangentLtCount_eq, TangentialCycle.tangentLength_eq] at *
    omega
  have hbare : ∀ i j : Fin D.tc.numCycles,
      D.tc.branchLtCount Δ i = (D.tc.branches i).length →
      D.tc.branchLtCount Δ j = (D.tc.branches j).length → i = j := by
    intro i j hi hj
    have hi01 : i = i0 ∨ i = i1 := by
      rcases lt_or_eq_of_le (show i.val ≤ 1 by omega) with hlt | heq
      · left; exact Fin.ext (by dsimp [i0]; omega)
      · right; exact Fin.ext heq
    have hj01 : j = i0 ∨ j = i1 := by
      rcases lt_or_eq_of_le (show j.val ≤ 1 by omega) with hlt | heq
      · left; exact Fin.ext (by dsimp [i0]; omega)
      · right; exact Fin.ext heq
    have hcl_sub : ∀ k : Fin D.tc.numCycles,
        D.tc.branchLtCount Δ k = (D.tc.branches k).length →
        D.tc.cycleLength k - D.tc.cycleLtCount Δ k = 1 := by
      intro k hk
      rw [TangentialCycle.cycleLength_eq, TangentialCycle.cycleLtCount_eq, D.tangent_eq, htan0, hk]
      simp
    rcases hi01 with rfl | rfl <;> rcases hj01 with rfl | rfl
    · rfl
    · exfalso
      have h0 := hcl_sub i0 hi
      have h1 := hcl_sub i1 hj
      rw [D.cycleLength_zero] at h0
      rw [D.cycleLength_one] at h1
      exact hne ⟨h0, h1⟩
    · exfalso
      have h0 := hcl_sub i0 hj
      have h1 := hcl_sub i1 hi
      rw [D.cycleLength_zero] at h0
      rw [D.cycleLength_one] at h1
      exact hne ⟨h0, h1⟩
    · rfl
  obtain ⟨N', hreach, hnf⟩ := algoTCRed_terminates (SubNetwork.ofFull (parallelize F Δ))
  obtain ⟨_, hiso_N', tc', hnum', hbij', eCent, cEq, htl', hcl', hcent', hhol'⟩ :=
    theorem_size_reduction_bool_zero_tangent D.tc Δ D.tangentLength_eq hbare hreach hnf
  -- Conjugate `N'.net` at `tc'.central` by `eCent.symm` to restore a disjunctive central clause.
  let ψ : (N'.carrier → Bool) ≃ (N'.carrier → Bool) :=
    { toFun := fun y w ↦ if w = tc'.central then eCent.symm (y w) else y w
      invFun := fun y w ↦ if w = tc'.central then eCent (y w) else y w
      left_inv := fun y ↦ by funext w; dsimp; split_ifs <;> simp
      right_inv := fun y ↦ by funext w; dsimp; split_ifs <;> simp }
  let G : AutomataNetwork N'.carrier Bool := fun y ↦ ψ (N'.net (ψ.symm y))
  have hiso_G : LimitDynamicsIso N'.net G :=
    limitDynamicsIso_of_conj ψ (fun y ↦ by simp [G])
  let j0 : Fin tc'.numCycles := Fin.cast hnum'.symm i0
  let j1 : Fin tc'.numCycles := Fin.cast hnum'.symm i1
  have hnum_G : tc'.numCycles = 2 := hnum'.trans hnum
  have hj0_eq : j0 = ⟨0, by omega⟩ := by ext; rfl
  have hj1_eq : j1 = ⟨1, by omega⟩ := by ext; rfl
  let cEq' : Fin D.tc.numCycles → (Bool ≃ Bool) := fun i ↦
    if tc'.branchLast (Fin.cast hnum'.symm i) = tc'.central then eCent.trans (cEq i) else cEq i
  let s₀' : Bool := boolEquivSign ((cEq' i0).trans (literalEvalEquiv D.centralSign₀))
  let s₁' : Bool := boolEquivSign ((cEq' i1).trans (literalEvalEquiv D.centralSign₁))
  have hG_cent : ∀ y : N'.carrier → Bool,
      G y tc'.central = (literalEval s₀' (y (tc'.branchLast j0)) ||
        literalEval s₁' (y (tc'.branchLast j1))) := by
    intro y
    simp only [G, ψ, Equiv.coe_fn_mk, ↓reduceIte]
    rw [hcent' false (ψ.symm y), Equiv.symm_apply_apply, D.central_eq]
    have hpick : ∀ i : Fin D.tc.numCycles,
        (if h : ∃ k : Fin D.tc.numCycles, D.tc.branchLast i = D.tc.branchLast k then
          cEq h.choose (ψ.symm y (tc'.branchLast (Fin.cast hnum'.symm h.choose)))
        else false) = cEq' i (y (tc'.branchLast (Fin.cast hnum'.symm i))) := by
      intro i
      have hex : ∃ k : Fin D.tc.numCycles, D.tc.branchLast i = D.tc.branchLast k := ⟨i, rfl⟩
      have hch : hex.choose = i := (D.tc.branchLast_injective hex.choose_spec).symm
      simp only [hex, ↓reduceDIte, hch, ψ, cEq', Equiv.coe_fn_symm_mk]
      split_ifs with hbl
      · rfl
      · rfl
    rw [hpick i0, hpick i1]
    have hl0 : literalEval D.centralSign₀ (cEq' i0 (y (tc'.branchLast j0))) =
        literalEval s₀' (y (tc'.branchLast j0)) := by
      change ((cEq' i0).trans (literalEvalEquiv D.centralSign₀)) (y (tc'.branchLast j0)) = _
      exact boolEquiv_eq_literalEval _ _
    have hl1 : literalEval D.centralSign₁ (cEq' i1 (y (tc'.branchLast j1))) =
        literalEval s₁' (y (tc'.branchLast j1)) := by
      change ((cEq' i1).trans (literalEvalEquiv D.centralSign₁)) (y (tc'.branchLast j1)) = _
      exact boolEquiv_eq_literalEval _ _
    rw [hl0, hl1]
  have hG_noncent : ∀ (v : N'.carrier) (hv : v ≠ tc'.central) (y : N'.carrier → Bool),
      G y v = (if tc'.uniquePred v hv = tc'.central then
        eCent.trans (nonCentralEquiv tc' hbij' v hv)
      else nonCentralEquiv tc' hbij' v hv) (y (tc'.uniquePred v hv)) := by
    intro v hv y
    change (if v = tc'.central then _ else N'.net (ψ.symm y) v) = _
    simp only [hv, ↓reduceIte]
    rw [apply_nonCentralEquiv tc' hbij' hv (ψ.symm y)]
    change nonCentralEquiv tc' hbij' v hv
      (if tc'.uniquePred v hv = tc'.central then eCent (y (tc'.uniquePred v hv))
       else y (tc'.uniquePred v hv)) = _
    split_ifs <;> rfl
  have hG_adj : ∀ u v : N'.carrier,
      (interactionDigraph G).Adj u v ↔ (interactionDigraph N'.net).Adj u v := by
    intro u v
    rw [interactionDigraph_adj, interactionDigraph_adj]
    by_cases hv : v = tc'.central
    · subst hv
      rw [influences_iff_dependsOnCoord, tc'.influences_central_iff]
      have hfn : (fun y ↦ G y tc'.central) =
          fun y ↦ literalEval s₀' (y (tc'.branchLast j0)) ||
            literalEval s₁' (y (tc'.branchLast j1)) := funext hG_cent
      have hbl_ne : tc'.branchLast j0 ≠ tc'.branchLast j1 := fun h ↦ by
        have := tc'.branchLast_injective h
        have hv01 : j0.val = j1.val := congrArg Fin.val this
        simp [j0, j1, i0, i1] at hv01
      rw [hfn, dependsOnCoord_disj_literals s₀' s₁' hbl_ne u]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨j0, rfl⟩
        · exact ⟨j1, rfl⟩
      · rintro ⟨j, rfl⟩
        rcases lt_or_eq_of_le (show j.val ≤ 1 by omega) with hlt | heq
        · left; congr 1; exact Fin.ext (by dsimp [j0, i0]; omega)
        · right; congr 1; exact Fin.ext heq
    · rw [influences_iff_dependsOnCoord, tc'.influences_noncentral_iff hv]
      have hfn : (fun y ↦ G y v) = fun y ↦
          (if tc'.uniquePred v hv = tc'.central then
            eCent.trans (nonCentralEquiv tc' hbij' v hv)
          else nonCentralEquiv tc' hbij' v hv) (y (tc'.uniquePred v hv)) :=
        funext (hG_noncent v hv)
      rw [hfn]
      exact dependsOnCoord_comp_eval
        ⟨false, true, fun h ↦ Bool.false_ne_true ((Equiv.injective _) h)⟩ u (tc'.uniquePred v hv)
  let tcG : TangentialCycle G :=
    { numCycles := tc'.numCycles
      numCycles_pos := tc'.numCycles_pos
      tangent := tc'.tangent
      tangent_nonempty := tc'.tangent_nonempty
      tangent_nodup := tc'.tangent_nodup
      branches := tc'.branches
      branches_nodup := tc'.branches_nodup
      tangent_disjoint_branch := tc'.tangent_disjoint_branch
      branches_pairwise_disjoint := tc'.branches_pairwise_disjoint
      at_most_one_empty_branch := tc'.at_most_one_empty_branch
      covers := tc'.covers
      adj_iff := fun u v ↦ (hG_adj u v).trans (tc'.adj_iff u v) }
  have htan'_eq : tc'.tangent = [tc'.central] := by
    have hpos := List.length_pos_of_ne_nil tc'.tangent_nonempty
    rw [TangentialCycle.tangentLength_eq] at htl'
    obtain ⟨c, rest, htc⟩ := List.exists_cons_of_ne_nil tc'.tangent_nonempty
    have hrest : rest = [] := by
      rw [htc, List.length_cons] at htl'
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hrest
    have hc : tc'.central = c := by rw [TangentialCycle.central_eq_head]; simp [htc]
    rw [hc, htc]
  have htanEnd'_eq : tc'.tangentEnd = tc'.central := by
    rw [TangentialCycle.tangentEnd_eq_getLast]
    simp [htan'_eq]
  have hnce_G : ∀ (v : N'.carrier) (hv : v ≠ tcG.central),
      nonCentralEquiv tcG tcG.isNonCentralBijective_of_bool v hv =
        if tc'.uniquePred v hv = tc'.central then
          eCent.trans (nonCentralEquiv tc' hbij' v hv)
        else nonCentralEquiv tc' hbij' v hv := by
    intro v hv
    ext t
    have h1 := apply_nonCentralEquiv tcG tcG.isNonCentralBijective_of_bool hv (fun _ ↦ t)
    have h2 := hG_noncent v hv (fun _ ↦ t)
    exact h1.symm.trans h2
  have hhol_G : ∀ i : Fin D.tc.numCycles,
      (cyclePathEquiv tcG tcG.isNonCentralBijective_of_bool (Fin.cast hnum'.symm i)).trans
          (cEq' i) =
        cyclePathEquiv D.tc D.tc.isNonCentralBijective_of_bool i := by
    intro i
    rw [← hhol' i]
    let j : Fin tc'.numCycles := Fin.cast hnum'.symm i
    have htan_pe' : pathEquiv tc' hbij' tc'.tangent (tangent_noncentral tc')
        (tc'.tangent.length - 1)
        (by have := List.length_pos_of_ne_nil tc'.tangent_nonempty; omega) = Equiv.refl Bool := by
      have hlen : tc'.tangent.length - 1 = 0 := by rw [htan'_eq]; rfl
      simp [hlen]
    have htan_peG : pathEquiv tcG tcG.isNonCentralBijective_of_bool tcG.tangent
        (tangent_noncentral tcG) (tcG.tangent.length - 1)
        (by have := List.length_pos_of_ne_nil tcG.tangent_nonempty; omega) = Equiv.refl Bool := by
      have hlen : tcG.tangent.length - 1 = 0 := by
        change tc'.tangent.length - 1 = 0; rw [htan'_eq]; rfl
      simp [hlen]
    cases hbr : tc'.branches j with
    | nil =>
      have hbl_c : tc'.branchLast j = tc'.central := by
        simp [TangentialCycle.branchLast_eq, TangentialCycle.branchPath_eq, hbr, htanEnd'_eq]
      have hcEq'_j : cEq' i = eCent.trans (cEq i) := by simp [cEq', j, hbl_c]
      have hpe' : cyclePathEquiv tc' hbij' j = Equiv.refl Bool := by
        rw [cyclePathEquiv_eq, htan_pe', Equiv.refl_trans]
        simp [hbr]
      have hpeG : cyclePathEquiv tcG tcG.isNonCentralBijective_of_bool j = Equiv.refl Bool := by
        rw [cyclePathEquiv_eq, htan_peG, Equiv.refl_trans]
        change pathEquiv tcG _ _ _ (tc'.branches j).length _ = _
        simp [hbr]
      rw [show Fin.cast hnum'.symm i = j from rfl, hpe', hpeG, hcEq'_j]
      ext t; simp
    | cons b₀ brest =>
      have hbl_mem : tc'.branchLast j ∈ tc'.branches j := by
        change ((tc'.tangentEnd :: tc'.branches j) ++ [tc'.central])[(tc'.branches j).length]'(by
          simp; omega) ∈ tc'.branches j
        rw [List.getElem_append_left (by simp)]
        have hne : tc'.branches j ≠ [] := by rw [hbr]; simp
        have hcons_eq : ∀ (L : List N'.carrier) (hL : L ≠ []),
            (tc'.tangentEnd :: L)[L.length]'(by simp) =
              L[L.length - 1]'(by have := List.length_pos_of_ne_nil hL; omega) := by
          intro L hL
          cases L with
          | nil => exact absurd rfl hL
          | cons x xs => rfl
        rw [hcons_eq (tc'.branches j) hne]
        exact List.getElem_mem _
      have hbl_ne : tc'.branchLast j ≠ tc'.central := fun h ↦
        tc'.central_notMem_branch j (h ▸ hbl_mem)
      have hcEq'_j : cEq' i = cEq i := by simp [cEq', j, hbl_ne]
      have hpe_eq : cyclePathEquiv tcG tcG.isNonCentralBijective_of_bool j =
          eCent.trans (cyclePathEquiv tc' hbij' j) := by
        rw [cyclePathEquiv_eq, cyclePathEquiv_eq, htan_pe', htan_peG,
          Equiv.refl_trans, Equiv.refl_trans]
        let f' : N'.carrier → (Bool ≃ Bool) := fun w ↦
          if hw : w ≠ tc'.central then nonCentralEquiv tc' hbij' w hw else Equiv.refl Bool
        let fG : N'.carrier → (Bool ≃ Bool) := fun w ↦
          if hw : w ≠ tc'.central then
            if tc'.uniquePred w hw = tc'.central then
              eCent.trans (nonCentralEquiv tc' hbij' w hw)
            else nonCentralEquiv tc' hbij' w hw
          else Equiv.refl Bool
        have h1 := pathEquiv_cons_eq_foldl tc' hbij' tc'.tangentEnd (tc'.branches j)
          (branchPrefix_noncentral tc' j) f' (fun k hk ↦ by
            have hnc' : (tc'.branches j)[k]'hk ≠ tc'.central :=
              fun h ↦ tc'.central_notMem_branch j (h ▸ List.getElem_mem hk)
            change nonCentralEquiv tc' hbij' ((tc'.branches j)[k]'hk) hnc' =
              f' ((tc'.branches j)[k]'hk)
            dsimp only [f']
            split_ifs
            rfl)
        have h2 := pathEquiv_cons_eq_foldl tcG tcG.isNonCentralBijective_of_bool tcG.tangentEnd
          (tcG.branches j) (branchPrefix_noncentral tcG j) fG (fun k hk ↦ by
            have hnc' : (tcG.branches j)[k]'hk ≠ tc'.central :=
              fun h ↦ tc'.central_notMem_branch j (h ▸ List.getElem_mem hk)
            change nonCentralEquiv tcG tcG.isNonCentralBijective_of_bool
              ((tcG.branches j)[k]'hk) hnc' = fG ((tcG.branches j)[k]'hk)
            rw [hnce_G _ hnc']
            dsimp only [fG]
            split_ifs <;> rfl)
        change pathEquiv tcG _ (tcG.tangentEnd :: tcG.branches j) _ _ _ =
          eCent.trans (pathEquiv tc' _ (tc'.tangentEnd :: tc'.branches j) _ _ _)
        rw [h1, h2]
        change (tc'.branches j).foldl (fun acc w ↦ acc.trans (fG w)) (Equiv.refl Bool) =
          eCent.trans ((tc'.branches j).foldl (fun acc w ↦ acc.trans (f' w)) (Equiv.refl Bool))
        rw [hbr]
        have hb0_nc : b₀ ≠ tc'.central :=
          fun h ↦ tc'.central_notMem_branch j (by rw [hbr, h]; simp)
        have hb0_pred : tc'.uniquePred b₀ hb0_nc = tc'.central := by
          have hp := branchPrefix_pred tc' j 0 (by rw [length_branchPrefix, hbr]; simp)
          have h0 : (branchPrefix tc' j)[0]'(by rw [length_branchPrefix, hbr]; simp) =
              tc'.central := htanEnd'_eq
          have h1' : (branchPrefix tc' j)[1]'(by rw [length_branchPrefix, hbr]; simp) = b₀ := by
            simp [branchPrefix_eq, hbr]
          convert hp.trans h0 using 1
          congr 1
          exact h1'.symm
        have hfG_b0 : fG b₀ = eCent.trans (f' b₀) := by
          simp [fG, f', hb0_nc, hb0_pred]
        have hfG_rest : ∀ w ∈ brest, fG w = f' w := by
          intro w hw
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
          have hw_nc : brest[k]'hk ≠ tc'.central :=
            fun h ↦ tc'.central_notMem_branch j (by rw [hbr]; exact List.mem_cons_of_mem _ (h ▸ hw))
          have hw_pred : tc'.uniquePred (brest[k]'hk) hw_nc ≠ tc'.central := by
            have hp := branchPrefix_pred tc' j (k + 1)
              (by rw [length_branchPrefix, hbr]; simp; omega)
            have h1' : (branchPrefix tc' j)[k + 1 + 1]'(by
                rw [length_branchPrefix, hbr]; simp; omega) = brest[k]'hk := by
              simp [branchPrefix_eq, hbr]
            have h0' : (branchPrefix tc' j)[k + 1]'(by
                rw [length_branchPrefix, hbr]; simp; omega) ∈ tc'.branches j := by
              simp only [branchPrefix_eq, List.getElem_cons_succ]
              exact List.getElem_mem (by rw [hbr]; simp; omega)
            have heq_p : tc'.uniquePred (brest[k]'hk) hw_nc =
                (branchPrefix tc' j)[k + 1]'(by rw [length_branchPrefix, hbr]; simp; omega) := by
              convert hp using 1
              congr 1
              exact h1'.symm
            rw [heq_p]
            exact fun h ↦ tc'.central_notMem_branch j (h ▸ h0')
          simp [fG, f', hw_nc, hw_pred]
        have hfold_eq : ∀ (init : Bool ≃ Bool) (L : List N'.carrier),
            (∀ w ∈ L, fG w = f' w) →
            L.foldl (fun acc w ↦ acc.trans (fG w)) init =
              L.foldl (fun acc w ↦ acc.trans (f' w)) init := by
          intro init L hL
          induction L generalizing init with
          | nil => rfl
          | cons y ys ih =>
            simp only [List.foldl_cons, hL y (by simp)]
            exact ih _ (fun w hw ↦ hL w (List.mem_cons_of_mem y hw))
        simp only [List.foldl_cons, Equiv.refl_trans, hfG_b0]
        rw [foldl_trans_shift fG, foldl_trans_shift f', hfold_eq _ brest hfG_rest]
        ext t; simp
      rw [show Fin.cast hnum'.symm i = j from rfl, hpe_eq, hcEq'_j]
      ext t; simp
  have hnum_tcG : tcG.numCycles = 2 := hnum_G
  let D_G : DisjunctiveDoubleCycle G s s'
      (a - D.tc.cycleLtCount Δ i0) (b - D.tc.cycleLtCount Δ i1) :=
    { tc := tcG
      numCycles_eq := hnum_tcG
      tangentLength_eq := htl'
      cycleLength_zero := by
        change tc'.cycleLength ⟨0, by omega⟩ = a - D.tc.cycleLtCount Δ i0
        rw [← hj0_eq]
        have := hcl' i0
        rw [D.cycleLength_zero] at this
        exact this
      cycleLength_one := by
        change tc'.cycleLength ⟨1, by omega⟩ = b - D.tc.cycleLtCount Δ i1
        rw [← hj1_eq]
        have := hcl' i1
        rw [D.cycleLength_one] at this
        exact this
      centralSign₀ := s₀'
      centralSign₁ := s₁'
      central_eq := fun y ↦ by
        change G y tc'.central = (literalEval s₀' (y (tc'.branchLast ⟨0, by omega⟩)) ||
          literalEval s₁' (y (tc'.branchLast ⟨1, by omega⟩)))
        rw [← hj0_eq, ← hj1_eq]
        exact hG_cent y
      sign_zero := by
        have h1 : literalEvalEquiv s₀' = (cEq' i0).trans (literalEvalEquiv D.centralSign₀) := by
          rw [boolEquiv_eq_iff_sign, boolEquivSign_literalEvalEquiv]
        change boolEquivSign
          ((cyclePathEquiv tcG tcG.isNonCentralBijective_of_bool ⟨0, by omega⟩).trans
            (literalEvalEquiv s₀')) = s
        rw [← hj0_eq, h1, ← Equiv.trans_assoc, hhol_G i0]
        exact D.sign_zero
      sign_one := by
        have h1 : literalEvalEquiv s₁' = (cEq' i1).trans (literalEvalEquiv D.centralSign₁) := by
          rw [boolEquiv_eq_iff_sign, boolEquivSign_literalEvalEquiv]
        change boolEquivSign
          ((cyclePathEquiv tcG tcG.isNonCentralBijective_of_bool ⟨1, by omega⟩).trans
            (literalEvalEquiv s₁')) = s'
        rw [← hj1_eq, h1, ← Equiv.trans_assoc, hhol_G i1]
        exact D.sign_one }
  have hiso_tot : LimitDynamicsIso (scheduleUpdate F Δ.blocks) G :=
    limitDynamicsIso_trans hiso_N' hiso_G
  exact ⟨limitDynamicsIso_trans hiso_tot (disjunctiveDoubleCycle_limitDynamicsIso_canonicalDC D_G),
    fun D' ↦ limitDynamicsIso_trans hiso_tot (disjunctiveDoubleCycle_limitDynamicsIso D_G D')⟩

/-- **Theorem 5 (Unconditional, Including the `(1, 1)` Boundary)**: For *every* disjunctive double
cycle `D = DC(s, s', a, b)` and *every* block-sequential schedule `Δ`, the limit dynamics of `D_Δ`
is isomorphic to the parallel limit dynamics of `canonicalDC s s' (a - A) (b - B)`. -/
theorem theorem_disjunctive_double_cycle_unconditional {S : Type u} [Finite S] [DecidableEq S]
    {F : AutomataNetwork S Bool} {s s' : Bool} {a b : ℕ}
    (D : DisjunctiveDoubleCycle F s s' a b) (Δ : BlockSequentialSchedule S) :
    LimitDynamicsIso (scheduleUpdate F Δ.blocks)
      (canonicalDC s s' (a - D.tc.cycleLtCount Δ ⟨0, by have := D.numCycles_eq; omega⟩)
        (b - D.tc.cycleLtCount Δ ⟨1, by have := D.numCycles_eq; omega⟩)) := by
  classical
  have : Fintype S := Fintype.ofFinite S
  have hnum := D.numCycles_eq
  let i0 : Fin D.tc.numCycles := ⟨0, by omega⟩
  let i1 : Fin D.tc.numCycles := ⟨1, by omega⟩
  by_cases hne : ¬ (a - D.tc.cycleLtCount Δ i0 = 1 ∧ b - D.tc.cycleLtCount Δ i1 = 1)
  · exact (theorem_disjunctive_double_cycle.{u, 0} D Δ hne).1
  · push Not at hne
    rcases hne with ⟨h0_one, h1_one⟩
    rw [h0_one, h1_one]
    have htan0 : D.tc.tangentLtCount Δ = D.tc.tangentLength := by
      have hle := pathLtCount_le Δ D.tc.tangent
      have ht0 := D.tangentLength_eq
      rw [TangentialCycle.tangentLtCount_eq, TangentialCycle.tangentLength_eq] at *
      omega
    let hbij := D.tc.isNonCentralBijective_of_bool
    let spec := build_contractedSpec D.tc Δ (Or.inl htan0) hbij
    have htan_nil : survivingTangentTail D.tc Δ = [] := by
      rw [← List.length_eq_zero_iff, length_survivingTangentTail]
      omega
    have hbr_nil : ∀ i : Fin D.tc.numCycles, survivingBranch D.tc Δ i = [] := by
      intro i
      rw [← List.length_eq_zero_iff, length_survivingBranch D.tc Δ (Or.inl htan0)]
      have ht0 : D.tc.tangentLtCount Δ = 0 := by rw [htan0, D.tangentLength_eq]
      have hcl_eq : D.tc.cycleLength i = 1 + (D.tc.branches i).length := by
        rw [TangentialCycle.cycleLength_eq, D.tangent_eq]; simp
      have hlt_eq : D.tc.cycleLtCount Δ i = D.tc.branchLtCount Δ i := by
        rw [TangentialCycle.cycleLtCount_eq, ht0, zero_add]
      rcases lt_or_eq_of_le (show i.val ≤ 1 by omega) with hlt | heq
      · have hi : i = i0 := by ext; simp [i0]; omega
        rw [hi] at hcl_eq hlt_eq ⊢
        rw [D.cycleLength_zero] at hcl_eq
        omega
      · have hi : i = i1 := Fin.ext heq
        rw [hi] at hcl_eq hlt_eq ⊢
        rw [D.cycleLength_one] at hcl_eq
        omega
    have hsurv_empty : survivingNonCentral D.tc Δ = ∅ := by
      ext u
      rw [mem_survivingNonCentral_iff]
      simp [htan_nil, hbr_nil]
    have hcs_dup : ∀ i : Fin D.tc.numCycles, IsCentralDup D.tc Δ (centralSrc D.tc Δ i) := by
      intro i
      have hcs := spec.centralSrc_spec i
      simpa [hbr_nil i, htan_nil] using hcs
    have hbs_dup : ∀ u : S, ¬ IsCentralDup D.tc Δ u →
        IsCentralDup D.tc Δ (backSource D.tc Δ u) := by
      intro u hu
      have h := backSource_mem_surviving_or_dup D.tc Δ (Or.inl htan0) hbij hu
      rw [hsurv_empty] at h
      exact h.resolve_left (Finset.notMem_empty _)
    let SDup := { u : S // IsCentralDup D.tc Δ u }
    let extFun : (SDup → Bool) → (S → Bool) := fun z u ↦
      if h : IsCentralDup D.tc Δ u then z ⟨u, h⟩ else false
    let α : (S → Bool) → (SDup → Bool) := fun x u ↦ x u.val
    let β : (SDup → Bool) → (S → Bool) := fun z ↦ parallelize F Δ (extFun z)
    have hβα : β ∘ α = parallelize F Δ := by
      funext x u
      change parallelize F Δ (extFun (α x)) u = parallelize F Δ x u
      by_cases hu : IsCentralDup D.tc Δ u
      · rw [parallelize_of_isCentralDup D.tc Δ hbij hu,
          parallelize_of_isCentralDup D.tc Δ hbij hu,
          parallelize_central D.tc Δ hbij false,
          parallelize_central D.tc Δ hbij false]
        congr 1
        apply eq_of_eq_on_influences
        intro v hv
        obtain ⟨i, rfl⟩ := (D.tc.influences_central_iff v).mp hv
        have hex : ∃ j : Fin D.tc.numCycles, D.tc.branchLast i = D.tc.branchLast j := ⟨i, rfl⟩
        have hch : hex.choose = i := (D.tc.branchLast_injective hex.choose_spec).symm
        simp only [hex, ↓reduceDIte, hch, extFun, α, hcs_dup i]
      · rw [parallelize_of_not_isCentralDup D.tc Δ hbij hu,
          parallelize_of_not_isCentralDup D.tc Δ hbij hu]
        simp only [extFun, α, hbs_dup u hu, ↓reduceDIte]
    let γ : (SDup → Bool) → (Fin 1 → Bool) := fun z _ ↦ parallelize F Δ (extFun z) D.tc.central
    let δ : (Fin 1 → Bool) → (SDup → Bool) := fun y u ↦ chainEquiv D.tc Δ hbij u.val (y 0)
    have hδγ : δ ∘ γ = α ∘ β := by
      funext z u
      change chainEquiv D.tc Δ hbij u.val (parallelize F Δ (extFun z) D.tc.central) =
        parallelize F Δ (extFun z) u.val
      exact (parallelize_of_isCentralDup D.tc Δ hbij u.property (extFun z)).symm
    have hγδ : γ ∘ δ = canonicalDC s s' 1 1 := by
      funext y k
      have hk0 : k = 0 := Subsingleton.elim k 0
      subst hk0
      change parallelize F Δ (extFun (δ y)) D.tc.central = canonicalDC s s' 1 1 y 0
      rw [parallelize_central D.tc Δ hbij false, D.central_eq, canonicalDC_apply]
      simp only [Fin.val_zero, ↓reduceIte, le_refl]
      have hterm : ∀ (i : Fin D.tc.numCycles) (csign : Bool),
          literalEval csign (if h : ∃ j : Fin D.tc.numCycles,
              D.tc.branchLast i = D.tc.branchLast j then
            centralEquiv D.tc Δ hbij h.choose (extFun (δ y) (centralSrc D.tc Δ h.choose))
          else false) =
          literalEval (boolEquivSign ((cyclePathEquiv D.tc hbij i).trans (literalEvalEquiv csign)))
            (y 0) := by
        intro i csign
        have hex : ∃ j : Fin D.tc.numCycles, D.tc.branchLast i = D.tc.branchLast j := ⟨i, rfl⟩
        have hch : hex.choose = i := (D.tc.branchLast_injective hex.choose_spec).symm
        simp only [hex, ↓reduceDIte, hch, extFun, δ, hcs_dup i]
        have hhol := spec.holonomy i
        dsimp only at hhol
        simp only [htan_nil, hbr_nil i, List.length_nil, lt_self_iff_false, ↓reduceDIte,
          List.foldl_nil, Equiv.trans_refl, Equiv.refl_trans] at hhol
        change literalEval csign
          (((chainEquiv D.tc Δ hbij (centralSrc D.tc Δ i)).trans
            (centralEquiv D.tc Δ hbij i)) (y 0)) = _
        rw [hhol]
        change ((cyclePathEquiv D.tc hbij i).trans (literalEvalEquiv csign)) (y 0) = _
        exact boolEquiv_eq_literalEval _ _
      rw [hterm i0 D.centralSign₀, hterm i1 D.centralSign₁, D.sign_zero, D.sign_one]
      simp only [↓reduceDIte]
      rfl
    have h1 : LimitDynamicsIso (parallelize F Δ) (α ∘ β) := by
      rw [← hβα]; exact limitDynamicsIso_of_comp_swap α β
    have h2 : LimitDynamicsIso (α ∘ β) (canonicalDC s s' 1 1) := by
      rw [← hδγ, ← hγδ]; exact limitDynamicsIso_of_comp_swap γ δ
    rw [← parallelize_eq_scheduleUpdate F Δ]
    exact limitDynamicsIso_trans h1 h2

/-! ### Boundary witness for `(a - A, b - B) = (1, 1)` -/

/-- `dcTwoTwoPosNeg` (`DC(+, -, 2, 2)`) is a genuine disjunctive double cycle with `a = b = 2`,
`s = true`, `s' = false`. -/
def dcTwoTwoPosNeg_dc : DisjunctiveDoubleCycle dcTwoTwoPosNeg true false 2 2 where
  tc := dcTwoTwoPosNeg_tc
  numCycles_eq := rfl
  tangentLength_eq := rfl
  cycleLength_zero := rfl
  cycleLength_one := rfl
  centralSign₀ := true
  centralSign₁ := false
  central_eq := fun x ↦ by
    have hbl0 : dcTwoTwoPosNeg_tc.branchLast ⟨0, by decide⟩ = 1 := rfl
    have hbl1 : dcTwoTwoPosNeg_tc.branchLast ⟨1, by decide⟩ = 2 := rfl
    rw [hbl0, hbl1]
    rfl
  sign_zero := by
    have hnce1 : nonCentralEquiv dcTwoTwoPosNeg_tc dcTwoTwoPosNeg_tc.isNonCentralBijective_of_bool
        1 (by decide) = Equiv.refl Bool := by
      ext t
      have h := apply_nonCentralEquiv dcTwoTwoPosNeg_tc
        dcTwoTwoPosNeg_tc.isNonCentralBijective_of_bool (v := 1) (by decide) (fun _ ↦ t)
      exact h.symm
    have hcpe0 : cyclePathEquiv dcTwoTwoPosNeg_tc dcTwoTwoPosNeg_tc.isNonCentralBijective_of_bool
        ⟨0, by decide⟩ = Equiv.refl Bool := by
      rw [cyclePathEquiv_eq]
      have ht : pathEquiv dcTwoTwoPosNeg_tc dcTwoTwoPosNeg_tc.isNonCentralBijective_of_bool
          dcTwoTwoPosNeg_tc.tangent (tangent_noncentral dcTwoTwoPosNeg_tc)
          (dcTwoTwoPosNeg_tc.tangent.length - 1) (by decide) = Equiv.refl Bool := rfl
      rw [ht, Equiv.refl_trans]
      have hfold := pathEquiv_cons_eq_foldl dcTwoTwoPosNeg_tc
        dcTwoTwoPosNeg_tc.isNonCentralBijective_of_bool dcTwoTwoPosNeg_tc.tangentEnd [1]
        (branchPrefix_noncentral dcTwoTwoPosNeg_tc ⟨0, by decide⟩) (fun _ ↦ Equiv.refl Bool)
        (fun k hk ↦ by
          have hk0 : k = 0 := by simp at hk; omega
          subst hk0; exact hnce1)
      change pathEquiv dcTwoTwoPosNeg_tc dcTwoTwoPosNeg_tc.isNonCentralBijective_of_bool
        (dcTwoTwoPosNeg_tc.tangentEnd :: [1]) _ [1].length _ = _
      rw [hfold]
      rfl
    rw [hcpe0, Equiv.refl_trans, boolEquivSign_literalEvalEquiv]
  sign_one := by
    have hnce2 : nonCentralEquiv dcTwoTwoPosNeg_tc dcTwoTwoPosNeg_tc.isNonCentralBijective_of_bool
        2 (by decide) = Equiv.refl Bool := by
      ext t
      have h := apply_nonCentralEquiv dcTwoTwoPosNeg_tc
        dcTwoTwoPosNeg_tc.isNonCentralBijective_of_bool (v := 2) (by decide) (fun _ ↦ t)
      exact h.symm
    have hcpe1 : cyclePathEquiv dcTwoTwoPosNeg_tc dcTwoTwoPosNeg_tc.isNonCentralBijective_of_bool
        ⟨1, by decide⟩ = Equiv.refl Bool := by
      rw [cyclePathEquiv_eq]
      have ht : pathEquiv dcTwoTwoPosNeg_tc dcTwoTwoPosNeg_tc.isNonCentralBijective_of_bool
          dcTwoTwoPosNeg_tc.tangent (tangent_noncentral dcTwoTwoPosNeg_tc)
          (dcTwoTwoPosNeg_tc.tangent.length - 1) (by decide) = Equiv.refl Bool := rfl
      rw [ht, Equiv.refl_trans]
      have hfold := pathEquiv_cons_eq_foldl dcTwoTwoPosNeg_tc
        dcTwoTwoPosNeg_tc.isNonCentralBijective_of_bool dcTwoTwoPosNeg_tc.tangentEnd [2]
        (branchPrefix_noncentral dcTwoTwoPosNeg_tc ⟨1, by decide⟩) (fun _ ↦ Equiv.refl Bool)
        (fun k hk ↦ by
          have hk0 : k = 0 := by simp at hk; omega
          subst hk0; exact hnce2)
      change pathEquiv dcTwoTwoPosNeg_tc dcTwoTwoPosNeg_tc.isNonCentralBijective_of_bool
        (dcTwoTwoPosNeg_tc.tangentEnd :: [2]) _ [2].length _ = _
      rw [hfold]
      rfl
    rw [hcpe1, Equiv.refl_trans, boolEquivSign_literalEvalEquiv]

/-- **Boundary Witness for Theorem 5**: Under `bareTwoCycleSchedule`, `dcTwoTwoPosNeg`
(`DC(+, -, 2, 2)`) satisfies `A = B = 1`, so `a - A = b - B = 1`; no simple-digraph
`DisjunctiveDoubleCycle` exists at `(1, 1)`, yet `scheduleUpdate dcTwoTwoPosNeg
bareTwoCycleSchedule.blocks` has limit dynamics isomorphic to the degenerate 1-node network
`canonicalDC true false 1 1`. -/
theorem theorem_disjunctive_double_cycle_boundary_witness :
    dcTwoTwoPosNeg_dc.tc.cycleLtCount bareTwoCycleSchedule ⟨0, by decide⟩ = 1 ∧
    dcTwoTwoPosNeg_dc.tc.cycleLtCount bareTwoCycleSchedule ⟨1, by decide⟩ = 1 ∧
    (∀ {S' : Type u} [Finite S'] (F' : AutomataNetwork S' Bool),
      IsEmpty (DisjunctiveDoubleCycle F' true false 1 1)) ∧
    LimitDynamicsIso (scheduleUpdate dcTwoTwoPosNeg bareTwoCycleSchedule.blocks)
      (canonicalDC true false 1 1) := by
  have hb0 : dcTwoTwoPosNeg_dc.tc.cycleLtCount bareTwoCycleSchedule ⟨0, by decide⟩ = 1 := by
    change dcTwoTwoPosNeg_tc.cycleLtCount bareTwoCycleSchedule ⟨0, by decide⟩ = 1
    rw [TangentialCycle.cycleLtCount_eq, TangentialCycle.tangentLtCount_eq,
      TangentialCycle.branchLtCount_eq, dcTwoTwoPosNeg_tc_tangent,
      dcTwoTwoPosNeg_tc_branchPath_zero]
    simp only [pathLtCount_cons_cons, pathLtCount_singleton, blockIdx_bareTwoCycleSchedule]
    decide
  have hb1 : dcTwoTwoPosNeg_dc.tc.cycleLtCount bareTwoCycleSchedule ⟨1, by decide⟩ = 1 := by
    change dcTwoTwoPosNeg_tc.cycleLtCount bareTwoCycleSchedule ⟨1, by decide⟩ = 1
    rw [TangentialCycle.cycleLtCount_eq, TangentialCycle.tangentLtCount_eq,
      TangentialCycle.branchLtCount_eq, dcTwoTwoPosNeg_tc_tangent,
      dcTwoTwoPosNeg_tc_branchPath_one]
    simp only [pathLtCount_cons_cons, pathLtCount_singleton, blockIdx_bareTwoCycleSchedule]
    decide
  have hiso := theorem_disjunctive_double_cycle_unconditional dcTwoTwoPosNeg_dc bareTwoCycleSchedule
  rw [hb0, hb1] at hiso
  exact ⟨hb0, hb1, fun F' ↦ not_exists_disjunctiveDoubleCycle_one_one F' true false, hiso⟩

end Papers.arxiv_2304_13550

end

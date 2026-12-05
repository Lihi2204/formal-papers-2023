module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Gold, Koray Karabina, Francis C.
   Motta, "An Algorithm for Persistent Homology Computation Using Homomorphic Encryption",
   arXiv:2307.01923 (v1), https://arxiv.org/abs/2307.01923v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01923.HEDAGPrimitives

import Mathlib.Tactic.Ring

/-!
# Shared-Wire Arithmetic DAG Realizations of `Comp` and `LowComp`

This module compiles Algorithms 4 (`Comp`) and 5 (`LowComp`) together with Transformation `transTC`
into shared-wire `DagState ℝ ι` builders and proves plaintext correctness, well-formedness,
monotonic extension, exact wire multiplicative depths, maximum internal gate depths, and explicit
`O(d' + t (d + log m))` gate-count bounds matching Sections 3.2:

1. `DagState.compStepDAG` and `DagState.compApproxDAG` (`Alg. 4`),
2. `DagState.transTCDAG` and `DagState.lowCompApproxDAG` (`Alg. 5`).

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2307_01923

attribute [local simp] HEScheme.dec_enc HEScheme.dec_constEnc HEScheme.dec_add HEScheme.dec_sub
public section

namespace DagState

section CompDAG

private def compStepSum {ι : Type*} (S : DagState ℝ ι) (m w : ℕ) : DagState ℝ ι × ℕ × ℕ :=
  let am := S.powDAG w m
  let c1 := am.1.allocConst 1
  let oneSub := c1.1.allocSub c1.2 w
  let bm := oneSub.1.powDAG oneSub.2 m
  let sum := bm.1.allocAdd am.2 bm.2
  (sum.1, am.2, sum.2)

private lemma extends_compStepSum {ι : Type*} (S : DagState ℝ ι) (m w : ℕ) :
    S.Extends (compStepSum S m w).1 := by
  rw [compStepSum]
  exact (extends_powDAG _ _ _).trans ((extends_allocConst _ _).trans
    ((extends_allocSub _ _ _).trans ((extends_powDAG _ _ _).trans (extends_allocAdd _ _ _))))

private lemma compStepSum_spec {ι : Type*} (S : DagState ℝ ι) (m : ℕ) {w : ℕ}
    (hw : w < S.gates.length) :
    let st := compStepSum S m w
    st.2.1 < st.1.gates.length ∧ st.2.2 < st.1.gates.length ∧ (S.Wf → st.1.Wf) ∧
      (∀ x, st.1.evalWire x st.2.1 = S.evalWire x w ^ m ∧
        st.1.evalWire x st.2.2 = S.evalWire x w ^ m + (1 - S.evalWire x w) ^ m) ∧
      (1 ≤ m → st.1.wireDepth st.2.1 = S.wireDepth w + Nat.clog 2 m ∧
        st.1.wireDepth st.2.2 = S.wireDepth w + Nat.clog 2 m ∧
        st.1.maxGateDepth = max S.maxGateDepth (S.wireDepth w + Nat.clog 2 m)) := by
  rw [compStepSum]
  set am := S.powDAG w m
  set c1 := am.1.allocConst 1
  set oneSub := c1.1.allocSub c1.2 w
  set bm := oneSub.1.powDAG oneSub.2 m
  have hamLt : am.2 < am.1.gates.length := wire_lt_powDAG hw m
  have hwC1E : S.Extends c1.1 := (extends_powDAG S w m).trans (extends_allocConst am.1 1)
  have h1sLt : oneSub.2 < oneSub.1.gates.length := allocSub_wire_lt c1.1 c1.2 w
  have hbmLt : bm.2 < bm.1.gates.length := wire_lt_powDAG h1sLt m
  have hExt_am_bm : am.1.Extends bm.1 :=
    (extends_allocConst am.1 1).trans ((extends_allocSub c1.1 c1.2 w).trans (extends_powDAG _ _ m))
  have hExt_am_sum : am.1.Extends (bm.1.allocAdd am.2 bm.2).1 :=
    hExt_am_bm.trans (extends_allocAdd _ _ _)
  have hamLtSum : am.2 < (bm.1.allocAdd am.2 bm.2).1.gates.length :=
    lt_of_lt_of_le hamLt hExt_am_sum.length_le
  refine ⟨hamLtSum, allocAdd_wire_lt _ _ _, fun hS ↦ ?_, fun x ↦ ?_, fun hm ↦ ?_⟩
  · have hc1Wf := wf_allocConst (wf_powDAG hS hw m) 1
    have h1sWf := wf_allocSub hc1Wf (allocConst_wire_lt am.1 1) (lt_of_lt_of_le hw hwC1E.length_le)
    exact wf_allocAdd (wf_powDAG h1sWf h1sLt m) (lt_of_lt_of_le hamLt hExt_am_bm.length_le) hbmLt
  · have hamEv : am.1.evalWire x am.2 = S.evalWire x w ^ m := evalWire_powDAG S hw m x
    have h1sEv : oneSub.1.evalWire x oneSub.2 = 1 - S.evalWire x w := by
      dsimp [oneSub]
      rw [allocSub_eq, evalWire_pushGate_self, DagGate.eval_sub,
        evalWire_of_extends hwC1E x hw]
      dsimp [c1]; simp
    have hbmEv : bm.1.evalWire x bm.2 = (1 - S.evalWire x w) ^ m :=
      (evalWire_powDAG oneSub.1 h1sLt m x).trans (by rw [h1sEv])
    have hamBm : bm.1.evalWire x am.2 = S.evalWire x w ^ m :=
      (evalWire_of_extends hExt_am_bm x hamLt).trans hamEv
    refine ⟨(evalWire_of_extends hExt_am_sum x hamLt).trans hamEv, ?_⟩
    dsimp only; rw [allocAdd_eq, evalWire_pushGate_self, DagGate.eval_add, hamBm, hbmEv]
  · have hamD : am.1.wireDepth am.2 = S.wireDepth w + Nat.clog 2 m := wireDepth_powDAG S hw hm
    have hamMax : am.1.maxGateDepth = max S.maxGateDepth (S.wireDepth w + Nat.clog 2 m) :=
      maxGateDepth_powDAG S hw hm
    have hwC1 : c1.1.wireDepth w = S.wireDepth w := wireDepth_of_extends hwC1E hw
    have hc1D : c1.1.wireDepth c1.2 = 0 := by dsimp [c1]; simp
    have hc1Max : c1.1.maxGateDepth = am.1.maxGateDepth := by
      dsimp [c1]; rw [allocConst_eq, maxGateDepth_pushGate, DagGate.depth_const, Nat.zero_max]
    have h1sD : oneSub.1.wireDepth oneSub.2 = S.wireDepth w := by
      dsimp [oneSub]; rw [allocSub_eq, wireDepth_pushGate_self, DagGate.depth_sub, hwC1, hc1D]
      simp
    have h1sMax : oneSub.1.maxGateDepth = max S.maxGateDepth (S.wireDepth w + Nat.clog 2 m) := by
      have hle := S.wireDepth_le_maxGateDepth w
      dsimp [oneSub]
      rw [allocSub_eq, maxGateDepth_pushGate, DagGate.depth_sub, hwC1, hc1D, hc1Max, hamMax]
      omega
    have hbmD : bm.1.wireDepth bm.2 = S.wireDepth w + Nat.clog 2 m :=
      (wireDepth_powDAG oneSub.1 h1sLt hm).trans (by rw [h1sD])
    have hbmMax : bm.1.maxGateDepth = max S.maxGateDepth (S.wireDepth w + Nat.clog 2 m) := by
      rw [maxGateDepth_powDAG oneSub.1 h1sLt hm, h1sMax, h1sD]; omega
    have hamBmD : bm.1.wireDepth am.2 = S.wireDepth w + Nat.clog 2 m :=
      (wireDepth_of_extends hExt_am_bm hamLt).trans hamD
    refine ⟨(wireDepth_of_extends hExt_am_sum hamLt).trans hamD, ?_, ?_⟩
    · dsimp only
      rw [allocAdd_eq, wireDepth_pushGate_self, DagGate.depth_add, hamBmD, hbmD, max_self]
    · dsimp only
      rw [allocAdd_eq, maxGateDepth_pushGate, DagGate.depth_add, hamBmD, hbmD, hbmMax]; omega

private lemma counts_compStepSum {ι : Type*} (S : DagState ℝ ι) {m : ℕ} (hm : 1 ≤ m) (w : ℕ) :
    (compStepSum S m w).1.dagMulCount ≤ S.dagMulCount + 4 * Nat.log 2 m ∧
      (compStepSum S m w).1.dagSmulCount = S.dagSmulCount ∧
      (compStepSum S m w).1.dagAddCount = S.dagAddCount + 2 := by
  rw [compStepSum]
  set am := S.powDAG w m
  set c1 := am.1.allocConst 1
  set oneSub := c1.1.allocSub c1.2 w
  set bm := oneSub.1.powDAG oneSub.2 m
  have h1 := counts_powDAG S w hm
  change am.1.dagMulCount ≤ S.dagMulCount + 2 * Nat.log 2 m ∧
    am.1.dagSmulCount = S.dagSmulCount ∧ am.1.dagAddCount = S.dagAddCount at h1
  have h1sC : oneSub.1.dagMulCount = am.1.dagMulCount ∧
      oneSub.1.dagSmulCount = am.1.dagSmulCount ∧
      oneSub.1.dagAddCount = am.1.dagAddCount + 1 := by simp [oneSub, c1]
  have h2 := counts_powDAG oneSub.1 oneSub.2 hm
  change bm.1.dagMulCount ≤ oneSub.1.dagMulCount + 2 * Nat.log 2 m ∧
    bm.1.dagSmulCount = oneSub.1.dagSmulCount ∧ bm.1.dagAddCount = oneSub.1.dagAddCount at h2
  dsimp only; rw [allocAdd_eq, dagMulCount_pushGate, dagSmulCount_pushGate, dagAddCount_pushGate]
  simp only [DagGate.isMul_add, DagGate.isSmul_add, DagGate.isAdd_add, Bool.false_eq_true,
    ↓reduceIte, Nat.add_zero]
  exact ⟨by omega, by omega, by omega⟩

/-- One iteration step `compStep d m` in a shared `DagState`, sharing `a ^ m` between numerator
and denominator. -/
def compStepDAG {ι : Type*} (S : DagState ℝ ι) (d m w : ℕ) : DagState ℝ ι × ℕ :=
  let st := compStepSum S m w
  let inv := goldschmidtDAG st.1 st.2.2 d
  inv.1.allocMul st.2.1 inv.2

/-- `compStepDAG` extends `S`. -/
theorem extends_compStepDAG {ι : Type*} (S : DagState ℝ ι) (d m w : ℕ) :
    S.Extends (compStepDAG S d m w).1 := by
  rw [compStepDAG]
  exact (extends_compStepSum S m w).trans
    ((extends_goldschmidtDAG _ _ d).trans (extends_allocMul _ _ _))

/-- Output-wire bound for `compStepDAG`. -/
theorem wire_lt_compStepDAG {ι : Type*} (S : DagState ℝ ι) (d m : ℕ) {w : ℕ}
    (_ : w < S.gates.length) :
    (compStepDAG S d m w).2 < (compStepDAG S d m w).1.gates.length := by
  rw [compStepDAG]
  exact allocMul_wire_lt _ _ _

/-- Well-formedness preservation for `compStepDAG`. -/
theorem wf_compStepDAG {ι : Type*} {S : DagState ℝ ι} (hS : S.Wf) (d m : ℕ) {w : ℕ}
    (hw : w < S.gates.length) : (compStepDAG S d m w).1.Wf := by
  rw [compStepDAG]
  obtain ⟨h1Lt, h2Lt, hwf, _⟩ := compStepSum_spec S m hw
  exact wf_allocMul (wf_goldschmidtDAG (hwf hS) h2Lt d)
    (lt_of_lt_of_le h1Lt (extends_goldschmidtDAG _ _ d).length_le)
    (wire_lt_goldschmidtDAG h2Lt d)

/-- Plaintext evaluation of `compStepDAG` yields `compStep d m (S.evalWire x w)`. -/
theorem evalWire_compStepDAG {ι : Type*} (S : DagState ℝ ι) (d m : ℕ) {w : ℕ}
    (hw : w < S.gates.length) (x : ι → ℝ) :
    (compStepDAG S d m w).1.evalWire x (compStepDAG S d m w).2 = compStep d m (S.evalWire x w) := by
  rw [compStepDAG, compStep_apply]
  obtain ⟨h1Lt, h2Lt, _, hev, _⟩ := compStepSum_spec S m hw
  obtain ⟨h1Ev, h2Ev⟩ := hev x
  have hinvEv : (goldschmidtDAG (compStepSum S m w).1 (compStepSum S m w).2.2 d).1.evalWire x
      (goldschmidtDAG (compStepSum S m w).1 (compStepSum S m w).2.2 d).2 =
      goldschmidtInv (S.evalWire x w ^ m + (1 - S.evalWire x w) ^ m) d :=
    (evalWire_goldschmidtDAG _ h2Lt d x).trans (by rw [h2Ev])
  have h1Inv : (goldschmidtDAG (compStepSum S m w).1 (compStepSum S m w).2.2 d).1.evalWire x
      (compStepSum S m w).2.1 = S.evalWire x w ^ m :=
    (evalWire_of_extends (extends_goldschmidtDAG _ _ d) x h1Lt).trans h1Ev
  rw [allocMul_eq, evalWire_pushGate_self, DagGate.eval_mul, h1Inv, hinvEv]

/-- Exact wire depth and maximum gate depth of `compStepDAG` for `1 ≤ m`. -/
theorem depth_compStepDAG {ι : Type*} (S : DagState ℝ ι) (d : ℕ) {m : ℕ} (hm : 1 ≤ m) {w : ℕ}
    (hw : w < S.gates.length) :
    (compStepDAG S d m w).1.wireDepth (compStepDAG S d m w).2 =
        S.wireDepth w + Nat.clog 2 m + goldDepth d + 1 ∧
      (compStepDAG S d m w).1.maxGateDepth =
        max S.maxGateDepth (S.wireDepth w + Nat.clog 2 m + goldDepth d + 1) := by
  rw [compStepDAG]
  obtain ⟨h1Lt, h2Lt, _, _, hD⟩ := compStepSum_spec S m hw
  obtain ⟨h1D, h2D, hMax⟩ := hD hm
  have hinvD : (goldschmidtDAG (compStepSum S m w).1 (compStepSum S m w).2.2 d).1.wireDepth
      (goldschmidtDAG (compStepSum S m w).1 (compStepSum S m w).2.2 d).2 =
      S.wireDepth w + Nat.clog 2 m + goldDepth d :=
    (wireDepth_goldschmidtDAG _ h2Lt d).trans (by rw [h2D])
  have hinvMax : (goldschmidtDAG (compStepSum S m w).1 (compStepSum S m w).2.2 d).1.maxGateDepth =
      max S.maxGateDepth (S.wireDepth w + Nat.clog 2 m + goldDepth d) := by
    rw [maxGateDepth_goldschmidtDAG _ h2Lt d, h2D, hMax]; omega
  have h1InvD : (goldschmidtDAG (compStepSum S m w).1 (compStepSum S m w).2.2 d).1.wireDepth
      (compStepSum S m w).2.1 = S.wireDepth w + Nat.clog 2 m :=
    (wireDepth_of_extends (extends_goldschmidtDAG _ _ d) h1Lt).trans h1D
  refine ⟨?_, ?_⟩
  · rw [allocMul_eq, wireDepth_pushGate_self, DagGate.depth_mul, h1InvD, hinvD,
      max_eq_right (Nat.le_add_right _ _)]
  · rw [allocMul_eq, maxGateDepth_pushGate, DagGate.depth_mul, h1InvD, hinvD, hinvMax]; omega

/-- Gate count bounds for `compStepDAG` when `1 ≤ m`. -/
theorem counts_compStepDAG {ι : Type*} (S : DagState ℝ ι) (d : ℕ) {m : ℕ} (hm : 1 ≤ m) (w : ℕ) :
    (compStepDAG S d m w).1.dagMulCount ≤ S.dagMulCount + (4 * Nat.log 2 m + 2 * d + 1) ∧
      (compStepDAG S d m w).1.dagSmulCount = S.dagSmulCount ∧
      (compStepDAG S d m w).1.dagAddCount = S.dagAddCount + (d + 4) := by
  rw [compStepDAG]
  obtain ⟨hmS, hsS, haS⟩ := counts_compStepSum S hm w
  obtain ⟨hmG, hsG, haG⟩ := counts_goldschmidtDAG (compStepSum S m w).1 (compStepSum S m w).2.2 d
  rw [allocMul_eq, dagMulCount_pushGate, dagSmulCount_pushGate, dagAddCount_pushGate]
  simp only [DagGate.isMul_mul, DagGate.isSmul_mul, DagGate.isAdd_mul, Bool.false_eq_true,
    ↓reduceIte, Nat.add_zero]
  exact ⟨by omega, by omega, by omega⟩

private noncomputable def compInitAvgDAG {ι : Type*} (S : DagState ℝ ι) (wa wb : ℕ) :
    DagState ℝ ι × ℕ × ℕ :=
  let halfA := S.allocSmul (1 / 2) wa
  let sumAB := halfA.1.allocAdd wa wb
  let avg := sumAB.1.allocSmul (1 / 2) sumAB.2
  (avg.1, halfA.2, avg.2)

private lemma extends_compInitAvgDAG {ι : Type*} (S : DagState ℝ ι) (wa wb : ℕ) :
    S.Extends (compInitAvgDAG S wa wb).1 := by
  rw [compInitAvgDAG]
  exact (extends_allocSmul _ _ _).trans ((extends_allocAdd _ _ _).trans (extends_allocSmul _ _ _))

private lemma counts_compInitAvgDAG {ι : Type*} (S : DagState ℝ ι) (wa wb : ℕ) :
    (compInitAvgDAG S wa wb).1.dagMulCount = S.dagMulCount ∧
      (compInitAvgDAG S wa wb).1.dagSmulCount = S.dagSmulCount + 2 ∧
      (compInitAvgDAG S wa wb).1.dagAddCount = S.dagAddCount + 1 := by
  rw [compInitAvgDAG]; simp [Nat.add_assoc]

private lemma compInitAvgDAG_spec {ι : Type*} (S : DagState ℝ ι) {wa wb : ℕ}
    (hwa : wa < S.gates.length) (hwb : wb < S.gates.length) :
    let st := compInitAvgDAG S wa wb
    st.2.1 < st.1.gates.length ∧ st.2.2 < st.1.gates.length ∧ (S.Wf → st.1.Wf) ∧
      (∀ x, st.1.evalWire x st.2.1 = S.evalWire x wa / 2 ∧
        st.1.evalWire x st.2.2 = (S.evalWire x wa + S.evalWire x wb) / 2) ∧
      st.1.wireDepth st.2.1 = S.wireDepth wa ∧
      st.1.wireDepth st.2.2 = max (S.wireDepth wa) (S.wireDepth wb) ∧
      st.1.maxGateDepth = S.maxGateDepth := by
  rw [compInitAvgDAG]
  set halfA := S.allocSmul (1 / 2) wa
  set sumAB := halfA.1.allocAdd wa wb
  set avg := sumAB.1.allocSmul (1 / 2) sumAB.2
  have hhLt : halfA.2 < halfA.1.gates.length := allocSmul_wire_lt S _ wa
  have hExt_ha : halfA.1.Extends avg.1 :=
    (extends_allocAdd _ _ _).trans (extends_allocSmul _ _ _)
  have hhLtAvg : halfA.2 < avg.1.gates.length := lt_of_lt_of_le hhLt hExt_ha.length_le
  have hwa' : wa < halfA.1.gates.length := lt_of_lt_of_le hwa (extends_allocSmul _ _ _).length_le
  have hwb' : wb < halfA.1.gates.length := lt_of_lt_of_le hwb (extends_allocSmul _ _ _).length_le
  refine ⟨hhLtAvg, allocSmul_wire_lt _ _ _, fun hS ↦ ?_, fun x ↦ ?_, ?_, ?_, ?_⟩
  · exact wf_allocSmul (wf_allocAdd (wf_allocSmul hS _ hwa) hwa' hwb') _ (allocAdd_wire_lt _ _ _)
  · have hhEv : halfA.1.evalWire x halfA.2 = S.evalWire x wa / 2 := by
      dsimp [halfA]; rw [allocSmul_eq, evalWire_pushGate_self, DagGate.eval_smul]; ring
    have hsumEv : sumAB.1.evalWire x sumAB.2 = S.evalWire x wa + S.evalWire x wb := by
      dsimp [sumAB]; rw [allocAdd_eq, evalWire_pushGate_self, DagGate.eval_add,
        evalWire_of_extends (extends_allocSmul S _ wa) x hwa,
        evalWire_of_extends (extends_allocSmul S _ wa) x hwb]
    refine ⟨(evalWire_of_extends hExt_ha x hhLt).trans hhEv, ?_⟩
    dsimp [avg]; rw [allocSmul_eq, evalWire_pushGate_self, DagGate.eval_smul, hsumEv]; ring
  · have hhD : halfA.1.wireDepth halfA.2 = S.wireDepth wa := by
      dsimp [halfA]; rw [allocSmul_eq, wireDepth_pushGate_self, DagGate.depth_smul]
    exact (wireDepth_of_extends hExt_ha hhLt).trans hhD
  · have hsumD : sumAB.1.wireDepth sumAB.2 = max (S.wireDepth wa) (S.wireDepth wb) := by
      dsimp [sumAB]; rw [allocAdd_eq, wireDepth_pushGate_self, DagGate.depth_add,
        wireDepth_of_extends (extends_allocSmul S _ wa) hwa,
        wireDepth_of_extends (extends_allocSmul S _ wa) hwb]
    dsimp [avg]; rw [allocSmul_eq, wireDepth_pushGate_self, DagGate.depth_smul, hsumD]
  · have ha := S.wireDepth_le_maxGateDepth wa; have hb := S.wireDepth_le_maxGateDepth wb
    have hhMax : halfA.1.maxGateDepth = S.maxGateDepth := by
      dsimp [halfA]; rw [allocSmul_eq, maxGateDepth_pushGate, DagGate.depth_smul]; omega
    have hsumMax : sumAB.1.maxGateDepth = S.maxGateDepth := by
      dsimp [sumAB]; rw [allocAdd_eq, maxGateDepth_pushGate, DagGate.depth_add,
        wireDepth_of_extends (extends_allocSmul S _ wa) hwa,
        wireDepth_of_extends (extends_allocSmul S _ wa) hwb, hhMax]
      omega
    have hsumD : sumAB.1.wireDepth sumAB.2 = max (S.wireDepth wa) (S.wireDepth wb) := by
      dsimp [sumAB]; rw [allocAdd_eq, wireDepth_pushGate_self, DagGate.depth_add,
        wireDepth_of_extends (extends_allocSmul S _ wa) hwa,
        wireDepth_of_extends (extends_allocSmul S _ wa) hwb]
    dsimp [avg]; rw [allocSmul_eq, maxGateDepth_pushGate, DagGate.depth_smul, hsumD, hsumMax]
    omega

private noncomputable def compInitDAG {ι : Type*} (S : DagState ℝ ι) (wa wb d' : ℕ) :
    DagState ℝ ι × ℕ :=
  let pre := compInitAvgDAG S wa wb
  let inv0 := goldschmidtDAG pre.1 pre.2.2 d'
  inv0.1.allocMul pre.2.1 inv0.2

private lemma extends_compInitDAG {ι : Type*} (S : DagState ℝ ι) (wa wb d' : ℕ) :
    S.Extends (compInitDAG S wa wb d').1 := by
  rw [compInitDAG]
  exact (extends_compInitAvgDAG _ _ _).trans
    ((extends_goldschmidtDAG _ _ _).trans (extends_allocMul _ _ _))

private lemma wire_lt_compInitDAG {ι : Type*} (S : DagState ℝ ι) (wa wb d' : ℕ) :
    (compInitDAG S wa wb d').2 < (compInitDAG S wa wb d').1.gates.length := by
  rw [compInitDAG]; exact allocMul_wire_lt _ _ _

private lemma compInitDAG_spec {ι : Type*} (S : DagState ℝ ι) {wa wb : ℕ}
    (hwa : wa < S.gates.length) (hwb : wb < S.gates.length) (d' : ℕ) :
    let res := compInitDAG S wa wb d'
    (S.Wf → res.1.Wf) ∧
      (∀ x, res.1.evalWire x res.2 =
        S.evalWire x wa / 2 * goldschmidtInv ((S.evalWire x wa + S.evalWire x wb) / 2) d') ∧
      res.1.wireDepth res.2 = max (S.wireDepth wa) (S.wireDepth wb) + (goldDepth d' + 1) ∧
      res.1.maxGateDepth =
        max S.maxGateDepth (max (S.wireDepth wa) (S.wireDepth wb) + (goldDepth d' + 1)) := by
  rw [compInitDAG]
  obtain ⟨h1Lt, h2Lt, hwf, hev, h1D, h2D, hMax⟩ := compInitAvgDAG_spec S hwa hwb
  set pre := compInitAvgDAG S wa wb
  set inv0 := goldschmidtDAG pre.1 pre.2.2 d'
  have hinvLt : inv0.2 < inv0.1.gates.length := wire_lt_goldschmidtDAG h2Lt d'
  have h1Lt' : pre.2.1 < inv0.1.gates.length :=
    lt_of_lt_of_le h1Lt (extends_goldschmidtDAG _ _ d').length_le
  have h1D' : inv0.1.wireDepth pre.2.1 = S.wireDepth wa :=
    (wireDepth_of_extends (extends_goldschmidtDAG _ _ d') h1Lt).trans h1D
  have hinvD := depth_goldschmidtDAG pre.1 h2Lt d'
  change inv0.1.wireDepth inv0.2 = pre.1.wireDepth pre.2.2 + goldDepth d' ∧
    inv0.1.maxGateDepth = max pre.1.maxGateDepth (pre.1.wireDepth pre.2.2 + goldDepth d') at hinvD
  refine ⟨fun hS ↦ wf_allocMul (wf_goldschmidtDAG (hwf hS) h2Lt d') h1Lt' hinvLt, fun x ↦ ?_,
    ?_, ?_⟩
  · have h1Ev : inv0.1.evalWire x pre.2.1 = S.evalWire x wa / 2 :=
      (evalWire_of_extends (extends_goldschmidtDAG _ _ d') x h1Lt).trans (hev x).1
    have hinvEv : inv0.1.evalWire x inv0.2 =
        goldschmidtInv ((S.evalWire x wa + S.evalWire x wb) / 2) d' :=
      (evalWire_goldschmidtDAG pre.1 h2Lt d' x).trans (by rw [(hev x).2])
    rw [allocMul_eq, evalWire_pushGate_self, DagGate.eval_mul, h1Ev, hinvEv]
  · rw [allocMul_eq, wireDepth_pushGate_self, DagGate.depth_mul, h1D', hinvD.1, h2D]
    rw [max_eq_right (le_trans (le_max_left _ _) (Nat.le_add_right _ _))]; omega
  · rw [allocMul_eq, maxGateDepth_pushGate, DagGate.depth_mul, h1D', hinvD.1, hinvD.2, h2D, hMax]
    omega

private lemma counts_compInitDAG {ι : Type*} (S : DagState ℝ ι) (wa wb d' : ℕ) :
    (compInitDAG S wa wb d').1.dagMulCount = S.dagMulCount + (2 * d' + 1) ∧
      (compInitDAG S wa wb d').1.dagSmulCount = S.dagSmulCount + 2 ∧
      (compInitDAG S wa wb d').1.dagAddCount = S.dagAddCount + (3 + d') := by
  rw [compInitDAG]
  obtain ⟨hm0, hs0, ha0⟩ := counts_compInitAvgDAG S wa wb
  obtain ⟨hmG, hsG, haG⟩ :=
    counts_goldschmidtDAG (compInitAvgDAG S wa wb).1 (compInitAvgDAG S wa wb).2.2 d'
  rw [allocMul_eq, dagMulCount_pushGate, dagSmulCount_pushGate, dagAddCount_pushGate]
  simp only [DagGate.isMul_mul, DagGate.isSmul_mul, DagGate.isAdd_mul, Bool.false_eq_true,
    ↓reduceIte, Nat.add_zero]
  omega

/-- Full Cheon comparison DAG `compApprox (eval wa) (eval wb) d d' m t` in a shared `DagState`. -/
noncomputable def compApproxDAG {ι : Type*} (S : DagState ℝ ι) (wa wb d d' m t : ℕ) :
    DagState ℝ ι × ℕ :=
  Nat.iterate (fun p ↦ compStepDAG p.1 d m p.2) t (compInitDAG S wa wb d')

/-- `compApproxDAG` extends `S`. -/
theorem extends_compApproxDAG {ι : Type*} (S : DagState ℝ ι) (wa wb d d' m t : ℕ) :
    S.Extends (compApproxDAG S wa wb d d' m t).1 := by
  rw [compApproxDAG]
  have hiter : ∀ k (st : DagState ℝ ι × ℕ),
      st.1.Extends (Nat.iterate (fun p ↦ compStepDAG p.1 d m p.2) k st).1 := by
    intro k st; induction k with
    | zero => exact Extends.refl st.1
    | succ q ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (extends_compStepDAG _ _ _ _)
  exact (extends_compInitDAG S wa wb d').trans (hiter t _)

private lemma iterate_compStepDAG_meta {ι : Type*} (d m : ℕ) :
    ∀ t (st : DagState ℝ ι × ℕ), st.2 < st.1.gates.length →
      (Nat.iterate (fun p ↦ compStepDAG p.1 d m p.2) t st).2 <
          (Nat.iterate (fun p ↦ compStepDAG p.1 d m p.2) t st).1.gates.length ∧
        (st.1.Wf → (Nat.iterate (fun p ↦ compStepDAG p.1 d m p.2) t st).1.Wf) := by
  intro t; induction t with
  | zero => intro st hw; exact ⟨hw, fun h ↦ h⟩
  | succ k ih =>
    intro st hw
    obtain ⟨ihlt, ihwf⟩ := ih st hw
    rw [Function.iterate_succ_apply']
    exact ⟨wire_lt_compStepDAG _ _ _ ihlt, fun h ↦ wf_compStepDAG (ihwf h) d m ihlt⟩

/-- Wire bound for `compApproxDAG`. -/
theorem wire_lt_compApproxDAG {ι : Type*} (S : DagState ℝ ι) {wa wb : ℕ}
    (_ : wa < S.gates.length) (_ : wb < S.gates.length) (d d' m t : ℕ) :
    (compApproxDAG S wa wb d d' m t).2 < (compApproxDAG S wa wb d d' m t).1.gates.length :=
  (iterate_compStepDAG_meta d m t _ (wire_lt_compInitDAG S wa wb d')).1

/-- Well-formedness preservation for `compApproxDAG`. -/
theorem wf_compApproxDAG {ι : Type*} {S : DagState ℝ ι} (hS : S.Wf) {wa wb : ℕ}
    (hwa : wa < S.gates.length) (hwb : wb < S.gates.length) (d d' m t : ℕ) :
    (compApproxDAG S wa wb d d' m t).1.Wf :=
  (iterate_compStepDAG_meta d m t _ (wire_lt_compInitDAG S wa wb d')).2
    ((compInitDAG_spec S hwa hwb d').1 hS)

/-- Plaintext evaluation of `compApproxDAG` yields
`compApprox (S.evalWire x wa) (S.evalWire x wb) d d' m t`. -/
theorem evalWire_compApproxDAG {ι : Type*} (S : DagState ℝ ι) {wa wb : ℕ}
    (hwa : wa < S.gates.length) (hwb : wb < S.gates.length) (d d' m t : ℕ) (x : ι → ℝ) :
    (compApproxDAG S wa wb d d' m t).1.evalWire x (compApproxDAG S wa wb d d' m t).2 =
      compApprox (S.evalWire x wa) (S.evalWire x wb) d d' m t := by
  rw [compApproxDAG, compApprox_apply]
  induction t with
  | zero => exact ((compInitDAG_spec S hwa hwb d').2.1 x).trans (by simp [div_eq_inv_mul])
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hlt := (iterate_compStepDAG_meta d m k _ (wire_lt_compInitDAG S wa wb d')).1
    exact (evalWire_compStepDAG _ d m hlt x).trans (by rw [ih])

/-- Exact wire depth and maximum gate depth of `compApproxDAG` for `1 ≤ m`. -/
theorem depth_compApproxDAG {ι : Type*} (S : DagState ℝ ι) {wa wb : ℕ}
    (hwa : wa < S.gates.length) (hwb : wb < S.gates.length) (d d' : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (t : ℕ) :
    (compApproxDAG S wa wb d d' m t).1.wireDepth (compApproxDAG S wa wb d d' m t).2 =
        max (S.wireDepth wa) (S.wireDepth wb) + compDepth d d' m t ∧
      (compApproxDAG S wa wb d d' m t).1.maxGateDepth =
        max S.maxGateDepth (max (S.wireDepth wa) (S.wireDepth wb) + compDepth d d' m t) := by
  rw [compApproxDAG, compDepth_def]
  induction t with
  | zero => simpa using (compInitDAG_spec S hwa hwb d').2.2
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [Function.iterate_succ_apply']
    have hlt := (iterate_compStepDAG_meta d m k _ (wire_lt_compInitDAG S wa wb d')).1
    obtain ⟨hd, hmax⟩ := depth_compStepDAG _ d hm hlt
    rw [ih1] at hd hmax
    rw [ih2] at hmax
    refine ⟨by rw [hd, Nat.succ_mul]; omega, by rw [hmax, Nat.succ_mul]; omega⟩

/-- Gate count bounds for `compApproxDAG` when `1 ≤ m`. -/
theorem counts_compApproxDAG {ι : Type*} (S : DagState ℝ ι) (wa wb d d' : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (t : ℕ) :
    (compApproxDAG S wa wb d d' m t).1.dagMulCount ≤
        S.dagMulCount + (2 * d' + 1 + t * (4 * Nat.log 2 m + 2 * d + 1)) ∧
      (compApproxDAG S wa wb d d' m t).1.dagSmulCount = S.dagSmulCount + 2 ∧
      (compApproxDAG S wa wb d d' m t).1.dagAddCount = S.dagAddCount + (3 + d' + t * (d + 4)) := by
  rw [compApproxDAG]
  induction t with
  | zero =>
    obtain ⟨hm0, hs0, ha0⟩ := counts_compInitDAG S wa wb d'
    exact ⟨by simpa using le_of_eq hm0, by simpa using hs0, by simpa using ha0⟩
  | succ k ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    rw [Function.iterate_succ_apply']
    set st := Nat.iterate (fun p ↦ compStepDAG p.1 d m p.2) k (compInitDAG S wa wb d')
    obtain ⟨c1, c2, c3⟩ := counts_compStepDAG st.1 d hm st.2
    refine ⟨?_, by omega, ?_⟩
    · rw [Nat.add_one_mul k]; omega
    · rw [Nat.add_one_mul k]; omega

/-- Total operation count bound for `compApproxDAG` (`O(d' + t (d + log m))`, `main.tex:926`). -/
theorem opCount_compApproxDAG {ι : Type*} (S : DagState ℝ ι) (wa wb d d' : ℕ) {m : ℕ} (hm : 1 ≤ m)
    (t : ℕ) :
    (compApproxDAG S wa wb d d' m t).1.dagOpCount ≤
      S.dagOpCount + (3 * d' + 6 + t * (3 * d + 4 * Nat.log 2 m + 5)) := by
  obtain ⟨c1, c2, c3⟩ := counts_compApproxDAG S wa wb d d' hm t
  rw [dagOpCount_def, dagOpCount_def]
  have hmul : t * (4 * Nat.log 2 m + 2 * d + 1) + t * (d + 4) =
      t * (3 * d + 4 * Nat.log 2 m + 5) := by ring
  omega

end CompDAG

/-! ### `LowComp` (`Algorithm 5`) in Shared `DagState` -/

section LowCompDAG

/-- Transformation `transTC n x = 1 / 2 + x / n ^ 2` in a shared `DagState`. -/
noncomputable def transTCDAG {ι : Type*} (S : DagState ℝ ι) (n w : ℕ) : DagState ℝ ι × ℕ :=
  let s := S.allocSmul (((n : ℝ) ^ 2)⁻¹) w
  let c := s.1.allocConst (1 / 2)
  c.1.allocAdd c.2 s.2

private lemma extends_transTCDAG {ι : Type*} (S : DagState ℝ ι) (n w : ℕ) :
    S.Extends (transTCDAG S n w).1 := by
  rw [transTCDAG]
  exact (extends_allocSmul _ _ _).trans ((extends_allocConst _ _).trans (extends_allocAdd _ _ _))

private lemma counts_transTCDAG {ι : Type*} (S : DagState ℝ ι) (n w : ℕ) :
    (transTCDAG S n w).1.dagMulCount = S.dagMulCount ∧
      (transTCDAG S n w).1.dagSmulCount = S.dagSmulCount + 1 ∧
      (transTCDAG S n w).1.dagAddCount = S.dagAddCount + 1 := by
  simp [transTCDAG]

private lemma transTCDAG_spec {ι : Type*} (S : DagState ℝ ι) (n : ℕ) {w : ℕ}
    (hw : w < S.gates.length) :
    S.Extends (transTCDAG S n w).1 ∧
      (transTCDAG S n w).2 < (transTCDAG S n w).1.gates.length ∧
      (S.Wf → (transTCDAG S n w).1.Wf) ∧
      (∀ x, (transTCDAG S n w).1.evalWire x (transTCDAG S n w).2 =
        transTC n (S.evalWire x w)) ∧
      (transTCDAG S n w).1.wireDepth (transTCDAG S n w).2 = S.wireDepth w ∧
      (transTCDAG S n w).1.maxGateDepth = S.maxGateDepth := by
  rw [transTCDAG]
  set s := S.allocSmul (((n : ℝ) ^ 2)⁻¹) w
  set c := s.1.allocConst (1 / 2)
  have hsLt : s.2 < s.1.gates.length := allocSmul_wire_lt _ _ _
  have hsEv : ∀ x, c.1.evalWire x s.2 = ((n : ℝ) ^ 2)⁻¹ * S.evalWire x w := fun x ↦ by
    rw [evalWire_of_extends (extends_allocConst s.1 _) x hsLt]
    dsimp [s]; rw [allocSmul_eq, evalWire_pushGate_self, DagGate.eval_smul]
  have hsD : c.1.wireDepth s.2 = S.wireDepth w := by
    rw [wireDepth_of_extends (extends_allocConst s.1 _) hsLt]
    dsimp [s]; rw [allocSmul_eq, wireDepth_pushGate_self, DagGate.depth_smul]
  have hle := S.wireDepth_le_maxGateDepth w
  have hcMax : c.1.maxGateDepth = S.maxGateDepth := by
    dsimp [c, s]; simp only [allocConst_eq, allocSmul_eq, maxGateDepth_pushGate,
      DagGate.depth_const, DagGate.depth_smul]; omega
  refine ⟨(extends_allocSmul _ _ _).trans ((extends_allocConst _ _).trans
      (extends_allocAdd _ _ _)), allocAdd_wire_lt _ _ _, fun hS ↦ wf_allocAdd
      (wf_allocConst (wf_allocSmul hS _ hw) _) (allocConst_wire_lt _ _)
      (lt_of_lt_of_le hsLt (extends_allocConst _ _).length_le), fun x ↦ ?_, ?_, ?_⟩
  · rw [allocAdd_eq, evalWire_pushGate_self, DagGate.eval_add, hsEv, transTC_eq]
    dsimp [c]; simp [div_eq_inv_mul, mul_comm]
  · rw [allocAdd_eq, wireDepth_pushGate_self, DagGate.depth_add, hsD]
    dsimp [c]; simp
  · rw [allocAdd_eq, maxGateDepth_pushGate, DagGate.depth_add, hsD, hcMax]
    dsimp [c]; simp only [allocConst_eq, wireDepth_pushGate_self, DagGate.depth_const,
      Nat.zero_max]; omega

private noncomputable def lowCompApproxPre {ι : Type*} (S : DagState ℝ ι) (n wLx wLy : ℕ)
    (ϕ : ℝ) : DagState ℝ ι × ℕ × ℕ :=
  let diff := S.allocSub wLx wLy
  let diffSq := diff.1.allocMul diff.2 diff.2
  let cphi := diffSq.1.allocConst (ϕ ^ 2)
  let tcPhi := transTCDAG cphi.1 n cphi.2
  let tcDiff := transTCDAG tcPhi.1 n diffSq.2
  (tcDiff.1, tcPhi.2, tcDiff.2)

private lemma extends_lowCompApproxPre {ι : Type*} (S : DagState ℝ ι) (n wLx wLy : ℕ)
    (ϕ : ℝ) : S.Extends (lowCompApproxPre S n wLx wLy ϕ).1 := by
  rw [lowCompApproxPre]
  exact (extends_allocSub _ _ _).trans ((extends_allocMul _ _ _).trans
    ((extends_allocConst _ _).trans ((extends_transTCDAG _ _ _).trans
      (extends_transTCDAG _ _ _))))

private lemma counts_lowCompApproxPre {ι : Type*} (S : DagState ℝ ι) (n wLx wLy : ℕ) (ϕ : ℝ) :
    (lowCompApproxPre S n wLx wLy ϕ).1.dagMulCount = S.dagMulCount + 1 ∧
      (lowCompApproxPre S n wLx wLy ϕ).1.dagSmulCount = S.dagSmulCount + 2 ∧
      (lowCompApproxPre S n wLx wLy ϕ).1.dagAddCount = S.dagAddCount + 3 := by
  rw [lowCompApproxPre]
  set diff := S.allocSub wLx wLy
  set diffSq := diff.1.allocMul diff.2 diff.2
  set cphi := diffSq.1.allocConst (ϕ ^ 2)
  set tcPhi := transTCDAG cphi.1 n cphi.2
  have hc0 : cphi.1.dagMulCount = S.dagMulCount + 1 ∧ cphi.1.dagSmulCount = S.dagSmulCount ∧
      cphi.1.dagAddCount = S.dagAddCount + 1 := by simp [cphi, diffSq, diff]
  have h1 := counts_transTCDAG cphi.1 n cphi.2
  change tcPhi.1.dagMulCount = cphi.1.dagMulCount ∧
    tcPhi.1.dagSmulCount = cphi.1.dagSmulCount + 1 ∧
    tcPhi.1.dagAddCount = cphi.1.dagAddCount + 1 at h1
  have h2 := counts_transTCDAG tcPhi.1 n diffSq.2
  dsimp only
  omega

private lemma lowCompApproxPre_spec {ι : Type*} (S : DagState ℝ ι) (n : ℕ) {wLx wLy : ℕ}
    (hwx : wLx < S.gates.length) (hwy : wLy < S.gates.length) (ϕ : ℝ) :
    let pre := lowCompApproxPre S n wLx wLy ϕ
    pre.2.1 < pre.1.gates.length ∧ pre.2.2 < pre.1.gates.length ∧ (S.Wf → pre.1.Wf) ∧
      (∀ x, pre.1.evalWire x pre.2.1 = transTC n (ϕ ^ 2) ∧
        pre.1.evalWire x pre.2.2 = transTC n ((S.evalWire x wLx - S.evalWire x wLy) ^ 2)) ∧
      pre.1.wireDepth pre.2.1 = 0 ∧
      pre.1.wireDepth pre.2.2 = max (S.wireDepth wLx) (S.wireDepth wLy) + 1 ∧
      pre.1.maxGateDepth = max S.maxGateDepth (max (S.wireDepth wLx) (S.wireDepth wLy) + 1) := by
  rw [lowCompApproxPre]
  set diff := S.allocSub wLx wLy
  set diffSq := diff.1.allocMul diff.2 diff.2
  set cphi := diffSq.1.allocConst (ϕ ^ 2)
  set tcPhi := transTCDAG cphi.1 n cphi.2
  set tcDiff := transTCDAG tcPhi.1 n diffSq.2
  have hsqLt0 : diffSq.2 < diffSq.1.gates.length := allocMul_wire_lt _ _ _
  have hsqLt : diffSq.2 < cphi.1.gates.length :=
    lt_of_lt_of_le hsqLt0 (extends_allocConst _ _).length_le
  have h1 := transTCDAG_spec cphi.1 n (allocConst_wire_lt _ _)
  have hsqLt' : diffSq.2 < tcPhi.1.gates.length := lt_of_lt_of_le hsqLt h1.1.length_le
  have h2 := transTCDAG_spec tcPhi.1 n hsqLt'
  have hphiLt : tcPhi.2 < tcDiff.1.gates.length := lt_of_lt_of_le h1.2.1 h2.1.length_le
  have hcphiD : cphi.1.wireDepth cphi.2 = 0 := by
    dsimp [cphi]; rw [allocConst_eq, wireDepth_pushGate_self, DagGate.depth_const]
  have hdiffD : diff.1.wireDepth diff.2 = max (S.wireDepth wLx) (S.wireDepth wLy) := by
    dsimp [diff]; rw [allocSub_eq, wireDepth_pushGate_self, DagGate.depth_sub]
  have hdiffMax : diff.1.maxGateDepth = S.maxGateDepth := by
    have ha := S.wireDepth_le_maxGateDepth wLx; have hb := S.wireDepth_le_maxGateDepth wLy
    dsimp [diff]; rw [allocSub_eq, maxGateDepth_pushGate, DagGate.depth_sub]; omega
  have hsqD0 : diffSq.1.wireDepth diffSq.2 = max (S.wireDepth wLx) (S.wireDepth wLy) + 1 := by
    dsimp [diffSq]; rw [allocMul_eq, wireDepth_pushGate_self, DagGate.depth_mul, hdiffD, max_self]
  have hsqMax0 : diffSq.1.maxGateDepth =
      max S.maxGateDepth (max (S.wireDepth wLx) (S.wireDepth wLy) + 1) := by
    dsimp [diffSq]
    rw [allocMul_eq, maxGateDepth_pushGate, DagGate.depth_mul, hdiffD, max_self, hdiffMax]; omega
  have hcphiMax : cphi.1.maxGateDepth =
      max S.maxGateDepth (max (S.wireDepth wLx) (S.wireDepth wLy) + 1) := by
    dsimp [cphi]; rw [allocConst_eq, maxGateDepth_pushGate, DagGate.depth_const, hsqMax0]; omega
  refine ⟨hphiLt, h2.2.1, fun hS ↦ ?_, fun x ↦ ?_, ?_, ?_, ?_⟩
  · have hwfD : diff.1.Wf := wf_allocSub hS hwx hwy
    have hwfSq : diffSq.1.Wf := wf_allocMul hwfD (allocSub_wire_lt _ _ _) (allocSub_wire_lt _ _ _)
    exact h2.2.2.1 (h1.2.2.1 (wf_allocConst hwfSq _))
  · have hdiffEv : diff.1.evalWire x diff.2 = S.evalWire x wLx - S.evalWire x wLy := by
      dsimp [diff]; rw [allocSub_eq, evalWire_pushGate_self, DagGate.eval_sub]
    have hsqEv0 : diffSq.1.evalWire x diffSq.2 = (S.evalWire x wLx - S.evalWire x wLy) ^ 2 := by
      dsimp [diffSq]; rw [allocMul_eq, evalWire_pushGate_self, DagGate.eval_mul, hdiffEv, sq]
    have hcphiEv : cphi.1.evalWire x cphi.2 = ϕ ^ 2 := by
      dsimp [cphi]; rw [allocConst_eq, evalWire_pushGate_self, DagGate.eval_const]
    exact ⟨by rw [evalWire_of_extends h2.1 x h1.2.1, h1.2.2.2.1 x, hcphiEv],
      by rw [h2.2.2.2.1 x, evalWire_of_extends h1.1 x hsqLt,
        evalWire_of_extends (extends_allocConst diffSq.1 _) x hsqLt0, hsqEv0]⟩
  · rw [wireDepth_of_extends h2.1 h1.2.1, h1.2.2.2.2.1, hcphiD]
  · rw [h2.2.2.2.2.1, wireDepth_of_extends h1.1 hsqLt,
      wireDepth_of_extends (extends_allocConst diffSq.1 _) hsqLt0, hsqD0]
  · rw [h2.2.2.2.2.2, h1.2.2.2.2.2, hcphiMax]

/-- Full `LowComp` comparison DAG `lowCompApprox n Lx Ly ϕ d d' m t` in a shared `DagState`,
sharing `diff = Lx - Ly` across the squaring `diff * diff`. -/
noncomputable def lowCompApproxDAG {ι : Type*} (S : DagState ℝ ι) (n wLx wLy : ℕ) (ϕ : ℝ)
    (d d' m t : ℕ) : DagState ℝ ι × ℕ :=
  let pre := lowCompApproxPre S n wLx wLy ϕ
  compApproxDAG pre.1 pre.2.1 pre.2.2 d d' m t

/-- `lowCompApproxDAG` extends `S`. -/
theorem extends_lowCompApproxDAG {ι : Type*} (S : DagState ℝ ι) (n wLx wLy : ℕ) (ϕ : ℝ)
    (d d' m t : ℕ) : S.Extends (lowCompApproxDAG S n wLx wLy ϕ d d' m t).1 := by
  rw [lowCompApproxDAG]
  exact (extends_lowCompApproxPre S n wLx wLy ϕ).trans (extends_compApproxDAG _ _ _ _ _ _ _)

/-- Well-formedness and output-wire bound for `lowCompApproxDAG`. -/
theorem wf_lt_lowCompApproxDAG {ι : Type*} (S : DagState ℝ ι) (n : ℕ) {wLx wLy : ℕ}
    (hwx : wLx < S.gates.length) (hwy : wLy < S.gates.length) (ϕ : ℝ) (d d' m t : ℕ) :
    (lowCompApproxDAG S n wLx wLy ϕ d d' m t).2 <
        (lowCompApproxDAG S n wLx wLy ϕ d d' m t).1.gates.length ∧
      (S.Wf → (lowCompApproxDAG S n wLx wLy ϕ d d' m t).1.Wf) := by
  rw [lowCompApproxDAG]
  obtain ⟨h1, h2, hwf, _⟩ := lowCompApproxPre_spec S n hwx hwy ϕ
  exact ⟨wire_lt_compApproxDAG _ h1 h2 d d' m t, fun hS ↦ wf_compApproxDAG (hwf hS) h1 h2 d d' m t⟩

/-- Plaintext evaluation of `lowCompApproxDAG`. -/
theorem evalWire_lowCompApproxDAG {ι : Type*} (S : DagState ℝ ι) (n : ℕ) {wLx wLy : ℕ}
    (hwx : wLx < S.gates.length) (hwy : wLy < S.gates.length) (ϕ : ℝ)
    (d d' m t : ℕ) (x : ι → ℝ) :
    (lowCompApproxDAG S n wLx wLy ϕ d d' m t).1.evalWire x
        (lowCompApproxDAG S n wLx wLy ϕ d d' m t).2 =
      lowCompApprox n (S.evalWire x wLx) (S.evalWire x wLy) ϕ d d' m t := by
  rw [lowCompApproxDAG, lowCompApprox_eq]
  obtain ⟨h1, h2, _, hev, _⟩ := lowCompApproxPre_spec S n hwx hwy ϕ
  rw [evalWire_compApproxDAG _ h1 h2 d d' m t x, (hev x).1, (hev x).2]

/-- Exact wire depth and maximum gate depth of `lowCompApproxDAG` for `1 ≤ m`. -/
theorem depth_lowCompApproxDAG {ι : Type*} (S : DagState ℝ ι) (n : ℕ) {wLx wLy : ℕ}
    (hwx : wLx < S.gates.length) (hwy : wLy < S.gates.length) (ϕ : ℝ)
    (d d' : ℕ) {m : ℕ} (hm : 1 ≤ m) (t : ℕ) :
    (lowCompApproxDAG S n wLx wLy ϕ d d' m t).1.wireDepth
        (lowCompApproxDAG S n wLx wLy ϕ d d' m t).2 =
        max (S.wireDepth wLx) (S.wireDepth wLy) + lowCompDepth d d' m t ∧
      (lowCompApproxDAG S n wLx wLy ϕ d d' m t).1.maxGateDepth =
        max S.maxGateDepth (max (S.wireDepth wLx) (S.wireDepth wLy) + lowCompDepth d d' m t) := by
  rw [lowCompApproxDAG, lowCompDepth_def]
  obtain ⟨h1, h2, _, _, hD1, hD2, hMax⟩ := lowCompApproxPre_spec S n hwx hwy ϕ
  have hcomp := depth_compApproxDAG (lowCompApproxPre S n wLx wLy ϕ).1 h1 h2 d d' hm t
  change (compApproxDAG _ _ _ d d' m t).1.wireDepth _ = _ ∧
    (compApproxDAG _ _ _ d d' m t).1.maxGateDepth = _ at hcomp
  rw [hD1, hD2, Nat.zero_max, hMax] at hcomp
  refine ⟨by rw [hcomp.1]; omega, by rw [hcomp.2]; omega⟩

/-- Gate count bounds for `lowCompApproxDAG` (`1 ≤ m`). -/
theorem counts_lowCompApproxDAG {ι : Type*} (S : DagState ℝ ι) (n wLx wLy : ℕ) (ϕ : ℝ)
    (d d' : ℕ) {m : ℕ} (hm : 1 ≤ m) (t : ℕ) :
    (lowCompApproxDAG S n wLx wLy ϕ d d' m t).1.dagMulCount ≤
        S.dagMulCount + (2 * d' + 2 + t * (4 * Nat.log 2 m + 2 * d + 1)) ∧
      (lowCompApproxDAG S n wLx wLy ϕ d d' m t).1.dagSmulCount = S.dagSmulCount + 4 ∧
      (lowCompApproxDAG S n wLx wLy ϕ d d' m t).1.dagAddCount =
        S.dagAddCount + (6 + d' + t * (d + 4)) := by
  rw [lowCompApproxDAG]
  obtain ⟨hM, hS, hA⟩ := counts_lowCompApproxPre S n wLx wLy ϕ
  obtain ⟨hmC, hsC, haC⟩ := counts_compApproxDAG (lowCompApproxPre S n wLx wLy ϕ).1
    (lowCompApproxPre S n wLx wLy ϕ).2.1 (lowCompApproxPre S n wLx wLy ϕ).2.2 d d' hm t
  omega

/-- Total operation count bound for `lowCompApproxDAG` (`O(d' + t (d + log m))`, `main.tex:1023`).
-/
theorem opCount_lowCompApproxDAG {ι : Type*} (S : DagState ℝ ι) (n wLx wLy : ℕ) (ϕ : ℝ)
    (d d' : ℕ) {m : ℕ} (hm : 1 ≤ m) (t : ℕ) :
    (lowCompApproxDAG S n wLx wLy ϕ d d' m t).1.dagOpCount ≤
      S.dagOpCount + (3 * d' + 12 + t * (3 * d + 4 * Nat.log 2 m + 5)) := by
  obtain ⟨c1, c2, c3⟩ := counts_lowCompApproxDAG S n wLx wLy ϕ d d' hm t
  rw [dagOpCount_def, dagOpCount_def]
  have hmul : t * (4 * Nat.log 2 m + 2 * d + 1) + t * (d + 4) =
      t * (3 * d + 4 * Nat.log 2 m + 5) := by ring
  omega

end LowCompDAG


end DagState

end

end Papers.arxiv_2307_01923

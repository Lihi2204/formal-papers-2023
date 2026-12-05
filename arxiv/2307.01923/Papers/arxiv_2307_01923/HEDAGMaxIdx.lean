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
# Shared-Wire Arithmetic DAG Realization of `MaxIdx` (`Algorithm 2`)

This module compiles Algorithm 2 (`MaxIdx`, sharing the normalization inverse wire across all
`n - 1` coordinates and computing each `b_j ^ m` once per step) into shared-wire `DagState ℝ ι`
builders (`maxIdxInitDAG`, `maxIdxStepDAG`, `maxIdxApproxDAG`) and proves plaintext evaluation,
well-formedness, monotonic extension, exact depth `+ maxIdxDepth`, and explicit
`O(n + d' + t (d + n log m))` gate-count bounds matching Section 3.1 (`main.tex:654-655`).

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2307_01923

attribute [local simp] HEScheme.dec_enc HEScheme.dec_constEnc HEScheme.dec_add HEScheme.dec_sub
public section

namespace DagState

private lemma sum_fin_castLE_eq_filter {n : ℕ} (f : Fin n → ℝ) :
    ∑ k : Fin (n - 1), f (Fin.castLE (Nat.sub_le n 1) k) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < n - 1), f j :=
  Finset.sum_bij (fun k _ ↦ Fin.castLE (Nat.sub_le n 1) k)
    (fun k _ ↦ by simp [k.isLt])
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun j hj ↦ ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)


private lemma finset_sup_add_const_of_nonempty {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℕ) (c : ℕ) : Finset.sup s (fun a ↦ f a + c) = Finset.sup s f + c := by
  obtain ⟨x₀, hx₀⟩ := hs
  have hc : c ≤ Finset.sup s (fun a ↦ f a + c) :=
    le_trans (Nat.le_add_left _ _) (Finset.le_sup (f := fun a ↦ f a + c) hx₀)
  apply le_antisymm
  · exact Finset.sup_le_iff.mpr fun a ha ↦ Nat.add_le_add_right (Finset.le_sup ha) c
  · suffices Finset.sup s f ≤ Finset.sup s (fun a ↦ f a + c) - c by omega
    exact Finset.sup_le_iff.mpr fun a ha ↦
      by have := Finset.le_sup (f := fun b ↦ f b + c) ha; omega


section MaxIdxAndLowDAG

private def normalizeVecDAG {ι : Type*} (S : DagState ℝ ι) (n d : ℕ) (ws : Fin n → ℕ) :
    DagState ℝ ι × (Fin n → ℕ) :=
  let sumW := sumFinDAG S n ws
  let invSum := goldschmidtDAG sumW.1 sumW.2 d
  let firstTerms := mapFinDAG invSum.1 (n - 1) fun S' k ↦
    S'.allocMul (ws (Fin.castLE (Nat.sub_le n 1) k)) invSum.2
  let lastSum := sumFinDAG firstTerms.1 (n - 1) firstTerms.2
  let c1 := lastSum.1.allocConst 1
  let lastWire := c1.1.allocSub c1.2 lastSum.2
  (lastWire.1, fun i ↦ if hi : (i : ℕ) < n - 1 then firstTerms.2 ⟨i, hi⟩ else lastWire.2)

private lemma extends_normalizeVecDAG {ι : Type*} (S : DagState ℝ ι) (n d : ℕ)
    (ws : Fin n → ℕ) : S.Extends (normalizeVecDAG S n d ws).1 := by
  rw [normalizeVecDAG]
  exact (extends_sumFinDAG S n ws).trans ((extends_goldschmidtDAG _ _ d).trans
    ((extends_mapFinDAG _ _ _ fun _ _ _ ↦ extends_allocMul _ _ _).trans
      ((extends_sumFinDAG _ (n - 1) _).trans
        ((extends_allocConst _ _).trans (extends_allocSub _ _ _)))))

private lemma normalizeVecDAG_spec {ι : Type*} (S : DagState ℝ ι) (n d : ℕ)
    {ws : Fin n → ℕ} (hws : ∀ j : Fin n, ws j < S.gates.length) :
    let res := normalizeVecDAG S n d ws
    let sup := Finset.sup (Finset.univ : Finset (Fin n)) fun j ↦ S.wireDepth (ws j)
    (∀ i : Fin n, res.2 i < res.1.gates.length) ∧
      (S.Wf → res.1.Wf) ∧
      (∀ x (i : Fin n), res.1.evalWire x (res.2 i) =
        if (i : ℕ) < n - 1 then
          S.evalWire x (ws i) * goldschmidtInv (∑ j : Fin n, S.evalWire x (ws j)) d
        else
          1 - ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < n - 1),
            S.evalWire x (ws j) * goldschmidtInv (∑ j' : Fin n, S.evalWire x (ws j')) d) ∧
      (2 ≤ n →
        (∀ i : Fin n, res.1.wireDepth (res.2 i) = sup + (goldDepth d + 1)) ∧
          res.1.maxGateDepth = max S.maxGateDepth (sup + (goldDepth d + 1))) := by
  change (∀ i : Fin n, (normalizeVecDAG S n d ws).2 i <
      (normalizeVecDAG S n d ws).1.gates.length) ∧
    (S.Wf → (normalizeVecDAG S n d ws).1.Wf) ∧
    (∀ x (i : Fin n), (normalizeVecDAG S n d ws).1.evalWire x
      ((normalizeVecDAG S n d ws).2 i) =
      if (i : ℕ) < n - 1 then
        S.evalWire x (ws i) * goldschmidtInv (∑ j : Fin n, S.evalWire x (ws j)) d
      else
        1 - ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < n - 1),
          S.evalWire x (ws j) * goldschmidtInv (∑ j' : Fin n, S.evalWire x (ws j')) d) ∧
    (2 ≤ n → (∀ i : Fin n, (normalizeVecDAG S n d ws).1.wireDepth
        ((normalizeVecDAG S n d ws).2 i) =
        (Finset.sup (Finset.univ : Finset (Fin n)) fun j ↦ S.wireDepth (ws j)) +
          (goldDepth d + 1)) ∧
      (normalizeVecDAG S n d ws).1.maxGateDepth =
        max S.maxGateDepth ((Finset.sup (Finset.univ : Finset (Fin n)) fun j ↦
          S.wireDepth (ws j)) + (goldDepth d + 1)))
  rw [normalizeVecDAG]
  set sumW := sumFinDAG S n ws
  set invSum := goldschmidtDAG sumW.1 sumW.2 d
  set firstTerms := mapFinDAG invSum.1 (n - 1) fun S' k ↦
    S'.allocMul (ws (Fin.castLE (Nat.sub_le n 1) k)) invSum.2
  set lastSum := sumFinDAG firstTerms.1 (n - 1) firstTerms.2
  set c1 := lastSum.1.allocConst 1
  set lastWire := c1.1.allocSub c1.2 lastSum.2
  have hsumLt : sumW.2 < sumW.1.gates.length := wire_lt_sumFinDAG S hws
  have hinvLt : invSum.2 < invSum.1.gates.length := wire_lt_goldschmidtDAG hsumLt d
  have hE1 : S.Extends invSum.1 := (extends_sumFinDAG S n ws).trans (extends_goldschmidtDAG _ _ d)
  have hftExt : ∀ S' (k : Fin (n - 1)), invSum.1.Extends S' →
      S'.Extends (S'.allocMul (ws (Fin.castLE (Nat.sub_le n 1) k)) invSum.2).1 :=
    fun _ _ _ ↦ extends_allocMul _ _ _
  have hftLt : ∀ i : Fin (n - 1), firstTerms.2 i < firstTerms.1.gates.length :=
    wire_lt_mapFinDAG invSum.1 (n - 1) _ hftExt fun _ _ _ ↦ allocMul_wire_lt _ _ _
  have hlsLt : lastSum.2 < lastSum.1.gates.length := wire_lt_sumFinDAG firstTerms.1 hftLt
  have hExt_ft_lw : firstTerms.1.Extends lastWire.1 :=
    (extends_sumFinDAG firstTerms.1 (n - 1) firstTerms.2).trans
      ((extends_allocConst lastSum.1 1).trans (extends_allocSub c1.1 c1.2 lastSum.2))
  refine ⟨fun i ↦ ?_, fun hS ↦ ?_, fun x i ↦ ?_, fun hn ↦ ?_⟩
  · dsimp only; split_ifs with hi
    · exact lt_of_lt_of_le (hftLt ⟨i, hi⟩) hExt_ft_lw.length_le
    · exact allocSub_wire_lt c1.1 c1.2 lastSum.2
  · have hsumWf : sumW.1.Wf := (wf_sumFinDAG hS hws).1
    have hinvWf : invSum.1.Wf := wf_goldschmidtDAG hsumWf hsumLt d
    have hftWf : firstTerms.1.Wf := wf_mapFinDAG hinvWf (n - 1) _ hftExt fun S' k hE hS' ↦
      wf_allocMul hS' (lt_of_lt_of_le (hws _) (hE1.trans hE).length_le)
        (lt_of_lt_of_le hinvLt hE.length_le)
    have hlsWf : lastSum.1.Wf := (wf_sumFinDAG hftWf hftLt).1
    have hc1Wf : c1.1.Wf := wf_allocConst hlsWf 1
    have hlsLt' : lastSum.2 < c1.1.gates.length :=
      lt_of_lt_of_le hlsLt (extends_allocConst lastSum.1 1).length_le
    exact wf_allocSub hc1Wf (allocConst_wire_lt lastSum.1 1) hlsLt'
  · have hsumEv : sumW.1.evalWire x sumW.2 = ∑ j : Fin n, S.evalWire x (ws j) :=
      evalWire_sumFinDAG S x hws
    have hinvEv : invSum.1.evalWire x invSum.2 =
        goldschmidtInv (∑ j : Fin n, S.evalWire x (ws j)) d :=
      (evalWire_goldschmidtDAG sumW.1 hsumLt d x).trans (by rw [hsumEv])
    have hftEv : ∀ k : Fin (n - 1), firstTerms.1.evalWire x (firstTerms.2 k) =
        S.evalWire x (ws (Fin.castLE (Nat.sub_le n 1) k)) *
          goldschmidtInv (∑ j : Fin n, S.evalWire x (ws j)) d := fun k ↦ by
      refine evalWire_mapFinDAG invSum.1 (n - 1)
        (fun S' k' ↦ S'.allocMul (ws (Fin.castLE (Nat.sub_le n 1) k')) invSum.2) hftExt
        (fun _ _ _ ↦ allocMul_wire_lt _ _ _) x
        (fun k' ↦ S.evalWire x (ws (Fin.castLE (Nat.sub_le n 1) k')) *
          goldschmidtInv (∑ j : Fin n, S.evalWire x (ws j)) d) (fun S' k' hE ↦ ?_) k
      rw [allocMul_eq, evalWire_pushGate_self, DagGate.eval_mul,
        evalWire_of_extends (hE1.trans hE) x (hws _),
        evalWire_of_extends hE x hinvLt, hinvEv]
    dsimp only; split_ifs with hi
    · rw [evalWire_of_extends hExt_ft_lw x (hftLt ⟨i, hi⟩), hftEv ⟨i, hi⟩]; rfl
    · have hlsEv : lastSum.1.evalWire x lastSum.2 =
          ∑ k : Fin (n - 1), S.evalWire x (ws (Fin.castLE (Nat.sub_le n 1) k)) *
            goldschmidtInv (∑ j : Fin n, S.evalWire x (ws j)) d := by
        rw [evalWire_sumFinDAG firstTerms.1 x hftLt]
        exact Finset.sum_congr rfl fun k _ ↦ hftEv k
      have hlsC1 : c1.1.evalWire x lastSum.2 = lastSum.1.evalWire x lastSum.2 :=
        evalWire_of_extends (extends_allocConst lastSum.1 1) x hlsLt
      dsimp [lastWire]
      rw [allocSub_eq, evalWire_pushGate_self, DagGate.eval_sub, hlsC1, hlsEv,
        sum_fin_castLE_eq_filter (fun j ↦ S.evalWire x (ws j) *
          goldschmidtInv (∑ j' : Fin n, S.evalWire x (ws j')) d)]
      dsimp [c1]; simp
  · set sup := Finset.sup (Finset.univ : Finset (Fin n)) fun j ↦ S.wireDepth (ws j)
    have hsumD : sumW.1.wireDepth sumW.2 = sup := wireDepth_sumFinDAG S hws
    have hsumMax : sumW.1.maxGateDepth = max S.maxGateDepth sup := maxGateDepth_sumFinDAG S hws
    have hinvD : invSum.1.wireDepth invSum.2 = sup + goldDepth d :=
      (wireDepth_goldschmidtDAG sumW.1 hsumLt d).trans (by rw [hsumD])
    have hinvMax : invSum.1.maxGateDepth = max S.maxGateDepth (sup + goldDepth d) := by
      rw [maxGateDepth_goldschmidtDAG sumW.1 hsumLt d, hsumD, hsumMax]; omega
    have hstepD : ∀ S' (k : Fin (n - 1)), invSum.1.Extends S' →
        (S'.allocMul (ws (Fin.castLE (Nat.sub_le n 1) k)) invSum.2).1.wireDepth
            (S'.allocMul (ws (Fin.castLE (Nat.sub_le n 1) k)) invSum.2).2 =
          sup + (goldDepth d + 1) := fun S' k hE ↦ by
      rw [allocMul_eq, wireDepth_pushGate_self, DagGate.depth_mul,
        wireDepth_of_extends (hE1.trans hE) (hws _), wireDepth_of_extends hE hinvLt, hinvD]
      have hle : S.wireDepth (ws (Fin.castLE (Nat.sub_le n 1) k)) ≤ sup :=
        Finset.le_sup (f := fun j : Fin n ↦ S.wireDepth (ws j)) (Finset.mem_univ _)
      rw [max_eq_right (hle.trans (Nat.le_add_right _ _))]; omega
    have hftD : ∀ k : Fin (n - 1),
        firstTerms.1.wireDepth (firstTerms.2 k) = sup + (goldDepth d + 1) :=
      wireDepth_mapFinDAG invSum.1 (n - 1)
        (fun S' k ↦ S'.allocMul (ws (Fin.castLE (Nat.sub_le n 1) k)) invSum.2)
        hftExt (fun _ _ _ ↦ allocMul_wire_lt _ _ _) _ hstepD
    have hne : (Finset.univ : Finset (Fin (n - 1))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hftMax : firstTerms.1.maxGateDepth = max S.maxGateDepth (sup + (goldDepth d + 1)) := by
      rw [maxGateDepth_mapFinDAG invSum.1 (n - 1) _ hftExt (fun _ ↦ sup + (goldDepth d + 1))]
      · rw [Finset.sup_const hne, hinvMax]; omega
      · intro S' k hE
        rw [allocMul_eq, maxGateDepth_pushGate, DagGate.depth_mul,
          wireDepth_of_extends (hE1.trans hE) (hws _), wireDepth_of_extends hE hinvLt, hinvD]
        have hle : S.wireDepth (ws (Fin.castLE (Nat.sub_le n 1) k)) ≤ sup :=
          Finset.le_sup (f := fun j : Fin n ↦ S.wireDepth (ws j)) (Finset.mem_univ _)
        rw [max_eq_right (hle.trans (Nat.le_add_right _ _))]; omega
    have hlsD : lastSum.1.wireDepth lastSum.2 = sup + (goldDepth d + 1) := by
      rw [wireDepth_sumFinDAG firstTerms.1 hftLt]; simp only [hftD, Finset.sup_const hne]
    have hlsMax : lastSum.1.maxGateDepth = max S.maxGateDepth (sup + (goldDepth d + 1)) := by
      rw [maxGateDepth_sumFinDAG firstTerms.1 hftLt]
      simp only [hftD, Finset.sup_const hne, hftMax]; omega
    have hlsC1 : c1.1.wireDepth lastSum.2 = sup + (goldDepth d + 1) :=
      (wireDepth_of_extends (extends_allocConst lastSum.1 1) hlsLt).trans hlsD
    have hc1D : c1.1.wireDepth c1.2 = 0 := by dsimp [c1]; simp
    have hc1Max : c1.1.maxGateDepth = max S.maxGateDepth (sup + (goldDepth d + 1)) := by
      dsimp [c1]; rw [allocConst_eq, maxGateDepth_pushGate, DagGate.depth_const, hlsMax]; omega
    have hlwD : lastWire.1.wireDepth lastWire.2 = sup + (goldDepth d + 1) := by
      dsimp [lastWire]; rw [allocSub_eq, wireDepth_pushGate_self, DagGate.depth_sub, hlsC1, hc1D]
      simp
    have hlwMax : lastWire.1.maxGateDepth = max S.maxGateDepth (sup + (goldDepth d + 1)) := by
      dsimp [lastWire]; rw [allocSub_eq, maxGateDepth_pushGate, DagGate.depth_sub, hlsC1, hc1D,
        Nat.zero_max, hc1Max]; omega
    refine ⟨fun i ↦ ?_, hlwMax⟩
    dsimp only; split_ifs with hi
    · rw [wireDepth_of_extends hExt_ft_lw (hftLt ⟨i, hi⟩), hftD ⟨i, hi⟩]
    · exact hlwD

private lemma counts_normalizeVecDAG {ι : Type*} (S : DagState ℝ ι) {n : ℕ} (hn : 2 ≤ n) (d : ℕ)
    (ws : Fin n → ℕ) :
    (normalizeVecDAG S n d ws).1.dagMulCount ≤ S.dagMulCount + (2 * d + (n - 1)) ∧
      (normalizeVecDAG S n d ws).1.dagSmulCount = S.dagSmulCount ∧
      (normalizeVecDAG S n d ws).1.dagAddCount = S.dagAddCount + (2 * n + d) := by
  rw [normalizeVecDAG]
  set sumW := sumFinDAG S n ws
  set invSum := goldschmidtDAG sumW.1 sumW.2 d
  set firstTerms := mapFinDAG invSum.1 (n - 1) fun S' k ↦
    S'.allocMul (ws (Fin.castLE (Nat.sub_le n 1) k)) invSum.2
  set lastSum := sumFinDAG firstTerms.1 (n - 1) firstTerms.2
  have hsumC := counts_sumFinDAG S n ws
  have hinvC := counts_goldschmidtDAG sumW.1 sumW.2 d
  have hftExt : ∀ S' (k : Fin (n - 1)), invSum.1.Extends S' →
      S'.Extends (S'.allocMul (ws (Fin.castLE (Nat.sub_le n 1) k)) invSum.2).1 :=
    fun _ _ _ ↦ extends_allocMul _ _ _
  have hftC := counts_mapFinDAG invSum.1 (n - 1)
    (fun S' k ↦ S'.allocMul (ws (Fin.castLE (Nat.sub_le n 1) k)) invSum.2) hftExt 1 0 0
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  have hlsC := counts_sumFinDAG firstTerms.1 (n - 1) firstTerms.2
  dsimp only
  simp only [allocSub_eq, allocConst_eq, dagMulCount_pushGate, dagSmulCount_pushGate,
    dagAddCount_pushGate, DagGate.isMul_sub, DagGate.isSmul_sub, DagGate.isAdd_sub,
    DagGate.isMul_const, DagGate.isSmul_const, DagGate.isAdd_const, Bool.false_eq_true, ↓reduceIte,
    Nat.add_zero]
  change sumW.1.dagMulCount = S.dagMulCount ∧ sumW.1.dagSmulCount = S.dagSmulCount ∧
    sumW.1.dagAddCount = S.dagAddCount + (n - 1) at hsumC
  change invSum.1.dagMulCount = sumW.1.dagMulCount + 2 * d ∧
    invSum.1.dagSmulCount = sumW.1.dagSmulCount ∧
    invSum.1.dagAddCount = sumW.1.dagAddCount + (2 + d) at hinvC
  change firstTerms.1.dagMulCount ≤ invSum.1.dagMulCount + (n - 1) * 1 ∧
    firstTerms.1.dagSmulCount = invSum.1.dagSmulCount + (n - 1) * 0 ∧
    firstTerms.1.dagAddCount = invSum.1.dagAddCount + (n - 1) * 0 at hftC
  change lastSum.1.dagMulCount = firstTerms.1.dagMulCount ∧
    lastSum.1.dagSmulCount = firstTerms.1.dagSmulCount ∧
    lastSum.1.dagAddCount = firstTerms.1.dagAddCount + (n - 1 - 1) at hlsC
  omega

/-- Initial `MaxIdx` step (`maxIdxInit`) in a shared `DagState`, sharing the Goldschmidt inverse
wire `I = goldschmidtInv (∑ v_j / n) d'` across all `n - 1` coordinate products. -/
noncomputable def maxIdxInitDAG {ι : Type*} (S : DagState ℝ ι) (n d' : ℕ) (vs : Fin n → ℕ) :
    DagState ℝ ι × (Fin n → ℕ) :=
  if _ : n ≤ 1 then mapFinDAG S n fun S' _ ↦ S'.allocConst 1
  else
    let scaled := mapFinDAG S n fun S' j ↦ S'.allocSmul ((n : ℝ)⁻¹) (vs j)
    normalizeVecDAG scaled.1 n d' scaled.2

/-- `maxIdxInitDAG` extends `S`. -/
theorem extends_maxIdxInitDAG {ι : Type*} (S : DagState ℝ ι) (n d' : ℕ) (vs : Fin n → ℕ) :
    S.Extends (maxIdxInitDAG S n d' vs).1 := by
  rw [maxIdxInitDAG]; split_ifs
  · exact extends_mapFinDAG _ _ _ fun _ _ _ ↦ extends_allocConst _ _
  · exact (extends_mapFinDAG _ _ _ fun _ _ _ ↦ extends_allocSmul _ _ _).trans
      (extends_normalizeVecDAG _ n d' _)

/-- Well-formedness and wire bounds for `maxIdxInitDAG`. -/
theorem wf_lt_maxIdxInitDAG {ι : Type*} (S : DagState ℝ ι) (n d' : ℕ) {vs : Fin n → ℕ}
    (hvs : ∀ j : Fin n, vs j < S.gates.length) :
    (∀ i : Fin n,
      (maxIdxInitDAG S n d' vs).2 i < (maxIdxInitDAG S n d' vs).1.gates.length) ∧
      (S.Wf → (maxIdxInitDAG S n d' vs).1.Wf) := by
  rw [maxIdxInitDAG]; split_ifs with hn
  · exact ⟨wire_lt_mapFinDAG _ _ _ (fun _ _ _ ↦ extends_allocConst _ _)
      (fun _ _ _ ↦ allocConst_wire_lt _ _), fun hS ↦ wf_mapFinDAG hS _ _
      (fun _ _ _ ↦ extends_allocConst _ _) fun _ _ _ hS' ↦ wf_allocConst hS' 1⟩
  · have hExt : ∀ S' (j : Fin n), S.Extends S' → S'.Extends (S'.allocSmul ((n : ℝ)⁻¹) (vs j)).1 :=
      fun _ _ _ ↦ extends_allocSmul _ _ _
    have hlt := wire_lt_mapFinDAG S n _ hExt fun _ _ _ ↦ allocSmul_wire_lt _ _ _
    have hnorm := normalizeVecDAG_spec _ n d' hlt
    exact ⟨hnorm.1, fun hS ↦ hnorm.2.1 (wf_mapFinDAG hS n _ hExt fun S' j hE hS' ↦
      wf_allocSmul hS' _ (lt_of_lt_of_le (hvs j) hE.length_le))⟩

/-- Plaintext evaluation of `maxIdxInitDAG`. -/
theorem evalWire_maxIdxInitDAG {ι : Type*} (S : DagState ℝ ι) (n d' : ℕ) {vs : Fin n → ℕ}
    (hvs : ∀ j : Fin n, vs j < S.gates.length) (x : ι → ℝ) (i : Fin n) :
    (maxIdxInitDAG S n d' vs).1.evalWire x ((maxIdxInitDAG S n d' vs).2 i) =
      maxIdxInit (fun j ↦ S.evalWire x (vs j)) d' i := by
  rw [maxIdxInitDAG]; split_ifs with hn
  · rw [maxIdxInit_apply]
    have hi : ¬ (i : ℕ) < n - 1 := by omega
    have hfilt : Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < n - 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro j _; omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, hfilt, Finset.sum_empty, sub_zero]
    exact evalWire_mapFinDAG S n (fun S' _ ↦ S'.allocConst 1)
      (fun _ _ _ ↦ extends_allocConst _ _)
      (fun _ _ _ ↦ allocConst_wire_lt _ _) x (fun _ ↦ (1 : ℝ)) (fun _ _ _ ↦ by simp) i
  · rw [maxIdxInit_apply]
    have hExt : ∀ S' (j : Fin n), S.Extends S' → S'.Extends (S'.allocSmul ((n : ℝ)⁻¹) (vs j)).1 :=
      fun _ _ _ ↦ extends_allocSmul _ _ _
    have hlt := wire_lt_mapFinDAG S n _ hExt fun _ _ _ ↦ allocSmul_wire_lt _ _ _
    have hev : ∀ j : Fin n, (mapFinDAG S n fun S' j' ↦ S'.allocSmul ((n : ℝ)⁻¹) (vs j')).1.evalWire
        x ((mapFinDAG S n fun S' j' ↦ S'.allocSmul ((n : ℝ)⁻¹) (vs j')).2 j) =
        S.evalWire x (vs j) / (n : ℝ) := fun j ↦ by
      refine evalWire_mapFinDAG S n (fun S' j' ↦ S'.allocSmul ((n : ℝ)⁻¹) (vs j')) hExt
        (fun _ _ _ ↦ allocSmul_wire_lt _ _ _) x (fun j' ↦ S.evalWire x (vs j') / (n : ℝ))
        (fun S' k hE ↦ ?_) j
      rw [allocSmul_eq, evalWire_pushGate_self, DagGate.eval_smul,
        evalWire_of_extends hE x (hvs k), div_eq_inv_mul]
    rw [(normalizeVecDAG_spec _ n d' hlt).2.2.1 x i]
    simp only [hev]

/-- Exact depth of `maxIdxInitDAG` for `2 ≤ n`. -/
theorem depth_maxIdxInitDAG {ι : Type*} (S : DagState ℝ ι) {n : ℕ} (hn : 2 ≤ n) (d' : ℕ)
    {vs : Fin n → ℕ} (hvs : ∀ j : Fin n, vs j < S.gates.length) :
    let sup := Finset.sup (Finset.univ : Finset (Fin n)) fun j ↦ S.wireDepth (vs j)
    (∀ i : Fin n, (maxIdxInitDAG S n d' vs).1.wireDepth ((maxIdxInitDAG S n d' vs).2 i) =
        sup + (goldDepth d' + 1)) ∧
      (maxIdxInitDAG S n d' vs).1.maxGateDepth = max S.maxGateDepth (sup + (goldDepth d' + 1)) := by
  intro sup; have hne : ¬ n ≤ 1 := by omega
  rw [maxIdxInitDAG, dite_eq_right hne]; dsimp only
  have hExt : ∀ S' (j : Fin n), S.Extends S' → S'.Extends (S'.allocSmul ((n : ℝ)⁻¹) (vs j)).1 :=
    fun _ _ _ ↦ extends_allocSmul _ _ _
  have hlt := wire_lt_mapFinDAG S n _ hExt fun _ _ _ ↦ allocSmul_wire_lt _ _ _
  have hd : ∀ j : Fin n, (mapFinDAG S n fun S' k ↦ S'.allocSmul ((n : ℝ)⁻¹) (vs k)).1.wireDepth
      ((mapFinDAG S n fun S' k ↦ S'.allocSmul ((n : ℝ)⁻¹) (vs k)).2 j) = S.wireDepth (vs j) :=
    fun j ↦ wireDepth_mapFinDAG S n (fun S' k ↦ S'.allocSmul ((n : ℝ)⁻¹) (vs k)) hExt
      (fun _ _ _ ↦ allocSmul_wire_lt _ _ _) _
      (fun S' k hE ↦ by rw [allocSmul_eq, wireDepth_pushGate_self, DagGate.depth_smul,
        wireDepth_of_extends hE (hvs k)]) j
  have hmax : (mapFinDAG S n fun S' k ↦ S'.allocSmul ((n : ℝ)⁻¹) (vs k)).1.maxGateDepth =
      S.maxGateDepth := by
    rw [maxGateDepth_mapFinDAG S n _ hExt (fun j ↦ S.wireDepth (vs j))]
    · apply max_eq_left; rw [Finset.sup_le_iff]; intro j _; exact S.wireDepth_le_maxGateDepth _
    · intro S' k hE
      rw [allocSmul_eq, maxGateDepth_pushGate, DagGate.depth_smul,
        wireDepth_of_extends hE (hvs k)]; omega
  have hnorm := (normalizeVecDAG_spec _ n d' hlt).2.2.2 hn
  simp only [hd, hmax] at hnorm
  exact hnorm

/-- Depth of `maxIdxInitDAG` when `n ≤ 1` (`0` wire depth, unchanged `maxGateDepth`). -/
theorem depth_maxIdxInitDAG_le_one {ι : Type*} (S : DagState ℝ ι) {n : ℕ} (hn : n ≤ 1) (d' : ℕ)
    (vs : Fin n → ℕ) :
    (∀ i : Fin n, (maxIdxInitDAG S n d' vs).1.wireDepth ((maxIdxInitDAG S n d' vs).2 i) = 0) ∧
      (maxIdxInitDAG S n d' vs).1.maxGateDepth = S.maxGateDepth := by
  rw [maxIdxInitDAG, dite_eq_left hn]
  have hExt : ∀ S' (_ : Fin n), S.Extends S' → S'.Extends (S'.allocConst 1).1 :=
    fun _ _ _ ↦ extends_allocConst _ _
  refine ⟨fun i ↦ wireDepth_mapFinDAG S n _ hExt (fun _ _ _ ↦ allocConst_wire_lt _ _)
      (fun _ ↦ 0) (fun _ _ _ ↦ by simp) i, ?_⟩
  rw [maxGateDepth_mapFinDAG S n _ hExt (fun _ ↦ 0) (fun _ _ _ ↦ by simp)]
  cases n with
  | zero => simp
  | succ r =>
    have hr : r = 0 := by omega
    subst hr; simp

/-- Gate count bounds for `maxIdxInitDAG` (`1 ≤ n`). -/
theorem counts_maxIdxInitDAG {ι : Type*} (S : DagState ℝ ι) {n : ℕ} (hn : 1 ≤ n) (d' : ℕ)
    (vs : Fin n → ℕ) :
    (maxIdxInitDAG S n d' vs).1.dagMulCount ≤ S.dagMulCount + (2 * d' + (n - 1)) ∧
      (maxIdxInitDAG S n d' vs).1.dagSmulCount ≤ S.dagSmulCount + n ∧
      (maxIdxInitDAG S n d' vs).1.dagAddCount ≤ S.dagAddCount + (2 * n + d') := by
  rw [maxIdxInitDAG]; split_ifs with hn1
  · have hC := counts_mapFinDAG S n (fun S' _ ↦ S'.allocConst 1)
      (fun _ _ _ ↦ extends_allocConst _ _) 0 0 0
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    omega
  · dsimp only
    have hn2 : 2 ≤ n := by omega
    set scaled := mapFinDAG S n fun S' j ↦ S'.allocSmul ((n : ℝ)⁻¹) (vs j)
    have hC1 := counts_mapFinDAG S n (fun S' j ↦ S'.allocSmul ((n : ℝ)⁻¹) (vs j))
      (fun _ _ _ ↦ extends_allocSmul _ _ _) 0 1 0
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    change scaled.1.dagMulCount ≤ S.dagMulCount + n * 0 ∧
      scaled.1.dagSmulCount = S.dagSmulCount + n * 1 ∧
      scaled.1.dagAddCount = S.dagAddCount + n * 0 at hC1
    have hC2 := counts_normalizeVecDAG scaled.1 hn2 d' scaled.2
    omega

/-- One iteration step `maxIdxStep d m` in a shared `DagState`, computing each power `b_j ^ m`
once via `powDAG` and sharing the Goldschmidt inverse `I` across all `n - 1` products. -/
def maxIdxStepDAG {ι : Type*} (S : DagState ℝ ι) (n d m : ℕ) (bs : Fin n → ℕ) :
    DagState ℝ ι × (Fin n → ℕ) :=
  if _ : n ≤ 1 then mapFinDAG S n fun S' _ ↦ S'.allocConst 1
  else
    let pows := mapFinDAG S n fun S' j ↦ S'.powDAG (bs j) m
    normalizeVecDAG pows.1 n d pows.2

/-- `maxIdxStepDAG` extends `S`. -/
theorem extends_maxIdxStepDAG {ι : Type*} (S : DagState ℝ ι) (n d m : ℕ) (bs : Fin n → ℕ) :
    S.Extends (maxIdxStepDAG S n d m bs).1 := by
  rw [maxIdxStepDAG]; split_ifs
  · exact extends_mapFinDAG _ _ _ fun _ _ _ ↦ extends_allocConst _ _
  · exact (extends_mapFinDAG _ _ _ fun _ _ _ ↦ extends_powDAG _ _ _).trans
      (extends_normalizeVecDAG _ n d _)

/-- Well-formedness and wire bounds for `maxIdxStepDAG`. -/
theorem wf_lt_maxIdxStepDAG {ι : Type*} (S : DagState ℝ ι) (n d m : ℕ) {bs : Fin n → ℕ}
    (hbs : ∀ j : Fin n, bs j < S.gates.length) :
    (∀ i : Fin n,
      (maxIdxStepDAG S n d m bs).2 i < (maxIdxStepDAG S n d m bs).1.gates.length) ∧
      (S.Wf → (maxIdxStepDAG S n d m bs).1.Wf) := by
  rw [maxIdxStepDAG]; split_ifs
  · exact ⟨wire_lt_mapFinDAG _ _ _ (fun _ _ _ ↦ extends_allocConst _ _)
      (fun _ _ _ ↦ allocConst_wire_lt _ _), fun hS ↦ wf_mapFinDAG hS _ _
      (fun _ _ _ ↦ extends_allocConst _ _) fun _ _ _ hS' ↦ wf_allocConst hS' 1⟩
  · have hExt : ∀ S' (j : Fin n), S.Extends S' → S'.Extends (S'.powDAG (bs j) m).1 :=
      fun _ _ _ ↦ extends_powDAG _ _ _
    have hlt := wire_lt_mapFinDAG S n _ hExt fun S' j hE ↦
      wire_lt_powDAG (lt_of_lt_of_le (hbs j) hE.length_le) m
    have hnorm := normalizeVecDAG_spec _ n d hlt
    exact ⟨hnorm.1, fun hS ↦ hnorm.2.1 (wf_mapFinDAG hS n _ hExt fun S' j hE hS' ↦
      wf_powDAG hS' (lt_of_lt_of_le (hbs j) hE.length_le) m)⟩

/-- Plaintext evaluation of `maxIdxStepDAG`. -/
theorem evalWire_maxIdxStepDAG {ι : Type*} (S : DagState ℝ ι) (n d m : ℕ) {bs : Fin n → ℕ}
    (hbs : ∀ j : Fin n, bs j < S.gates.length) (x : ι → ℝ) (i : Fin n) :
    (maxIdxStepDAG S n d m bs).1.evalWire x ((maxIdxStepDAG S n d m bs).2 i) =
      maxIdxStep d m (fun j ↦ S.evalWire x (bs j)) i := by
  rw [maxIdxStepDAG]; split_ifs
  · rw [maxIdxStep_apply]
    have hi : ¬ (i : ℕ) < n - 1 := by omega
    have hfilt : Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < n - 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro j _; omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi, hfilt, Finset.sum_empty, sub_zero]
    exact evalWire_mapFinDAG S n (fun S' _ ↦ S'.allocConst 1)
      (fun _ _ _ ↦ extends_allocConst _ _)
      (fun _ _ _ ↦ allocConst_wire_lt _ _) x (fun _ ↦ (1 : ℝ)) (fun _ _ _ ↦ by simp) i
  · rw [maxIdxStep_apply]
    have hExt : ∀ S' (j : Fin n), S.Extends S' → S'.Extends (S'.powDAG (bs j) m).1 :=
      fun _ _ _ ↦ extends_powDAG _ _ _
    have hlt := wire_lt_mapFinDAG S n _ hExt fun S' j hE ↦
      wire_lt_powDAG (lt_of_lt_of_le (hbs j) hE.length_le) m
    have hev : ∀ j : Fin n, (mapFinDAG S n fun S' k ↦ S'.powDAG (bs k) m).1.evalWire x
        ((mapFinDAG S n fun S' k ↦ S'.powDAG (bs k) m).2 j) =
        S.evalWire x (bs j) ^ m := fun j ↦ by
      refine evalWire_mapFinDAG S n (fun S' k ↦ S'.powDAG (bs k) m) hExt (fun S' k hE ↦
        wire_lt_powDAG (lt_of_lt_of_le (hbs k) hE.length_le) m) x
        (fun k ↦ S.evalWire x (bs k) ^ m) (fun S' k hE ↦ ?_) j
      rw [evalWire_powDAG S' (lt_of_lt_of_le (hbs k) hE.length_le) m x,
        evalWire_of_extends hE x (hbs k)]
    rw [(normalizeVecDAG_spec _ n d hlt).2.2.1 x i]
    simp only [hev]

/-- Exact depth of `maxIdxStepDAG` for `2 ≤ n` and `1 ≤ m`. -/
theorem depth_maxIdxStepDAG {ι : Type*} (S : DagState ℝ ι) {n : ℕ} (hn : 2 ≤ n) (d : ℕ)
    {m : ℕ} (hm : 1 ≤ m) {bs : Fin n → ℕ} (hbs : ∀ j : Fin n, bs j < S.gates.length) :
    let sup := Finset.sup (Finset.univ : Finset (Fin n)) fun j ↦ S.wireDepth (bs j)
    (∀ i : Fin n, (maxIdxStepDAG S n d m bs).1.wireDepth ((maxIdxStepDAG S n d m bs).2 i) =
        sup + (Nat.clog 2 m + goldDepth d + 1)) ∧
      (maxIdxStepDAG S n d m bs).1.maxGateDepth =
        max S.maxGateDepth (sup + (Nat.clog 2 m + goldDepth d + 1)) := by
  intro sup; have hne : ¬ n ≤ 1 := by omega
  rw [maxIdxStepDAG, dite_eq_right hne]; dsimp only
  have hExt : ∀ S' (j : Fin n), S.Extends S' → S'.Extends (S'.powDAG (bs j) m).1 :=
    fun _ _ _ ↦ extends_powDAG _ _ _
  have hlt := wire_lt_mapFinDAG S n _ hExt fun S' j hE ↦
    wire_lt_powDAG (lt_of_lt_of_le (hbs j) hE.length_le) m
  have hd : ∀ j : Fin n, (mapFinDAG S n fun S' k ↦ S'.powDAG (bs k) m).1.wireDepth
      ((mapFinDAG S n fun S' k ↦ S'.powDAG (bs k) m).2 j) =
      S.wireDepth (bs j) + Nat.clog 2 m := fun j ↦
    wireDepth_mapFinDAG S n _ hExt (fun S' k hE ↦
      wire_lt_powDAG (lt_of_lt_of_le (hbs k) hE.length_le) m) _
      (fun S' k hE ↦ by rw [wireDepth_powDAG S' (lt_of_lt_of_le (hbs k) hE.length_le) hm,
        wireDepth_of_extends hE (hbs k)]) j
  have hneU : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hmax : (mapFinDAG S n fun S' k ↦ S'.powDAG (bs k) m).1.maxGateDepth =
      max S.maxGateDepth (sup + Nat.clog 2 m) := by
    rw [maxGateDepth_mapFinDAG S n _ hExt (fun j ↦ S.wireDepth (bs j) + Nat.clog 2 m)]
    · rw [finset_sup_add_const_of_nonempty Finset.univ hneU]
    · intro S' k hE
      rw [maxGateDepth_powDAG S' (lt_of_lt_of_le (hbs k) hE.length_le) hm,
        wireDepth_of_extends hE (hbs k)]
  have hnorm := (normalizeVecDAG_spec _ n d hlt).2.2.2 hn
  have hsup : Finset.sup Finset.univ (fun j : Fin n ↦ (mapFinDAG S n fun S' k ↦
      S'.powDAG (bs k) m).1.wireDepth ((mapFinDAG S n fun S' k ↦ S'.powDAG (bs k) m).2 j)) =
      sup + Nat.clog 2 m := by
    simp only [hd]; exact finset_sup_add_const_of_nonempty Finset.univ hneU _ _
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [hnorm.1 i, hsup]; omega
  · rw [hnorm.2, hsup, hmax]; omega

/-- Depth of `maxIdxStepDAG` when `n ≤ 1`. -/
theorem depth_maxIdxStepDAG_le_one {ι : Type*} (S : DagState ℝ ι) {n : ℕ} (hn : n ≤ 1)
    (d m : ℕ) (bs : Fin n → ℕ) :
    (∀ i : Fin n, (maxIdxStepDAG S n d m bs).1.wireDepth ((maxIdxStepDAG S n d m bs).2 i) = 0) ∧
      (maxIdxStepDAG S n d m bs).1.maxGateDepth = S.maxGateDepth := by
  rw [maxIdxStepDAG, dite_eq_left hn]
  have hExt : ∀ S' (_ : Fin n), S.Extends S' → S'.Extends (S'.allocConst 1).1 :=
    fun _ _ _ ↦ extends_allocConst _ _
  refine ⟨fun i ↦ wireDepth_mapFinDAG S n _ hExt (fun _ _ _ ↦ allocConst_wire_lt _ _)
      (fun _ ↦ 0) (fun _ _ _ ↦ by simp) i, ?_⟩
  rw [maxGateDepth_mapFinDAG S n _ hExt (fun _ ↦ 0) (fun _ _ _ ↦ by simp)]
  cases n with
  | zero => simp
  | succ r =>
    have hr : r = 0 := by omega
    subst hr; simp

/-- Gate count bounds for `maxIdxStepDAG` (`1 ≤ n`, `1 ≤ m`). -/
theorem counts_maxIdxStepDAG {ι : Type*} (S : DagState ℝ ι) {n : ℕ} (hn : 1 ≤ n) (d : ℕ)
    {m : ℕ} (hm : 1 ≤ m) (bs : Fin n → ℕ) :
    (maxIdxStepDAG S n d m bs).1.dagMulCount ≤
        S.dagMulCount + (2 * n * Nat.log 2 m + 2 * d + (n - 1)) ∧
      (maxIdxStepDAG S n d m bs).1.dagSmulCount = S.dagSmulCount ∧
      (maxIdxStepDAG S n d m bs).1.dagAddCount ≤ S.dagAddCount + (2 * n + d) := by
  rw [maxIdxStepDAG]; split_ifs with hn1
  · have hC := counts_mapFinDAG S n (fun S' _ ↦ S'.allocConst 1)
      (fun _ _ _ ↦ extends_allocConst _ _) 0 0 0
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    omega
  · dsimp only
    have hn2 : 2 ≤ n := by omega
    set pows := mapFinDAG S n fun S' j ↦ S'.powDAG (bs j) m
    have hC1 := counts_mapFinDAG S n (fun S' j ↦ S'.powDAG (bs j) m)
      (fun _ _ _ ↦ extends_powDAG _ _ _) (2 * Nat.log 2 m) 0 0
      (fun S' j _ ↦ (counts_powDAG S' (bs j) hm).1)
      (fun S' j _ ↦ (counts_powDAG S' (bs j) hm).2.1)
      (fun S' j _ ↦ (counts_powDAG S' (bs j) hm).2.2)
    change pows.1.dagMulCount ≤ S.dagMulCount + n * (2 * Nat.log 2 m) ∧
      pows.1.dagSmulCount = S.dagSmulCount + n * 0 ∧
      pows.1.dagAddCount = S.dagAddCount + n * 0 at hC1
    have hC2 := counts_normalizeVecDAG pows.1 hn2 d pows.2
    have hmul : n * (2 * Nat.log 2 m) = 2 * n * Nat.log 2 m := by ring
    omega

/-- Full Cheon `MaxIdx` DAG `maxIdxApprox (fun j ↦ eval (vs j)) d d' m t` in a shared `DagState`. -/
noncomputable def maxIdxApproxDAG {ι : Type*} (S : DagState ℝ ι) (n d d' m t : ℕ)
    (vs : Fin n → ℕ) : DagState ℝ ι × (Fin n → ℕ) :=
  Nat.iterate (fun p ↦ maxIdxStepDAG p.1 n d m p.2) t (maxIdxInitDAG S n d' vs)

/-- `maxIdxApproxDAG` extends `S`. -/
theorem extends_maxIdxApproxDAG {ι : Type*} (S : DagState ℝ ι) (n d d' m t : ℕ)
    (vs : Fin n → ℕ) : S.Extends (maxIdxApproxDAG S n d d' m t vs).1 := by
  rw [maxIdxApproxDAG]
  have hiter : ∀ k (st : DagState ℝ ι × (Fin n → ℕ)),
      st.1.Extends (Nat.iterate (fun p ↦ maxIdxStepDAG p.1 n d m p.2) k st).1 := by
    intro k st; induction k with
    | zero => exact Extends.refl st.1
    | succ q ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (extends_maxIdxStepDAG _ n d m _)
  exact (extends_maxIdxInitDAG S n d' vs).trans (hiter t _)

private lemma iterate_maxIdxStepDAG_meta {ι : Type*} (n d m : ℕ) :
    ∀ t (st : DagState ℝ ι × (Fin n → ℕ)), (∀ j : Fin n, st.2 j < st.1.gates.length) →
      (∀ j : Fin n,
        (Nat.iterate (fun p ↦ maxIdxStepDAG p.1 n d m p.2) t st).2 j <
          (Nat.iterate (fun p ↦ maxIdxStepDAG p.1 n d m p.2) t st).1.gates.length) ∧
      (st.1.Wf → (Nat.iterate (fun p ↦ maxIdxStepDAG p.1 n d m p.2) t st).1.Wf) := by
  intro t; induction t with
  | zero => intro st hlt; exact ⟨hlt, fun h ↦ h⟩
  | succ k ih =>
    intro st hlt
    obtain ⟨ihlt, ihwf⟩ := ih st hlt
    rw [Function.iterate_succ_apply']
    exact ⟨(wf_lt_maxIdxStepDAG _ n d m ihlt).1,
      fun h ↦ (wf_lt_maxIdxStepDAG _ n d m ihlt).2 (ihwf h)⟩

/-- Well-formedness and wire bounds for `maxIdxApproxDAG`. -/
theorem wf_lt_maxIdxApproxDAG {ι : Type*} (S : DagState ℝ ι) (n d d' m t : ℕ)
    {vs : Fin n → ℕ} (hvs : ∀ j : Fin n, vs j < S.gates.length) :
    (∀ i : Fin n,
      (maxIdxApproxDAG S n d d' m t vs).2 i < (maxIdxApproxDAG S n d d' m t vs).1.gates.length) ∧
      (S.Wf → (maxIdxApproxDAG S n d d' m t vs).1.Wf) :=
  let h0 := wf_lt_maxIdxInitDAG S n d' hvs
  let hI := iterate_maxIdxStepDAG_meta n d m t _ h0.1
  ⟨hI.1, fun hS ↦ hI.2 (h0.2 hS)⟩

/-- Plaintext evaluation of `maxIdxApproxDAG`. -/
theorem evalWire_maxIdxApproxDAG {ι : Type*} (S : DagState ℝ ι) (n d d' m t : ℕ)
    {vs : Fin n → ℕ} (hvs : ∀ j : Fin n, vs j < S.gates.length) (x : ι → ℝ) (i : Fin n) :
    (maxIdxApproxDAG S n d d' m t vs).1.evalWire x ((maxIdxApproxDAG S n d d' m t vs).2 i) =
      maxIdxApprox (fun j ↦ S.evalWire x (vs j)) d d' m t i := by
  rw [maxIdxApproxDAG, maxIdxApprox_apply]
  suffices h : (fun j ↦ (Nat.iterate (fun p ↦ maxIdxStepDAG p.1 n d m p.2) t
      (maxIdxInitDAG S n d' vs)).1.evalWire x ((Nat.iterate (fun p ↦ maxIdxStepDAG p.1 n d m p.2)
      t (maxIdxInitDAG S n d' vs)).2 j)) =
      Nat.iterate (maxIdxStep d m) t (maxIdxInit (fun j ↦ S.evalWire x (vs j)) d') from
    congrFun h i
  induction t with
  | zero => ext j; exact evalWire_maxIdxInitDAG S n d' hvs x j
  | succ k ih =>
    ext j; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hlt := (iterate_maxIdxStepDAG_meta n d m k _ (wf_lt_maxIdxInitDAG S n d' hvs).1).1
    rw [evalWire_maxIdxStepDAG _ n d m hlt x j, ih]

/-- Exact depth of `maxIdxApproxDAG` for `2 ≤ n` and `1 ≤ m`. -/
theorem depth_maxIdxApproxDAG {ι : Type*} (S : DagState ℝ ι) {n : ℕ} (hn : 2 ≤ n) (d d' : ℕ)
    {m : ℕ} (hm : 1 ≤ m) (t : ℕ) {vs : Fin n → ℕ} (hvs : ∀ j : Fin n, vs j < S.gates.length) :
    let sup := Finset.sup (Finset.univ : Finset (Fin n)) fun j ↦ S.wireDepth (vs j)
    (∀ i : Fin n, (maxIdxApproxDAG S n d d' m t vs).1.wireDepth
        ((maxIdxApproxDAG S n d d' m t vs).2 i) = sup + maxIdxDepth n d d' m t) ∧
      (maxIdxApproxDAG S n d d' m t vs).1.maxGateDepth =
        max S.maxGateDepth (sup + maxIdxDepth n d d' m t) := by
  intro sup; rw [maxIdxApproxDAG, maxIdxDepth_of_two_le hn, compDepth_def]
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  induction t with
  | zero => simpa using depth_maxIdxInitDAG S hn d' hvs
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [Function.iterate_succ_apply']
    have hlt := (iterate_maxIdxStepDAG_meta n d m k _ (wf_lt_maxIdxInitDAG S n d' hvs).1).1
    obtain ⟨hd, hmax⟩ := depth_maxIdxStepDAG _ hn d hm hlt
    have hsup : Finset.sup Finset.univ (fun j : Fin n ↦
        (Nat.iterate (fun p ↦ maxIdxStepDAG p.1 n d m p.2) k (maxIdxInitDAG S n d' vs)).1.wireDepth
          ((Nat.iterate (fun p ↦ maxIdxStepDAG p.1 n d m p.2) k
            (maxIdxInitDAG S n d' vs)).2 j)) =
        sup + (goldDepth d' + 1 + k * (Nat.clog 2 m + goldDepth d + 1)) := by
      simp only [ih1]; exact Finset.sup_const hne _
    rw [hsup] at hd hmax
    rw [ih2] at hmax
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [hd i, Nat.add_one_mul k]; omega
    · rw [hmax, Nat.add_one_mul k]; omega

/-- Depth of `maxIdxApproxDAG` when `n ≤ 1`. -/
theorem depth_maxIdxApproxDAG_le_one {ι : Type*} (S : DagState ℝ ι) {n : ℕ} (hn : n ≤ 1)
    (d d' m t : ℕ) (vs : Fin n → ℕ) :
    (∀ i : Fin n, (maxIdxApproxDAG S n d d' m t vs).1.wireDepth
        ((maxIdxApproxDAG S n d d' m t vs).2 i) = 0) ∧
      (maxIdxApproxDAG S n d d' m t vs).1.maxGateDepth = S.maxGateDepth := by
  rw [maxIdxApproxDAG]
  induction t with
  | zero => exact depth_maxIdxInitDAG_le_one S hn d' vs
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    set st := Nat.iterate (fun p ↦ maxIdxStepDAG p.1 n d m p.2) k (maxIdxInitDAG S n d' vs)
    have hstep := depth_maxIdxStepDAG_le_one st.1 hn d m st.2
    exact ⟨hstep.1, hstep.2.trans ih.2⟩

/-- Gate count bounds for `maxIdxApproxDAG` (`1 ≤ n`, `1 ≤ m`). -/
theorem counts_maxIdxApproxDAG {ι : Type*} (S : DagState ℝ ι) {n : ℕ} (hn : 1 ≤ n) (d d' : ℕ)
    {m : ℕ} (hm : 1 ≤ m) (t : ℕ) (vs : Fin n → ℕ) :
    (maxIdxApproxDAG S n d d' m t vs).1.dagMulCount ≤
        S.dagMulCount + (2 * d' + (n - 1) + t * (2 * n * Nat.log 2 m + 2 * d + (n - 1))) ∧
      (maxIdxApproxDAG S n d d' m t vs).1.dagSmulCount ≤ S.dagSmulCount + n ∧
      (maxIdxApproxDAG S n d d' m t vs).1.dagAddCount ≤
        S.dagAddCount + (2 * n + d' + t * (2 * n + d)) := by
  rw [maxIdxApproxDAG]
  induction t with
  | zero => simpa using counts_maxIdxInitDAG S hn d' vs
  | succ k ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    rw [Function.iterate_succ_apply']
    set st := Nat.iterate (fun p ↦ maxIdxStepDAG p.1 n d m p.2) k (maxIdxInitDAG S n d' vs)
    obtain ⟨c1, c2, c3⟩ := counts_maxIdxStepDAG st.1 hn d hm st.2
    refine ⟨?_, by omega, ?_⟩
    · rw [Nat.add_one_mul k]; omega
    · rw [Nat.add_one_mul k]; omega

/-- Total operation count bound for `maxIdxApproxDAG` (`O(n + d' + t (d + n log m))`,
`main.tex:655`). -/
theorem opCount_maxIdxApproxDAG {ι : Type*} (S : DagState ℝ ι) {n : ℕ} (hn : 1 ≤ n)
    (d d' : ℕ) {m : ℕ} (hm : 1 ≤ m) (t : ℕ) (vs : Fin n → ℕ) :
    (maxIdxApproxDAG S n d d' m t vs).1.dagOpCount ≤
      S.dagOpCount + (4 * n + 3 * d' + t * (3 * d + 2 * n * Nat.log 2 m + 3 * n)) := by
  obtain ⟨c1, c2, c3⟩ := counts_maxIdxApproxDAG S hn d d' hm t vs
  rw [dagOpCount_def, dagOpCount_def]
  have hmul : t * (2 * n * Nat.log 2 m + 2 * d + (n - 1)) + t * (2 * n + d) ≤
      t * (3 * d + 2 * n * Nat.log 2 m + 3 * n) :=
    (Nat.mul_add t _ _).symm.trans_le (Nat.mul_le_mul_left t (by omega))
  omega

end MaxIdxAndLowDAG

end DagState

end

end Papers.arxiv_2307_01923

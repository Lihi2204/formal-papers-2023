module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Muñoz, Cristian Riveros, Stijn
   Vansummeren, "Enumeration and updates for conjunctive linear algebra queries through
   expressibility", arXiv:2310.04118, https://arxiv.org/abs/2310.04118, DOI:
   https://doi.org/10.46298/lmcs-22(1:1)2025. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04118.QHierarchicalDynFree

import Mathlib.Tactic.Linarith

/-!
# Dynamic Maintenance Plan (`preproc`, `update`, `enum`) for Inequality-Free q-Hierarchical CQs

This module assembles the verified `URAM` node-update primitives from `QHierarchicalDynCore` /
- `prop_notIneq_qh_cq_over_sum_maintainable_and_zdf_semirings_is_maintainable`: every
  inequality-free q-hierarchical conjunctive query over any sum-maintainable zero-divisor-free
  commutative semiring `K` is `CQMaintainable` (`O(‖db‖)` preprocessing, `O(1)` updates, `O(1)`
  enumeration delay);
- `theo_cqNotIneq_q_hierarchical_cde_upper`: specialization to the Boolean semiring `BoolSemiring`
  under `URAMOps.standard BoolSemiring` (`sections-evaluation.tex`).
-/

namespace Papers.arxiv_2310_04118

public section

namespace QHVTree

variable {R C : Type*} {arity : R → ℕ} [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
variable {Q : CQ arity C Voc} (T : QHVTree Q)

/-! ## 1. Strict Monotonicity of Ancestor Paths & Single-Atom Bottom-Up Update Program -/

/-- Every ancestor chain `T.anc u` is strictly increasing in node index `.val`. -/
public theorem anc_pairwise_lt (u : Option (Fin T.vars.length)) :
    (T.anc u).Pairwise (fun a b => a.val < b.val) := by
  cases u with
  | none => exact List.Pairwise.nil
  | some i =>
    have aux : ∀ n (j : Fin T.vars.length), j.val = n →
        (T.ancIdx j).Pairwise (fun a b => a.val < b.val) := by
      intro n
      refine Nat.strongRecOn n fun k ih j hjk => ?_
      rw [T.ancIdx_eq j, List.pairwise_append]
      refine ⟨?_, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      · cases hp : T.parent j with
        | none => exact List.Pairwise.nil
        | some p => exact ih p.val (hjk ▸ T.parent_lt j p hp) p rfl
      · rw [List.mem_singleton.mp hb]
        cases hp : T.parent j with
        | none => rw [hp] at ha; exact absurd ha List.not_mem_nil
        | some p =>
          rw [hp] at ha
          have hle := T.mem_ancIdx_le ha
          have hlt := T.parent_lt j p hp
          omega
    exact aux i.val i rfl

/-- Node-update dispatcher for a single variable node `i` along the ancestor path. -/
@[expose] public noncomputable def updateNodeProg {K : Type*} [CommSemiring K] {ops : URAMOps K}
    (B0 : ℕ) (S : SumMaintainable ops) (i : Fin T.vars.length) (baseR : ℕ) : URAMStmt :=
  match (List.finRange T.freeVarNodes.length).find?
      (fun idx => decide (T.freeVarNodes[idx] = i)) with
  | some idx => T.updateFreeNodeProg B0 S idx baseR
  | none => T.updateBoundNodeProg B0 S i baseR

public theorem updateNodeProg_valid {K : Type*} [CommSemiring K] {ops : URAMOps K}
    (B0 : ℕ) (S : SumMaintainable ops) (i : Fin T.vars.length) (baseR : ℕ) :
    (T.updateNodeProg B0 S i baseR).Valid ops := by
  dsimp only [updateNodeProg]
  split
  · exact T.updateFreeNodeProg_valid B0 S _ baseR
  · exact T.updateBoundNodeProg_valid B0 S i baseR

/-- Step bound for `updateNodeProg` at node `i`. -/
@[expose] public noncomputable def updateNodeBound {K : Type*} [CommSemiring K] {ops : URAMOps K}
    (S : SumMaintainable ops) (i : Fin T.vars.length) : ℕ :=
  match (List.finRange T.freeVarNodes.length).find?
      (fun idx => decide (T.freeVarNodes[idx] = i)) with
  | some idx => T.updateFreeNodeBound S idx
  | none => T.updateBoundNodeBound S i

/-- Single-atom update program: given `κ₀` in `nReg (baseR + r)` (`r < d`) and `v` in
`kReg valKReg`, writes `v` to `atomBank B0 a₀` and walks bottom-up from `T.owner a₀` to root. -/
@[expose] public noncomputable def updateAtomEntryProg {K : Type*} [CommSemiring K]
    {ops : URAMOps K} (B0 : ℕ) (S : SumMaintainable ops) (a₀ : Fin Q.atoms.length)
    (baseR valKReg : ℕ) : URAMStmt :=
  let S0 := baseR + T.vars.length
  let keyRegs : Fin (T.anc (T.owner a₀)).length → ℕ := fun r => baseR + r.val
  let walkStmts : List URAMStmt :=
    (T.anc (T.owner a₀)).reverse.map fun i => T.updateNodeProg B0 S i baseR
  .seq (progEncodeTuple keyRegs S0 (S0 + 1) (S0 + 2))
    (.seq (.instr (.kStore (atomBank B0 a₀) S0 valKReg))
      (.seq (seqFold walkStmts) (T.updateRootProg B0 S baseR)))

public theorem updateAtomEntryProg_valid {K : Type*} [CommSemiring K] {ops : URAMOps K}
    (B0 : ℕ) (S : SumMaintainable ops) (a₀ : Fin Q.atoms.length) (baseR valKReg : ℕ) :
    (T.updateAtomEntryProg B0 S a₀ baseR valKReg).Valid ops := by
  refine ⟨progEncodeTuple_valid ops _ _ _ _, trivial, seqFold_valid ops fun s hs => ?_,
    T.updateRootProg_valid B0 S baseR⟩
  rcases List.mem_map.mp hs with ⟨i, _, rfl⟩
  exact T.updateNodeProg_valid B0 S i baseR

/-- Constant step bound for `updateAtomEntryProg` at atom `a₀`. -/
@[expose] public noncomputable def updateAtomEntryBound {K : Type*} [CommSemiring K]
    {ops : URAMOps K} (S : SumMaintainable ops) (a₀ : Fin Q.atoms.length) : ℕ :=
  7 * (T.anc (T.owner a₀)).length + 2 +
    ((T.anc (T.owner a₀)).reverse.map (T.updateNodeBound S)).sum +
    T.updateRootBound S

/-- Specification of `updateAtomEntryProg`: transitions `VTreeMemInv A` to
`VTreeMemInv (singleAtomUpdate A a₀ κ₀ v)` in constant time, preserving all `nReg r < baseR` and
all memory banks `b < B0`. -/
public theorem updateAtomEntryProg_exec {K : Type*} [CommSemiring K] {ops : URAMOps K}
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical) (S : SumMaintainable ops) (B0 : ℕ)
    (A : T.VTreeState K) (a₀ : Fin Q.atoms.length)
    (κ₀ : Fin (T.anc (T.owner a₀)).length → ℕ+) (baseR valKReg : ℕ) {σ : URAMState K}
    (hinv : T.VTreeMemInv hno hqh S B0 A σ)
    (hregs : ∀ r : Fin (T.anc (T.owner a₀)).length, σ.nReg (baseR + r.val) = (κ₀ r).val) :
    let v := σ.kReg valKReg
    ∃ σ' t, URAMExec ops (T.updateAtomEntryProg B0 S a₀ baseR valKReg) σ σ' t ∧
      t ≤ T.updateAtomEntryBound S a₀ ∧
      T.VTreeMemInv hno hqh S B0 (T.singleAtomUpdate A a₀ κ₀ v) σ' ∧
      (∀ r < baseR + T.vars.length, σ'.nReg r = σ.nReg r) ∧
      (∀ b, b < B0 → σ'.nMem b = σ.nMem b ∧ σ'.kMem b = σ.kMem b) := by
  classical
  intro v
  let S0 := baseR + T.vars.length
  let keyRegs : Fin (T.anc (T.owner a₀)).length → ℕ := fun r => baseR + r.val
  have hanc_le : (T.anc (T.owner a₀)).length ≤ T.vars.length := by
    have hcard := Finset.card_le_card (Finset.subset_univ (T.anc (T.owner a₀)).toFinset)
    rw [List.toFinset_card_of_nodup (T.anc_nodup _), Finset.card_fin] at hcard; exact hcard
  -- Step 1: encode `κ₀` into `nReg S0`
  rcases progEncodeTuple_exec ops keyRegs (dst := S0) (t₁ := S0 + 1) (t₂ := S0 + 2)
      (by omega) (by omega) (by omega)
      (fun r => ⟨by dsimp [keyRegs, S0]; omega, by dsimp [keyRegs, S0]; omega,
        by dsimp [keyRegs, S0]; omega⟩) σ with
    ⟨σ1, hex1, h1_dst, h1_nm, h1_km, h1_kr, h1_reg⟩
  have h1_nS0 : σ1.nReg S0 = encodePNatTuple κ₀ := by
    rw [h1_dst]; dsimp only [encodePNatTuple_eq]; congr 1; funext r; exact hregs r
  have h1_nr : ∀ r < S0, σ1.nReg r = σ.nReg r := fun r hr =>
    h1_reg r (by omega) (by omega) (by omega)
  -- Step 2: store `v = σ.kReg valKReg` to `atomBank B0 a₀`
  let σ2 := (URAMInstr.kStore (atomBank B0 a₀) S0 valKReg).step ops σ1
  have h2_nm : σ2.nMem = σ.nMem := h1_nm
  have h2_km_other : ∀ b ≠ atomBank B0 a₀, σ2.kMem b = σ.kMem b := fun b hne => by
    change Function.update σ1.kMem (atomBank B0 a₀) _ b = σ.kMem b
    rw [Function.update_of_ne hne]; exact congrFun h1_km b
  have h2_km_same : σ2.kMem (atomBank B0 a₀) =
      Function.update (σ.kMem (atomBank B0 a₀)) (encodePNatTuple κ₀) v := by
    change Function.update σ1.kMem (atomBank B0 a₀) _ (atomBank B0 a₀) = _
    rw [Function.update_self, h1_km, h1_nS0, h1_kr]
  have hinv2 : T.PartialVTreeInv hno hqh S B0 A (T.singleAtomUpdate A a₀ κ₀ v) ∅ σ2 :=
    T.partialVTreeInv_after_atomWrite hno hqh S B0 A a₀ κ₀ v hinv h2_nm h2_km_other h2_km_same
  have h2_nr : ∀ r < S0, σ2.nReg r = σ.nReg r := h1_nr
  have h2_lo : ∀ b < B0, σ2.nMem b = σ.nMem b ∧ σ2.kMem b = σ.kMem b := fun b hb =>
    ⟨congrFun h2_nm b, h2_km_other b (by simp only [atomBank_eq]; omega)⟩
  -- Step 3: walk bottom-up along `(T.anc (T.owner a₀)).reverse`
  let L := (T.anc (T.owner a₀)).reverse
  have hL_pw : L.Pairwise (fun a b => b.val < a.val) := by
    dsimp only [L]; rw [List.pairwise_reverse]; exact T.anc_pairwise_lt (T.owner a₀)
  have hwalk : ∀ (suff pref : List (Fin T.vars.length)),
      L = pref ++ suff →
      ∀ (τ : URAMState K),
        T.PartialVTreeInv hno hqh S B0 A (T.singleAtomUpdate A a₀ κ₀ v)
          (pref.toFinset.image some) τ →
        (∀ r < S0, τ.nReg r = σ.nReg r) →
        (∀ b < B0, τ.nMem b = σ.nMem b ∧ τ.kMem b = σ.kMem b) →
        ∃ τ' tw, URAMExec ops (seqFold (suff.map fun i => T.updateNodeProg B0 S i baseR)) τ τ' tw ∧
          tw ≤ (suff.map (T.updateNodeBound S)).sum ∧
          T.PartialVTreeInv hno hqh S B0 A (T.singleAtomUpdate A a₀ κ₀ v)
            ((pref ++ suff).toFinset.image some) τ' ∧
          (∀ r < S0, τ'.nReg r = σ.nReg r) ∧
          (∀ b < B0, τ'.nMem b = σ.nMem b ∧ τ'.kMem b = σ.kMem b) := by
    intro suff
    induction suff with
    | nil =>
      intro pref _ τ hinvτ hnrτ hloτ
      exact ⟨τ, 0, .skip τ, by simp, by simpa using hinvτ, hnrτ, hloτ⟩
    | cons i rest ih =>
      intro pref hEq τ hinvτ hnrτ hloτ
      have hi_memL : i ∈ L := by rw [hEq]; exact List.mem_append_right _ List.mem_cons_self
      have hi_anc : T.isAnc (some i) (T.owner a₀) := by
        have hmem : i ∈ T.anc (T.owner a₀) := List.mem_reverse.mp hi_memL
        cases ho : T.owner a₀ with
        | none => rw [ho] at hmem; exact absurd hmem List.not_mem_nil
        | some j => rw [ho] at hmem; exact hmem
      have hpw_split := hEq ▸ hL_pw
      rw [List.pairwise_append] at hpw_split
      have hi_not_pref : i ∉ pref := fun h => by
        have hlt := hpw_split.2.2 i h i List.mem_cons_self; omega
      have hnot_done : some i ∉ pref.toFinset.image some := by
        simp only [Finset.mem_image, List.mem_toFinset, Option.some.injEq, exists_eq_right]
        exact hi_not_pref
      have hchild_done : ∀ c : Fin T.vars.length, T.parent c = some i →
          T.isAnc (some c) (T.owner a₀) → some c ∈ pref.toFinset.image some := by
        intro c hpc hc_anc
        have hc_memL : c ∈ L := by
          dsimp only [L]; rw [List.mem_reverse]
          cases ho : T.owner a₀ with
          | none => rw [ho] at hc_anc; exact absurd hc_anc (by simp [isAnc_some, anc_none])
          | some j => rw [ho] at hc_anc; exact hc_anc
        rw [hEq, List.mem_append] at hc_memL
        rcases hc_memL with hc_p | hc_r
        · exact Finset.mem_image.mpr ⟨c, List.mem_toFinset.mpr hc_p, rfl⟩
        · exfalso
          have hlt := T.parent_lt c i hpc
          rcases List.mem_cons.mp hc_r with rfl | hc_rest
          · omega
          · have hgt := (List.pairwise_cons.mp hpw_split.2.1).1 c hc_rest; omega
      have hregs_i : ∀ r : Fin (T.anc (some i)).length,
          τ.nReg (baseR + r.val) = (T.restrictTuple hi_anc κ₀ r).val := by
        intro r
        have hle_i : (T.anc (some i)).length ≤ (T.anc (T.owner a₀)).length :=
          (T.isAnc_prefix hi_anc).length_le
        rw [hnrτ (baseR + r.val) (by dsimp [S0]; omega)]
        exact hregs ⟨r.val, lt_of_lt_of_le r.isLt hle_i⟩
      have hdone_eq : insert (some i) (pref.toFinset.image some) =
          (pref ++ [i]).toFinset.image some := by
        ext x; simp only [Finset.mem_insert, Finset.mem_image, List.mem_toFinset, List.mem_append,
          List.mem_singleton]
        constructor
        · rintro (rfl | ⟨a, ha, rfl⟩)
          · exact ⟨i, Or.inr rfl, rfl⟩
          · exact ⟨a, Or.inl ha, rfl⟩
        · rintro ⟨a, ha | rfl, rfl⟩
          · exact Or.inr ⟨a, ha, rfl⟩
          · exact Or.inl rfl
      have hstep : ∃ τ1 t1, URAMExec ops (T.updateNodeProg B0 S i baseR) τ τ1 t1 ∧
          t1 ≤ T.updateNodeBound S i ∧
          T.PartialVTreeInv hno hqh S B0 A (T.singleAtomUpdate A a₀ κ₀ v)
            (insert (some i) (pref.toFinset.image some)) τ1 ∧
          (∀ r < S0, τ1.nReg r = σ.nReg r) ∧
          (∀ b < B0, τ1.nMem b = σ.nMem b ∧ τ1.kMem b = σ.kMem b) := by
        dsimp only [updateNodeProg, updateNodeBound]
        cases hfind : (List.finRange T.freeVarNodes.length).find?
            (fun idx => decide (T.freeVarNodes[idx] = i)) with
        | some idx =>
          have hfeq : T.freeVarNodes[idx] = i :=
            of_decide_eq_true
              (List.find?_some (p := fun j : Fin T.freeVarNodes.length =>
                decide (T.freeVarNodes[j] = i)) hfind)
          have hhi' : T.isAnc (some T.freeVarNodes[idx]) (T.owner a₀) := hfeq ▸ hi_anc
          have hnd' : some T.freeVarNodes[idx] ∉ pref.toFinset.image some := hfeq ▸ hnot_done
          have hbc' : ∀ c ∈ T.boundChildren (some T.freeVarNodes[idx]),
              T.isAnc (some c) (T.owner a₀) → some c ∈ pref.toFinset.image some := fun c hc =>
            hchild_done c (hfeq ▸ T.parent_of_mem_boundChildren hc)
          have hfc' : ∀ c ∈ T.freeChildren (some T.freeVarNodes[idx]),
              T.isAnc (some c) (T.owner a₀) → some c ∈ pref.toFinset.image some := fun c hc =>
            hchild_done c (hfeq ▸ T.parent_of_mem_freeChildren hc)
          have hregs' : ∀ r : Fin (T.anc (some T.freeVarNodes[idx])).length,
              τ.nReg (baseR + r.val) = (T.restrictTuple hhi' κ₀ r).val := by
            have aux : ∀ (j : Fin T.vars.length) (hj : j = i)
                (hja : T.isAnc (some j) (T.owner a₀)),
                ∀ r : Fin (T.anc (some j)).length,
                  τ.nReg (baseR + r.val) = (T.restrictTuple hja κ₀ r).val := by
              rintro _ rfl _; exact hregs_i
            exact aux T.freeVarNodes[idx] hfeq hhi'
          rcases T.updateFreeNodeProg_exec hno hqh S B0 A a₀ κ₀ v idx hhi' hnd' hbc' hfc' baseR
              hinvτ hregs' with
            ⟨τ1, t1, hex1, ht1, hinv1, hnr1, hlo1⟩
          exact ⟨τ1, t1, hex1, ht1, hfeq ▸ hinv1, fun r hr => (hnr1 r hr).trans (hnrτ r hr),
            fun b hb => ⟨(hlo1 b hb).1.trans (hloτ b hb).1, (hlo1 b hb).2.trans (hloτ b hb).2⟩⟩
        | none =>
          have hbi : T.isFreeNode (some i) = false := by
            by_contra hnf
            have hf : T.isFreeNode (some i) = true := by
              cases h : T.isFreeNode (some i) <;> simp_all
            have hmem : i ∈ T.freeVarNodes := T.mem_freeVarNodes_iff.mpr hf
            rcases List.getElem_of_mem hmem with ⟨k, hk, hget⟩
            have hfalse := List.find?_eq_none.mp hfind ⟨k, hk⟩ (List.mem_finRange _)
            simp [hget] at hfalse
          rcases T.updateBoundNodeProg_exec hno hqh S B0 A a₀ κ₀ v i hbi hi_anc hnot_done
              (fun c hc => hchild_done c (T.parent_of_mem_boundChildren hc)) baseR hinvτ hregs_i
            with ⟨τ1, t1, hex1, ht1, hinv1, hnr1, hlo1⟩
          exact ⟨τ1, t1, hex1, ht1, hinv1, fun r hr => (hnr1 r hr).trans (hnrτ r hr),
            fun b hb => ⟨(hlo1 b hb).1.trans (hloτ b hb).1, (hlo1 b hb).2.trans (hloτ b hb).2⟩⟩
      rcases hstep with ⟨τ1, t1, hex1, ht1, hinv1, hnr1, hlo1⟩
      have hEq' : L = (pref ++ [i]) ++ rest := by simpa [List.append_assoc] using hEq
      rcases ih (pref ++ [i]) hEq' τ1 (hdone_eq ▸ hinv1) hnr1 hlo1 with
        ⟨τ', trest, hexr, htr, hinv', hnr', hlo'⟩
      refine ⟨τ', t1 + trest, .seq hex1 hexr, ?_, ?_, hnr', hlo'⟩
      · simp only [List.map_cons, List.sum_cons]; omega
      · simpa [List.append_assoc] using hinv'
  rcases hwalk L [] rfl σ2 (by simpa using hinv2) h2_nr h2_lo with
    ⟨σ3, tw, hexw, htw, hinv3, h3_nr, h3_lo⟩
  -- Step 4: update root `none` and finish with `partialVTreeInv_finish`
  have hnone_nd : (none : Option (Fin T.vars.length)) ∉ ([] ++ L).toFinset.image some := by
    simp
  have hroot_child : ∀ c : Fin T.vars.length, T.isAnc (some c) (T.owner a₀) →
      some c ∈ ([] ++ L).toFinset.image some := by
    intro c hc
    refine Finset.mem_image.mpr ⟨c, List.mem_toFinset.mpr ?_, rfl⟩
    simp only [List.nil_append, L, List.mem_reverse]
    cases ho : T.owner a₀ with
    | none => rw [ho] at hc; exact absurd hc (by simp [isAnc_some, anc_none])
    | some j => rw [ho] at hc; exact hc
  rcases T.updateRootProg_exec hno hqh S B0 A a₀ κ₀ v hnone_nd
      (fun c _ => hroot_child c) (fun c _ => hroot_child c) baseR hinv3 with
    ⟨σ4, tr, hexr, htr, hinv4, h4_nr, h4_lo⟩
  have hcov : ∀ u, T.isAnc u (T.owner a₀) → u ∈ insert none (([] ++ L).toFinset.image some) := by
    intro u hu
    cases u with
    | none => exact Finset.mem_insert_self _ _
    | some c => exact Finset.mem_insert_of_mem (hroot_child c hu)
  refine ⟨σ4, (7 * (T.anc (T.owner a₀)).length + 1) + (1 + (tw + tr)),
    .seq hex1 (.seq (.instr _ _) (.seq hexw hexr)), ?_,
    T.partialVTreeInv_finish hno hqh S B0 A a₀ κ₀ v hcov hinv4,
    fun r hr => (h4_nr r hr).trans (h3_nr r hr),
    fun b hb => ⟨(h4_lo b hb).1.trans (h3_lo b hb).1, (h4_lo b hb).2.trans (h3_lo b hb).2⟩⟩
  dsimp only [updateAtomEntryBound, L] at htw ⊢; omega

/-! ## 2. Constant-Time Database Update Program (`qhUpdateProg`) -/

/-- Helper: every ancestor index `idx` of a relational atom `Q.atoms[a_idx] = .rel r args` is hit
by some argument position `j : Fin (arity r)` under `T.atomArgPos`. -/
public theorem atomArgPos_surj (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical)
    {a_idx : Fin Q.atoms.length} {r : R} {args : Fin (arity r) → Var}
    (ha : Q.atoms[a_idx] = .rel r args) (idx : Fin (T.anc (T.owner a_idx)).length) :
    ∃ j : Fin (arity r), T.atomArgPos hno hqh a_idx ha j = idx := by
  have hv : T.vars[(T.anc (T.owner a_idx))[idx]] ∈ (Q.atoms[a_idx]).vars := by
    rw [T.atom_vars_eq_anc hno hqh a_idx, List.mem_toFinset, List.mem_map]
    exact ⟨(T.anc (T.owner a_idx))[idx], List.getElem_mem idx.isLt, rfl⟩
  rw [ha] at hv
  rcases Finset.mem_image.mp hv with ⟨j, _, hj⟩
  refine ⟨j, Fin.ext ?_⟩
  have h1 := T.atomArgPos_spec hno hqh a_idx ha j
  have hnod := (List.Nodup.getElem_inj_iff T.vars_nodup).mp (h1.trans hj)
  exact (List.Nodup.getElem_inj_iff (T.anc_nodup _)).mp (Fin.ext hnod)

/-- Helper: two argument positions of a relational atom map to the same ancestor index iff they
carry the same variable. -/
public theorem atomArgPos_eq_iff (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical)
    {a_idx : Fin Q.atoms.length} {r : R} {args : Fin (arity r) → Var}
    (ha : Q.atoms[a_idx] = .rel r args) (j₁ j₂ : Fin (arity r)) :
    T.atomArgPos hno hqh a_idx ha j₁ = T.atomArgPos hno hqh a_idx ha j₂ ↔
      args j₁ = args j₂ := by
  constructor
  · intro h
    rw [← T.atomArgPos_spec hno hqh a_idx ha j₁, ← T.atomArgPos_spec hno hqh a_idx ha j₂]
    exact congrArg (fun idx => T.vars[(T.anc (T.owner a_idx))[idx]]) h
  · intro h
    have h1 := T.atomArgPos_spec hno hqh a_idx ha j₁
    have h2 := T.atomArgPos_spec hno hqh a_idx ha j₂
    have hnod := (List.Nodup.getElem_inj_iff T.vars_nodup).mp ((h1.trans h).trans h2.symm)
    exact Fin.ext ((List.Nodup.getElem_inj_iff (T.anc_nodup _)).mp (Fin.ext hnod))

/-- Constant-time update step for a single atom `a_idx`: checks relation match and repeated-variable
consistency, then updates `atomBank B0 a_idx` and its ancestor path via `updateAtomEntryProg`.
Expects: `nReg 0 = updKind`, `nReg 1 = updRelIdx`, `nReg (2 + j) = t j`, `kMem (B0 - 1) 0 = k`. -/
@[expose] public noncomputable def atomUpdateStepProg {K : Type*} [CommSemiring K]
    {ops : URAMOps K} (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical)
    (L : VocLayout Voc) (maxRelAr : ℕ) (S : SumMaintainable ops)
    (a_idx : Fin Q.atoms.length) : URAMStmt :=
  let B0 := 10 + L.rels.length + 1
  let baseR := 2 + maxRelAr
  let S0 := baseR + T.vars.length
  let flagR := S0
  let tmp1 := S0 + 1
  let tmp2 := S0 + 2
  let tmp3 := S0 + 3
  match ha : Q.atoms[a_idx] with
  | .le _ _ => .skip
  | .rel r args =>
    let ri := L.rels.idxOf r
    let relCheck : URAMStmt :=
      .seq (.instr (.nConst tmp1 ri))
        (.seq (.instr (.nBin .sub tmp2 1 tmp1))
          (.seq (.instr (.nBin .sub tmp3 tmp1 1))
            (.instr (.nBin .add flagR tmp2 tmp3))))
    let eqPairs : List (Fin (arity r) × Fin (arity r)) :=
      ((List.finRange (arity r)).flatMap fun j₁ =>
        (List.finRange (arity r)).map fun j₂ => (j₁, j₂)).filter
        fun p => decide (args p.1 = args p.2)
    let eqChecks : List URAMStmt := eqPairs.map fun p =>
      .seq (.instr (.nBin .sub tmp1 (2 + p.1.val) (2 + p.2.val)))
        (.seq (.instr (.nBin .sub tmp2 (2 + p.2.val) (2 + p.1.val)))
          (.seq (.instr (.nBin .add flagR flagR tmp1))
            (.instr (.nBin .add flagR flagR tmp2))))
    let copyKey : List URAMStmt := (List.finRange (T.anc (T.owner a_idx)).length).map fun idx =>
      let j := Classical.choose (T.atomArgPos_surj hno hqh ha idx)
      .instr (.nCopy (baseR + idx.val) (2 + j.val))
    let keyRegs : Fin (T.anc (T.owner a_idx)).length → ℕ := fun idx => baseR + idx.val
    let bodyProg : URAMStmt :=
      .seq (seqFold copyKey)
        (.seq (progEncodeTuple keyRegs S0 (S0 + 1) (S0 + 2))
          (.seq (.instr (.kLoad 1 (atomBank B0 a_idx) S0))
            (.seq (.instr (.nConst (S0 + 1) 0))
              (.seq (.instr (.kLoad 2 (B0 - 1) (S0 + 1)))
                (.seq (.ifnz 0 (.instr (.kAdd 1 1 2)) (.instr (.kZero 1)))
                  (T.updateAtomEntryProg B0 S a_idx baseR 1))))))
    .seq relCheck (.seq (seqFold eqChecks) (.ifnz flagR .skip bodyProg))

public theorem atomUpdateStepProg_valid {K : Type*} [CommSemiring K] {ops : URAMOps K}
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical)
    (L : VocLayout Voc) (maxRelAr : ℕ) (S : SumMaintainable ops)
    (a_idx : Fin Q.atoms.length) :
    (T.atomUpdateStepProg hno hqh L maxRelAr S a_idx).Valid ops := by
  dsimp only [atomUpdateStepProg]
  split
  · trivial
  · refine ⟨⟨trivial, trivial, trivial, trivial⟩, seqFold_valid ops fun s hs => ?_,
      ⟨trivial, seqFold_valid ops fun s hs => ?_, progEncodeTuple_valid ops _ _ _ _,
        trivial, trivial, trivial, ⟨trivial, trivial⟩,
        T.updateAtomEntryProg_valid _ S a_idx _ 1⟩⟩
    · rcases List.mem_map.mp hs with ⟨_, _, rfl⟩; exact ⟨trivial, trivial, trivial, trivial⟩
    · rcases List.mem_map.mp hs with ⟨_, _, rfl⟩; trivial

/-- Step bound for `atomUpdateStepProg` at atom `a_idx`. -/
@[expose] public noncomputable def atomUpdateStepBound {K : Type*} [CommSemiring K]
    {ops : URAMOps K} (S : SumMaintainable ops) (a_idx : Fin Q.atoms.length) : ℕ :=
  match Q.atoms[a_idx] with
  | .le _ _ => 1
  | .rel r _ =>
    4 + 4 * (arity r * arity r) + 1 +
      (T.anc (T.owner a_idx)).length + (7 * (T.anc (T.owner a_idx)).length + 1) + 5 +
      T.updateAtomEntryBound S a_idx

/-- Full constant-time database update program `qhUpdateProg`: saves `kReg 0` into `kMem (B0 - 1) 0`
and executes `atomUpdateStepProg` for each atom `a_idx ∈ List.finRange Q.atoms.length`. -/
@[expose] public noncomputable def qhUpdateProg {K : Type*} [CommSemiring K] {ops : URAMOps K}
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical)
    (L : VocLayout Voc) (maxRelAr : ℕ) (S : SumMaintainable ops) : URAMStmt :=
  let B0 := 10 + L.rels.length + 1
  let S0 := 2 + maxRelAr + T.vars.length
  .seq (.instr (.nConst S0 0))
    (.seq (.instr (.kStore (B0 - 1) S0 0))
      (seqFold ((List.finRange Q.atoms.length).map
        (T.atomUpdateStepProg hno hqh L maxRelAr S))))

public theorem qhUpdateProg_valid {K : Type*} [CommSemiring K] {ops : URAMOps K}
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical)
    (L : VocLayout Voc) (maxRelAr : ℕ) (S : SumMaintainable ops) :
    (T.qhUpdateProg hno hqh L maxRelAr S).Valid ops :=
  ⟨trivial, trivial, seqFold_valid ops fun s hs => by
    rcases List.mem_map.mp hs with ⟨a, _, rfl⟩
    exact T.atomUpdateStepProg_valid hno hqh L maxRelAr S a⟩

/-- Constant step bound for `qhUpdateProg`. -/
@[expose] public noncomputable def qhUpdateBound {K : Type*} [CommSemiring K] {ops : URAMOps K}
    (S : SumMaintainable ops) : ℕ :=
  2 + ((List.finRange Q.atoms.length).map (T.atomUpdateStepBound S)).sum

/-- Predicate expressing that the update buffer (`nReg 0..1+arity`, `kMem (10 + L.rels.length) 0`)
holds the update `u`. -/
@[expose] public def updateBufLoaded {K : Type*}
    (L : VocLayout Voc) (u : Database.Update K Voc) (σ : URAMState K) : Prop :=
  match u with
  | .insert r₀ _ t₀ k =>
    σ.nReg 0 = 1 ∧ σ.nReg 1 = L.rels.idxOf r₀ ∧
    (∀ j : Fin (arity r₀), σ.nReg (2 + j.val) = (t₀ j).val) ∧
    σ.kMem (10 + L.rels.length) 0 = k
  | .delete r₀ _ t₀ =>
    σ.nReg 0 = 0 ∧ σ.nReg 1 = L.rels.idxOf r₀ ∧
    (∀ j : Fin (arity r₀), σ.nReg (2 + j.val) = (t₀ j).val)

/-- Specification of `atomUpdateStepProg`: applies `T.atomUpdateEffect hno hqh A u a_idx` to
`VTreeMemInv A`, preserving input registers `< 2 + maxRelAr` and all banks `< B0`. -/
public theorem atomUpdateStepProg_exec {K : Type*} [CommSemiring K] {ops : URAMOps K}
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical)
    (L : VocLayout Voc) {maxRelAr : ℕ} (hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr)
    (S : SumMaintainable ops) (A : T.VTreeState K) (u : Database.Update K Voc)
    (a_idx : Fin Q.atoms.length) {σ : URAMState K}
    (hinv : T.VTreeMemInv hno hqh S (10 + L.rels.length + 1) A σ)
    (hupd : updateBufLoaded L u σ) :
    let B0 := 10 + L.rels.length + 1
    let A' := match T.atomUpdateEffect hno hqh A u a_idx with
      | none => A
      | some (κ₀, newV) => T.singleAtomUpdate A a_idx κ₀ newV
    ∃ σ' t, URAMExec ops (T.atomUpdateStepProg hno hqh L maxRelAr S a_idx) σ σ' t ∧
      t ≤ T.atomUpdateStepBound S a_idx ∧
      T.VTreeMemInv hno hqh S B0 A' σ' ∧
      (∀ r < 2 + maxRelAr, σ'.nReg r = σ.nReg r) ∧
      (∀ b, b < B0 → σ'.nMem b = σ.nMem b ∧ σ'.kMem b = σ.kMem b) := by
  classical
  intro B0 A'
  let baseR := 2 + maxRelAr
  let S0 := baseR + T.vars.length
  cases ha : Q.atoms[a_idx] with
  | le x c =>
    have hrel : (Q.atoms[a_idx]).isRel = true := hno _ (List.getElem_mem a_idx.isLt)
    rw [ha] at hrel; exact absurd hrel (by simp [CQAtom.isRel_eq])
  | rel r args =>
    have hr_voc : r ∈ Voc.rels := by
      have hov : CQAtom.OverVoc Voc Q.atoms[a_idx] :=
        Q.atoms_overVoc _ (List.getElem_mem a_idx.isLt)
      rw [ha] at hov; exact hov
    have har_le : arity r ≤ maxRelAr := hmax r hr_voc
    have hbase_le : 2 + arity r ≤ baseR := by dsimp [baseR]; omega
    let ri := L.rels.idxOf r
    let eqPairs : List (Fin (arity r) × Fin (arity r)) :=
      ((List.finRange (arity r)).flatMap fun j₁ =>
        (List.finRange (arity r)).map fun j₂ => (j₁, j₂)).filter
        fun p => decide (args p.1 = args p.2)
    -- Step 1: check `nReg 1 == ri`
    let σ1 := (URAMInstr.nConst (S0 + 1) ri).step ops σ
    let σ2 := (URAMInstr.nBin .sub (S0 + 2) 1 (S0 + 1)).step ops σ1
    let σ3 := (URAMInstr.nBin .sub (S0 + 3) (S0 + 1) 1).step ops σ2
    let σ4 := (URAMInstr.nBin .add S0 (S0 + 2) (S0 + 3)).step ops σ3
    have hex_rel : URAMExec ops
        (.seq (.instr (.nConst (S0 + 1) ri))
          (.seq (.instr (.nBin .sub (S0 + 2) 1 (S0 + 1)))
            (.seq (.instr (.nBin .sub (S0 + 3) (S0 + 1) 1))
              (.instr (.nBin .add S0 (S0 + 2) (S0 + 3)))))) σ σ4 4 :=
      .seq (.instr _ _) (.seq (.instr _ _) (.seq (.instr _ _) (.instr _ _)))
    have h4_flag : σ4.nReg S0 = (σ.nReg 1 - ri) + (ri - σ.nReg 1) := by
      simp [σ4, σ3, σ2, σ1, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq,
        Function.update_of_ne (by omega : 1 ≠ S0 + 1)]
    have h4_nr : ∀ q < baseR, σ4.nReg q = σ.nReg q := fun q hq => by
      simp [σ4, σ3, σ2, σ1, URAMInstr.step_eq, URAMState.setNReg_eq,
        Function.update_of_ne (by omega : q ≠ S0),
        Function.update_of_ne (by omega : q ≠ S0 + 3),
        Function.update_of_ne (by omega : q ≠ S0 + 2),
        Function.update_of_ne (by omega : q ≠ S0 + 1)]
    have h4_nm : σ4.nMem = σ.nMem := rfl
    have h4_km : σ4.kMem = σ.kMem := rfl
    -- Step 2: check `eqPairs`
    have heq_loop : ∀ (ps : List (Fin (arity r) × Fin (arity r))) (τ : URAMState K),
        (∀ q < baseR, τ.nReg q = σ.nReg q) → τ.nMem = σ.nMem → τ.kMem = σ.kMem →
        ∃ τ', URAMExec ops (seqFold (ps.map fun p =>
            .seq (.instr (.nBin .sub (S0 + 1) (2 + p.1.val) (2 + p.2.val)))
              (.seq (.instr (.nBin .sub (S0 + 2) (2 + p.2.val) (2 + p.1.val)))
                (.seq (.instr (.nBin .add S0 S0 (S0 + 1)))
                  (.instr (.nBin .add S0 S0 (S0 + 2))))))) τ τ' (4 * ps.length) ∧
          (τ'.nReg S0 = 0 ↔ τ.nReg S0 = 0 ∧
            ∀ p ∈ ps, σ.nReg (2 + p.1.val) = σ.nReg (2 + p.2.val)) ∧
          (∀ q < baseR, τ'.nReg q = σ.nReg q) ∧
          τ'.nMem = σ.nMem ∧ τ'.kMem = σ.kMem := by
      intro ps
      induction ps with
      | nil =>
        intro τ hnr hnm hkm
        exact ⟨τ, .skip τ, by simp, hnr, hnm, hkm⟩
      | cons p rest ih =>
        intro τ hnr hnm hkm
        let τ1 := (URAMInstr.nBin .sub (S0 + 1) (2 + p.1.val) (2 + p.2.val)).step ops τ
        let τ2 := (URAMInstr.nBin .sub (S0 + 2) (2 + p.2.val) (2 + p.1.val)).step ops τ1
        let τ3 := (URAMInstr.nBin .add S0 S0 (S0 + 1)).step ops τ2
        let τ4 := (URAMInstr.nBin .add S0 S0 (S0 + 2)).step ops τ3
        have hp1 : 2 + p.1.val < baseR := by have := p.1.isLt; omega
        have hp2 : 2 + p.2.val < baseR := by have := p.2.isLt; omega
        have h4f : τ4.nReg S0 =
            τ.nReg S0 + (σ.nReg (2 + p.1.val) - σ.nReg (2 + p.2.val)) +
              (σ.nReg (2 + p.2.val) - σ.nReg (2 + p.1.val)) := by
          simp [τ4, τ3, τ2, τ1, URAMInstr.step_eq, URAMState.setNReg_eq, NBinOp.eval_eq,
            Function.update_of_ne (by omega : 2 + p.1.val ≠ S0 + 1),
            Function.update_of_ne (by omega : 2 + p.2.val ≠ S0 + 1),
            hnr _ hp1, hnr _ hp2]
        have h4nr' : ∀ q < baseR, τ4.nReg q = σ.nReg q := fun q hq => by
          simp [τ4, τ3, τ2, τ1, URAMInstr.step_eq, URAMState.setNReg_eq,
            Function.update_of_ne (by omega : q ≠ S0),
            Function.update_of_ne (by omega : q ≠ S0 + 2),
            Function.update_of_ne (by omega : q ≠ S0 + 1), hnr q hq]
        rcases ih τ4 h4nr' hnm hkm with ⟨τ', hex', hiff', hnr', hnm', hkm'⟩
        have hlen : 4 + 4 * rest.length = 4 * (p :: rest).length := by simp; omega
        refine ⟨τ', hlen ▸ .seq (.seq (.instr _ _) (.seq (.instr _ _)
            (.seq (.instr _ _) (.instr _ _)))) hex', ?_, hnr', hnm', hkm'⟩
        rw [hiff', h4f]
        simp only [List.mem_cons, forall_eq_or_imp]
        have hsum0 : τ.nReg S0 + (σ.nReg (2 + p.1.val) - σ.nReg (2 + p.2.val)) +
              (σ.nReg (2 + p.2.val) - σ.nReg (2 + p.1.val)) = 0 ↔
            τ.nReg S0 = 0 ∧ σ.nReg (2 + p.1.val) = σ.nReg (2 + p.2.val) := by omega
        rw [hsum0, and_assoc]
    rcases heq_loop eqPairs σ4 h4_nr h4_nm h4_km with ⟨σ5, hex5, h5_iff, h5_nr, h5_nm, h5_km⟩
    have hlen_eqP : eqPairs.length ≤ arity r * arity r := by
      have hle := List.length_filter_le (fun p : Fin (arity r) × Fin (arity r) =>
        decide (args p.1 = args p.2)) ((List.finRange (arity r)).flatMap fun j₁ =>
          (List.finRange (arity r)).map fun j₂ => (j₁, j₂))
      have hfl : ((List.finRange (arity r)).flatMap fun j₁ =>
          (List.finRange (arity r)).map fun j₂ => (j₁, j₂)).length = arity r * arity r := by
        simp [List.length_flatMap]
      dsimp only [eqPairs]; omega
    -- Extract the update's `(r₀, hr₀, t₀, kind, k)` uniformly
    have h5_zero_iff : ∀ (r₀ : R) (hr₀ : r₀ ∈ Voc.rels) (t₀ : Fin (arity r₀) → ℕ+),
        σ.nReg 1 = L.rels.idxOf r₀ →
        (∀ j : Fin (arity r₀), σ.nReg (2 + j.val) = (t₀ j).val) →
        (σ5.nReg S0 = 0 ↔ ∃ hr : r = r₀, TupleMatchesVars (hr ▸ t₀) args) := by
      intro r₀ hr₀ t₀ hr1 hrt
      rw [h5_iff, h4_flag, hr1]
      have hidx_iff : L.rels.idxOf r₀ = ri ↔ r = r₀ := by
        dsimp only [ri]
        constructor
        · intro h
          have hm1 : r₀ ∈ L.rels := (L.rels_mem r₀).mpr hr₀
          have hm2 : r ∈ L.rels := (L.rels_mem r).mpr hr_voc
          have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hm1)
          have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hm2)
          have hget : L.rels[L.rels.idxOf r₀]'(List.idxOf_lt_length_of_mem hm1) =
              L.rels[L.rels.idxOf r]'(List.idxOf_lt_length_of_mem hm2) := by
            simp only [h]
          exact (h2.symm.trans hget.symm).trans h1
        · rintro rfl; rfl
      constructor
      · intro ⟨hrel0, heqp⟩
        have hr_eq : r = r₀ := hidx_iff.mp (by omega)
        subst hr_eq
        refine ⟨rfl, fun j₁ j₂ hargs => ?_⟩
        have hmem : (j₁, j₂) ∈ eqPairs := by
          simp [eqPairs, hargs]
        have hval := heqp (j₁, j₂) hmem
        rw [hrt j₁, hrt j₂] at hval
        exact PNat.eq hval
      · rintro ⟨rfl, htm⟩
        change TupleMatchesVars t₀ args at htm
        refine ⟨by omega, fun p hp => ?_⟩
        have hargs : args p.1 = args p.2 := of_decide_eq_true (List.mem_filter.mp hp).2
        rw [hrt p.1, hrt p.2, htm p.1 p.2 hargs]
    -- Helper: run the `bodyProg` when `σ5.nReg S0 = 0`
    have hbody_run : ∀ (r₀ : R) (hr₀ : r₀ ∈ Voc.rels) (t₀ : Fin (arity r₀) → ℕ+) (newV : K),
        σ5.nReg S0 = 0 →
        ∀ (hr : r = r₀),
        let t : Fin (arity r) → ℕ+ := hr ▸ t₀
        TupleMatchesVars t args →
        (∀ j : Fin (arity r), σ.nReg (2 + j.val) = (t j).val) →
        (let κ₀ : Fin (T.anc (T.owner a_idx)).length → ℕ+ := fun idx =>
          if h : ∃ j : Fin (arity r), T.atomArgPos hno hqh a_idx ha j = idx then
            t (Classical.choose h)
          else 1
         newV = if σ.nReg 0 ≠ 0 then A a_idx κ₀ + σ.kMem (B0 - 1) 0 else 0) →
        let κ₀ : Fin (T.anc (T.owner a_idx)).length → ℕ+ := fun idx =>
          if h : ∃ j : Fin (arity r), T.atomArgPos hno hqh a_idx ha j = idx then
            t (Classical.choose h)
          else 1
        let copyKey : List URAMStmt :=
          (List.finRange (T.anc (T.owner a_idx)).length).map fun idx =>
            let j := Classical.choose (T.atomArgPos_surj hno hqh ha idx)
            .instr (.nCopy (baseR + idx.val) (2 + j.val))
        let keyRegs : Fin (T.anc (T.owner a_idx)).length → ℕ := fun idx => baseR + idx.val
        let bodyProg : URAMStmt :=
          .seq (seqFold copyKey)
            (.seq (progEncodeTuple keyRegs S0 (S0 + 1) (S0 + 2))
              (.seq (.instr (.kLoad 1 (atomBank B0 a_idx) S0))
                (.seq (.instr (.nConst (S0 + 1) 0))
                  (.seq (.instr (.kLoad 2 (B0 - 1) (S0 + 1)))
                    (.seq (.ifnz 0 (.instr (.kAdd 1 1 2)) (.instr (.kZero 1)))
                      (T.updateAtomEntryProg B0 S a_idx baseR 1))))))
        ∃ σ' t_b, URAMExec ops bodyProg σ5 σ' t_b ∧
          t_b ≤ (T.anc (T.owner a_idx)).length + (7 * (T.anc (T.owner a_idx)).length + 1) + 5 +
            T.updateAtomEntryBound S a_idx ∧
          T.VTreeMemInv hno hqh S B0 (T.singleAtomUpdate A a_idx κ₀ newV) σ' ∧
          (∀ q < baseR, σ'.nReg q = σ.nReg q) ∧
          (∀ b < B0, σ'.nMem b = σ.nMem b ∧ σ'.kMem b = σ.kMem b) := by
      intro r₀ hr₀ t₀ newV _ hr t htm hrt hnewV κ₀ copyKey keyRegs bodyProg
      have hκ₀_eq : ∀ idx : Fin (T.anc (T.owner a_idx)).length,
          κ₀ idx = t (Classical.choose (T.atomArgPos_surj hno hqh ha idx)) := by
        intro idx
        have hex : ∃ j : Fin (arity r), T.atomArgPos hno hqh a_idx ha j = idx :=
          T.atomArgPos_surj hno hqh ha idx
        dsimp only [κ₀]; simp only [hex, ↓reduceDIte]
      -- Copy key registers into `baseR .. baseR + d - 1`
      have hcopy : ∀ (l : List (Fin (T.anc (T.owner a_idx)).length)), l.Nodup →
          ∀ (τ : URAMState K), (∀ q < baseR, τ.nReg q = σ.nReg q) →
            τ.nMem = σ.nMem → τ.kMem = σ.kMem →
            ∃ τ', URAMExec ops (seqFold (l.map fun idx =>
              .instr (.nCopy (baseR + idx.val)
                (2 + (Classical.choose (T.atomArgPos_surj hno hqh ha idx)).val)))) τ τ' l.length ∧
              (∀ idx ∈ l, τ'.nReg (baseR + idx.val) = (κ₀ idx).val) ∧
              (∀ r, (∀ idx ∈ l, r ≠ baseR + idx.val) → τ'.nReg r = τ.nReg r) ∧
              τ'.nMem = σ.nMem ∧ τ'.kMem = σ.kMem := by
        intro l; induction l with
        | nil =>
          intro _ τ _ hnm hkm
          exact ⟨τ, .skip τ, (fun _ h => nomatch h), (fun _ _ => rfl), hnm, hkm⟩
        | cons idx rest ih =>
          intro hnd τ hnr hnm hkm
          rw [List.nodup_cons] at hnd
          let j := Classical.choose (T.atomArgPos_surj hno hqh ha idx)
          let τ1 := (URAMInstr.nCopy (baseR + idx.val) (2 + j.val)).step ops τ
          have h1_nr : ∀ q < baseR, τ1.nReg q = σ.nReg q := fun q hq => by
            simp [τ1, URAMInstr.step_eq, URAMState.setNReg_eq,
              Function.update_of_ne (by omega : q ≠ baseR + idx.val), hnr q hq]
          have h1_idx : τ1.nReg (baseR + idx.val) = (κ₀ idx).val := by
            rw [hκ₀_eq idx]
            simp only [τ1, URAMInstr.step_eq, URAMState.setNReg_eq, Function.update_self]
            rw [hnr (2 + j.val) (by have := j.isLt; omega), hrt j]
          rcases ih hnd.2 τ1 h1_nr hnm hkm with ⟨τ', hex', hrest', hpres', hnm', hkm'⟩
          have hlen : 1 + rest.length = (idx :: rest).length := by simp; omega
          refine ⟨τ', hlen ▸ .seq (.instr _ _) hex', ?_, ?_, hnm', hkm'⟩
          · intro i' hi'
            rcases List.mem_cons.mp hi' with rfl | hi_rest
            · rw [hpres' (baseR + i'.val) (fun k hk heq => hnd.1 (by
                have : i' = k := Fin.ext (by omega); exact this ▸ hk))]
              exact h1_idx
            · exact hrest' i' hi_rest
          · intro r hr
            rw [hpres' r (fun k hk => hr k (List.mem_cons_of_mem _ hk))]
            simp [τ1, URAMInstr.step_eq, URAMState.setNReg_eq,
              Function.update_of_ne (hr idx List.mem_cons_self)]
      rcases hcopy (List.finRange (T.anc (T.owner a_idx)).length) (List.nodup_finRange _)
          σ5 h5_nr h5_nm h5_km with ⟨σ6, hex6, h6_key, h6_pres, h6_nm, h6_km⟩
      have h6_nr : ∀ q < baseR, σ6.nReg q = σ.nReg q := fun q hq =>
        (h6_pres q (fun idx _ => by omega)).trans (h5_nr q hq)
      have h6_k : ∀ idx : Fin (T.anc (T.owner a_idx)).length,
          σ6.nReg (baseR + idx.val) = (κ₀ idx).val := fun idx =>
        h6_key idx (List.mem_finRange idx)
      have hanc_le : (T.anc (T.owner a_idx)).length ≤ T.vars.length := by
        have hcard := Finset.card_le_card (Finset.subset_univ (T.anc (T.owner a_idx)).toFinset)
        rw [List.toFinset_card_of_nodup (T.anc_nodup _), Finset.card_fin] at hcard; exact hcard
      -- Encode `κ₀` into `nReg S0`
      rcases progEncodeTuple_exec ops keyRegs (dst := S0) (t₁ := S0 + 1) (t₂ := S0 + 2)
          (by omega) (by omega) (by omega)
          (fun idx => ⟨by dsimp [keyRegs, S0]; omega, by dsimp [keyRegs, S0]; omega,
            by dsimp [keyRegs, S0]; omega⟩) σ6 with
        ⟨σ7, hex7, h7_dst, h7_nm, h7_km, _, h7_reg⟩
      have h7_nS0 : σ7.nReg S0 = encodePNatTuple κ₀ := by
        rw [h7_dst]; dsimp only [encodePNatTuple_eq]; congr 1; funext idx; exact h6_k idx
      have h7_nr : ∀ q < baseR, σ7.nReg q = σ.nReg q := fun q hq =>
        (h7_reg q (by dsimp [S0]; omega) (by dsimp [S0]; omega) (by dsimp [S0]; omega)).trans
          (h6_nr q hq)
      have h7_k : ∀ idx : Fin (T.anc (T.owner a_idx)).length,
          σ7.nReg (baseR + idx.val) = (κ₀ idx).val := fun idx =>
        (h7_reg _ (by dsimp [S0]; omega) (by dsimp [S0]; omega) (by dsimp [S0]; omega)).trans
          (h6_k idx)
      -- Load old atom weight into `kReg 1`, update weight into `kReg 2`, compute `newV`
      -- into `kReg 1`
      let σ8 := (URAMInstr.kLoad 1 (atomBank B0 a_idx) S0).step ops σ7
      let σ9 := (URAMInstr.nConst (S0 + 1) 0).step ops σ8
      let σ10 := (URAMInstr.kLoad 2 (B0 - 1) (S0 + 1)).step ops σ9
      have h10_k1 : σ10.kReg 1 = A a_idx κ₀ := by
        change Function.update σ9.kReg 2 (σ9.kMem (B0 - 1) (σ9.nReg (S0 + 1))) 1 = _
        rw [Function.update_of_ne (by omega : (1 : ℕ) ≠ 2)]
        change Function.update σ7.kReg 1 (σ7.kMem (atomBank B0 a_idx) (σ7.nReg S0)) 1 = _
        rw [Function.update_self, h7_km, h6_km, h7_nS0]
        exact hinv.1 a_idx κ₀
      have h10_k2 : σ10.kReg 2 = σ.kMem (B0 - 1) 0 := by
        change Function.update σ9.kReg 2 (σ9.kMem (B0 - 1) (σ9.nReg (S0 + 1))) 2 = _
        rw [Function.update_self]
        have h9_n : σ9.nReg (S0 + 1) = 0 := by
          simp [σ9, URAMInstr.step_eq, URAMState.setNReg_eq]
        rw [h9_n]; change σ7.kMem (B0 - 1) 0 = _; rw [h7_km, h6_km]
      have h10_n0 : σ10.nReg 0 = σ.nReg 0 := by
        change Function.update σ8.nReg (S0 + 1) 0 0 = _
        rw [Function.update_of_ne (by dsimp [S0, baseR]; omega)]
        exact h7_nr 0 (by dsimp [baseR]; omega)
      have h10_nr : ∀ q < baseR, σ10.nReg q = σ.nReg q := fun q hq => by
        change Function.update σ8.nReg (S0 + 1) 0 q = _
        rw [Function.update_of_ne (by dsimp [S0]; omega)]
        exact h7_nr q hq
      have h10_k : ∀ idx : Fin (T.anc (T.owner a_idx)).length,
          σ10.nReg (baseR + idx.val) = (κ₀ idx).val := fun idx => by
        change Function.update σ8.nReg (S0 + 1) 0 (baseR + idx.val) = _
        rw [Function.update_of_ne (by dsimp [S0]; omega)]
        exact h7_k idx
      have h10_nm : σ10.nMem = σ.nMem := h7_nm.trans h6_nm
      have h10_km : σ10.kMem = σ.kMem := h7_km.trans h6_km
      have hbranch : ∃ σ11,
          URAMExec ops (.ifnz 0 (.instr (.kAdd 1 1 2)) (.instr (.kZero 1))) σ10 σ11 2 ∧
          σ11.kReg 1 = newV ∧
          (∀ q < baseR, σ11.nReg q = σ.nReg q) ∧
          (∀ idx : Fin (T.anc (T.owner a_idx)).length,
            σ11.nReg (baseR + idx.val) = (κ₀ idx).val) ∧
          σ11.nMem = σ.nMem ∧ σ11.kMem = σ.kMem := by
        by_cases hk0 : σ.nReg 0 = 0
        · let σ11 := (URAMInstr.kZero 1).step ops σ10
          refine ⟨σ11, .ifnz_false (by rw [h10_n0, hk0]) (.instr _ _), ?_, h10_nr, h10_k,
            h10_nm, h10_km⟩
          rw [hnewV]; simp [hk0, σ11, URAMInstr.step_eq, URAMState.setKReg_eq]
        · let σ11 := (URAMInstr.kAdd 1 1 2).step ops σ10
          refine ⟨σ11, .ifnz_true (by rw [h10_n0]; exact hk0) (.instr _ _), ?_, h10_nr, h10_k,
            h10_nm, h10_km⟩
          rw [hnewV]; simp only [ne_eq, hk0, not_false_eq_true, ↓reduceIte]
          change Function.update σ10.kReg 1 (σ10.kReg 1 + σ10.kReg 2) 1 = _
          rw [Function.update_self, h10_k1, h10_k2]
      rcases hbranch with ⟨σ11, hex11, h11_k1, h11_nr, h11_k, h11_nm, h11_km⟩
      -- Apply `updateAtomEntryProg_exec`
      have hinv11 : T.VTreeMemInv hno hqh S B0 A σ11 := by
        rcases hinv with ⟨hat, hbd, hfr, hrt⟩
        exact ⟨by simpa [h11_km] using hat,
          fun i hb => ⟨by simpa [h11_km] using (hbd i hb).1,
            sumShiftedInv_frame S _ _ (σ₁ := σ) (fun b _ _ =>
              ⟨congrFun h11_nm.symm b, congrFun h11_km.symm b⟩) (hbd i hb).2⟩,
          fun idx => ⟨by simpa [h11_nm] using (hfr idx).1, by simpa [h11_nm] using (hfr idx).2.1,
            let ⟨rep⟩ := (hfr idx).2.2
            ⟨rep.frame fun b _ _ => ⟨congrFun h11_nm.symm b, congrFun h11_km.symm b⟩⟩⟩,
          let ⟨rep⟩ := hrt
          ⟨rep.frame fun b _ _ => ⟨congrFun h11_nm.symm b, congrFun h11_km.symm b⟩⟩⟩
      rcases T.updateAtomEntryProg_exec hno hqh S B0 A a_idx κ₀ baseR 1 hinv11 h11_k with
        ⟨σ12, t12, hex12, ht12, hinv12, h12_nr, h12_lo⟩
      rw [h11_k1] at hinv12
      have hex6' : URAMExec ops (seqFold copyKey) σ5 σ6 (T.anc (T.owner a_idx)).length := by
        simpa only [List.length_finRange] using hex6
      refine ⟨σ12, (T.anc (T.owner a_idx)).length +
          ((7 * (T.anc (T.owner a_idx)).length + 1) + (1 + (1 + (1 + (2 + t12))))),
        .seq hex6' (.seq hex7 (.seq (.instr _ _) (.seq (.instr _ _)
          (.seq (.instr _ _) (.seq hex11 hex12))))),
        by omega, hinv12,
        fun q hq => (h12_nr q (by omega)).trans (h11_nr q hq),
        fun b hb => ⟨(h12_lo b hb).1.trans (congrFun h11_nm b),
          (h12_lo b hb).2.trans (congrFun h11_km b)⟩⟩
    -- Now dispatch on `u` (`.insert` vs `.delete`) and whether `σ5.nReg S0 = 0`
    have hprog_eq : T.atomUpdateStepProg hno hqh L maxRelAr S a_idx =
        .seq (.seq (.instr (.nConst (S0 + 1) ri))
          (.seq (.instr (.nBin .sub (S0 + 2) 1 (S0 + 1)))
            (.seq (.instr (.nBin .sub (S0 + 3) (S0 + 1) 1))
              (.instr (.nBin .add S0 (S0 + 2) (S0 + 3))))))
          (.seq (seqFold (eqPairs.map fun p =>
              .seq (.instr (.nBin .sub (S0 + 1) (2 + p.1.val) (2 + p.2.val)))
                (.seq (.instr (.nBin .sub (S0 + 2) (2 + p.2.val) (2 + p.1.val)))
                  (.seq (.instr (.nBin .add S0 S0 (S0 + 1)))
                    (.instr (.nBin .add S0 S0 (S0 + 2)))))))
            (.ifnz S0 .skip
              (.seq (seqFold ((List.finRange (T.anc (T.owner a_idx)).length).map fun idx =>
                .instr (.nCopy (baseR + idx.val)
                  (2 + (Classical.choose (T.atomArgPos_surj hno hqh ha idx)).val))))
                (.seq (progEncodeTuple (fun idx : Fin (T.anc (T.owner a_idx)).length =>
                    baseR + idx.val) S0 (S0 + 1) (S0 + 2))
                  (.seq (.instr (.kLoad 1 (atomBank B0 a_idx) S0))
                    (.seq (.instr (.nConst (S0 + 1) 0))
                      (.seq (.instr (.kLoad 2 (B0 - 1) (S0 + 1)))
                        (.seq (.ifnz 0 (.instr (.kAdd 1 1 2)) (.instr (.kZero 1)))
                          (T.updateAtomEntryProg B0 S a_idx baseR 1))))))))) := by
      dsimp only [atomUpdateStepProg]
      split
      · rename_i x c hle; rw [ha] at hle; cases hle
      · rename_i r' args' hrel
        have hEq : CQAtom.rel r args = CQAtom.rel r' args' := ha.symm.trans hrel
        cases hEq; rfl
    have hbd_eq : T.atomUpdateStepBound S a_idx =
        4 + 4 * (arity r * arity r) + 1 +
          (T.anc (T.owner a_idx)).length + (7 * (T.anc (T.owner a_idx)).length + 1) + 5 +
          T.updateAtomEntryBound S a_idx := by
      dsimp only [atomUpdateStepBound]; rw [ha]
    have hinv5 : T.VTreeMemInv hno hqh S B0 A σ5 := by
      rcases hinv with ⟨hat, hbd, hfr, hrt⟩
      exact ⟨by simpa [h5_km] using hat,
        fun i hb => ⟨by simpa [h5_km] using (hbd i hb).1,
          sumShiftedInv_frame S _ _ (σ₁ := σ) (fun b _ _ =>
            ⟨congrFun h5_nm.symm b, congrFun h5_km.symm b⟩) (hbd i hb).2⟩,
        fun idx => ⟨by simpa [h5_nm] using (hfr idx).1, by simpa [h5_nm] using (hfr idx).2.1,
          let ⟨rep⟩ := (hfr idx).2.2
          ⟨rep.frame fun b _ _ => ⟨congrFun h5_nm.symm b, congrFun h5_km.symm b⟩⟩⟩,
        let ⟨rep⟩ := hrt
        ⟨rep.frame fun b _ _ => ⟨congrFun h5_nm.symm b, congrFun h5_km.symm b⟩⟩⟩
    cases u with
    | insert r₀ hr₀ t₀ k =>
      rcases hupd with ⟨hn0, hn1, hnt, hkm0⟩
      rw [hprog_eq, hbd_eq]
      by_cases hfl : σ5.nReg S0 = 0
      · rcases (h5_zero_iff r₀ hr₀ t₀ hn1 hnt).mp hfl with ⟨hr_eq, htm⟩
        have hrt' : ∀ j : Fin (arity r), σ.nReg (2 + j.val) = ((hr_eq ▸ t₀) j).val := by
          subst hr_eq; exact hnt
        have hA'_eq : A' = T.singleAtomUpdate A a_idx
            (fun idx => if h : ∃ j : Fin (arity r), T.atomArgPos hno hqh a_idx ha j = idx then
              (hr_eq ▸ t₀) (Classical.choose h) else 1)
            (A a_idx (fun idx =>
              if h : ∃ j : Fin (arity r), T.atomArgPos hno hqh a_idx ha j = idx then
                (hr_eq ▸ t₀) (Classical.choose h) else 1) + k) := by
          dsimp only [A']
          rw [T.atomUpdateEffect_eq_rel hno hqh A _ ha]
          simp only [atomUpdateEffectRel_insert]
          simp only [hr_eq, ↓reduceDIte]
          rw [ite_eq_left htm]
          have hκ : (fun idx =>
              @dite _ (∃ j : Fin (arity r), T.atomArgPos hno hqh a_idx ha j = idx)
                (Classical.propDecidable _) (fun h => (hr_eq ▸ t₀) (Classical.choose h))
                (fun _ => 1)) =
              (fun idx => if h : ∃ j : Fin (arity r), T.atomArgPos hno hqh a_idx ha j = idx then
                (hr_eq ▸ t₀) (Classical.choose h) else 1) := by
            funext idx; by_cases h : ∃ j, T.atomArgPos hno hqh a_idx ha j = idx <;> simp [h]
          simp only [hκ]
        have hnewV : A a_idx (fun idx =>
            if h : ∃ j : Fin (arity r), T.atomArgPos hno hqh a_idx ha j = idx then
              (hr_eq ▸ t₀) (Classical.choose h) else 1) + k =
            if σ.nReg 0 ≠ 0 then
              A a_idx (fun idx =>
                if h : ∃ j : Fin (arity r), T.atomArgPos hno hqh a_idx ha j = idx then
                  (hr_eq ▸ t₀) (Classical.choose h) else 1) + σ.kMem (B0 - 1) 0
            else 0 := by
          simp only [hn0, ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte]
          have hb1 : B0 - 1 = 10 + L.rels.length := by dsimp [B0]
          rw [hb1, hkm0]
        rcases hbody_run r₀ hr₀ t₀ _ hfl hr_eq htm hrt' hnewV with
          ⟨σ', tb, hexb, htb, hinv', hnr', hlo'⟩
        refine ⟨σ', 4 + (4 * eqPairs.length + (tb + 1)),
          .seq hex_rel (.seq hex5 (.ifnz_false hfl hexb)),
          by omega, hA'_eq ▸ hinv', hnr', hlo'⟩
      · have hA'_eq : A' = A := by
          dsimp only [A']
          rw [T.atomUpdateEffect_eq_rel hno hqh A _ ha]
          simp only [atomUpdateEffectRel_insert]
          by_cases hr_eq : r = r₀
          · simp only [hr_eq, ↓reduceDIte]
            have hntm : ¬ TupleMatchesVars (hr_eq ▸ t₀) args := fun htm =>
              hfl ((h5_zero_iff r₀ hr₀ t₀ hn1 hnt).mpr ⟨hr_eq, htm⟩)
            simp only [hntm, ↓reduceIte]
          · simp only [hr_eq, ↓reduceDIte]
        refine ⟨σ5, 4 + (4 * eqPairs.length + 1),
          .seq hex_rel (.seq hex5 (.ifnz_true hfl (.skip σ5))),
          by omega, hA'_eq ▸ hinv5, h5_nr,
          fun b _ => ⟨congrFun h5_nm b, congrFun h5_km b⟩⟩
    | delete r₀ hr₀ t₀ =>
      rcases hupd with ⟨hn0, hn1, hnt⟩
      rw [hprog_eq, hbd_eq]
      by_cases hfl : σ5.nReg S0 = 0
      · rcases (h5_zero_iff r₀ hr₀ t₀ hn1 hnt).mp hfl with ⟨hr_eq, htm⟩
        have hrt' : ∀ j : Fin (arity r), σ.nReg (2 + j.val) = ((hr_eq ▸ t₀) j).val := by
          subst hr_eq; exact hnt
        have hA'_eq : A' = T.singleAtomUpdate A a_idx
            (fun idx => if h : ∃ j : Fin (arity r), T.atomArgPos hno hqh a_idx ha j = idx then
              (hr_eq ▸ t₀) (Classical.choose h) else 1) 0 := by
          dsimp only [A']
          rw [T.atomUpdateEffect_eq_rel hno hqh A _ ha]
          simp only [atomUpdateEffectRel_delete]
          simp only [hr_eq, ↓reduceDIte]
          rw [ite_eq_left htm]
          have hκ : (fun idx =>
              @dite _ (∃ j : Fin (arity r), T.atomArgPos hno hqh a_idx ha j = idx)
                (Classical.propDecidable _) (fun h => (hr_eq ▸ t₀) (Classical.choose h))
                (fun _ => 1)) =
              (fun idx => if h : ∃ j : Fin (arity r), T.atomArgPos hno hqh a_idx ha j = idx then
                (hr_eq ▸ t₀) (Classical.choose h) else 1) := by
            funext idx; by_cases h : ∃ j, T.atomArgPos hno hqh a_idx ha j = idx <;> simp [h]
          simp only [hκ]
        have hnewV : (0 : K) =
            if σ.nReg 0 ≠ 0 then
              A a_idx (fun idx =>
                if h : ∃ j : Fin (arity r), T.atomArgPos hno hqh a_idx ha j = idx then
                  (hr_eq ▸ t₀) (Classical.choose h) else 1) + σ.kMem (B0 - 1) 0
            else 0 := by
          simp [hn0]
        rcases hbody_run r₀ hr₀ t₀ 0 hfl hr_eq htm hrt' hnewV with
          ⟨σ', tb, hexb, htb, hinv', hnr', hlo'⟩
        refine ⟨σ', 4 + (4 * eqPairs.length + (tb + 1)),
          .seq hex_rel (.seq hex5 (.ifnz_false hfl hexb)),
          by omega, hA'_eq ▸ hinv', hnr', hlo'⟩
      · have hA'_eq : A' = A := by
          dsimp only [A']
          rw [T.atomUpdateEffect_eq_rel hno hqh A _ ha]
          simp only [atomUpdateEffectRel_delete]
          by_cases hr_eq : r = r₀
          · simp only [hr_eq, ↓reduceDIte]
            have hntm : ¬ TupleMatchesVars (hr_eq ▸ t₀) args := fun htm =>
              hfl ((h5_zero_iff r₀ hr₀ t₀ hn1 hnt).mpr ⟨hr_eq, htm⟩)
            simp only [hntm, ↓reduceIte]
          · simp only [hr_eq, ↓reduceDIte]
        refine ⟨σ5, 4 + (4 * eqPairs.length + 1),
          .seq hex_rel (.seq hex5 (.ifnz_true hfl (.skip σ5))),
          by omega, hA'_eq ▸ hinv5, h5_nr,
          fun b _ => ⟨congrFun h5_nm b, congrFun h5_km b⟩⟩

/-- Full specification of `qhUpdateProg`: transitions `VTreeMemInv (stateOfDb db)` to
`VTreeMemInv (stateOfDb (db.applyUpdate u))` in `≤ qhUpdateBound S` steps, preserving `nMem` on
all banks `< 10 + L.rels.length + 1` and `kMem` on all banks `< 10 + L.rels.length`. -/
public theorem qhUpdateProg_exec {K : Type*} [CommSemiring K] {ops : URAMOps K}
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical)
    (L : VocLayout Voc) {maxRelAr : ℕ} (hmax : ∀ r ∈ Voc.rels, arity r ≤ maxRelAr)
    (S : SumMaintainable ops) (db : Database K Voc) (u : Database.Update K Voc)
    {σ : URAMState K}
    (hinv : T.VTreeMemInv hno hqh S (10 + L.rels.length + 1) (T.stateOfDb hno hqh db) σ)
    (hupd : match u with
      | .insert r₀ _ t₀ k =>
        σ.nReg 0 = 1 ∧ σ.nReg 1 = L.rels.idxOf r₀ ∧
        (∀ j : Fin (arity r₀), σ.nReg (2 + j.val) = (t₀ j).val) ∧ σ.kReg 0 = k
      | .delete r₀ _ t₀ =>
        σ.nReg 0 = 0 ∧ σ.nReg 1 = L.rels.idxOf r₀ ∧
        (∀ j : Fin (arity r₀), σ.nReg (2 + j.val) = (t₀ j).val)) :
    let B0 := 10 + L.rels.length + 1
    ∃ σ' t, URAMExec ops (T.qhUpdateProg hno hqh L maxRelAr S) σ σ' t ∧
      t ≤ T.qhUpdateBound S ∧
      T.VTreeMemInv hno hqh S B0 (T.stateOfDb hno hqh (db.applyUpdate u)) σ' ∧
      (∀ b < B0, σ'.nMem b = σ.nMem b) ∧
      (∀ b < 10 + L.rels.length, σ'.kMem b = σ.kMem b) := by
  classical
  intro B0
  let S0 := 2 + maxRelAr + T.vars.length
  let σ1 := (URAMInstr.nConst S0 0).step ops σ
  let σ2 := (URAMInstr.kStore (B0 - 1) S0 0).step ops σ1
  have h2_nm : σ2.nMem = σ.nMem := rfl
  have h2_km_other : ∀ b ≠ B0 - 1, σ2.kMem b = σ.kMem b := fun b hb => by
    change Function.update σ1.kMem (B0 - 1) _ b = σ.kMem b
    rw [Function.update_of_ne hb]; rfl
  have h2_km_k : σ2.kMem (10 + L.rels.length) 0 = σ.kReg 0 := by
    have hb1 : B0 - 1 = 10 + L.rels.length := rfl
    rw [← hb1]
    change Function.update σ1.kMem (B0 - 1) (Function.update _ (σ1.nReg S0) (σ1.kReg 0))
      (B0 - 1) 0 = _
    rw [Function.update_self]
    have h1n : σ1.nReg S0 = 0 := by simp [σ1, URAMInstr.step_eq, URAMState.setNReg_eq]
    rw [h1n, Function.update_self]; rfl
  have h2_nr : ∀ q < 2 + maxRelAr, σ2.nReg q = σ.nReg q := fun q hq => by
    change Function.update σ.nReg S0 0 q = σ.nReg q
    rw [Function.update_of_ne (by dsimp [S0]; omega)]
  have hinv2 : T.VTreeMemInv hno hqh S B0 (T.stateOfDb hno hqh db) σ2 := by
    rcases hinv with ⟨hat, hbd, hfr, hrt⟩
    have hge : ∀ b ≥ B0, σ2.nMem b = σ.nMem b ∧ σ2.kMem b = σ.kMem b := fun b hb =>
      ⟨congrFun h2_nm b, h2_km_other b (by dsimp [B0] at *; omega)⟩
    exact ⟨fun a κ => by rw [(hge _ (by simp only [atomBank_eq]; omega)).2]; exact hat a κ,
      fun i hb => ⟨fun κ => by
        rw [(hge _ (by simp only [valBank_eq]; omega)).2]; exact (hbd i hb).1 κ,
        sumShiftedInv_frame S _ _ (σ₁ := σ) (fun b hb1 _ =>
          let ⟨hn, hk⟩ := hge b (by simp only [sumBase_eq] at hb1; omega)
          ⟨hn.symm, hk.symm⟩) (hbd i hb).2⟩,
      fun idx => ⟨fun κ => by rw [h2_nm]; exact (hfr idx).1 κ,
        fun pκ => by rw [h2_nm]; exact (hfr idx).2.1 pκ,
        let ⟨rep⟩ := (hfr idx).2.2
        ⟨rep.frame fun b hb1 _ =>
          let ⟨hn, hk⟩ := hge b (by simp only [freeDLBase_eq, rootDLBase_eq] at hb1; omega)
          ⟨hn.symm, hk.symm⟩⟩⟩,
      let ⟨rep⟩ := hrt
      ⟨rep.frame fun b hb1 _ =>
        let ⟨hn, hk⟩ := hge b (by simp only [rootDLBase_eq] at hb1; omega)
        ⟨hn.symm, hk.symm⟩⟩⟩
  have h2_upd : updateBufLoaded L u σ2 := by
    cases u with
    | insert r₀ hr₀ t₀ k =>
      rcases hupd with ⟨h0, h1, ht, hk⟩
      exact ⟨(h2_nr 0 (by omega)).trans h0, (h2_nr 1 (by omega)).trans h1,
        fun j => (h2_nr (2 + j.val) (by have := j.isLt; have := hmax r₀ hr₀; omega)).trans (ht j),
        h2_km_k.trans hk⟩
    | delete r₀ hr₀ t₀ =>
      rcases hupd with ⟨h0, h1, ht⟩
      exact ⟨(h2_nr 0 (by omega)).trans h0, (h2_nr 1 (by omega)).trans h1,
        fun j => (h2_nr (2 + j.val) (by have := j.isLt; have := hmax r₀ hr₀; omega)).trans (ht j)⟩
  have hloop : ∀ (as : List (Fin Q.atoms.length)) (A : T.VTreeState K) (τ : URAMState K),
      T.VTreeMemInv hno hqh S B0 A τ →
      updateBufLoaded L u τ →
      ∃ τ' tl, URAMExec ops (seqFold (as.map (T.atomUpdateStepProg hno hqh L maxRelAr S)))
          τ τ' tl ∧
        tl ≤ (as.map (T.atomUpdateStepBound S)).sum ∧
        T.VTreeMemInv hno hqh S B0 (T.applyAtomUpdates hno hqh A u as) τ' ∧
        (∀ b < B0, τ'.nMem b = τ.nMem b ∧ τ'.kMem b = τ.kMem b) := by
    intro as
    induction as with
    | nil =>
      intro A τ hinvτ _
      exact ⟨τ, 0, .skip τ, by simp, hinvτ, fun _ _ => ⟨rfl, rfl⟩⟩
    | cons a rest ih =>
      intro A τ hinvτ hupdτ
      rcases T.atomUpdateStepProg_exec hno hqh L hmax S A u a hinvτ hupdτ with
        ⟨τ1, t1, hex1, ht1, hinv1, hnr1, hlo1⟩
      have hupd1 : updateBufLoaded L u τ1 := by
        cases u with
        | insert r₀ hr₀ t₀ k =>
          rcases hupdτ with ⟨h0, h1, ht, hk⟩
          exact ⟨(hnr1 0 (by omega)).trans h0, (hnr1 1 (by omega)).trans h1,
            fun j => (hnr1 (2 + j.val) (by have := j.isLt; have := hmax r₀ hr₀; omega)).trans
              (ht j),
            (congrFun (hlo1 (10 + L.rels.length) (by omega)).2 0).trans hk⟩
        | delete r₀ hr₀ t₀ =>
          rcases hupdτ with ⟨h0, h1, ht⟩
          exact ⟨(hnr1 0 (by omega)).trans h0, (hnr1 1 (by omega)).trans h1,
            fun j => (hnr1 (2 + j.val) (by have := j.isLt; have := hmax r₀ hr₀; omega)).trans
              (ht j)⟩
      rcases ih _ τ1 hinv1 hupd1 with ⟨τ', tr, hexr, htr, hinv', hlo'⟩
      refine ⟨τ', t1 + tr, .seq hex1 hexr, ?_, hinv',
        fun b hb => ⟨(hlo' b hb).1.trans (hlo1 b hb).1, (hlo' b hb).2.trans (hlo1 b hb).2⟩⟩
      simp only [List.map_cons, List.sum_cons]; omega
  rcases hloop (List.finRange Q.atoms.length) (T.stateOfDb hno hqh db) σ2 hinv2 h2_upd with
    ⟨σ', tl, hexl, htl, hinv', hlo'⟩
  rw [← T.stateOfDb_applyUpdate hno hqh db u] at hinv'
  refine ⟨σ', 1 + (1 + tl), .seq (.instr _ _) (.seq (.instr _ _) hexl), ?_, hinv',
    fun b hb => (hlo' b hb).1.trans (congrFun h2_nm b),
    fun b hb => (hlo' b (by dsimp [B0]; omega)).2.trans (h2_km_other b (by dsimp [B0]; omega))⟩
  dsimp only [qhUpdateBound]; omega


end QHVTree

end

end Papers.arxiv_2310_04118

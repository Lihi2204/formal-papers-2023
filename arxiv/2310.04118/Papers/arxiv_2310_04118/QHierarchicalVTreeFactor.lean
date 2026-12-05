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

public import Papers.arxiv_2310_04118.QHierarchicalVTreeDyn

import Mathlib.Tactic.Linarith

/-!
# Exact Product Factorization & Full-Reducedness for Q-Hierarchical V-Trees

This module proves the exact full-reduced product factorization of `Q.toFOQuery.evalHead db`
over any zero-divisor-free commutative semiring (`[CommSemiring K] [NoZeroDivisors K]`) along
the free prefix of a q-hierarchical v-tree `T : QHVTree Q`:

1. `QHVTree.eval_bodyFormula_eq_prod_localW`: for every `[CommSemiring K]` and valuation `ν`,
   `Q.bodyFormula.eval db ν = localW A none Fin.elim0 * ∏ i ∈ freeVarNodes, localW A (some i) ...`.
2. `QHVTree.eval_bodyFormula_eq_prod_activeWeight`: assuming `[NoZeroDivisors K]`, replacing
   `localW` by the full-reduced `activeWeight` leaves the product unchanged for every valuation `ν`.
3. `QHVTree.freeNodes_fullReduced`: for every active root/node tuple `pκ` and every free child `c`,
   there exists `x : ℕ+` with `activeWeight A (some c) (childTuple c hp pκ x) ≠ 0`.
-/

namespace Papers.arxiv_2310_04118

public section

namespace QHVTree

variable {R C : Type*} {arity : R → ℕ} [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}
variable {Q : CQ arity C Voc} (T : QHVTree Q)

/-! ## 1. Free-Node Prefix and Bound-Subtree Partition -/

/-- The list of free variable node indices of `T` in increasing (preorder) order. -/
@[expose] public noncomputable def freeVarNodes : List (Fin T.vars.length) :=
  (List.finRange T.vars.length).filter fun i => T.isFreeNode (some i)

/-- All free nodes including the root `none` at the front. -/
@[expose] public noncomputable def freeNodes : List (Option (Fin T.vars.length)) :=
  none :: T.freeVarNodes.map some

public theorem mem_freeVarNodes_iff {i : Fin T.vars.length} :
    i ∈ T.freeVarNodes ↔ T.isFreeNode (some i) = true := by
  simp [freeVarNodes]

public theorem freeVarNodes_nodup : T.freeVarNodes.Nodup :=
  (List.nodup_finRange _).filter _

public theorem freeVarNodes_vars_eq :
    (T.freeVarNodes.map fun i => T.vars[i]).toFinset = Q.freeVars := by
  classical
  ext v
  simp only [List.mem_toFinset, List.mem_map, mem_freeVarNodes_iff,
    isFreeNode_some, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact hi
  · intro hv
    have hbv : v ∈ Q.bodyVars := by
      have h := Q.headVars_eq_free
      change Q.freeVars = Q.bodyVars \ Q.boundVars.toFinset at h
      rw [h] at hv
      exact (Finset.mem_sdiff.mp hv).1
    rcases List.getElem_of_mem ((T.mem_vars v).mpr hbv) with ⟨k, hk, hvk⟩
    exact ⟨⟨k, hk⟩, by simpa [hvk] using hv, hvk⟩

/-- Recursive list of variables in the bound subtree rooted at `i`. -/
@[expose] public noncomputable def boundSubtreeVars (i : Fin T.vars.length) : List Var :=
  T.vars[i] :: ((T.boundChildren (some i)).attach.flatMap fun ⟨c, hc⟩ =>
    have _hlt : T.vars.length - c.val < T.vars.length - i.val := by
      have := T.child_gt rfl (List.mem_filter.mp hc).1; omega
    boundSubtreeVars c)
termination_by T.vars.length - i.val

/-- Recursive list of atom indices in the bound subtree rooted at `i`. -/
@[expose] public noncomputable def boundSubtreeAtoms (i : Fin T.vars.length) :
    List (Fin Q.atoms.length) :=
  T.atomsAt (some i) ++ ((T.boundChildren (some i)).attach.flatMap fun ⟨c, hc⟩ =>
    have _hlt : T.vars.length - c.val < T.vars.length - i.val := by
      have := T.child_gt rfl (List.mem_filter.mp hc).1; omega
    boundSubtreeAtoms c)
termination_by T.vars.length - i.val

private theorem exists_child_on_path {i m : Fin T.vars.length}
    (him : T.isAnc (some i) (some m)) (hne : m ≠ i) :
    ∃ c : Fin T.vars.length, T.parent c = some i ∧ T.isAnc (some c) (some m) := by
  have hp_anc : T.isAnc (some i) (T.parent m) :=
    T.isAnc_parent_of_ne him (fun h => hne (Option.some.inj h).symm)
  cases hp : T.parent m with
  | none => rw [hp] at hp_anc; exact absurd hp_anc List.not_mem_nil
  | some p =>
    by_cases hpi : p = i
    · subst hpi; exact ⟨m, hp, T.isAnc_refl _⟩
    · have _ := T.parent_lt m p hp
      rw [hp] at hp_anc
      rcases exists_child_on_path hp_anc hpi with ⟨c, hcp, hcm⟩
      exact ⟨c, hcp,
        T.isAnc_trans hcm (by rw [← hp]; exact T.isAnc_of_isAnc_parent (T.isAnc_refl _))⟩
termination_by m.val

public theorem mem_boundSubtreeVars_iff (hqh : Q.IsQHierarchical)
    {i : Fin T.vars.length} (hb : T.isFreeNode (some i) = false) (v : Var) :
    v ∈ T.boundSubtreeVars i ↔
      ∃ j : Fin T.vars.length, T.isAnc (some i) (some j) ∧ T.vars[j] = v := by
  rw [boundSubtreeVars, List.mem_cons, List.mem_flatMap]
  constructor
  · rintro (rfl | ⟨⟨c, hc⟩, _, hv⟩)
    · exact ⟨i, T.isAnc_refl _, rfl⟩
    · have hlt : T.vars.length - c.val < T.vars.length - i.val := by
        have := T.child_gt rfl (List.mem_filter.mp hc).1; omega
      rcases (mem_boundSubtreeVars_iff hqh (T.isBound_of_mem_boundChildren hc) v).mp hv with
        ⟨j, hcj, rfl⟩
      have hic : T.isAnc (some i) (some c) := by
        rw [← T.parent_of_mem_boundChildren hc]
        exact T.isAnc_of_isAnc_parent (T.isAnc_refl _)
      exact ⟨j, T.isAnc_trans hic hcj, rfl⟩
  · rintro ⟨j, hij, rfl⟩
    by_cases hji : j = i
    · subst hji; exact Or.inl rfl
    · right
      rcases T.exists_child_on_path hij hji with ⟨c, hcp, hcj⟩
      have hcb : T.isFreeNode (some c) = false := by
        cases hcf : T.isFreeNode (some c) with
        | false => rfl
        | true =>
          have hif : T.vars[i] ∈ Q.freeVars :=
            T.free_upward_closed hqh hcp (by simpa [isFreeNode_none, isFreeNode_some] using hcf)
          rw [isFreeNode_some, decide_eq_false_iff_not] at hb
          exact absurd hif hb
      have hbc : c ∈ T.boundChildren (some i) := T.mem_boundChildren_iff.mpr ⟨hcp, hcb⟩
      have hlt : T.vars.length - c.val < T.vars.length - i.val := by
        have := T.parent_lt c i hcp; omega
      refine ⟨⟨c, hbc⟩, List.mem_attach _ _,
        (mem_boundSubtreeVars_iff hqh hcb T.vars[j]).mpr ⟨j, hcj, rfl⟩⟩
termination_by T.vars.length - i.val

public theorem mem_boundSubtreeAtoms_iff (hqh : Q.IsQHierarchical)
    {i : Fin T.vars.length} (hb : T.isFreeNode (some i) = false) (a_idx : Fin Q.atoms.length) :
    a_idx ∈ T.boundSubtreeAtoms i ↔ T.isAnc (some i) (T.owner a_idx) := by
  rw [boundSubtreeAtoms, List.mem_append, List.mem_flatMap, T.mem_atomsAt_iff]
  constructor
  · rintro (ho | ⟨⟨c, hc⟩, _, ha⟩)
    · rw [ho]; exact T.isAnc_refl _
    · have hlt : T.vars.length - c.val < T.vars.length - i.val := by
        have := T.child_gt rfl (List.mem_filter.mp hc).1; omega
      have hca := (mem_boundSubtreeAtoms_iff hqh (T.isBound_of_mem_boundChildren hc) a_idx).mp ha
      have hic : T.isAnc (some i) (some c) := by
        rw [← T.parent_of_mem_boundChildren hc]
        exact T.isAnc_of_isAnc_parent (T.isAnc_refl _)
      exact T.isAnc_trans hic hca
  · intro hanc
    cases ho : T.owner a_idx with
    | none => rw [ho] at hanc; exact absurd hanc List.not_mem_nil
    | some j =>
      rw [ho] at hanc
      by_cases hji : j = i
      · subst hji; exact Or.inl rfl
      · right
        rcases T.exists_child_on_path hanc hji with ⟨c, hcp, hcj⟩
        have hcb : T.isFreeNode (some c) = false := by
          cases hcf : T.isFreeNode (some c) with
          | false => rfl
          | true =>
            have hif : T.vars[i] ∈ Q.freeVars :=
              T.free_upward_closed hqh hcp (by simpa [isFreeNode_none, isFreeNode_some] using hcf)
            rw [isFreeNode_some, decide_eq_false_iff_not] at hb
            exact absurd hif hb
        have hbc : c ∈ T.boundChildren (some i) := T.mem_boundChildren_iff.mpr ⟨hcp, hcb⟩
        have hlt : T.vars.length - c.val < T.vars.length - i.val := by
          have := T.parent_lt c i hcp; omega
        refine ⟨⟨c, hbc⟩, List.mem_attach _ _,
          (mem_boundSubtreeAtoms_iff hqh hcb a_idx).mpr (by rw [ho]; exact hcj)⟩
termination_by T.vars.length - i.val

public theorem boundSubtreeAtoms_nonempty (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical)
    {i : Fin T.vars.length} (hb : T.isFreeNode (some i) = false) :
    T.boundSubtreeAtoms i ≠ [] := by
  rcases T.exists_atom_in_subtree_idx hno hqh i with ⟨a_idx, ha⟩
  exact List.ne_nil_of_mem ((T.mem_boundSubtreeAtoms_iff hqh hb a_idx).mpr ha)

public theorem boundSubtreeAtoms_nodup (hqh : Q.IsQHierarchical)
    {i : Fin T.vars.length} (_hb : T.isFreeNode (some i) = false) :
    (T.boundSubtreeAtoms i).Nodup := by
  rw [boundSubtreeAtoms, List.nodup_append]
  have hbc_nd : (T.boundChildren (some i)).Nodup :=
    ((List.nodup_finRange _).filter _).filter _
  refine ⟨(List.nodup_finRange _).filter _, ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun ⟨c, hc⟩ _ => ?_, ?_⟩
    · have hlt : T.vars.length - c.val < T.vars.length - i.val := by
        have := T.child_gt rfl (List.mem_filter.mp hc).1; omega
      exact boundSubtreeAtoms_nodup hqh (T.isBound_of_mem_boundChildren hc)
    · rw [List.pairwise_iff_getElem]
      intro p q hp hq hpq a ha1 ha2
      let c1 := ((T.boundChildren (some i)).attach[p]'hp)
      let c2 := ((T.boundChildren (some i)).attach[q]'hq)
      have hcne : c1.1 ≠ c2.1 := fun heq =>
        Nat.ne_of_lt hpq ((List.Nodup.getElem_inj_iff hbc_nd).mp (by simpa [c1, c2] using heq))
      have h1 := (T.mem_boundSubtreeAtoms_iff hqh (T.isBound_of_mem_boundChildren c1.2) a).mp ha1
      have h2 := (T.mem_boundSubtreeAtoms_iff hqh (T.isBound_of_mem_boundChildren c2.2) a).mp ha2
      have hpref1 := T.isAnc_prefix h1
      have hpref2 := T.isAnc_prefix h2
      have hlen1 : (T.anc (some c1.1)).length = (T.anc (some i)).length + 1 := by
        change (T.ancIdx c1.1).length = _
        rw [T.ancIdx_eq, T.parent_of_mem_boundChildren c1.2,
          List.length_append, List.length_singleton]
      have hlen2 : (T.anc (some c2.1)).length = (T.anc (some i)).length + 1 := by
        change (T.ancIdx c2.1).length = _
        rw [T.ancIdx_eq, T.parent_of_mem_boundChildren c2.2,
          List.length_append, List.length_singleton]
      have hidx_lt1 : (T.anc (some i)).length < (T.anc (some c1.1)).length := by omega
      have hidx_lt2 : (T.anc (some i)).length < (T.anc (some c2.1)).length := by omega
      have hg1 : (T.anc (some c1.1))[(T.anc (some i)).length]'hidx_lt1 = c1.1 := by
        have hanc1 : T.anc (some c1.1) = T.anc (some i) ++ [c1.1] := by
          change T.ancIdx c1.1 = _; rw [T.ancIdx_eq, T.parent_of_mem_boundChildren c1.2]
        have aux : ∀ l : List (Fin T.vars.length), l = T.anc (some i) ++ [c1.1] →
            ∀ h : (T.anc (some i)).length < l.length, l[(T.anc (some i)).length]'h = c1.1 := by
          rintro _ rfl _; rw [List.getElem_append_right (le_refl _)]; simp
        exact aux _ hanc1 hidx_lt1
      have hg2 : (T.anc (some c2.1))[(T.anc (some i)).length]'hidx_lt2 = c2.1 := by
        have hanc2 : T.anc (some c2.1) = T.anc (some i) ++ [c2.1] := by
          change T.ancIdx c2.1 = _; rw [T.ancIdx_eq, T.parent_of_mem_boundChildren c2.2]
        have aux : ∀ l : List (Fin T.vars.length), l = T.anc (some i) ++ [c2.1] →
            ∀ h : (T.anc (some i)).length < l.length, l[(T.anc (some i)).length]'h = c2.1 := by
          rintro _ rfl _; rw [List.getElem_append_right (le_refl _)]; simp
        exact aux _ hanc2 hidx_lt2
      have heq1 := List.IsPrefix.getElem hpref1 hidx_lt1
      have heq2 := List.IsPrefix.getElem hpref2 hidx_lt2
      exact hcne ((hg1.symm.trans heq1).trans (heq2.symm.trans hg2))
  · intro a ha1 b ha2 hab
    subst hab
    rw [T.mem_atomsAt_iff] at ha1
    rw [List.mem_flatMap] at ha2
    rcases ha2 with ⟨⟨c, hc⟩, _, ha2⟩
    have hca := (T.mem_boundSubtreeAtoms_iff hqh (T.isBound_of_mem_boundChildren hc) a).mp ha2
    rw [ha1] at hca
    have hle := T.mem_ancIdx_le hca
    have hlt := T.child_gt rfl (List.mem_filter.mp hc).1
    omega
termination_by T.vars.length - i.val

/-- Formula of a nonempty list of atom indices (mapped to `Q.atoms`). -/
@[expose] public def atomIdxListFormula (_T : QHVTree Q) (as : List (Fin Q.atoms.length)) :
    FOFormula arity C :=
  CQ.atomsFormula (as.map fun a => Q.atoms[a])

public theorem atomIdxListFormula_isSafe (as : List (Fin Q.atoms.length)) :
    (T.atomIdxListFormula as).IsSafe :=
  (CQ.atomsFormula_isConj _).isSafe

private theorem atomsFormula_eval_eq_prod {K : Type*} [CommSemiring K]
    (as : List (CQAtom arity C)) (hne : as ≠ []) (db : Database K Voc) (ν : Var → ℕ+) :
    (CQ.atomsFormula as).eval db ν = (as.map fun a => a.toFormula.eval db ν).prod := by
  induction as with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b bs =>
      simp only [CQ.atomsFormula_cons_cons,
        FOFormula.eval_and,
        List.map_cons, List.prod_cons]
      rw [ih (List.cons_ne_nil _ _)]
      rfl

private theorem list_prod_flatMap {α K : Type*} [CommSemiring K]
    (l : List α) (f : α → List K) :
    (l.flatMap f).prod = (l.map fun x => (f x).prod).prod := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.prod_append, ih]

public theorem atomIdxListFormula_eval {K : Type*} [CommSemiring K]
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical) (db : Database K Voc)
    {as : List (Fin Q.atoms.length)} (hne : as ≠ []) (ν : Var → ℕ+) :
    (T.atomIdxListFormula as).eval db ν =
      (as.map fun a_idx => T.stateOfDb hno hqh db a_idx (T.projVal (T.owner a_idx) ν)).prod := by
  have hne' : as.map (fun a => Q.atoms[a]) ≠ [] := fun h => hne (List.map_eq_nil_iff.mp h)
  rw [atomIdxListFormula, atomsFormula_eval_eq_prod _ hne' db ν, List.map_map]
  congr 1
  refine List.map_congr_left fun a_idx _ => ?_
  dsimp only [Function.comp_apply]
  have hev : Q.atoms[a_idx].toFormula.eval db ν = Q.atoms[a_idx].eval db ν := by
    cases Q.atoms[a_idx] <;> rfl
  exact hev.trans (T.stateOfDb_apply hno hqh db a_idx ν).symm

public theorem atomIdxListFormula_freeVars {as : List (Fin Q.atoms.length)} (hne : as ≠ []) :
    (T.atomIdxListFormula as).freeVars =
      (as.map fun a => Q.atoms[a]).foldr (fun a s => a.vars ∪ s) ∅ :=
  CQ.atomsFormula_freeVars (fun h => hne (List.map_eq_nil_iff.mp h))

public theorem mem_atomIdxListFormula_freeVars {as : List (Fin Q.atoms.length)} (hne : as ≠ [])
    {x : Var} :
    x ∈ (T.atomIdxListFormula as).freeVars ↔ ∃ a ∈ as, x ∈ (Q.atoms[a]).vars := by
  rw [T.atomIdxListFormula_freeVars hne]
  have hfold : ∀ (l : List (CQAtom arity C)),
      x ∈ l.foldr (fun a s => a.vars ∪ s) ∅ ↔ ∃ a ∈ l, x ∈ a.vars := by
    intro l; induction l with
    | nil => simp
    | cons a rest ih => simp [ih]
  rw [hfold]
  simp only [List.mem_map, exists_exists_and_eq_and]

/-- **Helper**: Evaluate `exList` of a list of disjoint `(ys, φ)` blocks conjoined together. -/
private theorem eval_exList_disjoint_list {K : Type*} [CommSemiring K]
    (db : Database K Voc) {ι : Type*} :
    ∀ (l : List ι), l ≠ [] → ∀ (ys : ι → List Var) (φ : ι → FOFormula arity C),
      (∀ i ∈ l, (φ i).IsSafe) →
      (∀ i ∈ l, ∀ j ∈ l, i ≠ j → ∀ y ∈ ys i, y ∉ (φ j).freeVars) →
      l.Nodup →
      ∀ ν : Var → ℕ+,
        FOFormula.eval db (FOFormula.exList (l.flatMap ys) (FOFormula.bigAnd (l.map φ))) ν =
          (l.map fun i => FOFormula.eval db (FOFormula.exList (ys i) (φ i)) ν).prod := by
  intro l
  induction l with
  | nil => intro hne; exact absurd rfl hne
  | cons a rest ih =>
    intro _ ys φ hsafe hdisj hnd ν
    rw [List.nodup_cons] at hnd
    cases rest with
    | nil =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
        FOFormula.bigAnd_singleton,
          List.prod_cons, List.prod_nil, mul_one]
    | cons b bs =>
      have hne_r : b :: bs ≠ [] := List.cons_ne_nil _ _
      simp only [List.flatMap_cons, List.map_cons,
        FOFormula.bigAnd_cons_cons, List.prod_cons]
      have hs_a : (φ a).IsSafe := hsafe a List.mem_cons_self
      have hs_r : (FOFormula.bigAnd ((b :: bs).map φ)).IsSafe := by
        have aux : ∀ (m : List ι), m ≠ [] → (∀ i ∈ m, (φ i).IsSafe) →
            (FOFormula.bigAnd (m.map φ)).IsSafe := by
          intro m; induction m with
          | nil => intro h; exact absurd rfl h
          | cons x xs ihx =>
            intro _ hx
            cases xs with
            | nil => exact hx x List.mem_cons_self
            | cons y ys' =>
              exact ⟨hx x List.mem_cons_self,
                ihx (List.cons_ne_nil _ _) fun z hz => hx z (List.mem_cons_of_mem _ hz)⟩
        exact aux (b :: bs) hne_r fun z hz => hsafe z (List.mem_cons_of_mem _ hz)
      have hfv_bigAnd : ∀ (m : List ι), m ≠ [] → ∀ v,
          v ∈ (FOFormula.bigAnd (m.map φ)).freeVars ↔ ∃ j ∈ m, v ∈ (φ j).freeVars := by
        intro m; induction m with
        | nil => intro h; exact absurd rfl h
        | cons x xs ihx =>
          intro _ v
          cases xs with
          | nil => simp
          | cons y ys' =>
            change v ∈ (φ x).freeVars ∪ (FOFormula.bigAnd ((y :: ys').map φ)).freeVars ↔ _
            rw [Finset.mem_union, ihx (List.cons_ne_nil _ _) v]
            constructor
            · rintro (h | ⟨j, hj, hfv⟩)
              · exact ⟨x, List.mem_cons_self, h⟩
              · exact ⟨j, List.mem_cons_of_mem _ hj, hfv⟩
            · rintro ⟨j, hj, hfv⟩
              rcases List.mem_cons.mp hj with rfl | hj'
              · exact Or.inl hfv
              · exact Or.inr ⟨j, hj', hfv⟩
      have h1 : ∀ y ∈ ys a, y ∉ (FOFormula.bigAnd ((b :: bs).map φ)).freeVars := by
        intro y hy hmem
        rcases (hfv_bigAnd (b :: bs) hne_r y).mp hmem with ⟨j, hj, hfvj⟩
        have hne_aj : a ≠ j := fun h => hnd.1 (h ▸ hj)
        exact hdisj a List.mem_cons_self j (List.mem_cons_of_mem _ hj) hne_aj y hy hfvj
      have h2 : ∀ y ∈ (b :: bs).flatMap ys, y ∉ (φ a).freeVars := by
        intro y hy
        rcases List.mem_flatMap.mp hy with ⟨j, hj, hyj⟩
        have hne_ja : j ≠ a := fun h => hnd.1 (h ▸ hj)
        exact hdisj j (List.mem_cons_of_mem _ hj) a List.mem_cons_self hne_ja y hyj
      change FOFormula.eval db
        (FOFormula.exList (ys a ++ (b :: bs).flatMap ys)
          (.and (φ a) (FOFormula.bigAnd ((b :: bs).map φ)))) ν = _
      rw [FOFormula.eval_exList_and_disjoint db hs_a hs_r h1 h2 ν]
      congr 1
      exact ih hne_r ys φ (fun i hi => hsafe i (List.mem_cons_of_mem _ hi))
        (fun i hi j hj hij => hdisj i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj) hij)
        hnd.2 ν

/-- Helper: `bigAnd` of `atomIdxListFormula` over a nonempty list of nonempty atom-index lists
evaluates to the product of the concatenated atom-index list. -/
private theorem eval_bigAnd_atomIdxLists {K : Type*} [CommSemiring K]
    (db : Database K Voc) {ι : Type*} :
    ∀ (l : List ι), l ≠ [] →
      ∀ (as : ι → List (Fin Q.atoms.length)), (∀ i ∈ l, as i ≠ []) →
      ∀ ν : Var → ℕ+,
        (FOFormula.bigAnd (l.map fun i => T.atomIdxListFormula (as i))).eval db ν =
          (T.atomIdxListFormula (l.flatMap as)).eval db ν := by
  intro l; induction l with
  | nil => intro h; exact absurd rfl h
  | cons a rest ih =>
    intro _ as hne ν
    have hmul_cat : ∀ (xs ys : List (Fin Q.atoms.length)), xs ≠ [] → ys ≠ [] →
        (T.atomIdxListFormula xs).eval db ν * (T.atomIdxListFormula ys).eval db ν =
          (T.atomIdxListFormula (xs ++ ys)).eval db ν := by
      intro xs ys hxs hys
      have hxs' : xs.map (fun idx => Q.atoms[idx]) ≠ [] := fun h => hxs (List.map_eq_nil_iff.mp h)
      have hys' : ys.map (fun idx => Q.atoms[idx]) ≠ [] := fun h => hys (List.map_eq_nil_iff.mp h)
      have hxy' : (xs ++ ys).map (fun idx => Q.atoms[idx]) ≠ [] :=
        fun h => List.append_ne_nil_of_left_ne_nil hxs _ (List.map_eq_nil_iff.mp h)
      rw [atomIdxListFormula, atomIdxListFormula, atomIdxListFormula,
        atomsFormula_eval_eq_prod _ hxs', atomsFormula_eval_eq_prod _ hys',
        atomsFormula_eval_eq_prod _ hxy', List.map_append, List.map_append, List.prod_append]
    cases rest with
    | nil => simp
    | cons b bs =>
      have hne_r : b :: bs ≠ [] := List.cons_ne_nil _ _
      change (T.atomIdxListFormula (as a)).eval db ν *
          (FOFormula.bigAnd ((b :: bs).map fun i => T.atomIdxListFormula (as i))).eval db ν =
        (T.atomIdxListFormula (as a ++ (b :: bs).flatMap as)).eval db ν
      rw [ih hne_r as (fun i hi => hne i (List.mem_cons_of_mem _ hi)) ν]
      have hfl_ne : (b :: bs).flatMap as ≠ [] := by
        intro h0
        have hb := hne b (List.mem_cons_of_mem _ List.mem_cons_self)
        rcases List.exists_mem_of_ne_nil _ hb with ⟨x, hx⟩
        have hx' : x ∈ (b :: bs).flatMap as := List.mem_flatMap.mpr ⟨b, List.mem_cons_self, hx⟩
        rw [h0] at hx'; exact List.not_mem_nil hx'
      exact hmul_cat (as a) ((b :: bs).flatMap as) (hne a List.mem_cons_self) hfl_ne

/-- Helper: `atomIdxListFormula` over two permutations of atom indices have identical freeVars and
identical evaluations. -/
private theorem atomIdxListFormula_eval_of_perm {K : Type*} [CommSemiring K]
    (db : Database K Voc) {l₁ l₂ : List (Fin Q.atoms.length)}
    (hp : l₁.Perm l₂) (hne₁ : l₁ ≠ []) (ν : Var → ℕ+) :
    (T.atomIdxListFormula l₁).eval db ν = (T.atomIdxListFormula l₂).eval db ν := by
  have hne₂ : l₂ ≠ [] := fun h => hne₁ (by subst h; exact hp.eq_nil)
  rw [atomIdxListFormula, atomIdxListFormula,
    atomsFormula_eval_eq_prod _ (fun h => hne₁ (List.map_eq_nil_iff.mp h)),
    atomsFormula_eval_eq_prod _ (fun h => hne₂ (List.map_eq_nil_iff.mp h))]
  exact ((hp.map _).map _).prod_eq

private theorem atomIdxListFormula_freeVars_of_perm {l₁ l₂ : List (Fin Q.atoms.length)}
    (hp : l₁.Perm l₂) (hne₁ : l₁ ≠ []) :
    (T.atomIdxListFormula l₁).freeVars = (T.atomIdxListFormula l₂).freeVars := by
  have hne₂ : l₂ ≠ [] := fun h => hne₁ (by subst h; exact hp.eq_nil)
  ext x
  rw [T.mem_atomIdxListFormula_freeVars hne₁, T.mem_atomIdxListFormula_freeVars hne₂]
  exact exists_congr fun a => and_congr_left fun _ => hp.mem_iff

/-- Disjointness of `boundSubtreeVars c₁` and `boundSubtreeAtoms c₂` for distinct siblings `c₁ ≠ c₂`
with the same parent `u`. -/
public theorem boundSubtreeVars_disjoint_sibling_atoms (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical)
    {u : Option (Fin T.vars.length)} {c₁ c₂ : Fin T.vars.length}
    (hp₁ : T.parent c₁ = u) (hp₂ : T.parent c₂ = u)
    (hb₁ : T.isFreeNode (some c₁) = false) (hb₂ : T.isFreeNode (some c₂) = false)
    (hne : c₁ ≠ c₂) {y : Var} (hy : y ∈ T.boundSubtreeVars c₁)
    {a : Fin Q.atoms.length} (ha : a ∈ T.boundSubtreeAtoms c₂) :
    y ∉ (Q.atoms[a]).vars := by
  intro hmem
  rcases (T.mem_boundSubtreeVars_iff hqh hb₁ y).mp hy with ⟨j, hc1j, rfl⟩
  have hc2a : T.isAnc (some c₂) (T.owner a) := (T.mem_boundSubtreeAtoms_iff hqh hb₂ a).mp ha
  rw [T.atom_vars_eq_anc hno hqh a, List.mem_toFinset, List.mem_map] at hmem
  rcases hmem with ⟨k, hk, hkeq⟩
  have hkj : k = j := Fin.ext ((List.Nodup.getElem_inj_iff T.vars_nodup).mp hkeq)
  subst hkj
  have hk_anc : T.isAnc (some k) (T.owner a) := hk
  have hc1_anc : T.isAnc (some c₁) (T.owner a) := T.isAnc_trans hc1j hk_anc
  -- Both `c₁` and `c₂` lie at position `(T.anc u).length` in `T.anc (T.owner a)`!
  have hpref1 := T.isAnc_prefix hc1_anc
  have hpref2 := T.isAnc_prefix hc2a
  have hlen1 : (T.anc (some c₁)).length = (T.anc u).length + 1 := by
    change (T.ancIdx c₁).length = _
    rw [T.ancIdx_eq, hp₁, List.length_append, List.length_singleton]
  have hlen2 : (T.anc (some c₂)).length = (T.anc u).length + 1 := by
    change (T.ancIdx c₂).length = _
    rw [T.ancIdx_eq, hp₂, List.length_append, List.length_singleton]
  have hlt1 : (T.anc u).length < (T.anc (some c₁)).length := by omega
  have hlt2 : (T.anc u).length < (T.anc (some c₂)).length := by omega
  have hg1 : (T.anc (some c₁))[(T.anc u).length]'hlt1 = c₁ := by
    have hanc1 : T.anc (some c₁) = T.anc u ++ [c₁] := by
      change T.ancIdx c₁ = _; rw [T.ancIdx_eq, hp₁]
    have aux : ∀ l : List (Fin T.vars.length), l = T.anc u ++ [c₁] →
        ∀ h : (T.anc u).length < l.length, l[(T.anc u).length]'h = c₁ := by
      rintro _ rfl _; rw [List.getElem_append_right (le_refl _)]; simp
    exact aux _ hanc1 hlt1
  have hg2 : (T.anc (some c₂))[(T.anc u).length]'hlt2 = c₂ := by
    have hanc2 : T.anc (some c₂) = T.anc u ++ [c₂] := by
      change T.ancIdx c₂ = _; rw [T.ancIdx_eq, hp₂]
    have aux : ∀ l : List (Fin T.vars.length), l = T.anc u ++ [c₂] →
        ∀ h : (T.anc u).length < l.length, l[(T.anc u).length]'h = c₂ := by
      rintro _ rfl _; rw [List.getElem_append_right (le_refl _)]; simp
    exact aux _ hanc2 hlt2
  exact hne ((hg1.symm.trans (List.IsPrefix.getElem hpref1 hlt1)).trans
    ((List.IsPrefix.getElem hpref2 hlt2).symm.trans hg2))

/-- A variable in `boundSubtreeVars c` cannot appear in any atom whose owner is not in `c`'s
subtree. -/
public theorem boundSubtreeVars_not_mem_anc_atom (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical)
    {u : Option (Fin T.vars.length)} {c : Fin T.vars.length}
    (_hp : T.parent c = u) (hb : T.isFreeNode (some c) = false)
    {y : Var} (hy : y ∈ T.boundSubtreeVars c)
    {a : Fin Q.atoms.length} (ha : ¬ T.isAnc (some c) (T.owner a)) :
    y ∉ (Q.atoms[a]).vars := by
  intro hmem
  rcases (T.mem_boundSubtreeVars_iff hqh hb y).mp hy with ⟨j, hcj, rfl⟩
  rw [T.atom_vars_eq_anc hno hqh a, List.mem_toFinset, List.mem_map] at hmem
  rcases hmem with ⟨k, hk, hkeq⟩
  have hkj : k = j := Fin.ext ((List.Nodup.getElem_inj_iff T.vars_nodup).mp hkeq)
  subst hkj
  exact ha (T.isAnc_trans hcj hk)

/-! ## 2. Exact Bound-Subtree Evaluation and Body Formula Factorization -/

/-- **Bound-Subtree Evaluation**: existentially quantifying `boundSubtreeVars i` over
`atomIdxListFormula (boundSubtreeAtoms i)` yields `boundChildSum A i rfl (projVal (parent i) ν)`. -/
public theorem eval_boundSubtree {K : Type*} [CommSemiring K]
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical) (db : Database K Voc)
    (i : Fin T.vars.length) (hb : T.isFreeNode (some i) = false) (ν : Var → ℕ+) :
    FOFormula.eval db
      (FOFormula.exList (T.boundSubtreeVars i) (T.atomIdxListFormula (T.boundSubtreeAtoms i))) ν =
      T.boundChildSum (T.stateOfDb hno hqh db) i rfl (T.projVal (T.parent i) ν) := by
  let A := T.stateOfDb hno hqh db
  have hne_i : T.boundSubtreeAtoms i ≠ [] := T.boundSubtreeAtoms_nonempty hno hqh hb
  have hvars_rest : T.boundSubtreeVars i =
      T.vars[i] :: ((T.boundChildren (some i)).attach.flatMap fun ⟨c, hc⟩ =>
        T.boundSubtreeVars c) := by
    rw [boundSubtreeVars]
  let restVars := (T.boundChildren (some i)).attach.flatMap fun ⟨c, hc⟩ => T.boundSubtreeVars c
  let restForm := FOFormula.exList restVars (T.atomIdxListFormula (T.boundSubtreeAtoms i))
  have hi_mem_fv : T.vars[i] ∈ restForm.freeVars := by
    rw [FOFormula.exList_freeVars, Finset.mem_sdiff]
    refine ⟨?_, ?_⟩
    · rcases T.exists_atom_in_subtree_idx hno hqh i with ⟨a_idx, ha⟩
      rw [T.mem_atomIdxListFormula_freeVars hne_i]
      refine ⟨a_idx, (T.mem_boundSubtreeAtoms_iff hqh hb a_idx).mpr ha, ?_⟩
      rw [T.atom_vars_eq_anc hno hqh a_idx, List.mem_toFinset, List.mem_map]
      exact ⟨i, ha, rfl⟩
    · rw [List.mem_toFinset]
      intro hmem
      rw [List.mem_flatMap] at hmem
      rcases hmem with ⟨⟨c, hc⟩, _, hic⟩
      rcases (T.mem_boundSubtreeVars_iff hqh (T.isBound_of_mem_boundChildren hc) T.vars[i]).mp hic
        with ⟨j, hcj, hji⟩
      have hjeq : j = i := Fin.ext ((List.Nodup.getElem_inj_iff T.vars_nodup).mp hji)
      subst hjeq
      have h1 := T.mem_ancIdx_le hcj
      have h2 := T.child_gt rfl (List.mem_filter.mp hc).1
      omega
  rw [hvars_rest, FOFormula.exList_cons]
  change FOFormula.eval db (.ex T.vars[i] restForm) ν = _
  simp only [
    FOFormula.eval_ex, hi_mem_fv, ↓reduceIte]
  refine finsum_congr fun x => ?_
  let ν' := Function.update ν T.vars[i] x
  -- Show `restForm.eval db ν' = T.boundVal A i (T.childTuple i rfl (T.projVal (T.parent i) ν) x)`
  have hproj' : T.projVal (some i) ν' = T.childTuple i rfl (T.projVal (T.parent i) ν) x :=
    T.projVal_childTuple i rfl ν x
  rw [← hproj', T.boundVal_eq_localW, localW_eq]
  -- Case split on whether `T.boundChildren (some i)` is empty or nonempty
  by_cases hbc : T.boundChildren (some i) = []
  · have hattach : (T.boundChildren (some i)).attach = [] :=
      List.eq_nil_of_length_eq_zero (by simp [hbc])
    have hrest_nil : restVars = [] := by simp [restVars, hattach]
    have hat_eq : T.boundSubtreeAtoms i = T.atomsAt (some i) := by
      rw [boundSubtreeAtoms, hattach]; simp
    have hat_ne : T.atomsAt (some i) ≠ [] := by rwa [← hat_eq]
    dsimp only [restForm]
    rw [hrest_nil, FOFormula.exList_nil, hat_eq, T.atomIdxListFormula_eval hno hqh db hat_ne ν']
    rw [hattach, List.map_nil, List.prod_nil, mul_one]
    simp only [atomProd_eq]
    rw [← List.attach_map_val (l := T.atomsAt (some i))]
    congr 1
    refine List.map_congr_left fun ⟨a_idx, ha⟩ _ => ?_
    have ho : T.owner a_idx = some i := T.owner_of_mem_atomsAt ha
    have hcast : ∀ (u : Option (Fin T.vars.length)) (hu : T.owner a_idx = u),
        T.stateOfDb hno hqh db a_idx (T.projVal (T.owner a_idx) ν') =
        T.stateOfDb hno hqh db a_idx (fun r => T.projVal u ν' (Fin.cast (by rw [hu]) r)) := by
      rintro _ rfl; rfl
    exact hcast (some i) ho
  · have hbc_ne : T.boundChildren (some i) ≠ [] := hbc
    let kids := (T.boundChildren (some i)).attach
    have hkids_ne : kids ≠ [] := fun h0 =>
      hbc_ne (List.eq_nil_of_length_eq_zero (by simpa [kids] using congrArg List.length h0))
    have hkids_nd : kids.Nodup :=
      List.Nodup.attach ((List.nodup_finRange _).filter _ |>.filter _)
    -- Evaluate the product of bound child subtrees via `eval_exList_disjoint_list`
    have hkids_eval : FOFormula.eval db
        (FOFormula.exList restVars
          (T.atomIdxListFormula (kids.flatMap fun c => T.boundSubtreeAtoms c.1))) ν' =
        ((T.boundChildren (some i)).attach.map fun ⟨c, hc⟩ =>
          T.boundChildSum A c (T.parent_of_mem_boundChildren hc) (T.projVal (some i) ν')).prod := by
      have hba_eq : (FOFormula.bigAnd
          (kids.map fun c => T.atomIdxListFormula (T.boundSubtreeAtoms c.1))).eval db =
          (T.atomIdxListFormula (kids.flatMap fun c => T.boundSubtreeAtoms c.1)).eval db :=
        funext fun μ => T.eval_bigAnd_atomIdxLists db kids hkids_ne
          (fun c => T.boundSubtreeAtoms c.1)
          (fun c _ => T.boundSubtreeAtoms_nonempty hno hqh (T.isBound_of_mem_boundChildren c.2)) μ
      have hba_fv : (FOFormula.bigAnd
          (kids.map fun c => T.atomIdxListFormula (T.boundSubtreeAtoms c.1))).freeVars =
          (T.atomIdxListFormula (kids.flatMap fun c => T.boundSubtreeAtoms c.1)).freeVars := by
        have hfl_ne : kids.flatMap (fun c => T.boundSubtreeAtoms c.1) ≠ [] := by
          rcases List.exists_mem_of_ne_nil _ hkids_ne with ⟨c, hc⟩
          rcases List.exists_mem_of_ne_nil _
            (T.boundSubtreeAtoms_nonempty hno hqh (T.isBound_of_mem_boundChildren c.2)) with ⟨a, ha⟩
          exact List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨c, hc, ha⟩)
        ext x
        rw [T.mem_atomIdxListFormula_freeVars hfl_ne]
        have haux : ∀ (m : List { c // c ∈ T.boundChildren (some i) }), m ≠ [] →
            (x ∈ (FOFormula.bigAnd
                (m.map fun c => T.atomIdxListFormula (T.boundSubtreeAtoms c.1))).freeVars ↔
              ∃ c ∈ m, ∃ a ∈ T.boundSubtreeAtoms c.1, x ∈ (Q.atoms[a]).vars) := by
          intro m; induction m with
          | nil => intro h; exact absurd rfl h
          | cons d ds ihd =>
            intro _
            cases ds with
            | nil =>
              simp only [List.map_cons, List.map_nil,
                FOFormula.bigAnd_singleton, List.mem_singleton,
                exists_eq_left]
              exact T.mem_atomIdxListFormula_freeVars
                (T.boundSubtreeAtoms_nonempty hno hqh (T.isBound_of_mem_boundChildren d.2))
            | cons e es =>
              change x ∈ (T.atomIdxListFormula (T.boundSubtreeAtoms d.1)).freeVars ∪
                  (FOFormula.bigAnd ((e :: es).map fun c =>
                    T.atomIdxListFormula (T.boundSubtreeAtoms c.1))).freeVars ↔ _
              rw [Finset.mem_union, ihd (List.cons_ne_nil _ _),
                T.mem_atomIdxListFormula_freeVars
                  (T.boundSubtreeAtoms_nonempty hno hqh (T.isBound_of_mem_boundChildren d.2))]
              constructor
              · rintro (⟨a, ha, hx⟩ | ⟨c, hc, a, ha, hx⟩)
                · exact ⟨d, List.mem_cons_self, a, ha, hx⟩
                · exact ⟨c, List.mem_cons_of_mem _ hc, a, ha, hx⟩
              · rintro ⟨c, hc, a, ha, hx⟩
                rcases List.mem_cons.mp hc with rfl | hc'
                · exact Or.inl ⟨a, ha, hx⟩
                · exact Or.inr ⟨c, hc', a, ha, hx⟩
        rw [haux kids hkids_ne]
        simp only [List.mem_flatMap]
        constructor
        · rintro ⟨c, hc, a, ha, hx⟩; exact ⟨a, ⟨c, hc, ha⟩, hx⟩
        · rintro ⟨a, ⟨c, hc, ha⟩, hx⟩; exact ⟨c, hc, a, ha, hx⟩
      have hcongr_ex : ∀ (l : List Var) (φ₁ φ₂ : FOFormula arity C),
          φ₁.freeVars = φ₂.freeVars → (∀ μ, φ₁.eval db μ = φ₂.eval db μ) →
          ∀ μ, (FOFormula.exList l φ₁).eval db μ = (FOFormula.exList l φ₂).eval db μ := by
        intro l φ₁ φ₂ hfv hev
        induction l with
        | nil => exact hev
        | cons y ys ihy =>
          intro μ
          simp only [FOFormula.exList_cons,
            FOFormula.eval_ex,
            FOFormula.exList_freeVars, hfv]
          split_ifs
          · exact finsum_congr fun d => ihy _
          · exact ihy μ
      rw [← hcongr_ex restVars _ _ hba_fv (fun μ => congrFun hba_eq μ) ν']
      rw [eval_exList_disjoint_list db kids hkids_ne (fun c => T.boundSubtreeVars c.1)
        (fun c => T.atomIdxListFormula (T.boundSubtreeAtoms c.1))
        (fun c _ => T.atomIdxListFormula_isSafe _)
        (fun c1 _ c2 _ hne y hy hmem => by
          rw [T.mem_atomIdxListFormula_freeVars
            (T.boundSubtreeAtoms_nonempty hno hqh (T.isBound_of_mem_boundChildren c2.2))] at hmem
          rcases hmem with ⟨a, ha, hva⟩
          exact T.boundSubtreeVars_disjoint_sibling_atoms hno hqh
            (T.parent_of_mem_boundChildren c1.2) (T.parent_of_mem_boundChildren c2.2)
            (T.isBound_of_mem_boundChildren c1.2) (T.isBound_of_mem_boundChildren c2.2)
            (fun h => hne (Subtype.ext h)) hy ha hva)
        hkids_nd ν']
      congr 1
      refine List.map_congr_left fun ⟨c, hc⟩ _ => ?_
      have hlt : T.vars.length - c.val < T.vars.length - i.val := by
        have := T.child_gt rfl (List.mem_filter.mp hc).1; omega
      have hih := eval_boundSubtree hno hqh db c (T.isBound_of_mem_boundChildren hc) ν'
      rw [hih]
      have hhp : T.parent c = some i := T.parent_of_mem_boundChildren hc
      have hsum_cast : ∀ (u : Option (Fin T.vars.length)) (hp : T.parent c = u),
          T.boundChildSum A c rfl (T.projVal (T.parent c) ν') =
            T.boundChildSum A c hp (T.projVal u ν') := by
        rintro _ rfl; rfl
      exact hsum_cast (some i) hhp
    -- Combine with `T.atomsAt (some i)` (if nonempty)
    by_cases hat : T.atomsAt (some i) = []
    · have hat_eq : T.boundSubtreeAtoms i = kids.flatMap fun c => T.boundSubtreeAtoms c.1 := by
        rw [boundSubtreeAtoms, hat, List.nil_append]
      have hap1 : T.atomProd A (some i) (T.projVal (some i) ν') = 1 := by
        have ha_att : (T.atomsAt (some i)).attach = [] :=
          List.eq_nil_of_length_eq_zero (by simp [hat])
        simp only [atomProd_eq]
        rw [ha_att, List.map_nil, List.prod_nil]
      rw [hap1, one_mul]
      dsimp only [restForm]
      rw [hat_eq, hkids_eval]
    · have hat_ne : T.atomsAt (some i) ≠ [] := hat
      have hfl_ne : kids.flatMap (fun c => T.boundSubtreeAtoms c.1) ≠ [] := by
        rcases List.exists_mem_of_ne_nil _ hkids_ne with ⟨c, hc⟩
        rcases List.exists_mem_of_ne_nil _
          (T.boundSubtreeAtoms_nonempty hno hqh (T.isBound_of_mem_boundChildren c.2)) with ⟨a, ha⟩
        exact List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨c, hc, ha⟩)
      have hat_eq : T.boundSubtreeAtoms i =
          T.atomsAt (some i) ++ kids.flatMap fun c => T.boundSubtreeAtoms c.1 := by
        rw [boundSubtreeAtoms]
      let φ1 := T.atomIdxListFormula (T.atomsAt (some i))
      let φ2 := T.atomIdxListFormula (kids.flatMap fun c => T.boundSubtreeAtoms c.1)
      have hfv_and : (FOFormula.and φ1 φ2).freeVars =
          (T.atomIdxListFormula (T.boundSubtreeAtoms i)).freeVars := by
        ext x
        rw [FOFormula.freeVars_and, Finset.mem_union, T.mem_atomIdxListFormula_freeVars hat_ne,
          T.mem_atomIdxListFormula_freeVars hfl_ne, T.mem_atomIdxListFormula_freeVars hne_i,
          hat_eq]
        simp only [List.mem_append]
        constructor
        · rintro (⟨a, ha, hx⟩ | ⟨a, ha, hx⟩)
          · exact ⟨a, Or.inl ha, hx⟩
          · exact ⟨a, Or.inr ha, hx⟩
        · rintro ⟨a, ha | ha, hx⟩
          · exact Or.inl ⟨a, ha, hx⟩
          · exact Or.inr ⟨a, ha, hx⟩
      have hev_and : ∀ μ, (FOFormula.and φ1 φ2).eval db μ =
          (T.atomIdxListFormula (T.boundSubtreeAtoms i)).eval db μ := fun μ => by
        rw [FOFormula.eval_and, T.atomIdxListFormula_eval hno hqh db hat_ne μ,
          T.atomIdxListFormula_eval hno hqh db hfl_ne μ,
          T.atomIdxListFormula_eval hno hqh db hne_i μ, hat_eq, List.map_append, List.prod_append]
      have hcongr_ex : ∀ (l : List Var) (ψ₁ ψ₂ : FOFormula arity C),
          ψ₁.freeVars = ψ₂.freeVars → (∀ μ, ψ₁.eval db μ = ψ₂.eval db μ) →
          ∀ μ, (FOFormula.exList l ψ₁).eval db μ = (FOFormula.exList l ψ₂).eval db μ := by
        intro l ψ₁ ψ₂ hfv hev
        induction l with
        | nil => exact hev
        | cons y ys ihy =>
          intro μ
          simp only [FOFormula.exList_cons,
            FOFormula.eval_ex,
            FOFormula.exList_freeVars, hfv]
          split_ifs
          · exact finsum_congr fun d => ihy _
          · exact ihy μ
      dsimp only [restForm]
      rw [← hcongr_ex restVars _ _ hfv_and hev_and ν']
      have hdisj_φ1 : ∀ y ∈ restVars, y ∉ φ1.freeVars := by
        intro y hy hmem
        rcases List.mem_flatMap.mp hy with ⟨⟨c, hc⟩, _, hyc⟩
        rw [T.mem_atomIdxListFormula_freeVars hat_ne] at hmem
        rcases hmem with ⟨a, ha, hya⟩
        have hnot_anc : ¬ T.isAnc (some c) (T.owner a) := by
          rw [T.owner_of_mem_atomsAt ha]
          intro hca
          have h1 := T.mem_ancIdx_le hca
          have h2 := T.child_gt rfl (List.mem_filter.mp hc).1
          omega
        exact T.boundSubtreeVars_not_mem_anc_atom hno hqh
          (T.parent_of_mem_boundChildren hc) (T.isBound_of_mem_boundChildren hc) hyc hnot_anc hya
      have hsplit := FOFormula.eval_exList_and_disjoint db
        (T.atomIdxListFormula_isSafe (T.atomsAt (some i)))
        (T.atomIdxListFormula_isSafe (kids.flatMap fun c => T.boundSubtreeAtoms c.1))
        (ys₁ := []) (ys₂ := restVars) (fun _ h => nomatch h) hdisj_φ1 ν'
      rw [List.nil_append] at hsplit
      rw [hsplit, FOFormula.exList_nil, hkids_eval]
      congr 1
      rw [T.atomIdxListFormula_eval hno hqh db hat_ne ν']
      simp only [atomProd_eq]
      rw [← List.attach_map_val (l := T.atomsAt (some i))]
      congr 1
      refine List.map_congr_left fun ⟨a_idx, ha⟩ _ => ?_
      have ho : T.owner a_idx = some i := T.owner_of_mem_atomsAt ha
      have hcast : ∀ (u : Option (Fin T.vars.length)) (hu : T.owner a_idx = u),
          T.stateOfDb hno hqh db a_idx (T.projVal (T.owner a_idx) ν') =
          T.stateOfDb hno hqh db a_idx (fun r => T.projVal u ν' (Fin.cast (by rw [hu]) r)) := by
        rintro _ rfl; rfl
      exact hcast (some i) ho
termination_by T.vars.length - i.val

/-- **Main Product Factorization (over any `CommSemiring K`)**:
For every inequality-free q-hierarchical `Q`, `Q.bodyFormula.eval db ν` equals the product of
`localW` over the root `none` and all free variable nodes `T.freeVarNodes`. -/
public theorem eval_bodyFormula_eq_prod_localW {K : Type*} [CommSemiring K]
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical) (db : Database K Voc) (ν : Var → ℕ+) :
    Q.bodyFormula.eval db ν =
      T.localW (T.stateOfDb hno hqh db) none Fin.elim0 *
        (T.freeVarNodes.map fun i =>
          T.localW (T.stateOfDb hno hqh db) (some i) (T.projVal (some i) ν)).prod := by
  classical
  let A := T.stateOfDb hno hqh db
  -- Collect all top-level bound roots (bound children of free nodes) and all free-owned atoms
  let topBound : List (Fin T.vars.length) :=
    T.freeNodes.flatMap fun u => T.boundChildren u
  let freeAtoms : List (Fin Q.atoms.length) :=
    T.freeNodes.flatMap fun u => T.atomsAt u
  -- Helper: every bound variable `j` has a unique highest bound ancestor `c ∈ topBound`
  have htopBound_iff : ∀ c : Fin T.vars.length,
      c ∈ topBound ↔ T.isFreeNode (some c) = false ∧ T.isFreeNode (T.parent c) = true := by
    intro c
    simp only [topBound, List.mem_flatMap, T.mem_boundChildren_iff, freeNodes, List.mem_cons,
      List.mem_map, mem_freeVarNodes_iff]
    constructor
    · rintro ⟨u, hu, hpc, hcb⟩
      refine ⟨hcb, ?_⟩
      rw [hpc]
      rcases hu with rfl | ⟨p, hp, rfl⟩
      · rfl
      · exact hp
    · rintro ⟨hcb, hpf⟩
      refine ⟨T.parent c, ?_, rfl, hcb⟩
      cases hp : T.parent c with
      | none => exact Or.inl rfl
      | some p => exact Or.inr ⟨p, by simpa [hp] using hpf, rfl⟩
  have htopBound_nd : topBound.Nodup := by
    have hfn_nd : T.freeNodes.Nodup :=
      List.nodup_cons.mpr ⟨by simp, T.freeVarNodes_nodup.map (fun _ _ h => Option.some.inj h)⟩
    rw [List.nodup_flatMap]
    refine ⟨fun u _ => ((List.nodup_finRange _).filter _).filter _, ?_⟩
    rw [List.pairwise_iff_getElem]
    intro p q hp hq hpq c hc1 hc2
    have hp1 := T.parent_of_mem_boundChildren hc1
    have hp2 := T.parent_of_mem_boundChildren hc2
    exact Nat.ne_of_lt hpq ((List.Nodup.getElem_inj_iff hfn_nd).mp (hp1.symm.trans hp2))
  have hfree_anc : ∀ (k m : Fin T.vars.length), k ∈ T.ancIdx m →
      T.isFreeNode (some m) = true → T.isFreeNode (some k) = true := by
    intro k
    have aux : ∀ n (m : Fin T.vars.length), m.val = n → k ∈ T.ancIdx m →
        T.isFreeNode (some m) = true → T.isFreeNode (some k) = true := by
      intro n
      refine Nat.strongRecOn n fun n ih m hmn hkm hmf => ?_
      rw [T.ancIdx_eq] at hkm
      rcases List.mem_append.mp hkm with h1' | h2'
      · cases hpm : T.parent m with
        | none => rw [hpm] at h1'; exact absurd h1' List.not_mem_nil
        | some q =>
          rw [hpm] at h1'
          have hqf : T.isFreeNode (some q) = true := by
            simp only [isFreeNode_some, decide_eq_true_eq] at hmf ⊢
            exact T.free_upward_closed hqh hpm hmf
          exact ih q.val (hmn ▸ T.parent_lt m q hpm) q rfl h1' hqf
      · have := List.mem_singleton.mp h2'; subst this; exact hmf
    exact fun m => aux m.val m rfl
  have htop_anc : ∀ j : Fin T.vars.length, T.isFreeNode (some j) = false →
      ∃ c ∈ topBound, T.isAnc (some c) (some j) := by
    have aux : ∀ n (j : Fin T.vars.length), j.val = n → T.isFreeNode (some j) = false →
        ∃ c ∈ topBound, T.isAnc (some c) (some j) := by
      intro n
      refine Nat.strongRecOn n fun n ih j hjn hjb => ?_
      cases hp : T.parent j with
      | none =>
        exact ⟨j, (htopBound_iff j).mpr ⟨hjb, by simp [hp, isFreeNode_none]⟩,
          T.isAnc_refl _⟩
      | some p =>
        cases hpf : T.isFreeNode (some p) with
        | true =>
          exact ⟨j, (htopBound_iff j).mpr ⟨hjb, by simp [hp, hpf]⟩, T.isAnc_refl _⟩
        | false =>
          rcases ih p.val (hjn ▸ T.parent_lt j p hp) p rfl hpf with ⟨c, hc, hcp⟩
          exact ⟨c, hc, T.isAnc_trans hcp
            (by rw [← hp]; exact T.isAnc_of_isAnc_parent (T.isAnc_refl _))⟩
    exact fun j => aux j.val j rfl
  have hlast_anc : ∀ (a : Fin T.vars.length)
      (h : (T.anc (some a)).length - 1 < (T.anc (some a)).length),
      (T.anc (some a))[(T.anc (some a)).length - 1]'h = a := by
    intro a h
    have hanc : T.anc (some a) = T.anc (T.parent a) ++ [a] := by
      change T.ancIdx a = _; rw [T.ancIdx_eq]
    have aux2 : ∀ (l : List (Fin T.vars.length)), l = T.anc (T.parent a) ++ [a] →
        ∀ h' : l.length - 1 < l.length, l[l.length - 1]'h' = a := by
      rintro _ rfl _; simp
    exact aux2 _ hanc h
  have htop_unique : ∀ {c₁ c₂ : Fin T.vars.length}, c₁ ∈ topBound → c₂ ∈ topBound →
      ∀ {u : Option (Fin T.vars.length)}, T.isAnc (some c₁) u → T.isAnc (some c₂) u → c₁ = c₂ := by
    intro c₁ c₂ hc1 hc2 u h1 h2
    have hpref1 := T.isAnc_prefix h1
    have hpref2 := T.isAnc_prefix h2
    have hlt_or : (T.anc (some c₁)).length ≤ (T.anc (some c₂)).length ∨
        (T.anc (some c₂)).length ≤ (T.anc (some c₁)).length := le_total _ _
    have haux_le : ∀ (a b : Fin T.vars.length), a ∈ topBound → b ∈ topBound →
        T.anc (some a) <+: T.anc u → T.anc (some b) <+: T.anc u →
        (T.anc (some a)).length ≤ (T.anc (some b)).length → a = b := by
      intro a b ha hb hpa hpb hle
      have hla_pos : 0 < (T.anc (some a)).length := by
        change 0 < (T.ancIdx a).length; rw [T.ancIdx_eq]; simp
      have hpos : (T.anc (some a)).length - 1 < (T.anc (some a)).length := by omega
      have hga := hlast_anc a hpos
      by_cases heq : (T.anc (some a)).length = (T.anc (some b)).length
      · have hposb : (T.anc (some a)).length - 1 < (T.anc (some b)).length := by omega
        have hposb' : (T.anc (some b)).length - 1 < (T.anc (some b)).length := by omega
        have hgb : (T.anc (some b))[(T.anc (some a)).length - 1]'hposb = b := by
          simp only [heq]; exact hlast_anc b hposb'
        exact (hga.symm.trans (List.IsPrefix.getElem hpa hpos)).trans
          ((List.IsPrefix.getElem hpb hposb).symm.trans hgb)
      · exfalso
        have hlt : (T.anc (some a)).length < (T.anc (some b)).length := lt_of_le_of_ne hle heq
        have hposb : (T.anc (some a)).length - 1 < (T.anc (T.parent b)).length := by
          have hlb : (T.anc (some b)).length = (T.anc (T.parent b)).length + 1 := by
            change (T.ancIdx b).length = _
            rw [T.ancIdx_eq, List.length_append, List.length_singleton]
          omega
        have ha_in_pb : a ∈ T.anc (T.parent b) := by
          have hpb' : T.anc (T.parent b) <+: T.anc (some b) := by
            change T.anc (T.parent b) <+: T.ancIdx b; rw [T.ancIdx_eq]; exact List.prefix_append _ _
          have heq_u := (List.IsPrefix.getElem hpa hpos).trans
            (List.IsPrefix.getElem hpb (lt_of_lt_of_le hposb hpb'.length_le)).symm
          have heq_pb := List.IsPrefix.getElem hpb' hposb
          have : (T.anc (T.parent b))[(T.anc (some a)).length - 1]'hposb = a :=
            (heq_pb.trans heq_u.symm).trans hga
          rw [← this]; exact List.getElem_mem hposb
        have hpf_b := ((htopBound_iff b).mp hb).2
        have haf : T.isFreeNode (some a) = true := by
          cases hp : T.parent b with
          | none => rw [hp] at ha_in_pb; exact absurd ha_in_pb List.not_mem_nil
          | some p =>
            rw [hp] at ha_in_pb hpf_b
            exact hfree_anc a p ha_in_pb hpf_b
        have hab := ((htopBound_iff a).mp ha).1
        rw [haf] at hab; exact Bool.noConfusion hab
    rcases hlt_or with hle | hle
    · exact haux_le c₁ c₂ hc1 hc2 hpref1 hpref2 hle
    · exact (haux_le c₂ c₁ hc2 hc1 hpref2 hpref1 hle).symm
  -- Partition `List.finRange Q.atoms.length` into `freeAtoms ++ topBound.flatMap boundSubtreeAtoms`
  let allAtoms := freeAtoms ++ topBound.flatMap fun c => T.boundSubtreeAtoms c
  have hallAtoms_perm : (List.finRange Q.atoms.length).Perm allAtoms := by
    have hnd_free : freeAtoms.Nodup := by
      have hfn_nd : T.freeNodes.Nodup :=
        List.nodup_cons.mpr ⟨by simp, T.freeVarNodes_nodup.map (fun _ _ h => Option.some.inj h)⟩
      rw [List.nodup_flatMap]
      refine ⟨fun u _ => (List.nodup_finRange _).filter _, ?_⟩
      rw [List.pairwise_iff_getElem]
      intro p q hp hq hpq a ha1 ha2
      exact Nat.ne_of_lt hpq ((List.Nodup.getElem_inj_iff hfn_nd).mp
        ((T.owner_of_mem_atomsAt ha1).symm.trans (T.owner_of_mem_atomsAt ha2)))
    have hnd_bound : (topBound.flatMap fun c => T.boundSubtreeAtoms c).Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun c hc => T.boundSubtreeAtoms_nodup hqh ((htopBound_iff c).mp hc).1, ?_⟩
      rw [List.pairwise_iff_getElem]
      intro p q hp hq hpq a ha1 ha2
      have hc1 : topBound[p]'hp ∈ topBound := List.getElem_mem hp
      have hc2 : topBound[q]'hq ∈ topBound := List.getElem_mem hq
      have h1 := (T.mem_boundSubtreeAtoms_iff hqh ((htopBound_iff _).mp hc1).1 a).mp ha1
      have h2 := (T.mem_boundSubtreeAtoms_iff hqh ((htopBound_iff _).mp hc2).1 a).mp ha2
      exact Nat.ne_of_lt hpq
        ((List.Nodup.getElem_inj_iff htopBound_nd).mp (htop_unique hc1 hc2 h1 h2))
    have hnd_all : allAtoms.Nodup := by
      rw [List.nodup_append]
      refine ⟨hnd_free, hnd_bound, fun a ha1 b ha2 hab => ?_⟩
      subst hab
      rcases List.mem_flatMap.mp ha1 with ⟨u, hu, hau⟩
      rcases List.mem_flatMap.mp ha2 with ⟨c, hc, hac⟩
      have hca := (T.mem_boundSubtreeAtoms_iff hqh ((htopBound_iff c).mp hc).1 a).mp hac
      rw [T.owner_of_mem_atomsAt hau] at hca
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact List.not_mem_nil hca
      · rcases List.mem_map.mp hu' with ⟨p, hp, rfl⟩
        have hpf : T.isFreeNode (some p) = true := T.mem_freeVarNodes_iff.mp hp
        have hcf : T.isFreeNode (some c) = true := hfree_anc c p hca hpf
        have hcb := ((htopBound_iff c).mp hc).1
        rw [hcf] at hcb; exact Bool.noConfusion hcb
    rw [List.perm_ext_iff_of_nodup (List.nodup_finRange _) hnd_all]
    intro a
    simp only [List.mem_finRange, true_iff, allAtoms, List.mem_append, List.mem_flatMap,
      freeAtoms, freeNodes, T.mem_atomsAt_iff]
    cases ho : T.owner a with
    | none => exact Or.inl ⟨none, List.mem_cons_self, rfl⟩
    | some j =>
      cases hjf : T.isFreeNode (some j) with
      | true =>
        exact Or.inl ⟨some j,
          List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, T.mem_freeVarNodes_iff.mpr hjf, rfl⟩), rfl⟩
      | false =>
        rcases htop_anc j hjf with ⟨c, hc, hcj⟩
        exact Or.inr ⟨c, hc,
          (T.mem_boundSubtreeAtoms_iff hqh ((htopBound_iff c).mp hc).1 a).mpr
            (by rw [ho]; exact hcj)⟩
  -- Rewrite `Q.bodyFormula` using `allAtoms` and `topBound.flatMap boundSubtreeVars`
  have hall_ne : allAtoms ≠ [] := fun h =>
    Q.atoms_nonempty (List.eq_nil_of_length_eq_zero (by
      have := hallAtoms_perm.length_eq
      rw [h, List.length_finRange, List.length_nil] at this; exact this))
  have hfin_eq_atoms : (List.finRange Q.atoms.length).map (fun a => Q.atoms[a]) = Q.atoms :=
    List.ext_getElem (by simp) (fun n h1 h2 => by simp)
  have hQ_fv_eq :
      (T.atomIdxListFormula allAtoms).freeVars = (CQ.atomsFormula Q.atoms).freeVars := by
    rw [← T.atomIdxListFormula_freeVars_of_perm hallAtoms_perm (by
      intro h
      exact Q.atoms_nonempty (List.eq_nil_of_length_eq_zero (by
        simpa using congrArg List.length h)))]
    simp only [atomIdxListFormula, hfin_eq_atoms]
  have hQ_ev_eq : ∀ μ,
      (T.atomIdxListFormula allAtoms).eval db μ = (CQ.atomsFormula Q.atoms).eval db μ := fun μ => by
    rw [← T.atomIdxListFormula_eval_of_perm db hallAtoms_perm (by
      intro h
      exact Q.atoms_nonempty (List.eq_nil_of_length_eq_zero (by
        simpa using congrArg List.length h)))]
    simp only [atomIdxListFormula, hfin_eq_atoms]
  -- Filter `Q.boundVars` to `Q.bodyVars` = `topBound.flatMap boundSubtreeVars`
  let allBoundVars := topBound.flatMap fun c => T.boundSubtreeVars c
  have hbv_toFinset :
      (Q.boundVars.filter fun y => y ∈ (CQ.atomsFormula Q.atoms).freeVars).toFinset =
      allBoundVars.toFinset := by
    ext y
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq,
      CQ.atomsFormula_freeVars Q.atoms_nonempty, allBoundVars, List.mem_flatMap]
    have hbody : Q.atoms.foldr (fun a s => a.vars ∪ s) ∅ = Q.bodyVars := rfl
    rw [hbody]
    have hfree : Q.freeVars = Q.bodyVars \ Q.boundVars.toFinset := Q.headVars_eq_free
    constructor
    · rintro ⟨hyb, hybody⟩
      have hynf : y ∉ Q.freeVars := by
        rw [hfree, Finset.mem_sdiff]; intro h; exact h.2 (List.mem_toFinset.mpr hyb)
      rcases List.getElem_of_mem ((T.mem_vars y).mpr hybody) with ⟨k, hk, hvk⟩
      let j : Fin T.vars.length := ⟨k, hk⟩
      have hjb : T.isFreeNode (some j) = false := by simp [isFreeNode_some, j,
        hvk, hynf]
      rcases htop_anc j hjb with ⟨c, hc, hcj⟩
      exact ⟨c, hc,
        (T.mem_boundSubtreeVars_iff hqh ((htopBound_iff c).mp hc).1 y).mpr ⟨j, hcj, hvk⟩⟩
    · rintro ⟨c, hc, hyc⟩
      rcases (T.mem_boundSubtreeVars_iff hqh ((htopBound_iff c).mp hc).1 y).mp hyc with
        ⟨j, hcj, rfl⟩
      have hjbody : T.vars[j] ∈ Q.bodyVars := (T.mem_vars _).mp (List.getElem_mem _)
      have hjnf : T.vars[j] ∉ Q.freeVars := by
        intro hjf
        have hcf : T.isFreeNode (some c) = true :=
          hfree_anc c j hcj (by
            simp only [isFreeNode_some, decide_eq_true_eq]; exact hjf)
        have hcb := ((htopBound_iff c).mp hc).1
        rw [hcf] at hcb; exact Bool.noConfusion hcb
      refine ⟨?_, hjbody⟩
      by_contra hnb
      exact hjnf (by rw [hfree, Finset.mem_sdiff]; exact ⟨hjbody, by simpa using hnb⟩)
  have hcongr_ex : ∀ (l : List Var) (ψ₁ ψ₂ : FOFormula arity C),
      ψ₁.freeVars = ψ₂.freeVars → (∀ μ, ψ₁.eval db μ = ψ₂.eval db μ) →
      ∀ μ, (FOFormula.exList l ψ₁).eval db μ = (FOFormula.exList l ψ₂).eval db μ := by
    intro l ψ₁ ψ₂ hfv hev
    induction l with
    | nil => exact hev
    | cons y ys ihy =>
      intro μ
      simp only [FOFormula.exList_cons,
        FOFormula.eval_ex,
        FOFormula.exList_freeVars, hfv]
      split_ifs
      · exact finsum_congr fun d => ihy _
      · exact ihy μ
  rw [CQ.bodyFormula_eq, FOFormula.eval_exList_filter_freeVars db,
    FOFormula.eval_exList_congr_toFinset db (CQ.atomsFormula_isConj _).isSafe hbv_toFinset ν,
    ← hcongr_ex allBoundVars _ _ hQ_fv_eq hQ_ev_eq ν]
  -- Evaluate `exList allBoundVars (atomIdxListFormula allAtoms)` and match with `∏ u ∈ freeNodes,
  -- localW A u`
  have hrhs_eq : T.localW A none Fin.elim0 *
      (T.freeVarNodes.map fun i => T.localW A (some i) (T.projVal (some i) ν)).prod =
      (T.freeNodes.map fun u => T.atomProd A u (T.projVal u ν)).prod *
        (topBound.map fun c => T.boundChildSum A c rfl (T.projVal (T.parent c) ν)).prod := by
    have hprod_mul : ∀ (l : List (Option (Fin T.vars.length))) (f g : Option (Fin T.vars.length) →
      K),
        (l.map fun u => f u * g u).prod = (l.map f).prod * (l.map g).prod := by
      intro l f g; induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.prod_cons, ih]
        exact mul_mul_mul_comm _ _ _ _
    have hfree_prod : T.localW A none Fin.elim0 *
        (T.freeVarNodes.map fun i => T.localW A (some i) (T.projVal (some i) ν)).prod =
        (T.freeNodes.map fun u => T.localW A u (T.projVal u ν)).prod := by
      simp only [freeNodes, List.map_cons, List.prod_cons, List.map_map]
      congr 1
      have h0 : T.projVal none ν = Fin.elim0 := funext fun r => nomatch r
      rw [h0]
    rw [hfree_prod]
    simp only [localW_eq]
    rw [hprod_mul]
    congr 1
    dsimp only [topBound]
    rw [List.map_flatMap, list_prod_flatMap]
    congr 1
    refine List.map_congr_left fun u _ => ?_
    rw [← List.attach_map_val (l := T.boundChildren u)]
    congr 1
    refine List.map_congr_left fun ⟨c, hc⟩ _ => ?_
    have hcast : ∀ (v : Option (Fin T.vars.length)) (hp : T.parent c = v),
        T.boundChildSum A c hp (T.projVal v ν) =
          T.boundChildSum A c rfl (T.projVal (T.parent c) ν) := by
      rintro _ rfl; rfl
    exact hcast u (T.parent_of_mem_boundChildren hc)
  rw [hrhs_eq]
  have hfreeAtoms_prod : ∀ (l : List (Option (Fin T.vars.length))),
      ((l.flatMap fun u => T.atomsAt u).map
        (fun a_idx => A a_idx (T.projVal (T.owner a_idx) ν))).prod =
      (l.map fun u => T.atomProd A u (T.projVal u ν)).prod := by
    intro l; rw [List.map_flatMap, list_prod_flatMap]
    congr 1; refine List.map_congr_left fun u _ => ?_
    simp only [atomProd_eq]
    rw [← List.attach_map_val (l := T.atomsAt u)]
    congr 1; refine List.map_congr_left fun ⟨a_idx, ha⟩ _ => ?_
    have hcast : ∀ (v : Option (Fin T.vars.length)) (ho : T.owner a_idx = v),
        A a_idx (T.projVal (T.owner a_idx) ν) =
          A a_idx (fun r => T.projVal v ν (Fin.cast (by rw [ho]) r)) := by
      rintro _ rfl; rfl
    exact hcast u (T.owner_of_mem_atomsAt ha)
  cases htb : topBound with
  | nil =>
    have hbv_nil : allBoundVars = [] := by simp [allBoundVars, htb]
    have hall_eq : allAtoms = freeAtoms := by simp [allAtoms, htb]
    have hfa_ne : freeAtoms ≠ [] := by rwa [← hall_eq]
    rw [hbv_nil, FOFormula.exList_nil, hall_eq, T.atomIdxListFormula_eval hno hqh db hfa_ne ν,
      List.map_nil, List.prod_nil, mul_one]
    exact hfreeAtoms_prod T.freeNodes
  | cons c0 cs =>
    have htb_ne : topBound ≠ [] := by rw [htb]; exact List.cons_ne_nil _ _
    have htb_eval : FOFormula.eval db
        (FOFormula.exList allBoundVars
          (T.atomIdxListFormula (topBound.flatMap fun c => T.boundSubtreeAtoms c))) ν =
        (topBound.map fun c => T.boundChildSum A c rfl (T.projVal (T.parent c) ν)).prod := by
      have hba_eq : (FOFormula.bigAnd
          (topBound.map fun c => T.atomIdxListFormula (T.boundSubtreeAtoms c))).eval db =
          (T.atomIdxListFormula (topBound.flatMap fun c => T.boundSubtreeAtoms c)).eval db :=
        funext fun μ => T.eval_bigAnd_atomIdxLists db topBound htb_ne
          (fun c => T.boundSubtreeAtoms c)
          (fun c hc => T.boundSubtreeAtoms_nonempty hno hqh ((htopBound_iff c).mp hc).1) μ
      have hfl_ne : topBound.flatMap (fun c => T.boundSubtreeAtoms c) ≠ [] := by
        rcases List.exists_mem_of_ne_nil _ htb_ne with ⟨c, hc⟩
        rcases List.exists_mem_of_ne_nil _
          (T.boundSubtreeAtoms_nonempty hno hqh ((htopBound_iff c).mp hc).1) with ⟨a, ha⟩
        exact List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨c, hc, ha⟩)
      have hba_fv : (FOFormula.bigAnd
          (topBound.map fun c => T.atomIdxListFormula (T.boundSubtreeAtoms c))).freeVars =
          (T.atomIdxListFormula (topBound.flatMap fun c => T.boundSubtreeAtoms c)).freeVars := by
        ext x
        rw [T.mem_atomIdxListFormula_freeVars hfl_ne]
        have haux : ∀ (m : List (Fin T.vars.length)), m ≠ [] → (∀ c ∈ m, c ∈ topBound) →
            (x ∈ (FOFormula.bigAnd
                (m.map fun c => T.atomIdxListFormula (T.boundSubtreeAtoms c))).freeVars ↔
              ∃ c ∈ m, ∃ a ∈ T.boundSubtreeAtoms c, x ∈ (Q.atoms[a]).vars) := by
          intro m; induction m with
          | nil => intro h; exact absurd rfl h
          | cons d ds ihd =>
            intro _ hm
            cases ds with
            | nil =>
              simp only [List.map_cons, List.map_nil,
                FOFormula.bigAnd_singleton, List.mem_singleton,
                exists_eq_left]
              exact T.mem_atomIdxListFormula_freeVars (T.boundSubtreeAtoms_nonempty hno hqh
                ((htopBound_iff d).mp (hm d List.mem_cons_self)).1)
            | cons e es =>
              change x ∈ (T.atomIdxListFormula (T.boundSubtreeAtoms d)).freeVars ∪
                  (FOFormula.bigAnd ((e :: es).map fun c =>
                    T.atomIdxListFormula (T.boundSubtreeAtoms c))).freeVars ↔ _
              rw [Finset.mem_union,
                ihd (List.cons_ne_nil _ _) (fun z hz => hm z (List.mem_cons_of_mem _ hz)),
                T.mem_atomIdxListFormula_freeVars (T.boundSubtreeAtoms_nonempty hno hqh
                  ((htopBound_iff d).mp (hm d List.mem_cons_self)).1)]
              constructor
              · rintro (⟨a, ha, hx⟩ | ⟨c, hc, a, ha, hx⟩)
                · exact ⟨d, List.mem_cons_self, a, ha, hx⟩
                · exact ⟨c, List.mem_cons_of_mem _ hc, a, ha, hx⟩
              · rintro ⟨c, hc, a, ha, hx⟩
                rcases List.mem_cons.mp hc with rfl | hc'
                · exact Or.inl ⟨a, ha, hx⟩
                · exact Or.inr ⟨c, hc', a, ha, hx⟩
        rw [haux topBound htb_ne (fun _ h => h)]
        simp only [List.mem_flatMap]
        constructor
        · rintro ⟨c, hc, a, ha, hx⟩; exact ⟨a, ⟨c, hc, ha⟩, hx⟩
        · rintro ⟨a, ⟨c, hc, ha⟩, hx⟩; exact ⟨c, hc, a, ha, hx⟩
      rw [← hcongr_ex allBoundVars _ _ hba_fv (fun μ => congrFun hba_eq μ) ν]
      rw [eval_exList_disjoint_list db topBound htb_ne (fun c => T.boundSubtreeVars c)
        (fun c => T.atomIdxListFormula (T.boundSubtreeAtoms c))
        (fun _ _ => T.atomIdxListFormula_isSafe _)
        (fun c1 hc1 c2 hc2 hne y hy hmem => by
          rw [T.mem_atomIdxListFormula_freeVars
            (T.boundSubtreeAtoms_nonempty hno hqh ((htopBound_iff c2).mp hc2).1)] at hmem
          rcases hmem with ⟨a, ha, hva⟩
          have hnot_anc : ¬ T.isAnc (some c1) (T.owner a) := fun h1 =>
            hne (htop_unique hc1 hc2 h1
              ((T.mem_boundSubtreeAtoms_iff hqh ((htopBound_iff c2).mp hc2).1 a).mp ha))
          exact T.boundSubtreeVars_not_mem_anc_atom hno hqh rfl
            ((htopBound_iff c1).mp hc1).1 hy hnot_anc hva)
        htopBound_nd ν]
      congr 1
      refine List.map_congr_left fun c hc =>
        T.eval_boundSubtree hno hqh db c ((htopBound_iff c).mp hc).1 ν
    cases hfa : freeAtoms with
    | nil =>
      have hall_eq : allAtoms = topBound.flatMap fun c => T.boundSubtreeAtoms c := by
        simp [allAtoms, hfa]
      have hfp1 : (T.freeNodes.map fun u => T.atomProd A u (T.projVal u ν)).prod = 1 := by
        rw [← hfreeAtoms_prod T.freeNodes]; change (freeAtoms.map _).prod = 1; simp [hfa]
      rw [hall_eq, hfp1, one_mul, htb_eval, htb]
    | cons a0 as0 =>
      have hfa_ne : freeAtoms ≠ [] := by rw [hfa]; exact List.cons_ne_nil _ _
      have hfl_ne : topBound.flatMap (fun c => T.boundSubtreeAtoms c) ≠ [] := by
        rcases List.exists_mem_of_ne_nil _ htb_ne with ⟨c, hc⟩
        rcases List.exists_mem_of_ne_nil _
          (T.boundSubtreeAtoms_nonempty hno hqh ((htopBound_iff c).mp hc).1) with ⟨a, ha⟩
        exact List.ne_nil_of_mem (List.mem_flatMap.mpr ⟨c, hc, ha⟩)
      let φ1 := T.atomIdxListFormula freeAtoms
      let φ2 := T.atomIdxListFormula (topBound.flatMap fun c => T.boundSubtreeAtoms c)
      have hfv_and : (FOFormula.and φ1 φ2).freeVars = (T.atomIdxListFormula allAtoms).freeVars := by
        ext x
        simp only [FOFormula.freeVars_and,
          Finset.mem_union, φ1, φ2,
          T.mem_atomIdxListFormula_freeVars hfa_ne, T.mem_atomIdxListFormula_freeVars hfl_ne,
          T.mem_atomIdxListFormula_freeVars hall_ne, allAtoms, List.mem_append]
        constructor
        · rintro (⟨a, ha, hx⟩ | ⟨a, ha, hx⟩)
          · exact ⟨a, Or.inl ha, hx⟩
          · exact ⟨a, Or.inr ha, hx⟩
        · rintro ⟨a, ha | ha, hx⟩
          · exact Or.inl ⟨a, ha, hx⟩
          · exact Or.inr ⟨a, ha, hx⟩
      have hev_and : ∀ μ, (FOFormula.and φ1 φ2).eval db μ =
          (T.atomIdxListFormula allAtoms).eval db μ := fun μ => by
        simp only [FOFormula.eval_and,
          φ1, φ2,
          T.atomIdxListFormula_eval hno hqh db hfa_ne μ,
          T.atomIdxListFormula_eval hno hqh db hfl_ne μ,
          T.atomIdxListFormula_eval hno hqh db hall_ne μ, allAtoms, List.map_append,
            List.prod_append]
      rw [← hcongr_ex allBoundVars _ _ hfv_and hev_and ν]
      have hdisj_φ1 : ∀ y ∈ allBoundVars, y ∉ φ1.freeVars := by
        intro y hy hmem
        rcases List.mem_flatMap.mp hy with ⟨c, hc, hyc⟩
        rw [T.mem_atomIdxListFormula_freeVars hfa_ne] at hmem
        rcases hmem with ⟨a, ha, hya⟩
        rcases List.mem_flatMap.mp ha with ⟨u, hu, hau⟩
        have hnot_anc : ¬ T.isAnc (some c) (T.owner a) := by
          rw [T.owner_of_mem_atomsAt hau]
          intro hcu
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact List.not_mem_nil hcu
          · rcases List.mem_map.mp hu' with ⟨p, hp, rfl⟩
            have hpf : T.isFreeNode (some p) = true := T.mem_freeVarNodes_iff.mp hp
            have hcf : T.isFreeNode (some c) = true := by
              have aux : ∀ n (m : Fin T.vars.length), m.val = n → c ∈ T.ancIdx m →
                  T.isFreeNode (some m) = true → T.isFreeNode (some c) = true := by
                intro n
                refine Nat.strongRecOn n fun k ih m hm hcm hmf => ?_
                rw [T.ancIdx_eq] at hcm
                rcases List.mem_append.mp hcm with h1' | h2'
                · cases hpm : T.parent m with
                  | none => rw [hpm] at h1'; exact absurd h1' List.not_mem_nil
                  | some q =>
                    have hqlt : q.val < k := hm ▸ T.parent_lt m q hpm
                    rw [hpm] at h1'
                    have hqf : T.isFreeNode (some q) = true := by
                      simp only [isFreeNode_some, decide_eq_true_eq] at hmf ⊢
                      exact T.free_upward_closed hqh hpm hmf
                    exact ih q.val hqlt q rfl h1' hqf
                · have := List.mem_singleton.mp h2'; subst this; exact hmf
              exact aux p.val p rfl hcu hpf
            have hcb := ((htopBound_iff c).mp hc).1
            rw [hcf] at hcb; exact Bool.noConfusion hcb
        exact T.boundSubtreeVars_not_mem_anc_atom hno hqh rfl ((htopBound_iff c).mp hc).1 hyc
          hnot_anc hya
      have hsplit := FOFormula.eval_exList_and_disjoint db
        (T.atomIdxListFormula_isSafe freeAtoms)
        (T.atomIdxListFormula_isSafe (topBound.flatMap fun c => T.boundSubtreeAtoms c))
        (ys₁ := []) (ys₂ := allBoundVars) (fun _ h => nomatch h) hdisj_φ1 ν
      rw [List.nil_append] at hsplit
      rw [hsplit, FOFormula.exList_nil, htb_eval, htb,
        T.atomIdxListFormula_eval hno hqh db hfa_ne ν]
      congr 1
      exact hfreeAtoms_prod T.freeNodes

/-! ## 3. Full-Reduced Active-Weight Factorization (Zero-Divisor-Free Semirings) -/

/-- Replacing `localW` by `activeWeight` in the free-node product preserves the exact value for
every valuation `ν`. -/
public theorem prod_activeWeight_eq_prod_localW {K : Type*} [CommSemiring K]
    (A : T.VTreeState K) (ν : Var → ℕ+) :
    T.activeWeight A none Fin.elim0 *
        (T.freeVarNodes.map fun i => T.activeWeight A (some i) (T.projVal (some i) ν)).prod =
      T.localW A none Fin.elim0 *
        (T.freeVarNodes.map fun i => T.localW A (some i) (T.projVal (some i) ν)).prod := by
  classical
  by_cases hall : T.localW A none Fin.elim0 ≠ 0 ∧
      ∀ i ∈ T.freeVarNodes, T.localW A (some i) (T.projVal (some i) ν) ≠ 0
  · -- Every free node has `localW ≠ 0` at `ν`, hence every free node is active at `ν`!
    have hact_idx : ∀ n (i : Fin T.vars.length), T.vars.length - i.val = n →
        T.isFreeNode (some i) = true → T.isActiveIdx A i (T.projVal (some i) ν) := by
      intro n
      refine Nat.strongRecOn n fun k ih i hi hif => ?_
      rw [T.isActiveIdx_iff]
      refine ⟨hall.2 i (T.mem_freeVarNodes_iff.mpr hif), fun c hc => ?_⟩
      have hlt : T.vars.length - c.val < k := by
        have := T.child_gt rfl (List.mem_filter.mp hc).1; omega
      have hcf := T.isFree_of_mem_freeChildren hc
      have hpc := T.parent_of_mem_freeChildren hc
      refine ⟨ν T.vars[c], ?_⟩
      have hch :
          T.childTuple c hpc (T.projVal (some i) ν) (ν T.vars[c]) = T.projVal (some c) ν := by
        rw [← T.projVal_childTuple c hpc ν (ν T.vars[c]), Function.update_eq_self]
      rw [hch]
      exact ih (T.vars.length - c.val) hlt c rfl hcf
    have hact_root : T.isActiveRoot A := by
      refine ⟨hall.1, fun c hc => ?_⟩
      have hcf := T.isFree_of_mem_freeChildren hc
      have hpc := T.parent_of_mem_freeChildren hc
      refine ⟨ν T.vars[c], ?_⟩
      have hch : T.childTuple c hpc Fin.elim0 (ν T.vars[c]) = T.projVal (some c) ν := by
        have h0 : Fin.elim0 = T.projVal none ν := funext fun r => nomatch r
        rw [h0, ← T.projVal_childTuple c hpc ν (ν T.vars[c]), Function.update_eq_self]
      rw [hch]
      exact hact_idx (T.vars.length - c.val) c rfl hcf
    have hr : T.activeWeight A none Fin.elim0 = T.localW A none Fin.elim0 :=
      (T.activeWeight_eq A none Fin.elim0).trans (ite_eq_left hact_root)
    rw [hr]
    congr 1
    congr 1
    refine List.map_congr_left fun i hi => ?_
    simp [activeWeight_eq, isActive_some,
      hact_idx (T.vars.length - i.val) i rfl (T.mem_freeVarNodes_iff.mp hi)]
  · -- At least one free node has `localW = 0` at `ν`, so both sides are `0`!
    have hzero_rhs : T.localW A none Fin.elim0 *
        (T.freeVarNodes.map fun i => T.localW A (some i) (T.projVal (some i) ν)).prod = 0 := by
      by_cases hr0 : T.localW A none Fin.elim0 = 0
      · rw [hr0, zero_mul]
      · push Not at hall
        rcases hall hr0 with ⟨i, hi, hi0⟩
        rw [List.prod_eq_zero (List.mem_map.mpr ⟨i, hi, hi0⟩), mul_zero]
    have hzero_lhs : T.activeWeight A none Fin.elim0 *
        (T.freeVarNodes.map fun i =>
          T.activeWeight A (some i) (T.projVal (some i) ν)).prod = 0 := by
      by_cases hr0 : T.localW A none Fin.elim0 = 0
      · have : T.activeWeight A none Fin.elim0 = 0 := by
          refine (T.activeWeight_eq A none Fin.elim0).trans ?_
          split_ifs <;> [exact hr0; rfl]
        rw [this, zero_mul]
      · push Not at hall
        rcases hall hr0 with ⟨i, hi, hi0⟩
        have : T.activeWeight A (some i) (T.projVal (some i) ν) = 0 := by
          simp only [activeWeight_eq]; split_ifs <;> [exact hi0; rfl]
        rw [List.prod_eq_zero (List.mem_map.mpr ⟨i, hi, this⟩), mul_zero]
    rw [hzero_lhs, hzero_rhs]

/-- **Exact Full-Reduced Factorization of `Q.bodyFormula.eval db ν`** over any commutative
semiring `K`. -/
public theorem eval_bodyFormula_eq_prod_activeWeight {K : Type*} [CommSemiring K]
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical)
    (db : Database K Voc) (ν : Var → ℕ+) :
    Q.bodyFormula.eval db ν =
      T.activeWeight (T.stateOfDb hno hqh db) none Fin.elim0 *
        (T.freeVarNodes.map fun i =>
          T.activeWeight (T.stateOfDb hno hqh db) (some i) (T.projVal (some i) ν)).prod :=
  (T.eval_bodyFormula_eq_prod_localW hno hqh db ν).trans
    (T.prod_activeWeight_eq_prod_localW _ ν).symm

public theorem freeVarNodes_eq :
    T.freeVarNodes = (List.finRange T.vars.length).filter fun i => T.isFreeNode (some i) := rfl

end QHVTree

end

end Papers.arxiv_2310_04118

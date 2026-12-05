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

public import Papers.arxiv_2310_04118.FreeConnexSplit

import Mathlib.Tactic.Linarith

/-!
# V-Tree Decomposition and Incremental Semantics for Q-Hierarchical CQs

This module constructs the canonical rooted v-tree (`QHVTree`) for every inequality-free
q-hierarchical conjunctive query `Q` (handling self-joins, repeated variables, nullary atoms,
and Boolean/full/non-full queries uniformly) and proves:

1. **Exact Ancestor-Path Property (`QHVTree.atom_vars_eq_anc`)**: every body atom `a` attaches to
   its deepest variable node `owner a`, and `a.vars` equals the exact set of variables along the
   ancestor path `anc (owner a)`.
2. **Free-Prefix Property (`QHVTree.free_upward_closed`)**: free variables form an upward-closed
   prefix of the v-tree.
3. **Atom-Indexed State Semantics (`VTreeState`)**: `localW`, `nodeVal`, `isActive`, `activeCount`,
   and `activeTable` over any `[CommSemiring K] [NoZeroDivisors K]`, with:
   - exact zero initialization on the empty state,
   - exact single-atom-entry incremental delta along a single root-to-`owner a` path,
   - exact full-reduced product factorization of `Q.ansEnum db`.
-/

namespace Papers.arxiv_2310_04118

public section

/-! ## 1. Canonical V-Tree Construction for Inequality-Free Q-Hierarchical CQs -/

section VTreeBuild

variable {R C : Type*} {arity : R → ℕ} [DecidableEq R] [DecidableEq C] {Voc : Vocab arity C}

/-- Total strict order key on variables of `Q`: larger `relAtomIndices` cardinality first, then
free variables before bound variables, then smaller `Var` id first. -/
@[expose] public noncomputable def qhVarLe (Q : CQ arity C Voc) (x y : Var) : Bool :=
  if (Q.relAtomIndices x).card ≠ (Q.relAtomIndices y).card then
    decide ((Q.relAtomIndices y).card < (Q.relAtomIndices x).card)
  else if decide (x ∈ Q.freeVars) ≠ decide (y ∈ Q.freeVars) then
    decide (x ∈ Q.freeVars)
  else
    decide (x ≤ y)

private theorem qhVarLe_total (Q : CQ arity C Voc) (x y : Var) :
    qhVarLe Q x y = true ∨ qhVarLe Q y x = true := by
  classical
  unfold qhVarLe
  by_cases hc : (Q.relAtomIndices x).card = (Q.relAtomIndices y).card
  · simp only [hc, ne_eq, not_true_eq_false, ↓reduceIte]
    by_cases hf : decide (x ∈ Q.freeVars) = decide (y ∈ Q.freeVars)
    · simp only [hf, not_true_eq_false, ↓reduceIte, decide_eq_true_eq]
      exact le_total x y
    · simp only [hf, not_false_eq_true, ↓reduceIte, Ne.symm hf, decide_eq_true_eq]
      by_cases hx : x ∈ Q.freeVars
      · left; exact hx
      · right
        by_contra hy
        exact hf (by simp [hx, hy])
  · simp only [hc, ne_eq, not_false_eq_true, ↓reduceIte, Ne.symm hc, decide_eq_true_eq]
    omega

private theorem qhVarLe_trans (Q : CQ arity C Voc) (x y z : Var)
    (hxy : qhVarLe Q x y = true) (hyz : qhVarLe Q y z = true) :
    qhVarLe Q x z = true := by
  classical
  unfold qhVarLe at hxy hyz ⊢
  by_cases h1 : (Q.relAtomIndices x).card = (Q.relAtomIndices y).card <;>
  by_cases h2 : (Q.relAtomIndices y).card = (Q.relAtomIndices z).card
  · simp only [h1, h2, ne_eq, not_true_eq_false, ↓reduceIte] at hxy hyz ⊢
    by_cases fx : x ∈ Q.freeVars <;> by_cases fy : y ∈ Q.freeVars <;>
    by_cases fz : z ∈ Q.freeVars
    all_goals simp only [fx, fy, fz, decide_true, decide_false, not_true_eq_false,
      not_false_eq_true, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte,
      decide_eq_true_eq] at hxy hyz ⊢
    all_goals exact le_trans hxy hyz
  · simp only [h1, h2, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte,
      decide_eq_true_eq] at hxy hyz
    have hlt : (Q.relAtomIndices z).card < (Q.relAtomIndices x).card := by omega
    have hne : (Q.relAtomIndices x).card ≠ (Q.relAtomIndices z).card := by omega
    simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte, decide_eq_true_eq]
    exact hlt
  · simp only [h1, ne_eq, not_false_eq_true, ↓reduceIte, decide_eq_true_eq] at hxy
    have hlt : (Q.relAtomIndices z).card < (Q.relAtomIndices x).card := by omega
    have hne : (Q.relAtomIndices x).card ≠ (Q.relAtomIndices z).card := by omega
    simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte, decide_eq_true_eq]
    exact hlt
  · simp only [h1, h2, ne_eq, not_false_eq_true, ↓reduceIte, decide_eq_true_eq] at hxy hyz
    have hlt : (Q.relAtomIndices z).card < (Q.relAtomIndices x).card := by omega
    have hne : (Q.relAtomIndices x).card ≠ (Q.relAtomIndices z).card := by omega
    simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte, decide_eq_true_eq]
    exact hlt

private theorem qhVarLe_card_ge {Q : CQ arity C Voc} {x y : Var} (h : qhVarLe Q x y = true) :
    (Q.relAtomIndices y).card ≤ (Q.relAtomIndices x).card := by
  classical
  unfold qhVarLe at h
  by_cases hc : (Q.relAtomIndices x).card = (Q.relAtomIndices y).card
  · omega
  · simp only [hc, ne_eq, not_false_eq_true, ↓reduceIte, decide_eq_true_eq] at h; omega

private theorem qhVarLe_free_of_card_eq {Q : CQ arity C Voc} {x y : Var}
    (h : qhVarLe Q x y = true) (hc : (Q.relAtomIndices x).card = (Q.relAtomIndices y).card)
    (hy : y ∈ Q.freeVars) : x ∈ Q.freeVars := by
  classical
  unfold qhVarLe at h
  simp only [hc, ne_eq, not_true_eq_false, ↓reduceIte] at h
  by_contra hx
  simp only [hx, hy, decide_false, decide_true, Bool.false_eq_true, not_false_eq_true,
    ↓reduceIte] at h

private theorem mem_bodyVars_iff {Q : CQ arity C Voc} {v : Var} :
    v ∈ Q.bodyVars ↔ ∃ a ∈ Q.atoms, v ∈ a.vars := by
  dsimp only [CQ.bodyVars_eq]
  induction Q.atoms with
  | nil => simp
  | cons a rest ih => simp [ih]

/-- Canonical v-tree data structure for an inequality-free q-hierarchical CQ `Q`.
Nodes are `Option (Fin vars.length)` with `none` = dummy root `⊤` and `some i` = variable
`vars[i]`. Every parent has strictly smaller index (`parent_lt`). -/
public structure QHVTree (Q : CQ arity C Voc) where
  /-- Ordered list of body variables of `Q` (decreasing by relational-atom set). -/
  vars : List Var
  vars_nodup : vars.Nodup
  mem_vars : ∀ x, x ∈ vars ↔ x ∈ Q.bodyVars
  ordered : ∀ (i j : Fin vars.length), i.val < j.val → qhVarLe Q vars[i] vars[j] = true
  /-- Parent pointer for each variable index (`none` denotes the dummy root `⊤`). -/
  parent : Fin vars.length → Option (Fin vars.length)
  parent_lt : ∀ i j, parent i = some j → j.val < i.val
  parent_sub : ∀ i j, parent i = some j →
    Q.relAtomIndices vars[i] ⊆ Q.relAtomIndices vars[j]
  parent_max : ∀ (i k : Fin vars.length), k.val < i.val →
    Q.relAtomIndices vars[i] ⊆ Q.relAtomIndices vars[k] →
    ∃ j, parent i = some j ∧ k.val ≤ j.val

/-- Construct the canonical `QHVTree Q` for any `Q : CQ arity C Voc`. -/
public noncomputable def QHVTree.build (Q : CQ arity C Voc) : QHVTree Q := by
  classical
  let raw := Q.bodyVars.toList
  let vars := raw.mergeSort (qhVarLe Q)
  have hperm : vars.Perm raw := List.mergeSort_perm raw (qhVarLe Q)
  have hnd : vars.Nodup := hperm.nodup_iff.mpr Q.bodyVars.nodup_toList
  have hmem : ∀ x, x ∈ vars ↔ x ∈ Q.bodyVars := fun x => by
    rw [hperm.mem_iff, Finset.mem_toList]
  have hpw : vars.Pairwise (fun a b => qhVarLe Q a b = true) :=
    List.pairwise_mergeSort (le := qhVarLe Q)
      (fun a b c h1 h2 => qhVarLe_trans Q a b c h1 h2)
      (fun a b => Bool.or_eq_true_iff.mpr (qhVarLe_total Q a b)) raw
  have hord : ∀ (i j : Fin vars.length), i.val < j.val → qhVarLe Q vars[i] vars[j] = true :=
    fun i j hij => List.pairwise_iff_getElem.mp hpw i.val j.val i.isLt j.isLt hij
  let cands : Fin vars.length → Finset (Fin vars.length) := fun i =>
    Finset.univ.filter fun k : Fin vars.length =>
      k.val < i.val ∧ Q.relAtomIndices vars[i] ⊆ Q.relAtomIndices vars[k]
  let parent : Fin vars.length → Option (Fin vars.length) := fun i =>
    if h : (cands i).Nonempty then some ((cands i).max' h) else none
  refine
    { vars := vars
      vars_nodup := hnd
      mem_vars := hmem
      ordered := hord
      parent := parent
      parent_lt := fun i j hj => by
        dsimp only [parent] at hj
        split_ifs at hj with hne
        · cases hj
          exact (Finset.mem_filter.mp ((cands i).max'_mem hne)).2.1
      parent_sub := fun i j hj => by
        dsimp only [parent] at hj
        split_ifs at hj with hne
        · cases hj
          exact (Finset.mem_filter.mp ((cands i).max'_mem hne)).2.2
      parent_max := fun i k hki hsub => by
        have hk : k ∈ cands i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hki, hsub⟩
        have hne : (cands i).Nonempty := ⟨k, hk⟩
        refine ⟨(cands i).max' hne, ?_, ?_⟩
        · simp only [parent, hne, ↓reduceDIte]
        · exact (cands i).le_max' k hk }

namespace QHVTree

variable {Q : CQ arity C Voc} (T : QHVTree Q)

/-- Ancestor path from root `none` down to `some i` (strictly increasing in `Fin T.vars.length`). -/
@[expose] public def ancIdx (i : Fin T.vars.length) : List (Fin T.vars.length) :=
  match hp : T.parent i with
  | none => [i]
  | some j =>
    have _hlt : j.val < i.val := T.parent_lt i j hp
    ancIdx j ++ [i]
termination_by i.val

/-- Ancestor path for any node `u : Option (Fin T.vars.length)` (`anc none = []`). -/
@[expose] public def anc : Option (Fin T.vars.length) → List (Fin T.vars.length)
  | none => []
  | some i => T.ancIdx i

public theorem ancIdx_eq (i : Fin T.vars.length) :
    T.ancIdx i = T.anc (T.parent i) ++ [i] := by
  rw [ancIdx]
  split
  · rename_i hp; (conv_rhs => rw [hp]); rfl
  · rename_i j hp; (conv_rhs => rw [hp]); rfl

public theorem mem_ancIdx_le {i k : Fin T.vars.length} (hk : k ∈ T.ancIdx i) : k.val ≤ i.val := by
  rw [T.ancIdx_eq] at hk
  rcases List.mem_append.mp hk with h1 | h2
  · cases hp : T.parent i with
    | none => rw [hp] at h1; exact absurd h1 (List.not_mem_nil)
    | some j =>
      rw [hp] at h1
      have hlt := T.parent_lt i j hp
      have := mem_ancIdx_le h1
      omega
  · rw [List.mem_singleton.mp h2]
termination_by i.val

public theorem ancIdx_nodup (i : Fin T.vars.length) : (T.ancIdx i).Nodup := by
  rw [T.ancIdx_eq]
  cases hp : T.parent i with
  | none => exact List.nodup_singleton i
  | some j =>
    have hlt := T.parent_lt i j hp
    have hnd := ancIdx_nodup j
    have hnot : i ∉ T.ancIdx j := fun hi => by
      have := T.mem_ancIdx_le hi; omega
    exact List.nodup_append.mpr ⟨hnd, List.nodup_singleton i, fun a ha b hb => by
      rw [List.mem_singleton.mp hb]; rintro rfl; exact hnot ha⟩
termination_by i.val

public theorem anc_nodup (u : Option (Fin T.vars.length)) : (T.anc u).Nodup := by
  cases u with
  | none => exact List.nodup_nil
  | some i => exact T.ancIdx_nodup i

public theorem mem_ancIdx_self (i : Fin T.vars.length) : i ∈ T.ancIdx i := by
  rw [T.ancIdx_eq]; exact List.mem_append_right _ (List.mem_singleton_self i)

public theorem mem_ancIdx_sub {i k : Fin T.vars.length} (hk : k ∈ T.ancIdx i) :
    Q.relAtomIndices T.vars[i] ⊆ Q.relAtomIndices T.vars[k] := by
  rw [T.ancIdx_eq] at hk
  rcases List.mem_append.mp hk with h1 | h2
  · cases hp : T.parent i with
    | none => rw [hp] at h1; exact absurd h1 List.not_mem_nil
    | some j =>
      rw [hp] at h1
      have _ := T.parent_lt i j hp
      exact (T.parent_sub i j hp).trans (mem_ancIdx_sub h1)
  · rw [List.mem_singleton.mp h2]
termination_by i.val

/-- Key structural lemma: if `k ≤ i` and `Q.relAtomIndices T.vars[i] ⊆ Q.relAtomIndices T.vars[k]`
and `Q.relAtomIndices T.vars[i]` is nonempty (with `Q.IsQHierarchical`), then `k ∈ T.ancIdx i`. -/
public theorem mem_ancIdx_of_sub (hqh : Q.IsQHierarchical)
    {i k : Fin T.vars.length} (hki : k.val ≤ i.val)
    (hne : (Q.relAtomIndices T.vars[i]).Nonempty)
    (hsub : Q.relAtomIndices T.vars[i] ⊆ Q.relAtomIndices T.vars[k]) :
    k ∈ T.ancIdx i := by
  by_cases heq : k = i
  · rw [heq]; exact T.mem_ancIdx_self i
  · have hlt : k.val < i.val := lt_of_le_of_ne hki (fun h => heq (Fin.ext h))
    rcases T.parent_max i k hlt hsub with ⟨j, hp, hkj⟩
    have hjlt : j.val < i.val := T.parent_lt i j hp
    have hj_ne : (Q.relAtomIndices T.vars[j]).Nonempty :=
      hne.mono (T.parent_sub i j hp)
    have hkj_sub : Q.relAtomIndices T.vars[j] ⊆ Q.relAtomIndices T.vars[k] := by
      by_cases hkeq : k = j
      · rw [hkeq]
      · have hkl : k.val < j.val := lt_of_le_of_ne hkj (fun h => hkeq (Fin.ext h))
        have hcard : (Q.relAtomIndices T.vars[j]).card ≤ (Q.relAtomIndices T.vars[k]).card :=
          qhVarLe_card_ge (T.ordered k j hkl)
        rcases hne with ⟨a, ha⟩
        have hndisj : ¬ Disjoint (Q.relAtomIndices T.vars[j]) (Q.relAtomIndices T.vars[k]) :=
          fun hd => Finset.disjoint_left.mp hd (T.parent_sub i j hp ha) (hsub ha)
        rcases hqh.1 T.vars[j] T.vars[k] with hjk | hkj' | hdisj
        · exact hjk
        · exact (Finset.eq_of_subset_of_card_le hkj' hcard).symm.subset
        · exact absurd hdisj hndisj
    rw [T.ancIdx_eq, hp]
    exact List.mem_append_left _ (mem_ancIdx_of_sub hqh hkj hj_ne hkj_sub)
termination_by i.val

/-- Deepest variable node owning atom `a_idx` (or `none` if `Q.atoms[a_idx].vars = ∅`). -/
@[expose] public noncomputable def owner (a_idx : Fin Q.atoms.length) :
    Option (Fin T.vars.length) :=
  let S : Finset (Fin T.vars.length) :=
    Finset.univ.filter fun i => T.vars[i] ∈ (Q.atoms[a_idx]).vars
  if h : S.Nonempty then some (S.max' h) else none

/-- **Exact Ancestor-Path Property**: for every atom `a_idx` of an inequality-free q-hierarchical
CQ `Q`, `(Q.atoms[a_idx]).vars` equals the exact set of variables along `T.anc (T.owner a_idx)`. -/
public theorem atom_vars_eq_anc (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical)
    (a_idx : Fin Q.atoms.length) :
    (Q.atoms[a_idx]).vars = ((T.anc (T.owner a_idx)).map fun j => T.vars[j]).toFinset := by
  classical
  have hrel : (Q.atoms[a_idx]).isRel = true := hno _ (List.getElem_mem _)
  let S : Finset (Fin T.vars.length) :=
    Finset.univ.filter fun i => T.vars[i] ∈ (Q.atoms[a_idx]).vars
  by_cases hne : S.Nonempty
  · have hown : T.owner a_idx = some (S.max' hne) := by simp only [owner, S, hne, ↓reduceDIte]
    let i := S.max' hne
    have hi_mem : T.vars[i] ∈ (Q.atoms[a_idx]).vars := (Finset.mem_filter.mp (S.max'_mem hne)).2
    have ha_in_i : a_idx ∈ Q.relAtomIndices T.vars[i] :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrel, hi_mem⟩
    rw [hown]; dsimp only [anc]
    ext v
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · intro hv
      have hbv : v ∈ Q.bodyVars := mem_bodyVars_iff.mpr ⟨_, List.getElem_mem a_idx.isLt, hv⟩
      rcases List.getElem_of_mem ((T.mem_vars v).mpr hbv) with ⟨k_nat, hk_lt, hvk⟩
      let k : Fin T.vars.length := ⟨k_nat, hk_lt⟩
      have hk_in_S : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [k, hvk] using hv⟩
      have hki : k.val ≤ i.val := S.le_max' k hk_in_S
      have hsub : Q.relAtomIndices T.vars[i] ⊆ Q.relAtomIndices T.vars[k] := by
        by_cases hkeq : k = i
        · exact (congrArg
            (fun x : Fin T.vars.length => Q.relAtomIndices T.vars[x]) hkeq).symm.subset
        · have hkl : k.val < i.val := lt_of_le_of_ne hki (fun h => hkeq (Fin.ext h))
          have hcard : (Q.relAtomIndices T.vars[i]).card ≤ (Q.relAtomIndices T.vars[k]).card :=
            qhVarLe_card_ge (T.ordered k i hkl)
          have ha_in_k : a_idx ∈ Q.relAtomIndices T.vars[k] :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrel, by simpa [k, hvk] using hv⟩
          have hndisj : ¬ Disjoint (Q.relAtomIndices T.vars[i]) (Q.relAtomIndices T.vars[k]) :=
            fun hd => Finset.disjoint_left.mp hd ha_in_i ha_in_k
          rcases hqh.1 T.vars[i] T.vars[k] with hik | hki' | hdisj
          · exact hik
          · exact (Finset.eq_of_subset_of_card_le hki' hcard).symm.subset
          · exact absurd hdisj hndisj
      exact ⟨k, T.mem_ancIdx_of_sub hqh hki ⟨a_idx, ha_in_i⟩ hsub, hvk⟩
    · rintro ⟨j, hj, rfl⟩
      have ha_in_j := T.mem_ancIdx_sub hj ha_in_i
      exact (Finset.mem_filter.mp ha_in_j).2.2
  · have hown : T.owner a_idx = none := by simp only [owner, S, hne, ↓reduceDIte]
    rw [hown]; dsimp only [anc]
    ext v; simp only [List.map_nil, List.toFinset_nil, Finset.notMem_empty, iff_false]
    intro hv
    have hbv : v ∈ Q.bodyVars := mem_bodyVars_iff.mpr ⟨_, List.getElem_mem a_idx.isLt, hv⟩
    rcases List.getElem_of_mem ((T.mem_vars v).mpr hbv) with ⟨k_nat, hk_lt, hvk⟩
    exact hne ⟨⟨k_nat, hk_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hvk] using hv⟩⟩

/-- **Free-Prefix Property**: free variables are upward-closed in `T`. -/
public theorem free_upward_closed (hqh : Q.IsQHierarchical)
    {i j : Fin T.vars.length} (hp : T.parent i = some j) (hi : T.vars[i] ∈ Q.freeVars) :
    T.vars[j] ∈ Q.freeVars := by
  have hsub := T.parent_sub i j hp
  by_cases heq : Q.relAtomIndices T.vars[i] = Q.relAtomIndices T.vars[j]
  · have hcard : (Q.relAtomIndices T.vars[j]).card = (Q.relAtomIndices T.vars[i]).card :=
      congrArg Finset.card heq.symm
    exact qhVarLe_free_of_card_eq (T.ordered j i (T.parent_lt i j hp)) hcard hi
  · exact hqh.2 T.vars[i] T.vars[j] hi (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, heq⟩)

/-- Whether node `u` is free (`none` is always treated as free root). -/
@[expose] public noncomputable def isFreeNode (u : Option (Fin T.vars.length)) : Bool :=
  match u with
  | none => true
  | some i => decide (T.vars[i] ∈ Q.freeVars)

/-- List of atoms owned by node `u`. -/
@[expose] public noncomputable def atomsAt (u : Option (Fin T.vars.length)) :
    List (Fin Q.atoms.length) :=
  (List.finRange Q.atoms.length).filter fun a_idx => decide (T.owner a_idx = u)

/-- List of child variable indices of node `u`. -/
@[expose] public noncomputable def children (u : Option (Fin T.vars.length)) :
    List (Fin T.vars.length) :=
  (List.finRange T.vars.length).filter fun c => decide (T.parent c = u)

/-- List of bound child variable indices of node `u`. -/
@[expose] public noncomputable def boundChildren (u : Option (Fin T.vars.length)) :
    List (Fin T.vars.length) :=
  (T.children u).filter fun c => !T.isFreeNode (some c)

/-- List of free child variable indices of node `u`. -/
@[expose] public noncomputable def freeChildren (u : Option (Fin T.vars.length)) :
    List (Fin T.vars.length) :=
  (T.children u).filter fun c => T.isFreeNode (some c)

public theorem child_gt {u : Option (Fin T.vars.length)} {i c : Fin T.vars.length}
    (hu : u = some i) (hc : c ∈ T.children u) : i.val < c.val := by
  have hp : T.parent c = some i := by
    rw [children, List.mem_filter] at hc
    simpa [hu] using of_decide_eq_true hc.2
  exact T.parent_lt c i hp

public theorem freeChildren_of_bound (hqh : Q.IsQHierarchical) {i : Fin T.vars.length}
    (hb : T.isFreeNode (some i) = false) : T.freeChildren (some i) = [] := by
  classical
  rw [List.eq_nil_iff_forall_not_mem]
  intro c hc
  rw [freeChildren, List.mem_filter, children, List.mem_filter] at hc
  have hp : T.parent c = some i := of_decide_eq_true hc.1.2
  have hcf : T.vars[c] ∈ Q.freeVars := by simpa [isFreeNode] using hc.2
  have hif : T.vars[i] ∈ Q.freeVars := T.free_upward_closed hqh hp hcf
  simp only [isFreeNode, decide_eq_false_iff_not] at hb
  exact hb hif

/-- Every variable node `some i` has at least one atom attached in its subtree (and `none` has at
least one atom in the whole tree because `Q.atoms ≠ []`). -/
public theorem exists_atom_in_subtree_idx (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical)
    (i : Fin T.vars.length) :
    ∃ a_idx : Fin Q.atoms.length, i ∈ T.anc (T.owner a_idx) := by
  have hbv : T.vars[i] ∈ Q.bodyVars := (T.mem_vars T.vars[i]).mp (List.getElem_mem _)
  rcases mem_bodyVars_iff.mp hbv with ⟨a, ha, hia⟩
  rcases List.getElem_of_mem ha with ⟨idx, hidx, rfl⟩
  let a_idx : Fin Q.atoms.length := ⟨idx, hidx⟩
  refine ⟨a_idx, ?_⟩
  change T.vars[i] ∈ (Q.atoms[a_idx]).vars at hia
  rw [T.atom_vars_eq_anc hno hqh a_idx, List.mem_toFinset, List.mem_map] at hia
  rcases hia with ⟨j, hj, hjeq⟩
  have hji : j = i := Fin.ext ((List.Nodup.getElem_inj_iff T.vars_nodup).mp hjeq)
  rwa [← hji]

/-- Every node `u` either owns at least one atom or has at least one child. -/
public theorem nonempty_atomsAt_or_children (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical)
    (u : Option (Fin T.vars.length)) :
    T.atomsAt u ≠ [] ∨ T.children u ≠ [] := by
  cases u with
  | none =>
    have hpos : 0 < Q.atoms.length := List.length_pos_of_ne_nil Q.atoms_nonempty
    let a0 : Fin Q.atoms.length := ⟨0, hpos⟩
    cases ho : T.owner a0 with
    | none =>
      left
      exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨List.mem_finRange a0, by simp [ho]⟩)
    | some j =>
      right
      have hroot : ∀ n (k : Fin T.vars.length), k.val = n →
          ∃ r : Fin T.vars.length, T.parent r = none := by
        intro n
        refine Nat.strongRecOn n (fun n ih k hk => ?_)
        cases hp : T.parent k with
        | none => exact ⟨k, hp⟩
        | some p => exact ih p.val (hk ▸ T.parent_lt k p hp) p rfl
      rcases hroot j.val j rfl with ⟨r, hr⟩
      exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨List.mem_finRange r, by simp [hr]⟩)
  | some i =>
    rcases T.exists_atom_in_subtree_idx hno hqh i with ⟨a_idx, ha⟩
    cases ho : T.owner a_idx with
    | none => rw [ho] at ha; exact absurd ha List.not_mem_nil
    | some k =>
      rw [ho] at ha
      by_cases hki : k = i
      · subst hki
        left
        exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨List.mem_finRange a_idx, by simp [ho]⟩)
      · right
        have hstep : ∀ n (m : Fin T.vars.length), m.val = n → i ∈ T.ancIdx m → m ≠ i →
            ∃ c : Fin T.vars.length, T.parent c = some i := by
          intro n
          refine Nat.strongRecOn n (fun n ih m hmn hm hne => ?_)
          rw [T.ancIdx_eq] at hm
          rcases List.mem_append.mp hm with h1 | h2
          · cases hp : T.parent m with
            | none => rw [hp] at h1; exact absurd h1 List.not_mem_nil
            | some p =>
              by_cases hpi : p = i
              · subst hpi; exact ⟨m, hp⟩
              · rw [hp] at h1
                exact ih p.val (hmn ▸ T.parent_lt m p hp) p rfl h1 hpi
          · exact absurd (List.mem_singleton.mp h2).symm hne
        rcases hstep k.val k rfl ha hki with ⟨c, hc⟩
        exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨List.mem_finRange c, by simp [hc]⟩)

/-- Helper: build a parent prefix `Fin (T.anc (T.parent i)).length → ℕ+` from
`κ : Fin (T.anc (some i)).length → ℕ+`. -/
@[expose] public def parentTuple (i : Fin T.vars.length)
    (κ : Fin (T.anc (some i)).length → ℕ+) : Fin (T.anc (T.parent i)).length → ℕ+ :=
  fun r => κ ⟨r.val, by
    change r.val < (T.ancIdx i).length
    rw [T.ancIdx_eq, List.length_append, List.length_singleton]
    omega⟩

/-- Extend a parent tuple `pκ : Fin (T.anc (T.parent i)).length → ℕ+` by `x : ℕ+` for `some i`. -/
@[expose] public def snocTuple (i : Fin T.vars.length)
    (pκ : Fin (T.anc (T.parent i)).length → ℕ+) (x : ℕ+) :
    Fin (T.anc (some i)).length → ℕ+ :=
  fun r =>
    if h : r.val < (T.anc (T.parent i)).length then pκ ⟨r.val, h⟩ else x

/-- Last coordinate (the value of variable `T.vars[i]`) of `κ` at `some i`. -/
@[expose] public def selfVal (i : Fin T.vars.length)
    (κ : Fin (T.anc (some i)).length → ℕ+) : ℕ+ :=
  κ ⟨(T.anc (T.parent i)).length, by
    change (T.anc (T.parent i)).length < (T.ancIdx i).length
    rw [T.ancIdx_eq, List.length_append, List.length_singleton]; omega⟩

public theorem parentTuple_snocTuple (i : Fin T.vars.length)
    (pκ : Fin (T.anc (T.parent i)).length → ℕ+) (x : ℕ+) :
    T.parentTuple i (T.snocTuple i pκ x) = pκ := by
  funext r; simp [parentTuple, snocTuple, r.isLt]

public theorem selfVal_snocTuple (i : Fin T.vars.length)
    (pκ : Fin (T.anc (T.parent i)).length → ℕ+) (x : ℕ+) :
    T.selfVal i (T.snocTuple i pκ x) = x := by
  simp [selfVal, snocTuple]

public theorem snocTuple_parentTuple_selfVal (i : Fin T.vars.length)
    (κ : Fin (T.anc (some i)).length → ℕ+) :
    T.snocTuple i (T.parentTuple i κ) (T.selfVal i κ) = κ := by
  funext r
  have hlen : (T.anc (some i)).length = (T.anc (T.parent i)).length + 1 := by
    change (T.ancIdx i).length = _; rw [T.ancIdx_eq, List.length_append, List.length_singleton]
  dsimp only [snocTuple, parentTuple, selfVal]
  split_ifs with h
  · rfl
  · congr 1
    have hr := r.isLt
    exact Fin.ext (by change (T.anc (T.parent i)).length = r.val; omega)

/-- Extend a parent tuple `pκ : Fin (T.anc u).length → ℕ+` to a child `c` with `T.parent c = u`. -/
@[expose] public def childTuple {u : Option (Fin T.vars.length)} (c : Fin T.vars.length)
    (hp : T.parent c = u) (pκ : Fin (T.anc u).length → ℕ+) (x : ℕ+) :
    Fin (T.anc (some c)).length → ℕ+ :=
  T.snocTuple c (fun r => pκ (Fin.cast (by rw [hp]) r)) x

/-- Project a full valuation `ν : Var → ℕ+` to `Fin (T.anc u).length → ℕ+`. -/
@[expose] public def projVal (u : Option (Fin T.vars.length)) (ν : Var → ℕ+) :
    Fin (T.anc u).length → ℕ+ :=
  fun r => ν T.vars[(T.anc u)[r]]

public theorem projVal_childTuple {u : Option (Fin T.vars.length)} (c : Fin T.vars.length)
    (hp : T.parent c = u) (ν : Var → ℕ+) (x : ℕ+) :
    T.projVal (some c) (Function.update ν T.vars[c] x) =
      T.childTuple c hp (T.projVal u ν) x := by
  funext r
  have hanc : T.anc (some c) = T.anc u ++ [c] := by
    change T.ancIdx c = _; rw [T.ancIdx_eq, hp]
  dsimp only [projVal, childTuple, snocTuple]
  split_ifs with hr
  · have hru : r.val < (T.anc u).length := by rwa [← hp]
    have hget : (T.anc (some c))[r.val]'r.isLt = (T.anc u)[r.val]'hru := by
      have aux : ∀ l : List (Fin T.vars.length), l = T.anc u ++ [c] →
          ∀ h1 : r.val < l.length, l[r.val]'h1 = (T.anc u)[r.val]'hru := by
        rintro _ rfl _; exact List.getElem_append_left hru
      exact aux _ hanc r.isLt
    have hne : T.vars[(T.anc (some c))[r]] ≠ T.vars[c] := by
      intro heq
      have hidx : (T.anc (some c))[r] = c :=
        Fin.ext ((List.Nodup.getElem_inj_iff T.vars_nodup).mp heq)
      have hmem : c ∈ T.anc u := by
        have : (T.anc u)[r.val]'hru = c := hget.symm.trans hidx
        rw [← this]; exact List.getElem_mem hru
      cases u with
      | none => exact List.not_mem_nil hmem
      | some p =>
        have h1 := T.mem_ancIdx_le hmem
        have h2 := T.parent_lt c p hp
        omega
    rw [Function.update_of_ne hne]
    congr 2
  · have hlen : (T.anc (some c)).length = (T.anc u).length + 1 := by
      rw [hanc, List.length_append, List.length_singleton]
    have hr_eq : r.val = (T.anc u).length := by
      have := r.isLt; rw [hp] at hr; omega
    have hget : (T.anc (some c))[r.val]'r.isLt = c := by
      have aux : ∀ l : List (Fin T.vars.length), l = T.anc u ++ [c] →
          ∀ h1 : r.val < l.length, l[r.val]'h1 = c := by
        rintro _ rfl _
        rw [List.getElem_append_right (by omega)]
        simp [hr_eq]
      exact aux _ hanc r.isLt
    have hvar : T.vars[(T.anc (some c))[r.val]'r.isLt] = T.vars[c] :=
      congrArg (fun k : Fin T.vars.length => T.vars[k]) hget
    change Function.update ν T.vars[c] x T.vars[(T.anc (some c))[r.val]'r.isLt] = x
    rw [hvar, Function.update_self]

/-! ## 2. Atom-Indexed State Semantics & Single-Atom Incremental Updates -/

/-- Atom-indexed semiring state for `T : QHVTree Q`: assigns to every body atom `a_idx` a
finitely-supported `K`-table indexed by `Fin (T.anc (T.owner a_idx)).length → ℕ+`. -/
public abbrev VTreeState (T : QHVTree Q) (K : Type*) [Zero K] :=
  ∀ a_idx : Fin Q.atoms.length, (Fin (T.anc (T.owner a_idx)).length → ℕ+) →₀ K

/-- For an atom `a_idx` of an inequality-free q-hierarchical `Q`, map each coordinate `j` of
`Q.atoms[a_idx]` to its unique position in `T.anc (T.owner a_idx)`. -/
@[expose] public noncomputable def atomArgPos (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical)
    (a_idx : Fin Q.atoms.length) {r : R} {args : Fin (arity r) → Var}
    (ha : Q.atoms[a_idx] = .rel r args) (j : Fin (arity r)) :
    Fin (T.anc (T.owner a_idx)).length := by
  classical
  have hv : args j ∈ (Q.atoms[a_idx]).vars := by
    rw [ha]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  rw [T.atom_vars_eq_anc hno hqh a_idx, List.mem_toFinset, List.mem_map] at hv
  let p := Classical.choose hv
  have hp : p ∈ T.anc (T.owner a_idx) ∧ T.vars[p] = args j := Classical.choose_spec hv
  have hex := List.getElem_of_mem hp.1
  exact ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩

public theorem atomArgPos_spec (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical)
    (a_idx : Fin Q.atoms.length) {r : R} {args : Fin (arity r) → Var}
    (ha : Q.atoms[a_idx] = .rel r args) (j : Fin (arity r)) :
    T.vars[(T.anc (T.owner a_idx))[T.atomArgPos hno hqh a_idx ha j]] = args j := by
  classical
  have hv : args j ∈ (Q.atoms[a_idx]).vars := by
    rw [ha]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  rw [T.atom_vars_eq_anc hno hqh a_idx, List.mem_toFinset, List.mem_map] at hv
  let p := Classical.choose hv
  have hp : p ∈ T.anc (T.owner a_idx) ∧ T.vars[p] = args j := Classical.choose_spec hv
  have hex := List.getElem_of_mem hp.1
  have hget : (T.anc (T.owner a_idx))[Classical.choose hex]'(Classical.choose_spec hex).1 = p :=
    (Classical.choose_spec hex).2
  change T.vars[(T.anc (T.owner a_idx))[Classical.choose hex]'(Classical.choose_spec hex).1] = _
  exact (congrArg (fun k : Fin T.vars.length => T.vars[k]) hget).trans hp.2

/-- Construct `VTreeState.ofDb db` from a `Database K Voc`: each atom `a_idx = .rel r args` maps
`κ` to `db.relVal r hr (fun j => κ (atomArgPos j))`. -/
@[expose] public noncomputable def stateOfDb {K : Type*} [CommSemiring K]
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical) (db : Database K Voc) : T.VTreeState K :=
  fun a_idx =>
    match ha : Q.atoms[a_idx] with
    | .le _ _ => 0
    | .rel r args =>
      let hr : r ∈ Voc.rels := by
        have h := Q.atoms_overVoc _ (List.getElem_mem a_idx.isLt)
        change CQAtom.OverVoc Voc Q.atoms[a_idx] at h
        rw [ha] at h; exact h
      let pos := T.atomArgPos hno hqh a_idx ha
      Finsupp.onFinset
        ((db.relVal r hr).support.image fun t : Fin (arity r) → ℕ+ =>
          fun idx : Fin (T.anc (T.owner a_idx)).length =>
            if h : ∃ j : Fin (arity r), pos j = idx then t (Classical.choose h) else 1)
        (fun κ => db.relVal r hr (fun j => κ (pos j)))
        (fun κ hne => by
          refine Finset.mem_image.mpr ⟨fun j => κ (pos j),
            Finsupp.mem_support_iff.mpr hne, funext fun idx => ?_⟩
          have hex : ∃ j : Fin (arity r), pos j = idx := by
            have hv : T.vars[(T.anc (T.owner a_idx))[idx]] ∈ (Q.atoms[a_idx]).vars := by
              rw [T.atom_vars_eq_anc hno hqh a_idx, List.mem_toFinset, List.mem_map]
              exact ⟨(T.anc (T.owner a_idx))[idx], List.getElem_mem idx.isLt, rfl⟩
            rw [ha] at hv
            rcases Finset.mem_image.mp hv with ⟨j, _, hj⟩
            refine ⟨j, Fin.ext ?_⟩
            have h1 := T.atomArgPos_spec hno hqh a_idx ha j
            have hvar : T.vars[(T.anc (T.owner a_idx))[pos j]] =
                T.vars[(T.anc (T.owner a_idx))[idx]] := h1.trans hj
            have hnod := (List.Nodup.getElem_inj_iff T.vars_nodup).mp hvar
            exact (List.Nodup.getElem_inj_iff (T.anc_nodup _)).mp (Fin.ext hnod)
          simp only [hex, ↓reduceDIte]
          rw [Classical.choose_spec hex])

public theorem stateOfDb_apply {K : Type*} [CommSemiring K]
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical) (db : Database K Voc)
    (a_idx : Fin Q.atoms.length) (ν : Var → ℕ+) :
    T.stateOfDb hno hqh db a_idx (T.projVal (T.owner a_idx) ν) =
      (Q.atoms[a_idx]).eval db ν := by
  dsimp only [stateOfDb]
  split
  · rename_i x c ha
    have h := hno _ (List.getElem_mem a_idx.isLt)
    change Q.atoms[a_idx].isRel = true at h
    rw [ha] at h; simp [CQAtom.isRel_eq] at h
  · rename_i r args ha
    have hr : r ∈ Voc.rels := by
      have h := Q.atoms_overVoc _ (List.getElem_mem a_idx.isLt)
      change CQAtom.OverVoc Voc Q.atoms[a_idx] at h
      rw [ha] at h; exact h
    conv_rhs => rw [ha]
    simp only [Finsupp.onFinset_apply, CQAtom.eval_eq, hr, ↓reduceDIte]
    congr 1; funext j
    exact congrArg ν (T.atomArgPos_spec hno hqh a_idx ha j)

public theorem owner_of_mem_atomsAt {u : Option (Fin T.vars.length)} {a_idx : Fin Q.atoms.length}
    (ha : a_idx ∈ T.atomsAt u) : T.owner a_idx = u := by
  rw [atomsAt, List.mem_filter] at ha
  exact of_decide_eq_true ha.2

public theorem mem_atomsAt_iff {u : Option (Fin T.vars.length)} {a_idx : Fin Q.atoms.length} :
    a_idx ∈ T.atomsAt u ↔ T.owner a_idx = u := by
  simp [atomsAt]

public theorem parent_of_mem_children {u : Option (Fin T.vars.length)} {c : Fin T.vars.length}
    (hc : c ∈ T.children u) : T.parent c = u := by
  rw [children, List.mem_filter] at hc
  exact of_decide_eq_true hc.2

public theorem mem_children_iff {u : Option (Fin T.vars.length)} {c : Fin T.vars.length} :
    c ∈ T.children u ↔ T.parent c = u := by
  simp [children]

public theorem parent_of_mem_boundChildren {u : Option (Fin T.vars.length)} {c : Fin T.vars.length}
    (hc : c ∈ T.boundChildren u) : T.parent c = u :=
  T.parent_of_mem_children (List.mem_filter.mp hc).1

public theorem isBound_of_mem_boundChildren {u : Option (Fin T.vars.length)} {c : Fin T.vars.length}
    (hc : c ∈ T.boundChildren u) : T.isFreeNode (some c) = false := by
  have h := (List.mem_filter.mp hc).2
  simpa using h

public theorem mem_boundChildren_iff {u : Option (Fin T.vars.length)} {c : Fin T.vars.length} :
    c ∈ T.boundChildren u ↔ T.parent c = u ∧ T.isFreeNode (some c) = false := by
  simp [boundChildren, mem_children_iff]

public theorem parent_of_mem_freeChildren {u : Option (Fin T.vars.length)} {c : Fin T.vars.length}
    (hc : c ∈ T.freeChildren u) : T.parent c = u :=
  T.parent_of_mem_children (List.mem_filter.mp hc).1

public theorem isFree_of_mem_freeChildren {u : Option (Fin T.vars.length)} {c : Fin T.vars.length}
    (hc : c ∈ T.freeChildren u) : T.isFreeNode (some c) = true :=
  (List.mem_filter.mp hc).2

public theorem mem_freeChildren_iff {u : Option (Fin T.vars.length)} {c : Fin T.vars.length} :
    c ∈ T.freeChildren u ↔ T.parent c = u ∧ T.isFreeNode (some c) = true := by
  simp [freeChildren, mem_children_iff]

/-- Ancestor relation on `Option (Fin T.vars.length)`: `u` is an ancestor of `v` (reflexively). -/
@[expose] public def isAnc (u v : Option (Fin T.vars.length)) : Prop :=
  match u with
  | none => True
  | some i => i ∈ T.anc v

public theorem isAnc_refl (u : Option (Fin T.vars.length)) : T.isAnc u u := by
  cases u with
  | none => trivial
  | some i => exact T.mem_ancIdx_self i

public theorem isAnc_prefix {u v : Option (Fin T.vars.length)} (h : T.isAnc u v) :
    T.anc u <+: T.anc v := by
  cases u with
  | none => exact List.nil_prefix
  | some i =>
    cases v with
    | none => exact absurd h List.not_mem_nil
    | some j =>
      have aux : ∀ n (k : Fin T.vars.length), k.val = n →
          i ∈ T.ancIdx k → T.ancIdx i <+: T.ancIdx k := by
        intro n
        refine Nat.strongRecOn n (fun n ih k hkn hk => ?_)
        rw [T.ancIdx_eq k] at hk ⊢
        rcases List.mem_append.mp hk with h1 | h2
        · cases hp : T.parent k with
          | none => rw [hp] at h1; exact absurd h1 List.not_mem_nil
          | some p =>
            rw [hp] at h1
            exact (ih p.val (hkn ▸ T.parent_lt k p hp) p rfl h1).trans (List.prefix_append _ _)
        · have hik : i = k := List.mem_singleton.mp h2
          subst hik; rw [← T.ancIdx_eq i]
      exact aux j.val j rfl h

public theorem isAnc_parent_of_ne {u : Option (Fin T.vars.length)} {c : Fin T.vars.length}
    (h : T.isAnc u (some c)) (hne : u ≠ some c) : T.isAnc u (T.parent c) := by
  cases u with
  | none => trivial
  | some i =>
    change i ∈ T.ancIdx c at h
    rw [T.ancIdx_eq c] at h
    rcases List.mem_append.mp h with h1 | h2
    · exact h1
    · exact absurd (congrArg some (List.mem_singleton.mp h2)) hne

public theorem isAnc_of_isAnc_parent {u : Option (Fin T.vars.length)} {c : Fin T.vars.length}
    (h : T.isAnc u (T.parent c)) : T.isAnc u (some c) := by
  cases u with
  | none => trivial
  | some i =>
    change i ∈ T.ancIdx c
    rw [T.ancIdx_eq c]
    exact List.mem_append_left _ h

public theorem isAnc_antisymm {u v : Option (Fin T.vars.length)}
    (h1 : T.isAnc u v) (h2 : T.isAnc v u) : u = v := by
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some j => exact absurd h2 List.not_mem_nil
  | some i =>
    cases v with
    | none => exact absurd h1 List.not_mem_nil
    | some j =>
      have le1 := T.mem_ancIdx_le h1
      have le2 := T.mem_ancIdx_le h2
      exact congrArg some (Fin.ext (le_antisymm le1 le2))

public theorem isAnc_trans {u v w : Option (Fin T.vars.length)}
    (h1 : T.isAnc u v) (h2 : T.isAnc v w) : T.isAnc u w := by
  cases u with
  | none => trivial
  | some i => exact (T.isAnc_prefix h2).subset h1

/-- Restrict a tuple `κ` at `v` to any ancestor `u` of `v`. -/
@[expose] public def restrictTuple {u v : Option (Fin T.vars.length)} (h : T.isAnc u v)
    (κ : Fin (T.anc v).length → ℕ+) : Fin (T.anc u).length → ℕ+ :=
  fun r => κ ⟨r.val, lt_of_lt_of_le r.isLt (T.isAnc_prefix h).length_le⟩

public theorem restrictTuple_refl (u : Option (Fin T.vars.length))
    (κ : Fin (T.anc u).length → ℕ+) :
    T.restrictTuple (T.isAnc_refl u) κ = κ := by
  funext r; rfl

public theorem restrictTuple_trans {u v w : Option (Fin T.vars.length)}
    (h1 : T.isAnc u v) (h2 : T.isAnc v w) (κ : Fin (T.anc w).length → ℕ+) :
    T.restrictTuple h1 (T.restrictTuple h2 κ) = T.restrictTuple (T.isAnc_trans h1 h2) κ := by
  funext r; rfl

public theorem restrictTuple_parent (i : Fin T.vars.length)
    (κ : Fin (T.anc (some i)).length → ℕ+) :
    T.restrictTuple (T.isAnc_of_isAnc_parent (T.isAnc_refl (T.parent i))) κ =
      T.parentTuple i κ := by
  funext r; rfl

public theorem restrictTuple_projVal {u v : Option (Fin T.vars.length)} (h : T.isAnc u v)
    (ν : Var → ℕ+) :
    T.restrictTuple h (T.projVal v ν) = T.projVal u ν := by
  funext r
  dsimp only [restrictTuple, projVal]
  have hp := T.isAnc_prefix h
  exact congrArg (fun k : Fin T.vars.length => ν T.vars[k]) (List.IsPrefix.getElem hp r.isLt).symm

public theorem parentTuple_childTuple {u : Option (Fin T.vars.length)} (c : Fin T.vars.length)
    (hp : T.parent c = u) (pκ : Fin (T.anc u).length → ℕ+) (x : ℕ+) :
    T.parentTuple c (T.childTuple c hp pκ x) = fun r => pκ (Fin.cast (by rw [hp]) r) := by
  exact T.parentTuple_snocTuple c _ x

public theorem selfVal_childTuple {u : Option (Fin T.vars.length)} (c : Fin T.vars.length)
    (hp : T.parent c = u) (pκ : Fin (T.anc u).length → ℕ+) (x : ℕ+) :
    T.selfVal c (T.childTuple c hp pκ x) = x :=
  T.selfVal_snocTuple c _ x

public theorem childTuple_cast {u : Option (Fin T.vars.length)} (c : Fin T.vars.length)
    (hp : T.parent c = u) (κ : Fin (T.anc (some c)).length → ℕ+) :
    T.childTuple c hp (fun r => T.parentTuple c κ (Fin.cast (by rw [hp]) r))
      (T.selfVal c κ) = κ := by
  have hcast : (fun r => T.parentTuple c κ (Fin.cast (by rw [hp]) (Fin.cast (by rw [hp]) r))) =
      T.parentTuple c κ := by
    funext r; rfl
  dsimp only [childTuple]
  rw [hcast]
  exact T.snocTuple_parentTuple_selfVal c κ


public theorem anc_none : T.anc none = [] := rfl
public theorem anc_some (i : Fin T.vars.length) : T.anc (some i) = T.ancIdx i := rfl
public theorem isFreeNode_none : T.isFreeNode none = true := rfl
public theorem isFreeNode_some (i : Fin T.vars.length) :
    T.isFreeNode (some i) = decide (T.vars[i] ∈ Q.freeVars) := rfl
public theorem isAnc_none (v : Option (Fin T.vars.length)) : T.isAnc none v = True := rfl
public theorem isAnc_some (i : Fin T.vars.length) (v : Option (Fin T.vars.length)) :
    T.isAnc (some i) v = (i ∈ T.anc v) := rfl
public theorem snocTuple_apply (i : Fin T.vars.length)
    (pκ : Fin (T.anc (T.parent i)).length → ℕ+) (x : ℕ+)
    (r : Fin (T.anc (some i)).length) :
    T.snocTuple i pκ x r =
      if h : r.val < (T.anc (T.parent i)).length then pκ ⟨r.val, h⟩ else x := rfl
public theorem childTuple_eq {u : Option (Fin T.vars.length)} (c : Fin T.vars.length)
    (hp : T.parent c = u) (pκ : Fin (T.anc u).length → ℕ+) (x : ℕ+) :
    T.childTuple c hp pκ x = T.snocTuple c (fun r => pκ (Fin.cast (by rw [hp]) r)) x := rfl
public theorem projVal_apply (u : Option (Fin T.vars.length)) (ν : Var → ℕ+)
    (r : Fin (T.anc u).length) : T.projVal u ν r = ν T.vars[(T.anc u)[r]] := rfl
public theorem restrictTuple_apply {u v : Option (Fin T.vars.length)} (h : T.isAnc u v)
    (κ : Fin (T.anc v).length → ℕ+) (r : Fin (T.anc u).length) :
    T.restrictTuple h κ r = κ ⟨r.val, lt_of_lt_of_le r.isLt (T.isAnc_prefix h).length_le⟩ := rfl
public theorem stateOfDb_rel_apply {K : Type*} [CommSemiring K]
    (hno : Q.HasNoIneq) (hqh : Q.IsQHierarchical) (db : Database K Voc)
    (a_idx : Fin Q.atoms.length) {r : R} {args : Fin (arity r) → Var}
    (ha : Q.atoms[a_idx] = .rel r args) (hr : r ∈ Voc.rels)
    (κ : Fin (T.anc (T.owner a_idx)).length → ℕ+) :
    T.stateOfDb hno hqh db a_idx κ =
      db.relVal r hr (fun j => κ (T.atomArgPos hno hqh a_idx ha j)) := by
  dsimp only [stateOfDb]; split
  · rename_i x c h; rw [ha] at h; cases h
  · rename_i r' args' h; rw [ha] at h; cases h; simp [Finsupp.onFinset_apply]

end QHVTree

end VTreeBuild

end

end Papers.arxiv_2310_04118

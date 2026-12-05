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

public import Papers.arxiv_2310_04118.BagTableEval
public import Papers.arxiv_2310_04118.FreeConnexSplit

import Mathlib.Tactic.Linarith

/-!
# Free-Connex CQ Evaluation — Phase 1 (Subtree Evaluation on `T'`)

This module implements Phase 1 of the Yannakakis `URAM` enumeration algorithm for inequality-free
free-connex CQs (`prop:upper-bound-notIneq-for-semi-integral`, Appendix B of `arXiv:2310.04118`):

- `RelInputsEnc`: shorthand for the sparse input-relation encoding of `Database.sparseEncoding L`.
- `atomsVars`, `descAtoms`, `subtreeFormula`: subtree formulas of the head-extended join tree `T'`
  rooted at `h = Fin.last Q.atoms.length`.
- `evalSubtree_exists`: bottom-up `URAM` evaluation of every subtree `u ≠ h` of `T'` in linear
  time `O(db.size + 1)` with bucket size `≤ db.size`.
- `evalRootChildren_exists`: evaluation and projection onto `Q.freeVars` of all children of `h`
  in `T'`, with pointwise product equal to `Q.bodyFormula.eval db`.
-/

namespace Papers.arxiv_2310_04118

public section

variable {K R C : Type*} [CommSemiring K] {arity : R → ℕ} [DecidableEq R] [DecidableEq C]

/-! ## 1. Input Relation Encoding Shorthand and Algebraic Helpers -/

/-- Shorthand for the sparse relation-bank encoding invariant of `Database.sparseEncoding L`. -/
@[expose] public def RelInputsEnc {Voc : Vocab arity C} (L : VocLayout Voc)
    (db : Database K Voc) (σ : URAMState K) : Prop :=
  ∀ ri : Fin L.rels.length,
    let r := L.rels[ri]
    let hr : r ∈ Voc.rels := (L.rels_mem r).mp (List.getElem_mem _)
    ∃ ts : List (Fin (arity r) → ℕ+),
      ts.Nodup ∧ (∀ d, d ∈ ts ↔ db.relVal r hr d ≠ 0) ∧
      σ.nMem 2 ri.val = ts.length ∧
      ∀ t : Fin ts.length,
        σ.kMem (10 + ri.val) t.val = db.relVal r hr ts[t] ∧
        ∀ j : Fin (arity r), σ.nMem (10 + ri.val) (t.val * arity r + j.val) = (ts[t] j).val

public theorem RelInputsEnc.frame {Voc : Vocab arity C} {L : VocLayout Voc}
    {db : Database K Voc} {σ σ' : URAMState K} (h : RelInputsEnc L db σ)
    (hmem : ∀ b < 10 + L.rels.length, σ'.nMem b = σ.nMem b ∧ σ'.kMem b = σ.kMem b) :
    RelInputsEnc L db σ' := by
  intro ri
  rcases h ri with ⟨ts, hnd, hm, hlen, hst⟩
  have h2 := (hmem 2 (by omega)).1
  have h10 := hmem (10 + ri.val) (by omega)
  refine ⟨ts, hnd, hm, by rw [h2, hlen], fun t => ⟨by rw [h10.2]; exact (hst t).1,
    fun j => by rw [h10.1]; exact (hst t).2 j⟩⟩

public theorem RelInputsEnc.of_sparseEncoding {Voc : Vocab arity C} {L : VocLayout Voc}
    {db : Database K Voc} {σ : URAMState K}
    (h : (Database.sparseEncoding L).Encodes db σ) : RelInputsEnc L db σ := h.2.2.2.2

public theorem RelInputsEnc.at_rel {Voc : Vocab arity C} {L : VocLayout Voc}
    {db : Database K Voc} {σ : URAMState K} (h : RelInputsEnc L db σ)
    {r : R} (hr : r ∈ Voc.rels) :
    ∃ ts : List (Fin (arity r) → ℕ+), ts.Nodup ∧
      (∀ d, d ∈ ts ↔ db.relVal r hr d ≠ 0) ∧
      σ.nMem 2 (L.rels.idxOf r) = ts.length ∧
      ∀ t : Fin ts.length,
        σ.kMem (10 + L.rels.idxOf r) t.val = db.relVal r hr ts[t] ∧
        ∀ j : Fin (arity r),
          σ.nMem (10 + L.rels.idxOf r) (t.val * arity r + j.val) = (ts[t] j).val := by
  let ri : Fin L.rels.length :=
    ⟨L.rels.idxOf r, List.idxOf_lt_length_of_mem ((L.rels_mem r).mpr hr)⟩
  have hget : L.rels[ri] = r := List.getElem_idxOf _
  have hspec := h ri
  dsimp only at hspec
  suffices ∀ (r' : R) (hr' : r' ∈ Voc.rels), r' = r →
      (∃ ts : List (Fin (arity r') → ℕ+), ts.Nodup ∧
        (∀ d, d ∈ ts ↔ db.relVal r' hr' d ≠ 0) ∧
        σ.nMem 2 (L.rels.idxOf r) = ts.length ∧
        ∀ t : Fin ts.length,
          σ.kMem (10 + L.rels.idxOf r) t.val = db.relVal r' hr' ts[t] ∧
          ∀ j : Fin (arity r'),
            σ.nMem (10 + L.rels.idxOf r) (t.val * arity r' + j.val) = (ts[t] j).val) →
      (∃ ts : List (Fin (arity r) → ℕ+), ts.Nodup ∧
        (∀ d, d ∈ ts ↔ db.relVal r hr d ≠ 0) ∧
        σ.nMem 2 (L.rels.idxOf r) = ts.length ∧
        ∀ t : Fin ts.length,
          σ.kMem (10 + L.rels.idxOf r) t.val = db.relVal r hr ts[t] ∧
          ∀ j : Fin (arity r),
            σ.nMem (10 + L.rels.idxOf r) (t.val * arity r + j.val) = (ts[t] j).val) from
    this L.rels[ri] _ hget hspec
  rintro _ _ rfl; exact id

/-- Helper: `foldl (· * f ·) 1` equals `(l.map f).prod`. -/
public theorem foldl_mul_eq_list_prod {α : Type*} (l : List α) (f : α → K) :
    l.foldl (fun acc a => acc * f a) 1 = (l.map f).prod := by
  have hgen : ∀ (a : K), l.foldl (fun acc x => acc * f x) a = a * (l.map f).prod := by
    induction l with
    | nil => intro a; simp
    | cons x xs ih =>
      intro a; simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, mul_assoc]
  simpa using hgen 1

/-- Over a semiring with `[NoZeroDivisors K]`, a `List.prod` is nonzero iff every element is
nonzero (provided the list is nonempty). -/
public theorem list_prod_ne_zero_iff [NoZeroDivisors K] (l : List K) (hne : l ≠ []) :
    l.prod ≠ 0 ↔ ∀ x ∈ l, x ≠ 0 := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    rw [List.prod_cons]
    cases rest with
    | nil => simp
    | cons b bs =>
      rw [mul_ne_zero_iff, ih (List.cons_ne_nil _ _)]
      simp only [List.mem_cons, forall_eq_or_imp]

/-- Every safe `FOFormula` satisfies `BoundedOn φ.freeVars db.maxVal (φ.eval db)`. -/
public theorem boundedOn_of_isSafe {Voc : Vocab arity C} (db : Database K Voc)
    {φ : FOFormula arity C} (hsafe : φ.IsSafe) :
    BoundedOn φ.freeVars db.maxVal (φ.eval db) := fun _ hne _ hx =>
  le_of_not_gt fun hgt => hne (FOFormula.eval_eq_zero_of_gt_maxVal db hsafe hx hgt)

/-- Every `FOFormula` satisfies `DependsOnlyOn φ.freeVars (φ.eval db)`. -/
public theorem dependsOnlyOn_eval {Voc : Vocab arity C} (db : Database K Voc)
    (φ : FOFormula arity C) : DependsOnlyOn φ.freeVars (φ.eval db) :=
  fun _ _ h => FOFormula.eval_congr db h

omit [DecidableEq R] [DecidableEq C] in
public theorem mem_atomsVars {as : List (CQAtom arity C)} {x : Var} :
    x ∈ atomsVars as ↔ ∃ a ∈ as, x ∈ a.vars := by
  induction as with
  | nil => simp [atomsVars_eq]
  | cons a rest ih =>
    simp only [atomsVars_eq, List.foldr_cons, Finset.mem_union, List.mem_cons, exists_eq_or_imp]
    exact or_congr_right ih

omit [DecidableEq R] [DecidableEq C] in
public theorem atomsVars_perm {as₁ as₂ : List (CQAtom arity C)} (hp : as₁.Perm as₂) :
    atomsVars as₁ = atomsVars as₂ := by
  ext x; simp only [mem_atomsVars]
  exact ⟨fun ⟨a, ha, hx⟩ => ⟨a, hp.subset ha, hx⟩, fun ⟨a, ha, hx⟩ => ⟨a, hp.symm.subset ha, hx⟩⟩

/-! ## 2. Phase 1: Bottom-Up Evaluation of Subtrees of `T'` -/

section Phase1

variable {Voc : Vocab arity C} (Q : CQ arity C Voc)

/-- Atoms in the subtree of `T'` (rooted at `h = Fin.last Q.atoms.length`) rooted at `u`. -/
@[expose] public noncomputable def descAtoms {T' : SimpleGraph (Fin (Q.atoms.length + 1))}
    (hT' : T'.IsTree) (u : Fin (Q.atoms.length + 1)) : List (CQAtom arity C) :=
  (treeDescendants hT' (Fin.last Q.atoms.length) u).toList.filterMap fun w =>
    if hw : w.val < Q.atoms.length then some Q.atoms[w.val] else none

public theorem descAtoms_nonempty {T' : SimpleGraph (Fin (Q.atoms.length + 1))}
    (hT' : T'.IsTree) {u : Fin (Q.atoms.length + 1)} (hu : u ≠ Fin.last Q.atoms.length) :
    descAtoms Q hT' u ≠ [] := by
  have hult : u.val < Q.atoms.length := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp u.isLt)
    (fun h => hu (Fin.ext h))
  intro hnil
  have hm : Q.atoms[u.val] ∈ descAtoms Q hT' u := by
    rw [descAtoms, List.mem_filterMap]
    exact ⟨u, Finset.mem_toList.mpr (mem_treeDescendants_self hT' _ u), by simp [hult]⟩
  rw [hnil] at hm; cases hm

public theorem headExtBags_eq_atom_vars {u : Fin (Q.atoms.length + 1)}
    (hu : u.val < Q.atoms.length) :
    Q.headExtBags u = Q.atoms[u.val].vars := by
  have hu_eq : u = Fin.castSucc ⟨u.val, hu⟩ := Fin.ext rfl
  calc Q.headExtBags u = Q.headExtBags (Fin.castSucc ⟨u.val, hu⟩) := congrArg Q.headExtBags hu_eq
    _ = Q.atoms[u.val].vars := by rw [CQ.headExtBags_eq, Fin.snoc_castSucc]; rfl

public theorem mem_descVars_iff {T' : SimpleGraph (Fin (Q.atoms.length + 1))}
    (hT' : T'.IsTree) {u : Fin (Q.atoms.length + 1)} (hu : u ≠ Fin.last Q.atoms.length) (x : Var) :
    x ∈ atomsVars (descAtoms Q hT' u) ↔
      ∃ w ∈ treeDescendants hT' (Fin.last Q.atoms.length) u, x ∈ Q.headExtBags w := by
  rw [mem_atomsVars]
  constructor
  · rintro ⟨a, ha, hxa⟩
    rw [descAtoms, List.mem_filterMap] at ha
    rcases ha with ⟨w, hw, hfa⟩
    by_cases hlt : w.val < Q.atoms.length
    · simp only [hlt, ↓reduceDIte, Option.some.injEq] at hfa; subst hfa
      exact ⟨w, Finset.mem_toList.mp hw, by rwa [headExtBags_eq_atom_vars Q hlt]⟩
    · simp only [hlt, ↓reduceDIte, reduceCtorEq] at hfa
  · rintro ⟨w, hw, hxw⟩
    have hw_ne : w ≠ Fin.last Q.atoms.length := by
      intro heq; subst heq
      have hroot : u ∈ (treePath hT' (Fin.last Q.atoms.length)
          (Fin.last Q.atoms.length)).1.support :=
        (mem_treeDescendants hT' _ u _).mp hw
      have hnil : (treePath hT' (Fin.last Q.atoms.length) (Fin.last Q.atoms.length)).1 = .nil :=
        congrArg Subtype.val (treePath_unique hT' ⟨.nil, SimpleGraph.Walk.IsPath.nil⟩).symm
      rw [hnil, SimpleGraph.Walk.support_nil, List.mem_singleton] at hroot
      exact hu hroot
    have hlt : w.val < Q.atoms.length :=
      Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp w.isLt) (fun h => hw_ne (Fin.ext h))
    refine ⟨Q.atoms[w.val], ?_, by rwa [← headExtBags_eq_atom_vars Q hlt]⟩
    rw [descAtoms, List.mem_filterMap]
    exact ⟨w, Finset.mem_toList.mpr hw, by simp [hlt]⟩

/-- Formula evaluated at node `u ≠ h` of `T'`: existentially projects all subtree variables outside
`Q.headExtBags u`. -/
@[expose] public noncomputable def subtreeFormula {T' : SimpleGraph (Fin (Q.atoms.length + 1))}
    (hT' : T'.IsTree) (u : Fin (Q.atoms.length + 1)) : FOFormula arity C :=
  FOFormula.exList (atomsVars (descAtoms Q hT' u) \ Q.headExtBags u).toList
    (CQ.atomsFormula (descAtoms Q hT' u))

public theorem subtreeFormula_isSafe {T' : SimpleGraph (Fin (Q.atoms.length + 1))}
    (hT' : T'.IsTree) (u : Fin (Q.atoms.length + 1)) :
    (subtreeFormula Q hT' u).IsSafe :=
  FOFormula.exList_isSafe (CQ.atomsFormula_isConj _).isSafe

public theorem subtreeFormula_freeVars {T' : SimpleGraph (Fin (Q.atoms.length + 1))}
    (hT' : T'.IsTree) {u : Fin (Q.atoms.length + 1)} (hu : u ≠ Fin.last Q.atoms.length) :
    (subtreeFormula Q hT' u).freeVars = Q.headExtBags u := by
  rw [subtreeFormula, FOFormula.exList_freeVars,
    CQ.atomsFormula_freeVars (descAtoms_nonempty Q hT' hu), Finset.toList_toFinset]
  have hsub : Q.headExtBags u ⊆ atomsVars (descAtoms Q hT' u) := fun x hx =>
    (mem_descVars_iff Q hT' hu x).mpr ⟨u, mem_treeDescendants_self hT' _ u, hx⟩
  ext x; simp only [Finset.mem_sdiff]; exact ⟨fun ⟨h1, h2⟩ => by
    by_contra hnot; exact h2 ⟨h1, hnot⟩, fun hx => ⟨hsub hx, fun h => h.2 hx⟩⟩

private theorem evalSubtree_step_alg {Voc : Vocab arity C} (Q : CQ arity C Voc)
    {T' : SimpleGraph (Fin (Q.atoms.length + 1))} (hT' : IsJoinTreeOn Q.headExtBags T')
    {u : Fin (Q.atoms.length + 1)} (hu : u ≠ Fin.last Q.atoms.length)
    (hult : u.val < Q.atoms.length) {a_u : CQAtom arity C} (hau : Q.atoms[u.val] = a_u)
    {v : Fin (Q.atoms.length + 1)} {rest : List (Fin (Q.atoms.length + 1))}
    (hv_not : v ∉ rest) (hv_ch : v ∈ treeChildren hT'.1 (Fin.last Q.atoms.length) u)
    (hrest_ch : ∀ w ∈ rest, w ∈ treeChildren hT'.1 (Fin.last Q.atoms.length) u)
    (hv_ne : v ≠ Fin.last Q.atoms.length) (db : Database K Voc) (ν : Var → ℕ+) :
    let accAtoms : List (Fin (Q.atoms.length + 1)) → List (CQAtom arity C) :=
      fun vs => a_u :: vs.flatMap (descAtoms Q hT'.1)
    let accForm : List (Fin (Q.atoms.length + 1)) → FOFormula arity C :=
      fun vs => FOFormula.exList (atomsVars (accAtoms vs) \ Q.headExtBags u).toList
        (CQ.atomsFormula (accAtoms vs))
    let S_uv := Q.headExtBags u ∩ Q.headExtBags v
    let ψ_v := FOFormula.exList (Q.headExtBags v \ S_uv).toList (subtreeFormula Q hT'.1 v)
    (accForm rest).eval db ν * ψ_v.eval db ν = (accForm (v :: rest)).eval db ν := by
  intro accAtoms accForm S_uv ψ_v
  let h := Fin.last Q.atoms.length
  have hbu_eq : Q.headExtBags u = a_u.vars := by rw [headExtBags_eq_atom_vars Q hult, hau]
  have hsep := joinTree_rooted_separation hT' h u
  have hψ_eq : ψ_v.eval db ν =
      (FOFormula.exList (atomsVars (descAtoms Q hT'.1 v) \ Q.headExtBags u).toList
        (CQ.atomsFormula (descAtoms Q hT'.1 v))).eval db ν := by
    dsimp only [ψ_v, subtreeFormula]
    rw [← FOFormula.eval_exList_append db]
    refine FOFormula.eval_exList_congr_toFinset db (CQ.atomsFormula_isConj _).isSafe ?_ ν
    ext x
    simp only [List.toFinset_append, Finset.mem_union, Finset.toList_toFinset,
      Finset.mem_sdiff, S_uv, Finset.mem_inter, not_and]
    constructor
    · rintro (⟨hxv, hnot⟩ | ⟨hxdesc, hxv⟩)
      · exact ⟨(mem_descVars_iff Q hT'.1 hv_ne x).mpr
          ⟨v, mem_treeDescendants_self hT'.1 h v, hxv⟩, fun hxu => hnot hxu hxv⟩
      · refine ⟨hxdesc, fun hxu => hxv ?_⟩
        rcases (mem_descVars_iff Q hT'.1 hv_ne x).mp hxdesc with ⟨w, hw, hxw⟩
        exact hsep.1 v hv_ch w hw x hxu hxw
    · rintro ⟨hxdesc, hxu⟩
      by_cases hxv : x ∈ Q.headExtBags v
      · exact Or.inl ⟨hxv, fun h1 => absurd h1 hxu⟩
      · exact Or.inr ⟨hxdesc, hxv⟩
  rw [hψ_eq]
  dsimp only [accForm]
  have hdisj₁ : Disjoint (atomsVars (accAtoms rest) \ Q.headExtBags u)
      (CQ.atomsFormula (descAtoms Q hT'.1 v)).freeVars := by
    rw [CQ.atomsFormula_freeVars (descAtoms_nonempty Q hT'.1 hv_ne), Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_sdiff.mp hx1 with ⟨hxacc, hxu⟩
    rcases (mem_descVars_iff Q hT'.1 hv_ne x).mp hx2 with ⟨w₂, hw₂, hxw₂⟩
    rw [mem_atomsVars] at hxacc
    rcases hxacc with ⟨a, ha, hxa⟩
    rcases List.mem_cons.mp ha with rfl | hfl
    · exact hxu (hbu_eq.symm ▸ hxa)
    · rcases List.mem_flatMap.mp hfl with ⟨v₁, hv₁, hav₁⟩
      have hv₁_ne : v₁ ≠ v := fun heq => hv_not (heq ▸ hv₁)
      have hv₁_ne_h : v₁ ≠ h := fun heq => by
        have h1 := hrest_ch v₁ hv₁; subst heq
        have hu_in := (mem_treeChildren.mp h1).2
        have hnil : (treePath hT'.1 h h).1 = .nil :=
          congrArg Subtype.val
            (treePath_unique hT'.1 ⟨.nil, SimpleGraph.Walk.IsPath.nil⟩).symm
        rw [hnil, SimpleGraph.Walk.support_nil, List.mem_singleton] at hu_in
        exact hu hu_in
      have hxv₁ : x ∈ atomsVars (descAtoms Q hT'.1 v₁) :=
        mem_atomsVars.mpr ⟨a, hav₁, hxa⟩
      rcases (mem_descVars_iff Q hT'.1 hv₁_ne_h x).mp hxv₁ with ⟨w₁, hw₁, hxw₁⟩
      exact hxu (hsep.2 v₁ (hrest_ch v₁ hv₁) v hv_ch hv₁_ne w₁ hw₁ w₂ hw₂ x hxw₁ hxw₂)
  have hdisj₂ : Disjoint (atomsVars (descAtoms Q hT'.1 v) \ Q.headExtBags u)
      (CQ.atomsFormula (accAtoms rest)).freeVars := by
    rw [CQ.atomsFormula_freeVars (List.cons_ne_nil _ _), Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_sdiff.mp hx1 with ⟨hxv, hxu⟩
    rcases (mem_descVars_iff Q hT'.1 hv_ne x).mp hxv with ⟨w₂, hw₂, hxw₂⟩
    change x ∈ atomsVars (accAtoms rest) at hx2
    rw [mem_atomsVars] at hx2
    rcases hx2 with ⟨a, ha, hxa⟩
    rcases List.mem_cons.mp ha with rfl | hfl
    · exact hxu (hbu_eq.symm ▸ hxa)
    · rcases List.mem_flatMap.mp hfl with ⟨v₁, hv₁, hav₁⟩
      have hv₁_ne : v₁ ≠ v := fun heq => hv_not (heq ▸ hv₁)
      have hv₁_ne_h : v₁ ≠ h := fun heq => by
        have h1 := hrest_ch v₁ hv₁; subst heq
        have hu_in := (mem_treeChildren.mp h1).2
        have hnil : (treePath hT'.1 h h).1 = .nil :=
          congrArg Subtype.val
            (treePath_unique hT'.1 ⟨.nil, SimpleGraph.Walk.IsPath.nil⟩).symm
        rw [hnil, SimpleGraph.Walk.support_nil, List.mem_singleton] at hu_in
        exact hu hu_in
      have hxv₁ : x ∈ atomsVars (descAtoms Q hT'.1 v₁) :=
        mem_atomsVars.mpr ⟨a, hav₁, hxa⟩
      rcases (mem_descVars_iff Q hT'.1 hv₁_ne_h x).mp hxv₁ with ⟨w₁, hw₁, hxw₁⟩
      exact hxu (hsep.2 v₁ (hrest_ch v₁ hv₁) v hv_ch hv₁_ne w₁ hw₁ w₂ hw₂ x hxw₁ hxw₂)
  rw [← FOFormula.eval_exList_and_disjoint db (CQ.atomsFormula_isConj _).isSafe
    (CQ.atomsFormula_isConj _).isSafe
    (fun y hy => Finset.disjoint_left.mp hdisj₁ (Finset.mem_toList.mp hy))
    (fun y hy => Finset.disjoint_left.mp hdisj₂ (Finset.mem_toList.mp hy))]
  have hperm : (accAtoms rest ++ descAtoms Q hT'.1 v).Perm (accAtoms (v :: rest)) := by
    dsimp only [accAtoms]
    rw [List.cons_append, List.flatMap_cons]
    exact List.Perm.cons a_u List.perm_append_comm
  have hand_eq : ∀ μ, (FOFormula.and (CQ.atomsFormula (accAtoms rest))
        (CQ.atomsFormula (descAtoms Q hT'.1 v))).eval db μ =
      (CQ.atomsFormula (accAtoms (v :: rest))).eval db μ := fun μ => by
    rw [FOFormula.eval_and,
      CQ.eval_atomsFormula_eq_prod db (List.cons_ne_nil _ _) μ,
      CQ.eval_atomsFormula_eq_prod db (descAtoms_nonempty Q _ hv_ne) μ,
      CQ.eval_atomsFormula_eq_prod db (List.cons_ne_nil _ _) μ,
      ← List.prod_append, ← List.map_append]
    exact (hperm.map _).prod_eq
  have hex_congr : ∀ (ys : List Var) (μ : Var → ℕ+),
      (FOFormula.exList ys (.and (CQ.atomsFormula (accAtoms rest))
        (CQ.atomsFormula (descAtoms Q hT'.1 v)))).eval db μ =
      (FOFormula.exList ys (CQ.atomsFormula (accAtoms (v :: rest)))).eval db μ := by
    intro ys
    induction ys with
    | nil => exact hand_eq
    | cons y yr ihy =>
      intro μ
      have hfv_eq : (FOFormula.exList yr (.and (CQ.atomsFormula (accAtoms rest))
          (CQ.atomsFormula (descAtoms Q hT'.1 v)))).freeVars =
          (FOFormula.exList yr (CQ.atomsFormula (accAtoms (v :: rest)))).freeVars := by
        rw [FOFormula.exList_freeVars, FOFormula.exList_freeVars, FOFormula.freeVars_and,
          CQ.atomsFormula_freeVars (List.cons_ne_nil _ _),
          CQ.atomsFormula_freeVars (descAtoms_nonempty Q _ hv_ne),
          CQ.atomsFormula_freeVars (List.cons_ne_nil _ _)]
        congr 1
        change atomsVars (accAtoms rest) ∪ atomsVars (descAtoms Q hT'.1 v) =
          atomsVars (accAtoms (v :: rest))
        rw [← atomsVars_append]
        exact atomsVars_perm hperm
      have hs1 : (FOFormula.exList yr (.and (CQ.atomsFormula (accAtoms rest))
          (CQ.atomsFormula (descAtoms Q hT'.1 v)))).IsSafe :=
        FOFormula.exList_isSafe (φ := .and _ _) ⟨(CQ.atomsFormula_isConj _).isSafe,
          (CQ.atomsFormula_isConj _).isSafe⟩
      have hs2 :
          (FOFormula.exList yr (CQ.atomsFormula (accAtoms (v :: rest)))).IsSafe :=
        FOFormula.exList_isSafe (CQ.atomsFormula_isConj _).isSafe
      by_cases hy :
          y ∈ (FOFormula.exList yr (CQ.atomsFormula (accAtoms (v :: rest)))).freeVars
      · rw [FOFormula.exList_cons, FOFormula.exList_cons,
          FOFormula.eval_ex_eq_sum db hs1 (hfv_eq ▸ hy),
          FOFormula.eval_ex_eq_sum db hs2 hy]
        exact Finset.sum_congr rfl fun d _ => ihy _
      · have hy1 : y ∉ (FOFormula.exList yr (.and (CQ.atomsFormula (accAtoms rest))
            (CQ.atomsFormula (descAtoms Q hT'.1 v)))).freeVars := hfv_eq ▸ hy
        simp only [FOFormula.exList_cons,
          FOFormula.eval_ex, hy1, hy,
          ↓reduceIte]
        exact ihy μ
  rw [hex_congr]
  refine FOFormula.eval_exList_congr_toFinset db (CQ.atomsFormula_isConj _).isSafe ?_ ν
  ext x
  simp only [List.toFinset_append, Finset.mem_union, Finset.toList_toFinset,
    Finset.mem_sdiff]
  have hvars_eq : atomsVars (accAtoms (v :: rest)) =
      atomsVars (accAtoms rest) ∪ atomsVars (descAtoms Q hT'.1 v) := by
    rw [← atomsVars_append]; exact (atomsVars_perm hperm).symm
  rw [hvars_eq, Finset.mem_union]
  tauto

/-- Phase 1 (node-level): for every `u ≠ h` in `T'`, there exists a static `URAM` program
computing `BagTable outB (Q.headExtBags u) ((subtreeFormula Q hT'.1 u).eval db)` in linear time
`O(db.size + 1)` with bucket size `≤ db.size`. -/
public theorem evalSubtree_exists (ops : URAMOps K) (L : VocLayout Voc)
    (hnoIneq : Q.HasNoIneq) {T' : SimpleGraph (Fin (Q.atoms.length + 1))}
    (hT' : IsJoinTreeOn Q.headExtBags T') :
    ∀ (u : Fin (Q.atoms.length + 1)), u ≠ Fin.last Q.atoms.length →
      ∀ (baseB : ℕ), 10 + L.rels.length ≤ baseB →
      ∃ (prog : URAMStmt) (outB nextB C : ℕ),
        prog.Valid ops ∧
        baseB ≤ outB ∧ outB + dlWidth (varList (Q.headExtBags u)).length ≤ nextB ∧
        ∀ (db : Database K Voc) (σ : URAMState K),
          RelInputsEnc L db σ →
          (∀ b ≥ baseB, ∀ a, σ.nMem b a = 0 ∧ σ.kMem b a = 0) →
          ∃ σ' t, URAMExec ops prog σ σ' t ∧
            t ≤ C * (db.size + 1) ∧
            BagTable outB (Q.headExtBags u) ((subtreeFormula Q hT'.1 u).eval db) σ' ∧
            (∀ hrep : DLRep outB 0 (varList (Q.headExtBags u)).length
                (fun _ v =>
                  (subtreeFormula Q hT'.1 u).eval db (extendFrom (Q.headExtBags u) v)) σ',
              (hrep.buckets Fin.elim0).length ≤ db.size) ∧
            (∀ b < baseB, σ'.nMem b = σ.nMem b ∧ σ'.kMem b = σ.kMem b) ∧
            (∀ b ≥ nextB, ∀ a, σ'.nMem b a = 0 ∧ σ'.kMem b a = 0) := by
  classical
  let h := Fin.last Q.atoms.length
  intro u
  induction hsz : (treeDescendants hT'.1 h u).card using Nat.strong_induction_on
    generalizing u with
  | _ n ih =>
    intro hu baseB hbase
    have hult : u.val < Q.atoms.length :=
      Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp u.isLt) (fun heq => hu (Fin.ext heq))
    have hbu_eq : Q.headExtBags u = Q.atoms[u.val].vars := headExtBags_eq_atom_vars Q hult
    have hau_mem : Q.atoms[u.val] ∈ Q.atoms := List.getElem_mem hult
    have hau_isRel : Q.atoms[u.val].isRel = true := hnoIneq _ hau_mem
    have hau_over : Q.atoms[u.val].OverVoc Voc := Q.atoms_overVoc _ hau_mem
    cases hau : Q.atoms[u.val] with
    | le x c => rw [hau] at hau_isRel; cases hau_isRel
    | rel r args =>
      rw [hau] at hau_over hbu_eq
      have hr : r ∈ Voc.rels := hau_over
      let a_u : CQAtom arity C := .rel r args
      let scanProg := bagScanAtomProg L r args baseB
      let nextB₀ := baseB + dlWidth (varList (Q.headExtBags u)).length
      let C₀ := 6 * arity r + 8 * (varList a_u.vars).length + 52
      let accAtoms : List (Fin (Q.atoms.length + 1)) → List (CQAtom arity C) := fun vs =>
        a_u :: vs.flatMap (descAtoms Q hT'.1)
      let accForm : List (Fin (Q.atoms.length + 1)) → FOFormula arity C := fun vs =>
        FOFormula.exList (atomsVars (accAtoms vs) \ Q.headExtBags u).toList
          (CQ.atomsFormula (accAtoms vs))
      have hfold : ∀ (vs : List (Fin (Q.atoms.length + 1))),
          vs.Nodup → (∀ v ∈ vs, v ∈ treeChildren hT'.1 h u) →
          ∃ (prog : URAMStmt) (outB nextB C : ℕ),
            prog.Valid ops ∧
            baseB ≤ outB ∧ outB + dlWidth (varList (Q.headExtBags u)).length ≤ nextB ∧
            ∀ (db : Database K Voc) (σ : URAMState K),
              RelInputsEnc L db σ →
              (∀ b ≥ baseB, ∀ a, σ.nMem b a = 0 ∧ σ.kMem b a = 0) →
              ∃ σ' t, URAMExec ops prog σ σ' t ∧
                t ≤ C * (db.size + 1) ∧
                BagTable outB (Q.headExtBags u) ((accForm vs).eval db) σ' ∧
                (∀ hrep : DLRep outB 0 (varList (Q.headExtBags u)).length
                    (fun _ v => (accForm vs).eval db (extendFrom (Q.headExtBags u) v)) σ',
                  (hrep.buckets Fin.elim0).length ≤ db.size) ∧
                (∀ b < baseB, σ'.nMem b = σ.nMem b ∧ σ'.kMem b = σ.kMem b) ∧
                (∀ b ≥ nextB, ∀ a, σ'.nMem b a = 0 ∧ σ'.kMem b a = 0) := by
        intro vs
        induction vs with
        | nil =>
          intro _ _
          have hacc_nil : accForm [] = a_u.toFormula := by
            have hvars_nil : atomsVars (accAtoms []) = Q.headExtBags u := by
              simp [accAtoms, atomsVars_eq, hbu_eq, a_u]
            dsimp only [accForm]
            rw [hvars_nil, Finset.sdiff_self, Finset.toList_empty]
            rfl
          refine ⟨scanProg, baseB, nextB₀, C₀, bagScanAtomProg_valid ops L r args baseB,
            le_rfl, le_rfl, fun db σ hrel hzero => ?_⟩
          have hzero_u : ∀ b, baseB ≤ b → b < baseB + dlWidth (varList a_u.vars).length →
              ∀ a, σ.nMem b a = 0 ∧ σ.kMem b a = 0 := fun b hb1 _ a => hzero b hb1 a
          rcases bagScanAtomProg_exec ops L r hr args hbase db (hrel.at_rel hr) hzero_u with
            ⟨σ', t, hex, ht, hbt, hcard, hfr⟩
          have hbt' : BagTable baseB (Q.headExtBags u) ((accForm []).eval db) σ' := by
            rw [hacc_nil, hbu_eq]; exact hbt
          refine ⟨σ', t, hex, ?_, hbt', ?_, fun b hb => hfr b (Or.inl hb), fun b hb a => ?_⟩
          · have h1 : (6 * arity r + 8 * (varList a_u.vars).length + 46) * db.size + 6 ≤
                C₀ * (db.size + 1) := by
              dsimp only [C₀]; nlinarith
            exact le_trans ht h1
          · intro hrep
            revert hrep
            rw [hbu_eq, hacc_nil]
            exact hcard
          · have h2 := hfr b (Or.inr (by dsimp only [nextB₀] at hb; rwa [← hbu_eq]))
            rw [h2.1, h2.2]; exact hzero b (by dsimp only [nextB₀] at hb; omega) a
        | cons v rest ih_vs =>
          intro hnd hsub_ch
          rcases List.nodup_cons.mp hnd with ⟨hv_not, hnd'⟩
          have hv_ch : v ∈ treeChildren hT'.1 h u := hsub_ch v List.mem_cons_self
          have hrest_ch : ∀ w ∈ rest, w ∈ treeChildren hT'.1 h u :=
            fun w hw => hsub_ch w (List.mem_cons_of_mem _ hw)
          rcases ih_vs hnd' hrest_ch with
            ⟨prog₁, curB, nextB₁, C₁, hval₁, hbase_cur, hcur_next₁, hspec₁⟩
          have hv_ne : v ≠ h := by
            intro heq; subst heq
            have hu_in : u ∈ (treePath hT'.1 h h).1.support := (mem_treeChildren.mp hv_ch).2
            have hnil : (treePath hT'.1 h h).1 = .nil :=
              congrArg Subtype.val (treePath_unique hT'.1 ⟨.nil, SimpleGraph.Walk.IsPath.nil⟩).symm
            rw [hnil, SimpleGraph.Walk.support_nil, List.mem_singleton] at hu_in
            exact hu hu_in
          have hv_lt : (treeDescendants hT'.1 h v).card < n :=
            hsz ▸ treeDescendants_card_lt hT'.1 h u v hv_ch
          have hbase₁ : 10 + L.rels.length ≤ nextB₁ := by
            have : 0 < dlWidth (varList (Q.headExtBags u)).length := by
              simp only [dlWidth_eq]; omega
            omega
          rcases ih _ hv_lt v rfl hv_ne nextB₁ hbase₁ with
            ⟨prog₂, childB, nextB₂, C₂, hval₂, hnext₁_child, hchild_next₂, hspec₂⟩
          let S_uv : Finset Var := Q.headExtBags u ∩ Q.headExtBags v
          let projB := nextB₂
          let nextB₃ := projB + dlWidth (varList S_uv).length
          let joinB := nextB₃
          let nextB₄ := joinB + dlWidth (varList (Q.headExtBags u)).length
          let prog₃ := bagProjectAddProg childB projB
            (Finset.inter_subset_right : S_uv ⊆ Q.headExtBags v)
          let prog₄ := bagGuardedJoinProg curB projB joinB
            (Finset.inter_subset_left : S_uv ⊆ Q.headExtBags u)
          let C_proj := (varList (Q.headExtBags v)).length + 15 * (varList S_uv).length + 46 + 3
          let C_join := 9 * (varList (Q.headExtBags u)).length + 7 * (varList S_uv).length + 48 + 3
          refine ⟨URAMStmt.seqList [prog₁, prog₂, prog₃, prog₄], joinB, nextB₄,
            C₁ + C₂ + C_proj + C_join,
            URAMStmt.seqList_valid ops (fun s hs => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
              rcases hs with rfl | rfl | rfl | rfl
              · exact hval₁
              · exact hval₂
              · exact bagProjectAddProg_valid ops _ _ _
              · exact bagGuardedJoinProg_valid ops _ _ _ _),
            by omega, le_rfl, fun db σ hrel hzero => ?_⟩
          rcases hspec₁ db σ hrel hzero with ⟨σ₁, t₁, hex₁, ht₁, hbt₁, hcard₁, hfr₁_lo, hfr₁_hi⟩
          have hrel₁ : RelInputsEnc L db σ₁ := hrel.frame fun b hb => hfr₁_lo b (by omega)
          rcases hspec₂ db σ₁ hrel₁ hfr₁_hi with ⟨σ₂, t₂, hex₂, ht₂, hbt₂, hcard₂, hfr₂_lo, hfr₂_hi⟩
          have hbt₁_₂ : BagTable curB (Q.headExtBags u) ((accForm rest).eval db) σ₂ :=
            hbt₁.frame fun b _ hb2 => hfr₂_lo b (by omega)
          have hdisj_proj : childB + dlWidth (varList (Q.headExtBags v)).length ≤ projB ∨
              projB + dlWidth (varList S_uv).length ≤ childB := Or.inl hchild_next₂
          have hfv_v : (subtreeFormula Q hT'.1 v).freeVars = Q.headExtBags v :=
            subtreeFormula_freeVars Q hT'.1 hv_ne
          have hbnd_v :
              BoundedOn (Q.headExtBags v) db.maxVal ((subtreeFormula Q hT'.1 v).eval db) :=
            hfv_v ▸ boundedOn_of_isSafe db (subtreeFormula_isSafe Q hT'.1 v)
          rcases bagProjectAddProg_exec ops (Finset.inter_subset_right : S_uv ⊆ Q.headExtBags v)
              hdisj_proj db (subtreeFormula_isSafe Q hT'.1 v) hfv_v hbnd_v
              hbt₂ hcard₂ (fun b hb1 _ a => hfr₂_hi b hb1 a) with
            ⟨σ₃, t₃, hex₃, ht₃, hbt₃, _, hfr₃⟩
          have hbt₁_₃ : BagTable curB (Q.headExtBags u) ((accForm rest).eval db) σ₃ :=
            hbt₁_₂.frame fun b _ hb2 => hfr₃ b (Or.inl (by omega))
          have hcard₁_₃ : ∀ hrep : DLRep curB 0 (varList (Q.headExtBags u)).length
              (fun _ w => (accForm rest).eval db (extendFrom (Q.headExtBags u) w)) σ₃,
              (hrep.buckets Fin.elim0).length ≤ db.size := fun hrep =>
            hcard₁ (hrep.frame fun b _ hb2 => by
              have h1 := hfr₃ b (Or.inl (by omega))
              have h2 := hfr₂_lo b (by omega)
              exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩)
          let ψ_v := FOFormula.exList (Q.headExtBags v \ S_uv).toList (subtreeFormula Q hT'.1 v)
          have hdep_ψ : DependsOnlyOn S_uv (ψ_v.eval db) := by
            have hfv : ψ_v.freeVars = S_uv := by
              rw [FOFormula.exList_freeVars, hfv_v, Finset.toList_toFinset]
              ext x; simp only [Finset.mem_sdiff]
              exact ⟨fun ⟨h1, h2⟩ => by by_contra hnot; exact h2 ⟨h1, hnot⟩,
                fun hx => ⟨Finset.inter_subset_right hx, fun h => h.2 hx⟩⟩
            rw [← hfv]; exact dependsOnlyOn_eval db ψ_v
          have hzero_join :
              ∀ b, joinB ≤ b → b < joinB + dlWidth (varList (Q.headExtBags u)).length →
              ∀ a, σ₃.nMem b a = 0 ∧ σ₃.kMem b a = 0 := fun b hb1 _ a => by
            have h3 := hfr₃ b (Or.inr (by omega))
            rw [h3.1, h3.2]; exact hfr₂_hi b (by omega) a
          rcases bagGuardedJoinProg_exec ops (Finset.inter_subset_left : S_uv ⊆ Q.headExtBags u)
              (Or.inl (by omega)) (Or.inl le_rfl) hdep_ψ hbt₁_₃ hbt₃ hcard₁_₃ hzero_join with
            ⟨σ₄, t₄, hex₄, ht₄, hbt₄, hcard₄, hfr₄⟩
          have halg : ∀ ν, (accForm rest).eval db ν * ψ_v.eval db ν =
              (accForm (v :: rest)).eval db ν :=
            evalSubtree_step_alg Q hT' hu hult hau hv_not hv_ch hrest_ch hv_ne db
          have hfun_eq : (fun ν => (accForm rest).eval db ν * ψ_v.eval db ν) =
              (accForm (v :: rest)).eval db := funext halg
          have hbt₄' : BagTable joinB (Q.headExtBags u) ((accForm (v :: rest)).eval db) σ₄ := by
            rw [← hfun_eq]; exact hbt₄
          have hcard₄' : ∀ hrep : DLRep joinB 0 (varList (Q.headExtBags u)).length
              (fun _ w => (accForm (v :: rest)).eval db (extendFrom (Q.headExtBags u) w)) σ₄,
              (hrep.buckets Fin.elim0).length ≤ db.size := by
            intro hrep
            have hrep_eq :
                (fun (_ : Fin 0 → ℕ+) (w : Fin (varList (Q.headExtBags u)).length → ℕ+) =>
                  (accForm rest).eval db (extendFrom (Q.headExtBags u) w) *
                    ψ_v.eval db (extendFrom (Q.headExtBags u) w)) =
                (fun _ w => (accForm (v :: rest)).eval db (extendFrom (Q.headExtBags u) w)) :=
              funext fun _ => funext fun w => halg (extendFrom (Q.headExtBags u) w)
            revert hrep
            rw [← hrep_eq]
            exact hcard₄
          refine ⟨σ₄, t₁ + (t₂ + (t₃ + t₄)),
            .seq hex₁ (.seq hex₂ (.seq hex₃ hex₄)), ?_, hbt₄', hcard₄', fun b hb => ?_,
            fun b hb a => ?_⟩
          · have h3' : t₃ ≤ C_proj * (db.size + 1) := by dsimp only [C_proj]; nlinarith
            have h4' : t₄ ≤ C_join * (db.size + 1) := by dsimp only [C_join]; nlinarith
            nlinarith
          · have h4 := hfr₄ b (Or.inl (by omega))
            have h3 := hfr₃ b (Or.inl (by omega))
            have h2 := hfr₂_lo b (by omega)
            have h1 := hfr₁_lo b hb
            exact ⟨h4.1.trans (h3.1.trans (h2.1.trans h1.1)),
              h4.2.trans (h3.2.trans (h2.2.trans h1.2))⟩
          · have h4 := hfr₄ b (Or.inr hb)
            have h3 := hfr₃ b (Or.inr (by
              dsimp only [nextB₄, joinB, nextB₃, projB, S_uv] at hb ⊢; omega))
            rw [h4.1, h4.2, h3.1, h3.2]
            exact hfr₂_hi b (by
              dsimp only [nextB₄, joinB, nextB₃, projB, S_uv] at hb ⊢; omega) a
      rcases hfold (treeChildren hT'.1 h u).toList (Finset.nodup_toList _)
          (fun v hv => Finset.mem_toList.mp hv) with
        ⟨prog, outB, nextB, C, hval, hbo, hon, hspec⟩
      have hdesc_perm :
          (accAtoms (treeChildren hT'.1 h u).toList).Perm (descAtoms Q hT'.1 u) := by
        have hverts : (u :: (treeChildren hT'.1 h u).toList.flatMap
            (fun v => (treeDescendants hT'.1 h v).toList)).Perm
            (treeDescendants hT'.1 h u).toList := by
          refine (List.perm_ext_iff_of_nodup ?_ (Finset.nodup_toList _)).mpr fun x => ?_
          · rw [List.nodup_cons]
            refine ⟨fun hm => ?_, List.nodup_flatMap.mpr ⟨fun _ _ => Finset.nodup_toList _,
              (Finset.nodup_toList _).pairwise_of_forall_ne fun v₁ hv₁ v₂ hv₂ hne x hx₁ hx₂ =>
                Finset.disjoint_left.mp
                  ((treeDescendants_child_props hT'.1 h u).2 v₁ (Finset.mem_toList.mp hv₁)
                    v₂ (Finset.mem_toList.mp hv₂) hne)
                  (Finset.mem_toList.mp hx₁) (Finset.mem_toList.mp hx₂)⟩⟩
            rcases List.mem_flatMap.mp hm with ⟨v, hv, hxv⟩
            exact (treeDescendants_child_props hT'.1 h u).1 v (Finset.mem_toList.mp hv)
              (Finset.mem_toList.mp hxv)
          · simp only [List.mem_cons, List.mem_flatMap, Finset.mem_toList]
            exact (mem_treeDescendants_iff hT'.1 h u x).symm
        have hfm := hverts.filterMap fun w : Fin (Q.atoms.length + 1) =>
          if hw : w.val < Q.atoms.length then some Q.atoms[w.val] else none
        simp only [List.filterMap_cons, hult, ↓reduceDIte, hau, List.filterMap_flatMap] at hfm
        exact hfm
      have hform_eq : ∀ (db : Database K Voc) (ν : Var → ℕ+),
          (accForm (treeChildren hT'.1 h u).toList).eval db ν =
          (subtreeFormula Q hT'.1 u).eval db ν := by
        intro db ν
        have hvars_eq : atomsVars (accAtoms (treeChildren hT'.1 h u).toList) =
            atomsVars (descAtoms Q hT'.1 u) := atomsVars_perm hdesc_perm
        dsimp only [accForm, subtreeFormula]
        rw [hvars_eq]
        have hcongr : ∀ (ys : List Var) (μ : Var → ℕ+),
            (FOFormula.exList ys
              (CQ.atomsFormula (accAtoms (treeChildren hT'.1 h u).toList))).eval db μ =
            (FOFormula.exList ys (CQ.atomsFormula (descAtoms Q hT'.1 u))).eval db μ := by
          intro ys
          induction ys with
          | nil => intro μ; exact CQ.eval_atomsFormula_perm db (List.cons_ne_nil _ _) hdesc_perm μ
          | cons y yr ihy =>
            intro μ
            have hfv_eq : (FOFormula.exList yr (CQ.atomsFormula
                (accAtoms (treeChildren hT'.1 h u).toList))).freeVars =
                (FOFormula.exList yr (CQ.atomsFormula (descAtoms Q hT'.1 u))).freeVars := by
              rw [FOFormula.exList_freeVars, FOFormula.exList_freeVars,
                CQ.atomsFormula_freeVars (List.cons_ne_nil _ _),
                CQ.atomsFormula_freeVars (descAtoms_nonempty Q hT'.1 hu)]
              exact congrArg (· \ yr.toFinset) hvars_eq
            have hs1 : (FOFormula.exList yr
                (CQ.atomsFormula (accAtoms (treeChildren hT'.1 h u).toList))).IsSafe :=
              FOFormula.exList_isSafe (CQ.atomsFormula_isConj _).isSafe
            have hs2 : (FOFormula.exList yr (CQ.atomsFormula (descAtoms Q hT'.1 u))).IsSafe :=
              FOFormula.exList_isSafe (CQ.atomsFormula_isConj _).isSafe
            by_cases hy :
                y ∈ (FOFormula.exList yr (CQ.atomsFormula (descAtoms Q hT'.1 u))).freeVars
            · rw [FOFormula.exList_cons, FOFormula.exList_cons,
                FOFormula.eval_ex_eq_sum db hs1 (hfv_eq ▸ hy),
                FOFormula.eval_ex_eq_sum db hs2 hy]
              exact Finset.sum_congr rfl fun d _ => ihy _
            · have hy1 : y ∉ (FOFormula.exList yr (CQ.atomsFormula
                  (accAtoms (treeChildren hT'.1 h u).toList))).freeVars := hfv_eq ▸ hy
              simp only [FOFormula.exList_cons,
                FOFormula.eval_ex, hy1,
                hy, ↓reduceIte]
              exact ihy μ
        exact hcongr _ ν
      refine ⟨prog, outB, nextB, C, hval, hbo, hon, fun db σ hrel hzero => ?_⟩
      rcases hspec db σ hrel hzero with ⟨σ', t, hex, ht, hbt, hcard, hfr_lo, hfr_hi⟩
      have heq_f : (accForm (treeChildren hT'.1 h u).toList).eval db =
          (subtreeFormula Q hT'.1 u).eval db := funext (hform_eq db)
      rw [heq_f] at hbt hcard
      exact ⟨σ', t, hex, ht, hbt, hcard, hfr_lo, hfr_hi⟩

/-- Phase 1 (all children of `h = Fin.last m` in `T'`): builds projected `BagTable`s `T_c` on
`p_c = Q.headExtBags c ∩ Q.freeVars` for every `c ∈ cs := (treeChildren hT'.1 h h).toList`, whose
pointwise product equals `Q.bodyFormula.eval db ν`. -/
public theorem evalRootChildren_exists (ops : URAMOps K) (L : VocLayout Voc)
    (hnoIneq : Q.HasNoIneq) {T' : SimpleGraph (Fin (Q.atoms.length + 1))}
    (hT' : IsJoinTreeOn Q.headExtBags T') :
    let h := Fin.last Q.atoms.length
    let cs := (treeChildren hT'.1 h h).toList
    let bagC : Fin cs.length → Finset Var := fun ci => Q.headExtBags cs[ci] ∩ Q.freeVars
    let formC : Fin cs.length → FOFormula arity C := fun ci =>
      FOFormula.exList (Q.headExtBags cs[ci] \ bagC ci).toList (subtreeFormula Q hT'.1 cs[ci])
    ∃ (prog : URAMStmt) (banks : Fin cs.length → ℕ) (nextB C : ℕ),
      prog.Valid ops ∧
      (∀ ci, 10 + L.rels.length ≤ banks ci ∧
        banks ci + dlWidth (varList (bagC ci)).length ≤ nextB) ∧
      (∀ (db : Database K Voc) ν,
        (List.finRange cs.length).foldl (fun acc ci => acc * (formC ci).eval db ν) 1 =
        Q.bodyFormula.eval db ν) ∧
      ∀ (db : Database K Voc) (σ : URAMState K),
        RelInputsEnc L db σ →
        (∀ b ≥ 10 + L.rels.length, ∀ a, σ.nMem b a = 0 ∧ σ.kMem b a = 0) →
        ∃ σ' t, URAMExec ops prog σ σ' t ∧
          t ≤ C * (db.size + 1) ∧
          (∀ ci, BagTable (banks ci) (bagC ci) ((formC ci).eval db) σ') ∧
          (∀ ci, ∀ hrep : DLRep (banks ci) 0 (varList (bagC ci)).length
              (fun _ v => (formC ci).eval db (extendFrom (bagC ci) v)) σ',
            (hrep.buckets Fin.elim0).length ≤ db.size) ∧
          (∀ b ≥ nextB, ∀ a, σ'.nMem b a = 0 ∧ σ'.kMem b a = 0) := by
  classical
  intro h cs bagC formC
  have hcs_ne_h : ∀ c ∈ cs, c ≠ h := fun c hc heq => by
    subst heq; exact T'.loopless.irrefl _ (mem_treeChildren.mp (Finset.mem_toList.mp hc)).1
  have hpref : ∀ (k : ℕ) (hk : k ≤ cs.length),
      ∃ (prog : URAMStmt) (banks : Fin k → ℕ) (nextB C : ℕ),
        prog.Valid ops ∧
        10 + L.rels.length ≤ nextB ∧
        (∀ ci : Fin k, 10 + L.rels.length ≤ banks ci ∧
          banks ci + dlWidth (varList (bagC ⟨ci.val, lt_of_lt_of_le ci.isLt hk⟩)).length ≤ nextB) ∧
        ∀ (db : Database K Voc) (σ : URAMState K),
          RelInputsEnc L db σ →
          (∀ b ≥ 10 + L.rels.length, ∀ a, σ.nMem b a = 0 ∧ σ.kMem b a = 0) →
          ∃ σ' t, URAMExec ops prog σ σ' t ∧
            t ≤ C * (db.size + 1) ∧
            (∀ ci : Fin k, BagTable (banks ci) (bagC ⟨ci.val, lt_of_lt_of_le ci.isLt hk⟩)
              ((formC ⟨ci.val, lt_of_lt_of_le ci.isLt hk⟩).eval db) σ') ∧
            (∀ ci : Fin k,
              ∀ hrep : DLRep (banks ci) 0
                  (varList (bagC ⟨ci.val, lt_of_lt_of_le ci.isLt hk⟩)).length
                (fun _ v => (formC ⟨ci.val, lt_of_lt_of_le ci.isLt hk⟩).eval db
                  (extendFrom (bagC ⟨ci.val, lt_of_lt_of_le ci.isLt hk⟩) v)) σ',
              (hrep.buckets Fin.elim0).length ≤ db.size) ∧
            (∀ b < 10 + L.rels.length, σ'.nMem b = σ.nMem b ∧ σ'.kMem b = σ.kMem b) ∧
            (∀ b ≥ nextB, ∀ a, σ'.nMem b a = 0 ∧ σ'.kMem b a = 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨.skip, Fin.elim0, 10 + L.rels.length, 0, trivial, le_rfl, fun i => i.elim0,
        fun _ σ _ hz => ⟨σ, 0, .skip σ, by simp, fun i => i.elim0, fun i => i.elim0,
          fun _ _ => ⟨rfl, rfl⟩, hz⟩⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨prog₁, banks₁, nextB₁, C₁, hval₁, h10₁, hbk₁, hspec₁⟩
      let ci : Fin cs.length := ⟨k, hk⟩
      have hci_ne : cs[ci] ≠ h := hcs_ne_h _ (List.getElem_mem hk)
      rcases evalSubtree_exists Q ops L hnoIneq hT' cs[ci] hci_ne nextB₁ h10₁ with
        ⟨prog₂, subB, nextB₂, C₂, hval₂, hnext₁_sub, hsub_next₂, hspec₂⟩
      let projB := nextB₂
      let nextB₃ := projB + dlWidth (varList (bagC ci)).length
      let prog₃ := bagProjectAddProg subB projB
        (Finset.inter_subset_left : bagC ci ⊆ Q.headExtBags cs[ci])
      let C₃ := (varList (Q.headExtBags cs[ci])).length + 15 * (varList (bagC ci)).length + 46 + 3
      let banks' : Fin (k + 1) → ℕ := fun j =>
        if hj : j.val < k then banks₁ ⟨j.val, hj⟩ else projB
      refine ⟨URAMStmt.seqList [prog₁, prog₂, prog₃], banks', nextB₃, C₁ + C₂ + C₃,
        URAMStmt.seqList_valid ops (fun s hs => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
          rcases hs with rfl | rfl | rfl
          · exact hval₁
          · exact hval₂
          · exact bagProjectAddProg_valid ops _ _ _),
        by omega, fun j => ?_, fun db σ hrel hzero => ?_⟩
      · dsimp only [banks']; split_ifs with hj
        · have h1 := (hbk₁ ⟨j.val, hj⟩).2
          dsimp only at h1
          exact ⟨(hbk₁ ⟨j.val, hj⟩).1, by omega⟩
        · have hj_eq : (⟨j.val, lt_of_lt_of_le j.isLt hk⟩ : Fin cs.length) = ci :=
            Fin.ext (by have := j.isLt; dsimp only [ci]; omega)
          rw [hj_eq]; exact ⟨by omega, le_rfl⟩
      · rcases hspec₁ db σ hrel hzero with ⟨σ₁, t₁, hex₁, ht₁, hbt₁, hcard₁, hfr₁_lo, hfr₁_hi⟩
        have hrel₁ : RelInputsEnc L db σ₁ := hrel.frame hfr₁_lo
        rcases hspec₂ db σ₁ hrel₁ hfr₁_hi with ⟨σ₂, t₂, hex₂, ht₂, hbt₂, hcard₂, hfr₂_lo, hfr₂_hi⟩
        have hfv_ci : (subtreeFormula Q hT'.1 cs[ci]).freeVars = Q.headExtBags cs[ci] :=
          subtreeFormula_freeVars Q hT'.1 hci_ne
        have hbnd_ci : BoundedOn (Q.headExtBags cs[ci]) db.maxVal
            ((subtreeFormula Q hT'.1 cs[ci]).eval db) :=
          hfv_ci ▸ boundedOn_of_isSafe db (subtreeFormula_isSafe Q hT'.1 cs[ci])
        rcases bagProjectAddProg_exec ops
            (Finset.inter_subset_left : bagC ci ⊆ Q.headExtBags cs[ci])
            (Or.inl hsub_next₂) db (subtreeFormula_isSafe Q hT'.1 cs[ci]) hfv_ci hbnd_ci
            hbt₂ hcard₂ (fun b hb1 _ a => hfr₂_hi b hb1 a) with
          ⟨σ₃, t₃, hex₃, ht₃, hbt₃, hcard₃, hfr₃⟩
        refine ⟨σ₃, t₁ + (t₂ + t₃), .seq hex₁ (.seq hex₂ hex₃), ?_, ?_, ?_, fun b hb => ?_,
          fun b hb a => ?_⟩
        · have h3' : t₃ ≤ C₃ * (db.size + 1) := by dsimp only [C₃]; nlinarith
          nlinarith
        · intro j; dsimp only [banks']; split_ifs with hj
          · have hlt : banks₁ ⟨j.val, hj⟩ +
                dlWidth (varList (bagC ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)).length ≤ nextB₁ :=
              (hbk₁ ⟨j.val, hj⟩).2
            exact (hbt₁ ⟨j.val, hj⟩).frame fun b _ hb2 => by
              dsimp only at hb2
              have h3 := hfr₃ b (Or.inl (by omega))
              have h2 := hfr₂_lo b (by omega)
              exact ⟨h3.1.trans h2.1, h3.2.trans h2.2⟩
          · have hj_eq : (⟨j.val, lt_of_lt_of_le j.isLt hk⟩ : Fin cs.length) = ci :=
              Fin.ext (by have := j.isLt; dsimp only [ci]; omega)
            rw [hj_eq]; exact hbt₃
        · intro j
          by_cases hj : j.val < k
          · intro hrep
            have hlt : banks₁ ⟨j.val, hj⟩ +
                dlWidth (varList (bagC ⟨j.val, lt_of_lt_of_le j.isLt hk⟩)).length ≤ nextB₁ :=
              (hbk₁ ⟨j.val, hj⟩).2
            have hb_eq : banks' j = banks₁ ⟨j.val, hj⟩ := by
              simp only [banks', hj, ↓reduceDIte]
            revert hrep; rw [hb_eq]; intro hrep
            exact hcard₁ ⟨j.val, hj⟩ (hrep.frame fun b _ hb2 => by
              have h3 := hfr₃ b (Or.inl (by omega))
              have h2 := hfr₂_lo b (by omega)
              exact ⟨h3.1.trans h2.1, h3.2.trans h2.2⟩)
          · intro hrep
            have hb_eq : banks' j = projB := by simp only [banks', hj, ↓reduceDIte]
            have hj_eq : (⟨j.val, lt_of_lt_of_le j.isLt hk⟩ : Fin cs.length) = ci :=
              Fin.ext (by have := j.isLt; dsimp only [ci]; omega)
            revert hrep
            rw [hb_eq, hj_eq]
            exact hcard₃
        · have h3 := hfr₃ b (Or.inl (by omega))
          have h2 := hfr₂_lo b (by omega)
          have h1 := hfr₁_lo b hb
          exact ⟨h3.1.trans (h2.1.trans h1.1), h3.2.trans (h2.2.trans h1.2)⟩
        · have h3 := hfr₃ b (Or.inr hb)
          rw [h3.1, h3.2]; exact hfr₂_hi b (by omega) a
  rcases hpref cs.length le_rfl with ⟨prog, banks, nextB, C, hval, _, hbk, hspec⟩
  have hprod : ∀ (db : Database K Voc) ν,
      (List.finRange cs.length).foldl (fun acc ci => acc * (formC ci).eval db ν) 1 =
      Q.bodyFormula.eval db ν := by
    intro db ν
    rw [foldl_mul_eq_list_prod]
    have hsep := joinTree_rooted_separation hT' h h
    have hbag_h : Q.headExtBags h = Q.freeVars := by
      simp [h, CQ.headExtBags_eq]
    have hformC_eq : ∀ ci : Fin cs.length, (formC ci).eval db ν =
        (FOFormula.exList (atomsVars (descAtoms Q hT'.1 cs[ci]) \ Q.freeVars).toList
          (CQ.atomsFormula (descAtoms Q hT'.1 cs[ci]))).eval db ν := by
      intro ci
      have hci_ne := hcs_ne_h cs[ci] (List.getElem_mem ci.isLt)
      have hci_ch : cs[ci] ∈ treeChildren hT'.1 h h :=
        Finset.mem_toList.mp (List.getElem_mem ci.isLt)
      dsimp only [formC, subtreeFormula]
      rw [← FOFormula.eval_exList_append db]
      refine FOFormula.eval_exList_congr_toFinset db (CQ.atomsFormula_isConj _).isSafe ?_ ν
      ext x
      simp only [List.toFinset_append, Finset.mem_union, Finset.toList_toFinset, Finset.mem_sdiff,
        bagC, Finset.mem_inter, not_and]
      constructor
      · rintro (⟨hxc, hxf⟩ | ⟨hxd, hxc⟩)
        · exact ⟨(mem_descVars_iff Q hT'.1 hci_ne x).mpr
            ⟨cs[ci], mem_treeDescendants_self hT'.1 h cs[ci], hxc⟩, hxf hxc⟩
        · refine ⟨hxd, fun hxf => hxc ?_⟩
          rcases (mem_descVars_iff Q hT'.1 hci_ne x).mp hxd with ⟨w, hw, hxw⟩
          exact hsep.1 cs[ci] hci_ch w hw x (hbag_h.symm ▸ hxf) hxw
      · rintro ⟨hxd, hxf⟩
        by_cases hxc : x ∈ Q.headExtBags cs[ci]
        · exact Or.inl ⟨hxc, fun _ => hxf⟩
        · exact Or.inr ⟨hxd, hxc⟩
    have hsub_prod : ∀ (sub : List (Fin (Q.atoms.length + 1))),
        sub.Nodup → sub ≠ [] → (∀ c ∈ sub, c ∈ cs) →
        (sub.map fun c =>
          (FOFormula.exList (atomsVars (descAtoms Q hT'.1 c) \ Q.freeVars).toList
            (CQ.atomsFormula (descAtoms Q hT'.1 c))).eval db ν).prod =
        (FOFormula.exList (atomsVars (sub.flatMap (descAtoms Q hT'.1)) \ Q.freeVars).toList
          (CQ.atomsFormula (sub.flatMap (descAtoms Q hT'.1)))).eval db ν := by
      intro sub
      induction sub with
      | nil => intro _ hne; exact absurd rfl hne
      | cons c rest ih_sub =>
        intro hnd _ hsub_cs
        rcases List.nodup_cons.mp hnd with ⟨hc_not, hnd'⟩
        have hc_mem : c ∈ cs := hsub_cs c List.mem_cons_self
        have hc_ne : c ≠ h := hcs_ne_h c hc_mem
        have hc_ch : c ∈ treeChildren hT'.1 h h := Finset.mem_toList.mp hc_mem
        cases rest with
        | nil => simp
        | cons c₂ rs =>
          rw [List.map_cons, List.prod_cons, ih_sub hnd' (List.cons_ne_nil _ _)
            (fun w hw => hsub_cs w (List.mem_cons_of_mem _ hw))]
          have hrest_ne : (c₂ :: rs).flatMap (descAtoms Q hT'.1) ≠ [] := by
            intro hnil
            have h1 := List.eq_nil_iff_forall_not_mem.mp hnil
            have hc2_ne := hcs_ne_h c₂ (hsub_cs c₂ (List.mem_cons_of_mem _ List.mem_cons_self))
            rcases List.exists_mem_of_ne_nil _ (descAtoms_nonempty Q hT'.1 hc2_ne) with ⟨a, ha⟩
            exact h1 a (List.mem_flatMap.mpr ⟨c₂, List.mem_cons_self, ha⟩)
          have hdisj_c : ∀ c' ∈ c₂ :: rs,
              Disjoint (atomsVars (descAtoms Q hT'.1 c) \ Q.freeVars)
                (atomsVars (descAtoms Q hT'.1 c')) := by
            intro c' hc'
            have hc'_ne_c : c ≠ c' := fun heq => hc_not (heq ▸ hc')
            have hc'_ch : c' ∈ treeChildren hT'.1 h h :=
              Finset.mem_toList.mp (hsub_cs c' (List.mem_cons_of_mem _ hc'))
            have hc'_ne_h : c' ≠ h := hcs_ne_h c' (hsub_cs c' (List.mem_cons_of_mem _ hc'))
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            rcases Finset.mem_sdiff.mp hx1 with ⟨hxd1, hxf⟩
            rcases (mem_descVars_iff Q hT'.1 hc_ne x).mp hxd1 with ⟨w₁, hw₁, hxw₁⟩
            rcases (mem_descVars_iff Q hT'.1 hc'_ne_h x).mp hx2 with ⟨w₂, hw₂, hxw₂⟩
            exact hxf (hbag_h ▸ hsep.2 c hc_ch c' hc'_ch hc'_ne_c w₁ hw₁ w₂ hw₂ x hxw₁ hxw₂)
          have hdisj₁ : Disjoint (atomsVars (descAtoms Q hT'.1 c) \ Q.freeVars)
              (CQ.atomsFormula ((c₂ :: rs).flatMap (descAtoms Q hT'.1))).freeVars := by
            rw [CQ.atomsFormula_freeVars hrest_ne, Finset.disjoint_left]
            intro x hx1 hx2
            rcases mem_atomsVars.mp hx2 with ⟨a, ha, hxa⟩
            rcases List.mem_flatMap.mp ha with ⟨c', hc', hac'⟩
            exact Finset.disjoint_left.mp (hdisj_c c' hc') hx1 (mem_atomsVars.mpr ⟨a, hac', hxa⟩)
          have hdisj₂ : Disjoint (atomsVars ((c₂ :: rs).flatMap (descAtoms Q hT'.1)) \ Q.freeVars)
              (CQ.atomsFormula (descAtoms Q hT'.1 c)).freeVars := by
            rw [CQ.atomsFormula_freeVars (descAtoms_nonempty Q hT'.1 hc_ne), Finset.disjoint_left]
            intro x hx1 hx2
            rcases Finset.mem_sdiff.mp hx1 with ⟨hxr, hxf⟩
            rcases mem_atomsVars.mp hxr with ⟨a, ha, hxa⟩
            rcases List.mem_flatMap.mp ha with ⟨c', hc', hac'⟩
            exact Finset.disjoint_left.mp (hdisj_c c' hc') (Finset.mem_sdiff.mpr ⟨hx2, hxf⟩)
              (mem_atomsVars.mpr ⟨a, hac', hxa⟩)
          rw [← FOFormula.eval_exList_and_disjoint db (CQ.atomsFormula_isConj _).isSafe
            (CQ.atomsFormula_isConj _).isSafe
            (fun y hy => Finset.disjoint_left.mp hdisj₁ (Finset.mem_toList.mp hy))
            (fun y hy => Finset.disjoint_left.mp hdisj₂ (Finset.mem_toList.mp hy))]
          have hne_all : (c :: c₂ :: rs).flatMap (descAtoms Q hT'.1) ≠ [] := by
            rw [List.flatMap_cons]; exact List.append_ne_nil_of_right_ne_nil _ hrest_ne
          have hand_eq : ∀ μ, (FOFormula.and (CQ.atomsFormula (descAtoms Q hT'.1 c))
                (CQ.atomsFormula ((c₂ :: rs).flatMap (descAtoms Q hT'.1)))).eval db μ =
              (CQ.atomsFormula ((c :: c₂ :: rs).flatMap (descAtoms Q hT'.1))).eval db μ :=
            fun μ => by
            rw [FOFormula.eval_and,
              CQ.eval_atomsFormula_eq_prod db (descAtoms_nonempty Q _ hc_ne) μ,
              CQ.eval_atomsFormula_eq_prod db hrest_ne μ,
              CQ.eval_atomsFormula_eq_prod db hne_all μ,
              show (c :: c₂ :: rs).flatMap (descAtoms Q hT'.1) =
                  descAtoms Q hT'.1 c ++ (c₂ :: rs).flatMap (descAtoms Q hT'.1) from
                List.flatMap_cons,
              List.map_append, List.prod_append]
          have hex_congr : ∀ (ys : List Var) (μ : Var → ℕ+),
              (FOFormula.exList ys (.and (CQ.atomsFormula (descAtoms Q hT'.1 c))
                (CQ.atomsFormula ((c₂ :: rs).flatMap (descAtoms Q hT'.1))))).eval db μ =
              (FOFormula.exList ys
                (CQ.atomsFormula ((c :: c₂ :: rs).flatMap (descAtoms Q hT'.1)))).eval db μ := by
            intro ys; induction ys with
            | nil => exact hand_eq
            | cons y yr ihy =>
              intro μ
              have hfv_eq : (FOFormula.exList yr (.and (CQ.atomsFormula (descAtoms Q hT'.1 c))
                  (CQ.atomsFormula ((c₂ :: rs).flatMap (descAtoms Q hT'.1))))).freeVars =
                  (FOFormula.exList yr (CQ.atomsFormula
                    ((c :: c₂ :: rs).flatMap (descAtoms Q hT'.1)))).freeVars := by
                rw [FOFormula.exList_freeVars, FOFormula.exList_freeVars, FOFormula.freeVars_and,
                  CQ.atomsFormula_freeVars (descAtoms_nonempty Q _ hc_ne),
                  CQ.atomsFormula_freeVars hrest_ne, CQ.atomsFormula_freeVars hne_all]
                congr 1
                change atomsVars (descAtoms Q hT'.1 c) ∪
                    atomsVars ((c₂ :: rs).flatMap (descAtoms Q hT'.1)) =
                  atomsVars ((c :: c₂ :: rs).flatMap (descAtoms Q hT'.1))
                rw [show (c :: c₂ :: rs).flatMap (descAtoms Q hT'.1) =
                    descAtoms Q hT'.1 c ++ (c₂ :: rs).flatMap (descAtoms Q hT'.1) from
                  List.flatMap_cons, atomsVars_append]
              have hs1 : (FOFormula.exList yr (.and (CQ.atomsFormula (descAtoms Q hT'.1 c))
                  (CQ.atomsFormula ((c₂ :: rs).flatMap (descAtoms Q hT'.1))))).IsSafe :=
                FOFormula.exList_isSafe (φ := .and _ _)
                  ⟨(CQ.atomsFormula_isConj _).isSafe, (CQ.atomsFormula_isConj _).isSafe⟩
              have hs2 : (FOFormula.exList yr (CQ.atomsFormula
                  ((c :: c₂ :: rs).flatMap (descAtoms Q hT'.1)))).IsSafe :=
                FOFormula.exList_isSafe (CQ.atomsFormula_isConj _).isSafe
              by_cases hy : y ∈ (FOFormula.exList yr (CQ.atomsFormula
                  ((c :: c₂ :: rs).flatMap (descAtoms Q hT'.1)))).freeVars
              · rw [FOFormula.exList_cons, FOFormula.exList_cons,
                  FOFormula.eval_ex_eq_sum db hs1 (hfv_eq ▸ hy),
                  FOFormula.eval_ex_eq_sum db hs2 hy]
                exact Finset.sum_congr rfl fun d _ => ihy _
              · have hy1 : y ∉ (FOFormula.exList yr (.and (CQ.atomsFormula (descAtoms Q hT'.1 c))
                    (CQ.atomsFormula ((c₂ :: rs).flatMap (descAtoms Q hT'.1))))).freeVars :=
                  hfv_eq ▸ hy
                simp only [FOFormula.exList_cons,
                  FOFormula.eval_ex, hy1,
                  hy, ↓reduceIte]
                exact ihy μ
          rw [hex_congr]
          refine FOFormula.eval_exList_congr_toFinset db (CQ.atomsFormula_isConj _).isSafe ?_ ν
          ext x
          simp only [List.toFinset_append, Finset.mem_union, Finset.toList_toFinset,
            Finset.mem_sdiff, List.flatMap_cons, atomsVars_append]
          tauto
    have hcs_ne : cs ≠ [] := by
      intro hnil
      have h0_mem : (⟨0, Nat.lt_succ_of_lt (List.length_pos_of_ne_nil Q.atoms_nonempty)⟩ :
          Fin (Q.atoms.length + 1)) ∈ treeDescendants hT'.1 h h := by
        rw [treeDescendants_root]; exact Finset.mem_univ _
      rcases (mem_treeDescendants_iff hT'.1 h h _).mp h0_mem with heq | ⟨c, hc, _⟩
      · have := congrArg Fin.val heq; simp [h] at this
        exact Q.atoms_nonempty (List.eq_nil_of_length_eq_zero this.symm)
      · have hcm : c ∈ cs := Finset.mem_toList.mpr hc
        rw [hnil] at hcm; cases hcm
    have hmap_eq : ((List.finRange cs.length).map fun ci => (formC ci).eval db ν) =
        cs.map fun c => (FOFormula.exList (atomsVars (descAtoms Q hT'.1 c) \ Q.freeVars).toList
          (CQ.atomsFormula (descAtoms Q hT'.1 c))).eval db ν := by
      apply List.ext_getElem (by simp)
      intro i h1 h2
      simp only [List.getElem_map, List.getElem_finRange]
      exact hformC_eq ⟨i, by simpa using h2⟩
    rw [hmap_eq, hsub_prod cs (Finset.nodup_toList _) hcs_ne (fun _ hc => hc)]
    have hcs_perm : (cs.flatMap (descAtoms Q hT'.1)).Perm Q.atoms := by
      have hverts : (h :: cs.flatMap fun c => (treeDescendants hT'.1 h c).toList).Perm
          (List.finRange (Q.atoms.length + 1)) := by
        refine (List.perm_ext_iff_of_nodup ?_ (List.nodup_finRange _)).mpr fun x => ?_
        · rw [List.nodup_cons]
          refine ⟨fun hm => ?_, List.nodup_flatMap.mpr ⟨fun _ _ => Finset.nodup_toList _,
            (Finset.nodup_toList _).pairwise_of_forall_ne fun v₁ hv₁ v₂ hv₂ hne x hx₁ hx₂ =>
              Finset.disjoint_left.mp
                ((treeDescendants_child_props hT'.1 h h).2 v₁ (Finset.mem_toList.mp hv₁)
                  v₂ (Finset.mem_toList.mp hv₂) hne)
                (Finset.mem_toList.mp hx₁) (Finset.mem_toList.mp hx₂)⟩⟩
          rcases List.mem_flatMap.mp hm with ⟨v, hv, hxv⟩
          exact (treeDescendants_child_props hT'.1 h h).1 v (Finset.mem_toList.mp hv)
            (Finset.mem_toList.mp hxv)
        · simp only [List.mem_cons, List.mem_flatMap, cs, Finset.mem_toList, List.mem_finRange,
            iff_true]
          exact (mem_treeDescendants_iff hT'.1 h h x).mp (by
            rw [treeDescendants_root]; exact Finset.mem_univ x)
      have hfm := hverts.filterMap fun w : Fin (Q.atoms.length + 1) =>
        if hw : w.val < Q.atoms.length then some Q.atoms[w.val] else none
      have hlt_h : ¬ h.val < Q.atoms.length := by simp [h]
      simp only [List.filterMap_cons, hlt_h, ↓reduceDIte, List.filterMap_flatMap] at hfm
      have hrhs :
          ((List.finRange (Q.atoms.length + 1)).filterMap fun w : Fin (Q.atoms.length + 1) =>
            if hw : w.val < Q.atoms.length then some Q.atoms[w.val] else none) = Q.atoms := by
        rw [List.finRange_succ_last, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
        simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, List.append_nil,
          List.filterMap_map]
        have hcomp : ((fun w : Fin (Q.atoms.length + 1) =>
              if hw : w.val < Q.atoms.length then some Q.atoms[w.val] else none) ∘ Fin.castSucc) =
            some ∘ fun i : Fin Q.atoms.length => Q.atoms[i.val] := by
          funext i; simp [i.isLt]
        rw [hcomp, ← List.filterMap_map, List.filterMap_some]
        exact List.ext_getElem (by simp) fun i h1 h2 => by simp
      rwa [hrhs] at hfm
    have hvars_all : atomsVars (cs.flatMap (descAtoms Q hT'.1)) = Q.bodyVars := by
      rw [atomsVars_perm hcs_perm]; rfl
    rw [hvars_all]
    have hne_all : cs.flatMap (descAtoms Q hT'.1) ≠ [] := by
      intro h0
      rw [h0] at hcs_perm
      exact Q.atoms_nonempty hcs_perm.symm.eq_nil
    have hcongr_all : ∀ (ys : List Var) (μ : Var → ℕ+),
        (FOFormula.exList ys (CQ.atomsFormula (cs.flatMap (descAtoms Q hT'.1)))).eval db μ =
        (FOFormula.exList ys (CQ.atomsFormula Q.atoms)).eval db μ := by
      intro ys; induction ys with
      | nil => intro μ; exact CQ.eval_atomsFormula_perm db hne_all hcs_perm μ
      | cons y yr ihy =>
        intro μ
        have hfv_eq :
            (FOFormula.exList yr (CQ.atomsFormula (cs.flatMap (descAtoms Q hT'.1)))).freeVars =
            (FOFormula.exList yr (CQ.atomsFormula Q.atoms)).freeVars := by
          simp only [FOFormula.exList_freeVars, CQ.atomsFormula_freeVars hne_all,
            CQ.atomsFormula_freeVars Q.atoms_nonempty]
          congr 1
        have hs1 : (FOFormula.exList yr
            (CQ.atomsFormula (cs.flatMap (descAtoms Q hT'.1)))).IsSafe :=
          FOFormula.exList_isSafe (CQ.atomsFormula_isConj _).isSafe
        have hs2 : (FOFormula.exList yr (CQ.atomsFormula Q.atoms)).IsSafe :=
          FOFormula.exList_isSafe (CQ.atomsFormula_isConj _).isSafe
        by_cases hy : y ∈ (FOFormula.exList yr (CQ.atomsFormula Q.atoms)).freeVars
        · rw [FOFormula.exList_cons, FOFormula.exList_cons,
            FOFormula.eval_ex_eq_sum db hs1 (hfv_eq ▸ hy),
            FOFormula.eval_ex_eq_sum db hs2 hy]
          exact Finset.sum_congr rfl fun d _ => ihy _
        · have hy1 : y ∉ (FOFormula.exList yr
              (CQ.atomsFormula (cs.flatMap (descAtoms Q hT'.1)))).freeVars := hfv_eq ▸ hy
          simp only [FOFormula.exList_cons,
            FOFormula.eval_ex, hy1, hy,
            ↓reduceIte]
          exact ihy μ
    rw [hcongr_all, CQ.bodyFormula_eq, FOFormula.eval_exList_filter_freeVars db Q.boundVars _ ν]
    refine FOFormula.eval_exList_congr_toFinset db (CQ.atomsFormula_isConj _).isSafe ?_ ν
    rw [CQ.atomsFormula_freeVars Q.atoms_nonempty, CQ.freeVars_eq, Q.headVars_eq_free]
    ext x
    simp only [Finset.toList_toFinset, Finset.mem_sdiff, List.mem_toFinset, List.mem_filter,
      decide_eq_true_eq]
    exact ⟨fun ⟨hb, hnot⟩ => ⟨by by_contra hnb; exact hnot ⟨hb, hnb⟩, hb⟩,
      fun ⟨hbv, hb⟩ => ⟨hb, fun h => h.2 hbv⟩⟩
  refine ⟨prog, banks, nextB, C, hval, hbk, hprod, fun db σ hrel hzero => ?_⟩
  rcases hspec db σ hrel hzero with ⟨σ', t, hex, ht, hbt, hcard, _, hhi⟩
  exact ⟨σ', t, hex, ht, hbt, hcard, hhi⟩

end Phase1

end

end Papers.arxiv_2310_04118

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yulle G. F. Borges, Rafael C. S. Schouery,
   Flávio K. Miyazawa, "Mathematical Models and Exact Algorithms for the Colored Bin Packing
   Problem", arXiv:2305.15291, https://arxiv.org/abs/2305.15291. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15291.VRPSolver

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Colored-Clusters Partition Model (`CC-partition`) for CBPP

Formalization of Section 4.3 (`sec-exp-ccsp`, `tex/exp.tex` lines 110–127) of Yulle G. F. Borges,
Rafael C. S. Schouery, and Flávio K. Miyazawa, *"Mathematical Models and Exact Algorithms for the
Colored Bin Packing Problem"* (`arXiv:2305.15291`, 2023), under standard Lean axioms.

## Source correspondence

Compiled `tex/exp.tex`, lines 110–127:
- `CCVertex`, `CCArc`, `ccRCSP`: colored-clusters graph with single capacity resource `L`.
- `ccRCSP_isResourceConstrainedPath_iff_isPackingPattern`: exact correspondence between elementary
  resource-constrained paths and CBPP packing patterns.
- `ccMaster`, `ccPackingSets`, `ccMaster_to_cbppPartition`, `cbppPartition_to_ccMaster`,
  `ccMaster_isValidPackingSets`, `ccMaster_optimal_to_cbppOptimal`: master formulation equivalence
  and packing-set validity.
-/

public section

namespace Papers.arxiv_2305_15291

open Finset

/-! ### Section 4.3: Colored-Clusters Partition Model (`CC-partition`) -/

/-- Vertices `V = {v_source, v_sink} ∪ {v_i : i ∈ I'} ∪ {v_c^in, v_c^out : c ∈ [Q]}` of the
`CC-partition` graph. -/
inductive CCVertex (I : CBPPInstance) : Type
  | source : CCVertex I
  | sink : CCVertex I
  | item (x : I.CopyItem) : CCVertex I
  | colorIn (c : Fin I.Q) : CCVertex I
  | colorOut (c : Fin I.Q) : CCVertex I
  deriving DecidableEq

/-- Arcs of the `CC-partition` graph (`tex/exp.tex:112-117`). -/
inductive CCArc (I : CBPPInstance) : CCVertex I → CCVertex I → Type
  | arcSource (x : I.CopyItem) : CCArc I .source (.item x)
  | arcSink (x : I.CopyItem) : CCArc I (.item x) .sink
  | arcIn (x : I.CopyItem) : CCArc I (.colorIn (I.copyColor x)) (.item x)
  | arcOut (x : I.CopyItem) : CCArc I (.item x) (.colorOut (I.copyColor x))
  | arcSwitch (c c' : Fin I.Q) (hne : c ≠ c') : CCArc I (.colorOut c) (.colorIn c')

private def ccArcCode {I : CBPPInstance} :
    (Σ u v, CCArc I u v) → (Fin 4 × I.CopyItem) ⊕ (Fin I.Q × Fin I.Q)
  | ⟨_, _, .arcSource x⟩ => Sum.inl (0, x)
  | ⟨_, _, .arcSink x⟩ => Sum.inl (1, x)
  | ⟨_, _, .arcIn x⟩ => Sum.inl (2, x)
  | ⟨_, _, .arcOut x⟩ => Sum.inl (3, x)
  | ⟨_, _, .arcSwitch c c' _⟩ => Sum.inr (c, c')

private lemma ccArc_ne_of_code {I : CBPPInstance} {a b : Σ u v, CCArc I u v}
    (h : ccArcCode a ≠ ccArcCode b) : a ≠ b := fun heq ↦ h (congrArg ccArcCode heq)

instance instDecidableEqSigmaCCArc (I : CBPPInstance) : DecidableEq (Σ u v, CCArc I u v) := by
  let code : (Σ u v, CCArc I u v) → (Fin 4 × I.CopyItem) ⊕ (Fin I.Q × Fin I.Q)
    | ⟨_, _, .arcSource x⟩ => Sum.inl (0, x) | ⟨_, _, .arcSink x⟩ => Sum.inl (1, x)
    | ⟨_, _, .arcIn x⟩ => Sum.inl (2, x) | ⟨_, _, .arcOut x⟩ => Sum.inl (3, x)
    | ⟨_, _, .arcSwitch c c' _⟩ => Sum.inr (c, c')
  have hinj : Function.Injective code := by
    rintro ⟨_, _, a⟩ ⟨_, _, b⟩ h; cases a <;> cases b <;>
      simp only [code, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Fin.reduceEq,
        false_and, true_and, reduceCtorEq] at h <;>
      first | (subst h; rfl) | (rcases h with ⟨rfl, rfl⟩; rfl)
  exact fun a b ↦ decidable_of_iff (code a = code b) hinj.eq_iff

private lemma ccCount_cons_ne {I : CBPPInstance} {a b : Σ u v, CCArc I u v}
    (h : ccArcCode a ≠ ccArcCode b) (rest : List (Σ u v, CCArc I u v)) :
    (a :: rest).count b = rest.count b := by simp [ccArc_ne_of_code h]

/-- The `CC-partition` RCSP pricing problem for a CBPP instance `I` (single capacity resource). -/
noncomputable def ccRCSP (I : CBPPInstance) :
    RCSPProblem (CCVertex I) (CCArc I) Unit .source .sink where
  cost := fun _ _ _ ↦ 0
  consumption _ _ _ a := match a with
    | .arcSource x | .arcIn x => (I.copyLen x : ℝ)
    | .arcSink _ | .arcOut _ | .arcSwitch _ _ _ => 0
  lo _ _ _ _ := 0
  hi _ _ _ _ := (I.L : ℝ)
  lo_le_hi _ _ _ _ := Nat.cast_nonneg _

/-- Extract the sequence of items entered (via `arcSource` or `arcIn`) along an arc list. -/
def ccItemsOfArrows {I : CBPPInstance} : List (Σ u v, CCArc I u v) → List I.CopyItem
  | [] => []
  | ⟨_, _, .arcSource x⟩ :: rest => x :: ccItemsOfArrows rest
  | ⟨_, _, .arcIn x⟩ :: rest => x :: ccItemsOfArrows rest
  | ⟨_, _, .arcSink _⟩ :: rest | ⟨_, _, .arcOut _⟩ :: rest
  | ⟨_, _, .arcSwitch _ _ _⟩ :: rest => ccItemsOfArrows rest

@[simp] theorem ccItemsOfArrows_nil {I : CBPPInstance} :
    ccItemsOfArrows (I := I) [] = [] := by rfl
@[simp] theorem ccItemsOfArrows_append {I : CBPPInstance} (as bs : List (Σ u v, CCArc I u v)) :
    ccItemsOfArrows (as ++ bs) = ccItemsOfArrows as ++ ccItemsOfArrows bs := by
  induction as with
  | nil => rfl
  | cons a as ih => rcases a with ⟨u, v, e⟩; cases e <;> simp [ccItemsOfArrows, ih]

/-- Sequence of copy items traversed by a walk `p` in the `CC-partition` graph. -/
def ccItems {I : CBPPInstance} {s t : CCVertex I} (p : TauCeti.ArrowWalk (CCArc I) s t) :
    List I.CopyItem := ccItemsOfArrows p.arrows
theorem ccItems_def {I : CBPPInstance} {s t : CCVertex I} (p : TauCeti.ArrowWalk (CCArc I) s t) :
    ccItems p = ccItemsOfArrows p.arrows := by rfl
@[simp] theorem ccItems_nil {I : CBPPInstance} (s : CCVertex I) :
    ccItems (TauCeti.ArrowWalk.nil (Q := CCArc I) s) = [] := by
  rw [ccItems_def, TauCeti.ArrowWalk.arrows_nil, ccItemsOfArrows_nil]
@[simp] theorem ccItems_comp {I : CBPPInstance} {s t w : CCVertex I}
    (p : TauCeti.ArrowWalk (CCArc I) s t) (q : TauCeti.ArrowWalk (CCArc I) t w) :
    ccItems (p.comp q) = ccItems p ++ ccItems q := by
  rw [ccItems_def, TauCeti.ArrowWalk.arrows_comp, ccItemsOfArrows_append]; rfl
private lemma ccItems_cons {I : CBPPInstance} {s t w : CCVertex I}
    (p : TauCeti.ArrowWalk (CCArc I) s t) (e : CCArc I t w) :
    ccItems (TauCeti.ArrowWalk.cons p e) = ccItems p ++ match e with
      | .arcSource x | .arcIn x => [x]
      | .arcSink _ | .arcOut _ | .arcSwitch _ _ _ => [] := by
  rw [ccItems_def, TauCeti.ArrowWalk.arrows_cons, ccItemsOfArrows_append, ccItems_def]
  cases e <;> rfl

theorem ccItems_count_eq {I : CBPPInstance} {s t : CCVertex I}
    (p : TauCeti.ArrowWalk (CCArc I) s t) (x : I.CopyItem) :
    (ccItems p).count x =
      pathArcCount p (CCArc.arcSource x) + pathArcCount p (CCArc.arcIn x) := by
  rw [ccItems_def, pathArcCount_apply, pathArcCount_apply]
  induction p.arrows with
  | nil => simp
  | cons a rest ih =>
    rcases a with ⟨u, v, e⟩; cases e with
    | arcSource y =>
      rw [ccItemsOfArrows, List.count_cons, List.count_cons,
        ccCount_cons_ne (by simp [ccArcCode]), ih]
      rcases eq_or_ne y x with rfl | hxy
      · simp; omega
      · simp [hxy, ccArc_ne_of_code (a := ⟨_, _, .arcSource y⟩) (b := ⟨_, _, .arcSource x⟩)
          (by simp [ccArcCode, hxy])]
    | arcIn y =>
      rw [ccItemsOfArrows, List.count_cons, ccCount_cons_ne (by simp [ccArcCode]),
        List.count_cons, ih]
      rcases eq_or_ne y x with rfl | hxy
      · simp; omega
      · simp [hxy, ccArc_ne_of_code (a := ⟨_, _, .arcIn y⟩) (b := ⟨_, _, .arcIn x⟩)
          (by simp [ccArcCode, hxy])]
    | arcSink _ | arcOut _ | arcSwitch _ _ _ =>
      rw [ccItemsOfArrows, ccCount_cons_ne (by simp [ccArcCode]),
        ccCount_cons_ne (by simp [ccArcCode]), ih]

theorem ccWalk_source_arc_count {I : CBPPInstance} {v : CCVertex I}
    (p : TauCeti.ArrowWalk (CCArc I) .source v) :
    (∑ x : I.CopyItem, pathArcCount p (CCArc.arcSource x)) = if v = .source then 0 else 1 := by
  induction p with
  | nil => simp [pathArcCount_apply]
  | @cons u v p e ih =>
    change CCArc I u v at e; rw [arrowWalk_cons_eq]
    have hnon (h : ∀ x : I.CopyItem,
        (⟨u, v, e⟩ : Σ a b, CCArc I a b) ≠ ⟨_, _, CCArc.arcSource x⟩) (hu : u ≠ .source)
        (hv : v ≠ .source) : (∑ x, pathArcCount (TauCeti.ArrowWalk.cons p e)
          (CCArc.arcSource x)) = if v = .source then 0 else 1 := by
      have hterm (x : I.CopyItem) : pathArcCount (TauCeti.ArrowWalk.cons p e)
          (.arcSource x) = pathArcCount p (.arcSource x) := by
        simp [pathArcCount_apply, TauCeti.ArrowWalk.arrows_cons, h x]
      simp_rw [hterm]; simpa [hu, hv] using ih
    cases e with
    | arcSource y =>
      have his : ∑ z, pathArcCount p (CCArc.arcSource z) = 0 := by simpa using ih
      have hterm (x : I.CopyItem) :
          pathArcCount (TauCeti.ArrowWalk.cons p (.arcSource y)) (.arcSource x) =
            if x = y then 1 else 0 := by
        have hx0 := Finset.sum_eq_zero_iff.1 his x (Finset.mem_univ x)
        rw [pathArcCount_apply] at hx0
        rw [pathArcCount_apply, TauCeti.ArrowWalk.arrows_cons, List.count_append, hx0, zero_add]
        rcases eq_or_ne x y with rfl | hxy
        · simp
        · simp [hxy, ccArc_ne_of_code (a := ⟨_, _, .arcSource y⟩) (b := ⟨_, _, .arcSource x⟩)
            (by simp [ccArcCode, hxy.symm])]
      simp_rw [hterm]; simp
    | arcSink _ | arcIn _ | arcOut _ | arcSwitch _ _ _ =>
      exact hnon (fun x ↦ ccArc_ne_of_code (by simp [ccArcCode])) (by simp) (by simp)

private lemma ccRCSP_spec (I : CBPPInstance) {s t : CCVertex I}
    (p : TauCeti.ArrowWalk (CCArc I) s t) :
    (ccRCSP I).rcspAccum () p = (((ccItems p).map I.copyLen).sum : ℝ) ∧
      ((ccRCSP I).IsResourceFeasibleFrom () 0 p.arrows ↔
        ((ccItems p).map I.copyLen).sum ≤ I.L) := by
  induction p with
  | nil => simp
  | @cons u v p e ih =>
    change CCArc I u v at e
    rw [arrowWalk_cons_eq, RCSPProblem.rcspAccum_cons,
      RCSPProblem.isResourceFeasibleFrom_cons_walk, ih.1, ih.2]
    cases e <;> dsimp [ccRCSP] <;> rw [ccItems_cons, List.map_append, List.sum_append] <;>
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] <;>
      rw [max_eq_right (by positivity)] <;>
      exact ⟨by push_cast; ring, ⟨fun ⟨_, h⟩ ↦ by exact_mod_cast h,
        fun h ↦ ⟨by omega, by exact_mod_cast h⟩⟩⟩

private def ccWalkInv (I : CBPPInstance) : CCVertex I → List I.CopyItem → Prop
  | .source, l => l = []
  | .item x, l => l ≠ [] ∧ l.getLast? = some x ∧ I.IsColorAlternating l
  | .colorOut c, l =>
      l ≠ [] ∧ (∃ x, l.getLast? = some x ∧ I.copyColor x = c) ∧ I.IsColorAlternating l
  | .colorIn c, l =>
      l ≠ [] ∧ (∃ x, l.getLast? = some x ∧ I.copyColor x ≠ c) ∧ I.IsColorAlternating l
  | .sink, l => l ≠ [] ∧ I.IsColorAlternating l

private lemma ccWalk_inv {I : CBPPInstance} {v : CCVertex I}
    (p : TauCeti.ArrowWalk (CCArc I) .source v) : ccWalkInv I v (ccItems p) := by
  induction p with
  | nil => simp [ccWalkInv]
  | @cons u v p e ih =>
    change CCArc I u v at e; rw [arrowWalk_cons_eq, ccItems_cons]
    cases e with
    | arcSource x => simp only [ccWalkInv] at ih ⊢; rw [ih]; simp
    | arcSink _ => rw [List.append_nil]; exact ⟨ih.1, ih.2.2⟩
    | arcIn y =>
      rcases ih with ⟨_, ⟨x, hlast, hcol⟩, halt⟩
      refine ⟨by simp, by simp, ?_⟩; rw [I.isColorAlternating_def] at halt ⊢
      refine List.isChain_append.2 ⟨halt, List.isChain_singleton _, fun a ha b hb ↦ ?_⟩
      rw [hlast, Option.mem_some_iff] at ha; subst ha
      simp only [List.head?_cons, Option.mem_some_iff] at hb; subst hb; exact hcol
    | arcOut x => rw [List.append_nil]; exact ⟨ih.1, ⟨x, ih.2.1, rfl⟩, ih.2.2⟩
    | arcSwitch c c' hne =>
      rw [List.append_nil]; rcases ih with ⟨hne', ⟨x, hlast, hcol⟩, halt⟩
      exact ⟨hne', ⟨x, hlast, fun h ↦ hne (hcol ▸ h)⟩, halt⟩

theorem ccItems_ne_nil {I : CBPPInstance}
    (p : TauCeti.ArrowWalk (CCArc I) .source .sink) : ccItems p ≠ [] := (ccWalk_inv p).1
theorem isColorAlternating_ccItems {I : CBPPInstance}
    (p : TauCeti.ArrowWalk (CCArc I) .source .sink) : I.IsColorAlternating (ccItems p) :=
  (ccWalk_inv p).2

/-- A `source → sink` walk in `ccRCSP I` is resource-constrained iff its total item length is at
most `L` (color alternation is enforced structurally by the `CC-partition` graph). -/
theorem ccRCSP_isResourceConstrainedPath_iff (I : CBPPInstance)
    (p : TauCeti.ArrowWalk (CCArc I) .source .sink) :
    (ccRCSP I).IsResourceConstrainedPath p ↔ ((ccItems p).map I.copyLen).sum ≤ I.L := by
  have hne : p.arrows ≠ [] := TauCeti.ArrowWalk.arrows_ne_nil p (by simp)
  rw [RCSPProblem.isResourceConstrainedPath_def, iff_true_intro hne, true_and]
  exact ⟨fun hr ↦ (ccRCSP_spec I p).2.1 (hr ()), fun hle _ ↦ (ccRCSP_spec I p).2.2 hle⟩

/-- An item-elementary walk (`(ccItems p).Nodup`) in `ccRCSP I` is resource-constrained iff
`ccItems p` is a valid CBPP packing pattern. -/
theorem ccRCSP_isResourceConstrainedPath_iff_isPackingPattern (I : CBPPInstance)
    {p : TauCeti.ArrowWalk (CCArc I) .source .sink} (hnd : (ccItems p).Nodup) :
    (ccRCSP I).IsResourceConstrainedPath p ↔ I.IsPackingPattern (ccItems p) := by
  rw [ccRCSP_isResourceConstrainedPath_iff, CBPPInstance.isPackingPattern_def]
  exact ⟨fun hle ↦ ⟨hnd, hle, isColorAlternating_ccItems p⟩, fun hpat ↦ hpat.2.1⟩

private def ccWalkFromItem (I : CBPPInstance) (x : I.CopyItem) :
    ∀ (xs : List I.CopyItem), I.IsColorAlternating (x :: xs) →
      TauCeti.ArrowWalk (CCArc I) (.item x) .sink
  | [], _ => TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil _) (CCArc.arcSink x)
  | y :: ys, halt =>
      have h := (I.isColorAlternating_cons_cons x y ys).1 halt
      ((TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.cons
          (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil _) (CCArc.arcOut x))
          (CCArc.arcSwitch _ _ h.1)) (CCArc.arcIn y))).comp (ccWalkFromItem I y ys h.2)

private lemma ccItems_ccWalkFromItem (I : CBPPInstance) (x : I.CopyItem) (xs : List I.CopyItem)
    (halt : I.IsColorAlternating (x :: xs)) : ccItems (ccWalkFromItem I x xs halt) = xs := by
  induction xs generalizing x with
  | nil => simp [ccWalkFromItem, ccItems_cons]
  | cons y ys ih =>
    simp only [ccWalkFromItem, ccItems_comp, ccItems_cons, ccItems_nil, List.nil_append,
      List.append_nil, List.singleton_append]; rw [ih]

/-- Lift any nonempty color-alternating list `P` of copy items to a `source → sink` walk in
`ccRCSP I` with `ccItems = P`. -/
def ccWalkOfList (I : CBPPInstance) :
    ∀ (P : List I.CopyItem), P ≠ [] → I.IsColorAlternating P →
      TauCeti.ArrowWalk (CCArc I) .source .sink
  | [], hne, _ => absurd rfl hne
  | x :: xs, _, halt =>
      (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil _) (CCArc.arcSource x)).comp
        (ccWalkFromItem I x xs halt)

@[simp] theorem ccItems_ccWalkOfList (I : CBPPInstance) (P : List I.CopyItem) (hne : P ≠ [])
    (halt : I.IsColorAlternating P) : ccItems (ccWalkOfList I P hne halt) = P := by
  cases P with
  | nil => exact absurd rfl hne
  | cons x xs => simp [ccWalkOfList, ccItems_comp, ccItems_cons, ccItems_ccWalkFromItem]

theorem ccWalkOfList_isResourceConstrainedPath (I : CBPPInstance) {P : List I.CopyItem}
    (hne : P ≠ []) (hpat : I.IsPackingPattern P) :
    (ccRCSP I).IsResourceConstrainedPath
      (ccWalkOfList I P hne ((I.isPackingPattern_def P).1 hpat).2.2) := by
  rw [ccRCSP_isResourceConstrainedPath_iff, ccItems_ccWalkOfList]
  exact ((I.isPackingPattern_def P).1 hpat).2.1

private noncomputable def ccMapping (I : CBPPInstance) :
    Fin (Fintype.card I.CopyItem + 1) → Finset (Σ u v, CCArc I u v) := fun j ↦
  if _ : j = 0 then Finset.univ.image fun x : I.CopyItem ↦ ⟨_, _, CCArc.arcSource x⟩
  else let x := crItem I ⟨j.1 - 1, by omega⟩; {⟨_, _, CCArc.arcSource x⟩, ⟨_, _, CCArc.arcIn x⟩}

private lemma ccMapping_nonempty (I : CBPPInstance) (hm : 0 < I.m)
    (j : Fin (Fintype.card I.CopyItem + 1)) : (ccMapping I j).Nonempty := by
  dsimp [ccMapping]; split_ifs
  · exact Finset.Nonempty.image ⟨crItem I ⟨0, card_copyItem_pos hm⟩, Finset.mem_univ _⟩ _
  · exact Finset.insert_nonempty _ _

/-- The `CC-partition` VRPSolver master formulation `(9)-(13)` for a nonempty CBPP instance. -/
noncomputable def ccMaster (I : CBPPInstance) (hm : 0 < I.m) :
    VRPSolverMaster (ccRCSP I) (Fintype.card I.CopyItem + 1) 0 (2 * Fintype.card I.CopyItem) :=
  cbppVRPMaster I (ccRCSP I) (ccMapping I) (ccMapping_nonempty I hm)

/-- Packing sets `P = ∪_{x ∈ I'} {{a_x^source, a_x^in}}` of the `CC-partition` formulation. -/
def ccPackingSets (I : CBPPInstance) (x : I.CopyItem) : Finset (Σ u v, CCArc I u v) :=
  {⟨_, _, CCArc.arcSource x⟩, ⟨_, _, CCArc.arcIn x⟩}
theorem ccPackingSets_def (I : CBPPInstance) (x : I.CopyItem) :
    ccPackingSets I x = {⟨_, _, CCArc.arcSource x⟩, ⟨_, _, CCArc.arcIn x⟩} := by rfl

private lemma ccMapping_zero_sum (I : CBPPInstance) (p : RCSPPath (ccRCSP I)) :
    (∑ a ∈ ccMapping I 0, pathArcCount p.1 a.2.2) = 1 := by
  change (∑ a ∈ Finset.univ.image fun x : I.CopyItem ↦
      (⟨_, _, CCArc.arcSource x⟩ : Σ u v, CCArc I u v), pathArcCount p.1 a.2.2) = 1
  rw [Finset.sum_image fun x _ y _ h ↦ by simpa [ccArcCode] using congrArg ccArcCode h]
  simpa using ccWalk_source_arc_count p.1

private lemma ccMapping_succ_sum (I : CBPPInstance) (p : RCSPPath (ccRCSP I))
    (i : Fin (Fintype.card I.CopyItem)) :
    (∑ a ∈ ccMapping I i.succ, pathArcCount p.1 a.2.2) = (ccItems p.1).count (crItem I i) := by
  have hmap : ccMapping I i.succ =
      {⟨_, _, CCArc.arcSource (crItem I i)⟩, ⟨_, _, CCArc.arcIn (crItem I i)⟩} := by
    simp [ccMapping, Fin.succ_ne_zero]
  rw [hmap, Finset.sum_pair (ccArc_ne_of_code (by simp [ccArcCode])), ← ccItems_count_eq]

theorem ccMaster_objVal_eq (I : CBPPInstance) (hm : 0 < I.m)
    (sol : VRPSolverSolution (ccMaster I hm)) :
    (ccMaster I hm).objVal sol = (sol.x 0 : ℝ) ∧ sol.x 0 = ↑(sol.lam.sum fun _ k ↦ k) :=
  cbppVRPMaster_objVal_lam I (ccRCSP I) (ccMapping I) (ccMapping_nonempty I hm)
    (ccMapping_zero_sum I) sol

theorem ccMaster_demand_eq_one (I : CBPPInstance) (hm : 0 < I.m)
    (sol : VRPSolverSolution (ccMaster I hm)) (i : Fin (Fintype.card I.CopyItem)) :
    sol.x i.succ = 1 ∧ (sol.lam.sum fun p k ↦ (ccItems p.1).count (crItem I i) * k) = 1 := by
  obtain ⟨hx1, hsum⟩ := cbppVRPMaster_demand_eq_one I (ccRCSP I) (ccMapping I)
    (ccMapping_nonempty I hm) sol i
  refine ⟨hx1, Eq.trans ?_ hsum⟩
  rw [Finsupp.sum, Finsupp.sum]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [ccMapping_succ_sum I p i]

private lemma ccMaster_count_item_eq_one (I : CBPPInstance) (hm : 0 < I.m)
    (sol : VRPSolverSolution (ccMaster I hm)) (x : I.CopyItem) :
    (sol.lam.sum fun p k ↦ (ccItems p.1).count x * k) = 1 := by
  simpa [crItem_crItemEquiv] using (ccMaster_demand_eq_one I hm sol (crItemEquiv I x)).2

/-- Every feasible solution of `ccMaster` satisfies every packing-set constraint
`P_x = {{a_x^source, a_x^in}}`. -/
theorem ccMaster_packingSet_satisfied (I : CBPPInstance) (hm : 0 < I.m)
    (sol : VRPSolverSolution (ccMaster I hm)) (x : I.CopyItem) :
    VRPSolverMaster.IsPackingSetSatisfied sol (ccPackingSets I x) := by
  rw [VRPSolverMaster.isPackingSetSatisfied_def, ccPackingSets_def]
  refine le_of_eq (Eq.trans ?_ (ccMaster_count_item_eq_one I hm sol x))
  rw [Finsupp.sum, Finsupp.sum]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [Finset.sum_pair (ccArc_ne_of_code (by simp [ccArcCode])), ← ccItems_count_eq]

/-- Every path in the support of a feasible `CC-partition` master solution has multiplicity `1`
and induces a valid, item-elementary `CBPPInstance.IsPackingPattern`. -/
theorem ccMaster_support_eq_one_and_packingPattern (I : CBPPInstance) (hm : 0 < I.m)
    (sol : VRPSolverSolution (ccMaster I hm)) {p : RCSPPath (ccRCSP I)}
    (hp : p ∈ sol.lam.support) :
    sol.lam p = 1 ∧ I.IsPackingPattern (ccItems p.1) := by
  obtain ⟨x₀, hx₀⟩ := List.exists_mem_of_ne_nil _ (ccItems_ne_nil p.1)
  obtain ⟨hlam1, _⟩ := support_mul_eq_one sol.lam (fun q ↦ (ccItems q.1).count x₀)
    (ccMaster_count_item_eq_one I hm sol x₀) hp (List.count_pos_iff.2 hx₀)
  have hnd : (ccItems p.1).Nodup := List.nodup_iff_count_le_one.2 fun x ↦ by
    have hdem := ccMaster_count_item_eq_one I hm sol x; rw [Finsupp.sum] at hdem
    have hle := Finset.single_le_sum
      (f := fun q : RCSPPath (ccRCSP I) ↦ (ccItems q.1).count x * sol.lam q)
      (fun _ _ ↦ Nat.zero_le _) hp
    rw [hlam1, mul_one, hdem] at hle; exact hle
  exact ⟨hlam1, (ccRCSP_isResourceConstrainedPath_iff_isPackingPattern I hnd).1 p.2⟩

/-- From any feasible `CC-partition` master solution, extract a `CBPPPatternSolution I` with
exact bin count equality `pat.patterns.length = objVal sol`. -/
theorem ccMaster_to_cbppPattern (I : CBPPInstance) (hm : 0 < I.m)
    (sol : VRPSolverSolution (ccMaster I hm)) :
    ∃ pat : CBPPPatternSolution I, (pat.patterns.length : ℝ) = (ccMaster I hm).objVal sol := by
  classical
  let pats : List (List I.CopyItem) := sol.lam.support.toList.map fun p ↦ ccItems p.1
  have hsupp {p} (hp : p ∈ sol.lam.support) :=
    ccMaster_support_eq_one_and_packingPattern I hm sol hp
  refine ⟨⟨pats,
    fun P hP ↦ let ⟨p, hp, hpe⟩ := List.mem_map.1 hP; hpe ▸ (hsupp (Finset.mem_toList.1 hp)).2,
    fun x ↦ by
      have hdem := ccMaster_count_item_eq_one I hm sol x; rw [Finsupp.sum] at hdem
      have hsum := List.sum_toFinset (fun p : RCSPPath (ccRCSP I) ↦ (ccItems p.1).count x)
        (Finset.nodup_toList sol.lam.support)
      rw [show sol.lam.support.toList.toFinset = sol.lam.support by ext q; simp] at hsum
      rw [List.count_flatten, List.map_map, Function.comp_def, ← hsum]
      exact (Finset.sum_congr rfl fun p hp ↦ by rw [(hsupp hp).1, mul_one]).trans hdem,
    fun P hP ↦ let ⟨p, _, hpe⟩ := List.mem_map.1 hP; hpe ▸ ccItems_ne_nil p.1⟩, ?_⟩
  have hlen : pats.length = sol.lam.sum fun _ k ↦ k := by
    rw [Finsupp.sum]
    exact (by simp [pats] : pats.length = sol.lam.support.card).trans
      ((Finset.card_eq_sum_ones _).trans (Finset.sum_congr rfl fun p hp ↦ (hsupp hp).1.symm))
  simp [(ccMaster_objVal_eq I hm sol).1, (ccMaster_objVal_eq I hm sol).2, hlen]

/-- From any feasible `CC-partition` master solution, extract a `CBPPPartitionSolution I` with
exact bin count equality `part.numBins = objVal sol`. -/
theorem ccMaster_to_cbppPartition (I : CBPPInstance) (hm : 0 < I.m)
    (sol : VRPSolverSolution (ccMaster I hm)) :
    ∃ part : CBPPPartitionSolution I, (part.numBins : ℝ) = (ccMaster I hm).objVal sol := by
  obtain ⟨pat, hpat⟩ := ccMaster_to_cbppPattern I hm sol
  obtain ⟨part, hpart⟩ := CBPPInstance.CBPPPatternSolution.exists_partitionSolution pat
  exact ⟨part, by rw [hpart, hpat]⟩

/-- Lift any `CBPPPatternSolution I` to a feasible `CC-partition` master solution with the exact
same objective value `pat.patterns.length`. -/
theorem cbppPattern_to_ccMaster (I : CBPPInstance) (hm : 0 < I.m)
    (pat : CBPPPatternSolution I) :
    ∃ sol : VRPSolverSolution (ccMaster I hm),
      (ccMaster I hm).objVal sol = (pat.patterns.length : ℝ) := by
  classical
  let pathOfIdx : Fin pat.patterns.length → RCSPPath (ccRCSP I) := fun k ↦
    ⟨ccWalkOfList I pat.patterns[k] (pat.nonempty_patterns _ (List.getElem_mem k.2))
        ((I.isPackingPattern_def _).1 (pat.valid _ (List.getElem_mem k.2))).2.2,
      ccWalkOfList_isResourceConstrainedPath I _ (pat.valid _ (List.getElem_mem k.2))⟩
  let lam : RCSPPath (ccRCSP I) →₀ ℕ :=
    ∑ k : Fin pat.patterns.length, Finsupp.single (pathOfIdx k) 1
  have htotal : (lam.sum fun _ c ↦ c) = pat.patterns.length := by
    rw [sum_finsupp_single_one _ _ _ (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have hcov (x : I.CopyItem) : (∑ k : Fin pat.patterns.length, pat.patterns[k].count x) = 1 := by
    rw [← List.sum_ofFn, show List.ofFn (fun k : Fin pat.patterns.length ↦
        pat.patterns[k].count x) = pat.patterns.map (List.count x) from
      List.ext_getElem (by simp) (by simp), ← List.count_flatten, pat.covers_once]
  have hpos : 1 ≤ pat.patterns.length := List.length_pos_iff.2 fun hem ↦ by
    have := pat.covers_once ⟨⟨0, hm⟩, ⟨0, I.demand_pos _⟩⟩; simp [hem] at this
  let headItem (k : Fin pat.patterns.length) : I.CopyItem :=
    pat.patterns[k].head (pat.nonempty_patterns _ (List.getElem_mem k.2))
  have hle_card : pat.patterns.length ≤ Fintype.card I.CopyItem := by
    simpa using Fintype.card_le_of_injective headItem fun k₁ k₂ heq ↦ by_contra fun hne ↦ by
      have h1 : 1 ≤ pat.patterns[k₁].count (headItem k₁) := List.count_pos_iff.2 (List.head_mem _)
      have h2 : 1 ≤ pat.patterns[k₂].count (headItem k₁) :=
        heq ▸ List.count_pos_iff.2 (List.head_mem _)
      have hle := Finset.add_le_sum (f := fun k ↦ pat.patterns[k].count (headItem k₁))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k₁) (Finset.mem_univ k₂) hne
      rw [hcov] at hle; omega
  let sol : VRPSolverSolution (ccMaster I hm) :=
    mkCBPPVRPSolution I (ccRCSP I) (ccMapping I) (ccMapping_nonempty I hm) lam
      (fun p _ ↦ ccMapping_zero_sum I p) (fun i ↦ by
        rw [sum_finsupp_single_one _ _ _ (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)]
        simp_rw [fun k ↦ show (∑ a ∈ ccMapping I i.succ, pathArcCount (pathOfIdx k).1 a.2.2) * 1 =
          pat.patterns[k].count (crItem I i) by
          rw [ccMapping_succ_sum I _ i, mul_one]; simp [pathOfIdx, ccItems_ccWalkOfList]]
        exact hcov (crItem I i))
      (htotal ▸ hpos) (htotal ▸ hle_card)
  exact ⟨sol, by
    rw [(ccMaster_objVal_eq I hm sol).1, (ccMaster_objVal_eq I hm sol).2, mkCBPPVRPSolution_lam]
    exact_mod_cast htotal⟩

/-- Lift any `CBPPPartitionSolution I` to a feasible `CC-partition` master solution with the exact
same objective value `numBins`. -/
theorem cbppPartition_to_ccMaster (I : CBPPInstance) (hm : 0 < I.m)
    (part : CBPPPartitionSolution I) :
    ∃ sol : VRPSolverSolution (ccMaster I hm),
      (ccMaster I hm).objVal sol = (part.numBins : ℝ) := by
  obtain ⟨pat, hpat⟩ := CBPPInstance.CBPPPartitionSolution.exists_patternSolution part
  obtain ⟨sol, hsol⟩ := cbppPattern_to_ccMaster I hm pat; exact ⟨sol, by rw [hsol, hpat]⟩

/-- When all item lengths are at most `L`, `ccMaster` admits an optimal solution. -/
theorem ccMaster_exists_optimal (I : CBPPInstance) (hm : 0 < I.m)
    (hlen : ∀ u : Fin I.m, I.len u ≤ I.L) :
    ∃ sol : VRPSolverSolution (ccMaster I hm), (ccMaster I hm).IsOptimal sol :=
  cbppVRPMaster_exists_optimal I (ccRCSP I) (ccMapping I) (ccMapping_nonempty I hm)
    (fun s ↦ (ccMaster_objVal_eq I hm s).1.trans
      (by exact_mod_cast (ccMaster_objVal_eq I hm s).2))
    (let ⟨s, _⟩ := cbppPartition_to_ccMaster I hm (singletonCBPPPartition I hlen); ⟨s⟩)

/-- The packing sets `P_x = {{a_x^source, a_x^in}}` form a valid packing-set family for
`ccMaster` whenever `I` is feasible (`∀ u, I.len u ≤ I.L`). -/
theorem ccMaster_isValidPackingSets (I : CBPPInstance) (hm : 0 < I.m)
    (hlen : ∀ u : Fin I.m, I.len u ≤ I.L) :
    (ccMaster I hm).IsValidPackingSets (ccPackingSets I) := by
  rw [VRPSolverMaster.isValidPackingSets_def]
  refine ⟨fun x y hxy ↦ ?_, let ⟨sol, hopt⟩ := ccMaster_exists_optimal I hm hlen
    ⟨sol, hopt, fun x ↦ ccMaster_packingSet_satisfied I hm sol x⟩⟩
  dsimp only; rw [ccPackingSets_def, ccPackingSets_def, Finset.disjoint_left]
  intro a hax hay; simp only [Finset.mem_insert, Finset.mem_singleton] at hax hay
  exact hxy (CCVertex.item.inj
    ((by rcases hax with rfl | rfl <;> rfl : a.2.1 = CCVertex.item x).symm.trans
     (by rcases hay with rfl | rfl <;> rfl : a.2.1 = CCVertex.item y)))

/-- Every optimal `CC-partition` solution yields an optimal `CBPPPartitionSolution I` with exact
equality `part.numBins = objVal sol` (and vice versa). -/
theorem ccMaster_optimal_to_cbppOptimal (I : CBPPInstance) (hm : 0 < I.m)
    {sol : VRPSolverSolution (ccMaster I hm)} (hopt : (ccMaster I hm).IsOptimal sol) :
    ∃ part : CBPPPartitionSolution I,
      (part.numBins : ℝ) = (ccMaster I hm).objVal sol ∧
        ∀ part' : CBPPPartitionSolution I, part.numBins ≤ part'.numBins := by
  rw [VRPSolverMaster.isOptimal_def] at hopt
  obtain ⟨part, hpart⟩ := ccMaster_to_cbppPartition I hm sol
  refine ⟨part, hpart, fun part' ↦ ?_⟩
  obtain ⟨sol', hsol'⟩ := cbppPartition_to_ccMaster I hm part'
  have hle := hopt sol'; rw [← hpart, hsol'] at hle; exact_mod_cast hle

end Papers.arxiv_2305_15291

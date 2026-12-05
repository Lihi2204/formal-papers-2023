module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Waldo Galvez, Dylan Hyatt-Denesik, Afrouz
   Jabal Ameli, Laura Sanita, "Node Connectivity Augmentation of Highly Connected Graphs",
   arXiv:2311.17010, https://arxiv.org/abs/2311.17010. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_17010.PolyTimeChain

/-!
# Exact Correspondence for Table-Level Chain Decomposition

Proves exact 1:1 equivalence (`findChainDecompositionTable_eq`) between the polynomial-time
table-level chain decomposition `findChainDecompositionTable` and `findChainDecompositionData`.

## Main results

* `Papers.arxiv_2311_17010.findChainDecompositionTable_eq`: exact 1:1 correspondence between
  `findChainDecompositionTable adj` and `findChainDecompositionData (tableSimpleGraph adj)`.
-/

public section

namespace Papers.arxiv_2311_17010

/-! ### Exact 1:1 Correspondence with `findChainDecompositionData` -/

private lemma map_val_finRange (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  refine List.ext_getElem (by simp) fun i hi _ => by simp

private lemma findSome_range_eq_finRange {α β : Type*} (n : ℕ) (f : ℕ → Option α)
    (g : Fin n → Option β) (m : β → α)
    (h : ∀ x : Fin n, f x.1 = (g x).map m) :
    (List.range n).findSome? f = ((List.finRange n).findSome? g).map m := by
  rw [← map_val_finRange n]
  have haux : ∀ (l : List (Fin n)), (l.map Fin.val).findSome? f = (l.findSome? g).map m := by
    intro l; induction l with
    | nil => rfl
    | cons x t ih =>
      simp only [List.map_cons, List.findSome?_cons, h x]
      cases g x <;> simp [ih]
  exact haux (List.finRange n)

private lemma find_range_eq_finRange (n : ℕ) (p : ℕ → Bool) (q : Fin n → Bool)
    (h : ∀ x : Fin n, p x.1 = q x) :
    (List.range n).find? p = ((List.finRange n).find? q).map Fin.val := by
  rw [← map_val_finRange n]
  have haux : ∀ (l : List (Fin n)), (l.map Fin.val).find? p = (l.find? q).map Fin.val := by
    intro l; induction l with
    | nil => rfl
    | cons x t ih =>
      simp only [List.map_cons, List.find?_cons, h x]
      cases q x <;> simp [ih]
  exact haux (List.finRange n)

private lemma filter_range_eq_finRange (n : ℕ) (p : ℕ → Bool) (q : Fin n → Bool)
    (h : ∀ x : Fin n, p x.1 = q x) :
    (List.range n).filter p = ((List.finRange n).filter q).map Fin.val := by
  rw [← map_val_finRange n, List.filter_map]
  congr 1; apply List.filter_congr; intro x _; exact h x

private lemma any_finRange_eq (n : ℕ) (p : ℕ → Bool) (q : Fin n → Bool)
    (h : ∀ x : Fin n, p x.1 = q x) :
    ((List.range n).any p) = ((List.finRange n).any q) := by
  rw [← map_val_finRange n, List.any_map]
  have haux : ∀ l : List (Fin n), l.any (p ∘ Fin.val) = l.any q := by
    intro l; induction l with
    | nil => rfl
    | cons x t ih => simp only [List.any_cons, Function.comp_apply, h x, ih]
  exact haux (List.finRange n)

private lemma contains_map_val {n : ℕ} (l : List (Fin n)) (x : Fin n) :
    (l.map Fin.val).contains x.1 = l.contains x := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have hbeq : (x.1 == a.1) = (x == a) := by
      cases eq_or_ne x a with
      | inl h => subst h; simp
      | inr h => simp [h, Fin.val_ne_of_ne h]
    simp only [List.map_cons, List.contains_cons, hbeq, ih]

private lemma filterMap_map_val {n : ℕ} (l : List (Fin n)) :
    (l.map Fin.val).filterMap (fun v => if h : v < n then some ⟨v, h⟩ else none) = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [a.2, ih]

private lemma foldl_const_eq_iterate {α : Type*} (f : α → α) :
    ∀ (k : ℕ) (init : α), (List.range k).foldl (fun acc _ => f acc) init = f^[k] init := by
  intro k; induction k with
  | zero => intro init; rfl
  | succ k ih =>
    intro init
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ih, Function.iterate_succ_apply']

private lemma findSquareContainingTable_eq (adj : List (List Bool)) (x : Fin adj.length) :
    findSquareContainingTable adj x.1 =
      (findSquareContaining (tableSimpleGraph adj) x).map fun q =>
        (q.1.1, q.2.1.1, q.2.2.1.1, q.2.2.2.1) := by
  simp only [findSquareContainingTable_apply, findSquareContaining_eq]
  refine findSome_range_eq_finRange adj.length _ _ _ fun b => ?_
  by_cases hxb : (tableSimpleGraph adj).Adj x b
  · simp only [hxb, (cAdj_iff adj x b).mpr hxb, ↓reduceIte]
    refine findSome_range_eq_finRange adj.length _ _ _ fun c => ?_
    have hc_iff : (decide (c.1 ≠ x.1) && cAdj adj b.1 c.1) = true ↔
        c ≠ x ∧ (tableSimpleGraph adj).Adj b c := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, cAdj_iff, ne_eq, Fin.ext_iff]
    by_cases hcx : c ≠ x ∧ (tableSimpleGraph adj).Adj b c
    · simp only [hcx.1, hcx.2, and_self, ne_eq, not_false_eq_true, hc_iff.mpr hcx, ↓reduceIte]
      refine findSome_range_eq_finRange adj.length _ _ _ fun d => ?_
      have hd_iff : (decide (d.1 ≠ b.1) && cAdj adj c.1 d.1 && cAdj adj d.1 x.1) = true ↔
          d ≠ b ∧ (tableSimpleGraph adj).Adj c d ∧ (tableSimpleGraph adj).Adj d x := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, cAdj_iff, ne_eq, Fin.ext_iff, and_assoc]
      by_cases hdb : d ≠ b ∧ (tableSimpleGraph adj).Adj c d ∧ (tableSimpleGraph adj).Adj d x
      · simp only [hdb.1, hdb.2.1, hdb.2.2, and_self, not_false_eq_true, hd_iff.mpr hdb,
          ↓reduceIte, Option.map_some]
      · have hdf : (decide (d.1 ≠ b.1) && cAdj adj c.1 d.1 && cAdj adj d.1 x.1) = false :=
          Bool.eq_false_iff.mpr fun h => hdb (hd_iff.mp h)
        simp only [hdb, hdf, Bool.false_eq_true, ↓reduceIte, Option.map_none]
    · have hcf : (decide (c.1 ≠ x.1) && cAdj adj b.1 c.1) = false :=
        Bool.eq_false_iff.mpr fun h => hcx (hc_iff.mp h)
      simp only [hcx, hcf, Bool.false_eq_true, ↓reduceIte, Option.map_none]
  · have hxbf : cAdj adj x.1 b.1 = false :=
      Bool.eq_false_iff.mpr fun h => hxb ((cAdj_iff adj x b).mp h)
    simp only [hxb, hxbf, Bool.false_eq_true, ↓reduceIte, Option.map_none]

private lemma sqShareBoolTable_eq (adj : List (List Bool)) (x y : Fin adj.length) :
    sqShareBoolTable adj x.1 y.1 = sqShareBool (tableSimpleGraph adj) x y := by
  simp only [sqShareBoolTable_apply, sqShareBool_eq]
  have hnx : (List.range adj.length).filter (fun w => cAdj adj x.1 w) =
      ((List.finRange adj.length).filter fun w => decide ((tableSimpleGraph adj).Adj x w)).map
        Fin.val :=
    filter_range_eq_finRange adj.length _ _ fun w => by
      by_cases h : (tableSimpleGraph adj).Adj x w
      · simp [h, (cAdj_iff adj x w).mpr h]
      · simp [h, Bool.eq_false_iff.mpr fun h' => h ((cAdj_iff adj x w).mp h')]
  have hny : (List.range adj.length).filter (fun w => cAdj adj y.1 w) =
      ((List.finRange adj.length).filter fun w => decide ((tableSimpleGraph adj).Adj y w)).map
        Fin.val :=
    filter_range_eq_finRange adj.length _ _ fun w => by
      by_cases h : (tableSimpleGraph adj).Adj y w
      · simp [h, (cAdj_iff adj y w).mpr h]
      · simp [h, Bool.eq_false_iff.mpr fun h' => h ((cAdj_iff adj y w).mp h')]
  rw [hnx, hny]
  have hbool_eq : ∀ b₁ b₂ : Bool, (b₁ = true ↔ b₂ = true) → b₁ = b₂ := fun b₁ b₂ h => by
    cases b₁ <;> cases b₂ <;> simp_all
  refine hbool_eq _ _ ?_
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_map, List.any_eq_true,
    Function.comp_apply, decide_eq_true_eq, cAdj_iff, ne_eq, Fin.ext_iff, and_assoc]

private lemma sqComponentTable_eq (adj : List (List Bool)) (v : Fin adj.length) :
    sqComponentTable adj v.1 =
      ((sqComponentStep (tableSimpleGraph adj))^[adj.length] [v]).map Fin.val := by
  simp only [sqComponentTable_apply]
  rw [foldl_const_eq_iterate]
  have hstep : ∀ comp : List (Fin adj.length),
      sqComponentStepTable adj (comp.map Fin.val) =
        (sqComponentStep (tableSimpleGraph adj) comp).map Fin.val := by
    intro comp
    simp only [sqComponentStepTable_eq, sqComponentStep_eq]
    rw [List.map_append]; congr 1
    refine filter_range_eq_finRange adj.length _ _ fun y => ?_
    rw [contains_map_val, List.any_map]; congr 1
    have haux : ∀ l : List (Fin adj.length),
        l.any ((fun x => sqShareBoolTable adj x y.1) ∘ Fin.val) =
        l.any (fun x => sqShareBool (tableSimpleGraph adj) x y) := by
      intro l; induction l with
      | nil => rfl
      | cons a t ih => simp only [List.any_cons, Function.comp_apply, sqShareBoolTable_eq, ih]
    exact haux comp
  have hit : ∀ k (init : List (Fin adj.length)),
      (sqComponentStepTable adj)^[k] (init.map Fin.val) =
        ((sqComponentStep (tableSimpleGraph adj))^[k] init).map Fin.val := by
    intro k; induction k with
    | zero => intro init; rfl
    | succ k ih =>
      intro init; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hstep]
  exact hit adj.length [v]

private lemma findHexagonInTable_eq (adj : List (List Bool)) (C : List (Fin adj.length)) :
    findHexagonInTable adj (C.map Fin.val) =
      (findHexagonIn (tableSimpleGraph adj) C.toFinset).map fun h =>
        [h.1.1, h.2.1.1, h.2.2.1.1, h.2.2.2.1.1, h.2.2.2.2.1.1, h.2.2.2.2.2.1.1,
          h.2.2.2.2.2.2.1] := by
  simp only [findHexagonInTable_apply, findHexagonIn_eq]
  refine findSome_range_eq_finRange adj.length _ _ _ fun z => ?_
  have hzC : (C.map Fin.val).contains z.1 = true ↔ z ∈ C.toFinset := by
    rw [contains_map_val, List.contains_eq_mem, List.mem_toFinset, decide_eq_true_eq]
  by_cases hz : z ∈ C.toFinset
  · simp only [hz, hzC.mpr hz, ↓reduceIte]
    have hnz : (List.range adj.length).filter (fun w => cAdj adj z.1 w) =
        ((List.finRange adj.length).filter fun w => decide ((tableSimpleGraph adj).Adj z w)).map
          Fin.val :=
      filter_range_eq_finRange adj.length _ _ fun w => by
        by_cases h : (tableSimpleGraph adj).Adj z w
        · simp [h, (cAdj_iff adj z w).mpr h]
        · simp [h, Bool.eq_false_iff.mpr fun h' => h ((cAdj_iff adj z w).mp h')]
    rw [hnz]
    generalize ((List.finRange adj.length).filter fun w =>
      decide ((tableSimpleGraph adj).Adj z w)) = nz
    rcases nz with _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, _ | _⟩⟩⟩
    · simp
    · simp
    · simp
    · simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil, beq_self_eq_true,
        ↓reduceIte, List.getD_cons_zero, List.getD_cons_succ]
      have hf : ∀ u v : Fin adj.length,
          ((List.range adj.length).find? fun b =>
            decide (b ≠ z.1) && decide (b ≠ a₁.1) && decide (b ≠ a₂.1) && decide (b ≠ a₃.1) &&
              cAdj adj u.1 b && cAdj adj v.1 b) =
          ((List.finRange adj.length).find? fun b =>
            decide (b ≠ z ∧ b ≠ a₁ ∧ b ≠ a₂ ∧ b ≠ a₃ ∧
              (tableSimpleGraph adj).Adj u b ∧ (tableSimpleGraph adj).Adj v b)).map Fin.val := by
        intro u v
        refine find_range_eq_finRange adj.length _ _ fun b => ?_
        have hbool_eq : ∀ b₁ b₂ : Bool, (b₁ = true ↔ b₂ = true) → b₁ = b₂ := fun b₁ b₂ h => by
          cases b₁ <;> cases b₂ <;> simp_all
        refine hbool_eq _ _ ?_
        simp only [Bool.and_eq_true, decide_eq_true_eq, cAdj_iff, ne_eq, Fin.ext_iff, and_assoc]
      rw [hf a₁ a₂, hf a₂ a₃, hf a₃ a₁]
      cases (List.finRange adj.length).find? (fun b => decide (b ≠ z ∧ b ≠ a₁ ∧ b ≠ a₂ ∧ b ≠ a₃ ∧
        (tableSimpleGraph adj).Adj a₁ b ∧ (tableSimpleGraph adj).Adj a₂ b)) with
      | none => simp
      | some b12 =>
        cases (List.finRange adj.length).find? (fun b => decide (b ≠ z ∧ b ≠ a₁ ∧ b ≠ a₂ ∧ b ≠ a₃ ∧
          (tableSimpleGraph adj).Adj a₂ b ∧ (tableSimpleGraph adj).Adj a₃ b)) with
        | none => simp
        | some b23 =>
          cases (List.finRange adj.length).find? (fun b => decide (b ≠ z ∧ b ≠ a₁ ∧ b ≠ a₂ ∧
            b ≠ a₃ ∧ (tableSimpleGraph adj).Adj a₃ b ∧ (tableSimpleGraph adj).Adj a₁ b)) with
          | none => simp
          | some b31 =>
            simp only [Option.map_some, Option.elim_some]
            have hne_iff : (decide (b12.1 ≠ b23.1) && decide (b12.1 ≠ b31.1) &&
                decide (b23.1 ≠ b31.1)) = true ↔ b12 ≠ b23 ∧ b12 ≠ b31 ∧ b23 ≠ b31 := by
              simp only [Bool.and_eq_true, decide_eq_true_eq, ne_eq, Fin.ext_iff, and_assoc]
            by_cases hne : b12 ≠ b23 ∧ b12 ≠ b31 ∧ b23 ≠ b31
            · simp only [hne.1, hne.2.1, hne.2.2, and_self, ne_eq, not_false_eq_true,
                hne_iff.mpr hne, ↓reduceIte, Option.map_some]
            · have hnef := Bool.eq_false_iff.mpr fun h => hne (hne_iff.mp h)
              simp only [hne, hnef, Bool.false_eq_true, ↓reduceIte, Option.map_none]
    · simp
  · have hzf := Bool.eq_false_iff.mpr fun h => hz (hzC.mp h)
    simp only [hz, hzf, Bool.false_eq_true, ↓reduceIte, Option.map_none]

private lemma extendLadderStepTable_eq (adj : List (List Bool))
    (u v : List (Fin adj.length)) :
    extendLadderStepTable adj (u.map Fin.val, v.map Fin.val) =
      let r := extendLadderStep (tableSimpleGraph adj) (u, v)
      (r.1.map Fin.val, r.2.map Fin.val) := by
  have hR : extendRightTable adj (u.map Fin.val, v.map Fin.val) =
      (match u.getLast?, v.getLast? with
      | some ur, some vr =>
        (List.finRange adj.length).findSome? fun u' =>
          if !((u ++ v).contains u') && decide ((tableSimpleGraph adj).Adj ur u') then
            (List.finRange adj.length).findSome? fun v' =>
              if !((u ++ v).contains v') &&
                  decide (u' ≠ v' ∧ (tableSimpleGraph adj).Adj vr v' ∧
                    (tableSimpleGraph adj).Adj u' v') then
                some (u ++ [u'], v ++ [v'])
              else none
          else none
      | _, _ => none).map fun r : List (Fin adj.length) × List (Fin adj.length) =>
        (r.1.map Fin.val, r.2.map Fin.val) := by
    simp only [extendRightTable_eq]
    rw [List.head?_reverse, List.head?_reverse, List.getLast?_map, List.getLast?_map,
      ← List.map_append]
    cases u.getLast? with
    | none => simp
    | some ur =>
      cases v.getLast? with
      | none => simp
      | some vr =>
        simp only [Option.map_some, Option.elim_some]
        refine findSome_range_eq_finRange adj.length _ _ _ fun u' => ?_
        have hcu : (!((u ++ v).map Fin.val).contains u'.1 && cAdj adj ur.1 u'.1) = true ↔
            (!((u ++ v).contains u') && decide ((tableSimpleGraph adj).Adj ur u')) = true := by
          rw [contains_map_val]
          simp only [Bool.and_eq_true, cAdj_iff, decide_eq_true_eq]
        by_cases hu' : (!((u ++ v).contains u') && decide ((tableSimpleGraph adj).Adj ur u')) = true
        · simp only [hu', hcu.mpr hu', ↓reduceIte]
          refine findSome_range_eq_finRange adj.length _ _ _ fun v' => ?_
          have hcv : (!((u ++ v).map Fin.val).contains v'.1 && decide (u'.1 ≠ v'.1) &&
              cAdj adj vr.1 v'.1 && cAdj adj u'.1 v'.1) = true ↔
              (!((u ++ v).contains v') && decide (u' ≠ v' ∧ (tableSimpleGraph adj).Adj vr v' ∧
                (tableSimpleGraph adj).Adj u' v')) = true := by
            rw [contains_map_val]
            simp only [Bool.and_eq_true, cAdj_iff, decide_eq_true_eq, ne_eq, Fin.ext_iff, and_assoc]
          by_cases hv' : (!((u ++ v).contains v') &&
              decide (u' ≠ v' ∧ (tableSimpleGraph adj).Adj vr v' ∧
                (tableSimpleGraph adj).Adj u' v')) = true
          · rw [hv', hcv.mpr hv']
            simp only [↓reduceIte, Option.map_some, List.map_append, List.map_cons, List.map_nil]
          · have hvf := Bool.eq_false_iff.mpr fun h => hv' (hcv.mp h)
            simp only [hv', hvf, Bool.false_eq_true, ↓reduceIte, Option.map_none]
        · have huf := Bool.eq_false_iff.mpr fun h => hu' (hcu.mp h)
          simp only [hu', huf, Bool.false_eq_true, ↓reduceIte, Option.map_none]
  have hL : extendLeftTable adj (u.map Fin.val, v.map Fin.val) =
      (match u.head?, v.head? with
      | some u0, some v0 =>
        (List.finRange adj.length).findSome? fun u' =>
          if !((u ++ v).contains u') && decide ((tableSimpleGraph adj).Adj u' u0) then
            (List.finRange adj.length).findSome? fun v' =>
              if !((u ++ v).contains v') &&
                  decide (u' ≠ v' ∧ (tableSimpleGraph adj).Adj v' v0 ∧
                    (tableSimpleGraph adj).Adj u' v') then
                some (u' :: u, v' :: v)
              else none
          else none
      | _, _ => none).map fun r : List (Fin adj.length) × List (Fin adj.length) =>
        (r.1.map Fin.val, r.2.map Fin.val) := by
    simp only [extendLeftTable_eq]
    rw [List.head?_map, List.head?_map, ← List.map_append]
    cases u.head? with
    | none => simp
    | some u0 =>
      cases v.head? with
      | none => simp
      | some v0 =>
        simp only [Option.map_some, Option.elim_some]
        refine findSome_range_eq_finRange adj.length _ _ _ fun u' => ?_
        have hcu : (!((u ++ v).map Fin.val).contains u'.1 && cAdj adj u'.1 u0.1) = true ↔
            (!((u ++ v).contains u') && decide ((tableSimpleGraph adj).Adj u' u0)) = true := by
          rw [contains_map_val]
          simp only [Bool.and_eq_true, cAdj_iff, decide_eq_true_eq]
        by_cases hu' : (!((u ++ v).contains u') && decide ((tableSimpleGraph adj).Adj u' u0)) = true
        · simp only [hu', hcu.mpr hu', ↓reduceIte]
          refine findSome_range_eq_finRange adj.length _ _ _ fun v' => ?_
          have hcv : (!((u ++ v).map Fin.val).contains v'.1 && decide (u'.1 ≠ v'.1) &&
              cAdj adj v'.1 v0.1 && cAdj adj u'.1 v'.1) = true ↔
              (!((u ++ v).contains v') && decide (u' ≠ v' ∧ (tableSimpleGraph adj).Adj v' v0 ∧
                (tableSimpleGraph adj).Adj u' v')) = true := by
            rw [contains_map_val]
            simp only [Bool.and_eq_true, cAdj_iff, decide_eq_true_eq, ne_eq, Fin.ext_iff, and_assoc]
          by_cases hv' : (!((u ++ v).contains v') &&
              decide (u' ≠ v' ∧ (tableSimpleGraph adj).Adj v' v0 ∧
                (tableSimpleGraph adj).Adj u' v')) = true
          · simp only [hv', hcv.mpr hv', ↓reduceIte, Option.map_some, List.map_cons]
          · have hvf := Bool.eq_false_iff.mpr fun h => hv' (hcv.mp h)
            simp only [hv', hvf, Bool.false_eq_true, ↓reduceIte, Option.map_none]
        · have huf := Bool.eq_false_iff.mpr fun h => hu' (hcu.mp h)
          simp only [hu', huf, Bool.false_eq_true, ↓reduceIte, Option.map_none]
  simp only [extendLadderStepTable_apply, extendLadderStep_eq]
  rw [hR, hL]
  cases u.getLast? <;> cases v.getLast? <;> cases u.head? <;> cases v.head? <;> dsimp only
  all_goals
    first
    | rfl
    | (cases (List.finRange adj.length).findSome? _ <;> dsimp only <;>
        first | rfl | (cases (List.finRange adj.length).findSome? _ <;> rfl))

private lemma extendLadderIterTable_eq (adj : List (List Bool)) (u v : List (Fin adj.length)) :
    extendLadderIterTable adj (u.map Fin.val, v.map Fin.val) =
      let r := (extendLadderStep (tableSimpleGraph adj))^[adj.length] (u, v)
      (r.1.map Fin.val, r.2.map Fin.val) := by
  simp only [extendLadderIterTable_eq_foldl]
  rw [foldl_const_eq_iterate]
  have hit : ∀ k (st : List (Fin adj.length) × List (Fin adj.length)),
      (extendLadderStepTable adj)^[k] (st.1.map Fin.val, st.2.map Fin.val) =
        let r := (extendLadderStep (tableSimpleGraph adj))^[k] st
        (r.1.map Fin.val, r.2.map Fin.val) := by
    intro k; induction k with
    | zero => intro st; rfl
    | succ k ih =>
      intro st; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact extendLadderStepTable_eq adj _ _
  exact hit adj.length (u, v)

private lemma ladder4_corresp {n : ℕ} (u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄ : Fin n)
    (S : Finset (Fin n)) (hS : ∀ x : Fin n, x ∈ S ↔
      x = u₁ ∨ x = u₂ ∨ x = u₃ ∨ x = u₄ ∨ x = v₁ ∨ x = v₂ ∨ x = v₃ ∨ x = v₄) :
    let tc : TabComp := (false, [u₁.1, u₂.1, u₃.1, u₄.1], [v₁.1, v₂.1, v₃.1, v₄.1])
    let gc : ChainComponent (Fin n) := .ladder S [u₁, u₂, u₃, u₄] [v₁, v₂, v₃, v₄]
    tabCompToChain n tc = gc ∧
    (∀ x ∈ tabCompVerts tc, x < n) ∧
    (∀ x : Fin n, x.1 ∈ tabCompVerts tc ↔ x ∈ gc.verts) := by
  have hv_mem : ∀ x : Fin n, x ∈ ([u₁, u₂, u₃, u₄] ++ [v₁, v₂, v₃, v₄]).toFinset ↔ x ∈ S := by
    intro x
    rw [hS x, List.mem_toFinset]
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨?_, ?_, ?_⟩
  · simp only [tabCompToChain_eq, Bool.false_eq_true, ↓reduceIte, List.filterMap_cons,
      List.filterMap_nil, u₁.2, u₂.2, u₃.2, u₄.2, v₁.2, v₂.2, v₃.2, v₄.2, ↓reduceDIte]
    congr 1; ext x; exact hv_mem x
  · intro x hx
    simp only [tabCompVerts_eq, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Fin.isLt _
  · intro x
    simp only [tabCompVerts_eq, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false, ChainComponent.verts_ladder, hS x, Fin.ext_iff]

private lemma buildFromHex_corresp {n : ℕ} (z a₁ a₂ a₃ b₁₂ b₂₃ b₃₁ : Fin n)
    (w1 w2 w3 : Option (Fin n)) :
    let tc : TabComp :=
      (w1.map Fin.val).elim
        ((w2.map Fin.val).elim
          ((w3.map Fin.val).elim (true, [z.1, a₁.1, a₂.1, a₃.1, b₁₂.1, b₂₃.1, b₃₁.1], [])
            fun w => (false, [b₂₃.1, a₃.1, b₃₁.1, w], [a₂.1, z.1, a₁.1, b₁₂.1]))
          fun w => (false, [b₁₂.1, a₂.1, b₂₃.1, w], [a₁.1, z.1, a₃.1, b₃₁.1]))
        fun w => (false, [b₃₁.1, a₁.1, b₁₂.1, w], [a₃.1, z.1, a₂.1, b₂₃.1])
    let gc : ChainComponent (Fin n) :=
      match w1 with
      | some w =>
        .ladder {w, z, a₁, a₂, a₃, b₁₂, b₂₃, b₃₁} [b₃₁, a₁, b₁₂, w] [a₃, z, a₂, b₂₃]
      | none =>
        match w2 with
        | some w =>
          .ladder {w, z, a₁, a₂, a₃, b₁₂, b₂₃, b₃₁} [b₁₂, a₂, b₂₃, w] [a₁, z, a₃, b₃₁]
        | none =>
          match w3 with
          | some w =>
            .ladder {w, z, a₁, a₂, a₃, b₁₂, b₂₃, b₃₁} [b₂₃, a₃, b₃₁, w] [a₂, z, a₁, b₁₂]
          | none =>
            .hexagon {z, a₁, a₂, a₃, b₁₂, b₂₃, b₃₁} z a₁ a₂ a₃ b₁₂ b₂₃ b₃₁
    tabCompToChain n tc = gc ∧
    (∀ x ∈ tabCompVerts tc, x < n) ∧
    (∀ x : Fin n, x.1 ∈ tabCompVerts tc ↔ x ∈ gc.verts) := by
  cases w1 with
  | some w =>
    exact ladder4_corresp b₃₁ a₁ b₁₂ w a₃ z a₂ b₂₃ {w, z, a₁, a₂, a₃, b₁₂, b₂₃, b₃₁} fun x => by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor <;> rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
  | none =>
    cases w2 with
    | some w =>
      exact ladder4_corresp b₁₂ a₂ b₂₃ w a₁ z a₃ b₃₁ {w, z, a₁, a₂, a₃, b₁₂, b₂₃, b₃₁} fun x => by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor <;> rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
    | none =>
      cases w3 with
      | some w =>
        exact ladder4_corresp b₂₃ a₃ b₃₁ w a₂ z a₁ b₁₂ {w, z, a₁, a₂, a₃, b₁₂, b₂₃, b₃₁} fun x => by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor <;> rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
      | none =>
        simp only [Option.map_none, Option.elim_none, tabCompToChain_eq, tabCompVerts_eq,
          ↓reduceIte,
          List.filterMap_cons, List.filterMap_nil, List.append_nil, z.2, a₁.2, a₂.2, a₃.2,
          b₁₂.2, b₂₃.2, b₃₁.2, ↓reduceDIte, ChainComponent.verts_hexagon]
        refine ⟨trivial, ?_, ?_⟩
        · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Fin.isLt _
        · intro x; simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff]

private lemma buildComponentTable_eq (adj : List (List Bool)) (v : Fin adj.length) :
    let tc := buildComponentTable adj v.1
    let gc := buildComponent (tableSimpleGraph adj) v
    tabCompToChain adj.length tc = gc ∧
    (∀ x ∈ tabCompVerts tc, x < adj.length) ∧
    (∀ x : Fin adj.length, x.1 ∈ tabCompVerts tc ↔ x ∈ gc.verts) := by
  have hbool_eq : ∀ b₁ b₂ : Bool, (b₁ = true ↔ b₂ = true) → b₁ = b₂ := fun b₁ b₂ h => by
    cases b₁ <;> cases b₂ <;> simp_all
  simp only [buildComponentTable_eq_elim, buildComponent_eq]
  rw [findSquareContainingTable_eq adj v]
  cases findSquareContaining (tableSimpleGraph adj) v with
  | none =>
    simp [tabCompToChain_eq, tabCompVerts_eq]
  | some q =>
    rcases q with ⟨a, b, c, d⟩
    simp only [Option.map_some, Option.elim_some]
    have hch_iff : (cAdj adj a.1 c.1 || cAdj adj b.1 d.1) = true ↔
        (tableSimpleGraph adj).Adj a c ∨ (tableSimpleGraph adj).Adj b d := by
      simp only [Bool.or_eq_true, cAdj_iff]
    by_cases hch : (tableSimpleGraph adj).Adj a c ∨ (tableSimpleGraph adj).Adj b d
    · simp only [hch, hch_iff.mpr hch, ↓reduceIte, tabCompToChain_eq, tabCompVerts_eq,
        Bool.false_eq_true, List.filterMap_cons, a.2, b.2, c.2, d.2, ↓reduceDIte,
        List.filterMap_nil, ChainComponent.verts_ladder]
      refine ⟨?_, ?_, ?_⟩
      · congr 1; ext x; simp [or_comm, or_left_comm]
      · intro x hx; simp only [List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> exact Fin.isLt _
      · intro x
        simp only [List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        tauto
    · have hchf := Bool.eq_false_iff.mpr fun h => hch (hch_iff.mp h)
      simp only [hch, hchf, Bool.false_eq_true, ↓reduceIte]
      rw [sqComponentTable_eq adj v]
      have hsq_eq : sqComponent (tableSimpleGraph adj) v =
          ((sqComponentStep (tableSimpleGraph adj))^[adj.length] [v]).toFinset := rfl
      rw [hsq_eq, findHexagonInTable_eq adj _]
      cases findHexagonIn (tableSimpleGraph adj)
          ((sqComponentStep (tableSimpleGraph adj))^[adj.length] [v]).toFinset with
      | some h =>
        rcases h with ⟨z, a₁, a₂, a₃, b₁₂, b₂₃, b₃₁⟩
        simp only [Option.map_some, Option.elim_some, buildFromHexTable_eq, List.getD_cons_zero,
          List.getD_cons_succ]
        let Hset : Finset (Fin adj.length) := {z, a₁, a₂, a₃, b₁₂, b₂₃, b₃₁}
        let Hlist : List ℕ := [z.1, a₁.1, a₂.1, a₃.1, b₁₂.1, b₂₃.1, b₃₁.1]
        have hfindW : ∀ u₁ u₂ : Fin adj.length,
            ((List.range adj.length).find? fun w =>
              !(Hlist.contains w) && cAdj adj w u₁.1 && cAdj adj w u₂.1) =
            ((List.finRange adj.length).find? fun w =>
              decide (w ∉ Hset ∧ (tableSimpleGraph adj).Adj w u₁ ∧
                (tableSimpleGraph adj).Adj w u₂)).map Fin.val := by
          intro u₁ u₂
          refine find_range_eq_finRange adj.length _ _ fun w => hbool_eq _ _ ?_
          simp only [Hlist, Hset, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
            List.contains_eq_mem, ne_eq, decide_eq_true_eq, List.mem_cons, List.not_mem_nil,
            or_false, cAdj_iff, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, and_assoc]
        have hw1 := hfindW b₁₂ b₂₃
        have hw2 := hfindW b₂₃ b₃₁
        have hw3 := hfindW b₃₁ b₁₂
        dsimp only [Hlist, Hset] at hw1 hw2 hw3
        rw [hw1, hw2, hw3]
        exact buildFromHex_corresp z a₁ a₂ a₃ b₁₂ b₂₃ b₃₁ _ _ _
      | none =>
        simp only [Option.map_none, Option.elim_none]
        have he1 := extendLadderIterTable_eq adj [a, d] [b, c]
        have he2 := extendLadderIterTable_eq adj [a, b] [d, c]
        simp only [List.map_cons, List.map_nil] at he1 he2
        rw [he1, he2]
        simp only [List.length_map]
        split_ifs
        · simp only [tabCompToChain_eq, tabCompVerts_eq, Bool.false_eq_true, ↓reduceIte,
            filterMap_map_val, ChainComponent.verts_ladder]
          refine ⟨trivial, ?_, ?_⟩
          · intro x hx
            rcases List.mem_append.mp hx with h | h <;>
              · obtain ⟨y, _, rfl⟩ := List.mem_map.mp h; exact y.2
          · intro x
            simp only [List.mem_append, List.mem_map, List.mem_toFinset]
            constructor
            · rintro (⟨y, hy, hEq⟩ | ⟨y, hy, hEq⟩)
              · left; exact (Fin.ext hEq) ▸ hy
              · right; exact (Fin.ext hEq) ▸ hy
            · rintro (h | h)
              · left; exact ⟨x, h, rfl⟩
              · right; exact ⟨x, h, rfl⟩
        · simp only [tabCompToChain_eq, tabCompVerts_eq, Bool.false_eq_true, ↓reduceIte,
            filterMap_map_val, ChainComponent.verts_ladder]
          refine ⟨trivial, ?_, ?_⟩
          · intro x hx
            rcases List.mem_append.mp hx with h | h <;>
              · obtain ⟨y, _, rfl⟩ := List.mem_map.mp h; exact y.2
          · intro x
            simp only [List.mem_append, List.mem_map, List.mem_toFinset]
            constructor
            · rintro (⟨y, hy, hEq⟩ | ⟨y, hy, hEq⟩)
              · left; exact (Fin.ext hEq) ▸ hy
              · right; exact (Fin.ext hEq) ▸ hy
            · rintro (h | h)
              · left; exact ⟨x, h, rfl⟩
              · right; exact ⟨x, h, rfl⟩

/-- Exact 1:1 correspondence between `findChainDecompositionTable adj` and
`findChainDecompositionData (tableSimpleGraph adj)`. -/
theorem findChainDecompositionTable_eq (adj : List (List Bool)) :
    let res := findChainDecompositionTable adj
    let data := findChainDecompositionData (tableSimpleGraph adj)
    res.1.map (tabCompToChain adj.length) = data.1 ∧
    (∀ tc ∈ res.1, (∀ x ∈ tabCompVerts tc, x < adj.length) ∧
      ∀ x : Fin adj.length, x.1 ∈ tabCompVerts tc ↔ x ∈ (tabCompToChain adj.length tc).verts) ∧
    (∀ x ∈ res.2, x < adj.length) ∧
    (∀ x : Fin adj.length, x.1 ∈ res.2 ↔ x ∈ data.2) := by
  let stepG : Finset (Fin adj.length) × List (ChainComponent (Fin adj.length)) ×
      Finset (Fin adj.length) → Fin adj.length →
      Finset (Fin adj.length) × List (ChainComponent (Fin adj.length)) ×
      Finset (Fin adj.length) := fun acc v =>
    if v ∈ acc.1 then (acc.1, acc.2.1, acc.2.2)
    else
      match findSquareContaining (tableSimpleGraph adj) v with
      | none => (insert v acc.1, acc.2.1, insert v acc.2.2)
      | some _ =>
        let comp := buildComponent (tableSimpleGraph adj) v
        (acc.1 ∪ comp.verts, acc.2.1 ++ [comp], acc.2.2)
  have haux : ∀ (L : List (Fin adj.length))
      (accT : List ℕ × List TabComp × List ℕ)
      (accG : Finset (Fin adj.length) × List (ChainComponent (Fin adj.length)) ×
        Finset (Fin adj.length)),
      (∀ x : Fin adj.length, x.1 ∈ accT.1 ↔ x ∈ accG.1) →
      accT.2.1.map (tabCompToChain adj.length) = accG.2.1 →
      (∀ tc ∈ accT.2.1, (∀ x ∈ tabCompVerts tc, x < adj.length) ∧
        ∀ x : Fin adj.length, x.1 ∈ tabCompVerts tc ↔ x ∈ (tabCompToChain adj.length tc).verts) →
      (∀ x ∈ accT.2.2, x < adj.length) →
      (∀ x : Fin adj.length, x.1 ∈ accT.2.2 ↔ x ∈ accG.2.2) →
      let rT := (L.map Fin.val).foldl (chainDecompStepTable adj) accT
      let rG := L.foldl stepG accG
      (∀ x : Fin adj.length, x.1 ∈ rT.1 ↔ x ∈ rG.1) ∧
      rT.2.1.map (tabCompToChain adj.length) = rG.2.1 ∧
      (∀ tc ∈ rT.2.1, (∀ x ∈ tabCompVerts tc, x < adj.length) ∧
        ∀ x : Fin adj.length, x.1 ∈ tabCompVerts tc ↔ x ∈ (tabCompToChain adj.length tc).verts) ∧
      (∀ x ∈ rT.2.2, x < adj.length) ∧
      (∀ x : Fin adj.length, x.1 ∈ rT.2.2 ↔ x ∈ rG.2.2) := by
    intro L; induction L with
    | nil => intro accT accG h1 h2 h3 h4 h5; exact ⟨h1, h2, h3, h4, h5⟩
    | cons v rest ih =>
      intro accT accG h1 h2 h3 h4 h5
      simp only [List.map_cons, List.foldl_cons]
      refine ih _ _ ?_ ?_ ?_ ?_ ?_
      all_goals
        simp only [chainDecompStepTable_eq, stepG]
        have hcont : accT.1.contains v.1 = true ↔ v ∈ accG.1 := by
          rw [List.contains_eq_mem, decide_eq_true_eq, h1 v]
      · by_cases hv : v ∈ accG.1
        · simp only [hv, hcont.mpr hv, ↓reduceIte]; exact h1
        · have hvf := Bool.eq_false_iff.mpr fun h => hv (hcont.mp h)
          simp only [hv, hvf, Bool.false_eq_true, ↓reduceIte, findSquareContainingTable_eq adj v]
          cases findSquareContaining (tableSimpleGraph adj) v with
          | none =>
            intro x; simp only [Option.map_none, Option.elim_none, List.mem_cons, Finset.mem_insert,
              Fin.ext_iff, h1 x]
          | some _ =>
            obtain ⟨hbc_eq, _, hbc_mem⟩ := buildComponentTable_eq adj v
            intro x; simp only [Option.map_some, Option.elim_some, List.mem_append,
              Finset.mem_union,
              h1 x, hbc_mem x]
      · by_cases hv : v ∈ accG.1
        · simp only [hv, hcont.mpr hv, ↓reduceIte]; exact h2
        · have hvf := Bool.eq_false_iff.mpr fun h => hv (hcont.mp h)
          simp only [hv, hvf, Bool.false_eq_true, ↓reduceIte, findSquareContainingTable_eq adj v]
          cases findSquareContaining (tableSimpleGraph adj) v with
          | none => exact h2
          | some _ =>
            obtain ⟨hbc_eq, _, _⟩ := buildComponentTable_eq adj v
            simp only [Option.map_some, Option.elim_some, List.map_append, List.map_cons,
              List.map_nil, h2, hbc_eq]
      · by_cases hv : v ∈ accG.1
        · simp only [hcont.mpr hv, ↓reduceIte]; exact h3
        · have hvf := Bool.eq_false_iff.mpr fun h => hv (hcont.mp h)
          simp only [hvf, Bool.false_eq_true, ↓reduceIte, findSquareContainingTable_eq adj v]
          cases findSquareContaining (tableSimpleGraph adj) v with
          | none => exact h3
          | some _ =>
            obtain ⟨hbc_eq, hbc_lt, hbc_mem⟩ := buildComponentTable_eq adj v
            intro tc htc
            simp only [Option.map_some, Option.elim_some, List.mem_append,
              List.mem_singleton] at htc
            rcases htc with htc | rfl
            · exact h3 tc htc
            · exact ⟨hbc_lt, fun x => by rw [hbc_eq]; exact hbc_mem x⟩
      · by_cases hv : v ∈ accG.1
        · simp only [hcont.mpr hv, ↓reduceIte]; exact h4
        · have hvf := Bool.eq_false_iff.mpr fun h => hv (hcont.mp h)
          simp only [hvf, Bool.false_eq_true, ↓reduceIte, findSquareContainingTable_eq adj v]
          cases findSquareContaining (tableSimpleGraph adj) v with
          | none =>
            intro x hx; simp only [Option.map_none, Option.elim_none, List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact v.2
            · exact h4 x hx
          | some _ => exact h4
      · by_cases hv : v ∈ accG.1
        · simp only [hv, hcont.mpr hv, ↓reduceIte]; exact h5
        · have hvf := Bool.eq_false_iff.mpr fun h => hv (hcont.mp h)
          simp only [hv, hvf, Bool.false_eq_true, ↓reduceIte, findSquareContainingTable_eq adj v]
          cases findSquareContaining (tableSimpleGraph adj) v with
          | none =>
            intro x; simp only [Option.map_none, Option.elim_none, List.mem_cons, Finset.mem_insert,
              Fin.ext_iff, h5 x]
          | some _ => exact h5
  have hfin := haux (List.finRange adj.length) ([], [], []) (∅, [], ∅)
    (fun _ => by simp) rfl (fun _ h => by cases h) (fun _ h => by cases h) (fun _ => by simp)
  rw [map_val_finRange] at hfin
  have hgen : ∀ f, (∀ acc v, stepG acc v = f acc v) →
      (List.finRange adj.length).foldl stepG (∅, [], ∅) =
      (List.finRange adj.length).foldl f (∅, [], ∅) := fun f hf => by
    congr 1; funext acc v; exact hf acc v
  simp only [findChainDecompositionTable_eq_foldl, findChainDecompositionData_eq]
  rw [← hgen _ (fun acc v => by
    dsimp only [stepG]
    by_cases hv : v ∈ acc.1
    · simp only [hv, ↓reduceIte]
    · simp only [hv, ↓reduceIte]
      cases findSquareContaining (tableSimpleGraph adj) v <;> rfl)]
  exact ⟨hfin.2.1, hfin.2.2.1, hfin.2.2.2.1, hfin.2.2.2.2⟩

end Papers.arxiv_2311_17010

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Jipsen, Jaš Šemrl, "Representable and
   diagonally representable weakening relation algebras", arXiv:2301.02213 (v1),
   https://arxiv.org/abs/2301.02213. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02213.DiagGameFormulas

/-!
# Diagonal Representation Game States, Step Transitions, and Clause Semantics

Formalization of the syntactic witness tree `NodeName`, diagonal representation clauses
`DiagClause`, and the invariant-preserving game transition system (`GameState`, `stepWitness`,
`stepClause`, `runItems`, `GoodTriple`) for Section 5 of Peter Jipsen and Jaš Šemrl,
*Representable and diagonally representable weakening relation algebras* (`arXiv:2301.02213v1`).

## Main declarations

- `NodeName`, `NodeName.depth`, `NodeName.isWitness`, `NodeName.ancestors`: inductive witness
  nodes generated from initial endpoints `.init0`, `.init1`.
- `DiagClause`, `DiagClause.holds`, `DiagClause.IsValidFor`, `DiagClause.IsActiveFor`,
  `DiagClause.triples`, `DiagClause.ancestors`: local clauses encoding discrete relational
  representation conditions.
- `GameState`, `HasLabel`, `NodeActiveIn`, `GoodTriple`, `stepWitness`, `stepClause`, `stepItem`,
  `runItems`, `initGameState`: finite-round game states and schedule execution.

## Source correspondence

From `main.tex` (`arXiv:2301.02213v1`), Section 5
(`main.tex:671-677`):
- `NodeName`, `DiagClause`: local witness and clause formulation for König's lemma / Tychonoff
  compactness of infinite game trees.
- `GameState`, `stepWitness`, `stepClause`, `runItems`, `GoodTriple`: round-by-round preservation
  of witnessed triples along finite schedules.
-/

namespace Papers.arxiv_2301_02213

open FirstOrder FirstOrder.Language

universe u

public section

/-- Witness tree node names generated from the initial pair `.init0`, `.init1` by adjoining
composition witnesses `.witness u v d e` for `d * e`. -/
inductive NodeName (Q : Type u) : Type u
  | init0 : NodeName Q
  | init1 : NodeName Q
  | witness : NodeName Q → NodeName Q → Q → Q → NodeName Q
  deriving DecidableEq

/-- Depth of a witness node name in the witness creation tree. -/
@[expose] def NodeName.depth {Q : Type u} : NodeName Q → ℕ
  | .init0 => 0
  | .init1 => 0
  | .witness u v _ _ => max u.depth v.depth + 1

/-- Boolean predicate indicating whether a node name is a composition witness. -/
@[expose] def NodeName.isWitness {Q : Type u} : NodeName Q → Bool
  | .witness .. => true
  | _ => false

/-- Finite list of ancestor node names required to activate a node name. -/
@[expose] def NodeName.ancestors {Q : Type u} : NodeName Q → List (NodeName Q)
  | .init0 => [.init0, .init1]
  | .init1 => [.init0, .init1]
  | .witness u v d e => .witness u v d e :: (u.ancestors ++ v.ancestors)

/-- Definitional unfolding of `NodeName.ancestors`. -/
theorem NodeName.ancestors_def {Q : Type u} :
    (NodeName.ancestors : NodeName Q → List (NodeName Q)) = fun
      | .init0 => [.init0, .init1]
      | .init1 => [.init0, .init1]
      | .witness u v d e => .witness u v d e :: (u.ancestors ++ v.ancestors) := by
  funext x; cases x <;> rfl

/-- Local closure and consistency clauses governing a candidate discrete representation
valuation on witness nodes. -/
inductive DiagClause (Q : Type u) [CyclicInvolutiveUnitalDLatticeMagma Q] : Type u
  | initA (a : Q) : DiagClause Q
  | initNotB (b : Q) : DiagClause Q
  | oneRefl (x : NodeName Q) : DiagClause Q
  | topAll (x y : NodeName Q) : DiagClause Q
  | consistent (x y : NodeName Q) (c : Q) : DiagClause Q
  | symOne (x y : NodeName Q) : DiagClause Q
  | joinClosure (x y : NodeName Q) (c d e : Q) (hle : c ≤ d ⊔ e) : DiagClause Q
  | invClosure (x y : NodeName Q) (c : Q) : DiagClause Q
  | compClosure (x y z : NodeName Q) (c d : Q) : DiagClause Q
  | witClosure (x y : NodeName Q) (d e : Q) : DiagClause Q

/-- Finite list of ancestor node names mentioned by a `DiagClause`. -/
@[expose] def DiagClause.ancestors {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q] :
    DiagClause Q → List (NodeName Q)
  | .initA _ => [.init0, .init1]
  | .initNotB _ => [.init0, .init1]
  | .oneRefl x => x.ancestors
  | .topAll x y => x.ancestors ++ y.ancestors
  | .consistent x y _ => x.ancestors ++ y.ancestors
  | .symOne x y => x.ancestors ++ y.ancestors
  | .joinClosure x y _ _ _ _ => x.ancestors ++ y.ancestors
  | .invClosure x y _ => x.ancestors ++ y.ancestors
  | .compClosure x y z _ _ => x.ancestors ++ y.ancestors ++ z.ancestors
  | .witClosure x y d e => (NodeName.witness x y d e).ancestors

/-- Definitional unfolding of `DiagClause.ancestors`. -/
theorem DiagClause.ancestors_def {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q] :
    (DiagClause.ancestors : DiagClause Q → List (NodeName Q)) = fun
      | .initA _ => [.init0, .init1]
      | .initNotB _ => [.init0, .init1]
      | .oneRefl x => x.ancestors
      | .topAll x y => x.ancestors ++ y.ancestors
      | .consistent x y _ => x.ancestors ++ y.ancestors
      | .symOne x y => x.ancestors ++ y.ancestors
      | .joinClosure x y _ _ _ _ => x.ancestors ++ y.ancestors
      | .invClosure x y _ => x.ancestors ++ y.ancestors
      | .compClosure x y z _ _ => x.ancestors ++ y.ancestors ++ z.ancestors
      | .witClosure x y d e => (NodeName.witness x y d e).ancestors := by
  funext cl; cases cl <;> rfl

/-- Compatibility of a clause with the distinguished pair `(a, b)` being separated. -/
@[expose] def DiagClause.IsValidFor {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q]
    (a b : Q) : DiagClause Q → Prop
  | .initA a' => a' = a
  | .initNotB b' => b' = b
  | _ => True

/-- Truth condition for a `DiagClause` under a Boolean assignment `f` on labeled node pairs. -/
@[expose] def DiagClause.holds {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q]
    (f : NodeName Q × NodeName Q × Q → Bool) : DiagClause Q → Prop
  | .initA a => f (.init0, .init1, a) = true
  | .initNotB b => f (.init1, .init0, ~b) = true
  | .oneRefl x => f (x, x, 1) = true
  | .topAll x y => f (x, y, ⊤) = true
  | .consistent x y c => ¬ (f (x, y, c) = true ∧ f (y, x, ~c) = true)
  | .symOne x y => f (x, y, 1) = true → f (y, x, 1) = true
  | .joinClosure x y c d e _ => f (x, y, c) = true → f (x, y, d) = true ∨ f (x, y, e) = true
  | .invClosure x y c => f (x, y, c) = true ∨ f (y, x, ~c) = true
  | .compClosure x y z c d => f (x, y, c) = true → f (y, z, d) = true → f (x, z, c * d) = true
  | .witClosure x y d e =>
    f (x, y, d * e) = true →
      f (x, .witness x y d e, d) = true ∧ f (.witness x y d e, y, e) = true

/-- Definitional unfolding of `DiagClause.holds`. -/
theorem DiagClause.holds_def {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q]
    (f : NodeName Q × NodeName Q × Q → Bool) :
    DiagClause.holds f = fun
      | .initA a => f (.init0, .init1, a) = true
      | .initNotB b => f (.init1, .init0, ~b) = true
      | .oneRefl x => f (x, x, 1) = true
      | .topAll x y => f (x, y, ⊤) = true
      | .consistent x y c => ¬ (f (x, y, c) = true ∧ f (y, x, ~c) = true)
      | .symOne x y => f (x, y, 1) = true → f (y, x, 1) = true
      | .joinClosure x y c d e _ => f (x, y, c) = true → f (x, y, d) = true ∨ f (x, y, e) = true
      | .invClosure x y c => f (x, y, c) = true ∨ f (y, x, ~c) = true
      | .compClosure x y z c d => f (x, y, c) = true → f (y, z, d) = true → f (x, z, c * d) = true
      | .witClosure x y d e =>
        f (x, y, d * e) = true →
          f (x, .witness x y d e, d) = true ∧ f (.witness x y d e, y, e) = true := by
  funext cl; cases cl <;> rfl

/-- State of an `rem`-remaining-round diagonal representation game on `Q`, recording the current
network size `m`, variable context `V`, realized valuation `val`, and node embedding `pos`. -/
structure GameState (Q : Type u) [CyclicInvolutiveUnitalDLatticeMagma Q] (rem : ℕ) where
  /-- Number of free first-order variables in the current network context. -/
  V : ℕ
  /-- Size of the current finite network. -/
  m : ℕ
  /-- Positivity of `m`. -/
  hm : 0 < m
  /-- Current list of term-labeled edges `(i, j, t)`. -/
  labels : List (TermNetLabel m V)
  /-- Valuation of the `V + 2 * rem` variables into `Q`. -/
  val : Fin (V + 2 * rem) → Q
  /-- Satisfaction of the remaining-round game formula under `val`. -/
  holds : (diagGameFormula rem V m labels).eval Q val
  /-- Embedding of formal node names into `Fin m`. -/
  pos : NodeName Q → Fin m
  /-- Every diagonal pair carries the identity term `wkTermOne`. -/
  refl_mem : ∀ i : Fin m, (i, i, wkTermOne) ∈ labels
  /-- Every pair carries the top term `wkTermTop`. -/
  top_mem : ∀ i j : Fin m, (i, j, wkTermTop) ∈ labels

/-- Predicate asserting that the pair `(u, v)` is labeled by a term realizing `c` in `st`. -/
@[expose] def HasLabel {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q] {rem : ℕ}
    (st : GameState Q rem) (u v : NodeName Q) (c : Q) : Prop :=
  ∃ t, (st.pos u, st.pos v, t) ∈ st.labels ∧ t.realize (st.val ∘ Fin.castLE (by omega)) = c

/-- Advance a `GameState` by one round by prepending `(i, j, tNew)` to the lifted label list. -/
noncomputable def stepCons {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q] {rem : ℕ}
    (st : GameState Q (rem + 1)) (i j : Fin st.m)
    (tNew : wkRALang.Term (Fin (st.V + 2)))
    (hnext : (diagGameFormula rem (st.V + 2) st.m
      ((i, j, tNew) :: st.labels.map liftLabel)).eval Q
      (st.val ∘ Fin.cast (by omega : (st.V + 2) + 2 * rem = st.V + 2 * (rem + 1))))
    (pos' : NodeName Q → Fin st.m) : GameState Q rem where
  V := st.V + 2
  m := st.m
  hm := st.hm
  labels := (i, j, tNew) :: st.labels.map liftLabel
  val := st.val ∘ Fin.cast (by omega)
  holds := hnext
  pos := pos'
  refl_mem k := List.mem_cons_of_mem _
    (List.mem_map.mpr ⟨(k, k, wkTermOne), st.refl_mem k, by simp [liftLabel_def]⟩)
  top_mem k l := List.mem_cons_of_mem _
    (List.mem_map.mpr ⟨(k, l, wkTermTop), st.top_mem k l, by simp [liftLabel_def]⟩)

/-- `stepCons` preserves every existing `HasLabel` triple when `pos'` agrees at `u` and `v`. -/
theorem stepCons_preserves {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q] {rem : ℕ}
    (st : GameState Q (rem + 1)) (i j : Fin st.m)
    (tNew : wkRALang.Term (Fin (st.V + 2)))
    (hnext : (diagGameFormula rem (st.V + 2) st.m
      ((i, j, tNew) :: st.labels.map liftLabel)).eval Q
      (st.val ∘ Fin.cast (by omega : (st.V + 2) + 2 * rem = st.V + 2 * (rem + 1))))
    (pos' : NodeName Q → Fin st.m) {u v : NodeName Q} {c : Q}
    (hu : pos' u = st.pos u) (hv : pos' v = st.pos v)
    (h : HasLabel st u v c) : HasLabel (stepCons st i j tNew hnext pos') u v c := by
  obtain ⟨t, ht_mem, ht_val⟩ := h
  refine ⟨t.relabel (Fin.castAdd 2), ?_, ?_⟩
  · dsimp only [stepCons]
    rw [hu, hv]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(st.pos u, st.pos v, t), ht_mem, rfl⟩)
  · dsimp only [stepCons]
    have hc : ((st.val ∘ Fin.cast (by omega : (st.V + 2) + 2 * rem = st.V + 2 * (rem + 1))) ∘
        Fin.castLE (by omega : st.V + 2 ≤ (st.V + 2) + 2 * rem)) ∘ Fin.castAdd 2 =
        st.val ∘ Fin.castLE (by omega : st.V ≤ st.V + 2 * (rem + 1)) :=
      funext fun k ↦ congrArg st.val (Fin.ext rfl)
    simpa [Term.realize_relabel, hc] using ht_val

/-- Consume one remaining game round without changing node positions, using the `invClosure`
disjunction at `⟨0, st.hm⟩`. -/
noncomputable def stepNoop {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q] {rem : ℕ}
    (st : GameState Q (rem + 1)) : GameState Q rem := by
  classical
  exact
    have hEq : (st.V + 2) + 2 * rem = st.V + 2 * (rem + 1) := by omega
    let i₀ : Fin st.m := ⟨0, st.hm⟩
    let fI₀ := diagGameFormula rem (st.V + 2) st.m
      ((i₀, i₀, Term.var (Fin.natAdd st.V 0)) :: st.labels.map liftLabel)
    let hinv := (eval_qfAndList _ st.val).mp st.holds
      (QFFormula.or (hEq ▸ fI₀)
        (hEq ▸ diagGameFormula rem (st.V + 2) st.m
          ((i₀, i₀, wkTermTilde (Term.var (Fin.natAdd st.V 0))) :: st.labels.map liftLabel)))
      (by simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
          exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i₀, i₀, rfl⟩))))
    if hL : fI₀.eval Q (st.val ∘ Fin.cast hEq) then
      stepCons st i₀ i₀ _ hL st.pos
    else
      stepCons st i₀ i₀ _ (((eval_cast hEq _ st.val).mp (((eval_or _ _ st.val).mp hinv).resolve_left
        fun hL' ↦ hL ((eval_cast hEq fI₀ st.val).mp hL')))) st.pos

/-- `stepNoop` preserves every existing `HasLabel` triple. -/
theorem stepNoop_preserves {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q] {rem : ℕ}
    (st : GameState Q (rem + 1)) {u v : NodeName Q} {c : Q} (h : HasLabel st u v c) :
    HasLabel (stepNoop st) u v c := by
  dsimp only [stepNoop]
  split_ifs <;> exact stepCons_preserves st _ _ _ _ st.pos rfl rfl h

/-- Advance a `GameState` by realizing a composition witness node `w = .witness u v d e` when
`(u, v)` carries `d * e` and the two fresh variables equal `d` and `e`. -/
noncomputable def stepWitness {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q]
    {rem : ℕ} (st : GameState Q (rem + 1)) (w : NodeName Q) : GameState Q rem := by
  classical
  exact
    match w with
    | .init0 => stepNoop st
    | .init1 => stepNoop st
    | .witness u v d e =>
      let w₀ : NodeName Q := .witness u v d e
      if hdone : HasLabel st u w₀ d ∧ HasLabel st w₀ v e then stepNoop st
      else
        have hEq : (st.V + 2) + 2 * rem = st.V + 2 * (rem + 1) := by omega
        let val' : Fin ((st.V + 2) + 2 * rem) → Q := st.val ∘ Fin.cast hEq
        if hde : ∃ t, (st.pos u, st.pos v, t) ∈ st.labels ∧
            t.realize (st.val ∘ Fin.castLE (by omega)) = d * e ∧
            st.val (Fin.castLE (by omega : st.V + 2 ≤ st.V + 2 * (rem + 1))
              (Fin.natAdd st.V 0)) = d ∧
            st.val (Fin.castLE (by omega : st.V + 2 ≤ st.V + 2 * (rem + 1))
              (Fin.natAdd st.V 1)) = e then
          let t := Classical.choose hde
          have ht := Classical.choose_spec hde
          let x₀ : wkRALang.Term (Fin (st.V + 2)) := Term.var (Fin.natAdd st.V 0)
          let x₁ : wkRALang.Term (Fin (st.V + 2)) := Term.var (Fin.natAdd st.V 1)
          let lbl' := st.labels.map liftLabel
          let liftEnd (s : wkRALang.Term (Fin (st.V + 2))) := s.relabel (Fin.castLE (by omega))
          have hwit := (eval_qfAndList _ st.val).mp st.holds
            (QFFormula.imp (.eq (liftEnd (t.relabel (Fin.castAdd 2)))
                (wkTermMul (liftEnd x₀) (liftEnd x₁)))
              (.or (qfOrList ((List.finRange st.m).map fun k ↦
                  hEq ▸ diagGameFormula rem (st.V + 2) st.m
                    ((st.pos u, k, x₀) :: (k, st.pos v, x₁) :: lbl')))
                (hEq ▸ diagGameFormula rem (st.V + 2) (st.m + 1)
                  (((st.pos u).castSucc, Fin.last st.m, x₀) ::
                   (Fin.last st.m, (st.pos v).castSucc, x₁) ::
                   (freshNodeLabels st.m (st.V + 2) ++ lbl'.map extendNodeLabel)))))
            (by simp only [List.mem_append, List.mem_map]
                exact Or.inr ⟨_, ht.1, rfl⟩)
          have heqMul : (liftEnd (t.relabel (Fin.castAdd 2))).realize st.val =
              (wkTermMul (liftEnd x₀) (liftEnd x₁)).realize st.val := by
            have hc : ((st.val ∘ Fin.castLE (by omega : st.V + 2 ≤ st.V + 2 * (rem + 1))) ∘
                Fin.castAdd 2) =
                (st.val ∘ Fin.castLE (by omega : st.V ≤ st.V + 2 * (rem + 1))) :=
              funext fun k ↦ congrArg st.val (Fin.ext rfl)
            simp only [liftEnd, realize_wkTermMul, Term.realize_relabel, x₀, x₁, Term.realize_var,
              Function.comp_apply]
            rw [hc, ht.2.1, ht.2.2.1, ht.2.2.2]
          if hold : (qfOrList ((List.finRange st.m).map fun k ↦
              hEq ▸ diagGameFormula rem (st.V + 2) st.m
                ((st.pos u, k, x₀) :: (k, st.pos v, x₁) :: lbl'))).eval Q st.val then
            have hexk : ∃ k : Fin st.m,
                (diagGameFormula rem (st.V + 2) st.m
                  ((st.pos u, k, x₀) :: (k, st.pos v, x₁) :: lbl')).eval Q val' := by
              obtain ⟨φ, hφ, heval⟩ := (eval_qfOrList _ st.val).mp hold
              rw [List.mem_map] at hφ
              obtain ⟨k', _, rfl⟩ := hφ
              exact ⟨k', (eval_cast hEq _ st.val).mp heval⟩
            { V := st.V + 2, m := st.m, hm := st.hm,
              labels := (st.pos u, Classical.choose hexk, x₀) ::
                (Classical.choose hexk, st.pos v, x₁) :: lbl',
              val := val', holds := Classical.choose_spec hexk,
              pos := fun z ↦ if z = w₀ then Classical.choose hexk else st.pos z,
              refl_mem := fun i ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_map.mpr ⟨_, st.refl_mem i, by simp [liftLabel_def]⟩)),
              top_mem := fun i j ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_map.mpr ⟨_, st.top_mem i j, by simp [liftLabel_def]⟩)) }
          else
            { V := st.V + 2, m := st.m + 1, hm := Nat.succ_pos st.m,
              labels := ((st.pos u).castSucc, Fin.last st.m, x₀) ::
                (Fin.last st.m, (st.pos v).castSucc, x₁) ::
                (freshNodeLabels st.m (st.V + 2) ++ lbl'.map extendNodeLabel),
              val := val',
              holds := (eval_cast hEq _ st.val).mp (((eval_or _ _ st.val).mp
                (((eval_imp _ _ st.val).mp hwit)
                  ((eval_eq _ _ st.val).mpr heqMul))).resolve_left hold),
              pos := fun z ↦ if z = w₀ then Fin.last st.m else (st.pos z).castSucc,
              refl_mem := fun i ↦ Fin.lastCases
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_append_left _ (List.mem_cons_self ..))))
                (fun j ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_append_right _ (List.mem_map.mpr ⟨_,
                    List.mem_map.mpr ⟨_, st.refl_mem j, rfl⟩,
                    by simp [extendNodeLabel_def, liftLabel_def]⟩)))) i,
              top_mem := fun i j ↦ by
                refine Fin.lastCases ?_ (fun i' ↦ ?_) i
                · refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ ?_))
                  simp only [freshNodeLabels_def, List.mem_cons, List.mem_flatMap,
                    List.mem_finRange, true_and]
                  right
                  exact ⟨j, by simp⟩
                · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
                  · refine List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_append_left _ ?_))
                    simp only [freshNodeLabels_def, List.mem_cons, List.mem_flatMap,
                      List.mem_finRange, true_and]
                    right
                    exact ⟨i'.castSucc, by simp⟩
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_append_right _ (List.mem_map.mpr ⟨_,
                        List.mem_map.mpr ⟨_, st.top_mem i' j', rfl⟩,
                        by simp [extendNodeLabel_def, liftLabel_def]⟩))) }
        else stepNoop st

/-- `stepWitness st w` preserves `HasLabel st x y c` whenever neither `x` nor `y` equals `w`. -/
theorem stepWitness_preserves {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q] {rem : ℕ}
    (st : GameState Q (rem + 1)) (w : NodeName Q)
    {x y : NodeName Q} {c : Q} (hx : x ≠ w) (hy : y ≠ w)
    (h : HasLabel st x y c) : HasLabel (stepWitness st w) x y c := by
  cases w with
  | init0 => dsimp only [stepWitness]; exact stepNoop_preserves st h
  | init1 => dsimp only [stepWitness]; exact stepNoop_preserves st h
  | witness u v d e =>
    dsimp only [stepWitness]
    split_ifs with hdone hde hold
    · exact stepNoop_preserves st h
    · obtain ⟨t, ht_mem, ht_val⟩ := h
      refine ⟨t.relabel (Fin.castAdd 2), ?_, ?_⟩
      · simp only [hx, hy, ↓reduceIte]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_map.mpr ⟨(st.pos x, st.pos y, t), ht_mem, rfl⟩))
      · have hc : ((st.val ∘ Fin.cast (by omega : (st.V + 2) + 2 * rem = st.V + 2 * (rem + 1))) ∘
            Fin.castLE (by omega : st.V + 2 ≤ (st.V + 2) + 2 * rem)) ∘ Fin.castAdd 2 =
            st.val ∘ Fin.castLE (by omega : st.V ≤ st.V + 2 * (rem + 1)) :=
          funext fun k ↦ congrArg st.val (Fin.ext rfl)
        simpa [Term.realize_relabel, hc] using ht_val
    · obtain ⟨t, ht_mem, ht_val⟩ := h
      refine ⟨t.relabel (Fin.castAdd 2), ?_, ?_⟩
      · simp only [hx, hy, ↓reduceIte]
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_right _ (List.mem_map_of_mem (f := extendNodeLabel)
            (List.mem_map_of_mem (f := liftLabel) ht_mem))))
      · have hc : ((st.val ∘ Fin.cast (by omega : (st.V + 2) + 2 * rem = st.V + 2 * (rem + 1))) ∘
            Fin.castLE (by omega : st.V + 2 ≤ (st.V + 2) + 2 * rem)) ∘ Fin.castAdd 2 =
            st.val ∘ Fin.castLE (by omega : st.V ≤ st.V + 2 * (rem + 1)) :=
          funext fun k ↦ congrArg st.val (Fin.ext rfl)
        simpa [Term.realize_relabel, hc] using ht_val
    · exact stepNoop_preserves st h

/-- Executing `stepWitness st (.witness u v d e)` establishes labels `d` and `e` on the two
witness legs when `HasLabel st u v (d * e)` holds and the two fresh variables equal `d` and `e`. -/
theorem stepWitness_established {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q] {rem : ℕ}
    (st : GameState Q (rem + 1)) (u v : NodeName Q) (d e : Q)
    (hde : HasLabel st u v (d * e))
    (hx₀ : st.val (Fin.castLE (by omega : st.V + 2 ≤ st.V + 2 * (rem + 1))
      (Fin.natAdd st.V 0)) = d)
    (hx₁ : st.val (Fin.castLE (by omega : st.V + 2 ≤ st.V + 2 * (rem + 1))
      (Fin.natAdd st.V 1)) = e) :
    HasLabel (stepWitness st (.witness u v d e)) u (.witness u v d e) d ∧
    HasLabel (stepWitness st (.witness u v d e)) (.witness u v d e) v e := by
  have hu : u ≠ .witness u v d e := fun h ↦ by
    have hd := congrArg NodeName.depth h
    simp only [NodeName.depth] at hd
    omega
  have hv : v ≠ .witness u v d e := fun h ↦ by
    have hd := congrArg NodeName.depth h
    simp only [NodeName.depth] at hd
    omega
  obtain ⟨t, ht_mem, ht_val⟩ := hde
  dsimp only [stepWitness]
  split_ifs with hdone hde' hold
  · exact ⟨stepNoop_preserves st hdone.1, stepNoop_preserves st hdone.2⟩
  · exact ⟨⟨Term.var (Fin.natAdd st.V 0), by simp [hu], by simpa using hx₀⟩,
      ⟨Term.var (Fin.natAdd st.V 1), by simp [hv], by simpa using hx₁⟩⟩
  · exact ⟨⟨Term.var (Fin.natAdd st.V 0), by simp [hu], by simpa using hx₀⟩,
      ⟨Term.var (Fin.natAdd st.V 1), by simp [hv], by simpa using hx₁⟩⟩
  · exact absurd ⟨t, ht_mem, ht_val, hx₀, hx₁⟩ hde'

/-- Advance a `GameState` by one round according to the closure rule of a `DiagClause`. -/
noncomputable def stepClause {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q]
    {rem : ℕ} (st : GameState Q (rem + 1)) (cl : DiagClause Q) : GameState Q rem := by
  classical
  exact
    have hEq : (st.V + 2) + 2 * rem = st.V + 2 * (rem + 1) := by omega
    let x₀ : wkRALang.Term (Fin (st.V + 2)) := Term.var (Fin.natAdd st.V 0)
    let x₁ : wkRALang.Term (Fin (st.V + 2)) := Term.var (Fin.natAdd st.V 1)
    let lbl' := st.labels.map liftLabel
    let liftEnd (s : wkRALang.Term (Fin (st.V + 2))) := s.relabel (Fin.castLE (by omega))
    match cl with
    | .symOne x y =>
      if h1 : ∃ t, (st.pos x, st.pos y, t) ∈ st.labels ∧
          t.realize (st.val ∘ Fin.castLE (by omega)) = 1 then
        let t := Classical.choose h1
        have ht := Classical.choose_spec h1
        have hsym := (eval_qfAndList _ st.val).mp st.holds
          (QFFormula.imp (.eq (liftEnd (t.relabel (Fin.castAdd 2))) wkTermOne)
            (hEq ▸ diagGameFormula rem (st.V + 2) st.m
              ((st.pos y, st.pos x, wkTermOne) :: lbl')))
          (by simp only [List.mem_append, List.mem_map]
              exact Or.inl (Or.inr ⟨_, ht.1, rfl⟩))
        have heq1 : (liftEnd (t.relabel (Fin.castAdd 2))).realize st.val =
            wkTermOne.realize st.val := by
          have hc : ((st.val ∘ Fin.castLE (by omega : st.V + 2 ≤ st.V + 2 * (rem + 1))) ∘
              Fin.castAdd 2) =
              (st.val ∘ Fin.castLE (by omega : st.V ≤ st.V + 2 * (rem + 1))) :=
            funext fun k ↦ congrArg st.val (Fin.ext rfl)
          simp only [liftEnd, realize_wkTermOne, Term.realize_relabel]
          rw [hc, ht.2]
        stepCons st (st.pos y) (st.pos x) wkTermOne
          ((eval_cast hEq _ st.val).mp (((eval_imp _ _ st.val).mp hsym)
            ((eval_eq _ _ st.val).mpr heq1))) st.pos
      else stepNoop st
    | .joinClosure x y c d e hle =>
      if hc : ∃ t, (st.pos x, st.pos y, t) ∈ st.labels ∧
          t.realize (st.val ∘ Fin.castLE (by omega)) = c ∧
          st.val (Fin.castLE (by omega : st.V + 2 ≤ st.V + 2 * (rem + 1))
            (Fin.natAdd st.V 0)) = d ∧
          st.val (Fin.castLE (by omega : st.V + 2 ≤ st.V + 2 * (rem + 1))
            (Fin.natAdd st.V 1)) = e then
        let t := Classical.choose hc
        have ht := Classical.choose_spec hc
        let fX₀ := diagGameFormula rem (st.V + 2) st.m ((st.pos x, st.pos y, x₀) :: lbl')
        let fX₁ := diagGameFormula rem (st.V + 2) st.m ((st.pos x, st.pos y, x₁) :: lbl')
        have hjoin := (eval_qfAndList _ st.val).mp st.holds
          (QFFormula.imp (.eq (wkTermInf (liftEnd (t.relabel (Fin.castAdd 2)))
                (wkTermSup (liftEnd x₀) (liftEnd x₁)))
              (liftEnd (t.relabel (Fin.castAdd 2))))
            (.or (hEq ▸ fX₀) (hEq ▸ fX₁)))
          (by simp only [List.mem_append, List.mem_map]
              exact Or.inl (Or.inl (Or.inl (Or.inl ⟨_, ht.1, rfl⟩))))
        have heqInf : (wkTermInf (liftEnd (t.relabel (Fin.castAdd 2)))
              (wkTermSup (liftEnd x₀) (liftEnd x₁))).realize st.val =
            (liftEnd (t.relabel (Fin.castAdd 2))).realize st.val := by
          have hcomp : ((st.val ∘ Fin.castLE (by omega : st.V + 2 ≤ st.V + 2 * (rem + 1))) ∘
              Fin.castAdd 2) =
              (st.val ∘ Fin.castLE (by omega : st.V ≤ st.V + 2 * (rem + 1))) :=
            funext fun k ↦ congrArg st.val (Fin.ext rfl)
          simp only [liftEnd, realize_wkTermInf, realize_wkTermSup, Term.realize_relabel, x₀, x₁,
            Term.realize_var, Function.comp_apply]
          rw [hcomp, ht.2.1, ht.2.2.1, ht.2.2.2]
          exact inf_eq_left.mpr hle
        if hL : fX₀.eval Q (st.val ∘ Fin.cast hEq) then
          stepCons st (st.pos x) (st.pos y) x₀ hL st.pos
        else
          stepCons st (st.pos x) (st.pos y) x₁
            ((eval_cast hEq _ st.val).mp (((eval_or _ _ st.val).mp
              (((eval_imp _ _ st.val).mp hjoin) ((eval_eq _ _ st.val).mpr heqInf))).resolve_left
                fun hL' ↦ hL ((eval_cast hEq fX₀ st.val).mp hL'))) st.pos
      else stepNoop st
    | .invClosure x y c =>
      if _ : st.val (Fin.castLE (by omega : st.V + 2 ≤ st.V + 2 * (rem + 1))
          (Fin.natAdd st.V 0)) = c then
        let fX₀ := diagGameFormula rem (st.V + 2) st.m ((st.pos x, st.pos y, x₀) :: lbl')
        let fY₀ := diagGameFormula rem (st.V + 2) st.m
          ((st.pos y, st.pos x, wkTermTilde x₀) :: lbl')
        have hinv := (eval_qfAndList _ st.val).mp st.holds
          (QFFormula.or (hEq ▸ fX₀) (hEq ▸ fY₀))
          (by simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange,
                true_and]
              exact Or.inl (Or.inl (Or.inl (Or.inr ⟨st.pos x, st.pos y, rfl⟩))))
        if hL : fX₀.eval Q (st.val ∘ Fin.cast hEq) then
          stepCons st (st.pos x) (st.pos y) x₀ hL st.pos
        else
          stepCons st (st.pos y) (st.pos x) (wkTermTilde x₀)
            ((eval_cast hEq _ st.val).mp (((eval_or _ _ st.val).mp hinv).resolve_left
              fun hL' ↦ hL ((eval_cast hEq fX₀ st.val).mp hL'))) st.pos
      else stepNoop st
    | .compClosure x y z c d =>
      if hcd : (∃ t₁, (st.pos x, st.pos y, t₁) ∈ st.labels ∧
            t₁.realize (st.val ∘ Fin.castLE (by omega)) = c) ∧
          (∃ t₂, (st.pos y, st.pos z, t₂) ∈ st.labels ∧
            t₂.realize (st.val ∘ Fin.castLE (by omega)) = d) then
        let t₁ := Classical.choose hcd.1
        let t₂ := Classical.choose hcd.2
        have hcomp := (eval_qfAndList _ st.val).mp st.holds
          (hEq ▸ diagGameFormula rem (st.V + 2) st.m ((st.pos x, st.pos z,
            wkTermMul (t₁.relabel (Fin.castAdd 2)) (t₂.relabel (Fin.castAdd 2))) :: lbl'))
          (by simp only [List.mem_append, List.mem_flatMap, List.mem_filterMap]
              exact Or.inl (Or.inl (Or.inr ⟨_, (Classical.choose_spec hcd.1).1,
                _, (Classical.choose_spec hcd.2).1, by simp [t₁, t₂, lbl']⟩)))
        stepCons st (st.pos x) (st.pos z)
          (wkTermMul (t₁.relabel (Fin.castAdd 2)) (t₂.relabel (Fin.castAdd 2)))
          ((eval_cast hEq _ st.val).mp hcomp) st.pos
      else stepNoop st
    | _ => stepNoop st

/-- `stepClause` preserves every existing `HasLabel` triple. -/
theorem stepClause_preserves {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q] {rem : ℕ}
    (st : GameState Q (rem + 1)) (cl : DiagClause Q)
    {u v : NodeName Q} {c : Q} (h : HasLabel st u v c) : HasLabel (stepClause st cl) u v c := by
  cases cl with
  | initA _ | initNotB _ | oneRefl _ | topAll _ _ | consistent _ _ _ | witClosure _ _ _ _ =>
    dsimp only [stepClause]
    exact stepNoop_preserves st h
  | symOne x y =>
    dsimp only [stepClause]
    split_ifs
    · exact stepCons_preserves st _ _ _ _ st.pos rfl rfl h
    · exact stepNoop_preserves st h
  | joinClosure x y c' d e hle =>
    dsimp only [stepClause]
    split_ifs
    · exact stepCons_preserves st _ _ _ _ st.pos rfl rfl h
    · exact stepCons_preserves st _ _ _ _ st.pos rfl rfl h
    · exact stepNoop_preserves st h
  | invClosure x y c' =>
    dsimp only [stepClause]
    split_ifs
    · exact stepCons_preserves st _ _ _ _ st.pos rfl rfl h
    · exact stepCons_preserves st _ _ _ _ st.pos rfl rfl h
    · exact stepNoop_preserves st h
  | compClosure x y z c' d =>
    dsimp only [stepClause]
    split_ifs
    · exact stepCons_preserves st _ _ _ _ st.pos rfl rfl h
    · exact stepNoop_preserves st h

/-- Executing `stepClause st (.symOne x y)` establishes `1` on `(y, x)` when `HasLabel st x y 1`. -/
theorem stepClause_symOne_established {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q]
    {rem : ℕ} (st : GameState Q (rem + 1)) (x y : NodeName Q) (h1 : HasLabel st x y 1) :
    HasLabel (stepClause st (.symOne x y)) y x 1 := by
  classical
  obtain ⟨t, ht_m, ht_v⟩ := h1
  dsimp only [stepClause]
  split_ifs with h1'
  · exact ⟨wkTermOne, List.mem_cons_self, realize_wkTermOne _⟩
  · exact absurd ⟨t, ht_m, ht_v⟩ h1'

/-- Executing `stepClause st (.joinClosure x y c d e hle)` establishes `d` or `e` on `(x, y)`
when `HasLabel st x y c` holds and the two fresh variables equal `d` and `e`. -/
theorem stepClause_joinClosure_established {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q]
    {rem : ℕ} (st : GameState Q (rem + 1)) (x y : NodeName Q) (c d e : Q) (hle : c ≤ d ⊔ e)
    (hc : HasLabel st x y c)
    (hx₀ : st.val (Fin.castLE (by omega : st.V + 2 ≤ st.V + 2 * (rem + 1))
      (Fin.natAdd st.V 0)) = d)
    (hx₁ : st.val (Fin.castLE (by omega : st.V + 2 ≤ st.V + 2 * (rem + 1))
      (Fin.natAdd st.V 1)) = e) :
    HasLabel (stepClause st (.joinClosure x y c d e hle)) x y d ∨
    HasLabel (stepClause st (.joinClosure x y c d e hle)) x y e := by
  classical
  obtain ⟨t, ht_m, ht_v⟩ := hc
  dsimp only [stepClause]
  split_ifs with hc' hL
  · left
    refine ⟨Term.var (Fin.natAdd st.V 0), List.mem_cons_self, ?_⟩
    simp only [stepCons, Term.realize_var, Function.comp_apply]
    exact (congrArg st.val (Fin.ext rfl)).trans hx₀
  · right
    refine ⟨Term.var (Fin.natAdd st.V 1), List.mem_cons_self, ?_⟩
    simp only [stepCons, Term.realize_var, Function.comp_apply]
    exact (congrArg st.val (Fin.ext rfl)).trans hx₁
  · exact absurd ⟨t, ht_m, ht_v, hx₀, hx₁⟩ hc'

/-- Executing `stepClause st (.invClosure x y c)` establishes `c` on `(x, y)` or `~c` on `(y, x)`
when the first fresh variable equals `c`. -/
theorem stepClause_invClosure_established {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q]
    {rem : ℕ} (st : GameState Q (rem + 1)) (x y : NodeName Q) (c : Q)
    (hx₀ : st.val (Fin.castLE (by omega : st.V + 2 ≤ st.V + 2 * (rem + 1))
      (Fin.natAdd st.V 0)) = c) :
    HasLabel (stepClause st (.invClosure x y c)) x y c ∨
    HasLabel (stepClause st (.invClosure x y c)) y x (~c) := by
  classical
  dsimp only [stepClause]
  rw [dite_eq_left hx₀]
  split_ifs with hL
  · left
    refine ⟨Term.var (Fin.natAdd st.V 0), List.mem_cons_self, ?_⟩
    simp only [stepCons, Term.realize_var, Function.comp_apply]
    exact (congrArg st.val (Fin.ext rfl)).trans hx₀
  · right
    refine ⟨wkTermTilde (Term.var (Fin.natAdd st.V 0)), List.mem_cons_self, ?_⟩
    simp only [stepCons, realize_wkTermTilde, Term.realize_var, Function.comp_apply]
    exact (congrArg HasTilde.tilde (congrArg st.val (Fin.ext rfl))).trans
      (congrArg HasTilde.tilde hx₀)

/-- Executing `stepClause st (.compClosure x y z c d)` establishes `c * d` on `(x, z)` when
`HasLabel st x y c` and `HasLabel st y z d`. -/
theorem stepClause_compClosure_established {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q]
    {rem : ℕ} (st : GameState Q (rem + 1)) (x y z : NodeName Q) (c d : Q)
    (hxy : HasLabel st x y c) (hyz : HasLabel st y z d) :
    HasLabel (stepClause st (.compClosure x y z c d)) x z (c * d) := by
  classical
  obtain ⟨t₁, ht₁_m, ht₁_v⟩ := hxy
  obtain ⟨t₂, ht₂_m, ht₂_v⟩ := hyz
  dsimp only [stepClause]
  split_ifs with hcd
  · refine ⟨wkTermMul ((Classical.choose hcd.1).relabel (Fin.castAdd 2))
        ((Classical.choose hcd.2).relabel (Fin.castAdd 2)), List.mem_cons_self, ?_⟩
    have hc' : ((st.val ∘ Fin.cast (by omega : (st.V + 2) + 2 * rem = st.V + 2 * (rem + 1))) ∘
        Fin.castLE (by omega : st.V + 2 ≤ (st.V + 2) + 2 * rem)) ∘ Fin.castAdd 2 =
        st.val ∘ Fin.castLE (by omega : st.V ≤ st.V + 2 * (rem + 1)) :=
      funext fun k ↦ congrArg st.val (Fin.ext rfl)
    simp only [stepCons, realize_wkTermMul, Term.realize_relabel]
    exact congrArg₂ (· * ·)
      ((congrArg (fun f ↦ Term.realize f _) hc').trans (Classical.choose_spec hcd.1).2)
      ((congrArg (fun f ↦ Term.realize f _) hc').trans (Classical.choose_spec hcd.2).2)
  · exact absurd ⟨⟨t₁, ht₁_m, ht₁_v⟩, ⟨t₂, ht₂_m, ht₂_v⟩⟩ hcd

/-- Single schedule item in a finite-round diagonal representation game: either a witness node
activation (`Sum.inl`) or a clause closure step (`Sum.inr`). -/
abbrev StepItem (Q : Type u) [CyclicInvolutiveUnitalDLatticeMagma Q] :=
  Sum (NodeName Q) (DiagClause Q)

/-- Execute a single `StepItem` on a `GameState`. -/
@[expose] noncomputable def stepItem {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q] {rem : ℕ}
    (st : GameState Q (rem + 1)) : StepItem Q → GameState Q rem
  | .inl w => stepWitness st w
  | .inr cl => stepClause st cl

/-- Reduction of `stepItem` on a witness node. -/
theorem stepItem_inl {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q] {rem : ℕ}
    (st : GameState Q (rem + 1)) (w : NodeName Q) :
    stepItem st (.inl w) = stepWitness st w := rfl

/-- Reduction of `stepItem` on a clause. -/
theorem stepItem_inr {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q] {rem : ℕ}
    (st : GameState Q (rem + 1)) (cl : DiagClause Q) :
    stepItem st (.inr cl) = stepClause st cl := rfl

private lemma dite_gameState_spec {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q] {rem : ℕ}
    {V₀ : ℕ} {v₀ : Fin (V₀ + 2 * (rem + 1)) → Q}
    (P : Prop) [Decidable P] (a : P → GameState Q rem) (b : ¬ P → GameState Q rem)
    (ha : ∀ h : P, ∃ hV : (a h).V = V₀ + 2,
      (a h).val = v₀ ∘ Fin.cast
        ((congrArg (· + 2 * rem) hV).trans (Nat.add_right_comm V₀ 2 (2 * rem))))
    (hb : ∀ h : ¬ P, ∃ hV : (b h).V = V₀ + 2,
      (b h).val = v₀ ∘ Fin.cast
        ((congrArg (· + 2 * rem) hV).trans (Nat.add_right_comm V₀ 2 (2 * rem)))) :
    ∃ hV : (if h : P then a h else b h).V = V₀ + 2,
      (if h : P then a h else b h).val = v₀ ∘ Fin.cast
        ((congrArg (· + 2 * rem) hV).trans (Nat.add_right_comm V₀ 2 (2 * rem))) := by
  by_cases h : P
  · exact (dite_eq_left h).symm ▸ ha h
  · exact (dite_eq_right h).symm ▸ hb h

private lemma stepNoop_spec {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q] {rem : ℕ}
    (st : GameState Q (rem + 1)) :
    ∃ (hV : (stepNoop st).V = st.V + 2),
      (stepNoop st).val = st.val ∘ Fin.cast
        ((congrArg (· + 2 * rem) hV).trans (Nat.add_right_comm st.V 2 (2 * rem))) := by
  classical
  dsimp only [stepNoop]
  exact dite_gameState_spec _ _ _ (fun _ ↦ ⟨rfl, rfl⟩) (fun _ ↦ ⟨rfl, rfl⟩)

private lemma stepItem_spec {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q] {rem : ℕ}
    (st : GameState Q (rem + 1)) (it : StepItem Q) :
    ∃ (hV : (stepItem st it).V = st.V + 2),
      (stepItem st it).val = st.val ∘ Fin.cast
        ((congrArg (· + 2 * rem) hV).trans (Nat.add_right_comm st.V 2 (2 * rem))) := by
  classical
  cases it with
  | inl w =>
    cases w with
    | init0 | init1 => exact stepNoop_spec st
    | witness u v d e =>
      dsimp only [stepItem, stepWitness]
      refine dite_gameState_spec _ _ _ (fun _ ↦ stepNoop_spec st) (fun _ ↦ ?_)
      refine dite_gameState_spec _ _ _ (fun _ ↦ ?_) (fun _ ↦ stepNoop_spec st)
      exact dite_gameState_spec _ _ _ (fun _ ↦ ⟨rfl, rfl⟩) (fun _ ↦ ⟨rfl, rfl⟩)
  | inr cl =>
    cases cl with
    | initA _ | initNotB _ | oneRefl _ | topAll _ _ | consistent _ _ _ | witClosure _ _ _ _ =>
      exact stepNoop_spec st
    | symOne x y =>
      dsimp only [stepItem, stepClause]
      exact dite_gameState_spec _ _ _ (fun _ ↦ ⟨rfl, rfl⟩) (fun _ ↦ stepNoop_spec st)
    | joinClosure x y c d e hle =>
      dsimp only [stepItem, stepClause]
      refine dite_gameState_spec _ _ _ (fun _ ↦ ?_) (fun _ ↦ stepNoop_spec st)
      exact dite_gameState_spec _ _ _ (fun _ ↦ ⟨rfl, rfl⟩) (fun _ ↦ ⟨rfl, rfl⟩)
    | invClosure x y c =>
      dsimp only [stepItem, stepClause]
      refine dite_gameState_spec _ _ _ (fun _ ↦ ?_) (fun _ ↦ stepNoop_spec st)
      exact dite_gameState_spec _ _ _ (fun _ ↦ ⟨rfl, rfl⟩) (fun _ ↦ ⟨rfl, rfl⟩)
    | compClosure x y z c d =>
      dsimp only [stepItem, stepClause]
      exact dite_gameState_spec _ _ _ (fun _ ↦ ⟨rfl, rfl⟩) (fun _ ↦ stepNoop_spec st)

/-- Every `stepItem` increases the context width `V` by `2`. -/
theorem stepItem_V {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q] {rem : ℕ}
    (st : GameState Q (rem + 1)) (it : StepItem Q) :
    (stepItem st it).V = st.V + 2 :=
  (stepItem_spec st it).1

/-- Every `stepItem` restricts `val` along `Fin.cast`. -/
theorem stepItem_val {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q] {rem : ℕ}
    (st : GameState Q (rem + 1)) (it : StepItem Q) :
    (stepItem st it).val = st.val ∘ Fin.cast
      ((congrArg (· + 2 * rem) (stepItem_V st it)).trans
        (Nat.add_right_comm st.V 2 (2 * rem))) :=
  (stepItem_spec st it).2

/-- Execute a finite list of `StepItem`s sequentially on a `GameState`. -/
@[expose] noncomputable def runItems {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q]
    {extra : ℕ} : (l : List (StepItem Q)) → GameState Q (l.length + extra) → GameState Q extra
  | [], st => Nat.zero_add extra ▸ st
  | it :: rest, st =>
    runItems rest (stepItem (Nat.add_right_comm rest.length 1 extra ▸ st) it)

/-- Reduction of `runItems` on the empty schedule. -/
theorem runItems_nil {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q] {extra : ℕ}
    (st : GameState Q (([] : List (StepItem Q)).length + extra)) :
    runItems [] st = Nat.zero_add extra ▸ st := rfl

/-- Reduction of `runItems` on a non-empty schedule. -/
theorem runItems_cons {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q] {extra : ℕ}
    (it : StepItem Q) (rest : List (StepItem Q))
    (st : GameState Q ((it :: rest).length + extra)) :
    runItems (it :: rest) st =
      runItems rest (stepItem (Nat.add_right_comm rest.length 1 extra ▸ st) it) := rfl

/-- Transporting `HasLabel` across an equality of remaining round counts. -/
theorem hasLabel_cast {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q] {r₁ r₂ : ℕ}
    (hr : r₁ = r₂) (st : GameState Q r₁) (u v : NodeName Q) (c : Q) :
    HasLabel (hr ▸ st) u v c ↔ HasLabel st u v c := by
  subst hr
  rfl

private lemma runItems_map_inr_preserves {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q]
    {extra : ℕ} (ms : List (StepItem Q)) (l : List (DiagClause Q)) (hm : l.map Sum.inr = ms)
    (st : GameState Q (ms.length + extra)) {u v : NodeName Q} {c : Q} (h : HasLabel st u v c) :
    HasLabel (runItems ms st) u v c := by
  induction ms generalizing l with
  | nil =>
    cases l with
    | nil =>
      rw [runItems_nil]
      exact (hasLabel_cast (Nat.zero_add extra) st u v c).mpr h
    | cons _ _ => cases hm
  | cons it rest ih =>
    cases l with
    | nil => cases hm
    | cons d ds =>
      simp only [List.map_cons, List.cons.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      rw [runItems_cons, stepItem_inr]
      exact ih ds rfl _ (stepClause_preserves _ d ((hasLabel_cast _ st u v c).mpr h))

/-- Running a list of clause closure items preserves every `HasLabel` triple. -/
theorem runItems_clauses_preserves {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q]
    {extra : ℕ} (l : List (DiagClause Q)) (st : GameState Q ((l.map Sum.inr).length + extra))
    {u v : NodeName Q} {c : Q} (h : HasLabel st u v c) :
    HasLabel (runItems (l.map Sum.inr) st) u v c :=
  runItems_map_inr_preserves (l.map Sum.inr) l rfl st h

/-- Recursive witness-leg activation predicate for a node name in a `GameState`. -/
@[expose] def NodeActiveIn {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q] {rem : ℕ}
    (st : GameState Q rem) : NodeName Q → Prop
  | .init0 | .init1 => True
  | .witness u v d e =>
    NodeActiveIn st u ∧ NodeActiveIn st v ∧
    HasLabel st u (.witness u v d e) d ∧ HasLabel st (.witness u v d e) v e

private lemma preserves_nodeActiveIn {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q]
    {rem₁ rem₂ : ℕ} (st₁ : GameState Q rem₁) (st₂ : GameState Q rem₂)
    (hpres : ∀ {u v : NodeName Q} {c : Q}, HasLabel st₁ u v c → HasLabel st₂ u v c)
    (x : NodeName Q) (hx : NodeActiveIn st₁ x) : NodeActiveIn st₂ x := by
  induction x with
  | init0 | init1 => trivial
  | witness _ _ _ _ ihu ihv => exact ⟨ihu hx.1, ihv hx.2.1, hpres hx.2.2.1, hpres hx.2.2.2⟩

/-- Every `stepNoop` preserves `NodeActiveIn`. -/
theorem stepNoop_preserves_nodeActiveIn {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q]
    {rem : ℕ} (st : GameState Q (rem + 1)) (x : NodeName Q) (hx : NodeActiveIn st x) :
    NodeActiveIn (stepNoop st) x :=
  preserves_nodeActiveIn st (stepNoop st) (stepNoop_preserves st) x hx

/-- Every `stepClause` preserves `NodeActiveIn`. -/
theorem stepClause_preserves_nodeActiveIn {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q]
    {rem : ℕ} (st : GameState Q (rem + 1)) (cl : DiagClause Q) (x : NodeName Q)
    (hx : NodeActiveIn st x) : NodeActiveIn (stepClause st cl) x :=
  preserves_nodeActiveIn st (stepClause st cl) (stepClause_preserves st cl) x hx

/-- If `NodeActiveIn st x` holds while `w₀ = .witness u v d e` is not yet established in `st`,
then `x ≠ w₀` and `stepWitness st w₀` preserves `NodeActiveIn st x`. -/
theorem stepWitness_preserves_nodeActiveIn {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q]
    {rem : ℕ} (st : GameState Q (rem + 1)) (u v : NodeName Q) (d e : Q)
    (hdone : ¬ (HasLabel st u (.witness u v d e) d ∧ HasLabel st (.witness u v d e) v e))
    (x : NodeName Q) (hx : NodeActiveIn st x) :
    x ≠ .witness u v d e ∧ NodeActiveIn (stepWitness st (.witness u v d e)) x := by
  induction x with
  | init0 | init1 => exact ⟨(by intro h; cases h), trivial⟩
  | witness u' v' d' e' ihu ihv =>
    have hne : NodeName.witness u' v' d' e' ≠ .witness u v d e := by
      intro h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := NodeName.witness.inj h
      exact hdone ⟨hx.2.2.1, hx.2.2.2⟩
    obtain ⟨hu_ne, hu_act⟩ := ihu hx.1
    obtain ⟨hv_ne, hv_act⟩ := ihv hx.2.1
    exact ⟨hne, hu_act, hv_act,
      stepWitness_preserves st (.witness u v d e) hu_ne hne hx.2.2.1,
      stepWitness_preserves st (.witness u v d e) hne hv_ne hx.2.2.2⟩

/-- Every `stepItem` preserves `NodeActiveIn`. -/
theorem stepItem_preserves_nodeActiveIn {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q]
    {rem : ℕ} (st : GameState Q (rem + 1)) (it : StepItem Q) (x : NodeName Q)
    (hx : NodeActiveIn st x) : NodeActiveIn (stepItem st it) x := by
  classical
  cases it with
  | inr cl => exact stepClause_preserves_nodeActiveIn st cl x hx
  | inl w =>
    cases w with
    | init0 | init1 =>
      dsimp only [stepItem, stepWitness]
      exact stepNoop_preserves_nodeActiveIn st x hx
    | witness u v d e =>
      let w₀ : NodeName Q := .witness u v d e
      by_cases hdone : HasLabel st u w₀ d ∧ HasLabel st w₀ v e
      · have heq : stepWitness st w₀ = stepNoop st := by
          dsimp only [stepWitness]
          exact dite_eq_left hdone
        dsimp only [stepItem]
        rw [heq]
        exact stepNoop_preserves_nodeActiveIn st x hx
      · exact (stepWitness_preserves_nodeActiveIn st u v d e hdone x hx).2

/-- Witness node `.witness u v d e` is active after `stepWitness st (.witness u v d e)` when
`u`, `v` are active, `(u, v)` carries `d * e`, and the fresh variables equal `d`, `e`. -/
theorem stepWitness_nodeActiveIn_self {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q]
    {rem : ℕ} (st : GameState Q (rem + 1)) (u v : NodeName Q) (d e : Q)
    (hu : NodeActiveIn st u) (hv : NodeActiveIn st v) (hde : HasLabel st u v (d * e))
    (hx₀ : st.val (Fin.castLE (by omega : st.V + 2 ≤ st.V + 2 * (rem + 1))
      (Fin.natAdd st.V 0)) = d)
    (hx₁ : st.val (Fin.castLE (by omega : st.V + 2 ≤ st.V + 2 * (rem + 1))
      (Fin.natAdd st.V 1)) = e) :
    NodeActiveIn (stepWitness st (.witness u v d e)) (.witness u v d e) := by
  have hest := stepWitness_established st u v d e hde hx₀ hx₁
  have hu' := stepItem_preserves_nodeActiveIn st (.inl (.witness u v d e)) u hu
  have hv' := stepItem_preserves_nodeActiveIn st (.inl (.witness u v d e)) v hv
  exact ⟨hu', hv', hest.1, hest.2⟩

/-- A triple `(u, v, c)` is `GoodTriple` in `st` if it is labeled in `st` and both endpoint nodes
`u` and `v` are recursively witness-active in `st`. -/
@[expose] def GoodTriple {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q] {rem : ℕ}
    (st : GameState Q rem) (p : NodeName Q × NodeName Q × Q) : Prop :=
  HasLabel st p.1 p.2.1 p.2.2 ∧ NodeActiveIn st p.1 ∧ NodeActiveIn st p.2.1

/-- Transporting `GoodTriple` across an equality of remaining round counts. -/
theorem goodTriple_cast {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q] {r₁ r₂ : ℕ}
    (hr : r₁ = r₂) (st : GameState Q r₁) (p : NodeName Q × NodeName Q × Q) :
    GoodTriple (hr ▸ st) p ↔ GoodTriple st p := by
  subst hr
  rfl

/-- Every `stepItem` preserves `GoodTriple`. -/
theorem stepItem_preserves_goodTriple {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q]
    {rem : ℕ} (st : GameState Q (rem + 1)) (it : StepItem Q)
    {p : NodeName Q × NodeName Q × Q} (hp : GoodTriple st p) :
    GoodTriple (stepItem st it) p := by
  classical
  cases it with
  | inr cl =>
    exact ⟨stepClause_preserves st cl hp.1,
      stepClause_preserves_nodeActiveIn st cl p.1 hp.2.1,
      stepClause_preserves_nodeActiveIn st cl p.2.1 hp.2.2⟩
  | inl w =>
    cases w with
    | init0 | init1 =>
      dsimp only [stepItem, stepWitness]
      exact ⟨stepNoop_preserves st hp.1,
        stepNoop_preserves_nodeActiveIn st p.1 hp.2.1,
        stepNoop_preserves_nodeActiveIn st p.2.1 hp.2.2⟩
    | witness u v d e =>
      let w₀ : NodeName Q := .witness u v d e
      by_cases hdone : HasLabel st u w₀ d ∧ HasLabel st w₀ v e
      · have heq : stepWitness st w₀ = stepNoop st := by
          dsimp only [stepWitness]
          exact dite_eq_left hdone
        dsimp only [stepItem]
        rw [heq]
        exact ⟨stepNoop_preserves st hp.1,
          stepNoop_preserves_nodeActiveIn st p.1 hp.2.1,
          stepNoop_preserves_nodeActiveIn st p.2.1 hp.2.2⟩
      · obtain ⟨hp1, ha1⟩ := stepWitness_preserves_nodeActiveIn st u v d e hdone p.1 hp.2.1
        obtain ⟨hp2, ha2⟩ := stepWitness_preserves_nodeActiveIn st u v d e hdone p.2.1 hp.2.2
        exact ⟨stepWitness_preserves st w₀ hp1 hp2 hp.1, ha1, ha2⟩

/-- Running any finite schedule `l` preserves `GoodTriple`. -/
theorem runItems_preserves_goodTriple {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q]
    {extra : ℕ} (l : List (StepItem Q)) (st : GameState Q (l.length + extra))
    {p : NodeName Q × NodeName Q × Q} (hp : GoodTriple st p) :
    GoodTriple (runItems l st) p := by
  induction l with
  | nil => exact (goodTriple_cast (Nat.zero_add extra) st p).mpr hp
  | cons it rest ih =>
    have h' := (goodTriple_cast (Nat.add_right_comm rest.length 1 extra) st p).mpr hp
    exact ih _ (stepItem_preserves_goodTriple _ it h')

/-- Pair of algebra elements assigned to the two fresh variables introduced by a `StepItem`. -/
@[expose] def itemVal {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q] : StepItem Q → Q × Q
  | .inl (.witness _ _ d e) => (d, e)
  | .inr (.joinClosure _ _ _ d e _) => (d, e)
  | .inr (.invClosure _ _ c) => (c, c)
  | _ => (⊥, ⊥)

/-- Definitional unfolding of `itemVal`. -/
theorem itemVal_def {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q] :
    (itemVal : StepItem Q → Q × Q) = fun
      | .inl (.witness _ _ d e) => (d, e)
      | .inr (.joinClosure _ _ _ d e _) => (d, e)
      | .inr (.invClosure _ _ c) => (c, c)
      | _ => (⊥, ⊥) := by
  funext it; rcases it with w | cl
  · cases w <;> rfl
  · cases cl <;> rfl

/-- Pre-built valuation vector supplying `(a, b)` in slots `0, 1` and `itemVal it` for each step
item in the schedule `l`. -/
@[expose] def buildVal {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q]
    (a b : Q) : (l : List (StepItem Q)) → Fin (2 + 2 * l.length) → Q
  | [] => ![a, b]
  | it :: rest =>
    have hEq : (2 + 2 * rest.length) + 2 = 2 + 2 * (it :: rest).length := by
      simp only [List.length_cons]
      omega
    (Fin.append (buildVal a b rest) ![(itemVal it).1, (itemVal it).2]) ∘ Fin.cast hEq.symm

/-- Definitional unfolding of `buildVal` on the empty schedule. -/
theorem buildVal_nil {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q] (a b : Q) :
    buildVal a b [] = ![a, b] := rfl

/-- Definitional unfolding of `buildVal` on a cons schedule. -/
theorem buildVal_cons {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q]
    (a b : Q) (it : StepItem Q) (rest : List (StepItem Q)) :
    buildVal a b (it :: rest) =
      have hEq : (2 + 2 * rest.length) + 2 = 2 + 2 * (it :: rest).length := by
        simp only [List.length_cons]
        omega
      (Fin.append (buildVal a b rest) ![(itemVal it).1, (itemVal it).2]) ∘
        Fin.cast hEq.symm := rfl

private lemma buildVal_init {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q]
    (a b : Q) (l : List (StepItem Q)) (i : Fin 2) :
    buildVal a b l ⟨i.1, by omega⟩ = ![a, b] i := by
  induction l with
  | nil => rfl
  | cons it rest ih =>
    simp only [buildVal, Function.comp_apply, Fin.cast_mk]
    have hi : (⟨i.1, by omega⟩ : Fin ((2 + 2 * rest.length) + 2)) =
        Fin.castAdd 2 ⟨i.1, by omega⟩ := rfl
    rw [hi, Fin.append_left]
    exact ih

/-- Entry `0` of `buildVal a b l` is `a`. -/
theorem buildVal_zero {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q]
    (a b : Q) (l : List (StepItem Q)) : buildVal a b l ⟨0, by omega⟩ = a :=
  buildVal_init a b l 0

/-- Entry `1` of `buildVal a b l` is `b`. -/
theorem buildVal_one {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q]
    (a b : Q) (l : List (StepItem Q)) : buildVal a b l ⟨1, by omega⟩ = b :=
  buildVal_init a b l 1

private lemma buildVal_head {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q]
    (a b : Q) (it : StepItem Q) (rest : List (StepItem Q)) (j : Fin 2) :
    buildVal a b (it :: rest) ⟨2 + 2 * rest.length + j.1, by simp; omega⟩ =
      ![(itemVal it).1, (itemVal it).2] j := by
  simp only [buildVal, Function.comp_apply, Fin.cast_mk]
  have hj : (⟨2 + 2 * rest.length + j.1, by omega⟩ : Fin ((2 + 2 * rest.length) + 2)) =
      Fin.natAdd (2 + 2 * rest.length) j := Fin.ext rfl
  rw [hj, Fin.append_right]

/-- The first fresh slot of `buildVal a b (it :: rest)` equals `(itemVal it).1`. -/
theorem buildVal_head_zero {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q]
    (a b : Q) (it : StepItem Q) (rest : List (StepItem Q)) :
    buildVal a b (it :: rest) ⟨2 + 2 * rest.length, by simp⟩ = (itemVal it).1 :=
  buildVal_head a b it rest 0

/-- The second fresh slot of `buildVal a b (it :: rest)` equals `(itemVal it).2`. -/
theorem buildVal_head_one {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q]
    (a b : Q) (it : StepItem Q) (rest : List (StepItem Q)) :
    buildVal a b (it :: rest) ⟨2 + 2 * rest.length + 1,
        Nat.lt_succ_of_le (Nat.le_refl _)⟩ = (itemVal it).2 :=
  buildVal_head a b it rest 1

/-- Initial `GameState` extracted from `diagGameRootFormula` when `a ⊓ b ≠ a`. -/
noncomputable def initGameState {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q]
    (hgame : ∀ n : ℕ, ∀ v : Fin (2 + 2 * n) → Q, (diagGameRootFormula n).eval Q v)
    (l : List (StepItem Q)) (a b : Q) (hab : a ⊓ b ≠ a) : GameState Q (l.length + 0) := by
  classical
  exact
    let val : Fin (2 + 2 * (l.length + 0)) → Q := buildVal a b l ∘ Fin.cast (by omega)
    have hroot : (diagGameFormula (l.length + 0) 2 1 initLabels1).eval Q val ∨
        (diagGameFormula (l.length + 0) 2 2 initLabels2).eval Q val := by
      have h0 := hgame (l.length + 0) val
      rw [diagGameRootFormula_def, eval_imp, eval_neg, eval_eq] at h0
      have hv0 : val ⟨0, by omega⟩ = a := buildVal_zero a b l
      have hv1 : val ⟨1, by omega⟩ = b := buildVal_one a b l
      refine (eval_or _ _ val).mp (h0 ?_)
      rw [realize_wkTermInf, Term.realize_var, Term.realize_var, hv0, hv1]
      exact hab
    if h1 : (diagGameFormula (l.length + 0) 2 1 initLabels1).eval Q val then
      { V := 2, m := 1, hm := Nat.one_pos, labels := initLabels1, val := val, holds := h1,
        pos := fun _ ↦ 0,
        refl_mem := fun i ↦ by
          fin_cases i
          simp [initLabels1_def],
        top_mem := fun i j ↦ by
          fin_cases i
          fin_cases j
          simp [initLabels1_def] }
    else
      { V := 2, m := 2, hm := Nat.zero_lt_two, labels := initLabels2, val := val,
        holds := hroot.resolve_left h1,
        pos := fun x ↦ if x = .init0 then 0 else 1,
        refl_mem := fun i ↦ by fin_cases i <;> simp [initLabels2_def],
        top_mem := fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [initLabels2_def] }

private lemma dite_init_spec {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q] {rem : ℕ}
    {v₀ : Fin (2 + 2 * rem) → Q}
    (P : Prop) [Decidable P] (a : P → GameState Q rem) (b : ¬ P → GameState Q rem)
    (ha : ∀ h : P, ∃ hV : (a h).V = 2,
      (a h).val = v₀ ∘ Fin.cast (congrArg (· + 2 * rem) hV))
    (hb : ∀ h : ¬ P, ∃ hV : (b h).V = 2,
      (b h).val = v₀ ∘ Fin.cast (congrArg (· + 2 * rem) hV)) :
    ∃ hV : (if h : P then a h else b h).V = 2,
      (if h : P then a h else b h).val = v₀ ∘ Fin.cast (congrArg (· + 2 * rem) hV) := by
  by_cases h : P
  · exact (dite_eq_left h).symm ▸ ha h
  · exact (dite_eq_right h).symm ▸ hb h

private lemma initGameState_spec {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q]
    (hgame : ∀ n : ℕ, ∀ v : Fin (2 + 2 * n) → Q, (diagGameRootFormula n).eval Q v)
    (l : List (StepItem Q)) (a b : Q) (hab : a ⊓ b ≠ a) :
    ∃ hV : (initGameState hgame l a b hab).V = 2,
      (initGameState hgame l a b hab).val =
        buildVal a b l ∘ Fin.cast (congrArg (· + 2 * (l.length + 0)) hV) := by
  classical
  dsimp only [initGameState]
  exact dite_init_spec _ _ _ (fun _ ↦ ⟨rfl, rfl⟩) (fun _ ↦ ⟨rfl, rfl⟩)

/-- Initial `GameState` has context width `V = 2`. -/
theorem initGameState_V {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q]
    (hgame : ∀ n : ℕ, ∀ v : Fin (2 + 2 * n) → Q, (diagGameRootFormula n).eval Q v)
    (l : List (StepItem Q)) (a b : Q) (hab : a ⊓ b ≠ a) :
    (initGameState hgame l a b hab).V = 2 :=
  (initGameState_spec hgame l a b hab).1

/-- Initial `GameState` valuation vector equals `buildVal a b l` up to `Fin.cast`. -/
theorem initGameState_val {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q]
    (hgame : ∀ n : ℕ, ∀ v : Fin (2 + 2 * n) → Q, (diagGameRootFormula n).eval Q v)
    (l : List (StepItem Q)) (a b : Q) (hab : a ⊓ b ≠ a) :
    (initGameState hgame l a b hab).val =
      buildVal a b l ∘ Fin.cast (congrArg (· + 2 * (l.length + 0))
        (initGameState_V hgame l a b hab)) :=
  (initGameState_spec hgame l a b hab).2

/-- Initial `GameState` satisfies `GoodTriple` on `(.init0, .init1, a)` and
`(.init1, .init0, ~b)`. -/
theorem initGameState_init_labels {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q]
    (hgame : ∀ n : ℕ, ∀ v : Fin (2 + 2 * n) → Q, (diagGameRootFormula n).eval Q v)
    (l : List (StepItem Q)) (a b : Q) (hab : a ⊓ b ≠ a) :
    GoodTriple (initGameState hgame l a b hab) (.init0, .init1, a) ∧
    GoodTriple (initGameState hgame l a b hab) (.init1, .init0, ~b) := by
  dsimp only [initGameState]
  split_ifs
  · exact ⟨⟨⟨Term.var 0, by simp [initLabels1_def], buildVal_zero a b l⟩, trivial, trivial⟩,
      ⟨⟨wkTermTilde (Term.var 1), by simp [initLabels1_def],
        by simp only [realize_wkTermTilde, Term.realize_var, Function.comp_apply]
           exact congrArg _ (buildVal_one a b l)⟩, trivial, trivial⟩⟩
  · exact ⟨⟨⟨Term.var 0, by simp [initLabels2_def], buildVal_zero a b l⟩, trivial, trivial⟩,
      ⟨⟨wkTermTilde (Term.var 1), by simp [initLabels2_def],
        by simp only [realize_wkTermTilde, Term.realize_var, Function.comp_apply]
           exact congrArg _ (buildVal_one a b l)⟩, trivial, trivial⟩⟩

/-- A terminal `GameState Q 0` cannot simultaneously label `(x, y)` with `c` and `(y, x)` with
`~c`. -/
theorem consistent_of_gameState_zero {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q]
    (st : GameState Q 0) (x y : NodeName Q) (c : Q) :
    ¬ (HasLabel st x y c ∧ HasLabel st y x (~c)) := by
  rintro ⟨⟨t₁, ht₁_m, ht₁_v⟩, ⟨t₂, ht₂_m, ht₂_v⟩⟩
  have hmem : QFFormula.neg (QFFormula.eq t₁ (wkTermTilde t₂)) ∈
      st.labels.flatMap fun e₁ ↦ st.labels.filterMap fun e₂ ↦
        if e₁.1 = e₂.2.1 ∧ e₁.2.1 = e₂.1 then
          some (.neg (.eq e₁.2.2 (wkTermTilde e₂.2.2)))
        else none := by
    simp only [List.mem_flatMap, List.mem_filterMap]
    exact ⟨_, ht₁_m, _, ht₂_m, by simp⟩
  have hholds := (eval_qfAndList _ st.val).mp st.holds (.neg (.eq t₁ (wkTermTilde t₂))) hmem
  rw [eval_neg, eval_eq] at hholds
  apply hholds
  have hv1 : t₁.realize st.val = c := by simpa using ht₁_v
  have hv2 : t₂.realize st.val = ~c := by simpa using ht₂_v
  simp [hv1, hv2, realize_wkTermTilde, CyclicInvolutiveUnitalDLatticeMagma.tilde_tilde]

private lemma gameState_cast_trans {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q]
    {a b c : ℕ} (h1 : a = b) (h2 : b = c) (st : GameState Q a) :
    (h2 ▸ (h1 ▸ st)) = ((h1.trans h2) ▸ st) := by
  subst h1 h2
  rfl

private lemma stepItem_cast {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q]
    {r₁ r₂ r₃ : ℕ} (h1 : r₁ = r₂ + 1) (h2 : r₂ = r₃) (h3 : r₁ = r₃ + 1)
    (st : GameState Q r₁) (it : StepItem Q) :
    (h2 ▸ stepItem (h1 ▸ st) it) = stepItem (h3 ▸ st) it := by
  subst h1 h2
  rfl

/-- Running a concatenated schedule `l₁ ++ l₂` equals running `l₁` followed by `l₂`. -/
theorem runItems_append {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q]
    {extra : ℕ} (l₁ l₂ : List (StepItem Q))
    (st : GameState Q ((l₁ ++ l₂).length + extra)) :
    runItems (l₁ ++ l₂) st =
      runItems l₂ (runItems l₁ ((by simp [List.length_append, Nat.add_assoc] :
        (l₁ ++ l₂).length + extra = l₁.length + (l₂.length + extra)) ▸ st)) := by
  induction l₁ generalizing extra with
  | nil =>
    dsimp [runItems]
    rw [gameState_cast_trans]
  | cons it rest ih =>
    dsimp [runItems]
    have hmid : (rest ++ l₂).length + extra = rest.length + (l₂.length + extra) := by
      simp [List.length_append, Nat.add_assoc]
    rw [gameState_cast_trans,
      ← stepItem_cast (r₂ := (rest ++ l₂).length + extra)
        (by simp only [List.length_cons, List.length_append]
            omega) hmid _ st it]
    exact ih _

end

end Papers.arxiv_2301_02213

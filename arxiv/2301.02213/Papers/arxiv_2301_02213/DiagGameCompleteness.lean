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

public import Papers.arxiv_2301_02213.DiagGameCompactness

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Topology.Separation.Hausdorff

/-!
# Tychonoff Compactness and Schedule Completeness for the Diagonal Representation Game

Formalization of the compactness and separating-homomorphism construction for Section 5 of Peter
Jipsen and Jaš Šemrl, *Representable and diagonally representable weakening relation algebras*
(`arXiv:2301.02213v1`).

## Main declarations

- `DiagClause.triples`: finite set of node-pair triples referenced by a local clause.
- `NodeName.isActive`, `DiagClause.IsActiveFor`: recursive witness-leg activation under a
  Boolean assignment `f : NodeName Q × NodeName Q × Q → Bool`.
- `exists_valuation_of_finset_clauses`: finite-clause satisfiability via bounded schedule
  stabilization on `GameState`.
- `exists_valuation_all_diagClauses`: global Boolean valuation satisfying all valid clauses via
  Tychonoff compactness on the Cantor cube `{0, 1}^{NodeName Q × NodeName Q × Q}`.
- `exists_discrete_hom_separating`: extraction of a discrete-poset weakening relation algebra
  homomorphism `h : Q → WeakeningRel X` separating `a` and `b` whenever `a ⊓ b ≠ a`.

## Source correspondence

From `main.tex` (`arXiv:2301.02213v1`), Section 5
(`main.tex:671-677`):
- `exists_valuation_of_finset_clauses`, `exists_valuation_all_diagClauses`: compactness argument
  from finite-round winning strategies in the diagonal representation game to an infinite
  consistent labeled witness graph.
- `exists_discrete_hom_separating`: quotient construction over `1`-labeled active nodes yielding a
  homomorphism into `WeakeningRel X` over a discrete poset `(X, =)`.
-/

namespace Papers.arxiv_2301_02213

open FirstOrder FirstOrder.Language

universe u

public section

/-- Finite set of labeled triples referenced by a `DiagClause`. -/
@[expose] def DiagClause.triples {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q]
    [DecidableEq Q] :
    DiagClause Q → Finset (NodeName Q × NodeName Q × Q)
  | .initA a => {(.init0, .init1, a)}
  | .initNotB b => {(.init1, .init0, ~b)}
  | .oneRefl x => {(x, x, 1)}
  | .topAll x y => {(x, y, ⊤)}
  | .consistent x y c => {(x, y, c), (y, x, ~c)}
  | .symOne x y => {(x, y, 1), (y, x, 1)}
  | .joinClosure x y c d e _ => {(x, y, c), (x, y, d), (x, y, e)}
  | .invClosure x y c => {(x, y, c), (y, x, ~c)}
  | .compClosure x y z c d => {(x, y, c), (y, z, d), (x, z, c * d)}
  | .witClosure x y d e =>
    {(x, y, d * e), (x, .witness x y d e, d), (.witness x y d e, y, e)}

/-- Recursive Boolean witness-leg activation predicate for a `NodeName` under an assignment `f`. -/
@[expose] def NodeName.isActive {Q : Type u} (f : NodeName Q × NodeName Q × Q → Bool) :
    NodeName Q → Bool
  | .init0 => true
  | .init1 => true
  | .witness u v d e =>
    u.isActive f && v.isActive f && f (u, .witness u v d e, d) && f (.witness u v d e, v, e)

/-- Clause activation condition requiring all endpoints of a `DiagClause` to be active under `f`. -/
@[expose] def DiagClause.IsActiveFor {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q]
    (f : NodeName Q × NodeName Q × Q → Bool) : DiagClause Q → Prop
  | .initA _ | .initNotB _ => True
  | .oneRefl x => x.isActive f = true
  | .topAll x y | .consistent x y _ | .symOne x y | .joinClosure x y _ _ _ _
  | .invClosure x y _ | .witClosure x y _ _ => x.isActive f = true ∧ y.isActive f = true
  | .compClosure x y z _ _ => x.isActive f = true ∧ y.isActive f = true ∧ z.isActive f = true

private lemma isClosed_diagClause {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q]
    (cl : DiagClause Q) :
    let _ : TopologicalSpace Bool := ⊥
    IsClosed {f : NodeName Q × NodeName Q × Q → Bool | cl.holds f} := by
  let _ : TopologicalSpace Bool := ⊥
  have _ : DiscreteTopology Bool := ⟨rfl⟩
  have hevT : ∀ p : NodeName Q × NodeName Q × Q,
      IsClosed {f : NodeName Q × NodeName Q × Q → Bool | f p = true} := fun p ↦
    isClosed_eq (continuous_apply p) continuous_const
  have hevF : ∀ p : NodeName Q × NodeName Q × Q,
      IsClosed {f : NodeName Q × NodeName Q × Q → Bool | f p = false} := fun p ↦
    isClosed_eq (continuous_apply p) continuous_const
  cases cl with
  | initA a => exact hevT _
  | initNotB b => exact hevT _
  | oneRefl x => exact hevT _
  | topAll x y => exact hevT _
  | consistent x y c =>
    convert (hevF (x, y, c)).union (hevF (y, x, ~c)) using 1
    ext f
    cases h1 : f (x, y, c) <;> cases h2 : f (y, x, ~c) <;> simp [DiagClause.holds_def, h1, h2]
  | symOne x y =>
    convert (hevF (x, y, 1)).union (hevT (y, x, 1)) using 1
    ext f
    cases h1 : f (x, y, 1) <;> simp [DiagClause.holds_def, h1]
  | joinClosure x y c d e _ =>
    convert (hevF (x, y, c)).union ((hevT (x, y, d)).union (hevT (x, y, e))) using 1
    ext f
    cases h1 : f (x, y, c) <;> simp [DiagClause.holds_def, h1]
  | invClosure x y c => exact (hevT (x, y, c)).union (hevT (y, x, ~c))
  | compClosure x y z c d =>
    convert (hevF (x, y, c)).union ((hevF (y, z, d)).union (hevT (x, z, c * d))) using 1
    ext f
    cases h1 : f (x, y, c) <;> cases h2 : f (y, z, d) <;> simp [DiagClause.holds_def, h1, h2]
  | witClosure x y d e =>
    convert (hevF (x, y, d * e)).union
      ((hevT (x, .witness x y d e, d)).inter (hevT (.witness x y d e, y, e))) using 1
    ext f
    cases h1 : f (x, y, d * e) <;> simp [DiagClause.holds_def, h1]

private lemma isOpen_nodeActive {Q : Type u} (x : NodeName Q) :
    let _ : TopologicalSpace Bool := ⊥
    IsOpen {f : NodeName Q × NodeName Q × Q → Bool | x.isActive f = true} := by
  let _ : TopologicalSpace Bool := ⊥
  have _ : DiscreteTopology Bool := ⟨rfl⟩
  have hevT : ∀ p : NodeName Q × NodeName Q × Q,
      IsOpen {f : NodeName Q × NodeName Q × Q → Bool | f p = true} := fun p ↦ by
    have hcl : IsClosed {f : NodeName Q × NodeName Q × Q → Bool | f p = false} :=
      isClosed_eq (continuous_apply p) continuous_const
    convert hcl.isOpen_compl using 1
    ext f
    cases f p <;> simp
  induction x with
  | init0 | init1 =>
    convert isOpen_univ using 1
    ext f
    simp [NodeName.isActive]
  | witness u v d e ihu ihv =>
    convert ((ihu.inter ihv).inter (hevT (u, .witness u v d e, d))).inter
      (hevT (.witness u v d e, v, e)) using 1
    ext f
    simp [NodeName.isActive, Bool.and_eq_true, and_assoc]

private lemma isClosed_diagClauseActive {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q]
    (cl : DiagClause Q) :
    let _ : TopologicalSpace Bool := ⊥
    IsClosed {f : NodeName Q × NodeName Q × Q → Bool | cl.IsActiveFor f → cl.holds f} := by
  let _ : TopologicalSpace Bool := ⊥
  have _ : DiscreteTopology Bool := ⟨rfl⟩
  have hcl := isClosed_diagClause cl
  have hact : IsClosed {f : NodeName Q × NodeName Q × Q → Bool | ¬ cl.IsActiveFor f} := by
    cases cl with
    | initA _ | initNotB _ =>
      convert isClosed_empty using 1
      ext f
      simp [DiagClause.IsActiveFor]
    | oneRefl x =>
      convert isClosed_compl_iff.mpr (isOpen_nodeActive x) using 1
      ext f
      simp [DiagClause.IsActiveFor]
    | topAll x y | consistent x y _ | symOne x y | joinClosure x y _ _ _ _
    | invClosure x y _ | witClosure x y _ _ =>
      have h1 : IsClosed {f | ¬ x.isActive f = true} :=
        isClosed_compl_iff.mpr (isOpen_nodeActive x)
      have h2 : IsClosed {f | ¬ y.isActive f = true} :=
        isClosed_compl_iff.mpr (isOpen_nodeActive y)
      convert h1.union h2 using 1
      ext f
      simp only [DiagClause.IsActiveFor, Set.mem_union, Set.mem_ofPred_eq, Bool.not_eq_true]
      grind
    | compClosure x y z _ _ =>
      have h1 : IsClosed {f | ¬ x.isActive f = true} :=
        isClosed_compl_iff.mpr (isOpen_nodeActive x)
      have h2 : IsClosed {f | ¬ y.isActive f = true} :=
        isClosed_compl_iff.mpr (isOpen_nodeActive y)
      have h3 : IsClosed {f | ¬ z.isActive f = true} :=
        isClosed_compl_iff.mpr (isOpen_nodeActive z)
      convert h1.union (h2.union h3) using 1
      ext f
      simp only [DiagClause.IsActiveFor, Set.mem_union, Set.mem_ofPred_eq, Bool.not_eq_true]
      grind
  convert hact.union hcl using 1
  ext f
  simp [imp_iff_not_or]

private def repList {α : Type u} (xs : List α) : ℕ → List α
  | 0 => []
  | k + 1 => xs ++ repList xs k

private theorem repList_one {α : Type u} (xs : List α) : repList xs 1 = xs :=
  List.append_nil xs

private theorem repList_add {α : Type u} (xs : List α) (a b : ℕ) :
    repList xs (a + b) = repList xs a ++ repList xs b := by
  induction a with
  | zero => simp [repList]
  | succ a ih =>
    rw [Nat.succ_add]
    dsimp [repList]
    rw [ih, List.append_assoc]

private theorem repList_succ_right {α : Type u} (xs : List α) (k : ℕ) :
    repList xs (k + 1) = repList xs k ++ xs := by
  have h := repList_add xs k 1
  rwa [repList_one] at h

private lemma gameState_cast_V {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q]
    {r₁ r₂ : ℕ} (hr : r₁ = r₂) (st : GameState Q r₁) :
    (hr ▸ st).V = st.V := by
  subst hr
  rfl

private lemma gameState_cast_val {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q]
    {r₁ r₂ : ℕ} (hr : r₁ = r₂) (st : GameState Q r₁) :
    (hr ▸ st).val = st.val ∘
      Fin.cast (by rw [gameState_cast_V hr st]; exact congrArg (st.V + 2 * ·) hr.symm) := by
  subst hr
  rfl

private lemma buildVal_congr_list {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q]
    (a b : Q) {l₁ l₂ : List (StepItem Q)} (hl : l₁ = l₂) {n : ℕ}
    (h₁ : n = 2 + 2 * l₁.length) (h₂ : n = 2 + 2 * l₂.length) :
    buildVal a b l₁ ∘ Fin.cast h₁ = buildVal a b l₂ ∘ Fin.cast h₂ := by
  subst hl
  rfl

private lemma runItems_cast_list {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q]
    {extra : ℕ} {l₁ l₂ : List (StepItem Q)} (hl : l₁ = l₂)
    (st : GameState Q (l₁.length + extra)) :
    runItems l₁ st = runItems l₂ (congrArg (·.length + extra) hl ▸ st) := by
  subst hl
  rfl

private lemma runItems_cast_extra {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q]
    {e₁ e₂ : ℕ} (he : e₁ = e₂) (l : List (StepItem Q)) (st : GameState Q (l.length + e₁)) :
    (he ▸ runItems l st) = runItems l (congrArg (l.length + ·) he ▸ st) := by
  subst he
  rfl

private lemma buildVal_append_head_zero {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q]
    (a b : Q) (xs ys : List (StepItem Q)) (it : StepItem Q) :
    buildVal a b (xs ++ it :: ys) ⟨2 + 2 * ys.length, by
      simp only [List.length_append, List.length_cons]
      omega⟩ = (itemVal it).1 := by
  induction xs with
  | nil => exact buildVal_head_zero a b it ys
  | cons x xs ih =>
    simp only [List.cons_append, buildVal_cons, Function.comp_apply, Fin.cast_mk]
    have hlt : 2 + 2 * ys.length < 2 + 2 * (xs ++ it :: ys).length := by
      simp only [List.length_append, List.length_cons]
      omega
    have hk : (⟨2 + 2 * ys.length, by
        simp only [List.length_cons, List.length_append]
        omega⟩ : Fin ((2 + 2 * (xs ++ it :: ys).length) + 2)) =
        Fin.castAdd 2 ⟨2 + 2 * ys.length, hlt⟩ := rfl
    rw [hk, Fin.append_left]
    exact ih

private lemma buildVal_append_head_one {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q]
    (a b : Q) (xs ys : List (StepItem Q)) (it : StepItem Q) :
    buildVal a b (xs ++ it :: ys) ⟨2 + 2 * ys.length + 1, by
      simp only [List.length_append, List.length_cons]
      omega⟩ = (itemVal it).2 := by
  induction xs with
  | nil => exact buildVal_head_one a b it ys
  | cons x xs ih =>
    simp only [List.cons_append, buildVal_cons, Function.comp_apply, Fin.cast_mk]
    have hlt : 2 + 2 * ys.length + 1 < 2 + 2 * (xs ++ it :: ys).length := by
      simp only [List.length_append, List.length_cons]
      omega
    have hk : (⟨2 + 2 * ys.length + 1, by
        simp only [List.length_cons, List.length_append]
        omega⟩ : Fin ((2 + 2 * (xs ++ it :: ys).length) + 2)) =
        Fin.castAdd 2 ⟨2 + 2 * ys.length + 1, hlt⟩ := rfl
    rw [hk, Fin.append_left]
    exact ih

private lemma runItems_V {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q]
    {extra : ℕ} (l : List (StepItem Q)) (st : GameState Q (l.length + extra)) :
    (runItems l st).V = st.V + 2 * l.length := by
  induction l with
  | nil =>
    rw [runItems_nil, gameState_cast_V]
    simp
  | cons it rest ih =>
    have hcomm := Nat.add_right_comm rest.length 1 extra
    have hlen : (it :: rest).length = rest.length + 1 := List.length_cons
    calc (runItems (it :: rest) st).V
        = (runItems rest (stepItem (hcomm ▸ st) it)).V :=
          congrArg GameState.V (runItems_cons it rest st)
      _ = (stepItem (hcomm ▸ st) it).V + 2 * rest.length := ih _
      _ = (hcomm ▸ st).V + 2 + 2 * rest.length :=
          congrArg (· + 2 * rest.length) (stepItem_V (hcomm ▸ st) it)
      _ = st.V + 2 + 2 * rest.length :=
          congrArg (· + 2 + 2 * rest.length) (gameState_cast_V hcomm st)
      _ = st.V + 2 * (it :: rest).length := by omega

private lemma runItems_val {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q]
    (a b : Q) (full : List (StepItem Q)) {extra : ℕ}
    (l : List (StepItem Q)) (st : GameState Q (l.length + extra))
    (hV : st.V + 2 * (l.length + extra) = 2 + 2 * full.length)
    (hval : st.val = buildVal a b full ∘ Fin.cast hV) :
    (runItems l st).val = buildVal a b full ∘ Fin.cast (by
      rw [runItems_V]
      omega) := by
  induction l with
  | nil =>
    have h0 : (Nat.zero_add extra ▸ st).val = buildVal a b full ∘ Fin.cast (by
        rw [gameState_cast_V (Nat.zero_add extra) st]
        simp only [List.length_nil] at hV
        omega) := by
      rw [gameState_cast_val (Nat.zero_add extra) st, hval]
      ext i
      rfl
    exact h0
  | cons it rest ih =>
    have hcomm := Nat.add_right_comm rest.length 1 extra
    let st1 : GameState Q ((rest.length + extra) + 1) := hcomm ▸ st
    have hV1 : st1.V = st.V := gameState_cast_V hcomm st
    have hstepV : (stepItem st1 it).V = st.V + 2 := (stepItem_V st1 it).trans (congrArg (· + 2) hV1)
    have hV_next : (stepItem st1 it).V + 2 * (rest.length + extra) = 2 + 2 * full.length := by
      rw [hstepV]
      simp only [List.length_cons] at hV
      omega
    have hval_next : (stepItem st1 it).val = buildVal a b full ∘ Fin.cast hV_next := by
      rw [stepItem_val, gameState_cast_val hcomm st, hval]
      ext i
      rfl
    exact ih (stepItem st1 it) hV_next hval_next

private lemma gameState_cast_trans {Q : Type u} [CyclicInvolutiveUnitalDLatticeMagma Q]
    {a b c : ℕ} (h1 : a = b) (h2 : b = c) (st : GameState Q a) :
    (h2 ▸ (h1 ▸ st)) = ((h1.trans h2) ▸ st) := by
  subst h1 h2
  rfl

/-- Every finite set `F` of valid `DiagClause`s admits a Boolean valuation `f` satisfying every
active clause in `F`, obtained by stabilizing a sufficiently long round-robin schedule on
`GameState`. -/
theorem exists_valuation_of_finset_clauses {Q : Type u}
    [CyclicInvolutiveUnitalDLatticeMagma Q]
    (hgame : ∀ n : ℕ, ∀ v : Fin (2 + 2 * n) → Q, (diagGameRootFormula n).eval Q v)
    (a b : Q) (hab : a ⊓ b ≠ a) (F : Finset (DiagClause Q))
    (hF : ∀ cl ∈ F, cl.IsValidFor a b) :
    ∃ f : NodeName Q × NodeName Q × Q → Bool,
      ∀ cl ∈ F, cl.IsActiveFor f → cl.holds f := by
  classical
  let rawNodes : List (NodeName Q) :=
    (.init0 :: .init1 :: F.toList.flatMap DiagClause.ancestors).dedup
  let wits : List (NodeName Q) := rawNodes.filter NodeName.isWitness
  let cls : List (DiagClause Q) := F.toList
  let T : Finset (NodeName Q × NodeName Q × Q) := F.biUnion DiagClause.triples
  obtain ⟨oneRound, honeRound_def⟩ :
      ∃ r : List (StepItem Q), r = wits.map Sum.inl ++ cls.map Sum.inr := ⟨_, rfl⟩
  let N := T.card + 1
  let sched : List (StepItem Q) := repList oneRound N
  have hrev_len : sched.reverse.length + 0 = sched.length + 0 := by simp
  obtain ⟨stInit, hstInit_V, hstInit_val, hstInit_lbl⟩ :
      ∃ (s : GameState Q (sched.length + 0)) (hV : s.V = 2),
        s.val = buildVal a b sched.reverse ∘ Fin.cast (by
          rw [hV, List.length_reverse]
          omega) ∧
        (GoodTriple s (.init0, .init1, a) ∧ GoodTriple s (.init1, .init0, ~b)) :=
    ⟨hrev_len ▸ initGameState hgame sched.reverse a b hab,
      (gameState_cast_V hrev_len _).trans (initGameState_V hgame sched.reverse a b hab),
      by
        rw [gameState_cast_val hrev_len _, initGameState_val hgame sched.reverse a b hab]
        ext i
        rfl,
      ⟨(goodTriple_cast hrev_len _ _).mpr (initGameState_init_labels hgame sched.reverse a b hab).1,
       (goodTriple_cast hrev_len _ _).mpr
         (initGameState_init_labels hgame sched.reverse a b hab).2⟩⟩
  have hsched_split : ∀ k : Fin (N + 1),
      sched.length + 0 =
        (repList oneRound k.1).length + ((repList oneRound (N - k.1)).length + 0) := by
    intro k
    have hsp : N = k.1 + (N - k.1) := (Nat.add_sub_of_le (Nat.le_of_lt_succ k.2)).symm
    have hrep : sched = repList oneRound k.1 ++ repList oneRound (N - k.1) := by
      dsimp only [sched]
      conv_lhs => rw [hsp]
      exact repList_add oneRound k.1 (N - k.1)
    rw [hrep, List.length_append, Nat.add_assoc]
  let stAt : (k : Fin (N + 1)) → GameState Q ((repList oneRound (N - k.1)).length + 0) := fun k ↦
    runItems (repList oneRound k.1) (hsched_split k ▸ stInit)
  have hstAt_V_val : ∀ (k : Fin (N + 1)),
      (stAt k).V = 2 + 2 * (repList oneRound k.1).length ∧
      (stAt k).val = buildVal a b sched.reverse ∘ Fin.cast (by
        rw [runItems_V, gameState_cast_V, hstInit_V]
        have hlen := hsched_split k
        simp only [Nat.add_zero] at hlen ⊢
        omega) := by
    intro k
    have hinitV : (hsched_split k ▸ stInit).V = 2 :=
      (gameState_cast_V (hsched_split k) stInit).trans hstInit_V
    have hV0 : (hsched_split k ▸ stInit).V +
        2 * ((repList oneRound k.1).length + ((repList oneRound (N - k.1)).length + 0)) =
        2 + 2 * sched.reverse.length := by
      have hlen := hsched_split k
      simp only [Nat.add_zero] at hinitV hlen ⊢
      rw [hinitV, ← hlen, List.length_reverse]
    have hinitVal : (hsched_split k ▸ stInit).val =
        buildVal a b sched.reverse ∘ Fin.cast hV0 := by
      rw [gameState_cast_val (hsched_split k) stInit, hstInit_val]
      ext i
      rfl
    refine ⟨?_, ?_⟩
    · dsimp only [stAt]
      rw [runItems_V, hinitV]
    · dsimp only [stAt]
      exact runItems_val a b sched.reverse (repList oneRound k.1) (hsched_split k ▸ stInit)
        hV0 hinitVal
  have hstAt_succ : ∀ (k : Fin N),
      ∃ (hStep : (repList oneRound (N - k.1)).length + 0 =
        oneRound.length + ((repList oneRound (N - (k.1 + 1))).length + 0)),
      stAt k.succ = runItems oneRound (hStep ▸ stAt k.castSucc) := by
    intro k
    have hsub : N - k.1 = 1 + (N - (k.1 + 1)) := by omega
    have hStep : (repList oneRound (N - k.1)).length + 0 =
        oneRound.length + ((repList oneRound (N - (k.1 + 1))).length + 0) := by
      rw [hsub, repList_add, repList_one, List.length_append, Nat.add_assoc]
    refine ⟨hStep, ?_⟩
    have hrec : repList oneRound (k.1 + 1) = repList oneRound k.1 ++ oneRound :=
      repList_succ_right oneRound k.1
    have hlen_app : sched.length + 0 =
        (repList oneRound k.1 ++ oneRound).length +
          ((repList oneRound (N - (k.1 + 1))).length + 0) := by
      rw [← hrec]
      exact hsched_split k.succ
    dsimp only [stAt, Fin.val_succ, Fin.val_castSucc]
    rw [runItems_cast_list (extra := (repList oneRound (N - (k.1 + 1))).length + 0) hrec
      (hsched_split k.succ ▸ stInit)]
    have hc_in :
        (congrArg (·.length + ((repList oneRound (N - (k.1 + 1))).length + 0)) hrec ▸
          (hsched_split k.succ ▸ stInit)) = (hlen_app ▸ stInit) :=
      gameState_cast_trans (hsched_split k.succ)
        (congrArg (·.length + ((repList oneRound (N - (k.1 + 1))).length + 0)) hrec) stInit
    rw [hc_in, runItems_append (extra := (repList oneRound (N - (k.1 + 1))).length + 0)
        (repList oneRound k.1) oneRound (hlen_app ▸ stInit),
      runItems_cast_extra hStep (repList oneRound k.1) (hsched_split k.castSucc ▸ stInit)]
    congr 1
    rw [gameState_cast_trans, gameState_cast_trans]
  let S : Fin (N + 1) → Finset (NodeName Q × NodeName Q × Q) := fun k ↦
    T.filter (fun p ↦ GoodTriple (stAt k) p)
  have hS_mono : ∀ k : Fin N, S k.castSucc ⊆ S k.succ := by
    intro k p hp
    simp only [S, Finset.mem_filter] at hp ⊢
    obtain ⟨hStep, heq⟩ := hstAt_succ k
    refine ⟨hp.1, ?_⟩
    rw [heq]
    exact runItems_preserves_goodTriple oneRound _
      ((goodTriple_cast hStep (stAt k.castSucc) p).mpr hp.2)
  have hex_stable : ∃ k : Fin N, S k.castSucc = S k.succ := by
    by_contra hne
    push Not at hne
    have hcard : ∀ m : ℕ, (hm : m ≤ N) → m ≤ (S ⟨m, Nat.lt_succ_of_le hm⟩).card := by
      intro m
      induction m with
      | zero => intro _; exact Nat.zero_le _
      | succ m ih =>
        intro hm
        have hlt : S ⟨m, by omega⟩ ⊂ S ⟨m + 1, by omega⟩ :=
          lt_of_le_of_ne (hS_mono ⟨m, by omega⟩) (hne ⟨m, by omega⟩)
        have hclt := Finset.card_lt_card hlt
        have ihm := ih (by omega)
        omega
    have hNle := hcard N le_rfl
    have hleT : (S ⟨N, Nat.lt_succ_self N⟩).card ≤ T.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    omega
  obtain ⟨k, hk_eq⟩ := hex_stable
  obtain ⟨hStep, heq_st⟩ := hstAt_succ k
  let st0 := hStep ▸ stAt k.castSucc
  let stStar := stAt k.succ
  have hstStar_eq : stStar = runItems oneRound st0 := heq_st
  have hS_iff : ∀ p ∈ T, GoodTriple stStar p ↔ GoodTriple st0 p := by
    intro p hpT
    have hmem : p ∈ S k.succ ↔ p ∈ S k.castSucc := by rw [hk_eq]
    simp only [S, Finset.mem_filter, hpT, true_and] at hmem
    exact hmem.trans (goodTriple_cast hStep (stAt k.castSucc) p).symm
  have hst0_V_val :
      ∃ hV0 : st0.V = 2 + 2 * (repList oneRound k.1).length,
      st0.val = buildVal a b sched.reverse ∘ Fin.cast (by
        rw [hV0]
        have hlen := hsched_split k.castSucc
        simp only [Fin.val_castSucc, Nat.add_zero] at hlen ⊢
        omega) := by
    obtain ⟨hV, hval⟩ := hstAt_V_val k.castSucc
    refine ⟨(gameState_cast_V hStep (stAt k.castSucc)).trans hV, ?_⟩
    rw [gameState_cast_val hStep (stAt k.castSucc), hval]
    ext i
    rfl
  have hrun_mid : ∀ (l₁ l₂ : List (StepItem Q)) (it : StepItem Q),
      oneRound = l₁ ++ it :: l₂ →
      ∃ stMid : GameState Q (l₂.length + ((repList oneRound (N - (k.1 + 1))).length + 0) + 1),
        (∀ q, GoodTriple st0 q → GoodTriple stMid q) ∧
        (∀ q, GoodTriple (stepItem stMid it) q → GoodTriple stStar q) ∧
        stStar = runItems (extra := (repList oneRound (N - (k.1 + 1))).length + 0)
          l₂ (stepItem stMid it) ∧
        stMid.val (Fin.castLE
          (n := stMid.V + 2)
          (m := stMid.V + 2 * (l₂.length + ((repList oneRound (N - (k.1 + 1))).length + 0) + 1))
          (by omega) (Fin.natAdd stMid.V 0)) = (itemVal it).1 ∧
        stMid.val (Fin.castLE
          (n := stMid.V + 2)
          (m := stMid.V + 2 * (l₂.length + ((repList oneRound (N - (k.1 + 1))).length + 0) + 1))
          (by omega) (Fin.natAdd stMid.V 1)) = (itemVal it).2 := by
    intro l₁ l₂ it heqR
    let extra := l₂.length + ((repList oneRound (N - (k.1 + 1))).length + 0)
    have hlenR : oneRound.length + ((repList oneRound (N - (k.1 + 1))).length + 0) =
        l₁.length + (extra + 1) := by
      have hlen_one : oneRound.length = l₁.length + (l₂.length + 1) := by
        rw [heqR, List.length_append, List.length_cons]
      dsimp only [extra]
      omega
    let stA : GameState Q (l₁.length + (extra + 1)) := hlenR ▸ st0
    have hVA : stA.V + 2 * (l₁.length + (extra + 1)) = 2 + 2 * sched.reverse.length := by
      rw [gameState_cast_V hlenR st0, hst0_V_val.1]
      conv_lhs => rw [← hlenR]
      have hlen := hsched_split k.castSucc
      simp only [Fin.val_castSucc, Nat.add_zero] at hlen ⊢
      omega
    have hvalA : stA.val = buildVal a b sched.reverse ∘ Fin.cast hVA := by
      rw [gameState_cast_val hlenR st0, hst0_V_val.2]
      ext i
      rfl
    have hmidval := runItems_val a b sched.reverse l₁ stA hVA hvalA
    have hmidV : (runItems l₁ stA).V = 2 + 2 * (repList oneRound k.1).length + 2 * l₁.length := by
      rw [runItems_V, gameState_cast_V hlenR st0, hst0_V_val.1]
    have hsched_it : sched.reverse =
        (l₂ ++ repList oneRound (N - (k.1 + 1))).reverse ++
          it :: (repList oneRound k.1 ++ l₁).reverse := by
      have hsp : N = k.1 + (1 + (N - (k.1 + 1))) := by omega
      have hrep : sched =
          (repList oneRound k.1 ++ l₁) ++ it :: (l₂ ++ repList oneRound (N - (k.1 + 1))) := by
        dsimp only [sched]
        conv_lhs => rw [hsp]
        rw [repList_add, repList_add, repList_one, heqR]
        simp [List.append_assoc]
      rw [hrep, List.reverse_append, List.reverse_cons, List.append_assoc]
      rfl
    have hpost_eq : stStar = runItems (extra := (repList oneRound (N - (k.1 + 1))).length + 0)
        l₂ (stepItem (runItems l₁ stA) it) := by
      rw [hstStar_eq, runItems_cast_list (extra := (repList oneRound (N - (k.1 + 1))).length + 0)
        heqR st0]
      have hlen_app : oneRound.length + ((repList oneRound (N - (k.1 + 1))).length + 0) =
          (l₁ ++ it :: l₂).length + ((repList oneRound (N - (k.1 + 1))).length + 0) := by
        rw [heqR]
      have hcast_eq :
          (congrArg (·.length + ((repList oneRound (N - (k.1 + 1))).length + 0)) heqR ▸ st0) =
            (hlen_app ▸ st0) := rfl
      rw [hcast_eq, runItems_append (extra := (repList oneRound (N - (k.1 + 1))).length + 0)
        l₁ (it :: l₂) (hlen_app ▸ st0), runItems_cons]
      have hcomm_e : (it :: l₂).length + ((repList oneRound (N - (k.1 + 1))).length + 0) =
          extra + 1 := by
        simp only [extra, List.length_cons]
        omega
      rw [runItems_cast_extra hcomm_e l₁ _]
      have hassoc_app :
          (l₁ ++ it :: l₂).length + ((repList oneRound (N - (k.1 + 1))).length + 0) =
            l₁.length + ((it :: l₂).length +
              ((repList oneRound (N - (k.1 + 1))).length + 0)) := by
        rw [List.length_append, Nat.add_assoc]
      have hstA_eq :
          (congrArg (l₁.length + ·) hcomm_e ▸ (hassoc_app ▸ (hlen_app ▸ st0))) = stA :=
        (congrArg (congrArg (l₁.length + ·) hcomm_e ▸ ·)
          (gameState_cast_trans hlen_app hassoc_app st0)).trans
          (gameState_cast_trans (hlen_app.trans hassoc_app)
            (congrArg (l₁.length + ·) hcomm_e) st0)
      rw [hstA_eq]
    refine ⟨runItems l₁ stA, ?_, ?_, hpost_eq, ?_, ?_⟩
    · intro q hq
      exact runItems_preserves_goodTriple l₁ stA ((goodTriple_cast hlenR st0 q).mpr hq)
    · intro q hq
      rw [hpost_eq]
      exact runItems_preserves_goodTriple l₂ (stepItem (runItems l₁ stA) it) hq
    · rw [hmidval, buildVal_congr_list a b hsched_it _ (by
        simp only [List.length_append, List.length_cons, List.length_reverse]
        rw [hmidV]
        have hlen := hsched_split k.castSucc
        simp only [Fin.val_castSucc] at hlen
        dsimp only [extra]
        omega)]
      simp only [Function.comp_apply]
      rw [← buildVal_append_head_zero a b
        (l₂ ++ repList oneRound (N - (k.1 + 1))).reverse (repList oneRound k.1 ++ l₁).reverse it]
      congr 1
      apply Fin.ext
      simp only [Fin.val_cast, Fin.val_castLE, Fin.val_natAdd, List.length_reverse,
        List.length_append]
      rw [hmidV]
      omega
    · rw [hmidval, buildVal_congr_list a b hsched_it _ (by
        simp only [List.length_append, List.length_cons, List.length_reverse]
        rw [hmidV]
        have hlen := hsched_split k.castSucc
        simp only [Fin.val_castSucc] at hlen
        dsimp only [extra]
        omega)]
      simp only [Function.comp_apply]
      rw [← buildVal_append_head_one a b
        (l₂ ++ repList oneRound (N - (k.1 + 1))).reverse (repList oneRound k.1 ++ l₁).reverse it]
      congr 1
      apply Fin.ext
      simp only [Fin.val_cast, Fin.val_castLE, Fin.val_natAdd, List.length_reverse,
        List.length_append]
      rw [hmidV]
      omega
  let f : NodeName Q × NodeName Q × Q → Bool := fun p ↦ decide (GoodTriple stStar p)
  have hf_iff : ∀ p, f p = true ↔ GoodTriple stStar p := fun _ ↦ decide_eq_true_iff
  have hact_node : ∀ x : NodeName Q, x.isActive f = true → NodeActiveIn stStar x := by
    intro x
    induction x with
    | init0 | init1 => intro _; trivial
    | witness u v d e ihu ihv =>
      simp only [NodeName.isActive, Bool.and_eq_true, hf_iff]
      rintro ⟨⟨⟨hu, hv⟩, hd⟩, he⟩
      exact ⟨ihu hu, ihv hv, hd.1, he.1⟩
  have hgood_of_active : ∀ (u v : NodeName Q) (c : Q),
      u.isActive f = true → v.isActive f = true → HasLabel stStar u v c →
      GoodTriple stStar (u, v, c) := fun u v c hu hv hlbl ↦
    ⟨hlbl, hact_node u hu, hact_node v hv⟩
  refine ⟨f, fun cl hclF hact ↦ ?_⟩
  have hcl_cls : cl ∈ cls := Finset.mem_toList.mpr hclF
  obtain ⟨c₁, c₂, hcls_eq⟩ := List.append_of_mem hcl_cls
  have hround_cl : oneRound = (wits.map Sum.inl ++ c₁.map Sum.inr) ++
      Sum.inr cl :: c₂.map Sum.inr := by
    simp [honeRound_def, hcls_eq, List.map_append, List.append_assoc]
  obtain ⟨stMid, hpre, _, hpost_eq, hx₀, hx₁⟩ :=
    hrun_mid (wits.map Sum.inl ++ c₁.map Sum.inr) (c₂.map Sum.inr) (Sum.inr cl) hround_cl
  cases cl with
  | initA a' =>
    have ha' : a' = a := hF (.initA a') hclF
    subst a'
    rw [DiagClause.holds_def]
    dsimp only
    rw [hf_iff, hstStar_eq]
    have hinit0 : GoodTriple st0 (.init0, .init1, a) := by
      refine (goodTriple_cast hStep (stAt k.castSucc) _).mpr ?_
      dsimp only [stAt]
      simp only [Fin.val_castSucc]
      exact runItems_preserves_goodTriple (repList oneRound k.1)
        (hsched_split k.castSucc ▸ stInit)
        ((goodTriple_cast (hsched_split k.castSucc) stInit _).mpr hstInit_lbl.1)
    exact runItems_preserves_goodTriple oneRound st0 hinit0
  | initNotB b' =>
    have hb' : b' = b := hF (.initNotB b') hclF
    subst b'
    rw [DiagClause.holds_def]
    dsimp only
    rw [hf_iff, hstStar_eq]
    have hinit0 : GoodTriple st0 (.init1, .init0, ~b) := by
      refine (goodTriple_cast hStep (stAt k.castSucc) _).mpr ?_
      dsimp only [stAt]
      simp only [Fin.val_castSucc]
      exact runItems_preserves_goodTriple (repList oneRound k.1)
        (hsched_split k.castSucc ▸ stInit)
        ((goodTriple_cast (hsched_split k.castSucc) stInit _).mpr hstInit_lbl.2)
    exact runItems_preserves_goodTriple oneRound st0 hinit0
  | oneRefl x =>
    rw [DiagClause.holds_def]
    dsimp only
    rw [hf_iff]
    exact hgood_of_active x x 1 hact hact
      ⟨wkTermOne, stStar.refl_mem (stStar.pos x), realize_wkTermOne _⟩
  | topAll x y =>
    rw [DiagClause.holds_def]
    dsimp only
    rw [hf_iff]
    exact hgood_of_active x y ⊤ hact.1 hact.2
      ⟨wkTermTop, stStar.top_mem (stStar.pos x) (stStar.pos y), realize_wkTermTop _⟩
  | consistent x y c =>
    rw [DiagClause.holds_def]
    rintro ⟨h1, h2⟩
    have hg1 : GoodTriple stStar (x, y, c) := (hf_iff _).mp h1
    have hg2 : GoodTriple stStar (y, x, ~c) := (hf_iff _).mp h2
    have hrem0 : (repList oneRound (N - N)).length + 0 = 0 := by
      rw [Nat.sub_self]
      rfl
    have hspN : N = k.succ.1 + (N - k.succ.1) :=
      (Nat.add_sub_of_le (Nat.le_of_lt_succ k.succ.2)).symm
    have hrepN : repList oneRound N =
        repList oneRound k.succ.1 ++ repList oneRound (N - k.succ.1) := by
      conv_lhs => rw [hspN]
      exact repList_add oneRound k.succ.1 (N - k.succ.1)
    have hstFinal_eq : (hrem0 ▸ stAt ⟨N, Nat.lt_succ_self N⟩) =
        runItems (repList oneRound (N - k.succ.1)) stStar := by
      let kN : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
      change (hrem0 ▸ runItems (repList oneRound N) (hsched_split kN ▸ stInit)) =
        runItems (repList oneRound (N - k.succ.1))
          (runItems (repList oneRound k.succ.1) (hsched_split k.succ ▸ stInit))
      rw [runItems_cast_extra hrem0 (repList oneRound N) (hsched_split kN ▸ stInit),
        runItems_cast_list (extra := 0) hrepN _,
        runItems_append (extra := 0) (repList oneRound k.succ.1)
          (repList oneRound (N - k.succ.1)) _]
      congr 2
      rw [gameState_cast_trans, gameState_cast_trans, gameState_cast_trans]
    have hg1F : GoodTriple (hrem0 ▸ stAt ⟨N, Nat.lt_succ_self N⟩) (x, y, c) := by
      rw [hstFinal_eq]
      exact runItems_preserves_goodTriple _ _ hg1
    have hg2F : GoodTriple (hrem0 ▸ stAt ⟨N, Nat.lt_succ_self N⟩) (y, x, ~c) := by
      rw [hstFinal_eq]
      exact runItems_preserves_goodTriple _ _ hg2
    exact consistent_of_gameState_zero (hrem0 ▸ stAt ⟨N, Nat.lt_succ_self N⟩) x y c
      ⟨hg1F.1, hg2F.1⟩
  | symOne x y =>
    rw [DiagClause.holds_def]
    intro hxy
    have hxyT : (x, y, (1 : Q)) ∈ T :=
      Finset.mem_biUnion.mpr ⟨.symOne x y, hclF, by simp [DiagClause.triples]⟩
    have hmid1 : HasLabel stMid x y 1 :=
      (hpre (x, y, 1) ((hS_iff (x, y, 1) hxyT).mp ((hf_iff _).mp hxy))).1
    have hest : HasLabel (stepItem stMid (Sum.inr (.symOne x y))) y x 1 := by
      rw [stepItem_inr]
      exact stepClause_symOne_established stMid x y hmid1
    rw [hf_iff]
    refine hgood_of_active y x 1 hact.2 hact.1 ?_
    rw [hpost_eq]
    exact runItems_clauses_preserves c₂ (stepItem stMid (Sum.inr (.symOne x y))) hest
  | joinClosure x y c d e hle =>
    rw [DiagClause.holds_def]
    intro hxy
    have hxyT : (x, y, c) ∈ T :=
      Finset.mem_biUnion.mpr ⟨.joinClosure x y c d e hle, hclF, by simp [DiagClause.triples]⟩
    have hmidc : HasLabel stMid x y c :=
      (hpre (x, y, c) ((hS_iff (x, y, c) hxyT).mp ((hf_iff _).mp hxy))).1
    have hest := stepClause_joinClosure_established stMid x y c d e hle hmidc
      (by simpa [itemVal_def] using hx₀) (by simpa [itemVal_def] using hx₁)
    rcases hest with hd | he
    · left
      rw [hf_iff]
      refine hgood_of_active x y d hact.1 hact.2 ?_
      rw [hpost_eq, stepItem_inr]
      exact runItems_clauses_preserves c₂ _ hd
    · right
      rw [hf_iff]
      refine hgood_of_active x y e hact.1 hact.2 ?_
      rw [hpost_eq, stepItem_inr]
      exact runItems_clauses_preserves c₂ _ he
  | invClosure x y c =>
    rw [DiagClause.holds_def]
    have hest := stepClause_invClosure_established stMid x y c (by simpa [itemVal_def] using hx₀)
    rcases hest with hc1 | hc2
    · left
      rw [hf_iff]
      refine hgood_of_active x y c hact.1 hact.2 ?_
      rw [hpost_eq, stepItem_inr]
      exact runItems_clauses_preserves c₂ _ hc1
    · right
      rw [hf_iff]
      refine hgood_of_active y x (~c) hact.2 hact.1 ?_
      rw [hpost_eq, stepItem_inr]
      exact runItems_clauses_preserves c₂ _ hc2
  | compClosure x y z c d =>
    rw [DiagClause.holds_def]
    intro hxy hyz
    have hxyT : (x, y, c) ∈ T :=
      Finset.mem_biUnion.mpr ⟨DiagClause.compClosure x y z c d, hclF, by simp [DiagClause.triples]⟩
    have hyzT : (y, z, d) ∈ T :=
      Finset.mem_biUnion.mpr ⟨DiagClause.compClosure x y z c d, hclF, by simp [DiagClause.triples]⟩
    have hmidx : HasLabel stMid x y c :=
      (hpre (x, y, c) ((hS_iff (x, y, c) hxyT).mp ((hf_iff _).mp hxy))).1
    have hmidy : HasLabel stMid y z d :=
      (hpre (y, z, d) ((hS_iff (y, z, d) hyzT).mp ((hf_iff _).mp hyz))).1
    have hest := stepClause_compClosure_established stMid x y z c d hmidx hmidy
    rw [hf_iff]
    refine hgood_of_active x z (c * d) hact.1 hact.2.2 ?_
    rw [hpost_eq, stepItem_inr]
    exact runItems_clauses_preserves c₂ _ hest
  | witClosure x y d e =>
    rw [DiagClause.holds_def]
    intro hxy
    have hxyT : (x, y, d * e) ∈ T :=
      Finset.mem_biUnion.mpr ⟨DiagClause.witClosure x y d e, hclF, by simp [DiagClause.triples]⟩
    have hg0 : GoodTriple st0 (x, y, d * e) :=
      (hS_iff (x, y, d * e) hxyT).mp ((hf_iff _).mp hxy)
    let w₀ : NodeName Q := .witness x y d e
    have hw_mem : w₀ ∈ wits := by
      refine List.mem_filter.mpr ⟨List.mem_dedup.mpr ?_, rfl⟩
      simp only [List.mem_cons, List.mem_flatMap]
      right; right
      refine ⟨.witClosure x y d e, hcl_cls, ?_⟩
      rw [DiagClause.ancestors_def, NodeName.ancestors_def]
      simp only [List.mem_cons, true_or, w₀]
    obtain ⟨w₁, w₂, hwits_eq⟩ := List.append_of_mem hw_mem
    have hround_w : oneRound = (w₁.map Sum.inl) ++
        Sum.inl w₀ :: (w₂.map Sum.inl ++ cls.map Sum.inr) := by
      simp [honeRound_def, hwits_eq, List.map_append, List.append_assoc]
    obtain ⟨stW, hpreW, hpostW, _, hwx₀, hwx₁⟩ :=
      hrun_mid (w₁.map Sum.inl) (w₂.map Sum.inl ++ cls.map Sum.inr) (Sum.inl w₀) hround_w
    have hgW : GoodTriple stW (x, y, d * e) := hpreW (x, y, d * e) hg0
    have hestW := stepWitness_established stW x y d e hgW.1
      (by simpa [itemVal_def] using hwx₀) (by simpa [itemVal_def] using hwx₁)
    have hwAct : NodeActiveIn (stepItem stW (Sum.inl w₀)) w₀ := by
      rw [stepItem_inl]
      exact stepWitness_nodeActiveIn_self stW x y d e hgW.2.1 hgW.2.2 hgW.1
        (by simpa [itemVal_def] using hwx₀) (by simpa [itemVal_def] using hwx₁)
    have hxAct := stepItem_preserves_nodeActiveIn stW (Sum.inl w₀) x hgW.2.1
    have hyAct := stepItem_preserves_nodeActiveIn stW (Sum.inl w₀) y hgW.2.2
    have hgEdge1 : GoodTriple (stepItem stW (Sum.inl w₀)) (x, w₀, d) := ⟨hestW.1, hxAct, hwAct⟩
    have hgEdge2 : GoodTriple (stepItem stW (Sum.inl w₀)) (w₀, y, e) := ⟨hestW.2, hwAct, hyAct⟩
    exact ⟨(hf_iff _).mpr (hpostW (x, w₀, d) hgEdge1),
      (hf_iff _).mpr (hpostW (w₀, y, e) hgEdge2)⟩

/-- Tychonoff compactness on `{0, 1}^{NodeName Q × NodeName Q × Q}` yields a global Boolean
valuation satisfying every valid `DiagClause` whenever all finite-round diagonal representation
game formulas hold on `Q`. -/
theorem exists_valuation_all_diagClauses {Q : Type u}
    [CyclicInvolutiveUnitalDLatticeMagma Q]
    (hgame : ∀ n : ℕ, ∀ v : Fin (2 + 2 * n) → Q, (diagGameRootFormula n).eval Q v)
    (a b : Q) (hab : a ⊓ b ≠ a) :
    ∃ f : NodeName Q × NodeName Q × Q → Bool,
      ∀ cl : DiagClause Q, cl.IsValidFor a b → cl.IsActiveFor f → cl.holds f := by
  classical
  let _ : TopologicalSpace Bool := ⊥
  have _ : DiscreteTopology Bool := ⟨rfl⟩
  let Idx := {cl : DiagClause Q // cl.IsValidFor a b}
  let C : Idx → Set (NodeName Q × NodeName Q × Q → Bool) :=
    fun i ↦ {f | i.1.IsActiveFor f → i.1.holds f}
  have hclosed : ∀ i : Idx, IsClosed (C i) := fun i ↦ isClosed_diagClauseActive i.1
  have hfin : ∀ F : Finset Idx, (⋂ i ∈ F, C i).Nonempty := fun F ↦ by
    obtain ⟨f, hf⟩ := exists_valuation_of_finset_clauses hgame a b hab (F.image Subtype.val)
      fun cl hcl ↦ by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hcl
        exact hi ▸ i.2
    exact ⟨f, Set.mem_iInter₂.mpr fun i hi ↦ hf i.1 (Finset.mem_image_of_mem Subtype.val hi)⟩
  obtain ⟨f, hf⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun F : Finset Idx ↦ ⋂ i ∈ F, C i)
    (fun F₁ F₂ ↦ ⟨F₁ ∪ F₂,
      fun _ h ↦ Set.mem_iInter₂.mpr fun x hx ↦
        Set.mem_iInter₂.mp h x (Finset.mem_union_left _ hx),
      fun _ h ↦ Set.mem_iInter₂.mpr fun x hx ↦
        Set.mem_iInter₂.mp h x (Finset.mem_union_right _ hx)⟩)
    hfin (fun F ↦ (isClosed_biInter fun i _ ↦ hclosed i).isCompact)
    (fun F ↦ isClosed_biInter fun i _ ↦ hclosed i)
  exact ⟨f, fun cl hcl ↦ Set.mem_iInter₂.mp
    (Set.mem_iInter.mp hf ({⟨cl, hcl⟩} : Finset Idx)) ⟨cl, hcl⟩ (Finset.mem_singleton_self _)⟩

/-- Given winning strategies for all finite-round diagonal representation games on `Q` and a pair
`(a, b)` with `a ⊓ b ≠ a`, Tychonoff compactness produces a homomorphism `h : Q → WeakeningRel X`
into a discrete weakening relation algebra separating `a` and `b`. -/
theorem exists_discrete_hom_separating {Q : Type u}
    [CyclicInvolutiveUnitalDLatticeMagma Q]
    (hgame : ∀ n : ℕ, ∀ v : Fin (2 + 2 * n) → Q, (diagGameRootFormula n).eval Q v)
    (a b : Q) (hab : a ⊓ b ≠ a) :
    ∃ (X : Type u) (_ : PartialOrder X)
      (h : CyclicInvolutiveUnitalDLatticeMagma.Hom Q (WeakeningRel X)),
      (∀ x y : X, x ≤ y ↔ x = y) ∧ h a ≠ h b := by
  obtain ⟨f, hf⟩ := exists_valuation_all_diagClauses hgame a b hab
  let ANode := {x : NodeName Q // x.isActive f = true}
  let r : ANode → ANode → Prop := fun x y ↦ f (x.1, y.1, 1) = true
  let s : Setoid ANode :=
    ⟨r, ⟨fun x ↦ hf (.oneRefl x.1) trivial x.2,
      fun {x y} hxy ↦ hf (.symOne x.1 y.1) trivial ⟨x.2, y.2⟩ hxy,
      fun {x y z} hxy hyz ↦ by
        simpa [r, CyclicInvolutiveUnitalDLatticeMagma.one_mul] using
          hf (.compClosure x.1 y.1 z.1 1 1) trivial ⟨x.2, y.2, z.2⟩ hxy hyz⟩⟩
  let X := Quotient s
  let instPO : PartialOrder X :=
    { le := (· = ·), le_refl := fun _ ↦ rfl, le_trans := fun _ _ _ h1 h2 ↦ h1.trans h2,
      le_antisymm := fun _ _ h1 _ ↦ h1 }
  have hwd : ∀ (c : Q) (x₁ x₂ y₁ y₂ : ANode),
      r x₁ x₂ → r y₁ y₂ → (f (x₁.1, y₁.1, c) = true ↔ f (x₂.1, y₂.1, c) = true) :=
    fun c x₁ x₂ y₁ y₂ hx hy ↦
    ⟨fun h1 ↦ by
      simpa [CyclicInvolutiveUnitalDLatticeMagma.one_mul,
        CyclicInvolutiveUnitalDLatticeMagma.mul_one] using
        hf (.compClosure x₂.1 y₁.1 y₂.1 (1 * c) 1) trivial ⟨x₂.2, y₁.2, y₂.2⟩
          (hf (.compClosure x₂.1 x₁.1 y₁.1 1 c) trivial ⟨x₂.2, x₁.2, y₁.2⟩
            (hf (.symOne x₁.1 x₂.1) trivial ⟨x₁.2, x₂.2⟩ hx) h1) hy,
     fun h2 ↦ by
      simpa [CyclicInvolutiveUnitalDLatticeMagma.one_mul,
        CyclicInvolutiveUnitalDLatticeMagma.mul_one] using
        hf (.compClosure x₁.1 y₂.1 y₁.1 (1 * c) 1) trivial ⟨x₁.2, y₂.2, y₁.2⟩
          (hf (.compClosure x₁.1 x₂.1 y₂.1 1 c) trivial ⟨x₁.2, x₂.2, y₂.2⟩ hx h2)
          (hf (.symOne y₁.1 y₂.1) trivial ⟨y₁.2, y₂.2⟩ hy)⟩
  let carrierFn : Q → Set (X × X) := fun c ↦
    {p : X × X | Quotient.liftOn₂ p.1 p.2 (fun x y ↦ f (x.1, y.1, c) = true)
      (fun x₁ y₁ x₂ y₂ hx hy ↦ propext (hwd c x₁ x₂ y₁ y₂ hx hy))}
  have hmem_mk : ∀ (c : Q) (x y : ANode),
      (Quotient.mk s x, Quotient.mk s y) ∈ carrierFn c ↔ f (x.1, y.1, c) = true :=
    fun _ _ _ ↦ Iff.rfl
  let h : CyclicInvolutiveUnitalDLatticeMagma.Hom Q (WeakeningRel X) :=
    { toFun := fun c ↦ ⟨carrierFn c, (isWeakeningRelation_def _).mpr fun x' x y y' hx hxy hy ↦ by
          obtain rfl := hx
          obtain rfl := hy
          exact hxy⟩
      map_inf' := fun c d ↦ by
        ext ⟨qx, qy⟩
        refine Quotient.inductionOn₂ qx qy fun x y ↦ ?_
        simp only [WeakeningRel.mem_carrier, hmem_mk, WeakeningRel.mem_inf]
        refine ⟨fun hcd ↦
          ⟨(hf (.joinClosure x.1 y.1 (c ⊓ d) c c (by simp)) trivial ⟨x.2, y.2⟩ hcd).elim id id,
           (hf (.joinClosure x.1 y.1 (c ⊓ d) d d (by simp)) trivial ⟨x.2, y.2⟩ hcd).elim id id⟩,
          fun ⟨hc, hd⟩ ↦ ?_⟩
        by_contra hncd
        have hfalse : f (x.1, y.1, c ⊓ d) = false := Bool.eq_false_iff.mpr hncd
        have htilde :=
          (hf (.invClosure x.1 y.1 (c ⊓ d)) trivial ⟨x.2, y.2⟩).resolve_left (by simp [hfalse])
        rw [CyclicInvolutiveUnitalDLatticeMagma.tilde_inf] at htilde
        rcases hf (.joinClosure y.1 x.1 (~c ⊔ ~d) (~c) (~d) le_rfl) trivial ⟨y.2, x.2⟩ htilde with
          hnc | hnd
        · exact hf (.consistent x.1 y.1 c) trivial ⟨x.2, y.2⟩ ⟨hc, hnc⟩
        · exact hf (.consistent x.1 y.1 d) trivial ⟨x.2, y.2⟩ ⟨hd, hnd⟩
      map_sup' := fun c d ↦ by
        ext ⟨qx, qy⟩
        refine Quotient.inductionOn₂ qx qy fun x y ↦ ?_
        simp only [WeakeningRel.mem_carrier, hmem_mk, WeakeningRel.mem_sup]
        refine ⟨fun hcd ↦ hf (.joinClosure x.1 y.1 (c ⊔ d) c d le_rfl) trivial ⟨x.2, y.2⟩ hcd,
          fun hor ↦ hor.elim
            (fun hc ↦ (hf (.joinClosure x.1 y.1 c (c ⊔ d) (c ⊔ d) (by simp))
              trivial ⟨x.2, y.2⟩ hc).elim id id)
            (fun hd ↦ (hf (.joinClosure x.1 y.1 d (c ⊔ d) (c ⊔ d) (by simp))
              trivial ⟨x.2, y.2⟩ hd).elim id id)⟩
      map_bot' := by
        ext ⟨qx, qy⟩
        refine Quotient.inductionOn₂ qx qy fun x y ↦ ?_
        simp only [WeakeningRel.mem_carrier, hmem_mk, WeakeningRel.mem_bot, iff_false]
        intro hbot
        exact hf (.consistent x.1 y.1 ⊥) trivial ⟨x.2, y.2⟩
          ⟨hbot, by simpa [DiagClause.holds_def] using hf (.topAll y.1 x.1) trivial ⟨y.2, x.2⟩⟩
      map_top' := by
        ext ⟨qx, qy⟩
        refine Quotient.inductionOn₂ qx qy fun x y ↦ ?_
        simp only [WeakeningRel.mem_carrier, hmem_mk, WeakeningRel.mem_top, iff_true]
        exact hf (.topAll x.1 y.1) trivial ⟨x.2, y.2⟩
      map_mul' := fun c d ↦ by
        ext ⟨qx, qy⟩
        refine Quotient.inductionOn₂ qx qy fun x y ↦ ?_
        simp only [WeakeningRel.mem_carrier, hmem_mk, WeakeningRel.mem_mul]
        refine ⟨fun hcd ↦ ?_, ?_⟩
        · obtain ⟨h1, h2⟩ := hf (.witClosure x.1 y.1 c d) trivial ⟨x.2, y.2⟩ hcd
          have hw : (NodeName.witness x.1 y.1 c d).isActive f = true := by
            simp [NodeName.isActive, x.2, y.2, h1, h2]
          exact ⟨Quotient.mk s ⟨.witness x.1 y.1 c d, hw⟩, h1, h2⟩
        · rintro ⟨qz, hxz, hzy⟩
          refine Quotient.inductionOn qz (fun z hxz hzy ↦ ?_) hxz hzy
          exact hf (.compClosure x.1 z.1 y.1 c d) trivial ⟨x.2, z.2, y.2⟩ hxz hzy
      map_one' := by
        ext ⟨qx, qy⟩
        refine Quotient.inductionOn₂ qx qy fun x y ↦ ?_
        simp only [WeakeningRel.mem_carrier, hmem_mk, WeakeningRel.mem_one]
        exact ⟨fun h1 ↦ Quotient.sound h1, fun h1 ↦ Quotient.exact h1⟩
      map_tilde' := fun c ↦ by
        ext ⟨qx, qy⟩
        refine Quotient.inductionOn₂ qx qy fun x y ↦ ?_
        simp only [WeakeningRel.mem_carrier, WeakeningRel.mem_tilde]
        change f (x.1, y.1, ~c) = true ↔ ¬ f (y.1, x.1, c) = true
        refine ⟨fun hnc hc ↦ hf (.consistent y.1 x.1 c) trivial ⟨y.2, x.2⟩ ⟨hc, hnc⟩, fun hnc ↦ ?_⟩
        exact (hf (.invClosure x.1 y.1 (~c)) trivial ⟨x.2, y.2⟩).resolve_right
          (by simpa [CyclicInvolutiveUnitalDLatticeMagma.tilde_tilde] using hnc) }
  let x₀ : ANode := ⟨.init0, rfl⟩
  let x₁ : ANode := ⟨.init1, rfl⟩
  refine ⟨X, instPO, h, fun _ _ ↦ Iff.rfl, fun heq ↦ ?_⟩
  have ha : (Quotient.mk s x₀, Quotient.mk s x₁) ∈ h a := hf (.initA a) rfl trivial
  rw [heq] at ha
  exact hf (.consistent .init0 .init1 b) trivial ⟨rfl, rfl⟩ ⟨ha, hf (.initNotB b) rfl trivial⟩

end

end Papers.arxiv_2301_02213

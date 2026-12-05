module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Kiefer, Lê Thành Dũng Nguyên,
   Cécilia Pradic, "Refutations of pebble minimization via output languages", arXiv:2301.09234,
   https://arxiv.org/abs/2301.09234. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09234.CrossingDFA
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Local Chronological Visit Sequences, Bimachine Sums, and Backward Predecessors

Using the prefix and suffix crossing DFAs from `CrossingDFA.lean`, this module computes the exact
chronological list of states in which a halting `TwoWayDFT` visits each tape position `p`, purely
from the local `(leftDFA, symbol, rightDFA)` context.

## Main definitions

* `Papers.arxiv_2301_09234.TwoWayDFT.interiorVisits`: local chronological visit list at an
  interior position from `(behL, c, retR)`.
* `Papers.arxiv_2301_09234.TwoWayDFT.localVisitsAt`: local chronological visit list at any tape
  position `p : Fin (w.length + 2)`.
* `Papers.arxiv_2301_09234.TwoWayDFT.localPredDir`: local direction (`.stay`, `.fromLeft`, or
  `.fromRight`) of the unique trace predecessor of `(q, p)`.

## Main results

* `Papers.arxiv_2301_09234.TwoWayDFT.localVisitsAt_eq_traceVisitsAt`: exact identity between
  locally computed visits and the global minimal-fuel halting trace filtered to position `p`.
* `Papers.arxiv_2301_09234.TwoWayDFT.sum_eval_eq_sum_interiorVisits`: bimachine additive output
  weight formula.
* `Papers.arxiv_2301_09234.TwoWayDFT.trace_pred_spec`: uniqueness and local direction of every
  predecessor along a minimal-fuel halting trace.
-/

public section

namespace Papers.arxiv_2301_09234

namespace TwoWayDFT

variable {Q Γ Δ : Type*}

/-! ## Local chronological visit sequences at each tape position -/

/-- Unfold an orbit `start, next start, next (next start), ...` for at most `n` elements. -/
@[expose] def unfoldOpt {α : Type*} (next : α → Option α) : ℕ → Option α → List α
  | 0, _ => []
  | _, none => []
  | n + 1, some a => a :: unfoldOpt next n (next a)

theorem unfoldOpt_zero {α : Type*} (next : α → Option α) (x : Option α) :
    unfoldOpt next 0 x = [] := rfl

theorem unfoldOpt_none {α : Type*} (next : α → Option α) (n : ℕ) :
    unfoldOpt next n none = [] := by cases n <;> rfl

theorem unfoldOpt_succ_some {α : Type*} (next : α → Option α) (n : ℕ) (a : α) :
    unfoldOpt next (n + 1) (some a) = a :: unfoldOpt next n (next a) := rfl

/-- Next visit state at the left endmarker `⊢`, given suffix return table `retR`. -/
@[expose] def nextVisitLeft (T : TwoWayDFT Q Γ Δ) (retR : RightBehavior Q) (q : Q) : Option Q :=
  match T.deltaLeft q with
  | .halt => none
  | .step _ .left => none
  | .step q' .stay => some q'
  | .step q' .right => retR q'

/-- Next visit state at an interior letter `c`, given `(retL, retR)`. -/
@[expose] def nextVisitInterior (T : TwoWayDFT Q Γ Δ) (retL : Q → Option Q)
    (c : Γ) (retR : RightBehavior Q) (q : Q) : Option Q :=
  match T.deltaSym q c with
  | .halt => none
  | .step q' .stay _ => some q'
  | .step q' .left _ => retL q'
  | .step q' .right _ => retR q'

/-- Next visit state at the right endmarker `⊣`, given prefix return table `retL`. -/
@[expose] def nextVisitRight (T : TwoWayDFT Q Γ Δ) (retL : Q → Option Q) (q : Q) : Option Q :=
  match T.deltaRight q with
  | .halt => none
  | .step _ .right => none
  | .step q' .stay => some q'
  | .step q' .left => retL q'

/-- Chronological list of states in which `T` visits an interior position with letter `c`, prefix
behavior `behL`, and suffix behavior `retR`. -/
@[expose] def interiorVisits [Fintype Q] (T : TwoWayDFT Q Γ Δ)
    (behL : LeftBehavior Q) (c : Γ) (retR : RightBehavior Q) : List Q :=
  unfoldOpt (T.nextVisitInterior behL.2 c retR) (Fintype.card Q) behL.1

/-- Chronological list of states in which `T` visits tape position `p : Fin (w.length + 2)`,
computed purely from `leftDFA` and `rightDFA`. -/
@[expose] def localVisitsAt [Fintype Q] (T : TwoWayDFT Q Γ Δ) (w : List Γ)
    (p : Fin (w.length + 2)) : List Q :=
  if h0 : p.1 = 0 then
    unfoldOpt (T.nextVisitLeft (Lookahead2DFT.rightStateAt T.rightDFA w 0))
      (Fintype.card Q) (some T.start)
  else if h1 : p.1 ≤ w.length then
    let i : Fin w.length := ⟨p.1 - 1, by omega⟩
    T.interiorVisits (T.leftDFA.stateAt w p) w[i] (Lookahead2DFT.rightStateAt T.rightDFA w p)
  else
    let behL := T.leftDFA.stateAt w p
    unfoldOpt (T.nextVisitRight behL.2) (Fintype.card Q) behL.1

theorem localVisitsAt_eq [Fintype Q] (T : TwoWayDFT Q Γ Δ) (w : List Γ) (p : Fin (w.length + 2)) :
    T.localVisitsAt w p =
      if h0 : p.1 = 0 then
        unfoldOpt (T.nextVisitLeft (Lookahead2DFT.rightStateAt T.rightDFA w 0))
          (Fintype.card Q) (some T.start)
      else if h1 : p.1 ≤ w.length then
        let i : Fin w.length := ⟨p.1 - 1, by omega⟩
        T.interiorVisits (T.leftDFA.stateAt w p) w[i] (Lookahead2DFT.rightStateAt T.rightDFA w p)
      else
        let behL := T.leftDFA.stateAt w p
        unfoldOpt (T.nextVisitRight behL.2) (Fintype.card Q) behL.1 := rfl

private theorem min_next_of_minimal (T : TwoWayDFT Q Γ Δ) (w : List Γ) {m : ℕ}
    {c c' : Q × Fin (w.length + 2)}
    (hcm : (T.runAux w (m + 1) c).isSome)
    (hminm : ∀ j < m + 1, T.runAux w j c = none)
    (hnc : T.nextCfg w c = some c') :
    (T.runAux w m c').isSome ∧ ∀ j < m, T.runAux w j c' = none := by
  simp only [nextCfg_eq, Option.map_eq_some_iff] at hnc
  rcases hnc with ⟨⟨q', p', out⟩, hst, hpair⟩
  cases hpair
  simp only [runAux_succ, hst, Option.isSome_map] at hcm
  refine ⟨hcm, fun j hj => ?_⟩
  have := hminm (j + 1) (by omega)
  simp only [runAux_succ, hst, Option.map_eq_none_iff] at this
  exact this

private theorem filter_traceCfg_eq_unfold [Fintype Q] (T : TwoWayDFT Q Γ Δ) (w : List Γ)
    {k : ℕ} (hk : (T.runAux w k (T.start, 0)).isSome)
    (hmin : ∀ j < k, T.runAux w j (T.start, 0) = none) (p : Fin (w.length + 2)) :
    ((T.traceCfg w k (T.start, 0)).filter (fun c => decide (c.2 = p))).map Prod.fst =
      T.localVisitsAt w p := by
  have hnodup_tr : (T.traceCfg w k (T.start, 0)).Nodup :=
    (T.traceCfg_nodup_of_minimal w hk hmin).1
  have htr_first : ∀ (m : ℕ) (c : Q × Fin (w.length + 2)),
      (T.runAux w m c).isSome →
      (∀ j < m, T.runAux w j c = none) →
      (∀ (q : Q), c.2.1 < p.1 →
        (((T.traceCfg w m c).filter (fun d => decide (d.2 = p))).head? = some (q, p) ↔
          ∃ k₁, T.exitRight w (p.1 - 1) k₁ c = some q)) ∧
      (∀ (q : Q), p.1 < c.2.1 →
        (((T.traceCfg w m c).filter (fun d => decide (d.2 = p))).head? = some (q, p) ↔
          ∃ k₁, T.exitLeft w (p.1 + 1) k₁ c = some q)) := by
    intro m
    induction m with
    | zero => intro c hc; simp [runAux_zero] at hc
    | succ m ihm =>
      intro c hcm hminm
      constructor
      · intro q hlt
        have hne : c.2 ≠ p := fun heq => by rw [heq] at hlt; omega
        simp only [traceCfg_succ]
        cases hn : T.nextCfg w c with
        | none =>
          simp only [List.filter_cons, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte,
            List.filter_nil, List.head?_nil, reduceCtorEq, false_iff, not_exists]
          intro k₁
          cases k₁ with
          | zero => simp [exitRight_zero]
          | succ k₁ => simp [exitRight_succ, hn]
        | some r =>
          rcases r with ⟨q₁, p₁⟩
          obtain ⟨hcm', hminm'⟩ := T.min_next_of_minimal w hcm hminm hn
          have hb := T.nextCfg_pos_adj w hn; dsimp only at hb
          simp only [List.filter_cons, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]
          by_cases heqp : p₁ = p
          · subst heqp
            have hhead : ((T.traceCfg w m (q₁, p₁)).filter (fun d => decide (d.2 = p₁))).head? =
                some (q₁, p₁) := by
              cases m with
              | zero => simp [runAux_zero] at hcm'
              | succ m' =>
                simp only [traceCfg_succ]
                cases T.nextCfg w (q₁, p₁) <;> simp
            rw [hhead]
            constructor
            · intro heq; cases heq
              exact ⟨1, by simp [exitRight_succ, hn, show p₁.1 - 1 + 1 = p₁.1 by omega]⟩
            · rintro ⟨k₁, hk₁⟩
              cases k₁ with
              | zero => simp [exitRight_zero] at hk₁
              | succ k₁ =>
                simp only [exitRight_succ, hn, show p₁.1 - 1 + 1 = p₁.1 by omega, ↓reduceIte,
                  Option.some.injEq] at hk₁
                rw [hk₁]
          · have hlt' : p₁.1 < p.1 := by
              have : p₁.1 ≠ p.1 := fun h => heqp (Fin.ext h)
              omega
            rw [(ihm (q₁, p₁) hcm' hminm').1 q hlt']
            constructor
            · rintro ⟨k₁, hk₁⟩
              exact ⟨k₁ + 1, by simp [exitRight_succ, hn, show p₁.1 ≠ p.1 - 1 + 1 by omega, hk₁]⟩
            · rintro ⟨k₁, hk₁⟩
              cases k₁ with
              | zero => simp [exitRight_zero] at hk₁
              | succ k₁ =>
                simp only [exitRight_succ, hn, show p₁.1 ≠ p.1 - 1 + 1 by omega, ↓reduceIte] at hk₁
                exact ⟨k₁, hk₁⟩
      · intro q hgt
        have hne : c.2 ≠ p := fun heq => by rw [heq] at hgt; omega
        simp only [traceCfg_succ]
        cases hn : T.nextCfg w c with
        | none =>
          simp only [List.filter_cons, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte,
            List.filter_nil, List.head?_nil, reduceCtorEq, false_iff, not_exists]
          intro k₁
          cases k₁ with
          | zero => simp [exitLeft_zero]
          | succ k₁ => simp [exitLeft_succ, hn]
        | some r =>
          rcases r with ⟨q₁, p₁⟩
          obtain ⟨hcm', hminm'⟩ := T.min_next_of_minimal w hcm hminm hn
          have hb := T.nextCfg_pos_adj w hn; dsimp only at hb
          simp only [List.filter_cons, decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]
          by_cases heqp : p₁ = p
          · subst heqp
            have hhead : ((T.traceCfg w m (q₁, p₁)).filter (fun d => decide (d.2 = p₁))).head? =
                some (q₁, p₁) := by
              cases m with
              | zero => simp [runAux_zero] at hcm'
              | succ m' =>
                simp only [traceCfg_succ]
                cases T.nextCfg w (q₁, p₁) <;> simp
            rw [hhead]
            constructor
            · intro heq; cases heq
              exact ⟨1, by simp [exitLeft_succ, hn]⟩
            · rintro ⟨k₁, hk₁⟩
              cases k₁ with
              | zero => simp [exitLeft_zero] at hk₁
              | succ k₁ =>
                simp only [exitLeft_succ, hn, ↓reduceIte, Option.some.injEq] at hk₁
                rw [hk₁]
          · have hgt' : p.1 < p₁.1 := by
              have : p₁.1 ≠ p.1 := fun h => heqp (Fin.ext h)
              omega
            rw [(ihm (q₁, p₁) hcm' hminm').2 q hgt']
            constructor
            · rintro ⟨k₁, hk₁⟩
              refine ⟨k₁ + 1, ?_⟩
              rw [exitLeft_succ, hn]; dsimp only
              simp only [show p₁.1 + 1 ≠ p.1 + 1 by omega, ↓reduceIte]; exact hk₁
            · rintro ⟨k₁, hk₁⟩
              cases k₁ with
              | zero => simp [exitLeft_zero] at hk₁
              | succ k₁ =>
                simp only [exitLeft_succ, hn, show p₁.1 + 1 ≠ p.1 + 1 by omega, ↓reduceIte] at hk₁
                exact ⟨k₁, hk₁⟩
  let nextP : Q → Option Q :=
    if h0 : p.1 = 0 then
      T.nextVisitLeft (Lookahead2DFT.rightStateAt T.rightDFA w 0)
    else if h1 : p.1 ≤ w.length then
      let i : Fin w.length := ⟨p.1 - 1, by omega⟩
      T.nextVisitInterior (T.leftDFA.stateAt w p).2 w[i] (Lookahead2DFT.rightStateAt T.rightDFA w p)
    else
      T.nextVisitRight (T.leftDFA.stateAt w p).2
  let firstP : Option Q :=
    if h0 : p.1 = 0 then some T.start else (T.leftDFA.stateAt w p).1
  have hloc_eq : T.localVisitsAt w p = unfoldOpt nextP (Fintype.card Q) firstP := by
    simp only [localVisitsAt, interiorVisits, nextP, firstP]
    split_ifs <;> rfl
  have hhead_map : ∀ (l : List (Q × Fin (w.length + 2))),
      (l.map Prod.fst).head? = l.head?.map Prod.fst := by
    intro l; cases l <;> rfl
  have hnext_at_p : ∀ (m : ℕ) (q : Q),
      (T.runAux w m (q, p)).isSome →
      (((T.traceCfg w m (q, p)).filter (fun d => decide (d.2 = p))).map Prod.fst) =
        q :: (match T.nextCfg w (q, p) with
              | none => []
              | some c' =>
                ((T.traceCfg w (m - 1) c').filter (fun d => decide (d.2 = p))).map Prod.fst) := by
    intro m q hm
    cases m with
    | zero => simp [runAux_zero] at hm
    | succ m =>
      simp only [traceCfg_succ, Nat.add_sub_cancel]
      cases T.nextCfg w (q, p) <;> simp
  have hhead_next : ∀ (m : ℕ) (q : Q),
      (T.runAux w (m + 1) (q, p)).isSome →
      (∀ j < m + 1, T.runAux w j (q, p) = none) →
      (match T.nextCfg w (q, p) with
       | none => (none : Option Q)
       | some c' =>
         (((T.traceCfg w m c').filter (fun d => decide (d.2 = p))).map Prod.fst).head?) =
        nextP q := by
    intro m q hm hminm
    have hhead_eq_iff : ∀ (c' : Q × Fin (w.length + 2)) (r : Option Q),
        (∀ q', ((T.traceCfg w m c').filter (fun d => decide (d.2 = p))).head? = some (q', p) ↔
          r = some q') →
        (((T.traceCfg w m c').filter (fun d => decide (d.2 = p))).map Prod.fst).head? = r := by
      intro c' r hiff
      rw [hhead_map]
      cases hh : ((T.traceCfg w m c').filter (fun d => decide (d.2 = p))).head? with
      | none =>
        cases hr : r with
        | none => rfl
        | some q' =>
          have := (hiff q').2 hr
          rw [hh] at this; cases this
      | some d =>
        have hdp : d.2 = p := by
          have hmem : d ∈ (T.traceCfg w m c').filter (fun d => decide (d.2 = p)) :=
            List.mem_of_head? hh
          simp only [List.mem_filter, decide_eq_true_eq] at hmem
          exact hmem.2
        have hd_eq : d = (d.1, p) := Prod.ext rfl hdp
        rw [hd_eq] at hh
        rw [(hiff d.1).1 hh]; rfl
    by_cases h0 : p.1 = 0
    · have hp0 : p = 0 := Fin.ext h0
      subst hp0
      have hnp : nextP q = T.nextVisitLeft (Lookahead2DFT.rightStateAt T.rightDFA w 0) q := by
        simp [nextP]
      rw [hnp, T.nextCfg_left]
      simp only [nextVisitLeft]
      cases hd : T.deltaLeft q with
      | halt => rfl
      | step q' dir =>
        dsimp only
        cases dir with
        | left => rw [movePos_left_zero]; rfl
        | stay =>
          rw [movePos_stay]
          have hnc : T.nextCfg w (q, 0) = some (q', 0) := by
            rw [T.nextCfg_left, hd]; dsimp only; rw [movePos_stay]; rfl
          obtain ⟨hcm', _⟩ := T.min_next_of_minimal w hm hminm hnc
          cases m with
          | zero => simp [runAux_zero] at hcm'
          | succ m' =>
            simp only [Option.map_some, traceCfg_succ]
            cases T.nextCfg w (q', 0) <;> simp
        | right =>
          have hlt0 : (0 : Fin (w.length + 2)).1 + 1 < w.length + 2 := by simp
          rw [movePos_right_of_lt hlt0]
          have hnc : T.nextCfg w (q, 0) = some (q', ⟨1, by omega⟩) := by
            rw [T.nextCfg_left, hd]; dsimp only; rw [movePos_right_of_lt hlt0]; rfl
          obtain ⟨hcm', hminm'⟩ := T.min_next_of_minimal w hm hminm hnc
          dsimp only
          refine hhead_eq_iff (q', ⟨1, by omega⟩) _ fun q'' => ?_
          rw [(htr_first m (q', ⟨1, by omega⟩) hcm' hminm').2 q'' (by simp)]
          have hr0 : Lookahead2DFT.rightStateAt T.rightDFA w 0 =
              T.rightDFA.run (w.drop 0).reverse := by simp [Lookahead2DFT.rightStateAt_eq_ite]
          rw [hr0]
          exact (T.rightDFA_run_spec w (Nat.zero_le w.length) q' q'').symm
    · by_cases h1 : p.1 ≤ w.length
      · obtain ⟨i, hp_eq⟩ : ∃ i : Fin w.length,
            p = ⟨i.1 + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt i.isLt)⟩ :=
          ⟨⟨p.1 - 1, by omega⟩, Fin.ext (by simp; omega)⟩
        subst hp_eq
        have hnp : nextP q =
            T.nextVisitInterior (T.leftDFA.stateAt w ⟨i.1 + 1, by omega⟩).2 w[i]
              (Lookahead2DFT.rightStateAt T.rightDFA w ⟨i.1 + 1, by omega⟩) q := by
          simp only [nextP, Nat.succ_ne_zero, ↓reduceDIte, show i.1 + 1 ≤ w.length by omega,
            Nat.add_sub_cancel]
        rw [hnp, T.nextCfg_sym]
        simp only [nextVisitInterior]
        cases hd : T.deltaSym q w[i] with
        | halt => rfl
        | step q' dir out =>
          dsimp only
          cases dir with
          | stay =>
            rw [movePos_stay]
            have hnc : T.nextCfg w (q, ⟨i.1 + 1, by omega⟩) = some (q', ⟨i.1 + 1, by omega⟩) := by
              rw [T.nextCfg_sym, hd]; dsimp only; rw [movePos_stay]; rfl
            obtain ⟨hcm', _⟩ := T.min_next_of_minimal w hm hminm hnc
            cases m with
            | zero => simp [runAux_zero] at hcm'
            | succ m' =>
              simp only [Option.map_some, traceCfg_succ]
              cases T.nextCfg w (q', ⟨i.1 + 1, by omega⟩) <;> simp
          | left =>
            have hpos : 0 < (⟨i.1 + 1, by omega⟩ : Fin (w.length + 2)).1 := by simp
            rw [movePos_left_of_pos hpos]
            have hnc : T.nextCfg w (q, ⟨i.1 + 1, by omega⟩) = some (q', ⟨i.1, by omega⟩) := by
              rw [T.nextCfg_sym, hd]; dsimp only; rw [movePos_left_of_pos hpos]; simp
            obtain ⟨hcm', hminm'⟩ := T.min_next_of_minimal w hm hminm hnc
            dsimp only
            have hfin_eq : (⟨i.1 + 1 - 1, by omega⟩ : Fin (w.length + 2)) = ⟨i.1, by omega⟩ :=
              Fin.ext (by simp)
            rw [hfin_eq]
            refine hhead_eq_iff (q', ⟨i.1, by omega⟩) _ fun q'' => ?_
            rw [(htr_first m (q', ⟨i.1, by omega⟩) hcm' hminm').1 q'' (by simp)]
            have hL : T.leftDFA.stateAt w ⟨i.1 + 1, by omega⟩ = T.leftDFA.run (w.take i.1) := by
              simp [SimpleDFA.stateAt_eq_ite]
            rw [hL]
            exact ((T.leftDFA_run_spec w (le_of_lt i.isLt)).1 q' q'').symm
          | right =>
            have hltp : (⟨i.1 + 1, by omega⟩ : Fin (w.length + 2)).1 + 1 < w.length + 2 := by
              dsimp only; omega
            rw [movePos_right_of_lt hltp]
            have hnc : T.nextCfg w (q, ⟨i.1 + 1, by omega⟩) = some (q', ⟨i.1 + 2, by omega⟩) := by
              rw [T.nextCfg_sym, hd]; dsimp only; rw [movePos_right_of_lt hltp]; rfl
            obtain ⟨hcm', hminm'⟩ := T.min_next_of_minimal w hm hminm hnc
            dsimp only
            refine hhead_eq_iff (q', ⟨i.1 + 2, by omega⟩) _ fun q'' => ?_
            rw [(htr_first m (q', ⟨i.1 + 2, by omega⟩) hcm' hminm').2 q'' (by simp)]
            have hR : Lookahead2DFT.rightStateAt T.rightDFA w ⟨i.1 + 1, by omega⟩ =
                T.rightDFA.run (w.drop (i.1 + 1)).reverse := by
              simp [Lookahead2DFT.rightStateAt_eq_ite, show i.1 + 1 ≤ w.length by omega]
            rw [hR]
            exact (T.rightDFA_run_spec w (by omega) q' q'').symm
      · have hp_last : p = Fin.last (w.length + 1) :=
          Fin.ext (by simp only [Fin.val_last]; omega)
        subst hp_last
        have hnp : nextP q = T.nextVisitRight (T.leftDFA.stateAt w (Fin.last (w.length + 1))).2 q :=
          by simp [nextP, show ¬(w.length + 1 ≤ w.length) by omega]
        rw [hnp, T.nextCfg_right]
        simp only [nextVisitRight]
        cases hd : T.deltaRight q with
        | halt => rfl
        | step q' dir =>
          dsimp only
          cases dir with
          | right => rw [movePos_right_last]; rfl
          | stay =>
            rw [movePos_stay]
            have hnc : T.nextCfg w (q, Fin.last (w.length + 1)) =
                some (q', Fin.last (w.length + 1)) := by
              rw [T.nextCfg_right, hd]; dsimp only; rw [movePos_stay]; rfl
            obtain ⟨hcm', _⟩ := T.min_next_of_minimal w hm hminm hnc
            cases m with
            | zero => simp [runAux_zero] at hcm'
            | succ m' =>
              simp only [Option.map_some, traceCfg_succ]
              cases T.nextCfg w (q', Fin.last (w.length + 1)) <;> simp
          | left =>
            have hpos : 0 < (Fin.last (w.length + 1)).1 := by simp
            rw [movePos_left_of_pos hpos]
            have hnc : T.nextCfg w (q, Fin.last (w.length + 1)) =
                some (q', ⟨w.length, by omega⟩) := by
              rw [T.nextCfg_right, hd]; dsimp only; rw [movePos_left_of_pos hpos]; simp
            obtain ⟨hcm', hminm'⟩ := T.min_next_of_minimal w hm hminm hnc
            dsimp only
            have hfin_eq : (⟨(Fin.last (w.length + 1)).1 - 1, by omega⟩ : Fin (w.length + 2)) =
                ⟨w.length, by omega⟩ := Fin.ext (by simp)
            rw [hfin_eq]
            refine hhead_eq_iff (q', ⟨w.length, by omega⟩) _ fun q'' => ?_
            rw [(htr_first m (q', ⟨w.length, by omega⟩) hcm' hminm').1 q'' (by simp)]
            have hL : T.leftDFA.stateAt w (Fin.last (w.length + 1)) =
                T.leftDFA.run (w.take w.length) := by
              simp [SimpleDFA.stateAt_eq_ite]
            rw [hL]
            exact ((T.leftDFA_run_spec w (le_refl w.length)).1 q' q'').symm
  have hunfold_eq : ∀ (n : ℕ) (L : List Q), L.length ≤ n →
      (∀ (idx : ℕ) (hidx : idx < L.length), L[idx + 1]? = nextP L[idx]) →
      L = unfoldOpt nextP n L.head? := by
    intro n
    induction n with
    | zero =>
      intro L hlen _
      have : L = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      rw [this]; rfl
    | succ n ih =>
      intro L hlen hstep
      cases L with
      | nil => rfl
      | cons a tl =>
        simp only [List.head?_cons, unfoldOpt]
        congr 1
        have htl_head : tl.head? = nextP a := by
          have := hstep 0 (by simp)
          simpa [List.head?_eq_getElem?] using this
        rw [← htl_head]
        refine ih tl (by simp at hlen; omega) fun idx hidx => ?_
        have := hstep (idx + 1) (by simp; omega)
        simpa using this
  let L := ((T.traceCfg w k (T.start, 0)).filter (fun c => decide (c.2 = p))).map Prod.fst
  have hL_nodup : L.Nodup := by
    have hfilt : ((T.traceCfg w k (T.start, 0)).filter (fun c => decide (c.2 = p))).Nodup :=
      hnodup_tr.filter _
    refine List.Nodup.map_on (fun x hx y hy hxy => ?_) hfilt
    simp only [List.mem_filter, decide_eq_true_eq] at hx hy
    exact Prod.ext hxy (hx.2.trans hy.2.symm)
  have hL_len : L.length ≤ Fintype.card Q := hL_nodup.length_le_card
  have hL_head : L.head? = firstP := by
    rw [show L.head? =
        (((T.traceCfg w k (T.start, 0)).filter (fun c => decide (c.2 = p))).head?).map Prod.fst from
      hhead_map _]
    by_cases h0 : p.1 = 0
    · have hp0 : p = 0 := Fin.ext h0
      subst hp0
      have hfirst : firstP = some T.start := by simp [firstP]
      rw [hfirst]
      cases k with
      | zero => simp [runAux_zero] at hk
      | succ k' =>
        simp only [traceCfg_succ]
        cases T.nextCfg w (T.start, 0) <;> simp
    · have hfirst : firstP = (T.leftDFA.stateAt w p).1 := by simp [firstP, h0]
      rw [hfirst]
      have hL_st : T.leftDFA.stateAt w p = T.leftDFA.run (w.take (p.1 - 1)) := by
        simp [SimpleDFA.stateAt_eq_ite, h0]
      rw [hL_st]
      have hiff : ∀ q',
          ((T.traceCfg w k (T.start, 0)).filter (fun c => decide (c.2 = p))).head? = some (q', p) ↔
            (T.leftDFA.run (w.take (p.1 - 1))).1 = some q' := by
        intro q'
        have hlt0 : ((T.start, (0 : Fin (w.length + 2))).2).1 < p.1 := by
          dsimp only; simp only [Fin.val_zero]; omega
        rw [(htr_first k (T.start, 0) hk hmin).1 q' hlt0]
        exact ((T.leftDFA_run_spec w (by omega)).2 q').symm
      cases hh : ((T.traceCfg w k (T.start, 0)).filter (fun c => decide (c.2 = p))).head? with
      | none =>
        cases hr : (T.leftDFA.run (w.take (p.1 - 1))).1 with
        | none => rfl
        | some q' =>
          have := (hiff q').2 hr
          rw [hh] at this; cases this
      | some d =>
        have hdp : d.2 = p := by
          have hmem := List.mem_of_head? hh
          simp only [List.mem_filter, decide_eq_true_eq] at hmem
          exact hmem.2
        have hd_eq : d = (d.1, p) := Prod.ext rfl hdp
        rw [hd_eq] at hh
        rw [(hiff d.1).1 hh]; rfl
  have hconsec : ∀ (m : ℕ) (c : Q × Fin (w.length + 2)),
      (T.runAux w m c).isSome →
      (∀ j < m, T.runAux w j c = none) →
      ∀ (idx : ℕ)
        (hidx : idx < (((T.traceCfg w m c).filter
          (fun d => decide (d.2 = p))).map Prod.fst).length),
        (((T.traceCfg w m c).filter (fun d => decide (d.2 = p))).map Prod.fst)[idx + 1]? =
          nextP (((T.traceCfg w m c).filter (fun d => decide (d.2 = p))).map Prod.fst)[idx] := by
    intro m
    induction m with
    | zero => intro c hc; simp [runAux_zero] at hc
    | succ m ihm =>
      intro c hcm hminm idx hidx
      by_cases hcp : c.2 = p
      · have hc_eq : c = (c.1, p) := Prod.ext rfl hcp
        rw [hc_eq] at hcm hminm
        have hLm : ((T.traceCfg w (m + 1) c).filter (fun d => decide (d.2 = p))).map Prod.fst =
            c.1 :: (match T.nextCfg w (c.1, p) with
                    | none => []
                    | some c' =>
                      ((T.traceCfg w m c').filter (fun d => decide (d.2 = p))).map Prod.fst) := by
          rw [hc_eq]; exact hnext_at_p (m + 1) c.1 hcm
        cases idx with
        | zero =>
          have h0_eq : (((T.traceCfg w (m + 1) c).filter
              (fun d => decide (d.2 = p))).map Prod.fst)[0] = c.1 := by simp [hLm]
          have h1_eq : (((T.traceCfg w (m + 1) c).filter
              (fun d => decide (d.2 = p))).map Prod.fst)[1]? =
              (match T.nextCfg w (c.1, p) with
               | none => none
               | some c' =>
                 (((T.traceCfg w m c').filter
                   (fun d => decide (d.2 = p))).map Prod.fst).head?) := by
            rw [hLm]
            simp only [List.getElem?_cons_succ]
            cases T.nextCfg w (c.1, p) <;> simp [List.head?_eq_getElem?]
          rw [h0_eq, h1_eq]
          exact hhead_next m c.1 hcm hminm
        | succ idx' =>
          cases hnc : T.nextCfg w (c.1, p) with
          | none =>
            rw [hLm, hnc] at hidx; simp at hidx
          | some c' =>
            obtain ⟨hcm', hminm'⟩ := T.min_next_of_minimal w hcm hminm hnc
            have htl : ((T.traceCfg w (m + 1) c).filter (fun d => decide (d.2 = p))).map Prod.fst =
                c.1 :: (((T.traceCfg w m c').filter (fun d => decide (d.2 = p))).map Prod.fst) := by
              rw [hLm, hnc]
            have hidx' : idx' <
                (((T.traceCfg w m c').filter (fun d => decide (d.2 = p))).map Prod.fst).length := by
              rw [htl, List.length_cons] at hidx; omega
            have hsub := ihm c' hcm' hminm' idx' hidx'
            simpa only [htl, List.getElem?_cons_succ, List.getElem_cons_succ] using hsub
      · cases hnc : T.nextCfg w c with
        | none =>
          have hLm : ((T.traceCfg w (m + 1) c).filter (fun d => decide (d.2 = p))).map Prod.fst =
              [] := by simp [traceCfg_succ, hnc, hcp]
          rw [hLm] at hidx; simp at hidx
        | some c' =>
          obtain ⟨hcm', hminm'⟩ := T.min_next_of_minimal w hcm hminm hnc
          have hLm : ((T.traceCfg w (m + 1) c).filter (fun d => decide (d.2 = p))).map Prod.fst =
              ((T.traceCfg w m c').filter (fun d => decide (d.2 = p))).map Prod.fst := by
            simp [traceCfg_succ, hnc, hcp]
          have hidx' : idx <
              (((T.traceCfg w m c').filter (fun d => decide (d.2 = p))).map Prod.fst).length := by
            rwa [← hLm]
          simpa only [hLm] using ihm c' hcm' hminm' idx hidx'
  rw [hloc_eq, ← hL_head]
  exact hunfold_eq (Fintype.card Q) L hL_len (hconsec k (T.start, 0) hk hmin)

/-- **Exact Local Visit Identity**: For any minimal-fuel halting trace of `T` on `w`, the
chronological list of states visited at position `p` equals `T.localVisitsAt w p`. -/
theorem localVisitsAt_eq_traceVisitsAt [Fintype Q] (T : TwoWayDFT Q Γ Δ) (w : List Γ)
    {k : ℕ} (hk : (T.runAux w k (T.start, 0)).isSome)
    (hmin : ∀ j < k, T.runAux w j (T.start, 0) = none) (p : Fin (w.length + 2)) :
    T.localVisitsAt w p =
      ((T.traceCfg w k (T.start, 0)).filter (fun c => decide (c.2 = p))).map Prod.fst :=
  (T.filter_traceCfg_eq_unfold w hk hmin p).symm

theorem localVisitsAt_nodup [Fintype Q] (T : TwoWayDFT Q Γ Δ) (w : List Γ)
    (htot : T.HaltsOn w) (p : Fin (w.length + 2)) :
    (T.localVisitsAt w p).Nodup := by
  obtain ⟨k, hk, hmin⟩ := T.exists_minimal_fuel w htot
  rw [T.localVisitsAt_eq_traceVisitsAt w hk hmin p]
  have hfilt := (T.traceCfg_nodup_of_minimal w hk hmin).1.filter (fun c => decide (c.2 = p))
  refine List.Nodup.map_on (fun x hx y hy hxy => ?_) hfilt
  simp only [List.mem_filter, decide_eq_true_eq] at hx hy
  exact Prod.ext hxy (hx.2.trans hy.2.symm)

theorem mem_localVisitsAt_iff_mem_trace [Fintype Q] (T : TwoWayDFT Q Γ Δ) (w : List Γ)
    {k : ℕ} (hk : (T.runAux w k (T.start, 0)).isSome)
    (hmin : ∀ j < k, T.runAux w j (T.start, 0) = none)
    (q : Q) (p : Fin (w.length + 2)) :
    q ∈ T.localVisitsAt w p ↔ (q, p) ∈ T.traceCfg w k (T.start, 0) := by
  rw [T.localVisitsAt_eq_traceVisitsAt w hk hmin p]
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, Prod.exists]
  constructor
  · rintro ⟨q', p', ⟨hmem, rfl⟩, rfl⟩; exact hmem
  · intro hmem; exact ⟨q, p, ⟨hmem, rfl⟩, rfl⟩

/-! ## Bimachine additive output-count formula -/

/-- Output emitted by `T` when in state `q` reading interior letter `c` (empty if halting). -/
@[expose] def emitAt (T : TwoWayDFT Q Γ Δ) (q : Q) (c : Γ) : List Δ :=
  match T.deltaSym q c with
  | .halt => []
  | .step _ _ out => out

theorem emitAt_eq (T : TwoWayDFT Q Γ Δ) (q : Q) (c : Γ) :
    T.emitAt q c = match T.deltaSym q c with | .halt => [] | .step _ _ out => out := rfl

private theorem runAux_map_sum_eq_trace (T : TwoWayDFT Q Γ Δ) (w : List Γ) (φ : Δ → ℕ)
    {k : ℕ} {c : Q × Fin (w.length + 2)} {res : List (Δ × Fin w.length)}
    (h : T.runAux w k c = some res) (hmin : ∀ j < k, T.runAux w j c = none) :
    ((res.map Prod.fst).map φ).sum =
      ((T.traceCfg w k c).map fun d => (((T.stepOut w d).map Prod.fst).map φ).sum).sum := by
  induction k generalizing c res with
  | zero => simp [runAux_zero] at h
  | succ k ih =>
    simp only [runAux_succ] at h
    cases hst : T.stepCfg w c with
    | none =>
      rw [hst] at h; cases h
      have hk0 : k = 0 := by
        by_contra hne
        have h1 := hmin 1 (by omega)
        simp [runAux_succ, hst] at h1
      subst hk0
      simp [traceCfg_succ, nextCfg_eq, stepOut_eq, hst]
    | some r =>
      rcases r with ⟨q', p', out⟩
      rw [hst] at h
      simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨res', hres', rfl⟩
      have hmin' : ∀ j < k, T.runAux w j (q', p') = none := by
        intro j hj
        have := hmin (j + 1) (by omega)
        simp only [runAux_succ, hst, Option.map_eq_none_iff] at this
        exact this
      have hnext : T.nextCfg w c = some (q', p') := by simp [nextCfg_eq, hst]
      have hout : T.stepOut w c = out := by simp [stepOut_eq, hst]
      simp only [traceCfg_succ, hnext, List.map_cons, List.sum_cons, hout, List.map_append,
        List.sum_append]
      rw [ih hres' hmin']

/-- **Bimachine Additive Output Formula**: For any halting `TwoWayDFT` `T`, input `w`, and
nonnegative letter weight `φ : Δ → ℕ`, the total weight of `T.eval w` equals the sum over
interior positions `i` of the local weight computed purely from `(L_i, w[i], R_i)`. -/
theorem sum_eval_eq_sum_interiorVisits [Fintype Q] (T : TwoWayDFT Q Γ Δ) (w : List Γ)
    (htot : T.HaltsOn w) (φ : Δ → ℕ) :
    ((T.eval w).map φ).sum =
      ∑ i : Fin w.length,
        (((T.interiorVisits (T.leftDFA.stateAt w ⟨i.1 + 1, by omega⟩) w[i]
            (Lookahead2DFT.rightStateAt T.rightDFA w ⟨i.1 + 1, by omega⟩)).flatMap
          (fun q => T.emitAt q w[i])).map φ).sum := by
  obtain ⟨k, hk, hmin⟩ := T.exists_minimal_fuel w htot
  rcases Option.isSome_iff_exists.1 hk with ⟨res, hres⟩
  have heval : T.eval w = res.map Prod.fst := by
    rw [T.eval_eq_map_fst, T.evalOrigin_eq_of_runAux w hres]
  rw [heval, T.runAux_map_sum_eq_trace w φ hres hmin]
  have hpart : ∀ (l : List (Q × Fin (w.length + 2))) (f : Q × Fin (w.length + 2) → ℕ),
      (l.map f).sum =
        ∑ p : Fin (w.length + 2), ((l.filter (fun d => decide (d.2 = p))).map f).sum := by
    intro l f
    induction l with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, ih, List.filter_cons]
      have hsum_add : ∀ (p : Fin (w.length + 2)),
          ((if decide (a.2 = p) = true then a :: tl.filter (fun d => decide (d.2 = p))
            else tl.filter (fun d => decide (d.2 = p))).map f).sum =
          (if a.2 = p then f a else 0) +
            ((tl.filter (fun d => decide (d.2 = p))).map f).sum := by
        intro p
        by_cases hap : a.2 = p <;> simp [hap]
      simp_rw [hsum_add, Finset.sum_add_distrib]
      have hsingle : (∑ p : Fin (w.length + 2), if a.2 = p then f a else 0) = f a := by
        rw [Finset.sum_ite_eq Finset.univ a.2 (fun _ => f a)]
        simp
      rw [hsingle]
  rw [hpart]
  have hzero0 :
      (((T.traceCfg w k (T.start, 0)).filter (fun d => decide (d.2 = 0))).map
        fun d => (((T.stepOut w d).map Prod.fst).map φ).sum).sum = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hx
    rcases hx with ⟨⟨q, p⟩, ⟨_, rfl⟩, rfl⟩
    simp only [stepOut_eq, T.stepCfg_left]
    cases T.deltaLeft q with
    | halt => rfl
    | step q' m => dsimp only; cases movePos (0 : Fin (w.length + 2)) m <;> rfl
  have hzeroLast :
      (((T.traceCfg w k (T.start, 0)).filter
        (fun d => decide (d.2 = Fin.last (w.length + 1)))).map
        fun d => (((T.stepOut w d).map Prod.fst).map φ).sum).sum = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hx
    rcases hx with ⟨⟨q, p⟩, ⟨_, rfl⟩, rfl⟩
    simp only [stepOut_eq, T.stepCfg_right]
    cases T.deltaRight q with
    | halt => rfl
    | step q' m => dsimp only; cases movePos (Fin.last (w.length + 1)) m <;> rfl
  rw [Fin.sum_univ_succ, hzero0, zero_add, Fin.sum_univ_castSucc, Fin.succ_last, hzeroLast,
    add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpos : (Fin.succ i.castSucc : Fin (w.length + 2)) = ⟨i.1 + 1, by omega⟩ := Fin.ext rfl
  rw [hpos]
  have hvis : T.interiorVisits (T.leftDFA.stateAt w ⟨i.1 + 1, by omega⟩) w[i]
      (Lookahead2DFT.rightStateAt T.rightDFA w ⟨i.1 + 1, by omega⟩) =
      ((T.traceCfg w k (T.start, 0)).filter
        (fun c => decide (c.2 = ⟨i.1 + 1, by omega⟩))).map Prod.fst := by
    have hloc := T.localVisitsAt_eq_traceVisitsAt w hk hmin ⟨i.1 + 1, by omega⟩
    simpa [localVisitsAt, show i.1 + 1 ≤ w.length by omega] using hloc
  have hsum_flat : ∀ (l : List (Q × Fin (w.length + 2)))
      (f : Q × Fin (w.length + 2) → List Δ),
      ((l.flatMap f).map φ).sum = (l.map fun a => ((f a).map φ).sum).sum := by
    intro l f
    induction l with
    | nil => rfl
    | cons a tl ih => simp [ih]
  rw [hvis, List.flatMap_map, hsum_flat]
  refine congrArg List.sum (List.map_congr_left fun d hd => ?_)
  simp only [List.mem_filter, decide_eq_true_eq] at hd
  rcases d with ⟨q, p⟩
  dsimp only at hd ⊢
  rcases hd with ⟨_, rfl⟩
  simp only [stepOut_eq, T.stepCfg_sym, emitAt]
  cases T.deltaSym q w[i] with
  | halt => rfl
  | step q' m out =>
    have hsome : (movePos (⟨i.1 + 1, by omega⟩ : Fin (w.length + 2)) m).isSome := by
      cases m with
      | stay => simp [movePos_eq]
      | left => simp [movePos_eq]
      | right =>
        rw [movePos_right_of_lt (show i.1 + 1 + 1 < w.length + 2 by omega)]; rfl
    rcases Option.isSome_iff_exists.1 hsome with ⟨p', hp'⟩
    simp [hp', List.map_map, Function.comp_def]

/-! ## Local predecessor direction for backward simulation -/

/-- Direction from which `T` entered configuration `(q, p)` immediately before visiting it. -/
inductive PredDir (Q : Type*) where
  | stay (qPrev : Q)
  | fromLeft
  | fromRight
  deriving DecidableEq

/-- Given the chronological visit list `L` at `p`, find the state immediately preceding `q` in `L`
(if `q` is not the first element of `L`). -/
@[expose] def prevInList {α : Type*} [DecidableEq α] (q : α) : List α → Option α
  | [] => none
  | [_] => none
  | a :: b :: tl => if b = q then some a else prevInList q (b :: tl)

theorem prevInList_eq_some_iff {α : Type*} [DecidableEq α] {q a : α} {L : List α}
    (hnd : L.Nodup) :
    prevInList q L = some a ↔
      ∃ (i : ℕ) (hi : i + 1 < L.length), L[i] = a ∧ L[i + 1] = q := by
  induction L with
  | nil => simp [prevInList]
  | cons x tl ih =>
    cases tl with
    | nil => simp [prevInList]
    | cons y tl' =>
      simp only [prevInList]
      have hnd_tl : (y :: tl').Nodup := (List.nodup_cons.1 hnd).2
      by_cases hyq : y = q
      · subst hyq
        simp only [↓reduceIte, Option.some.injEq]
        constructor
        · rintro rfl; exact ⟨0, by simp, rfl, rfl⟩
        · rintro ⟨i, hi, ha, hq⟩
          cases i with
          | zero => simpa using ha
          | succ i =>
            exfalso
            have hnd_y : y ∉ tl' := (List.nodup_cons.1 hnd_tl).1
            have hmem : y ∈ tl' := by
              rw [← hq]; exact List.getElem_mem (by simp at hi; omega)
            exact hnd_y hmem
      · simp only [hyq, ↓reduceIte, ih hnd_tl]
        constructor
        · rintro ⟨i, hi, ha, hq⟩
          exact ⟨i + 1, by simp at hi ⊢; omega, ha, hq⟩
        · rintro ⟨i, hi, ha, hq⟩
          cases i with
          | zero =>
            simp only [Nat.zero_add, List.getElem_cons_succ, List.getElem_cons_zero] at hq
            exact (hyq hq).elim
          | succ i => exact ⟨i, by simp at hi ⊢; omega, ha, hq⟩

/-- Determine locally from `(p, behL, c, retR)` and `q ∈ localVisitsAt w p` whether the unique
predecessor of `(q, p) ≠ (T.start, 0)` on `T`'s trace is at `p` (via `.stay`), at `p - 1`
(`.fromLeft`), or at `p + 1` (`.fromRight`). -/
@[expose] def localPredDir [Fintype Q] [DecidableEq Q] (T : TwoWayDFT Q Γ Δ) (w : List Γ)
    (p : Fin (w.length + 2)) (q : Q) : PredDir Q :=
  match prevInList q (T.localVisitsAt w p) with
  | none => .fromLeft
  | some q₀ =>
    if h0 : p.1 = 0 then
      match T.deltaLeft q₀ with
      | .step _ .stay => .stay q₀
      | _ => .fromRight
    else if h1 : p.1 ≤ w.length then
      let i : Fin w.length := ⟨p.1 - 1, by omega⟩
      match T.deltaSym q₀ w[i] with
      | .step _ .stay _ => .stay q₀
      | .step _ .left _ => .fromLeft
      | _ => .fromRight
    else
      match T.deltaRight q₀ with
      | .step _ .stay => .stay q₀
      | _ => .fromLeft

theorem localPredDir_eq [Fintype Q] [DecidableEq Q] (T : TwoWayDFT Q Γ Δ) (w : List Γ)
    (p : Fin (w.length + 2)) (q : Q) :
    T.localPredDir w p q =
      match prevInList q (T.localVisitsAt w p) with
      | none => .fromLeft
      | some q₀ =>
        if h0 : p.1 = 0 then
          match T.deltaLeft q₀ with | .step _ .stay => .stay q₀ | _ => .fromRight
        else if h1 : p.1 ≤ w.length then
          let i : Fin w.length := ⟨p.1 - 1, by omega⟩
          match T.deltaSym q₀ w[i] with
          | .step _ .stay _ => .stay q₀ | .step _ .left _ => .fromLeft | _ => .fromRight
        else
          match T.deltaRight q₀ with | .step _ .stay => .stay q₀ | _ => .fromLeft := rfl

/-- Along a minimal-fuel halting trace `tr`, consecutive configurations `tr[t] → tr[t+1]` satisfy:
1. `tr[t]` is the UNIQUE element of `tr` whose `nextCfg` is `some tr[t+1]`;
2. `localPredDir` at `tr[t+1]` predicts the exact position of `tr[t]`. -/
theorem trace_pred_spec [Fintype Q] [DecidableEq Q] (T : TwoWayDFT Q Γ Δ) (w : List Γ)
    {k : ℕ} (hk : (T.runAux w k (T.start, 0)).isSome)
    (hmin : ∀ j < k, T.runAux w j (T.start, 0) = none) :
    let tr := T.traceCfg w k (T.start, 0)
    (∀ t (ht : t + 1 < tr.length), T.nextCfg w tr[t] = some tr[t + 1]) ∧
    (∀ t (ht : t + 1 < tr.length) (c : Q × Fin (w.length + 2)),
      c ∈ tr → T.nextCfg w c = some tr[t + 1] → c = tr[t]) ∧
    (∀ t (ht : t + 1 < tr.length),
      match T.localPredDir w tr[t + 1].2 tr[t + 1].1 with
      | .stay qPrev => tr[t] = (qPrev, tr[t + 1].2)
      | .fromLeft => tr[t].2.1 + 1 = tr[t + 1].2.1
      | .fromRight => tr[t].2.1 = tr[t + 1].2.1 + 1) := by
  intro tr
  have htr_nd : tr.Nodup := (T.traceCfg_nodup_of_minimal w hk hmin).1
  have htr_head_all : ∀ (m : ℕ) (c : Q × Fin (w.length + 2)),
      (T.runAux w m c).isSome → (T.traceCfg w m c).head? = some c := by
    intro m c hm
    cases m with
    | zero => simp [runAux_zero] at hm
    | succ m' =>
      simp only [traceCfg_succ]
      cases T.nextCfg w c <;> rfl
  have hstep_all : ∀ (m : ℕ) (c : Q × Fin (w.length + 2)),
      (T.runAux w m c).isSome → (∀ j < m, T.runAux w j c = none) →
      ∀ t (ht : t + 1 < (T.traceCfg w m c).length),
        T.nextCfg w (T.traceCfg w m c)[t] = some (T.traceCfg w m c)[t + 1] := by
    intro m
    induction m with
    | zero => intro c hc; simp [runAux_zero] at hc
    | succ m ih =>
      intro c hcm hminm t
      cases hn : T.nextCfg w c with
      | none => intro ht; simp [traceCfg_succ, hn] at ht
      | some c' =>
        intro ht
        simp only [traceCfg_succ, hn] at ht ⊢
        obtain ⟨hcm', hminm'⟩ := T.min_next_of_minimal w hcm hminm hn
        cases t with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          have hpos' : 0 < (T.traceCfg w m c').length := by
            simp only [List.length_cons] at ht; omega
          have h0' : (T.traceCfg w m c')[0]'hpos' = c' := by
            have h1 := htr_head_all m c' hcm'
            rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos'] at h1
            exact Option.some.inj h1
          rw [h0', hn]
        | succ t' =>
          exact ih c' hcm' hminm' t' (by simp at ht; omega)
  have htr_step : ∀ t (ht : t + 1 < tr.length), T.nextCfg w tr[t] = some tr[t + 1] :=
    hstep_all k (T.start, 0) hk hmin
  have hcons_last : ∀ (a : Q × Fin (w.length + 2)) (l : List (Q × Fin (w.length + 2)))
      (hl : 0 < l.length),
      (a :: l)[(a :: l).length - 1]'(by simp) = l[l.length - 1]'(by omega) := by
    intro a l hl
    cases l with
    | nil => simp at hl
    | cons x xs => simp
  have hlast_halt : ∀ (m : ℕ) (c : Q × Fin (w.length + 2)),
      (T.runAux w m c).isSome → (∀ j < m, T.runAux w j c = none) →
      ∀ (hm : 0 < (T.traceCfg w m c).length),
        T.nextCfg w (T.traceCfg w m c)[(T.traceCfg w m c).length - 1] = none := by
    intro m
    induction m with
    | zero => intro c hc; simp [runAux_zero] at hc
    | succ m ih =>
      intro c hcm hminm
      cases hn : T.nextCfg w c with
      | none => intro _; simp [traceCfg_succ, hn]
      | some c' =>
        intro _
        simp only [traceCfg_succ, hn]
        obtain ⟨hcm', hminm'⟩ := T.min_next_of_minimal w hcm hminm hn
        have hlen' : (T.traceCfg w m c').length = m :=
          (T.traceCfg_nodup_of_minimal w hcm' hminm').2
        have hmpos : 0 < (T.traceCfg w m c').length := by
          cases m with
          | zero => simp [runAux_zero] at hcm'
          | succ _ => omega
        rw [hcons_last c (T.traceCfg w m c') hmpos]
        exact ih c' hcm' hminm' hmpos
  have huniq : ∀ t (ht : t + 1 < tr.length) (c : Q × Fin (w.length + 2)),
      c ∈ tr → T.nextCfg w c = some tr[t + 1] → c = tr[t] := by
    intro t ht c hmem hnc
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hmem
    by_cases hlast : s + 1 < tr.length
    · have hs_step := htr_step s hlast
      rw [hnc] at hs_step
      have heq : tr[s + 1] = tr[t + 1] := (Option.some.inj hs_step).symm
      have hidx : s + 1 = t + 1 := (List.Nodup.getElem_inj_iff htr_nd).1 heq
      have hst : s = t := by omega
      subst hst; rfl
    · have hsl : s = tr.length - 1 := by omega
      subst hsl
      have hnone := hlast_halt k (T.start, 0) hk hmin (show 0 < tr.length by omega)
      rw [hnone] at hnc; cases hnc
  refine ⟨htr_step, huniq, fun t ht => ?_⟩
  let p := tr[t + 1].2
  let q := tr[t + 1].1
  change match T.localPredDir w p q with
    | .stay qPrev => tr[t] = (qPrev, p)
    | .fromLeft => tr[t].2.1 + 1 = p.1
    | .fromRight => tr[t].2.1 = p.1 + 1
  have hstep_adj : ∀ s (hs : s + 1 < tr.length),
      tr[s + 1].2.1 ≤ tr[s].2.1 + 1 ∧ tr[s].2.1 ≤ tr[s + 1].2.1 + 1 :=
    fun s hs => T.nextCfg_pos_adj w (htr_step s hs)
  have hsame_side : ∀ a b (hab : a ≤ b) (hb : b < tr.length),
      (∀ s, a ≤ s → (hs : s ≤ b) → tr[s].2 ≠ p) →
      (tr[a].2.1 < p.1 → tr[b].2.1 < p.1) ∧ (p.1 < tr[a].2.1 → p.1 < tr[b].2.1) := by
    intro a b hab hb hno
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this; exact ⟨id, id⟩
    | succ b ih =>
      by_cases ha : a = b + 1
      · subst ha; exact ⟨id, id⟩
      · have ih' := ih (by omega) (by omega) (fun s hs1 hs2 => hno s hs1 (by omega))
        have hadj := hstep_adj b hb
        have hne : tr[b + 1].2.1 ≠ p.1 := fun h => hno (b + 1) (by omega) (le_refl _) (Fin.ext h)
        exact ⟨fun hlt => by have := ih'.1 hlt; omega, fun hgt => by have := ih'.2 hgt; omega⟩
  have htr_head : tr.head? = some (T.start, 0) := by
    cases k with
    | zero => simp [runAux_zero] at hk
    | succ k' =>
      simp only [tr, traceCfg_succ]
      cases T.nextCfg w (T.start, 0) <;> rfl
  have htr0 : tr[0]'(by omega) = (T.start, 0) := by
    have h1 : tr.head? = some (tr[0]'(by omega)) := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    rw [htr_head] at h1
    exact (Option.some.inj h1).symm
  have hvis := T.localVisitsAt_eq_traceVisitsAt w hk hmin p
  have hnd_vis : (T.localVisitsAt w p).Nodup := T.localVisitsAt_nodup w ⟨k, hk⟩ p
  simp only [localPredDir]
  cases hprev : prevInList q (T.localVisitsAt w p) with
  | none =>
    have hfirst_p : ∀ s (hst : s ≤ t), tr[s].2 ≠ p := by
      intro s hst heq
      have hsplit : tr = tr.take (t + 1) ++ tr[t + 1] :: tr.drop (t + 2) := by
        conv_lhs => rw [← List.take_append_drop (t + 1) tr]
        congr 1; exact (List.cons_getElem_drop_succ (h := ht)).symm
      have hmem_take : tr[s] ∈ tr.take (t + 1) := by
        have := List.getElem_mem (l := tr.take (t + 1)) (n := s) (by simp; omega)
        simpa [List.getElem_take] using this
      have hfilt_ne : ((tr.take (t + 1)).filter (fun c => decide (c.2 = p))) ≠ [] := by
        intro hemp
        have hmem_f : tr[s] ∈ (tr.take (t + 1)).filter (fun c => decide (c.2 = p)) := by
          simp [List.mem_filter, hmem_take, heq]
        rw [hemp] at hmem_f; cases hmem_f
      let L1 := ((tr.take (t + 1)).filter (fun c => decide (c.2 = p))).map Prod.fst
      let L2 := ((tr.drop (t + 2)).filter (fun c => decide (c.2 = p))).map Prod.fst
      have hL_eq : T.localVisitsAt w p = L1 ++ q :: L2 := by
        rw [hvis]
        change (tr.filter (fun c => decide (c.2 = p))).map Prod.fst = _
        conv_lhs => rw [hsplit]
        have hdec : decide (tr[t + 1].2 = p) = true := decide_eq_true rfl
        simp only [List.filter_append, List.filter_cons, hdec, ↓reduceIte,
          List.map_append, List.map_cons]
        rfl
      have hL1_pos : 0 < L1.length := by
        cases h1 : (tr.take (t + 1)).filter (fun c => decide (c.2 = p)) with
        | nil => exact (hfilt_ne h1).elim
        | cons _ _ => simp [L1, h1]
      have hex_prev : prevInList q (T.localVisitsAt w p) = some L1[L1.length - 1] := by
        rw [prevInList_eq_some_iff hnd_vis]
        refine ⟨L1.length - 1, by rw [hL_eq]; simp; omega, ?_, ?_⟩
        · simp only [hL_eq, List.getElem_append_left (show L1.length - 1 < L1.length by omega)]
        · simp only [hL_eq, show L1.length - 1 + 1 = L1.length by omega,
            List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero]
      rw [hprev] at hex_prev; cases hex_prev
    have hp_pos : 0 < p.1 := by
      have hne0 := hfirst_p 0 (Nat.zero_le t)
      rw [htr0] at hne0
      by_contra h0
      exact hne0 (Fin.ext (by dsimp only; simp only [Fin.val_zero]; omega)).symm
    have ht_lt : tr[t].2.1 < p.1 := by
      have := (hsame_side 0 t (Nat.zero_le t) (by omega) (fun s _ hs2 => hfirst_p s hs2)).1
      rw [htr0] at this
      exact this hp_pos
    have hadj := hstep_adj t ht
    omega
  | some q₀ =>
    obtain ⟨idx, hidx, hq0_eq, hq_eq⟩ := (prevInList_eq_some_iff hnd_vis).1 hprev
    have hmem0 : (q₀, p) ∈ tr := (T.mem_localVisitsAt_iff_mem_trace w hk hmin q₀ p).1
      (by rw [← hq0_eq]; exact List.getElem_mem (by omega))
    obtain ⟨s, hs, htrs⟩ := List.getElem_of_mem hmem0
    have hst_rel : s ≤ t ∧ ∀ r, s < r → (hr : r ≤ t) → tr[r].2 ≠ p := by
      have hidx_tr : ∀ (l : List (Q × Fin (w.length + 2))) (i₁ i₂ : ℕ)
          (hi₁ : i₁ < l.length) (hi₂ : i₂ < l.length),
          l.Nodup → l[i₁].2 = p → l[i₂].2 = p →
          prevInList l[i₂].1 ((l.filter (fun c => decide (c.2 = p))).map Prod.fst) =
            some l[i₁].1 →
          i₁ < i₂ ∧ ∀ r, i₁ < r → (hr : r < i₂) → l[r].2 ≠ p := by
        intro l i₁ i₂ hi₁ hi₂ hndl h1 h2 hpr
        have hnd_f : ((l.filter (fun x => decide (x.2 = p))).map Prod.fst).Nodup := by
          refine List.Nodup.map_on (fun x hx y hy hxy => ?_) (hndl.filter _)
          simp only [List.mem_filter, decide_eq_true_eq] at hx hy
          exact Prod.ext hxy (hx.2.trans hy.2.symm)
        by_cases hlt12 : i₁ < i₂
        · refine ⟨hlt12, fun r hr1 hr2 hrp => ?_⟩
          have hsp : l = l.take r ++ l[r] :: l.drop (r + 1) := by
            conv_lhs => rw [← List.take_append_drop r l]
            congr 1; exact (List.cons_getElem_drop_succ (h := by omega)).symm
          let A := ((l.take r).filter (fun x => decide (x.2 = p))).map Prod.fst
          let C := ((l.drop (r + 1)).filter (fun x => decide (x.2 = p))).map Prod.fst
          have hF : ((l.filter (fun x => decide (x.2 = p))).map Prod.fst) = A ++ l[r].1 :: C := by
            conv_lhs => rw [hsp]
            simp only [List.filter_append, List.filter_cons, hrp, decide_true, ↓reduceIte,
              List.map_append, List.map_cons]
            rfl
          have ha_in_A : l[i₁].1 ∈ A := by
            simp only [A, List.mem_map, List.mem_filter, decide_eq_true_eq]
            refine ⟨l[i₁], ⟨?_, h1⟩, rfl⟩
            have := List.getElem_mem (l := l.take r) (n := i₁) (by simp; omega)
            simpa [List.getElem_take] using this
          have hc_in_C : l[i₂].1 ∈ C := by
            simp only [C, List.mem_map, List.mem_filter, decide_eq_true_eq]
            refine ⟨l[i₂], ⟨?_, h2⟩, rfl⟩
            have := List.getElem_mem (l := l.drop (r + 1)) (n := i₂ - (r + 1)) (by simp; omega)
            simpa [List.getElem_drop, show r + 1 + (i₂ - (r + 1)) = i₂ by omega] using this
          obtain ⟨j, hj, hja, hjc⟩ := (prevInList_eq_some_iff hnd_f).1 hpr
          obtain ⟨ja, hja_lt, hja_eq⟩ := List.getElem_of_mem ha_in_A
          obtain ⟨jc, hjc_lt, hjc_eq⟩ := List.getElem_of_mem hc_in_C
          have hj1 : j = ja := by
            have heq1 : (A ++ l[r].1 :: C)[j]'(by rw [← hF]; omega) =
                (A ++ l[r].1 :: C)[ja]'(by simp; omega) := by
              rw [List.getElem_append_left hja_lt, hja_eq]
              simpa [hF] using hja
            exact (List.Nodup.getElem_inj_iff (by rwa [← hF])).1 heq1
          have hj2 : j + 1 = A.length + 1 + jc := by
            have hlt_c : A.length + 1 + jc < (A ++ l[r].1 :: C).length := by simp; omega
            have heq2 : (A ++ l[r].1 :: C)[j + 1]'(by rw [← hF]; omega) =
                (A ++ l[r].1 :: C)[A.length + 1 + jc]'hlt_c := by
              have hgetR : (A ++ l[r].1 :: C)[A.length + 1 + jc]'hlt_c = C[jc]'hjc_lt := by
                rw [List.getElem_append_right (by omega)]
                have hsub : A.length + 1 + jc - A.length = jc + 1 := by omega
                simp only [hsub, List.getElem_cons_succ]
              rw [hgetR, hjc_eq]
              simpa [hF] using hjc
            exact (List.Nodup.getElem_inj_iff (by rwa [← hF])).1 heq2
          omega
        · exfalso
          by_cases heq12 : i₁ = i₂
          · subst heq12
            obtain ⟨j, hj, hj1, hj2⟩ := (prevInList_eq_some_iff hnd_f).1 hpr
            have := (List.Nodup.getElem_inj_iff hnd_f).1 (hj1.trans hj2.symm)
            omega
          · have hsp : l = l.take i₁ ++ l[i₁] :: l.drop (i₁ + 1) := by
              conv_lhs => rw [← List.take_append_drop i₁ l]
              congr 1; exact (List.cons_getElem_drop_succ (h := hi₁)).symm
            let A := ((l.take i₁).filter (fun x => decide (x.2 = p))).map Prod.fst
            let C := ((l.drop (i₁ + 1)).filter (fun x => decide (x.2 = p))).map Prod.fst
            have hF : ((l.filter (fun x => decide (x.2 = p))).map Prod.fst) =
                A ++ l[i₁].1 :: C := by
              conv_lhs => rw [hsp]
              simp only [List.filter_append, List.filter_cons, h1, decide_true, ↓reduceIte,
                List.map_append, List.map_cons]
              rfl
            have hc_in_A : l[i₂].1 ∈ A := by
              simp only [A, List.mem_map, List.mem_filter, decide_eq_true_eq]
              refine ⟨l[i₂], ⟨?_, h2⟩, rfl⟩
              have := List.getElem_mem (l := l.take i₁) (n := i₂) (by simp; omega)
              simpa [List.getElem_take] using this
            obtain ⟨j, hj, hj1, hj2⟩ := (prevInList_eq_some_iff hnd_f).1 hpr
            obtain ⟨j₂, hj₂_lt, hj₂_eq⟩ := List.getElem_of_mem hc_in_A
            have hja : j = A.length := by
              have hgetM : (A ++ l[i₁].1 :: C)[A.length]'(by simp) = l[i₁].1 := by simp
              have heq1 : (A ++ l[i₁].1 :: C)[j]'(by rw [← hF]; omega) =
                  (A ++ l[i₁].1 :: C)[A.length]'(by simp) := by
                rw [hgetM]
                simpa [hF] using hj1
              exact (List.Nodup.getElem_inj_iff (by rwa [← hF])).1 heq1
            have hjc : j + 1 = j₂ := by
              have heq2 : (A ++ l[i₁].1 :: C)[j + 1]'(by rw [← hF]; omega) =
                  (A ++ l[i₁].1 :: C)[j₂]'(by simp; omega) := by
                rw [List.getElem_append_left hj₂_lt, hj₂_eq]
                simpa [hF] using hj2
              exact (List.Nodup.getElem_inj_iff (by rwa [← hF])).1 heq2
            omega
      have hpr' : prevInList tr[t + 1].1 ((tr.filter (fun c => decide (c.2 = p))).map Prod.fst) =
          some tr[s].1 := by
        rw [← hvis, htrs]; exact hprev
      have ⟨hlt, hmid⟩ := hidx_tr tr s (t + 1) hs ht htr_nd (by rw [htrs]) rfl hpr'
      exact ⟨by omega, fun r hr1 hr2 => hmid r hr1 (by omega)⟩
    obtain ⟨hst_le, hmid⟩ := hst_rel
    have hs_step := htr_step s (by omega)
    rw [htrs] at hs_step
    have hadj_t := hstep_adj t ht
    by_cases h0 : p.1 = 0
    · have hp0 : p = 0 := Fin.ext h0
      simp only [h0, ↓reduceDIte]
      rw [hp0, T.nextCfg_left] at hs_step
      cases hd : T.deltaLeft q₀ with
      | halt => rw [hd] at hs_step; cases hs_step
      | step q' dir =>
        rw [hd] at hs_step; dsimp only at hs_step
        cases dir with
        | left => rw [movePos_left_zero] at hs_step; cases hs_step
        | stay =>
          rw [movePos_stay] at hs_step
          simp only [Option.map_some, Option.some.injEq] at hs_step
          have hst_eq : s = t := by
            by_contra hne
            exact hmid (s + 1) (by omega) (by omega) (by rw [← hs_step]; exact hp0.symm)
          subst hst_eq
          exact htrs
        | right =>
          have hlt0 : (0 : Fin (w.length + 2)).1 + 1 < w.length + 2 := by simp
          rw [movePos_right_of_lt hlt0] at hs_step
          simp only [Option.map_some, Option.some.injEq] at hs_step
          have hs_lt : s + 1 ≤ t := by
            by_contra hgt
            have : s = t := by omega
            subst this
            have hp_eq : p = ⟨1, by omega⟩ := by
              have := congrArg Prod.snd hs_step; simpa [p] using this.symm
            rw [hp0] at hp_eq; cases hp_eq
          have hgt_t : p.1 < tr[t].2.1 := by
            have := (hsame_side (s + 1) t hs_lt (by omega)
              (fun r hr1 hr2 => hmid r (by omega) hr2)).2
            rw [← hs_step] at this
            exact this (by simp [h0])
          omega
    · by_cases h1 : p.1 ≤ w.length
      · simp only [h0, h1, ↓reduceDIte]
        let i : Fin w.length := ⟨p.1 - 1, by omega⟩
        have hpi : p = ⟨i.1 + 1, by omega⟩ := Fin.ext (by simp [i]; omega)
        rw [hpi, T.nextCfg_sym] at hs_step
        cases hd : T.deltaSym q₀ w[i] with
        | halt => rw [hd] at hs_step; cases hs_step
        | step q' dir out =>
          rw [hd] at hs_step; dsimp only at hs_step
          cases dir with
          | stay =>
            rw [movePos_stay] at hs_step
            simp only [Option.map_some, Option.some.injEq] at hs_step
            have hst_eq : s = t := by
              by_contra hne
              exact hmid (s + 1) (by omega) (by omega) (by rw [← hs_step]; exact hpi.symm)
            subst hst_eq
            exact htrs
          | left =>
            have hpos : 0 < (⟨i.1 + 1, by omega⟩ : Fin (w.length + 2)).1 := by simp
            rw [movePos_left_of_pos hpos] at hs_step
            simp only [Option.map_some, Nat.add_sub_cancel, Option.some.injEq] at hs_step
            have hs_lt : s + 1 ≤ t := by
              by_contra hgt
              have : s = t := by omega
              subst this
              have hp_eq : p.1 = i.1 := by
                have := congrArg (fun x => x.2.1) hs_step; simpa [p] using this.symm
              simp [i] at hp_eq; omega
            have hlt_t : tr[t].2.1 < p.1 := by
              have := (hsame_side (s + 1) t hs_lt (by omega)
                (fun r hr1 hr2 => hmid r (by omega) hr2)).1
              rw [← hs_step] at this
              exact this (by rw [hpi]; simp)
            omega
          | right =>
            have hltp : (⟨i.1 + 1, by omega⟩ : Fin (w.length + 2)).1 + 1 < w.length + 2 := by
              simp [i]; omega
            rw [movePos_right_of_lt hltp] at hs_step
            simp only [Option.map_some, Option.some.injEq] at hs_step
            have hs_lt : s + 1 ≤ t := by
              by_contra hgt
              have : s = t := by omega
              subst this
              have hp_eq : p.1 = i.1 + 2 := by
                have := congrArg (fun x => x.2.1) hs_step; simpa [p] using this.symm
              simp [i] at hp_eq; omega
            have hgt_t : p.1 < tr[t].2.1 := by
              have := (hsame_side (s + 1) t hs_lt (by omega)
                (fun r hr1 hr2 => hmid r (by omega) hr2)).2
              rw [← hs_step] at this
              exact this (by simp [i]; omega)
            omega
      · simp only [h0, h1, ↓reduceDIte]
        have hpl : p = Fin.last (w.length + 1) := Fin.ext (by simp; omega)
        rw [hpl, T.nextCfg_right] at hs_step
        cases hd : T.deltaRight q₀ with
        | halt => rw [hd] at hs_step; cases hs_step
        | step q' dir =>
          rw [hd] at hs_step; dsimp only at hs_step
          cases dir with
          | right => rw [movePos_right_last] at hs_step; cases hs_step
          | stay =>
            rw [movePos_stay] at hs_step
            simp only [Option.map_some, Option.some.injEq] at hs_step
            have hst_eq : s = t := by
              by_contra hne
              exact hmid (s + 1) (by omega) (by omega) (by rw [← hs_step]; exact hpl.symm)
            subst hst_eq
            exact htrs
          | left =>
            have hpos : 0 < (Fin.last (w.length + 1)).1 := by simp
            rw [movePos_left_of_pos hpos] at hs_step
            simp only [Option.map_some, Fin.val_last, Nat.add_sub_cancel, Option.some.injEq]
              at hs_step
            have hs_lt : s + 1 ≤ t := by
              by_contra hgt
              have : s = t := by omega
              subst this
              have hp_eq : p.1 = w.length := by
                have := congrArg (fun x => x.2.1) hs_step; simpa [p] using this.symm
              rw [hpl] at hp_eq; simp at hp_eq
            have hlt_t : tr[t].2.1 < p.1 := by
              have := (hsame_side (s + 1) t hs_lt (by omega)
                (fun r hr1 hr2 => hmid r (by omega) hr2)).1
              rw [← hs_step] at this
              exact this (by rw [hpl]; simp)
            omega

end TwoWayDFT

end Papers.arxiv_2301_09234

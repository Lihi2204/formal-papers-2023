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

public import Papers.arxiv_2301_09234.LocalVisits
public import Papers.arxiv_2301_09234.Lookahead
import Papers.arxiv_2301_09234.FlatMapIdx
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-!
# Composition of Deterministic Two-Way Finite Transducers (Chytil–Jákl)

This module proves that total finite-state `TwoWayDFT`s are closed under composition, preserving
composed origin functions. Given `T₁ : TwoWayDFT Q₁ Γ Δ` and `T₂ : TwoWayDFT Q₂ Δ Θ`, we construct
a `Lookahead2DFT` with prefix lookahead `T₁.leftDFA` and suffix lookahead `T₁.rightDFA` that
simulates `T₂` on `T₁.eval w` by stepping `T₁` forward and backward along its minimal-fuel trace
using `TwoWayDFT.trace_pred_spec`, then eliminate lookahead via `Lookahead2DFT.exists_twoWayDFT`.

## Main results

* `Papers.arxiv_2301_09234.IsRegularOriginFun.comp`: origin-preserving composition of regular
  functions.
* `Papers.arxiv_2301_09234.IsRegularFun.comp`: closure of regular string-to-string functions
  under composition.
-/

public section

namespace Papers.arxiv_2301_09234

/-! ## Chytil–Jákl composition machine -/

private inductive CompState (Q₁ Q₂ : Type*) (M : ℕ) where
  | atLeft (q₂ : Q₂)
  | atRight (q₂ : Q₂) (q₁ : Q₁)
  | atSym (q₂ : Q₂) (q₁ : Q₁) (idx : Fin (M + 1))
  | fwd (q₂ : Q₂) (q₁ : Q₁)
  | bwd (q₂ : Q₂) (q₁ : Q₁)
  | bwdArrived (q₂ : Q₂) (q₁ : Q₁)
  | bwdFindR (q₂ : Q₂) (target : Q₁)
  | bwdFindL (q₂ : Q₂) (target : Q₁)
  deriving DecidableEq

private def compStateEquiv (Q₁ Q₂ : Type*) (M : ℕ) :
    CompState Q₁ Q₂ M ≃
      ((Q₂ ⊕ Q₂ × Q₁) ⊕ (Q₂ × Q₁ × Fin (M + 1) ⊕ Q₂ × Q₁)) ⊕
      ((Q₂ × Q₁ ⊕ Q₂ × Q₁) ⊕ (Q₂ × Q₁ ⊕ Q₂ × Q₁)) where
  toFun
    | .atLeft q₂ => .inl (.inl (.inl q₂))
    | .atRight q₂ q₁ => .inl (.inl (.inr (q₂, q₁)))
    | .atSym q₂ q₁ idx => .inl (.inr (.inl (q₂, q₁, idx)))
    | .fwd q₂ q₁ => .inl (.inr (.inr (q₂, q₁)))
    | .bwd q₂ q₁ => .inr (.inl (.inl (q₂, q₁)))
    | .bwdArrived q₂ q₁ => .inr (.inl (.inr (q₂, q₁)))
    | .bwdFindR q₂ t => .inr (.inr (.inl (q₂, t)))
    | .bwdFindL q₂ t => .inr (.inr (.inr (q₂, t)))
  invFun
    | .inl (.inl (.inl q₂)) => .atLeft q₂
    | .inl (.inl (.inr (q₂, q₁))) => .atRight q₂ q₁
    | .inl (.inr (.inl (q₂, q₁, idx))) => .atSym q₂ q₁ idx
    | .inl (.inr (.inr (q₂, q₁))) => .fwd q₂ q₁
    | .inr (.inl (.inl (q₂, q₁))) => .bwd q₂ q₁
    | .inr (.inl (.inr (q₂, q₁))) => .bwdArrived q₂ q₁
    | .inr (.inr (.inl (q₂, t))) => .bwdFindR q₂ t
    | .inr (.inr (.inr (q₂, t))) => .bwdFindL q₂ t
  left_inv s := by cases s <;> rfl
  right_inv s := by
    rcases s with (⟨q₂ | ⟨q₂, q₁⟩⟩ | ⟨⟨q₂, q₁, idx⟩ | ⟨q₂, q₁⟩⟩) |
      (⟨⟨q₂, q₁⟩ | ⟨q₂, q₁⟩⟩ | ⟨⟨q₂, t⟩ | ⟨q₂, t⟩⟩) <;> rfl

private theorem stepOut_interior_eq {Q₁ Γ Δ : Type*} (T₁ : TwoWayDFT Q₁ Γ Δ) (w : List Γ)
    (q₁ : Q₁) (i : Fin w.length) :
    T₁.stepOut w (q₁, ⟨i.1 + 1, by omega⟩) =
      match T₁.deltaSym q₁ w[i] with
      | .halt => []
      | .step _ _ out => out.map (·, i) := by
  simp only [TwoWayDFT.stepOut_eq, T₁.stepCfg_sym]
  cases T₁.deltaSym q₁ w[i] with
  | halt => rfl
  | step q' m out =>
    dsimp only
    cases m with
    | left =>
      rw [movePos_left_of_pos (show 0 < (⟨i.1 + 1, by omega⟩ : Fin (w.length + 2)).1 by simp)]; rfl
    | stay => rw [movePos_stay]; rfl
    | right =>
      rw [movePos_right_of_lt (show (⟨i.1 + 1, by omega⟩ : Fin (w.length + 2)).1 + 1 <
        w.length + 2 by have := i.2; dsimp only; omega)]; rfl

private theorem deltaSym_out_length_le {Q Γ Δ : Type*} [Fintype Q] [Fintype Γ]
    (T : TwoWayDFT Q Γ Δ) {q q' : Q} {c : Γ} {m : Move} {out : List Δ}
    (h : T.deltaSym q c = .step q' m out) : out.length ≤ T.maxOutLen := by
  have hle := T.stepOut_length_le [c] (q, ⟨1, by simp⟩)
  have hso := stepOut_interior_eq T [c] q ⟨0, by simp⟩
  simp only [List.length_singleton, Nat.le_refl, and_self, ↓reduceIte] at hle
  simp only [Fin.getElem_fin, List.getElem_cons_zero, h] at hso
  rw [hso, List.length_map] at hle; exact hle

private def visLeft {Q₁ Γ Δ : Type*} [Fintype Q₁] (T₁ : TwoWayDFT Q₁ Γ Δ)
    (retR : TwoWayDFT.RightBehavior Q₁) : List Q₁ :=
  TwoWayDFT.unfoldOpt (T₁.nextVisitLeft retR) (Fintype.card Q₁) (some T₁.start)

private def visRight {Q₁ Γ Δ : Type*} [Fintype Q₁] (T₁ : TwoWayDFT Q₁ Γ Δ)
    (behL : TwoWayDFT.LeftBehavior Q₁) : List Q₁ :=
  TwoWayDFT.unfoldOpt (T₁.nextVisitRight behL.2) (Fintype.card Q₁) behL.1

private def bwdStepEnd {Q₁ Q₂ : Type*} (M : ℕ) (q₂ : Q₂) (q₁ : Q₁) :
    TwoWayDFT.PredDir Q₁ → StepEnd (CompState Q₁ Q₂ M)
  | .stay q₀ => .step (.bwdArrived q₂ q₀) .stay
  | .fromLeft => .step (.bwdFindR q₂ q₁) .left
  | .fromRight => .step (.bwdFindL q₂ q₁) .right

private def bwdStepAction {Q₁ Q₂ Θ : Type*} (M : ℕ) (q₂ : Q₂) (q₁ : Q₁) :
    TwoWayDFT.PredDir Q₁ → StepAction (CompState Q₁ Q₂ M) Θ
  | .stay q₀ => .step (.bwdArrived q₂ q₀) .stay []
  | .fromLeft => .step (.bwdFindR q₂ q₁) .left []
  | .fromRight => .step (.bwdFindL q₂ q₁) .right []

private def compLookahead {Q₁ Q₂ Γ Δ Θ : Type*} [Fintype Q₁] [DecidableEq Q₁] [Fintype Γ]
    (T₁ : TwoWayDFT Q₁ Γ Δ) (T₂ : TwoWayDFT Q₂ Δ Θ) :
    Lookahead2DFT (CompState Q₁ Q₂ T₁.maxOutLen)
      (TwoWayDFT.LeftBehavior Q₁) (TwoWayDFT.RightBehavior Q₁) Γ Θ where
  lookL := T₁.leftDFA
  lookR := T₁.rightDFA
  start := .atLeft T₂.start
  deltaLeft s retR :=
    match s with
    | .atLeft q₂ =>
      match T₂.deltaLeft q₂ with
      | .halt => .halt | .step _ .left => .halt
      | .step q₂' .stay => .step (.atLeft q₂') .stay
      | .step q₂' .right => .step (.fwd q₂' T₁.start) .stay
    | .atRight q₂ q₁ =>
      match T₂.deltaRight q₂ with
      | .halt => .halt | .step _ .right => .halt
      | .step q₂' .stay => .step (.atRight q₂' q₁) .stay
      | .step q₂' .left => .step (.bwd q₂' q₁) .stay
    | .atSym _ _ _ => .halt
    | .fwd q₂ q₁ =>
      match T₁.deltaLeft q₁ with
      | .halt => .step (.atRight q₂ q₁) .stay
      | .step _ .left => .step (.atRight q₂ q₁) .stay
      | .step q₁' m => .step (.fwd q₂ q₁') m
    | .bwd q₂ q₁ =>
      if q₁ = T₁.start then .step (.atLeft q₂) .stay
      else
        let dir : TwoWayDFT.PredDir Q₁ :=
          match TwoWayDFT.prevInList q₁ (visLeft T₁ retR) with
          | none => .fromLeft
          | some q₀ => match T₁.deltaLeft q₀ with | .step _ .stay => .stay q₀ | _ => .fromRight
        bwdStepEnd T₁.maxOutLen q₂ q₁ dir
    | .bwdArrived q₂ q₁ => .step (.bwd q₂ q₁) .stay
    | .bwdFindR q₂ target =>
      match (visLeft T₁ retR).find? (fun q₀ =>
          match T₁.deltaLeft q₀ with | .step q' .right => decide (q' = target) | _ => false) with
      | some q₀ => .step (.bwdArrived q₂ q₀) .stay | none => .halt
    | .bwdFindL _ _ => .halt
  deltaSym s c behL retR :=
    match s with
    | .atLeft _ => .halt
    | .atRight q₂ q₁ =>
      match T₂.deltaRight q₂ with
      | .halt => .halt | .step _ .right => .halt
      | .step q₂' .stay => .step (.atRight q₂' q₁) .stay []
      | .step q₂' .left => .step (.bwd q₂' q₁) .stay []
    | .atSym q₂ q₁ idx =>
      match T₁.deltaSym q₁ c with
      | .halt => .halt
      | .step q₁' m₁ out₁ =>
        if hidx : idx.1 < out₁.length then
          match T₂.deltaSym q₂ out₁[idx.1] with
          | .halt => .halt
          | .step q₂' .stay out₂ => .step (.atSym q₂' q₁ idx) .stay out₂
          | .step q₂' .right out₂ =>
            if hnext : idx.1 + 1 < out₁.length ∧ idx.1 + 1 < T₁.maxOutLen + 1 then
              .step (.atSym q₂' q₁ ⟨idx.1 + 1, hnext.2⟩) .stay out₂
            else .step (.fwd q₂' q₁') m₁ out₂
          | .step q₂' .left out₂ =>
            if hprev : 0 < idx.1 then
              .step (.atSym q₂' q₁ ⟨idx.1 - 1, by omega⟩) .stay out₂
            else .step (.bwd q₂' q₁) .stay out₂
        else .halt
    | .fwd q₂ q₁ =>
      match T₁.deltaSym q₁ c with
      | .halt => .step (.atRight q₂ q₁) .stay []
      | .step q₁' m₁ out₁ =>
        if 0 < out₁.length then .step (.atSym q₂ q₁ ⟨0, Nat.zero_lt_succ _⟩) .stay []
        else .step (.fwd q₂ q₁') m₁ []
    | .bwd q₂ q₁ =>
      let dir : TwoWayDFT.PredDir Q₁ :=
        match TwoWayDFT.prevInList q₁ (T₁.interiorVisits behL c retR) with
        | none => .fromLeft
        | some q₀ =>
          match T₁.deltaSym q₀ c with
          | .step _ .stay _ => .stay q₀ | .step _ .left _ => .fromLeft | _ => .fromRight
      bwdStepAction T₁.maxOutLen q₂ q₁ dir
    | .bwdArrived q₂ q₁ =>
      match T₁.deltaSym q₁ c with
      | .halt => .step (.bwd q₂ q₁) .stay []
      | .step _ _ out₁ =>
        if hpos : 0 < out₁.length ∧ out₁.length - 1 < T₁.maxOutLen + 1 then
          .step (.atSym q₂ q₁ ⟨out₁.length - 1, hpos.2⟩) .stay []
        else .step (.bwd q₂ q₁) .stay []
    | .bwdFindR q₂ target =>
      match (T₁.interiorVisits behL c retR).find? (fun q₀ =>
          match T₁.deltaSym q₀ c with | .step q' .right _ => decide (q' = target) | _ => false) with
      | some q₀ => .step (.bwdArrived q₂ q₀) .stay [] | none => .halt
    | .bwdFindL q₂ target =>
      match (T₁.interiorVisits behL c retR).find? (fun q₀ =>
          match T₁.deltaSym q₀ c with | .step q' .left _ => decide (q' = target) | _ => false) with
      | some q₀ => .step (.bwdArrived q₂ q₀) .stay [] | none => .halt
  deltaRight s behL :=
    match s with
    | .atLeft _ => .halt
    | .atRight q₂ q₁ =>
      match T₂.deltaRight q₂ with
      | .halt => .halt | .step _ .right => .halt
      | .step q₂' .stay => .step (.atRight q₂' q₁) .stay
      | .step q₂' .left => .step (.bwd q₂' q₁) .stay
    | .atSym _ _ _ => .halt
    | .fwd q₂ q₁ =>
      match T₁.deltaRight q₁ with
      | .halt => .step (.atRight q₂ q₁) .stay
      | .step _ .right => .step (.atRight q₂ q₁) .stay
      | .step q₁' m => .step (.fwd q₂ q₁') m
    | .bwd q₂ q₁ =>
      let dir : TwoWayDFT.PredDir Q₁ :=
        match TwoWayDFT.prevInList q₁ (visRight T₁ behL) with
        | none => .fromLeft
        | some q₀ => match T₁.deltaRight q₀ with | .step _ .stay => .stay q₀ | _ => .fromLeft
      bwdStepEnd T₁.maxOutLen q₂ q₁ dir
    | .bwdArrived q₂ q₁ => .step (.bwd q₂ q₁) .stay
    | .bwdFindR _ _ => .halt
    | .bwdFindL q₂ target =>
      match (visRight T₁ behL).find? (fun q₀ =>
          match T₁.deltaRight q₀ with | .step q' .left => decide (q' = target) | _ => false) with
      | some q₀ => .step (.bwdArrived q₂ q₀) .stay | none => .halt

/-! ## Step specifications for `compLookahead` -/

private theorem lookahead_runAux_step {Q QL QR Γ Δ : Type*}
    (M : Lookahead2DFT Q QL QR Γ Δ) (w : List Γ) {c₁ c₂ : Q × Fin (w.length + 2)}
    {k : ℕ} {out res : List (Δ × Fin w.length)}
    (hst : M.stepCfg w c₁ = some (c₂.1, c₂.2, out))
    (hrun : M.runAux w k c₂ = some res) :
    M.runAux w (k + 1) c₁ = some (out ++ res) := by
  rw [Lookahead2DFT.runAux_succ, hst]; dsimp only; rw [hrun]; rfl

private theorem lookahead_runAux_step_nil {Q QL QR Γ Δ : Type*}
    (M : Lookahead2DFT Q QL QR Γ Δ) (w : List Γ) {c₁ c₂ : Q × Fin (w.length + 2)}
    {k : ℕ} {res : List (Δ × Fin w.length)}
    (hst : M.stepCfg w c₁ = some (c₂.1, c₂.2, []))
    (hrun : M.runAux w k c₂ = some res) :
    M.runAux w (k + 1) c₁ = some res := by
  simpa using lookahead_runAux_step M w hst hrun

private theorem stepCfg_fwd {Q₁ Q₂ Γ Δ Θ : Type*} [Fintype Q₁] [DecidableEq Q₁] [Fintype Γ]
    (T₁ : TwoWayDFT Q₁ Γ Δ) (T₂ : TwoWayDFT Q₂ Δ Θ) (w : List Γ) (q₂ : Q₂) (q₁ : Q₁)
    (p : Fin (w.length + 2)) :
    (compLookahead T₁ T₂).stepCfg w (.fwd q₂ q₁, p) =
      if 0 < (T₁.stepOut w (q₁, p)).length then
        some (.atSym q₂ q₁ ⟨0, Nat.zero_lt_succ _⟩, p, [])
      else match T₁.nextCfg w (q₁, p) with
      | none => some (.atRight q₂ q₁, p, [])
      | some (q₁', p') => some (.fwd q₂ q₁', p', []) := by
  by_cases hp0 : p.1 = 0
  · have hpeq : p = 0 := Fin.ext hp0; rw [hpeq]
    have hso : (T₁.stepOut w (q₁, 0)).length = 0 := by
      simp only [TwoWayDFT.stepOut_eq, T₁.stepCfg_left]
      cases T₁.deltaLeft q₁ with
      | halt => rfl | step _ m => dsimp only; cases movePos (0 : Fin (w.length + 2)) m <;> rfl
    simp only [hso, Nat.lt_irrefl, ↓reduceIte, (compLookahead T₁ T₂).stepCfg_left, T₁.nextCfg_left]
    dsimp only [compLookahead]
    cases T₁.deltaLeft q₁ with
    | halt => simp [movePos_stay]
    | step q₁' m =>
      dsimp only; cases m with
      | left => simp [movePos_left_zero, movePos_stay]
      | stay => simp [movePos_stay]
      | right =>
        rw [movePos_right_of_lt (show (0 : Fin (w.length + 2)).1 + 1 < w.length + 2 by simp)]; rfl
  · by_cases hp1 : p.1 ≤ w.length
    · let i : Fin w.length := ⟨p.1 - 1, by omega⟩
      have hpeq : p = ⟨i.1 + 1, by omega⟩ := Fin.ext (by simp [i]; omega)
      rw [hpeq, stepOut_interior_eq, (compLookahead T₁ T₂).stepCfg_sym, T₁.nextCfg_sym]
      dsimp only [compLookahead]
      cases T₁.deltaSym q₁ w[i] with
      | halt => simp [movePos_stay]
      | step q₁' m₁ out₁ =>
        dsimp only
        by_cases hout : 0 < out₁.length
        · simp [hout, movePos_stay]
        · simp only [List.length_map, hout, ↓reduceIte]
          cases hm : movePos (⟨i.1 + 1, by omega⟩ : Fin (w.length + 2)) m₁ with
          | none =>
            exfalso; cases m₁ with
            | left =>
              rw [movePos_left_of_pos (show 0 < (⟨i.1 + 1, by omega⟩ : Fin (w.length + 2)).1 by
                simp)] at hm; cases hm
            | stay => rw [movePos_stay] at hm; cases hm
            | right =>
              rw [movePos_right_of_lt (show (⟨i.1 + 1, by omega⟩ : Fin (w.length + 2)).1 + 1 <
                w.length + 2 by have := i.2; dsimp only; omega)] at hm; cases hm
          | some p' => simp
    · have hpeq : p = Fin.last (w.length + 1) := Fin.ext (by simp only [Fin.val_last]; omega)
      rw [hpeq]
      have hso : (T₁.stepOut w (q₁, Fin.last (w.length + 1))).length = 0 := by
        simp only [TwoWayDFT.stepOut_eq, T₁.stepCfg_right]
        cases T₁.deltaRight q₁ with
        | halt => rfl | step _ m => dsimp only; cases movePos (Fin.last (w.length + 1)) m <;> rfl
      simp only [hso, Nat.lt_irrefl, ↓reduceIte, (compLookahead T₁ T₂).stepCfg_right,
        T₁.nextCfg_right]
      dsimp only [compLookahead]
      cases T₁.deltaRight q₁ with
      | halt => simp [movePos_stay]
      | step q₁' m =>
        dsimp only; cases m with
        | right => simp [movePos_right_last, movePos_stay]
        | stay => simp [movePos_stay]
        | left => rw [movePos_left_of_pos (show 0 < (Fin.last (w.length + 1)).1 by simp)]; rfl

private theorem stepCfg_bwd {Q₁ Q₂ Γ Δ Θ : Type*} [Fintype Q₁] [DecidableEq Q₁] [Fintype Γ]
    (T₁ : TwoWayDFT Q₁ Γ Δ) (T₂ : TwoWayDFT Q₂ Δ Θ) (w : List Γ) (q₂ : Q₂) (q₁ : Q₁)
    (p : Fin (w.length + 2)) (hne : (q₁, p) ≠ (T₁.start, 0)) :
    (compLookahead T₁ T₂).stepCfg w (.bwd q₂ q₁, p) =
      match T₁.localPredDir w p q₁ with
      | .stay q₀ => some (.bwdArrived q₂ q₀, p, [])
      | .fromLeft => (movePos p .left).map fun p' => (.bwdFindR q₂ q₁, p', [])
      | .fromRight => (movePos p .right).map fun p' => (.bwdFindL q₂ q₁, p', []) := by
  by_cases hp0 : p.1 = 0
  · have hpeq : p = 0 := Fin.ext hp0; rw [hpeq]
    have hqne : q₁ ≠ T₁.start := fun h => hne (Prod.ext h hpeq)
    rw [(compLookahead T₁ T₂).stepCfg_left]; dsimp only [compLookahead]
    simp only [hqne, ↓reduceIte]
    have hd : (match TwoWayDFT.prevInList q₁
          (visLeft T₁ (Lookahead2DFT.rightStateAt T₁.rightDFA w 0)) with
        | none => TwoWayDFT.PredDir.fromLeft
        | some q₀ => match T₁.deltaLeft q₀ with | .step _ .stay => .stay q₀ | _ => .fromRight) =
        T₁.localPredDir w 0 q₁ := by
      simp only [TwoWayDFT.localPredDir_eq, TwoWayDFT.localVisitsAt_eq, Fin.val_zero, ↓reduceDIte,
        visLeft]
      cases TwoWayDFT.prevInList q₁ _ with
      | none => rfl
      | some q₀ => cases T₁.deltaLeft q₀ with | halt => rfl | step _ m => cases m <;> rfl
    rw [hd]; cases T₁.localPredDir w 0 q₁ <;> simp [bwdStepEnd, movePos_stay]
  · by_cases hp1 : p.1 ≤ w.length
    · let i : Fin w.length := ⟨p.1 - 1, by omega⟩
      have hpeq : p = ⟨i.1 + 1, by omega⟩ := Fin.ext (by simp [i]; omega)
      rw [hpeq, (compLookahead T₁ T₂).stepCfg_sym]; dsimp only [compLookahead]
      have hd : (match TwoWayDFT.prevInList q₁ (T₁.interiorVisits
            (T₁.leftDFA.stateAt w ⟨i.1 + 1, by omega⟩) w[i]
            (Lookahead2DFT.rightStateAt T₁.rightDFA w ⟨i.1 + 1, by omega⟩)) with
          | none => TwoWayDFT.PredDir.fromLeft
          | some q₀ => match T₁.deltaSym q₀ w[i] with
            | .step _ .stay _ => .stay q₀ | .step _ .left _ => .fromLeft | _ => .fromRight) =
          T₁.localPredDir w ⟨i.1 + 1, by omega⟩ q₁ := by
        simp only [TwoWayDFT.localPredDir_eq, TwoWayDFT.localVisitsAt_eq, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, ↓reduceDIte, show i.1 + 1 ≤ w.length by omega, Nat.add_sub_cancel]
        cases TwoWayDFT.prevInList q₁ _ with
        | none => rfl
        | some q₀ => cases T₁.deltaSym q₀ w[i] with | halt => rfl | step _ m _ => cases m <;> rfl
      rw [hd]; cases T₁.localPredDir w ⟨i.1 + 1, by omega⟩ q₁ <;> simp [bwdStepAction, movePos_stay]
    · have hpeq : p = Fin.last (w.length + 1) := Fin.ext (by simp only [Fin.val_last]; omega)
      rw [hpeq, (compLookahead T₁ T₂).stepCfg_right]; dsimp only [compLookahead]
      have hd : (match TwoWayDFT.prevInList q₁
            (visRight T₁ (T₁.leftDFA.stateAt w (Fin.last (w.length + 1)))) with
          | none => TwoWayDFT.PredDir.fromLeft
          | some q₀ => match T₁.deltaRight q₀ with | .step _ .stay => .stay q₀ | _ => .fromLeft) =
          T₁.localPredDir w (Fin.last (w.length + 1)) q₁ := by
        simp only [TwoWayDFT.localPredDir_eq, TwoWayDFT.localVisitsAt_eq, Fin.val_last,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
          show ¬(w.length + 1 ≤ w.length) by omega, visRight]
        cases TwoWayDFT.prevInList q₁ _ with
        | none => rfl
        | some q₀ => cases T₁.deltaRight q₀ with | halt => rfl | step _ m => cases m <;> rfl
      rw [hd]
      cases T₁.localPredDir w (Fin.last (w.length + 1)) q₁ <;> simp [bwdStepEnd, movePos_stay]

private theorem stepCfg_bwdArrived_sym {Q₁ Q₂ Γ Δ Θ : Type*} [Fintype Q₁] [DecidableEq Q₁]
    [Fintype Γ] (T₁ : TwoWayDFT Q₁ Γ Δ) (T₂ : TwoWayDFT Q₂ Δ Θ) (w : List Γ) (q₂ : Q₂) (q₁ : Q₁)
    (i : Fin w.length) :
    (compLookahead T₁ T₂).stepCfg w (.bwdArrived q₂ q₁, ⟨i.1 + 1, by omega⟩) =
      if hpos : 0 < (T₁.stepOut w (q₁, ⟨i.1 + 1, by omega⟩)).length then
        have hle : (T₁.stepOut w (q₁, ⟨i.1 + 1, by omega⟩)).length ≤ T₁.maxOutLen := by
          have := T₁.stepOut_length_le w (q₁, ⟨i.1 + 1, by omega⟩); split_ifs at this <;> omega
        some (.atSym q₂ q₁ ⟨(T₁.stepOut w (q₁, ⟨i.1 + 1, by omega⟩)).length - 1, by omega⟩,
          ⟨i.1 + 1, by omega⟩, [])
      else some (.bwd q₂ q₁, ⟨i.1 + 1, by omega⟩, []) := by
  have hso := stepOut_interior_eq T₁ w q₁ i
  rw [(compLookahead T₁ T₂).stepCfg_sym]; dsimp only [compLookahead]
  cases hds : T₁.deltaSym q₁ w[i] with
  | halt => rw [hds] at hso; simp [hso, movePos_stay]
  | step q' m out₁ =>
    rw [hds] at hso
    have hle := deltaSym_out_length_le T₁ hds
    have hlen : (T₁.stepOut w (q₁, ⟨i.1 + 1, by omega⟩)).length = out₁.length := by
      rw [hso, List.length_map]
    by_cases hout : 0 < out₁.length
    · have h1 : out₁.length - 1 < T₁.maxOutLen + 1 := by omega
      have h2 : 0 < (T₁.stepOut w (q₁, ⟨i.1 + 1, by omega⟩)).length := by omega
      simp only [hout, h1, and_self, h2, ↓reduceDIte, movePos_stay, Option.map_some, List.map_nil]
      exact congrArg some (Prod.ext (congrArg (CompState.atSym q₂ q₁)
        (Fin.ext (by dsimp only; rw [hlen]))) rfl)
    · have h2 : ¬(0 < (T₁.stepOut w (q₁, ⟨i.1 + 1, by omega⟩)).length) := by omega
      simp only [hout, false_and, h2, ↓reduceDIte, movePos_stay, Option.map_some, List.map_nil]

private theorem stepCfg_bwdArrived {Q₁ Q₂ Γ Δ Θ : Type*} [Fintype Q₁] [DecidableEq Q₁] [Fintype Γ]
    (T₁ : TwoWayDFT Q₁ Γ Δ) (T₂ : TwoWayDFT Q₂ Δ Θ) (w : List Γ) (q₂ : Q₂) (q₁ : Q₁)
    (p : Fin (w.length + 2)) :
    (compLookahead T₁ T₂).stepCfg w (.bwdArrived q₂ q₁, p) =
      if hpos : 0 < (T₁.stepOut w (q₁, p)).length then
        have hle : (T₁.stepOut w (q₁, p)).length ≤ T₁.maxOutLen := by
          have := T₁.stepOut_length_le w (q₁, p); split_ifs at this <;> omega
        some (.atSym q₂ q₁ ⟨(T₁.stepOut w (q₁, p)).length - 1, by omega⟩, p, [])
      else some (.bwd q₂ q₁, p, []) := by
  by_cases hp0 : p.1 = 0
  · have hpeq : p = 0 := Fin.ext hp0; clear hp0; subst hpeq
    have hso : (T₁.stepOut w (q₁, 0)).length = 0 := by
      simp only [TwoWayDFT.stepOut_eq, T₁.stepCfg_left]
      cases T₁.deltaLeft q₁ with
      | halt => rfl | step _ m => dsimp only; cases movePos (0 : Fin (w.length + 2)) m <;> rfl
    rw [(compLookahead T₁ T₂).stepCfg_left]; dsimp only [compLookahead]
    simp [hso, movePos_stay]
  · by_cases hp1 : p.1 ≤ w.length
    · let i : Fin w.length := ⟨p.1 - 1, by omega⟩
      have hpeq : p = ⟨i.1 + 1, by omega⟩ := Fin.ext (by simp [i]; omega)
      have haux : ∀ p' : Fin (w.length + 2), p' = ⟨i.1 + 1, by omega⟩ →
          (compLookahead T₁ T₂).stepCfg w (.bwdArrived q₂ q₁, p') =
            if hpos : 0 < (T₁.stepOut w (q₁, p')).length then
              have hle : (T₁.stepOut w (q₁, p')).length ≤ T₁.maxOutLen := by
                have := T₁.stepOut_length_le w (q₁, p'); split_ifs at this <;> omega
              some (.atSym q₂ q₁ ⟨(T₁.stepOut w (q₁, p')).length - 1, by omega⟩, p', [])
            else some (.bwd q₂ q₁, p', []) := by
        rintro _ rfl; exact stepCfg_bwdArrived_sym T₁ T₂ w q₂ q₁ i
      exact haux p hpeq
    · have hpeq : p = Fin.last (w.length + 1) := Fin.ext (by simp only [Fin.val_last]; omega)
      clear hp0 hp1; subst hpeq
      have hso : (T₁.stepOut w (q₁, Fin.last (w.length + 1))).length = 0 := by
        simp only [TwoWayDFT.stepOut_eq, T₁.stepCfg_right]
        cases T₁.deltaRight q₁ with
        | halt => rfl | step _ m => dsimp only; cases movePos (Fin.last (w.length + 1)) m <;> rfl
      rw [(compLookahead T₁ T₂).stepCfg_right]; dsimp only [compLookahead]
      simp [hso, movePos_stay]

private theorem stepCfg_atRight {Q₁ Q₂ Γ Δ Θ : Type*} [Fintype Q₁] [DecidableEq Q₁] [Fintype Γ]
    (T₁ : TwoWayDFT Q₁ Γ Δ) (T₂ : TwoWayDFT Q₂ Δ Θ) (w : List Γ) (q₂ : Q₂) (q₁ : Q₁)
    (p : Fin (w.length + 2)) :
    (compLookahead T₁ T₂).stepCfg w (.atRight q₂ q₁, p) =
      match T₂.deltaRight q₂ with
      | .halt => none | .step _ .right => none
      | .step q₂' .stay => some (.atRight q₂' q₁, p, [])
      | .step q₂' .left => some (.bwd q₂' q₁, p, []) := by
  by_cases hp0 : p.1 = 0
  · rw [show p = 0 from Fin.ext hp0, (compLookahead T₁ T₂).stepCfg_left]
    dsimp only [compLookahead]
    cases T₂.deltaRight q₂ with | halt => rfl | step _ m => cases m <;> simp [movePos_stay]
  · by_cases hp1 : p.1 ≤ w.length
    · let i : Fin w.length := ⟨p.1 - 1, by omega⟩
      rw [show p = ⟨i.1 + 1, by omega⟩ from Fin.ext (by simp [i]; omega),
        (compLookahead T₁ T₂).stepCfg_sym]
      dsimp only [compLookahead]
      cases T₂.deltaRight q₂ with | halt => rfl | step _ m => cases m <;> simp [movePos_stay]
    · rw [show p = Fin.last (w.length + 1) from Fin.ext (by simp only [Fin.val_last]; omega),
        (compLookahead T₁ T₂).stepCfg_right]
      dsimp only [compLookahead]
      cases T₂.deltaRight q₂ with | halt => rfl | step _ m => cases m <;> simp [movePos_stay]

private theorem traceCfg_head_eq {Q Γ Δ : Type*} (T : TwoWayDFT Q Γ Δ) (w : List Γ)
    {m : ℕ} {c : Q × Fin (w.length + 2)} (hm : (T.runAux w m c).isSome)
    (hpos : 0 < (T.traceCfg w m c).length) :
    (T.traceCfg w m c)[0]'hpos = c := by
  cases m with
  | zero => simp [TwoWayDFT.runAux_zero] at hm
  | succ m' =>
    cases hn : T.nextCfg w c with
    | none => simp [TwoWayDFT.traceCfg_succ, hn]
    | some c' => simp [TwoWayDFT.traceCfg_succ, hn]

private theorem traceCfg_last_nextCfg_none {Q Γ Δ : Type*} (T : TwoWayDFT Q Γ Δ) (w : List Γ) :
    ∀ (m : ℕ) (c : Q × Fin (w.length + 2)),
      (T.runAux w m c).isSome → (∀ j < m, T.runAux w j c = none) →
      ∀ (hm : 0 < (T.traceCfg w m c).length),
        T.nextCfg w (T.traceCfg w m c)[(T.traceCfg w m c).length - 1] = none := by
  intro m
  induction m with
  | zero => intro c hc; simp [TwoWayDFT.runAux_zero] at hc
  | succ m ih =>
    intro c hcm hminm
    cases hn : T.nextCfg w c with
    | none => intro _; simp [TwoWayDFT.traceCfg_succ, hn]
    | some c' =>
      intro _
      simp only [TwoWayDFT.traceCfg_succ, hn]
      simp only [TwoWayDFT.nextCfg_eq, Option.map_eq_some_iff] at hn
      rcases hn with ⟨⟨q', p', out⟩, hst, hp⟩; cases hp
      have hcm' : (T.runAux w m (q', p')).isSome := by
        simp only [TwoWayDFT.runAux_succ, hst, Option.isSome_map] at hcm; exact hcm
      have hminm' : ∀ j < m, T.runAux w j (q', p') = none := by
        intro j hj; have := hminm (j + 1) (by omega)
        simp only [TwoWayDFT.runAux_succ, hst, Option.map_eq_none_iff] at this; exact this
      have hmpos : 0 < (T.traceCfg w m (q', p')).length := by
        cases m with
        | zero => simp [TwoWayDFT.runAux_zero] at hcm'
        | succ _ => simp only [TwoWayDFT.traceCfg_succ]; cases T.nextCfg w (q', p') <;> simp
      have hcons : ∀ (a : Q × Fin (w.length + 2)) (l : List (Q × Fin (w.length + 2)))
          (hl : 0 < l.length),
          (a :: l)[(a :: l).length - 1]'(by simp) = l[l.length - 1]'(by omega) := by
        intro a l hl; cases l with | nil => simp at hl | cons _ _ => simp
      rw [hcons c _ hmpos]; exact ih (q', p') hcm' hminm' hmpos

private theorem deltaSym_of_nextCfg {Q₁ Γ Δ : Type*} (T₁ : TwoWayDFT Q₁ Γ Δ) (w : List Γ)
    (q₁ : Q₁) (i : Fin w.length) (c' : Q₁ × Fin (w.length + 2))
    (hstep : T₁.nextCfg w (q₁, ⟨i.1 + 1, by omega⟩) = some c') :
    (i.1 + 2 = c'.2.1 → ∃ out, T₁.deltaSym q₁ w[i] = .step c'.1 .right out) ∧
    (i.1 = c'.2.1 → ∃ out, T₁.deltaSym q₁ w[i] = .step c'.1 .left out) := by
  rw [T₁.nextCfg_sym] at hstep
  cases hds : T₁.deltaSym q₁ w[i] with
  | halt => rw [hds] at hstep; cases hstep
  | step q' m out =>
    rw [hds] at hstep; dsimp only at hstep
    cases m with
    | left =>
      rw [movePos_left_of_pos (show 0 < (⟨i.1 + 1, by omega⟩ : Fin (w.length + 2)).1 by simp)]
        at hstep
      simp only [Option.map_some, Option.some.injEq] at hstep
      have hq : q' = c'.1 := congrArg Prod.fst hstep
      have hp := congrArg (fun x => x.2.1) hstep
      simp only [Nat.add_sub_cancel] at hp
      exact ⟨fun h => by omega, fun _ => ⟨out, by rw [hq]⟩⟩
    | stay =>
      rw [movePos_stay] at hstep; simp only [Option.map_some, Option.some.injEq] at hstep
      have hp := congrArg (fun x => x.2.1) hstep; dsimp only at hp
      exact ⟨fun h => by omega, fun h => by omega⟩
    | right =>
      rw [movePos_right_of_lt (show (⟨i.1 + 1, by omega⟩ : Fin (w.length + 2)).1 + 1 <
        w.length + 2 by have := i.2; dsimp only; omega)] at hstep
      simp only [Option.map_some, Option.some.injEq] at hstep
      have hq : q' = c'.1 := congrArg Prod.fst hstep
      have hp := congrArg (fun x => x.2.1) hstep
      dsimp only at hp
      exact ⟨fun _ => ⟨out, by rw [hq]⟩, fun h => by omega⟩

private theorem compLookahead_findR {Q₁ Q₂ Γ Δ Θ : Type*} [Fintype Q₁] [DecidableEq Q₁]
    [Fintype Γ] (T₁ : TwoWayDFT Q₁ Γ Δ) (T₂ : TwoWayDFT Q₂ Δ Θ) (w : List Γ) {k₁ : ℕ}
    (hk₁ : (T₁.runAux w k₁ (T₁.start, 0)).isSome)
    (hmin₁ : ∀ j < k₁, T₁.runAux w j (T₁.start, 0) = none)
    {tr : List (Q₁ × Fin (w.length + 2))} (htr_def : T₁.traceCfg w k₁ (T₁.start, 0) = tr)
    {t : ℕ} (ht : t + 1 < tr.length) (q₂ : Q₂) (hadj : tr[t].2.1 + 1 = tr[t + 1].2.1) :
    (compLookahead T₁ T₂).stepCfg w (.bwdFindR q₂ tr[t + 1].1, tr[t].2) =
      some (.bwdArrived q₂ tr[t].1, tr[t].2, []) := by
  subst htr_def
  obtain ⟨htr_step, htr_uniq, -⟩ := T₁.trace_pred_spec w hk₁ hmin₁
  have hstep := htr_step t ht
  have huniq := htr_uniq t ht
  have hmem_vis : (T₁.traceCfg w k₁ (T₁.start, 0))[t].1 ∈
      T₁.localVisitsAt w (T₁.traceCfg w k₁ (T₁.start, 0))[t].2 :=
    (T₁.mem_localVisitsAt_iff_mem_trace w hk₁ hmin₁ _ _).2 (List.getElem_mem (by omega))
  by_cases hp0 : (T₁.traceCfg w k₁ (T₁.start, 0))[t].2.1 = 0
  · have hpeq : (T₁.traceCfg w k₁ (T₁.start, 0))[t].2 = 0 := Fin.ext hp0
    have hstep0 : T₁.nextCfg w ((T₁.traceCfg w k₁ (T₁.start, 0))[t].1, 0) =
        some (T₁.traceCfg w k₁ (T₁.start, 0))[t + 1] := by
      rw [show ((T₁.traceCfg w k₁ (T₁.start, 0))[t].1, (0 : Fin (w.length + 2))) =
        (T₁.traceCfg w k₁ (T₁.start, 0))[t] from Prod.ext rfl hpeq.symm]; exact hstep
    rw [T₁.nextCfg_left] at hstep0
    have hdl_t : T₁.deltaLeft (T₁.traceCfg w k₁ (T₁.start, 0))[t].1 =
        .step (T₁.traceCfg w k₁ (T₁.start, 0))[t + 1].1 .right := by
      cases hdl : T₁.deltaLeft (T₁.traceCfg w k₁ (T₁.start, 0))[t].1 with
      | halt => rw [hdl] at hstep0; cases hstep0
      | step q' m =>
        rw [hdl] at hstep0; dsimp only at hstep0
        cases m with
        | left => rw [movePos_left_zero] at hstep0; cases hstep0
        | stay =>
          rw [movePos_stay] at hstep0; simp only [Option.map_some, Option.some.injEq] at hstep0
          have := congrArg (fun x => x.2.1) hstep0; simp at this; omega
        | right =>
          rw [movePos_right_of_lt (show (0 : Fin (w.length + 2)).1 + 1 < w.length + 2 by simp)]
            at hstep0
          simp only [Option.map_some, Option.some.injEq] at hstep0
          have hq' := congrArg Prod.fst hstep0; dsimp only at hq'; rw [hq']
    have hfind_eq : (visLeft T₁ (Lookahead2DFT.rightStateAt T₁.rightDFA w 0)).find?
        (fun q₀ => match T₁.deltaLeft q₀ with
          | .step q' .right => decide (q' = (T₁.traceCfg w k₁ (T₁.start, 0))[t + 1].1)
          | _ => false) = some (T₁.traceCfg w k₁ (T₁.start, 0))[t].1 := by
      rw [show visLeft T₁ (Lookahead2DFT.rightStateAt T₁.rightDFA w 0) = T₁.localVisitsAt w 0 by
        simp [TwoWayDFT.localVisitsAt_eq, visLeft]]
      have hmem0 : (T₁.traceCfg w k₁ (T₁.start, 0))[t].1 ∈ T₁.localVisitsAt w 0 :=
        (congrArg (fun p => (T₁.traceCfg w k₁ (T₁.start, 0))[t].1 ∈ T₁.localVisitsAt w p) hpeq).mp
          hmem_vis
      refine list_find?_eq_some_of_unique hmem0
        (by rw [hdl_t]; simp) (fun b hb hpb => ?_)
      have hb_tr := (T₁.mem_localVisitsAt_iff_mem_trace w hk₁ hmin₁ b 0).1 hb
      cases hdlb : T₁.deltaLeft b with
      | halt => rw [hdlb] at hpb; cases hpb
      | step q' m =>
        rw [hdlb] at hpb; cases m with
        | left => cases hpb | stay => cases hpb
        | right =>
          have hq' : q' = (T₁.traceCfg w k₁ (T₁.start, 0))[t + 1].1 := of_decide_eq_true hpb
          subst hq'
          have hnc : T₁.nextCfg w (b, 0) = some (T₁.traceCfg w k₁ (T₁.start, 0))[t + 1] := by
            rw [T₁.nextCfg_left, hdlb]; dsimp only
            rw [movePos_right_of_lt (show (0 : Fin (w.length + 2)).1 + 1 < w.length + 2 by simp)]
            exact congrArg some (Prod.ext rfl (Fin.ext (by simp; omega)))
          exact congrArg Prod.fst (huniq (b, 0) hb_tr hnc)
    rw [show (CompState.bwdFindR q₂ (T₁.traceCfg w k₁ (T₁.start, 0))[t + 1].1,
      (T₁.traceCfg w k₁ (T₁.start, 0))[t].2) =
      (CompState.bwdFindR q₂ (T₁.traceCfg w k₁ (T₁.start, 0))[t + 1].1, 0) from
      Prod.ext rfl hpeq, (compLookahead T₁ T₂).stepCfg_left]; dsimp only [compLookahead]
    simp only [hfind_eq, movePos_stay, Option.map_some]
    exact congrArg some (Prod.ext rfl (Prod.ext hpeq.symm rfl))
  · have hp1 : (T₁.traceCfg w k₁ (T₁.start, 0))[t].2.1 ≤ w.length := by omega
    let i : Fin w.length := ⟨(T₁.traceCfg w k₁ (T₁.start, 0))[t].2.1 - 1, by omega⟩
    have hpeq : (T₁.traceCfg w k₁ (T₁.start, 0))[t].2 = ⟨i.1 + 1, by omega⟩ :=
      Fin.ext (by simp [i]; omega)
    have hstepi : T₁.nextCfg w ((T₁.traceCfg w k₁ (T₁.start, 0))[t].1, ⟨i.1 + 1, by omega⟩) =
        some (T₁.traceCfg w k₁ (T₁.start, 0))[t + 1] := by
      rw [show ((T₁.traceCfg w k₁ (T₁.start, 0))[t].1,
        (⟨i.1 + 1, by omega⟩ : Fin (w.length + 2))) = (T₁.traceCfg w k₁ (T₁.start, 0))[t] from
        Prod.ext rfl hpeq.symm]; exact hstep
    obtain ⟨out_t, hds_t⟩ := (deltaSym_of_nextCfg T₁ w _ i _ hstepi).1 (by simp [i]; omega)
    have hfind_eq : (T₁.interiorVisits (T₁.leftDFA.stateAt w ⟨i.1 + 1, by omega⟩) w[i]
        (Lookahead2DFT.rightStateAt T₁.rightDFA w ⟨i.1 + 1, by omega⟩)).find?
        (fun q₀ => match T₁.deltaSym q₀ w[i] with
          | .step q' .right _ => decide (q' = (T₁.traceCfg w k₁ (T₁.start, 0))[t + 1].1)
          | _ => false) = some (T₁.traceCfg w k₁ (T₁.start, 0))[t].1 := by
      rw [show T₁.interiorVisits (T₁.leftDFA.stateAt w ⟨i.1 + 1, by omega⟩) w[i]
        (Lookahead2DFT.rightStateAt T₁.rightDFA w ⟨i.1 + 1, by omega⟩) =
        T₁.localVisitsAt w ⟨i.1 + 1, by omega⟩ by
        simp [TwoWayDFT.localVisitsAt_eq, show i.1 + 1 ≤ w.length by omega]]
      refine list_find?_eq_some_of_unique (hpeq ▸ hmem_vis)
        (by rw [hds_t]; simp) (fun b hb hpb => ?_)
      have hb_tr := (T₁.mem_localVisitsAt_iff_mem_trace w hk₁ hmin₁ b ⟨i.1 + 1, by omega⟩).1 hb
      cases hdsb : T₁.deltaSym b w[i] with
      | halt => rw [hdsb] at hpb; cases hpb
      | step q' m out =>
        rw [hdsb] at hpb; cases m with
        | left => cases hpb | stay => cases hpb
        | right =>
          have hq' : q' = (T₁.traceCfg w k₁ (T₁.start, 0))[t + 1].1 := of_decide_eq_true hpb
          subst hq'
          have hnc : T₁.nextCfg w (b, ⟨i.1 + 1, by omega⟩) =
              some (T₁.traceCfg w k₁ (T₁.start, 0))[t + 1] := by
            rw [T₁.nextCfg_sym, hdsb]; dsimp only
            rw [movePos_right_of_lt (show (⟨i.1 + 1, by omega⟩ : Fin (w.length + 2)).1 + 1 <
              w.length + 2 by have := i.2; dsimp only; omega)]
            exact congrArg some (Prod.ext rfl (Fin.ext (by simp [i]; omega)))
          exact congrArg Prod.fst (huniq (b, ⟨i.1 + 1, by omega⟩) hb_tr hnc)
    rw [show (CompState.bwdFindR q₂ (T₁.traceCfg w k₁ (T₁.start, 0))[t + 1].1,
      (T₁.traceCfg w k₁ (T₁.start, 0))[t].2) =
      (CompState.bwdFindR q₂ (T₁.traceCfg w k₁ (T₁.start, 0))[t + 1].1,
        (⟨i.1 + 1, by omega⟩ : Fin (w.length + 2))) from Prod.ext rfl hpeq,
      (compLookahead T₁ T₂).stepCfg_sym]; dsimp only [compLookahead]
    simp only [hfind_eq, movePos_stay, Option.map_some, List.map_nil]
    exact congrArg some (Prod.ext rfl (Prod.ext hpeq.symm rfl))

private theorem compLookahead_findL {Q₁ Q₂ Γ Δ Θ : Type*} [Fintype Q₁] [DecidableEq Q₁]
    [Fintype Γ] (T₁ : TwoWayDFT Q₁ Γ Δ) (T₂ : TwoWayDFT Q₂ Δ Θ) (w : List Γ) {k₁ : ℕ}
    (hk₁ : (T₁.runAux w k₁ (T₁.start, 0)).isSome)
    (hmin₁ : ∀ j < k₁, T₁.runAux w j (T₁.start, 0) = none)
    {tr : List (Q₁ × Fin (w.length + 2))} (htr_def : T₁.traceCfg w k₁ (T₁.start, 0) = tr)
    {t : ℕ} (ht : t + 1 < tr.length) (q₂ : Q₂) (hadj : tr[t].2.1 = tr[t + 1].2.1 + 1) :
    (compLookahead T₁ T₂).stepCfg w (.bwdFindL q₂ tr[t + 1].1, tr[t].2) =
      some (.bwdArrived q₂ tr[t].1, tr[t].2, []) := by
  subst htr_def
  obtain ⟨htr_step, htr_uniq, -⟩ := T₁.trace_pred_spec w hk₁ hmin₁
  have hstep := htr_step t ht
  have huniq := htr_uniq t ht
  have hmem_vis : (T₁.traceCfg w k₁ (T₁.start, 0))[t].1 ∈
      T₁.localVisitsAt w (T₁.traceCfg w k₁ (T₁.start, 0))[t].2 :=
    (T₁.mem_localVisitsAt_iff_mem_trace w hk₁ hmin₁ _ _).2 (List.getElem_mem (by omega))
  by_cases hp1 : (T₁.traceCfg w k₁ (T₁.start, 0))[t].2.1 ≤ w.length
  · let i : Fin w.length := ⟨(T₁.traceCfg w k₁ (T₁.start, 0))[t].2.1 - 1, by omega⟩
    have hpeq : (T₁.traceCfg w k₁ (T₁.start, 0))[t].2 = ⟨i.1 + 1, by omega⟩ :=
      Fin.ext (by simp [i]; omega)
    have hstepi : T₁.nextCfg w ((T₁.traceCfg w k₁ (T₁.start, 0))[t].1, ⟨i.1 + 1, by omega⟩) =
        some (T₁.traceCfg w k₁ (T₁.start, 0))[t + 1] := by
      rw [show ((T₁.traceCfg w k₁ (T₁.start, 0))[t].1,
        (⟨i.1 + 1, by omega⟩ : Fin (w.length + 2))) = (T₁.traceCfg w k₁ (T₁.start, 0))[t] from
        Prod.ext rfl hpeq.symm]; exact hstep
    obtain ⟨out_t, hds_t⟩ := (deltaSym_of_nextCfg T₁ w _ i _ hstepi).2 (by simp [i]; omega)
    have hfind_eq : (T₁.interiorVisits (T₁.leftDFA.stateAt w ⟨i.1 + 1, by omega⟩) w[i]
        (Lookahead2DFT.rightStateAt T₁.rightDFA w ⟨i.1 + 1, by omega⟩)).find?
        (fun q₀ => match T₁.deltaSym q₀ w[i] with
          | .step q' .left _ => decide (q' = (T₁.traceCfg w k₁ (T₁.start, 0))[t + 1].1)
          | _ => false) = some (T₁.traceCfg w k₁ (T₁.start, 0))[t].1 := by
      rw [show T₁.interiorVisits (T₁.leftDFA.stateAt w ⟨i.1 + 1, by omega⟩) w[i]
        (Lookahead2DFT.rightStateAt T₁.rightDFA w ⟨i.1 + 1, by omega⟩) =
        T₁.localVisitsAt w ⟨i.1 + 1, by omega⟩ by
        simp [TwoWayDFT.localVisitsAt_eq, show i.1 + 1 ≤ w.length by omega]]
      refine list_find?_eq_some_of_unique (hpeq ▸ hmem_vis)
        (by rw [hds_t]; simp) (fun b hb hpb => ?_)
      have hb_tr := (T₁.mem_localVisitsAt_iff_mem_trace w hk₁ hmin₁ b ⟨i.1 + 1, by omega⟩).1 hb
      cases hdsb : T₁.deltaSym b w[i] with
      | halt => rw [hdsb] at hpb; cases hpb
      | step q' m out =>
        rw [hdsb] at hpb; cases m with
        | left =>
          have hq' : q' = (T₁.traceCfg w k₁ (T₁.start, 0))[t + 1].1 := of_decide_eq_true hpb
          subst hq'
          have hnc : T₁.nextCfg w (b, ⟨i.1 + 1, by omega⟩) =
              some (T₁.traceCfg w k₁ (T₁.start, 0))[t + 1] := by
            rw [T₁.nextCfg_sym, hdsb]; dsimp only
            rw [movePos_left_of_pos (show 0 < (⟨i.1 + 1, by omega⟩ : Fin (w.length + 2)).1 by simp)]
            exact congrArg some (Prod.ext rfl (Fin.ext (by simp [i]; omega)))
          exact congrArg Prod.fst (huniq (b, ⟨i.1 + 1, by omega⟩) hb_tr hnc)
        | stay => cases hpb | right => cases hpb
    rw [show (CompState.bwdFindL q₂ (T₁.traceCfg w k₁ (T₁.start, 0))[t + 1].1,
      (T₁.traceCfg w k₁ (T₁.start, 0))[t].2) =
      (CompState.bwdFindL q₂ (T₁.traceCfg w k₁ (T₁.start, 0))[t + 1].1,
        (⟨i.1 + 1, by omega⟩ : Fin (w.length + 2))) from Prod.ext rfl hpeq,
      (compLookahead T₁ T₂).stepCfg_sym]; dsimp only [compLookahead]
    simp only [hfind_eq, movePos_stay, Option.map_some, List.map_nil]
    exact congrArg some (Prod.ext rfl (Prod.ext hpeq.symm rfl))
  · have hpeq : (T₁.traceCfg w k₁ (T₁.start, 0))[t].2 = Fin.last (w.length + 1) :=
      Fin.ext (by simp only [Fin.val_last]; omega)
    have hstepR : T₁.nextCfg w ((T₁.traceCfg w k₁ (T₁.start, 0))[t].1, Fin.last (w.length + 1)) =
        some (T₁.traceCfg w k₁ (T₁.start, 0))[t + 1] := by
      rw [show ((T₁.traceCfg w k₁ (T₁.start, 0))[t].1, Fin.last (w.length + 1)) =
        (T₁.traceCfg w k₁ (T₁.start, 0))[t] from Prod.ext rfl hpeq.symm]; exact hstep
    rw [T₁.nextCfg_right] at hstepR
    have hdr_t : T₁.deltaRight (T₁.traceCfg w k₁ (T₁.start, 0))[t].1 =
        .step (T₁.traceCfg w k₁ (T₁.start, 0))[t + 1].1 .left := by
      cases hdr : T₁.deltaRight (T₁.traceCfg w k₁ (T₁.start, 0))[t].1 with
      | halt => rw [hdr] at hstepR; cases hstepR
      | step q' m =>
        rw [hdr] at hstepR; dsimp only at hstepR
        cases m with
        | left =>
          rw [movePos_left_of_pos (show 0 < (Fin.last (w.length + 1)).1 by simp)] at hstepR
          simp only [Option.map_some, Option.some.injEq] at hstepR
          have hq' := congrArg Prod.fst hstepR; dsimp only at hq'; rw [hq']
        | stay =>
          rw [movePos_stay] at hstepR; simp only [Option.map_some, Option.some.injEq] at hstepR
          have := congrArg (fun x => x.2.1) hstepR; simp at this; omega
        | right => rw [movePos_right_last] at hstepR; cases hstepR
    have hfind_eq : (visRight T₁ (T₁.leftDFA.stateAt w (Fin.last (w.length + 1)))).find?
        (fun q₀ => match T₁.deltaRight q₀ with
          | .step q' .left => decide (q' = (T₁.traceCfg w k₁ (T₁.start, 0))[t + 1].1)
          | _ => false) = some (T₁.traceCfg w k₁ (T₁.start, 0))[t].1 := by
      rw [show visRight T₁ (T₁.leftDFA.stateAt w (Fin.last (w.length + 1))) =
        T₁.localVisitsAt w (Fin.last (w.length + 1)) by simp [TwoWayDFT.localVisitsAt_eq, visRight]]
      refine list_find?_eq_some_of_unique (hpeq ▸ hmem_vis)
        (by rw [hdr_t]; simp) (fun b hb hpb => ?_)
      have hb_tr :=
        (T₁.mem_localVisitsAt_iff_mem_trace w hk₁ hmin₁ b (Fin.last (w.length + 1))).1 hb
      cases hdrb : T₁.deltaRight b with
      | halt => rw [hdrb] at hpb; cases hpb
      | step q' m =>
        rw [hdrb] at hpb; cases m with
        | left =>
          have hq' : q' = (T₁.traceCfg w k₁ (T₁.start, 0))[t + 1].1 := of_decide_eq_true hpb
          subst hq'
          have hnc : T₁.nextCfg w (b, Fin.last (w.length + 1)) =
              some (T₁.traceCfg w k₁ (T₁.start, 0))[t + 1] := by
            rw [T₁.nextCfg_right, hdrb]; dsimp only
            rw [movePos_left_of_pos (show 0 < (Fin.last (w.length + 1)).1 by simp)]
            exact congrArg some (Prod.ext rfl (Fin.ext (by simp; omega)))
          exact congrArg Prod.fst (huniq (b, Fin.last (w.length + 1)) hb_tr hnc)
        | stay => cases hpb | right => cases hpb
    rw [show (CompState.bwdFindL q₂ (T₁.traceCfg w k₁ (T₁.start, 0))[t + 1].1,
      (T₁.traceCfg w k₁ (T₁.start, 0))[t].2) =
      (CompState.bwdFindL q₂ (T₁.traceCfg w k₁ (T₁.start, 0))[t + 1].1, Fin.last (w.length + 1))
      from Prod.ext rfl hpeq, (compLookahead T₁ T₂).stepCfg_right]; dsimp only [compLookahead]
    simp only [hfind_eq, movePos_stay, Option.map_some]
    exact congrArg some (Prod.ext rfl (Prod.ext hpeq.symm rfl))

private theorem compLookahead_fwd {Q₁ Q₂ Γ Δ Θ : Type*} [Fintype Q₁] [DecidableEq Q₁] [Fintype Γ]
    (T₁ : TwoWayDFT Q₁ Γ Δ) (T₂ : TwoWayDFT Q₂ Δ Θ) (w : List Γ) {k₁ : ℕ}
    (hk₁ : (T₁.runAux w k₁ (T₁.start, 0)).isSome)
    (hmin₁ : ∀ j < k₁, T₁.runAux w j (T₁.start, 0) = none)
    {tr : List (Q₁ × Fin (w.length + 2))} (htr_def : T₁.traceCfg w k₁ (T₁.start, 0) = tr) :
    ∀ (d t : ℕ) (ht : t < tr.length), tr.length - t = d →
      ∀ (q₂ : Q₂) {k_end : ℕ} {res : List (Θ × Fin w.length)},
      (∀ (t' : ℕ) (ht' : t' < tr.length), t ≤ t' →
        0 < (T₁.stepOut w tr[t']).length →
        (∀ s, t ≤ s → (hs2 : s < t') → (T₁.stepOut w (tr[s]'(by omega))).length = 0) →
        ∃ k', (compLookahead T₁ T₂).runAux w k'
          (.atSym q₂ tr[t'].1 ⟨0, Nat.zero_lt_succ _⟩, tr[t'].2) = some res) →
      ((∀ s, t ≤ s → (hs : s < tr.length) → (T₁.stepOut w tr[s]).length = 0) →
        (compLookahead T₁ T₂).runAux w k_end
          (.atRight q₂ tr[tr.length - 1].1, tr[tr.length - 1].2) = some res) →
      ∃ k', (compLookahead T₁ T₂).runAux w k' (.fwd q₂ tr[t].1, tr[t].2) = some res := by
  subst htr_def
  have htr_pos : 0 < (T₁.traceCfg w k₁ (T₁.start, 0)).length := by
    have hlen := (T₁.traceCfg_nodup_of_minimal w hk₁ hmin₁).2
    cases k₁ with | zero => simp [TwoWayDFT.runAux_zero] at hk₁ | succ _ => omega
  have htr_step := (T₁.trace_pred_spec w hk₁ hmin₁).1
  have htr_last_halt := traceCfg_last_nextCfg_none T₁ w k₁ (T₁.start, 0) hk₁ hmin₁ htr_pos
  intro d
  induction d with
  | zero => intro t ht hd; omega
  | succ d ihd =>
    intro t ht hd q₂ k_end res hfound hnone
    by_cases hpos_t : 0 < (T₁.stepOut w (T₁.traceCfg w k₁ (T₁.start, 0))[t]).length
    · obtain ⟨k', hk'⟩ := hfound t ht (le_refl t) hpos_t (fun s h1 h2 => by omega)
      refine ⟨k' + 1, lookahead_runAux_step_nil _ w ?_ hk'⟩
      rw [stepCfg_fwd]; simp only [hpos_t, ↓reduceIte]
    · have hzero_t : (T₁.stepOut w (T₁.traceCfg w k₁ (T₁.start, 0))[t]).length = 0 := by omega
      by_cases hlast : t + 1 < (T₁.traceCfg w k₁ (T₁.start, 0)).length
      · obtain ⟨k', hk'⟩ := ihd (t + 1) hlast (by omega) q₂
          (fun t' ht' hle hpos hem => hfound t' ht' (by omega) hpos (fun s hs1 hs2 => by
            by_cases hst : s = t
            · subst hst; exact hzero_t
            · exact hem s (by omega) hs2))
          (fun hem => hnone (fun s hs1 hs2 => by
            by_cases hst : s = t
            · subst hst; exact hzero_t
            · exact hem s (by omega) hs2))
        refine ⟨k' + 1, lookahead_runAux_step_nil _ w ?_ hk'⟩
        rw [stepCfg_fwd]; simp only [hpos_t, ↓reduceIte]; rw [htr_step t hlast]
      · have ht_last : t = (T₁.traceCfg w k₁ (T₁.start, 0)).length - 1 := by omega
        subst ht_last
        have hrun_end := hnone (fun s hs1 hs2 => by
          have hst : s = (T₁.traceCfg w k₁ (T₁.start, 0)).length - 1 := by omega
          subst hst; exact hzero_t)
        refine ⟨k_end + 1, lookahead_runAux_step_nil _ w ?_ hrun_end⟩
        rw [stepCfg_fwd]; simp only [hpos_t, ↓reduceIte]; rw [htr_last_halt]

private theorem compLookahead_bwd {Q₁ Q₂ Γ Δ Θ : Type*} [Fintype Q₁] [DecidableEq Q₁] [Fintype Γ]
    (T₁ : TwoWayDFT Q₁ Γ Δ) (T₂ : TwoWayDFT Q₂ Δ Θ) (w : List Γ) {k₁ : ℕ}
    (hk₁ : (T₁.runAux w k₁ (T₁.start, 0)).isSome)
    (hmin₁ : ∀ j < k₁, T₁.runAux w j (T₁.start, 0) = none)
    {tr : List (Q₁ × Fin (w.length + 2))} (htr_def : T₁.traceCfg w k₁ (T₁.start, 0) = tr) :
    ∀ (t : ℕ) (ht : t < tr.length) (q₂ : Q₂) {k_left : ℕ} {res : List (Θ × Fin w.length)},
      (∀ (t' : ℕ) (ht' : t' < t) (hpos : 0 < (T₁.stepOut w (tr[t']'(by omega))).length),
        (∀ s, t' < s → (hs2 : s < t) → (T₁.stepOut w (tr[s]'(by omega))).length = 0) →
        have hle : (T₁.stepOut w (tr[t']'(by omega))).length ≤ T₁.maxOutLen := by
          have := T₁.stepOut_length_le w (tr[t']'(by omega)); split_ifs at this <;> omega
        ∃ k', (compLookahead T₁ T₂).runAux w k' (.atSym q₂ (tr[t']'(by omega)).1
          ⟨(T₁.stepOut w (tr[t']'(by omega))).length - 1, by omega⟩,
          (tr[t']'(by omega)).2) = some res) →
      ((∀ s (hs : s < t), (T₁.stepOut w (tr[s]'(by omega))).length = 0) →
        (compLookahead T₁ T₂).runAux w k_left (.atLeft q₂, 0) = some res) →
      ∃ k', (compLookahead T₁ T₂).runAux w k' (.bwd q₂ tr[t].1, tr[t].2) = some res := by
  subst htr_def
  have htr_nd := (T₁.traceCfg_nodup_of_minimal w hk₁ hmin₁).1
  have htr_pos : 0 < (T₁.traceCfg w k₁ (T₁.start, 0)).length := by
    have hlen := (T₁.traceCfg_nodup_of_minimal w hk₁ hmin₁).2
    cases k₁ with | zero => simp [TwoWayDFT.runAux_zero] at hk₁ | succ _ => omega
  have htr0 := traceCfg_head_eq T₁ w hk₁ htr_pos
  have htr_pred := (T₁.trace_pred_spec w hk₁ hmin₁).2.2
  have hbwd_one : ∀ (s : ℕ) (hs : s + 1 < (T₁.traceCfg w k₁ (T₁.start, 0)).length) (q₂ : Q₂)
      {k : ℕ} {res : List (Θ × Fin w.length)},
      (compLookahead T₁ T₂).runAux w k
        (.bwdArrived q₂ (T₁.traceCfg w k₁ (T₁.start, 0))[s].1,
          (T₁.traceCfg w k₁ (T₁.start, 0))[s].2) = some res →
      ∃ k', (compLookahead T₁ T₂).runAux w k'
        (.bwd q₂ (T₁.traceCfg w k₁ (T₁.start, 0))[s + 1].1,
          (T₁.traceCfg w k₁ (T₁.start, 0))[s + 1].2) = some res := by
    intro s hs q₂ k res hrun
    have hne0 : ((T₁.traceCfg w k₁ (T₁.start, 0))[s + 1].1,
        (T₁.traceCfg w k₁ (T₁.start, 0))[s + 1].2) ≠ (T₁.start, 0) := by
      intro heq
      have h1 : (T₁.traceCfg w k₁ (T₁.start, 0))[s + 1] =
          (T₁.traceCfg w k₁ (T₁.start, 0))[0] := by rw [htr0]; exact heq
      have := (List.Nodup.getElem_inj_iff htr_nd).1 h1; omega
    have hst := stepCfg_bwd T₁ T₂ w q₂ (T₁.traceCfg w k₁ (T₁.start, 0))[s + 1].1
      (T₁.traceCfg w k₁ (T₁.start, 0))[s + 1].2 hne0
    have hpred := htr_pred s hs
    cases hdir : T₁.localPredDir w (T₁.traceCfg w k₁ (T₁.start, 0))[s + 1].2
        (T₁.traceCfg w k₁ (T₁.start, 0))[s + 1].1 with
    | stay qPrev =>
      rw [hdir] at hst hpred
      refine ⟨k + 1, lookahead_runAux_step_nil _ w ?_ hrun⟩
      rw [hst]; have hq := congrArg Prod.fst hpred; have hp := congrArg Prod.snd hpred
      exact congrArg some (Prod.ext (by rw [hq]) (Prod.ext (by rw [hp]) rfl))
    | fromLeft =>
      rw [hdir] at hst hpred
      refine ⟨k + 2, lookahead_runAux_step_nil _ w ?_
        (lookahead_runAux_step_nil _ w (compLookahead_findR T₁ T₂ w hk₁ hmin₁ rfl hs q₂ hpred)
          hrun)⟩
      rw [hst, movePos_left_of_pos (show 0 < (T₁.traceCfg w k₁ (T₁.start, 0))[s + 1].2.1 by omega)]
      simp only [Option.map_some]
      exact congrArg some (Prod.ext rfl (Prod.ext (Fin.ext (by simp; omega)) rfl))
    | fromRight =>
      rw [hdir] at hst hpred
      refine ⟨k + 2, lookahead_runAux_step_nil _ w ?_
        (lookahead_runAux_step_nil _ w (compLookahead_findL T₁ T₂ w hk₁ hmin₁ rfl hs q₂ hpred)
          hrun)⟩
      have hbound := ((T₁.traceCfg w k₁ (T₁.start, 0))[s].2).2
      rw [hst, movePos_right_of_lt (show (T₁.traceCfg w k₁ (T₁.start, 0))[s + 1].2.1 + 1 <
        w.length + 2 by omega)]
      simp only [Option.map_some]
      exact congrArg some (Prod.ext rfl (Prod.ext (Fin.ext (by simp; omega)) rfl))
  intro t
  induction t with
  | zero =>
    intro _ q₂ k_left res _ hleft
    refine ⟨k_left + 1, lookahead_runAux_step_nil _ w ?_ (hleft (fun s hs => by omega))⟩
    rw [show (CompState.bwd q₂ (T₁.traceCfg w k₁ (T₁.start, 0))[0].1,
      (T₁.traceCfg w k₁ (T₁.start, 0))[0].2) = (CompState.bwd q₂ T₁.start, 0) by rw [htr0],
      (compLookahead T₁ T₂).stepCfg_left]
    simp [compLookahead, movePos_stay]
  | succ t iht =>
    intro ht q₂ k_left res hfound hleft
    by_cases hpos_t : 0 < (T₁.stepOut w ((T₁.traceCfg w k₁ (T₁.start, 0))[t]'(by omega))).length
    · obtain ⟨k', hk'⟩ := hfound t (Nat.lt_succ_self t) hpos_t (fun s h1 h2 => by omega)
      have hst := stepCfg_bwdArrived T₁ T₂ w q₂
        ((T₁.traceCfg w k₁ (T₁.start, 0))[t]'(by omega)).1
        ((T₁.traceCfg w k₁ (T₁.start, 0))[t]'(by omega)).2
      simp only [hpos_t, ↓reduceDIte] at hst
      exact hbwd_one t ht q₂ (lookahead_runAux_step_nil _ w hst hk')
    · have hzero_t : (T₁.stepOut w ((T₁.traceCfg w k₁ (T₁.start, 0))[t]'(by omega))).length = 0 :=
        by omega
      obtain ⟨k', hk'⟩ := iht (by omega) q₂
        (fun t' ht' hpos hem => hfound t' (by omega) hpos (fun s hs1 hs2 => by
          by_cases hst : s = t
          · subst hst; exact hzero_t
          · exact hem s hs1 (by omega)))
        (fun hem => hleft (fun s hs => by
          by_cases hst : s = t
          · subst hst; exact hzero_t
          · exact hem s (by omega)))
      have hst := stepCfg_bwdArrived T₁ T₂ w q₂
        ((T₁.traceCfg w k₁ (T₁.start, 0))[t]'(by omega)).1
        ((T₁.traceCfg w k₁ (T₁.start, 0))[t]'(by omega)).2
      simp only [hpos_t, ↓reduceDIte] at hst
      exact hbwd_one t ht q₂ (lookahead_runAux_step_nil _ w hst hk')

private theorem eval_length_eq_evalOrigin_length {Q Γ Δ : Type*} [Fintype Q]
    (T : TwoWayDFT Q Γ Δ) (w : List Γ) :
    (T.eval w).length = (T.evalOrigin w).length := by
  rw [T.eval_eq_map_fst, List.length_map]

private theorem compLookahead_sim {Q₁ Q₂ Γ Δ Θ : Type*} [Fintype Q₁] [DecidableEq Q₁]
    [Fintype Q₂] [Fintype Γ] (T₁ : TwoWayDFT Q₁ Γ Δ) (T₂ : TwoWayDFT Q₂ Δ Θ)
    (htot₁ : T₁.IsTotal) (htot₂ : T₂.IsTotal) (w : List Γ) :
    ∃ k, (compLookahead T₁ T₂).runAux w k ((compLookahead T₁ T₂).start, 0) =
      some ((T₂.evalOrigin (T₁.eval w)).map fun x =>
        (x.1, ((T₁.evalOrigin w)[x.2.1]'(by
          rw [← eval_length_eq_evalOrigin_length]; exact x.2.2)).2)) := by
  classical
  let M := compLookahead T₁ T₂
  obtain ⟨k₁, hk₁, hmin₁⟩ := T₁.exists_minimal_fuel w (htot₁ w)
  rcases Option.isSome_iff_exists.1 hk₁ with ⟨res₁, hres₁⟩
  set tr := T₁.traceCfg w k₁ (T₁.start, 0) with htr_def
  have htr_pos : 0 < tr.length := by
    have hlen := (T₁.traceCfg_nodup_of_minimal w hk₁ hmin₁).2
    rw [← htr_def] at hlen
    cases k₁ with | zero => simp [TwoWayDFT.runAux_zero] at hk₁ | succ _ => omega
  have htr0 : tr[0]'htr_pos = (T₁.start, 0) := traceCfg_head_eq T₁ w hk₁ htr_pos
  have htr_step : ∀ t (ht : t + 1 < tr.length), T₁.nextCfg w tr[t] = some tr[t + 1] := by
    simpa [← htr_def] using (T₁.trace_pred_spec w hk₁ hmin₁).1
  have htr_last_halt : T₁.nextCfg w tr[tr.length - 1] = none := by
    simpa [← htr_def] using traceCfg_last_nextCfg_none T₁ w k₁ (T₁.start, 0) hk₁ hmin₁ htr_pos
  have heval₁ : T₁.evalOrigin w = tr.flatMap (T₁.stepOut w) := by
    rw [T₁.evalOrigin_eq_of_runAux w hres₁, T₁.runAux_eq_flatMap_traceCfg w hres₁]
  let v : List Δ := T₁.eval w
  have hv_eq : v = (tr.flatMap (T₁.stepOut w)).map Prod.fst := by
    rw [show v = T₁.eval w from rfl, T₁.eval_eq_map_fst, heval₁]
  have hv_len : v.length = (tr.flatMap (T₁.stepOut w)).length := by rw [hv_eq, List.length_map]
  let cfgOf (q₂ : Q₂) (p₂ : Fin (v.length + 2)) :
      CompState Q₁ Q₂ T₁.maxOutLen × Fin (w.length + 2) :=
    if h0 : p₂.1 = 0 then (.atLeft q₂, 0)
    else if h1 : p₂.1 ≤ v.length then
      let j := p₂.1 - 1
      have hj : j < (tr.flatMap (T₁.stepOut w)).length := by omega
      let r := flatMapPos (T₁.stepOut w) tr j
      have hspec := flatMapPos_spec (T₁.stepOut w) tr hj
      have ht : r.1 < tr.length := hspec.1
      have hidx : r.2 < (T₁.stepOut w tr[r.1]).length := hspec.2.1
      have hle_max : (T₁.stepOut w tr[r.1]).length ≤ T₁.maxOutLen := by
        have := T₁.stepOut_length_le w tr[r.1]; split_ifs at this <;> omega
      (.atSym q₂ tr[r.1].1 ⟨r.2, by omega⟩, tr[r.1].2)
    else (.atRight q₂ tr[tr.length - 1].1, tr[tr.length - 1].2)
  have hcfg_sym : ∀ (q₂ : Q₂) (t idx : ℕ) (ht : t < tr.length)
      (hidx : idx < (T₁.stepOut w tr[t]).length),
      let j := flatMapIdx (T₁.stepOut w) tr t idx
      have hj : j < v.length := by rw [hv_len]; exact flatMapIdx_lt (T₁.stepOut w) tr ht hidx
      have hle : (T₁.stepOut w tr[t]).length ≤ T₁.maxOutLen := by
        have := T₁.stepOut_length_le w tr[t]; split_ifs at this <;> omega
      cfgOf q₂ ⟨j + 1, by omega⟩ = (.atSym q₂ tr[t].1 ⟨idx, by omega⟩, tr[t].2) := by
    intro q₂ t idx ht hidx j hj hle
    dsimp only [cfgOf]
    have h1 : ¬(j + 1 = 0) := by omega
    have h2 : j + 1 ≤ v.length := by omega
    simp only [h1, h2, ↓reduceDIte, Nat.add_sub_cancel]
    have hfp : flatMapPos (T₁.stepOut w) tr j = (t, idx) :=
      flatMapPos_flatMapIdx (T₁.stepOut w) tr ht hidx
    simp only [hfp]
  have hsim : ∀ (k₂ : ℕ) (q₂ : Q₂) (p₂ : Fin (v.length + 2)) (res₂ : List (Θ × Fin v.length)),
      T₂.runAux v k₂ (q₂, p₂) = some res₂ →
      ∃ k, M.runAux w k (cfgOf q₂ p₂) =
        some (res₂.map fun x =>
          (x.1, ((T₁.evalOrigin w)[x.2.1]'(by
            rw [← eval_length_eq_evalOrigin_length]; exact x.2.2)).2)) := by
    intro k₂
    induction k₂ with
    | zero => intro q₂ p₂ res₂ h; simp [TwoWayDFT.runAux_zero] at h
    | succ k₂ ih =>
      intro q₂ p₂ res₂ h
      rw [TwoWayDFT.runAux_succ] at h
      by_cases hp0 : p₂.1 = 0
      · have hpeq : p₂ = 0 := Fin.ext hp0; rw [hpeq] at h ⊢
        rw [T₂.stepCfg_left] at h
        rw [show cfgOf q₂ 0 = (.atLeft q₂, 0) by simp [cfgOf]]
        cases hdl : T₂.deltaLeft q₂ with
        | halt =>
          rw [hdl] at h; cases h; refine ⟨1, ?_⟩
          rw [Lookahead2DFT.runAux_succ, M.stepCfg_left]
          dsimp only [M, compLookahead]; rw [hdl]; rfl
        | step q₂' m₂ =>
          rw [hdl] at h; dsimp only at h
          cases m₂ with
          | left =>
            rw [movePos_left_zero] at h; cases h; refine ⟨1, ?_⟩
            rw [Lookahead2DFT.runAux_succ, M.stepCfg_left]
            dsimp only [M, compLookahead]; rw [hdl]; rfl
          | stay =>
            rw [movePos_stay] at h
            simp only [Option.map_some, List.nil_append, Option.map_eq_some_iff] at h
            rcases h with ⟨res', hres', rfl⟩
            obtain ⟨k', hk'⟩ := ih q₂' 0 res' hres'
            simp only [cfgOf, Fin.val_zero, ↓reduceDIte] at hk'
            refine ⟨k' + 1, lookahead_runAux_step_nil M w ?_ hk'⟩
            rw [M.stepCfg_left]; dsimp only [M, compLookahead]; rw [hdl]; dsimp only
            rw [movePos_stay]; rfl
          | right =>
            rw [movePos_right_of_lt (show (0 : Fin (v.length + 2)).1 + 1 < v.length + 2 by simp)]
              at h
            simp only [Option.map_some, List.nil_append, Option.map_eq_some_iff] at h
            rcases h with ⟨res', hres', rfl⟩
            obtain ⟨k', hk'⟩ := ih q₂' ⟨1, by omega⟩ res' hres'
            have hfwd_run : ∃ k'', M.runAux w k'' (.fwd q₂' tr[0].1, tr[0].2) =
                some (res'.map fun x =>
                  (x.1, ((T₁.evalOrigin w)[x.2.1]'(by
                    rw [← eval_length_eq_evalOrigin_length]; exact x.2.2)).2)) := by
              refine compLookahead_fwd T₁ T₂ w hk₁ hmin₁ htr_def.symm (tr.length - 0) 0 htr_pos rfl
                q₂' (k_end := k') ?_ ?_
              · intro t' ht' _ hpos' hem
                have hj0 := flatMapIdx_eq_zero_of_all_empty (T₁.stepOut w) tr ht'
                  (fun s hs => hem s (Nat.zero_le s) hs)
                have hcs := hcfg_sym q₂' t' 0 ht' hpos'; dsimp only at hcs
                have hfin : (⟨flatMapIdx (T₁.stepOut w) tr t' 0 + 1, by
                    have := flatMapIdx_lt (T₁.stepOut w) tr ht' hpos'; omega⟩ :
                    Fin (v.length + 2)) = ⟨1, by omega⟩ := Fin.ext (by simp [hj0])
                rw [hfin] at hcs; exact ⟨k', by rw [← hcs]; exact hk'⟩
              · intro hem
                have hv0 : v.length = 0 := by
                  rw [hv_len, List.length_eq_zero_iff, List.flatMap_eq_nil_iff]
                  intro x hx; obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hx
                  exact List.length_eq_zero_iff.1 (hem s (Nat.zero_le s) hs)
                have hcfg1 : cfgOf q₂' ⟨1, by omega⟩ =
                    (.atRight q₂' tr[tr.length - 1].1, tr[tr.length - 1].2) := by
                  dsimp only [cfgOf]; simp [hv0]
                rw [← hcfg1]; exact hk'
            rcases hfwd_run with ⟨k'', hk''⟩; rw [htr0] at hk''
            refine ⟨k'' + 1, lookahead_runAux_step_nil M w ?_ hk''⟩
            rw [M.stepCfg_left]; dsimp only [M, compLookahead]; rw [hdl]; dsimp only
            rw [movePos_stay]; rfl
      · by_cases hp1 : p₂.1 ≤ v.length
        · let j : Fin v.length := ⟨p₂.1 - 1, by omega⟩
          have hpeq : p₂ = ⟨j.1 + 1, by omega⟩ := Fin.ext (by simp [j]; omega)
          rw [hpeq] at h ⊢; rw [T₂.stepCfg_sym] at h
          have hj_flat : j.1 < (tr.flatMap (T₁.stepOut w)).length := by omega
          have hspec := flatMapPos_spec (T₁.stepOut w) tr hj_flat
          set r := flatMapPos (T₁.stepOut w) tr j.1 with hr_def
          have ht : r.1 < tr.length := hspec.1
          have hidx : r.2 < (T₁.stepOut w tr[r.1]).length := hspec.2.1
          have hget_flat : (tr.flatMap (T₁.stepOut w))[j.1] = (T₁.stepOut w tr[r.1])[r.2] :=
            hspec.2.2
          have hidx_back : flatMapIdx (T₁.stepOut w) tr r.1 r.2 = j.1 := by
            simpa [hr_def] using flatMapIdx_flatMapPos (T₁.stepOut w) tr hj_flat
          have hpos_r : 0 < (T₁.stepOut w tr[r.1]).length := by omega
          have hp_int : 1 ≤ tr[r.1].2.1 ∧ tr[r.1].2.1 ≤ w.length := by
            have := T₁.stepOut_length_le w tr[r.1]
            by_contra hnot; simp only [hnot, ↓reduceIte] at this; omega
          let i : Fin w.length := ⟨tr[r.1].2.1 - 1, by omega⟩
          have hpi : tr[r.1].2 = ⟨i.1 + 1, by omega⟩ := Fin.ext (by simp [i]; omega)
          have hso : T₁.stepOut w tr[r.1] = match T₁.deltaSym tr[r.1].1 w[i] with
              | .halt => [] | .step _ _ out => out.map (·, i) := by
            rw [show tr[r.1] = (tr[r.1].1, ⟨i.1 + 1, by omega⟩) from Prod.ext rfl hpi]
            exact stepOut_interior_eq T₁ w tr[r.1].1 i
          cases hds1 : T₁.deltaSym tr[r.1].1 w[i] with
          | halt => rw [hds1] at hso; rw [hso] at hpos_r; simp at hpos_r
          | step q₁' m₁ out₁ =>
            rw [hds1] at hso
            have hlen_out₁ : (T₁.stepOut w tr[r.1]).length = out₁.length := by
              rw [hso, List.length_map]
            have hidx_out₁ : r.2 < out₁.length := by omega
            have hle_max := deltaSym_out_length_le T₁ hds1
            have hvj : v[j] = out₁[r.2] := by
              have h1 : v[j] = ((tr.flatMap (T₁.stepOut w))[j.1]'hj_flat).1 := by
                simp only [Fin.getElem_fin, hv_eq, List.getElem_map]
              rw [h1, hget_flat]; simp only [hso, List.getElem_map]
            have horig_j : ((T₁.evalOrigin w)[j.1]'(by
                rw [← eval_length_eq_evalOrigin_length]; exact j.2)).2 = i := by
              have h1 : (T₁.evalOrigin w)[j.1]'(by
                  rw [← eval_length_eq_evalOrigin_length]; exact j.2) =
                  (T₁.stepOut w tr[r.1])[r.2] := by simpa [heval₁] using hget_flat
              rw [h1]; simp only [hso, List.getElem_map]
            have hcfg_j : cfgOf q₂ ⟨j.1 + 1, by omega⟩ =
                (.atSym q₂ tr[r.1].1 ⟨r.2, by omega⟩, ⟨i.1 + 1, by omega⟩) := by
              have hcs := hcfg_sym q₂ r.1 r.2 ht hidx; dsimp only at hcs
              have hfin : (⟨flatMapIdx (T₁.stepOut w) tr r.1 r.2 + 1, by
                  have := flatMapIdx_lt (T₁.stepOut w) tr ht hidx; omega⟩ : Fin (v.length + 2)) =
                  ⟨j.1 + 1, by omega⟩ := Fin.ext (by simp [hidx_back])
              rw [hfin] at hcs; exact hcs.trans (Prod.ext rfl hpi)
            rw [hcfg_j]
            cases hds2 : T₂.deltaSym q₂ v[j] with
            | halt =>
              rw [hds2] at h; cases h; refine ⟨1, ?_⟩
              rw [Lookahead2DFT.runAux_succ, M.stepCfg_sym]; dsimp only [M, compLookahead]
              rw [hds1]; simp only [hidx_out₁, ↓reduceDIte, ← hvj, hds2]; rfl
            | step q₂' m₂ out₂ =>
              rw [hds2] at h; dsimp only at h
              have hout₂_map : (out₂.map (·, j)).map (fun x =>
                  (x.1, ((T₁.evalOrigin w)[x.2.1]'(by
                    rw [← eval_length_eq_evalOrigin_length]; exact x.2.2)).2)) =
                  out₂.map (·, i) := by
                rw [List.map_map]; refine List.map_congr_left fun a _ => ?_
                simp only [Function.comp_apply, horig_j]
              cases m₂ with
              | stay =>
                rw [movePos_stay] at h; simp only [Option.map_some, Option.map_eq_some_iff] at h
                rcases h with ⟨res', hres', rfl⟩
                obtain ⟨k', hk'⟩ := ih q₂' ⟨j.1 + 1, by omega⟩ res' hres'
                have hcfg_j' : cfgOf q₂' ⟨j.1 + 1, by omega⟩ =
                    (.atSym q₂' tr[r.1].1 ⟨r.2, by omega⟩, ⟨i.1 + 1, by omega⟩) := by
                  have hcs := hcfg_sym q₂' r.1 r.2 ht hidx; dsimp only at hcs
                  have hfin : (⟨flatMapIdx (T₁.stepOut w) tr r.1 r.2 + 1, by
                      have := flatMapIdx_lt (T₁.stepOut w) tr ht hidx; omega⟩ :
                      Fin (v.length + 2)) = ⟨j.1 + 1, by omega⟩ := Fin.ext (by simp [hidx_back])
                  rw [hfin] at hcs; exact hcs.trans (Prod.ext rfl hpi)
                rw [hcfg_j'] at hk'
                have hst : M.stepCfg w (.atSym q₂ tr[r.1].1 ⟨r.2, by omega⟩, ⟨i.1 + 1, by omega⟩) =
                    some (.atSym q₂' tr[r.1].1 ⟨r.2, by omega⟩, ⟨i.1 + 1, by omega⟩,
                      out₂.map (·, i)) := by
                  rw [M.stepCfg_sym]; dsimp only [M, compLookahead]
                  rw [hds1]; simp only [hidx_out₁, ↓reduceDIte, ← hvj, hds2, movePos_stay,
                    Option.map_some]
                refine ⟨k' + 1, ?_⟩
                rw [lookahead_runAux_step M w hst hk', List.map_append, hout₂_map]
              | right =>
                rw [movePos_right_of_lt (show (⟨j.1 + 1, by omega⟩ : Fin (v.length + 2)).1 + 1 <
                  v.length + 2 by have := j.2; dsimp only; omega)] at h
                simp only [Option.map_some, Option.map_eq_some_iff] at h
                rcases h with ⟨res', hres', rfl⟩
                obtain ⟨k', hk'⟩ := ih q₂' ⟨j.1 + 2, by omega⟩ res' hres'
                by_cases hnext : r.2 + 1 < out₁.length
                · have hidx' : r.2 + 1 < (T₁.stepOut w tr[r.1]).length := by omega
                  have hj_next : flatMapIdx (T₁.stepOut w) tr r.1 (r.2 + 1) = j.1 + 1 := by
                    rw [flatMapIdx_succ_same _ _ ht, hidx_back]
                  have hcfg_next : cfgOf q₂' ⟨j.1 + 2, by omega⟩ =
                      (.atSym q₂' tr[r.1].1 ⟨r.2 + 1, by omega⟩, ⟨i.1 + 1, by omega⟩) := by
                    have hcs := hcfg_sym q₂' r.1 (r.2 + 1) ht hidx'; dsimp only at hcs
                    have hfin : (⟨flatMapIdx (T₁.stepOut w) tr r.1 (r.2 + 1) + 1, by
                        have := flatMapIdx_lt (T₁.stepOut w) tr ht hidx'; omega⟩ :
                        Fin (v.length + 2)) = ⟨j.1 + 2, by omega⟩ := Fin.ext (by simp [hj_next])
                    rw [hfin] at hcs; exact hcs.trans (Prod.ext rfl hpi)
                  rw [hcfg_next] at hk'
                  have hcond : r.2 + 1 < out₁.length ∧ r.2 + 1 < T₁.maxOutLen + 1 :=
                    ⟨hnext, by omega⟩
                  have hst : M.stepCfg w
                      (.atSym q₂ tr[r.1].1 ⟨r.2, by omega⟩, ⟨i.1 + 1, by omega⟩) =
                      some (.atSym q₂' tr[r.1].1 ⟨r.2 + 1, by omega⟩, ⟨i.1 + 1, by omega⟩,
                        out₂.map (·, i)) := by
                    rw [M.stepCfg_sym]; dsimp only [M, compLookahead]
                    rw [hds1]
                    simp only [hidx_out₁, ↓reduceDIte, ← hvj, hds2, hcond.1, hcond.2, and_self,
                      movePos_stay, Option.map_some]
                  refine ⟨k' + 1, ?_⟩
                  rw [lookahead_runAux_step M w hst hk', List.map_append, hout₂_map]
                · have hr2_last : r.2 = (T₁.stepOut w tr[r.1]).length - 1 := by omega
                  have hnext_step_pos : r.1 + 1 < tr.length := by
                    by_contra hnot
                    have hrl : r.1 = tr.length - 1 := by omega
                    have hnt' : T₁.nextCfg w (tr[r.1].1, ⟨i.1 + 1, by omega⟩) = none := by
                      rw [show (tr[r.1].1, (⟨i.1 + 1, by omega⟩ : Fin (w.length + 2))) = tr[r.1]
                        from Prod.ext rfl hpi.symm]
                      simpa [hrl] using htr_last_halt
                    rw [T₁.nextCfg_sym, hds1] at hnt'; dsimp only at hnt'
                    cases m₁ with
                    | left =>
                      rw [movePos_left_of_pos (show 0 < (⟨i.1 + 1, by omega⟩ : Fin (w.length + 2)).1
                        by simp)] at hnt'; cases hnt'
                    | stay => rw [movePos_stay] at hnt'; cases hnt'
                    | right =>
                      rw [movePos_right_of_lt (show (⟨i.1 + 1, by omega⟩ : Fin (w.length + 2)).1 + 1
                        < w.length + 2 by have := i.2; dsimp only; omega)] at hnt'; cases hnt'
                  have hnt' : T₁.nextCfg w (tr[r.1].1, ⟨i.1 + 1, by omega⟩) = some tr[r.1 + 1] := by
                    rw [show (tr[r.1].1, (⟨i.1 + 1, by omega⟩ : Fin (w.length + 2))) = tr[r.1]
                      from Prod.ext rfl hpi.symm]
                    exact htr_step r.1 hnext_step_pos
                  rw [T₁.nextCfg_sym, hds1] at hnt'; dsimp only at hnt'
                  have hmove_eq : movePos (⟨i.1 + 1, by omega⟩ : Fin (w.length + 2)) m₁ =
                      some tr[r.1 + 1].2 ∧ q₁' = tr[r.1 + 1].1 := by
                    cases hm : movePos (⟨i.1 + 1, by omega⟩ : Fin (w.length + 2)) m₁ with
                    | none => rw [hm] at hnt'; cases hnt'
                    | some p' =>
                      rw [hm] at hnt'; simp only [Option.map_some, Option.some.injEq] at hnt'
                      exact ⟨congrArg some (congrArg Prod.snd hnt'), congrArg Prod.fst hnt'⟩
                  have hfwd_run : ∃ k'', M.runAux w k'' (.fwd q₂' tr[r.1 + 1].1, tr[r.1 + 1].2) =
                      some (res'.map fun x =>
                        (x.1, ((T₁.evalOrigin w)[x.2.1]'(by
                          rw [← eval_length_eq_evalOrigin_length]; exact x.2.2)).2)) := by
                    refine compLookahead_fwd T₁ T₂ w hk₁ hmin₁ htr_def.symm
                      (tr.length - (r.1 + 1)) (r.1 + 1) hnext_step_pos rfl q₂' (k_end := k') ?_ ?_
                    · intro t' ht' hle hpos' hem
                      have hstep_idx : flatMapIdx (T₁.stepOut w) tr r.1 r.2 + 1 =
                          flatMapIdx (T₁.stepOut w) tr t' 0 := by
                        rw [hr2_last]
                        exact flatMapIdx_step_between (T₁.stepOut w) tr (by omega) ht' hpos_r
                          (fun s hs1 hs2 => hem s (by omega) hs2)
                      rw [hidx_back] at hstep_idx
                      have hcs := hcfg_sym q₂' t' 0 ht' hpos'; dsimp only at hcs
                      have hfin : (⟨flatMapIdx (T₁.stepOut w) tr t' 0 + 1, by
                          have := flatMapIdx_lt (T₁.stepOut w) tr ht' hpos'; omega⟩ :
                          Fin (v.length + 2)) = ⟨j.1 + 2, by omega⟩ :=
                        Fin.ext (by simp [← hstep_idx])
                      rw [hfin] at hcs; exact ⟨k', by rw [← hcs]; exact hk'⟩
                    · intro hem
                      have hj_last : j.1 + 1 = v.length := by
                        have hlast_eq := flatMapIdx_eq_last_of_all_empty (T₁.stepOut w) tr ht hpos_r
                          (fun s hs1 hs2 => hem s (by omega) hs2)
                        rw [← hr2_last, hidx_back] at hlast_eq; omega
                      have hcfg_end : cfgOf q₂' ⟨j.1 + 2, by omega⟩ =
                          (.atRight q₂' tr[tr.length - 1].1, tr[tr.length - 1].2) := by
                        dsimp only [cfgOf]
                        have hnot0 : ¬(j.1 + 2 = 0) := by omega
                        have hnot1 : ¬(j.1 + 2 ≤ v.length) := by omega
                        simp only [hnot0, hnot1, ↓reduceDIte]
                      rw [← hcfg_end]; exact hk'
                  rcases hfwd_run with ⟨k'', hk''⟩
                  have hcond : ¬(r.2 + 1 < out₁.length ∧ r.2 + 1 < T₁.maxOutLen + 1) := by omega
                  have hst : M.stepCfg w
                      (.atSym q₂ tr[r.1].1 ⟨r.2, by omega⟩, ⟨i.1 + 1, by omega⟩) =
                      some (.fwd q₂' tr[r.1 + 1].1, tr[r.1 + 1].2, out₂.map (·, i)) := by
                    rw [M.stepCfg_sym]; dsimp only [M, compLookahead]
                    rw [hds1]; simp only [hidx_out₁, ↓reduceDIte, ← hvj, hds2, hcond]
                    rw [hmove_eq.1, hmove_eq.2]; rfl
                  refine ⟨k'' + 1, ?_⟩
                  rw [lookahead_runAux_step M w hst hk'', List.map_append, hout₂_map]
              | left =>
                rw [movePos_left_of_pos (show 0 < (⟨j.1 + 1, by omega⟩ : Fin (v.length + 2)).1 by
                  simp)] at h
                simp only [Option.map_some, Nat.add_sub_cancel, Option.map_eq_some_iff] at h
                rcases h with ⟨res', hres', rfl⟩
                obtain ⟨k', hk'⟩ := ih q₂' ⟨j.1, by omega⟩ res' hres'
                by_cases hprev : 0 < r.2
                · have hidx' : r.2 - 1 < (T₁.stepOut w tr[r.1]).length := by omega
                  have hj_prev : flatMapIdx (T₁.stepOut w) tr r.1 (r.2 - 1) + 1 = j.1 := by
                    have := flatMapIdx_succ_same (T₁.stepOut w) tr (t := r.1) (idx := r.2 - 1) ht
                    rw [show r.2 - 1 + 1 = r.2 by omega, hidx_back] at this; exact this.symm
                  have hcfg_prev : cfgOf q₂' ⟨j.1, by omega⟩ =
                      (.atSym q₂' tr[r.1].1 ⟨r.2 - 1, by omega⟩, ⟨i.1 + 1, by omega⟩) := by
                    have hcs := hcfg_sym q₂' r.1 (r.2 - 1) ht hidx'; dsimp only at hcs
                    have hfin : (⟨flatMapIdx (T₁.stepOut w) tr r.1 (r.2 - 1) + 1, by
                        have := flatMapIdx_lt (T₁.stepOut w) tr ht hidx'; omega⟩ :
                        Fin (v.length + 2)) = ⟨j.1, by omega⟩ := Fin.ext (by simp [hj_prev])
                    rw [hfin] at hcs; exact hcs.trans (Prod.ext rfl hpi)
                  rw [hcfg_prev] at hk'
                  have hst : M.stepCfg w
                      (.atSym q₂ tr[r.1].1 ⟨r.2, by omega⟩, ⟨i.1 + 1, by omega⟩) =
                      some (.atSym q₂' tr[r.1].1 ⟨r.2 - 1, by omega⟩, ⟨i.1 + 1, by omega⟩,
                        out₂.map (·, i)) := by
                    rw [M.stepCfg_sym]; dsimp only [M, compLookahead]
                    rw [hds1]; simp only [hidx_out₁, ↓reduceDIte, ← hvj, hds2, hprev, movePos_stay,
                      Option.map_some]
                  refine ⟨k' + 1, ?_⟩
                  rw [lookahead_runAux_step M w hst hk', List.map_append, hout₂_map]
                · have hr2_zero : r.2 = 0 := by omega
                  have hbwd_run : ∃ k'', M.runAux w k'' (.bwd q₂' tr[r.1].1, tr[r.1].2) =
                      some (res'.map fun x =>
                        (x.1, ((T₁.evalOrigin w)[x.2.1]'(by
                          rw [← eval_length_eq_evalOrigin_length]; exact x.2.2)).2)) := by
                    refine compLookahead_bwd T₁ T₂ w hk₁ hmin₁ htr_def.symm r.1 ht q₂'
                      (k_left := k') ?_ ?_
                    · intro t' ht' hpos' hem
                      have hstep_idx :
                          flatMapIdx (T₁.stepOut w) tr t'
                            ((T₁.stepOut w (tr[t']'(by omega))).length - 1) + 1 = j.1 := by
                        rw [← hidx_back, hr2_zero]
                        exact flatMapIdx_step_between (T₁.stepOut w) tr ht' ht hpos' hem
                      have hcs := hcfg_sym q₂' t' ((T₁.stepOut w (tr[t']'(by omega))).length - 1)
                        (by omega) (by omega); dsimp only at hcs
                      have heq_fin : (⟨flatMapIdx (T₁.stepOut w) tr t'
                          ((T₁.stepOut w (tr[t']'(by omega))).length - 1) + 1, by
                            have := flatMapIdx_lt (T₁.stepOut w) tr (t := t')
                              (idx := (T₁.stepOut w (tr[t']'(by omega))).length - 1)
                              (by omega) (by omega); omega⟩ :
                          Fin (v.length + 2)) = ⟨j.1, by omega⟩ := Fin.ext (by simp [hstep_idx])
                      rw [heq_fin] at hcs; exact ⟨k', by rw [← hcs]; exact hk'⟩
                    · intro hem
                      have hj0 : j.1 = 0 := by
                        rw [← hidx_back, hr2_zero]
                        exact flatMapIdx_eq_zero_of_all_empty (T₁.stepOut w) tr ht hem
                      have hcfg0 : cfgOf q₂' ⟨j.1, by omega⟩ = (.atLeft q₂', 0) := by
                        dsimp only [cfgOf]; simp [hj0]
                      rw [← hcfg0]; exact hk'
                  rcases hbwd_run with ⟨k'', hk''⟩; rw [hpi] at hk''
                  have hst : M.stepCfg w
                      (.atSym q₂ tr[r.1].1 ⟨r.2, by omega⟩, ⟨i.1 + 1, by omega⟩) =
                      some (.bwd q₂' tr[r.1].1, ⟨i.1 + 1, by omega⟩, out₂.map (·, i)) := by
                    rw [M.stepCfg_sym]; dsimp only [M, compLookahead]
                    rw [hds1]; simp only [hidx_out₁, ↓reduceDIte, ← hvj, hds2, hprev, movePos_stay,
                      Option.map_some]
                  refine ⟨k'' + 1, ?_⟩
                  rw [lookahead_runAux_step M w hst hk'', List.map_append, hout₂_map]
        · have hpeq : p₂ = Fin.last (v.length + 1) := Fin.ext (by simp only [Fin.val_last]; omega)
          rw [hpeq] at h ⊢; rw [T₂.stepCfg_right] at h
          rw [show cfgOf q₂ (Fin.last (v.length + 1)) =
            (.atRight q₂ tr[tr.length - 1].1, tr[tr.length - 1].2) by dsimp only [cfgOf]; simp]
          cases hdr : T₂.deltaRight q₂ with
          | halt =>
            rw [hdr] at h; cases h; refine ⟨1, ?_⟩
            rw [Lookahead2DFT.runAux_succ, stepCfg_atRight, hdr]; rfl
          | step q₂' m₂ =>
            rw [hdr] at h; dsimp only at h
            cases m₂ with
            | right =>
              rw [movePos_right_last] at h; cases h; refine ⟨1, ?_⟩
              rw [Lookahead2DFT.runAux_succ, stepCfg_atRight, hdr]; rfl
            | stay =>
              rw [movePos_stay] at h
              simp only [Option.map_some, List.nil_append, Option.map_eq_some_iff] at h
              rcases h with ⟨res', hres', rfl⟩
              obtain ⟨k', hk'⟩ := ih q₂' (Fin.last (v.length + 1)) res' hres'
              rw [show cfgOf q₂' (Fin.last (v.length + 1)) =
                (.atRight q₂' tr[tr.length - 1].1, tr[tr.length - 1].2) by
                dsimp only [cfgOf]; simp] at hk'
              refine ⟨k' + 1, lookahead_runAux_step_nil M w ?_ hk'⟩
              rw [stepCfg_atRight, hdr]
            | left =>
              rw [movePos_left_of_pos (show 0 < (Fin.last (v.length + 1)).1 by simp)] at h
              simp only [Option.map_some, Fin.val_last, Nat.add_sub_cancel, List.nil_append,
                Option.map_eq_some_iff] at h
              rcases h with ⟨res', hres', rfl⟩
              obtain ⟨k', hk'⟩ := ih q₂' ⟨v.length, by omega⟩ res' hres'
              have hbwd_run : ∃ k'', M.runAux w k''
                  (.bwd q₂' tr[tr.length - 1].1, tr[tr.length - 1].2) =
                  some (res'.map fun x =>
                    (x.1, ((T₁.evalOrigin w)[x.2.1]'(by
                      rw [← eval_length_eq_evalOrigin_length]; exact x.2.2)).2)) := by
                have hlast_empty : (T₁.stepOut w tr[tr.length - 1]).length = 0 := by
                  simp only [TwoWayDFT.stepOut_eq]
                  cases hst : T₁.stepCfg w tr[tr.length - 1] with
                  | none => rfl
                  | some r =>
                    exfalso
                    have : T₁.nextCfg w tr[tr.length - 1] = some (r.1, r.2.1) := by
                      simp [TwoWayDFT.nextCfg_eq, hst]
                    rw [htr_last_halt] at this; cases this
                refine compLookahead_bwd T₁ T₂ w hk₁ hmin₁ htr_def.symm (tr.length - 1) (by omega)
                  q₂' (k_left := k') ?_ ?_
                · intro t' ht' hpos' hem
                  have hlast_idx :
                      flatMapIdx (T₁.stepOut w) tr t'
                        ((T₁.stepOut w (tr[t']'(by omega))).length - 1) + 1 = v.length := by
                    rw [hv_len]
                    exact flatMapIdx_eq_last_of_all_empty (T₁.stepOut w) tr (by omega) hpos'
                      (fun s hs1 hs2 => by
                        by_cases hsl : s = tr.length - 1
                        · subst hsl; exact hlast_empty
                        · exact hem s hs1 (by omega))
                  have hcs := hcfg_sym q₂' t' ((T₁.stepOut w (tr[t']'(by omega))).length - 1)
                    (by omega) (by omega); dsimp only at hcs
                  have heq_fin : (⟨flatMapIdx (T₁.stepOut w) tr t'
                      ((T₁.stepOut w (tr[t']'(by omega))).length - 1) + 1, by
                        have := flatMapIdx_lt (T₁.stepOut w) tr (t := t')
                          (idx := (T₁.stepOut w (tr[t']'(by omega))).length - 1)
                          (by omega) (by omega); omega⟩ :
                      Fin (v.length + 2)) = ⟨v.length, by omega⟩ := Fin.ext (by simp [hlast_idx])
                  rw [heq_fin] at hcs; exact ⟨k', by rw [← hcs]; exact hk'⟩
                · intro hem
                  have hv0 : v.length = 0 := by
                    rw [hv_len, List.length_eq_zero_iff, List.flatMap_eq_nil_iff]
                    intro x hx; obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hx
                    by_cases hsl : s = tr.length - 1
                    · subst hsl; exact List.length_eq_zero_iff.1 hlast_empty
                    · exact List.length_eq_zero_iff.1 (hem s (by omega))
                  have hcfg0 : cfgOf q₂' ⟨v.length, by omega⟩ = (.atLeft q₂', 0) := by
                    dsimp only [cfgOf]; simp [hv0]
                  rw [← hcfg0]; exact hk'
              rcases hbwd_run with ⟨k'', hk''⟩
              refine ⟨k'' + 1, lookahead_runAux_step_nil M w ?_ hk''⟩
              rw [stepCfg_atRight, hdr]
  have h2 := T₂.runAux_card_isSome v (htot₂ v)
  rcases Option.isSome_iff_exists.1 h2 with ⟨res₂, hres₂⟩
  obtain ⟨k, hk⟩ := hsim _ T₂.start 0 res₂ hres₂
  have hcfg0 : cfgOf T₂.start 0 = (M.start, 0) := by simp [cfgOf, M, compLookahead]
  rw [hcfg0, ← T₂.evalOrigin_eq_of_runAux v hres₂] at hk
  exact ⟨k, hk⟩

/-- Regular functions with origins are closed under composition (Chytil–Jákl 1977). -/
theorem IsRegularOriginFun.comp {Γ Δ Θ : Type*} [Finite Γ]
    {f : (w : List Γ) → List (Δ × Fin w.length)}
    {g : (v : List Δ) → List (Θ × Fin v.length)}
    (hf : IsRegularOriginFun f) (hg : IsRegularOriginFun g) :
    IsRegularOriginFun (fun w =>
      (g ((f w).map Prod.fst)).map fun x =>
        (x.1, ((f w)[x.2.1]'(by simpa using x.2.2)).2)) := by
  classical
  have := Fintype.ofFinite Γ
  rcases hf with ⟨Q₁, _, T₁, htot₁, hf_eq⟩
  rcases hg with ⟨Q₂, _, T₂, htot₂, hg_eq⟩
  let _ : Fintype (CompState Q₁ Q₂ T₁.maxOutLen) :=
    Fintype.ofEquiv _ (compStateEquiv Q₁ Q₂ T₁.maxOutLen).symm
  let M := compLookahead T₁ T₂
  have hM_tot : M.IsTotal := by
    intro w
    obtain ⟨k, hk⟩ := compLookahead_sim T₁ T₂ htot₁ htot₂ w
    exact ⟨k, by rw [hk]; rfl⟩
  obtain ⟨Q', _, U, hU_tot, hU_eq⟩ := M.exists_twoWayDFT hM_tot
  refine ⟨Q', inferInstance, U, hU_tot, fun w => ?_⟩
  obtain ⟨k, hk⟩ := compLookahead_sim T₁ T₂ htot₁ htot₂ w
  rw [hU_eq w k _ hk]
  have hfeq : T₁.evalOrigin w = f w := hf_eq w
  have hveq : T₁.eval w = (f w).map Prod.fst := by rw [T₁.eval_eq_map_fst, hfeq]
  have hgeq : T₂.evalOrigin (T₁.eval w) = g (T₁.eval w) := hg_eq (T₁.eval w)
  have hmap_eq : ∀ (v₁ v₂ : List Δ) (_ : v₁ = v₂)
      (orig₁ orig₂ : List (Δ × Fin w.length)) (_ : orig₁ = orig₂)
      (h1 : orig₁.length = v₁.length) (h2 : orig₂.length = v₂.length),
      (g v₁).map (fun x => (x.1, (orig₁[x.2.1]'(by omega)).2)) =
      (g v₂).map (fun x => (x.1, (orig₂[x.2.1]'(by omega)).2)) := by
    rintro v _ rfl o _ rfl _ _; rfl
  rw [hgeq]
  exact hmap_eq (T₁.eval w) ((f w).map Prod.fst) hveq (T₁.evalOrigin w) (f w) hfeq
    (by rw [T₁.eval_eq_map_fst]; simp) (by simp)

/-- Regular string-to-string functions are closed under composition (Chytil–Jákl 1977). -/
theorem IsRegularFun.comp {Γ Δ Θ : Type*} [Finite Γ]
    {f : List Γ → List Δ} {g : List Δ → List Θ}
    (hf : IsRegularFun f) (hg : IsRegularFun g) :
    IsRegularFun (g ∘ f) := by
  rw [isRegularFun_iff_exists_origin] at hf hg ⊢
  rcases hf with ⟨f₀, hf₀, hff⟩
  rcases hg with ⟨g₀, hg₀, hgg⟩
  refine ⟨_, hf₀.comp hg₀, fun w => ?_⟩
  simp only [List.map_map, Function.comp_def, hff, hgg]

end Papers.arxiv_2301_09234

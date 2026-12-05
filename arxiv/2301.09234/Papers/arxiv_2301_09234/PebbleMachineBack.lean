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

public import Papers.arxiv_2301_09234.PebbleMachine
import Papers.arxiv_2301_09234.PartialLookahead
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option

/-!
# Converting Stack-Based `k`-Pebble Transducers into `Pebble k`

This module proves the `(←)` direction of the Proposition in Section 3.2 of
Kiefer–Nguyên–Pradic (`arXiv:2301.09234`): by induction on `k`, every (possibly partial)
`(k + 1)`-pebble transducer has regular halting-state languages and is simulated on its halting
domain from any starting state by a total function in `Pebble (k + 1)`.

## Main results

* `Papers.arxiv_2301_09234.pebbleTransducer_to_pebble_and_haltsIn`: simultaneous induction
  proving halting-state regularity and membership in `Pebble (k + 1)` for `(k + 1)`-pebble
  transducers.
-/

public section

namespace Papers.arxiv_2301_09234

/-- Control state of the outer `Lookahead2DFT` simulating depth `0` of a `(k + 2)`-pebble
transducer. Only `.haltIn q` ever halts. -/
private inductive OuterQ (Q : Type*) : Type _ where
  | normal (q : Q)
  | emitLeft (callee q_ret : Q)
  | emitLeftHalt (callee q_halt : Q)
  | emitRight (callee q_ret : Q)
  | emitRightHalt (callee q_halt : Q)
  | haltIn (q : Q)
  | loop
  deriving DecidableEq

private instance instFintypeOuterQ {Q : Type*} [Fintype Q] : Fintype (OuterQ Q) :=
  Fintype.ofEquiv
    (Q ⊕ (Q × Q) ⊕ (Q × Q) ⊕ (Q × Q) ⊕ (Q × Q) ⊕ Q ⊕ Unit)
    { toFun := fun
        | .inl q => .normal q
        | .inr (.inl (c, r)) => .emitLeft c r
        | .inr (.inr (.inl (c, h))) => .emitLeftHalt c h
        | .inr (.inr (.inr (.inl (c, r)))) => .emitRight c r
        | .inr (.inr (.inr (.inr (.inl (c, h))))) => .emitRightHalt c h
        | .inr (.inr (.inr (.inr (.inr (.inl q))))) => .haltIn q
        | .inr (.inr (.inr (.inr (.inr (.inr ()))))) => .loop
      invFun := fun
        | .normal q => .inl q
        | .emitLeft c r => .inr (.inl (c, r))
        | .emitLeftHalt c h => .inr (.inr (.inl (c, h)))
        | .emitRight c r => .inr (.inr (.inr (.inl (c, r))))
        | .emitRightHalt c h => .inr (.inr (.inr (.inr (.inl (c, h)))))
        | .haltIn q => .inr (.inr (.inr (.inr (.inr (.inl q)))))
        | .loop => .inr (.inr (.inr (.inr (.inr (.inr ())))))
      left_inv := by rintro (q | ⟨c, r⟩ | ⟨c, h⟩ | ⟨c, r⟩ | ⟨c, h⟩ | q | ⟨⟩) <;> rfl
      right_inv := by rintro (q | ⟨c, r⟩ | ⟨c, h⟩ | ⟨c, r⟩ | ⟨c, h⟩ | q | _) <;> rfl }

/-- Universe-0 finite output tag alphabet emitted by the outer `Lookahead2DFT` for the `pebble`
combinator. -/
private inductive OuterSym (nQ nΓ : ℕ) : Type where
  | sym (q : Fin nQ) (a : Fin nΓ)
  | pushMid (callee : Fin nQ)
  | pushLeft (callee : Fin nQ)
  | pushRight (callee : Fin nQ)
  deriving DecidableEq

private instance instFintypeOuterSym {nQ nΓ : ℕ} : Fintype (OuterSym nQ nΓ) :=
  Fintype.ofEquiv ((Fin nQ × Fin nΓ) ⊕ Fin nQ ⊕ Fin nQ ⊕ Fin nQ)
    { toFun := fun | .inl (q, a) => .sym q a | .inr (.inl c) => .pushMid c
                   | .inr (.inr (.inl c)) => .pushLeft c | .inr (.inr (.inr c)) => .pushRight c
      invFun := fun | .sym q a => .inl (q, a) | .pushMid c => .inr (.inl c)
                    | .pushLeft c => .inr (.inr (.inl c)) | .pushRight c => .inr (.inr (.inr c))
      left_inv := by rintro (⟨q, a⟩ | c | c | c) <;> rfl
      right_inv := by rintro (⟨q, a⟩ | c | c | c) <;> rfl }

/-- Picks the first sub-transducer outcome accepted by a boolean predicate. -/
private noncomputable def findOutcome {Q : Type*} [Fintype Q] (pred : (Q ⊕ Q) → Bool) :
    Option (Q ⊕ Q) :=
  (Finset.univ : Finset (Q ⊕ Q)).toList.find? pred

private theorem findOutcome_spec {Q : Type*} [Fintype Q] (pred : (Q ⊕ Q) → Bool) (r : Q ⊕ Q)
    (h : findOutcome pred = some r) : pred r = true :=
  List.find?_some h

private theorem findOutcome_none {Q : Type*} [Fintype Q] (pred : (Q ⊕ Q) → Bool) (r : Q ⊕ Q)
    (h : findOutcome pred = none) : pred r = false :=
  Bool.eq_false_iff.2 (List.find?_eq_none.1 h r (Finset.mem_toList.2 (Finset.mem_univ r)))

/-- Packaged lookahead oracles and equivalences for the outer depth-`0` `Lookahead2DFT`. -/
private structure OuterEnv (Γ Δ Q SL_end SR_end SL_mid SR_mid : Type*) (k nQ nΓ : ℕ) where
  M : PebbleTransducer Q Γ Δ (k + 2)
  eQ : Q ≃ Fin nQ
  eΓ : Γ ≃ Fin nΓ
  DL_end : SimpleDFA SL_end Γ
  DR_end : SimpleDFA SR_end Γ
  DL_mid : SimpleDFA SL_mid Γ
  DR_mid : SimpleDFA SR_mid Γ
  decL_end : SL_end → Option (Q × (Q ⊕ Q)) → Bool
  decR_end : SR_end → Option (Q × (Q ⊕ Q)) → Bool
  decMid : SL_mid → Γ → SR_mid → (Q × (Q ⊕ Q)) → Bool

section OuterEnvLemmas

variable {Γ Δ Q SL_end SR_end SL_mid SR_mid : Type*} {k nQ nΓ : ℕ} [Fintype Q]

/-- Outer `Lookahead2DFT` simulating depth `0` of `E.M` from starting state `q₀`. -/
private noncomputable def OuterEnv.toL
    (E : OuterEnv Γ Δ Q SL_end SR_end SL_mid SR_mid k nQ nΓ) (q₀ : Q) :
    Lookahead2DFT (OuterQ Q) (SL_end × SL_mid) (SR_end × SR_mid) Γ (OuterSym nQ nΓ) where
  lookL := E.DL_end.prod E.DL_mid
  lookR := E.DR_end.prod E.DR_mid
  start := .normal q₀
  deltaLeft := fun s qR =>
    match s with
    | .normal q =>
      match E.M.deltaLeft 0 q (fun _ => false) with
      | .halt => .step (.haltIn q) .stay
      | .pop _ => .step (.haltIn q) .stay
      | .move _ .left => .step (.haltIn q) .stay
      | .move q' dir => .step (.normal q') dir
      | .push callee =>
        match findOutcome (fun r => E.decR_end qR.1 (some (callee, r))) with
        | none => .step .loop .stay
        | some (.inl q_ret) =>
          if E.decR_end qR.1 none then .step (.normal q_ret) .stay
          else .step (.emitLeft callee q_ret) .right
        | some (.inr q_halt) =>
          if E.decR_end qR.1 none then .step (.haltIn q_halt) .stay
          else .step (.emitLeftHalt callee q_halt) .right
    | .haltIn _ => .halt
    | _ => .step .loop .stay
  deltaSym := fun s a qL qR =>
    match s with
    | .normal q =>
      match E.M.deltaSym 0 q a (fun _ => false) with
      | .halt => .step (.haltIn q) .stay []
      | .pop _ => .step (.haltIn q) .stay []
      | .move q' dir _ => .step (.normal q') dir [.sym (E.eQ q) (E.eΓ a)]
      | .push callee =>
        match findOutcome (fun r => E.decMid qL.2 a qR.2 (callee, r)) with
        | none => .step .loop .stay []
        | some (.inl q_ret) => .step (.normal q_ret) .stay [.pushMid (E.eQ callee)]
        | some (.inr q_halt) => .step (.haltIn q_halt) .stay [.pushMid (E.eQ callee)]
    | .emitLeft callee q_ret => .step (.normal q_ret) .left [.pushLeft (E.eQ callee)]
    | .emitLeftHalt callee q_halt => .step (.haltIn q_halt) .stay [.pushLeft (E.eQ callee)]
    | .emitRight callee q_ret => .step (.normal q_ret) .right [.pushRight (E.eQ callee)]
    | .emitRightHalt callee q_halt => .step (.haltIn q_halt) .stay [.pushRight (E.eQ callee)]
    | .haltIn _ => .halt
    | .loop => .step .loop .stay []
  deltaRight := fun s qL =>
    match s with
    | .normal q =>
      match E.M.deltaRight 0 q (fun _ => false) with
      | .halt => .step (.haltIn q) .stay
      | .pop _ => .step (.haltIn q) .stay
      | .move _ .right => .step (.haltIn q) .stay
      | .move q' dir => .step (.normal q') dir
      | .push callee =>
        match findOutcome (fun r => E.decL_end qL.1 (some (callee, r))) with
        | none => .step .loop .stay
        | some (.inl q_ret) =>
          if E.decL_end qL.1 none then .step (.normal q_ret) .stay
          else .step (.emitRight callee q_ret) .left
        | some (.inr q_halt) =>
          if E.decL_end qL.1 none then .step (.haltIn q_halt) .stay
          else .step (.emitRightHalt callee q_halt) .left
    | .haltIn _ => .halt
    | _ => .step .loop .stay

private theorem OuterEnv.stepCfg_haltIn
    (E : OuterEnv Γ Δ Q SL_end SR_end SL_mid SR_mid k nQ nΓ) (q₀ : Q) (w : List Γ) (q : Q)
    (p : Fin (w.length + 2)) :
    (E.toL q₀).stepCfg w (.haltIn q, p) = none := by
  rw [Lookahead2DFT.stepCfg_eq]; split_ifs <;> rfl

private theorem OuterEnv.stepCfg_loop
    (E : OuterEnv Γ Δ Q SL_end SR_end SL_mid SR_mid k nQ nΓ) (q₀ : Q) (w : List Γ)
    (p : Fin (w.length + 2)) :
    (E.toL q₀).stepCfg w (.loop, p) = some (.loop, p, []) := by
  rw [Lookahead2DFT.stepCfg_eq]; split_ifs <;> simp [OuterEnv.toL, movePos_stay]

private theorem OuterEnv.stepCfg_emitLeft
    (E : OuterEnv Γ Δ Q SL_end SR_end SL_mid SR_mid k nQ nΓ) (q₀ : Q) (w : List Γ)
    (callee q_ret : Q) (j : Fin w.length) :
    (E.toL q₀).stepCfg w (.emitLeft callee q_ret, ⟨j.1 + 1, by omega⟩) =
      (movePos (⟨j.1 + 1, by omega⟩ : Fin (w.length + 2)) .left).map fun p' =>
        (.normal q_ret, p', [(.pushLeft (E.eQ callee), j)]) := by
  rw [Lookahead2DFT.stepCfg_sym]; rfl

private theorem OuterEnv.stepCfg_emitLeftHalt
    (E : OuterEnv Γ Δ Q SL_end SR_end SL_mid SR_mid k nQ nΓ) (q₀ : Q) (w : List Γ)
    (callee q_halt : Q) (j : Fin w.length) :
    (E.toL q₀).stepCfg w (.emitLeftHalt callee q_halt, ⟨j.1 + 1, by omega⟩) =
      some (.haltIn q_halt, ⟨j.1 + 1, by omega⟩, [(.pushLeft (E.eQ callee), j)]) := by
  rw [Lookahead2DFT.stepCfg_sym]; simp [OuterEnv.toL, movePos_stay]

private theorem OuterEnv.stepCfg_emitRight
    (E : OuterEnv Γ Δ Q SL_end SR_end SL_mid SR_mid k nQ nΓ) (q₀ : Q) (w : List Γ)
    (callee q_ret : Q) (j : Fin w.length) :
    (E.toL q₀).stepCfg w (.emitRight callee q_ret, ⟨j.1 + 1, by omega⟩) =
      (movePos (⟨j.1 + 1, by omega⟩ : Fin (w.length + 2)) .right).map fun p' =>
        (.normal q_ret, p', [(.pushRight (E.eQ callee), j)]) := by
  rw [Lookahead2DFT.stepCfg_sym]; rfl

private theorem OuterEnv.stepCfg_emitRightHalt
    (E : OuterEnv Γ Δ Q SL_end SR_end SL_mid SR_mid k nQ nΓ) (q₀ : Q) (w : List Γ)
    (callee q_halt : Q) (j : Fin w.length) :
    (E.toL q₀).stepCfg w (.emitRightHalt callee q_halt, ⟨j.1 + 1, by omega⟩) =
      some (.haltIn q_halt, ⟨j.1 + 1, by omega⟩, [(.pushRight (E.eQ callee), j)]) := by
  rw [Lookahead2DFT.stepCfg_sym]; simp [OuterEnv.toL, movePos_stay]

private theorem OuterEnv.stepCfg_left
    (E : OuterEnv Γ Δ Q SL_end SR_end SL_mid SR_mid k nQ nΓ) (q₀ : Q) (w : List Γ) (q : Q) :
    (E.toL q₀).stepCfg w (.normal q, 0) =
      match E.M.deltaLeft 0 q (fun _ => false) with
      | .halt => some (.haltIn q, 0, [])
      | .pop _ => some (.haltIn q, 0, [])
      | .move _ .left => some (.haltIn q, 0, [])
      | .move q' .stay => some (.normal q', 0, [])
      | .move q' .right =>
        (movePos (0 : Fin (w.length + 2)) .right).map fun p' => (.normal q', p', [])
      | .push callee =>
        match findOutcome (fun r => E.decR_end (E.DR_end.run w.reverse) (some (callee, r))) with
        | none => some (.loop, 0, [])
        | some (.inl q_ret) =>
          if E.decR_end (E.DR_end.run w.reverse) none then some (.normal q_ret, 0, [])
          else (movePos (0 : Fin (w.length + 2)) .right).map fun p' =>
            (.emitLeft callee q_ret, p', [])
        | some (.inr q_halt) =>
          if E.decR_end (E.DR_end.run w.reverse) none then some (.haltIn q_halt, 0, [])
          else (movePos (0 : Fin (w.length + 2)) .right).map fun p' =>
            (.emitLeftHalt callee q_halt, p', []) := by
  rw [Lookahead2DFT.stepCfg_left]
  have hR0 : (Lookahead2DFT.rightStateAt (E.DR_end.prod E.DR_mid) w 0).1 =
      E.DR_end.run w.reverse := by
    simp only [Lookahead2DFT.rightStateAt_eq_ite, Fin.val_zero, ↓reduceIte]
    exact (E.DR_end.prodFst E.DR_mid).map_run w.reverse
  dsimp only [OuterEnv.toL]
  rw [hR0]
  cases E.M.deltaLeft 0 q (fun _ => false) with
  | halt => simp [movePos_stay]
  | pop _ => simp [movePos_stay]
  | move q' dir => cases dir <;> simp [movePos_stay]
  | push callee =>
    dsimp only
    cases findOutcome (fun r => E.decR_end (E.DR_end.run w.reverse) (some (callee, r))) with
    | none => simp [movePos_stay]
    | some r =>
      cases r with
      | inl q_ret => by_cases h : E.decR_end (E.DR_end.run w.reverse) none = true <;>
          simp [h, movePos_stay]
      | inr q_halt => by_cases h : E.decR_end (E.DR_end.run w.reverse) none = true <;>
          simp [h, movePos_stay]

private theorem OuterEnv.stepCfg_sym
    (E : OuterEnv Γ Δ Q SL_end SR_end SL_mid SR_mid k nQ nΓ) (q₀ : Q) (w : List Γ) (q : Q)
    (j : Fin w.length) :
    (E.toL q₀).stepCfg w (.normal q, ⟨j.1 + 1, by omega⟩) =
      match E.M.deltaSym 0 q w[j] (fun _ => false) with
      | .halt => some (.haltIn q, ⟨j.1 + 1, by omega⟩, [])
      | .pop _ => some (.haltIn q, ⟨j.1 + 1, by omega⟩, [])
      | .move q' dir _ =>
        (movePos (⟨j.1 + 1, by omega⟩ : Fin (w.length + 2)) dir).map fun p' =>
          (.normal q', p', [(.sym (E.eQ q) (E.eΓ w[j]), j)])
      | .push callee =>
        match findOutcome (fun r => E.decMid (E.DL_mid.run (w.take j.1)) w[j]
            (E.DR_mid.run (w.drop (j.1 + 1)).reverse) (callee, r)) with
        | none => some (.loop, ⟨j.1 + 1, by omega⟩, [])
        | some (.inl q_ret) =>
          some (.normal q_ret, ⟨j.1 + 1, by omega⟩, [(.pushMid (E.eQ callee), j)])
        | some (.inr q_halt) =>
          some (.haltIn q_halt, ⟨j.1 + 1, by omega⟩, [(.pushMid (E.eQ callee), j)]) := by
  rw [Lookahead2DFT.stepCfg_sym]
  have hLmid : ((E.DL_end.prod E.DL_mid).stateAt w ⟨j.1 + 1, by omega⟩).2 =
      E.DL_mid.run (w.take j.1) := by
    simp only [SimpleDFA.stateAt_eq_ite, Nat.add_sub_cancel]
    exact (E.DL_end.prodSnd E.DL_mid).map_run (w.take j.1)
  have hRmid : (Lookahead2DFT.rightStateAt (E.DR_end.prod E.DR_mid) w ⟨j.1 + 1, by omega⟩).2 =
      E.DR_mid.run (w.drop (j.1 + 1)).reverse := by
    have hle : j.1 + 1 ≤ w.length := by omega
    simp only [Lookahead2DFT.rightStateAt_eq_ite, Nat.add_one_ne_zero, ↓reduceIte, hle]
    exact (E.DR_end.prodSnd E.DR_mid).map_run (w.drop (j.1 + 1)).reverse
  dsimp only [OuterEnv.toL]
  rw [hLmid, hRmid]
  cases E.M.deltaSym 0 q w[j] (fun _ => false) with
  | halt => simp [movePos_stay]
  | pop _ => simp [movePos_stay]
  | move q' dir out0 => simp
  | push callee =>
    dsimp only
    cases findOutcome (fun r => E.decMid (E.DL_mid.run (w.take j.1)) w[j]
        (E.DR_mid.run (w.drop (j.1 + 1)).reverse) (callee, r)) with
    | none => simp [movePos_stay]
    | some r => cases r <;> simp [movePos_stay]

private theorem OuterEnv.stepCfg_right
    (E : OuterEnv Γ Δ Q SL_end SR_end SL_mid SR_mid k nQ nΓ) (q₀ : Q) (w : List Γ) (q : Q) :
    (E.toL q₀).stepCfg w (.normal q, Fin.last (w.length + 1)) =
      match E.M.deltaRight 0 q (fun _ => false) with
      | .halt => some (.haltIn q, Fin.last (w.length + 1), [])
      | .pop _ => some (.haltIn q, Fin.last (w.length + 1), [])
      | .move _ .right => some (.haltIn q, Fin.last (w.length + 1), [])
      | .move q' .stay => some (.normal q', Fin.last (w.length + 1), [])
      | .move q' .left =>
        (movePos (Fin.last (w.length + 1)) .left).map fun p' => (.normal q', p', [])
      | .push callee =>
        match findOutcome (fun r => E.decL_end (E.DL_end.run w) (some (callee, r))) with
        | none => some (.loop, Fin.last (w.length + 1), [])
        | some (.inl q_ret) =>
          if E.decL_end (E.DL_end.run w) none then some (.normal q_ret, Fin.last (w.length + 1), [])
          else (movePos (Fin.last (w.length + 1)) .left).map fun p' =>
            (.emitRight callee q_ret, p', [])
        | some (.inr q_halt) =>
          if E.decL_end (E.DL_end.run w) none then
            some (.haltIn q_halt, Fin.last (w.length + 1), [])
          else (movePos (Fin.last (w.length + 1)) .left).map fun p' =>
            (.emitRightHalt callee q_halt, p', []) := by
  rw [Lookahead2DFT.stepCfg_right]
  have hLlast : ((E.DL_end.prod E.DL_mid).stateAt w (Fin.last (w.length + 1))).1 =
      E.DL_end.run w := by
    simp only [SimpleDFA.stateAt_eq_ite, Fin.val_last, Nat.add_sub_cancel, List.take_length]
    exact (E.DL_end.prodFst E.DL_mid).map_run w
  dsimp only [OuterEnv.toL]
  rw [hLlast]
  cases E.M.deltaRight 0 q (fun _ => false) with
  | halt => simp [movePos_stay]
  | pop _ => simp [movePos_stay]
  | move q' dir => cases dir <;> simp [movePos_stay]
  | push callee =>
    dsimp only
    cases findOutcome (fun r => E.decL_end (E.DL_end.run w) (some (callee, r))) with
    | none => simp [movePos_stay]
    | some r =>
      cases r with
      | inl q_ret => by_cases h : E.decL_end (E.DL_end.run w) none = true <;>
          simp [h, movePos_stay]
      | inr q_halt => by_cases h : E.decL_end (E.DL_end.run w) none = true <;>
          simp [h, movePos_stay]

end OuterEnvLemmas

/-- Product DFA deciding a finite family of regular languages simultaneously. -/
private theorem exists_family_dfa {Γ α : Type*} [Finite α] (L : α → Language Γ)
    (hL : ∀ a, (L a).IsRegular) :
    ∃ (S : Type) (_ : Fintype S) (D : SimpleDFA S Γ) (acc : S → α → Bool),
      ∀ (w : List Γ) (a : α), acc (D.run w) a = true ↔ w ∈ L a := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin α
  have hex : ∀ i : Fin n,
      ∃ (P : Type) (_ : Fintype P) (D : SimpleDFA P Γ) (f : P → Bool),
        ∀ w, w ∈ L (e.symm i) ↔ f (D.run w) = true :=
    fun i => isRegular_iff_simpleDFA.1 (hL (e.symm i))
  choose P hPfin D f hD using hex
  let _ : ∀ i, Fintype (P i) := hPfin
  let S := ∀ i : Fin n, P i
  let Dprod : SimpleDFA S Γ :=
    { start := fun i => (D i).start
      step := fun s c i => (D i).step (s i) c }
  have hrun : ∀ (w : List Γ) (i : Fin n), Dprod.run w i = (D i).run w := by
    intro w i
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton u c ih =>
      rw [SimpleDFA.run_append_singleton, SimpleDFA.run_append_singleton]
      dsimp only [Dprod]
      rw [ih]
  refine ⟨S, inferInstance, Dprod, fun s a => f (e a) (s (e a)), fun w a => ?_⟩
  dsimp only
  rw [hrun w (e a), ← hD (e a) w, Equiv.symm_apply_apply]

/-- Inductive core of the `(←)` direction: every `(k + 1)`-pebble transducer has regular
halting-state languages and is simulated on its halting domain from any start state by a total
function in `Pebble (k + 1)`. -/
theorem pebbleTransducer_to_pebble_and_haltsIn (k : ℕ) :
    ∀ {Γ Δ Q : Type*} [Finite Γ] [Finite Q] (M : PebbleTransducer Q Γ Δ (k + 1)),
      (∀ q₀ q_f : Q,
        (show Language Γ from { w | M.HaltsInFrom q₀ w q_f }).IsRegular) ∧
      (∀ q₀ : Q, ∃ f : List Γ → List Δ, f ∈ Pebble (k + 1) ∧
        ∀ w n q_f out, M.runAux w n (PebbleTransducer.initCfg q₀ w.length) = some (q_f, out) →
          f w = out) := by
  induction k with
  | zero =>
    intro Γ Δ Q _ _ M
    classical
    have := Fintype.ofFinite Q
    have := Fintype.ofFinite Γ
    let toL (q₀ : Q) : Lookahead2DFT Q Unit Unit Γ Δ :=
      { lookL := ⟨(), fun _ _ => ()⟩
        lookR := ⟨(), fun _ _ => ()⟩
        start := q₀
        deltaLeft := fun q _ =>
          match M.deltaLeft 0 q (fun _ => false) with
          | .move q' dir => .step q' dir
          | _ => .halt
        deltaSym := fun q a _ _ =>
          match M.deltaSym 0 q a (fun _ => false) with
          | .move q' dir out => .step q' dir out
          | _ => .halt
        deltaRight := fun q _ =>
          match M.deltaRight 0 q (fun _ => false) with
          | .move q' dir => .step q' dir
          | _ => .halt }
    have hstep_eq : ∀ (q₀ : Q) (w : List Γ) (q : Q) (p : Fin (w.length + 2)),
        match M.step w ⟨q, [], p⟩, (toL q₀).stepCfg w (q, p) with
        | none, none => True
        | some (c', out), some (q', p', outO) =>
          c' = ⟨q', [], p'⟩ ∧ outO.map Prod.fst = out
        | _, _ => False := by
      intro q₀ w q p
      have hmask : coincMask 1 ([] : List (Fin (w.length + 2))) p = fun _ => false := by
        funext r; simp [coincMask_eq]
      rw [PebbleTransducer.step_eq, Lookahead2DFT.stepCfg_eq]
      have h01 : ([] : List (Fin (w.length + 2))).length < 1 := Nat.zero_lt_one
      rw [dite_eq_left_of_eq_true (eq_true h01)]
      have hd0 : (⟨([] : List (Fin (w.length + 2))).length, h01⟩ : Fin 1) = 0 := rfl
      rw [hd0, hmask]
      by_cases h0 : p.1 = 0
      · simp only [h0, ↓reduceDIte, toL]
        cases M.deltaLeft 0 q (fun _ => false) with
        | move _ dir => dsimp only; cases movePos p dir <;> simp
        | push _ => simp
        | _ => trivial
      · by_cases h1 : p.1 ≤ w.length
        · simp only [h0, h1, ↓reduceDIte, toL]
          cases M.deltaSym 0 q w[(⟨p.1 - 1, by omega⟩ : Fin w.length)] (fun _ => false) with
          | move _ dir _ => dsimp only; cases movePos p dir <;> simp [Function.comp_def]
          | push _ => simp
          | _ => trivial
        · simp only [h0, h1, ↓reduceDIte, toL]
          cases M.deltaRight 0 q (fun _ => false) with
          | move _ dir => dsimp only; cases movePos p dir <;> simp
          | push _ => simp
          | _ => trivial
    have hrun_eq : ∀ (q₀ : Q) (w : List Γ) (n : ℕ) (q : Q) (p : Fin (w.length + 2)),
        (∀ q_f out, M.runAux w n ⟨q, [], p⟩ = some (q_f, out) →
          (toL q₀).runState w n (q, p) = some q_f ∧
          ∃ res, (toL q₀).runAux w n (q, p) = some res ∧ res.map Prod.fst = out) ∧
        (∀ q_f, (toL q₀).runState w n (q, p) = some q_f →
          ∃ out, M.runAux w n ⟨q, [], p⟩ = some (q_f, out)) := by
      intro q₀ w n
      induction n with
      | zero =>
        intro q p
        exact ⟨fun _ _ h => by simp [PebbleTransducer.runAux_zero] at h,
          fun _ h => by simp [Lookahead2DFT.runState_zero] at h⟩
      | succ n ih =>
        intro q p
        have hst := hstep_eq q₀ w q p
        cases hm : M.step w ⟨q, [], p⟩ with
        | none =>
          cases hl : (toL q₀).stepCfg w (q, p) with
          | none =>
            constructor
            · intro q_f out h
              rw [PebbleTransducer.runAux_succ, hm] at h
              rcases Prod.mk.inj (Option.some.inj h) with ⟨rfl, rfl⟩
              exact ⟨by simp [Lookahead2DFT.runState_succ, hl], [],
                by simp [Lookahead2DFT.runAux_succ, hl], rfl⟩
            · intro q_f h
              rw [Lookahead2DFT.runState_succ, hl] at h
              cases h
              exact ⟨[], by simp [PebbleTransducer.runAux_succ, hm]⟩
          | some _ => rw [hm, hl] at hst; exact False.elim hst
        | some rm =>
          rcases rm with ⟨c', outM⟩
          cases hl : (toL q₀).stepCfg w (q, p) with
          | none => rw [hm, hl] at hst; exact False.elim hst
          | some rl =>
            rcases rl with ⟨q', p', outO⟩
            rw [hm, hl] at hst
            rcases hst with ⟨rfl, hout⟩
            constructor
            · intro q_f out h
              rw [PebbleTransducer.runAux_succ, hm] at h
              simp only [Option.map_eq_some_iff] at h
              rcases h with ⟨⟨q_f', out'⟩, hr', heq⟩
              rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
              obtain ⟨hstate, res', hres', hmap'⟩ := (ih q' p').1 q_f' out' hr'
              refine ⟨by rw [Lookahead2DFT.runState_succ, hl]; exact hstate, outO ++ res',
                by rw [Lookahead2DFT.runAux_succ, hl]; dsimp only; rw [hres']; rfl, ?_⟩
              rw [List.map_append, hout, hmap']
            · intro q_f h
              rw [Lookahead2DFT.runState_succ, hl] at h
              obtain ⟨out', hout'⟩ := (ih q' p').2 q_f h
              exact ⟨outM ++ out',
                by rw [PebbleTransducer.runAux_succ, hm]; dsimp only; rw [hout']; rfl⟩
    refine ⟨fun q₀ q_f => ?_, fun q₀ => ?_⟩
    · have heq : (show Language Γ from { w | M.HaltsInFrom q₀ w q_f }) =
          (show Language Γ from { w | (toL q₀).HaltsIn w q_f }) := by
        ext w
        change (∃ n out, M.runAux w n ⟨q₀, [], 0⟩ = some (q_f, out)) ↔
          (∃ n, (toL q₀).runState w n (q₀, 0) = some q_f)
        constructor
        · rintro ⟨n, out, h⟩
          exact ⟨n, ((hrun_eq q₀ w n q₀ 0).1 q_f out h).1⟩
        · rintro ⟨n, h⟩
          obtain ⟨out, hout⟩ := (hrun_eq q₀ w n q₀ 0).2 q_f h
          exact ⟨n, out, hout⟩
      rw [heq]
      exact (toL q₀).isRegular_haltsIn q_f
    · obtain ⟨Q', _, U, hUtot, hUeq⟩ := (toL q₀).exists_twoWayDFT_partial
      refine ⟨U.eval, isRegularFun_mem_pebble_one ⟨Q', inferInstance, U, hUtot, fun _ => rfl⟩,
        fun w n q_f out h => ?_⟩
      obtain ⟨_, res, hres, hmap⟩ := (hrun_eq q₀ w n q₀ 0).1 q_f out h
      rw [U.eval_eq_map_fst, hUeq w n res hres, hmap]
  | succ k ih =>
    intro Γ Δ Q _ _ M
    classical
    have := Fintype.ofFinite Q
    have := Fintype.ofFinite Γ
    obtain ⟨nQ, ⟨eQ⟩⟩ := Finite.exists_equiv_fin Q
    obtain ⟨nΓ, ⟨eΓ⟩⟩ := Finite.exists_equiv_fin Γ
    let Mleft := M.mkSub (fun a : Γ => (a, false)) true false
    let Mright := M.mkSub (fun a : Γ => (a, false)) false true
    let Mmid := M.mkSub (Sum.elim (fun a : Γ => (a, false)) (fun a : Γ => (a, true))) false false
    obtain ⟨hL_reg, hL_peb⟩ := ih Mleft
    obtain ⟨hR_reg, hR_peb⟩ := ih Mright
    obtain ⟨hM_reg, hM_peb⟩ := ih Mmid
    choose fLeft hfLeft_mem hfLeft_eq using fun c : Q => hL_peb (.inl c)
    choose fRight hfRight_mem hfRight_eq using fun c : Q => hR_peb (.inl c)
    choose fMid hfMid_mem hfMid_eq using fun c : Q => hM_peb (.inl c)
    let αR := Option (Q × (Q ⊕ Q))
    have hαR_reg : ∀ x : αR,
        (show Language Γ from List.reverse ⁻¹' (match x with
          | none => ({[]} : Set (List Γ))
          | some (c, r) => { w | Mleft.HaltsInFrom (.inl c) w (.inr r) })).IsRegular := by
      intro x
      refine IsRegularFun.preimage_isRegular IsRegularFun.reverse ?_
      cases x with
      | none => exact isRegular_singleton []
      | some cr => exact hL_reg (.inl cr.1) (.inr cr.2)
    obtain ⟨SR_end, _, DR_end, decR_end, hdecR_end⟩ := exists_family_dfa _ hαR_reg
    have hαL_reg : ∀ x : αR,
        (show Language Γ from match x with
          | none => ({[]} : Set (List Γ))
          | some (c, r) => { w | Mright.HaltsInFrom (.inl c) w (.inr r) }).IsRegular := by
      intro x
      cases x with
      | none => exact isRegular_singleton []
      | some cr => exact hR_reg (.inl cr.1) (.inr cr.2)
    obtain ⟨SL_end, _, DL_end, decL_end, hdecL_end⟩ := exists_family_dfa _ hαL_reg
    obtain ⟨SL_mid, SR_mid, _, _, DL_mid, DR_mid, decMid, hdecMid⟩ :=
      exists_markAt_lookahead (α := Q × (Q ⊕ Q))
        (fun cr => { u | Mmid.HaltsInFrom (.inl cr.1) u (.inr cr.2) })
        (fun cr => hM_reg (.inl cr.1) (.inr cr.2))
    let E : OuterEnv Γ Δ Q SL_end SR_end SL_mid SR_mid k nQ nΓ :=
      ⟨M, eQ, eΓ, DL_end, DR_end, DL_mid, DR_mid, decL_end, decR_end, decMid⟩
    let symOut (q : Q) (a : Γ) : List Δ :=
      match M.deltaSym 0 q a (fun _ => false) with
      | .move _ _ out => out
      | _ => []
    let g : OuterSym nQ nΓ → List (Marked Γ) → List Δ := fun sym u =>
      match sym with
      | .sym q a => if u = [] then [] else symOut (eQ.symm q) (eΓ.symm a)
      | .pushMid callee => fMid (eQ.symm callee) u
      | .pushLeft callee => fLeft (eQ.symm callee) (unmark u)
      | .pushRight callee => fRight (eQ.symm callee) (unmark u)
    have hg_mem : ∀ sym, g sym ∈ Pebble (k + 1) := by
      intro sym
      cases sym with
      | sym q a =>
        have h0 : (fun u : List (Marked Γ) =>
            if u = [] then [] else symOut (eQ.symm q) (eΓ.symm a)) ∈ Blind 0 := by
          refine ⟨IsRegularFun.const_of_ne_nil (symOut (eQ.symm q) (eΓ.symm a)), ?_⟩
          refine ((Set.finite_singleton ([] : List Δ)).union
            (Set.finite_singleton (symOut (eQ.symm q) (eΓ.symm a)))).subset ?_
          rintro y ⟨u, rfl⟩
          by_cases hu : u = [] <;> simp [hu]
        exact Blind.subset_pebble (Blind.mono_le (Nat.zero_le (k + 1)) h0)
      | pushMid callee => exact hfMid_mem (eQ.symm callee)
      | pushLeft callee => exact Pebble.comp_map (Sum.elim id id) (hfLeft_mem (eQ.symm callee))
      | pushRight callee => exact Pebble.comp_map (Sum.elim id id) (hfRight_mem (eQ.symm callee))
    let evalRes (w : List Γ) (res : List (OuterSym nQ nΓ × Fin w.length)) : List Δ :=
      res.flatMap fun x => g x.1 (markAt w x.2)
    have heval_cons : ∀ (w : List Γ) (x : OuterSym nQ nΓ × Fin w.length)
        (xs : List (OuterSym nQ nΓ × Fin w.length)),
        evalRes w (x :: xs) = g x.1 (markAt w x.2) ++ evalRes w xs := fun _ _ _ => rfl
    have hdecR_nil : ∀ w : List Γ, decR_end (DR_end.run w.reverse) none = true ↔ w = [] := fun w =>
      (hdecR_end w.reverse none).trans (by
        change w.reverse.reverse = [] ↔ w = []; rw [List.reverse_reverse])
    have hdecR_some : ∀ (w : List Γ) (c : Q) (r : Q ⊕ Q),
        decR_end (DR_end.run w.reverse) (some (c, r)) = true ↔
          Mleft.HaltsInFrom (.inl c) w (.inr r) := fun w c r =>
      (hdecR_end w.reverse (some (c, r))).trans (by
        change Mleft.HaltsInFrom (.inl c) w.reverse.reverse (.inr r) ↔ _
        rw [List.reverse_reverse])
    have hdecL_nil : ∀ w : List Γ, decL_end (DL_end.run w) none = true ↔ w = [] := fun w =>
      hdecL_end w none
    have hdecL_some : ∀ (w : List Γ) (c : Q) (r : Q ⊕ Q),
        decL_end (DL_end.run w) (some (c, r)) = true ↔
          Mright.HaltsInFrom (.inl c) w (.inr r) := fun w c r => hdecL_end w (some (c, r))
    have hloop_never : ∀ (q₀ : Q) (w : List Γ) (m : ℕ) (p : Fin (w.length + 2)),
        (E.toL q₀).runState w m (.loop, p) = none := by
      intro q₀ w m
      induction m with
      | zero => intro _; rfl
      | succ m ih => intro p; rw [Lookahead2DFT.runState_succ, E.stepCfg_loop]; exact ih p
    have hmask0 : ∀ {n : ℕ} (p : Fin (n + 2)),
        coincMask (k + 2) ([] : List (Fin (n + 2))) p = fun _ => false := fun _ => by
      funext r; simp [coincMask_eq]
    have hL_fwd : ∀ (w : List Γ) {n : ℕ} {callee q_f : Q} {out : List Δ},
        M.runAux w n ⟨callee, [0], 0⟩ = some (q_f, out) →
        (∃ m, Mleft.runAux w m (PebbleTransducer.initCfg (.inl callee) w.length) =
          some (.inr (.inr q_f), out)) ∨
        (∃ m q_ret out₁ n₂ out₂, n₂ < n ∧ out = out₁ ++ out₂ ∧
          Mleft.runAux w m (PebbleTransducer.initCfg (.inl callee) w.length) =
            some (.inr (.inl q_ret), out₁) ∧
          M.runAux w n₂ ⟨q_ret, [], 0⟩ = some (q_f, out₂)) := fun w _ _ _ _ h =>
      M.mkSub_sim_forward (fun a => (a, false)) true false w 0 w rfl
        (by simp) (by simp) (fun _ => by simp) (stk' := []) (by simp) h
    have hR_fwd : ∀ (w : List Γ) {n : ℕ} {callee q_f : Q} {out : List Δ},
        M.runAux w n ⟨callee, [Fin.last (w.length + 1)], 0⟩ = some (q_f, out) →
        (∃ m, Mright.runAux w m (PebbleTransducer.initCfg (.inl callee) w.length) =
          some (.inr (.inr q_f), out)) ∨
        (∃ m q_ret out₁ n₂ out₂, n₂ < n ∧ out = out₁ ++ out₂ ∧
          Mright.runAux w m (PebbleTransducer.initCfg (.inl callee) w.length) =
            some (.inr (.inl q_ret), out₁) ∧
          M.runAux w n₂ ⟨q_ret, [], Fin.last (w.length + 1)⟩ = some (q_f, out₂)) :=
      fun w _ _ _ _ h =>
      M.mkSub_sim_forward (fun a => (a, false)) false true w (Fin.last (w.length + 1)) w rfl
        (by simp) (by simp) (fun j => by have := j.2; simp; omega) (stk' := []) (by simp) h
    have hM_fwd : ∀ (w : List Γ) (j : Fin w.length) {n : ℕ} {callee q_f : Q} {out : List Δ},
        M.runAux w n ⟨callee, [⟨j.1 + 1, by omega⟩], 0⟩ = some (q_f, out) →
        (∃ m, Mmid.runAux (markAt w j) m
            (PebbleTransducer.initCfg (.inl callee) (markAt w j).length) =
          some (.inr (.inr q_f), out)) ∨
        (∃ m q_ret out₁ n₂ out₂, n₂ < n ∧ out = out₁ ++ out₂ ∧
          Mmid.runAux (markAt w j) m
              (PebbleTransducer.initCfg (.inl callee) (markAt w j).length) =
            some (.inr (.inl q_ret), out₁) ∧
          M.runAux w n₂ ⟨q_ret, [], ⟨j.1 + 1, by omega⟩⟩ = some (q_f, out₂)) := fun w j _ _ _ _ h =>
      M.mkSub_sim_forward (Sum.elim (fun a => (a, false)) (fun a => (a, true))) false false
        w ⟨j.1 + 1, by omega⟩ (markAt w j) (markAt_length w j)
        (by simp) (by have := j.2; simp; omega)
        (fun i => by rw [markAt_getElem w j]; by_cases heq : i.1 = j.1 <;> simp [heq]; omega)
        (stk' := []) (by simp) h
    have hL_bwd : ∀ (w : List Γ) {m : ℕ} {callee : Q} {r_f : PebbleSubQ Q} {out₁ : List Δ},
        Mleft.runAux w m (PebbleTransducer.initCfg (.inl callee) w.length) = some (r_f, out₁) →
        match r_f with
        | .inl _ => False
        | .inr (.inr q_halt) => ∃ n, M.runAux w n ⟨callee, [0], 0⟩ = some (q_halt, out₁)
        | .inr (.inl q_ret) =>
          ∀ n₂ q_f out₂, M.runAux w n₂ ⟨q_ret, [], 0⟩ = some (q_f, out₂) →
            ∃ n, M.runAux w n ⟨callee, [0], 0⟩ = some (q_f, out₁ ++ out₂) := fun w _ _ r_f _ h => by
      have hr := M.mkSub_sim_backward (fun a => (a, false)) true false w 0 w rfl
        (by simp) (by simp) (fun _ => by simp) (stk' := []) (by simp) h
      cases r_f with | inl _ => exact hr | inr r2 => cases r2 <;> simpa using hr
    have hR_bwd : ∀ (w : List Γ) {m : ℕ} {callee : Q} {r_f : PebbleSubQ Q} {out₁ : List Δ},
        Mright.runAux w m (PebbleTransducer.initCfg (.inl callee) w.length) = some (r_f, out₁) →
        match r_f with
        | .inl _ => False
        | .inr (.inr q_halt) =>
          ∃ n, M.runAux w n ⟨callee, [Fin.last (w.length + 1)], 0⟩ = some (q_halt, out₁)
        | .inr (.inl q_ret) =>
          ∀ n₂ q_f out₂, M.runAux w n₂ ⟨q_ret, [], Fin.last (w.length + 1)⟩ = some (q_f, out₂) →
            ∃ n, M.runAux w n ⟨callee, [Fin.last (w.length + 1)], 0⟩ = some (q_f, out₁ ++ out₂) :=
      fun w _ _ r_f _ h => by
        have hr := M.mkSub_sim_backward (fun a => (a, false)) false true w (Fin.last (w.length + 1))
          w rfl (by simp) (by simp) (fun j => by have := j.2; simp; omega) (stk' := []) (by simp) h
        cases r_f with | inl _ => exact hr | inr r2 => cases r2 <;> simpa using hr
    have hM_bwd : ∀ (w : List Γ) (j : Fin w.length) {m : ℕ} {callee : Q} {r_f : PebbleSubQ Q}
        {out₁ : List Δ},
        Mmid.runAux (markAt w j) m
            (PebbleTransducer.initCfg (.inl callee) (markAt w j).length) = some (r_f, out₁) →
        match r_f with
        | .inl _ => False
        | .inr (.inr q_halt) =>
          ∃ n, M.runAux w n ⟨callee, [⟨j.1 + 1, by omega⟩], 0⟩ = some (q_halt, out₁)
        | .inr (.inl q_ret) =>
          ∀ n₂ q_f out₂, M.runAux w n₂ ⟨q_ret, [], ⟨j.1 + 1, by omega⟩⟩ = some (q_f, out₂) →
            ∃ n, M.runAux w n ⟨callee, [⟨j.1 + 1, by omega⟩], 0⟩ = some (q_f, out₁ ++ out₂) :=
      fun w j _ _ r_f _ h => by
        have hr := M.mkSub_sim_backward (Sum.elim (fun a => (a, false)) (fun a => (a, true)))
          false false w ⟨j.1 + 1, by omega⟩ (markAt w j) (markAt_length w j) (by simp)
          (by have := j.2; simp; omega)
          (fun i => by rw [markAt_getElem w j]; by_cases heq : i.1 = j.1 <;> simp [heq]; omega)
          (stk' := []) (by simp) h
        cases r_f with | inl _ => exact hr | inr r2 => cases r2 <;> simpa [Fin.cast_zero] using hr
    -- Depth-0 single-step descriptions of `M`
    have hfin0 : (⟨0, Nat.zero_lt_succ (k + 1)⟩ : Fin (k + 2)) = 0 := rfl
    have hMst_left : ∀ (w : List Γ) (q : Q),
        M.step w ⟨q, [], 0⟩ =
          match M.deltaLeft 0 q (fun _ => false) with
          | .halt => none
          | .move q' dir => (movePos (0 : Fin (w.length + 2)) dir).map fun p' => (⟨q', [], p'⟩, [])
          | .push callee => some (⟨callee, [0], 0⟩, [])
          | .pop _ => none := fun w q => by
      rw [PebbleTransducer.step_eq]
      simp only [List.length_nil, Nat.zero_lt_succ, ↓reduceDIte, hmask0, Fin.val_zero, hfin0]
      cases M.deltaLeft 0 q (fun _ => false) <;> simp
    have hMst_sym : ∀ (w : List Γ) (q : Q) (j : Fin w.length),
        M.step w ⟨q, [], ⟨j.1 + 1, by omega⟩⟩ =
          match M.deltaSym 0 q w[j] (fun _ => false) with
          | .halt => none
          | .move q' dir out0 =>
            (movePos (⟨j.1 + 1, by omega⟩ : Fin (w.length + 2)) dir).map fun p' =>
              (⟨q', [], p'⟩, out0)
          | .push callee => some (⟨callee, [⟨j.1 + 1, by omega⟩], 0⟩, [])
          | .pop _ => none := fun w q j => by
      rw [PebbleTransducer.step_eq]
      have hle : j.1 + 1 ≤ w.length := by omega
      simp only [List.length_nil, Nat.zero_lt_succ, ↓reduceDIte, hmask0, Nat.add_one_ne_zero, hle,
        Nat.add_sub_cancel, hfin0]
      cases M.deltaSym 0 q w[j] (fun _ => false) <;> simp
    have hMst_right : ∀ (w : List Γ) (q : Q),
        M.step w ⟨q, [], Fin.last (w.length + 1)⟩ =
          match M.deltaRight 0 q (fun _ => false) with
          | .halt => none
          | .move q' dir =>
            (movePos (Fin.last (w.length + 1)) dir).map fun p' => (⟨q', [], p'⟩, [])
          | .push callee => some (⟨callee, [Fin.last (w.length + 1)], 0⟩, [])
          | .pop _ => none := fun w q => by
      rw [PebbleTransducer.step_eq]
      have hgt : ¬(w.length + 1 ≤ w.length) := by omega
      simp only [List.length_nil, Nat.zero_lt_succ, ↓reduceDIte, hmask0, Fin.val_last,
        Nat.add_one_ne_zero, hgt, hfin0]
      cases M.deltaRight 0 q (fun _ => false) <;> simp
    -- Step-chaining helpers for `E.toL`
    have hhaltIn_run : ∀ (q₀ : Q) (w : List Γ) (q : Q) (p : Fin (w.length + 2)),
        (E.toL q₀).runState w 1 (.haltIn q, p) = some (.haltIn q) ∧
        (E.toL q₀).runAux w 1 (.haltIn q, p) = some [] := fun q₀ w q p =>
      ⟨by rw [Lookahead2DFT.runState_succ, E.stepCfg_haltIn],
        by rw [Lookahead2DFT.runAux_succ, E.stepCfg_haltIn]⟩
    have hstep_fwd : ∀ {q₀ : Q} {w : List Γ} {s s' : OuterQ Q} {p p' : Fin (w.length + 2)}
        {out : List (OuterSym nQ nΓ × Fin w.length)} {m : ℕ}
        {res : List (OuterSym nQ nΓ × Fin w.length)} {q_f : Q},
        (E.toL q₀).stepCfg w (s, p) = some (s', p', out) →
        (E.toL q₀).runState w m (s', p') = some (.haltIn q_f) →
        (E.toL q₀).runAux w m (s', p') = some res →
        (E.toL q₀).runState w (m + 1) (s, p) = some (.haltIn q_f) ∧
        (E.toL q₀).runAux w (m + 1) (s, p) = some (out ++ res) := by
      intro q₀ w s s' p p' out m res q_f h1 h2 h3
      exact ⟨by rw [Lookahead2DFT.runState_succ, h1]; exact h2,
        by rw [Lookahead2DFT.runAux_succ, h1]; dsimp only; rw [h3]; rfl⟩
    have hhaltIn_eq : ∀ {q₀ : Q} {w : List Γ} {m : ℕ} {q q_f : Q} {p : Fin (w.length + 2)},
        (E.toL q₀).runState w m (.haltIn q, p) = some (.haltIn q_f) → q = q_f := by
      intro q₀ w m q q_f p h
      cases m with
      | zero => simp [Lookahead2DFT.runState_zero] at h
      | succ m' => rw [Lookahead2DFT.runState_succ, E.stepCfg_haltIn] at h; cases h; rfl
    have hstep_bwd : ∀ {q₀ : Q} {w : List Γ} {m : ℕ} {s s' : OuterQ Q} {p p' : Fin (w.length + 2)}
        {out : List (OuterSym nQ nΓ × Fin w.length)},
        (E.toL q₀).stepCfg w (s, p) = some (s', p', out) →
        (E.toL q₀).runState w (m + 1) (s, p) = (E.toL q₀).runState w m (s', p') :=
      fun h1 => by rw [Lookahead2DFT.runState_succ, h1]
    have hfindL : ∀ (w : List Γ) (callee : Q) (r0 : Q ⊕ Q) {m1 : ℕ} {out1 : List Δ},
        Mleft.runAux w m1 (PebbleTransducer.initCfg (.inl callee) w.length) = some (.inr r0, out1) →
        findOutcome (fun r => decR_end (DR_end.run w.reverse) (some (callee, r))) = some r0 := by
      intro w callee r0 m1 out1 hm1
      have htrue := (hdecR_some w callee r0).2 ⟨m1, out1, hm1⟩
      cases hf : findOutcome (fun r => decR_end (DR_end.run w.reverse) (some (callee, r))) with
      | none => have := findOutcome_none _ r0 hf; rw [htrue] at this; cases this
      | some r =>
        rcases (hdecR_some w callee r).1 (findOutcome_spec _ r hf) with ⟨m2, out2, hm2⟩
        cases (Prod.mk.inj (Mleft.runAux_unique w hm2 hm1)).1; rfl
    have hfindM : ∀ (w : List Γ) (j : Fin w.length) (callee : Q) (r0 : Q ⊕ Q) {m1 : ℕ}
        {out1 : List Δ},
        Mmid.runAux (markAt w j) m1
            (PebbleTransducer.initCfg (.inl callee) (markAt w j).length) = some (.inr r0, out1) →
        findOutcome (fun r => decMid (DL_mid.run (w.take j.1)) w[j]
            (DR_mid.run (w.drop (j.1 + 1)).reverse) (callee, r)) = some r0 := by
      intro w j callee r0 m1 out1 hm1
      have htrue := (hdecMid w j (callee, r0)).2 ⟨m1, out1, hm1⟩
      cases hf : findOutcome (fun r => decMid (DL_mid.run (w.take j.1)) w[j]
          (DR_mid.run (w.drop (j.1 + 1)).reverse) (callee, r)) with
      | none => have := findOutcome_none _ r0 hf; rw [htrue] at this; cases this
      | some r =>
        rcases (hdecMid w j (callee, r)).1 (findOutcome_spec _ r hf) with ⟨m2, out2, hm2⟩
        cases (Prod.mk.inj (Mmid.runAux_unique (markAt w j) hm2 hm1)).1; rfl
    have hfindR : ∀ (w : List Γ) (callee : Q) (r0 : Q ⊕ Q) {m1 : ℕ} {out1 : List Δ},
        Mright.runAux w m1 (PebbleTransducer.initCfg (.inl callee) w.length) =
          some (.inr r0, out1) →
        findOutcome (fun r => decL_end (DL_end.run w) (some (callee, r))) = some r0 := by
      intro w callee r0 m1 out1 hm1
      have htrue := (hdecL_some w callee r0).2 ⟨m1, out1, hm1⟩
      cases hf : findOutcome (fun r => decL_end (DL_end.run w) (some (callee, r))) with
      | none => have := findOutcome_none _ r0 hf; rw [htrue] at this; cases this
      | some r =>
        rcases (hdecL_some w callee r).1 (findOutcome_spec _ r hf) with ⟨m2, out2, hm2⟩
        cases (Prod.mk.inj (Mright.runAux_unique w hm2 hm1)).1; rfl
    have hms_mid : ∀ (w : List Γ) (j : Fin w.length) (dir : Move),
        ∃ p', movePos (⟨j.1 + 1, by omega⟩ : Fin (w.length + 2)) dir = some p' := fun w j dir => by
      cases dir with
      | left => exact ⟨⟨j.1, by omega⟩, by simp [movePos_eq]⟩
      | stay => exact ⟨⟨j.1 + 1, by omega⟩, movePos_stay _⟩
      | right => exact ⟨⟨j.1 + 2, by omega⟩, movePos_right_of_lt (by dsimp only; omega)⟩
    have hml_last : ∀ (w : List Γ) (hpos : 0 < w.length),
        movePos (Fin.last (w.length + 1)) .left =
          some ⟨(⟨w.length - 1, by omega⟩ : Fin w.length).1 + 1, by omega⟩ := fun w hpos => by
      simp only [movePos_eq, Fin.val_last, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel,
        Option.some.injEq]
      exact Fin.ext (by dsimp only; omega)
    have hmr_last : ∀ (w : List Γ) (hpos : 0 < w.length),
        movePos (⟨(⟨w.length - 1, by omega⟩ : Fin w.length).1 + 1, by omega⟩ : Fin (w.length + 2))
            .right = some (Fin.last (w.length + 1)) := fun w hpos => by
      rw [movePos_right_of_lt (by dsimp only; omega)]
      congr 1; exact Fin.ext (by dsimp only; simp; omega)
    -- Forward outer simulation by strong induction on fuel `n`
    have houter_fwd : ∀ (q₀ : Q) (w : List Γ) (n : ℕ) (q q_f : Q) (p : Fin (w.length + 2))
        (out : List Δ),
        M.runAux w n ⟨q, [], p⟩ = some (q_f, out) →
        ∃ m res, (E.toL q₀).runState w m (.normal q, p) = some (.haltIn q_f) ∧
          (E.toL q₀).runAux w m (.normal q, p) = some res ∧
          evalRes w res = out := by
      intro q₀ w n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro q q_f p out hrun
        cases n with
        | zero => simp [PebbleTransducer.runAux_zero] at hrun
        | succ n =>
          rw [PebbleTransducer.runAux_succ] at hrun
          by_cases hp0 : p.1 = 0
          · have h0 : p = 0 := Fin.ext hp0; subst h0
            rw [hMst_left w q] at hrun
            cases hdl : M.deltaLeft 0 q (fun _ => false) with
            | halt =>
              rw [hdl] at hrun; rcases Prod.mk.inj (Option.some.inj hrun) with ⟨rfl, rfl⟩
              have h1 : (E.toL q₀).stepCfg w (.normal q, 0) = some (.haltIn q, 0, []) := by
                rw [E.stepCfg_left]; dsimp only [E]; rw [hdl]
              have ⟨hs, ha⟩ := hstep_fwd h1 (hhaltIn_run q₀ w q 0).1 (hhaltIn_run q₀ w q 0).2
              exact ⟨2, [], hs, ha, rfl⟩
            | pop _ =>
              rw [hdl] at hrun; rcases Prod.mk.inj (Option.some.inj hrun) with ⟨rfl, rfl⟩
              have h1 : (E.toL q₀).stepCfg w (.normal q, 0) = some (.haltIn q, 0, []) := by
                rw [E.stepCfg_left]; dsimp only [E]; rw [hdl]
              have ⟨hs, ha⟩ := hstep_fwd h1 (hhaltIn_run q₀ w q 0).1 (hhaltIn_run q₀ w q 0).2
              exact ⟨2, [], hs, ha, rfl⟩
            | move q' dir =>
              rw [hdl] at hrun; dsimp only at hrun
              cases dir with
              | left =>
                have hmn : movePos (0 : Fin (w.length + 2)) .left = none := by simp [movePos_eq]
                rw [hmn] at hrun; rcases Prod.mk.inj (Option.some.inj hrun) with ⟨rfl, rfl⟩
                have h1 : (E.toL q₀).stepCfg w (.normal q, 0) =
                    some (.haltIn q, 0, []) := by
                  rw [E.stepCfg_left]; dsimp only [E]; rw [hdl]
                have ⟨hs, ha⟩ := hstep_fwd h1 (hhaltIn_run q₀ w q 0).1 (hhaltIn_run q₀ w q 0).2
                exact ⟨2, [], hs, ha, rfl⟩
              | stay =>
                rw [movePos_stay] at hrun
                simp only [Option.map_some, List.nil_append, Option.map_eq_some_iff] at hrun
                rcases hrun with ⟨⟨q_f', out'⟩, hr', heq⟩
                rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
                obtain ⟨m, res, hst, haux, hev⟩ := ih n (Nat.lt_succ_self n) q' q_f' 0 out' hr'
                have h1 : (E.toL q₀).stepCfg w (.normal q, 0) =
                    some (.normal q', 0, []) := by
                  rw [E.stepCfg_left]; dsimp only [E]; rw [hdl]
                have ⟨hs, ha⟩ := hstep_fwd h1 hst haux
                exact ⟨m + 1, res, hs, ha, hev⟩
              | right =>
                have hlt : (0 : Fin (w.length + 2)).1 + 1 < w.length + 2 := by simp
                rw [movePos_right_of_lt hlt] at hrun
                simp only [Option.map_some, List.nil_append, Option.map_eq_some_iff] at hrun
                rcases hrun with ⟨⟨q_f', out'⟩, hr', heq⟩
                rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
                obtain ⟨m, res, hst, haux, hev⟩ :=
                  ih n (Nat.lt_succ_self n) q' q_f' ⟨1, hlt⟩ out' hr'
                have h1 : (E.toL q₀).stepCfg w (.normal q, 0) =
                    some (.normal q', ⟨1, hlt⟩, []) := by
                  rw [E.stepCfg_left]; dsimp only [E]; rw [hdl]; dsimp only
                  rw [movePos_right_of_lt hlt]; rfl
                have ⟨hs, ha⟩ := hstep_fwd h1 hst haux
                exact ⟨m + 1, res, hs, ha, hev⟩
            | push callee =>
              rw [hdl] at hrun; simp only [Option.map_eq_some_iff] at hrun
              rcases hrun with ⟨⟨q_f', out'⟩, hr', heq⟩
              rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rw [List.nil_append]
              rcases hL_fwd w hr' with ⟨m1, hm1⟩ | ⟨m1, q_ret, out₁, n₂, out₂, hn₂, hout', hm1, hM2⟩
              · have hfind := hfindL w callee (.inr q_f') hm1
                by_cases hwnil : w = []
                · subst hwnil
                  have hout_nil : out' = [] := Mleft.runAux_nil_out hm1
                  have hnilT : decR_end (DR_end.run ([] : List Γ).reverse) none = true :=
                    (hdecR_nil []).2 rfl
                  have h1 : (E.toL q₀).stepCfg [] (.normal q, 0) =
                      some (.haltIn q_f', 0, []) := by
                    rw [E.stepCfg_left]; dsimp only [E]; rw [hdl]; dsimp only
                    rw [hfind]; simp only [hnilT, ↓reduceIte]
                  have ⟨hs, ha⟩ := hstep_fwd h1 (hhaltIn_run q₀ [] q_f' 0).1
                    (hhaltIn_run q₀ [] q_f' 0).2
                  exact ⟨2, [], hs, ha, by simp [evalRes, hout_nil]⟩
                · have hlen_pos : 0 < w.length := List.length_pos_iff.2 hwnil
                  have hnilF : decR_end (DR_end.run w.reverse) none = false :=
                    Bool.eq_false_iff.2 fun ht => hwnil ((hdecR_nil w).1 ht)
                  let j0 : Fin w.length := ⟨0, hlen_pos⟩
                  have hlt : (0 : Fin (w.length + 2)).1 + 1 < w.length + 2 := by simp
                  have h1 : (E.toL q₀).stepCfg w (.normal q, 0) =
                      some (.emitLeftHalt callee q_f', ⟨j0.1 + 1, by have := j0.2; omega⟩, []) := by
                    rw [E.stepCfg_left]; dsimp only [E]; rw [hdl]; dsimp only
                    rw [hfind]
                    simp only [hnilF, Bool.false_eq_true, ↓reduceIte, movePos_right_of_lt hlt,
                      Option.map_some]
                    rfl
                  have h2 := E.stepCfg_emitLeftHalt q₀ w callee q_f' j0
                  have ⟨hs2, ha2⟩ := hstep_fwd h2
                    (hhaltIn_run q₀ w q_f' ⟨j0.1 + 1, by have := j0.2; omega⟩).1
                    (hhaltIn_run q₀ w q_f' ⟨j0.1 + 1, by have := j0.2; omega⟩).2
                  have ⟨hs1, ha1⟩ := hstep_fwd h1 hs2 ha2
                  exact ⟨3, [(.pushLeft (eQ callee), j0)], hs1, ha1, by
                    simp [evalRes, g, Equiv.symm_apply_apply, unmark_markAt,
                      hfLeft_eq callee w m1 (.inr (.inr q_f')) out' hm1]⟩
              · have hfind := hfindL w callee (.inl q_ret) hm1
                obtain ⟨m2, res2, hst2, haux2, hev2⟩ :=
                  ih n₂ (Nat.lt_succ_of_lt hn₂) q_ret q_f' 0 out₂ hM2
                by_cases hwnil : w = []
                · subst hwnil
                  have hout1 : out₁ = [] := Mleft.runAux_nil_out hm1
                  have hnilT : decR_end (DR_end.run ([] : List Γ).reverse) none = true :=
                    (hdecR_nil []).2 rfl
                  have h1 : (E.toL q₀).stepCfg [] (.normal q, 0) =
                      some (.normal q_ret, 0, []) := by
                    rw [E.stepCfg_left]; dsimp only [E]; rw [hdl]; dsimp only
                    rw [hfind]; simp only [hnilT, ↓reduceIte]
                  have ⟨hs, ha⟩ := hstep_fwd h1 hst2 haux2
                  exact ⟨m2 + 1, res2, hs, ha, by rw [hout', hout1, List.nil_append, hev2]⟩
                · have hlen_pos : 0 < w.length := List.length_pos_iff.2 hwnil
                  have hnilF : decR_end (DR_end.run w.reverse) none = false :=
                    Bool.eq_false_iff.2 fun ht => hwnil ((hdecR_nil w).1 ht)
                  let j0 : Fin w.length := ⟨0, hlen_pos⟩
                  have hlt : (0 : Fin (w.length + 2)).1 + 1 < w.length + 2 := by simp
                  have hml : movePos (⟨j0.1 + 1, by have := j0.2; omega⟩ : Fin (w.length + 2))
                      .left = some 0 := by simp [movePos_eq, j0]
                  have h1 : (E.toL q₀).stepCfg w (.normal q, 0) =
                      some (.emitLeft callee q_ret, ⟨j0.1 + 1, by have := j0.2; omega⟩, []) := by
                    rw [E.stepCfg_left]; dsimp only [E]; rw [hdl]; dsimp only
                    rw [hfind]
                    simp only [hnilF, Bool.false_eq_true, ↓reduceIte, movePos_right_of_lt hlt,
                      Option.map_some]
                    rfl
                  have h2 : (E.toL q₀).stepCfg w
                      (.emitLeft callee q_ret, ⟨j0.1 + 1, by have := j0.2; omega⟩) =
                      some (.normal q_ret, 0, [(.pushLeft (eQ callee), j0)]) := by
                    rw [E.stepCfg_emitLeft, hml]; rfl
                  have ⟨hs2, ha2⟩ := hstep_fwd h2 hst2 haux2
                  have ⟨hs1, ha1⟩ := hstep_fwd h1 hs2 ha2
                  refine ⟨m2 + 2, (.pushLeft (eQ callee), j0) :: res2, hs1, ha1, ?_⟩
                  rw [heval_cons, hev2, hout']
                  simp [g, Equiv.symm_apply_apply, unmark_markAt,
                    hfLeft_eq callee w m1 (.inr (.inl q_ret)) out₁ hm1]
          · by_cases hp1 : p.1 ≤ w.length
            · let j : Fin w.length := ⟨p.1 - 1, by omega⟩
              have hpeq : p = ⟨j.1 + 1, by omega⟩ := Fin.ext (by simp [j]; omega)
              rw [hpeq] at hrun ⊢; rw [hMst_sym w q j] at hrun
              cases hds : M.deltaSym 0 q w[j] (fun _ => false) with
              | halt =>
                rw [hds] at hrun; rcases Prod.mk.inj (Option.some.inj hrun) with ⟨rfl, rfl⟩
                have h1 : (E.toL q₀).stepCfg w (.normal q, ⟨j.1 + 1, by omega⟩) =
                    some (.haltIn q, ⟨j.1 + 1, by omega⟩, []) := by
                  rw [E.stepCfg_sym]; dsimp only [E]; rw [hds]
                have ⟨hs, ha⟩ := hstep_fwd h1 (hhaltIn_run q₀ w q ⟨j.1 + 1, by omega⟩).1
                  (hhaltIn_run q₀ w q ⟨j.1 + 1, by omega⟩).2
                exact ⟨2, [], hs, ha, rfl⟩
              | pop _ =>
                rw [hds] at hrun; rcases Prod.mk.inj (Option.some.inj hrun) with ⟨rfl, rfl⟩
                have h1 : (E.toL q₀).stepCfg w (.normal q, ⟨j.1 + 1, by omega⟩) =
                    some (.haltIn q, ⟨j.1 + 1, by omega⟩, []) := by
                  rw [E.stepCfg_sym]; dsimp only [E]; rw [hds]
                have ⟨hs, ha⟩ := hstep_fwd h1 (hhaltIn_run q₀ w q ⟨j.1 + 1, by omega⟩).1
                  (hhaltIn_run q₀ w q ⟨j.1 + 1, by omega⟩).2
                exact ⟨2, [], hs, ha, rfl⟩
              | move q' dir out0 =>
                rw [hds] at hrun; dsimp only at hrun
                rcases hms_mid w j dir with ⟨p', hp'⟩
                rw [hp'] at hrun
                simp only [Option.map_some, Option.map_eq_some_iff] at hrun
                rcases hrun with ⟨⟨q_f', out'⟩, hr', heq⟩
                rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
                obtain ⟨m, res, hst, haux, hev⟩ :=
                  ih n (Nat.lt_succ_self n) q' q_f' p' out' hr'
                have h1 : (E.toL q₀).stepCfg w (.normal q, ⟨j.1 + 1, by omega⟩) =
                    some (.normal q', p', [(.sym (eQ q) (eΓ w[j]), j)]) := by
                  rw [E.stepCfg_sym]; dsimp only [E]; rw [hds]; dsimp only; rw [hp']; rfl
                have ⟨hs, ha⟩ := hstep_fwd h1 hst haux
                refine ⟨m + 1, (.sym (eQ q) (eΓ w[j]), j) :: res, hs, ha, ?_⟩
                rw [heval_cons, hev]
                simp only [g, markAt_ne_nil, ↓reduceIte, Equiv.symm_apply_apply, symOut]
                rw [hds]
              | push callee =>
                rw [hds] at hrun; simp only [Option.map_eq_some_iff] at hrun
                rcases hrun with ⟨⟨q_f', out'⟩, hr', heq⟩
                rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rw [List.nil_append]
                rcases hM_fwd w j hr' with
                  ⟨m1, hm1⟩ | ⟨m1, q_ret, out₁, n₂, out₂, hn₂, hout', hm1, hM2⟩
                · have hfind := hfindM w j callee (.inr q_f') hm1
                  have h1 : (E.toL q₀).stepCfg w (.normal q, ⟨j.1 + 1, by omega⟩) =
                      some (.haltIn q_f', ⟨j.1 + 1, by omega⟩, [(.pushMid (eQ callee), j)]) := by
                    rw [E.stepCfg_sym]; dsimp only [E]; rw [hds]; dsimp only; rw [hfind]
                  have ⟨hs, ha⟩ := hstep_fwd h1 (hhaltIn_run q₀ w q_f' ⟨j.1 + 1, by omega⟩).1
                    (hhaltIn_run q₀ w q_f' ⟨j.1 + 1, by omega⟩).2
                  exact ⟨2, [(.pushMid (eQ callee), j)], hs, ha, by
                    simp [evalRes, g, Equiv.symm_apply_apply,
                      hfMid_eq callee (markAt w j) m1 (.inr (.inr q_f')) out' hm1]⟩
                · have hfind := hfindM w j callee (.inl q_ret) hm1
                  obtain ⟨m2, res2, hst2, haux2, hev2⟩ :=
                    ih n₂ (Nat.lt_succ_of_lt hn₂) q_ret q_f' ⟨j.1 + 1, by omega⟩ out₂ hM2
                  have h1 : (E.toL q₀).stepCfg w (.normal q, ⟨j.1 + 1, by omega⟩) =
                      some (.normal q_ret, ⟨j.1 + 1, by omega⟩, [(.pushMid (eQ callee), j)]) := by
                    rw [E.stepCfg_sym]; dsimp only [E]; rw [hds]; dsimp only; rw [hfind]
                  have ⟨hs, ha⟩ := hstep_fwd h1 hst2 haux2
                  refine ⟨m2 + 1, (.pushMid (eQ callee), j) :: res2, hs, ha, ?_⟩
                  rw [heval_cons, hev2, hout']
                  simp [g, Equiv.symm_apply_apply,
                    hfMid_eq callee (markAt w j) m1 (.inr (.inl q_ret)) out₁ hm1]
            · have hlast : p = Fin.last (w.length + 1) :=
                Fin.ext (by simp only [Fin.val_last]; omega)
              subst hlast; rw [hMst_right w q] at hrun
              cases hdr : M.deltaRight 0 q (fun _ => false) with
              | halt =>
                rw [hdr] at hrun; rcases Prod.mk.inj (Option.some.inj hrun) with ⟨rfl, rfl⟩
                have h1 : (E.toL q₀).stepCfg w (.normal q, Fin.last (w.length + 1)) =
                    some (.haltIn q, Fin.last (w.length + 1), []) := by
                  rw [E.stepCfg_right]; dsimp only [E]; rw [hdr]
                have ⟨hs, ha⟩ := hstep_fwd h1 (hhaltIn_run q₀ w q (Fin.last (w.length + 1))).1
                  (hhaltIn_run q₀ w q (Fin.last (w.length + 1))).2
                exact ⟨2, [], hs, ha, rfl⟩
              | pop _ =>
                rw [hdr] at hrun; rcases Prod.mk.inj (Option.some.inj hrun) with ⟨rfl, rfl⟩
                have h1 : (E.toL q₀).stepCfg w (.normal q, Fin.last (w.length + 1)) =
                    some (.haltIn q, Fin.last (w.length + 1), []) := by
                  rw [E.stepCfg_right]; dsimp only [E]; rw [hdr]
                have ⟨hs, ha⟩ := hstep_fwd h1 (hhaltIn_run q₀ w q (Fin.last (w.length + 1))).1
                  (hhaltIn_run q₀ w q (Fin.last (w.length + 1))).2
                exact ⟨2, [], hs, ha, rfl⟩
              | move q' dir =>
                rw [hdr] at hrun; dsimp only at hrun
                cases dir with
                | right =>
                  have hmn : movePos (Fin.last (w.length + 1)) .right = none := by
                    rw [movePos_eq]; simp
                  rw [hmn] at hrun; rcases Prod.mk.inj (Option.some.inj hrun) with ⟨rfl, rfl⟩
                  have h1 : (E.toL q₀).stepCfg w (.normal q, Fin.last (w.length + 1)) =
                      some (.haltIn q, Fin.last (w.length + 1), []) := by
                    rw [E.stepCfg_right]; dsimp only [E]; rw [hdr]
                  have ⟨hs, ha⟩ := hstep_fwd h1 (hhaltIn_run q₀ w q (Fin.last (w.length + 1))).1
                    (hhaltIn_run q₀ w q (Fin.last (w.length + 1))).2
                  exact ⟨2, [], hs, ha, rfl⟩
                | stay =>
                  rw [movePos_stay] at hrun
                  simp only [Option.map_some, List.nil_append, Option.map_eq_some_iff] at hrun
                  rcases hrun with ⟨⟨q_f', out'⟩, hr', heq⟩
                  rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
                  obtain ⟨m, res, hst, haux, hev⟩ :=
                    ih n (Nat.lt_succ_self n) q' q_f' (Fin.last (w.length + 1)) out' hr'
                  have h1 : (E.toL q₀).stepCfg w (.normal q, Fin.last (w.length + 1)) =
                      some (.normal q', Fin.last (w.length + 1), []) := by
                    rw [E.stepCfg_right]; dsimp only [E]; rw [hdr]
                  have ⟨hs, ha⟩ := hstep_fwd h1 hst haux
                  exact ⟨m + 1, res, hs, ha, hev⟩
                | left =>
                  have hml : movePos (Fin.last (w.length + 1)) .left =
                      some ⟨w.length, by omega⟩ := by simp [movePos_eq]
                  rw [hml] at hrun
                  simp only [Option.map_some, List.nil_append, Option.map_eq_some_iff] at hrun
                  rcases hrun with ⟨⟨q_f', out'⟩, hr', heq⟩
                  rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
                  obtain ⟨m, res, hst, haux, hev⟩ :=
                    ih n (Nat.lt_succ_self n) q' q_f' ⟨w.length, by omega⟩ out' hr'
                  have h1 : (E.toL q₀).stepCfg w (.normal q, Fin.last (w.length + 1)) =
                      some (.normal q', ⟨w.length, by omega⟩, []) := by
                    rw [E.stepCfg_right]; dsimp only [E]; rw [hdr]; dsimp only; rw [hml]; rfl
                  have ⟨hs, ha⟩ := hstep_fwd h1 hst haux
                  exact ⟨m + 1, res, hs, ha, hev⟩
              | push callee =>
                rw [hdr] at hrun; simp only [Option.map_eq_some_iff] at hrun
                rcases hrun with ⟨⟨q_f', out'⟩, hr', heq⟩
                rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rw [List.nil_append]
                rcases hR_fwd w hr' with
                  ⟨m1, hm1⟩ | ⟨m1, q_ret, out₁, n₂, out₂, hn₂, hout', hm1, hM2⟩
                · have hfind := hfindR w callee (.inr q_f') hm1
                  by_cases hwnil : w = []
                  · subst hwnil
                    have hout_nil : out' = [] := Mright.runAux_nil_out hm1
                    have hnilT : decL_end (DL_end.run []) none = true := (hdecL_nil []).2 rfl
                    have h1 : (E.toL q₀).stepCfg [] (.normal q, Fin.last 1) =
                        some (.haltIn q_f', Fin.last 1, []) := by
                      have h0 := E.stepCfg_right q₀ [] q
                      dsimp only [E, List.length_nil] at h0
                      rw [h0, hdr]; dsimp only; rw [hfind]; simp only [hnilT, ↓reduceIte]
                    have ⟨hs, ha⟩ := hstep_fwd h1 (hhaltIn_run q₀ [] q_f' (Fin.last 1)).1
                      (hhaltIn_run q₀ [] q_f' (Fin.last 1)).2
                    exact ⟨2, [], hs, ha, by simp [evalRes, hout_nil]⟩
                  · have hlen_pos : 0 < w.length := List.length_pos_iff.2 hwnil
                    have hnilF : decL_end (DL_end.run w) none = false :=
                      Bool.eq_false_iff.2 fun ht => hwnil ((hdecL_nil w).1 ht)
                    let jlast : Fin w.length := ⟨w.length - 1, by omega⟩
                    have hml := hml_last w hlen_pos
                    have h1 : (E.toL q₀).stepCfg w (.normal q, Fin.last (w.length + 1)) =
                        some (.emitRightHalt callee q_f', ⟨jlast.1 + 1, by omega⟩, []) := by
                      rw [E.stepCfg_right]; dsimp only [E]; rw [hdr]; dsimp only
                      rw [hfind]
                      simp only [hnilF, Bool.false_eq_true, ↓reduceIte, hml, Option.map_some]; rfl
                    have h2 := E.stepCfg_emitRightHalt q₀ w callee q_f' jlast
                    have ⟨hs2, ha2⟩ := hstep_fwd h2
                      (hhaltIn_run q₀ w q_f' ⟨jlast.1 + 1, by omega⟩).1
                      (hhaltIn_run q₀ w q_f' ⟨jlast.1 + 1, by omega⟩).2
                    have ⟨hs1, ha1⟩ := hstep_fwd h1 hs2 ha2
                    exact ⟨3, [(.pushRight (eQ callee), jlast)], hs1, ha1, by
                      simp [evalRes, g, Equiv.symm_apply_apply, unmark_markAt,
                        hfRight_eq callee w m1 (.inr (.inr q_f')) out' hm1]⟩
                · have hfind := hfindR w callee (.inl q_ret) hm1
                  obtain ⟨m2, res2, hst2, haux2, hev2⟩ :=
                    ih n₂ (Nat.lt_succ_of_lt hn₂) q_ret q_f' (Fin.last (w.length + 1)) out₂ hM2
                  by_cases hwnil : w = []
                  · subst hwnil
                    have hout1 : out₁ = [] := Mright.runAux_nil_out hm1
                    have hnilT : decL_end (DL_end.run []) none = true := (hdecL_nil []).2 rfl
                    have h1 : (E.toL q₀).stepCfg [] (.normal q, Fin.last 1) =
                        some (.normal q_ret, Fin.last 1, []) := by
                      have h0 := E.stepCfg_right q₀ [] q
                      dsimp only [E, List.length_nil] at h0
                      rw [h0, hdr]; dsimp only; rw [hfind]; simp only [hnilT, ↓reduceIte]
                    have ⟨hs, ha⟩ := hstep_fwd h1 hst2 haux2
                    exact ⟨m2 + 1, res2, hs, ha, by rw [hout', hout1, List.nil_append, hev2]⟩
                  · have hlen_pos : 0 < w.length := List.length_pos_iff.2 hwnil
                    have hnilF : decL_end (DL_end.run w) none = false :=
                      Bool.eq_false_iff.2 fun ht => hwnil ((hdecL_nil w).1 ht)
                    let jlast : Fin w.length := ⟨w.length - 1, by omega⟩
                    have hml := hml_last w hlen_pos
                    have hmr := hmr_last w hlen_pos
                    have h1 : (E.toL q₀).stepCfg w (.normal q, Fin.last (w.length + 1)) =
                        some (.emitRight callee q_ret, ⟨jlast.1 + 1, by omega⟩, []) := by
                      rw [E.stepCfg_right]; dsimp only [E]; rw [hdr]; dsimp only
                      rw [hfind]
                      simp only [hnilF, Bool.false_eq_true, ↓reduceIte, hml, Option.map_some]; rfl
                    have h2 : (E.toL q₀).stepCfg w
                        (.emitRight callee q_ret, ⟨jlast.1 + 1, by omega⟩) =
                        some (.normal q_ret, Fin.last (w.length + 1),
                          [(.pushRight (eQ callee), jlast)]) := by
                      rw [E.stepCfg_emitRight, hmr]; rfl
                    have ⟨hs2, ha2⟩ := hstep_fwd h2 hst2 haux2
                    have ⟨hs1, ha1⟩ := hstep_fwd h1 hs2 ha2
                    refine ⟨m2 + 2, (.pushRight (eQ callee), jlast) :: res2, hs1, ha1, ?_⟩
                    rw [heval_cons, hev2, hout']
                    simp [g, Equiv.symm_apply_apply, unmark_markAt,
                      hfRight_eq callee w m1 (.inr (.inl q_ret)) out₁ hm1]
    -- Backward outer simulation by strong induction on `m`
    have houter_bwd : ∀ (q₀ : Q) (w : List Γ) (m : ℕ) (q q_f : Q) (p : Fin (w.length + 2)),
        (E.toL q₀).runState w m (.normal q, p) = some (.haltIn q_f) →
        ∃ n out, M.runAux w n ⟨q, [], p⟩ = some (q_f, out) := by
      intro q₀ w m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro q q_f p hst
        cases m with
        | zero => simp [Lookahead2DFT.runState_zero] at hst
        | succ m =>
          by_cases hp0 : p.1 = 0
          · have h0 : p = 0 := Fin.ext hp0; subst h0
            have hMst := hMst_left w q
            cases hdl : M.deltaLeft 0 q (fun _ => false) with
            | halt =>
              rw [hdl] at hMst
              have h1 : (E.toL q₀).stepCfg w (.normal q, 0) = some (.haltIn q, 0, []) := by
                rw [E.stepCfg_left]; dsimp only [E]; rw [hdl]
              rw [hstep_bwd h1] at hst; have := hhaltIn_eq hst; subst this
              exact ⟨1, [], by simp [PebbleTransducer.runAux_succ, hMst]⟩
            | pop _ =>
              rw [hdl] at hMst
              have h1 : (E.toL q₀).stepCfg w (.normal q, 0) = some (.haltIn q, 0, []) := by
                rw [E.stepCfg_left]; dsimp only [E]; rw [hdl]
              rw [hstep_bwd h1] at hst; have := hhaltIn_eq hst; subst this
              exact ⟨1, [], by simp [PebbleTransducer.runAux_succ, hMst]⟩
            | move q' dir =>
              rw [hdl] at hMst; dsimp only at hMst
              cases dir with
              | left =>
                have h1 : (E.toL q₀).stepCfg w (.normal q, 0) =
                    some (.haltIn q, 0, []) := by
                  rw [E.stepCfg_left]; dsimp only [E]; rw [hdl]
                rw [hstep_bwd h1] at hst; have := hhaltIn_eq hst; subst this
                exact ⟨1, [], by simp [PebbleTransducer.runAux_succ, hMst, movePos_eq]⟩
              | stay =>
                have h1 : (E.toL q₀).stepCfg w (.normal q, 0) =
                    some (.normal q', 0, []) := by
                  rw [E.stepCfg_left]; dsimp only [E]; rw [hdl]
                rw [hstep_bwd h1] at hst
                obtain ⟨n, out, hn⟩ := ih m (Nat.lt_succ_self m) q' q_f 0 hst
                rw [movePos_stay] at hMst; simp only [Option.map_some] at hMst
                exact ⟨n + 1, out, by
                  rw [PebbleTransducer.runAux_succ, hMst]; dsimp only; rw [hn]; rfl⟩
              | right =>
                have hlt : (0 : Fin (w.length + 2)).1 + 1 < w.length + 2 := by simp
                have h1 : (E.toL q₀).stepCfg w (.normal q, 0) =
                    some (.normal q', ⟨1, hlt⟩, []) := by
                  rw [E.stepCfg_left]; dsimp only [E]; rw [hdl]; dsimp only
                  rw [movePos_right_of_lt hlt]; rfl
                rw [hstep_bwd h1] at hst
                obtain ⟨n, out, hn⟩ := ih m (Nat.lt_succ_self m) q' q_f ⟨1, hlt⟩ hst
                rw [movePos_right_of_lt hlt] at hMst
                simp only [Option.map_some, Fin.val_zero, zero_add] at hMst
                exact ⟨n + 1, out, by
                  rw [PebbleTransducer.runAux_succ, hMst]; dsimp only; rw [hn]; rfl⟩
            | push callee =>
              rw [hdl] at hMst; dsimp only at hMst
              cases hf : findOutcome (fun r => decR_end (DR_end.run w.reverse)
                  (some (callee, r))) with
              | none =>
                have h1 : (E.toL q₀).stepCfg w (.normal q, 0) = some (.loop, 0, []) := by
                  rw [E.stepCfg_left]; dsimp only [E]; rw [hdl]; dsimp only; rw [hf]
                rw [hstep_bwd h1, hloop_never] at hst; cases hst
              | some r =>
                rcases (hdecR_some w callee r).1 (findOutcome_spec _ r hf) with ⟨m1, out1, hm1⟩
                cases r with
                | inr q_halt =>
                  have hqh : q_halt = q_f := by
                    by_cases hnil : decR_end (DR_end.run w.reverse) none = true
                    · have h1 : (E.toL q₀).stepCfg w (.normal q, 0) =
                          some (.haltIn q_halt, 0, []) := by
                        rw [E.stepCfg_left]; dsimp only [E]; rw [hdl]; dsimp only
                        rw [hf]; simp only [hnil, ↓reduceIte]
                      rw [hstep_bwd h1] at hst; exact hhaltIn_eq hst
                    · have hne : w ≠ [] := fun hw => hnil ((hdecR_nil w).2 hw)
                      have hlen_pos : 0 < w.length := List.length_pos_iff.2 hne
                      let j0 : Fin w.length := ⟨0, hlen_pos⟩
                      have hlt : (0 : Fin (w.length + 2)).1 + 1 < w.length + 2 := by simp
                      have h1 : (E.toL q₀).stepCfg w (.normal q, 0) =
                          some (.emitLeftHalt callee q_halt,
                            ⟨j0.1 + 1, by have := j0.2; omega⟩, []) := by
                        rw [E.stepCfg_left]; dsimp only [E]; rw [hdl]; dsimp only
                        rw [hf]
                        simp only [Bool.eq_false_iff.2 hnil, Bool.false_eq_true, ↓reduceIte,
                          movePos_right_of_lt hlt, Option.map_some]; rfl
                      rw [hstep_bwd h1] at hst
                      cases m with
                      | zero => simp [Lookahead2DFT.runState_zero] at hst
                      | succ m' =>
                        rw [hstep_bwd (E.stepCfg_emitLeftHalt q₀ w callee q_halt j0)] at hst
                        exact hhaltIn_eq hst
                  subst hqh
                  obtain ⟨n, hn⟩ := hL_bwd w hm1
                  exact ⟨n + 1, out1, by
                    rw [PebbleTransducer.runAux_succ, hMst]; dsimp only; rw [hn]; rfl⟩
                | inl q_ret =>
                  have hret_run : ∃ m2 < m + 1,
                      (E.toL q₀).runState w m2 (.normal q_ret, 0) = some (.haltIn q_f) := by
                    by_cases hnil : decR_end (DR_end.run w.reverse) none = true
                    · have h1 : (E.toL q₀).stepCfg w (.normal q, 0) =
                          some (.normal q_ret, 0, []) := by
                        rw [E.stepCfg_left]; dsimp only [E]; rw [hdl]; dsimp only
                        rw [hf]; simp only [hnil, ↓reduceIte]
                      rw [hstep_bwd h1] at hst; exact ⟨m, Nat.lt_succ_self m, hst⟩
                    · have hne : w ≠ [] := fun hw => hnil ((hdecR_nil w).2 hw)
                      have hlen_pos : 0 < w.length := List.length_pos_iff.2 hne
                      let j0 : Fin w.length := ⟨0, hlen_pos⟩
                      have hlt : (0 : Fin (w.length + 2)).1 + 1 < w.length + 2 := by simp
                      have h1 : (E.toL q₀).stepCfg w (.normal q, 0) =
                          some (.emitLeft callee q_ret,
                            ⟨j0.1 + 1, by have := j0.2; omega⟩, []) := by
                        rw [E.stepCfg_left]; dsimp only [E]; rw [hdl]; dsimp only
                        rw [hf]
                        simp only [Bool.eq_false_iff.2 hnil, Bool.false_eq_true, ↓reduceIte,
                          movePos_right_of_lt hlt, Option.map_some]; rfl
                      rw [hstep_bwd h1] at hst
                      cases m with
                      | zero => simp [Lookahead2DFT.runState_zero] at hst
                      | succ m' =>
                        have hml : movePos (⟨j0.1 + 1, by have := j0.2; omega⟩ : Fin (w.length + 2))
                            .left = some 0 := by simp [movePos_eq, j0]
                        have h2 : (E.toL q₀).stepCfg w
                            (.emitLeft callee q_ret, ⟨j0.1 + 1, by have := j0.2; omega⟩) =
                            some (.normal q_ret, 0, [(.pushLeft (eQ callee), j0)]) := by
                          rw [E.stepCfg_emitLeft, hml]; rfl
                        rw [hstep_bwd h2] at hst; exact ⟨m', by omega, hst⟩
                  rcases hret_run with ⟨m2, hm2, hst2⟩
                  obtain ⟨n₂, out₂, hn₂⟩ := ih m2 hm2 q_ret q_f 0 hst2
                  obtain ⟨n, hn⟩ := hL_bwd w hm1 n₂ q_f out₂ hn₂
                  exact ⟨n + 1, out1 ++ out₂, by
                    rw [PebbleTransducer.runAux_succ, hMst]; dsimp only; rw [hn]; rfl⟩
          · by_cases hp1 : p.1 ≤ w.length
            · let j : Fin w.length := ⟨p.1 - 1, by omega⟩
              have hpeq : p = ⟨j.1 + 1, by omega⟩ := Fin.ext (by simp [j]; omega)
              rw [hpeq] at hst ⊢; have hMst := hMst_sym w q j
              cases hds : M.deltaSym 0 q w[j] (fun _ => false) with
              | halt =>
                rw [hds] at hMst
                have h1 : (E.toL q₀).stepCfg w (.normal q, ⟨j.1 + 1, by omega⟩) =
                    some (.haltIn q, ⟨j.1 + 1, by omega⟩, []) := by
                  rw [E.stepCfg_sym]; dsimp only [E]; rw [hds]
                rw [hstep_bwd h1] at hst; have := hhaltIn_eq hst; subst this
                exact ⟨1, [], by simp [PebbleTransducer.runAux_succ, hMst]⟩
              | pop _ =>
                rw [hds] at hMst
                have h1 : (E.toL q₀).stepCfg w (.normal q, ⟨j.1 + 1, by omega⟩) =
                    some (.haltIn q, ⟨j.1 + 1, by omega⟩, []) := by
                  rw [E.stepCfg_sym]; dsimp only [E]; rw [hds]
                rw [hstep_bwd h1] at hst; have := hhaltIn_eq hst; subst this
                exact ⟨1, [], by simp [PebbleTransducer.runAux_succ, hMst]⟩
              | move q' dir out0 =>
                rw [hds] at hMst; dsimp only at hMst
                rcases hms_mid w j dir with ⟨p', hp'⟩
                have h1 : (E.toL q₀).stepCfg w (.normal q, ⟨j.1 + 1, by omega⟩) =
                    some (.normal q', p', [(.sym (eQ q) (eΓ w[j]), j)]) := by
                  rw [E.stepCfg_sym]; dsimp only [E]; rw [hds]; dsimp only; rw [hp']; rfl
                rw [hstep_bwd h1] at hst
                obtain ⟨n, out, hn⟩ := ih m (Nat.lt_succ_self m) q' q_f p' hst
                rw [hp'] at hMst; simp only [Option.map_some] at hMst
                exact ⟨n + 1, out0 ++ out, by
                  rw [PebbleTransducer.runAux_succ, hMst]; dsimp only; rw [hn]; rfl⟩
              | push callee =>
                rw [hds] at hMst; dsimp only at hMst
                cases hf : findOutcome (fun r => decMid (DL_mid.run (w.take j.1)) w[j]
                    (DR_mid.run (w.drop (j.1 + 1)).reverse) (callee, r)) with
                | none =>
                  have h1 : (E.toL q₀).stepCfg w (.normal q, ⟨j.1 + 1, by omega⟩) =
                      some (.loop, ⟨j.1 + 1, by omega⟩, []) := by
                    rw [E.stepCfg_sym]; dsimp only [E]; rw [hds]; dsimp only; rw [hf]
                  rw [hstep_bwd h1, hloop_never] at hst; cases hst
                | some r =>
                  rcases (hdecMid w j (callee, r)).1 (findOutcome_spec _ r hf) with ⟨m1, out1, hm1⟩
                  cases r with
                  | inr q_halt =>
                    have h1 : (E.toL q₀).stepCfg w (.normal q, ⟨j.1 + 1, by omega⟩) =
                        some (.haltIn q_halt, ⟨j.1 + 1, by omega⟩,
                          [(.pushMid (eQ callee), j)]) := by
                      rw [E.stepCfg_sym]; dsimp only [E]; rw [hds]; dsimp only; rw [hf]
                    rw [hstep_bwd h1] at hst; have := hhaltIn_eq hst; subst this
                    obtain ⟨n, hn⟩ := hM_bwd w j hm1
                    exact ⟨n + 1, out1, by
                      rw [PebbleTransducer.runAux_succ, hMst]; dsimp only; rw [hn]; rfl⟩
                  | inl q_ret =>
                    have h1 : (E.toL q₀).stepCfg w (.normal q, ⟨j.1 + 1, by omega⟩) =
                        some (.normal q_ret, ⟨j.1 + 1, by omega⟩,
                          [(.pushMid (eQ callee), j)]) := by
                      rw [E.stepCfg_sym]; dsimp only [E]; rw [hds]; dsimp only; rw [hf]
                    rw [hstep_bwd h1] at hst
                    obtain ⟨n₂, out₂, hn₂⟩ :=
                      ih m (Nat.lt_succ_self m) q_ret q_f ⟨j.1 + 1, by omega⟩ hst
                    obtain ⟨n, hn⟩ := hM_bwd w j hm1 n₂ q_f out₂ hn₂
                    exact ⟨n + 1, out1 ++ out₂, by
                      rw [PebbleTransducer.runAux_succ, hMst]; dsimp only; rw [hn]; rfl⟩
            · have hlast : p = Fin.last (w.length + 1) :=
                Fin.ext (by simp only [Fin.val_last]; omega)
              subst hlast; have hMst := hMst_right w q
              cases hdr : M.deltaRight 0 q (fun _ => false) with
              | halt =>
                rw [hdr] at hMst
                have h1 : (E.toL q₀).stepCfg w (.normal q, Fin.last (w.length + 1)) =
                    some (.haltIn q, Fin.last (w.length + 1), []) := by
                  rw [E.stepCfg_right]; dsimp only [E]; rw [hdr]
                rw [hstep_bwd h1] at hst; have := hhaltIn_eq hst; subst this
                exact ⟨1, [], by simp [PebbleTransducer.runAux_succ, hMst]⟩
              | pop _ =>
                rw [hdr] at hMst
                have h1 : (E.toL q₀).stepCfg w (.normal q, Fin.last (w.length + 1)) =
                    some (.haltIn q, Fin.last (w.length + 1), []) := by
                  rw [E.stepCfg_right]; dsimp only [E]; rw [hdr]
                rw [hstep_bwd h1] at hst; have := hhaltIn_eq hst; subst this
                exact ⟨1, [], by simp [PebbleTransducer.runAux_succ, hMst]⟩
              | move q' dir =>
                rw [hdr] at hMst; dsimp only at hMst
                cases dir with
                | right =>
                  have h1 : (E.toL q₀).stepCfg w (.normal q, Fin.last (w.length + 1)) =
                      some (.haltIn q, Fin.last (w.length + 1), []) := by
                    rw [E.stepCfg_right]; dsimp only [E]; rw [hdr]
                  rw [hstep_bwd h1] at hst; have := hhaltIn_eq hst; subst this
                  have hmn : movePos (Fin.last (w.length + 1)) .right = none := by
                    rw [movePos_eq]; simp
                  exact ⟨1, [], by simp [PebbleTransducer.runAux_succ, hMst, hmn]⟩
                | stay =>
                  have h1 : (E.toL q₀).stepCfg w (.normal q, Fin.last (w.length + 1)) =
                      some (.normal q', Fin.last (w.length + 1), []) := by
                    rw [E.stepCfg_right]; dsimp only [E]; rw [hdr]
                  rw [hstep_bwd h1] at hst
                  obtain ⟨n, out, hn⟩ :=
                    ih m (Nat.lt_succ_self m) q' q_f (Fin.last (w.length + 1)) hst
                  rw [movePos_stay] at hMst; simp only [Option.map_some] at hMst
                  exact ⟨n + 1, out, by
                    rw [PebbleTransducer.runAux_succ, hMst]; dsimp only; rw [hn]; rfl⟩
                | left =>
                  have hml : movePos (Fin.last (w.length + 1)) .left =
                      some ⟨w.length, by omega⟩ := by simp [movePos_eq]
                  have h1 : (E.toL q₀).stepCfg w (.normal q, Fin.last (w.length + 1)) =
                      some (.normal q', ⟨w.length, by omega⟩, []) := by
                    rw [E.stepCfg_right]; dsimp only [E]; rw [hdr]; dsimp only; rw [hml]; rfl
                  rw [hstep_bwd h1] at hst
                  obtain ⟨n, out, hn⟩ := ih m (Nat.lt_succ_self m) q' q_f ⟨w.length, by omega⟩ hst
                  rw [hml] at hMst; simp only [Option.map_some] at hMst
                  exact ⟨n + 1, out, by
                    rw [PebbleTransducer.runAux_succ, hMst]; dsimp only; rw [hn]; rfl⟩
              | push callee =>
                rw [hdr] at hMst; dsimp only at hMst
                cases hf : findOutcome (fun r => decL_end (DL_end.run w) (some (callee, r))) with
                | none =>
                  have h1 : (E.toL q₀).stepCfg w (.normal q, Fin.last (w.length + 1)) =
                      some (.loop, Fin.last (w.length + 1), []) := by
                    rw [E.stepCfg_right]; dsimp only [E]; rw [hdr]; dsimp only; rw [hf]
                  rw [hstep_bwd h1, hloop_never] at hst; cases hst
                | some r =>
                  rcases (hdecL_some w callee r).1 (findOutcome_spec _ r hf) with ⟨m1, out1, hm1⟩
                  cases r with
                  | inr q_halt =>
                    have hqh : q_halt = q_f := by
                      by_cases hnil : decL_end (DL_end.run w) none = true
                      · have h1 : (E.toL q₀).stepCfg w (.normal q, Fin.last (w.length + 1)) =
                            some (.haltIn q_halt, Fin.last (w.length + 1), []) := by
                          rw [E.stepCfg_right]; dsimp only [E]; rw [hdr]; dsimp only
                          rw [hf]; simp only [hnil, ↓reduceIte]
                        rw [hstep_bwd h1] at hst; exact hhaltIn_eq hst
                      · have hne : w ≠ [] := fun hw => hnil ((hdecL_nil w).2 hw)
                        have hlen_pos : 0 < w.length := List.length_pos_iff.2 hne
                        let jlast : Fin w.length := ⟨w.length - 1, by omega⟩
                        have hml := hml_last w hlen_pos
                        have h1 : (E.toL q₀).stepCfg w (.normal q, Fin.last (w.length + 1)) =
                            some (.emitRightHalt callee q_halt, ⟨jlast.1 + 1, by omega⟩, []) := by
                          rw [E.stepCfg_right]; dsimp only [E]; rw [hdr]; dsimp only
                          rw [hf]
                          simp only [Bool.eq_false_iff.2 hnil, Bool.false_eq_true, ↓reduceIte, hml,
                            Option.map_some]; rfl
                        rw [hstep_bwd h1] at hst
                        cases m with
                        | zero => simp [Lookahead2DFT.runState_zero] at hst
                        | succ m' =>
                          rw [hstep_bwd (E.stepCfg_emitRightHalt q₀ w callee q_halt jlast)] at hst
                          exact hhaltIn_eq hst
                    subst hqh
                    obtain ⟨n, hn⟩ := hR_bwd w hm1
                    exact ⟨n + 1, out1, by
                      rw [PebbleTransducer.runAux_succ, hMst]; dsimp only; rw [hn]; rfl⟩
                  | inl q_ret =>
                    have hret_run : ∃ m2 < m + 1,
                        (E.toL q₀).runState w m2 (.normal q_ret, Fin.last (w.length + 1)) =
                          some (.haltIn q_f) := by
                      by_cases hnil : decL_end (DL_end.run w) none = true
                      · have h1 : (E.toL q₀).stepCfg w (.normal q, Fin.last (w.length + 1)) =
                            some (.normal q_ret, Fin.last (w.length + 1), []) := by
                          rw [E.stepCfg_right]; dsimp only [E]; rw [hdr]; dsimp only
                          rw [hf]; simp only [hnil, ↓reduceIte]
                        rw [hstep_bwd h1] at hst; exact ⟨m, Nat.lt_succ_self m, hst⟩
                      · have hne : w ≠ [] := fun hw => hnil ((hdecL_nil w).2 hw)
                        have hlen_pos : 0 < w.length := List.length_pos_iff.2 hne
                        let jlast : Fin w.length := ⟨w.length - 1, by omega⟩
                        have hml := hml_last w hlen_pos
                        have hmr := hmr_last w hlen_pos
                        have h1 : (E.toL q₀).stepCfg w (.normal q, Fin.last (w.length + 1)) =
                            some (.emitRight callee q_ret, ⟨jlast.1 + 1, by omega⟩, []) := by
                          rw [E.stepCfg_right]; dsimp only [E]; rw [hdr]; dsimp only
                          rw [hf]
                          simp only [Bool.eq_false_iff.2 hnil, Bool.false_eq_true, ↓reduceIte, hml,
                            Option.map_some]; rfl
                        rw [hstep_bwd h1] at hst
                        cases m with
                        | zero => simp [Lookahead2DFT.runState_zero] at hst
                        | succ m' =>
                          have h2 : (E.toL q₀).stepCfg w
                              (.emitRight callee q_ret, ⟨jlast.1 + 1, by omega⟩) =
                              some (.normal q_ret, Fin.last (w.length + 1),
                                [(.pushRight (eQ callee), jlast)]) := by
                            rw [E.stepCfg_emitRight, hmr]; rfl
                          rw [hstep_bwd h2] at hst; exact ⟨m', by omega, hst⟩
                    rcases hret_run with ⟨m2, hm2, hst2⟩
                    obtain ⟨n₂, out₂, hn₂⟩ :=
                      ih m2 hm2 q_ret q_f (Fin.last (w.length + 1)) hst2
                    obtain ⟨n, hn⟩ := hR_bwd w hm1 n₂ q_f out₂ hn₂
                    exact ⟨n + 1, out1 ++ out₂, by
                      rw [PebbleTransducer.runAux_succ, hMst]; dsimp only; rw [hn]; rfl⟩
    refine ⟨fun q₀ q_f => ?_, fun q₀ => ?_⟩
    · have heq : (show Language Γ from { w | M.HaltsInFrom q₀ w q_f }) =
          (show Language Γ from { w | (E.toL q₀).HaltsIn w (.haltIn q_f) }) := by
        ext w
        change (∃ n out, M.runAux w n ⟨q₀, [], 0⟩ = some (q_f, out)) ↔
          (∃ m, (E.toL q₀).runState w m (.normal q₀, 0) = some (.haltIn q_f))
        constructor
        · rintro ⟨n, out, h⟩
          obtain ⟨m, _, hst, _, _⟩ := houter_fwd q₀ w n q₀ q_f 0 out h
          exact ⟨m, hst⟩
        · rintro ⟨m, h⟩
          exact houter_bwd q₀ w m q₀ q_f 0 h
      rw [heq]
      exact (E.toL q₀).isRegular_haltsIn (.haltIn q_f)
    · obtain ⟨Q', _, U, hUtot, hUeq⟩ := (E.toL q₀).exists_twoWayDFT_partial
      refine ⟨pebble U.evalOrigin g,
        ⟨OuterSym nQ nΓ, inferInstance, U.evalOrigin, g,
          ⟨Q', inferInstance, U, hUtot, fun _ => rfl⟩, hg_mem, rfl⟩,
        fun w n q_f out h => ?_⟩
      obtain ⟨m, res, _, haux, hev⟩ := houter_fwd q₀ w n q₀ q_f 0 out h
      rw [pebble_eq_flatMap, hUeq w m res haux]
      exact hev

end Papers.arxiv_2301_09234

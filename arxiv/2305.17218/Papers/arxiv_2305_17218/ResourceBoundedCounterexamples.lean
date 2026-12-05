module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucius Gregory Meredith, Ben Goertzel,
   Jonathan Warrell, Adam Vandervorst, "Meta-MeTTa: an operational semantics for MeTTa",
   arXiv:2305.17218, https://arxiv.org/abs/2305.17218. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17218.ResourceBoundedToRho
public import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.Finset.Union
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.MapFold

/-!
# Refutations of Theorem 2 under Literal Unpatched §7.3.2 Clauses

This module proves that two concrete slips in the literal LaTeX formulas of §7.3.2
(`main.tex:910-968`) each falsify Theorem 2
(`S₁ ≈̇ S₂ ↔ ⟦S₁⟧_M ≈̇ ⟦S₂⟧_M`), motivating the sharp repairs recorded in `README.md`
(`## Formalization Notes`):

1. `literal_rb_no_balance_writeback_refutes_thm2`: in `main.tex:912-919`, `Query` consumes
   `(h(p), e')` from channel `c` without emitting the updated balance back to `c`. Even when a
   permissive `Output` rule accepting ANY balance on `c` is present, draining `c` blocks `Output`
   permanently and breaks Theorem 2.
2. `literal_rb_chain_wrong_channel_refutes_thm2`: in `main.tex:922`, `Chain` reads `u_{χ(p,⊥)}`
   from channel `o` instead of channel `w`, permanently blocking chaining from `w` and breaking
   Theorem 2.

## Main definitions

- `unitCostSpec`: concrete `CostSpec String String ℤ` with unit term cost and zero substitution
  cost.
- `LiteralRBProc`, `literalRBCallFree`, `literalRBQueryBody`: shared rholang helpers for §7.3.2
  counterexamples.
- `literalRBNoWritebackDefs`, `literalRBNoWritebackSys`: literal §7.3.2 `Query` without writeback.
- `literalRBChainWrongChanDefs`, `literalRBChainWrongChanSys`: literal §7.3.2 `Chain` on channel
  `o`.

## Main results

- `literal_rb_no_balance_writeback_refutes_thm2`
- `literal_rb_chain_wrong_channel_refutes_thm2`
-/

public section

namespace Papers.arxiv_2305_17218

/-- Concrete unit-cost effort-object specification on `Key = KeyHash = String`, `EO = ℤ`:
`hash := id`, every term costs `1`, and substitutions cost `0`. -/
@[expose]
def unitCostSpec : CostSpec String String ℤ where
  hash := id
  costTerm := fun _ ↦ 1
  costSubst := fun _ ↦ 0

@[simp] theorem unitCostSpec_hash (s : String) : unitCostSpec.hash s = s := rfl
@[simp] theorem unitCostSpec_costTerm (t : Term) : unitCostSpec.costTerm t = 1 := rfl
@[simp] theorem unitCostSpec_costSubst (σ : Subst) : unitCostSpec.costSubst σ = 0 := rfl

/-- Target rholang process type for the §7.3.2 counterexamples on `Key = KeyHash = String`,
`EO = ℤ`. -/
abbrev LiteralRBProc : Type :=
  RhoProc RBChan (RBGround String String ℤ) (RBState String String ℤ)

/-- Constant channel interface `i, k, w, o, c` for the §7.3.2 literal evaluators. -/
@[expose]
def literalRBCallFree (_ : RBState String String ℤ) : Finset RBChan :=
  rbNonSyncChans

/-- Body of the literal §7.3.2 `Query` branch (`main.tex:914-917`) on `a ↦ b`: reads `(= a b)` from
`k`, emits `b_{χ(p,⊥)}` on `w` and restores `(= a b)` via `new s`, without writing any updated
balance back to channel `c`. -/
@[expose]
def literalRBQueryBody (next : RBState String String ℤ) : LiteralRBProc :=
  .new .sync
    (.par
      (Protocol.readWorker .kbReg .workReg .sync
        (.inl (.unsigned (Term.eqTerm (.str "a") (.str "b"))),
          .inl (.signed (.str "b") "alice" none)))
      (Protocol.readJoin .kbReg .sync 1 (.call next)))

/-- Literal unpatched §7.3.2 evaluator (`main.tex:912-919`) pairing the literal `Query` branch
(which consumes `(h(p), 10)` from `c` without writing back the updated balance) with a permissive
`Output` branch (which accepts ANY balance on `c` alongside `b_{χ(p,⊥)}` on `w`). -/
@[expose]
def literalRBNoWritebackDefs (S : RBState String String ℤ) : LiteralRBProc :=
  .choice
    [ ([(.inReg, some (.ground (.inl (.signed (.str "a") "alice" (some 0))))),
        (.eosReg, some (.ground (.inr ("alice", 10))))],
       .ite true (literalRBQueryBody S)
         (Protocol.groundParSends
           [(.inReg, .inl (.signed (.str "a") "alice" (some 0))),
            (.eosReg, .inr ("alice", 10))])),
      ([(.workReg, some (.ground (.inl (.signed (.str "b") "alice" none)))),
        (.eosReg, none)],
       .ite true
         (.par (.send .outReg (.ground (.inl (.unsigned (.str "b"))))) (.call S))
         (.send .workReg (.ground (.inl (.signed (.str "b") "alice" none))))) ]

/-- Target rholang barbed system using `literalRBNoWritebackDefs`. -/
@[expose]
def literalRBNoWritebackSys : BarbedSystem LiteralRBProc (RBBarb String ℤ) :=
  RhoProc.rhoBarbedSystem literalRBNoWritebackDefs literalRBCallFree
    (fun μ ↦ ((rbBarbToSend (KeyHash := String) μ).1,
      .ground (rbBarbToSend (KeyHash := String) μ).2))

/-- Literal unpatched §7.3.2 evaluator (`main.tex:922`) pairing the literal `Chain` clause (which
reads `a_{χ(p,⊥)}` from channel `o` instead of channel `w`) with the faithful `Output` branch on
`b_{χ(p,⊥)}` (`w` and `c`). -/
@[expose]
def literalRBChainWrongChanDefs (S : RBState String String ℤ) : LiteralRBProc :=
  .choice
    [ ([(.outReg, some (.ground (.inl (.signed (.str "a") "alice" none)))),
        (.eosReg, some (.ground (.inr ("alice", 10))))],
       .ite true
         (.par (.send .eosReg (.ground (.inr ("alice", 9)))) (literalRBQueryBody S))
         (Protocol.groundParSends
           [(.inReg, .inl (.signed (.str "a") "alice" none)),
            (.eosReg, .inr ("alice", 10))])),
      ([(.workReg, some (.ground (.inl (.signed (.str "b") "alice" none)))),
        (.eosReg, some (.ground (.inr ("alice", 9))))],
       .ite true
         (.par (.send .eosReg (.ground (.inr ("alice", 8))))
           (.par (.send .outReg (.ground (.inl (.unsigned (.str "b"))))) (.call S)))
         (Protocol.groundParSends
           [(.workReg, .inl (.signed (.str "b") "alice" none)),
            (.eosReg, .inr ("alice", 9))])) ]

/-- Target rholang barbed system using `literalRBChainWrongChanDefs`. -/
@[expose]
def literalRBChainWrongChanSys : BarbedSystem LiteralRBProc (RBBarb String ℤ) :=
  RhoProc.rhoBarbedSystem literalRBChainWrongChanDefs literalRBCallFree
    (fun μ ↦ ((rbBarbToSend (KeyHash := String) μ).1,
      .ground (rbBarbToSend (KeyHash := String) μ).2))

private abbrev AllAtoms {Chan Z ProcId : Type*} (P : RhoProc Chan Z ProcId → Prop)
    (v : Multiset (RhoProc Chan Z ProcId) × Multiset (Multiset (RhoProc Chan Z ProcId))) : Prop :=
  (∀ a ∈ v.1, P a) ∧ (∀ B ∈ v.2, ∀ a ∈ B, P a)

private theorem allAtoms_bindSync {Chan Z ProcId : Type*} [DecidableEq Chan]
    {callFree : ProcId → Finset Chan} {s : Chan} {P : RhoProc Chan Z ProcId → Prop}
    {M : Multiset (RhoProc Chan Z ProcId)} {S : Multiset (Multiset (RhoProc Chan Z ProcId))}
    (hM : ∀ a ∈ M, P a) (hS : ∀ B ∈ S, ∀ a ∈ B, P a) :
    AllAtoms P (RhoProc.bindSync callFree s (M, S)) := by
  refine ⟨fun a ha ↦ hM a (RhoProc.bindSync_mem_fst ha), fun B hB a ha ↦ ?_⟩
  rcases RhoProc.bindSync_mem_snd hB ha with h1 | ⟨B', hB', ha'⟩
  · exact hM a h1
  · exact hS B' hB' a ha'

private theorem allAtoms_of_scopeStep {Chan Z ProcId : Type*} [DecidableEq Chan]
    {defs : ProcId → RhoProc Chan Z ProcId} {callFree : ProcId → Finset Chan} {s : Chan}
    {P : RhoProc Chan Z ProcId → Prop}
    (hstep : ∀ lhs rhs, RhoProc.BaseStep defs lhs rhs →
      (∀ a ∈ lhs, P a) → AllAtoms P (RhoProc.scopeView callFree s rhs))
    {v₁ v₂ : Multiset (RhoProc Chan Z ProcId) × Multiset (Multiset (RhoProc Chan Z ProcId))}
    (hsc : RhoProc.ScopeStep defs callFree s v₁ v₂)
    (hv₁ : AllAtoms P v₁) : AllAtoms P v₂ := by
  cases hsc with
  | @free lhs rhs F_rem S_rem hb =>
      have hlhs : ∀ a ∈ lhs, P a := fun a ha ↦ hv₁.1 a (Multiset.mem_add.mpr (Or.inl ha))
      have hrhs := hstep lhs rhs hb hlhs
      refine ⟨fun a ha ↦ ?_, fun B hB a ha ↦ ?_⟩
      · rcases Multiset.mem_add.mp ha with h1 | h2
        · exact hrhs.1 a h1
        · exact hv₁.1 a (Multiset.mem_add.mpr (Or.inr h2))
      · rcases Multiset.mem_add.mp hB with h1 | h2
        · exact hrhs.2 B h1 a ha
        · exact hv₁.2 B h2 a ha
  | @inScope lhs rhs B F_used M_rem F_rem S_rem hb _ _ hEq =>
      have hBF : ∀ a ∈ B + F_used, P a := by
        intro a ha
        rcases Multiset.mem_add.mp ha with h1 | h2
        · exact hv₁.2 B (Multiset.mem_cons_self _ _) a h1
        · exact hv₁.1 a (Multiset.mem_add.mpr (Or.inl h2))
      have hlhs : ∀ a ∈ lhs, P a := fun a ha ↦
        hBF a (hEq ▸ Multiset.mem_add.mpr (Or.inl ha))
      have hMr : ∀ a ∈ M_rem, P a := fun a ha ↦
        hBF a (hEq ▸ Multiset.mem_add.mpr (Or.inr ha))
      have hrhs := hstep lhs rhs hb hlhs
      have hbind := allAtoms_bindSync (callFree := callFree) (s := s)
        (fun a ha ↦ (Multiset.mem_add.mp ha).elim (hMr a) (hrhs.1 a)) hrhs.2
      refine ⟨fun a ha ↦ ?_, fun B' hB' a ha ↦ ?_⟩
      · rcases Multiset.mem_add.mp ha with h1 | h2
        · exact hbind.1 a h1
        · exact hv₁.1 a (Multiset.mem_add.mpr (Or.inr h2))
      · rcases Multiset.mem_add.mp hB' with h1 | h2
        · exact hbind.2 B' h1 a ha
        · exact hv₁.2 B' (Multiset.mem_cons_of_mem h2) a ha

private theorem not_rbStep_of_empty_iw {Key KeyHash EO : Type*} [AddCommGroup EO] [LT EO]
    {cs : CostSpec Key KeyHash EO} {S S' : RBState Key KeyHash EO} {c : EO}
    (hi : S.i = 0) (hw : S.w = 0) (hst : RBStep cs S c S') : False := by
  rcases (rbStep_iff_exists_enabledRBAction cs S S').mp ⟨c, hst⟩ with ⟨act, hact, _⟩
  have hacc := hact.accounting.1
  cases hreg : act.trigReg with
  | inReg =>
      rw [hreg, hi] at hacc
      have hc := congrArg Multiset.card hacc.1
      simp at hc
  | workReg =>
      rw [hreg, hw] at hacc
      rcases hacc.2 with ⟨wRem, hwEq, _⟩
      have hc := congrArg Multiset.card hwEq
      simp at hc

private theorem rbTermContext_fill_eq_atom {K : TermContext} {t : Term} {a : Atom}
    (h : K.fill t = .atom a) : K = .hole ∧ t = .atom a := by
  cases K with
  | hole => exact ⟨rfl, h⟩
  | list _ _ _ => simp at h
  | mset _ _ _ => simp at h

private theorem str_b_ne_str_a : Term.str "b" ≠ Term.str "a" := fun h ↦ by
  injection h with h1
  injection h1 with h2
  injection h2 with h3
  exact (by decide : "b" ≠ "a") h3

private theorem rbInsensitive_b_eqab :
    rbInsensitive (Key := String) (EO := ℤ) (Term.str "b")
      ({.unsigned (Term.eqTerm (.str "a") (.str "b"))} : Multiset (RBItem String ℤ)) := by
  intro t₁ u₁ hmem
  simp only [Multiset.map_singleton, RBItem.term_unsigned, Multiset.mem_singleton,
    Term.eqTerm_inj] at hmem
  rcases hmem with ⟨rfl, rfl⟩
  exact unify_str_ne (by decide)

private theorem not_eq_singleton_unsigned_of_mem_signed {t t' : Term} {p : String}
    {eo : Option ℤ} {M : Multiset (RBItem String ℤ)}
    (h : ({RBItem.unsigned t'} : Multiset (RBItem String ℤ)) = M)
    (hmem : RBItem.signed t p eo ∈ M) : False := by
  rw [← h] at hmem
  simp at hmem

private theorem rbMatch_singleton_eqab
    {ms : List (RBItem String ℤ × Term × Term × Subst)}
    {kRem : Multiset (RBItem String ℤ)} {t : Term} (hne : ms ≠ [])
    (hkEq : (ms.map Prod.fst : Multiset (RBItem String ℤ)) + kRem =
      {.unsigned (Term.eqTerm (.str "a") (.str "b"))})
    (hmatch : ∀ m ∈ ms, m.1.term = Term.eqTerm m.2.1 m.2.2.1 ∧ unify t m.2.1 = some m.2.2.2) :
    ∃ σ, ms = [(.unsigned (Term.eqTerm (.str "a") (.str "b")), .str "a", .str "b", σ)] ∧
      kRem = 0 ∧ unify t (.str "a") = some σ := by
  have hkCard := congrArg Multiset.card hkEq
  simp only [Multiset.card_add, Multiset.coe_card, List.length_map,
    Multiset.card_singleton] at hkCard
  cases ms with
  | nil => exact False.elim (hne rfl)
  | cons m rest =>
      simp only [List.length_cons] at hkCard
      have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hk0 : kRem = 0 := Multiset.card_eq_zero.mp (by omega)
      subst hrest hk0
      simp only [List.map_cons, List.map_nil, Multiset.coe_singleton, add_zero,
        Multiset.singleton_inj] at hkEq
      rcases m with ⟨kItem, t₁, u₁, σ⟩
      dsimp only at hkEq; subst hkEq
      have hm := hmatch (.unsigned (Term.eqTerm (.str "a") (.str "b")), t₁, u₁, σ) (by simp)
      dsimp only at hm
      rcases hm with ⟨hmterm, hmu⟩
      simp only [RBItem.term_unsigned, Term.eqTerm_inj] at hmterm
      rcases hmterm with ⟨rfl, rfl⟩
      exact ⟨σ, rfl, rfl, hmu⟩

private theorem rbStep_query_ab_unit {oM : Multiset (RBItem String ℤ)} {c : ℤ}
    {T : RBState String String ℤ}
    (hst : RBStep unitCostSpec
      ⟨{.signed (.str "a") "alice" (some 0)},
        {.unsigned (Term.eqTerm (.str "a") (.str "b"))}, 0, oM, {("alice", 10)}⟩ c T) :
    T = ⟨0, {.unsigned (Term.eqTerm (.str "a") (.str "b"))},
      {.signed (.str "b") "alice" none}, oM, {("alice", 9)}⟩ := by
  generalize hS :
    (⟨{.signed (.str "a") "alice" (some 0)},
      {.unsigned (Term.eqTerm (.str "a") (.str "b"))}, 0, oM, {("alice", 10)}⟩ :
      RBState String String ℤ) = S₀ at hst
  cases hst with
  | query K t' p e e' iRem ms kRem w o eosRem hne hmatch _ _ =>
      have ⟨hiEq, hkEq, hwEq, hoEq, heosEq⟩ := RBState.mk.inj hS
      have hiCard := congrArg Multiset.card hiEq
      simp only [Multiset.card_add, Multiset.card_singleton] at hiCard
      have hi0 : iRem = 0 := Multiset.card_eq_zero.mp (by omega)
      have heosCard := congrArg Multiset.card heosEq
      simp only [Multiset.card_add, Multiset.card_singleton] at heosCard
      have heos0 : eosRem = 0 := Multiset.card_eq_zero.mp (by omega)
      subst hi0 heos0 hwEq hoEq
      rw [add_zero, Multiset.singleton_inj] at hiEq heosEq
      simp only [RBItem.signed.injEq, Option.some.injEq] at hiEq
      rcases hiEq with ⟨htEq, rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := rbTermContext_fill_eq_atom htEq.symm
      simp only [Prod.mk.injEq] at heosEq
      rcases heosEq with ⟨_, rfl⟩
      obtain ⟨σ, rfl, rfl, hmu⟩ := rbMatch_singleton_eqab hne hkEq.symm hmatch
      rw [show Term.str "a" = Term.atom (.ground (.str "a")) from rfl, unify_self] at hmu
      simp only [Option.some.injEq] at hmu
      subst hmu
      simp
  | chain _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      have ⟨_, _, hwEq, _, _⟩ := RBState.mk.inj hS
      have hc := congrArg Multiset.card hwEq; simp at hc
  | transform _ _ _ _ _ iRem _ _ _ _ _ _ _ _ _ =>
      have ⟨hiEq, _, _, _, _⟩ := RBState.mk.inj hS
      have hiCard := congrArg Multiset.card hiEq
      simp only [Multiset.card_add, Multiset.card_singleton] at hiCard
      have hi0 : iRem = 0 := Multiset.card_eq_zero.mp (by omega)
      subst hi0; rw [add_zero, Multiset.singleton_inj] at hiEq
      simp at hiEq
  | addAtom1 _ _ _ _ iRem _ _ _ _ _ =>
      have ⟨hiEq, _, _, _, _⟩ := RBState.mk.inj hS
      have hiCard := congrArg Multiset.card hiEq
      simp only [Multiset.card_add, Multiset.card_singleton] at hiCard
      have hi0 : iRem = 0 := Multiset.card_eq_zero.mp (by omega)
      subst hi0; rw [add_zero, Multiset.singleton_inj] at hiEq
      simp at hiEq
  | addAtom2 t p _ _ _ _ =>
      exact False.elim (not_eq_singleton_unsigned_of_mem_signed (t := Term.addAtomTerm t) (p := p)
        (eo := none) (RBState.mk.inj hS).2.1 (by simp))
  | remAtom1 _ _ _ _ _ iRem _ _ _ _ _ _ =>
      have ⟨hiEq, _, _, _, _⟩ := RBState.mk.inj hS
      have hiCard := congrArg Multiset.card hiEq
      simp only [Multiset.card_add, Multiset.card_singleton] at hiCard
      have hi0 : iRem = 0 := Multiset.card_eq_zero.mp (by omega)
      subst hi0; rw [add_zero, Multiset.singleton_inj] at hiEq
      simp at hiEq
  | remAtom2 t _ p _ _ _ _ _ =>
      exact False.elim (not_eq_singleton_unsigned_of_mem_signed (t := Term.remAtomTerm t) (p := p)
        (eo := none) (RBState.mk.inj hS).2.1 (by simp))
  | output _ _ _ _ _ _ _ _ _ _ =>
      have ⟨_, _, hwEq, _, _⟩ := RBState.mk.inj hS
      have hc := congrArg Multiset.card hwEq; simp at hc
  | builtinIn expr _ _ _ _ _ iRem _ _ _ _ heval _ =>
      have ⟨hiEq, _, _, _, _⟩ := RBState.mk.inj hS
      have hiCard := congrArg Multiset.card hiEq
      simp only [Multiset.card_add, Multiset.card_singleton] at hiCard
      have hi0 : iRem = 0 := Multiset.card_eq_zero.mp (by omega)
      subst hi0; rw [add_zero, Multiset.singleton_inj] at hiEq
      simp only [RBItem.signed.injEq] at hiEq
      rw [← hiEq.1] at heval
      simp at heval
  | builtinWork _ _ _ _ _ _ _ _ _ _ _ _ =>
      have ⟨_, _, hwEq, _, _⟩ := RBState.mk.inj hS
      have hc := congrArg Multiset.card hwEq; simp at hc

private theorem rbStep_chain_ab_unit {oM : Multiset (RBItem String ℤ)} {c : ℤ}
    {T : RBState String String ℤ}
    (hst : RBStep unitCostSpec
      ⟨0, {.unsigned (Term.eqTerm (.str "a") (.str "b"))},
        {.signed (.str "a") "alice" none}, oM, {("alice", 10)}⟩ c T) :
    T = ⟨0, {.unsigned (Term.eqTerm (.str "a") (.str "b"))},
      {.signed (.str "b") "alice" none}, oM, {("alice", 9)}⟩ := by
  generalize hS :
    (⟨0, {.unsigned (Term.eqTerm (.str "a") (.str "b"))},
      {.signed (.str "a") "alice" none}, oM, {("alice", 10)}⟩ :
      RBState String String ℤ) = S₀ at hst
  cases hst with
  | query _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      have ⟨hiEq, _, _, _, _⟩ := RBState.mk.inj hS
      have hc := congrArg Multiset.card hiEq; simp at hc
  | chain K u p e i ms kRem wRem o eosRem hne hmatch _ _ =>
      have ⟨hiEq, hkEq, hwEq, hoEq, heosEq⟩ := RBState.mk.inj hS
      have hwCard := congrArg Multiset.card hwEq
      simp only [Multiset.card_add, Multiset.card_singleton] at hwCard
      have hw0 : wRem = 0 := Multiset.card_eq_zero.mp (by omega)
      have heosCard := congrArg Multiset.card heosEq
      simp only [Multiset.card_add, Multiset.card_singleton] at heosCard
      have heos0 : eosRem = 0 := Multiset.card_eq_zero.mp (by omega)
      subst hw0 heos0 hiEq hoEq
      rw [add_zero, Multiset.singleton_inj] at hwEq heosEq
      simp only [RBItem.signed.injEq] at hwEq
      rcases hwEq with ⟨huEq, rfl, _⟩
      obtain ⟨rfl, rfl⟩ := rbTermContext_fill_eq_atom huEq.symm
      simp only [Prod.mk.injEq] at heosEq
      rcases heosEq with ⟨_, rfl⟩
      obtain ⟨σ, rfl, rfl, hmu⟩ := rbMatch_singleton_eqab hne hkEq.symm hmatch
      rw [show Term.str "a" = Term.atom (.ground (.str "a")) from rfl, unify_self] at hmu
      simp only [Option.some.injEq] at hmu
      subst hmu
      simp
  | transform _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      have ⟨hiEq, _, _, _, _⟩ := RBState.mk.inj hS
      have hc := congrArg Multiset.card hiEq; simp at hc
  | addAtom1 _ _ _ _ _ _ _ _ _ _ =>
      have ⟨hiEq, _, _, _, _⟩ := RBState.mk.inj hS
      have hc := congrArg Multiset.card hiEq; simp at hc
  | addAtom2 t p _ _ _ _ =>
      exact False.elim (not_eq_singleton_unsigned_of_mem_signed (t := Term.addAtomTerm t) (p := p)
        (eo := none) (RBState.mk.inj hS).2.1 (by simp))
  | remAtom1 _ _ _ _ _ _ _ _ _ _ _ _ =>
      have ⟨hiEq, _, _, _, _⟩ := RBState.mk.inj hS
      have hc := congrArg Multiset.card hiEq; simp at hc
  | remAtom2 t _ p _ _ _ _ _ =>
      exact False.elim (not_eq_singleton_unsigned_of_mem_signed (t := Term.remAtomTerm t) (p := p)
        (eo := none) (RBState.mk.inj hS).2.1 (by simp))
  | output u p e i k wRem o eosRem hins _ =>
      have ⟨_, hkEq, hwEq, _, _⟩ := RBState.mk.inj hS
      have hwCard := congrArg Multiset.card hwEq
      simp only [Multiset.card_add, Multiset.card_singleton] at hwCard
      have hw0 : wRem = 0 := Multiset.card_eq_zero.mp (by omega)
      subst hw0; rw [add_zero, Multiset.singleton_inj] at hwEq
      simp only [RBItem.signed.injEq] at hwEq
      rcases hwEq with ⟨rfl, _, _⟩
      subst hkEq
      have hnone := hins (.str "a") (.str "b") (by simp)
      rw [show Term.str "a" = Term.atom (.ground (.str "a")) from rfl, unify_self] at hnone
      cases hnone
  | builtinIn _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      have ⟨hiEq, _, _, _, _⟩ := RBState.mk.inj hS
      have hc := congrArg Multiset.card hiEq; simp at hc
  | builtinWork expr _ _ _ _ _ _ wRem _ _ heval _ =>
      have ⟨_, _, hwEq, _, _⟩ := RBState.mk.inj hS
      have hwCard := congrArg Multiset.card hwEq
      simp only [Multiset.card_add, Multiset.card_singleton] at hwCard
      have hw0 : wRem = 0 := Multiset.card_eq_zero.mp (by omega)
      subst hw0; rw [add_zero, Multiset.singleton_inj] at hwEq
      simp only [RBItem.signed.injEq] at hwEq
      rw [← hwEq.1] at heval
      simp at heval

private theorem rbStep_output_b_unit {oM : Multiset (RBItem String ℤ)} {c : ℤ}
    {T : RBState String String ℤ}
    (hst : RBStep unitCostSpec
      ⟨0, {.unsigned (Term.eqTerm (.str "a") (.str "b"))},
        {.signed (.str "b") "alice" none}, oM, {("alice", 9)}⟩ c T) :
    T = ⟨0, {.unsigned (Term.eqTerm (.str "a") (.str "b"))}, 0,
      {.unsigned (.str "b")} + oM, {("alice", 8)}⟩ := by
  generalize hS :
    (⟨0, {.unsigned (Term.eqTerm (.str "a") (.str "b"))},
      {.signed (.str "b") "alice" none}, oM, {("alice", 9)}⟩ :
      RBState String String ℤ) = S₀ at hst
  cases hst with
  | query _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      have ⟨hiEq, _, _, _, _⟩ := RBState.mk.inj hS
      have hc := congrArg Multiset.card hiEq; simp at hc
  | chain K u _ _ _ ms kRem wRem _ _ hne hmatch _ _ =>
      have ⟨_, hkEq, hwEq, _, _⟩ := RBState.mk.inj hS
      have hwCard := congrArg Multiset.card hwEq
      simp only [Multiset.card_add, Multiset.card_singleton] at hwCard
      have hw0 : wRem = 0 := Multiset.card_eq_zero.mp (by omega)
      subst hw0; rw [add_zero, Multiset.singleton_inj] at hwEq
      simp only [RBItem.signed.injEq] at hwEq
      obtain ⟨rfl, rfl⟩ := rbTermContext_fill_eq_atom hwEq.1.symm
      obtain ⟨σ, _, _, hmu⟩ := rbMatch_singleton_eqab hne hkEq.symm hmatch
      have hnone : unify (Term.atom (.ground (.str "b"))) (Term.str "a") = none :=
        unify_str_ne (by decide)
      rw [hnone] at hmu
      cases hmu
  | transform _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      have ⟨hiEq, _, _, _, _⟩ := RBState.mk.inj hS
      have hc := congrArg Multiset.card hiEq; simp at hc
  | addAtom1 _ _ _ _ _ _ _ _ _ _ =>
      have ⟨hiEq, _, _, _, _⟩ := RBState.mk.inj hS
      have hc := congrArg Multiset.card hiEq; simp at hc
  | addAtom2 t p _ _ _ _ =>
      exact False.elim (not_eq_singleton_unsigned_of_mem_signed (t := Term.addAtomTerm t) (p := p)
        (eo := none) (RBState.mk.inj hS).2.1 (by simp))
  | remAtom1 _ _ _ _ _ _ _ _ _ _ _ _ =>
      have ⟨hiEq, _, _, _, _⟩ := RBState.mk.inj hS
      have hc := congrArg Multiset.card hiEq; simp at hc
  | remAtom2 t _ p _ _ _ _ _ =>
      exact False.elim (not_eq_singleton_unsigned_of_mem_signed (t := Term.remAtomTerm t) (p := p)
        (eo := none) (RBState.mk.inj hS).2.1 (by simp))
  | output u p e i k wRem o eosRem _ _ =>
      have ⟨hiEq, hkEq, hwEq, hoEq, heosEq⟩ := RBState.mk.inj hS
      have hwCard := congrArg Multiset.card hwEq
      simp only [Multiset.card_add, Multiset.card_singleton] at hwCard
      have hw0 : wRem = 0 := Multiset.card_eq_zero.mp (by omega)
      have heosCard := congrArg Multiset.card heosEq
      simp only [Multiset.card_add, Multiset.card_singleton] at heosCard
      have heos0 : eosRem = 0 := Multiset.card_eq_zero.mp (by omega)
      subst hw0 heos0 hiEq hkEq hoEq
      rw [add_zero, Multiset.singleton_inj] at hwEq heosEq
      simp only [RBItem.signed.injEq] at hwEq
      rcases hwEq with ⟨rfl, rfl, _⟩
      simp only [Prod.mk.injEq] at heosEq
      rcases heosEq with ⟨_, rfl⟩
      simp
  | builtinIn _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      have ⟨hiEq, _, _, _, _⟩ := RBState.mk.inj hS
      have hc := congrArg Multiset.card hiEq; simp at hc
  | builtinWork expr _ _ _ _ _ _ wRem _ _ heval _ =>
      have ⟨_, _, hwEq, _, _⟩ := RBState.mk.inj hS
      have hwCard := congrArg Multiset.card hwEq
      simp only [Multiset.card_add, Multiset.card_singleton] at hwCard
      have hw0 : wRem = 0 := Multiset.card_eq_zero.mp (by omega)
      subst hw0; rw [add_zero, Multiset.singleton_inj] at hwEq
      simp only [RBItem.signed.injEq] at hwEq
      rw [← hwEq.1] at heval
      simp at heval

/-- Shared three-state bisimulation constructor used by both §7.3.2 counterexamples. -/
private theorem rbBisim_three_step {S₁ S₂ S₁' S₂' S₁'' S₂'' : RBState String String ℤ}
    {outItem : RBItem String ℤ}
    (hi12 : S₁.i = S₂.i) (hw12 : S₁.w = S₂.w) (ho1 : S₁.o = 0) (ho2 : S₂.o = {outItem})
    (hi12' : S₁'.i = S₂'.i) (hw12' : S₁'.w = S₂'.w) (ho1' : S₁'.o = 0) (ho2' : S₂'.o = {outItem})
    (hi1'' : S₁''.i = 0) (hw1'' : S₁''.w = 0) (ho1'' : S₁''.o = {outItem})
    (hi2'' : S₂''.i = 0) (hw2'' : S₂''.w = 0) (ho2'' : S₂''.o = {outItem} + {outItem})
    (hs1 : (rbBarbedSystem unitCostSpec).Step S₁ S₁')
    (hs2 : (rbBarbedSystem unitCostSpec).Step S₂ S₂')
    (ht1 : (rbBarbedSystem unitCostSpec).Step S₁' S₁'')
    (ht2 : (rbBarbedSystem unitCostSpec).Step S₂' S₂'')
    (hdet1 : ∀ T, (rbBarbedSystem unitCostSpec).Step S₁ T → T = S₁')
    (hdet2 : ∀ T, (rbBarbedSystem unitCostSpec).Step S₂ T → T = S₂')
    (hdet1' : ∀ T, (rbBarbedSystem unitCostSpec).Step S₁' T → T = S₁'')
    (hdet2' : ∀ T, (rbBarbedSystem unitCostSpec).Step S₂' T → T = S₂'') :
    HomWeakBarbedBisimilar (rbBarbedSystem unitCostSpec) S₁ S₂ := by
  refine ⟨fun x y ↦ (x = S₁ ∧ y = S₂) ∨ (x = S₁' ∧ y = S₂') ∨ (x = S₁'' ∧ y = S₂''),
    Or.inl ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro x y hR μ hμ
    rcases hR with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [hx] at hμ; rw [hy]
      cases μ with
      | inReg t =>
          exact ⟨S₂, (rbBarbedSystem unitCostSpec).weakStep_refl _,
            by simpa [← hi12] using hμ⟩
      | workReg t =>
          exact ⟨S₂, (rbBarbedSystem unitCostSpec).weakStep_refl _,
            by simpa [← hw12] using hμ⟩
      | outReg t =>
          simp [ho1] at hμ
    · rw [hx] at hμ; rw [hy]
      cases μ with
      | inReg t =>
          exact ⟨S₂', (rbBarbedSystem unitCostSpec).weakStep_refl _,
            by simpa [← hi12'] using hμ⟩
      | workReg t =>
          exact ⟨S₂', (rbBarbedSystem unitCostSpec).weakStep_refl _,
            by simpa [← hw12'] using hμ⟩
      | outReg t =>
          simp [ho1'] at hμ
    · rw [hx] at hμ; rw [hy]
      cases μ with
      | inReg t => simp [hi1''] at hμ
      | workReg t => simp [hw1''] at hμ
      | outReg t =>
          simp only [rbBarbedSystem_barb_iff, rbBarb_outReg, ho1'',
            Multiset.mem_singleton] at hμ
          subst hμ
          exact ⟨S₂'', (rbBarbedSystem unitCostSpec).weakStep_refl _, by simp [ho2'']⟩
  · intro x y hR μ hμ
    rcases hR with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [hy] at hμ; rw [hx]
      cases μ with
      | inReg t =>
          exact ⟨S₁, (rbBarbedSystem unitCostSpec).weakStep_refl _,
            by simpa [hi12] using hμ⟩
      | workReg t =>
          exact ⟨S₁, (rbBarbedSystem unitCostSpec).weakStep_refl _,
            by simpa [hw12] using hμ⟩
      | outReg t =>
          simp only [rbBarbedSystem_barb_iff, rbBarb_outReg, ho2,
            Multiset.mem_singleton] at hμ
          subst hμ
          exact ⟨S₁'',
            BarbedSystem.weakStep_trans (BarbedSystem.weakStep_single hs1)
              (BarbedSystem.weakStep_single ht1),
            by simp [ho1'']⟩
    · rw [hy] at hμ; rw [hx]
      cases μ with
      | inReg t =>
          exact ⟨S₁', (rbBarbedSystem unitCostSpec).weakStep_refl _,
            by simpa [hi12'] using hμ⟩
      | workReg t =>
          exact ⟨S₁', (rbBarbedSystem unitCostSpec).weakStep_refl _,
            by simpa [hw12'] using hμ⟩
      | outReg t =>
          simp only [rbBarbedSystem_barb_iff, rbBarb_outReg, ho2',
            Multiset.mem_singleton] at hμ
          subst hμ
          exact ⟨S₁'', BarbedSystem.weakStep_single ht1, by simp [ho1'']⟩
    · rw [hy] at hμ; rw [hx]
      cases μ with
      | inReg t => simp [hi2''] at hμ
      | workReg t => simp [hw2''] at hμ
      | outReg t =>
          simp only [rbBarbedSystem_barb_iff, rbBarb_outReg, ho2'', Multiset.mem_add,
            Multiset.mem_singleton] at hμ
          rcases hμ with rfl | rfl <;>
            exact ⟨S₁'', (rbBarbedSystem unitCostSpec).weakStep_refl _, by simp [ho1'']⟩
  · intro x y hR x' hst
    rcases hR with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [hx] at hst; rw [hy]
      have hx' := hdet1 x' hst
      subst hx'
      exact ⟨S₂', BarbedSystem.weakStep_single hs2, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · rw [hx] at hst; rw [hy]
      have hx' := hdet1' x' hst
      subst hx'
      exact ⟨S₂'', BarbedSystem.weakStep_single ht2, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
    · rw [hx] at hst
      rcases hst with ⟨c, hc⟩
      exact False.elim (not_rbStep_of_empty_iw hi1'' hw1'' hc)
  · intro x y hR y' hst
    rcases hR with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [hy] at hst; rw [hx]
      have hy' := hdet2 y' hst
      subst hy'
      exact ⟨S₁', BarbedSystem.weakStep_single hs1, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · rw [hy] at hst; rw [hx]
      have hy' := hdet2' y' hst
      subst hy'
      exact ⟨S₁'', BarbedSystem.weakStep_single ht1, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
    · rw [hy] at hst
      rcases hst with ⟨c, hc⟩
      exact False.elim (not_rbStep_of_empty_iw hi2'' hw2'' hc)

private def eosTenSend : LiteralRBProc :=
  .send .eosReg (.ground (.inr ("alice", 10)))

private def AtMostOne (x : LiteralRBProc) (M : Multiset LiteralRBProc) : Prop :=
  ∀ M', M = x ::ₘ M' → x ∉ M'

private theorem atMostOne_cons_of_ne {x a : LiteralRBProc} {M : Multiset LiteralRBProc}
    (hne : a ≠ x) (h : AtMostOne x M) : AtMostOne x (a ::ₘ M) := by
  intro M' hEq
  have hmem : x ∈ a ::ₘ M := hEq ▸ Multiset.mem_cons_self x M'
  rcases Multiset.mem_cons.mp hmem with hax | hxM
  · exact False.elim (hne hax.symm)
  · rcases Multiset.exists_cons_of_mem hxM with ⟨M₀, rfl⟩
    rw [Multiset.cons_swap] at hEq
    have hM' : a ::ₘ M₀ = M' := Multiset.cons_inj_right x |>.mp hEq
    subst hM'
    intro hx
    rcases Multiset.mem_cons.mp hx with hax | hx0
    · exact hne hax.symm
    · exact h M₀ rfl hx0

private theorem atMostOne_of_add_right {x : LiteralRBProc} {A B : Multiset LiteralRBProc}
    (h : AtMostOne x (A + B)) : AtMostOne x B := by
  intro B' hB
  subst hB
  intro hx
  exact h (A + B') (by rw [Multiset.add_cons]) (Multiset.mem_add.mpr (Or.inr hx))

private theorem not_mem_right_of_atMostOne {x : LiteralRBProc} {A B : Multiset LiteralRBProc}
    (h : AtMostOne x (A + B)) (hxA : x ∈ A) : x ∉ B := by
  rcases Multiset.exists_cons_of_mem hxA with ⟨A', rfl⟩
  intro hxB
  exact h (A' + B) (Multiset.cons_add x A' B) (Multiset.mem_add.mpr (Or.inr hxB))

private def noWBPhase1 (a : LiteralRBProc) : Prop :=
  (∃ v, a = .send .inReg v) ∨
  (∃ v, a = .send .kbReg v) ∨
  a = eosTenSend ∨
  (∃ S, a = .call S) ∨
  (∃ S, a = literalRBNoWritebackDefs S)

private def noWBPhase2 (a : LiteralRBProc) : Prop :=
  (∃ v, a = .send .inReg v) ∨
  (∃ v, a = .send .kbReg v) ∨
  (∃ v, a = .send .workReg v) ∨
  (∃ v, a = .send .sync v) ∨
  (∃ S, a = .call S) ∨
  (∃ S, a = literalRBNoWritebackDefs S) ∨
  (∃ S, a = .ite true (literalRBQueryBody S)
    (Protocol.groundParSends
      [(.inReg, .inl (.signed (.str "a") "alice" (some 0))),
       (.eosReg, .inr ("alice", 10))])) ∨
  a = Protocol.readWorker .kbReg .workReg .sync
    (.inl (.unsigned (Term.eqTerm (.str "a") (.str "b"))),
      .inl (.signed (.str "b") "alice" none)) ∨
  (∃ S, a = Protocol.readJoin .kbReg .sync 1 (.call S))

private theorem closedDefs_literalRBNoWriteback :
    RhoProc.ClosedDefs literalRBNoWritebackDefs literalRBCallFree := by
  intro S x hx
  simp only [literalRBNoWritebackDefs, literalRBQueryBody, Protocol.readWorker_eq_choice,
    Protocol.readJoin_eq_choice, Protocol.groundParSends_cons, Protocol.groundParSends_nil,
    RhoProc.sendVars_succ, RhoProc.sendVars_zero, RhoProc.freeChans_choice,
    RhoProc.freeChansBranches_cons, RhoProc.freeChansBranches_nil,
    RhoProc.freeChansGuard_cons_some, RhoProc.freeChansGuard_cons_none,
    RhoProc.freeChansGuard_nil, RhoProc.freeChans_ite, RhoProc.freeChans_new,
    RhoProc.freeChans_par, RhoProc.freeChans_send, RhoProc.freeChans_ground,
    RhoProc.freeChans_var, RhoProc.freeChans_nil, RhoProc.freeChans_call,
    literalRBCallFree, mem_rbNonSyncChans_iff, List.replicate_succ, List.replicate_zero,
    Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.notMem_empty,
    or_false, false_or] at hx ⊢
  rcases hx with (((h | h) | ((⟨_, ((h | h | h) | (h | h | h))⟩) | (h | h))) |
    (((h | h) | ((h | h) | h)))) <;>
    simp_all

private theorem noOtherNew_literalRBNoWriteback (S : RBState String String ℤ) :
    RhoProc.NoOtherNew RBChan.sync (literalRBNoWritebackDefs S) := by
  have hj := Protocol.noOtherNew_readJoin RBChan.sync .kbReg 1 (cont := (.call S : LiteralRBProc))
    trivial
  simp [literalRBNoWritebackDefs, literalRBQueryBody, RhoProc.noOtherNewBranches_cons,
    RhoProc.noOtherNewGuard_cons_some, RhoProc.noOtherNew_ite, RhoProc.noOtherNew_new,
    RhoProc.noOtherNew_par, Protocol.noOtherNew_readWorker, hj]

private theorem noWBPhase2_closed_baseStep {lhs : Multiset LiteralRBProc} {rhs : LiteralRBProc}
    (hb : RhoProc.BaseStep literalRBNoWritebackDefs lhs rhs)
    (hlhs : ∀ a ∈ lhs, noWBPhase2 a) :
    AllAtoms noWBPhase2 (RhoProc.scopeView literalRBCallFree .sync rhs) := by
  cases hb with
  | callUnfold S =>
      refine ⟨fun a ha ↦ ?_,
        fun B hB ↦ by simp [literalRBNoWritebackDefs] at hB⟩
      simp only [literalRBNoWritebackDefs, RhoProc.scopeView_choice, Multiset.mem_singleton] at ha
      subst ha; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨S, rfl⟩)))))
  | iteTrue =>
      rename_i q
      have hite := hlhs (.ite true rhs q) (by simp)
      rcases hite with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨S, h⟩ | h | ⟨_, h⟩
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h
      · simp only [RhoProc.ite.injEq] at h
        rcases h with ⟨_, rfl, _⟩
        set wP : LiteralRBProc := Protocol.readWorker .kbReg .workReg .sync
          (.inl (.unsigned (Term.eqTerm (.str "a") (.str "b"))),
            .inl (.signed (.str "b") "alice" none))
        set jP : LiteralRBProc := Protocol.readJoin .kbReg .sync 1 (.call S)
        have hall : ∀ a ∈ ({wP} + {jP} : Multiset LiteralRBProc),
            RBChan.sync ∈ RhoProc.freeChans literalRBCallFree a := by
          intro a ha
          simp only [Multiset.mem_add, Multiset.mem_singleton] at ha
          rcases ha with rfl | rfl
          · exact Protocol.sync_mem_freeChans_readWorker _ _ _ _ _
          · exact Protocol.sync_mem_freeChans_readJoin _ _ _ Nat.zero_lt_one _
        have hv : RhoProc.scopeView literalRBCallFree .sync (literalRBQueryBody S) =
            (0, {wP ::ₘ {jP}}) := by
          simp only [literalRBQueryBody, RhoProc.scopeView_new_self, RhoProc.scopeView_par,
            Protocol.scopeView_readWorker, Protocol.scopeView_readJoin, add_zero]
          rw [RhoProc.bindSync_of_all_sync literalRBCallFree .sync ({wP} + {jP}) (by simp) hall]
          rfl
        rw [hv]
        refine ⟨fun a ha ↦ by simp at ha, fun B hB a ha ↦ ?_⟩
        simp only [Multiset.mem_singleton] at hB; subst hB
        simp only [Multiset.mem_cons, Multiset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨S, rfl⟩)))))))
      · cases h
      · cases h
  | iteFalse =>
      rename_i p
      have hite := hlhs (.ite false p rhs) (by simp)
      rcases hite with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h | ⟨_, h⟩
      all_goals cases h
  | dropQuote =>
      have hd := hlhs (.drop rhs) (by simp)
      rcases hd with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | h | ⟨_, h⟩
      all_goals cases h
  | comm hmem hm =>
      rename_i branches g body sends env
      have hch := hlhs (.choice branches) (by simp)
      rcases hch with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨S, h⟩ | ⟨_, h⟩ | h | ⟨S, h⟩
      · cases h
      · cases h
      · cases h
      · cases h
      · cases h
      · simp only [literalRBNoWritebackDefs, RhoProc.choice.injEq] at h
        subst h
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · cases hm with
          | exact hm2 =>
              cases hm2 with
              | exact _ =>
                  have heos := hlhs (.send .eosReg (.ground (.inr ("alice", 10)))) (by simp)
                  rcases heos with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
                    ⟨_, h⟩ | h | ⟨_, h⟩
                  all_goals cases h
        · cases hm with
          | exact hm2 =>
              cases hm2 with
              | bind _ =>
                  rename_i msg _ _ _
                  have heos := hlhs (.send .eosReg msg) (by simp)
                  rcases heos with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
                    ⟨_, h⟩ | h | ⟨_, h⟩
                  all_goals cases h
      · cases h
      · simp only [Protocol.readWorker_eq_choice, RhoProc.choice.injEq] at h
        subst h
        simp only [List.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩
        cases hm with
        | exact hm2 =>
            cases hm2
            simp only [RhoProc.substAt_nil, RhoProc.scopeView_par, RhoProc.scopeView_send, add_zero]
            refine ⟨fun a ha ↦ ?_, fun B hB ↦ by simp at hB⟩
            simp only [Multiset.mem_add, Multiset.mem_singleton] at ha
            rcases ha with rfl | rfl
            · exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))
      · simp only [Protocol.readJoin_eq_choice, List.replicate_succ, List.replicate_zero,
          RhoProc.choice.injEq] at h
        subst h
        simp only [List.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩
        cases hm with
        | bind hm2 =>
            cases hm2
            simp only [RhoProc.sendVars_succ, RhoProc.sendVars_zero, RhoProc.substAt_par,
              RhoProc.substAt_send, RhoProc.substAt_var_zero, RhoProc.substAt_nil_proc,
              RhoProc.substAt_call, RhoProc.scopeView_par, RhoProc.scopeView_send,
              RhoProc.scopeView_nil, RhoProc.scopeView_call, add_zero]
            refine ⟨fun a ha ↦ ?_, fun B hB ↦ by simp at hB⟩
            simp only [Multiset.mem_add, Multiset.mem_singleton] at ha
            rcases ha with rfl | rfl
            · exact Or.inr (Or.inl ⟨_, rfl⟩)
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨S, rfl⟩))))

private def noWBInv (v : Multiset LiteralRBProc × Multiset (Multiset LiteralRBProc)) : Prop :=
  (AllAtoms noWBPhase1 v ∧ v.2 = 0 ∧ AtMostOne eosTenSend v.1) ∨ AllAtoms noWBPhase2 v

private theorem noWBPhase1_to_phase2 {a : LiteralRBProc} (h : noWBPhase1 a)
    (hne : a ≠ eosTenSend) : noWBPhase2 a := by
  rcases h with h1 | h2 | h3 | h4 | h5
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact False.elim (hne h3)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))))

private theorem noWBInv_of_scopeStep
    {v₁ v₂ : Multiset LiteralRBProc × Multiset (Multiset LiteralRBProc)}
    (hsc : RhoProc.ScopeStep literalRBNoWritebackDefs literalRBCallFree .sync v₁ v₂)
    (hv₁ : noWBInv v₁) : noWBInv v₂ := by
  rcases hv₁ with ⟨h1, hs0, hamo⟩ | h2
  · cases hsc with
    | inScope _ _ _ _ =>
        simp at hs0
    | @free lhs rhs F_rem S_rem hb =>
        dsimp only at hs0 hamo
        subst hs0
        have hlhs : ∀ a ∈ lhs, noWBPhase1 a := fun a ha ↦
          h1.1 a (Multiset.mem_add.mpr (Or.inl ha))
        cases hb with
        | callUnfold S =>
            left
            have hne : literalRBNoWritebackDefs S ≠ eosTenSend := by
              intro h; cases h
            refine ⟨⟨fun a ha ↦ ?_, fun B hB ↦ by
                simp [literalRBNoWritebackDefs] at hB⟩,
              by simp [literalRBNoWritebackDefs], ?_⟩
            · simp only [literalRBNoWritebackDefs, RhoProc.scopeView_choice, Multiset.mem_add,
                Multiset.mem_singleton] at ha
              rcases ha with rfl | hF
              · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨S, rfl⟩)))
              · exact h1.1 a (Multiset.mem_add.mpr (Or.inr hF))
            · simp only [literalRBNoWritebackDefs, RhoProc.scopeView_choice, Multiset.singleton_add]
              exact atMostOne_cons_of_ne hne (atMostOne_of_add_right hamo)
        | iteTrue =>
            rename_i q
            rcases hlhs (.ite true rhs q) (by simp) with ⟨_, h⟩ | ⟨_, h⟩ | h | ⟨_, h⟩ | ⟨_, h⟩
            all_goals cases h
        | iteFalse =>
            rename_i p
            rcases hlhs (.ite false p rhs) (by simp) with ⟨_, h⟩ | ⟨_, h⟩ | h | ⟨_, h⟩ | ⟨_, h⟩
            all_goals cases h
        | dropQuote =>
            rcases hlhs (.drop rhs) (by simp) with ⟨_, h⟩ | ⟨_, h⟩ | h | ⟨_, h⟩ | ⟨_, h⟩
            all_goals cases h
        | comm hmem hm =>
            rename_i branches g body sends env
            rcases hlhs (.choice branches) (by simp) with ⟨_, h⟩ | ⟨_, h⟩ | h | ⟨_, h⟩ | ⟨S, h⟩
            · cases h
            · cases h
            · cases h
            · cases h
            · simp only [literalRBNoWritebackDefs, RhoProc.choice.injEq] at h
              subst h
              simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
              rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · cases hm with
                | exact hm2 =>
                    cases hm2 with
                    | exact hm3 =>
                        cases hm3
                        right
                        have heosIn : eosTenSend ∈
                            (([(.inReg, .ground (.inl (.signed (.str "a") "alice" (some 0)))),
                               (.eosReg, .ground (.inr ("alice", 10)))].map
                                fun e ↦ RhoProc.send e.1 e.2 : List LiteralRBProc) :
                                Multiset LiteralRBProc) +
                              {literalRBNoWritebackDefs S} := by simp [eosTenSend]
                        have hFnot : eosTenSend ∉ F_rem :=
                          not_mem_right_of_atMostOne hamo heosIn
                        simp only [RhoProc.substAt_nil, RhoProc.scopeView_ite, add_zero]
                        refine ⟨fun a ha ↦ ?_, fun B hB ↦ by simp at hB⟩
                        simp only [Multiset.mem_add, Multiset.mem_singleton] at ha
                        rcases ha with rfl | hF
                        · exact Or.inr (Or.inr (Or.inr (Or.inr
                            (Or.inr (Or.inr (Or.inl ⟨S, rfl⟩))))))
                        · exact noWBPhase1_to_phase2
                            (h1.1 a (Multiset.mem_add.mpr (Or.inr hF)))
                            (fun hEq ↦ hFnot (hEq ▸ hF))
              · cases hm with
                | exact _ =>
                    have hw := hlhs
                      (.send .workReg (.ground (.inl (.signed (.str "b") "alice" none))))
                      (by simp)
                    rcases hw with ⟨_, h⟩ | ⟨_, h⟩ | h | ⟨_, h⟩ | ⟨_, h⟩
                    all_goals cases h
  · exact Or.inr (allAtoms_of_scopeStep
      (fun _ _ hb hlhs ↦ noWBPhase2_closed_baseStep hb hlhs) hsc h2)

/-- **Counterexample 1 (§7.3.2 `Query` balance writeback, `main.tex:912-919`)**: omitting the
updated-balance writeback `c!(h(p), e' + e - cost)` in the literal §7.3.2 `Query` clause falsifies
Theorem 2 (`S₁ ≈̇ S₂ ↔ ⟦S₁⟧_M ≈̇ ⟦S₂⟧_M`), even when `Output` is faithfully included and accepts any
balance on `c`. -/
theorem literal_rb_no_balance_writeback_refutes_thm2 :
    let a := Term.str "a"
    let b := Term.str "b"
    let eqAB := Term.eqTerm a b
    let S₁ : RBState String String ℤ :=
      ⟨{.signed a "alice" (some 0)}, {.unsigned eqAB}, 0, 0, {("alice", 10)}⟩
    let S₂ : RBState String String ℤ :=
      ⟨{.signed a "alice" (some 0)}, {.unsigned eqAB}, 0, {.unsigned b}, {("alice", 10)}⟩
    HomWeakBarbedBisimilar (rbBarbedSystem unitCostSpec) S₁ S₂ ∧
      ¬ HomWeakBarbedBisimilar literalRBNoWritebackSys
          (compileRBMeTTa S₁) (compileRBMeTTa S₂) := by
  intro a b eqAB S₁ S₂
  let S₁' : RBState String String ℤ :=
    ⟨0, {.unsigned eqAB}, {.signed b "alice" none}, 0, {("alice", 9)}⟩
  let S₂' : RBState String String ℤ :=
    ⟨0, {.unsigned eqAB}, {.signed b "alice" none}, {.unsigned b}, {("alice", 9)}⟩
  let S₁'' : RBState String String ℤ :=
    ⟨0, {.unsigned eqAB}, 0, {.unsigned b}, {("alice", 8)}⟩
  let S₂'' : RBState String String ℤ :=
    ⟨0, {.unsigned eqAB}, 0, {.unsigned b} + {.unsigned b}, {("alice", 8)}⟩
  have hq1 : (rbBarbedSystem unitCostSpec).Step S₁ S₁' := by
    refine ⟨1, ?_⟩
    simpa [S₁, S₁', a, b, eqAB] using
      RBStep.query (cs := unitCostSpec) .hole a "alice" 0 10 0
        [(.unsigned eqAB, a, b, [])] 0 0 0 0 (by simp)
        (by
          intro m hm; simp only [List.mem_singleton] at hm; subst hm
          exact ⟨rfl, by rw [show a = Term.atom (.ground (.str "a")) from rfl, unify_self]⟩)
        (rbInsensitive_zero a) (by simp)
  have hq2 : (rbBarbedSystem unitCostSpec).Step S₂ S₂' := by
    refine ⟨1, ?_⟩
    simpa [S₂, S₂', a, b, eqAB] using
      RBStep.query (cs := unitCostSpec) .hole a "alice" 0 10 0
        [(.unsigned eqAB, a, b, [])] 0 0 {.unsigned b} 0 (by simp)
        (by
          intro m hm; simp only [List.mem_singleton] at hm; subst hm
          exact ⟨rfl, by rw [show a = Term.atom (.ground (.str "a")) from rfl, unify_self]⟩)
        (rbInsensitive_zero a) (by simp)
  have ho1 : (rbBarbedSystem unitCostSpec).Step S₁' S₁'' := by
    refine ⟨1, ?_⟩
    simpa [S₁', S₁'', b, eqAB] using
      RBStep.output (cs := unitCostSpec) b "alice" 9 0 {.unsigned eqAB} 0 0 0
        rbInsensitive_b_eqab (by simp)
  have ho2 : (rbBarbedSystem unitCostSpec).Step S₂' S₂'' := by
    refine ⟨1, ?_⟩
    simpa [S₂', S₂'', b, eqAB] using
      RBStep.output (cs := unitCostSpec) b "alice" 9 0 {.unsigned eqAB} 0 {.unsigned b} 0
        rbInsensitive_b_eqab (by simp)
  constructor
  · exact rbBisim_three_step (S₁' := S₁') (S₂' := S₂') (S₁'' := S₁'') (S₂'' := S₂'')
      (outItem := .unsigned b) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hq1 hq2 ho1 ho2
      (fun T ⟨_, hc⟩ ↦ by simpa [S₁', a, b, eqAB] using rbStep_query_ab_unit hc)
      (fun T ⟨_, hc⟩ ↦ by simpa [S₂', a, b, eqAB] using rbStep_query_ab_unit hc)
      (fun T ⟨_, hc⟩ ↦ by simpa [S₁'', b, eqAB] using rbStep_output_b_unit hc)
      (fun T ⟨_, hc⟩ ↦ by simpa [S₂'', b, eqAB] using rbStep_output_b_unit hc)
  · rintro ⟨R, hR12, hbisim⟩
    have hbarb2 : literalRBNoWritebackSys.barb (compileRBMeTTa S₂) (.outReg (.unsigned b)) := by
      rw [show literalRBNoWritebackSys.barb _ _ ↔
          RhoProc.RhoBarb literalRBCallFree .outReg (.ground (.inl (.unsigned b)))
            (compileRBMeTTa S₂) from Iff.rfl,
        RhoProc.rhoBarb_iff_mem_exposedSends]
      simp [rbConfigMset_eq, S₂]
    rcases hbisim.barb_bwd hR12 (.outReg (.unsigned b)) hbarb2 with ⟨Q, hws, hbarbQ⟩
    have hnoInit : RhoProc.NoDeepOtherNew literalRBCallFree .sync (compileRBMeTTa S₁) := by
      refine ⟨(RhoProc.noOtherNew_parOfMultiset _ fun x hx ↦ ?_).toNoDeepOtherNew, trivial⟩
      rcases Protocol.mem_sendsMset_iff.mp hx with ⟨_, _, rfl⟩
      trivial
    have hinvInit : noWBInv (RhoProc.scopeView literalRBCallFree .sync (compileRBMeTTa S₁)) := by
      rw [scopeView_compileRBMeTTa]
      left
      refine ⟨⟨fun x hx ↦ ?_, fun B hB ↦ by simp at hB⟩, rfl, ?_⟩
      · simp only [Multiset.mem_add, Multiset.mem_singleton, Protocol.mem_sendsMset_iff] at hx
        rcases hx with ⟨e, he, rfl⟩ | rfl
        · simp only [rbConfigMset_eq, S₁, Multiset.map_zero, Multiset.map_singleton,
            add_zero, Multiset.mem_add, Multiset.mem_singleton] at he
          rcases he with (rfl | rfl) | rfl
          · exact Or.inl ⟨_, rfl⟩
          · exact Or.inr (Or.inl ⟨_, rfl⟩)
          · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨S₁, rfl⟩)))
      · have hEqM : Protocol.sendsMset (rbConfigMset S₁) + ({.call S₁} : Multiset LiteralRBProc) =
            eosTenSend ::ₘ
              ({.send .inReg (.ground (.inl (.signed a "alice" (some 0)))),
                .send .kbReg (.ground (.inl (.unsigned eqAB))),
                .call S₁} : Multiset LiteralRBProc) := by
          simp only [rbConfigMset_eq, S₁, Protocol.sendsMset_add, Protocol.sendsMset_singleton,
            eosTenSend, Multiset.map_zero, Multiset.map_singleton, add_zero,
            Multiset.insert_eq_cons, ← Multiset.singleton_add]
          ac_rfl
        dsimp only
        rw [hEqM]
        intro M' hM'
        have hM'Eq := (Multiset.cons_inj_right eosTenSend).mp hM'
        subst hM'Eq
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, eosTenSend]
        rintro (h | h | h) <;> cases h
    have hreach : RhoProc.NoDeepOtherNew literalRBCallFree .sync Q ∧
        noWBInv (RhoProc.scopeView literalRBCallFree .sync Q) := by
      clear hbarbQ
      induction hws with
      | refl => exact ⟨hnoInit, hinvInit⟩
      | tail _ hst ih =>
          have hst' : RhoProc.RhoStep literalRBNoWritebackDefs literalRBCallFree _ _ := hst
          have hno' := RhoProc.noDeepOtherNew_of_step closedDefs_literalRBNoWriteback
            noOtherNew_literalRBNoWriteback ih.1 hst'
          have hsc := RhoProc.rhoStep_scopeStep closedDefs_literalRBNoWriteback
            noOtherNew_literalRBNoWriteback ih.1 hst'
          exact ⟨hno', noWBInv_of_scopeStep hsc ih.2⟩
    have hexp : (RBChan.outReg, RhoProc.ground (.inl (.unsigned b))) ∈
        RhoProc.exposedSends literalRBCallFree Q :=
      RhoProc.rhoBarb_iff_mem_exposedSends.mp hbarbQ
    have hmemQ : RhoProc.send RBChan.outReg (.ground (.inl (.unsigned b))) ∈
        (RhoProc.scopeView literalRBCallFree .sync Q).1 :=
      (RhoProc.exposedSends_eq_of_scopeView hreach.1).mp hexp
    rcases hreach.2 with ⟨h1, _, _⟩ | h2
    · rcases h1.1 _ hmemQ with ⟨_, h⟩ | ⟨_, h⟩ | h | ⟨_, h⟩ | ⟨_, h⟩
      all_goals cases h
    · rcases h2.1 _ hmemQ with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ |
        ⟨_, h⟩ | h | ⟨_, h⟩
      all_goals cases h

private def chainWrongAllowed (a : LiteralRBProc) : Prop :=
  (∃ v, a = .send .kbReg v) ∨
  a = .send .workReg (.ground (.inl (.signed (.str "a") "alice" none))) ∨
  (∃ v, a = .send .eosReg v) ∨
  (∃ S, a = .call S) ∨
  (∃ S, a = literalRBChainWrongChanDefs S)

private theorem closedDefs_literalRBChainWrongChan :
    RhoProc.ClosedDefs literalRBChainWrongChanDefs literalRBCallFree := by
  intro S x hx
  simp only [literalRBChainWrongChanDefs, literalRBQueryBody, Protocol.readWorker_eq_choice,
    Protocol.readJoin_eq_choice, Protocol.groundParSends_cons, Protocol.groundParSends_nil,
    RhoProc.sendVars_succ, RhoProc.sendVars_zero, RhoProc.freeChans_choice,
    RhoProc.freeChansBranches_cons, RhoProc.freeChansBranches_nil,
    RhoProc.freeChansGuard_cons_some, RhoProc.freeChansGuard_cons_none,
    RhoProc.freeChansGuard_nil, RhoProc.freeChans_ite, RhoProc.freeChans_new,
    RhoProc.freeChans_par, RhoProc.freeChans_send, RhoProc.freeChans_ground,
    RhoProc.freeChans_var, RhoProc.freeChans_nil, RhoProc.freeChans_call,
    literalRBCallFree, mem_rbNonSyncChans_iff, List.replicate_succ, List.replicate_zero,
    Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.notMem_empty,
    or_false, false_or] at hx ⊢
  rcases hx with (((h | h) | ((h | ⟨_, ((h | h | h) | (h | h | h))⟩) | (h | h))) |
    (((h | h) | ((h | (h | h)) | (h | h))))) <;>
    simp_all

private theorem noOtherNew_literalRBChainWrongChan (S : RBState String String ℤ) :
    RhoProc.NoOtherNew RBChan.sync (literalRBChainWrongChanDefs S) := by
  have hj := Protocol.noOtherNew_readJoin RBChan.sync .kbReg 1 (cont := (.call S : LiteralRBProc))
    trivial
  simp [literalRBChainWrongChanDefs, literalRBQueryBody, RhoProc.noOtherNewBranches_cons,
    RhoProc.noOtherNewGuard_cons_some, RhoProc.noOtherNew_ite, RhoProc.noOtherNew_new,
    RhoProc.noOtherNew_par, Protocol.noOtherNew_readWorker, hj]

private theorem chainWrongAllowed_closed_baseStep {lhs : Multiset LiteralRBProc}
    {rhs : LiteralRBProc}
    (hb : RhoProc.BaseStep literalRBChainWrongChanDefs lhs rhs)
    (hlhs : ∀ a ∈ lhs, chainWrongAllowed a) :
    AllAtoms chainWrongAllowed (RhoProc.scopeView literalRBCallFree .sync rhs) := by
  cases hb with
  | callUnfold S =>
      refine ⟨fun a ha ↦ ?_,
        fun B hB ↦ by simp [literalRBChainWrongChanDefs] at hB⟩
      simp only [literalRBChainWrongChanDefs, RhoProc.scopeView_choice,
        Multiset.mem_singleton] at ha
      subst ha; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨S, rfl⟩)))
  | iteTrue =>
      rename_i q
      rcases hlhs (.ite true rhs q) (by simp) with ⟨_, h⟩ | h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
      all_goals cases h
  | iteFalse =>
      rename_i p
      rcases hlhs (.ite false p rhs) (by simp) with ⟨_, h⟩ | h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
      all_goals cases h
  | dropQuote =>
      rcases hlhs (.drop rhs) (by simp) with ⟨_, h⟩ | h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
      all_goals cases h
  | comm hmem hm =>
      rename_i branches g body sends env
      rcases hlhs (.choice branches) (by simp) with ⟨_, h⟩ | h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨S, h⟩
      · cases h
      · cases h
      · cases h
      · cases h
      · simp only [literalRBChainWrongChanDefs, RhoProc.choice.injEq] at h
        subst h
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · cases hm with
          | exact _ =>
              have ho := hlhs (.send .outReg (.ground (.inl (.signed (.str "a") "alice" none))))
                (by simp)
              rcases ho with ⟨_, h⟩ | h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
              all_goals cases h
        · cases hm with
          | exact _ =>
              have hw := hlhs (.send .workReg (.ground (.inl (.signed (.str "b") "alice" none))))
                (by simp)
              rcases hw with ⟨_, h⟩ | h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
              · cases h
              · simp only [RhoProc.send.injEq, RhoProc.ground.injEq, Sum.inl.injEq,
                  RBItem.signed.injEq] at h
                exact False.elim (str_b_ne_str_a h.2.1)
              · cases h
              · cases h
              · cases h

/-- **Counterexample 2 (§7.3.2 `Chain` channel, `main.tex:922`)**: reading `u_{χ(p,⊥)}` from
channel `o` instead of channel `w` in the literal §7.3.2 `Chain` clause falsifies Theorem 2
(`S₁ ≈̇ S₂ ↔ ⟦S₁⟧_M ≈̇ ⟦S₂⟧_M`). -/
theorem literal_rb_chain_wrong_channel_refutes_thm2 :
    let a := Term.str "a"
    let b := Term.str "b"
    let eqAB := Term.eqTerm a b
    let S₁ : RBState String String ℤ :=
      ⟨0, {.unsigned eqAB}, {.signed a "alice" none}, 0, {("alice", 10)}⟩
    let S₂ : RBState String String ℤ :=
      ⟨0, {.unsigned eqAB}, {.signed a "alice" none}, {.unsigned b}, {("alice", 10)}⟩
    HomWeakBarbedBisimilar (rbBarbedSystem unitCostSpec) S₁ S₂ ∧
      ¬ HomWeakBarbedBisimilar literalRBChainWrongChanSys
          (compileRBMeTTa S₁) (compileRBMeTTa S₂) := by
  intro a b eqAB S₁ S₂
  let S₁' : RBState String String ℤ :=
    ⟨0, {.unsigned eqAB}, {.signed b "alice" none}, 0, {("alice", 9)}⟩
  let S₂' : RBState String String ℤ :=
    ⟨0, {.unsigned eqAB}, {.signed b "alice" none}, {.unsigned b}, {("alice", 9)}⟩
  let S₁'' : RBState String String ℤ :=
    ⟨0, {.unsigned eqAB}, 0, {.unsigned b}, {("alice", 8)}⟩
  let S₂'' : RBState String String ℤ :=
    ⟨0, {.unsigned eqAB}, 0, {.unsigned b} + {.unsigned b}, {("alice", 8)}⟩
  have hc1 : (rbBarbedSystem unitCostSpec).Step S₁ S₁' := by
    refine ⟨1, ?_⟩
    simpa [S₁, S₁', a, b, eqAB] using
      RBStep.chain (cs := unitCostSpec) .hole a "alice" 10 0
        [(.unsigned eqAB, a, b, [])] 0 0 0 0 (by simp)
        (by
          intro m hm; simp only [List.mem_singleton] at hm; subst hm
          exact ⟨rfl, by rw [show a = Term.atom (.ground (.str "a")) from rfl, unify_self]⟩)
        (rbInsensitive_zero a) (by simp)
  have hc2 : (rbBarbedSystem unitCostSpec).Step S₂ S₂' := by
    refine ⟨1, ?_⟩
    simpa [S₂, S₂', a, b, eqAB] using
      RBStep.chain (cs := unitCostSpec) .hole a "alice" 10 0
        [(.unsigned eqAB, a, b, [])] 0 0 {.unsigned b} 0 (by simp)
        (by
          intro m hm; simp only [List.mem_singleton] at hm; subst hm
          exact ⟨rfl, by rw [show a = Term.atom (.ground (.str "a")) from rfl, unify_self]⟩)
        (rbInsensitive_zero a) (by simp)
  have ho1 : (rbBarbedSystem unitCostSpec).Step S₁' S₁'' := by
    refine ⟨1, ?_⟩
    simpa [S₁', S₁'', b, eqAB] using
      RBStep.output (cs := unitCostSpec) b "alice" 9 0 {.unsigned eqAB} 0 0 0
        rbInsensitive_b_eqab (by simp)
  have ho2 : (rbBarbedSystem unitCostSpec).Step S₂' S₂'' := by
    refine ⟨1, ?_⟩
    simpa [S₂', S₂'', b, eqAB] using
      RBStep.output (cs := unitCostSpec) b "alice" 9 0 {.unsigned eqAB} 0 {.unsigned b} 0
        rbInsensitive_b_eqab (by simp)
  constructor
  · exact rbBisim_three_step (S₁' := S₁') (S₂' := S₂') (S₁'' := S₁'') (S₂'' := S₂'')
      (outItem := .unsigned b) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hc1 hc2 ho1 ho2
      (fun T ⟨_, hc⟩ ↦ by simpa [S₁', a, b, eqAB] using rbStep_chain_ab_unit hc)
      (fun T ⟨_, hc⟩ ↦ by simpa [S₂', a, b, eqAB] using rbStep_chain_ab_unit hc)
      (fun T ⟨_, hc⟩ ↦ by simpa [S₁'', b, eqAB] using rbStep_output_b_unit hc)
      (fun T ⟨_, hc⟩ ↦ by simpa [S₂'', b, eqAB] using rbStep_output_b_unit hc)
  · rintro ⟨R, hR12, hbisim⟩
    have hbarb2 : literalRBChainWrongChanSys.barb (compileRBMeTTa S₂) (.outReg (.unsigned b)) := by
      rw [show literalRBChainWrongChanSys.barb _ _ ↔
          RhoProc.RhoBarb literalRBCallFree .outReg (.ground (.inl (.unsigned b)))
            (compileRBMeTTa S₂) from Iff.rfl,
        RhoProc.rhoBarb_iff_mem_exposedSends]
      simp [rbConfigMset_eq, S₂]
    rcases hbisim.barb_bwd hR12 (.outReg (.unsigned b)) hbarb2 with ⟨Q, hws, hbarbQ⟩
    have hnoInit : RhoProc.NoDeepOtherNew literalRBCallFree .sync (compileRBMeTTa S₁) := by
      refine ⟨(RhoProc.noOtherNew_parOfMultiset _ fun x hx ↦ ?_).toNoDeepOtherNew, trivial⟩
      rcases Protocol.mem_sendsMset_iff.mp hx with ⟨_, _, rfl⟩
      trivial
    have hinvInit : AllAtoms chainWrongAllowed
        (RhoProc.scopeView literalRBCallFree .sync (compileRBMeTTa S₁)) := by
      rw [scopeView_compileRBMeTTa]
      refine ⟨fun x hx ↦ ?_, fun B hB ↦ by simp at hB⟩
      simp only [Multiset.mem_add, Multiset.mem_singleton, Protocol.mem_sendsMset_iff] at hx
      rcases hx with ⟨e, he, rfl⟩ | rfl
      · simp only [rbConfigMset_eq, S₁, Multiset.map_zero, Multiset.map_singleton, zero_add,
          add_zero, Multiset.mem_add, Multiset.mem_singleton] at he
        rcases he with (rfl | rfl) | rfl
        · exact Or.inl ⟨_, rfl⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨S₁, rfl⟩)))
    have hreach : RhoProc.NoDeepOtherNew literalRBCallFree .sync Q ∧
        AllAtoms chainWrongAllowed (RhoProc.scopeView literalRBCallFree .sync Q) := by
      clear hbarbQ
      induction hws with
      | refl => exact ⟨hnoInit, hinvInit⟩
      | tail _ hst ih =>
          have hst' : RhoProc.RhoStep literalRBChainWrongChanDefs literalRBCallFree _ _ := hst
          have hno' := RhoProc.noDeepOtherNew_of_step closedDefs_literalRBChainWrongChan
            noOtherNew_literalRBChainWrongChan ih.1 hst'
          have hsc := RhoProc.rhoStep_scopeStep closedDefs_literalRBChainWrongChan
            noOtherNew_literalRBChainWrongChan ih.1 hst'
          exact ⟨hno',
            allAtoms_of_scopeStep (fun _ _ hb hlhs ↦ chainWrongAllowed_closed_baseStep hb hlhs)
              hsc ih.2⟩
    have hexp : (RBChan.outReg, RhoProc.ground (.inl (.unsigned b))) ∈
        RhoProc.exposedSends literalRBCallFree Q :=
      RhoProc.rhoBarb_iff_mem_exposedSends.mp hbarbQ
    have hmemQ : RhoProc.send RBChan.outReg (.ground (.inl (.unsigned b))) ∈
        (RhoProc.scopeView literalRBCallFree .sync Q).1 :=
      (RhoProc.exposedSends_eq_of_scopeView hreach.1).mp hexp
    rcases hreach.2.1 _ hmemQ with ⟨_, h⟩ | h | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    all_goals cases h

end Papers.arxiv_2305_17218

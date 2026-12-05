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

public import Papers.arxiv_2305_17218.BarbedBisim
public import Papers.arxiv_2305_17218.MeTTaSyntax
import Mathlib.Data.Finset.Union
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Operational Semantics of MeTTa (Core and Builtin Rewrite Rules)

This module formalizes the complete small-step operational semantics of MeTTa from Sections 3.3.3,
4.3, and 5 of Meredith, Goertzel, Warrell, and Vandervorst,
"Meta-MeTTa: an operational semantics for MeTTa" (`arXiv:2305.17218`).

## Main definitions

- `evalBuiltin`: evaluation of polymorphic builtin operations `*` and `+` on Booleans, signed and
  unsigned 64-bit integers, exact rationals, and strings (§4.2–§4.3).
- `MeTTaStep`: the complete small-step transition relation `S → S'` comprising all 8 core rules
  (`Query`, `Chain`, `Transform`, `AddAtom1`, `AddAtom2`, `RemAtom1`, `RemAtom2`, `Output`) and
  all 10 builtin transition rules (`BoolAdd1/2`, `BoolMult1/2`, `NumAdd1/2`, `NumMult1/2`,
  `StrAdd1/2`).
- `MeTTaAction` / `EnabledAction`: structured protocol action summaries of enabled MeTTa steps,
  capturing the trigger register/term, `k` read-restore pairs, `k` deletions/additions, `o`
  additions, and post-transition target state.
- `MeTTaBarb` / `mettaBarbedSystem`: barbed reduction system for MeTTa using terms in `i`, `w`,
  and `o` as observable barbs (§5 and §7.2, `main.tex:892`).

## Main results

- `mettaStep_iff_exists_enabledAction`: exact 1-to-1 correspondence between `MeTTaStep` and
  `EnabledAction`.
- `EnabledAction.accounting`: exact multiset register-accounting invariants for every enabled
  MeTTa transition.
- `finite_enabledAction`: every finite MeTTa state `S` has finitely many enabled transition
  actions, ensuring the compilation evaluator `⟦S⟧_E = Σ_r ⟦S⟧_r` is a well-defined finite sum.
-/

public section

namespace Papers.arxiv_2305_17218

/-- Evaluation of MeTTa's polymorphic builtin `+` and `*` operations (§4.2–§4.3, L700-728). -/
@[expose]
def evalBuiltin : Term → Option Term
  | .list [.atom (.builtin .add), .atom (.ground (.bool b₁)), .atom (.ground (.bool b₂))] =>
      some (.bool (b₁ || b₂))
  | .list [.atom (.builtin .mul), .atom (.ground (.bool b₁)), .atom (.ground (.bool b₂))] =>
      some (.bool (b₁ && b₂))
  | .list [.atom (.builtin .add), .atom (.ground (.int64 n₁)), .atom (.ground (.int64 n₂))] =>
      some (.int64 (n₁ + n₂))
  | .list [.atom (.builtin .add), .atom (.ground (.uint64 n₁)), .atom (.ground (.uint64 n₂))] =>
      some (.uint64 (n₁ + n₂))
  | .list [.atom (.builtin .add), .atom (.ground (.rat q₁)), .atom (.ground (.rat q₂))] =>
      some (.rat (q₁ + q₂))
  | .list [.atom (.builtin .mul), .atom (.ground (.int64 n₁)), .atom (.ground (.int64 n₂))] =>
      some (.int64 (n₁ * n₂))
  | .list [.atom (.builtin .mul), .atom (.ground (.uint64 n₁)), .atom (.ground (.uint64 n₂))] =>
      some (.uint64 (n₁ * n₂))
  | .list [.atom (.builtin .mul), .atom (.ground (.rat q₁)), .atom (.ground (.rat q₂))] =>
      some (.rat (q₁ * q₂))
  | .list [.atom (.builtin .add), .atom (.ground (.str s₁)), .atom (.ground (.str s₂))] =>
      some (.str (s₁ ++ s₂))
  | _ => none

/-- Small-step rewrite relation `S → S'` of MeTTa (§3.3.3, L668-685, and §4.3, L708-728). -/
inductive MeTTaStep : MeTTaState → MeTTaState → Prop where
  /-- `Query` (§3.3.3, L669): match `K[t'] ∈ i` against all unifying equations `(= t_j u_j)`
  in `k` (`matches ≠ []`, with remaining `k'` insensitive to `t'`) and place `K[u_j σ_j]` in `w`. -/
  | query (K : TermContext) (t' : Term) (iRem : Multiset Term)
      (matches_ : List (Term × Term × Subst)) (kRem w o : Multiset Term)
      (hne : matches_ ≠ [])
      (hunify : ∀ m ∈ matches_, unify t' m.1 = some m.2.2)
      (hins : insensitive t' kRem) :
      MeTTaStep
        ⟨{K.fill t'} + iRem,
          ((matches_.map fun m ↦ Term.eqTerm m.1 m.2.1 : List Term) : Multiset Term) + kRem,
          w, o⟩
        ⟨iRem,
          ((matches_.map fun m ↦ Term.eqTerm m.1 m.2.1 : List Term) : Multiset Term) + kRem,
          ((matches_.map fun m ↦ K.fill (applySubst m.2.2 m.2.1) : List Term) : Multiset Term) + w,
          o⟩
  /-- `Chain` (§3.3.3, L671): match `K[u] ∈ w` against all unifying equations `(= t_j u_j)` in `k`
  and replace `K[u]` in `w` with `{K[u_1 σ_1], ..., K[u_n σ_n]}`. -/
  | chain (K : TermContext) (u : Term) (i : Multiset Term)
      (matches_ : List (Term × Term × Subst)) (kRem wRem o : Multiset Term)
      (hne : matches_ ≠ [])
      (hunify : ∀ m ∈ matches_, unify u m.1 = some m.2.2)
      (hins : insensitive u kRem) :
      MeTTaStep
        ⟨i,
          ((matches_.map fun m ↦ Term.eqTerm m.1 m.2.1 : List Term) : Multiset Term) + kRem,
          {K.fill u} + wRem, o⟩
        ⟨i,
          ((matches_.map fun m ↦ Term.eqTerm m.1 m.2.1 : List Term) : Multiset Term) + kRem,
          ((matches_.map fun m ↦ K.fill (applySubst m.2.2 m.2.1) : List Term) : Multiset Term) +
            wRem,
          o⟩
  /-- `Transform` (§3.3.3, L673): match `(transform t u) ∈ i` against subterms `K_j[t_j]` in `k`
  and place `{K_1[u σ_1], ..., K_n[u σ_n]}` in `w`. -/
  | transform (t u : Term) (iRem : Multiset Term)
      (matches_ : List (TermContext × Term × Subst)) (kRem w o : Multiset Term)
      (hne : matches_ ≠ [])
      (hunify : ∀ m ∈ matches_, unify t m.2.1 = some m.2.2)
      (hins : insensitive t kRem) :
      MeTTaStep
        ⟨{Term.transformTerm t u} + iRem,
          ((matches_.map fun m ↦ m.1.fill m.2.1 : List Term) : Multiset Term) + kRem, w, o⟩
        ⟨iRem,
          ((matches_.map fun m ↦ m.1.fill m.2.1 : List Term) : Multiset Term) + kRem,
          ((matches_.map fun m ↦ m.1.fill (applySubst m.2.2 u) : List Term) : Multiset Term) + w,
          o⟩
  /-- `AddAtom1` (§3.3.3, L675): `(addAtom t) ∈ i` adds `t` to `k` and emits `()` to `o`. -/
  | addAtom1 (t : Term) (iRem k w o : Multiset Term) :
      MeTTaStep ⟨{Term.addAtomTerm t} + iRem, k, w, o⟩
        ⟨iRem, k + {t}, w, {Term.unit} + o⟩
  /-- `AddAtom2` (§3.3.3, L677): persistent `(addAtom t) ∈ k` piggybacks on an underlying
  transition, adding `t` to `k` and `()` to `o`. -/
  | addAtom2 (t : Term) {i₁ k₁ w₁ o₁ i₂ k₂ w₂ o₂ : Multiset Term}
      (hsub : MeTTaStep ⟨i₁, k₁, w₁, o₁⟩ ⟨i₂, k₂, w₂, o₂⟩) :
      MeTTaStep ⟨i₁, {Term.addAtomTerm t} + k₁, w₁, o₁⟩
        ⟨i₂, {Term.addAtomTerm t} + ({t} + k₂), w₂, {Term.unit} + o₂⟩
  /-- `RemAtom1` (§3.3.3, L678): `(remAtom t) ∈ i` removes `t` from `k` and emits `()` to `o`. -/
  | remAtom1 (t : Term) (iRem kRem w o : Multiset Term) :
      MeTTaStep ⟨{Term.remAtomTerm t} + iRem, {t} + kRem, w, o⟩
        ⟨iRem, kRem, w, {Term.unit} + o⟩
  /-- `RemAtom2` (§3.3.3, L680): persistent `(remAtom t) ∈ k` piggybacks on an underlying
  transition, removing `t` from `k` and emitting `()` to `o`. -/
  | remAtom2 (t : Term) {i₁ k₁ w₁ o₁ i₂ k₂ w₂ o₂ : Multiset Term}
      (hsub : MeTTaStep ⟨i₁, k₁, w₁, o₁⟩ ⟨i₂, k₂, w₂, o₂⟩) :
      MeTTaStep ⟨i₁, {Term.remAtomTerm t} + ({t} + k₁), w₁, o₁⟩
        ⟨i₂, {Term.remAtomTerm t} + k₂, w₂, {Term.unit} + o₂⟩
  /-- `Output` (§3.3.3, L682): move an insensitive workspace term `u ∈ w` to `o`. -/
  | output (u : Term) (i k wRem o : Multiset Term) (hins : insensitive u k) :
      MeTTaStep ⟨i, k, {u} + wRem, o⟩ ⟨i, k, wRem, {u} + o⟩
  /-- Builtin evaluation from input register `i` (`BoolAdd1`, `BoolMult1`, `NumAdd1`, `NumMult1`,
  `StrAdd1`, §4.3 L710-725). -/
  | builtinIn (expr res : Term) (iRem k w o : Multiset Term)
      (heval : evalBuiltin expr = some res) :
      MeTTaStep ⟨{expr} + iRem, k, w, o⟩ ⟨iRem, k, w, {res} + o⟩
  /-- Builtin evaluation from workspace register `w` (`BoolAdd2`, `BoolMult2`, `NumAdd2`,
  `NumMult2`, `StrAdd2`, §4.3 L712-727). -/
  | builtinWork (expr res : Term) (i k wRem o : Multiset Term)
      (heval : evalBuiltin expr = some res) :
      MeTTaStep ⟨i, k, {expr} + wRem, o⟩ ⟨i, k, wRem, {res} + o⟩

namespace MeTTaStep

/-- `BoolAdd1` (§4.3, L710). -/
theorem boolAdd1 (b₁ b₂ : Bool) (iRem k w o : Multiset Term) :
    MeTTaStep ⟨{Term.addTerm (.bool b₁) (.bool b₂)} + iRem, k, w, o⟩
      ⟨iRem, k, w, {.bool (b₁ || b₂)} + o⟩ :=
  .builtinIn _ _ iRem k w o rfl

/-- `BoolAdd2` (§4.3, L712). -/
theorem boolAdd2 (b₁ b₂ : Bool) (i k wRem o : Multiset Term) :
    MeTTaStep ⟨i, k, {Term.addTerm (.bool b₁) (.bool b₂)} + wRem, o⟩
      ⟨i, k, wRem, {.bool (b₁ || b₂)} + o⟩ :=
  .builtinWork _ _ i k wRem o rfl

/-- `BoolMult1` (§4.3, L714). -/
theorem boolMult1 (b₁ b₂ : Bool) (iRem k w o : Multiset Term) :
    MeTTaStep ⟨{Term.mulTerm (.bool b₁) (.bool b₂)} + iRem, k, w, o⟩
      ⟨iRem, k, w, {.bool (b₁ && b₂)} + o⟩ :=
  .builtinIn _ _ iRem k w o rfl

/-- `BoolMult2` (§4.3, L716). -/
theorem boolMult2 (b₁ b₂ : Bool) (i k wRem o : Multiset Term) :
    MeTTaStep ⟨i, k, {Term.mulTerm (.bool b₁) (.bool b₂)} + wRem, o⟩
      ⟨i, k, wRem, {.bool (b₁ && b₂)} + o⟩ :=
  .builtinWork _ _ i k wRem o rfl

/-- `NumAdd1` for signed 64-bit integers (§4.3, L718). -/
theorem numAdd1_int64 (n₁ n₂ : Int64) (iRem k w o : Multiset Term) :
    MeTTaStep ⟨{Term.addTerm (.int64 n₁) (.int64 n₂)} + iRem, k, w, o⟩
      ⟨iRem, k, w, {.int64 (n₁ + n₂)} + o⟩ :=
  .builtinIn _ _ iRem k w o rfl

/-- `NumAdd2` for signed 64-bit integers (§4.3, L720). -/
theorem numAdd2_int64 (n₁ n₂ : Int64) (i k wRem o : Multiset Term) :
    MeTTaStep ⟨i, k, {Term.addTerm (.int64 n₁) (.int64 n₂)} + wRem, o⟩
      ⟨i, k, wRem, {.int64 (n₁ + n₂)} + o⟩ :=
  .builtinWork _ _ i k wRem o rfl

/-- `NumMult1` for signed 64-bit integers (§4.3, L721). -/
theorem numMult1_int64 (n₁ n₂ : Int64) (iRem k w o : Multiset Term) :
    MeTTaStep ⟨{Term.mulTerm (.int64 n₁) (.int64 n₂)} + iRem, k, w, o⟩
      ⟨iRem, k, w, {.int64 (n₁ * n₂)} + o⟩ :=
  .builtinIn _ _ iRem k w o rfl

/-- `NumMult2` for signed 64-bit integers (§4.3, L723). -/
theorem numMult2_int64 (n₁ n₂ : Int64) (i k wRem o : Multiset Term) :
    MeTTaStep ⟨i, k, {Term.mulTerm (.int64 n₁) (.int64 n₂)} + wRem, o⟩
      ⟨i, k, wRem, {.int64 (n₁ * n₂)} + o⟩ :=
  .builtinWork _ _ i k wRem o rfl

/-- `StrAdd1` (§4.3, L725). -/
theorem strAdd1 (s₁ s₂ : String) (iRem k w o : Multiset Term) :
    MeTTaStep ⟨{Term.addTerm (.str s₁) (.str s₂)} + iRem, k, w, o⟩
      ⟨iRem, k, w, {.str (s₁ ++ s₂)} + o⟩ :=
  .builtinIn _ _ iRem k w o rfl

/-- `StrAdd2` (§4.3, L727). -/
theorem strAdd2 (s₁ s₂ : String) (i k wRem o : Multiset Term) :
    MeTTaStep ⟨i, k, {Term.addTerm (.str s₁) (.str s₂)} + wRem, o⟩
      ⟨i, k, wRem, {.str (s₁ ++ s₂)} + o⟩ :=
  .builtinWork _ _ i k wRem o rfl

end MeTTaStep

/-- Observable barbs of MeTTa states (§5 and §7.2, `main.tex:892`): terms residing in the
input (`i`), workspace (`w`), or output (`o`) registers. -/
inductive MeTTaBarb : Type where
  | inReg (t : Term) : MeTTaBarb
  | workReg (t : Term) : MeTTaBarb
  | outReg (t : Term) : MeTTaBarb
  deriving DecidableEq

/-- Immediate barb predicate for MeTTa states (`S ↓ μ`). -/
@[expose]
def mettaBarb (S : MeTTaState) : MeTTaBarb → Prop
  | .inReg t => t ∈ S.i
  | .workReg t => t ∈ S.w
  | .outReg t => t ∈ S.o

/-- The barbed reduction system of MeTTa (§3.3.3, §4.3, §5). -/
@[expose]
def mettaBarbedSystem : BarbedSystem MeTTaState MeTTaBarb :=
  BarbedSystem.ofStep MeTTaStep mettaBarb

/-- Register from which a MeTTa transition consumes its trigger term (`i` or `w`). -/
inductive TriggerReg : Type where
  | inReg : TriggerReg
  | workReg : TriggerReg
  deriving DecidableEq

/-- Protocol action descriptor summarizing a single enabled MeTTa transition from `S` to `target`.
Every MeTTa rule (including nested `AddAtom2`/`RemAtom2` derivations) consumes one trigger from
`trigReg`, reads-and-restores `kbReads` via `new s` (emitting each pair's second component to `w`),
consumes `kbDels` from `k`, emits `kbAdds` to `k` and `outAdds` to `o`, and moves to `target`. -/
@[ext]
structure MeTTaAction : Type where
  /-- Trigger register (`i` or `w`). -/
  trigReg : TriggerReg
  /-- Trigger term consumed from `trigReg`. -/
  trigTerm : Term
  /-- `(kTerm, workOut)` pairs read from `k`, forwarded to `w`, and restored to `k` via `new s`. -/
  kbReads : List (Term × Term)
  /-- Terms consumed from `k` (`RemAtom1` / `RemAtom2`). -/
  kbDels : List Term
  /-- Terms added to `k` (`AddAtom1` / `AddAtom2`). -/
  kbAdds : List Term
  /-- Terms added to `o` (`Output`, builtins, `AddAtom1/2`, `RemAtom1/2`). -/
  outAdds : List Term
  /-- Post-transition MeTTa state `S'`. -/
  target : MeTTaState
  deriving DecidableEq

/-- Inductive characterization of `MeTTaAction`s enabled at state `S`, mirroring `MeTTaStep`
1-to-1 while recording the exact protocol parameters for the ρ-calculus compiler. -/
inductive EnabledAction : MeTTaState → MeTTaAction → Prop where
  | query (K : TermContext) (t' : Term) (iRem : Multiset Term)
      (matches_ : List (Term × Term × Subst)) (kRem w o : Multiset Term)
      (hne : matches_ ≠ [])
      (hunify : ∀ m ∈ matches_, unify t' m.1 = some m.2.2)
      (hins : insensitive t' kRem) :
      EnabledAction
        ⟨{K.fill t'} + iRem,
          ((matches_.map fun m ↦ Term.eqTerm m.1 m.2.1 : List Term) : Multiset Term) + kRem,
          w, o⟩
        ⟨.inReg, K.fill t',
          matches_.map fun m ↦ (Term.eqTerm m.1 m.2.1, K.fill (applySubst m.2.2 m.2.1)),
          [], [], [],
          ⟨iRem,
            ((matches_.map fun m ↦ Term.eqTerm m.1 m.2.1 : List Term) : Multiset Term) + kRem,
            ((matches_.map fun m ↦ K.fill (applySubst m.2.2 m.2.1) : List Term) : Multiset Term) +
              w,
            o⟩⟩
  | chain (K : TermContext) (u : Term) (i : Multiset Term)
      (matches_ : List (Term × Term × Subst)) (kRem wRem o : Multiset Term)
      (hne : matches_ ≠ [])
      (hunify : ∀ m ∈ matches_, unify u m.1 = some m.2.2)
      (hins : insensitive u kRem) :
      EnabledAction
        ⟨i,
          ((matches_.map fun m ↦ Term.eqTerm m.1 m.2.1 : List Term) : Multiset Term) + kRem,
          {K.fill u} + wRem, o⟩
        ⟨.workReg, K.fill u,
          matches_.map fun m ↦ (Term.eqTerm m.1 m.2.1, K.fill (applySubst m.2.2 m.2.1)),
          [], [], [],
          ⟨i,
            ((matches_.map fun m ↦ Term.eqTerm m.1 m.2.1 : List Term) : Multiset Term) + kRem,
            ((matches_.map fun m ↦ K.fill (applySubst m.2.2 m.2.1) : List Term) : Multiset Term) +
              wRem,
            o⟩⟩
  | transform (t u : Term) (iRem : Multiset Term)
      (matches_ : List (TermContext × Term × Subst)) (kRem w o : Multiset Term)
      (hne : matches_ ≠ [])
      (hunify : ∀ m ∈ matches_, unify t m.2.1 = some m.2.2)
      (hins : insensitive t kRem) :
      EnabledAction
        ⟨{Term.transformTerm t u} + iRem,
          ((matches_.map fun m ↦ m.1.fill m.2.1 : List Term) : Multiset Term) + kRem, w, o⟩
        ⟨.inReg, Term.transformTerm t u,
          matches_.map fun m ↦ (m.1.fill m.2.1, m.1.fill (applySubst m.2.2 u)),
          [], [], [],
          ⟨iRem,
            ((matches_.map fun m ↦ m.1.fill m.2.1 : List Term) : Multiset Term) + kRem,
            ((matches_.map fun m ↦ m.1.fill (applySubst m.2.2 u) : List Term) : Multiset Term) + w,
            o⟩⟩
  | addAtom1 (t : Term) (iRem k w o : Multiset Term) :
      EnabledAction ⟨{Term.addAtomTerm t} + iRem, k, w, o⟩
        ⟨.inReg, Term.addAtomTerm t, [], [], [t], [Term.unit],
          ⟨iRem, k + {t}, w, {Term.unit} + o⟩⟩
  | addAtom2 (t : Term) {i₁ k₁ w₁ o₁ : Multiset Term} {act : MeTTaAction}
      (hsub : EnabledAction ⟨i₁, k₁, w₁, o₁⟩ act) :
      EnabledAction ⟨i₁, {Term.addAtomTerm t} + k₁, w₁, o₁⟩
        ⟨act.trigReg, act.trigTerm, act.kbReads, Term.addAtomTerm t :: act.kbDels,
          Term.addAtomTerm t :: t :: act.kbAdds, Term.unit :: act.outAdds,
          ⟨act.target.i, {Term.addAtomTerm t} + ({t} + act.target.k),
            act.target.w, {Term.unit} + act.target.o⟩⟩
  | remAtom1 (t : Term) (iRem kRem w o : Multiset Term) :
      EnabledAction ⟨{Term.remAtomTerm t} + iRem, {t} + kRem, w, o⟩
        ⟨.inReg, Term.remAtomTerm t, [], [t], [], [Term.unit],
          ⟨iRem, kRem, w, {Term.unit} + o⟩⟩
  | remAtom2 (t : Term) {i₁ k₁ w₁ o₁ : Multiset Term} {act : MeTTaAction}
      (hsub : EnabledAction ⟨i₁, k₁, w₁, o₁⟩ act) :
      EnabledAction ⟨i₁, {Term.remAtomTerm t} + ({t} + k₁), w₁, o₁⟩
        ⟨act.trigReg, act.trigTerm, act.kbReads, Term.remAtomTerm t :: t :: act.kbDels,
          Term.remAtomTerm t :: act.kbAdds, Term.unit :: act.outAdds,
          ⟨act.target.i, {Term.remAtomTerm t} + act.target.k,
            act.target.w, {Term.unit} + act.target.o⟩⟩
  | output (u : Term) (i k wRem o : Multiset Term) (hins : insensitive u k) :
      EnabledAction ⟨i, k, {u} + wRem, o⟩
        ⟨.workReg, u, [], [], [], [u], ⟨i, k, wRem, {u} + o⟩⟩
  | builtinIn (expr res : Term) (iRem k w o : Multiset Term)
      (heval : evalBuiltin expr = some res) :
      EnabledAction ⟨{expr} + iRem, k, w, o⟩
        ⟨.inReg, expr, [], [], [], [res], ⟨iRem, k, w, {res} + o⟩⟩
  | builtinWork (expr res : Term) (i k wRem o : Multiset Term)
      (heval : evalBuiltin expr = some res) :
      EnabledAction ⟨i, k, {expr} + wRem, o⟩
        ⟨.workReg, expr, [], [], [], [res], ⟨i, k, wRem, {res} + o⟩⟩

/-- Exact equivalence between `MeTTaStep` and `EnabledAction`. -/
theorem mettaStep_iff_exists_enabledAction (S S' : MeTTaState) :
    MeTTaStep S S' ↔ ∃ act, EnabledAction S act ∧ act.target = S' := by
  constructor
  · intro h
    induction h with
    | query K t' iRem ms kRem w o hne hunify hins =>
        exact ⟨_, EnabledAction.query K t' iRem ms kRem w o hne hunify hins, rfl⟩
    | chain K u i ms kRem wRem o hne hunify hins =>
        exact ⟨_, EnabledAction.chain K u i ms kRem wRem o hne hunify hins, rfl⟩
    | transform t u iRem ms kRem w o hne hunify hins =>
        exact ⟨_, EnabledAction.transform t u iRem ms kRem w o hne hunify hins, rfl⟩
    | addAtom1 t iRem k w o =>
        exact ⟨_, EnabledAction.addAtom1 t iRem k w o, rfl⟩
    | addAtom2 t _ ih =>
        rcases ih with ⟨act, hact, htar⟩
        refine ⟨_, EnabledAction.addAtom2 t hact, ?_⟩
        simp [htar]
    | remAtom1 t iRem kRem w o =>
        exact ⟨_, EnabledAction.remAtom1 t iRem kRem w o, rfl⟩
    | remAtom2 t _ ih =>
        rcases ih with ⟨act, hact, htar⟩
        refine ⟨_, EnabledAction.remAtom2 t hact, ?_⟩
        simp [htar]
    | output u i k wRem o hins =>
        exact ⟨_, EnabledAction.output u i k wRem o hins, rfl⟩
    | builtinIn expr res iRem k w o heval =>
        exact ⟨_, EnabledAction.builtinIn expr res iRem k w o heval, rfl⟩
    | builtinWork expr res i k wRem o heval =>
        exact ⟨_, EnabledAction.builtinWork expr res i k wRem o heval, rfl⟩
  · rintro ⟨act, hact, rfl⟩
    induction hact with
    | query K t' iRem ms kRem w o hne hunify hins =>
        exact MeTTaStep.query K t' iRem ms kRem w o hne hunify hins
    | chain K u i ms kRem wRem o hne hunify hins =>
        exact MeTTaStep.chain K u i ms kRem wRem o hne hunify hins
    | transform t u iRem ms kRem w o hne hunify hins =>
        exact MeTTaStep.transform t u iRem ms kRem w o hne hunify hins
    | addAtom1 t iRem k w o => exact MeTTaStep.addAtom1 t iRem k w o
    | addAtom2 t _ ih => exact MeTTaStep.addAtom2 t ih
    | remAtom1 t iRem kRem w o => exact MeTTaStep.remAtom1 t iRem kRem w o
    | remAtom2 t _ ih => exact MeTTaStep.remAtom2 t ih
    | output u i k wRem o hins => exact MeTTaStep.output u i k wRem o hins
    | builtinIn expr res iRem k w o heval => exact MeTTaStep.builtinIn expr res iRem k w o heval
    | builtinWork expr res i k wRem o heval =>
        exact MeTTaStep.builtinWork expr res i k wRem o heval

/-- Register accounting invariants satisfied by every enabled MeTTa action. -/
theorem EnabledAction.accounting {S : MeTTaState} {act : MeTTaAction}
    (h : EnabledAction S act) :
    (match act.trigReg with
      | .inReg =>
          S.i = {act.trigTerm} + act.target.i ∧
          act.target.w = (act.kbReads.map Prod.snd : List Term) + S.w
      | .workReg =>
          act.target.i = S.i ∧
          ∃ wRem, S.w = {act.trigTerm} + wRem ∧
            act.target.w = (act.kbReads.map Prod.snd : List Term) + wRem) ∧
    act.target.o = (act.outAdds : List Term) + S.o ∧
    ∃ kRem,
      S.k = (act.kbReads.map Prod.fst : List Term) + (act.kbDels : List Term) + kRem ∧
      act.target.k = (act.kbReads.map Prod.fst : List Term) + (act.kbAdds : List Term) + kRem := by
  induction h with
  | query K t' iRem ms kRem w o _ _ _ =>
      refine ⟨⟨rfl, by simp [List.map_map, Function.comp_def]⟩, by simp, kRem,
        by simp [List.map_map, Function.comp_def], by simp [List.map_map, Function.comp_def]⟩
  | chain K u i ms kRem wRem o _ _ _ =>
      refine ⟨⟨rfl, wRem, rfl, by simp [List.map_map, Function.comp_def]⟩, by simp, kRem,
        by simp [List.map_map, Function.comp_def], by simp [List.map_map, Function.comp_def]⟩
  | transform t u iRem ms kRem w o _ _ _ =>
      refine ⟨⟨rfl, by simp [List.map_map, Function.comp_def]⟩, by simp, kRem,
        by simp [List.map_map, Function.comp_def], by simp [List.map_map, Function.comp_def]⟩
  | addAtom1 t iRem k w o =>
      refine ⟨⟨rfl, by simp⟩, by simp, k, by simp, by simp [add_comm]⟩
  | addAtom2 t _ ih =>
      rcases ih with ⟨hiw, ho, kRem, hk1, hk2⟩
      dsimp only at ho hk1 hk2
      refine ⟨hiw, ?_, kRem, ?_, ?_⟩
      · dsimp only
        rw [ho]
        simp only [← Multiset.cons_coe, Multiset.singleton_add, Multiset.cons_add]
      · dsimp only
        rw [hk1]
        simp only [← Multiset.cons_coe, Multiset.singleton_add, Multiset.cons_add,
          Multiset.add_cons]
      · dsimp only
        rw [hk2]
        simp only [← Multiset.cons_coe, Multiset.singleton_add, Multiset.cons_add,
          Multiset.add_cons]
        exact Multiset.cons_swap _ _ _
  | remAtom1 t iRem kRem w o =>
      refine ⟨⟨rfl, by simp⟩, by simp, kRem, by simp, by simp⟩
  | remAtom2 t _ ih =>
      rcases ih with ⟨hiw, ho, kRem, hk1, hk2⟩
      dsimp only at ho hk1 hk2
      refine ⟨hiw, ?_, kRem, ?_, ?_⟩
      · dsimp only
        rw [ho]
        simp only [← Multiset.cons_coe, Multiset.singleton_add, Multiset.cons_add]
      · dsimp only
        rw [hk1]
        simp only [← Multiset.cons_coe, Multiset.singleton_add, Multiset.cons_add,
          Multiset.add_cons]
        exact Multiset.cons_swap _ _ _
      · dsimp only
        rw [hk2]
        simp only [← Multiset.cons_coe, Multiset.singleton_add, Multiset.cons_add,
          Multiset.add_cons]
  | output u i k wRem o _ =>
      refine ⟨⟨rfl, wRem, rfl, by simp⟩, by simp, k, by simp, by simp⟩
  | builtinIn expr res iRem k w o _ =>
      refine ⟨⟨rfl, by simp⟩, by simp, k, by simp, by simp⟩
  | builtinWork expr res i k wRem o _ =>
      refine ⟨⟨rfl, wRem, rfl, by simp⟩, by simp, k, by simp, by simp⟩

section Finiteness

private theorem finite_prod_set {α β : Type*} {A : Set α} {B : Set β}
    (hA : A.Finite) (hB : B.Finite) : (A ×ˢ B).Finite := by
  refine (hA.biUnion fun a _ ↦ hB.image fun b ↦ (a, b)).subset ?_
  rintro ⟨a, b⟩ ⟨ha, hb⟩
  simp only [Set.mem_iUnion, Set.mem_image]
  exact ⟨a, ha, b, hb, rfl⟩

private theorem finite_multiset_mem {α : Type*} (m : Multiset α) :
    {x | x ∈ m}.Finite := by
  classical
  exact m.toFinset.finite_toSet.subset (fun _ hx ↦ Multiset.mem_toFinset.mpr hx)

private theorem finite_lists_length_le {α : Type*} {A : Set α} (hA : A.Finite) :
    ∀ n : ℕ, { l : List α | l.length ≤ n ∧ ∀ x ∈ l, x ∈ A }.Finite
  | 0 => by
      refine (Set.finite_singleton ([] : List α)).subset ?_
      intro l ⟨hlen, _⟩
      exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
  | n + 1 => by
      have ih := finite_lists_length_le hA n
      refine ((Set.finite_singleton ([] : List α)).union
        ((finite_prod_set hA ih).image fun p ↦ p.1 :: p.2)).subset ?_
      intro l ⟨hlen, hmem⟩
      cases l with
      | nil => exact Or.inl rfl
      | cons x xs =>
          refine Or.inr ⟨(x, xs), ⟨hmem x (by simp), Nat.le_of_succ_le_succ hlen,
            fun y hy ↦ hmem y (by simp [hy])⟩, rfl⟩

private def eqMatchPool (dc : TermContext × Term) : Term → Set Term
  | .list [.atom (.builtin .eq), t₁, u₁] =>
      match unify dc.2 t₁ with
      | some σ => {dc.1.fill (applySubst σ u₁)}
      | none => ∅
  | _ => ∅

private def transformMatchPool (k : Multiset Term) : Term → Set Term
  | .list [.atom (.builtin .transform), t, u] =>
      ⋃ kTerm ∈ {x | x ∈ k},
        ⋃ dc ∈ {p | p ∈ TermContext.contextDecomps kTerm},
          match unify t dc.2 with
          | some σ => {dc.1.fill (applySubst σ u)}
          | none => ∅
  | _ => ∅

/-- Finite candidate pool of workspace outputs that any `Query`, `Chain`, or `Transform` rule
can generate from a state `S`. -/
private def workOutPool (S : MeTTaState) : Set Term :=
  (⋃ trig ∈ ({t | t ∈ S.i} ∪ {t | t ∈ S.w}),
    ⋃ dc ∈ {p | p ∈ TermContext.contextDecomps trig},
      ⋃ kTerm ∈ {t | t ∈ S.k}, eqMatchPool dc kTerm) ∪
  (⋃ tr ∈ {t | t ∈ S.i}, transformMatchPool S.k tr)

private theorem finite_eqMatchPool (dc : TermContext × Term) (kTerm : Term) :
    (eqMatchPool dc kTerm).Finite := by
  cases kTerm with
  | list l =>
      rcases l with _ | ⟨a, l₁⟩
      · exact Set.finite_empty
      · cases a with
        | atom a' =>
            cases a' with
            | builtin b =>
                cases b <;> try exact Set.finite_empty
                rcases l₁ with _ | ⟨t₁, l₂⟩
                · exact Set.finite_empty
                · rcases l₂ with _ | ⟨u₁, l₃⟩
                  · exact Set.finite_empty
                  · cases l₃ with
                    | nil =>
                        dsimp only [eqMatchPool]
                        cases unify dc.2 t₁
                        · exact Set.finite_empty
                        · exact Set.finite_singleton _
                    | cons _ _ => exact Set.finite_empty
            | ground _ | var _ => exact Set.finite_empty
        | list _ | mset _ | listComp _ _ _ | msetComp _ _ _ => exact Set.finite_empty
  | atom _ | mset _ | listComp _ _ _ | msetComp _ _ _ => exact Set.finite_empty

private theorem finite_transformMatchPool (k : Multiset Term) (tr : Term) :
    (transformMatchPool k tr).Finite := by
  have hk : {x | x ∈ k}.Finite := finite_multiset_mem k
  cases tr with
  | list l =>
      rcases l with _ | ⟨a, l₁⟩
      · exact Set.finite_empty
      · cases a with
        | atom a' =>
            cases a' with
            | builtin b =>
                cases b <;> try exact Set.finite_empty
                rcases l₁ with _ | ⟨t, l₂⟩
                · exact Set.finite_empty
                · rcases l₂ with _ | ⟨u, l₃⟩
                  · exact Set.finite_empty
                  · cases l₃ with
                    | nil =>
                        dsimp only [transformMatchPool]
                        refine hk.biUnion fun kTerm _ ↦ ?_
                        refine (TermContext.contextDecomps kTerm).finite_toSet.biUnion
                          fun dc _ ↦ ?_
                        cases unify t dc.2
                        · exact Set.finite_empty
                        · exact Set.finite_singleton _
                    | cons _ _ => exact Set.finite_empty
            | ground _ | var _ => exact Set.finite_empty
        | list _ | mset _ | listComp _ _ _ | msetComp _ _ _ => exact Set.finite_empty
  | atom _ | mset _ | listComp _ _ _ | msetComp _ _ _ => exact Set.finite_empty

private theorem finite_workOutPool (S : MeTTaState) : (workOutPool S).Finite := by
  have hi : {t | t ∈ S.i}.Finite := finite_multiset_mem S.i
  have hw : {t | t ∈ S.w}.Finite := finite_multiset_mem S.w
  have hk : {t | t ∈ S.k}.Finite := finite_multiset_mem S.k
  refine Set.Finite.union ?_ (hi.biUnion fun tr _ ↦ finite_transformMatchPool S.k tr)
  refine (hi.union hw).biUnion fun trig _ ↦ ?_
  refine (TermContext.contextDecomps trig).finite_toSet.biUnion fun dc _ ↦ ?_
  exact hk.biUnion fun kTerm _ ↦ finite_eqMatchPool dc kTerm

private theorem transformMatchPool_mono {k₁ k₂ : Multiset Term}
    (hk : ∀ x ∈ k₁, x ∈ k₂) (tr : Term) :
    transformMatchPool k₁ tr ⊆ transformMatchPool k₂ tr := by
  cases tr with
  | list l =>
      rcases l with _ | ⟨a, l₁⟩
      · exact Set.Subset.rfl
      · cases a with
        | atom a' =>
            cases a' with
            | builtin b =>
                cases b <;> try exact Set.Subset.rfl
                rcases l₁ with _ | ⟨t, l₂⟩
                · exact Set.Subset.rfl
                · rcases l₂ with _ | ⟨u, l₃⟩
                  · exact Set.Subset.rfl
                  · cases l₃ with
                    | nil =>
                        intro y hy
                        simp only [transformMatchPool, Set.mem_iUnion, Set.mem_ofPred_eq] at hy ⊢
                        rcases hy with ⟨kTerm, hkTerm, dc, hdc, h⟩
                        exact ⟨kTerm, hk kTerm hkTerm, dc, hdc, h⟩
                    | cons _ _ => exact Set.Subset.rfl
            | ground _ | var _ => exact Set.Subset.rfl
        | list _ | mset _ | listComp _ _ _ | msetComp _ _ _ => exact Set.Subset.rfl
  | atom _ | mset _ | listComp _ _ _ | msetComp _ _ _ => exact Set.Subset.rfl

private theorem workOutPool_mono_k {i k₁ k₂ w o : Multiset Term}
    (hk : ∀ x ∈ k₁, x ∈ k₂) :
    workOutPool ⟨i, k₁, w, o⟩ ⊆ workOutPool ⟨i, k₂, w, o⟩ := by
  intro y hy
  rcases hy with h1 | h2
  · left
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq] at h1 ⊢
    rcases h1 with ⟨trig, htrig, dc, hdc, kTerm, hkTerm, hy'⟩
    exact ⟨trig, htrig, dc, hdc, kTerm, hk kTerm hkTerm, hy'⟩
  · right
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at h2 ⊢
    rcases h2 with ⟨tr, htr, hy'⟩
    exact ⟨tr, htr, transformMatchPool_mono hk tr hy'⟩

private def actionBounds (S : MeTTaState) (act : MeTTaAction) : Prop :=
  (act.trigTerm ∈ S.i ∨ act.trigTerm ∈ S.w) ∧
  act.kbReads.length ≤ S.k.card ∧
  (∀ p ∈ act.kbReads, p.1 ∈ S.k ∧ p.2 ∈ workOutPool S) ∧
  act.kbDels.length ≤ 2 * S.k.card ∧
  (∀ d ∈ act.kbDels, d ∈ S.k) ∧
  act.kbAdds.length ≤ 2 * S.k.card + 1 ∧
  (∀ a ∈ act.kbAdds, a ∈ S.k ∨ Term.addAtomTerm a ∈ S.i ∨ Term.addAtomTerm a ∈ S.k) ∧
  act.outAdds.length ≤ S.k.card + 1 ∧
  (∀ o ∈ act.outAdds, o = Term.unit ∨ o ∈ S.w ∨
    ∃ e, (e ∈ S.i ∨ e ∈ S.w) ∧ evalBuiltin e = some o)

private theorem enabledAction_bounds {S : MeTTaState} {act : MeTTaAction}
    (h : EnabledAction S act) : actionBounds S act := by
  induction h with
  | query K t' iRem ms kRem w o _ hunify _ =>
      refine ⟨Or.inl (by simp), ?_, ?_, by simp, by simp, by simp, by simp, by simp, by simp⟩
      · simp [Multiset.card_add]
      · intro p hp
        rcases List.mem_map.mp hp with ⟨m, hm, rfl⟩
        refine ⟨Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr
          (List.mem_map.mpr ⟨m, hm, rfl⟩))), ?_⟩
        left
        simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq]
        refine ⟨K.fill t', Or.inl (by simp), (K, t'),
          (TermContext.mem_contextDecomps_iff _ _ _).mpr rfl, Term.eqTerm m.1 m.2.1,
          Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr
            (List.mem_map.mpr ⟨m, hm, rfl⟩))), ?_⟩
        simp [eqMatchPool, Term.eqTerm_eq_list, hunify m hm]
  | chain K u i ms kRem wRem o _ hunify _ =>
      refine ⟨Or.inr (by simp), ?_, ?_, by simp, by simp, by simp, by simp, by simp, by simp⟩
      · simp [Multiset.card_add]
      · intro p hp
        rcases List.mem_map.mp hp with ⟨m, hm, rfl⟩
        refine ⟨Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr
          (List.mem_map.mpr ⟨m, hm, rfl⟩))), ?_⟩
        left
        simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq]
        refine ⟨K.fill u, Or.inr (by simp), (K, u),
          (TermContext.mem_contextDecomps_iff _ _ _).mpr rfl, Term.eqTerm m.1 m.2.1,
          Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr
            (List.mem_map.mpr ⟨m, hm, rfl⟩))), ?_⟩
        simp [eqMatchPool, Term.eqTerm_eq_list, hunify m hm]
  | transform t u iRem ms kRem w o _ hunify _ =>
      refine ⟨Or.inl (by simp), ?_, ?_, by simp, by simp, by simp, by simp, by simp, by simp⟩
      · simp [Multiset.card_add]
      · intro p hp
        rcases List.mem_map.mp hp with ⟨m, hm, rfl⟩
        refine ⟨Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr
          (List.mem_map.mpr ⟨m, hm, rfl⟩))), ?_⟩
        right
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
        refine ⟨Term.transformTerm t u, by simp, ?_⟩
        simp only [Term.transformTerm_eq_list, transformMatchPool, Set.mem_iUnion,
          Set.mem_ofPred_eq]
        refine ⟨m.1.fill m.2.1, Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr
          (List.mem_map.mpr ⟨m, hm, rfl⟩))), (m.1, m.2.1),
          (TermContext.mem_contextDecomps_iff _ _ _).mpr rfl, ?_⟩
        simp [hunify m hm]
  | addAtom1 t iRem k w o =>
      refine ⟨Or.inl (by simp), by simp, by simp, by simp, by simp, by simp, ?_, by simp, ?_⟩
      · intro a ha; simp only [List.mem_singleton] at ha; subst ha; exact Or.inr (Or.inl (by simp))
      · intro x hx; simp only [List.mem_singleton] at hx; exact Or.inl hx
  | addAtom2 t _hsub ih =>
      rename_i i₁ k₁ w₁ o₁ act₁
      rcases ih with ⟨htrig, hrl, hrm, hdl, hdm, hal, ham, hol, hom⟩
      have hksub : ∀ x ∈ k₁, x ∈ ({Term.addAtomTerm t} + k₁) := fun x hx ↦
        Multiset.mem_add.mpr (Or.inr hx)
      have hcard : ({Term.addAtomTerm t} + k₁ : Multiset Term).card = k₁.card + 1 := by
        rw [Multiset.card_add, Multiset.card_singleton, add_comm]
      dsimp only [MeTTaState.k] at hrl hdl hal hol
      refine ⟨htrig, by dsimp only; omega, ?_, by simp only [List.length_cons]; omega, ?_,
        by simp only [List.length_cons]; omega, ?_,
        by simp only [List.length_cons]; omega, ?_⟩
      · intro p hp
        exact ⟨hksub _ (hrm p hp).1, workOutPool_mono_k hksub (hrm p hp).2⟩
      · intro d hd
        simp only [List.mem_cons] at hd
        rcases hd with rfl | hd'
        · exact Multiset.mem_add.mpr (Or.inl (by simp))
        · exact hksub _ (hdm d hd')
      · intro a ha
        simp only [List.mem_cons] at ha
        rcases ha with rfl | rfl | ha'
        · exact Or.inl (Multiset.mem_add.mpr (Or.inl (by simp)))
        · exact Or.inr (Or.inr (Multiset.mem_add.mpr (Or.inl (by simp))))
        · rcases ham a ha' with h1 | h2 | h3
          · exact Or.inl (hksub _ h1)
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (hksub _ h3))
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact Or.inl rfl
        · exact hom x hx'
  | remAtom1 t iRem kRem w o =>
      refine ⟨Or.inl (by simp), by simp, by simp, by simp; omega, ?_,
        by simp, by simp, by simp, ?_⟩
      · intro d hd; simp only [List.mem_singleton] at hd; subst hd; simp
      · intro x hx; simp only [List.mem_singleton] at hx; exact Or.inl hx
  | remAtom2 t _hsub ih =>
      rename_i i₁ k₁ w₁ o₁ act₁
      rcases ih with ⟨htrig, hrl, hrm, hdl, hdm, hal, ham, hol, hom⟩
      have hksub : ∀ x ∈ k₁, x ∈ ({Term.remAtomTerm t} + ({t} + k₁)) := fun x hx ↦
        Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inr hx)))
      have hcard : ({Term.remAtomTerm t} + ({t} + k₁) : Multiset Term).card = k₁.card + 2 := by
        rw [Multiset.card_add, Multiset.card_add, Multiset.card_singleton, Multiset.card_singleton]
        omega
      dsimp only [MeTTaState.k] at hrl hdl hal hol
      refine ⟨htrig, by dsimp only; omega, ?_, by simp only [List.length_cons]; omega, ?_,
        by simp only [List.length_cons]; omega, ?_,
        by simp only [List.length_cons]; omega, ?_⟩
      · intro p hp
        exact ⟨hksub _ (hrm p hp).1, workOutPool_mono_k hksub (hrm p hp).2⟩
      · intro d hd
        simp only [List.mem_cons] at hd
        rcases hd with rfl | rfl | hd'
        · exact Multiset.mem_add.mpr (Or.inl (by simp))
        · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inl (by simp))))
        · exact hksub _ (hdm d hd')
      · intro a ha
        simp only [List.mem_cons] at ha
        rcases ha with rfl | ha'
        · exact Or.inl (Multiset.mem_add.mpr (Or.inl (by simp)))
        · rcases ham a ha' with h1 | h2 | h3
          · exact Or.inl (hksub _ h1)
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (hksub _ h3))
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact Or.inl rfl
        · exact hom x hx'
  | output u i k wRem o _ =>
      refine ⟨Or.inr (by simp), by simp, by simp, by simp, by simp, by simp, by simp, by simp, ?_⟩
      intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact Or.inr (Or.inl (by simp))
  | builtinIn expr res iRem k w o heval =>
      refine ⟨Or.inl (by simp), by simp, by simp, by simp, by simp, by simp, by simp, by simp, ?_⟩
      intro x hx
      simp only [List.mem_singleton] at hx; subst hx
      exact Or.inr (Or.inr ⟨expr, Or.inl (by simp), heval⟩)
  | builtinWork expr res i k wRem o heval =>
      refine ⟨Or.inr (by simp), by simp, by simp, by simp, by simp, by simp, by simp, by simp, ?_⟩
      intro x hx
      simp only [List.mem_singleton] at hx; subst hx
      exact Or.inr (Or.inr ⟨expr, Or.inr (by simp), heval⟩)

private def actionKey (act : MeTTaAction) :
    TriggerReg × Term × List (Term × Term) × List Term × List Term × List Term :=
  (act.trigReg, act.trigTerm, act.kbReads, act.kbDels, act.kbAdds, act.outAdds)

private theorem enabledAction_injOn_key (S : MeTTaState) :
    Set.InjOn actionKey { act : MeTTaAction | EnabledAction S act } := by
  intro a₁ ha₁ a₂ ha₂ hkey
  have h1 := EnabledAction.accounting ha₁
  have h2 := EnabledAction.accounting ha₂
  simp only [actionKey, Prod.mk.injEq] at hkey
  rcases hkey with ⟨hr, ht, hreads, hdels, hadds, houts⟩
  have htar : a₁.target = a₂.target := by
    ext : 1
    · rcases hreg : a₁.trigReg with _ | _
      · rw [hreg] at h1 hr
        rw [← hr] at h2
        have hi : {a₁.trigTerm} + a₁.target.i = {a₁.trigTerm} + a₂.target.i := by
          rw [← h1.1.1, ht, h2.1.1]
        exact add_left_cancel hi
      · rw [hreg] at h1 hr
        rw [← hr] at h2
        rw [h1.1.1, h2.1.1]
    · rcases h1.2.2 with ⟨kRem₁, hk1a, hk1b⟩
      rcases h2.2.2 with ⟨kRem₂, hk2a, hk2b⟩
      have hkrem : kRem₁ = kRem₂ := by
        have hEq : (a₁.kbReads.map Prod.fst : List Term) + (a₁.kbDels : List Term) + kRem₁ =
            (a₁.kbReads.map Prod.fst : List Term) + (a₁.kbDels : List Term) + kRem₂ := by
          rw [← hk1a, hreads, hdels, ← hk2a]
        exact add_left_cancel hEq
      rw [hk1b, hk2b, hreads, hadds, hkrem]
    · rcases hreg : a₁.trigReg with _ | _
      · rw [hreg] at h1 hr
        rw [← hr] at h2
        rw [h1.1.2, h2.1.2, hreads]
      · rw [hreg] at h1 hr
        rw [← hr] at h2
        rcases h1.1.2 with ⟨wRem₁, hw1a, hw1b⟩
        rcases h2.1.2 with ⟨wRem₂, hw2a, hw2b⟩
        have hwrem : wRem₁ = wRem₂ := by
          have hEq : {a₁.trigTerm} + wRem₁ = {a₁.trigTerm} + wRem₂ := by
            rw [← hw1a, ht, hw2a]
          exact add_left_cancel hEq
        rw [hw1b, hw2b, hreads, hwrem]
    · rw [h1.2.1, h2.2.1, houts]
  cases a₁; cases a₂
  simp only at hr ht hreads hdels hadds houts htar
  subst hr ht hreads hdels hadds houts htar
  rfl

/-- Every finite MeTTa state `S` has finitely many enabled transition actions. -/
theorem finite_enabledAction (S : MeTTaState) :
    { act : MeTTaAction | EnabledAction S act }.Finite := by
  have htrigReg : (Set.univ : Set TriggerReg).Finite := by
    refine ({TriggerReg.inReg, TriggerReg.workReg} : Set TriggerReg).toFinite.subset ?_
    intro r _; cases r <;> simp
  have hi : {t | t ∈ S.i}.Finite := finite_multiset_mem S.i
  have hw : {t | t ∈ S.w}.Finite := finite_multiset_mem S.w
  have hk : {t | t ∈ S.k}.Finite := finite_multiset_mem S.k
  have htrig : {t | t ∈ S.i ∨ t ∈ S.w}.Finite := hi.union hw
  have hreads : {l : List (Term × Term) |
      l.length ≤ S.k.card ∧ ∀ p ∈ l, p.1 ∈ S.k ∧ p.2 ∈ workOutPool S}.Finite :=
    finite_lists_length_le (finite_prod_set hk (finite_workOutPool S)) S.k.card
  have hdels : {l : List Term | l.length ≤ 2 * S.k.card ∧ ∀ d ∈ l, d ∈ S.k}.Finite :=
    finite_lists_length_le hk (2 * S.k.card)
  have haddPool : {a | a ∈ S.k ∨ Term.addAtomTerm a ∈ S.i ∨ Term.addAtomTerm a ∈ S.k}.Finite := by
    have hinj : Function.Injective Term.addAtomTerm := fun _ _ h ↦ Term.addAtomTerm_inj.mp h
    exact hk.union ((hi.preimage hinj.injOn).union (hk.preimage hinj.injOn))
  have hadds : {l : List Term | l.length ≤ 2 * S.k.card + 1 ∧
      ∀ a ∈ l, a ∈ S.k ∨ Term.addAtomTerm a ∈ S.i ∨ Term.addAtomTerm a ∈ S.k}.Finite :=
    finite_lists_length_le haddPool (2 * S.k.card + 1)
  have houtPool : {o | o = Term.unit ∨ o ∈ S.w ∨
      ∃ e, (e ∈ S.i ∨ e ∈ S.w) ∧ evalBuiltin e = some o}.Finite := by
    have hbi : (⋃ e ∈ ({t | t ∈ S.i} ∪ {t | t ∈ S.w}),
        match evalBuiltin e with | none => (∅ : Set Term) | some r => {r}).Finite := by
      refine (hi.union hw).biUnion fun e _ ↦ ?_
      cases evalBuiltin e with
      | none => exact Set.finite_empty
      | some r => exact Set.finite_singleton r
    refine ((Set.finite_singleton Term.unit).union (hw.union hbi)).subset ?_
    rintro o (rfl | hw' | ⟨e, he, heval⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hw')
    · refine Or.inr (Or.inr ?_)
      simp only [Set.mem_iUnion, Set.mem_union, Set.mem_ofPred_eq]
      exact ⟨e, he, by simp [heval]⟩
  have houts : {l : List Term | l.length ≤ S.k.card + 1 ∧
      ∀ o ∈ l, o = Term.unit ∨ o ∈ S.w ∨
        ∃ e, (e ∈ S.i ∨ e ∈ S.w) ∧ evalBuiltin e = some o}.Finite :=
    finite_lists_length_le houtPool (S.k.card + 1)
  have hkeyFin :
      (actionKey '' { act : MeTTaAction | EnabledAction S act }).Finite := by
    refine (finite_prod_set htrigReg (finite_prod_set htrig (finite_prod_set hreads
      (finite_prod_set hdels (finite_prod_set hadds houts))))).subset ?_
    rintro _ ⟨act, hact, rfl⟩
    have hb := enabledAction_bounds hact
    exact ⟨trivial, hb.1, ⟨hb.2.1, hb.2.2.1⟩, ⟨hb.2.2.2.1, hb.2.2.2.2.1⟩,
      ⟨hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1⟩, ⟨hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2⟩⟩
  exact Set.Finite.of_finite_image hkeyFin (enabledAction_injOn_key S)

/-- Noncomputable finite list of all enabled MeTTa transition actions out of `S`. -/
noncomputable def enabledActionsList (S : MeTTaState) : List MeTTaAction :=
  (finite_enabledAction S).toFinset.toList

theorem mem_enabledActionsList_iff {S : MeTTaState} {act : MeTTaAction} :
    act ∈ enabledActionsList S ↔ EnabledAction S act := by
  simp [enabledActionsList]

end Finiteness

section SemanticsAPI

@[simp] theorem mettaBarb_inReg (S : MeTTaState) (t : Term) :
    mettaBarb S (.inReg t) ↔ t ∈ S.i := Iff.rfl
@[simp] theorem mettaBarb_workReg (S : MeTTaState) (t : Term) :
    mettaBarb S (.workReg t) ↔ t ∈ S.w := Iff.rfl
@[simp] theorem mettaBarb_outReg (S : MeTTaState) (t : Term) :
    mettaBarb S (.outReg t) ↔ t ∈ S.o := Iff.rfl

@[simp] theorem mettaBarbedSystem_barb_iff (S : MeTTaState) (μ : MeTTaBarb) :
    mettaBarbedSystem.barb S μ ↔ mettaBarb S μ := Iff.rfl
@[simp] theorem mettaBarbedSystem_step_iff (S S' : MeTTaState) :
    mettaBarbedSystem.Step S S' ↔ MeTTaStep S S' := Iff.rfl

@[simp] theorem evalBuiltin_str (s : String) : evalBuiltin (.str s) = none := rfl
@[simp] theorem evalBuiltin_int64 (n : Int64) : evalBuiltin (.int64 n) = none := rfl
@[simp] theorem evalBuiltin_bool (b : Bool) : evalBuiltin (.bool b) = none := rfl
@[simp] theorem evalBuiltin_var (v : String) : evalBuiltin (.var v) = none := rfl
@[simp] theorem evalBuiltin_addAtomTerm (t : Term) : evalBuiltin (Term.addAtomTerm t) = none := rfl
@[simp] theorem evalBuiltin_remAtomTerm (t : Term) : evalBuiltin (Term.remAtomTerm t) = none := rfl
@[simp] theorem evalBuiltin_eqTerm (t u : Term) : evalBuiltin (Term.eqTerm t u) = none := rfl
@[simp] theorem evalBuiltin_transformTerm (t u : Term) :
    evalBuiltin (Term.transformTerm t u) = none := rfl
@[simp] theorem evalBuiltin_addTerm_int64 (n₁ n₂ : Int64) :
    evalBuiltin (Term.addTerm (.int64 n₁) (.int64 n₂)) = some (.int64 (n₁ + n₂)) := rfl
@[simp] theorem evalBuiltin_mulTerm_int64 (n₁ n₂ : Int64) :
    evalBuiltin (Term.mulTerm (.int64 n₁) (.int64 n₂)) = some (.int64 (n₁ * n₂)) := rfl
@[simp] theorem evalBuiltin_addTerm_str (s₁ s₂ : String) :
    evalBuiltin (Term.addTerm (.str s₁) (.str s₂)) = some (.str (s₁ ++ s₂)) := rfl

end SemanticsAPI

end Papers.arxiv_2305_17218

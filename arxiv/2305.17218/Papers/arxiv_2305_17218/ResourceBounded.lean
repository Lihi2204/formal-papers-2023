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

public import Papers.arxiv_2305_17218.MeTTaSemantics
public import Mathlib.Algebra.BigOperators.Group.List.Defs
public import Mathlib.Algebra.Group.Defs

/-!
# Operational Semantics of Resource-Bounded MeTTa (§6.3)

This module formalizes Section 6.3 of Meredith, Goertzel, Warrell, and Vandervorst,
"Meta-MeTTa: an operational semantics for MeTTa" (`arXiv:2305.17218`):

- Effort Objects `EO` as a commutative group (`[AddCommGroup EO] [LT EO]`), extended with `⊥`
  (`Option EO`, representing `EOs_⊥`, `main.tex:760`).
- Signed and unsigned register items `RBItem Key EO` (`t_{χ(p, eo)}` with term projection `.term`
  lifting `unify` and `insensitive`, `main.tex:762`).
- Five-register states `⟨i, k, w, o; eos⟩` (`RBState Key KeyHash EO`, `main.tex:764`).
- Cost-labeled small-step transitions `RBStep` covering all eight core rules (`Query`, `Chain`,
  `Transform`, `AddAtom1`, `AddAtom2`, `RemAtom1`, `RemAtom2`, `Output`) and all ten builtin rules
  (`BoolAdd1/2`, `BoolMult1/2`, `NumAdd1/2`, `NumMult1/2`, `StrAdd1/2`) (`main.tex:766-806`),
  with the typographical slips in `main.tex:771-806` sharply repaired (documented in `README.md`).
- Barbed reduction systems `rbBarbedSystem` (observing `i`, `w`, `o`) and `rbFullBarbedSystem`
  (observing `i`, `w`, `o`, `eos`), exact action characterization `EnabledRBAction`, and multiset
  accounting (paired with finite branching in `ResourceBoundedFinite.lean`).

## Main definitions

- `CostSpec`: key hash function `h(p)` and polymorphic cost functions `#(t)` and `#(σ)`.
- `RBItem`, `RBState`, `rbInsensitive`: signed/unsigned items and five-register states.
- `evalBuiltinCost`, `RBStep`: cost-labeled resource-bounded operational semantics.
- `RBBarb`, `rbBarbedSystem`, `RBFullBarb`, `rbFullBarbedSystem`: barbed reduction systems.
- `RBAction`, `EnabledRBAction`: action descriptors for the rholang commit-protocol compiler.

## Main results

- `rbStep_iff_exists_enabledRBAction`: exact 1-to-1 correspondence between `(∃ c, RBStep cs S c S')`
  and `EnabledRBAction`.
- `EnabledRBAction.accounting`: register and effort-object balance accounting invariants.
-/

public section

namespace Papers.arxiv_2305_17218

universe u v w

/-- Polymorphic key-hash and effort-object cost specification (§6.3.1, `main.tex:760-764`). -/
structure CostSpec (Key : Type u) (KeyHash : Type v) (EO : Type w) : Type (max u v w) where
  /-- Public hash `h(p)` associated with private key `p`. -/
  hash : Key → KeyHash
  /-- Effort-object cost `#(t)` of a MeTTa term `t`. -/
  costTerm : Term → EO
  /-- Effort-object cost `#(σ)` of a substitution `σ`. -/
  costSubst : Subst → EO

/-- An item stored in one of the four term registers `i, k, w, o` of resource-bounded MeTTa
(§6.3.1, `main.tex:762`): either an unsigned term `t` or a signed term `t_{χ(p, eo)}` carrying a
private key `p` and an optional attached effort-object budget `eo ∈ Option EO` (`none` = `⊥`). -/
inductive RBItem (Key : Type u) (EO : Type w) : Type (max u w) where
  | unsigned (t : Term) : RBItem Key EO
  | signed (t : Term) (p : Key) (eo : Option EO) : RBItem Key EO
  deriving DecidableEq

/-- Projection of an `RBItem` to its underlying MeTTa `Term`, lifting `unify` and `insensitive`
to signed terms as specified in §6.3.1 (`main.tex:762`). -/
@[expose]
def RBItem.term {Key : Type u} {EO : Type w} : RBItem Key EO → Term
  | .unsigned t => t
  | .signed t _ _ => t

/-- Lifted insensitivity predicate for resource-bounded knowledge bases (§6.3.1, `main.tex:762`). -/
@[expose]
def rbInsensitive {Key : Type u} {EO : Type w} (t : Term) (k : Multiset (RBItem Key EO)) : Prop :=
  insensitive t (k.map RBItem.term)

/-- Five-register state `⟨i, k, w, o; eos⟩` of resource-bounded MeTTa (§6.3.1, `main.tex:764`). -/
@[ext]
structure RBState (Key : Type u) (KeyHash : Type v) (EO : Type w) : Type (max u v w) where
  /-- Input register `i`. -/
  i : Multiset (RBItem Key EO)
  /-- Knowledge-base register `k`. -/
  k : Multiset (RBItem Key EO)
  /-- Workspace register `w`. -/
  w : Multiset (RBItem Key EO)
  /-- Output register `o`. -/
  o : Multiset (RBItem Key EO)
  /-- Effort-object ledger register `eos`, holding `(h(p), eo)` balance pairs. -/
  eos : Multiset (KeyHash × EO)
  deriving DecidableEq

/-- Partial evaluator for all ten resource-bounded builtin operations (§6.3.1, `main.tex:785-806`),
returning both the result term and the combined operand cost `#(x₁) + #(x₂)`. -/
@[expose]
def evalBuiltinCost {Key : Type u} {KeyHash : Type v} {EO : Type w} [AddCommGroup EO]
    (cs : CostSpec Key KeyHash EO) : Term → Option (Term × EO)
  | .list [.atom (.builtin .add), .atom (.ground (.bool b₁)), .atom (.ground (.bool b₂))] =>
      some (.bool (b₁ || b₂), cs.costTerm (.bool b₁) + cs.costTerm (.bool b₂))
  | .list [.atom (.builtin .mul), .atom (.ground (.bool b₁)), .atom (.ground (.bool b₂))] =>
      some (.bool (b₁ && b₂), cs.costTerm (.bool b₁) + cs.costTerm (.bool b₂))
  | .list [.atom (.builtin .add), .atom (.ground (.int64 n₁)), .atom (.ground (.int64 n₂))] =>
      some (.int64 (n₁ + n₂), cs.costTerm (.int64 n₁) + cs.costTerm (.int64 n₂))
  | .list [.atom (.builtin .mul), .atom (.ground (.int64 n₁)), .atom (.ground (.int64 n₂))] =>
      some (.int64 (n₁ * n₂), cs.costTerm (.int64 n₁) + cs.costTerm (.int64 n₂))
  | .list [.atom (.builtin .add), .atom (.ground (.uint64 n₁)), .atom (.ground (.uint64 n₂))] =>
      some (.uint64 (n₁ + n₂), cs.costTerm (.uint64 n₁) + cs.costTerm (.uint64 n₂))
  | .list [.atom (.builtin .mul), .atom (.ground (.uint64 n₁)), .atom (.ground (.uint64 n₂))] =>
      some (.uint64 (n₁ * n₂), cs.costTerm (.uint64 n₁) + cs.costTerm (.uint64 n₂))
  | .list [.atom (.builtin .add), .atom (.ground (.rat q₁)), .atom (.ground (.rat q₂))] =>
      some (.rat (q₁ + q₂), cs.costTerm (.rat q₁) + cs.costTerm (.rat q₂))
  | .list [.atom (.builtin .mul), .atom (.ground (.rat q₁)), .atom (.ground (.rat q₂))] =>
      some (.rat (q₁ * q₂), cs.costTerm (.rat q₁) + cs.costTerm (.rat q₂))
  | .list [.atom (.builtin .add), .atom (.ground (.str s₁)), .atom (.ground (.str s₂))] =>
      some (.str (s₁ ++ s₂), cs.costTerm (.str s₁) + cs.costTerm (.str s₂))
  | _ => none

/-- Cost-labeled small-step operational semantics `S ⟶[c] S'` of resource-bounded MeTTa (§6.3.1,
`main.tex:766-806`). Repairs minor typos in `main.tex:771-806` (detailed in `README.md`):
`u σ_i` in `Transform`'s cost, `w` on the LHS of `AddAtom1`, `eos₁'`/`eos₂'` in `RemAtom2`,
total cost `c + #(t)` in `AddAtom2`/`RemAtom2`, parenthesized `#(x₁) + #(x₂)` subtraction, `> 0`
budget checks on `*2` builtins, `χ(p, ⊥)` on workspace builtin triggers, and `w'` on the RHS of
`BoolMult2`/`NumMult2`/`StrAdd2`. -/
inductive RBStep {Key : Type u} {KeyHash : Type v} {EO : Type w}
    [AddCommGroup EO] [LT EO] (cs : CostSpec Key KeyHash EO) :
    RBState Key KeyHash EO → EO → RBState Key KeyHash EO → Prop where
  /-- `Query` (§6.3.1, `main.tex:767`). -/
  | query (K : TermContext) (t' : Term) (p : Key) (e e' : EO)
      (iRem : Multiset (RBItem Key EO))
      (matches_ : List (RBItem Key EO × Term × Term × Subst))
      (kRem w o : Multiset (RBItem Key EO)) (eosRem : Multiset (KeyHash × EO))
      (hne : matches_ ≠ [])
      (hmatch : ∀ m ∈ matches_,
        m.1.term = Term.eqTerm m.2.1 m.2.2.1 ∧ unify t' m.2.1 = some m.2.2.2)
      (hins : rbInsensitive t' kRem)
      (hpos : 0 < (e' + e) -
        (matches_.map fun m ↦
          cs.costSubst m.2.2.2 + cs.costTerm (applySubst m.2.2.2 m.2.2.1)).sum) :
      RBStep cs
        ⟨{.signed (K.fill t') p (some e)} + iRem,
          ((matches_.map Prod.fst : List (RBItem Key EO)) : Multiset (RBItem Key EO)) + kRem,
          w, o, {(cs.hash p, e')} + eosRem⟩
        (matches_.map fun m ↦ cs.costSubst m.2.2.2 + cs.costTerm (applySubst m.2.2.2 m.2.2.1)).sum
        ⟨iRem,
          ((matches_.map Prod.fst : List (RBItem Key EO)) : Multiset (RBItem Key EO)) + kRem,
          ((matches_.map fun m ↦
              RBItem.signed (K.fill (applySubst m.2.2.2 m.2.2.1)) p none :
              List (RBItem Key EO)) : Multiset (RBItem Key EO)) + w,
          o,
          {(cs.hash p, (e' + e) -
            (matches_.map fun m ↦
              cs.costSubst m.2.2.2 + cs.costTerm (applySubst m.2.2.2 m.2.2.1)).sum)} + eosRem⟩
  /-- `Chain` (§6.3.1, `main.tex:769`). -/
  | chain (K : TermContext) (u : Term) (p : Key) (e : EO)
      (i : Multiset (RBItem Key EO))
      (matches_ : List (RBItem Key EO × Term × Term × Subst))
      (kRem wRem o : Multiset (RBItem Key EO)) (eosRem : Multiset (KeyHash × EO))
      (hne : matches_ ≠ [])
      (hmatch : ∀ m ∈ matches_,
        m.1.term = Term.eqTerm m.2.1 m.2.2.1 ∧ unify u m.2.1 = some m.2.2.2)
      (hins : rbInsensitive u kRem)
      (hpos : 0 < e -
        (matches_.map fun m ↦
          cs.costSubst m.2.2.2 + cs.costTerm (applySubst m.2.2.2 m.2.2.1)).sum) :
      RBStep cs
        ⟨i,
          ((matches_.map Prod.fst : List (RBItem Key EO)) : Multiset (RBItem Key EO)) + kRem,
          {.signed (K.fill u) p none} + wRem, o, {(cs.hash p, e)} + eosRem⟩
        (matches_.map fun m ↦ cs.costSubst m.2.2.2 + cs.costTerm (applySubst m.2.2.2 m.2.2.1)).sum
        ⟨i,
          ((matches_.map Prod.fst : List (RBItem Key EO)) : Multiset (RBItem Key EO)) + kRem,
          ((matches_.map fun m ↦
              RBItem.signed (K.fill (applySubst m.2.2.2 m.2.2.1)) p none :
              List (RBItem Key EO)) : Multiset (RBItem Key EO)) + wRem,
          o,
          {(cs.hash p, e -
            (matches_.map fun m ↦
              cs.costSubst m.2.2.2 + cs.costTerm (applySubst m.2.2.2 m.2.2.1)).sum)} + eosRem⟩
  /-- `Transform` (§6.3.1, `main.tex:771`). -/
  | transform (t u : Term) (p : Key) (e e' : EO)
      (iRem : Multiset (RBItem Key EO))
      (matches_ : List (RBItem Key EO × TermContext × Term × Subst))
      (kRem w o : Multiset (RBItem Key EO)) (eosRem : Multiset (KeyHash × EO))
      (hne : matches_ ≠ [])
      (hmatch : ∀ m ∈ matches_,
        m.1.term = m.2.1.fill m.2.2.1 ∧ unify t m.2.2.1 = some m.2.2.2)
      (hins : rbInsensitive t kRem)
      (hpos : 0 < (e' + e) -
        (matches_.map fun m ↦ cs.costSubst m.2.2.2 + cs.costTerm (applySubst m.2.2.2 u)).sum) :
      RBStep cs
        ⟨{.signed (Term.transformTerm t u) p (some e)} + iRem,
          ((matches_.map Prod.fst : List (RBItem Key EO)) : Multiset (RBItem Key EO)) + kRem,
          w, o, {(cs.hash p, e')} + eosRem⟩
        (matches_.map fun m ↦ cs.costSubst m.2.2.2 + cs.costTerm (applySubst m.2.2.2 u)).sum
        ⟨iRem,
          ((matches_.map Prod.fst : List (RBItem Key EO)) : Multiset (RBItem Key EO)) + kRem,
          ((matches_.map fun m ↦
              RBItem.signed (m.2.1.fill (applySubst m.2.2.2 u)) p none :
              List (RBItem Key EO)) : Multiset (RBItem Key EO)) + w,
          o,
          {(cs.hash p, (e' + e) -
            (matches_.map fun m ↦
              cs.costSubst m.2.2.2 + cs.costTerm (applySubst m.2.2.2 u)).sum)} + eosRem⟩
  /-- `AddAtom1` (§6.3.1, `main.tex:773`). -/
  | addAtom1 (t : Term) (p : Key) (e e' : EO)
      (iRem k w o : Multiset (RBItem Key EO)) (eosRem : Multiset (KeyHash × EO))
      (hpos : 0 < (e + e') - cs.costTerm t) :
      RBStep cs
        ⟨{.signed (Term.addAtomTerm t) p (some e)} + iRem, k, w, o, {(cs.hash p, e')} + eosRem⟩
        (cs.costTerm t)
        ⟨iRem, {.unsigned t} + k, w, {.unsigned Term.unit} + o,
          {(cs.hash p, (e + e') - cs.costTerm t)} + eosRem⟩
  /-- `AddAtom2` (§6.3.1, `main.tex:775`). -/
  | addAtom2 (t : Term) (p : Key) (e c : EO)
      {i₁ k₁ w₁ o₁ i₂ k₂ w₂ o₂ : Multiset (RBItem Key EO)}
      {eos₁ eos₂ : Multiset (KeyHash × EO)}
      (hsub : RBStep cs ⟨i₁, k₁, w₁, o₁, eos₁⟩ c ⟨i₂, k₂, w₂, o₂, eos₂⟩)
      (hpos : 0 < e - cs.costTerm t) :
      RBStep cs
        ⟨i₁, {.signed (Term.addAtomTerm t) p none} + k₁, w₁, o₁, {(cs.hash p, e)} + eos₁⟩
        (c + cs.costTerm t)
        ⟨i₂, {.signed (Term.addAtomTerm t) p none} + {.signed t p none} + k₂, w₂,
          {.unsigned Term.unit} + o₂, {(cs.hash p, e - cs.costTerm t)} + eos₂⟩
  /-- `RemAtom1` (§6.3.1, `main.tex:776`). -/
  | remAtom1 (t : Term) (kItem : RBItem Key EO) (p : Key) (e e' : EO)
      (iRem kRem w o : Multiset (RBItem Key EO)) (eosRem : Multiset (KeyHash × EO))
      (hkterm : kItem.term = t)
      (hpos : 0 < (e + e') - cs.costTerm t) :
      RBStep cs
        ⟨{.signed (Term.remAtomTerm t) p (some e)} + iRem, {kItem} + kRem, w, o,
          {(cs.hash p, e')} + eosRem⟩
        (cs.costTerm t)
        ⟨iRem, kRem, w, {.unsigned Term.unit} + o,
          {(cs.hash p, (e + e') - cs.costTerm t)} + eosRem⟩
  /-- `RemAtom2` (§6.3.1, `main.tex:778`). -/
  | remAtom2 (t : Term) (kItem : RBItem Key EO) (p : Key) (e c : EO)
      {i₁ k₁ w₁ o₁ i₂ k₂ w₂ o₂ : Multiset (RBItem Key EO)}
      {eos₁ eos₂ : Multiset (KeyHash × EO)}
      (hkterm : kItem.term = t)
      (hsub : RBStep cs ⟨i₁, k₁, w₁, o₁, eos₁⟩ c ⟨i₂, k₂, w₂, o₂, eos₂⟩)
      (hpos : 0 < e - cs.costTerm t) :
      RBStep cs
        ⟨i₁, {.signed (Term.remAtomTerm t) p none} + {kItem} + k₁, w₁, o₁,
          {(cs.hash p, e)} + eos₁⟩
        (c + cs.costTerm t)
        ⟨i₂, {.signed (Term.remAtomTerm t) p none} + k₂, w₂,
          {.unsigned Term.unit} + o₂, {(cs.hash p, e - cs.costTerm t)} + eos₂⟩
  /-- `Output` (§6.3.1, `main.tex:780`). -/
  | output (u : Term) (p : Key) (e : EO)
      (i k wRem o : Multiset (RBItem Key EO)) (eosRem : Multiset (KeyHash × EO))
      (hins : rbInsensitive u k)
      (hpos : 0 < e - cs.costTerm u) :
      RBStep cs
        ⟨i, k, {.signed u p none} + wRem, o, {(cs.hash p, e)} + eosRem⟩
        (cs.costTerm u)
        ⟨i, k, wRem, {.unsigned u} + o, {(cs.hash p, e - cs.costTerm u)} + eosRem⟩
  /-- Resource-bounded builtin evaluation from input register `i` (`*1` rules,
  `main.tex:786,790,795,798,803`). -/
  | builtinIn (expr res : Term) (cost : EO) (p : Key) (e e' : EO)
      (iRem k w o : Multiset (RBItem Key EO)) (eosRem : Multiset (KeyHash × EO))
      (heval : evalBuiltinCost cs expr = some (res, cost))
      (hpos : 0 < (e + e') - cost) :
      RBStep cs
        ⟨{.signed expr p (some e)} + iRem, k, w, o, {(cs.hash p, e')} + eosRem⟩
        cost
        ⟨iRem, k, w, {.unsigned res} + o, {(cs.hash p, (e + e') - cost)} + eosRem⟩
  /-- Resource-bounded builtin evaluation from workspace register `w` (`*2` rules,
  `main.tex:788,792,797,800,805`). -/
  | builtinWork (expr res : Term) (cost : EO) (p : Key) (e : EO)
      (i k wRem o : Multiset (RBItem Key EO)) (eosRem : Multiset (KeyHash × EO))
      (heval : evalBuiltinCost cs expr = some (res, cost))
      (hpos : 0 < e - cost) :
      RBStep cs
        ⟨i, k, {.signed expr p none} + wRem, o, {(cs.hash p, e)} + eosRem⟩
        cost
        ⟨i, k, wRem, {.unsigned res} + o, {(cs.hash p, e - cost)} + eosRem⟩

namespace RBStep

variable {Key : Type u} {KeyHash : Type v} {EO : Type w} [AddCommGroup EO] [LT EO]
variable {cs : CostSpec Key KeyHash EO}

/-- Resource-bounded `BoolAdd1` (§6.3.1, `main.tex:786`). -/
theorem boolAdd1 (b₁ b₂ : Bool) (p : Key) (e e' : EO)
    (iRem k w o : Multiset (RBItem Key EO)) (eosRem : Multiset (KeyHash × EO))
    (hpos : 0 < (e + e') - (cs.costTerm (.bool b₁) + cs.costTerm (.bool b₂))) :
    RBStep cs
      ⟨{.signed (Term.addTerm (.bool b₁) (.bool b₂)) p (some e)} + iRem, k, w, o,
        {(cs.hash p, e')} + eosRem⟩
      (cs.costTerm (.bool b₁) + cs.costTerm (.bool b₂))
      ⟨iRem, k, w, {.unsigned (.bool (b₁ || b₂))} + o,
        {(cs.hash p, (e + e') - (cs.costTerm (.bool b₁) + cs.costTerm (.bool b₂)))} + eosRem⟩ :=
  .builtinIn _ _ _ p e e' iRem k w o eosRem rfl hpos

/-- Resource-bounded `BoolAdd2` (§6.3.1, `main.tex:788`). -/
theorem boolAdd2 (b₁ b₂ : Bool) (p : Key) (e : EO)
    (i k wRem o : Multiset (RBItem Key EO)) (eosRem : Multiset (KeyHash × EO))
    (hpos : 0 < e - (cs.costTerm (.bool b₁) + cs.costTerm (.bool b₂))) :
    RBStep cs
      ⟨i, k, {.signed (Term.addTerm (.bool b₁) (.bool b₂)) p none} + wRem, o,
        {(cs.hash p, e)} + eosRem⟩
      (cs.costTerm (.bool b₁) + cs.costTerm (.bool b₂))
      ⟨i, k, wRem, {.unsigned (.bool (b₁ || b₂))} + o,
        {(cs.hash p, e - (cs.costTerm (.bool b₁) + cs.costTerm (.bool b₂)))} + eosRem⟩ :=
  .builtinWork _ _ _ p e i k wRem o eosRem rfl hpos

/-- Resource-bounded `BoolMult1` (§6.3.1, `main.tex:790`). -/
theorem boolMult1 (b₁ b₂ : Bool) (p : Key) (e e' : EO)
    (iRem k w o : Multiset (RBItem Key EO)) (eosRem : Multiset (KeyHash × EO))
    (hpos : 0 < (e + e') - (cs.costTerm (.bool b₁) + cs.costTerm (.bool b₂))) :
    RBStep cs
      ⟨{.signed (Term.mulTerm (.bool b₁) (.bool b₂)) p (some e)} + iRem, k, w, o,
        {(cs.hash p, e')} + eosRem⟩
      (cs.costTerm (.bool b₁) + cs.costTerm (.bool b₂))
      ⟨iRem, k, w, {.unsigned (.bool (b₁ && b₂))} + o,
        {(cs.hash p, (e + e') - (cs.costTerm (.bool b₁) + cs.costTerm (.bool b₂)))} + eosRem⟩ :=
  .builtinIn _ _ _ p e e' iRem k w o eosRem rfl hpos

/-- Resource-bounded `BoolMult2` (§6.3.1, `main.tex:792`). -/
theorem boolMult2 (b₁ b₂ : Bool) (p : Key) (e : EO)
    (i k wRem o : Multiset (RBItem Key EO)) (eosRem : Multiset (KeyHash × EO))
    (hpos : 0 < e - (cs.costTerm (.bool b₁) + cs.costTerm (.bool b₂))) :
    RBStep cs
      ⟨i, k, {.signed (Term.mulTerm (.bool b₁) (.bool b₂)) p none} + wRem, o,
        {(cs.hash p, e)} + eosRem⟩
      (cs.costTerm (.bool b₁) + cs.costTerm (.bool b₂))
      ⟨i, k, wRem, {.unsigned (.bool (b₁ && b₂))} + o,
        {(cs.hash p, e - (cs.costTerm (.bool b₁) + cs.costTerm (.bool b₂)))} + eosRem⟩ :=
  .builtinWork _ _ _ p e i k wRem o eosRem rfl hpos

/-- Resource-bounded `NumAdd1` on `Int64` (§6.3.1, `main.tex:795`). -/
theorem numAdd1Int64 (n₁ n₂ : Int64) (p : Key) (e e' : EO)
    (iRem k w o : Multiset (RBItem Key EO)) (eosRem : Multiset (KeyHash × EO))
    (hpos : 0 < (e + e') - (cs.costTerm (.int64 n₁) + cs.costTerm (.int64 n₂))) :
    RBStep cs
      ⟨{.signed (Term.addTerm (.int64 n₁) (.int64 n₂)) p (some e)} + iRem, k, w, o,
        {(cs.hash p, e')} + eosRem⟩
      (cs.costTerm (.int64 n₁) + cs.costTerm (.int64 n₂))
      ⟨iRem, k, w, {.unsigned (.int64 (n₁ + n₂))} + o,
        {(cs.hash p, (e + e') - (cs.costTerm (.int64 n₁) + cs.costTerm (.int64 n₂)))} + eosRem⟩ :=
  .builtinIn _ _ _ p e e' iRem k w o eosRem rfl hpos

/-- Resource-bounded `NumAdd2` on `Int64` (§6.3.1, `main.tex:797`). -/
theorem numAdd2Int64 (n₁ n₂ : Int64) (p : Key) (e : EO)
    (i k wRem o : Multiset (RBItem Key EO)) (eosRem : Multiset (KeyHash × EO))
    (hpos : 0 < e - (cs.costTerm (.int64 n₁) + cs.costTerm (.int64 n₂))) :
    RBStep cs
      ⟨i, k, {.signed (Term.addTerm (.int64 n₁) (.int64 n₂)) p none} + wRem, o,
        {(cs.hash p, e)} + eosRem⟩
      (cs.costTerm (.int64 n₁) + cs.costTerm (.int64 n₂))
      ⟨i, k, wRem, {.unsigned (.int64 (n₁ + n₂))} + o,
        {(cs.hash p, e - (cs.costTerm (.int64 n₁) + cs.costTerm (.int64 n₂)))} + eosRem⟩ :=
  .builtinWork _ _ _ p e i k wRem o eosRem rfl hpos

/-- Resource-bounded `NumMult1` on `Int64` (§6.3.1, `main.tex:798`). -/
theorem numMult1Int64 (n₁ n₂ : Int64) (p : Key) (e e' : EO)
    (iRem k w o : Multiset (RBItem Key EO)) (eosRem : Multiset (KeyHash × EO))
    (hpos : 0 < (e + e') - (cs.costTerm (.int64 n₁) + cs.costTerm (.int64 n₂))) :
    RBStep cs
      ⟨{.signed (Term.mulTerm (.int64 n₁) (.int64 n₂)) p (some e)} + iRem, k, w, o,
        {(cs.hash p, e')} + eosRem⟩
      (cs.costTerm (.int64 n₁) + cs.costTerm (.int64 n₂))
      ⟨iRem, k, w, {.unsigned (.int64 (n₁ * n₂))} + o,
        {(cs.hash p, (e + e') - (cs.costTerm (.int64 n₁) + cs.costTerm (.int64 n₂)))} + eosRem⟩ :=
  .builtinIn _ _ _ p e e' iRem k w o eosRem rfl hpos

/-- Resource-bounded `NumMult2` on `Int64` (§6.3.1, `main.tex:800`). -/
theorem numMult2Int64 (n₁ n₂ : Int64) (p : Key) (e : EO)
    (i k wRem o : Multiset (RBItem Key EO)) (eosRem : Multiset (KeyHash × EO))
    (hpos : 0 < e - (cs.costTerm (.int64 n₁) + cs.costTerm (.int64 n₂))) :
    RBStep cs
      ⟨i, k, {.signed (Term.mulTerm (.int64 n₁) (.int64 n₂)) p none} + wRem, o,
        {(cs.hash p, e)} + eosRem⟩
      (cs.costTerm (.int64 n₁) + cs.costTerm (.int64 n₂))
      ⟨i, k, wRem, {.unsigned (.int64 (n₁ * n₂))} + o,
        {(cs.hash p, e - (cs.costTerm (.int64 n₁) + cs.costTerm (.int64 n₂)))} + eosRem⟩ :=
  .builtinWork _ _ _ p e i k wRem o eosRem rfl hpos

/-- Resource-bounded `NumAdd1` on `UInt64` (§6.3.1, `main.tex:795`). -/
theorem numAdd1UInt64 (n₁ n₂ : UInt64) (p : Key) (e e' : EO)
    (iRem k w o : Multiset (RBItem Key EO)) (eosRem : Multiset (KeyHash × EO))
    (hpos : 0 < (e + e') - (cs.costTerm (.uint64 n₁) + cs.costTerm (.uint64 n₂))) :
    RBStep cs
      ⟨{.signed (Term.addTerm (.uint64 n₁) (.uint64 n₂)) p (some e)} + iRem, k, w, o,
        {(cs.hash p, e')} + eosRem⟩
      (cs.costTerm (.uint64 n₁) + cs.costTerm (.uint64 n₂))
      ⟨iRem, k, w, {.unsigned (.uint64 (n₁ + n₂))} + o,
        {(cs.hash p, (e + e') - (cs.costTerm (.uint64 n₁) + cs.costTerm (.uint64 n₂)))} +
          eosRem⟩ :=
  .builtinIn _ _ _ p e e' iRem k w o eosRem rfl hpos

/-- Resource-bounded `NumAdd2` on `UInt64` (§6.3.1, `main.tex:797`). -/
theorem numAdd2UInt64 (n₁ n₂ : UInt64) (p : Key) (e : EO)
    (i k wRem o : Multiset (RBItem Key EO)) (eosRem : Multiset (KeyHash × EO))
    (hpos : 0 < e - (cs.costTerm (.uint64 n₁) + cs.costTerm (.uint64 n₂))) :
    RBStep cs
      ⟨i, k, {.signed (Term.addTerm (.uint64 n₁) (.uint64 n₂)) p none} + wRem, o,
        {(cs.hash p, e)} + eosRem⟩
      (cs.costTerm (.uint64 n₁) + cs.costTerm (.uint64 n₂))
      ⟨i, k, wRem, {.unsigned (.uint64 (n₁ + n₂))} + o,
        {(cs.hash p, e - (cs.costTerm (.uint64 n₁) + cs.costTerm (.uint64 n₂)))} + eosRem⟩ :=
  .builtinWork _ _ _ p e i k wRem o eosRem rfl hpos

/-- Resource-bounded `NumMult1` on `UInt64` (§6.3.1, `main.tex:798`). -/
theorem numMult1UInt64 (n₁ n₂ : UInt64) (p : Key) (e e' : EO)
    (iRem k w o : Multiset (RBItem Key EO)) (eosRem : Multiset (KeyHash × EO))
    (hpos : 0 < (e + e') - (cs.costTerm (.uint64 n₁) + cs.costTerm (.uint64 n₂))) :
    RBStep cs
      ⟨{.signed (Term.mulTerm (.uint64 n₁) (.uint64 n₂)) p (some e)} + iRem, k, w, o,
        {(cs.hash p, e')} + eosRem⟩
      (cs.costTerm (.uint64 n₁) + cs.costTerm (.uint64 n₂))
      ⟨iRem, k, w, {.unsigned (.uint64 (n₁ * n₂))} + o,
        {(cs.hash p, (e + e') - (cs.costTerm (.uint64 n₁) + cs.costTerm (.uint64 n₂)))} +
          eosRem⟩ :=
  .builtinIn _ _ _ p e e' iRem k w o eosRem rfl hpos

/-- Resource-bounded `NumMult2` on `UInt64` (§6.3.1, `main.tex:800`). -/
theorem numMult2UInt64 (n₁ n₂ : UInt64) (p : Key) (e : EO)
    (i k wRem o : Multiset (RBItem Key EO)) (eosRem : Multiset (KeyHash × EO))
    (hpos : 0 < e - (cs.costTerm (.uint64 n₁) + cs.costTerm (.uint64 n₂))) :
    RBStep cs
      ⟨i, k, {.signed (Term.mulTerm (.uint64 n₁) (.uint64 n₂)) p none} + wRem, o,
        {(cs.hash p, e)} + eosRem⟩
      (cs.costTerm (.uint64 n₁) + cs.costTerm (.uint64 n₂))
      ⟨i, k, wRem, {.unsigned (.uint64 (n₁ * n₂))} + o,
        {(cs.hash p, e - (cs.costTerm (.uint64 n₁) + cs.costTerm (.uint64 n₂)))} + eosRem⟩ :=
  .builtinWork _ _ _ p e i k wRem o eosRem rfl hpos

/-- Resource-bounded `NumAdd1` on `ℚ` (§6.3.1, `main.tex:795`). -/
theorem numAdd1Rat (q₁ q₂ : ℚ) (p : Key) (e e' : EO)
    (iRem k w o : Multiset (RBItem Key EO)) (eosRem : Multiset (KeyHash × EO))
    (hpos : 0 < (e + e') - (cs.costTerm (.rat q₁) + cs.costTerm (.rat q₂))) :
    RBStep cs
      ⟨{.signed (Term.addTerm (.rat q₁) (.rat q₂)) p (some e)} + iRem, k, w, o,
        {(cs.hash p, e')} + eosRem⟩
      (cs.costTerm (.rat q₁) + cs.costTerm (.rat q₂))
      ⟨iRem, k, w, {.unsigned (.rat (q₁ + q₂))} + o,
        {(cs.hash p, (e + e') - (cs.costTerm (.rat q₁) + cs.costTerm (.rat q₂)))} + eosRem⟩ :=
  .builtinIn _ _ _ p e e' iRem k w o eosRem rfl hpos

/-- Resource-bounded `NumAdd2` on `ℚ` (§6.3.1, `main.tex:797`). -/
theorem numAdd2Rat (q₁ q₂ : ℚ) (p : Key) (e : EO)
    (i k wRem o : Multiset (RBItem Key EO)) (eosRem : Multiset (KeyHash × EO))
    (hpos : 0 < e - (cs.costTerm (.rat q₁) + cs.costTerm (.rat q₂))) :
    RBStep cs
      ⟨i, k, {.signed (Term.addTerm (.rat q₁) (.rat q₂)) p none} + wRem, o,
        {(cs.hash p, e)} + eosRem⟩
      (cs.costTerm (.rat q₁) + cs.costTerm (.rat q₂))
      ⟨i, k, wRem, {.unsigned (.rat (q₁ + q₂))} + o,
        {(cs.hash p, e - (cs.costTerm (.rat q₁) + cs.costTerm (.rat q₂)))} + eosRem⟩ :=
  .builtinWork _ _ _ p e i k wRem o eosRem rfl hpos

/-- Resource-bounded `NumMult1` on `ℚ` (§6.3.1, `main.tex:798`). -/
theorem numMult1Rat (q₁ q₂ : ℚ) (p : Key) (e e' : EO)
    (iRem k w o : Multiset (RBItem Key EO)) (eosRem : Multiset (KeyHash × EO))
    (hpos : 0 < (e + e') - (cs.costTerm (.rat q₁) + cs.costTerm (.rat q₂))) :
    RBStep cs
      ⟨{.signed (Term.mulTerm (.rat q₁) (.rat q₂)) p (some e)} + iRem, k, w, o,
        {(cs.hash p, e')} + eosRem⟩
      (cs.costTerm (.rat q₁) + cs.costTerm (.rat q₂))
      ⟨iRem, k, w, {.unsigned (.rat (q₁ * q₂))} + o,
        {(cs.hash p, (e + e') - (cs.costTerm (.rat q₁) + cs.costTerm (.rat q₂)))} + eosRem⟩ :=
  .builtinIn _ _ _ p e e' iRem k w o eosRem rfl hpos

/-- Resource-bounded `NumMult2` on `ℚ` (§6.3.1, `main.tex:800`). -/
theorem numMult2Rat (q₁ q₂ : ℚ) (p : Key) (e : EO)
    (i k wRem o : Multiset (RBItem Key EO)) (eosRem : Multiset (KeyHash × EO))
    (hpos : 0 < e - (cs.costTerm (.rat q₁) + cs.costTerm (.rat q₂))) :
    RBStep cs
      ⟨i, k, {.signed (Term.mulTerm (.rat q₁) (.rat q₂)) p none} + wRem, o,
        {(cs.hash p, e)} + eosRem⟩
      (cs.costTerm (.rat q₁) + cs.costTerm (.rat q₂))
      ⟨i, k, wRem, {.unsigned (.rat (q₁ * q₂))} + o,
        {(cs.hash p, e - (cs.costTerm (.rat q₁) + cs.costTerm (.rat q₂)))} + eosRem⟩ :=
  .builtinWork _ _ _ p e i k wRem o eosRem rfl hpos

/-- Resource-bounded `StrAdd1` (§6.3.1, `main.tex:803`). -/
theorem strAdd1 (s₁ s₂ : String) (p : Key) (e e' : EO)
    (iRem k w o : Multiset (RBItem Key EO)) (eosRem : Multiset (KeyHash × EO))
    (hpos : 0 < (e + e') - (cs.costTerm (.str s₁) + cs.costTerm (.str s₂))) :
    RBStep cs
      ⟨{.signed (Term.addTerm (.str s₁) (.str s₂)) p (some e)} + iRem, k, w, o,
        {(cs.hash p, e')} + eosRem⟩
      (cs.costTerm (.str s₁) + cs.costTerm (.str s₂))
      ⟨iRem, k, w, {.unsigned (.str (s₁ ++ s₂))} + o,
        {(cs.hash p, (e + e') - (cs.costTerm (.str s₁) + cs.costTerm (.str s₂)))} + eosRem⟩ :=
  .builtinIn _ _ _ p e e' iRem k w o eosRem rfl hpos

/-- Resource-bounded `StrAdd2` (§6.3.1, `main.tex:805`). -/
theorem strAdd2 (s₁ s₂ : String) (p : Key) (e : EO)
    (i k wRem o : Multiset (RBItem Key EO)) (eosRem : Multiset (KeyHash × EO))
    (hpos : 0 < e - (cs.costTerm (.str s₁) + cs.costTerm (.str s₂))) :
    RBStep cs
      ⟨i, k, {.signed (Term.addTerm (.str s₁) (.str s₂)) p none} + wRem, o,
        {(cs.hash p, e)} + eosRem⟩
      (cs.costTerm (.str s₁) + cs.costTerm (.str s₂))
      ⟨i, k, wRem, {.unsigned (.str (s₁ ++ s₂))} + o,
        {(cs.hash p, e - (cs.costTerm (.str s₁) + cs.costTerm (.str s₂)))} + eosRem⟩ :=
  .builtinWork _ _ _ p e i k wRem o eosRem rfl hpos

end RBStep

/-- Observable barbs of resource-bounded MeTTa states matching §5 and §7.2 (`main.tex:892`):
items residing in `i`, `w`, or `o`. -/
inductive RBBarb (Key : Type u) (EO : Type w) : Type (max u w) where
  | inReg (item : RBItem Key EO) : RBBarb Key EO
  | workReg (item : RBItem Key EO) : RBBarb Key EO
  | outReg (item : RBItem Key EO) : RBBarb Key EO
  deriving DecidableEq

/-- Extended observable barbs of resource-bounded MeTTa states also observing effort-object
balances in `eos` (channel `c` of §7.3.1, `main.tex:903`). -/
inductive RBFullBarb (Key : Type u) (KeyHash : Type v) (EO : Type w) : Type (max u v w) where
  | inReg (item : RBItem Key EO) : RBFullBarb Key KeyHash EO
  | workReg (item : RBItem Key EO) : RBFullBarb Key KeyHash EO
  | outReg (item : RBItem Key EO) : RBFullBarb Key KeyHash EO
  | eosReg (entry : KeyHash × EO) : RBFullBarb Key KeyHash EO
  deriving DecidableEq

/-- Immediate barb predicate on `i`, `w`, `o` for resource-bounded MeTTa states. -/
@[expose]
def rbBarb {Key : Type u} {KeyHash : Type v} {EO : Type w}
    (S : RBState Key KeyHash EO) : RBBarb Key EO → Prop
  | .inReg item => item ∈ S.i
  | .workReg item => item ∈ S.w
  | .outReg item => item ∈ S.o

/-- Immediate barb predicate on `i`, `w`, `o`, and `eos` for resource-bounded MeTTa states. -/
@[expose]
def rbFullBarb {Key : Type u} {KeyHash : Type v} {EO : Type w}
    (S : RBState Key KeyHash EO) : RBFullBarb Key KeyHash EO → Prop
  | .inReg item => item ∈ S.i
  | .workReg item => item ∈ S.w
  | .outReg item => item ∈ S.o
  | .eosReg entry => entry ∈ S.eos

/-- Unlabeled (existentially cost-erased) single-step relation `S ⟶ S'` of resource-bounded
MeTTa used in barbed bisimulation (§7.4). -/
@[expose]
def RBStepAny {Key : Type u} {KeyHash : Type v} {EO : Type w}
    [AddCommGroup EO] [LT EO] (cs : CostSpec Key KeyHash EO)
    (S S' : RBState Key KeyHash EO) : Prop :=
  ∃ c, RBStep cs S c S'

/-- Barbed reduction system of resource-bounded MeTTa observing `i`, `w`, `o` barbs (§6.3, §7.4). -/
@[expose]
def rbBarbedSystem {Key : Type u} {KeyHash : Type v} {EO : Type w}
    [AddCommGroup EO] [LT EO] (cs : CostSpec Key KeyHash EO) :
    BarbedSystem (RBState Key KeyHash EO) (RBBarb Key EO) :=
  BarbedSystem.ofStep (RBStepAny cs) rbBarb

/-- Barbed reduction system of resource-bounded MeTTa observing `i`, `w`, `o`, and `eos` barbs. -/
@[expose]
def rbFullBarbedSystem {Key : Type u} {KeyHash : Type v} {EO : Type w}
    [AddCommGroup EO] [LT EO] (cs : CostSpec Key KeyHash EO) :
    BarbedSystem (RBState Key KeyHash EO) (RBFullBarb Key KeyHash EO) :=
  BarbedSystem.ofStep (RBStepAny cs) rbFullBarb

/-- Protocol action descriptor summarizing a single enabled resource-bounded MeTTa transition.
`eosUpdates` lists `(h(p), oldBal, newBal)` balance updates consumed by the linear join guard and
re-emitted to channel `c` inside the `if (budget > 0)` branch. -/
@[ext]
structure RBAction (Key : Type u) (KeyHash : Type v) (EO : Type w) : Type (max u v w) where
  /-- Trigger register (`i` or `w`). -/
  trigReg : TriggerReg
  /-- Trigger item consumed from `trigReg`. -/
  trigItem : RBItem Key EO
  /-- Balance updates `(h(p), oldBal, newBal)` consumed from `eos` and re-emitted after `if`. -/
  eosUpdates : List (KeyHash × EO × EO)
  /-- `(kItem, workOut)` pairs read from `k`, forwarded to `w`, and restored to `k` via `new s`. -/
  kbReads : List (RBItem Key EO × RBItem Key EO)
  /-- Items consumed from `k` (`RemAtom1` / `RemAtom2` / `AddAtom2`). -/
  kbDels : List (RBItem Key EO)
  /-- Items added to `k` (`AddAtom1` / `AddAtom2` / `RemAtom2`). -/
  kbAdds : List (RBItem Key EO)
  /-- Items added to `o`. -/
  outAdds : List (RBItem Key EO)
  /-- Post-transition resource-bounded MeTTa state `S'`. -/
  target : RBState Key KeyHash EO
  deriving DecidableEq

/-- Inductive characterization of `RBAction`s enabled at state `S`, mirroring `RBStep` 1-to-1
while exposing the exact rholang commit-protocol parameters. -/
inductive EnabledRBAction {Key : Type u} {KeyHash : Type v} {EO : Type w}
    [AddCommGroup EO] [LT EO] (cs : CostSpec Key KeyHash EO) :
    RBState Key KeyHash EO → RBAction Key KeyHash EO → Prop where
  | query (K : TermContext) (t' : Term) (p : Key) (e e' : EO)
      (iRem : Multiset (RBItem Key EO))
      (matches_ : List (RBItem Key EO × Term × Term × Subst))
      (kRem w o : Multiset (RBItem Key EO)) (eosRem : Multiset (KeyHash × EO))
      (hne : matches_ ≠ [])
      (hmatch : ∀ m ∈ matches_,
        m.1.term = Term.eqTerm m.2.1 m.2.2.1 ∧ unify t' m.2.1 = some m.2.2.2)
      (hins : rbInsensitive t' kRem)
      (hpos : 0 < (e' + e) -
        (matches_.map fun m ↦
          cs.costSubst m.2.2.2 + cs.costTerm (applySubst m.2.2.2 m.2.2.1)).sum) :
      EnabledRBAction cs
        ⟨{.signed (K.fill t') p (some e)} + iRem,
          ((matches_.map Prod.fst : List (RBItem Key EO)) : Multiset (RBItem Key EO)) + kRem,
          w, o, {(cs.hash p, e')} + eosRem⟩
        ⟨.inReg, .signed (K.fill t') p (some e),
          [(cs.hash p, e', (e' + e) -
            (matches_.map fun m ↦
              cs.costSubst m.2.2.2 + cs.costTerm (applySubst m.2.2.2 m.2.2.1)).sum)],
          matches_.map fun m ↦ (m.1, .signed (K.fill (applySubst m.2.2.2 m.2.2.1)) p none),
          [], [], [],
          ⟨iRem,
            ((matches_.map Prod.fst : List (RBItem Key EO)) : Multiset (RBItem Key EO)) + kRem,
            ((matches_.map fun m ↦
                RBItem.signed (K.fill (applySubst m.2.2.2 m.2.2.1)) p none :
                List (RBItem Key EO)) : Multiset (RBItem Key EO)) + w,
            o,
            {(cs.hash p, (e' + e) -
              (matches_.map fun m ↦
                cs.costSubst m.2.2.2 + cs.costTerm (applySubst m.2.2.2 m.2.2.1)).sum)} + eosRem⟩⟩
  | chain (K : TermContext) (u : Term) (p : Key) (e : EO)
      (i : Multiset (RBItem Key EO))
      (matches_ : List (RBItem Key EO × Term × Term × Subst))
      (kRem wRem o : Multiset (RBItem Key EO)) (eosRem : Multiset (KeyHash × EO))
      (hne : matches_ ≠ [])
      (hmatch : ∀ m ∈ matches_,
        m.1.term = Term.eqTerm m.2.1 m.2.2.1 ∧ unify u m.2.1 = some m.2.2.2)
      (hins : rbInsensitive u kRem)
      (hpos : 0 < e -
        (matches_.map fun m ↦
          cs.costSubst m.2.2.2 + cs.costTerm (applySubst m.2.2.2 m.2.2.1)).sum) :
      EnabledRBAction cs
        ⟨i,
          ((matches_.map Prod.fst : List (RBItem Key EO)) : Multiset (RBItem Key EO)) + kRem,
          {.signed (K.fill u) p none} + wRem, o, {(cs.hash p, e)} + eosRem⟩
        ⟨.workReg, .signed (K.fill u) p none,
          [(cs.hash p, e, e -
            (matches_.map fun m ↦
              cs.costSubst m.2.2.2 + cs.costTerm (applySubst m.2.2.2 m.2.2.1)).sum)],
          matches_.map fun m ↦ (m.1, .signed (K.fill (applySubst m.2.2.2 m.2.2.1)) p none),
          [], [], [],
          ⟨i,
            ((matches_.map Prod.fst : List (RBItem Key EO)) : Multiset (RBItem Key EO)) + kRem,
            ((matches_.map fun m ↦
                RBItem.signed (K.fill (applySubst m.2.2.2 m.2.2.1)) p none :
                List (RBItem Key EO)) : Multiset (RBItem Key EO)) + wRem,
            o,
            {(cs.hash p, e -
              (matches_.map fun m ↦
                cs.costSubst m.2.2.2 + cs.costTerm (applySubst m.2.2.2 m.2.2.1)).sum)} + eosRem⟩⟩
  | transform (t u : Term) (p : Key) (e e' : EO)
      (iRem : Multiset (RBItem Key EO))
      (matches_ : List (RBItem Key EO × TermContext × Term × Subst))
      (kRem w o : Multiset (RBItem Key EO)) (eosRem : Multiset (KeyHash × EO))
      (hne : matches_ ≠ [])
      (hmatch : ∀ m ∈ matches_,
        m.1.term = m.2.1.fill m.2.2.1 ∧ unify t m.2.2.1 = some m.2.2.2)
      (hins : rbInsensitive t kRem)
      (hpos : 0 < (e' + e) -
        (matches_.map fun m ↦ cs.costSubst m.2.2.2 + cs.costTerm (applySubst m.2.2.2 u)).sum) :
      EnabledRBAction cs
        ⟨{.signed (Term.transformTerm t u) p (some e)} + iRem,
          ((matches_.map Prod.fst : List (RBItem Key EO)) : Multiset (RBItem Key EO)) + kRem,
          w, o, {(cs.hash p, e')} + eosRem⟩
        ⟨.inReg, .signed (Term.transformTerm t u) p (some e),
          [(cs.hash p, e', (e' + e) -
            (matches_.map fun m ↦
              cs.costSubst m.2.2.2 + cs.costTerm (applySubst m.2.2.2 u)).sum)],
          matches_.map fun m ↦ (m.1, .signed (m.2.1.fill (applySubst m.2.2.2 u)) p none),
          [], [], [],
          ⟨iRem,
            ((matches_.map Prod.fst : List (RBItem Key EO)) : Multiset (RBItem Key EO)) + kRem,
            ((matches_.map fun m ↦
                RBItem.signed (m.2.1.fill (applySubst m.2.2.2 u)) p none :
                List (RBItem Key EO)) : Multiset (RBItem Key EO)) + w,
            o,
            {(cs.hash p, (e' + e) -
              (matches_.map fun m ↦
                cs.costSubst m.2.2.2 + cs.costTerm (applySubst m.2.2.2 u)).sum)} + eosRem⟩⟩
  | addAtom1 (t : Term) (p : Key) (e e' : EO)
      (iRem k w o : Multiset (RBItem Key EO)) (eosRem : Multiset (KeyHash × EO))
      (hpos : 0 < (e + e') - cs.costTerm t) :
      EnabledRBAction cs
        ⟨{.signed (Term.addAtomTerm t) p (some e)} + iRem, k, w, o, {(cs.hash p, e')} + eosRem⟩
        ⟨.inReg, .signed (Term.addAtomTerm t) p (some e),
          [(cs.hash p, e', (e + e') - cs.costTerm t)],
          [], [], [.unsigned t], [.unsigned Term.unit],
          ⟨iRem, {.unsigned t} + k, w, {.unsigned Term.unit} + o,
            {(cs.hash p, (e + e') - cs.costTerm t)} + eosRem⟩⟩
  | addAtom2 (t : Term) (p : Key) (e : EO)
      {i₁ k₁ w₁ o₁ : Multiset (RBItem Key EO)} {eos₁ : Multiset (KeyHash × EO)}
      {act₁ : RBAction Key KeyHash EO}
      (hsub : EnabledRBAction cs ⟨i₁, k₁, w₁, o₁, eos₁⟩ act₁)
      (hpos : 0 < e - cs.costTerm t) :
      EnabledRBAction cs
        ⟨i₁, {.signed (Term.addAtomTerm t) p none} + k₁, w₁, o₁, {(cs.hash p, e)} + eos₁⟩
        ⟨act₁.trigReg, act₁.trigItem,
          (cs.hash p, e, e - cs.costTerm t) :: act₁.eosUpdates,
          act₁.kbReads,
          .signed (Term.addAtomTerm t) p none :: act₁.kbDels,
          .signed (Term.addAtomTerm t) p none :: .signed t p none :: act₁.kbAdds,
          .unsigned Term.unit :: act₁.outAdds,
          ⟨act₁.target.i,
            {.signed (Term.addAtomTerm t) p none} + {.signed t p none} + act₁.target.k,
            act₁.target.w,
            {.unsigned Term.unit} + act₁.target.o,
            {(cs.hash p, e - cs.costTerm t)} + act₁.target.eos⟩⟩
  | remAtom1 (t : Term) (kItem : RBItem Key EO) (p : Key) (e e' : EO)
      (iRem kRem w o : Multiset (RBItem Key EO)) (eosRem : Multiset (KeyHash × EO))
      (hkterm : kItem.term = t)
      (hpos : 0 < (e + e') - cs.costTerm t) :
      EnabledRBAction cs
        ⟨{.signed (Term.remAtomTerm t) p (some e)} + iRem, {kItem} + kRem, w, o,
          {(cs.hash p, e')} + eosRem⟩
        ⟨.inReg, .signed (Term.remAtomTerm t) p (some e),
          [(cs.hash p, e', (e + e') - cs.costTerm t)],
          [], [kItem], [], [.unsigned Term.unit],
          ⟨iRem, kRem, w, {.unsigned Term.unit} + o,
            {(cs.hash p, (e + e') - cs.costTerm t)} + eosRem⟩⟩
  | remAtom2 (t : Term) (kItem : RBItem Key EO) (p : Key) (e : EO)
      {i₁ k₁ w₁ o₁ : Multiset (RBItem Key EO)} {eos₁ : Multiset (KeyHash × EO)}
      {act₁ : RBAction Key KeyHash EO}
      (hkterm : kItem.term = t)
      (hsub : EnabledRBAction cs ⟨i₁, k₁, w₁, o₁, eos₁⟩ act₁)
      (hpos : 0 < e - cs.costTerm t) :
      EnabledRBAction cs
        ⟨i₁, {.signed (Term.remAtomTerm t) p none} + {kItem} + k₁, w₁, o₁,
          {(cs.hash p, e)} + eos₁⟩
        ⟨act₁.trigReg, act₁.trigItem,
          (cs.hash p, e, e - cs.costTerm t) :: act₁.eosUpdates,
          act₁.kbReads,
          .signed (Term.remAtomTerm t) p none :: kItem :: act₁.kbDels,
          .signed (Term.remAtomTerm t) p none :: act₁.kbAdds,
          .unsigned Term.unit :: act₁.outAdds,
          ⟨act₁.target.i,
            {.signed (Term.remAtomTerm t) p none} + act₁.target.k,
            act₁.target.w,
            {.unsigned Term.unit} + act₁.target.o,
            {(cs.hash p, e - cs.costTerm t)} + act₁.target.eos⟩⟩
  | output (u : Term) (p : Key) (e : EO)
      (i k wRem o : Multiset (RBItem Key EO)) (eosRem : Multiset (KeyHash × EO))
      (hins : rbInsensitive u k)
      (hpos : 0 < e - cs.costTerm u) :
      EnabledRBAction cs
        ⟨i, k, {.signed u p none} + wRem, o, {(cs.hash p, e)} + eosRem⟩
        ⟨.workReg, .signed u p none,
          [(cs.hash p, e, e - cs.costTerm u)],
          [], [], [], [.unsigned u],
          ⟨i, k, wRem, {.unsigned u} + o, {(cs.hash p, e - cs.costTerm u)} + eosRem⟩⟩
  | builtinIn (expr res : Term) (cost : EO) (p : Key) (e e' : EO)
      (iRem k w o : Multiset (RBItem Key EO)) (eosRem : Multiset (KeyHash × EO))
      (heval : evalBuiltinCost cs expr = some (res, cost))
      (hpos : 0 < (e + e') - cost) :
      EnabledRBAction cs
        ⟨{.signed expr p (some e)} + iRem, k, w, o, {(cs.hash p, e')} + eosRem⟩
        ⟨.inReg, .signed expr p (some e),
          [(cs.hash p, e', (e + e') - cost)],
          [], [], [], [.unsigned res],
          ⟨iRem, k, w, {.unsigned res} + o, {(cs.hash p, (e + e') - cost)} + eosRem⟩⟩
  | builtinWork (expr res : Term) (cost : EO) (p : Key) (e : EO)
      (i k wRem o : Multiset (RBItem Key EO)) (eosRem : Multiset (KeyHash × EO))
      (heval : evalBuiltinCost cs expr = some (res, cost))
      (hpos : 0 < e - cost) :
      EnabledRBAction cs
        ⟨i, k, {.signed expr p none} + wRem, o, {(cs.hash p, e)} + eosRem⟩
        ⟨.workReg, .signed expr p none,
          [(cs.hash p, e, e - cost)],
          [], [], [], [.unsigned res],
          ⟨i, k, wRem, {.unsigned res} + o, {(cs.hash p, e - cost)} + eosRem⟩⟩

/-- Exact 1-to-1 correspondence between cost-erased `RBStepAny` transitions and enabled
`RBAction` descriptors. -/
theorem rbStep_iff_exists_enabledRBAction {Key : Type u} {KeyHash : Type v} {EO : Type w}
    [AddCommGroup EO] [LT EO] (cs : CostSpec Key KeyHash EO)
    (S S' : RBState Key KeyHash EO) :
    RBStepAny cs S S' ↔ ∃ act, EnabledRBAction cs S act ∧ act.target = S' := by
  constructor
  · rintro ⟨c, h⟩
    induction h with
    | query K t' p e e' iRem ms kRem w o eosRem hne hmatch hins hpos =>
        exact ⟨_, EnabledRBAction.query K t' p e e' iRem ms kRem w o eosRem hne hmatch hins hpos,
          rfl⟩
    | chain K u p e i ms kRem wRem o eosRem hne hmatch hins hpos =>
        exact ⟨_, EnabledRBAction.chain K u p e i ms kRem wRem o eosRem hne hmatch hins hpos,
          rfl⟩
    | transform t u p e e' iRem ms kRem w o eosRem hne hmatch hins hpos =>
        exact ⟨_, EnabledRBAction.transform t u p e e' iRem ms kRem w o eosRem hne hmatch hins
          hpos, rfl⟩
    | addAtom1 t p e e' iRem k w o eosRem hpos =>
        exact ⟨_, EnabledRBAction.addAtom1 t p e e' iRem k w o eosRem hpos, rfl⟩
    | addAtom2 t p e c _ hpos ih =>
        rcases ih with ⟨act₁, hact₁, htar⟩
        refine ⟨_, EnabledRBAction.addAtom2 t p e hact₁ hpos, ?_⟩
        simp [htar]
    | remAtom1 t kItem p e e' iRem kRem w o eosRem hkterm hpos =>
        exact ⟨_, EnabledRBAction.remAtom1 t kItem p e e' iRem kRem w o eosRem hkterm hpos, rfl⟩
    | remAtom2 t kItem p e c hkterm _ hpos ih =>
        rcases ih with ⟨act₁, hact₁, htar⟩
        refine ⟨_, EnabledRBAction.remAtom2 t kItem p e hkterm hact₁ hpos, ?_⟩
        simp [htar]
    | output u p e i k wRem o eosRem hins hpos =>
        exact ⟨_, EnabledRBAction.output u p e i k wRem o eosRem hins hpos, rfl⟩
    | builtinIn expr res cost p e e' iRem k w o eosRem heval hpos =>
        exact ⟨_, EnabledRBAction.builtinIn expr res cost p e e' iRem k w o eosRem heval hpos,
          rfl⟩
    | builtinWork expr res cost p e i k wRem o eosRem heval hpos =>
        exact ⟨_, EnabledRBAction.builtinWork expr res cost p e i k wRem o eosRem heval hpos, rfl⟩
  · rintro ⟨act, hact, rfl⟩
    induction hact with
    | query K t' p e e' iRem ms kRem w o eosRem hne hmatch hins hpos =>
        exact ⟨_, RBStep.query K t' p e e' iRem ms kRem w o eosRem hne hmatch hins hpos⟩
    | chain K u p e i ms kRem wRem o eosRem hne hmatch hins hpos =>
        exact ⟨_, RBStep.chain K u p e i ms kRem wRem o eosRem hne hmatch hins hpos⟩
    | transform t u p e e' iRem ms kRem w o eosRem hne hmatch hins hpos =>
        exact ⟨_, RBStep.transform t u p e e' iRem ms kRem w o eosRem hne hmatch hins hpos⟩
    | addAtom1 t p e e' iRem k w o eosRem hpos =>
        exact ⟨_, RBStep.addAtom1 t p e e' iRem k w o eosRem hpos⟩
    | addAtom2 t p e _ hpos ih =>
        rcases ih with ⟨c, hc⟩
        exact ⟨_, RBStep.addAtom2 t p e c hc hpos⟩
    | remAtom1 t kItem p e e' iRem kRem w o eosRem hkterm hpos =>
        exact ⟨_, RBStep.remAtom1 t kItem p e e' iRem kRem w o eosRem hkterm hpos⟩
    | remAtom2 t kItem p e hkterm _ hpos ih =>
        rcases ih with ⟨c, hc⟩
        exact ⟨_, RBStep.remAtom2 t kItem p e c hkterm hc hpos⟩
    | output u p e i k wRem o eosRem hins hpos =>
        exact ⟨_, RBStep.output u p e i k wRem o eosRem hins hpos⟩
    | builtinIn expr res cost p e e' iRem k w o eosRem heval hpos =>
        exact ⟨_, RBStep.builtinIn expr res cost p e e' iRem k w o eosRem heval hpos⟩
    | builtinWork expr res cost p e i k wRem o eosRem heval hpos =>
        exact ⟨_, RBStep.builtinWork expr res cost p e i k wRem o eosRem heval hpos⟩

/-- Five-register and effort-object balance accounting invariants satisfied by every enabled
resource-bounded MeTTa action. -/
theorem EnabledRBAction.accounting {Key : Type u} {KeyHash : Type v} {EO : Type w}
    [AddCommGroup EO] [LT EO] {cs : CostSpec Key KeyHash EO}
    {S : RBState Key KeyHash EO} {act : RBAction Key KeyHash EO}
    (h : EnabledRBAction cs S act) :
    (match act.trigReg with
      | .inReg =>
          S.i = {act.trigItem} + act.target.i ∧
          act.target.w = (act.kbReads.map Prod.snd : List (RBItem Key EO)) + S.w
      | .workReg =>
          act.target.i = S.i ∧
          ∃ wRem, S.w = {act.trigItem} + wRem ∧
            act.target.w = (act.kbReads.map Prod.snd : List (RBItem Key EO)) + wRem) ∧
    act.target.o = (act.outAdds : List (RBItem Key EO)) + S.o ∧
    (∃ kRem,
      S.k = (act.kbReads.map Prod.fst : List (RBItem Key EO)) +
        (act.kbDels : List (RBItem Key EO)) + kRem ∧
      act.target.k = (act.kbReads.map Prod.fst : List (RBItem Key EO)) +
        (act.kbAdds : List (RBItem Key EO)) + kRem) ∧
    (∃ eosRem,
      S.eos = (act.eosUpdates.map fun u ↦ (u.1, u.2.1) : List (KeyHash × EO)) + eosRem ∧
      act.target.eos =
        (act.eosUpdates.map fun u ↦ (u.1, u.2.2) : List (KeyHash × EO)) + eosRem) := by
  induction h with
  | query K t' p e e' iRem ms kRem w o eosRem _ _ _ _ =>
      refine ⟨⟨rfl, by simp [List.map_map, Function.comp_def]⟩, by simp,
        ⟨kRem, by simp [List.map_map, Function.comp_def],
          by simp [List.map_map, Function.comp_def]⟩,
        ⟨eosRem, by simp, by simp⟩⟩
  | chain K u p e i ms kRem wRem o eosRem _ _ _ _ =>
      refine ⟨⟨rfl, wRem, rfl, by simp [List.map_map, Function.comp_def]⟩, by simp,
        ⟨kRem, by simp [List.map_map, Function.comp_def],
          by simp [List.map_map, Function.comp_def]⟩,
        ⟨eosRem, by simp, by simp⟩⟩
  | transform t u p e e' iRem ms kRem w o eosRem _ _ _ _ =>
      refine ⟨⟨rfl, by simp [List.map_map, Function.comp_def]⟩, by simp,
        ⟨kRem, by simp [List.map_map, Function.comp_def],
          by simp [List.map_map, Function.comp_def]⟩,
        ⟨eosRem, by simp, by simp⟩⟩
  | addAtom1 t p e e' iRem k w o eosRem _ =>
      refine ⟨⟨rfl, by simp⟩, by simp, ⟨k, by simp, by simp⟩,
        ⟨eosRem, by simp, by simp⟩⟩
  | addAtom2 t p e _ _ ih =>
      rcases ih with ⟨hiw, ho, ⟨kRem, hk1, hk2⟩, ⟨eosRem, he1, he2⟩⟩
      dsimp only at ho hk1 hk2 he1 he2
      refine ⟨hiw, ?_, ⟨kRem, ?_, ?_⟩, ⟨eosRem, ?_, ?_⟩⟩
      · dsimp only; rw [ho]
        simp only [← Multiset.cons_coe, Multiset.singleton_add, Multiset.cons_add]
      · dsimp only; rw [hk1]
        simp only [← Multiset.cons_coe, Multiset.singleton_add, Multiset.cons_add,
          Multiset.add_cons]
      · dsimp only; rw [hk2]
        simp only [← Multiset.cons_coe, Multiset.singleton_add, Multiset.cons_add,
          Multiset.add_cons]
      · dsimp only; rw [he1]
        simp only [List.map_cons, ← Multiset.cons_coe, Multiset.singleton_add, Multiset.cons_add]
      · dsimp only; rw [he2]
        simp only [List.map_cons, ← Multiset.cons_coe, Multiset.singleton_add, Multiset.cons_add]
  | remAtom1 t kItem p e e' iRem kRem w o eosRem _ _ =>
      refine ⟨⟨rfl, by simp⟩, by simp, ⟨kRem, by simp, by simp⟩, ⟨eosRem, by simp, by simp⟩⟩
  | remAtom2 t kItem p e _ _ _ ih =>
      rcases ih with ⟨hiw, ho, ⟨kRem, hk1, hk2⟩, ⟨eosRem, he1, he2⟩⟩
      dsimp only at ho hk1 hk2 he1 he2
      refine ⟨hiw, ?_, ⟨kRem, ?_, ?_⟩, ⟨eosRem, ?_, ?_⟩⟩
      · dsimp only; rw [ho]
        simp only [← Multiset.cons_coe, Multiset.singleton_add, Multiset.cons_add]
      · dsimp only; rw [hk1]
        simp only [← Multiset.cons_coe, Multiset.singleton_add, Multiset.cons_add,
          Multiset.add_cons]
      · dsimp only; rw [hk2]
        simp only [← Multiset.cons_coe, Multiset.singleton_add, Multiset.cons_add,
          Multiset.add_cons]
      · dsimp only; rw [he1]
        simp only [List.map_cons, ← Multiset.cons_coe, Multiset.singleton_add, Multiset.cons_add]
      · dsimp only; rw [he2]
        simp only [List.map_cons, ← Multiset.cons_coe, Multiset.singleton_add, Multiset.cons_add]
  | output u p e i k wRem o eosRem _ _ =>
      refine ⟨⟨rfl, wRem, rfl, by simp⟩, by simp, ⟨k, by simp, by simp⟩,
        ⟨eosRem, by simp, by simp⟩⟩
  | builtinIn expr res cost p e e' iRem k w o eosRem _ _ =>
      refine ⟨⟨rfl, by simp⟩, by simp, ⟨k, by simp, by simp⟩, ⟨eosRem, by simp, by simp⟩⟩
  | builtinWork expr res cost p e i k wRem o eosRem _ _ =>
      refine ⟨⟨rfl, wRem, rfl, by simp⟩, by simp, ⟨k, by simp, by simp⟩,
        ⟨eosRem, by simp, by simp⟩⟩

section ResourceBoundedAPI

@[simp] theorem RBItem.term_unsigned {Key : Type u} {EO : Type w} (t : Term) :
    (RBItem.unsigned (Key := Key) (EO := EO) t).term = t := rfl
@[simp] theorem RBItem.term_signed {Key : Type u} {EO : Type w}
    (t : Term) (p : Key) (eo : Option EO) :
    (RBItem.signed t p eo).term = t := rfl

@[simp] theorem rbInsensitive_zero {Key : Type u} {EO : Type w} (t : Term) :
    rbInsensitive (Key := Key) (EO := EO) t 0 := by
  simp [rbInsensitive]

theorem rbInsensitive_iff {Key : Type u} {EO : Type w}
    (t : Term) (k : Multiset (RBItem Key EO)) :
    rbInsensitive t k ↔ insensitive t (k.map RBItem.term) := Iff.rfl

@[simp] theorem rbBarb_inReg {Key : Type u} {KeyHash : Type v} {EO : Type w}
    (S : RBState Key KeyHash EO) (item : RBItem Key EO) :
    rbBarb S (.inReg item) ↔ item ∈ S.i := Iff.rfl
@[simp] theorem rbBarb_workReg {Key : Type u} {KeyHash : Type v} {EO : Type w}
    (S : RBState Key KeyHash EO) (item : RBItem Key EO) :
    rbBarb S (.workReg item) ↔ item ∈ S.w := Iff.rfl
@[simp] theorem rbBarb_outReg {Key : Type u} {KeyHash : Type v} {EO : Type w}
    (S : RBState Key KeyHash EO) (item : RBItem Key EO) :
    rbBarb S (.outReg item) ↔ item ∈ S.o := Iff.rfl

@[simp] theorem rbFullBarb_inReg {Key : Type u} {KeyHash : Type v} {EO : Type w}
    (S : RBState Key KeyHash EO) (item : RBItem Key EO) :
    rbFullBarb S (.inReg item) ↔ item ∈ S.i := Iff.rfl
@[simp] theorem rbFullBarb_workReg {Key : Type u} {KeyHash : Type v} {EO : Type w}
    (S : RBState Key KeyHash EO) (item : RBItem Key EO) :
    rbFullBarb S (.workReg item) ↔ item ∈ S.w := Iff.rfl
@[simp] theorem rbFullBarb_outReg {Key : Type u} {KeyHash : Type v} {EO : Type w}
    (S : RBState Key KeyHash EO) (item : RBItem Key EO) :
    rbFullBarb S (.outReg item) ↔ item ∈ S.o := Iff.rfl
@[simp] theorem rbFullBarb_eosReg {Key : Type u} {KeyHash : Type v} {EO : Type w}
    (S : RBState Key KeyHash EO) (entry : KeyHash × EO) :
    rbFullBarb S (.eosReg entry) ↔ entry ∈ S.eos := Iff.rfl

@[simp] theorem rbBarbedSystem_barb_iff {Key : Type u} {KeyHash : Type v} {EO : Type w}
    [AddCommGroup EO] [LT EO] (cs : CostSpec Key KeyHash EO)
    (S : RBState Key KeyHash EO) (μ : RBBarb Key EO) :
    (rbBarbedSystem cs).barb S μ ↔ rbBarb S μ := Iff.rfl
@[simp] theorem rbBarbedSystem_step_iff {Key : Type u} {KeyHash : Type v} {EO : Type w}
    [AddCommGroup EO] [LT EO] (cs : CostSpec Key KeyHash EO)
    (S S' : RBState Key KeyHash EO) :
    (rbBarbedSystem cs).Step S S' ↔ RBStepAny cs S S' := Iff.rfl

@[simp] theorem rbFullBarbedSystem_barb_iff {Key : Type u} {KeyHash : Type v} {EO : Type w}
    [AddCommGroup EO] [LT EO] (cs : CostSpec Key KeyHash EO)
    (S : RBState Key KeyHash EO) (μ : RBFullBarb Key KeyHash EO) :
    (rbFullBarbedSystem cs).barb S μ ↔ rbFullBarb S μ := Iff.rfl
@[simp] theorem rbFullBarbedSystem_step_iff {Key : Type u} {KeyHash : Type v} {EO : Type w}
    [AddCommGroup EO] [LT EO] (cs : CostSpec Key KeyHash EO)
    (S S' : RBState Key KeyHash EO) :
    (rbFullBarbedSystem cs).Step S S' ↔ RBStepAny cs S S' := Iff.rfl

@[simp] theorem evalBuiltinCost_str {Key : Type u} {KeyHash : Type v} {EO : Type w}
    [AddCommGroup EO] (cs : CostSpec Key KeyHash EO) (s : String) :
    evalBuiltinCost cs (.str s) = none := rfl
@[simp] theorem evalBuiltinCost_int64 {Key : Type u} {KeyHash : Type v} {EO : Type w}
    [AddCommGroup EO] (cs : CostSpec Key KeyHash EO) (n : Int64) :
    evalBuiltinCost cs (.int64 n) = none := rfl
@[simp] theorem evalBuiltinCost_addAtomTerm {Key : Type u} {KeyHash : Type v} {EO : Type w}
    [AddCommGroup EO] (cs : CostSpec Key KeyHash EO) (t : Term) :
    evalBuiltinCost cs (Term.addAtomTerm t) = none := rfl
@[simp] theorem evalBuiltinCost_remAtomTerm {Key : Type u} {KeyHash : Type v} {EO : Type w}
    [AddCommGroup EO] (cs : CostSpec Key KeyHash EO) (t : Term) :
    evalBuiltinCost cs (Term.remAtomTerm t) = none := rfl
@[simp] theorem evalBuiltinCost_eqTerm {Key : Type u} {KeyHash : Type v} {EO : Type w}
    [AddCommGroup EO] (cs : CostSpec Key KeyHash EO) (t u : Term) :
    evalBuiltinCost cs (Term.eqTerm t u) = none := rfl
@[simp] theorem evalBuiltinCost_transformTerm {Key : Type u} {KeyHash : Type v} {EO : Type w}
    [AddCommGroup EO] (cs : CostSpec Key KeyHash EO) (t u : Term) :
    evalBuiltinCost cs (Term.transformTerm t u) = none := rfl
@[simp] theorem evalBuiltinCost_addTerm_int64 {Key : Type u} {KeyHash : Type v} {EO : Type w}
    [AddCommGroup EO] (cs : CostSpec Key KeyHash EO) (n₁ n₂ : Int64) :
    evalBuiltinCost cs (Term.addTerm (.int64 n₁) (.int64 n₂)) =
      some (.int64 (n₁ + n₂), cs.costTerm (.int64 n₁) + cs.costTerm (.int64 n₂)) := rfl

end ResourceBoundedAPI

end Papers.arxiv_2305_17218

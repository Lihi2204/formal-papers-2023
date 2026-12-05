module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lara Bargmann, Heike Wehrheim, "Lifting the
   Reasoning Level in Generic Weak Memory Verification (Extended Version)", arXiv:2309.01433,
   https://arxiv.org/abs/2309.01433. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Rel
import Mathlib.Data.Set.Lattice.Indexed

/-!
# Program Syntax, Actions, and Weakest Liberal Preconditions

Formalizes Section 2 (`sec:axiom`) and Figure 2 (`fig:wlp`) of Lara Bargmann and Heike Wehrheim,
*"Lifting the Reasoning Level in Generic Weak Memory Verification (Extended Version)"*
(`arXiv:2309.01433`).

## Main definitions

- `LocalExpr`, `LocalPred`: register expressions (`E`) and local register assertions (`ℒ`), with
  semantic register footprint `LocalPred.regs` and backward substitution `LocalPred.subst`.
- `AtomCmd`, `Cmd`, `ConcurrentProgram`: syntax of atomic commands (`com`), compound commands
  (`Com`), and concurrent programs (`Π : Tid → Com`).
- `Act`, `ExtAct`: memory actions (`Act`) and extended actions (`Act_ext`), with `Act.var`,
  `Act.rdval`, `Act.wrval`, action subsets `Rd`, `Wr`, `RdVal`, `WrVal`, `ActOn`, `RdOn`, `WrOn`,
  `RdOnVal`, `WrOnVal`, and synchronization relation `IsSyncPair`.
- `wlp`, `dis`: weakest liberal precondition (`SetRel.core`) and disabledness predicate
  (`wlp R ∅`).

## Main results

- `wlp_univ`, `wlp_mono`, `wlp_comp`, `image_wlp_subset`, `wlp_inter`, `wlp_union_subset`:
  all six properties of `wlp` in Figure 2 (`fig:wlp`), plus arbitrary-intersection conjunctivity
  `wlp_iInter` and union-of-relations decomposition `wlp_iUnion_rel`.
-/

public section

namespace Papers.arxiv_2309_01433

universe u v w z

/-! ### Local register expressions and predicates -/

/-- An expression over local registers (`E ::= v | e` in Section 2), represented semantically
as a function from local register valuations to values. -/
abbrev LocalExpr (VarL : Type v) (Val : Type w) : Type (max v w) :=
  (VarL → Val) → Val

/-- A local register assertion (`ℒ` in Section 3.1), represented as a set of local register
valuations. -/
abbrev LocalPred (VarL : Type v) (Val : Type w) : Type (max v w) :=
  Set (VarL → Val)

namespace LocalExpr

/-- Constant expression `v` (`E ::= v`). -/
@[expose]
def const {VarL : Type v} {Val : Type w} (v : Val) : LocalExpr VarL Val :=
  fun _ ↦ v

/-- Register lookup expression `r`. -/
@[expose]
def reg {VarL : Type v} {Val : Type w} (r : VarL) : LocalExpr VarL Val :=
  fun ρ ↦ ρ r

end LocalExpr

namespace LocalPred

variable {VarL : Type v} {Val : Type w}

/-- Semantic register footprint `reg(P)` of a local assertion `P`: a register `r` occurs in `P`
iff changing `r` can change membership in `P`. -/
def regs [DecidableEq VarL] (P : LocalPred VarL Val) : Set VarL :=
  { r | ¬ ∀ ρ v, Function.update ρ r v ∈ P ↔ ρ ∈ P }

/-- Membership characterization for `r ∉ P.regs`: `P` is invariant under updating register `r`. -/
theorem not_mem_regs_iff [DecidableEq VarL] {P : LocalPred VarL Val} {r : VarL} :
    r ∉ P.regs ↔ ∀ ρ v, Function.update ρ r v ∈ P ↔ ρ ∈ P := by
  simp [regs]

/-- Backward substitution `P[r := v]` on local assertions (Section 3.2). -/
def subst [DecidableEq VarL] (P : LocalPred VarL Val) (r : VarL) (v : Val) :
    LocalPred VarL Val :=
  { ρ | Function.update ρ r v ∈ P }

@[simp]
theorem mem_subst [DecidableEq VarL] {P : LocalPred VarL Val} {r : VarL} {v : Val}
    {ρ : VarL → Val} :
    ρ ∈ P.subst r v ↔ Function.update ρ r v ∈ P := by
  rfl

/-- If `r ∉ reg(P)`, backward substitution `P[r := v]` leaves `P` unchanged. -/
theorem subst_eq_of_not_mem_regs [DecidableEq VarL] {P : LocalPred VarL Val} {r : VarL}
    (hr : r ∉ P.regs) (v : Val) :
    P.subst r v = P := by
  ext ρ
  exact (not_mem_regs_iff.mp hr) ρ v

/-- Local equality assertion `r = v`. -/
def eqVal (r : VarL) (v : Val) : LocalPred VarL Val :=
  { ρ | ρ r = v }

/-- Local disequality assertion `r ≠ v`. -/
def neVal (r : VarL) (v : Val) : LocalPred VarL Val :=
  { ρ | ρ r ≠ v }

@[simp]
theorem mem_eqVal {r : VarL} {v : Val} {ρ : VarL → Val} :
    ρ ∈ eqVal r v ↔ ρ r = v := by
  rfl

@[simp]
theorem mem_neVal {r : VarL} {v : Val} {ρ : VarL → Val} :
    ρ ∈ neVal r v ↔ ρ r ≠ v := by
  rfl

/-- Register footprint lemma for `r' = v`. -/
theorem not_mem_regs_eqVal [DecidableEq VarL] {r r' : VarL} {v : Val} (h : r ≠ r') :
    r ∉ (eqVal r' v).regs := by
  rw [not_mem_regs_iff]
  intro ρ v'
  simp [eqVal, Function.update_of_ne h.symm]

/-- Register footprint lemma for `r' ≠ v`. -/
theorem not_mem_regs_neVal [DecidableEq VarL] {r r' : VarL} {v : Val} (h : r ≠ r') :
    r ∉ (neVal r' v).regs := by
  rw [not_mem_regs_iff]
  intro ρ v'
  simp [neVal, Function.update_of_ne h.symm]

/-- Substituting `v'` for `r` in `r = v` when `v' = v` yields `Set.univ`. -/
theorem subst_eqVal_self_of_eq [DecidableEq VarL] (r : VarL) {v v' : Val} (h : v' = v) :
    (eqVal r v).subst r v' = Set.univ := by
  ext ρ
  simp [eqVal, h]

/-- Substituting `v'` for `r` in `r ≠ v` when `v' ≠ v` yields `Set.univ`. -/
theorem subst_neVal_self_of_ne [DecidableEq VarL] (r : VarL) {v v' : Val} (h : v' ≠ v) :
    (neVal r v).subst r v' = Set.univ := by
  ext ρ
  simp [neVal, h]

/-- Register footprint of an intersection of local assertions. -/
theorem not_mem_regs_inter [DecidableEq VarL] {P Q : LocalPred VarL Val} {r : VarL}
    (hP : r ∉ P.regs) (hQ : r ∉ Q.regs) :
    r ∉ (P ∩ Q).regs := by
  rw [not_mem_regs_iff] at hP hQ ⊢
  intro ρ v
  exact and_congr (hP ρ v) (hQ ρ v)

/-- Register footprint of a union of local assertions. -/
theorem not_mem_regs_union [DecidableEq VarL] {P Q : LocalPred VarL Val} {r : VarL}
    (hP : r ∉ P.regs) (hQ : r ∉ Q.regs) :
    r ∉ (P ∪ Q).regs := by
  rw [not_mem_regs_iff] at hP hQ ⊢
  intro ρ v
  exact or_congr (hP ρ v) (hQ ρ v)

/-- Register footprint of the complement of a local assertion. -/
theorem not_mem_regs_compl [DecidableEq VarL] {P : LocalPred VarL Val} {r : VarL}
    (hP : r ∉ P.regs) :
    r ∉ Pᶜ.regs := by
  rw [not_mem_regs_iff] at hP ⊢
  intro ρ v
  exact not_congr (hP ρ v)

end LocalPred

/-! ### Program syntax (Section 2) -/

/-- Atomic program commands (`com` in Section 2). -/
inductive AtomCmd (VarG : Type u) (VarL : Type v) (Val : Type w) : Type (max u v w) where
  /-- No-op command `skip`. -/
  | skip
  /-- Memory fence / barrier command `fnc`. -/
  | fnc
  /-- Local register assignment `r := E`. -/
  | locAssign (r : VarL) (e : LocalExpr VarL Val)
  /-- Unsynchronized read `r := x`. -/
  | read (r : VarL) (x : VarG)
  /-- Synchronized read `r :=^RS x`. -/
  | readSync (r : VarL) (x : VarG)
  /-- Unsynchronized write `x := E`. -/
  | write (x : VarG) (e : LocalExpr VarL Val)
  /-- Synchronized write `x :=^WS E`. -/
  | writeSync (x : VarG) (e : LocalExpr VarL Val)

/-- Sequential compound commands (`Com` in Section 2). -/
inductive Cmd (VarG : Type u) (VarL : Type v) (Val : Type w) : Type (max u v w) where
  /-- Atomic command `com`. -/
  | atom (c : AtomCmd VarG VarL Val)
  /-- Sequential composition `Com ; Com`. -/
  | seq (c₁ c₂ : Cmd VarG VarL Val)
  /-- Conditional branching `if b then Com else Com`. -/
  | ite (b : LocalPred VarL Val) (c₁ c₂ : Cmd VarG VarL Val)
  /-- While loop `while b do Com`. -/
  | whileDo (b : LocalPred VarL Val) (c : Cmd VarG VarL Val)

/-- A concurrent program `Π : Tid → Com` (Section 2). -/
abbrev ConcurrentProgram (Tid : Type z) (VarG : Type u) (VarL : Type v) (Val : Type w) :
    Type (max z u v w) :=
  Tid → Cmd VarG VarL Val

/-! ### Actions and action subsets (Section 2) -/

/-- Shared-memory actions `Act` (Section 2). -/
inductive Act (VarG : Type u) (VarL : Type v) (Val : Type w) : Type (max u v w) where
  /-- Unsynchronized read action `rd(x, r, v)`. -/
  | rd (x : VarG) (r : VarL) (v : Val)
  /-- Synchronized read action `rd^RS(x, r, v)`. -/
  | rdRS (x : VarG) (r : VarL) (v : Val)
  /-- Unsynchronized write action `wr(x, v)`. -/
  | wr (x : VarG) (v : Val)
  /-- Synchronized write action `wr^WS(x, v)`. -/
  | wrWS (x : VarG) (v : Val)
  /-- Fence action `fence`. -/
  | fence
  deriving DecidableEq

/-- Extended actions `Act_ext = Act ∪ {r := v} ∪ {τ}` (Section 2). -/
inductive ExtAct (VarG : Type u) (VarL : Type v) (Val : Type w) : Type (max u v w) where
  /-- Shared-memory action `a ∈ Act`. -/
  | mem (a : Act VarG VarL Val)
  /-- Local register assignment action `r := v`. -/
  | locAssign (r : VarL) (v : Val)
  /-- Internal action `τ`. -/
  | tau
  deriving DecidableEq

namespace Act

variable {VarG : Type u} {VarL : Type v} {Val : Type w}

/-- The global variable accessed by an action (`var(a)` in Section 2; `none` for `fence`). -/
def var : Act VarG VarL Val → Option VarG
  | rd x _ _ => some x
  | rdRS x _ _ => some x
  | wr x _ => some x
  | wrWS x _ => some x
  | fence => none

/-- The value read by an action (`rdval(a)` in Section 2; `none` for non-read actions). -/
def rdval : Act VarG VarL Val → Option Val
  | rd _ _ v => some v
  | rdRS _ _ v => some v
  | wr _ _ => none
  | wrWS _ _ => none
  | fence => none

/-- The value written by an action (`wrval(a)` in Section 2; `none` for non-write actions). -/
def wrval : Act VarG VarL Val → Option Val
  | rd _ _ _ => none
  | rdRS _ _ _ => none
  | wr _ v => some v
  | wrWS _ v => some v
  | fence => none

@[simp] theorem var_rd (x : VarG) (r : VarL) (v : Val) : (rd x r v).var = some x := by rfl
@[simp] theorem var_rdRS (x : VarG) (r : VarL) (v : Val) : (rdRS x r v).var = some x := by rfl
@[simp] theorem var_wr (x : VarG) (v : Val) : (wr (VarL := VarL) x v).var = some x := by rfl
@[simp] theorem var_wrWS (x : VarG) (v : Val) : (wrWS (VarL := VarL) x v).var = some x := by rfl
@[simp] theorem var_fence : (fence : Act VarG VarL Val).var = none := by rfl

@[simp] theorem rdval_rd (x : VarG) (r : VarL) (v : Val) : (rd x r v).rdval = some v := by rfl
@[simp] theorem rdval_rdRS (x : VarG) (r : VarL) (v : Val) : (rdRS x r v).rdval = some v := by rfl
@[simp] theorem rdval_wr (x : VarG) (v : Val) : (wr (VarL := VarL) x v).rdval = none := by rfl
@[simp] theorem rdval_wrWS (x : VarG) (v : Val) : (wrWS (VarL := VarL) x v).rdval = none := by rfl
@[simp] theorem rdval_fence : (fence : Act VarG VarL Val).rdval = none := by rfl

@[simp] theorem wrval_rd (x : VarG) (r : VarL) (v : Val) : (rd x r v).wrval = none := by rfl
@[simp] theorem wrval_rdRS (x : VarG) (r : VarL) (v : Val) : (rdRS x r v).wrval = none := by rfl
@[simp] theorem wrval_wr (x : VarG) (v : Val) : (wr (VarL := VarL) x v).wrval = some v := by rfl
@[simp] theorem wrval_wrWS (x : VarG) (v : Val) : (wrWS (VarL := VarL) x v).wrval = some v := by rfl
@[simp] theorem wrval_fence : (fence : Act VarG VarL Val).wrval = none := by rfl

/-- The set `Rd = {a ∈ Act | wrval(a) = ⊥ ∧ rdval(a) ≠ ⊥}` of all read actions. -/
def Rd : Set (Act VarG VarL Val) :=
  { a | a.wrval = none ∧ a.rdval ≠ none }

/-- The set `Wr = {a ∈ Act | rdval(a) = ⊥ ∧ wrval(a) ≠ ⊥}` of all write actions. -/
def Wr : Set (Act VarG VarL Val) :=
  { a | a.rdval = none ∧ a.wrval ≠ none }

/-- The set `Rd[v] = {a ∈ Rd | rdval(a) = v}` of read actions reading value `v`. -/
def RdVal (v : Val) : Set (Act VarG VarL Val) :=
  { a | a ∈ Rd ∧ a.rdval = some v }

/-- The set `Wr[v] = {a ∈ Wr | wrval(a) = v}` of write actions writing value `v`. -/
def WrVal (v : Val) : Set (Act VarG VarL Val) :=
  { a | a ∈ Wr ∧ a.wrval = some v }

/-- The set `Act_{|x} = {a ∈ Act | var(a) = x}` of actions accessing global variable `x`. -/
def ActOn (x : VarG) : Set (Act VarG VarL Val) :=
  { a | a.var = some x }

/-- The set `Rd_{|x}` of read actions on variable `x`. -/
def RdOn (x : VarG) : Set (Act VarG VarL Val) :=
  Rd ∩ ActOn x

/-- The set `Wr_{|x}` of write actions on variable `x`. -/
def WrOn (x : VarG) : Set (Act VarG VarL Val) :=
  Wr ∩ ActOn x

/-- The set `Rd_{|x}[v]` of read actions on variable `x` reading value `v`. -/
def RdOnVal (x : VarG) (v : Val) : Set (Act VarG VarL Val) :=
  RdVal v ∩ ActOn x

/-- The set `Wr_{|x}[v]` of write actions on variable `x` writing value `v`. -/
def WrOnVal (x : VarG) (v : Val) : Set (Act VarG VarL Val) :=
  WrVal v ∩ ActOn x

/-- Predicate identifying synchronized write-read pairs `(a_w, a_r) ∈ sync` (Section 3.1):
`a_w` has a `WS` annotation and `a_r` has an `RS` annotation. -/
def IsSyncPair (a_w a_r : Act VarG VarL Val) : Prop :=
  (∃ x v, a_w = wrWS x v) ∧ (∃ y r u, a_r = rdRS y r u)

@[simp]
theorem mem_ActOn {x : VarG} {a : Act VarG VarL Val} : a ∈ ActOn x ↔ a.var = some x := by rfl

@[simp]
theorem rd_mem_Rd (x : VarG) (r : VarL) (v : Val) : rd x r v ∈ Rd := by
  exact ⟨rfl, Option.some_ne_none v⟩

@[simp]
theorem rdRS_mem_Rd (x : VarG) (r : VarL) (v : Val) : rdRS x r v ∈ Rd := by
  exact ⟨rfl, Option.some_ne_none v⟩

@[simp]
theorem wr_mem_Wr (x : VarG) (v : Val) : wr (VarL := VarL) x v ∈ Wr := by
  exact ⟨rfl, Option.some_ne_none v⟩

@[simp]
theorem wrWS_mem_Wr (x : VarG) (v : Val) : wrWS (VarL := VarL) x v ∈ Wr := by
  exact ⟨rfl, Option.some_ne_none v⟩

@[simp]
theorem wr_not_mem_Rd (x : VarG) (v : Val) : wr (VarL := VarL) x v ∉ Rd := by
  rintro ⟨_, h⟩; exact h rfl

@[simp]
theorem wrWS_not_mem_Rd (x : VarG) (v : Val) : wrWS (VarL := VarL) x v ∉ Rd := by
  rintro ⟨_, h⟩; exact h rfl

@[simp]
theorem fence_not_mem_Rd : (fence : Act VarG VarL Val) ∉ Rd := by
  rintro ⟨_, h⟩; exact h rfl

@[simp]
theorem rd_not_mem_Wr (x : VarG) (r : VarL) (v : Val) : rd x r v ∉ Wr := by
  rintro ⟨_, h⟩; exact h rfl

@[simp]
theorem rdRS_not_mem_Wr (x : VarG) (r : VarL) (v : Val) : rdRS x r v ∉ Wr := by
  rintro ⟨_, h⟩; exact h rfl

@[simp]
theorem fence_not_mem_Wr : (fence : Act VarG VarL Val) ∉ Wr := by
  rintro ⟨_, h⟩; exact h rfl

@[simp]
theorem rd_mem_RdOnVal (x : VarG) (r : VarL) (v : Val) : rd x r v ∈ RdOnVal x v := by
  exact ⟨⟨rd_mem_Rd x r v, rfl⟩, rfl⟩

@[simp]
theorem rdRS_mem_RdOnVal (x : VarG) (r : VarL) (v : Val) : rdRS x r v ∈ RdOnVal x v := by
  exact ⟨⟨rdRS_mem_Rd x r v, rfl⟩, rfl⟩

@[simp]
theorem wr_mem_WrOnVal (x : VarG) (v : Val) : wr (VarL := VarL) x v ∈ WrOnVal x v := by
  exact ⟨⟨wr_mem_Wr x v, rfl⟩, rfl⟩

@[simp]
theorem wrWS_mem_WrOnVal (x : VarG) (v : Val) : wrWS (VarL := VarL) x v ∈ WrOnVal x v := by
  exact ⟨⟨wrWS_mem_Wr x v, rfl⟩, rfl⟩

theorem rd_mem_ActOn (x : VarG) (r : VarL) (v : Val) : rd x r v ∈ ActOn x := by rfl

theorem rdRS_mem_ActOn (x : VarG) (r : VarL) (v : Val) : rdRS x r v ∈ ActOn x := by rfl

theorem wr_mem_ActOn (x : VarG) (v : Val) : wr (VarL := VarL) x v ∈ ActOn x := by rfl

theorem wrWS_mem_ActOn (x : VarG) (v : Val) : wrWS (VarL := VarL) x v ∈ ActOn x := by rfl

/-- Membership characterization for `RdOn x`: `a` is a read action on `x`. -/
theorem mem_RdOn_iff {x : VarG} {a : Act VarG VarL Val} :
    a ∈ RdOn x ↔ a ∈ Rd ∧ a.var = some x :=
  Iff.rfl

/-- Membership characterization for `WrOn x`: `a` is a write action on `x`. -/
theorem mem_WrOn_iff {x : VarG} {a : Act VarG VarL Val} :
    a ∈ WrOn x ↔ a ∈ Wr ∧ a.var = some x :=
  Iff.rfl

/-- Membership characterization for `RdOnVal x v`: `a` is an action on `x` reading `v`. -/
theorem mem_RdOnVal_iff {x : VarG} {v : Val} {a : Act VarG VarL Val} :
    a ∈ RdOnVal x v ↔ a.wrval = none ∧ a.rdval = some v ∧ a.var = some x := by
  constructor
  · rintro ⟨⟨⟨hwr, _⟩, hrd⟩, hvar⟩
    exact ⟨hwr, hrd, hvar⟩
  · rintro ⟨hwr, hrd, hvar⟩
    exact ⟨⟨⟨hwr, by simp [hrd]⟩, hrd⟩, hvar⟩

/-- Membership characterization for `WrOnVal x v`: `a` is an action on `x` writing `v`. -/
theorem mem_WrOnVal_iff {x : VarG} {v : Val} {a : Act VarG VarL Val} :
    a ∈ WrOnVal x v ↔ a.rdval = none ∧ a.wrval = some v ∧ a.var = some x := by
  constructor
  · rintro ⟨⟨⟨hrd, _⟩, hwr⟩, hvar⟩
    exact ⟨hrd, hwr, hvar⟩
  · rintro ⟨hrd, hwr, hvar⟩
    exact ⟨⟨⟨hrd, by simp [hwr]⟩, hwr⟩, hvar⟩

/-- Every write of a specific value on `x` is a write on `x` (`Wr_{|x}[v] ⊆ Wr_{|x}`). -/
theorem WrOnVal_subset_WrOn (x : VarG) (v : Val) :
    WrOnVal (VarL := VarL) x v ⊆ WrOn x :=
  fun _ ⟨⟨hwr, _⟩, hact⟩ ↦ ⟨hwr, hact⟩

/-- Every read action accesses some global variable (`a.var ≠ none`). -/
theorem mem_Rd_var_ne_none {a : Act VarG VarL Val} (ha : a ∈ Rd) : a.var ≠ none := by
  cases a <;> simp [Rd] at ha ⊢

/-- Every write action accesses some global variable (`a.var ≠ none`). -/
theorem mem_Wr_var_ne_none {a : Act VarG VarL Val} (ha : a ∈ Wr) : a.var ≠ none := by
  cases a <;> simp [Wr] at ha ⊢

/-- Characterization of synchronized write-read pairs `(a_w, a_r) ∈ sync`. -/
theorem isSyncPair_iff {a_w a_r : Act VarG VarL Val} :
    IsSyncPair a_w a_r ↔ (∃ x v, a_w = wrWS x v) ∧ (∃ y r u, a_r = rdRS y r u) :=
  Iff.rfl

/-- Synchronized write `wr^WS(x, v)` and synchronized read `rd^RS(x, r, v)` form a sync pair. -/
theorem isSyncPair_wrWS_rdRS (x : VarG) (r : VarL) (v : Val) :
    IsSyncPair (wrWS x v) (rdRS x r v) :=
  ⟨⟨x, v, rfl⟩, ⟨x, r, v, rfl⟩⟩

end Act

/-! ### Weakest liberal precondition `wlp` and disabledness `dis` (Section 3.1, Figure 2) -/

section Wlp

variable {State : Type*}

/-- Weakest liberal precondition transformer `wlp(R, P) = {σ | ∀ σ', (σ, σ') ∈ R → σ' ∈ P}`
(Section 3.1), directly reusing Mathlib's `SetRel.core`. -/
abbrev wlp (R : SetRel State State) (P : Set State) : Set State :=
  SetRel.core R P

/-- Disabledness predicate `dis(R) = wlp(R, ∅)` (Section 3.1). -/
abbrev dis (R : SetRel State State) : Set State :=
  wlp R ∅

/-- Membership characterization of `wlp`. -/
theorem mem_wlp_iff {R : SetRel State State} {P : Set State} {σ : State} :
    σ ∈ wlp R P ↔ ∀ ⦃σ'⦄, (σ, σ') ∈ R → σ' ∈ P :=
  Iff.rfl

/-- Membership characterization of `dis`. -/
theorem mem_dis_iff {R : SetRel State State} {σ : State} :
    σ ∈ dis R ↔ ∀ ⦃σ'⦄, (σ, σ') ∉ R := by
  simp [dis, wlp]

/-- Disabledness characterization `dis(R) = wlp(R, ∅)`. -/
theorem dis_eq_wlp_empty (R : SetRel State State) : dis R = wlp R ∅ := by
  rfl

/-- Identity relation weakest liberal precondition: `wlp(id, P) = P`. -/
theorem wlp_id (P : Set State) : wlp SetRel.id P = P := by
  ext σ
  simp

/-- **Figure 2 (Non-aborting)**: `Σ = wlp(R, Σ)`. -/
theorem wlp_univ (R : SetRel State State) : Set.univ = wlp R Set.univ :=
  (SetRel.core_univ (R := R)).symm

/-- **Figure 2 ((Anti)-Monotonicity)**: `R' ⊆ R ∧ P ⊆ P' → wlp(R, P) ⊆ wlp(R', P')`. -/
@[gcongr]
theorem wlp_mono {R R' : SetRel State State} {P P' : Set State} (hR : R' ⊆ R) (hP : P ⊆ P') :
    wlp R P ⊆ wlp R' P' :=
  fun _ hσ _ h' ↦ hP (hσ (hR h'))

/-- **Figure 2 (Composition)**: `wlp(R, wlp(R', P)) = wlp(R ; R', P)`. -/
theorem wlp_comp (R R' : SetRel State State) (P : Set State) :
    wlp R (wlp R' P) = wlp (SetRel.comp R R') P :=
  (SetRel.core_comp R R' P).symm

/-- **Figure 2 (Relation Application)**: `R[wlp(R, P)] ⊆ P`. -/
theorem image_wlp_subset (R : SetRel State State) (P : Set State) :
    SetRel.image R (wlp R P) ⊆ P :=
  SetRel.image_core_gc.l_u_le P

/-- **Figure 2 (Conjunctivity)**: `wlp(R, P) ∩ wlp(R, Q) = wlp(R, P ∩ Q)`. -/
theorem wlp_inter (R : SetRel State State) (P Q : Set State) :
    wlp R P ∩ wlp R Q = wlp R (P ∩ Q) :=
  (SetRel.core_inter R P Q).symm

/-- **Figure 2 (Disjunctivity)**: `wlp(R, P) ∪ wlp(R, Q) ⊆ wlp(R, P ∪ Q)`. -/
theorem wlp_union_subset (R : SetRel State State) (P Q : Set State) :
    wlp R P ∪ wlp R Q ⊆ wlp R (P ∪ Q) :=
  SetRel.core_union_subset

/-- Arbitrary-intersection conjunctivity: `⋂ i, wlp(R, P i) = wlp(R, ⋂ i, P i)`. -/
theorem wlp_iInter {ι : Sort*} (R : SetRel State State) (P : ι → Set State) :
    (⋂ i, wlp R (P i)) = wlp R (⋂ i, P i) := by
  ext σ
  simp only [Set.mem_iInter, mem_wlp_iff]
  exact ⟨fun h σ' hrel i ↦ h i hrel, fun h i σ' hrel ↦ h hrel i⟩

/-- Relation-union decomposition: `wlp(⋃ i, R i, P) = ⋂ i, wlp(R i, P)`. -/
theorem wlp_iUnion_rel {ι : Sort*} (R : ι → SetRel State State) (P : Set State) :
    wlp (⋃ i, R i) P = ⋂ i, wlp (R i) P := by
  ext σ
  simp only [mem_wlp_iff, Set.mem_iUnion, Set.mem_iInter]
  exact ⟨fun h i σ' hrel ↦ h ⟨i, hrel⟩, fun h σ' ⟨i, hrel⟩ ↦ h i hrel⟩

/-- `dis(R)` is the complement of `R.dom`. -/
theorem dis_eq_compl_dom (R : SetRel State State) : dis R = (SetRel.dom R)ᶜ := by
  ext σ
  simp [SetRel.mem_dom]

end Wlp

end Papers.arxiv_2309_01433

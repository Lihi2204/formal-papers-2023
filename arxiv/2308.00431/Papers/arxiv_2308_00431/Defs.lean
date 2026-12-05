module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Coward, Emiliano Morini, Bryan Tan,
   Theo Drane, George Constantinides, "Datapath Verification via Word-Level E-Graph Rewriting",
   arXiv:2308.00431, https://arxiv.org/abs/2308.00431. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.BitVec
public import Mathlib.Data.Finset.Card

/-!
# Core Word-Level RTL and E-Graph Definitions (`arXiv:2308.00431`)

This module defines the foundational data structures and semantics for the formalization of
Samuel Coward, Emiliano Morini, Bryan Tan, Theo Drane, and George A. Constantinides,
*Datapath Verification via Word-Level E-Graph Rewriting* (`arXiv:2308.00431`).

## Main definitions

- `Papers.arxiv_2308_00431.Signage`, `Papers.arxiv_2308_00431.extBitVec`: unsigned and
  signed bitvector resizing (zero-extension, sign-extension, and truncation) matching SystemVerilog
  word-level operator semantics (`main.tex:319-335`).
- `Papers.arxiv_2308_00431.BinOp`, `Papers.arxiv_2308_00431.RTLExpr`,
  `Papers.arxiv_2308_00431.RTLExpr.eval`: the nested S-expression intermediate language for
  combinational RTL with explicit output and operand bitwidth and signage annotations
  (`main.tex:319-335`).
- `Papers.arxiv_2308_00431.EquivOn`, `Papers.arxiv_2308_00431.UnconstrainedEquiv`:
  transactional combinational equivalence checking under input constraints (`main.tex:168`).
- `Papers.arxiv_2308_00431.Term`, `Papers.arxiv_2308_00431.EGraph`: abstract expression trees
  and finite e-graphs with e-classes `C`, e-nodes `N`, node-to-class map `eclass`, child edges,
  parent sets `P_c`, class node sets `N_c`, and the induced e-class child digraph
  (`main.tex:218-221, 377-379, 434`).
-/

public section

namespace Papers.arxiv_2308_00431

/-- Signage annotation for operands and outputs in the word-level RTL intermediate language
(`main.tex:319-335`). -/
inductive Signage : Type
  /-- Unsigned (zero-extended) bitvector interpretation. -/
  | unsigned
  /-- Two's-complement signed (sign-extended) bitvector interpretation. -/
  | signed
  deriving DecidableEq, Repr

/-- Resize a `wIn`-bit vector to `wOut` bits according to signage `s`: zero-extension for
`Signage.unsigned` and sign-extension for `Signage.signed` (truncating low bits when
`wOut < wIn`). -/
@[expose] def extBitVec (s : Signage) (wOut : ℕ) {wIn : ℕ} (x : BitVec wIn) : BitVec wOut :=
  match s with
  | .unsigned => BitVec.zeroExtend wOut x
  | .signed => BitVec.signExtend wOut x

/-- Unsigned resizing is `BitVec.zeroExtend`. -/
@[simp] theorem extBitVec_unsigned (wOut : ℕ) {wIn : ℕ} (x : BitVec wIn) :
    extBitVec .unsigned wOut x = BitVec.zeroExtend wOut x :=
  rfl

/-- Signed resizing is `BitVec.signExtend`. -/
@[simp] theorem extBitVec_signed (wOut : ℕ) {wIn : ℕ} (x : BitVec wIn) :
    extBitVec .signed wOut x = BitVec.signExtend wOut x :=
  rfl

/-- Resizing a bitvector to its own width is the identity for both signages. -/
@[simp] theorem extBitVec_self (s : Signage) {w : ℕ} (x : BitVec w) :
    extBitVec s w x = x := by
  cases s with
  | unsigned => simp [extBitVec]
  | signed => simp [extBitVec]

/-- Word-level binary datapath operators in the RTL intermediate language (`main.tex:319-366`). -/
inductive BinOp : Type
  /-- Modular addition `+` at the operator's output bitwidth. -/
  | add
  /-- Modular multiplication `*` at the operator's output bitwidth. -/
  | mul
  /-- Logical left shift `<<` by an unsigned shift amount. -/
  | shl
  /-- Logical right shift `>>` by an unsigned shift amount. -/
  | lshr
  /-- Arithmetic (sign-preserving) right shift `>>>` by an unsigned shift amount. -/
  | ashr
  deriving DecidableEq, Repr

/-- Evaluate a binary RTL operator `op` at output bitwidth `wOut` on operands `x : BitVec wL`
and `y : BitVec wR` resized with signages `sL` and `sR`. Shift amounts are interpreted as
unsigned natural numbers via `BitVec.toNat` following Verilog semantics. -/
@[expose] def evalBinOp (op : BinOp) (wOut : ℕ) (sL : Signage) {wL : ℕ} (x : BitVec wL)
    (sR : Signage) {wR : ℕ} (y : BitVec wR) : BitVec wOut :=
  match op with
  | .add => extBitVec sL wOut x + extBitVec sR wOut y
  | .mul => extBitVec sL wOut x * extBitVec sR wOut y
  | .shl => extBitVec sL wOut x <<< y.toNat
  | .lshr => extBitVec sL wOut x >>> y.toNat
  | .ashr => (extBitVec sL wOut x).sshiftRight y.toNat

@[simp] theorem evalBinOp_add (wOut : ℕ) (sL : Signage) {wL : ℕ} (x : BitVec wL)
    (sR : Signage) {wR : ℕ} (y : BitVec wR) :
    evalBinOp .add wOut sL x sR y = extBitVec sL wOut x + extBitVec sR wOut y :=
  rfl

@[simp] theorem evalBinOp_mul (wOut : ℕ) (sL : Signage) {wL : ℕ} (x : BitVec wL)
    (sR : Signage) {wR : ℕ} (y : BitVec wR) :
    evalBinOp .mul wOut sL x sR y = extBitVec sL wOut x * extBitVec sR wOut y :=
  rfl

@[simp] theorem evalBinOp_shl (wOut : ℕ) (sL : Signage) {wL : ℕ} (x : BitVec wL)
    (sR : Signage) {wR : ℕ} (y : BitVec wR) :
    evalBinOp .shl wOut sL x sR y = extBitVec sL wOut x <<< y.toNat :=
  rfl

@[simp] theorem evalBinOp_lshr (wOut : ℕ) (sL : Signage) {wL : ℕ} (x : BitVec wL)
    (sR : Signage) {wR : ℕ} (y : BitVec wR) :
    evalBinOp .lshr wOut sL x sR y = extBitVec sL wOut x >>> y.toNat :=
  rfl

@[simp] theorem evalBinOp_ashr (wOut : ℕ) (sL : Signage) {wL : ℕ} (x : BitVec wL)
    (sR : Signage) {wR : ℕ} (y : BitVec wR) :
    evalBinOp .ashr wOut sL x sR y = (extBitVec sL wOut x).sshiftRight y.toNat :=
  rfl

/-- Typed input environment assigning a `BitVec (widthOf v)` value to every primary input
variable `v : Var`. -/
abbrev RTLEnv {Var : Type*} (widthOf : Var → ℕ) : Type _ :=
  (v : Var) → BitVec (widthOf v)

/-- Combinational word-level RTL intermediate language (`main.tex:319-335`, S-expressions with
explicit output and operand bitwidth/signage annotations). -/
inductive RTLExpr {Var : Type*} (widthOf : Var → ℕ) : Type _
  /-- Primary input signal `v` with signage `s` and bitwidth `widthOf v`. -/
  | var (v : Var) (s : Signage)
  /-- Bitvector constant of width `w`, signage `s`, and value `val`. -/
  | const (w : ℕ) (s : Signage) (val : BitVec w)
  /-- Binary word-level operator with output width `wOut`, output signage `sOut`, and operand
  signages `sL`, `sR` (operand widths come from `lhs.width` and `rhs.width`). -/
  | binOp (op : BinOp) (wOut : ℕ) (sOut : Signage)
      (sL : Signage) (lhs : RTLExpr widthOf)
      (sR : Signage) (rhs : RTLExpr widthOf)
  /-- Multiplexer (`SEL` node, `main.tex:568-573`) selecting `tBranch` when `cond ≠ 0` and
  `fBranch` when `cond = 0`. -/
  | mux (wOut : ℕ) (sOut : Signage) (cond : RTLExpr widthOf)
      (sT : Signage) (tBranch : RTLExpr widthOf)
      (sF : Signage) (fBranch : RTLExpr widthOf)
  /-- Explicit bitwidth and signage conversion (used for bitwidth reduction and standardized
  intermediate steps, `main.tex:370, 499`). -/
  | cast (wOut : ℕ) (sOut : Signage) (sIn : Signage) (arg : RTLExpr widthOf)

namespace RTLExpr

variable {Var : Type*} {widthOf : Var → ℕ}

/-- Output bitwidth of an `RTLExpr`. -/
@[expose] def width : RTLExpr widthOf → ℕ
  | .var v _ => widthOf v
  | .const w _ _ => w
  | .binOp _ wOut _ _ _ _ _ => wOut
  | .mux wOut _ _ _ _ _ _ => wOut
  | .cast wOut _ _ _ => wOut

/-- Output signage annotation of an `RTLExpr`. -/
@[expose] def signage : RTLExpr widthOf → Signage
  | .var _ s => s
  | .const _ s _ => s
  | .binOp _ _ sOut _ _ _ _ => sOut
  | .mux _ sOut _ _ _ _ _ => sOut
  | .cast _ sOut _ _ => sOut

@[simp] theorem width_var (v : Var) (s : Signage) :
    (RTLExpr.var (widthOf := widthOf) v s).width = widthOf v := rfl

@[simp] theorem width_const (w : ℕ) (s : Signage) (val : BitVec w) :
    (RTLExpr.const (widthOf := widthOf) w s val).width = w := rfl

@[simp] theorem width_binOp (op : BinOp) (wOut : ℕ) (sOut sL : Signage)
    (lhs : RTLExpr widthOf) (sR : Signage) (rhs : RTLExpr widthOf) :
    (RTLExpr.binOp op wOut sOut sL lhs sR rhs).width = wOut := rfl

@[simp] theorem width_mux (wOut : ℕ) (sOut : Signage) (cond : RTLExpr widthOf)
    (sT : Signage) (tBranch : RTLExpr widthOf) (sF : Signage) (fBranch : RTLExpr widthOf) :
    (RTLExpr.mux wOut sOut cond sT tBranch sF fBranch).width = wOut := rfl

@[simp] theorem width_cast (wOut : ℕ) (sOut sIn : Signage) (arg : RTLExpr widthOf) :
    (RTLExpr.cast wOut sOut sIn arg).width = wOut := rfl

/-- Functional bitvector semantics of an `RTLExpr` under input assignment `ρ`
(`main.tex:319-335`). -/
@[expose] def eval (ρ : RTLEnv widthOf) : (e : RTLExpr widthOf) → BitVec e.width
  | .var v _ => ρ v
  | .const _ _ val => val
  | .binOp op wOut _ sL lhs sR rhs =>
      evalBinOp op wOut sL (eval ρ lhs) sR (eval ρ rhs)
  | .mux wOut _ cond sT tBranch sF fBranch =>
      if (eval ρ cond).toNat ≠ 0 then
        extBitVec sT wOut (eval ρ tBranch)
      else
        extBitVec sF wOut (eval ρ fBranch)
  | .cast wOut _ sIn arg =>
      extBitVec sIn wOut (eval ρ arg)

@[simp] theorem eval_var (ρ : RTLEnv widthOf) (v : Var) (s : Signage) :
    eval ρ (.var v s) = ρ v := rfl

@[simp] theorem eval_const (ρ : RTLEnv widthOf) (w : ℕ) (s : Signage) (val : BitVec w) :
    eval ρ (.const w s val) = val := rfl

@[simp] theorem eval_binOp (ρ : RTLEnv widthOf) (op : BinOp) (wOut : ℕ) (sOut sL : Signage)
    (lhs : RTLExpr widthOf) (sR : Signage) (rhs : RTLExpr widthOf) :
    eval ρ (.binOp op wOut sOut sL lhs sR rhs) =
      evalBinOp op wOut sL (eval ρ lhs) sR (eval ρ rhs) := rfl

@[simp] theorem eval_mux (ρ : RTLEnv widthOf) (wOut : ℕ) (sOut : Signage)
    (cond : RTLExpr widthOf) (sT : Signage) (tBranch : RTLExpr widthOf)
    (sF : Signage) (fBranch : RTLExpr widthOf) :
    eval ρ (.mux wOut sOut cond sT tBranch sF fBranch) =
      if (eval ρ cond).toNat ≠ 0 then
        extBitVec sT wOut (eval ρ tBranch)
      else
        extBitVec sF wOut (eval ρ fBranch) := rfl

@[simp] theorem eval_cast (ρ : RTLEnv widthOf) (wOut : ℕ) (sOut sIn : Signage)
    (arg : RTLExpr widthOf) :
    eval ρ (.cast wOut sOut sIn arg) = extBitVec sIn wOut (eval ρ arg) := rfl

end RTLExpr

/-- Transactional combinational equivalence checking (`main.tex:168`): two RTL designs `e₁` and
`e₂` are equivalent under input constraint predicate `P` if they have identical output bitwidth
and produce identical outputs on all valid inputs satisfying `P`. -/
def EquivOn {Var : Type*} {widthOf : Var → ℕ}
    (P : RTLEnv widthOf → Prop) (e₁ e₂ : RTLExpr widthOf) : Prop :=
  ∃ h : e₁.width = e₂.width, ∀ ρ : RTLEnv widthOf, P ρ → (e₁.eval ρ).cast h = e₂.eval ρ

/-- Unconstrained combinational equivalence checking (`EquivOn` with `P := fun _ ↦ True`). -/
abbrev UnconstrainedEquiv {Var : Type*} {widthOf : Var → ℕ}
    (e₁ e₂ : RTLExpr widthOf) : Prop :=
  EquivOn (fun _ ↦ True) e₁ e₂

/-- Characterization of `EquivOn` as output bitwidth equality plus pointwise bitvector equality
under `P`. -/
theorem equivOn_iff {Var : Type*} {widthOf : Var → ℕ}
    {P : RTLEnv widthOf → Prop} {e₁ e₂ : RTLExpr widthOf} :
    EquivOn P e₁ e₂ ↔
      ∃ h : e₁.width = e₂.width, ∀ ρ : RTLEnv widthOf, P ρ → (e₁.eval ρ).cast h = e₂.eval ρ :=
  Iff.rfl

/-- Characterization of `EquivOn` when both expressions share the same output bitwidth `w`. -/
theorem equivOn_iff_of_width_eq {Var : Type*} {widthOf : Var → ℕ}
    {P : RTLEnv widthOf → Prop} {e₁ e₂ : RTLExpr widthOf} (hw : e₁.width = e₂.width) :
    EquivOn P e₁ e₂ ↔ ∀ ρ : RTLEnv widthOf, P ρ → (e₁.eval ρ).cast hw = e₂.eval ρ := by
  constructor
  · rintro ⟨_, h⟩ ρ hρ
    exact h ρ hρ
  · intro h
    exact ⟨hw, h⟩

/-- Characterization of `UnconstrainedEquiv` when both expressions have definitionally equal
output bitwidth. -/
theorem unconstrainedEquiv_iff_eval_eq {Var : Type*} {widthOf : Var → ℕ}
    {e₁ e₂ : RTLExpr widthOf} (hw : e₁.width = e₂.width) :
    UnconstrainedEquiv e₁ e₂ ↔ ∀ ρ : RTLEnv widthOf, (e₁.eval ρ).cast hw = e₂.eval ρ := by
  rw [UnconstrainedEquiv, equivOn_iff_of_width_eq hw]
  simp

/-- Generic operator-labelled expression trees represented inside an e-graph
(`main.tex:218-221, 320-322`). -/
inductive Term (Op : Type*) : Type _
  /-- Operator node `op` applied to an ordered list of child subterms `args`. -/
  | node (op : Op) (args : List (Term Op))

/-- Structural evaluation of a `Term Op` given an operator semantics `interp`. -/
@[expose] def Term.eval {Op Val : Type*} (interp : Op → List Val → Val) : Term Op → Val
  | .node op args => interp op (args.map (Term.eval interp))

/-- Unfolding equation for `Term.eval` on a `Term.node`. -/
@[simp] theorem Term.eval_node {Op Val : Type*} (interp : Op → List Val → Val)
    (op : Op) (args : List (Term Op)) :
    Term.eval interp (.node op args) = interp op (args.map (Term.eval interp)) := by
  rw [Term.eval]

/-- An e-graph clustering equivalent e-nodes `N` into e-classes `C`, where each e-node carries an
operator label in `Op` and points to an ordered list of child e-classes
(`main.tex:218-221, 377-379, 434`). -/
@[ext] structure EGraph (Op C N : Type*) where
  /-- Maps each e-node `n ∈ N` to its containing e-class `class(n) ∈ C` (`main.tex:434`). -/
  eclass : N → C
  /-- Operator or constant/variable label of each e-node `n ∈ N`. -/
  op : N → Op
  /-- Ordered list of child e-classes of each e-node `n ∈ N`. -/
  children : N → List C

namespace EGraph

variable {Op C N : Type*}

/-- Edge predicate `(n, c) ∈ E`: e-node `n` has child e-class `c` (`main.tex:434`). -/
def HasEdge (G : EGraph Op C N) (n : N) (c : C) : Prop :=
  c ∈ G.children n

/-- Characterization of `HasEdge`. -/
theorem hasEdge_iff (G : EGraph Op C N) (n : N) (c : C) :
    G.HasEdge n c ↔ c ∈ G.children n :=
  Iff.rfl

/-- Directed child relation between e-classes: `c₁` has an e-node pointing to child e-class `c₂`
(`main.tex:377`). -/
def childRel (G : EGraph Op C N) (c₁ c₂ : C) : Prop :=
  ∃ n : N, G.eclass n = c₁ ∧ c₂ ∈ G.children n

/-- Characterization of `childRel`. -/
theorem childRel_iff (G : EGraph Op C N) (c₁ c₂ : C) :
    G.childRel c₁ c₂ ↔ ∃ n : N, G.eclass n = c₁ ∧ c₂ ∈ G.children n :=
  Iff.rfl

/-- The directed graph on e-classes `C` induced by e-node child pointers, reusing
`Mathlib.Combinatorics.Digraph.Basic`. -/
def classDigraph (G : EGraph Op C N) : Digraph C where
  Adj := G.childRel

@[simp] theorem classDigraph_adj (G : EGraph Op C N) (c₁ c₂ : C) :
    G.classDigraph.Adj c₁ c₂ ↔ G.childRel c₁ c₂ :=
  Iff.rfl

/-- Set `N_c` of all e-nodes belonging to e-class `c` (`main.tex:434`). -/
def classNodes [Fintype N] [DecidableEq C] (G : EGraph Op C N) (c : C) : Finset N :=
  Finset.univ.filter fun n ↦ G.eclass n = c

/-- Membership in `N_c`. -/
@[simp] theorem mem_classNodes [Fintype N] [DecidableEq C] (G : EGraph Op C N) (c : C) (n : N) :
    n ∈ G.classNodes c ↔ G.eclass n = c := by
  simp [classNodes]

/-- Set `P_c` of all parent e-nodes pointing to e-class `c` (`main.tex:434`). -/
def parentNodes [Fintype N] [DecidableEq C] (G : EGraph Op C N) (c : C) : Finset N :=
  Finset.univ.filter fun n ↦ c ∈ G.children n

/-- Membership in `P_c`. -/
@[simp] theorem mem_parentNodes [Fintype N] [DecidableEq C] (G : EGraph Op C N) (c : C) (n : N) :
    n ∈ G.parentNodes c ↔ c ∈ G.children n := by
  simp [parentNodes]

/-- The node sets `N_c` form a pairwise disjoint partition of `Finset.univ : Finset N`. -/
theorem pairwiseDisjoint_classNodes [Fintype N] [DecidableEq C] (G : EGraph Op C N) :
    Set.PairwiseDisjoint (Set.univ : Set C) G.classNodes := by
  intro c₁ _ c₂ _ hne
  change Disjoint (G.classNodes c₁) (G.classNodes c₂)
  rw [Finset.disjoint_left]
  intro n hn₁ hn₂
  rw [mem_classNodes] at hn₁ hn₂
  exact hne (hn₁.symm.trans hn₂)

/-- Every e-node belongs to `N_{class(n)}`, so the disjoint union of `N_c` over `c ∈ C` is all
e-nodes. -/
theorem biUnion_classNodes [Fintype C] [Fintype N] [DecidableEq C] [DecidableEq N]
    (G : EGraph Op C N) :
    Finset.univ.biUnion G.classNodes = Finset.univ := by
  ext n
  simp only [Finset.mem_biUnion, Finset.mem_univ, mem_classNodes, true_and, iff_true]
  exact ⟨G.eclass n, rfl⟩

/-- Representation relation: expression `t : Term Op` is represented by e-class `c` in `G`
(`main.tex:218, 375`). -/
inductive Represents (G : EGraph Op C N) : C → Term Op → Prop
  /-- An e-node `n` in class `c` with child classes `G.children n` represents `.node (G.op n) ts`
  whenever each child class represents the corresponding subterm in `ts`. -/
  | node (n : N) (ts : List (Term Op))
      (hchildren : List.Forall₂ G.Represents (G.children n) ts) :
      G.Represents (G.eclass n) (.node (G.op n) ts)

/-- Semantic soundness invariant of an e-graph (`main.tex:220, 372`): every e-class `c` denotes a
single semantic value `sem c` preserved by every e-node `n` in `c`. -/
def SemanticallySound {Val : Type*} (G : EGraph Op C N)
    (interp : Op → List Val → Val) (sem : C → Val) : Prop :=
  ∀ n : N, interp (G.op n) ((G.children n).map sem) = sem (G.eclass n)

/-- Characterization of `SemanticallySound`. -/
theorem semanticallySound_iff {Val : Type*} (G : EGraph Op C N)
    (interp : Op → List Val → Val) (sem : C → Val) :
    G.SemanticallySound interp sem ↔
      ∀ n : N, interp (G.op n) ((G.children n).map sem) = sem (G.eclass n) :=
  Iff.rfl

end EGraph

end Papers.arxiv_2308_00431

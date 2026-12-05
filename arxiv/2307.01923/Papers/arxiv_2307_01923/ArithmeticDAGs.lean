module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Gold, Koray Karabina, Francis C.
   Motta, "An Algorithm for Persistent Homology Computation Using Homomorphic Encryption",
   arXiv:2307.01923 (v1), https://arxiv.org/abs/2307.01923v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01923.ArithmeticCircuits

import Mathlib.Tactic.Ring

/-!
# Straight-Line Program / DAG Arithmetic Circuits with Wire Sharing

This module formalizes shared-wire arithmetic DAGs (straight-line programs) over an arbitrary
scalar ring `R` and input index type `ι`:

1. `DagGate`, `DagState`, well-formedness (`DagState.Wf`), monotonic extension
   (`DagState.Extends`), wire evaluation (`evalWire`), wire multiplicative depth (`wireDepth`),
   maximum internal gate depth (`maxGateDepth`), and sharing-aware gate counts
   (`dagMulCount`, `dagSmulCount`, `dagAddCount`, `dagOpCount`).
2. Composable `ArithDAG` builders (`sumFinDAG`, `squarePowDAG`) and homomorphic evaluation
   (`HEScheme.evalDagWire`, `HEScheme.evalDAG`, `HEScheme.dec_evalDAG`).
3. The Section 2.2 iterated-squaring sum circuit `exampleSumSqDAG`, proving multiplicative depth
   `n`, exact multiplication count `n * (n + 1) / 2`, addition count `n - 1`, and quadratic total
   operation complexity `≤ n ^ 2`.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2307_01923

attribute [local simp] HEScheme.dec_enc HEScheme.dec_constEnc HEScheme.dec_add HEScheme.dec_sub
public section

/-! ### Gates and Shared Straight-Line Program State -/

section DagDefinitions

/-- Single gate inside a wire-indexed arithmetic DAG over scalar ring `R` and input type `ι`.
Wire `w` references gate `w` counted from the bottom of the gate list. -/
inductive DagGate (R : Type*) (ι : Type*)
  /-- Constant plaintext gate returning `c`. -/
  | const (c : R)
  /-- Input wire reading coordinate `i`. -/
  | input (i : ι)
  /-- Addition of two prior wires. -/
  | add (w₁ w₂ : ℕ)
  /-- Subtraction of two prior wires. -/
  | sub (w₁ w₂ : ℕ)
  /-- Plaintext scalar multiplication of a prior wire by `c`. -/
  | smul (c : R) (w : ℕ)
  /-- Ciphertext multiplication of two prior wires. -/
  | mul (w₁ w₂ : ℕ)

namespace DagGate

/-- Evaluate a single gate `g` given input assignment `x` and prior wire values `env`. -/
def eval {R ι : Type*} [Ring R] (x : ι → R) (env : ℕ → R) : DagGate R ι → R
  | .const c => c
  | .input i => x i
  | .add w₁ w₂ => env w₁ + env w₂
  | .sub w₁ w₂ => env w₁ - env w₂
  | .smul c w => c * env w
  | .mul w₁ w₂ => env w₁ * env w₂

/-- Definitional unfolding of `DagGate.eval`. -/
theorem eval_def {R ι : Type*} [Ring R] (x : ι → R) (env : ℕ → R) (g : DagGate R ι) :
    g.eval x env = match g with
      | .const c => c
      | .input i => x i
      | .add w₁ w₂ => env w₁ + env w₂
      | .sub w₁ w₂ => env w₁ - env w₂
      | .smul c w => c * env w
      | .mul w₁ w₂ => env w₁ * env w₂ := by
  cases g <;> rfl

/-- Evaluate a constant gate. -/
@[simp] theorem eval_const {R ι : Type*} [Ring R] (x : ι → R) (env : ℕ → R) (c : R) :
    (const c).eval x env = c := by rfl

/-- Evaluate an input gate. -/
@[simp] theorem eval_input {R ι : Type*} [Ring R] (x : ι → R) (env : ℕ → R) (i : ι) :
    (input i : DagGate R ι).eval x env = x i := by rfl

/-- Evaluate an addition gate. -/
@[simp] theorem eval_add {R ι : Type*} [Ring R] (x : ι → R) (env : ℕ → R) (w₁ w₂ : ℕ) :
    (add w₁ w₂ : DagGate R ι).eval x env = env w₁ + env w₂ := by rfl

/-- Evaluate a subtraction gate. -/
@[simp] theorem eval_sub {R ι : Type*} [Ring R] (x : ι → R) (env : ℕ → R) (w₁ w₂ : ℕ) :
    (sub w₁ w₂ : DagGate R ι).eval x env = env w₁ - env w₂ := by rfl

/-- Evaluate a scalar multiplication gate. -/
@[simp] theorem eval_smul {R ι : Type*} [Ring R] (x : ι → R) (env : ℕ → R) (c : R) (w : ℕ) :
    (smul c w : DagGate R ι).eval x env = c * env w := by rfl

/-- Evaluate a multiplication gate. -/
@[simp] theorem eval_mul {R ι : Type*} [Ring R] (x : ι → R) (env : ℕ → R) (w₁ w₂ : ℕ) :
    (mul w₁ w₂ : DagGate R ι).eval x env = env w₁ * env w₂ := by rfl

/-- Multiplicative depth of a single gate `g` given prior wire depths `env`. -/
def depth {R ι : Type*} (env : ℕ → ℕ) : DagGate R ι → ℕ
  | .const _ => 0
  | .input _ => 0
  | .add w₁ w₂ => max (env w₁) (env w₂)
  | .sub w₁ w₂ => max (env w₁) (env w₂)
  | .smul _ w => env w
  | .mul w₁ w₂ => max (env w₁) (env w₂) + 1

/-- Definitional unfolding of `DagGate.depth`. -/
theorem depth_def {R ι : Type*} (env : ℕ → ℕ) (g : DagGate R ι) :
    g.depth env = match g with
      | .const _ => 0
      | .input _ => 0
      | .add w₁ w₂ => max (env w₁) (env w₂)
      | .sub w₁ w₂ => max (env w₁) (env w₂)
      | .smul _ w => env w
      | .mul w₁ w₂ => max (env w₁) (env w₂) + 1 := by
  cases g <;> rfl

/-- Depth of a constant gate is `0`. -/
@[simp] theorem depth_const {R ι : Type*} (env : ℕ → ℕ) (c : R) :
    (const c : DagGate R ι).depth env = 0 := by rfl

/-- Depth of an input gate is `0`. -/
@[simp] theorem depth_input {R ι : Type*} (env : ℕ → ℕ) (i : ι) :
    (input i : DagGate R ι).depth env = 0 := by rfl

/-- Depth of an addition gate. -/
@[simp] theorem depth_add {R ι : Type*} (env : ℕ → ℕ) (w₁ w₂ : ℕ) :
    (add w₁ w₂ : DagGate R ι).depth env = max (env w₁) (env w₂) := by rfl

/-- Depth of a subtraction gate. -/
@[simp] theorem depth_sub {R ι : Type*} (env : ℕ → ℕ) (w₁ w₂ : ℕ) :
    (sub w₁ w₂ : DagGate R ι).depth env = max (env w₁) (env w₂) := by rfl

/-- Depth of a plaintext scalar multiplication gate. -/
@[simp] theorem depth_smul {R ι : Type*} (env : ℕ → ℕ) (c : R) (w : ℕ) :
    (smul c w : DagGate R ι).depth env = env w := by rfl

/-- Depth of a multiplication gate. -/
@[simp] theorem depth_mul {R ι : Type*} (env : ℕ → ℕ) (w₁ w₂ : ℕ) :
    (mul w₁ w₂ : DagGate R ι).depth env = max (env w₁) (env w₂) + 1 := by rfl

/-- Well-formedness of a gate appended at index `k`: all referenced wires lie strictly below `k`.
-/
def wf {R ι : Type*} (k : ℕ) : DagGate R ι → Prop
  | .const _ => True
  | .input _ => True
  | .add w₁ w₂ => w₁ < k ∧ w₂ < k
  | .sub w₁ w₂ => w₁ < k ∧ w₂ < k
  | .smul _ w => w < k
  | .mul w₁ w₂ => w₁ < k ∧ w₂ < k

/-- Definitional unfolding of `DagGate.wf`. -/
theorem wf_def {R ι : Type*} (k : ℕ) (g : DagGate R ι) :
    g.wf k = match g with
      | .const _ => True
      | .input _ => True
      | .add w₁ w₂ => w₁ < k ∧ w₂ < k
      | .sub w₁ w₂ => w₁ < k ∧ w₂ < k
      | .smul _ w => w < k
      | .mul w₁ w₂ => w₁ < k ∧ w₂ < k := by
  cases g <;> rfl

/-- Monotonicity of `DagGate.wf` under larger wire bounds. -/
theorem wf_mono {R ι : Type*} {k k' : ℕ} (hk : k ≤ k') {g : DagGate R ι} (hg : g.wf k) :
    g.wf k' := by
  cases g <;> simp only [wf] at hg ⊢ <;> omega

/-- `wf` on `const` holds unconditionally. -/
@[simp] theorem wf_const_iff {R ι : Type*} (k : ℕ) (c : R) :
    (const c : DagGate R ι).wf k ↔ True := by rfl
/-- `wf` on `input` holds unconditionally. -/
@[simp] theorem wf_input_iff {R ι : Type*} (k : ℕ) (i : ι) :
    (input i : DagGate R ι).wf k ↔ True := by rfl
/-- `wf` on `add` holds iff both wires lie below `k`. -/
@[simp] theorem wf_add_iff {R ι : Type*} (k w₁ w₂ : ℕ) :
    (add w₁ w₂ : DagGate R ι).wf k ↔ w₁ < k ∧ w₂ < k := by rfl
/-- `wf` on `sub` holds iff both wires lie below `k`. -/
@[simp] theorem wf_sub_iff {R ι : Type*} (k w₁ w₂ : ℕ) :
    (sub w₁ w₂ : DagGate R ι).wf k ↔ w₁ < k ∧ w₂ < k := by rfl
/-- `wf` on `smul` holds iff the input wire lies below `k`. -/
@[simp] theorem wf_smul_iff {R ι : Type*} (k : ℕ) (c : R) (w : ℕ) :
    (smul c w : DagGate R ι).wf k ↔ w < k := by rfl
/-- `wf` on `mul` holds iff both wires lie below `k`. -/
@[simp] theorem wf_mul_iff {R ι : Type*} (k w₁ w₂ : ℕ) :
    (mul w₁ w₂ : DagGate R ι).wf k ↔ w₁ < k ∧ w₂ < k := by rfl

/-- Indicator predicate for ciphertext multiplication gates (`mul`). -/
def isMul {R ι : Type*} : DagGate R ι → Bool
  | .mul _ _ => true
  | _ => false

/-- Indicator predicate for plaintext scalar multiplication gates (`smul`). -/
def isSmul {R ι : Type*} : DagGate R ι → Bool
  | .smul _ _ => true
  | _ => false

/-- Indicator predicate for additive gates (`add` and `sub`). -/
def isAdd {R ι : Type*} : DagGate R ι → Bool
  | .add _ _ => true
  | .sub _ _ => true
  | _ => false

/-- `isMul` on `const` is `false`. -/
@[simp] theorem isMul_const {R ι : Type*} (c : R) :
    (const c : DagGate R ι).isMul = false := by rfl
/-- `isMul` on `input` is `false`. -/
@[simp] theorem isMul_input {R ι : Type*} (i : ι) :
    (input i : DagGate R ι).isMul = false := by rfl
/-- `isMul` on `add` is `false`. -/
@[simp] theorem isMul_add {R ι : Type*} (w₁ w₂ : ℕ) :
    (add w₁ w₂ : DagGate R ι).isMul = false := by rfl
/-- `isMul` on `sub` is `false`. -/
@[simp] theorem isMul_sub {R ι : Type*} (w₁ w₂ : ℕ) :
    (sub w₁ w₂ : DagGate R ι).isMul = false := by rfl
/-- `isMul` on `smul` is `false`. -/
@[simp] theorem isMul_smul {R ι : Type*} (c : R) (w : ℕ) :
    (smul c w : DagGate R ι).isMul = false := by rfl
/-- `isMul` on `mul` is `true`. -/
@[simp] theorem isMul_mul {R ι : Type*} (w₁ w₂ : ℕ) :
    (mul w₁ w₂ : DagGate R ι).isMul = true := by rfl

/-- `isSmul` on `const` is `false`. -/
@[simp] theorem isSmul_const {R ι : Type*} (c : R) :
    (const c : DagGate R ι).isSmul = false := by rfl
/-- `isSmul` on `input` is `false`. -/
@[simp] theorem isSmul_input {R ι : Type*} (i : ι) :
    (input i : DagGate R ι).isSmul = false := by rfl
/-- `isSmul` on `add` is `false`. -/
@[simp] theorem isSmul_add {R ι : Type*} (w₁ w₂ : ℕ) :
    (add w₁ w₂ : DagGate R ι).isSmul = false := by rfl
/-- `isSmul` on `sub` is `false`. -/
@[simp] theorem isSmul_sub {R ι : Type*} (w₁ w₂ : ℕ) :
    (sub w₁ w₂ : DagGate R ι).isSmul = false := by rfl
/-- `isSmul` on `smul` is `true`. -/
@[simp] theorem isSmul_smul {R ι : Type*} (c : R) (w : ℕ) :
    (smul c w : DagGate R ι).isSmul = true := by rfl
/-- `isSmul` on `mul` is `false`. -/
@[simp] theorem isSmul_mul {R ι : Type*} (w₁ w₂ : ℕ) :
    (mul w₁ w₂ : DagGate R ι).isSmul = false := by rfl

/-- `isAdd` on `const` is `false`. -/
@[simp] theorem isAdd_const {R ι : Type*} (c : R) :
    (const c : DagGate R ι).isAdd = false := by rfl
/-- `isAdd` on `input` is `false`. -/
@[simp] theorem isAdd_input {R ι : Type*} (i : ι) :
    (input i : DagGate R ι).isAdd = false := by rfl
/-- `isAdd` on `add` is `true`. -/
@[simp] theorem isAdd_add {R ι : Type*} (w₁ w₂ : ℕ) :
    (add w₁ w₂ : DagGate R ι).isAdd = true := by rfl
/-- `isAdd` on `sub` is `true`. -/
@[simp] theorem isAdd_sub {R ι : Type*} (w₁ w₂ : ℕ) :
    (sub w₁ w₂ : DagGate R ι).isAdd = true := by rfl
/-- `isAdd` on `smul` is `false`. -/
@[simp] theorem isAdd_smul {R ι : Type*} (c : R) (w : ℕ) :
    (smul c w : DagGate R ι).isAdd = false := by rfl
/-- `isAdd` on `mul` is `false`. -/
@[simp] theorem isAdd_mul {R ι : Type*} (w₁ w₂ : ℕ) :
    (mul w₁ w₂ : DagGate R ι).isAdd = false := by rfl

end DagGate

/-- Recursive evaluation of a reverse-topological gate list. -/
def evalGates {R ι : Type*} [Ring R] (x : ι → R) : List (DagGate R ι) → (ℕ → R)
  | [] => fun _ ↦ 0
  | g :: gs =>
    let env := evalGates x gs
    let v := g.eval x env
    fun w ↦ if w = gs.length then v else env w

/-- Recursive multiplicative depth map of a reverse-topological gate list. -/
def depthGates {R ι : Type*} : List (DagGate R ι) → (ℕ → ℕ)
  | [] => fun _ ↦ 0
  | g :: gs =>
    let env := depthGates gs
    let d := g.depth env
    fun w ↦ if w = gs.length then d else env w

/-- Maximum multiplicative depth across all gates in a reverse-topological gate list. -/
def maxGateDepthGates {R ι : Type*} : List (DagGate R ι) → ℕ
  | [] => 0
  | g :: gs => max (g.depth (depthGates gs)) (maxGateDepthGates gs)

/-- Topological well-formedness invariant for a reverse-order gate list. -/
def wfGates {R ι : Type*} : List (DagGate R ι) → Prop
  | [] => True
  | g :: gs => g.wf gs.length ∧ wfGates gs

/-- Straight-line program state storing allocated gates in reverse execution order (head is the
most recently allocated wire at index `gates.length - 1`). -/
@[ext]
structure DagState (R : Type*) (ι : Type*) where
  /-- Allocated gates in reverse topological order. -/
  gates : List (DagGate R ι)

namespace DagState

/-- Empty DAG state with zero gates. -/
def empty (R ι : Type*) : DagState R ι := ⟨[]⟩

/-- Definitional unfolding of `DagState.empty`. -/
theorem empty_def (R ι : Type*) : empty R ι = ⟨[]⟩ := by rfl

/-- Topological well-formedness predicate for `DagState`. -/
def Wf {R ι : Type*} (S : DagState R ι) : Prop := wfGates S.gates

/-- Definitional unfolding of `DagState.Wf`. -/
theorem wf_def {R ι : Type*} (S : DagState R ι) : S.Wf = wfGates S.gates := by rfl

/-- The empty state is well-formed. -/
@[simp] theorem wf_empty {R ι : Type*} : (empty R ι).Wf := trivial

/-- Monotonic suffix extension relation `S.Extends S'`: `S'` only allocates new gates on top of
`S`, leaving all wire indices `< S.gates.length` intact. -/
def Extends {R ι : Type*} (S S' : DagState R ι) : Prop := S.gates <:+ S'.gates

/-- Definitional unfolding of `DagState.Extends`. -/
theorem extends_def {R ι : Type*} (S S' : DagState R ι) :
    S.Extends S' = (S.gates <:+ S'.gates) := by rfl

/-- Reflexivity of `DagState.Extends`. -/
theorem Extends.refl {R ι : Type*} (S : DagState R ι) : S.Extends S := List.suffix_rfl

/-- Transitivity of `DagState.Extends`. -/
theorem Extends.trans {R ι : Type*} {S₁ S₂ S₃ : DagState R ι}
    (h₁₂ : S₁.Extends S₂) (h₂₃ : S₂.Extends S₃) : S₁.Extends S₃ :=
  List.IsSuffix.trans h₁₂ h₂₃

/-- Extension preserves or increases gate list length. -/
theorem Extends.length_le {R ι : Type*} {S S' : DagState R ι} (h : S.Extends S') :
    S.gates.length ≤ S'.gates.length :=
  List.IsSuffix.length_le h

/-- Value computed at wire `w` in `S` on input assignment `x`. -/
def evalWire {R ι : Type*} [Ring R] (S : DagState R ι) (x : ι → R) (w : ℕ) : R :=
  evalGates x S.gates w

/-- Definitional unfolding of `DagState.evalWire`. -/
theorem evalWire_def {R ι : Type*} [Ring R] (S : DagState R ι) (x : ι → R) (w : ℕ) :
    S.evalWire x w = evalGates x S.gates w := by rfl

/-- Multiplicative depth of wire `w` in `S`. -/
def wireDepth {R ι : Type*} (S : DagState R ι) (w : ℕ) : ℕ :=
  depthGates S.gates w

/-- Definitional unfolding of `DagState.wireDepth`. -/
theorem wireDepth_def {R ι : Type*} (S : DagState R ι) (w : ℕ) :
    S.wireDepth w = depthGates S.gates w := by rfl

/-- Maximum multiplicative depth over all gates allocated in `S`. -/
def maxGateDepth {R ι : Type*} (S : DagState R ι) : ℕ :=
  maxGateDepthGates S.gates

/-- Definitional unfolding of `DagState.maxGateDepth`. -/
theorem maxGateDepth_def {R ι : Type*} (S : DagState R ι) :
    S.maxGateDepth = maxGateDepthGates S.gates := by rfl

/-- Total number of ciphertext multiplication gates (`mul`) in `S`. -/
def dagMulCount {R ι : Type*} (S : DagState R ι) : ℕ :=
  S.gates.countP DagGate.isMul

/-- Total number of plaintext scalar multiplication gates (`smul`) in `S`. -/
def dagSmulCount {R ι : Type*} (S : DagState R ι) : ℕ :=
  S.gates.countP DagGate.isSmul

/-- Total number of additive gates (`add` and `sub`) in `S`. -/
def dagAddCount {R ι : Type*} (S : DagState R ι) : ℕ :=
  S.gates.countP DagGate.isAdd

/-- Total arithmetic operation count (`mul`, `smul`, `add`, `sub`) in `S`. -/
def dagOpCount {R ι : Type*} (S : DagState R ι) : ℕ :=
  S.dagMulCount + S.dagSmulCount + S.dagAddCount

/-- Definitional unfolding of `DagState.dagOpCount`. -/
theorem dagOpCount_def {R ι : Type*} (S : DagState R ι) :
    S.dagOpCount = S.dagMulCount + S.dagSmulCount + S.dagAddCount := by rfl

/-- Empty state has zero `dagMulCount`. -/
@[simp] theorem dagMulCount_empty {R ι : Type*} : (empty R ι).dagMulCount = 0 := by rfl

/-- Empty state has zero `dagSmulCount`. -/
@[simp] theorem dagSmulCount_empty {R ι : Type*} : (empty R ι).dagSmulCount = 0 := by rfl

/-- Empty state has zero `dagAddCount`. -/
@[simp] theorem dagAddCount_empty {R ι : Type*} : (empty R ι).dagAddCount = 0 := by rfl

/-- Empty state has zero `dagOpCount`. -/
@[simp] theorem dagOpCount_empty {R ι : Type*} : (empty R ι).dagOpCount = 0 := by rfl

/-- Empty state has zero `maxGateDepth`. -/
@[simp] theorem maxGateDepth_empty {R ι : Type*} : (empty R ι).maxGateDepth = 0 := by rfl

/-- Every wire depth in `S` is bounded above by `S.maxGateDepth`. -/
theorem wireDepth_le_maxGateDepth {R ι : Type*} (S : DagState R ι) (w : ℕ) :
    S.wireDepth w ≤ S.maxGateDepth := by
  cases S with
  | mk gates =>
    rw [wireDepth_def, maxGateDepth_def]
    induction gates with
    | nil => simp [depthGates, maxGateDepthGates]
    | cons g gs ih =>
      simp only [depthGates, maxGateDepthGates]
      split_ifs
      · exact le_max_left _ _
      · exact ih.trans (le_max_right _ _)

/-- Push a new gate `g` onto `S`, returning the updated state and the index of the new wire. -/
def pushGate {R ι : Type*} (S : DagState R ι) (g : DagGate R ι) : DagState R ι × ℕ :=
  (⟨g :: S.gates⟩, S.gates.length)

/-- Definitional unfolding of `DagState.pushGate`. -/
theorem pushGate_def {R ι : Type*} (S : DagState R ι) (g : DagGate R ι) :
    S.pushGate g = (⟨g :: S.gates⟩, S.gates.length) := by rfl

/-- Pushing a gate extends `S`. -/
theorem extends_pushGate {R ι : Type*} (S : DagState R ι) (g : DagGate R ι) :
    S.Extends (S.pushGate g).1 := List.suffix_cons g S.gates

/-- The newly allocated wire index lies strictly below the new gate list length. -/
theorem pushGate_wire_lt {R ι : Type*} (S : DagState R ι) (g : DagGate R ι) :
    (S.pushGate g).2 < (S.pushGate g).1.gates.length := by
  simp [pushGate_def]

/-- Pushing a well-formed gate preserves `DagState.Wf`. -/
theorem wf_pushGate {R ι : Type*} {S : DagState R ι} {g : DagGate R ι}
    (hS : S.Wf) (hg : g.wf S.gates.length) : (S.pushGate g).1.Wf :=
  ⟨hg, hS⟩

/-- Value of the newly pushed wire. -/
@[simp] theorem evalWire_pushGate_self {R ι : Type*} [Ring R] (S : DagState R ι)
    (g : DagGate R ι) (x : ι → R) :
    (S.pushGate g).1.evalWire x (S.pushGate g).2 = g.eval x (S.evalWire x) := by
  rw [evalWire_def, pushGate_def]
  dsimp only
  simp only [evalGates, ↓reduceIte]
  have heq : evalGates x S.gates = S.evalWire x := funext fun w ↦ (evalWire_def S x w).symm
  rw [heq]

/-- Pushing a gate leaves existing wires `< S.gates.length` unchanged. -/
theorem evalWire_pushGate_lt {R ι : Type*} [Ring R] (S : DagState R ι) (g : DagGate R ι)
    (x : ι → R) {w : ℕ} (hw : w < S.gates.length) :
    (S.pushGate g).1.evalWire x w = S.evalWire x w := by
  simp [pushGate_def, evalWire_def, evalGates, Nat.ne_of_lt hw]

/-- Depth of the newly pushed wire. -/
@[simp] theorem wireDepth_pushGate_self {R ι : Type*} (S : DagState R ι) (g : DagGate R ι) :
    (S.pushGate g).1.wireDepth (S.pushGate g).2 = g.depth S.wireDepth := by
  rw [wireDepth_def, pushGate_def]
  dsimp only
  simp only [depthGates, ↓reduceIte]
  have heq : depthGates S.gates = S.wireDepth := funext fun w ↦ (wireDepth_def S w).symm
  rw [heq]

/-- Pushing a gate leaves depths of existing wires `< S.gates.length` unchanged. -/
theorem wireDepth_pushGate_lt {R ι : Type*} (S : DagState R ι) (g : DagGate R ι) {w : ℕ}
    (hw : w < S.gates.length) : (S.pushGate g).1.wireDepth w = S.wireDepth w := by
  simp [pushGate_def, wireDepth_def, depthGates, Nat.ne_of_lt hw]

/-- Maximum gate depth after `pushGate`. -/
@[simp] theorem maxGateDepth_pushGate {R ι : Type*} (S : DagState R ι) (g : DagGate R ι) :
    (S.pushGate g).1.maxGateDepth = max (g.depth S.wireDepth) S.maxGateDepth := by
  rfl

/-- `dagMulCount` after `pushGate`. -/
@[simp] theorem dagMulCount_pushGate {R ι : Type*} (S : DagState R ι) (g : DagGate R ι) :
    (S.pushGate g).1.dagMulCount = S.dagMulCount + if g.isMul then 1 else 0 := by
  simp only [pushGate_def, dagMulCount, List.countP_cons]

/-- `dagSmulCount` after `pushGate`. -/
@[simp] theorem dagSmulCount_pushGate {R ι : Type*} (S : DagState R ι) (g : DagGate R ι) :
    (S.pushGate g).1.dagSmulCount = S.dagSmulCount + if g.isSmul then 1 else 0 := by
  simp only [pushGate_def, dagSmulCount, List.countP_cons]

/-- `dagAddCount` after `pushGate`. -/
@[simp] theorem dagAddCount_pushGate {R ι : Type*} (S : DagState R ι) (g : DagGate R ι) :
    (S.pushGate g).1.dagAddCount = S.dagAddCount + if g.isAdd then 1 else 0 := by
  simp only [pushGate_def, dagAddCount, List.countP_cons]

private lemma evalGates_of_suffix {R ι : Type*} [Ring R] (x : ι → R)
    {gs gs' : List (DagGate R ι)} (h : gs <:+ gs') {w : ℕ} (hw : w < gs.length) :
    evalGates x gs' w = evalGates x gs w := by
  obtain ⟨extra, hEq⟩ := h
  subst hEq
  induction extra with
  | nil => rfl
  | cons g rest ih =>
    rw [List.cons_append, evalGates]
    dsimp only
    have hlt : w < (rest ++ gs).length := by rw [List.length_append]; omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_lt hlt)]
    exact ih

/-- Any state extension preserves values on all wires allocated in the original state. -/
theorem evalWire_of_extends {R ι : Type*} [Ring R] {S S' : DagState R ι} (h : S.Extends S')
    (x : ι → R) {w : ℕ} (hw : w < S.gates.length) : S'.evalWire x w = S.evalWire x w :=
  evalGates_of_suffix x h hw

private lemma depthGates_of_suffix {R ι : Type*} {gs gs' : List (DagGate R ι)}
    (h : gs <:+ gs') {w : ℕ} (hw : w < gs.length) :
    depthGates gs' w = depthGates gs w := by
  obtain ⟨extra, hEq⟩ := h
  subst hEq
  induction extra with
  | nil => rfl
  | cons g rest ih =>
    rw [List.cons_append, depthGates]
    dsimp only
    have hlt : w < (rest ++ gs).length := by rw [List.length_append]; omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_lt hlt)]
    exact ih

/-- Any state extension preserves depths on all wires allocated in the original state. -/
theorem wireDepth_of_extends {R ι : Type*} {S S' : DagState R ι} (h : S.Extends S') {w : ℕ}
    (hw : w < S.gates.length) : S'.wireDepth w = S.wireDepth w :=
  depthGates_of_suffix h hw

/-- Extension is monotone in `maxGateDepth`. -/
theorem maxGateDepth_mono {R ι : Type*} {S S' : DagState R ι} (h : S.Extends S') :
    S.maxGateDepth ≤ S'.maxGateDepth := by
  obtain ⟨extra, hEq⟩ := h
  rw [maxGateDepth_def, maxGateDepth_def, ← hEq]
  clear hEq
  induction extra with
  | nil => exact le_rfl
  | cons g rest ih =>
    rw [List.cons_append, maxGateDepthGates]
    exact Nat.le_trans ih (le_max_right _ _)

/-- Extension is monotone in `dagMulCount`. -/
theorem dagMulCount_mono {R ι : Type*} {S S' : DagState R ι} (h : S.Extends S') :
    S.dagMulCount ≤ S'.dagMulCount := by
  obtain ⟨extra, hEq⟩ := h
  rw [dagMulCount, dagMulCount, ← hEq, List.countP_append]
  exact Nat.le_add_left _ _

/-- Extension is monotone in `dagSmulCount`. -/
theorem dagSmulCount_mono {R ι : Type*} {S S' : DagState R ι} (h : S.Extends S') :
    S.dagSmulCount ≤ S'.dagSmulCount := by
  obtain ⟨extra, hEq⟩ := h
  rw [dagSmulCount, dagSmulCount, ← hEq, List.countP_append]
  exact Nat.le_add_left _ _

/-- Extension is monotone in `dagAddCount`. -/
theorem dagAddCount_mono {R ι : Type*} {S S' : DagState R ι} (h : S.Extends S') :
    S.dagAddCount ≤ S'.dagAddCount := by
  obtain ⟨extra, hEq⟩ := h
  rw [dagAddCount, dagAddCount, ← hEq, List.countP_append]
  exact Nat.le_add_left _ _

/-- Extension is monotone in `dagOpCount`. -/
theorem dagOpCount_mono {R ι : Type*} {S S' : DagState R ι} (h : S.Extends S') :
    S.dagOpCount ≤ S'.dagOpCount := by
  rw [dagOpCount_def, dagOpCount_def]
  exact Nat.add_le_add (Nat.add_le_add (dagMulCount_mono h) (dagSmulCount_mono h))
    (dagAddCount_mono h)

/-- Allocate a constant gate `c`. -/
def allocConst {R ι : Type*} (S : DagState R ι) (c : R) : DagState R ι × ℕ :=
  S.pushGate (.const c)

/-- Unfolding of `allocConst`. -/
@[simp] theorem allocConst_eq {R ι : Type*} (S : DagState R ι) (c : R) :
    S.allocConst c = S.pushGate (.const c) := by rfl

/-- Allocate an input gate `i`. -/
def allocInput {R ι : Type*} (S : DagState R ι) (i : ι) : DagState R ι × ℕ :=
  S.pushGate (.input i)

/-- Unfolding of `allocInput`. -/
@[simp] theorem allocInput_eq {R ι : Type*} (S : DagState R ι) (i : ι) :
    S.allocInput i = S.pushGate (.input i) := by rfl

/-- Allocate an addition gate `w₁ + w₂`. -/
def allocAdd {R ι : Type*} (S : DagState R ι) (w₁ w₂ : ℕ) : DagState R ι × ℕ :=
  S.pushGate (.add w₁ w₂)

/-- Unfolding of `allocAdd`. -/
@[simp] theorem allocAdd_eq {R ι : Type*} (S : DagState R ι) (w₁ w₂ : ℕ) :
    S.allocAdd w₁ w₂ = S.pushGate (.add w₁ w₂) := by rfl

/-- Allocate a subtraction gate `w₁ - w₂`. -/
def allocSub {R ι : Type*} (S : DagState R ι) (w₁ w₂ : ℕ) : DagState R ι × ℕ :=
  S.pushGate (.sub w₁ w₂)

/-- Unfolding of `allocSub`. -/
@[simp] theorem allocSub_eq {R ι : Type*} (S : DagState R ι) (w₁ w₂ : ℕ) :
    S.allocSub w₁ w₂ = S.pushGate (.sub w₁ w₂) := by rfl

/-- Allocate a scalar multiplication gate `c * w`. -/
def allocSmul {R ι : Type*} (S : DagState R ι) (c : R) (w : ℕ) : DagState R ι × ℕ :=
  S.pushGate (.smul c w)

/-- Unfolding of `allocSmul`. -/
@[simp] theorem allocSmul_eq {R ι : Type*} (S : DagState R ι) (c : R) (w : ℕ) :
    S.allocSmul c w = S.pushGate (.smul c w) := by rfl

/-- Allocate a multiplication gate `w₁ * w₂`. -/
def allocMul {R ι : Type*} (S : DagState R ι) (w₁ w₂ : ℕ) : DagState R ι × ℕ :=
  S.pushGate (.mul w₁ w₂)

/-- Unfolding of `allocMul`. -/
@[simp] theorem allocMul_eq {R ι : Type*} (S : DagState R ι) (w₁ w₂ : ℕ) :
    S.allocMul w₁ w₂ = S.pushGate (.mul w₁ w₂) := by rfl

/-- `allocConst` extends `S`. -/
theorem extends_allocConst {R ι : Type*} (S : DagState R ι) (c : R) :
    S.Extends (S.allocConst c).1 := extends_pushGate S (.const c)
/-- `allocInput` extends `S`. -/
theorem extends_allocInput {R ι : Type*} (S : DagState R ι) (i : ι) :
    S.Extends (S.allocInput i).1 := extends_pushGate S (.input i)
/-- `allocAdd` extends `S`. -/
theorem extends_allocAdd {R ι : Type*} (S : DagState R ι) (w₁ w₂ : ℕ) :
    S.Extends (S.allocAdd w₁ w₂).1 := extends_pushGate S (.add w₁ w₂)
/-- `allocSub` extends `S`. -/
theorem extends_allocSub {R ι : Type*} (S : DagState R ι) (w₁ w₂ : ℕ) :
    S.Extends (S.allocSub w₁ w₂).1 := extends_pushGate S (.sub w₁ w₂)
/-- `allocSmul` extends `S`. -/
theorem extends_allocSmul {R ι : Type*} (S : DagState R ι) (c : R) (w : ℕ) :
    S.Extends (S.allocSmul c w).1 := extends_pushGate S (.smul c w)
/-- `allocMul` extends `S`. -/
theorem extends_allocMul {R ι : Type*} (S : DagState R ι) (w₁ w₂ : ℕ) :
    S.Extends (S.allocMul w₁ w₂).1 := extends_pushGate S (.mul w₁ w₂)

/-- Wire bound for `allocConst`. -/
theorem allocConst_wire_lt {R ι : Type*} (S : DagState R ι) (c : R) :
    (S.allocConst c).2 < (S.allocConst c).1.gates.length := pushGate_wire_lt S (.const c)
/-- Wire bound for `allocInput`. -/
theorem allocInput_wire_lt {R ι : Type*} (S : DagState R ι) (i : ι) :
    (S.allocInput i).2 < (S.allocInput i).1.gates.length := pushGate_wire_lt S (.input i)
/-- Wire bound for `allocAdd`. -/
theorem allocAdd_wire_lt {R ι : Type*} (S : DagState R ι) (w₁ w₂ : ℕ) :
    (S.allocAdd w₁ w₂).2 < (S.allocAdd w₁ w₂).1.gates.length := pushGate_wire_lt S (.add w₁ w₂)
/-- Wire bound for `allocSub`. -/
theorem allocSub_wire_lt {R ι : Type*} (S : DagState R ι) (w₁ w₂ : ℕ) :
    (S.allocSub w₁ w₂).2 < (S.allocSub w₁ w₂).1.gates.length := pushGate_wire_lt S (.sub w₁ w₂)
/-- Wire bound for `allocSmul`. -/
theorem allocSmul_wire_lt {R ι : Type*} (S : DagState R ι) (c : R) (w : ℕ) :
    (S.allocSmul c w).2 < (S.allocSmul c w).1.gates.length := pushGate_wire_lt S (.smul c w)
/-- Wire bound for `allocMul`. -/
theorem allocMul_wire_lt {R ι : Type*} (S : DagState R ι) (w₁ w₂ : ℕ) :
    (S.allocMul w₁ w₂).2 < (S.allocMul w₁ w₂).1.gates.length := pushGate_wire_lt S (.mul w₁ w₂)

/-- Well-formedness preservation for `allocConst`. -/
theorem wf_allocConst {R ι : Type*} {S : DagState R ι} (hS : S.Wf) (c : R) :
    (S.allocConst c).1.Wf := wf_pushGate hS trivial
/-- Well-formedness preservation for `allocInput`. -/
theorem wf_allocInput {R ι : Type*} {S : DagState R ι} (hS : S.Wf) (i : ι) :
    (S.allocInput i).1.Wf := wf_pushGate hS trivial
/-- Well-formedness preservation for `allocAdd`. -/
theorem wf_allocAdd {R ι : Type*} {S : DagState R ι} (hS : S.Wf) {w₁ w₂ : ℕ}
    (h₁ : w₁ < S.gates.length) (h₂ : w₂ < S.gates.length) :
    (S.allocAdd w₁ w₂).1.Wf := wf_pushGate hS ⟨h₁, h₂⟩
/-- Well-formedness preservation for `allocSub`. -/
theorem wf_allocSub {R ι : Type*} {S : DagState R ι} (hS : S.Wf) {w₁ w₂ : ℕ}
    (h₁ : w₁ < S.gates.length) (h₂ : w₂ < S.gates.length) :
    (S.allocSub w₁ w₂).1.Wf := wf_pushGate hS ⟨h₁, h₂⟩
/-- Well-formedness preservation for `allocSmul`. -/
theorem wf_allocSmul {R ι : Type*} {S : DagState R ι} (hS : S.Wf) (c : R) {w : ℕ}
    (hw : w < S.gates.length) :
    (S.allocSmul c w).1.Wf := wf_pushGate hS hw
/-- Well-formedness preservation for `allocMul`. -/
theorem wf_allocMul {R ι : Type*} {S : DagState R ι} (hS : S.Wf) {w₁ w₂ : ℕ}
    (h₁ : w₁ < S.gates.length) (h₂ : w₂ < S.gates.length) :
    (S.allocMul w₁ w₂).1.Wf := wf_pushGate hS ⟨h₁, h₂⟩

/-- Sum a family of `m` existing wires `ws : Fin m → ℕ`, allocating `m - 1` addition gates for
`m ≥ 1` (or one constant `0` gate when `m = 0`). -/
def sumFinDAG {R ι : Type*} [Zero R] (S : DagState R ι) :
    (m : ℕ) → (Fin m → ℕ) → DagState R ι × ℕ
  | 0, _ => S.allocConst 0
  | 1, ws => (S, ws 0)
  | k + 2, ws =>
    let res := sumFinDAG S (k + 1) fun i ↦ ws i.castSucc
    res.1.allocAdd res.2 (ws (Fin.last (k + 1)))

/-- Definitional unfolding of `sumFinDAG`. -/
theorem sumFinDAG_def {R ι : Type*} [Zero R] (S : DagState R ι) (m : ℕ) (ws : Fin m → ℕ) :
    sumFinDAG S m ws = match m, ws with
      | 0, _ => S.allocConst 0
      | 1, ws => (S, ws 0)
      | k + 2, ws =>
        let res := sumFinDAG S (k + 1) fun i ↦ ws i.castSucc
        res.1.allocAdd res.2 (ws (Fin.last (k + 1))) := by
  rcases m with _ | _ | k <;> rfl

/-- `sumFinDAG` extends `S`. -/
theorem extends_sumFinDAG {R ι : Type*} [Zero R] (S : DagState R ι) (m : ℕ) (ws : Fin m → ℕ) :
    S.Extends (sumFinDAG S m ws).1 := by
  induction m with
  | zero => exact extends_pushGate S (.const 0)
  | succ k ih =>
    cases k with
    | zero => exact Extends.refl S
    | succ r => exact (ih _).trans (extends_pushGate _ _)

/-- Well-formedness and output-wire bound for `sumFinDAG`. -/
theorem wf_sumFinDAG {R ι : Type*} [Zero R] {S : DagState R ι} (hS : S.Wf) {m : ℕ}
    {ws : Fin m → ℕ} (hws : ∀ i : Fin m, ws i < S.gates.length) :
    (sumFinDAG S m ws).1.Wf ∧ (sumFinDAG S m ws).2 < (sumFinDAG S m ws).1.gates.length := by
  induction m with
  | zero =>
    rw [sumFinDAG_def]
    exact ⟨wf_pushGate hS trivial, pushGate_wire_lt S (.const 0)⟩
  | succ k ih =>
    cases k with
    | zero => rw [sumFinDAG_def]; exact ⟨hS, hws 0⟩
    | succ r =>
      rw [sumFinDAG_def]
      obtain ⟨hwf, hlt⟩ := ih fun i ↦ hws i.castSucc
      have hlast : ws (Fin.last (r + 1)) <
          (sumFinDAG S (r + 1) fun i ↦ ws i.castSucc).1.gates.length :=
        lt_of_lt_of_le (hws _) (extends_sumFinDAG S (r + 1) _).length_le
      exact ⟨wf_pushGate hwf ⟨hlt, hlast⟩, pushGate_wire_lt _ _⟩

/-- Plaintext evaluation of `sumFinDAG`. -/
theorem evalWire_sumFinDAG {R ι : Type*} [Ring R] (S : DagState R ι) (x : ι → R) {m : ℕ}
    {ws : Fin m → ℕ} (hws : ∀ i : Fin m, ws i < S.gates.length) :
    (sumFinDAG S m ws).1.evalWire x (sumFinDAG S m ws).2 = ∑ i : Fin m, S.evalWire x (ws i) := by
  induction m with
  | zero => simp [sumFinDAG_def]
  | succ k ih =>
    cases k with
    | zero => simp [sumFinDAG_def]
    | succ r =>
      rw [sumFinDAG_def]; dsimp only
      rw [allocAdd_eq, evalWire_pushGate_self, DagGate.eval_add]
      rw [ih fun i ↦ hws i.castSucc]
      have hlast : (sumFinDAG S (r + 1) fun i ↦ ws i.castSucc).1.evalWire x
          (ws (Fin.last (r + 1))) = S.evalWire x (ws (Fin.last (r + 1))) :=
        evalWire_of_extends (extends_sumFinDAG S (r + 1) _) x (hws _)
      rw [hlast]
      exact (Fin.sum_univ_castSucc fun i ↦ S.evalWire x (ws i)).symm

private lemma sup_univ_castSucc {n : ℕ} (f : Fin (n + 1) → ℕ) :
    Finset.sup Finset.univ f =
      max (Finset.sup Finset.univ fun i : Fin n ↦ f i.castSucc) (f (Fin.last n)) := by
  apply le_antisymm
  · rw [Finset.sup_le_iff]; intro i _
    by_cases h : i = Fin.last n
    · subst h; exact le_max_right _ _
    · let j : Fin n := ⟨i.val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt)
        fun he ↦ h (Fin.ext he)⟩
      have hj : j.castSucc = i := Fin.ext rfl
      rw [← hj]
      exact le_trans (Finset.le_sup (f := fun j : Fin n ↦ f j.castSucc) (Finset.mem_univ j))
        (le_max_left _ _)
  · refine max_le (Finset.sup_le_iff.mpr fun j _ ↦ Finset.le_sup (Finset.mem_univ j.castSucc))
      (Finset.le_sup (Finset.mem_univ (Fin.last n)))

/-- Wire depth of `sumFinDAG` equals `0` at `m = 0` and the supremum of input depths for
`m ≥ 1`. -/
theorem wireDepth_sumFinDAG {R ι : Type*} [Zero R] (S : DagState R ι) {m : ℕ} {ws : Fin m → ℕ}
    (hws : ∀ i : Fin m, ws i < S.gates.length) :
    (sumFinDAG S m ws).1.wireDepth (sumFinDAG S m ws).2 =
      Finset.sup (Finset.univ : Finset (Fin m)) fun i ↦ S.wireDepth (ws i) := by
  induction m with
  | zero => simp [sumFinDAG_def]
  | succ k ih =>
    cases k with
    | zero => simp [sumFinDAG_def]
    | succ r =>
      rw [sumFinDAG_def]; dsimp only
      rw [allocAdd_eq, wireDepth_pushGate_self, DagGate.depth_add]
      rw [ih fun i ↦ hws i.castSucc,
        wireDepth_of_extends (extends_sumFinDAG S (r + 1) _) (hws _)]
      exact (sup_univ_castSucc fun i ↦ S.wireDepth (ws i)).symm

/-- Maximum gate depth after `sumFinDAG`. -/
theorem maxGateDepth_sumFinDAG {R ι : Type*} [Zero R] (S : DagState R ι) {m : ℕ}
    {ws : Fin m → ℕ} (hws : ∀ i : Fin m, ws i < S.gates.length) :
    (sumFinDAG S m ws).1.maxGateDepth =
      max S.maxGateDepth
        (Finset.sup (Finset.univ : Finset (Fin m)) fun i ↦ S.wireDepth (ws i)) := by
  induction m with
  | zero => simp [sumFinDAG_def]
  | succ k ih =>
    cases k with
    | zero =>
      change S.maxGateDepth =
        max S.maxGateDepth (Finset.sup Finset.univ fun i : Fin 1 ↦ S.wireDepth (ws i))
      have hsup : (Finset.sup (Finset.univ : Finset (Fin 1)) fun i ↦ S.wireDepth (ws i)) =
          S.wireDepth (ws 0) := by simp
      rw [hsup]
      exact (max_eq_left (S.wireDepth_le_maxGateDepth (ws 0))).symm
    | succ r =>
      rw [sumFinDAG_def]; dsimp only
      rw [allocAdd_eq, maxGateDepth_pushGate, DagGate.depth_add]
      rw [ih fun i ↦ hws i.castSucc, wireDepth_sumFinDAG S fun i ↦ hws i.castSucc,
        wireDepth_of_extends (extends_sumFinDAG S (r + 1) _) (hws _),
        sup_univ_castSucc fun i ↦ S.wireDepth (ws i)]
      omega

/-- Exact gate counts added by `sumFinDAG`: `0` mults, `0` smuls, `m - 1` adds. -/
theorem counts_sumFinDAG {R ι : Type*} [Zero R] (S : DagState R ι) (m : ℕ) (ws : Fin m → ℕ) :
    (sumFinDAG S m ws).1.dagMulCount = S.dagMulCount ∧
      (sumFinDAG S m ws).1.dagSmulCount = S.dagSmulCount ∧
      (sumFinDAG S m ws).1.dagAddCount = S.dagAddCount + (m - 1) := by
  induction m with
  | zero => simp [sumFinDAG_def, DagGate.isMul, DagGate.isSmul, DagGate.isAdd]
  | succ k ih =>
    cases k with
    | zero => simp [sumFinDAG_def]
    | succ r =>
      obtain ⟨h1, h2, h3⟩ := ih fun i ↦ ws i.castSucc
      rw [sumFinDAG_def]; dsimp only
      rw [allocAdd_eq, dagMulCount_pushGate, dagSmulCount_pushGate,
        dagAddCount_pushGate, h1, h2, h3]
      simp only [DagGate.isMul, DagGate.isSmul, DagGate.isAdd, Bool.false_eq_true, ↓reduceIte,
        Nat.add_zero]
      exact ⟨trivial, trivial, by omega⟩

/-- Iterated squaring `w ^ (2 ^ k)` in a shared `DagState` using `k` sequential `.mul` gates. -/
def squarePowDAG {R ι : Type*} (S : DagState R ι) (w : ℕ) : ℕ → DagState R ι × ℕ
  | 0 => (S, w)
  | k + 1 =>
    let res := squarePowDAG S w k
    res.1.allocMul res.2 res.2

/-- Definitional unfolding of `squarePowDAG`. -/
theorem squarePowDAG_def {R ι : Type*} (S : DagState R ι) (w k : ℕ) :
    squarePowDAG S w k = match k with
      | 0 => (S, w)
      | m + 1 =>
        let res := squarePowDAG S w m
        res.1.allocMul res.2 res.2 := by
  cases k <;> rfl

/-- `squarePowDAG` extends `S`. -/
theorem extends_squarePowDAG {R ι : Type*} (S : DagState R ι) (w k : ℕ) :
    S.Extends (squarePowDAG S w k).1 := by
  induction k with
  | zero => exact Extends.refl S
  | succ m ih => exact ih.trans (extends_pushGate _ _)

/-- Well-formedness and wire bound for `squarePowDAG`. -/
theorem wf_squarePowDAG {R ι : Type*} {S : DagState R ι} (hS : S.Wf) {w : ℕ}
    (hw : w < S.gates.length) (k : ℕ) :
    (squarePowDAG S w k).1.Wf ∧ (squarePowDAG S w k).2 < (squarePowDAG S w k).1.gates.length := by
  induction k with
  | zero => exact ⟨hS, hw⟩
  | succ m ih =>
    rw [squarePowDAG_def]
    exact ⟨wf_pushGate ih.1 ⟨ih.2, ih.2⟩, pushGate_wire_lt _ _⟩

/-- Plaintext evaluation of `squarePowDAG` yields `(S.evalWire x w) ^ (2 ^ k)`. -/
theorem evalWire_squarePowDAG {R ι : Type*} [Ring R] (S : DagState R ι) (w k : ℕ) (x : ι → R) :
    (squarePowDAG S w k).1.evalWire x (squarePowDAG S w k).2 = (S.evalWire x w) ^ (2 ^ k) := by
  induction k with
  | zero => simp [squarePowDAG_def]
  | succ m ih =>
    rw [squarePowDAG_def]; dsimp only
    rw [allocMul_eq, evalWire_pushGate_self, DagGate.eval_mul]
    rw [ih, ← pow_add, pow_succ, mul_two]

/-- Wire depth of `squarePowDAG S w k` is `S.wireDepth w + k`. -/
theorem wireDepth_squarePowDAG {R ι : Type*} (S : DagState R ι) (w k : ℕ) :
    (squarePowDAG S w k).1.wireDepth (squarePowDAG S w k).2 = S.wireDepth w + k := by
  induction k with
  | zero => simp [squarePowDAG_def]
  | succ m ih =>
    rw [squarePowDAG_def]; dsimp only
    rw [allocMul_eq, wireDepth_pushGate_self, DagGate.depth_mul]
    rw [ih, max_self, Nat.add_assoc]

/-- Maximum gate depth after `squarePowDAG S w k`. -/
theorem maxGateDepth_squarePowDAG {R ι : Type*} (S : DagState R ι) (w k : ℕ) :
    (squarePowDAG S w k).1.maxGateDepth = max S.maxGateDepth (S.wireDepth w + k) := by
  induction k with
  | zero =>
    rw [squarePowDAG_def, Nat.add_zero]
    exact (max_eq_left (S.wireDepth_le_maxGateDepth w)).symm
  | succ m ih =>
    rw [squarePowDAG_def]; dsimp only
    rw [allocMul_eq, maxGateDepth_pushGate, DagGate.depth_mul]
    rw [wireDepth_squarePowDAG, ih, max_self]
    omega

/-- Exact gate counts added by `squarePowDAG`: `k` `.mul`s, `0` `.smul`s, `0` `.add`s. -/
theorem counts_squarePowDAG {R ι : Type*} (S : DagState R ι) (w k : ℕ) :
    (squarePowDAG S w k).1.dagMulCount = S.dagMulCount + k ∧
      (squarePowDAG S w k).1.dagSmulCount = S.dagSmulCount ∧
      (squarePowDAG S w k).1.dagAddCount = S.dagAddCount := by
  induction k with
  | zero => simp [squarePowDAG_def]
  | succ m ih =>
    rw [squarePowDAG_def]; dsimp only
    rw [allocMul_eq, dagMulCount_pushGate, dagSmulCount_pushGate,
      dagAddCount_pushGate, ih.1, ih.2.1, ih.2.2]
    simp [DagGate.isMul, DagGate.isSmul, DagGate.isAdd, Nat.add_assoc]

end DagState

end DagDefinitions

/-! ### Bundled Well-Formed Arithmetic DAGs and Homomorphic Evaluation -/

section BundledDAG

/-- Single-output well-formed arithmetic DAG over scalar ring `R` and input index type `ι`. -/
structure ArithDAG (R : Type*) (ι : Type*) where
  /-- Underlying gate list state. -/
  state : DagState R ι
  /-- Designated output wire index. -/
  out : ℕ
  /-- Output wire lies within the allocated gate list. -/
  out_lt : out < state.gates.length
  /-- All gates reference strictly earlier wires. -/
  wf : state.Wf

namespace ArithDAG

/-- Plaintext evaluation of an `ArithDAG` at input `x`. -/
def eval {R ι : Type*} [Ring R] (D : ArithDAG R ι) (x : ι → R) : R :=
  D.state.evalWire x D.out

/-- Multiplicative depth of an `ArithDAG` output wire. -/
def depth {R ι : Type*} (D : ArithDAG R ι) : ℕ :=
  D.state.wireDepth D.out

/-- Maximum multiplicative depth across all internal gates of an `ArithDAG`. -/
def maxGateDepth {R ι : Type*} (D : ArithDAG R ι) : ℕ :=
  D.state.maxGateDepth

/-- Ciphertext multiplication gate count of an `ArithDAG`. -/
def dagMulCount {R ι : Type*} (D : ArithDAG R ι) : ℕ :=
  D.state.dagMulCount

/-- Plaintext scalar multiplication gate count of an `ArithDAG`. -/
def dagSmulCount {R ι : Type*} (D : ArithDAG R ι) : ℕ :=
  D.state.dagSmulCount

/-- Additive gate count of an `ArithDAG`. -/
def dagAddCount {R ι : Type*} (D : ArithDAG R ι) : ℕ :=
  D.state.dagAddCount

/-- Total arithmetic operation count of an `ArithDAG`. -/
def dagOpCount {R ι : Type*} (D : ArithDAG R ι) : ℕ :=
  D.state.dagOpCount

/-- Definitional unfolding of `ArithDAG.eval`. -/
theorem eval_def {R ι : Type*} [Ring R] (D : ArithDAG R ι) (x : ι → R) :
    D.eval x = D.state.evalWire x D.out := by rfl

/-- Definitional unfolding of `ArithDAG.depth`. -/
theorem depth_def {R ι : Type*} (D : ArithDAG R ι) :
    D.depth = D.state.wireDepth D.out := by rfl

/-- Definitional unfolding of `ArithDAG.dagOpCount`. -/
theorem dagOpCount_def {R ι : Type*} (D : ArithDAG R ι) :
    D.dagOpCount = D.dagMulCount + D.dagSmulCount + D.dagAddCount := by rfl

/-- Output wire depth never exceeds internal maximum gate depth. -/
theorem depth_le_maxGateDepth {R ι : Type*} (D : ArithDAG R ι) :
    D.depth ≤ D.maxGateDepth :=
  D.state.wireDepth_le_maxGateDepth D.out

end ArithDAG

namespace HEScheme

/-- Homomorphic evaluation of all gates in a reverse-order gate list under `H : HEScheme M C`. -/
def evalDagGates {M C ι : Type*} [CommRing M] [CommRing C]
    (H : HEScheme M C) (c : ι → C) : List (DagGate M ι) → (ℕ → C)
  | [] => fun _ ↦ H.constEnc 0
  | g :: gs =>
    let env := evalDagGates H c gs
    let v := match g with
      | .const a => H.constEnc a
      | .input i => c i
      | .add w₁ w₂ => H.add (env w₁) (env w₂)
      | .sub w₁ w₂ => H.sub (env w₁) (env w₂)
      | .smul a w => H.smul a (env w)
      | .mul w₁ w₂ => H.mul (env w₁) (env w₂)
    fun w ↦ if w = gs.length then v else env w

/-- Homomorphic evaluation of wire `w` inside `S : DagState M ι`. -/
def evalDagWire {M C ι : Type*} [CommRing M] [CommRing C]
    (H : HEScheme M C) (S : DagState M ι) (c : ι → C) (w : ℕ) : C :=
  evalDagGates H c S.gates w

/-- Definitional unfolding of `HEScheme.evalDagWire`. -/
theorem evalDagWire_def {M C ι : Type*} [CommRing M] [CommRing C]
    (H : HEScheme M C) (S : DagState M ι) (c : ι → C) (w : ℕ) :
    H.evalDagWire S c w = evalDagGates H c S.gates w := by rfl

/-- Homomorphic evaluation of a bundled `ArithDAG M ι`. -/
def evalDAG {M C ι : Type*} [CommRing M] [CommRing C]
    (H : HEScheme M C) (D : ArithDAG M ι) (c : ι → C) : C :=
  H.evalDagWire D.state c D.out

/-- Definitional unfolding of `HEScheme.evalDAG`. -/
theorem evalDAG_def {M C ι : Type*} [CommRing M] [CommRing C]
    (H : HEScheme M C) (D : ArithDAG M ι) (c : ι → C) :
    H.evalDAG D c = H.evalDagWire D.state c D.out := by rfl

/-- Decryption commutes with `evalDagGates` whenever ciphertext inputs decrypt to plaintext
inputs. -/
private lemma dec_evalDagGates {M C ι : Type*} [CommRing M] [CommRing C]
    (H : HEScheme M C) (c : ι → C) (x : ι → M) (hc : ∀ i, H.dec (c i) = x i)
    (gs : List (DagGate M ι)) (w : ℕ) :
    H.dec (evalDagGates H c gs w) = evalGates x gs w := by
  induction gs generalizing w with
  | nil => simp [evalDagGates, evalGates]
  | cons g gs ih =>
    simp only [evalDagGates, evalGates]
    split_ifs with hw
    · cases g <;> simp [DagGate.eval, hc, ih, HEScheme.dec_smul, HEScheme.dec_mul]
    · exact ih w

/-- Decryption commutes with `evalDagWire` for every wire `w`. -/
theorem dec_evalDagWire {M C ι : Type*} [CommRing M] [CommRing C]
    (H : HEScheme M C) (S : DagState M ι) (c : ι → C) (x : ι → M)
    (hc : ∀ i, H.dec (c i) = x i) (w : ℕ) :
    H.dec (H.evalDagWire S c w) = S.evalWire x w :=
  dec_evalDagGates H c x hc S.gates w

/-- Decryption commutes with homomorphic evaluation of any `ArithDAG M ι`. -/
theorem dec_evalDAG {M C ι : Type*} [CommRing M] [CommRing C]
    (H : HEScheme M C) (D : ArithDAG M ι) (c : ι → C) (x : ι → M)
    (hc : ∀ i, H.dec (c i) = x i) :
    H.dec (H.evalDAG D c) = D.eval x :=
  dec_evalDagWire H D.state c x hc D.out

/-- Decrypting `H.evalDAG D` on encrypted plaintexts `fun i ↦ H.enc (x i)` yields `D.eval x`. -/
@[simp] theorem dec_evalDAG_enc {M C ι : Type*} [CommRing M] [CommRing C]
    (H : HEScheme M C) (D : ArithDAG M ι) (x : ι → M) :
    H.dec (H.evalDAG D fun i ↦ H.enc (x i)) = D.eval x :=
  H.dec_evalDAG D _ x fun i ↦ H.dec_enc (x i)

end HEScheme

end BundledDAG

/-! ### Section 2.2 Iterated-Squaring Example with Shared Squaring (`n * (n + 1) / 2` Mults) -/

section SumSquaresExample

/-- Build the `k`-th term `x_k ^ (2 ^ (k + 1))` for `k < n` by reading input `⟨k, _⟩` once and
iterating `k + 1` sequential squarings, collecting output wire indices in `Fin n → ℕ`. -/
private def sumSqBuildTerms {R : Type*} (n : ℕ) (S : DagState R (Fin n)) :
    (k : ℕ) → DagState R (Fin n) × (ℕ → ℕ)
  | 0 => (S, fun _ ↦ 0)
  | k + 1 =>
    let prev := sumSqBuildTerms n S k
    if hk : k < n then
      let resIn := prev.1.allocInput ⟨k, hk⟩
      let resSq := DagState.squarePowDAG resIn.1 resIn.2 (k + 1)
      (resSq.1, fun j ↦ if j = k then resSq.2 else prev.2 j)
    else prev

private lemma extends_sumSqBuildTerms {R : Type*} (n : ℕ) (S : DagState R (Fin n)) (k : ℕ) :
    S.Extends (sumSqBuildTerms n S k).1 := by
  induction k with
  | zero => exact DagState.Extends.refl S
  | succ r ih =>
    rw [sumSqBuildTerms]; split_ifs
    · exact ih.trans ((DagState.extends_pushGate _ _).trans (DagState.extends_squarePowDAG _ _ _))
    · exact ih

private lemma wf_sumSqBuildTerms {R : Type*} (n : ℕ) {S : DagState R (Fin n)} (hS : S.Wf)
    (k : ℕ) :
    (sumSqBuildTerms n S k).1.Wf ∧
      ∀ j < k, j < n → (sumSqBuildTerms n S k).2 j < (sumSqBuildTerms n S k).1.gates.length := by
  induction k with
  | zero => exact ⟨hS, fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  | succ r ih =>
    rw [sumSqBuildTerms]; dsimp only
    split_ifs with hr
    · let prev := sumSqBuildTerms n S r
      let resIn := prev.1.allocInput ⟨r, hr⟩
      let resSq := DagState.squarePowDAG resIn.1 resIn.2 (r + 1)
      have hExt1 : prev.1.Extends resIn.1 := DagState.extends_pushGate _ _
      have hExt2 : resIn.1.Extends resSq.1 := DagState.extends_squarePowDAG _ _ _
      have hInWf : resIn.1.Wf := DagState.wf_pushGate ih.1 trivial
      have hInLt : resIn.2 < resIn.1.gates.length := DagState.pushGate_wire_lt _ _
      obtain ⟨hSqWf, hSqLt⟩ := DagState.wf_squarePowDAG hInWf hInLt (r + 1)
      refine ⟨hSqWf, fun j hj hjn ↦ ?_⟩
      dsimp only
      split_ifs with hjr
      · exact hSqLt
      · exact lt_of_lt_of_le (ih.2 j (by omega) hjn) (hExt1.trans hExt2).length_le
    · exact ⟨ih.1, fun j hj hjn ↦ ih.2 j (by omega) hjn⟩

private lemma eval_wireDepth_sumSqBuildTerms {R : Type*} [Ring R] (n : ℕ)
    (S : DagState R (Fin n)) (hS : S.Wf) (x : Fin n → R) (k : ℕ) :
    ∀ j < k, ∀ hjn : j < n,
      (sumSqBuildTerms n S k).1.evalWire x ((sumSqBuildTerms n S k).2 j) =
          (x ⟨j, hjn⟩) ^ (2 ^ (j + 1)) ∧
        (sumSqBuildTerms n S k).1.wireDepth ((sumSqBuildTerms n S k).2 j) = j + 1 := by
  induction k with
  | zero => intro j hj; exact absurd hj (Nat.not_lt_zero _)
  | succ r ih =>
    intro j hj hjn
    rw [sumSqBuildTerms]; dsimp only
    split_ifs with hr
    · let prev := sumSqBuildTerms n S r
      let resIn := prev.1.allocInput ⟨r, hr⟩
      let resSq := DagState.squarePowDAG resIn.1 resIn.2 (r + 1)
      have hExt1 : prev.1.Extends resIn.1 := DagState.extends_pushGate _ _
      have hExt2 : resIn.1.Extends resSq.1 := DagState.extends_squarePowDAG _ _ _
      have hExt := hExt1.trans hExt2
      by_cases hjr : j = r
      · subst hjr
        simp only [↓reduceIte]
        have heval := DagState.evalWire_squarePowDAG resIn.1 resIn.2 (j + 1) x
        have hdep := DagState.wireDepth_squarePowDAG resIn.1 resIn.2 (j + 1)
        have hInEval : resIn.1.evalWire x resIn.2 = x ⟨j, hjn⟩ := by
          dsimp only [resIn]
          rw [DagState.allocInput_eq, DagState.evalWire_pushGate_self, DagGate.eval_input]
        have hInDep : resIn.1.wireDepth resIn.2 = 0 := by
          dsimp only [resIn]
          rw [DagState.allocInput_eq, DagState.wireDepth_pushGate_self, DagGate.depth_input]
        rw [hInEval] at heval; rw [hInDep, Nat.zero_add] at hdep
        exact ⟨heval, hdep⟩
      · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hjr]
        have hlt : prev.2 j < prev.1.gates.length :=
          (wf_sumSqBuildTerms n hS r).2 j (by omega) hjn
        have hPrev := ih j (by omega) hjn
        change resSq.1.evalWire x (prev.2 j) = _ ∧ resSq.1.wireDepth (prev.2 j) = _
        rw [DagState.evalWire_of_extends hExt x hlt, DagState.wireDepth_of_extends hExt hlt]
        exact hPrev
    · exact ih j (by omega) hjn

private lemma counts_sumSqBuildTerms {R : Type*} (n : ℕ) (S : DagState R (Fin n)) (k : ℕ)
    (hk : k ≤ n) :
    (sumSqBuildTerms n S k).1.dagMulCount = S.dagMulCount + k * (k + 1) / 2 ∧
      (sumSqBuildTerms n S k).1.dagSmulCount = S.dagSmulCount ∧
      (sumSqBuildTerms n S k).1.dagAddCount = S.dagAddCount := by
  induction k with
  | zero => simp [sumSqBuildTerms]
  | succ r ih =>
    have hr : r < n := hk
    obtain ⟨h1, h2, h3⟩ := ih (Nat.le_of_lt hr)
    rw [sumSqBuildTerms]; dsimp only
    rw [dite_eq_left hr]
    obtain ⟨hm, hs, ha⟩ := DagState.counts_squarePowDAG
      ((sumSqBuildTerms n S r).1.allocInput ⟨r, hr⟩).1
      ((sumSqBuildTerms n S r).1.allocInput ⟨r, hr⟩).2 (r + 1)
    rw [DagState.allocInput_eq] at hm hs ha
    rw [DagState.dagMulCount_pushGate] at hm
    rw [DagState.dagSmulCount_pushGate] at hs
    rw [DagState.dagAddCount_pushGate] at ha
    simp only [DagGate.isMul, DagGate.isSmul, DagGate.isAdd, Bool.false_eq_true, ↓reduceIte,
      Nat.add_zero] at hm hs ha
    dsimp only
    rw [DagState.allocInput_eq, hm, hs, ha, h1, h2, h3]
    refine ⟨?_, rfl, rfl⟩
    rw [Nat.add_assoc]; congr 1
    rw [← Nat.add_mul_div_left _ _ (by norm_num)]; congr 1; ring

/-- Section 2.2 shared-wire DAG for `f(x_0, ..., x_{n-1}) = ∑ i, x_i ^ (2 ^ (i + 1))`,
reusing each intermediate squaring so total multiplications equal `n * (n + 1) / 2`. -/
def exampleSumSqDAG {R : Type*} [Zero R] (n : ℕ) : ArithDAG R (Fin n) :=
  let built := sumSqBuildTerms n (DagState.empty R (Fin n)) n
  let res := DagState.sumFinDAG built.1 n fun i ↦ built.2 i.val
  ⟨res.1, res.2,
    (DagState.wf_sumFinDAG (wf_sumSqBuildTerms n DagState.wf_empty n).1
      fun i ↦ (wf_sumSqBuildTerms n DagState.wf_empty n).2 i.val i.isLt i.isLt).2,
    (DagState.wf_sumFinDAG (wf_sumSqBuildTerms n DagState.wf_empty n).1
      fun i ↦ (wf_sumSqBuildTerms n DagState.wf_empty n).2 i.val i.isLt i.isLt).1⟩

/-- `exampleSumSqDAG n` evaluates to `∑ i : Fin n, (x i) ^ (2 ^ (i.val + 1))`. -/
@[simp] theorem exampleSumSqDAG_eval {R : Type*} [Ring R] (n : ℕ) (x : Fin n → R) :
    (exampleSumSqDAG n).eval x = ∑ i : Fin n, (x i) ^ (2 ^ (i.val + 1)) := by
  change (let built := sumSqBuildTerms n (DagState.empty R (Fin n)) n
    let res := DagState.sumFinDAG built.1 n fun i ↦ built.2 i.val
    res.1.evalWire x res.2) = _
  dsimp only
  have hlt : ∀ i : Fin n, (sumSqBuildTerms n (DagState.empty R (Fin n)) n).2 i.val <
      (sumSqBuildTerms n (DagState.empty R (Fin n)) n).1.gates.length :=
    fun i ↦ (wf_sumSqBuildTerms n DagState.wf_empty n).2 i.val i.isLt i.isLt
  rw [DagState.evalWire_sumFinDAG _ x hlt]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (eval_wireDepth_sumSqBuildTerms n _ DagState.wf_empty x n i.val i.isLt i.isLt).1

/-- `exampleSumSqDAG n` has exact multiplicative depth `n`. -/
@[simp] theorem exampleSumSqDAG_depth {R : Type*} [Ring R] (n : ℕ) :
    (exampleSumSqDAG (R := R) n).depth = n := by
  change (let built := sumSqBuildTerms n (DagState.empty R (Fin n)) n
    let res := DagState.sumFinDAG built.1 n fun i ↦ built.2 i.val
    res.1.wireDepth res.2) = _
  dsimp only
  have hlt : ∀ i : Fin n, (sumSqBuildTerms n (DagState.empty R (Fin n)) n).2 i.val <
      (sumSqBuildTerms n (DagState.empty R (Fin n)) n).1.gates.length :=
    fun i ↦ (wf_sumSqBuildTerms n DagState.wf_empty n).2 i.val i.isLt i.isLt
  rw [DagState.wireDepth_sumFinDAG _ hlt]
  cases n with
  | zero => simp
  | succ m =>
    apply le_antisymm
    · rw [Finset.sup_le_iff]; intro i _
      have hdep := (eval_wireDepth_sumSqBuildTerms (m + 1)
        (DagState.empty R (Fin (m + 1))) DagState.wf_empty (fun _ ↦ 0) (m + 1) i.val i.isLt
        i.isLt).2
      rw [hdep]; exact i.isLt
    · have hdep := (eval_wireDepth_sumSqBuildTerms (m + 1)
        (DagState.empty R (Fin (m + 1))) DagState.wf_empty (fun _ ↦ 0) (m + 1) m
        (Nat.lt_succ_self m) (Nat.lt_succ_self m)).2
      simpa [hdep] using Finset.le_sup (Finset.mem_univ (Fin.last m))
        (f := fun i : Fin (m + 1) ↦
          (sumSqBuildTerms (m + 1) (DagState.empty R (Fin (m + 1))) (m + 1)).1.wireDepth
            ((sumSqBuildTerms (m + 1) (DagState.empty R (Fin (m + 1))) (m + 1)).2 i.val))

/-- `exampleSumSqDAG n` uses exactly `n * (n + 1) / 2` multiplications (`main.tex:389`). -/
@[simp] theorem exampleSumSqDAG_dagMulCount {R : Type*} [Zero R] (n : ℕ) :
    (exampleSumSqDAG (R := R) n).dagMulCount = n * (n + 1) / 2 := by
  change (let built := sumSqBuildTerms n (DagState.empty R (Fin n)) n
    (DagState.sumFinDAG built.1 n fun i ↦ built.2 i.val).1.dagMulCount) = _
  dsimp only
  rw [(DagState.counts_sumFinDAG _ n _).1, (counts_sumSqBuildTerms n _ n le_rfl).1,
    DagState.dagMulCount_empty, Nat.zero_add]

/-- `exampleSumSqDAG n` uses zero scalar multiplications. -/
@[simp] theorem exampleSumSqDAG_dagSmulCount {R : Type*} [Zero R] (n : ℕ) :
    (exampleSumSqDAG (R := R) n).dagSmulCount = 0 := by
  change (let built := sumSqBuildTerms n (DagState.empty R (Fin n)) n
    (DagState.sumFinDAG built.1 n fun i ↦ built.2 i.val).1.dagSmulCount) = _
  dsimp only
  rw [(DagState.counts_sumFinDAG _ n _).2.1, (counts_sumSqBuildTerms n _ n le_rfl).2.1,
    DagState.dagSmulCount_empty]

/-- `exampleSumSqDAG n` uses exactly `n - 1` addition gates (`main.tex:389`). -/
@[simp] theorem exampleSumSqDAG_dagAddCount {R : Type*} [Zero R] (n : ℕ) :
    (exampleSumSqDAG (R := R) n).dagAddCount = n - 1 := by
  change (let built := sumSqBuildTerms n (DagState.empty R (Fin n)) n
    (DagState.sumFinDAG built.1 n fun i ↦ built.2 i.val).1.dagAddCount) = _
  dsimp only
  rw [(DagState.counts_sumFinDAG _ n _).2.2, (counts_sumSqBuildTerms n _ n le_rfl).2.2,
    DagState.dagAddCount_empty, Nat.zero_add]

/-- Total arithmetic operation count of `exampleSumSqDAG n` is `n * (n + 1) / 2 + (n - 1)`
and satisfies the `O(n^2)` bound `≤ n ^ 2`. -/
theorem exampleSumSqDAG_dagOpCount {R : Type*} [Zero R] (n : ℕ) :
    (exampleSumSqDAG (R := R) n).dagOpCount = n * (n + 1) / 2 + (n - 1) ∧
      (exampleSumSqDAG (R := R) n).dagOpCount ≤ n ^ 2 := by
  have heq : (exampleSumSqDAG (R := R) n).dagOpCount = n * (n + 1) / 2 + (n - 1) := by
    rw [ArithDAG.dagOpCount_def, exampleSumSqDAG_dagMulCount, exampleSumSqDAG_dagSmulCount,
      exampleSumSqDAG_dagAddCount, Nat.add_zero]
  refine ⟨heq, ?_⟩
  rw [heq]
  cases n with
  | zero => simp
  | succ m =>
    have hmul : (m + 1) * (m + 2) / 2 + m ≤ (m + 1) ^ 2 := by
      have hdiv : 2 * ((m + 1) * (m + 2) / 2) ≤ (m + 1) * (m + 2) := Nat.mul_div_le _ 2
      have hm : m ≤ m * m := Nat.le_mul_self m
      have hlin : (m + 1) * (m + 2) + 2 * m ≤ 2 * (m + 1) ^ 2 := by nlinarith
      omega
    simpa [Nat.add_sub_cancel] using hmul

/-- Evaluating `exampleSumSqDAG n` homomorphically under `HEScheme.realProdScheme` decrypts to
the exact sum of iterated squares. -/
theorem HEScheme.realProdScheme_evalDAG_exampleSumSq (n : ℕ) (x : Fin n → ℝ) :
    HEScheme.realProdScheme.dec
        (HEScheme.realProdScheme.evalDAG (exampleSumSqDAG n)
          fun i ↦ HEScheme.realProdScheme.enc (x i)) =
      ∑ i : Fin n, (x i) ^ (2 ^ (i.val + 1)) := by
  rw [HEScheme.dec_evalDAG_enc, exampleSumSqDAG_eval]

end SumSquaresExample

end

end Papers.arxiv_2307_01923

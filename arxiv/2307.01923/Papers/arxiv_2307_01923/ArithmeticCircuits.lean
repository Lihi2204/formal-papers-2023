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

public import Papers.arxiv_2307_01923.SimplicialBoundary
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Ring

/-!
# Arithmetic Circuits, Homomorphic Encryption Schemes, and Gated Modulo-2 Addition

This module formalizes:
1. Polynomial arithmetic circuits (`ArithCircuit`) with input reindexing, plaintext evaluation,
   multiplicative depth, and operation counts, together with the iterated-squaring sum circuit
   example of depth `n`.
2. An algebraic homomorphic encryption interface (`HEScheme`) over commutative plaintext and
   ciphertext rings, homomorphic circuit evaluation correctness, and concrete non-vacuous
   instances including a nontrivial product-ring scheme where the ciphertext ring differs from the
   plaintext ring.
3. Exact polynomial reformulation of modulo-2 addition on `{0, 1}` over `ℝ`, the continuous gated
   column-update operator `gatedModTwoAdd`, `[0, 1]`-invariance, exact agreement at binary inputs
   and gates, and quantitative `‖·‖`-error bounds.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2307_01923

public section

/-! ### Arithmetic circuits, multiplicative depth, and complexity -/

section ArithmeticCircuits

/-- Arithmetic circuit over scalar ring `R` with input variables indexed by `ι`. -/
inductive ArithCircuit (R : Type*) (ι : Type*)
  /-- Constant plaintext gate returning `c`. -/
  | const (c : R)
  /-- Input wire reading coordinate `i`. -/
  | input (i : ι)
  /-- Addition gate computing the sum of two subcircuits. -/
  | add (f g : ArithCircuit R ι)
  /-- Subtraction gate computing the difference of two subcircuits. -/
  | sub (f g : ArithCircuit R ι)
  /-- Plaintext scalar multiplication gate multiplying a subcircuit by constant `c`. -/
  | smul (c : R) (f : ArithCircuit R ι)
  /-- Multiplication gate computing the product of two subcircuits. -/
  | mul (f g : ArithCircuit R ι)

namespace ArithCircuit

/-- Plaintext evaluation of an arithmetic circuit `f` on input assignment `x`. -/
def eval {R ι : Type*} [Ring R] (f : ArithCircuit R ι) (x : ι → R) : R :=
  match f with
  | .const c => c
  | .input i => x i
  | .add g h => g.eval x + h.eval x
  | .sub g h => g.eval x - h.eval x
  | .smul c g => c * g.eval x
  | .mul g h => g.eval x * h.eval x

/-- Definitional unfolding of `ArithCircuit.eval`. -/
theorem eval_def {R ι : Type*} [Ring R] (f : ArithCircuit R ι) (x : ι → R) :
    f.eval x = match f with
      | .const c => c
      | .input i => x i
      | .add g h => g.eval x + h.eval x
      | .sub g h => g.eval x - h.eval x
      | .smul c g => c * g.eval x
      | .mul g h => g.eval x * h.eval x := by
  cases f <;> rfl

/-- Evaluation of a constant gate. -/
@[simp] theorem eval_const {R ι : Type*} [Ring R] (c : R) (x : ι → R) :
    (const c).eval x = c := by rfl

/-- Evaluation of an input gate. -/
@[simp] theorem eval_input {R ι : Type*} [Ring R] (i : ι) (x : ι → R) :
    (input i : ArithCircuit R ι).eval x = x i := by rfl

/-- Evaluation of an addition gate. -/
@[simp] theorem eval_add {R ι : Type*} [Ring R] (f g : ArithCircuit R ι) (x : ι → R) :
    (add f g).eval x = f.eval x + g.eval x := by rfl

/-- Evaluation of a subtraction gate. -/
@[simp] theorem eval_sub {R ι : Type*} [Ring R] (f g : ArithCircuit R ι) (x : ι → R) :
    (sub f g).eval x = f.eval x - g.eval x := by rfl

/-- Evaluation of a plaintext scalar multiplication gate. -/
@[simp] theorem eval_smul {R ι : Type*} [Ring R] (c : R) (f : ArithCircuit R ι) (x : ι → R) :
    (smul c f).eval x = c * f.eval x := by rfl

/-- Evaluation of a multiplication gate. -/
@[simp] theorem eval_mul {R ι : Type*} [Ring R] (f g : ArithCircuit R ι) (x : ι → R) :
    (mul f g).eval x = f.eval x * g.eval x := by rfl

/-- Reindex input wires of an arithmetic circuit along `σ : ι → κ`. -/
def mapInputs {R ι κ : Type*} (σ : ι → κ) (f : ArithCircuit R ι) : ArithCircuit R κ :=
  match f with
  | .const c => .const c
  | .input i => .input (σ i)
  | .add g h => .add (g.mapInputs σ) (h.mapInputs σ)
  | .sub g h => .sub (g.mapInputs σ) (h.mapInputs σ)
  | .smul c g => .smul c (g.mapInputs σ)
  | .mul g h => .mul (g.mapInputs σ) (h.mapInputs σ)

/-- Definitional unfolding of `ArithCircuit.mapInputs`. -/
theorem mapInputs_def {R ι κ : Type*} (σ : ι → κ) (f : ArithCircuit R ι) :
    f.mapInputs σ = match f with
      | .const c => .const c
      | .input i => .input (σ i)
      | .add g h => .add (g.mapInputs σ) (h.mapInputs σ)
      | .sub g h => .sub (g.mapInputs σ) (h.mapInputs σ)
      | .smul c g => .smul c (g.mapInputs σ)
      | .mul g h => .mul (g.mapInputs σ) (h.mapInputs σ) := by
  cases f <;> rfl

/-- Reindexing of a constant gate. -/
@[simp] theorem mapInputs_const {R ι κ : Type*} (σ : ι → κ) (c : R) :
    (const c : ArithCircuit R ι).mapInputs σ = const c := by rfl

/-- Reindexing of an input gate. -/
@[simp] theorem mapInputs_input {R ι κ : Type*} (σ : ι → κ) (i : ι) :
    (input i : ArithCircuit R ι).mapInputs σ = input (σ i) := by rfl

/-- Reindexing of an addition gate. -/
@[simp] theorem mapInputs_add {R ι κ : Type*} (σ : ι → κ) (f g : ArithCircuit R ι) :
    (add f g).mapInputs σ = add (f.mapInputs σ) (g.mapInputs σ) := by rfl

/-- Reindexing of a subtraction gate. -/
@[simp] theorem mapInputs_sub {R ι κ : Type*} (σ : ι → κ) (f g : ArithCircuit R ι) :
    (sub f g).mapInputs σ = sub (f.mapInputs σ) (g.mapInputs σ) := by rfl

/-- Reindexing of a scalar multiplication gate. -/
@[simp] theorem mapInputs_smul {R ι κ : Type*} (σ : ι → κ) (c : R) (f : ArithCircuit R ι) :
    (smul c f).mapInputs σ = smul c (f.mapInputs σ) := by rfl

/-- Reindexing of a multiplication gate. -/
@[simp] theorem mapInputs_mul {R ι κ : Type*} (σ : ι → κ) (f g : ArithCircuit R ι) :
    (mul f g).mapInputs σ = mul (f.mapInputs σ) (g.mapInputs σ) := by rfl

/-- Evaluating a reindexed circuit agrees with evaluating on the composed input vector. -/
@[simp] theorem eval_mapInputs {R ι κ : Type*} [Ring R] (σ : ι → κ)
    (f : ArithCircuit R ι) (x : κ → R) :
    (f.mapInputs σ).eval x = f.eval (x ∘ σ) := by
  induction f with
  | const c => rfl
  | input i => rfl
  | add g h ihg ihh => simp [ihg, ihh]
  | sub g h ihg ihh => simp [ihg, ihh]
  | smul c g ihg => simp [ihg]
  | mul g h ihg ihh => simp [ihg, ihh]

/-- Multiplicative depth of an arithmetic circuit: maximum number of sequential multiplication
gates (`mul`), treating constants, inputs, additions, subtractions, and plaintext scalar
multiplications (`smul`) as depth-preserving. -/
def multDepth {R ι : Type*} (f : ArithCircuit R ι) : ℕ :=
  match f with
  | .const _ => 0
  | .input _ => 0
  | .add g h => max g.multDepth h.multDepth
  | .sub g h => max g.multDepth h.multDepth
  | .smul _ g => g.multDepth
  | .mul g h => max g.multDepth h.multDepth + 1

/-- Definitional unfolding of `ArithCircuit.multDepth`. -/
theorem multDepth_def {R ι : Type*} (f : ArithCircuit R ι) :
    f.multDepth = match f with
      | .const _ => 0
      | .input _ => 0
      | .add g h => max g.multDepth h.multDepth
      | .sub g h => max g.multDepth h.multDepth
      | .smul _ g => g.multDepth
      | .mul g h => max g.multDepth h.multDepth + 1 := by
  cases f <;> rfl

/-- Multiplicative depth of a constant gate is `0`. -/
@[simp] theorem multDepth_const {R ι : Type*} (c : R) :
    (const c : ArithCircuit R ι).multDepth = 0 := by rfl

/-- Multiplicative depth of an input gate is `0`. -/
@[simp] theorem multDepth_input {R ι : Type*} (i : ι) :
    (input i : ArithCircuit R ι).multDepth = 0 := by rfl

/-- Multiplicative depth of an addition gate. -/
@[simp] theorem multDepth_add {R ι : Type*} (f g : ArithCircuit R ι) :
    (add f g).multDepth = max f.multDepth g.multDepth := by rfl

/-- Multiplicative depth of a subtraction gate. -/
@[simp] theorem multDepth_sub {R ι : Type*} (f g : ArithCircuit R ι) :
    (sub f g).multDepth = max f.multDepth g.multDepth := by rfl

/-- Multiplicative depth of a plaintext scalar multiplication gate. -/
@[simp] theorem multDepth_smul {R ι : Type*} (c : R) (f : ArithCircuit R ι) :
    (smul c f).multDepth = f.multDepth := by rfl

/-- Multiplicative depth of a multiplication gate. -/
@[simp] theorem multDepth_mul {R ι : Type*} (f g : ArithCircuit R ι) :
    (mul f g).multDepth = max f.multDepth g.multDepth + 1 := by rfl

/-- Reindexing inputs preserves multiplicative depth. -/
@[simp] theorem multDepth_mapInputs {R ι κ : Type*} (σ : ι → κ) (f : ArithCircuit R ι) :
    (f.mapInputs σ).multDepth = f.multDepth := by
  induction f <;> simp [*]

/-- Total number of multiplication gates (`mul` and scalar `smul`) in an arithmetic circuit. -/
def mulCount {R ι : Type*} (f : ArithCircuit R ι) : ℕ :=
  match f with
  | .const _ => 0
  | .input _ => 0
  | .add g h => g.mulCount + h.mulCount
  | .sub g h => g.mulCount + h.mulCount
  | .smul _ g => g.mulCount + 1
  | .mul g h => g.mulCount + h.mulCount + 1

/-- Definitional unfolding of `ArithCircuit.mulCount`. -/
theorem mulCount_def {R ι : Type*} (f : ArithCircuit R ι) :
    f.mulCount = match f with
      | .const _ => 0
      | .input _ => 0
      | .add g h => g.mulCount + h.mulCount
      | .sub g h => g.mulCount + h.mulCount
      | .smul _ g => g.mulCount + 1
      | .mul g h => g.mulCount + h.mulCount + 1 := by
  cases f <;> rfl

/-- Multiplication count of a constant gate. -/
@[simp] theorem mulCount_const {R ι : Type*} (c : R) :
    (const c : ArithCircuit R ι).mulCount = 0 := by rfl

/-- Multiplication count of an input gate. -/
@[simp] theorem mulCount_input {R ι : Type*} (i : ι) :
    (input i : ArithCircuit R ι).mulCount = 0 := by rfl

/-- Multiplication count of an addition gate. -/
@[simp] theorem mulCount_add {R ι : Type*} (f g : ArithCircuit R ι) :
    (add f g).mulCount = f.mulCount + g.mulCount := by rfl

/-- Multiplication count of a subtraction gate. -/
@[simp] theorem mulCount_sub {R ι : Type*} (f g : ArithCircuit R ι) :
    (sub f g).mulCount = f.mulCount + g.mulCount := by rfl

/-- Multiplication count of a scalar multiplication gate. -/
@[simp] theorem mulCount_smul {R ι : Type*} (c : R) (f : ArithCircuit R ι) :
    (smul c f).mulCount = f.mulCount + 1 := by rfl

/-- Multiplication count of a multiplication gate. -/
@[simp] theorem mulCount_mul {R ι : Type*} (f g : ArithCircuit R ι) :
    (mul f g).mulCount = f.mulCount + g.mulCount + 1 := by rfl

/-- Reindexing inputs preserves multiplication count. -/
@[simp] theorem mulCount_mapInputs {R ι κ : Type*} (σ : ι → κ) (f : ArithCircuit R ι) :
    (f.mapInputs σ).mulCount = f.mulCount := by
  induction f <;> simp [*]

/-- Total number of additive gates (`add` and `sub`) in an arithmetic circuit. -/
def addCount {R ι : Type*} (f : ArithCircuit R ι) : ℕ :=
  match f with
  | .const _ => 0
  | .input _ => 0
  | .add g h => g.addCount + h.addCount + 1
  | .sub g h => g.addCount + h.addCount + 1
  | .smul _ g => g.addCount
  | .mul g h => g.addCount + h.addCount

/-- Definitional unfolding of `ArithCircuit.addCount`. -/
theorem addCount_def {R ι : Type*} (f : ArithCircuit R ι) :
    f.addCount = match f with
      | .const _ => 0
      | .input _ => 0
      | .add g h => g.addCount + h.addCount + 1
      | .sub g h => g.addCount + h.addCount + 1
      | .smul _ g => g.addCount
      | .mul g h => g.addCount + h.addCount := by
  cases f <;> rfl

/-- Addition count of a constant gate. -/
@[simp] theorem addCount_const {R ι : Type*} (c : R) :
    (const c : ArithCircuit R ι).addCount = 0 := by rfl

/-- Addition count of an input gate. -/
@[simp] theorem addCount_input {R ι : Type*} (i : ι) :
    (input i : ArithCircuit R ι).addCount = 0 := by rfl

/-- Addition count of an addition gate. -/
@[simp] theorem addCount_add {R ι : Type*} (f g : ArithCircuit R ι) :
    (add f g).addCount = f.addCount + g.addCount + 1 := by rfl

/-- Addition count of a subtraction gate. -/
@[simp] theorem addCount_sub {R ι : Type*} (f g : ArithCircuit R ι) :
    (sub f g).addCount = f.addCount + g.addCount + 1 := by rfl

/-- Addition count of a scalar multiplication gate. -/
@[simp] theorem addCount_smul {R ι : Type*} (c : R) (f : ArithCircuit R ι) :
    (smul c f).addCount = f.addCount := by rfl

/-- Addition count of a multiplication gate. -/
@[simp] theorem addCount_mul {R ι : Type*} (f g : ArithCircuit R ι) :
    (mul f g).addCount = f.addCount + g.addCount := by rfl

/-- Reindexing inputs preserves addition count. -/
@[simp] theorem addCount_mapInputs {R ι κ : Type*} (σ : ι → κ) (f : ArithCircuit R ι) :
    (f.mapInputs σ).addCount = f.addCount := by
  induction f <;> simp [*]

/-- Total arithmetic operation count (computational complexity) of a circuit, given by the sum
of its multiplication and addition gates. -/
def opCount {R ι : Type*} (f : ArithCircuit R ι) : ℕ :=
  f.mulCount + f.addCount

/-- Definitional unfolding of `ArithCircuit.opCount`. -/
theorem opCount_def {R ι : Type*} :
    (opCount : ArithCircuit R ι → ℕ) = fun f ↦ f.mulCount + f.addCount := by rfl

/-- Evaluation of `ArithCircuit.opCount`. -/
@[simp] theorem opCount_apply {R ι : Type*} (f : ArithCircuit R ι) :
    f.opCount = f.mulCount + f.addCount := by rfl

/-- Reindexing inputs preserves total operation count. -/
theorem opCount_mapInputs {R ι κ : Type*} (σ : ι → κ) (f : ArithCircuit R ι) :
    (f.mapInputs σ).opCount = f.opCount := by
  simp

/-- Iterated-squaring circuit computing `f ^ (2 ^ k)` with `k` additional multiplicative depth. -/
def squarePow {R ι : Type*} (f : ArithCircuit R ι) : ℕ → ArithCircuit R ι
  | 0 => f
  | k + 1 => let p := squarePow f k; .mul p p

/-- Definitional unfolding of `ArithCircuit.squarePow`. -/
theorem squarePow_def {R ι : Type*} (f : ArithCircuit R ι) (k : ℕ) :
    squarePow f k = match k with
      | 0 => f
      | m + 1 => let p := squarePow f m; .mul p p := by
  cases k <;> rfl

/-- Zero-th iterated squaring returns `f`. -/
theorem squarePow_zero {R ι : Type*} (f : ArithCircuit R ι) :
    squarePow f 0 = f := by rfl

/-- Successor step of `squarePow`. -/
theorem squarePow_succ {R ι : Type*} (f : ArithCircuit R ι) (k : ℕ) :
    squarePow f (k + 1) = mul (squarePow f k) (squarePow f k) := by rfl

/-- Evaluating `squarePow f k` yields `(f.eval x) ^ (2 ^ k)`. -/
@[simp] theorem eval_squarePow {R ι : Type*} [Ring R] (f : ArithCircuit R ι) (k : ℕ)
    (x : ι → R) : (squarePow f k).eval x = (f.eval x) ^ (2 ^ k) := by
  induction k with
  | zero => simp [squarePow_zero]
  | succ m ih =>
    rw [squarePow_succ, eval_mul, ih, ← pow_add, pow_succ, mul_two]

/-- Multiplicative depth of `squarePow f k` equals `f.multDepth + k`. -/
@[simp] theorem multDepth_squarePow {R ι : Type*} (f : ArithCircuit R ι) (k : ℕ) :
    (squarePow f k).multDepth = f.multDepth + k := by
  induction k with
  | zero => rw [squarePow_zero, Nat.add_zero]
  | succ m ih => rw [squarePow_succ, multDepth_mul, ih, max_self, Nat.add_assoc]

/-- Addition count of `squarePow f k` scales by `2 ^ k`. -/
@[simp] theorem addCount_squarePow {R ι : Type*} (f : ArithCircuit R ι) (k : ℕ) :
    (squarePow f k).addCount = 2 ^ k * f.addCount := by
  induction k with
  | zero => rw [squarePow_zero, pow_zero, one_mul]
  | succ m ih =>
    rw [squarePow_succ, addCount_mul, ih, pow_succ, mul_two, add_mul]

/-- Sum of an indexed family of `m` circuits, using `m - 1` addition gates for `m ≥ 1`. -/
def sumFin {R ι : Type*} [Zero R] : (m : ℕ) → (Fin m → ArithCircuit R ι) → ArithCircuit R ι
  | 0, _ => .const 0
  | 1, f => f 0
  | m + 2, f => .add (sumFin (m + 1) (fun i ↦ f i.castSucc)) (f (Fin.last (m + 1)))

/-- Definitional unfolding of `ArithCircuit.sumFin`. -/
theorem sumFin_def {R ι : Type*} [Zero R] (m : ℕ) (f : Fin m → ArithCircuit R ι) :
    sumFin m f = match m, f with
      | 0, _ => .const 0
      | 1, g => g 0
      | k + 2, g => .add (sumFin (k + 1) (fun i ↦ g i.castSucc)) (g (Fin.last (k + 1))) := by
  rcases m with _ | _ | k <;> rfl

/-- Evaluation of `sumFin m f` equals the finite sum of evaluations. -/
theorem eval_sumFin {R ι : Type*} [Ring R] (m : ℕ) (f : Fin m → ArithCircuit R ι)
    (x : ι → R) : (sumFin m f).eval x = ∑ i : Fin m, (f i).eval x := by
  induction m with
  | zero => simp [sumFin_def]
  | succ k ih =>
    cases k with
    | zero => simp [sumFin_def]
    | succ r =>
      rw [sumFin_def, eval_add, ih (fun i ↦ f i.castSucc)]
      exact (Fin.sum_univ_castSucc fun i ↦ (f i).eval x).symm

/-- Addition count of `sumFin m f`. -/
theorem addCount_sumFin {R ι : Type*} [Zero R] (m : ℕ) (f : Fin m → ArithCircuit R ι) :
    (sumFin m f).addCount = (m - 1) + ∑ i : Fin m, (f i).addCount := by
  induction m with
  | zero => simp [sumFin_def]
  | succ k ih =>
    cases k with
    | zero => simp [sumFin_def]
    | succ r =>
      rw [sumFin_def, addCount_add, ih (fun i ↦ f i.castSucc),
        Fin.sum_univ_castSucc fun i ↦ (f i).addCount]
      omega

/-- Sum-of-iterated-squares circuit `∑ i : Fin n, x_i ^ (2 ^ (i + 1))`. -/
def exampleSumSqCircuit {R : Type*} [Zero R] (n : ℕ) : ArithCircuit R (Fin n) :=
  sumFin n fun i ↦ squarePow (.input i) (i.val + 1)

/-- Definitional unfolding of `ArithCircuit.exampleSumSqCircuit`. -/
theorem exampleSumSqCircuit_def {R : Type*} [Zero R] (n : ℕ) :
    exampleSumSqCircuit (R := R) n = sumFin n fun i ↦ squarePow (.input i) (i.val + 1) := by
  rfl

/-- `exampleSumSqCircuit n` evaluates to `∑ i : Fin n, (x i) ^ (2 ^ (i.val + 1))`. -/
@[simp] theorem exampleSumSqCircuit_eval {R : Type*} [Ring R] (n : ℕ) (x : Fin n → R) :
    (exampleSumSqCircuit n).eval x = ∑ i : Fin n, (x i) ^ (2 ^ (i.val + 1)) := by
  rw [exampleSumSqCircuit_def, eval_sumFin]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eval_squarePow, eval_input]

private theorem multDepth_sumFin_prefix {R ι : Type*} [Zero R] (m : ℕ)
    (g : Fin m → ArithCircuit R ι) (k : ℕ) (hk : ∀ i : Fin m, (g i).multDepth ≤ k) :
    (sumFin m g).multDepth ≤ k := by
  induction m with
  | zero => simp [sumFin_def]
  | succ r ih =>
    cases r with
    | zero => rw [sumFin_def]; exact hk 0
    | succ s =>
      rw [sumFin_def, multDepth_add]
      exact max_le (ih (fun i ↦ g i.castSucc) fun i ↦ hk i.castSucc) (hk (Fin.last (s + 1)))

private theorem multDepth_sumFin_eq_last {R ι : Type*} [Zero R] (m : ℕ)
    (g : Fin (m + 1) → ArithCircuit R ι)
    (hmax : ∀ i : Fin (m + 1), (g i).multDepth ≤ (g (Fin.last m)).multDepth) :
    (sumFin (m + 1) g).multDepth = (g (Fin.last m)).multDepth := by
  cases m with
  | zero => rw [sumFin_def]; rfl
  | succ r =>
    rw [sumFin_def, multDepth_add]
    exact max_eq_right (multDepth_sumFin_prefix (r + 1) (fun i ↦ g i.castSucc)
      (g (Fin.last (r + 1))).multDepth fun i ↦ hmax i.castSucc)

/-- `exampleSumSqCircuit n` has multiplicative depth `n` (in particular for `1 ≤ n`). -/
@[simp] theorem exampleSumSqCircuit_multDepth {R : Type*} [Zero R] (n : ℕ) :
    (exampleSumSqCircuit (R := R) n).multDepth = n := by
  rw [exampleSumSqCircuit_def]
  cases n with
  | zero => simp [sumFin_def]
  | succ m =>
    rw [multDepth_sumFin_eq_last]
    · simp
    · intro i
      simp only [multDepth_squarePow, multDepth_input, zero_add, Fin.val_last]
      exact Nat.succ_le_succ (Nat.le_of_lt_succ i.isLt)

/-- `exampleSumSqCircuit n` uses exactly `n - 1` addition gates. -/
@[simp] theorem exampleSumSqCircuit_addCount {R : Type*} [Zero R] (n : ℕ) :
    (exampleSumSqCircuit (R := R) n).addCount = n - 1 := by
  rw [exampleSumSqCircuit_def, addCount_sumFin]
  simp

end ArithCircuit

end ArithmeticCircuits

/-! ### Homomorphic encryption scheme interface and non-vacuity -/

section HomomorphicEncryption

/-- Algebraic interface for a leveled/exact homomorphic encryption scheme with plaintext
commutative ring `M` and ciphertext commutative ring `C`. -/
structure HEScheme (M C : Type*) [CommRing M] [CommRing C] where
  /-- Encryption map from plaintext messages to ciphertexts. -/
  enc : M → C
  /-- Decryption map from ciphertexts to plaintext messages. -/
  dec : C → M
  /-- Homomorphic ciphertext addition. -/
  add : C → C → C
  /-- Homomorphic ciphertext subtraction. -/
  sub : C → C → C
  /-- Homomorphic scalar-ciphertext multiplication by a plaintext constant. -/
  smul : M → C → C
  /-- Homomorphic ciphertext multiplication. -/
  mul : C → C → C
  /-- Encoding of a plaintext constant into ciphertext space. -/
  constEnc : M → C
  /-- Decryption inverts encryption. -/
  dec_enc : ∀ m : M, dec (enc m) = m
  /-- Decryption inverts constant encoding. -/
  dec_constEnc : ∀ m : M, dec (constEnc m) = m
  /-- Decryption is additive over homomorphic addition. -/
  dec_add : ∀ c₁ c₂ : C, dec (add c₁ c₂) = dec c₁ + dec c₂
  /-- Decryption is subtractive over homomorphic subtraction. -/
  dec_sub : ∀ c₁ c₂ : C, dec (sub c₁ c₂) = dec c₁ - dec c₂
  /-- Decryption commutes with plaintext scalar multiplication. -/
  dec_smul : ∀ (a : M) (c : C), dec (smul a c) = a * dec c
  /-- Decryption is multiplicative over homomorphic multiplication. -/
  dec_mul : ∀ c₁ c₂ : C, dec (mul c₁ c₂) = dec c₁ * dec c₂

attribute [local simp] HEScheme.dec_enc HEScheme.dec_constEnc HEScheme.dec_add HEScheme.dec_sub
  HEScheme.dec_smul HEScheme.dec_mul

namespace HEScheme

/-- Homomorphic evaluation of an arithmetic circuit `f` over `M` on ciphertext inputs `c`. -/
def evalCircuit {M C ι : Type*} [CommRing M] [CommRing C]
    (H : HEScheme M C) (f : ArithCircuit M ι) (c : ι → C) : C :=
  match f with
  | .const a => H.constEnc a
  | .input i => c i
  | .add g h => H.add (H.evalCircuit g c) (H.evalCircuit h c)
  | .sub g h => H.sub (H.evalCircuit g c) (H.evalCircuit h c)
  | .smul a g => H.smul a (H.evalCircuit g c)
  | .mul g h => H.mul (H.evalCircuit g c) (H.evalCircuit h c)

/-- Definitional unfolding of `HEScheme.evalCircuit`. -/
theorem evalCircuit_def {M C ι : Type*} [CommRing M] [CommRing C]
    (H : HEScheme M C) (f : ArithCircuit M ι) (c : ι → C) :
    H.evalCircuit f c = match f with
      | .const a => H.constEnc a
      | .input i => c i
      | .add g h => H.add (H.evalCircuit g c) (H.evalCircuit h c)
      | .sub g h => H.sub (H.evalCircuit g c) (H.evalCircuit h c)
      | .smul a g => H.smul a (H.evalCircuit g c)
      | .mul g h => H.mul (H.evalCircuit g c) (H.evalCircuit h c) := by
  cases f <;> rfl

/-- Homomorphic evaluation on a constant gate. -/
@[simp] theorem evalCircuit_const {M C ι : Type*} [CommRing M] [CommRing C]
    (H : HEScheme M C) (a : M) (c : ι → C) :
    H.evalCircuit (.const a) c = H.constEnc a := by rfl

/-- Homomorphic evaluation on an input gate. -/
@[simp] theorem evalCircuit_input {M C ι : Type*} [CommRing M] [CommRing C]
    (H : HEScheme M C) (i : ι) (c : ι → C) :
    H.evalCircuit (.input i) c = c i := by rfl

/-- Homomorphic evaluation on an addition gate. -/
@[simp] theorem evalCircuit_add {M C ι : Type*} [CommRing M] [CommRing C]
    (H : HEScheme M C) (g h : ArithCircuit M ι) (c : ι → C) :
    H.evalCircuit (.add g h) c = H.add (H.evalCircuit g c) (H.evalCircuit h c) := by rfl

/-- Homomorphic evaluation on a subtraction gate. -/
@[simp] theorem evalCircuit_sub {M C ι : Type*} [CommRing M] [CommRing C]
    (H : HEScheme M C) (g h : ArithCircuit M ι) (c : ι → C) :
    H.evalCircuit (.sub g h) c = H.sub (H.evalCircuit g c) (H.evalCircuit h c) := by rfl

/-- Homomorphic evaluation on a scalar multiplication gate. -/
@[simp] theorem evalCircuit_smul {M C ι : Type*} [CommRing M] [CommRing C]
    (H : HEScheme M C) (a : M) (g : ArithCircuit M ι) (c : ι → C) :
    H.evalCircuit (.smul a g) c = H.smul a (H.evalCircuit g c) := by rfl

/-- Homomorphic evaluation on a multiplication gate. -/
@[simp] theorem evalCircuit_mul {M C ι : Type*} [CommRing M] [CommRing C]
    (H : HEScheme M C) (g h : ArithCircuit M ι) (c : ι → C) :
    H.evalCircuit (.mul g h) c = H.mul (H.evalCircuit g c) (H.evalCircuit h c) := by rfl

/-- Decryption commutes with homomorphic circuit evaluation whenever ciphertext inputs decrypt to
the plaintext inputs. -/
theorem dec_evalCircuit {M C ι : Type*} [CommRing M] [CommRing C]
    (H : HEScheme M C) (f : ArithCircuit M ι) (c : ι → C) (x : ι → M)
    (hc : ∀ i, H.dec (c i) = x i) :
    H.dec (H.evalCircuit f c) = f.eval x := by
  induction f with
  | const a => simp
  | input i => simp [hc i]
  | add g h ihg ihh => simp [ihg, ihh]
  | sub g h ihg ihh => simp [ihg, ihh]
  | smul a g ihg => simp [ihg]
  | mul g h ihg ihh => simp [ihg, ihh]

/-- Decryption of homomorphically evaluated encrypted plaintexts equals plaintext evaluation. -/
@[simp] theorem dec_evalCircuit_enc {M C ι : Type*} [CommRing M] [CommRing C]
    (H : HEScheme M C) (f : ArithCircuit M ι) (x : ι → M) :
    H.dec (H.evalCircuit f (fun i ↦ H.enc (x i))) = f.eval x :=
  H.dec_evalCircuit f (fun i ↦ H.enc (x i)) x fun i ↦ H.dec_enc (x i)

/-- Trivial plaintext homomorphic encryption scheme on any commutative ring `R`. -/
def plaintext (R : Type*) [CommRing R] : HEScheme R R where
  enc := id
  dec := id
  add := (· + ·)
  sub := (· - ·)
  smul := (· * ·)
  mul := (· * ·)
  constEnc := id
  dec_enc _ := rfl
  dec_constEnc _ := rfl
  dec_add _ _ := rfl
  dec_sub _ _ := rfl
  dec_smul _ _ := rfl
  dec_mul _ _ := rfl

/-- Definitional unfolding of `HEScheme.plaintext`. -/
theorem plaintext_def (R : Type*) [CommRing R] :
    plaintext R =
      { enc := id, dec := id, add := (· + ·), sub := (· - ·), smul := (· * ·),
        mul := (· * ·), constEnc := id, dec_enc := fun _ ↦ rfl,
        dec_constEnc := fun _ ↦ rfl, dec_add := fun _ _ ↦ rfl, dec_sub := fun _ _ ↦ rfl,
        dec_smul := fun _ _ ↦ rfl, dec_mul := fun _ _ ↦ rfl } := by rfl

/-- Encryption in `HEScheme.plaintext` is the identity. -/
@[simp] theorem plaintext_enc {R : Type*} [CommRing R] (m : R) :
    (plaintext R).enc m = m := by rfl

/-- Decryption in `HEScheme.plaintext` is the identity. -/
@[simp] theorem plaintext_dec {R : Type*} [CommRing R] (c : R) :
    (plaintext R).dec c = c := by rfl

/-- Constant encoding in `HEScheme.plaintext` is the identity. -/
@[simp] theorem plaintext_constEnc {R : Type*} [CommRing R] (m : R) :
    (plaintext R).constEnc m = m := by rfl

/-- Addition in `HEScheme.plaintext` is ring addition. -/
@[simp] theorem plaintext_add {R : Type*} [CommRing R] (c₁ c₂ : R) :
    (plaintext R).add c₁ c₂ = c₁ + c₂ := by rfl

/-- Subtraction in `HEScheme.plaintext` is ring subtraction. -/
@[simp] theorem plaintext_sub {R : Type*} [CommRing R] (c₁ c₂ : R) :
    (plaintext R).sub c₁ c₂ = c₁ - c₂ := by rfl

/-- Scalar multiplication in `HEScheme.plaintext` is ring multiplication. -/
@[simp] theorem plaintext_smul {R : Type*} [CommRing R] (a c : R) :
    (plaintext R).smul a c = a * c := by rfl

/-- Multiplication in `HEScheme.plaintext` is ring multiplication. -/
@[simp] theorem plaintext_mul {R : Type*} [CommRing R] (c₁ c₂ : R) :
    (plaintext R).mul c₁ c₂ = c₁ * c₂ := by rfl

/-- Construct an `HEScheme` from any surjective ring homomorphism `dec : C →+* M` together with a
right-inverse encryption section `enc : M → C`. -/
def ofRingHom {M C : Type*} [CommRing M] [CommRing C]
    (dec : C →+* M) (enc : M → C) (hde : ∀ m, dec (enc m) = m) : HEScheme M C where
  enc := enc
  dec := dec
  add := (· + ·)
  sub := (· - ·)
  smul a c := enc a * c
  mul := (· * ·)
  constEnc := enc
  dec_enc := hde
  dec_constEnc := hde
  dec_add c₁ c₂ := dec.map_add c₁ c₂
  dec_sub c₁ c₂ := dec.map_sub c₁ c₂
  dec_smul a c := by rw [dec.map_mul, hde a]
  dec_mul c₁ c₂ := dec.map_mul c₁ c₂

/-- Definitional unfolding of `HEScheme.ofRingHom`. -/
theorem ofRingHom_def {M C : Type*} [CommRing M] [CommRing C]
    (dec : C →+* M) (enc : M → C) (hde : ∀ m, dec (enc m) = m) :
    ofRingHom dec enc hde =
      { enc := enc, dec := dec, add := (· + ·), sub := (· - ·),
        smul := fun a c ↦ enc a * c, mul := (· * ·), constEnc := enc,
        dec_enc := hde, dec_constEnc := hde,
        dec_add := fun c₁ c₂ ↦ dec.map_add c₁ c₂,
        dec_sub := fun c₁ c₂ ↦ dec.map_sub c₁ c₂,
        dec_smul := fun a c ↦ by rw [dec.map_mul, hde a],
        dec_mul := fun c₁ c₂ ↦ dec.map_mul c₁ c₂ } := by rfl

/-- Encryption in `HEScheme.ofRingHom`. -/
@[simp] theorem ofRingHom_enc {M C : Type*} [CommRing M] [CommRing C]
    (dec : C →+* M) (enc : M → C) (hde : ∀ m, dec (enc m) = m) (m : M) :
    (ofRingHom dec enc hde).enc m = enc m := by rfl

/-- Decryption in `HEScheme.ofRingHom`. -/
@[simp] theorem ofRingHom_dec {M C : Type*} [CommRing M] [CommRing C]
    (dec : C →+* M) (enc : M → C) (hde : ∀ m, dec (enc m) = m) (c : C) :
    (ofRingHom dec enc hde).dec c = dec c := by rfl

/-- Constant encoding in `HEScheme.ofRingHom`. -/
@[simp] theorem ofRingHom_constEnc {M C : Type*} [CommRing M] [CommRing C]
    (dec : C →+* M) (enc : M → C) (hde : ∀ m, dec (enc m) = m) (m : M) :
    (ofRingHom dec enc hde).constEnc m = enc m := by rfl

/-- Addition in `HEScheme.ofRingHom`. -/
@[simp] theorem ofRingHom_add {M C : Type*} [CommRing M] [CommRing C]
    (dec : C →+* M) (enc : M → C) (hde : ∀ m, dec (enc m) = m) (c₁ c₂ : C) :
    (ofRingHom dec enc hde).add c₁ c₂ = c₁ + c₂ := by rfl

/-- Subtraction in `HEScheme.ofRingHom`. -/
@[simp] theorem ofRingHom_sub {M C : Type*} [CommRing M] [CommRing C]
    (dec : C →+* M) (enc : M → C) (hde : ∀ m, dec (enc m) = m) (c₁ c₂ : C) :
    (ofRingHom dec enc hde).sub c₁ c₂ = c₁ - c₂ := by rfl

/-- Scalar multiplication in `HEScheme.ofRingHom`. -/
@[simp] theorem ofRingHom_smul {M C : Type*} [CommRing M] [CommRing C]
    (dec : C →+* M) (enc : M → C) (hde : ∀ m, dec (enc m) = m) (a : M) (c : C) :
    (ofRingHom dec enc hde).smul a c = enc a * c := by rfl

/-- Multiplication in `HEScheme.ofRingHom`. -/
@[simp] theorem ofRingHom_mul {M C : Type*} [CommRing M] [CommRing C]
    (dec : C →+* M) (enc : M → C) (hde : ∀ m, dec (enc m) = m) (c₁ c₂ : C) :
    (ofRingHom dec enc hde).mul c₁ c₂ = c₁ * c₂ := by rfl

/-- Concrete homomorphic encryption scheme on `M = ℝ` and `C = ℝ × ℝ` with decryption
`RingHom.fst ℝ ℝ` and diagonal encryption `x ↦ (x, x)`, witnessing a nontrivial instance with
`C ≠ M`. -/
def realProdScheme : HEScheme ℝ (ℝ × ℝ) :=
  ofRingHom (RingHom.fst ℝ ℝ) (fun x ↦ (x, x)) fun _ ↦ rfl

/-- Definitional unfolding of `HEScheme.realProdScheme`. -/
theorem realProdScheme_def :
    realProdScheme = ofRingHom (RingHom.fst ℝ ℝ) (fun x ↦ (x, x)) fun _ ↦ rfl := by rfl

/-- Encryption in `realProdScheme`. -/
@[simp] theorem realProdScheme_enc (x : ℝ) : realProdScheme.enc x = (x, x) := by rfl

/-- Decryption in `realProdScheme`. -/
@[simp] theorem realProdScheme_dec (c : ℝ × ℝ) : realProdScheme.dec c = c.1 := by rfl

/-- `realProdScheme` has distinct ciphertexts decrypting to the same plaintext, so decryption is
strictly non-injective (`C ≠ M`). -/
theorem realProdScheme_non_injective :
    (0, (1 : ℝ)) ≠ (0, (0 : ℝ)) ∧
      realProdScheme.dec (0, (1 : ℝ)) = realProdScheme.dec (0, (0 : ℝ)) :=
  ⟨by simp, rfl⟩

/-- Evaluating `ArithCircuit.exampleSumSqCircuit` homomorphically under `realProdScheme` decrypts
to the exact sum of iterated squares. -/
theorem realProdScheme_eval_exampleSumSq (n : ℕ) (x : Fin n → ℝ) :
    realProdScheme.dec
        (realProdScheme.evalCircuit (ArithCircuit.exampleSumSqCircuit n)
          (fun i ↦ realProdScheme.enc (x i))) =
      ∑ i : Fin n, (x i) ^ (2 ^ (i.val + 1)) := by
  rw [dec_evalCircuit_enc, ArithCircuit.exampleSumSqCircuit_eval]

end HEScheme

end HomomorphicEncryption
attribute [local simp] HEScheme.dec_enc HEScheme.dec_constEnc HEScheme.dec_add HEScheme.dec_sub

/-! ### Modular addition over ℝ and gated column updates -/

section ModularAddition

private lemma zmodTwo_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hx := ZMod.val_lt x
  rcases (by omega : x.val = 0 ∨ x.val = 1) with h | h
  · left; exact (ZMod.natCast_zmod_val x).symm.trans (by rw [h]; rfl)
  · right; exact (ZMod.natCast_zmod_val x).symm.trans (by rw [h]; rfl)

private lemma zmodTwo_val_zero : ((0 : ZMod 2).val : ℝ) = 0 := by norm_num
private lemma zmodTwo_val_one : ((1 : ZMod 2).val : ℝ) = 1 := by
  have h : (1 : ZMod 2).val = 1 := by rfl
  rw [h]; norm_num

/-- Over `ZMod 2`, lifting `a + b` to `ℝ` equals `((a.val : ℝ) - (b.val : ℝ)) ^ 2`. -/
theorem zmodTwoAdd_real_eq_sq_sub {a b : ZMod 2} :
    (((a + b : ZMod 2).val : ℝ)) = (((a.val : ℝ) - (b.val : ℝ)) ^ 2) := by
  rcases zmodTwo_eq_zero_or_one a with rfl | rfl <;>
    rcases zmodTwo_eq_zero_or_one b with rfl | rfl
  · rw [add_zero, zmodTwo_val_zero]; norm_num
  · rw [zero_add, zmodTwo_val_zero, zmodTwo_val_one]; norm_num
  · rw [add_zero, zmodTwo_val_zero, zmodTwo_val_one]; norm_num
  · have h2 : ((1 + 1 : ZMod 2).val : ℝ) = 0 := by
      have h : (1 + 1 : ZMod 2) = 0 := by decide
      rw [h, zmodTwo_val_zero]
    rw [h2, zmodTwo_val_one]; norm_num

/-- Vector form of `zmodTwoAdd_real_eq_sq_sub` along `zmodTwoToRealVec`. -/
theorem zmodTwoToRealVec_add {n : ℕ} (u v : Fin n → ZMod 2) (i : Fin n) :
    zmodTwoToRealVec (u + v) i =
      (zmodTwoToRealVec u i - zmodTwoToRealVec v i) ^ 2 := by
  simp only [zmodTwoToRealVec_apply, Pi.add_apply]
  exact zmodTwoAdd_real_eq_sq_sub

/-- For binary scalars `a, b ∈ {0, 1}`, `(a - b) ^ 2` equals the XOR indicator
`if a = b then 0 else 1`. -/
theorem binary_sq_sub_eq_xor {a b : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    (a - b) ^ 2 = if a = b then 0 else 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

/-- Continuous gated modulo-2 vector update `ω * (x - y)^2 + (1 - ω) * x` applied
componentwise. -/
def gatedModTwoAdd {n : ℕ} (x y : Fin n → ℝ) (ω : ℝ) : Fin n → ℝ :=
  fun i ↦ ω * (x i - y i) ^ 2 + (1 - ω) * x i

/-- Definitional unfolding of `gatedModTwoAdd`. -/
theorem gatedModTwoAdd_def {n : ℕ} (x y : Fin n → ℝ) (ω : ℝ) :
    gatedModTwoAdd x y ω = fun i ↦ ω * (x i - y i) ^ 2 + (1 - ω) * x i := by rfl

/-- Coordinate evaluation of `gatedModTwoAdd`. -/
@[simp] theorem gatedModTwoAdd_apply {n : ℕ} (x y : Fin n → ℝ) (ω : ℝ) (i : Fin n) :
    gatedModTwoAdd x y ω i = ω * (x i - y i) ^ 2 + (1 - ω) * x i := by rfl

/-- At gate `ω = 0`, `gatedModTwoAdd x y 0 = x`. -/
@[simp] theorem gatedModTwoAdd_zero {n : ℕ} (x y : Fin n → ℝ) :
    gatedModTwoAdd x y 0 = x := by
  ext i; simp

/-- At gate `ω = 1`, `gatedModTwoAdd x y 1` computes `(x - y)^2` coordinatewise. -/
@[simp] theorem gatedModTwoAdd_one {n : ℕ} (x y : Fin n → ℝ) :
    gatedModTwoAdd x y 1 = fun i ↦ (x i - y i) ^ 2 := by
  ext i; simp

/-- `[0, 1]`-invariance of `gatedModTwoAdd`: if `x`, `y`, and `ω` lie in `[0, 1]`, then every
coordinate of `gatedModTwoAdd x y ω` lies in `[0, 1]`. -/
theorem gatedModTwoAdd_mem_Icc {n : ℕ} {x y : Fin n → ℝ} {ω : ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1)
    (hω : ω ∈ Set.Icc (0 : ℝ) 1) :
    ∀ i, gatedModTwoAdd x y ω i ∈ Set.Icc (0 : ℝ) 1 := by
  intro i
  obtain ⟨hx0, hx1⟩ := hx i
  obtain ⟨hy0, hy1⟩ := hy i
  obtain ⟨hω0, hω1⟩ := hω
  have hsq0 : 0 ≤ (x i - y i) ^ 2 := sq_nonneg _
  have hsq1 : (x i - y i) ^ 2 ≤ 1 := by nlinarith
  rw [gatedModTwoAdd_apply]
  exact ⟨by nlinarith, by nlinarith⟩

/-- On embedded `ZMod 2` vectors and exact gate `ω ∈ {0, 1}`, `gatedModTwoAdd` computes the
embedded conditional modulo-2 vector update. -/
theorem gatedModTwoAdd_exact {n : ℕ} (x y : Fin n → ZMod 2) {ω : ℝ} (hω : ω = 0 ∨ ω = 1) :
    gatedModTwoAdd (zmodTwoToRealVec x) (zmodTwoToRealVec y) ω =
      zmodTwoToRealVec (@ite _ (ω = 1) (Classical.propDecidable _) (x + y) x) := by
  rcases hω with rfl | rfl
  · norm_num
  · ext i
    rw [gatedModTwoAdd_one, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zmodTwoToRealVec_add]

/-- On binary real vectors `x, y` and exact gate `ω ∈ {0, 1}`, `gatedModTwoAdd` agrees
coordinatewise with conditional XOR and preserves `IsBinaryVec`. -/
theorem gatedModTwoAdd_binary_exact {n : ℕ} {x y : Fin n → ℝ} {ω : ℝ}
    (hx : IsBinaryVec x) (hy : IsBinaryVec y) (hω : ω = 0 ∨ ω = 1) :
    (∀ i, gatedModTwoAdd x y ω i =
        @ite _ (ω = 1) (Classical.propDecidable _)
          (@ite _ (x i = y i) (Classical.propDecidable _) 0 1) (x i)) ∧
      IsBinaryVec (gatedModTwoAdd x y ω) := by
  rcases hω with rfl | rfl
  · refine ⟨fun i ↦ by norm_num, ?_⟩
    rw [gatedModTwoAdd_zero]
    exact hx
  · refine ⟨fun i ↦ ?_, (isBinaryVec_iff _).mpr fun i ↦ ?_⟩
    · rw [gatedModTwoAdd_one, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      exact binary_sq_sub_eq_xor ((isBinaryVec_iff x).mp hx i) ((isBinaryVec_iff y).mp hy i)
    · rw [gatedModTwoAdd_one]
      dsimp only
      rw [binary_sq_sub_eq_xor ((isBinaryVec_iff x).mp hx i) ((isBinaryVec_iff y).mp hy i)]
      split_ifs
      · left; rfl
      · right; rfl

/-- `lowZMod`-gated modulo-2 update specialization of `gatedModTwoAdd_exact`. -/
theorem gatedModTwoAdd_lowZMod {n : ℕ} [NeZero n] (x y : Fin n → ZMod 2) :
    gatedModTwoAdd (zmodTwoToRealVec x) (zmodTwoToRealVec y)
        (if lowZMod x = lowZMod y then 1 else 0) =
      zmodTwoToRealVec (if lowZMod x = lowZMod y then x + y else x) := by
  classical
  by_cases h : lowZMod x = lowZMod y
  · simp [h, gatedModTwoAdd_exact x y (Or.inr rfl)]
  · simp [h, gatedModTwoAdd_exact x y (Or.inl rfl)]

private lemma gatedModTwoAdd_diff_eq (x y x₀ y₀ ω ω₀ : ℝ) :
    (ω * (x - y) ^ 2 + (1 - ω) * x) - (ω₀ * (x₀ - y₀) ^ 2 + (1 - ω₀) * x₀) =
      (ω - ω₀) * ((x - y) ^ 2 - x) + ω₀ * ((x - y) ^ 2 - (x₀ - y₀) ^ 2) +
        (1 - ω₀) * (x - x₀) := by
  ring

/-- `[0, 1]`-invariant quantitative error bound for `gatedModTwoAdd`: when `x₀, y₀` are binary,
`x, y ∈ [0, 1]^n`, `ω₀ ∈ {0, 1}`, `‖x - x₀‖ ≤ r`, `‖y - y₀‖ ≤ r`, and `|ω - ω₀| ≤ η`, the
sup-norm approximation error is at most `4 * r + η`. -/
theorem gatedModTwoAdd_error_bound {n : ℕ} {x y x₀ y₀ : Fin n → ℝ} {ω ω₀ r η : ℝ}
    (hx₀ : IsBinaryVec x₀) (hy₀ : IsBinaryVec y₀) (hω₀ : ω₀ = 0 ∨ ω₀ = 1)
    (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (hy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1)
    (hrx : ‖x - x₀‖ ≤ r) (hry : ‖y - y₀‖ ≤ r) (hη : |ω - ω₀| ≤ η) :
    ‖gatedModTwoAdd x y ω - gatedModTwoAdd x₀ y₀ ω₀‖ ≤ 4 * r + η := by
  have hr0 : 0 ≤ r := le_trans (norm_nonneg _) hrx
  have hη0 : 0 ≤ η := le_trans (abs_nonneg _) hη
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs, gatedModTwoAdd_apply, gatedModTwoAdd_apply,
    gatedModTwoAdd_diff_eq]
  have hxi_rx : |x i - x₀ i| ≤ r := by
    have h := norm_le_pi_norm (x - x₀) i
    rw [Pi.sub_apply, Real.norm_eq_abs] at h
    exact le_trans h hrx
  have hyi_ry : |y i - y₀ i| ≤ r := by
    have h := norm_le_pi_norm (y - y₀) i
    rw [Pi.sub_apply, Real.norm_eq_abs] at h
    exact le_trans h hry
  obtain ⟨hx0, hx1⟩ := hx i
  obtain ⟨hy0, hy1⟩ := hy i
  have hterm1 : |(ω - ω₀) * ((x i - y i) ^ 2 - x i)| ≤ η := by
    have hsq0 : 0 ≤ (x i - y i) ^ 2 := sq_nonneg _
    have hsq1 : (x i - y i) ^ 2 ≤ 1 := by nlinarith
    have hdiff_abs : |(x i - y i) ^ 2 - x i| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_mul]
    exact le_trans (mul_le_mul_of_nonneg_left hdiff_abs (abs_nonneg _)) (by linarith)
  have hterm23 : |ω₀ * ((x i - y i) ^ 2 - (x₀ i - y₀ i) ^ 2) + (1 - ω₀) * (x i - x₀ i)| ≤
      4 * r := by
    rcases hω₀ with rfl | rfl
    · simp only [zero_mul, zero_add, sub_zero, one_mul]
      linarith
    · simp only [one_mul, sub_self, zero_mul, add_zero]
      have hfac : (x i - y i) ^ 2 - (x₀ i - y₀ i) ^ 2 =
          ((x i - y i) + (x₀ i - y₀ i)) * ((x i - x₀ i) - (y i - y₀ i)) := by ring
      rw [hfac, abs_mul]
      have hx₀b : 0 ≤ x₀ i ∧ x₀ i ≤ 1 := by
        rcases (isBinaryVec_iff x₀).mp hx₀ i with h | h <;> rw [h] <;> norm_num
      have hy₀b : 0 ≤ y₀ i ∧ y₀ i ≤ 1 := by
        rcases (isBinaryVec_iff y₀).mp hy₀ i with h | h <;> rw [h] <;> norm_num
      have hsum : |(x i - y i) + (x₀ i - y₀ i)| ≤ 2 :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      have hstep : |(x i - x₀ i) - (y i - y₀ i)| ≤ 2 * r :=
        le_trans (abs_sub _ _) (by linarith)
      exact le_trans (mul_le_mul hsum hstep (abs_nonneg _) (by positivity)) (by linarith)
  have htri : |(ω - ω₀) * ((x i - y i) ^ 2 - x i) +
      ω₀ * ((x i - y i) ^ 2 - (x₀ i - y₀ i) ^ 2) + (1 - ω₀) * (x i - x₀ i)| ≤
      |(ω - ω₀) * ((x i - y i) ^ 2 - x i)| +
        |ω₀ * ((x i - y i) ^ 2 - (x₀ i - y₀ i) ^ 2) + (1 - ω₀) * (x i - x₀ i)| := by
    rw [add_assoc]
    exact abs_add_le _ _
  linarith

/-- General quantitative error bound for `gatedModTwoAdd` without `[0, 1]`-clamping on `x, y`:
when `x₀, y₀` are binary, `ω₀ ∈ {0, 1}`, `‖x - x₀‖ ≤ r` with `r ≤ 1 / 4`, `‖y - y₀‖ ≤ r`, and
`|ω - ω₀| ≤ η`, the sup-norm error is at most `5 * r + (7 / 2) * η`. -/
theorem gatedModTwoAdd_error_bound_general {n : ℕ} {x y x₀ y₀ : Fin n → ℝ} {ω ω₀ r η : ℝ}
    (hx₀ : IsBinaryVec x₀) (hy₀ : IsBinaryVec y₀) (hω₀ : ω₀ = 0 ∨ ω₀ = 1)
    (hrx : ‖x - x₀‖ ≤ r) (hry : ‖y - y₀‖ ≤ r) (hr : r ≤ 1 / 4) (hη : |ω - ω₀| ≤ η) :
    ‖gatedModTwoAdd x y ω - gatedModTwoAdd x₀ y₀ ω₀‖ ≤ 5 * r + (7 / 2) * η := by
  have hr0 : 0 ≤ r := le_trans (norm_nonneg _) hrx
  have hη0 : 0 ≤ η := le_trans (abs_nonneg _) hη
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs, gatedModTwoAdd_apply, gatedModTwoAdd_apply,
    gatedModTwoAdd_diff_eq]
  have hxi_rx : |x i - x₀ i| ≤ r := by
    have h := norm_le_pi_norm (x - x₀) i
    rw [Pi.sub_apply, Real.norm_eq_abs] at h
    exact le_trans h hrx
  have hyi_ry : |y i - y₀ i| ≤ r := by
    have h := norm_le_pi_norm (y - y₀) i
    rw [Pi.sub_apply, Real.norm_eq_abs] at h
    exact le_trans h hry
  have hx₀b : 0 ≤ x₀ i ∧ x₀ i ≤ 1 := by
    rcases (isBinaryVec_iff x₀).mp hx₀ i with h | h <;> rw [h] <;> norm_num
  have hy₀b : 0 ≤ y₀ i ∧ y₀ i ≤ 1 := by
    rcases (isBinaryVec_iff y₀).mp hy₀ i with h | h <;> rw [h] <;> norm_num
  have hxb : -r ≤ x i ∧ x i ≤ 1 + r := by
    have h := abs_le.mp hxi_rx
    exact ⟨by linarith, by linarith⟩
  have hyb : -r ≤ y i ∧ y i ≤ 1 + r := by
    have h := abs_le.mp hyi_ry
    exact ⟨by linarith, by linarith⟩
  have hxy_abs : |x i - y i| ≤ 3 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hterm1 : |(ω - ω₀) * ((x i - y i) ^ 2 - x i)| ≤ (7 / 2) * η := by
    have hsq0 : 0 ≤ (x i - y i) ^ 2 := sq_nonneg _
    have hsq_le : (x i - y i) ^ 2 ≤ 9 / 4 := by nlinarith [abs_le.mp hxy_abs]
    have hx_abs : |x i| ≤ 5 / 4 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hdiff_abs : |(x i - y i) ^ 2 - x i| ≤ 7 / 2 := by
      have h := abs_sub ((x i - y i) ^ 2) (x i)
      rw [abs_of_nonneg hsq0] at h
      linarith
    rw [abs_mul]
    exact le_trans (mul_le_mul hη hdiff_abs (abs_nonneg _) hη0) (by linarith)
  have hterm23 : |ω₀ * ((x i - y i) ^ 2 - (x₀ i - y₀ i) ^ 2) + (1 - ω₀) * (x i - x₀ i)| ≤
      5 * r := by
    rcases hω₀ with rfl | rfl
    · simp only [zero_mul, zero_add, sub_zero, one_mul]
      linarith
    · simp only [one_mul, sub_self, zero_mul, add_zero]
      have hfac : (x i - y i) ^ 2 - (x₀ i - y₀ i) ^ 2 =
          ((x i - y i) + (x₀ i - y₀ i)) * ((x i - x₀ i) - (y i - y₀ i)) := by ring
      rw [hfac, abs_mul]
      have hxy₀_abs : |x₀ i - y₀ i| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hsum : |(x i - y i) + (x₀ i - y₀ i)| ≤ 5 / 2 :=
        le_trans (abs_add_le _ _) (by linarith)
      have hstep : |(x i - x₀ i) - (y i - y₀ i)| ≤ 2 * r :=
        le_trans (abs_sub _ _) (by linarith)
      exact le_trans (mul_le_mul hsum hstep (abs_nonneg _) (by positivity)) (by linarith)
  have htri : |(ω - ω₀) * ((x i - y i) ^ 2 - x i) +
      ω₀ * ((x i - y i) ^ 2 - (x₀ i - y₀ i) ^ 2) + (1 - ω₀) * (x i - x₀ i)| ≤
      |(ω - ω₀) * ((x i - y i) ^ 2 - x i)| +
        |ω₀ * ((x i - y i) ^ 2 - (x₀ i - y₀ i) ^ 2) + (1 - ω₀) * (x i - x₀ i)| := by
    rw [add_assoc]
    exact abs_add_le _ _
  linarith

end ModularAddition

end

end Papers.arxiv_2307_01923

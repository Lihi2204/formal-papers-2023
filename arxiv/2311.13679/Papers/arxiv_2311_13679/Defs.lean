module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Slote, "Parity vs. AC0 with simple
   quantum preprocessing", arXiv:2311.13679, https://arxiv.org/abs/2311.13679. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Basic
public import Cslib.Crypto.Negligible
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.QueryComplexity.ApproximateDegree
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.Quantum.POVM
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Topology.Defs.Filter
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Positivity

/-!
# Core definitions for "Parity vs. AC0 with simple quantum preprocessing"

Core structures and definitions for `arXiv:2311.13679` (Joseph Slote, *Parity vs. AC0 with simple
quantum preprocessing*), built on canonical `Mathlib`, `Cslib`, and `CslibFrontier` carriers:

- Layered constant-depth 2-qubit quantum circuits (`QuantumLayer`, `LayeredQCircuit`) and `QNC0`
  circuits with ancillas and optional quantum advice (`QNC0Circuit`, Definition `def:qnc`).
- Von Neumann observables, Pauli-`Z` operators, Fourier tails, and parity correlations for
  ancilla-free quantum circuits (Section 1, `sec:ancilla-free`).
- Nonlocal channels (`VarNonlocalChannel`, `NonlocalChannel`, Definition `def:nonlocal`),
  parity games (Section 2), and no-signaling channels (`NoSignalingChannel`, Definition
  `defn:no-signaling`).
- `k`-wise indistinguishability, function classes closed under inverse-polynomial restrictions,
  blockwise approximate degree, `MainConjecture` (`conj:main`), and open questions from
  Sections 2 and 4.
-/

public section

namespace Papers.arxiv_2311_13679

open Finset Matrix Cslib Cslib.BitString Cslib.Quantum
open scoped BigOperators NNReal Kronecker ComplexOrder

/-! ### Layered 2-qubit quantum circuits and `QNC0` (`def:qnc`) -/

/-- A single parallel layer of pairwise disjoint at-most-2-qubit unitary gates on `n` qubits. -/
@[ext]
structure QuantumLayer (n : ℕ) where
  /-- The gates executed simultaneously in this layer. -/
  gates : List (PlacedGate n)
  /-- Each gate acts on at most two qubits. -/
  arity_le_two : ∀ g ∈ gates, g.arity ≤ 2
  /-- Distinct gates in the same layer act on disjoint sets of qubits. -/
  pairwise_disjoint : gates.Pairwise fun g₁ g₂ => ∀ i j, g₁.wires i ≠ g₂.wires j

/-- A layered quantum circuit of 2-qubit gates on `n` qubits; its depth is the number of layers. -/
abbrev LayeredQCircuit (n : ℕ) : Type := List (QuantumLayer n)

namespace LayeredQCircuit

/-- The depth of a layered quantum circuit (its number of layers). -/
@[expose] def depth {n : ℕ} (C : LayeredQCircuit n) : ℕ := C.length

/-- Flatten a layered quantum circuit into a sequential `Cslib.Quantum.Circuit`. -/
@[expose] def toCircuit {n : ℕ} (C : LayeredQCircuit n) : Cslib.Quantum.Circuit n :=
  C.flatMap QuantumLayer.gates

/-- The total unitary matrix implemented by a layered quantum circuit. -/
@[expose] noncomputable def matrix {n : ℕ} (C : LayeredQCircuit n) :
    unitaryGroup (Fin n → Bool) ℂ :=
  Cslib.Quantum.Circuit.matrix C.toCircuit

/-- The unitary action of a layered quantum circuit on `n`-qubit states. -/
@[expose] noncomputable def eval {n : ℕ} (C : LayeredQCircuit n) :
    Qubits n ≃ₗᵢ[ℂ] Qubits n :=
  Cslib.Quantum.Circuit.eval C.toCircuit

/-- Reversing the layers and taking the adjoint of every gate yields a layered circuit of the same
depth implementing the adjoint unitary. -/
noncomputable def adjointLayer {n : ℕ} (L : QuantumLayer n) : QuantumLayer n where
  gates := L.gates.reverse.map fun g => ⟨g.arity, star g.gate, g.wires⟩
  arity_le_two := by
    intro g hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    exact L.arity_le_two g' (List.mem_reverse.mp hg')
  pairwise_disjoint := by
    rw [List.pairwise_map]
    refine (List.pairwise_reverse.mpr ?_)
    exact L.pairwise_disjoint.imp fun h i j => (h j i).symm

/-- The adjoint of a layered quantum circuit, of identical depth. -/
noncomputable def adjoint {n : ℕ} (C : LayeredQCircuit n) : LayeredQCircuit n :=
  C.reverse.map adjointLayer

/-- The adjoint circuit has the same depth as the original circuit. -/
@[simp] theorem depth_adjoint {n : ℕ} (C : LayeredQCircuit n) :
    C.adjoint.depth = C.depth := by
  simp [adjoint, depth]

/-- The matrix of a single gate's adjoint is the adjoint of the gate's matrix. -/
private theorem matrix_adjoint_placedGate {n : ℕ} (g : PlacedGate n) :
    (⟨g.arity, star g.gate, g.wires⟩ : PlacedGate n).matrix = star g.matrix := by
  have hmul : (⟨g.arity, star g.gate, g.wires⟩ : PlacedGate n).matrix * g.matrix = 1 := by
    change place g.wires (star g.gate) * place g.wires g.gate = 1
    have hs : star g.gate * g.gate = 1 := Subtype.ext (Unitary.coe_star_mul_self g.gate)
    rw [← map_mul, hs, map_one]
  have h2 : g.matrix * star g.matrix = 1 := Subtype.ext (Unitary.coe_mul_star_self g.matrix)
  calc
    (⟨g.arity, star g.gate, g.wires⟩ : PlacedGate n).matrix
      = (⟨g.arity, star g.gate, g.wires⟩ : PlacedGate n).matrix * (g.matrix * star g.matrix) := by
          rw [h2, mul_one]
    _ = ((⟨g.arity, star g.gate, g.wires⟩ : PlacedGate n).matrix * g.matrix) * star g.matrix := by
          rw [mul_assoc]
    _ = star g.matrix := by rw [hmul, one_mul]

/-- The matrix of a reversed list of adjoint gates is the adjoint of the circuit's matrix. -/
private theorem matrix_reverse_map_adjoint {n : ℕ} (gs : List (PlacedGate n)) :
    Cslib.Quantum.Circuit.matrix (gs.reverse.map fun g => ⟨g.arity, star g.gate, g.wires⟩) =
      star (Cslib.Quantum.Circuit.matrix gs) := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [List.reverse_cons, List.map_append, Cslib.Quantum.Circuit.matrix_append, ih]
    simp only [List.map_cons, List.map_nil, Cslib.Quantum.Circuit.matrix_cons,
      Cslib.Quantum.Circuit.matrix_nil, one_mul, matrix_adjoint_placedGate, star_mul]

/-- The adjoint layered circuit implements the adjoint unitary matrix. -/
@[simp] theorem matrix_adjoint {n : ℕ} (C : LayeredQCircuit n) :
    C.adjoint.matrix = star C.matrix := by
  induction C with
  | nil => simp [adjoint, matrix, toCircuit]
  | cons L C ih =>
    simp only [adjoint, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      matrix, toCircuit, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, Cslib.Quantum.Circuit.matrix_append] at ih ⊢
    rw [ih, star_mul]
    congr 1
    exact matrix_reverse_map_adjoint L.gates

end LayeredQCircuit

/-- A `QNC0` circuit with `n` input qubits, `m` ancilla qubits initialized in a unit quantum
advice state `advice`, and a layered 2-qubit circuit `circuit` (Definition `def:qnc`). -/
@[ext]
structure QNC0Circuit (n m : ℕ) where
  /-- The layered 2-qubit quantum circuit acting on input and ancilla registers. -/
  circuit : LayeredQCircuit (n + m)
  /-- The `m`-qubit initial ancilla/advice state. -/
  advice : Qubits m
  /-- The ancilla/advice state has unit norm. -/
  norm_advice : ‖advice‖ = 1

namespace QNC0Circuit

/-- The depth of a `QNC0` circuit. -/
@[expose] def depth {n m : ℕ} (C : QNC0Circuit n m) : ℕ := C.circuit.depth

/-- A `QNC0` circuit uses standard zero ancillas (no quantum advice) when `advice = |0^m⟩`. -/
@[expose] def HasZeroAncilla {n m : ℕ} (C : QNC0Circuit n m) : Prop :=
  C.advice = ket (fun _ : Fin m => false)

/-- Embed an `n`-bit classical input `x` and an `m`-qubit advice state `ψ` into `Qubits (n + m)`
as `|x⟩ ⊗ |ψ⟩`. -/
@[expose] noncomputable def initState {n m : ℕ} (x : Fin n → Bool) (ψ : Qubits m) :
    Qubits (n + m) :=
  WithLp.toLp 2 fun z =>
    if ∀ i : Fin n, z (Fin.castAdd m i) = x i then ψ.ofLp (fun j => z (Fin.natAdd n j)) else 0

/-- Equivalence splitting `Fin (n + m) → Bool` into input bits and ancilla bits. -/
def splitBitsEquiv (n m : ℕ) : (Fin (n + m) → Bool) ≃ (Fin n → Bool) × (Fin m → Bool) where
  toFun z := (fun i => z (Fin.castAdd m i), fun j => z (Fin.natAdd n j))
  invFun p := Fin.append p.1 p.2
  left_inv z := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  right_inv p := by
    ext i
    · simp [Fin.append_left]
    · simp [Fin.append_right]

/-- `initState x ψ` has the same norm as `ψ`. -/
theorem norm_initState {n m : ℕ} (x : Fin n → Bool) (ψ : Qubits m) :
    ‖initState x ψ‖ = ‖ψ‖ := by
  have hsq : ‖initState x ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    rw [← (splitBitsEquiv n m).symm.sum_comp]
    rw [Fintype.sum_prod_type]
    simp only [initState, splitBitsEquiv, Equiv.coe_fn_symm_mk, WithLp.ofLp_toLp,
      Fin.append_left, Fin.append_right]
    rw [Finset.sum_eq_single x]
    · simp
    · intro x' _ hx'
      refine Finset.sum_eq_zero fun y _ => ?_
      have hne : ¬ (∀ i, x' i = x i) := fun h => hx' (funext h)
      simp [hne]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- The final pure state of `C` on input `x`. -/
@[expose] noncomputable def outputState {n m : ℕ} (C : QNC0Circuit n m) (x : Fin n → Bool) :
    Qubits (n + m) :=
  C.circuit.eval (initState x C.advice)

/-- The output state of a `QNC0` circuit has unit norm. -/
theorem norm_outputState {n m : ℕ} (C : QNC0Circuit n m) (x : Fin n → Bool) :
    ‖C.outputState x‖ = 1 := by
  rw [outputState, LayeredQCircuit.eval, Cslib.Quantum.Circuit.norm_eval,
    norm_initState, C.norm_advice]

/-- The Boolean channel induced by running `C` on input `x` and measuring all `n + m` qubits in
the computational basis. -/
@[expose] noncomputable def channel {n m : ℕ} (C : QNC0Circuit n m) (x : Fin n → Bool) :
    PMF (Fin (n + m) → Bool) :=
  Cslib.Quantum.measure (C.outputState x) (C.norm_outputState x)

/-- View an ancilla-free layered quantum circuit as a `QNC0Circuit n 0`. -/
@[expose] noncomputable def ofAncillaFree {n : ℕ} (C : LayeredQCircuit n) : QNC0Circuit n 0 where
  circuit := C
  advice := ket (fun _ : Fin 0 => false)
  norm_advice := norm_ket _

end QNC0Circuit

/-! ### Boolean channels, expectations, observables, and Fourier tails -/

/-- An `n`-to-`N`-bit Boolean channel `N : {0,1}^n → M({0,1}^N)`. -/
abbrev BoolChannel (n N : ℕ) : Type := (Fin n → Bool) → PMF (Fin N → Bool)

/-- Post-composition `f ∘ N` of a Boolean channel `N` with a Boolean function `f`. -/
@[expose] noncomputable def channelComp {n N : ℕ} (f : (Fin N → Bool) → Bool)
    (N : BoolChannel n N) : (Fin n → Bool) → PMF Bool :=
  fun x => (N x).map f

/-- Expectation of a real-valued function under a `PMF` on a finite type. -/
@[expose] noncomputable def pmfExpect {α : Type*} [Fintype α] (μ : PMF α) (g : α → ℝ) : ℝ :=
  ∑ a : α, (μ a).toReal * g a

/-- Expected `±1` sign value of a Boolean `PMF` (with `false ↦ +1`, `true ↦ -1`). -/
@[expose] noncomputable def pmfSignExpect (μ : PMF Bool) : ℝ :=
  pmfExpect μ signVal

/-- Correlation `E_x[(f ∘ N)(x) · Par_n(x)]` between a randomized Boolean function `f ∘ N` and
`n`-bit parity. -/
@[expose] noncomputable def channelParityCorr {n N : ℕ} (f : (Fin N → Bool) → Bool)
    (N : BoolChannel n N) : ℝ :=
  𝔼 x : Fin n → Bool, pmfSignExpect (channelComp f N x) * signVal (parity n x)

/-- Von Neumann observable `M_f = ∑_x f(x) |x⟩⟨x|` of a real-valued function on `{0,1}^n`. -/
@[expose] noncomputable def vonNeumannObs {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.diagonal fun x => (f x : ℂ)

/-- Tensor-product Pauli-`Z` observable `Z^S = M_{χ_S}` acting as `Z` on qubits in `S` and `I`
elsewhere. -/
@[expose] noncomputable def pauliZ {n : ℕ} (S : Finset (Fin n)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.diagonal fun x => chi ℂ S x

/-- Computational-basis density matrix `|x⟩⟨x|`. -/
@[expose] noncomputable def ketBra {ι : Type*} [DecidableEq ι] (x : ι) : Matrix ι ι ℂ :=
  Matrix.single x x 1

/-- Expectation value `⟨M⟩_ρ = tr[M ρ]` of an observable `M` on an operator `ρ`. -/
@[expose] noncomputable def obsExpect {ι : Type*} [Fintype ι] (M ρ : Matrix ι ι ℂ) : ℂ :=
  (M * ρ).trace

/-- Real expectation value `⟨U† M_f U⟩_x = tr[U† M_f U |x⟩⟨x|]` on computational basis state
`|x⟩`. -/
@[expose] noncomputable def unitaryObsExpect {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ)
    (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  (obsExpect ((U : Matrix _ _ ℂ)ᴴ * vonNeumannObs f * (U : Matrix _ _ ℂ)) (ketBra x)).re

/-- Correlation `E_x[⟨U† M_f U⟩_x · Par_n(x)]` for an ancilla-free unitary `U` and real function
`f`. -/
@[expose] noncomputable def unitaryParityCorr {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ)
    (f : (Fin n → Bool) → ℝ) : ℝ :=
  𝔼 x : Fin n → Bool, unitaryObsExpect U f x * chi ℝ Finset.univ x

/-- The `k`-th Fourier tail `W^{≥ k}[f] = ∑_{|S| ≥ k} f̂(S)^2` for a natural threshold `k`. -/
@[expose] noncomputable def fourierTail {n : ℕ} (k : ℕ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ S : Finset (Fin n) with k ≤ S.card, fourierCoeff f S ^ 2

/-- The Fourier tail `W^{≥ r}[f] = ∑_{|S| ≥ r} f̂(S)^2` for a real threshold `r`. -/
@[expose] noncomputable def fourierTailReal {n : ℕ} (r : ℝ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ S : Finset (Fin n) with r ≤ (S.card : ℝ), fourierCoeff f S ^ 2

/-! ### `AC0` wire-size and Conjecture 1 (`conj:main`) -/

/-- Total number of wires (sum of gate arities) in an unbounded fan-in Boolean circuit. -/
@[expose] def wireSize {n g : ℕ}
    (C : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.Unbounded.signature n g) : ℕ :=
  ∑ k : Fin C.size, (C.program.lines k).op.arity

/-- Conjecture 1 (`conj:main`): `AC0 ∘ QNC0` cannot achieve `Ω(1)` correlation with parity.
For every polynomial size bound `p`, constant depth `d`, and family of `AC0` circuits `f_n`
and `QNC0` circuits `C_n` of size at most `p n` and depth at most `d`, the parity correlation
tends to `0` as `n → ∞`. -/
@[expose] def MainConjecture : Prop :=
  ∀ (d : ℕ) (p : ℕ → ℕ), PolynomiallyBounded p →
    ∀ (m : ℕ → ℕ) (C : ∀ n, QNC0Circuit n (m n))
      (f : ∀ n, (Fin (n + m n) → Bool) → Bool)
      (A : ∀ n, Cslib.Circuits.Circuit Cslib.Circuits.Boolean.Unbounded.signature (n + m n) 1),
      (∀ n, m n ≤ p n) →
      (∀ n, (C n).HasZeroAncilla) →
      (∀ n, (C n).depth ≤ d) →
      (∀ n, (A n).Computes Cslib.Circuits.Boolean.Unbounded.interpretation
        (Cslib.Circuits.single (f n))) →
      (∀ n, (A n).depth ≤ d) →
      (∀ n, (A n).size ≤ p n) →
      Filter.Tendsto (fun n => channelParityCorr (f n) (C n).channel) Filter.atTop (nhds 0)

/-- Variant of Conjecture 1 allowing arbitrary quantum advice in the `QNC0` circuits. -/
@[expose] def MainConjectureWithAdvice : Prop :=
  ∀ (d : ℕ) (p : ℕ → ℕ), PolynomiallyBounded p →
    ∀ (m : ℕ → ℕ) (C : ∀ n, QNC0Circuit n (m n))
      (f : ∀ n, (Fin (n + m n) → Bool) → Bool)
      (A : ∀ n, Cslib.Circuits.Circuit Cslib.Circuits.Boolean.Unbounded.signature (n + m n) 1),
      (∀ n, m n ≤ p n) →
      (∀ n, (C n).depth ≤ d) →
      (∀ n, (A n).Computes Cslib.Circuits.Boolean.Unbounded.interpretation
        (Cslib.Circuits.single (f n))) →
      (∀ n, (A n).depth ≤ d) →
      (∀ n, (A n).size ≤ p n) →
      Filter.Tendsto (fun n => channelParityCorr (f n) (C n).channel) Filter.atTop (nhds 0)

/-! ### Nonlocal channels, parity games, and no-signaling channels -/

/-- A variable-output `n`-party nonlocal channel with local response lengths `k : Fin n → ℕ`
and referee response length `mRef` (Definition `def:nonlocal`, generalized to per-party output
lengths as used in the restatement of Theorem `thm:tree-decomp` and variable lightcones). -/
structure VarNonlocalChannel (n : ℕ) (k : Fin n → ℕ) (mRef : ℕ) where
  /-- Basis index type of party `i`'s local Hilbert space. -/
  ι : Fin n → Type
  /-- Finiteness of each party's local Hilbert space basis. -/
  fintypeι : ∀ i, Fintype (ι i)
  /-- Decidable equality on each party's local Hilbert space basis. -/
  decEqι : ∀ i, DecidableEq (ι i)
  /-- Basis index type of the referee's Hilbert space. -/
  ιRef : Type
  /-- Finiteness of the referee's Hilbert space basis. -/
  fintypeRef : Fintype ιRef
  /-- Decidable equality on the referee's Hilbert space basis. -/
  decEqRef : DecidableEq ιRef
  /-- Local POVM `M_{(i, b)}` of party `i` on input bit `b`. -/
  povm : ∀ i, Bool →
    @POVM (Fin (k i) → Bool) (ι i) inferInstance (fintypeι i) (decEqι i)
  /-- Fixed referee POVM `M_ref`. -/
  refPovm : @POVM (Fin mRef → Bool) ιRef inferInstance fintypeRef decEqRef
  /-- Shared pure quantum state `|ψ⟩ ∈ (⨂_i H_i) ⊗ H_ref`. -/
  state : EuclideanSpace ℂ ((∀ i, ι i) × ιRef)
  /-- The shared state has unit norm. -/
  norm_state : ‖state‖ = 1

/-- Finiteness instance for each party's Hilbert space basis in a `VarNonlocalChannel`. -/
instance instFintypeVarNonlocalChannelι {n : ℕ} {k : Fin n → ℕ} {mRef : ℕ}
    (N : VarNonlocalChannel n k mRef) (i : Fin n) : Fintype (N.ι i) :=
  N.fintypeι i

/-- Decidable equality instance for each party's Hilbert space basis in a `VarNonlocalChannel`. -/
instance instDecidableEqVarNonlocalChannelι {n : ℕ} {k : Fin n → ℕ} {mRef : ℕ}
    (N : VarNonlocalChannel n k mRef) (i : Fin n) : DecidableEq (N.ι i) :=
  N.decEqι i

/-- Finiteness instance for the referee's Hilbert space basis in a `VarNonlocalChannel`. -/
instance instFintypeVarNonlocalChannelRef {n : ℕ} {k : Fin n → ℕ} {mRef : ℕ}
    (N : VarNonlocalChannel n k mRef) : Fintype N.ιRef :=
  N.fintypeRef

/-- Decidable equality instance for the referee's Hilbert space basis in a `VarNonlocalChannel`. -/
instance instDecidableEqVarNonlocalChannelRef {n : ℕ} {k : Fin n → ℕ} {mRef : ℕ}
    (N : VarNonlocalChannel n k mRef) : DecidableEq N.ιRef :=
  N.decEqRef

/-- An `(n, k, m)` nonlocal channel where each of `n` parties outputs `k` bits and the referee
outputs `m` bits (Definition `def:nonlocal`). -/
abbrev NonlocalChannel (n k m : ℕ) : Type 1 := VarNonlocalChannel n (fun _ => k) m

namespace VarNonlocalChannel

/-- Joint tensor-product effect matrix `(⨂_i M_{(i, x_i)}^{y_i}) ⊗ M_ref^{yRef}` on the global
basis `(∀ i, ι i) × ιRef`. -/
@[expose] noncomputable def jointEffect {n : ℕ} {k : Fin n → ℕ} {mRef : ℕ}
    (N : VarNonlocalChannel n k mRef) (x : Fin n → Bool)
    (y : ∀ i, Fin (k i) → Bool) (yRef : Fin mRef → Bool) :
    Matrix ((∀ i, N.ι i) × N.ιRef) ((∀ i, N.ι i) × N.ιRef) ℂ :=
  fun p q =>
    (∏ i : Fin n, (N.povm i (x i)).effect (y i) (p.1 i) (q.1 i)) *
      N.refPovm.effect yRef p.2 q.2

/-- Joint outcome probability `⟨ψ| (⨂_i M_{(i, x_i)}^{y_i} ⊗ M_ref^{yRef}) |ψ⟩`. -/
@[expose] noncomputable def jointProb {n : ℕ} {k : Fin n → ℕ} {mRef : ℕ}
    (N : VarNonlocalChannel n k mRef) (x : Fin n → Bool)
    (y : ∀ i, Fin (k i) → Bool) (yRef : Fin mRef → Bool) : ℝ :=
  (star N.state.ofLp ⬝ᵥ (N.jointEffect x y yRef *ᵥ N.state.ofLp)).re

/-- A tensor product of positive semidefinite matrices over `Fin n` is positive semidefinite. -/
private theorem posSemidef_piProd {n : ℕ} {α : Fin n → Type*}
    (A : ∀ i, Matrix (α i) (α i) ℂ) (hA : ∀ i, (A i).PosSemidef) :
    (Matrix.of fun (p q : ∀ i, α i) => ∏ i, A i (p i) (q i)).PosSemidef := by
  classical
  induction n with
  | zero =>
    have h1 : (Matrix.of fun (p q : ∀ i : Fin 0, α i) => ∏ i : Fin 0, A i (p i) (q i)) = 1 := by
      ext p q
      have hpq : p = q := funext fun i => i.elim0
      subst hpq
      simp
    rw [h1]
    exact Matrix.PosSemidef.one
  | succ n ih =>
    let e : (∀ i : Fin (n + 1), α i) ≃ α 0 × (∀ i : Fin n, α i.succ) :=
      { toFun := fun p => (p 0, fun i => p i.succ)
        invFun := fun q => Fin.cases q.1 q.2
        left_inv := fun p => funext fun i => Fin.cases rfl (fun _ => rfl) i
        right_inv := fun ⟨a, b⟩ => rfl }
    have hsub : (Matrix.of fun (p q : ∀ i : Fin (n + 1), α i) => ∏ i, A i (p i) (q i)) =
        ((A 0) ⊗ₖ (Matrix.of fun (p q : ∀ i : Fin n, α i.succ) =>
          ∏ i, A i.succ (p i) (q i))).submatrix e e := by
      ext p q
      simp [e, Fin.prod_univ_succ]
    rw [hsub]
    exact ((hA 0).kronecker (ih (fun i => A i.succ) (fun i => hA i.succ))).submatrix e

/-- Each `jointEffect` matrix is positive semidefinite. -/
theorem jointEffect_posSemidef {n : ℕ} {k : Fin n → ℕ} {mRef : ℕ}
    (N : VarNonlocalChannel n k mRef) (x : Fin n → Bool)
    (y : ∀ i, Fin (k i) → Bool) (yRef : Fin mRef → Bool) :
    (N.jointEffect x y yRef).PosSemidef := by
  have hpi := posSemidef_piProd (fun i => (N.povm i (x i)).effect (y i))
    (fun i => (N.povm i (x i)).posSemidef (y i))
  exact hpi.kronecker (N.refPovm.posSemidef yRef)

/-- Joint outcome probabilities are nonnegative. -/
theorem jointProb_nonneg {n : ℕ} {k : Fin n → ℕ} {mRef : ℕ}
    (N : VarNonlocalChannel n k mRef) (x : Fin n → Bool)
    (y : ∀ i, Fin (k i) → Bool) (yRef : Fin mRef → Bool) :
    0 ≤ N.jointProb x y yRef :=
  (Complex.nonneg_iff.mp ((N.jointEffect_posSemidef x y yRef).dotProduct_mulVec_nonneg
    N.state.ofLp)).1

/-- The joint outcome probability equals the full complex quadratic form (its imaginary part is
zero). -/
theorem ofReal_jointProb {n : ℕ} {k : Fin n → ℕ} {mRef : ℕ}
    (N : VarNonlocalChannel n k mRef) (x : Fin n → Bool)
    (y : ∀ i, Fin (k i) → Bool) (yRef : Fin mRef → Bool) :
    (N.jointProb x y yRef : ℂ) =
      star N.state.ofLp ⬝ᵥ (N.jointEffect x y yRef *ᵥ N.state.ofLp) := by
  have h := Complex.nonneg_iff.mp ((N.jointEffect_posSemidef x y yRef).dotProduct_mulVec_nonneg
    N.state.ofLp)
  exact Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im]; exact h.2)

/-- Summing `jointEffect` over all party and referee outcomes gives the identity matrix. -/
theorem sum_jointEffect {n : ℕ} {k : Fin n → ℕ} {mRef : ℕ}
    (N : VarNonlocalChannel n k mRef) (x : Fin n → Bool) :
    ∑ yr : (∀ i, Fin (k i) → Bool) × (Fin mRef → Bool), N.jointEffect x yr.1 yr.2 = 1 := by
  ext p q
  rw [Matrix.sum_apply, Fintype.sum_prod_type]
  simp only [jointEffect]
  rw [← Finset.sum_mul_sum]
  have hprod : ∑ y : ∀ i, Fin (k i) → Bool,
      ∏ i : Fin n, (N.povm i (x i)).effect (y i) (p.1 i) (q.1 i) =
      ∏ i : Fin n, ∑ yi : Fin (k i) → Bool, (N.povm i (x i)).effect yi (p.1 i) (q.1 i) :=
    (Fintype.prod_sum fun i yi => (N.povm i (x i)).effect yi (p.1 i) (q.1 i)).symm
  rw [hprod]
  have h1 : ∀ i, ∑ yi : Fin (k i) → Bool, (N.povm i (x i)).effect yi (p.1 i) (q.1 i) =
      if p.1 i = q.1 i then 1 else 0 := fun i => by
    rw [← Matrix.sum_apply, (N.povm i (x i)).sum_effect, Matrix.one_apply]
  have h2 : ∑ yRef : Fin mRef → Bool, N.refPovm.effect yRef p.2 q.2 =
      if p.2 = q.2 then 1 else 0 := by
    rw [← Matrix.sum_apply, N.refPovm.sum_effect, Matrix.one_apply]
  simp only [h1, h2, Finset.prod_boole, Matrix.one_apply, Prod.ext_iff, funext_iff]
  by_cases hp : ∀ i, p.1 i = q.1 i <;> by_cases hr : p.2 = q.2 <;> simp [hp, hr]

/-- The joint outcome probabilities sum to `1`. -/
theorem sum_jointProb {n : ℕ} {k : Fin n → ℕ} {mRef : ℕ}
    (N : VarNonlocalChannel n k mRef) (x : Fin n → Bool) :
    ∑ yr : (∀ i, Fin (k i) → Bool) × (Fin mRef → Bool), N.jointProb x yr.1 yr.2 = 1 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [ofReal_jointProb]
  rw [← dotProduct_sum, ← sum_mulVec, sum_jointEffect, one_mulVec,
    EuclideanSpace.star_dotProduct_self_eq_norm_sq, N.norm_state]
  norm_num

/-- The joint output distribution on `((∀ i, Fin (k i) → Bool) × (Fin mRef → Bool))`. -/
@[expose] noncomputable def jointPMF {n : ℕ} {k : Fin n → ℕ} {mRef : ℕ}
    (N : VarNonlocalChannel n k mRef) (x : Fin n → Bool) :
    PMF ((∀ i, Fin (k i) → Bool) × (Fin mRef → Bool)) :=
  PMF.ofFintype (fun yr => ENNReal.ofReal (N.jointProb x yr.1 yr.2)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg fun yr _ => N.jointProb_nonneg x yr.1 yr.2,
      N.sum_jointProb, ENNReal.ofReal_one]

/-- Packing party responses and referee response into a flat bitstring of length `∑ i, k i + mRef`
via a fixed coordinate equivalence. -/
@[expose] noncomputable def flatChannel {n : ℕ} {k : Fin n → ℕ} {mRef Nout : ℕ}
    (N : VarNonlocalChannel n k mRef)
    (e : ((Σ i : Fin n, Fin (k i)) ⊕ Fin mRef) ≃ Fin Nout) : BoolChannel n Nout :=
  fun x => (N.jointPMF x).map fun yr idx =>
    match e.symm idx with
    | Sum.inl ⟨i, j⟩ => yr.1 i j
    | Sum.inr r => yr.2 r

end VarNonlocalChannel

/-- Standard coordinate equivalence packing `n` blocks of `k` bits plus `m` referee bits into
`Fin (n * k + m)`. -/
@[expose] def fixedBlockEquiv (n k m : ℕ) : ((Σ _ : Fin n, Fin k) ⊕ Fin m) ≃ Fin (n * k + m) :=
  ((Equiv.sigmaEquivProd (Fin n) (Fin k)).trans finProdFinEquiv).sumCongr (Equiv.refl (Fin m))
    |>.trans finSumFinEquiv

@[simp] theorem fixedBlockEquiv_inl (n k m : ℕ) (i : Fin n) (j : Fin k) :
    fixedBlockEquiv n k m (Sum.inl ⟨i, j⟩) = Fin.castAdd m (finProdFinEquiv (i, j)) := by
  rfl

@[simp] theorem fixedBlockEquiv_inr (n k m : ℕ) (r : Fin m) :
    fixedBlockEquiv n k m (Sum.inr r) = Fin.natAdd (n * k) r := by
  rfl

@[simp] theorem fixedBlockEquiv_symm_castAdd (n k m : ℕ) (a : Fin (n * k)) :
    (fixedBlockEquiv n k m).symm (Fin.castAdd m a) =
      Sum.inl ⟨(finProdFinEquiv.symm a).1, (finProdFinEquiv.symm a).2⟩ := by
  apply (fixedBlockEquiv n k m).injective
  rw [Equiv.apply_symm_apply, fixedBlockEquiv_inl, Prod.mk.eta, Equiv.apply_symm_apply]

@[simp] theorem fixedBlockEquiv_symm_natAdd (n k m : ℕ) (b : Fin m) :
    (fixedBlockEquiv n k m).symm (Fin.natAdd (n * k) b) = Sum.inr b := by
  apply (fixedBlockEquiv n k m).injective
  rw [Equiv.apply_symm_apply, fixedBlockEquiv_inr]

/-- The Boolean channel `Fin n → Bool → PMF (Fin (n * k + m) → Bool)` of an `(n, k, m)` nonlocal
channel (Definition `def:nonlocal`). -/
@[expose] noncomputable def NonlocalChannel.toBoolChannel {n k m : ℕ}
    (N : NonlocalChannel n k m) : BoolChannel n (n * k + m) :=
  N.flatChannel (fixedBlockEquiv n k m)

/-- Winning probability of an `(n, k, m)` nonlocal channel strategy in the `(n, k, f)` parity game:
`Pr_{x, y ~ N(x)}[f(y) = Par_n(x)]`. -/
@[expose] noncomputable def parityGameWinProb {n k m : ℕ}
    (f : (Fin (n * k + m) → Bool) → Bool) (N : NonlocalChannel n k m) : ℝ :=
  𝔼 x : Fin n → Bool, (channelComp f N.toBoolChannel x (parity n x)).toReal

/-- Winning probability of a variable-output nonlocal strategy in a parity game. -/
@[expose] noncomputable def varParityGameWinProb {n Nout : ℕ} {k : Fin n → ℕ} {mRef : ℕ}
    (f : (Fin Nout → Bool) → Bool) (N : VarNonlocalChannel n k mRef)
    (e : ((Σ i : Fin n, Fin (k i)) ⊕ Fin mRef) ≃ Fin Nout) : ℝ :=
  𝔼 x : Fin n → Bool, (channelComp f (N.flatChannel e) x (parity n x)).toReal

/-! ### No-signaling channels (`defn:no-signaling`) -/

/-- Marginal distribution of a `PMF` on `Fin N → Bool` restricted to a subset `T : Finset (Fin N)`
of coordinates. -/
@[expose] noncomputable def marginalPMF {N : ℕ} (μ : PMF (Fin N → Bool)) (T : Finset (Fin N)) :
    PMF (T → Bool) :=
  μ.map fun z j => z j.1

/-- The `T`-reduced channel `N^T` obtained by marginalizing onto coordinates in `T`. -/
@[expose] noncomputable def reducedChannel {n N : ℕ} (ch : BoolChannel n N)
    (T : Finset (Fin N)) : (Fin n → Bool) → PMF (T → Bool) :=
  fun x => marginalPMF (ch x) T

/-- The set `B⁻¹(S ∪ {⊥})` of output coordinates whose backwards lightcone lies in `S ∪ {⊥}`. -/
@[expose] def lightconePreimage {n N : ℕ} (B : Fin N → Option (Fin n)) (S : Finset (Fin n)) :
    Finset (Fin N) :=
  Finset.univ.filter fun j => (match B j with
    | none => true
    | some i => decide (i ∈ S)) = true

/-- A no-signaling channel (NSC) `(N, B)` from `n` bits to `N` bits (Definition
`defn:no-signaling`). -/
@[ext]
structure NoSignalingChannel (n N : ℕ) where
  /-- Underlying `n`-to-`N`-bit Boolean channel. -/
  channel : BoolChannel n N
  /-- Backwards lightcone map `B : [N] → [n] ∪ {⊥}` (`none` represents `⊥`). -/
  backLightcone : Fin N → Option (Fin n)
  /-- No-signaling condition: for every `S ⊆ [n]`, `N^{B⁻¹(S ∪ {⊥})}(x)` depends only on `x_S`. -/
  no_signaling : ∀ (S : Finset (Fin n)) (x x' : Fin n → Bool),
    (∀ i ∈ S, x i = x' i) →
      reducedChannel channel (lightconePreimage backLightcone S) x =
        reducedChannel channel (lightconePreimage backLightcone S) x'

/-- Expected distribution `E_{μ ~ ν}[μ]` of a `PMF` over `PMF`s (Equation `def:avgdist`). -/
@[expose] noncomputable def expectDist {α : Type*} (ν : PMF (PMF α)) : PMF α :=
  ν.bind id

/-- Pointwise expected Boolean channel `(E_{N ~ μ}[N])(x) = E_{N ~ μ}[N(x)]` (Equation
`eq:avg-channel`). -/
@[expose] noncomputable def expectChannel {n N : ℕ} {Ω : Type*} (μ : PMF Ω)
    (F : Ω → BoolChannel n N) : BoolChannel n N :=
  fun x => μ.bind fun ω => F ω x

/-- Conditional channel `N(x | y_J = Y)` conditioned on `y_J = Y` for `Y ∈ Supp(N^J(x))`. -/
@[expose] noncomputable def condChannel {n N : ℕ} (ch : BoolChannel n N) (x : Fin n → Bool)
    (J : Finset (Fin N)) (Y : J → Bool) (hY : Y ∈ (reducedChannel ch J x).support) :
    PMF (Fin N → Bool) :=
  PMF.ofFintype (fun z => if (fun j : J => z j.1) = Y then ch x z / reducedChannel ch J x Y else 0)
    (by
      have hpos : reducedChannel ch J x Y ≠ 0 := (PMF.mem_support_iff _ _).mp hY
      have hneTop : reducedChannel ch J x Y ≠ ⊤ := PMF.apply_ne_top _ _
      rw [← Finset.sum_filter]
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul]
      have hsum : ∑ z ∈ Finset.univ.filter (fun z : Fin N → Bool => (fun j : J => z j.1) = Y),
          ch x z = reducedChannel ch J x Y := by
        rw [reducedChannel, marginalPMF, PMF.map_apply, tsum_fintype, Finset.sum_filter]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hz : (fun j : J => z j.1) = Y
        · simp [hz]
        · simp [hz, Ne.symm hz]
      rw [hsum, ENNReal.mul_inv_cancel hpos hneTop])

/-- Reduced conditional channel `N^T(x | y_J = Y)` (Section 3). -/
@[expose] noncomputable def reducedCondChannel {n N : ℕ} (ch : BoolChannel n N)
    (T J : Finset (Fin N)) (x : Fin n → Bool) (Y : J → Bool)
    (hY : Y ∈ (reducedChannel ch J x).support) : PMF (T → Bool) :=
  marginalPMF (condChannel ch x J Y hY) T

/-! ### `k`-wise indistinguishability, function classes, and blockwise degree -/

/-- Two distributions `μ, ν` on `{0,1}^N` are `k`-wise indistinguishable if all marginals on
subsets of size at most `k` agree (Definition in Section 2, citing Bogdanov et al. 2016). -/
@[expose] def KIndistinguishable {N : ℕ} (k : ℕ) (μ ν : PMF (Fin N → Bool)) : Prop :=
  ∀ S : Finset (Fin N), S.card ≤ k → marginalPMF μ S = marginalPMF ν S

/-- A Boolean function `f : {0,1}^n → {0,1}` is `ε`-fooled by `k`-wise indistinguishability if
`|Pr[f(μ) = 1] - Pr[f(ν) = 1]| ≤ ε` for all `k`-wise indistinguishable pairs `μ, ν`. -/
@[expose] def FooledByKIndist {n : ℕ} (k : ℕ) (ε : ℝ) (f : BooleanFunction n) : Prop :=
  ∀ μ ν : PMF (Fin n → Bool), KIndistinguishable k μ ν →
    |(μ.map f true).toReal - (ν.map f true).toReal| ≤ ε

/-- A class of Boolean functions `F = (F_n)_{n ≥ 0}` indexed by input arity. -/
abbrev FunctionClass : Type := ∀ n : ℕ, Set (BooleanFunction n)

/-- Restriction of a Boolean function `f : {0,1}^N → {0,1}` by embedding `e : Fin n ↪ Fin N` of
surviving coordinates and fixing all remaining coordinates according to `a : Fin N → Bool`. -/
@[expose] def restrictFun {N n : ℕ} (f : BooleanFunction N) (e : Fin n ↪ Fin N)
    (a : Fin N → Bool) : BooleanFunction n :=
  fun z => f (fun j =>
    match (List.finRange n).find? (fun i : Fin n => e i == j) with
    | some i => z i
    | none => a j)

/-- A function class `F` is closed under inverse-polynomial restrictions if for every polynomial
bound `p`, every `f ∈ F_N` with `N ≤ p n`, and every restriction to `n` surviving coordinates
`e : Fin n ↪ Fin N`, the restricted function belongs to `F_n`. -/
@[expose] def ClosedUnderInvPolyRestrictions (F : FunctionClass) : Prop :=
  ∀ (p : ℕ → ℕ), PolynomiallyBounded p →
    ∀ {N n : ℕ} (f : BooleanFunction N), f ∈ F N → N ≤ p n →
      ∀ (e : Fin n ↪ Fin N) (a : Fin N → Bool), restrictFun f e a ∈ F n

/-- A function class `F` is closed under negation. -/
@[expose] def ClosedUnderNegation (F : FunctionClass) : Prop :=
  ∀ {n : ℕ} (f : BooleanFunction n), f ∈ F n → (fun x => !f x) ∈ F n

/-- Standard `1/3`-approximate degree `deg̃[f] := deg̃_{1/3}[f]`. -/
@[expose] noncomputable def approxDeg {n : ℕ} (f : BooleanFunction n) : ℕ :=
  Cslib.QueryComplexity.approxDegree (1 / 3 : ℝ≥0) f

/-- Standard `k`-block partition of `Fin (m * k)` into `m` contiguous blocks of size `k`:
coordinate `j` lies in block `j / k`. -/
@[expose] def blockIndex {m k : ℕ} (j : Fin (m * k)) : Fin m :=
  ⟨j.1 / k, Nat.div_lt_of_lt_mul (Nat.mul_comm m k ▸ j.2)⟩

/-- Number of blocks (under a block assignment `blk : ι → Fin m`) hit by a monomial `S`. -/
@[expose] def blockCard {ι : Type*} {m : ℕ} (blk : ι → Fin m) (S : Finset ι) : ℕ :=
  (S.image blk).card

/-- Submodule of real functions on `ι → Bool` whose Fourier/monomial expansion only uses sets
intersecting at most `D` blocks under `blk : ι → Fin m`. -/
@[expose] noncomputable def lowBlockDegree {ι : Type*} {m : ℕ} (blk : ι → Fin m) (D : ℕ) :
    Submodule ℝ ((ι → Bool) → ℝ) :=
  Submodule.span ℝ (BitString.monomial ℝ '' {S : Finset ι | blockCard blk S ≤ D})

/-- The `blk`-block degree of a real function `g : (ι → Bool) → ℝ`. -/
@[expose] noncomputable def blockDegree {ι : Type*} {m : ℕ} (blk : ι → Fin m)
    (g : (ι → Bool) → ℝ) : ℕ :=
  sInf {D : ℕ | g ∈ lowBlockDegree blk D}

/-- The `ε`-approximate `blk`-block degree of a Boolean function `f : (ι → Bool) → Bool`. -/
@[expose] noncomputable def approxBlockDegree {ι : Type*} {m : ℕ} (blk : ι → Fin m)
    (ε : ℝ≥0) (f : (ι → Bool) → Bool) : ℕ :=
  sInf {D : ℕ | ∃ g ∈ lowBlockDegree blk D, ∀ x, |g x - bitVal ℝ (f x)| ≤ ε}

/-- Question `q:blockwise`: for all constants `k ≥ 1`, depth `d`, and polynomial size bound `p`,
does every `AC0` circuit `f` on `m * k` variables (for large `m`) have `1/3`-approximate
`k`-block degree at most `m - 1`? -/
@[expose] def BlockwiseQuestion : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (d : ℕ) (p : ℕ → ℕ), PolynomiallyBounded p →
    ∃ M₀ : ℕ, ∀ m ≥ M₀, ∀ (f : BooleanFunction (m * k))
      (A : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.Unbounded.signature (m * k) 1),
      A.Computes Cslib.Circuits.Boolean.Unbounded.interpretation (Cslib.Circuits.single f) →
      A.depth ≤ d → A.size ≤ p (m * k) →
      approxBlockDegree (blockIndex (m := m) (k := k)) (1 / 3 : ℝ≥0) f ≤ m - 1

/-- Open question from Section 4 (`main.tex:952`): does `AC0 ∘ QNC0` exhibit LMN-like exponential
Fourier tail decay `W^{≥ t}[E[f ∘ C]] = O(exp(-t))`? -/
@[expose] def LMNFourierDecayQuestion : Prop :=
  ∀ (d : ℕ) (p : ℕ → ℕ), PolynomiallyBounded p →
    ∃ C > (0 : ℝ), ∀ (n m : ℕ) (mc : QNC0Circuit n m)
      (f : BooleanFunction (n + m))
      (A : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.Unbounded.signature (n + m) 1),
      m ≤ p n → mc.HasZeroAncilla → mc.depth ≤ d →
      A.Computes Cslib.Circuits.Boolean.Unbounded.interpretation (Cslib.Circuits.single f) →
      A.depth ≤ d → A.size ≤ p n →
      ∀ t : ℕ, fourierTail t (fun x => pmfSignExpect (channelComp f mc.channel x)) ≤
        C * Real.exp (-(t : ℝ))

/-! ### Semantic characterization API lemmas -/

/-- The depth of a layered quantum circuit is its number of layers. -/
theorem LayeredQCircuit.depth_eq_length {n : ℕ} (C : LayeredQCircuit n) :
    C.depth = C.length := rfl

/-- The empty layered quantum circuit has depth `0`. -/
theorem LayeredQCircuit.depth_nil {n : ℕ} :
    LayeredQCircuit.depth ([] : LayeredQCircuit n) = 0 := rfl

/-- Prepending a layer increments layered circuit depth by `1`. -/
theorem LayeredQCircuit.depth_cons {n : ℕ} (L : QuantumLayer n) (C : LayeredQCircuit n) :
    LayeredQCircuit.depth (L :: C) = C.depth + 1 := rfl

/-- Flattening the empty layered circuit produces the empty gate list. -/
theorem LayeredQCircuit.toCircuit_nil {n : ℕ} :
    LayeredQCircuit.toCircuit ([] : LayeredQCircuit n) = [] := rfl

/-- Flattening a cons layered circuit appends the layer's gates to the tail circuit. -/
theorem LayeredQCircuit.toCircuit_cons {n : ℕ} (L : QuantumLayer n) (C : LayeredQCircuit n) :
    LayeredQCircuit.toCircuit (L :: C) = L.gates ++ C.toCircuit := rfl

/-- The unitary matrix of a layered circuit is the matrix of its flattened gate list. -/
theorem LayeredQCircuit.matrix_eq {n : ℕ} (C : LayeredQCircuit n) :
    C.matrix = Cslib.Quantum.Circuit.matrix C.toCircuit := rfl

/-- The empty layered quantum circuit has identity unitary matrix. -/
theorem LayeredQCircuit.matrix_nil {n : ℕ} :
    LayeredQCircuit.matrix ([] : LayeredQCircuit n) = 1 :=
  Cslib.Quantum.Circuit.matrix_nil

/-- The unitary matrix of `L :: C` factors as `C.matrix * L.gates.matrix`. -/
theorem LayeredQCircuit.matrix_cons {n : ℕ} (L : QuantumLayer n) (C : LayeredQCircuit n) :
    LayeredQCircuit.matrix (L :: C) = C.matrix * Cslib.Quantum.Circuit.matrix L.gates := by
  simp only [matrix, toCircuit, List.flatMap_cons, Cslib.Quantum.Circuit.matrix_append]

/-- The state evaluation of a layered circuit is the evaluation of its flattened gate list. -/
theorem LayeredQCircuit.eval_eq {n : ℕ} (C : LayeredQCircuit n) :
    C.eval = Cslib.Quantum.Circuit.eval C.toCircuit := rfl

/-- Evaluating the empty layered circuit leaves every state unchanged. -/
theorem LayeredQCircuit.eval_nil {n : ℕ} (ψ : Qubits n) :
    LayeredQCircuit.eval ([] : LayeredQCircuit n) ψ = ψ :=
  Cslib.Quantum.Circuit.eval_nil ψ

/-- Coordinate amplitudes of `QNC0Circuit.initState x ψ`. -/
theorem QNC0Circuit.initState_ofLp {n m : ℕ} (x : Fin n → Bool) (ψ : Qubits m)
    (z : Fin (n + m) → Bool) :
    (initState x ψ).ofLp z =
      if ∀ i : Fin n, z (Fin.castAdd m i) = x i then ψ.ofLp (fun j => z (Fin.natAdd n j))
      else 0 := rfl

/-- Output state characterization for a `QNC0Circuit`. -/
theorem QNC0Circuit.outputState_eq {n m : ℕ} (C : QNC0Circuit n m) (x : Fin n → Bool) :
    C.outputState x = C.circuit.eval (initState x C.advice) := rfl

/-- Computational-basis measurement distribution of `QNC0Circuit.channel`. -/
theorem QNC0Circuit.channel_eq_measure {n m : ℕ} (C : QNC0Circuit n m) (x : Fin n → Bool) :
    C.channel x = Cslib.Quantum.measure (C.outputState x) (C.norm_outputState x) := rfl

/-- Underlying circuit of `QNC0Circuit.ofAncillaFree`. -/
theorem QNC0Circuit.ofAncillaFree_circuit {n : ℕ} (C : LayeredQCircuit n) :
    (QNC0Circuit.ofAncillaFree C).circuit = C := rfl

/-- Ancilla advice state of `QNC0Circuit.ofAncillaFree`. -/
theorem QNC0Circuit.ofAncillaFree_advice {n : ℕ} (C : LayeredQCircuit n) :
    (QNC0Circuit.ofAncillaFree C).advice = ket (fun _ : Fin 0 => false) := rfl

/-- Post-composition `channelComp f N x` equals `(N x).map f`. -/
theorem channelComp_eq_map {n N : ℕ} (f : (Fin N → Bool) → Bool) (M : BoolChannel n N)
    (x : Fin n → Bool) :
    channelComp f M x = (M x).map f := rfl

/-- Finite-sum formula for `pmfExpect`. -/
theorem pmfExpect_eq_sum {α : Type*} [Fintype α] (μ : PMF α) (g : α → ℝ) :
    pmfExpect μ g = ∑ a : α, (μ a).toReal * g a := rfl

/-- `pmfSignExpect μ` is the expectation of `signVal` under `μ`. -/
theorem pmfSignExpect_eq_expect (μ : PMF Bool) :
    pmfSignExpect μ = pmfExpect μ signVal := rfl

/-- Parity correlation formula for `channelParityCorr`. -/
theorem channelParityCorr_eq_expect {n N : ℕ} (f : (Fin N → Bool) → Bool) (M : BoolChannel n N) :
    channelParityCorr f M =
      𝔼 x : Fin n → Bool, pmfSignExpect (channelComp f M x) * signVal (parity n x) := rfl

/-- Matrix entry of the von Neumann diagonal observable `vonNeumannObs f`. -/
theorem vonNeumannObs_apply {n : ℕ} (f : (Fin n → Bool) → ℝ) (x y : Fin n → Bool) :
    vonNeumannObs f x y = if x = y then (f x : ℂ) else 0 :=
  Matrix.diagonal_apply (fun z => (f z : ℂ)) x y

/-- Matrix entry of the Pauli-`Z` tensor observable `pauliZ S`. -/
theorem pauliZ_apply {n : ℕ} (S : Finset (Fin n)) (x y : Fin n → Bool) :
    pauliZ S x y = if x = y then chi ℂ S x else 0 :=
  Matrix.diagonal_apply (fun z => chi ℂ S z) x y

/-- Matrix entry of the computational-basis projector `ketBra x`. -/
theorem ketBra_apply {ι : Type*} [DecidableEq ι] (x y z : ι) :
    ketBra x y z = if x = y ∧ x = z then 1 else 0 :=
  Matrix.single_apply x x 1 y z

/-- Trace formula for `obsExpect M ρ`. -/
theorem obsExpect_eq_trace {ι : Type*} [Fintype ι] (M ρ : Matrix ι ι ℂ) :
    obsExpect M ρ = (M * ρ).trace := rfl

/-- Unitary observable expectation formula on computational basis state `|x⟩`. -/
theorem unitaryObsExpect_eq {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ)
    (f : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    unitaryObsExpect U f x =
      (obsExpect ((U : Matrix _ _ ℂ)ᴴ * vonNeumannObs f * (U : Matrix _ _ ℂ)) (ketBra x)).re := rfl

/-- Parity correlation formula for `unitaryParityCorr`. -/
theorem unitaryParityCorr_eq_expect {n : ℕ} (U : unitaryGroup (Fin n → Bool) ℂ)
    (f : (Fin n → Bool) → ℝ) :
    unitaryParityCorr U f =
      𝔼 x : Fin n → Bool, unitaryObsExpect U f x * chi ℝ Finset.univ x := rfl

/-- Sum formula for the `k`-th Fourier tail `fourierTail`. -/
theorem fourierTail_eq_sum {n : ℕ} (k : ℕ) (f : (Fin n → Bool) → ℝ) :
    fourierTail k f = ∑ S : Finset (Fin n) with k ≤ S.card, fourierCoeff f S ^ 2 := rfl

/-- Sum formula for the real-threshold Fourier tail `fourierTailReal`. -/
theorem fourierTailReal_eq_sum {n : ℕ} (r : ℝ) (f : (Fin n → Bool) → ℝ) :
    fourierTailReal r f =
      ∑ S : Finset (Fin n) with r ≤ (S.card : ℝ), fourierCoeff f S ^ 2 := rfl

/-- Sum-of-arities formula for `wireSize`. -/
theorem wireSize_eq_sum {n g : ℕ}
    (C : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.Unbounded.signature n g) :
    wireSize C = ∑ k : Fin C.size, (C.program.lines k).op.arity := rfl

/-- Entry formula for `VarNonlocalChannel.jointEffect`. -/
theorem VarNonlocalChannel.jointEffect_apply {n : ℕ} {k : Fin n → ℕ} {mRef : ℕ}
    (N : VarNonlocalChannel n k mRef) (x : Fin n → Bool)
    (y : ∀ i, Fin (k i) → Bool) (yRef : Fin mRef → Bool)
    (p q : (∀ i, N.ι i) × N.ιRef) :
    N.jointEffect x y yRef p q =
      (∏ i : Fin n, (N.povm i (x i)).effect (y i) (p.1 i) (q.1 i)) *
        N.refPovm.effect yRef p.2 q.2 := rfl

/-- Probability mass formula for `VarNonlocalChannel.jointPMF`. -/
theorem VarNonlocalChannel.jointPMF_apply {n : ℕ} {k : Fin n → ℕ} {mRef : ℕ}
    (N : VarNonlocalChannel n k mRef) (x : Fin n → Bool)
    (yr : (∀ i, Fin (k i) → Bool) × (Fin mRef → Bool)) :
    N.jointPMF x yr = ENNReal.ofReal (N.jointProb x yr.1 yr.2) :=
  PMF.ofFintype_apply _ yr

/-- Map formula for `VarNonlocalChannel.flatChannel`. -/
theorem VarNonlocalChannel.flatChannel_eq_map {n : ℕ} {k : Fin n → ℕ} {mRef Nout : ℕ}
    (N : VarNonlocalChannel n k mRef)
    (e : ((Σ i : Fin n, Fin (k i)) ⊕ Fin mRef) ≃ Fin Nout) (x : Fin n → Bool) :
    N.flatChannel e x = (N.jointPMF x).map fun yr idx =>
      match e.symm idx with
      | Sum.inl ⟨i, j⟩ => yr.1 i j
      | Sum.inr r => yr.2 r := rfl

/-- `NonlocalChannel.toBoolChannel` equals `flatChannel (fixedBlockEquiv n k m)`. -/
theorem NonlocalChannel.toBoolChannel_eq {n k m : ℕ} (N : NonlocalChannel n k m) :
    N.toBoolChannel = N.flatChannel (fixedBlockEquiv n k m) := rfl

/-- Expectation formula for `parityGameWinProb`. -/
theorem parityGameWinProb_eq_expect {n k m : ℕ}
    (f : (Fin (n * k + m) → Bool) → Bool) (N : NonlocalChannel n k m) :
    parityGameWinProb f N =
      𝔼 x : Fin n → Bool, (channelComp f N.toBoolChannel x (parity n x)).toReal := rfl

/-- Expectation formula for `varParityGameWinProb`. -/
theorem varParityGameWinProb_eq_expect {n Nout : ℕ} {k : Fin n → ℕ} {mRef : ℕ}
    (f : (Fin Nout → Bool) → Bool) (N : VarNonlocalChannel n k mRef)
    (e : ((Σ i : Fin n, Fin (k i)) ⊕ Fin mRef) ≃ Fin Nout) :
    varParityGameWinProb f N e =
      𝔼 x : Fin n → Bool, (channelComp f (N.flatChannel e) x (parity n x)).toReal := rfl

/-- Map formula for `marginalPMF`. -/
theorem marginalPMF_eq_map {N : ℕ} (μ : PMF (Fin N → Bool)) (T : Finset (Fin N)) :
    marginalPMF μ T = μ.map fun z j => z j.1 := rfl

/-- Marginal formula for `reducedChannel`. -/
theorem reducedChannel_eq_marginal {n N : ℕ} (ch : BoolChannel n N) (T : Finset (Fin N))
    (x : Fin n → Bool) :
    reducedChannel ch T x = marginalPMF (ch x) T := rfl

/-- Membership characterization for `lightconePreimage`. -/
theorem mem_lightconePreimage {n N : ℕ} (B : Fin N → Option (Fin n)) (S : Finset (Fin n))
    (j : Fin N) :
    j ∈ lightconePreimage B S ↔ ∀ i, B j = some i → i ∈ S := by
  simp only [lightconePreimage, Finset.mem_filter, Finset.mem_univ, true_and]
  cases B j with
  | none => simp
  | some k => simp

/-- Probability mass formula for `condChannel`. -/
theorem condChannel_apply {n N : ℕ} (ch : BoolChannel n N) (x : Fin n → Bool)
    (J : Finset (Fin N)) (Y : J → Bool) (hY : Y ∈ (reducedChannel ch J x).support)
    (z : Fin N → Bool) :
    condChannel ch x J Y hY z =
      if (fun j : J => z j.1) = Y then ch x z / reducedChannel ch J x Y else 0 :=
  PMF.ofFintype_apply _ z

/-- Marginal formula for `reducedCondChannel`. -/
theorem reducedCondChannel_eq_marginal {n N : ℕ} (ch : BoolChannel n N)
    (T J : Finset (Fin N)) (x : Fin n → Bool) (Y : J → Bool)
    (hY : Y ∈ (reducedChannel ch J x).support) :
    reducedCondChannel ch T J x Y hY = marginalPMF (condChannel ch x J Y hY) T := rfl

/-- Characterization of `FooledByKIndist`. -/
theorem fooledByKIndist_iff {n : ℕ} (k : ℕ) (ε : ℝ) (f : BooleanFunction n) :
    FooledByKIndist k ε f ↔
      ∀ μ ν : PMF (Fin n → Bool), KIndistinguishable k μ ν →
        |(μ.map f true).toReal - (ν.map f true).toReal| ≤ ε := Iff.rfl

/-- Evaluation formula for `restrictFun`. -/
theorem restrictFun_apply {N n : ℕ} (f : BooleanFunction N) (e : Fin n ↪ Fin N)
    (a : Fin N → Bool) (z : Fin n → Bool) :
    restrictFun f e a z =
      f (fun j =>
        match (List.finRange n).find? (fun i : Fin n => e i == j) with
        | some i => z i
        | none => a j) := rfl

/-- `approxDeg f` equals `approxDegree (1 / 3) f`. -/
theorem approxDeg_eq {n : ℕ} (f : BooleanFunction n) :
    approxDeg f = Cslib.QueryComplexity.approxDegree (1 / 3 : ℝ≥0) f := rfl

/-- Value of `blockIndex j`. -/
theorem blockIndex_val {m k : ℕ} (j : Fin (m * k)) :
    (blockIndex (m := m) (k := k) j).val = j.val / k := rfl

/-- Image-cardinality formula for `blockCard`. -/
theorem blockCard_eq_card_image {ι : Type*} {m : ℕ} (blk : ι → Fin m) (S : Finset ι) :
    blockCard blk S = (S.image blk).card := rfl

end Papers.arxiv_2311_13679

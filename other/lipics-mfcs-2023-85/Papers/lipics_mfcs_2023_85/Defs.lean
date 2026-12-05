module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kei Uchizawa and Haruki Abe, "Exponential
   Lower Bounds for Threshold Circuits of Sub-Linear Depth and Energy", lipics-mfcs-2023-85, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2023.85. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Basic
public import Cslib.Computability.Circuit.Depth
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Activity
public import CslibFrontier.Computability.Communication.Functions
public import CslibFrontier.Computability.Communication.Rank
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Computability.Circuit.Basic
import CslibFrontier.Computability.Circuit.Depth
import CslibFrontier.Computability.Circuit.Program
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Tactic.Linarith

/-!
# Definitions for Threshold Circuits of Sub-Linear Depth and Energy

Core mathematical definitions from Section 2 and Section 4.1 of Kei Uchizawa and Haruki Abe,
"Exponential Lower Bounds for Threshold Circuits of Sub-Linear Depth and Energy"
(LIPIcs MFCS 2023, `doi:10.4230/LIPIcs.MFCS.2023.85`), built directly on canonical upstream
`Cslib.Circuits.Circuit`, `Cslib.Circuits.Boolean.WeightedThreshold`, and
`Cslib.Communication.communicationMatrix` carriers.

## Main definitions

* `inputSplit`, `combineInputs`: canonical split of `2 * n` Boolean inputs into `x` and `y` halves.
* `HasIntWeightsLe`, `thresholdCircuitOutput`, `circuitCommMatrix`: integer-weight threshold
  circuits, their induced `2n`-variable Boolean functions, and communication matrices.
* `coincidenceDetection`, `equalityFun`, `kDisjointnessMatrix`: the Boolean functions `CD_n`,
  `EQ_n`, and the communication matrix of `k`-disjointness `DISJ_{n, k}`.
* `ThresholdGate`, `NeuralSet`, `PiecewiseDecomp`: selective neural sets and `z`-piecewise
  decompositions from Section 4.1.
* `HasSilentRange`, `IsBitwidthDiscretizer`, `DiscretizedOp`, `DiscretizedCircuit`: discretized
  activation functions with silent range and discretized circuits from Section 2.1.2.
-/

public section

namespace Papers.lipics_mfcs_2023_85

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Finset

/-! ### Input Splitting -/

/-- Canonical equivalence splitting `2 * n` input indices into Alice's `n` variables `x` and
Bob's `n` variables `y`. -/
@[expose] def inputSplit (n : ℕ) : Fin (2 * n) ≃ Fin n ⊕ Fin n :=
  (finCongr (two_mul n)).trans finSumFinEquiv.symm

/-- Combine two `n`-bit assignments `a` and `b` into a `2n`-bit input assignment `(a, b)`. -/
@[expose] def combineInputs {n : ℕ} (a b : BitString n) : BitString (2 * n) :=
  Sum.elim a b ∘ inputSplit n

/-- Pointwise evaluation of `combineInputs`. -/
theorem combineInputs_apply {n : ℕ} (a b : BitString n) (i : Fin (2 * n)) :
    combineInputs a b i = Sum.elim a b (inputSplit n i) :=
  rfl

@[simp]
theorem combineInputs_inl {n : ℕ} (a b : BitString n) (i : Fin n) :
    combineInputs a b ((inputSplit n).symm (.inl i)) = a i := by
  simp [combineInputs]

@[simp]
theorem combineInputs_inr {n : ℕ} (a b : BitString n) (i : Fin n) :
    combineInputs a b ((inputSplit n).symm (.inr i)) = b i := by
  simp [combineInputs]

/-- Any sum over `Fin (2 * n)` splits into a sum over the `x`-inputs and a sum over the
`y`-inputs via `inputSplit n`. -/
theorem sum_fin_two_mul {M : Type*} [AddCommMonoid M] {n : ℕ} (f : Fin (2 * n) → M) :
    ∑ i : Fin (2 * n), f i =
      (∑ i : Fin n, f ((inputSplit n).symm (.inl i))) +
      (∑ i : Fin n, f ((inputSplit n).symm (.inr i))) := by
  rw [← (inputSplit n).symm.sum_comp, Fintype.sum_sum_type]

/-! ### Integer-Weight Threshold Circuits -/

/-- A weighted threshold program has integer weights bounded in absolute value by `w` when every
aggregated input weight and gate-to-gate weight is an integer `k` with `|k| ≤ w`. -/
def HasIntWeightsLe {m g : ℕ} (p : Program WeightedThreshold.signature m g) (w : ℕ) : Prop :=
  (∀ (gate : Fin g) (i : Fin m),
      ∃ k : ℤ, k.natAbs ≤ w ∧ WeightedThreshold.inputWeight p gate i = (k : ℝ)) ∧
    (∀ (gate prior : Fin g),
      ∃ k : ℤ, k.natAbs ≤ w ∧ WeightedThreshold.gateWeight p gate prior = (k : ℝ))

/-- Characterization of `HasIntWeightsLe` in terms of input and gate weights. -/
theorem hasIntWeightsLe_iff {m g w : ℕ} {p : Program WeightedThreshold.signature m g} :
    HasIntWeightsLe p w ↔
      (∀ (gate : Fin g) (i : Fin m),
        ∃ k : ℤ, k.natAbs ≤ w ∧ WeightedThreshold.inputWeight p gate i = (k : ℝ)) ∧
      (∀ (gate prior : Fin g),
        ∃ k : ℤ, k.natAbs ≤ w ∧ WeightedThreshold.gateWeight p gate prior = (k : ℝ)) := by
  rfl

/-- Extract an integer representative for an aggregated input weight. -/
theorem HasIntWeightsLe.inputWeight_int {m g w : ℕ} {p : Program WeightedThreshold.signature m g}
    (hp : HasIntWeightsLe p w) (gate : Fin g) (i : Fin m) :
    ∃ k : ℤ, k.natAbs ≤ w ∧ WeightedThreshold.inputWeight p gate i = (k : ℝ) :=
  hp.1 gate i

/-- Extract an integer representative for an aggregated gate-to-gate weight. -/
theorem HasIntWeightsLe.gateWeight_int {m g w : ℕ} {p : Program WeightedThreshold.signature m g}
    (hp : HasIntWeightsLe p w) (gate prior : Fin g) :
    ∃ k : ℤ, k.natAbs ≤ w ∧ WeightedThreshold.gateWeight p gate prior = (k : ℝ) :=
  hp.2 gate prior

/-- Monotonicity of `HasIntWeightsLe` in the weight bound `w`. -/
theorem HasIntWeightsLe.mono {m g w₁ w₂ : ℕ} {p : Program WeightedThreshold.signature m g}
    (hp : HasIntWeightsLe p w₁) (hw : w₁ ≤ w₂) : HasIntWeightsLe p w₂ :=
  ⟨fun gate i ↦ let ⟨k, hk, h⟩ := hp.1 gate i; ⟨k, hk.trans hw, h⟩,
   fun gate prior ↦ let ⟨k, hk, h⟩ := hp.2 gate prior; ⟨k, hk.trans hw, h⟩⟩

/-- When the integer weight bound is `0`, every aggregated input and gate weight vanishes. -/
theorem HasIntWeightsLe.eq_zero {m g : ℕ} {p : Program WeightedThreshold.signature m g}
    (hp : HasIntWeightsLe p 0) :
    (∀ gate i, WeightedThreshold.inputWeight p gate i = 0) ∧
      (∀ gate prior, WeightedThreshold.gateWeight p gate prior = 0) := by
  refine ⟨fun gate i ↦ ?_, fun gate prior ↦ ?_⟩
  · obtain ⟨k, hk, h⟩ := hp.1 gate i
    have hk0 : k = 0 := Int.natAbs_eq_zero.mp (Nat.le_zero.mp hk)
    simp [h, hk0]
  · obtain ⟨k, hk, h⟩ := hp.2 gate prior
    have hk0 : k = 0 := Int.natAbs_eq_zero.mp (Nat.le_zero.mp hk)
    simp [h, hk0]

/-- A threshold program with weight bound `0` evaluates identically on all Boolean inputs. -/
theorem eval_eq_of_hasIntWeightsLe_zero {m g : ℕ} {p : Program WeightedThreshold.signature m g}
    (hp : HasIntWeightsLe p 0) (x y : BitString m) :
    p.eval WeightedThreshold.interpretation x = p.eval WeightedThreshold.interpretation y := by
  obtain ⟨hin, hgate⟩ := hp.eq_zero
  funext k
  rw [WeightedThreshold.eval_gate_eq, WeightedThreshold.eval_gate_eq]
  simp [hin, hgate]

/-- The `2n`-variable Boolean function computed by a single-output weighted threshold circuit. -/
@[expose] noncomputable def thresholdCircuitOutput {n : ℕ}
    (c : Circuit WeightedThreshold.signature (2 * n) 1) (a b : BitString n) : Bool :=
  c.eval WeightedThreshold.interpretation (combineInputs a b) 0

/-- The communication matrix of a single-output weighted threshold circuit over a ring `K`. -/
@[expose] noncomputable def circuitCommMatrix (K : Type*) [Zero K] [One K] {n : ℕ}
    (c : Circuit WeightedThreshold.signature (2 * n) 1) :
    Matrix (BitString n) (BitString n) K :=
  Communication.communicationMatrix K (thresholdCircuitOutput c)

/-- Output of a single-output threshold circuit whose output wire is an internal gate `g`. -/
theorem thresholdCircuitOutput_eq_gate {n : ℕ}
    {c : Circuit WeightedThreshold.signature (2 * n) 1} {g : Fin c.size}
    (h : c.outputs 0 = .gate g) (a b : BitString n) :
    thresholdCircuitOutput c a b =
      c.program.eval WeightedThreshold.interpretation (combineInputs a b) g := by
  rw [thresholdCircuitOutput, Circuit.eval_of_output_eq_gate h]

/-- Output of a single-output threshold circuit whose output wire is an input wire `i`. -/
theorem thresholdCircuitOutput_eq_input {n : ℕ}
    {c : Circuit WeightedThreshold.signature (2 * n) 1} {i : Fin (2 * n)}
    (h : c.outputs 0 = .input i) (a b : BitString n) :
    thresholdCircuitOutput c a b = combineInputs a b i := by
  change c.program.trace WeightedThreshold.interpretation (combineInputs a b) (c.outputs 0) =
    combineInputs a b i
  rw [h, Program.trace_input]

/-- Entry evaluation of `circuitCommMatrix`. -/
theorem circuitCommMatrix_apply (K : Type*) [Zero K] [One K] {n : ℕ}
    (c : Circuit WeightedThreshold.signature (2 * n) 1) (a b : BitString n) :
    circuitCommMatrix K c a b = if thresholdCircuitOutput c a b then 1 else 0 := by
  simp [circuitCommMatrix]

/-- Depth of a single-output circuit whose output wire is an internal gate `g`. -/
theorem circuit_depth_eq_of_output_eq_gate {σ : Signature} {m : ℕ} (c : Circuit σ m 1)
    {g : Fin c.size} (h : c.outputs 0 = .gate g) : c.depth = c.program.depths g := by
  rw [← Circuit.depthWith_one, Circuit.depthWith_eq_sup,
    show (Finset.univ : Finset (Fin 1)) = {0} from rfl, Finset.sup_singleton,
    h, Program.wireDepthsWith_gateWire, Program.depthsWith_one]

/-- Depth of a single-output circuit whose output wire is an input wire `i` is `0`. -/
theorem circuit_depth_eq_zero_of_output_eq_input {σ : Signature} {m : ℕ} (c : Circuit σ m 1)
    {i : Fin m} (h : c.outputs 0 = .input i) : c.depth = 0 := by
  rw [← Circuit.depthWith_one, Circuit.depthWith_eq_sup,
    show (Finset.univ : Finset (Fin 1)) = {0} from rfl, Finset.sup_singleton,
    h, Program.wireDepthsWith_input]

/-- Any gate referenced by the output wire of a single-output circuit has depth at most
`c.depth`. -/
theorem program_depths_le_circuit_depth_of_output_eq_gate {σ : Signature} {m : ℕ}
    (c : Circuit σ m 1) {g : Fin c.size} (h : c.outputs 0 = .gate g) :
    c.program.depths g ≤ c.depth := by
  have h1 := Circuit.wireDepthsWith_outputs_le_depthWith (1 : σ.Op → ℕ) c 0
  rw [h, Program.wireDepthsWith_gateWire, Program.depthsWith_one, Circuit.depthWith_one] at h1
  exact h1

/-- A threshold circuit `c` computes a `2n`-variable Boolean function `f` when its output agrees
with `f` on every input pair `(a, b)`. -/
def ComputesTwoPart {n : ℕ} (c : Circuit WeightedThreshold.signature (2 * n) 1)
    (f : BitString n → BitString n → Bool) : Prop :=
  ∀ a b, thresholdCircuitOutput c a b = f a b

/-- Characterization of `ComputesTwoPart`. -/
theorem computesTwoPart_iff {n : ℕ} {c : Circuit WeightedThreshold.signature (2 * n) 1}
    {f : BitString n → BitString n → Bool} :
    ComputesTwoPart c f ↔ ∀ a b, thresholdCircuitOutput c a b = f a b := by
  rfl

/-- Evaluation of a circuit computing `f` agrees with `f`. -/
theorem ComputesTwoPart.apply {n : ℕ} {c : Circuit WeightedThreshold.signature (2 * n) 1}
    {f : BitString n → BitString n → Bool} (h : ComputesTwoPart c f) (a b : BitString n) :
    thresholdCircuitOutput c a b = f a b :=
  h a b

/-- If a threshold circuit computes `f`, its communication matrix equals that of `f`. -/
theorem circuitCommMatrix_eq_of_computes {K : Type*} [Zero K] [One K] {n : ℕ}
    {c : Circuit WeightedThreshold.signature (2 * n) 1}
    {f : BitString n → BitString n → Bool} (h : ComputesTwoPart c f) :
    circuitCommMatrix K c = Communication.communicationMatrix K f := by
  ext a b
  simp [circuitCommMatrix, h a b]

/-! ### Benchmark Boolean Functions (`DISJ_{n, k}`, `CD_n`, `EQ_n`) -/

/-- The coincidence detection function `CD_n(x, y) = ⋁_{i=1}^n (x_i ∧ y_i)`, complement of
disjointness. -/
def coincidenceDetection (n : ℕ) (x y : BitString n) : Bool :=
  !Communication.disjointness x y

/-- `CD_n` is the pointwise Boolean negation of `disjointness`. -/
theorem coincidenceDetection_eq_not_disjointness {n : ℕ} (x y : BitString n) :
    coincidenceDetection n x y = !Communication.disjointness x y := by
  rfl

/-- Characterization of `coincidenceDetection` in terms of a common `true` coordinate. -/
theorem coincidenceDetection_eq_true_iff {n : ℕ} (x y : BitString n) :
    coincidenceDetection n x y = true ↔ ∃ i : Fin n, x i = true ∧ y i = true := by
  simp [coincidenceDetection, Communication.disjointness]

/-- On the all-zero `x` input, `coincidenceDetection` always outputs `false`. -/
@[simp]
theorem coincidenceDetection_false_left {n : ℕ} (y : BitString n) :
    coincidenceDetection n (fun _ ↦ false) y = false := by
  simp [coincidenceDetection, Communication.disjointness]

/-- On the all-zero `y` input, `coincidenceDetection` always outputs `false`. -/
@[simp]
theorem coincidenceDetection_false_right {n : ℕ} (x : BitString n) :
    coincidenceDetection n x (fun _ ↦ false) = false := by
  simp [coincidenceDetection, Communication.disjointness]

/-- The equality function `EQ_n(x, y) = ⋀_{i=1}^n ¬(x_i ⊕ y_i)`, directly recalling
`Cslib.Communication.equality`. -/
@[expose] def equalityFun (n : ℕ) (x y : BitString n) : Bool :=
  Communication.equality x y

/-- Characterization of `equalityFun` as equality of bit strings. -/
theorem equalityFun_eq_true_iff {n : ℕ} (x y : BitString n) :
    equalityFun n x y = true ↔ x = y := by
  simp [equalityFun, Communication.equality]

/-- Decidable evaluation formula for `equalityFun`. -/
theorem equalityFun_eq_decide {n : ℕ} (x y : BitString n) :
    equalityFun n x y = decide (x = y) := by
  rw [Bool.eq_iff_iff, equalityFun_eq_true_iff, decide_eq_true_iff]

/-- The subset `Z_k = {a ∈ {0, 1}^n | weight a ≤ k}` of Hamming-weight-bounded `n`-bit strings. -/
abbrev BoundedWeightBits (n k : ℕ) : Type :=
  { a : BitString n // BitString.weight a ≤ k }

/-- The communication matrix of `k`-disjointness `DISJ_{n, k}` over `Z_k × Z_k`. -/
def kDisjointnessMatrix (K : Type*) [Zero K] [One K] (n k : ℕ) :
    Matrix (BoundedWeightBits n k) (BoundedWeightBits n k) K :=
  Communication.communicationMatrix K fun a b ↦ Communication.disjointness a.1 b.1

@[simp]
theorem kDisjointnessMatrix_apply (K : Type*) [Zero K] [One K] (n k : ℕ)
    (a b : BoundedWeightBits n k) :
    kDisjointnessMatrix K n k a b =
      if Communication.disjointness a.1 b.1 then 1 else 0 := by
  rfl

/-! ### Selective Neural Sets and Piecewise Functions (Section 4.1) -/

/-- A single integer-weight threshold gate on `m` Boolean variables with real threshold `threshold`.
The gate outputs `true` iff `threshold ≤ ∑ i, weight i * (x i).toNat`. -/
@[ext]
structure ThresholdGate (m : ℕ) where
  /-- Integer weight on each input variable. -/
  weight : Fin m → ℤ
  /-- Firing threshold. -/
  threshold : ℝ

/-- Evaluate a `ThresholdGate` on a Boolean assignment. -/
noncomputable def ThresholdGate.eval {m : ℕ} (g : ThresholdGate m) (x : BitString m) : Bool :=
  decide (g.threshold ≤ ∑ i : Fin m, (g.weight i : ℝ) * (x i).toNat)

/-- Characterization of `ThresholdGate.eval`. -/
theorem ThresholdGate.eval_eq {m : ℕ} (g : ThresholdGate m) (x : BitString m) :
    g.eval x = decide (g.threshold ≤ ∑ i : Fin m, (g.weight i : ℝ) * (x i).toNat) := by
  rfl

/-- The maximum absolute weight of a `ThresholdGate`. -/
def ThresholdGate.maxWeight {m : ℕ} (g : ThresholdGate m) : ℕ :=
  Finset.univ.sup fun i ↦ (g.weight i).natAbs

/-- Characterization of `ThresholdGate.maxWeight ≤ w`. -/
theorem ThresholdGate.maxWeight_le_iff {m w : ℕ} {g : ThresholdGate m} :
    g.maxWeight ≤ w ↔ ∀ i : Fin m, (g.weight i).natAbs ≤ w := by
  simp [ThresholdGate.maxWeight, Finset.sup_le_iff]

/-- A neural set of `size` threshold gates sharing `m` Boolean input variables. -/
structure NeuralSet (m : ℕ) where
  /-- Number of gates in the neural set. -/
  size : ℕ
  /-- Indexed family of threshold gates. -/
  gates : Fin size → ThresholdGate m

/-- The weight of a neural set is the maximum weight among its gates. -/
def NeuralSet.maxWeight {m : ℕ} (S : NeuralSet m) : ℕ :=
  Finset.univ.sup fun j ↦ (S.gates j).maxWeight

/-- Characterization of `NeuralSet.maxWeight ≤ w`. -/
theorem NeuralSet.maxWeight_le_iff {m w : ℕ} {S : NeuralSet m} :
    S.maxWeight ≤ w ↔ ∀ j : Fin S.size, (S.gates j).maxWeight ≤ w := by
  simp [NeuralSet.maxWeight, Finset.sup_le_iff]

/-- The number of gates in a neural set that output `true` on input `x`. -/
noncomputable def NeuralSet.activeCount {m : ℕ} (S : NeuralSet m) (x : BitString m) : ℕ :=
  (Finset.univ.filter fun j : Fin S.size ↦ (S.gates j).eval x = true).card

/-- Characterization of `NeuralSet.activeCount`. -/
theorem NeuralSet.activeCount_eq {m : ℕ} (S : NeuralSet m) (x : BitString m) :
    S.activeCount x = (Finset.univ.filter fun j : Fin S.size ↦ (S.gates j).eval x = true).card := by
  rfl

/-- A neural set is *selective* if at most one of its gates outputs `true` on any input. -/
def NeuralSet.IsSelective {m : ℕ} (S : NeuralSet m) : Prop :=
  ∀ x : BitString m, S.activeCount x ≤ 1

/-- A neural set *selectively computes* a Boolean function `f` if on `f⁻¹(0)` no gate outputs
`true` and on `f⁻¹(1)` exactly one gate outputs `true`. -/
def NeuralSet.SelectivelyComputes {m : ℕ} (S : NeuralSet m) (f : BitString m → Bool) : Prop :=
  ∀ x : BitString m, S.activeCount x = (f x).toNat

/-- Characterization of `NeuralSet.SelectivelyComputes`. -/
theorem NeuralSet.selectivelyComputes_iff {m : ℕ} {S : NeuralSet m} {f : BitString m → Bool} :
    S.SelectivelyComputes f ↔ ∀ x : BitString m, S.activeCount x = (f x).toNat := by
  rfl

/-- Any neural set selectively computing `f` is automatically selective. -/
theorem NeuralSet.SelectivelyComputes.isSelective {m : ℕ} {S : NeuralSet m}
    {f : BitString m → Bool} (h : S.SelectivelyComputes f) : S.IsSelective := fun x ↦ by
  rw [h x]
  cases f x <;> decide

/-- A `z`-piecewise decomposition of a `2n`-variable Boolean function `f` into `z` functions
`pieces j` supported on pairwise disjoint blocks `blocks j` partitioning `Fin n` with
`|blocks j| ≤ ⌈n / z⌉` (Section 4.1). -/
structure PiecewiseDecomp (n z : ℕ) (f : BitString n → BitString n → Bool) where
  /-- Coordinate block fed into the `j`-th piece. -/
  blocks : Fin z → Finset (Fin n)
  /-- The `j`-th component Boolean function. -/
  pieces : Fin z → BitString n → BitString n → Bool
  /-- Blocks are pairwise disjoint. -/
  disjoint : Pairwise fun j k ↦ Disjoint (blocks j) (blocks k)
  /-- Blocks cover all `n` coordinate pairs. -/
  cover : Finset.univ.biUnion blocks = Finset.univ
  /-- Each block has size at most `⌈n / z⌉`. -/
  card_le : ∀ j, (blocks j).card ≤ (n + z - 1) / z
  /-- Each piece depends only on the variables in its block. -/
  dependsOn : ∀ j x₁ y₁ x₂ y₂,
    (∀ i ∈ blocks j, x₁ i = x₂ i ∧ y₁ i = y₂ i) → pieces j x₁ y₁ = pieces j x₂ y₂
  /-- Whether `f` is the disjunction (`false`) or negated disjunction (`true`) of the pieces. -/
  negated : Bool
  /-- Representation of `f` as the (possibly negated) disjunction of the pieces. -/
  eval_eq : ∀ x y, f x y =
    if negated then !(decide (∃ j, pieces j x y = true))
    else decide (∃ j, pieces j x y = true)

/-- A neural set on `2 * n` inputs uses only variables from a block `B ⊆ Fin n`. -/
def NeuralSet.SupportedOnBlock {n : ℕ} (S : NeuralSet (2 * n)) (B : Finset (Fin n)) : Prop :=
  ∀ (k : Fin S.size) (i : Fin n), i ∉ B →
    (S.gates k).weight ((inputSplit n).symm (.inl i)) = 0 ∧
      (S.gates k).weight ((inputSplit n).symm (.inr i)) = 0

/-- Characterization of `NeuralSet.SupportedOnBlock`. -/
theorem NeuralSet.supportedOnBlock_iff {n : ℕ} {S : NeuralSet (2 * n)} {B : Finset (Fin n)} :
    S.SupportedOnBlock B ↔
      ∀ (k : Fin S.size) (i : Fin n), i ∉ B →
        (S.gates k).weight ((inputSplit n).symm (.inl i)) = 0 ∧
          (S.gates k).weight ((inputSplit n).symm (.inr i)) = 0 := by
  rfl

/-! ### Discretized Activation Functions and Discretized Circuits (Section 2.1.2) -/

/-- An activation function `act : ℝ → ℝ` has *silent range* for an interval `I : Set ℝ` if
`I` is an interval (`OrdConnected`) and `act x = 0 ↔ x ∈ I`. -/
def HasSilentRange (act : ℝ → ℝ) (I : Set ℝ) : Prop :=
  I.OrdConnected ∧ ∀ x : ℝ, act x = 0 ↔ x ∈ I

/-- Characterization of `HasSilentRange`. -/
theorem hasSilentRange_iff {act : ℝ → ℝ} {I : Set ℝ} :
    HasSilentRange act I ↔ I.OrdConnected ∧ ∀ x : ℝ, act x = 0 ↔ x ∈ I := by
  rfl

/-- A discretizer `δ : ℝ → ℝ` has bitwidth `b` (with uniform fixed-point grid denominator
`1 ≤ q ≤ 2^b`) if every value `δ r` is of the form `m / q` for an integer `m` with `|m| ≤ 2^b`.
Products of two discretized values then have denominator `q^2` and numerator bounded in absolute
value by `2^(2 * b)`, matching `w = 2^(2b)` in Section 2.1.2. -/
def IsBitwidthDiscretizer (δ : ℝ → ℝ) (b : ℕ) : Prop :=
  ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2 ^ b ∧
    ∀ r : ℝ, ∃ m : ℤ, m.natAbs ≤ 2 ^ b ∧ δ r = (m : ℝ) / (q : ℝ)

/-- Characterization of `IsBitwidthDiscretizer`. -/
theorem isBitwidthDiscretizer_iff {δ : ℝ → ℝ} {b : ℕ} :
    IsBitwidthDiscretizer δ b ↔
      ∃ q : ℕ, 1 ≤ q ∧ q ≤ 2 ^ b ∧
        ∀ r : ℝ, ∃ m : ℤ, m.natAbs ≤ 2 ^ b ∧ δ r = (m : ℝ) / (q : ℝ) := by
  rfl

/-- An internal gate operation in a discretized circuit with real weights and threshold. -/
structure DiscretizedOp where
  /-- Number of input slots. -/
  arity : ℕ
  /-- Real weight on each input slot. -/
  weight : Fin arity → ℝ
  /-- Real firing threshold. -/
  threshold : ℝ

/-- Circuit signature for discretized internal gates. -/
abbrev discretizedSignature : Signature :=
  ⟨DiscretizedOp, DiscretizedOp.arity⟩

/-- Real-valued interpretation of discretized gates under activation `act : ℝ → ℝ`. -/
def discretizedInterpretation (act : ℝ → ℝ) : Interpretation discretizedSignature ℝ :=
  fun op x ↦ act ((∑ a, op.weight a * x a) - op.threshold)

/-- A discretized `(δ ∘ φ)`-circuit on `2n` Boolean inputs: internal gates compute `δ ∘ φ`, while
the unique top output gate `g^{clf}` is a linear threshold classifier (Section 2.1.2). -/
structure DiscretizedCircuit (n : ℕ) where
  /-- Number of internal discretized gates (excluding the top threshold classifier `g^{clf}`). -/
  internalSize : ℕ
  /-- Straight-line program of internal discretized gates. -/
  internal : Program discretizedSignature (2 * n) internalSize
  /-- Classifier weights on the `2n` Boolean inputs. -/
  clfInputWeight : Fin (2 * n) → ℝ
  /-- Classifier weights on the internal gate outputs. -/
  clfGateWeight : Fin internalSize → ℝ
  /-- Classifier threshold. -/
  clfThreshold : ℝ

/-- Total size (number of gates, including `g^{clf}`) of a discretized circuit. -/
@[expose] def DiscretizedCircuit.size {n : ℕ} (C : DiscretizedCircuit n) : ℕ :=
  C.internalSize + 1

/-- Depth of a discretized circuit: the level of the top classifier `g^{clf}` (at most
`C.internal.depth + 1`). -/
@[expose] def DiscretizedCircuit.depth {n : ℕ} (C : DiscretizedCircuit n) : ℕ :=
  C.internal.depth + 1

/-- Internal gate evaluations of a discretized circuit on Boolean inputs `(a, b)`. -/
def DiscretizedCircuit.evalInternal {n : ℕ} (C : DiscretizedCircuit n) (act : ℝ → ℝ)
    (a b : BitString n) : Fin C.internalSize → ℝ :=
  C.internal.eval (discretizedInterpretation act) fun i ↦ ((combineInputs a b i).toNat : ℝ)

/-- Boolean output of the top linear classifier `g^{clf}` of a discretized circuit. -/
noncomputable def DiscretizedCircuit.eval {n : ℕ} (C : DiscretizedCircuit n) (act : ℝ → ℝ)
    (a b : BitString n) : Bool :=
  decide (C.clfThreshold ≤
    (∑ i : Fin (2 * n), C.clfInputWeight i * ((combineInputs a b i).toNat : ℝ)) +
    (∑ h : Fin C.internalSize, C.clfGateWeight h * C.evalInternal act a b h))

/-- Communication matrix of a discretized circuit over a ring `K`. -/
@[expose] noncomputable def DiscretizedCircuit.commMatrix (K : Type*) [Zero K] [One K] {n : ℕ}
    (C : DiscretizedCircuit n) (act : ℝ → ℝ) : Matrix (BitString n) (BitString n) K :=
  Communication.communicationMatrix K (C.eval act)

/-- Energy of a discretized circuit: the maximum over all input assignments `(a, b)` of the number
of gates (internal gates plus `g^{clf}`) outputting non-zero values (Section 2.1.2). -/
noncomputable def DiscretizedCircuit.energy {n : ℕ} (C : DiscretizedCircuit n)
    (act : ℝ → ℝ) : ℕ :=
  Finset.univ.sup fun ab : BitString n × BitString n ↦
    (Finset.univ.filter fun h : Fin C.internalSize ↦ C.evalInternal act ab.1 ab.2 h ≠ 0).card +
      (C.eval act ab.1 ab.2).toNat

/-- Combined weight of a wire in a discretized gate line, summing over all slots reading it. -/
def discretizedLineWeight {m g : ℕ} (line : Line discretizedSignature m g) (w : Wire m g) : ℝ :=
  ∑ a with line.wires a = w, line.op.weight a

/-- Direct input weight of input `i` in internal gate `gate` of a discretized program. -/
def discretizedInputWeight {m g : ℕ} (p : Program discretizedSignature m g) (gate : Fin g)
    (i : Fin m) : ℝ :=
  discretizedLineWeight (p.lines gate) (.input i)

/-- Formula for `discretizedInputWeight` as a sum over slots reading `.input i`. -/
theorem discretizedInputWeight_eq {m g : ℕ} (p : Program discretizedSignature m g) (gate : Fin g)
    (i : Fin m) :
    discretizedInputWeight p gate i =
      ∑ a with (p.lines gate).wires a = .input i, (p.lines gate).op.weight a := by
  rfl

/-- Weight from prior internal gate `prior` to internal gate `gate` in a discretized program. -/
def discretizedGateWeight {m g : ℕ} (p : Program discretizedSignature m g)
    (gate prior : Fin g) : ℝ :=
  discretizedLineWeight (p.lines gate) (.gate prior)

/-- Formula for `discretizedGateWeight` as a sum over slots reading `.gate prior`. -/
theorem discretizedGateWeight_eq {m g : ℕ} (p : Program discretizedSignature m g)
    (gate prior : Fin g) :
    discretizedGateWeight p gate prior =
      ∑ a with (p.lines gate).wires a = .gate prior, (p.lines gate).op.weight a := by
  rfl

/-- Regrouping argument slots by actual wire preserves the weighted sum of a discretized line. -/
theorem sum_discretizedLineWeight_mul {m g : ℕ} (line : Line discretizedSignature m g)
    (values : Wire m g → ℝ) :
    ∑ a, line.op.weight a * values (line.wires a) =
      ∑ w, discretizedLineWeight line w * values w := by
  rw [← Finset.sum_fiberwise Finset.univ line.wires
    (fun a ↦ line.op.weight a * values (line.wires a))]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [discretizedLineWeight, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [(Finset.mem_filter.mp ha).2]

/-- A gate in a discretized program has zero aggregated weight on itself and on later gates. -/
theorem discretizedGateWeight_eq_zero_of_le {m g : ℕ} (p : Program discretizedSignature m g)
    (gate prior : Fin g) (h : gate ≤ prior) : discretizedGateWeight p gate prior = 0 := by
  unfold discretizedGateWeight discretizedLineWeight
  refine Finset.sum_eq_zero fun a ha ↦ ?_
  exact (not_lt_of_ge h (p.lt_of_lines_wires_eq_gate gate a prior
    (Finset.mem_filter.mp ha).2)).elim

/-- Dense gate evaluation equation for an internal gate of a discretized program. -/
theorem eval_discretizedGate_eq {m g : ℕ} (p : Program discretizedSignature m g)
    (act : ℝ → ℝ) (x : Fin m → ℝ) (gate : Fin g) :
    p.eval (discretizedInterpretation act) x gate =
      act (((∑ i, discretizedInputWeight p gate i * x i) +
            ∑ j, discretizedGateWeight p gate j * p.eval (discretizedInterpretation act) x j) -
            (p.lines gate).op.threshold) := by
  rw [← p.lines_eval (discretizedInterpretation act) x gate]
  change act ((∑ a, (p.lines gate).op.weight a *
    Wire.elim x (p.eval (discretizedInterpretation act) x) ((p.lines gate).wires a)) -
    (p.lines gate).op.threshold) = _
  congr 2
  rw [sum_discretizedLineWeight_mul (p.lines gate)
    (Wire.elim x (p.eval (discretizedInterpretation act) x))]
  rw [← (Wire.equiv m g).symm.sum_comp, Fintype.sum_sum_type]
  rfl

/-- Every aggregated weight and threshold of every internal gate and every weight of `g^{clf}` is
discretized by `δ` (lies in `Set.range δ`). -/
def DiscretizedCircuit.IsDiscretizedBy {n : ℕ} (C : DiscretizedCircuit n)
    (δ : ℝ → ℝ) : Prop :=
  (∀ (g : Fin C.internalSize),
      (∀ i : Fin (2 * n), discretizedInputWeight C.internal g i ∈ Set.range δ) ∧
      (∀ h : Fin C.internalSize, discretizedGateWeight C.internal g h ∈ Set.range δ) ∧
      (C.internal.lines g).op.threshold ∈ Set.range δ) ∧
    (∀ i : Fin (2 * n), C.clfInputWeight i ∈ Set.range δ) ∧
    (∀ h : Fin C.internalSize, C.clfGateWeight h ∈ Set.range δ)

/-- Characterization of `DiscretizedCircuit.IsDiscretizedBy`. -/
theorem DiscretizedCircuit.isDiscretizedBy_iff {n : ℕ} {C : DiscretizedCircuit n} {δ : ℝ → ℝ} :
    C.IsDiscretizedBy δ ↔
      (∀ (g : Fin C.internalSize),
        (∀ i : Fin (2 * n), discretizedInputWeight C.internal g i ∈ Set.range δ) ∧
        (∀ h : Fin C.internalSize, discretizedGateWeight C.internal g h ∈ Set.range δ) ∧
        (C.internal.lines g).op.threshold ∈ Set.range δ) ∧
      (∀ i : Fin (2 * n), C.clfInputWeight i ∈ Set.range δ) ∧
      (∀ h : Fin C.internalSize, C.clfGateWeight h ∈ Set.range δ) := by
  rfl

/-- Total size of a discretized circuit is one more than its internal gate count. -/
theorem DiscretizedCircuit.size_eq_succ {n : ℕ} (C : DiscretizedCircuit n) :
    C.size = C.internalSize + 1 :=
  rfl

/-- Depth of a discretized circuit is one more than the depth of its internal program. -/
theorem DiscretizedCircuit.depth_eq_succ {n : ℕ} (C : DiscretizedCircuit n) :
    C.depth = C.internal.depth + 1 :=
  rfl

/-- Entry evaluation of `DiscretizedCircuit.commMatrix`. -/
theorem DiscretizedCircuit.commMatrix_apply (K : Type*) [Zero K] [One K] {n : ℕ}
    (C : DiscretizedCircuit n) (act : ℝ → ℝ) (a b : BitString n) :
    C.commMatrix K act a b = if C.eval act a b then 1 else 0 := by
  simp [DiscretizedCircuit.commMatrix]

/-- Characterization of `DiscretizedCircuit.evalInternal`. -/
theorem DiscretizedCircuit.evalInternal_eq {n : ℕ} (C : DiscretizedCircuit n) (act : ℝ → ℝ)
    (a b : BitString n) :
    C.evalInternal act a b =
      C.internal.eval (discretizedInterpretation act)
        fun i ↦ ((combineInputs a b i).toNat : ℝ) := by
  rfl

/-- Characterization of `DiscretizedCircuit.eval`. -/
theorem DiscretizedCircuit.eval_eq {n : ℕ} (C : DiscretizedCircuit n) (act : ℝ → ℝ)
    (a b : BitString n) :
    C.eval act a b = decide (C.clfThreshold ≤
      (∑ i : Fin (2 * n), C.clfInputWeight i * ((combineInputs a b i).toNat : ℝ)) +
      (∑ h : Fin C.internalSize, C.clfGateWeight h * C.evalInternal act a b h)) := by
  rfl

/-- Characterization of `DiscretizedCircuit.energy ≤ e`. -/
theorem DiscretizedCircuit.energy_le_iff {n e : ℕ} {C : DiscretizedCircuit n} {act : ℝ → ℝ} :
    C.energy act ≤ e ↔
      ∀ a b : BitString n,
        (Finset.univ.filter fun h : Fin C.internalSize ↦ C.evalInternal act a b h ≠ 0).card +
          (C.eval act a b).toNat ≤ e := by
  simp only [DiscretizedCircuit.energy, Finset.sup_le_iff, Finset.mem_univ, forall_const,
    Prod.forall]

/-- The logistic sigmoid activation function `σ(x) = 1 / (1 + exp (-x))`. -/
noncomputable def sigmoid (x : ℝ) : ℝ :=
  (1 + Real.exp (-x))⁻¹

/-- Evaluation formula for `sigmoid`. -/
theorem sigmoid_eq (x : ℝ) : sigmoid x = (1 + Real.exp (-x))⁻¹ := by
  rfl

/-- The rectified linear unit activation function `ReLU(x) = max 0 x`. -/
def relu (x : ℝ) : ℝ :=
  max 0 x

/-- Evaluation formula for `relu`. -/
theorem relu_eq (x : ℝ) : relu x = max 0 x := by
  rfl

end Papers.lipics_mfcs_2023_85

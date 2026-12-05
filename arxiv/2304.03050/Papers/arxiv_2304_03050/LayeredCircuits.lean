module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Saha, Om Khanna, "Intermediate-qudit
   assisted Improved quantum algorithm for string matching with an Advanced Decomposition of
   Fredkin gate", arXiv:2304.03050, https://arxiv.org/abs/2304.03050. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03050.QuditSpaces
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
import Mathlib.Tactic.FinCases

/-!
# Parallel Layered Intermediate-Qudit Circuits

Defines the elementary gate set (`ElemGate`), placed gates (`PlacedElemGate`), pairwise-disjoint
parallel layers (`Layer`), and layered parallel circuits (`LayeredCircuit`) with exact unitary
matrix semantics (`matrix`, `eval`), true parallel depth (`depth`), exact gate counts
(`gateCount`, `cnotCount`, `ternaryCNOTCount`, `quaternaryCNOTCount`, `tGateCount`), wire-embedding
(`mapWires`), exact uncomputation (`inverse`), and disjoint parallel zipping (`zipDisjoint`).

## Main definitions

* `ElemGate`, `PlacedElemGate`, `Layer`, `LayeredCircuit`: layered qudit circuit model.
* `LayeredCircuit.inverse`, `LayeredCircuit.mapWires`, `LayeredCircuit.zipDisjoint`: circuit
  combinators preserving parallel depth and gate counts.
* `layer2`: single 2-qudit gate layer helper.
-/

public section

namespace Papers.arxiv_2304_03050

open Matrix Finset Cslib.Quantum

/-! ### 3. Elementary gates, parallel layers, and layered circuits -/

/-- Elementary quantum gates in our intermediate-qudit circuit model (including `phaseT` and
`phaseTDag` so `tGateCount = 0` is a nontrivial property). -/
inductive ElemGate (d : ℕ) where
  | pauliX (hd : 2 ≤ d) : ElemGate d
  | hadamard (hd : 2 ≤ d) : ElemGate d
  | phaseT (hd : 2 ≤ d) : ElemGate d
  | phaseTDag (hd : 2 ≤ d) : ElemGate d
  | binaryCNOT (hd : 2 ≤ d) : ElemGate d
  | ternaryCNOT (hd : 3 ≤ d) (ctrl : Fin 3) (op : TernaryOp) : ElemGate d
  | quaternaryCNOT (hd : 4 ≤ d) (ctrl : Fin 4) (op : QuaternaryOp) : ElemGate d

/-- Number of wires acted on by an elementary gate. -/
@[expose]
def ElemGate.arity {d : ℕ} : ElemGate d → ℕ
  | .pauliX _ | .hadamard _ | .phaseT _ | .phaseTDag _ => 1
  | .binaryCNOT _ | .ternaryCNOT _ _ _ | .quaternaryCNOT _ _ _ => 2

@[simp]
theorem ElemGate.arity_pauliX {d : ℕ} (hd : 2 ≤ d) : (ElemGate.pauliX hd).arity = 1 := by rfl
@[simp]
theorem ElemGate.arity_hadamard {d : ℕ} (hd : 2 ≤ d) : (ElemGate.hadamard hd).arity = 1 := by rfl
@[simp]
theorem ElemGate.arity_phaseT {d : ℕ} (hd : 2 ≤ d) : (ElemGate.phaseT hd).arity = 1 := by rfl
@[simp]
theorem ElemGate.arity_phaseTDag {d : ℕ} (hd : 2 ≤ d) : (ElemGate.phaseTDag hd).arity = 1 := by rfl
@[simp]
theorem ElemGate.arity_binaryCNOT {d : ℕ} (hd : 2 ≤ d) :
    (ElemGate.binaryCNOT hd).arity = 2 := by rfl
@[simp]
theorem ElemGate.arity_ternaryCNOT {d : ℕ} (hd : 3 ≤ d) (ctrl : Fin 3) (op : TernaryOp) :
    (ElemGate.ternaryCNOT hd ctrl op).arity = 2 := by rfl
@[simp]
theorem ElemGate.arity_quaternaryCNOT {d : ℕ} (hd : 4 ≤ d) (ctrl : Fin 4) (op : QuaternaryOp) :
    (ElemGate.quaternaryCNOT hd ctrl op).arity = 2 := by rfl

/-- Inverse of an elementary gate, preserving gate type and arity. -/
@[expose]
def ElemGate.inverse {d : ℕ} : ElemGate d → ElemGate d
  | .pauliX hd => .pauliX hd
  | .hadamard hd => .hadamard hd
  | .phaseT hd => .phaseTDag hd
  | .phaseTDag hd => .phaseT hd
  | .binaryCNOT hd => .binaryCNOT hd
  | .ternaryCNOT hd ctrl op => .ternaryCNOT hd ctrl op.inv
  | .quaternaryCNOT hd ctrl op => .quaternaryCNOT hd ctrl op.inv

@[simp]
theorem ElemGate.arity_inverse {d : ℕ} (g : ElemGate d) : g.inverse.arity = g.arity := by
  cases g <;> rfl

/-- Exact unitary matrix of an elementary gate in `QuditGate d g.arity`. -/
noncomputable def ElemGate.toQuditGate {d : ℕ} : (g : ElemGate d) → QuditGate d g.arity
  | .pauliX hd => quditOfPerm (pauliXPerm hd)
  | .hadamard hd => liftQubitGate1 hd Gate.hadamard
  | .phaseT hd => liftQubitGate1 hd Gate.phaseT
  | .phaseTDag hd => liftQubitGate1 hd Gate.phaseT⁻¹
  | .binaryCNOT hd => quditOfPerm (binaryCNOTPerm hd)
  | .ternaryCNOT hd ctrl op => quditOfPerm (ternaryCNOTPerm hd ctrl op)
  | .quaternaryCNOT hd ctrl op => quditOfPerm (quaternaryCNOTPerm hd ctrl op)

/-- Unitary inverse law for `ElemGate.inverse`. -/
theorem ElemGate.toQuditGate_inverse {d : ℕ} (g : ElemGate d) :
    g.inverse.toQuditGate = g.arity_inverse.symm ▸ g.toQuditGate⁻¹ := by
  cases g with
  | pauliX hd =>
    change quditOfPerm (pauliXPerm hd) = (quditOfPerm (pauliXPerm hd))⁻¹
    rw [quditOfPerm_inv, pauliXPerm_inv]
  | hadamard hd =>
    change liftQubitGate1 hd Gate.hadamard = (liftQubitGate1 hd Gate.hadamard)⁻¹
    rw [liftQubitGate1_inv]
    congr 1
    exact (inv_eq_of_mul_eq_one_right Gate.hadamard_mul_self).symm
  | phaseT hd =>
    change liftQubitGate1 hd Gate.phaseT⁻¹ = (liftQubitGate1 hd Gate.phaseT)⁻¹
    rw [liftQubitGate1_inv]
  | phaseTDag hd =>
    change liftQubitGate1 hd Gate.phaseT = (liftQubitGate1 hd Gate.phaseT⁻¹)⁻¹
    rw [liftQubitGate1_inv, inv_inv]
  | binaryCNOT hd =>
    change quditOfPerm (binaryCNOTPerm hd) = (quditOfPerm (binaryCNOTPerm hd))⁻¹
    rw [quditOfPerm_inv, binaryCNOTPerm_inv]
  | ternaryCNOT hd ctrl op =>
    change quditOfPerm (ternaryCNOTPerm hd ctrl op.inv) =
      (quditOfPerm (ternaryCNOTPerm hd ctrl op))⁻¹
    rw [quditOfPerm_inv, ternaryCNOTPerm_inv]
  | quaternaryCNOT hd ctrl op =>
    change quditOfPerm (quaternaryCNOTPerm hd ctrl op.inv) =
      (quaternaryCNOTPerm hd ctrl op |> quditOfPerm)⁻¹
    rw [quditOfPerm_inv, quaternaryCNOTPerm_inv]

/-- Indicator predicates for gate-cost accounting. -/
@[expose]
def ElemGate.isCNOT {d : ℕ} : ElemGate d → Bool
  | .binaryCNOT _ => true
  | _ => false

/-- Indicator for generalized ternary CNOT gates. -/
@[expose]
def ElemGate.isTernaryCNOT {d : ℕ} : ElemGate d → Bool
  | .ternaryCNOT _ _ _ => true
  | _ => false

/-- Indicator for generalized quaternary CNOT gates. -/
@[expose]
def ElemGate.isQuaternaryCNOT {d : ℕ} : ElemGate d → Bool
  | .quaternaryCNOT _ _ _ => true
  | _ => false

/-- Indicator for `T` / `T†` gates. -/
@[expose]
def ElemGate.isTGate {d : ℕ} : ElemGate d → Bool
  | .phaseT _ | .phaseTDag _ => true
  | _ => false

@[simp] theorem ElemGate.isCNOT_inverse {d : ℕ} (g : ElemGate d) :
    g.inverse.isCNOT = g.isCNOT := by cases g <;> rfl
@[simp] theorem ElemGate.isTernaryCNOT_inverse {d : ℕ} (g : ElemGate d) :
    g.inverse.isTernaryCNOT = g.isTernaryCNOT := by cases g <;> rfl
@[simp] theorem ElemGate.isQuaternaryCNOT_inverse {d : ℕ} (g : ElemGate d) :
    g.inverse.isQuaternaryCNOT = g.isQuaternaryCNOT := by cases g <;> rfl
@[simp] theorem ElemGate.isTGate_inverse {d : ℕ} (g : ElemGate d) :
    g.inverse.isTGate = g.isTGate := by cases g <;> rfl
@[simp] theorem ElemGate.isCNOT_pauliX {d : ℕ} (h : 2 ≤ d) : (pauliX h).isCNOT = false := rfl
@[simp] theorem ElemGate.isCNOT_hadamard {d : ℕ} (h : 2 ≤ d) : (hadamard h).isCNOT = false := rfl
@[simp] theorem ElemGate.isCNOT_binary {d : ℕ} (h : 2 ≤ d) : (binaryCNOT h).isCNOT = true := rfl
@[simp] theorem ElemGate.isCNOT_ternary {d : ℕ} (h : 3 ≤ d) (c op) :
    (ternaryCNOT h c op).isCNOT = false := rfl
@[simp] theorem ElemGate.isCNOT_quaternary {d : ℕ} (h : 4 ≤ d) (c op) :
    (quaternaryCNOT h c op).isCNOT = false := rfl
@[simp] theorem ElemGate.isTernary_pauliX {d : ℕ} (h : 2 ≤ d) :
    (pauliX h).isTernaryCNOT = false := rfl
@[simp] theorem ElemGate.isTernary_hadamard {d : ℕ} (h : 2 ≤ d) :
    (hadamard h).isTernaryCNOT = false := rfl
@[simp] theorem ElemGate.isTernary_binary {d : ℕ} (h : 2 ≤ d) :
    (binaryCNOT h).isTernaryCNOT = false := rfl
@[simp] theorem ElemGate.isTernary_ternary {d : ℕ} (h : 3 ≤ d) (c op) :
    (ternaryCNOT h c op).isTernaryCNOT = true := rfl
@[simp] theorem ElemGate.isTernary_quaternary {d : ℕ} (h : 4 ≤ d) (c op) :
    (quaternaryCNOT h c op).isTernaryCNOT = false := rfl
@[simp] theorem ElemGate.isQuat_pauliX {d : ℕ} (h : 2 ≤ d) :
    (pauliX h).isQuaternaryCNOT = false := rfl
@[simp] theorem ElemGate.isQuat_hadamard {d : ℕ} (h : 2 ≤ d) :
    (hadamard h).isQuaternaryCNOT = false := rfl
@[simp] theorem ElemGate.isQuat_binary {d : ℕ} (h : 2 ≤ d) :
    (binaryCNOT h).isQuaternaryCNOT = false := rfl
@[simp] theorem ElemGate.isQuat_ternary {d : ℕ} (h : 3 ≤ d) (c op) :
    (ternaryCNOT h c op).isQuaternaryCNOT = false := rfl
@[simp] theorem ElemGate.isQuat_quaternary {d : ℕ} (h : 4 ≤ d) (c op) :
    (quaternaryCNOT h c op).isQuaternaryCNOT = true := rfl
@[simp] theorem ElemGate.isT_pauliX {d : ℕ} (h : 2 ≤ d) : (pauliX h).isTGate = false := rfl
@[simp] theorem ElemGate.isT_hadamard {d : ℕ} (h : 2 ≤ d) : (hadamard h).isTGate = false := rfl
@[simp] theorem ElemGate.isT_binary {d : ℕ} (h : 2 ≤ d) : (binaryCNOT h).isTGate = false := rfl
@[simp] theorem ElemGate.isT_ternary {d : ℕ} (h : 3 ≤ d) (c op) :
    (ternaryCNOT h c op).isTGate = false := rfl
@[simp] theorem ElemGate.isT_quaternary {d : ℕ} (h : 4 ≤ d) (c op) :
    (quaternaryCNOT h c op).isTGate = false := rfl

/-- An elementary gate placed on distinct wires of an `n`-qudit register. -/
structure PlacedElemGate (d n : ℕ) where
  /-- The elementary gate. -/
  gate : ElemGate d
  /-- Ordered distinct wires in `Fin n` on which the gate acts. -/
  wires : Fin gate.arity ↪ Fin n

namespace PlacedElemGate

/-- The finite set of wires touched by a placed elementary gate. -/
def wireSet {d n : ℕ} (g : PlacedElemGate d n) : Finset (Fin n) :=
  Finset.univ.image g.wires

/-- Unitary matrix of a placed elementary gate on the full `n`-qudit register. -/
noncomputable def matrix {d n : ℕ} (g : PlacedElemGate d n) : QuditGate d n :=
  placeQudit g.wires g.gate.toQuditGate

/-- Linear isometry action of a placed elementary gate on `Qudits d n`. -/
noncomputable def eval {d n : ℕ} (g : PlacedElemGate d n) : Qudits d n ≃ₗᵢ[ℂ] Qudits d n :=
  unitaryEquiv g.matrix

/-- Exact inverse placed gate on the same wires. -/
def inverse {d n : ℕ} : PlacedElemGate d n → PlacedElemGate d n
  | ⟨.pauliX hd, w⟩ => ⟨.pauliX hd, w⟩
  | ⟨.hadamard hd, w⟩ => ⟨.hadamard hd, w⟩
  | ⟨.phaseT hd, w⟩ => ⟨.phaseTDag hd, w⟩
  | ⟨.phaseTDag hd, w⟩ => ⟨.phaseT hd, w⟩
  | ⟨.binaryCNOT hd, w⟩ => ⟨.binaryCNOT hd, w⟩
  | ⟨.ternaryCNOT hd ctrl op, w⟩ => ⟨.ternaryCNOT hd ctrl op.inv, w⟩
  | ⟨.quaternaryCNOT hd ctrl op, w⟩ => ⟨.quaternaryCNOT hd ctrl op.inv, w⟩

theorem gate_inverse {d n : ℕ} (g : PlacedElemGate d n) : g.inverse.gate = g.gate.inverse := by
  cases g with | mk gate w => cases gate <;> rfl

@[simp]
theorem inverse_pauliX {d n : ℕ} (hd : 2 ≤ d) (w : Fin 1 ↪ Fin n) :
    (PlacedElemGate.mk (.pauliX hd) w).inverse = ⟨.pauliX hd, w⟩ := by rfl

@[simp]
theorem inverse_binaryCNOT {d n : ℕ} (hd : 2 ≤ d) (w : Fin 2 ↪ Fin n) :
    (PlacedElemGate.mk (.binaryCNOT hd) w).inverse = ⟨.binaryCNOT hd, w⟩ := by rfl

@[simp]
theorem inverse_ternaryCNOT {d n : ℕ} (hd : 3 ≤ d) (ctrl : Fin 3) (op : TernaryOp)
    (w : Fin 2 ↪ Fin n) :
    (PlacedElemGate.mk (.ternaryCNOT hd ctrl op) w).inverse =
      ⟨.ternaryCNOT hd ctrl op.inv, w⟩ := by rfl

@[simp]
theorem inverse_quaternaryCNOT {d n : ℕ} (hd : 4 ≤ d) (ctrl : Fin 4) (op : QuaternaryOp)
    (w : Fin 2 ↪ Fin n) :
    (PlacedElemGate.mk (.quaternaryCNOT hd ctrl op) w).inverse =
      ⟨.quaternaryCNOT hd ctrl op.inv, w⟩ := by rfl

@[simp]
theorem inverse_hadamard {d n : ℕ} (hd : 2 ≤ d) (w : Fin 1 ↪ Fin n) :
    (PlacedElemGate.mk (.hadamard hd) w).inverse = ⟨.hadamard hd, w⟩ := by rfl

@[simp]
theorem inverse_phaseT {d n : ℕ} (hd : 2 ≤ d) (w : Fin 1 ↪ Fin n) :
    (PlacedElemGate.mk (.phaseT hd) w).inverse = ⟨.phaseTDag hd, w⟩ := by rfl

@[simp]
theorem inverse_phaseTDag {d n : ℕ} (hd : 2 ≤ d) (w : Fin 1 ↪ Fin n) :
    (PlacedElemGate.mk (.phaseTDag hd) w).inverse = ⟨.phaseT hd, w⟩ := by rfl

theorem wireSet_inverse {d n : ℕ} (g : PlacedElemGate d n) : g.inverse.wireSet = g.wireSet := by
  cases g with | mk gate w => cases gate <;> rfl

theorem matrix_inverse {d n : ℕ} (g : PlacedElemGate d n) : g.inverse.matrix = g.matrix⁻¹ := by
  cases g with
  | mk gate wires =>
    cases gate with
    | pauliX hd =>
      change placeQudit wires (ElemGate.pauliX hd).inverse.toQuditGate =
        (placeQudit wires (ElemGate.pauliX hd).toQuditGate)⁻¹
      rw [ElemGate.toQuditGate_inverse, map_inv]
    | hadamard hd =>
      change placeQudit wires (ElemGate.hadamard hd).inverse.toQuditGate =
        (placeQudit wires (ElemGate.hadamard hd).toQuditGate)⁻¹
      rw [ElemGate.toQuditGate_inverse, map_inv]
    | phaseT hd =>
      change placeQudit wires (ElemGate.phaseT hd).inverse.toQuditGate =
        (placeQudit wires (ElemGate.phaseT hd).toQuditGate)⁻¹
      rw [ElemGate.toQuditGate_inverse, map_inv]
    | phaseTDag hd =>
      change placeQudit wires (ElemGate.phaseTDag hd).inverse.toQuditGate =
        (placeQudit wires (ElemGate.phaseTDag hd).toQuditGate)⁻¹
      rw [ElemGate.toQuditGate_inverse, map_inv]
    | binaryCNOT hd =>
      change placeQudit wires (ElemGate.binaryCNOT hd).inverse.toQuditGate =
        (placeQudit wires (ElemGate.binaryCNOT hd).toQuditGate)⁻¹
      rw [ElemGate.toQuditGate_inverse, map_inv]
    | ternaryCNOT hd ctrl op =>
      change placeQudit wires (ElemGate.ternaryCNOT hd ctrl op).inverse.toQuditGate =
        (placeQudit wires (ElemGate.ternaryCNOT hd ctrl op).toQuditGate)⁻¹
      rw [ElemGate.toQuditGate_inverse, map_inv]
    | quaternaryCNOT hd ctrl op =>
      change placeQudit wires (ElemGate.quaternaryCNOT hd ctrl op).inverse.toQuditGate =
        (placeQudit wires (ElemGate.quaternaryCNOT hd ctrl op).toQuditGate)⁻¹
      rw [ElemGate.toQuditGate_inverse, map_inv]

/-- Embedding a placed gate into a larger register along `e : Fin m ↪ Fin n`. -/
def mapWires {d m n : ℕ} (e : Fin m ↪ Fin n) (g : PlacedElemGate d m) : PlacedElemGate d n where
  gate := g.gate
  wires := g.wires.trans e

theorem wireSet_mapWires {d m n : ℕ} (e : Fin m ↪ Fin n) (g : PlacedElemGate d m) :
    (g.mapWires e).wireSet = g.wireSet.image e := by
  ext j
  simp only [wireSet, mapWires, Finset.mem_image]
  constructor
  · rintro ⟨a, _, rfl⟩; exact ⟨g.wires a, ⟨a, Finset.mem_univ a, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, _, rfl⟩, rfl⟩; exact ⟨a, Finset.mem_univ a, rfl⟩

theorem matrix_mapWires {d m n : ℕ} (e : Fin m ↪ Fin n) (g : PlacedElemGate d m) :
    (g.mapWires e).matrix = placeQudit e g.matrix := by
  unfold mapWires matrix
  exact (placeQudit_comp e g.wires g.gate.toQuditGate).symm

/-- Convenience constructor for a 1-wire placed gate. -/
def mk1 {d n : ℕ} (gate : ElemGate d) (ha : gate.arity = 1) (w : Fin n) : PlacedElemGate d n where
  gate := gate
  wires := ⟨fun _ ↦ w, fun a b _ ↦ by omega⟩

/-- Convenience constructor for a 2-wire placed gate on distinct wires `w₀ ≠ w₁`. -/
def mk2 {d n : ℕ} (gate : ElemGate d) (ha : gate.arity = 2) (w₀ w₁ : Fin n) (hne : w₀ ≠ w₁) :
    PlacedElemGate d n where
  gate := gate
  wires :=
    ⟨fun i ↦ if i.val = 0 then w₀ else w₁, by
      intro a b hab
      have ha2 : a.val < 2 := ha ▸ a.isLt
      have hb2 : b.val < 2 := ha ▸ b.isLt
      by_cases h0 : a.val = 0 <;> by_cases h1 : b.val = 0
      · exact Fin.ext (by omega)
      · simp only [h0, h1, ↓reduceIte] at hab; exact absurd hab hne
      · simp only [h0, h1, ↓reduceIte] at hab; exact absurd hab.symm hne
      · exact Fin.ext (by omega)⟩

end PlacedElemGate

/-- A single parallel layer of gates acting on pairwise-disjoint wires. -/
structure Layer (d n : ℕ) where
  /-- List of gates executing simultaneously in this layer. -/
  gates : List (PlacedElemGate d n)
  /-- Pairwise wire disjointness guaranteeing genuine 1-step parallelism. -/
  disjoint : gates.Pairwise (fun g₁ g₂ ↦ Disjoint g₁.wireSet g₂.wireSet)

namespace Layer

/-- Set of all wires touched by any gate in the layer. -/
def wireSet {d n : ℕ} (L : Layer d n) : Finset (Fin n) :=
  L.gates.foldr (fun g acc ↦ g.wireSet ∪ acc) ∅

theorem mem_wireSet_iff {d n : ℕ} (L : Layer d n) (w : Fin n) :
    w ∈ L.wireSet ↔ ∃ g ∈ L.gates, w ∈ g.wireSet := by
  unfold wireSet
  induction L.gates with
  | nil => simp
  | cons g gs ih => simp [ih]

/-- Empty parallel layer (identity). -/
def empty (d n : ℕ) : Layer d n :=
  ⟨[], List.Pairwise.nil⟩

/-- Single-gate parallel layer. -/
def singleton {d n : ℕ} (g : PlacedElemGate d n) : Layer d n :=
  ⟨[g], List.pairwise_singleton _ _⟩

/-- Unitary matrix of a list of placed gates (applied head-first). -/
noncomputable def listMatrix {d n : ℕ} : List (PlacedElemGate d n) → QuditGate d n
  | [] => 1
  | g :: gs => listMatrix gs * g.matrix

@[simp]
theorem listMatrix_nil {d n : ℕ} : listMatrix ([] : List (PlacedElemGate d n)) = 1 := by rfl

@[simp]
theorem listMatrix_cons {d n : ℕ} (g : PlacedElemGate d n) (gs : List (PlacedElemGate d n)) :
    listMatrix (g :: gs) = listMatrix gs * g.matrix := by rfl

theorem listMatrix_append {d n : ℕ} (gs₁ gs₂ : List (PlacedElemGate d n)) :
    listMatrix (gs₁ ++ gs₂) = listMatrix gs₂ * listMatrix gs₁ := by
  induction gs₁ with
  | nil => simp
  | cons g gs ih => simp [ih, mul_assoc]

/-- Unitary matrix of a parallel layer. -/
noncomputable def matrix {d n : ℕ} (L : Layer d n) : QuditGate d n :=
  listMatrix L.gates

/-- Linear isometry action of a parallel layer on `Qudits d n`. -/
noncomputable def eval {d n : ℕ} (L : Layer d n) : Qudits d n ≃ₗᵢ[ℂ] Qudits d n :=
  unitaryEquiv L.matrix

theorem eval_eq_unitaryEquiv {d n : ℕ} (L : Layer d n) (ψ : Qudits d n) :
    L.eval ψ = unitaryEquiv L.matrix ψ := by rfl

@[simp]
theorem matrix_empty {d n : ℕ} : (empty d n).matrix = 1 := by rfl

@[simp]
theorem matrix_singleton {d n : ℕ} (g : PlacedElemGate d n) :
    (singleton g).matrix = g.matrix := by
  simp [matrix, singleton]

/-- Merging two layers acting on disjoint wire sets into one parallel layer. -/
def mergeDisjoint {d n : ℕ} (L₁ L₂ : Layer d n) (h : Disjoint L₁.wireSet L₂.wireSet) :
    Layer d n where
  gates := L₁.gates ++ L₂.gates
  disjoint := by
    rw [List.pairwise_append]
    refine ⟨L₁.disjoint, L₂.disjoint, fun g₁ hg₁ g₂ hg₂ ↦ ?_⟩
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    exact Finset.disjoint_left.mp h
      ((mem_wireSet_iff L₁ w).mpr ⟨g₁, hg₁, hw₁⟩)
      ((mem_wireSet_iff L₂ w).mpr ⟨g₂, hg₂, hw₂⟩)

theorem matrix_mergeDisjoint {d n : ℕ} (L₁ L₂ : Layer d n) (h : Disjoint L₁.wireSet L₂.wireSet) :
    (mergeDisjoint L₁ L₂ h).matrix = L₂.matrix * L₁.matrix :=
  listMatrix_append L₁.gates L₂.gates

/-- Two layers on disjoint wire sets have commuting unitaries. -/
theorem matrix_comm_of_disjoint {d n : ℕ} (L₁ L₂ : Layer d n)
    (h : Disjoint L₁.wireSet L₂.wireSet) :
    L₁.matrix * L₂.matrix = L₂.matrix * L₁.matrix := by
  have aux : ∀ (gs₁ gs₂ : List (PlacedElemGate d n)),
      (∀ g₁ ∈ gs₁, ∀ g₂ ∈ gs₂, Disjoint g₁.wireSet g₂.wireSet) →
      listMatrix gs₁ * listMatrix gs₂ = listMatrix gs₂ * listMatrix gs₁ := by
    intro gs₁
    induction gs₁ with
    | nil => intro gs₂ _; simp
    | cons g₁ gs₁ ih =>
      intro gs₂ hdisj
      have hcomm1 : ∀ gs₂' : List (PlacedElemGate d n),
          (∀ g₂ ∈ gs₂', Disjoint g₁.wireSet g₂.wireSet) →
          g₁.matrix * listMatrix gs₂' = listMatrix gs₂' * g₁.matrix := by
        intro gs₂'
        induction gs₂' with
        | nil => intro _; simp
        | cons g₂ gs₂' ih₂ =>
          intro h2
          have hg12 : g₁.matrix * g₂.matrix = g₂.matrix * g₁.matrix :=
            placeQudit_comm_of_disjoint (h2 g₂ List.mem_cons_self) _ _
          have hrest := ih₂ fun g hg ↦ h2 g (List.mem_cons_of_mem _ hg)
          simp only [listMatrix_cons]
          calc g₁.matrix * (listMatrix gs₂' * g₂.matrix)
              = (g₁.matrix * listMatrix gs₂') * g₂.matrix := (mul_assoc _ _ _).symm
            _ = (listMatrix gs₂' * g₁.matrix) * g₂.matrix := by rw [hrest]
            _ = listMatrix gs₂' * (g₁.matrix * g₂.matrix) := mul_assoc _ _ _
            _ = listMatrix gs₂' * (g₂.matrix * g₁.matrix) := by rw [hg12]
            _ = (listMatrix gs₂' * g₂.matrix) * g₁.matrix := (mul_assoc _ _ _).symm
      have h1 := hcomm1 gs₂ fun g₂ hg₂ ↦ hdisj g₁ List.mem_cons_self g₂ hg₂
      have h2 := ih gs₂ fun g hg g₂ hg₂ ↦ hdisj g (List.mem_cons_of_mem _ hg) g₂ hg₂
      simp only [listMatrix_cons]
      calc (listMatrix gs₁ * g₁.matrix) * listMatrix gs₂
          = listMatrix gs₁ * (g₁.matrix * listMatrix gs₂) := mul_assoc _ _ _
        _ = listMatrix gs₁ * (listMatrix gs₂ * g₁.matrix) := by rw [h1]
        _ = (listMatrix gs₁ * listMatrix gs₂) * g₁.matrix := (mul_assoc _ _ _).symm
        _ = (listMatrix gs₂ * listMatrix gs₁) * g₁.matrix := by rw [h2]
        _ = listMatrix gs₂ * (listMatrix gs₁ * g₁.matrix) := mul_assoc _ _ _
  exact aux L₁.gates L₂.gates fun g₁ hg₁ g₂ hg₂ ↦
    Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦
      Finset.disjoint_left.mp h
        ((mem_wireSet_iff L₁ w).mpr ⟨g₁, hg₁, hw₁⟩)
        ((mem_wireSet_iff L₂ w).mpr ⟨g₂, hg₂, hw₂⟩)

/-- Exact inverse of a parallel layer. -/
def inverse {d n : ℕ} (L : Layer d n) : Layer d n where
  gates := L.gates.reverse.map PlacedElemGate.inverse
  disjoint := by
    rw [List.pairwise_map, List.pairwise_reverse]
    exact L.disjoint.imp fun {g₁ g₂} h ↦ by
      rw [PlacedElemGate.wireSet_inverse, PlacedElemGate.wireSet_inverse]
      exact h.symm

private theorem listMatrix_reverse_inverse {d n : ℕ} (gs : List (PlacedElemGate d n)) :
    listMatrix (gs.reverse.map PlacedElemGate.inverse) = (listMatrix gs)⁻¹ := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      listMatrix_append, listMatrix_cons, listMatrix_nil, one_mul, PlacedElemGate.matrix_inverse,
      ih]
    exact (_root_.mul_inv_rev _ _).symm

theorem matrix_inverse {d n : ℕ} (L : Layer d n) : L.inverse.matrix = L.matrix⁻¹ :=
  listMatrix_reverse_inverse L.gates

/-- Embedding a parallel layer on `m` wires into `n` wires along `e : Fin m ↪ Fin n`. -/
def mapWires {d m n : ℕ} (e : Fin m ↪ Fin n) (L : Layer d m) : Layer d n where
  gates := L.gates.map (PlacedElemGate.mapWires e)
  disjoint := by
    rw [List.pairwise_map]
    exact L.disjoint.imp fun {g₁ g₂} h ↦ by
      rw [PlacedElemGate.wireSet_mapWires, PlacedElemGate.wireSet_mapWires, Finset.disjoint_left]
      intro w hw₁ hw₂
      rcases Finset.mem_image.mp hw₁ with ⟨a₁, ha₁, rfl⟩
      rcases Finset.mem_image.mp hw₂ with ⟨a₂, ha₂, haeq⟩
      exact Finset.disjoint_left.mp h ha₁ (e.injective haeq ▸ ha₂)

private theorem listMatrix_mapWires {d m n : ℕ} (e : Fin m ↪ Fin n)
    (gs : List (PlacedElemGate d m)) :
    listMatrix (gs.map (PlacedElemGate.mapWires e)) = placeQudit e (listMatrix gs) := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.map_cons, listMatrix_cons, ih, PlacedElemGate.matrix_mapWires, map_mul]

theorem matrix_mapWires {d m n : ℕ} (e : Fin m ↪ Fin n) (L : Layer d m) :
    (L.mapWires e).matrix = placeQudit e L.matrix :=
  listMatrix_mapWires e L.gates

theorem wireSet_mapWires {d m n : ℕ} (e : Fin m ↪ Fin n) (L : Layer d m) :
    (L.mapWires e).wireSet = L.wireSet.image e := by
  ext w
  simp only [mem_wireSet_iff, mapWires, List.mem_map, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨g, hg, rfl⟩, hw⟩
    rw [PlacedElemGate.wireSet_mapWires, Finset.mem_image] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    exact ⟨u, ⟨g, hg, hu⟩, rfl⟩
  · rintro ⟨u, ⟨g, hg, hu⟩, rfl⟩
    refine ⟨g.mapWires e, ⟨g, hg, rfl⟩, ?_⟩
    rw [PlacedElemGate.wireSet_mapWires]
    exact Finset.mem_image_of_mem e hu

/-- Gate counts within a single layer. -/
def gateCount {d n : ℕ} (L : Layer d n) : ℕ := L.gates.length
/-- Number of binary CNOT gates in a layer. -/
def cnotCount {d n : ℕ} (L : Layer d n) : ℕ := L.gates.countP (fun g ↦ g.gate.isCNOT)
/-- Number of generalized ternary CNOT gates in a layer. -/
def ternaryCNOTCount {d n : ℕ} (L : Layer d n) : ℕ :=
  L.gates.countP (fun g ↦ g.gate.isTernaryCNOT)
/-- Number of generalized quaternary CNOT gates in a layer. -/
def quaternaryCNOTCount {d n : ℕ} (L : Layer d n) : ℕ :=
  L.gates.countP (fun g ↦ g.gate.isQuaternaryCNOT)
/-- Number of `T` / `T†` gates in a layer. -/
def tGateCount {d n : ℕ} (L : Layer d n) : ℕ := L.gates.countP (fun g ↦ g.gate.isTGate)

@[simp] theorem gateCount_inverse {d n : ℕ} (L : Layer d n) :
    L.inverse.gateCount = L.gateCount := by simp [gateCount, inverse]
@[simp] theorem cnotCount_inverse {d n : ℕ} (L : Layer d n) :
    L.inverse.cnotCount = L.cnotCount := by
  simp [cnotCount, inverse, List.countP_map, Function.comp_def, PlacedElemGate.gate_inverse]
@[simp] theorem ternaryCNOTCount_inverse {d n : ℕ} (L : Layer d n) :
    L.inverse.ternaryCNOTCount = L.ternaryCNOTCount := by
  simp [ternaryCNOTCount, inverse, List.countP_map, Function.comp_def, PlacedElemGate.gate_inverse]
@[simp] theorem quaternaryCNOTCount_inverse {d n : ℕ} (L : Layer d n) :
    L.inverse.quaternaryCNOTCount = L.quaternaryCNOTCount := by
  simp [quaternaryCNOTCount, inverse, List.countP_map, Function.comp_def,
    PlacedElemGate.gate_inverse]
@[simp] theorem tGateCount_inverse {d n : ℕ} (L : Layer d n) :
    L.inverse.tGateCount = L.tGateCount := by
  simp [tGateCount, inverse, List.countP_map, Function.comp_def, PlacedElemGate.gate_inverse]

@[simp] theorem gateCount_mapWires {d m n : ℕ} (e : Fin m ↪ Fin n) (L : Layer d m) :
    (L.mapWires e).gateCount = L.gateCount := by simp [gateCount, mapWires]
@[simp] theorem cnotCount_mapWires {d m n : ℕ} (e : Fin m ↪ Fin n) (L : Layer d m) :
    (L.mapWires e).cnotCount = L.cnotCount := by
  simp [cnotCount, mapWires, List.countP_map, Function.comp_def, PlacedElemGate.mapWires]
@[simp] theorem ternaryCNOTCount_mapWires {d m n : ℕ} (e : Fin m ↪ Fin n) (L : Layer d m) :
    (L.mapWires e).ternaryCNOTCount = L.ternaryCNOTCount := by
  simp [ternaryCNOTCount, mapWires, List.countP_map, Function.comp_def, PlacedElemGate.mapWires]
@[simp] theorem quaternaryCNOTCount_mapWires {d m n : ℕ} (e : Fin m ↪ Fin n) (L : Layer d m) :
    (L.mapWires e).quaternaryCNOTCount = L.quaternaryCNOTCount := by
  simp [quaternaryCNOTCount, mapWires, List.countP_map, Function.comp_def, PlacedElemGate.mapWires]
@[simp] theorem tGateCount_mapWires {d m n : ℕ} (e : Fin m ↪ Fin n) (L : Layer d m) :
    (L.mapWires e).tGateCount = L.tGateCount := by
  simp [tGateCount, mapWires, List.countP_map, Function.comp_def, PlacedElemGate.mapWires]

end Layer

/-- A layered parallel quantum circuit on `n` qudits of dimension `d`: a sequence of parallel
layers executed from head to tail. -/
abbrev LayeredCircuit (d n : ℕ) := List (Layer d n)

namespace LayeredCircuit

/-- Parallel circuit depth (exact number of parallel layers). -/
def depth {d n : ℕ} (C : LayeredCircuit d n) : ℕ := C.length

/-- Total number of elementary gates in a layered circuit. -/
def gateCount {d n : ℕ} (C : LayeredCircuit d n) : ℕ := (C.map Layer.gateCount).sum

/-- Total number of binary CNOT gates in a layered circuit. -/
def cnotCount {d n : ℕ} (C : LayeredCircuit d n) : ℕ := (C.map Layer.cnotCount).sum

/-- Total number of generalized ternary CNOT gates in a layered circuit. -/
def ternaryCNOTCount {d n : ℕ} (C : LayeredCircuit d n) : ℕ :=
  (C.map Layer.ternaryCNOTCount).sum

/-- Total number of generalized quaternary CNOT gates in a layered circuit. -/
def quaternaryCNOTCount {d n : ℕ} (C : LayeredCircuit d n) : ℕ :=
  (C.map Layer.quaternaryCNOTCount).sum

/-- Total number of `T` / `T†` gates in a layered circuit. -/
def tGateCount {d n : ℕ} (C : LayeredCircuit d n) : ℕ := (C.map Layer.tGateCount).sum

/-- Set of all wires touched by a layered circuit. -/
def wireSet {d n : ℕ} (C : LayeredCircuit d n) : Finset (Fin n) :=
  C.foldr (fun L acc ↦ L.wireSet ∪ acc) ∅

theorem mem_wireSet_iff {d n : ℕ} (C : LayeredCircuit d n) (w : Fin n) :
    w ∈ C.wireSet ↔ ∃ L ∈ C, w ∈ L.wireSet := by
  unfold wireSet
  induction C with
  | nil => simp
  | cons L Cs ih => simp [ih]

/-- Unitary matrix of a layered circuit (head layer acts first). -/
noncomputable def matrix {d n : ℕ} : LayeredCircuit d n → QuditGate d n
  | [] => 1
  | L :: Cs => matrix Cs * L.matrix

/-- Linear isometry action of a layered circuit on `Qudits d n`. -/
noncomputable def eval {d n : ℕ} (C : LayeredCircuit d n) : Qudits d n ≃ₗᵢ[ℂ] Qudits d n :=
  unitaryEquiv (matrix C)

theorem eval_eq_unitaryEquiv {d n : ℕ} (C : LayeredCircuit d n) (ψ : Qudits d n) :
    C.eval ψ = unitaryEquiv (matrix C) ψ := by rfl

@[simp] theorem matrix_nil {d n : ℕ} : matrix ([] : LayeredCircuit d n) = 1 := by rfl
@[simp] theorem matrix_cons {d n : ℕ} (L : Layer d n) (C : LayeredCircuit d n) :
    matrix (L :: C) = matrix C * L.matrix := by rfl

@[simp]
theorem matrix_append {d n : ℕ} (C D : LayeredCircuit d n) :
    matrix (C ++ D) = matrix D * matrix C := by
  induction C with
  | nil => simp
  | cons L C ih => simp [ih, mul_assoc]

@[simp] theorem eval_nil {d n : ℕ} (ψ : Qudits d n) : eval ([] : LayeredCircuit d n) ψ = ψ := by
  simp [eval]

@[simp] theorem eval_cons {d n : ℕ} (L : Layer d n) (C : LayeredCircuit d n) (ψ : Qudits d n) :
    eval (L :: C) ψ = eval C (L.eval ψ) := by
  simp [eval, Layer.eval, unitaryEquiv_mul]

theorem eval_append {d n : ℕ} (C D : LayeredCircuit d n) (ψ : Qudits d n) :
    eval (C ++ D) ψ = eval D (eval C ψ) := by
  simp [eval, unitaryEquiv_mul]

@[simp] theorem depth_append {d n : ℕ} (C D : LayeredCircuit d n) :
    depth (C ++ D) = depth C + depth D := List.length_append
@[simp] theorem gateCount_append {d n : ℕ} (C D : LayeredCircuit d n) :
    gateCount (C ++ D) = gateCount C + gateCount D := by simp [gateCount]
@[simp] theorem cnotCount_append {d n : ℕ} (C D : LayeredCircuit d n) :
    cnotCount (C ++ D) = cnotCount C + cnotCount D := by simp [cnotCount]
@[simp] theorem ternaryCNOTCount_append {d n : ℕ} (C D : LayeredCircuit d n) :
    ternaryCNOTCount (C ++ D) = ternaryCNOTCount C + ternaryCNOTCount D := by
  simp [ternaryCNOTCount]
@[simp] theorem quaternaryCNOTCount_append {d n : ℕ} (C D : LayeredCircuit d n) :
    quaternaryCNOTCount (C ++ D) = quaternaryCNOTCount C + quaternaryCNOTCount D := by
  simp [quaternaryCNOTCount]
@[simp] theorem tGateCount_append {d n : ℕ} (C D : LayeredCircuit d n) :
    tGateCount (C ++ D) = tGateCount C + tGateCount D := by simp [tGateCount]

/-- Exact unitary inverse of a layered circuit. -/
def inverse {d n : ℕ} (C : LayeredCircuit d n) : LayeredCircuit d n :=
  C.reverse.map Layer.inverse

theorem matrix_inverse {d n : ℕ} (C : LayeredCircuit d n) :
    matrix (inverse C) = (matrix C)⁻¹ := by
  unfold inverse
  induction C with
  | nil => simp
  | cons L C ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      matrix_append, matrix_cons, matrix_nil, one_mul, Layer.matrix_inverse, ih]
    exact (_root_.mul_inv_rev _ _).symm

@[simp] theorem depth_inverse {d n : ℕ} (C : LayeredCircuit d n) :
    depth (inverse C) = depth C := by simp [depth, inverse]
@[simp] theorem gateCount_inverse {d n : ℕ} (C : LayeredCircuit d n) :
    gateCount (inverse C) = gateCount C := by
  simp [gateCount, inverse, List.map_reverse, List.sum_reverse, Function.comp_def]
@[simp] theorem cnotCount_inverse {d n : ℕ} (C : LayeredCircuit d n) :
    cnotCount (inverse C) = cnotCount C := by
  simp [cnotCount, inverse, List.map_reverse, List.sum_reverse, Function.comp_def]
@[simp] theorem ternaryCNOTCount_inverse {d n : ℕ} (C : LayeredCircuit d n) :
    ternaryCNOTCount (inverse C) = ternaryCNOTCount C := by
  simp [ternaryCNOTCount, inverse, List.map_reverse, List.sum_reverse, Function.comp_def]
@[simp] theorem quaternaryCNOTCount_inverse {d n : ℕ} (C : LayeredCircuit d n) :
    quaternaryCNOTCount (inverse C) = quaternaryCNOTCount C := by
  simp [quaternaryCNOTCount, inverse, List.map_reverse, List.sum_reverse, Function.comp_def]
@[simp] theorem tGateCount_inverse {d n : ℕ} (C : LayeredCircuit d n) :
    tGateCount (inverse C) = tGateCount C := by
  simp [tGateCount, inverse, List.map_reverse, List.sum_reverse, Function.comp_def]

/-- Embedding a layered circuit on `m` wires into `n` wires along `e : Fin m ↪ Fin n`. -/
def mapWires {d m n : ℕ} (e : Fin m ↪ Fin n) (C : LayeredCircuit d m) : LayeredCircuit d n :=
  C.map (Layer.mapWires e)

theorem matrix_mapWires {d m n : ℕ} (e : Fin m ↪ Fin n) (C : LayeredCircuit d m) :
    matrix (mapWires e C) = placeQudit e (matrix C) := by
  unfold mapWires
  induction C with
  | nil => simp
  | cons L C ih => simp [ih, Layer.matrix_mapWires, map_mul]

theorem wireSet_mapWires {d m n : ℕ} (e : Fin m ↪ Fin n) (C : LayeredCircuit d m) :
    wireSet (mapWires e C) = (wireSet C).image e := by
  ext w
  simp only [mem_wireSet_iff, mapWires, List.mem_map, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨L, hL, rfl⟩, hw⟩
    rw [Layer.wireSet_mapWires, Finset.mem_image] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    exact ⟨u, ⟨L, hL, hu⟩, rfl⟩
  · rintro ⟨u, ⟨L, hL, hu⟩, rfl⟩
    refine ⟨L.mapWires e, ⟨L, hL, rfl⟩, ?_⟩
    rw [Layer.wireSet_mapWires]
    exact Finset.mem_image_of_mem e hu

@[simp] theorem depth_mapWires {d m n : ℕ} (e : Fin m ↪ Fin n) (C : LayeredCircuit d m) :
    depth (mapWires e C) = depth C := by simp [depth, mapWires]
@[simp] theorem gateCount_mapWires {d m n : ℕ} (e : Fin m ↪ Fin n) (C : LayeredCircuit d m) :
    gateCount (mapWires e C) = gateCount C := by
  simp [gateCount, mapWires, Function.comp_def]
@[simp] theorem cnotCount_mapWires {d m n : ℕ} (e : Fin m ↪ Fin n) (C : LayeredCircuit d m) :
    cnotCount (mapWires e C) = cnotCount C := by
  simp [cnotCount, mapWires, Function.comp_def]
@[simp] theorem ternaryCNOTCount_mapWires {d m n : ℕ} (e : Fin m ↪ Fin n)
    (C : LayeredCircuit d m) :
    ternaryCNOTCount (mapWires e C) = ternaryCNOTCount C := by
  simp [ternaryCNOTCount, mapWires, Function.comp_def]
@[simp] theorem quaternaryCNOTCount_mapWires {d m n : ℕ} (e : Fin m ↪ Fin n)
    (C : LayeredCircuit d m) :
    quaternaryCNOTCount (mapWires e C) = quaternaryCNOTCount C := by
  simp [quaternaryCNOTCount, mapWires, Function.comp_def]
@[simp] theorem tGateCount_mapWires {d m n : ℕ} (e : Fin m ↪ Fin n) (C : LayeredCircuit d m) :
    tGateCount (mapWires e C) = tGateCount C := by
  simp [tGateCount, mapWires, Function.comp_def]

/-- Parallel composition (layer-by-layer zipping) of two circuits on disjoint wire sets. -/
def zipDisjoint {d n : ℕ} :
    (C₁ C₂ : LayeredCircuit d n) → Disjoint (wireSet C₁) (wireSet C₂) → LayeredCircuit d n
  | [], C₂, _ => C₂
  | C₁, [], _ => C₁
  | L₁ :: C₁, L₂ :: C₂, h =>
    have hL : Disjoint L₁.wireSet L₂.wireSet :=
      Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦
        Finset.disjoint_left.mp h
          ((mem_wireSet_iff (L₁ :: C₁) w).mpr ⟨L₁, List.mem_cons_self, hw₁⟩)
          ((mem_wireSet_iff (L₂ :: C₂) w).mpr ⟨L₂, List.mem_cons_self, hw₂⟩)
    have hC : Disjoint (wireSet C₁) (wireSet C₂) :=
      Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦
        Finset.disjoint_left.mp h
          ((mem_wireSet_iff (L₁ :: C₁) w).mpr <| by
            obtain ⟨L, hL', hw⟩ := (mem_wireSet_iff C₁ w).mp hw₁
            exact ⟨L, List.mem_cons_of_mem _ hL', hw⟩)
          ((mem_wireSet_iff (L₂ :: C₂) w).mpr <| by
            obtain ⟨L, hL', hw⟩ := (mem_wireSet_iff C₂ w).mp hw₂
            exact ⟨L, List.mem_cons_of_mem _ hL', hw⟩)
    Layer.mergeDisjoint L₁ L₂ hL :: zipDisjoint C₁ C₂ hC

private theorem disjoint_tail_of_disjoint_cons {d n : ℕ} {L₁ L₂ : Layer d n}
    {C₁ C₂ : LayeredCircuit d n}
    (h : Disjoint (wireSet (L₁ :: C₁)) (wireSet (L₂ :: C₂))) :
    Disjoint (wireSet C₁) (wireSet C₂) :=
  Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦
    Finset.disjoint_left.mp h
      ((mem_wireSet_iff (L₁ :: C₁) w).mpr <| by
        obtain ⟨L, hL', hw⟩ := (mem_wireSet_iff C₁ w).mp hw₁
        exact ⟨L, List.mem_cons_of_mem _ hL', hw⟩)
      ((mem_wireSet_iff (L₂ :: C₂) w).mpr <| by
        obtain ⟨L, hL', hw⟩ := (mem_wireSet_iff C₂ w).mp hw₂
        exact ⟨L, List.mem_cons_of_mem _ hL', hw⟩)

theorem depth_zipDisjoint {d n : ℕ} (C₁ C₂ : LayeredCircuit d n)
    (h : Disjoint (wireSet C₁) (wireSet C₂)) :
    depth (zipDisjoint C₁ C₂ h) = max (depth C₁) (depth C₂) := by
  induction C₁ generalizing C₂ with
  | nil => simp [zipDisjoint, depth]
  | cons L₁ C₁ ih =>
    cases C₂ with
    | nil => simp [zipDisjoint, depth]
    | cons L₂ C₂ =>
      simp only [zipDisjoint, depth, List.length_cons]
      have hih := ih C₂ (disjoint_tail_of_disjoint_cons h)
      unfold depth at hih
      omega

theorem wireSet_zipDisjoint_subset {d n : ℕ} (C₁ C₂ : LayeredCircuit d n)
    (h : Disjoint (wireSet C₁) (wireSet C₂)) :
    wireSet (zipDisjoint C₁ C₂ h) ⊆ wireSet C₁ ∪ wireSet C₂ := by
  induction C₁ generalizing C₂ with
  | nil => simp [zipDisjoint]
  | cons L₁ C₁ ih =>
    cases C₂ with
    | nil => simp [zipDisjoint]
    | cons L₂ C₂ =>
      intro w hw
      rw [mem_wireSet_iff] at hw
      simp only [zipDisjoint, List.mem_cons] at hw
      rcases hw with ⟨L, rfl | hL, hwL⟩
      · rw [Layer.mem_wireSet_iff] at hwL
        simp only [Layer.mergeDisjoint, List.mem_append] at hwL
        rcases hwL with ⟨g, hg | hg, hwg⟩
        · exact Finset.mem_union_left _
            ((mem_wireSet_iff _ w).mpr ⟨L₁, List.mem_cons_self,
              (Layer.mem_wireSet_iff _ w).mpr ⟨g, hg, hwg⟩⟩)
        · exact Finset.mem_union_right _
            ((mem_wireSet_iff _ w).mpr ⟨L₂, List.mem_cons_self,
              (Layer.mem_wireSet_iff _ w).mpr ⟨g, hg, hwg⟩⟩)
      · have hsub := ih C₂ (disjoint_tail_of_disjoint_cons h)
          ((mem_wireSet_iff _ w).mpr ⟨L, hL, hwL⟩)
        rcases Finset.mem_union.mp hsub with h1 | h2
        · obtain ⟨L', hL', hw'⟩ := (mem_wireSet_iff C₁ w).mp h1
          exact Finset.mem_union_left _
            ((mem_wireSet_iff _ w).mpr ⟨L', List.mem_cons_of_mem _ hL', hw'⟩)
        · obtain ⟨L', hL', hw'⟩ := (mem_wireSet_iff C₂ w).mp h2
          exact Finset.mem_union_right _
            ((mem_wireSet_iff _ w).mpr ⟨L', List.mem_cons_of_mem _ hL', hw'⟩)

theorem gateCount_zipDisjoint {d n : ℕ} (C₁ C₂ : LayeredCircuit d n)
    (h : Disjoint (wireSet C₁) (wireSet C₂)) :
    gateCount (zipDisjoint C₁ C₂ h) = gateCount C₁ + gateCount C₂ := by
  induction C₁ generalizing C₂ with
  | nil => simp [zipDisjoint, gateCount]
  | cons L₁ C₁ ih =>
    cases C₂ with
    | nil => simp [zipDisjoint, gateCount]
    | cons L₂ C₂ =>
      simp only [zipDisjoint, gateCount, List.map_cons, List.sum_cons, Layer.gateCount,
        Layer.mergeDisjoint, List.length_append]
      have hih := ih C₂ (disjoint_tail_of_disjoint_cons h)
      unfold gateCount at hih
      omega

theorem cnotCount_zipDisjoint {d n : ℕ} (C₁ C₂ : LayeredCircuit d n)
    (h : Disjoint (wireSet C₁) (wireSet C₂)) :
    cnotCount (zipDisjoint C₁ C₂ h) = cnotCount C₁ + cnotCount C₂ := by
  induction C₁ generalizing C₂ with
  | nil => simp [zipDisjoint, cnotCount]
  | cons L₁ C₁ ih =>
    cases C₂ with
    | nil => simp [zipDisjoint, cnotCount]
    | cons L₂ C₂ =>
      simp only [zipDisjoint, cnotCount, List.map_cons, List.sum_cons, Layer.cnotCount,
        Layer.mergeDisjoint, List.countP_append]
      have hih := ih C₂ (disjoint_tail_of_disjoint_cons h)
      unfold cnotCount at hih
      omega

theorem ternaryCNOTCount_zipDisjoint {d n : ℕ} (C₁ C₂ : LayeredCircuit d n)
    (h : Disjoint (wireSet C₁) (wireSet C₂)) :
    ternaryCNOTCount (zipDisjoint C₁ C₂ h) = ternaryCNOTCount C₁ + ternaryCNOTCount C₂ := by
  induction C₁ generalizing C₂ with
  | nil => simp [zipDisjoint, ternaryCNOTCount]
  | cons L₁ C₁ ih =>
    cases C₂ with
    | nil => simp [zipDisjoint, ternaryCNOTCount]
    | cons L₂ C₂ =>
      simp only [zipDisjoint, ternaryCNOTCount, List.map_cons, List.sum_cons,
        Layer.ternaryCNOTCount, Layer.mergeDisjoint, List.countP_append]
      have hih := ih C₂ (disjoint_tail_of_disjoint_cons h)
      unfold ternaryCNOTCount at hih
      omega

theorem quaternaryCNOTCount_zipDisjoint {d n : ℕ} (C₁ C₂ : LayeredCircuit d n)
    (h : Disjoint (wireSet C₁) (wireSet C₂)) :
    quaternaryCNOTCount (zipDisjoint C₁ C₂ h) =
      quaternaryCNOTCount C₁ + quaternaryCNOTCount C₂ := by
  induction C₁ generalizing C₂ with
  | nil => simp [zipDisjoint, quaternaryCNOTCount]
  | cons L₁ C₁ ih =>
    cases C₂ with
    | nil => simp [zipDisjoint, quaternaryCNOTCount]
    | cons L₂ C₂ =>
      simp only [zipDisjoint, quaternaryCNOTCount, List.map_cons, List.sum_cons,
        Layer.quaternaryCNOTCount, Layer.mergeDisjoint, List.countP_append]
      have hih := ih C₂ (disjoint_tail_of_disjoint_cons h)
      unfold quaternaryCNOTCount at hih
      omega

theorem tGateCount_zipDisjoint {d n : ℕ} (C₁ C₂ : LayeredCircuit d n)
    (h : Disjoint (wireSet C₁) (wireSet C₂)) :
    tGateCount (zipDisjoint C₁ C₂ h) = tGateCount C₁ + tGateCount C₂ := by
  induction C₁ generalizing C₂ with
  | nil => simp [zipDisjoint, tGateCount]
  | cons L₁ C₁ ih =>
    cases C₂ with
    | nil => simp [zipDisjoint, tGateCount]
    | cons L₂ C₂ =>
      simp only [zipDisjoint, tGateCount, List.map_cons, List.sum_cons, Layer.tGateCount,
        Layer.mergeDisjoint, List.countP_append]
      have hih := ih C₂ (disjoint_tail_of_disjoint_cons h)
      unfold tGateCount at hih
      omega

/-- A circuit and a layer on disjoint wire sets commute. -/
theorem matrix_comm_layer_of_disjoint {d n : ℕ} (C : LayeredCircuit d n) (L : Layer d n)
    (h : Disjoint (wireSet C) L.wireSet) :
    matrix C * L.matrix = L.matrix * matrix C := by
  induction C with
  | nil => simp
  | cons L' C ih =>
    have hL' : Disjoint L'.wireSet L.wireSet :=
      Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦
        Finset.disjoint_left.mp h
          ((mem_wireSet_iff (L' :: C) w).mpr ⟨L', List.mem_cons_self, hw₁⟩) hw₂
    have hC : Disjoint (wireSet C) L.wireSet :=
      Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦
        Finset.disjoint_left.mp h
          ((mem_wireSet_iff (L' :: C) w).mpr <| by
            obtain ⟨L₀, hL₀, hw₀⟩ := (mem_wireSet_iff C w).mp hw₁
            exact ⟨L₀, List.mem_cons_of_mem _ hL₀, hw₀⟩) hw₂
    simp only [matrix_cons]
    calc (matrix C * L'.matrix) * L.matrix
        = matrix C * (L'.matrix * L.matrix) := mul_assoc _ _ _
      _ = matrix C * (L.matrix * L'.matrix) := by rw [Layer.matrix_comm_of_disjoint L' L hL']
      _ = (matrix C * L.matrix) * L'.matrix := (mul_assoc _ _ _).symm
      _ = (L.matrix * matrix C) * L'.matrix := by rw [ih hC]
      _ = L.matrix * (matrix C * L'.matrix) := mul_assoc _ _ _

/-- Parallel zipping of circuits on disjoint wire sets computes the product of their unitaries. -/
theorem matrix_zipDisjoint {d n : ℕ} (C₁ C₂ : LayeredCircuit d n)
    (h : Disjoint (wireSet C₁) (wireSet C₂)) :
    matrix (zipDisjoint C₁ C₂ h) = matrix C₂ * matrix C₁ := by
  induction C₁ generalizing C₂ with
  | nil => simp [zipDisjoint]
  | cons L₁ C₁ ih =>
    cases C₂ with
    | nil => simp [zipDisjoint]
    | cons L₂ C₂ =>
      have hC₁L₂ : Disjoint (wireSet C₁) L₂.wireSet :=
        Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦
          Finset.disjoint_left.mp h
            ((mem_wireSet_iff (L₁ :: C₁) w).mpr <| by
              obtain ⟨L, hL, hw⟩ := (mem_wireSet_iff C₁ w).mp hw₁
              exact ⟨L, List.mem_cons_of_mem _ hL, hw⟩)
            ((mem_wireSet_iff (L₂ :: C₂) w).mpr ⟨L₂, List.mem_cons_self, hw₂⟩)
      simp only [zipDisjoint, matrix_cons, Layer.matrix_mergeDisjoint]
      rw [ih C₂ (disjoint_tail_of_disjoint_cons h)]
      calc (matrix C₂ * matrix C₁) * (L₂.matrix * L₁.matrix)
          = matrix C₂ * (matrix C₁ * L₂.matrix) * L₁.matrix := by simp [mul_assoc]
        _ = matrix C₂ * (L₂.matrix * matrix C₁) * L₁.matrix := by
            rw [matrix_comm_layer_of_disjoint C₁ L₂ hC₁L₂]
        _ = (matrix C₂ * L₂.matrix) * (matrix C₁ * L₁.matrix) := by simp [mul_assoc]

end LayeredCircuit

/-! ### 4. Section 2.2: Intermediate-qutrit Toffoli gate (Gokhale et al. 2019) -/

/-- Helper constructing a 1-gate layer on wires `w₀ ≠ w₁` for a 2-qudit elementary gate. -/
def layer2 {d n : ℕ} (g : ElemGate d) (ha : g.arity = 2) (w₀ w₁ : Fin n) (hne : w₀ ≠ w₁) :
    Layer d n :=
  Layer.singleton (PlacedElemGate.mk2 g ha w₀ w₁ hne)

/-- Helper computing the ket action of a single 2-qudit permutation gate placed on `w₀ ≠ w₁`. -/
theorem eval_layer2_perm_ket {d n : ℕ} (g : ElemGate d) (ha : g.arity = 2) (w₀ w₁ : Fin n)
    (hne : w₀ ≠ w₁) (σ : Equiv.Perm (Fin 2 → Fin d))
    (hgate : g.toQuditGate = ha.symm ▸ quditOfPerm σ) (x : Fin n → Fin d) :
    (layer2 g ha w₀ w₁ hne).eval (ket x) =
      ket (Function.update (Function.update x w₀ (σ (fun i ↦ if i.val = 0 then x w₀ else x w₁) 0))
        w₁ (σ (fun i ↦ if i.val = 0 then x w₀ else x w₁) 1)) := by
  let A : Fin 2 ↪ Fin n := ⟨fun i ↦ if i.val = 0 then w₀ else w₁, by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [hne.symm]⟩
  have hmat : (layer2 g ha w₀ w₁ hne).matrix = quditOfPerm (liftPerm A σ) := by
    rw [layer2, Layer.matrix_singleton]
    unfold PlacedElemGate.matrix PlacedElemGate.mk2
    have aux : ∀ (k : ℕ) (hk : k = 2) (U : QuditGate d k)
        (hU : U = hk.symm ▸ quditOfPerm σ),
        placeQudit ⟨fun i : Fin k ↦ if i.val = 0 then w₀ else w₁, by
          intro a b hab
          have ha2 : a.val < 2 := hk ▸ a.isLt
          have hb2 : b.val < 2 := hk ▸ b.isLt
          by_cases h0 : a.val = 0 <;> by_cases h1 : b.val = 0
          · exact Fin.ext (by omega)
          · simp only [h0, h1, ↓reduceIte] at hab; exact absurd hab hne
          · simp only [h0, h1, ↓reduceIte] at hab; exact absurd hab.symm hne
          · exact Fin.ext (by omega)⟩ U =
        quditOfPerm (liftPerm A σ) := by
      rintro k rfl U rfl
      exact placeQudit_quditOfPerm A σ
    exact aux g.arity ha g.toQuditGate hgate
  rw [Layer.eval, hmat, unitaryEquiv_quditOfPerm_ket]
  congr 1
  funext j
  by_cases hj1 : j = w₁
  · subst hj1
    have hA1 : A 1 = j := rfl
    rw [← hA1, liftPerm_apply_wire A σ x 1, Function.update_self]
    exact congrFun (congrArg σ (funext fun i ↦ by fin_cases i <;> rfl)) 1
  · by_cases hj0 : j = w₀
    · subst hj0
      rw [Function.update_of_ne hj1, Function.update_self]
      have hA0 : A 0 = j := rfl
      rw [← hA0, liftPerm_apply_wire A σ x 0]
      exact congrFun (congrArg σ (funext fun i ↦ by fin_cases i <;> rfl)) 0
    · have hnot : ¬∃ i, A i = j := by
        rintro ⟨i, hi⟩; fin_cases i
        · exact hj0 hi.symm
        · exact hj1 hi.symm
      rw [liftPerm_apply_of_not A σ x hnot, Function.update_of_ne hj1, Function.update_of_ne hj0]

/-- Action of a controlled 2-qudit gate `ctrlPerm2` on a ket `|x⟩`: updates only wire `w₁`. -/
theorem eval_layer2_ctrl_ket {d n : ℕ} (g : ElemGate d) (ha : g.arity = 2) (w₀ w₁ : Fin n)
    (hne : w₀ ≠ w₁) (ctrl : ℕ) (σ : Equiv.Perm (Fin d))
    (hgate : g.toQuditGate = ha.symm ▸ quditOfPerm (ctrlPerm2 ctrl σ)) (x : Fin n → Fin d) :
    (layer2 g ha w₀ w₁ hne).eval (ket x) =
      ket (Function.update x w₁ (if (x w₀).val = ctrl then σ (x w₁) else x w₁)) := by
  rw [eval_layer2_perm_ket g ha w₀ w₁ hne (ctrlPerm2 ctrl σ) hgate x]
  congr 1
  funext j
  rw [ctrlPerm2_apply_zero, ctrlPerm2_apply_one]
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
  by_cases hj1 : j = w₁
  · subst hj1; simp
  · by_cases hj0 : j = w₀
    · subst hj0; simp [hj1]
    · simp [hj1]

/-- Ket action of a single binary CNOT layer on `w₀ ≠ w₁`. -/
theorem eval_layer2_binaryCNOT_ket {d n : ℕ} (hd : 2 ≤ d) (w₀ w₁ : Fin n) (hne : w₀ ≠ w₁)
    (x : Fin n → Fin d) :
    (layer2 (.binaryCNOT hd) (ElemGate.arity_binaryCNOT hd) w₀ w₁ hne).eval (ket x) =
      ket (Function.update x w₁ (if (x w₀).val = 1 then flip01Perm hd (x w₁) else x w₁)) :=
  eval_layer2_ctrl_ket (.binaryCNOT hd) (ElemGate.arity_binaryCNOT hd) w₀ w₁ hne 1 (flip01Perm hd)
    (by change quditOfPerm (binaryCNOTPerm hd) = _; rw [binaryCNOTPerm_eq]) x

/-- Ket action of a single generalized ternary CNOT layer on `w₀ ≠ w₁`. -/
theorem eval_layer2_ternaryCNOT_ket {d n : ℕ} (hd : 3 ≤ d) (ctrl : Fin 3) (op : TernaryOp)
    (w₀ w₁ : Fin n) (hne : w₀ ≠ w₁) (x : Fin n → Fin d) :
    (layer2 (.ternaryCNOT hd ctrl op) (ElemGate.arity_ternaryCNOT hd ctrl op) w₀ w₁ hne).eval
        (ket x) =
      ket (Function.update x w₁ (if (x w₀).val = ctrl.val then op.apply hd (x w₁) else x w₁)) := by
  simpa only [TernaryOp.toPerm_apply] using
    eval_layer2_ctrl_ket (.ternaryCNOT hd ctrl op) (ElemGate.arity_ternaryCNOT hd ctrl op)
      w₀ w₁ hne ctrl.val (op.toPerm hd)
      (by change quditOfPerm (ternaryCNOTPerm hd ctrl op) = _; rw [ternaryCNOTPerm_eq]) x

/-- Ket action of a single generalized quaternary CNOT layer on `w₀ ≠ w₁`. -/
theorem eval_layer2_quaternaryCNOT_ket {d n : ℕ} (hd : 4 ≤ d) (ctrl : Fin 4) (op : QuaternaryOp)
    (w₀ w₁ : Fin n) (hne : w₀ ≠ w₁) (x : Fin n → Fin d) :
    (layer2 (.quaternaryCNOT hd ctrl op) (ElemGate.arity_quaternaryCNOT hd ctrl op) w₀ w₁ hne).eval
        (ket x) =
      ket (Function.update x w₁ (if (x w₀).val = ctrl.val then op.apply hd (x w₁) else x w₁)) := by
  simpa only [QuaternaryOp.toPerm_apply] using
    eval_layer2_ctrl_ket (.quaternaryCNOT hd ctrl op) (ElemGate.arity_quaternaryCNOT hd ctrl op)
      w₀ w₁ hne ctrl.val (op.toPerm hd)
      (by change quditOfPerm (quaternaryCNOTPerm hd ctrl op) = _; rw [quaternaryCNOTPerm_eq]) x

/-- Ket action of a single Pauli-`X` layer on wire `w`. -/
theorem eval_layer1_pauliX_ket {d n : ℕ} (hd : 2 ≤ d) (w : Fin n) (x : Fin n → Fin d) :
    (Layer.singleton (PlacedElemGate.mk1 (.pauliX hd) (ElemGate.arity_pauliX hd) w)).eval (ket x) =
      ket (Function.update x w (flip01Perm hd (x w))) := by
  let A : Fin 1 ↪ Fin n := ⟨fun _ ↦ w, fun a b _ ↦ Subsingleton.elim a b⟩
  have hmat :
      (Layer.singleton (PlacedElemGate.mk1 (.pauliX hd) (ElemGate.arity_pauliX hd) w)).matrix =
        quditOfPerm (liftPerm A (pauliXPerm hd)) := by
    rw [Layer.matrix_singleton]
    unfold PlacedElemGate.matrix PlacedElemGate.mk1 ElemGate.toQuditGate
    exact placeQudit_quditOfPerm A (pauliXPerm hd)
  rw [Layer.eval, hmat, unitaryEquiv_quditOfPerm_ket]
  congr 1; funext j
  by_cases hj : j = w
  · subst hj
    have hA0 : A 0 = j := rfl
    rw [← hA0, liftPerm_apply_wire A _ x 0]
    simp [A]
  · have hnot : ¬∃ i, A i = j := by rintro ⟨i, hi⟩; exact hj hi.symm
    rw [liftPerm_apply_of_not A _ x hnot, Function.update_of_ne hj]

/-- Wire set of a 1-wire placed gate. -/
@[simp]
theorem PlacedElemGate.wireSet_mk1 {d n : ℕ} (g : ElemGate d) (ha : g.arity = 1) (w : Fin n) :
    (PlacedElemGate.mk1 g ha w).wireSet = {w} := by
  ext j
  simp only [PlacedElemGate.wireSet, PlacedElemGate.mk1, Finset.mem_image, Finset.mem_singleton]
  constructor
  · rintro ⟨_, _, rfl⟩; rfl
  · rintro rfl; exact ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩

/-- Wire set of a 2-wire placed gate. -/
@[simp]
theorem PlacedElemGate.wireSet_mk2 {d n : ℕ} (g : ElemGate d) (ha : g.arity = 2)
    (w₀ w₁ : Fin n) (hne : w₀ ≠ w₁) :
    (PlacedElemGate.mk2 g ha w₀ w₁ hne).wireSet = {w₀, w₁} := by
  ext j
  simp only [PlacedElemGate.wireSet, PlacedElemGate.mk2, Finset.mem_image, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨i, _, hi⟩
    change (if i.val = 0 then w₀ else w₁) = j at hi
    split_ifs at hi <;> simp [hi]
  · rintro (rfl | rfl)
    · exact ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
    · exact ⟨⟨1, by omega⟩, Finset.mem_univ _, rfl⟩

@[simp]
theorem Layer.wireSet_singleton {d n : ℕ} (g : PlacedElemGate d n) :
    (Layer.singleton g).wireSet = g.wireSet := by
  ext w; simp [Layer.mem_wireSet_iff, Layer.singleton]

@[simp]
theorem Layer.gateCount_singleton {d n : ℕ} (g : PlacedElemGate d n) :
    (Layer.singleton g).gateCount = 1 := by rfl

@[simp]
theorem Layer.cnotCount_singleton {d n : ℕ} (g : PlacedElemGate d n) :
    (Layer.singleton g).cnotCount = if g.gate.isCNOT then 1 else 0 := by
  cases h : g.gate.isCNOT <;> simp [Layer.cnotCount, Layer.singleton, h]

@[simp]
theorem Layer.ternaryCNOTCount_singleton {d n : ℕ} (g : PlacedElemGate d n) :
    (Layer.singleton g).ternaryCNOTCount = if g.gate.isTernaryCNOT then 1 else 0 := by
  cases h : g.gate.isTernaryCNOT <;> simp [Layer.ternaryCNOTCount, Layer.singleton, h]

@[simp]
theorem Layer.quaternaryCNOTCount_singleton {d n : ℕ} (g : PlacedElemGate d n) :
    (Layer.singleton g).quaternaryCNOTCount = if g.gate.isQuaternaryCNOT then 1 else 0 := by
  cases h : g.gate.isQuaternaryCNOT <;> simp [Layer.quaternaryCNOTCount, Layer.singleton, h]

@[simp]
theorem Layer.tGateCount_singleton {d n : ℕ} (g : PlacedElemGate d n) :
    (Layer.singleton g).tGateCount = if g.gate.isTGate then 1 else 0 := by
  cases h : g.gate.isTGate <;> simp [Layer.tGateCount, Layer.singleton, h]

@[simp] theorem LayeredCircuit.depth_nil {d n : ℕ} :
    LayeredCircuit.depth ([] : LayeredCircuit d n) = 0 := by rfl
@[simp] theorem LayeredCircuit.depth_cons {d n : ℕ} (L : Layer d n) (C : LayeredCircuit d n) :
    LayeredCircuit.depth (L :: C) = C.depth + 1 := by rfl
@[simp] theorem LayeredCircuit.gateCount_nil {d n : ℕ} :
    LayeredCircuit.gateCount ([] : LayeredCircuit d n) = 0 := by rfl
@[simp] theorem LayeredCircuit.gateCount_cons {d n : ℕ} (L : Layer d n) (C : LayeredCircuit d n) :
    LayeredCircuit.gateCount (L :: C) = L.gateCount + C.gateCount := by rfl
@[simp] theorem LayeredCircuit.cnotCount_nil {d n : ℕ} :
    LayeredCircuit.cnotCount ([] : LayeredCircuit d n) = 0 := by rfl
@[simp] theorem LayeredCircuit.cnotCount_cons {d n : ℕ} (L : Layer d n) (C : LayeredCircuit d n) :
    LayeredCircuit.cnotCount (L :: C) = L.cnotCount + C.cnotCount := by rfl
@[simp] theorem LayeredCircuit.ternaryCNOTCount_nil {d n : ℕ} :
    LayeredCircuit.ternaryCNOTCount ([] : LayeredCircuit d n) = 0 := by rfl
@[simp] theorem LayeredCircuit.ternaryCNOTCount_cons {d n : ℕ} (L : Layer d n)
    (C : LayeredCircuit d n) :
    LayeredCircuit.ternaryCNOTCount (L :: C) = L.ternaryCNOTCount + C.ternaryCNOTCount := by rfl
@[simp] theorem LayeredCircuit.quaternaryCNOTCount_nil {d n : ℕ} :
    LayeredCircuit.quaternaryCNOTCount ([] : LayeredCircuit d n) = 0 := by rfl
@[simp] theorem LayeredCircuit.quaternaryCNOTCount_cons {d n : ℕ} (L : Layer d n)
    (C : LayeredCircuit d n) :
    LayeredCircuit.quaternaryCNOTCount (L :: C) =
      L.quaternaryCNOTCount + C.quaternaryCNOTCount := by rfl
@[simp] theorem LayeredCircuit.tGateCount_nil {d n : ℕ} :
    LayeredCircuit.tGateCount ([] : LayeredCircuit d n) = 0 := by rfl
@[simp] theorem LayeredCircuit.tGateCount_cons {d n : ℕ} (L : Layer d n) (C : LayeredCircuit d n) :
    LayeredCircuit.tGateCount (L :: C) = L.tGateCount + C.tGateCount := by rfl

@[simp]
theorem LayeredCircuit.wireSet_nil {d n : ℕ} :
    LayeredCircuit.wireSet ([] : LayeredCircuit d n) = ∅ := by rfl

@[simp]
theorem wireSet_layer2 {d n : ℕ} (g : ElemGate d) (ha : g.arity = 2)
    (w₀ w₁ : Fin n) (hne : w₀ ≠ w₁) :
    (layer2 g ha w₀ w₁ hne).wireSet = {w₀, w₁} := by
  unfold layer2; simp

@[simp]
theorem gateCount_layer2 {d n : ℕ} (g : ElemGate d) (ha : g.arity = 2)
    (w₀ w₁ : Fin n) (hne : w₀ ≠ w₁) :
    (layer2 g ha w₀ w₁ hne).gateCount = 1 := by rfl

@[simp]
theorem cnotCount_layer2 {d n : ℕ} (g : ElemGate d) (ha : g.arity = 2)
    (w₀ w₁ : Fin n) (hne : w₀ ≠ w₁) :
    (layer2 g ha w₀ w₁ hne).cnotCount = if g.isCNOT then 1 else 0 := by
  unfold layer2; simp [PlacedElemGate.mk2]

@[simp]
theorem ternaryCNOTCount_layer2 {d n : ℕ} (g : ElemGate d) (ha : g.arity = 2)
    (w₀ w₁ : Fin n) (hne : w₀ ≠ w₁) :
    (layer2 g ha w₀ w₁ hne).ternaryCNOTCount = if g.isTernaryCNOT then 1 else 0 := by
  unfold layer2; simp [PlacedElemGate.mk2]

@[simp]
theorem quaternaryCNOTCount_layer2 {d n : ℕ} (g : ElemGate d) (ha : g.arity = 2)
    (w₀ w₁ : Fin n) (hne : w₀ ≠ w₁) :
    (layer2 g ha w₀ w₁ hne).quaternaryCNOTCount = if g.isQuaternaryCNOT then 1 else 0 := by
  unfold layer2; simp [PlacedElemGate.mk2]

@[simp]
theorem tGateCount_layer2 {d n : ℕ} (g : ElemGate d) (ha : g.arity = 2)
    (w₀ w₁ : Fin n) (hne : w₀ ≠ w₁) :
    (layer2 g ha w₀ w₁ hne).tGateCount = if g.isTGate then 1 else 0 := by
  unfold layer2; simp [PlacedElemGate.mk2]

/-- Convenience builder for a single-gate layer containing a 1-qudit gate on wire `w`. -/
def layer1 {d n : ℕ} (g : ElemGate d) (ha : g.arity = 1) (w : Fin n) : Layer d n :=
  Layer.singleton (PlacedElemGate.mk1 g ha w)

@[simp]
theorem wireSet_layer1 {d n : ℕ} (g : ElemGate d) (ha : g.arity = 1) (w : Fin n) :
    (layer1 g ha w).wireSet = {w} := by
  unfold layer1; simp

@[simp]
theorem gateCount_layer1 {d n : ℕ} (g : ElemGate d) (ha : g.arity = 1) (w : Fin n) :
    (layer1 g ha w).gateCount = 1 := by rfl

@[simp]
theorem cnotCount_layer1 {d n : ℕ} (g : ElemGate d) (ha : g.arity = 1) (w : Fin n) :
    (layer1 g ha w).cnotCount = if g.isCNOT then 1 else 0 := by
  unfold layer1; simp [PlacedElemGate.mk1]

@[simp]
theorem ternaryCNOTCount_layer1 {d n : ℕ} (g : ElemGate d) (ha : g.arity = 1) (w : Fin n) :
    (layer1 g ha w).ternaryCNOTCount = if g.isTernaryCNOT then 1 else 0 := by
  unfold layer1; simp [PlacedElemGate.mk1]

@[simp]
theorem quaternaryCNOTCount_layer1 {d n : ℕ} (g : ElemGate d) (ha : g.arity = 1) (w : Fin n) :
    (layer1 g ha w).quaternaryCNOTCount = if g.isQuaternaryCNOT then 1 else 0 := by
  unfold layer1; simp [PlacedElemGate.mk1]

@[simp]
theorem tGateCount_layer1 {d n : ℕ} (g : ElemGate d) (ha : g.arity = 1) (w : Fin n) :
    (layer1 g ha w).tGateCount = if g.isTGate then 1 else 0 := by
  unfold layer1; simp [PlacedElemGate.mk1]

@[simp]
theorem Layer.wireSet_empty {d n : ℕ} : (Layer.empty d n).wireSet = ∅ := by rfl

@[simp]
theorem Layer.eval_empty {d n : ℕ} (ψ : Qudits d n) : (Layer.empty d n).eval ψ = ψ := by
  simp [Layer.eval]

@[simp]
theorem Layer.gateCount_empty {d n : ℕ} : (Layer.empty d n).gateCount = 0 := by rfl

@[simp]
theorem Layer.cnotCount_empty {d n : ℕ} : (Layer.empty d n).cnotCount = 0 := by rfl

@[simp]
theorem Layer.ternaryCNOTCount_empty {d n : ℕ} : (Layer.empty d n).ternaryCNOTCount = 0 := by rfl

@[simp]
theorem Layer.quaternaryCNOTCount_empty {d n : ℕ} :
    (Layer.empty d n).quaternaryCNOTCount = 0 := by rfl

@[simp]
theorem Layer.tGateCount_empty {d n : ℕ} : (Layer.empty d n).tGateCount = 0 := by rfl

@[simp]
theorem Layer.wireSet_mergeDisjoint {d n : ℕ} (L₁ L₂ : Layer d n)
    (h : Disjoint L₁.wireSet L₂.wireSet) :
    (Layer.mergeDisjoint L₁ L₂ h).wireSet = L₁.wireSet ∪ L₂.wireSet := by
  ext w
  simp only [Layer.mem_wireSet_iff, Layer.mergeDisjoint, List.mem_append, Finset.mem_union]
  constructor
  · rintro ⟨g, hg | hg, hw⟩
    · exact Or.inl ⟨g, hg, hw⟩
    · exact Or.inr ⟨g, hg, hw⟩
  · rintro (⟨g, hg, hw⟩ | ⟨g, hg, hw⟩)
    · exact ⟨g, Or.inl hg, hw⟩
    · exact ⟨g, Or.inr hg, hw⟩

theorem Layer.eval_mergeDisjoint {d n : ℕ} (L₁ L₂ : Layer d n)
    (h : Disjoint L₁.wireSet L₂.wireSet) (ψ : Qudits d n) :
    (Layer.mergeDisjoint L₁ L₂ h).eval ψ = L₂.eval (L₁.eval ψ) := by
  simp [Layer.eval, Layer.matrix_mergeDisjoint, unitaryEquiv_mul]

@[simp]
theorem Layer.gateCount_mergeDisjoint {d n : ℕ} (L₁ L₂ : Layer d n)
    (h : Disjoint L₁.wireSet L₂.wireSet) :
    (Layer.mergeDisjoint L₁ L₂ h).gateCount = L₁.gateCount + L₂.gateCount := by
  simp [Layer.gateCount, Layer.mergeDisjoint]

@[simp]
theorem Layer.cnotCount_mergeDisjoint {d n : ℕ} (L₁ L₂ : Layer d n)
    (h : Disjoint L₁.wireSet L₂.wireSet) :
    (Layer.mergeDisjoint L₁ L₂ h).cnotCount = L₁.cnotCount + L₂.cnotCount := by
  simp [Layer.cnotCount, Layer.mergeDisjoint]

@[simp]
theorem Layer.ternaryCNOTCount_mergeDisjoint {d n : ℕ} (L₁ L₂ : Layer d n)
    (h : Disjoint L₁.wireSet L₂.wireSet) :
    (Layer.mergeDisjoint L₁ L₂ h).ternaryCNOTCount =
      L₁.ternaryCNOTCount + L₂.ternaryCNOTCount := by
  simp [Layer.ternaryCNOTCount, Layer.mergeDisjoint]

@[simp]
theorem Layer.quaternaryCNOTCount_mergeDisjoint {d n : ℕ} (L₁ L₂ : Layer d n)
    (h : Disjoint L₁.wireSet L₂.wireSet) :
    (Layer.mergeDisjoint L₁ L₂ h).quaternaryCNOTCount =
      L₁.quaternaryCNOTCount + L₂.quaternaryCNOTCount := by
  simp [Layer.quaternaryCNOTCount, Layer.mergeDisjoint]

@[simp]
theorem Layer.tGateCount_mergeDisjoint {d n : ℕ} (L₁ L₂ : Layer d n)
    (h : Disjoint L₁.wireSet L₂.wireSet) :
    (Layer.mergeDisjoint L₁ L₂ h).tGateCount = L₁.tGateCount + L₂.tGateCount := by
  simp [Layer.tGateCount, Layer.mergeDisjoint]

@[simp]
theorem LayeredCircuit.eval_inverse_eval {d n : ℕ} (C : LayeredCircuit d n) (ψ : Qudits d n) :
    C.inverse.eval (C.eval ψ) = ψ := by
  rw [LayeredCircuit.eval, LayeredCircuit.eval, ← unitaryEquiv_mul, LayeredCircuit.matrix_inverse,
    inv_mul_cancel, unitaryEquiv_one]

@[simp]
theorem LayeredCircuit.eval_eval_inverse {d n : ℕ} (C : LayeredCircuit d n) (ψ : Qudits d n) :
    C.eval (C.inverse.eval ψ) = ψ := by
  rw [LayeredCircuit.eval, LayeredCircuit.eval, ← unitaryEquiv_mul, LayeredCircuit.matrix_inverse,
    mul_inv_cancel, unitaryEquiv_one]

@[simp]
theorem LayeredCircuit.wireSet_cons {d n : ℕ} (L : Layer d n) (C : LayeredCircuit d n) :
    LayeredCircuit.wireSet (L :: C) = L.wireSet ∪ C.wireSet := by rfl

@[simp]
theorem LayeredCircuit.wireSet_append {d n : ℕ} (C D : LayeredCircuit d n) :
    LayeredCircuit.wireSet (C ++ D) = C.wireSet ∪ D.wireSet := by
  ext w
  simp only [LayeredCircuit.mem_wireSet_iff, List.mem_append, Finset.mem_union]
  constructor
  · rintro ⟨L, hL | hL, hw⟩
    · exact Or.inl ⟨L, hL, hw⟩
    · exact Or.inr ⟨L, hL, hw⟩
  · rintro (⟨L, hL, hw⟩ | ⟨L, hL, hw⟩)
    · exact ⟨L, Or.inl hL, hw⟩
    · exact ⟨L, Or.inr hL, hw⟩

/-- Action of a wire-embedded circuit `C.mapWires e` on a computational basis ket `|x⟩` whenever
the local action on `x ∘ e` maps to `|y ∘ e⟩` and `y` agrees with `x` off the range of `e`. -/
theorem LayeredCircuit.eval_mapWires_ket {d m n : ℕ} (e : Fin m ↪ Fin n)
    (C : LayeredCircuit d m) (x y : Fin n → Fin d)
    (hlocal : C.eval (ket (x ∘ e)) = ket (y ∘ e))
    (hoff : ∀ j, (¬∃ i, e i = j) → y j = x j) :
    (C.mapWires e).eval (ket x) = ket y := by
  have hentry : ∀ u : Fin m → Fin d,
      (C.matrix : Matrix (Fin m → Fin d) (Fin m → Fin d) ℂ) u (x ∘ e) =
        if u = y ∘ e then 1 else 0 := by
    intro u
    have h := congrArg (fun v : Qudits d m ↦ v.ofLp u) hlocal
    rw [LayeredCircuit.eval, unitaryEquiv_apply, mulVec, dotProduct, ket_apply] at h
    have hsum : (∑ z : Fin m → Fin d,
        (C.matrix : Matrix _ _ ℂ) u z * (ket (x ∘ e)).ofLp z) =
        (C.matrix : Matrix _ _ ℂ) u (x ∘ e) := by
      rw [Finset.sum_eq_single (x ∘ e)]
      · simp [ket_apply]
      · intro z _ hz; simp [ket_apply, hz]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simpa [hsum] using h
  ext z
  rw [LayeredCircuit.eval, LayeredCircuit.matrix_mapWires, unitaryEquiv_apply, mulVec, dotProduct,
    ket_apply]
  have hsum : (∑ w : Fin n → Fin d,
      (placeQudit e C.matrix : Matrix _ _ ℂ) z w * (ket x).ofLp w) =
      (placeQudit e C.matrix : Matrix _ _ ℂ) z x := by
    rw [Finset.sum_eq_single x]
    · simp [ket_apply]
    · intro w _ hw; simp [ket_apply, hw]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hsum, placeQudit_apply, hentry (z ∘ e)]
  have key : z = y ↔ (∀ j, (¬∃ i, e i = j) → z j = x j) ∧ z ∘ e = y ∘ e := by
    constructor
    · rintro rfl
      exact ⟨fun j hj ↦ (hoff j hj), rfl⟩
    · rintro ⟨hzoff, hzon⟩
      funext j
      by_cases hj : ∃ i, e i = j
      · obtain ⟨i, rfl⟩ := hj; exact congrFun hzon i
      · rw [hzoff j hj, hoff j hj]
  by_cases h1 : ∀ j, (¬∃ i, e i = j) → z j = x j
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
    by_cases h2 : z ∘ e = y ∘ e
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
        ite_eq_left_iff.mpr fun h ↦ absurd (key.mpr ⟨h1, h2⟩) h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2,
        ite_eq_right_iff.mpr fun h ↦ absurd (key.mp h).2 h2]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
      ite_eq_right_iff.mpr fun h ↦ absurd (key.mp h).1 h1]

/-- Ket action of a single Hadamard layer on wire `w` applied to a qubit-encoded basis state. -/
theorem eval_layer1_hadamard_ket {d n : ℕ} (hd : 2 ≤ d) (w : Fin n) (x : Fin n → Bool) :
    (layer1 (.hadamard hd) (ElemGate.arity_hadamard hd) w).eval (ket (embedBits hd x)) =
      ((Real.sqrt 2)⁻¹ : ℂ) •
        (ket (embedBits hd (Function.update x w false)) +
          (if x w then (-1 : ℂ) else 1) • ket (embedBits hd (Function.update x w true))) := by
  let A : Fin 1 ↪ Fin n := ⟨fun _ ↦ w, fun a b _ ↦ Subsingleton.elim a b⟩
  have hmat : (layer1 (.hadamard hd) (ElemGate.arity_hadamard hd) w).matrix =
      placeQudit A (liftQubitGate1 hd Gate.hadamard) := by
    unfold layer1
    rw [Layer.matrix_singleton]
    rfl
  ext y
  rw [Layer.eval, hmat, unitaryEquiv_apply, mulVec, dotProduct]
  have hsum : (∑ z : Fin n → Fin d,
      (placeQudit A (liftQubitGate1 hd Gate.hadamard) : Matrix _ _ ℂ) y z *
        (ket (embedBits hd x)).ofLp z) =
      (placeQudit A (liftQubitGate1 hd Gate.hadamard) : Matrix _ _ ℂ) y (embedBits hd x) := by
    rw [Finset.sum_eq_single (embedBits hd x)]
    · simp [ket_apply]
    · intro z _ hz; simp [ket_apply, hz]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hsum, placeQudit_apply]
  have hxA : ((embedBits hd x ∘ A) 0).val < 2 := by
    change (embedBit hd (x w)).val < 2
    cases x w <;> simp
  have hxbit : decide (((embedBits hd x ∘ A) 0).val = 1) = x w := by
    change decide ((embedBit hd (x w)).val = 1) = x w
    cases x w <;> simp
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, ket_apply]
  by_cases hoff : ∀ j, (¬∃ i, A i = j) → y j = embedBits hd x j
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hoff h, liftQubitGate1_apply]
    by_cases hyw : (y w).val < 2
    · have hyA : ((y ∘ A) 0).val < 2 := hyw
      simp only [hyA, hxA, ↓reduceIte]
      have hhad : (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
          (fun _ ↦ decide (((y ∘ A) 0).val = 1))
          (fun _ ↦ decide (((embedBits hd x ∘ A) 0).val = 1)) =
          (if decide ((y w).val = 1) && x w then (-1 : ℂ) else 1) * ((Real.sqrt 2)⁻¹ : ℝ) := by
        rw [Gate.hadamard_apply, hxbit]; rfl
      rw [hhad]
      have h0_iff : y = embedBits hd (Function.update x w false) ↔ (y w).val = 0 := by
        constructor
        · rintro rfl; simp
        · intro hy0
          funext j
          by_cases hj : j = w
          · subst hj; exact Fin.ext (by simp [hy0])
          · have hnot : ¬∃ i, A i = j := by rintro ⟨_, rfl⟩; exact hj rfl
            rw [hoff j hnot]; simp [embedBits_coord, Function.update_of_ne hj]
      have h1_iff : y = embedBits hd (Function.update x w true) ↔ (y w).val = 1 := by
        constructor
        · rintro rfl; simp
        · intro hy1
          funext j
          by_cases hj : j = w
          · subst hj; exact Fin.ext (by simp [hy1])
          · have hnot : ¬∃ i, A i = j := by rintro ⟨_, rfl⟩; exact hj rfl
            rw [hoff j hnot]; simp [embedBits_coord, Function.update_of_ne hj]
      have hcases : (y w).val = 0 ∨ (y w).val = 1 := by omega
      rcases hcases with hy0 | hy1
      · have hne1 : ¬y = embedBits hd (Function.update x w true) := by rw [h1_iff]; omega
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (h0_iff.mpr hy0) h,
          ite_eq_right_iff.mpr fun h ↦ absurd h hne1]
        simp [hy0]
      · have hne0 : ¬y = embedBits hd (Function.update x w false) := by rw [h0_iff]; omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne0,
          ite_eq_left_iff.mpr fun h ↦ absurd (h1_iff.mpr hy1) h]
        cases x w <;> simp [hy1]
    · have hyA : ¬((y ∘ A) 0).val < 2 := hyw
      have hneA : y ∘ A ≠ embedBits hd x ∘ A := fun h ↦ by
        have := congrFun h 0; rw [this] at hyA; exact hyA hxA
      have hne0 : y ≠ embedBits hd (Function.update x w false) := by
        rintro rfl; exact hyw (by simp)
      have hne1 : y ≠ embedBits hd (Function.update x w true) := by
        rintro rfl; exact hyw (by simp)
      simp only [hyA, ↓reduceIte, hneA, hne0, hne1, mul_zero, add_zero]
  · have hne0 : y ≠ embedBits hd (Function.update x w false) := by
      rintro rfl
      apply hoff
      intro j hj
      have hjw : j ≠ w := fun h ↦ hj ⟨0, h.symm⟩
      simp [embedBits_coord, Function.update_of_ne hjw]
    have hne1 : y ≠ embedBits hd (Function.update x w true) := by
      rintro rfl
      apply hoff
      intro j hj
      have hjw : j ≠ w := fun h ↦ hj ⟨0, h.symm⟩
      simp [embedBits_coord, Function.update_of_ne hjw]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hoff,
      ite_eq_right_iff.mpr fun h ↦ absurd h hne0,
      ite_eq_right_iff.mpr fun h ↦ absurd h hne1]
    simp

/-- Ket action of `layer1 (.pauliX hd)` on a computational basis ket `|x⟩`. -/
theorem eval_layer1_pauliX_ket' {d n : ℕ} (hd : 2 ≤ d) (w : Fin n) (x : Fin n → Fin d) :
    (layer1 (.pauliX hd) (ElemGate.arity_pauliX hd) w).eval (ket x) =
      ket (Function.update x w (flip01Perm hd (x w))) :=
  eval_layer1_pauliX_ket hd w x

theorem LayeredCircuit.ternaryCNOTCount_le_gateCount {d n : ℕ} (C : LayeredCircuit d n) :
    C.ternaryCNOTCount ≤ C.gateCount := by
  induction C with
  | nil => simp
  | cons L C ih =>
    have hL : L.ternaryCNOTCount ≤ L.gateCount := List.countP_le_length
    simp only [LayeredCircuit.ternaryCNOTCount_cons, LayeredCircuit.gateCount_cons]
    omega

theorem LayeredCircuit.quaternaryCNOTCount_le_gateCount {d n : ℕ} (C : LayeredCircuit d n) :
    C.quaternaryCNOTCount ≤ C.gateCount := by
  induction C with
  | nil => simp
  | cons L C ih =>
    have hL : L.quaternaryCNOTCount ≤ L.gateCount := List.countP_le_length
    simp only [LayeredCircuit.quaternaryCNOTCount_cons, LayeredCircuit.gateCount_cons]
    omega

end Papers.arxiv_2304_03050

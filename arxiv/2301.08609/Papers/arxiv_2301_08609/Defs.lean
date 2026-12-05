module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niall F. Robertson, Albert Akhriev, Jiri
   Vala, Sergiy Zhuk, "Approximate Quantum Compiling for Quantum Simulation: A Tensor Network
   based approach", arXiv:2301.08609, https://arxiv.org/abs/2301.08609, DOI:
   https://doi.org/10.1145/3731251. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
public import CslibFrontier.Foundations.Quantum.Clifford
public import CslibFrontier.Foundations.Quantum.Pauli
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core definitions for `arXiv:2301.08609` (`AQCtensor`)

This module defines the mathematical objects of Robertson, Akhriev, Vala, and Zhuk,
*Approximate Quantum Compiling for Quantum Simulation: A Tensor Network based approach*
(`arXiv:2301.08609`), built directly on canonical `CslibFrontier` quantum circuits and Pauli
operators (`Cslib.Quantum.*`) and Mathlib's matrix exponential (`NormedSpace.exp`).

## Main definitions

* **Spin-1/2 & XYZ chain (§2.1, Eq. (1)–(4))**: `spinX`, `spinY`, `spinZ`, single-site operator
  lift `siteOp`, `XYZParams`, `twoSiteTerm`, `xyzHamiltonian`, `xxzParams`, `xxxParams`,
  `oddBondHamiltonian`, `evenBondHamiltonian`, `fieldHamiltonian`, `exactTimeEvolution`,
  `schrodingerState`, `neelState`, and the symmetric second-order Suzuki–Trotter operator
  `suzukiTrotter2`.
* **Matrix Product States (§2.2, Eq. (5)–(6); §3, Eq. (9)–(11))**: `MatrixProductState`,
  `mpsPrefixVec`, `mpsAmplitude`, `mpsState`, left-to-right contraction `mpsEnv`, transfer-matrix
  product `mpsTransferMatrix`, and `stateFidelity`.
* **Parametric CNOT-block circuits, brickwork & staircase layouts (§1 Fig. 1, §3 Fig. 7–8,
  Alg. 1, App. A Eq. (12))**: `rotXMatrix`, `rotYMatrix`, `rotZMatrix`, `rotXGate`, `rotYGate`,
  `rotZGate`, `eulerSingleQubit`, `cnotBlockGate`, `CnotSpec`, `paramCircuit`, `circuitWireTimes`,
  `circuitDepth`, `brickworkCnotLayout`, `staircaseLayout`, and `aqcTensorOutput`.
* **Hilbert–Schmidt & local cost functions (§3 Eq. (7)–(8), App. A Eq. (13)–(16))**:
  `zeroState`, `bitFlipOp`, `hilbertSchmidtStateCost`, `localHilbertSchmidtCost`,
  `truncatedLocalCost`, `truncatedLocalCost1`, `marginalizedCost`, and `rxProductAnsatz`.
-/

public section

namespace Papers.arxiv_2301_08609

open Matrix Finset Cslib.Quantum
open scoped ComplexOrder Kronecker

/-! ### Spin-1/2 operators and single-site embeddings (§2.1) -/

/-- Spin-1/2 operator `S^x = σ^x / 2` on one qubit (`Bool`), following §2.1 (`main.tex:90`). -/
noncomputable def spinX : Matrix Bool Bool ℂ :=
  ((2 : ℂ)⁻¹) • pauliX

/-- Spin-1/2 operator `S^y = σ^y / 2` on one qubit (`Bool`), following §2.1 (`main.tex:90`). -/
noncomputable def spinY : Matrix Bool Bool ℂ :=
  ((2 : ℂ)⁻¹) • pauliY

/-- Spin-1/2 operator `S^z = σ^z / 2` on one qubit (`Bool`), following §2.1 (`main.tex:90`). -/
noncomputable def spinZ : Matrix Bool Bool ℂ :=
  ((2 : ℂ)⁻¹) • pauliZ

theorem spinX_eq : spinX = ((2 : ℂ)⁻¹) • pauliX := by rfl

theorem spinY_eq : spinY = ((2 : ℂ)⁻¹) • pauliY := by rfl

theorem spinZ_eq : spinZ = ((2 : ℂ)⁻¹) • pauliZ := by rfl

theorem spinX_apply (b c : Bool) : spinX b c = if b = !c then (2 : ℂ)⁻¹ else 0 := by
  simp [spinX, pauliX_apply]

theorem spinY_apply (b c : Bool) :
    spinY b c = if b = c then 0 else if b then Complex.I / 2 else -(Complex.I / 2) := by
  cases b <;> cases c <;> simp [spinY, pauliY_apply, div_eq_inv_mul]

theorem spinZ_apply (b c : Bool) :
    spinZ b c = if b = c then (if b then -(2 : ℂ)⁻¹ else (2 : ℂ)⁻¹) else 0 := by
  cases b <;> cases c <;> simp [spinZ, pauliZ_apply]

/-- Lift a single-qubit matrix `M` to act on site `i` of an `L`-qubit register `Fin L → Bool`
and as the identity on all other sites. -/
noncomputable def siteOp (L : ℕ) (i : Fin L) (M : Matrix Bool Bool ℂ) :
    Matrix (Fin L → Bool) (Fin L → Bool) ℂ :=
  fun y x => if ∀ j, j ≠ i → y j = x j then M (y i) (x i) else 0

theorem siteOp_apply (L : ℕ) (i : Fin L) (M : Matrix Bool Bool ℂ) (y x : Fin L → Bool) :
    siteOp L i M y x = if ∀ j, j ≠ i → y j = x j then M (y i) (x i) else 0 := by
  rfl

/-- Lift a two-qubit matrix `M` on `Fin 2 → Bool` to act on distinct sites `w 0, w 1` of an
`L`-qubit register and as the identity on all other sites. -/
noncomputable def twoSiteOp {L : ℕ} (w : Fin 2 ↪ Fin L)
    (M : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) :
    Matrix (Fin L → Bool) (Fin L → Bool) ℂ :=
  fun y x => if ∀ j, (¬∃ k, w k = j) → y j = x j then M (y ∘ w) (x ∘ w) else 0

theorem twoSiteOp_apply {L : ℕ} (w : Fin 2 ↪ Fin L)
    (M : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) (y x : Fin L → Bool) :
    twoSiteOp w M y x = if ∀ j, (¬∃ k, w k = j) → y j = x j then M (y ∘ w) (x ∘ w) else 0 := by
  rfl

/-- Embedding of the single wire `i : Fin n` as `Fin 1 ↪ Fin n`. -/
def singleWire {n : ℕ} (i : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => i, fun a b _ => Subsingleton.elim a b⟩

@[simp] theorem singleWire_apply {n : ℕ} (i : Fin n) (k : Fin 1) : singleWire i k = i := by
  rfl

/-- Ordered pair of distinct wires `(ctrl, tgt)` as `Fin 2 ↪ Fin n`. -/
def pairWires {n : ℕ} (ctrl tgt : Fin n) (hne : ctrl ≠ tgt) : Fin 2 ↪ Fin n :=
  ⟨fun k => if k = 0 then ctrl else tgt, by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab hne
    · exact absurd hab.symm hne
    · rfl⟩

@[simp] theorem pairWires_zero {n : ℕ} (ctrl tgt : Fin n) (hne : ctrl ≠ tgt) :
    pairWires ctrl tgt hne 0 = ctrl := by
  rfl

@[simp] theorem pairWires_one {n : ℕ} (ctrl tgt : Fin n) (hne : ctrl ≠ tgt) :
    pairWires ctrl tgt hne 1 = tgt := by
  rfl

/-- Adjacent wire pair `(i, i + 1)` in an `L`-qubit spin chain. -/
def adjacentWires {L : ℕ} (i : ℕ) (hi : i + 1 < L) : Fin 2 ↪ Fin L :=
  pairWires ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩ (by simp [Fin.ext_iff])

@[simp] theorem adjacentWires_zero {L : ℕ} (i : ℕ) (hi : i + 1 < L) :
    adjacentWires i hi 0 = ⟨i, Nat.lt_of_succ_lt hi⟩ := by
  rfl

@[simp] theorem adjacentWires_one {L : ℕ} (i : ℕ) (hi : i + 1 < L) :
    adjacentWires i hi 1 = ⟨i + 1, hi⟩ := by
  rfl

/-! ### Single-qubit rotation gates and CNOT blocks (§2.1, §3, App. A) -/

/-- Single-qubit X-rotation matrix `R_x(θ) = exp(-i θ σ^x / 2)`. -/
noncomputable def rotXMatrix (θ : ℝ) : Matrix Bool Bool ℂ :=
  fun b c => if b = c then (Real.cos (θ / 2) : ℂ) else -Complex.I * (Real.sin (θ / 2) : ℂ)

/-- Single-qubit Y-rotation matrix `R_y(θ) = exp(-i θ σ^y / 2)`. -/
noncomputable def rotYMatrix (θ : ℝ) : Matrix Bool Bool ℂ :=
  fun b c =>
    if b = c then (Real.cos (θ / 2) : ℂ)
    else if b then (Real.sin (θ / 2) : ℂ) else -(Real.sin (θ / 2) : ℂ)

/-- Single-qubit Z-rotation matrix `R_z(θ) = exp(-i θ σ^z / 2)`. -/
noncomputable def rotZMatrix (θ : ℝ) : Matrix Bool Bool ℂ :=
  fun b c =>
    if b = c then
      if b then Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
      else Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ))
    else 0

theorem rotXMatrix_apply (θ : ℝ) (b c : Bool) :
    rotXMatrix θ b c =
      if b = c then (Real.cos (θ / 2) : ℂ) else -Complex.I * (Real.sin (θ / 2) : ℂ) := by
  rfl

theorem rotYMatrix_apply (θ : ℝ) (b c : Bool) :
    rotYMatrix θ b c =
      if b = c then (Real.cos (θ / 2) : ℂ)
      else if b then (Real.sin (θ / 2) : ℂ) else -(Real.sin (θ / 2) : ℂ) := by
  rfl

theorem rotZMatrix_apply (θ : ℝ) (b c : Bool) :
    rotZMatrix θ b c =
      if b = c then
        if b then Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
        else Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ))
      else 0 := by
  rfl

private theorem cos_sq_add_sin_sq_complex (x : ℝ) :
    (Real.cos x : ℂ) ^ 2 + (Real.sin x : ℂ) ^ 2 = 1 := by
  exact_mod_cast Real.cos_sq_add_sin_sq x

theorem rotXMatrix_mem_unitaryGroup (θ : ℝ) : rotXMatrix θ ∈ unitaryGroup Bool ℂ := by
  rw [mem_unitaryGroup_iff]
  ext b c
  cases b <;> cases c <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, star_eq_conjTranspose, conjTranspose_apply,
      rotXMatrix_apply, Matrix.one_apply, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      Complex.star_def, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  · linear_combination cos_sq_add_sin_sq_complex (θ / 2) -
      (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq
  · ring
  · ring
  · linear_combination cos_sq_add_sin_sq_complex (θ / 2) -
      (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq

theorem rotYMatrix_mem_unitaryGroup (θ : ℝ) : rotYMatrix θ ∈ unitaryGroup Bool ℂ := by
  rw [mem_unitaryGroup_iff]
  ext b c
  cases b <;> cases c <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, star_eq_conjTranspose, conjTranspose_apply,
      rotYMatrix_apply, Matrix.one_apply, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      Complex.star_def, map_neg, Complex.conj_ofReal]
  · linear_combination cos_sq_add_sin_sq_complex (θ / 2)
  · ring
  · ring
  · linear_combination cos_sq_add_sin_sq_complex (θ / 2)

theorem rotZMatrix_mem_unitaryGroup (θ : ℝ) : rotZMatrix θ ∈ unitaryGroup Bool ℂ := by
  rw [mem_unitaryGroup_iff]
  ext b c
  cases b <;> cases c <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, star_eq_conjTranspose, conjTranspose_apply,
      rotZMatrix_apply, Matrix.one_apply, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      Complex.star_def, map_zero, mul_zero, zero_mul, add_zero, zero_add, ← Complex.exp_conj,
      map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg, ← Complex.exp_add]
  · simp
  · simp

/-- Convert a unitary `Bool × Bool` matrix into a 1-qubit `Cslib.Quantum.Gate 1`. -/
noncomputable def gateOfBoolUnitary (U : Matrix Bool Bool ℂ) (hU : U ∈ unitaryGroup Bool ℂ) :
    Gate 1 :=
  ⟨U.submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    submatrix_equiv_mem_unitary.mpr hU⟩

theorem gateOfBoolUnitary_apply (U : Matrix Bool Bool ℂ) (hU : U ∈ unitaryGroup Bool ℂ)
    (y x : Fin 1 → Bool) :
    (gateOfBoolUnitary U hU : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x = U (y 0) (x 0) := by
  rfl

/-- Single-qubit X-rotation gate `R_x(θ) : Gate 1`. -/
noncomputable def rotXGate (θ : ℝ) : Gate 1 :=
  gateOfBoolUnitary (rotXMatrix θ) (rotXMatrix_mem_unitaryGroup θ)

/-- Single-qubit Y-rotation gate `R_y(θ) : Gate 1`. -/
noncomputable def rotYGate (θ : ℝ) : Gate 1 :=
  gateOfBoolUnitary (rotYMatrix θ) (rotYMatrix_mem_unitaryGroup θ)

/-- Single-qubit Z-rotation gate `R_z(θ) : Gate 1`. -/
noncomputable def rotZGate (θ : ℝ) : Gate 1 :=
  gateOfBoolUnitary (rotZMatrix θ) (rotZMatrix_mem_unitaryGroup θ)

theorem rotXGate_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (rotXGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x = rotXMatrix θ (y 0) (x 0) := by
  rfl

theorem rotYGate_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (rotYGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x = rotYMatrix θ (y 0) (x 0) := by
  rfl

theorem rotZGate_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (rotZGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x = rotZMatrix θ (y 0) (x 0) := by
  rfl

/-- Initial single-qubit Euler gate `R_z(θ₁) R_y(θ₂) R_z(θ₃)` (App. A, Eq. (12), `main.tex:279`). -/
noncomputable def eulerSingleQubit (θ₁ θ₂ θ₃ : ℝ) : Gate 1 :=
  rotZGate θ₁ * rotYGate θ₂ * rotZGate θ₃

theorem eulerSingleQubit_eq (θ₁ θ₂ θ₃ : ℝ) :
    eulerSingleQubit θ₁ θ₂ θ₃ = rotZGate θ₁ * rotYGate θ₂ * rotZGate θ₃ := by
  rfl

/-- Two-qubit Kronecker product of two single-qubit gates, indexed by `Fin 2 → Bool`. -/
noncomputable def tensorGate1 (U V : Gate 1) : Gate 2 :=
  place (singleWire (0 : Fin 2)) U * place (singleWire (1 : Fin 2)) V

theorem tensorGate1_apply (U V : Gate 1) (y x : Fin 2 → Bool) :
    (tensorGate1 U V : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      (U : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y 0) (fun _ => x 0) *
        (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => y 1) (fun _ => x 1) := by
  change ((place (singleWire (0 : Fin 2)) U : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) *
      (place (singleWire (1 : Fin 2)) V : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)) y x = _
  rw [Matrix.mul_apply]
  let z0 : Fin 2 → Bool := fun k => if k = 0 then x 0 else y 1
  rw [Finset.sum_eq_single z0]
  · rw [place_apply, place_apply]
    have h0 : ∀ j : Fin 2, (¬∃ i : Fin 1, singleWire (0 : Fin 2) i = j) → y j = z0 j := by
      intro j hj
      fin_cases j
      · exact absurd ⟨0, rfl⟩ hj
      · rfl
    have h1 : ∀ j : Fin 2, (¬∃ i : Fin 1, singleWire (1 : Fin 2) i = j) → z0 j = x j := by
      intro j hj
      fin_cases j
      · rfl
      · exact absurd ⟨0, rfl⟩ hj
    rw [ite_eq_left h0, ite_eq_left h1]
    have hc1 : y ∘ singleWire (0 : Fin 2) = fun _ => y 0 := rfl
    have hc2 : z0 ∘ singleWire (0 : Fin 2) = fun _ => x 0 := rfl
    have hc3 : z0 ∘ singleWire (1 : Fin 2) = fun _ => y 1 := rfl
    have hc4 : x ∘ singleWire (1 : Fin 2) = fun _ => x 1 := rfl
    rw [hc1, hc2, hc3, hc4]
  · intro z _ hz
    rw [place_apply, place_apply]
    by_cases h1 : z 1 = y 1
    · by_cases h0 : z 0 = x 0
      · exfalso
        apply hz
        funext k
        fin_cases k
        · exact h0
        · exact h1
      · have hnot : ¬(∀ j : Fin 2, (¬∃ i : Fin 1, singleWire (1 : Fin 2) i = j) → z j = x j) := by
          intro h
          exact h0 (h 0 (by rintro ⟨i, hi⟩; simp [singleWire_apply] at hi))
        rw [ite_eq_right hnot, mul_zero]
    · have hnot : ¬(∀ j : Fin 2, (¬∃ i : Fin 1, singleWire (0 : Fin 2) i = j) → y j = z j) := by
        intro h
        exact h1 (h 1 (by rintro ⟨i, hi⟩; simp [singleWire_apply] at hi)).symm
      rw [ite_eq_right hnot, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ z0) h

/-- Four-parameter CNOT block `CU(θ₁, θ₂, θ₃, θ₄)` acting on control wire `0` and target wire `1`
as `(R_y(θ₁) R_z(θ₂) ⊗ R_z(θ₃) R_y(θ₄)) · CNOT_{0 → 1}` (Fig. 7, App. A `main.tex:274–281`). -/
noncomputable def cnotBlockGate (θ₁ θ₂ θ₃ θ₄ : ℝ) : Gate 2 :=
  tensorGate1 (rotYGate θ₁ * rotZGate θ₂) (rotZGate θ₃ * rotYGate θ₄) * Gate.cnot

theorem cnotBlockGate_eq (θ₁ θ₂ θ₃ θ₄ : ℝ) :
    cnotBlockGate θ₁ θ₂ θ₃ θ₄ =
      tensorGate1 (rotYGate θ₁ * rotZGate θ₂) (rotZGate θ₃ * rotYGate θ₄) * Gate.cnot := by
  rfl

/-- Placed four-parameter CNOT block `CU_{ctrl, tgt}(θ)` inside an `n`-qubit circuit. -/
noncomputable def placedCnotBlock {n : ℕ} (ctrl tgt : Fin n) (hne : ctrl ≠ tgt)
    (θ : Fin 4 → ℝ) : PlacedGate n :=
  ⟨2, cnotBlockGate (θ 0) (θ 1) (θ 2) (θ 3), pairWires ctrl tgt hne⟩

@[simp] theorem placedCnotBlock_arity {n : ℕ} (ctrl tgt : Fin n) (hne : ctrl ≠ tgt)
    (θ : Fin 4 → ℝ) : (placedCnotBlock ctrl tgt hne θ).arity = 2 := by
  rfl

theorem placedCnotBlock_eq {n : ℕ} (ctrl tgt : Fin n) (hne : ctrl ≠ tgt) (θ : Fin 4 → ℝ) :
    placedCnotBlock ctrl tgt hne θ =
      ⟨2, cnotBlockGate (θ 0) (θ 1) (θ 2) (θ 3), pairWires ctrl tgt hne⟩ := by
  rfl

/-! ### Spin-chain XYZ Hamiltonian and second-order Suzuki–Trotter operator (§2.1) -/

/-- Coupling and longitudinal-field parameters of the 1D `L`-site spin-chain XYZ Hamiltonian
`H_XYZ` in Eq. (1) (`main.tex:86–88`). -/
@[ext]
structure XYZParams (L : ℕ) where
  /-- Nearest-neighbor `S^x_i S^x_{i+1}` coupling `α_i` for `i ∈ {0, ..., L - 2}`. -/
  alpha : Fin (L - 1) → ℝ
  /-- Nearest-neighbor `S^y_i S^y_{i+1}` coupling `β_i` for `i ∈ {0, ..., L - 2}`. -/
  beta : Fin (L - 1) → ℝ
  /-- Nearest-neighbor `S^z_i S^z_{i+1}` coupling `Δ_i` for `i ∈ {0, ..., L - 2}`. -/
  delta : Fin (L - 1) → ℝ
  /-- On-site longitudinal magnetic field `h_i` for `i ∈ {0, ..., L - 1}`. -/
  field : Fin L → ℝ

/-- XXZ specialization (`α_i = β_i = 1`, `main.tex:90`). -/
def xxzParams (L : ℕ) (delta : Fin (L - 1) → ℝ) (field : Fin L → ℝ) : XYZParams L where
  alpha := fun _ => 1
  beta := fun _ => 1
  delta := delta
  field := field

/-- XXX specialization (`α_i = β_i = Δ_i = 1`, `main.tex:90`). -/
def xxxParams (L : ℕ) (field : Fin L → ℝ) : XYZParams L where
  alpha := fun _ => 1
  beta := fun _ => 1
  delta := fun _ => 1
  field := field

@[simp] theorem xxzParams_alpha (L : ℕ) (delta : Fin (L - 1) → ℝ) (field : Fin L → ℝ) :
    (xxzParams L delta field).alpha = fun _ => 1 := by rfl

@[simp] theorem xxzParams_beta (L : ℕ) (delta : Fin (L - 1) → ℝ) (field : Fin L → ℝ) :
    (xxzParams L delta field).beta = fun _ => 1 := by rfl

@[simp] theorem xxzParams_delta (L : ℕ) (delta : Fin (L - 1) → ℝ) (field : Fin L → ℝ) :
    (xxzParams L delta field).delta = delta := by rfl

@[simp] theorem xxzParams_field (L : ℕ) (delta : Fin (L - 1) → ℝ) (field : Fin L → ℝ) :
    (xxzParams L delta field).field = field := by rfl

@[simp] theorem xxxParams_alpha (L : ℕ) (field : Fin L → ℝ) :
    (xxxParams L field).alpha = fun _ => 1 := by rfl

@[simp] theorem xxxParams_beta (L : ℕ) (field : Fin L → ℝ) :
    (xxxParams L field).beta = fun _ => 1 := by rfl

@[simp] theorem xxxParams_delta (L : ℕ) (field : Fin L → ℝ) :
    (xxxParams L field).delta = fun _ => 1 := by rfl

@[simp] theorem xxxParams_field (L : ℕ) (field : Fin L → ℝ) :
    (xxxParams L field).field = field := by rfl

/-- Nearest-neighbor two-site interaction term
`h_{i, i+1} = α_i S^x_i S^x_{i+1} + β_i S^y_i S^y_{i+1} + Δ_i S^z_i S^z_{i+1}` (`main.tex:101`). -/
noncomputable def twoSiteTerm {L : ℕ} (p : XYZParams L) (i : Fin (L - 1)) :
    Matrix (Fin L → Bool) (Fin L → Bool) ℂ :=
  have hi1 : i.1 + 1 < L := by omega
  let s0 : Fin L := ⟨i.1, Nat.lt_of_succ_lt hi1⟩
  let s1 : Fin L := ⟨i.1 + 1, hi1⟩
  (p.alpha i : ℂ) • (siteOp L s0 spinX * siteOp L s1 spinX) +
    (p.beta i : ℂ) • (siteOp L s0 spinY * siteOp L s1 spinY) +
    (p.delta i : ℂ) • (siteOp L s0 spinZ * siteOp L s1 spinZ)

theorem twoSiteTerm_eq {L : ℕ} (p : XYZParams L) (i : Fin (L - 1)) (hi1 : i.1 + 1 < L) :
    twoSiteTerm p i =
      (p.alpha i : ℂ) • (siteOp L ⟨i.1, Nat.lt_of_succ_lt hi1⟩ spinX *
          siteOp L ⟨i.1 + 1, hi1⟩ spinX) +
        (p.beta i : ℂ) • (siteOp L ⟨i.1, Nat.lt_of_succ_lt hi1⟩ spinY *
          siteOp L ⟨i.1 + 1, hi1⟩ spinY) +
        (p.delta i : ℂ) • (siteOp L ⟨i.1, Nat.lt_of_succ_lt hi1⟩ spinZ *
          siteOp L ⟨i.1 + 1, hi1⟩ spinZ) := by
  rfl

/-- Local two-qubit interaction matrix `α S^x ⊗ S^x + β S^y ⊗ S^y + Δ S^z ⊗ S^z` on 2 qubits. -/
noncomputable def localTwoSiteTerm (α β Δ : ℝ) : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  (α : ℂ) • (siteOp 2 0 spinX * siteOp 2 1 spinX) +
    (β : ℂ) • (siteOp 2 0 spinY * siteOp 2 1 spinY) +
    (Δ : ℂ) • (siteOp 2 0 spinZ * siteOp 2 1 spinZ)

theorem localTwoSiteTerm_eq (α β Δ : ℝ) :
    localTwoSiteTerm α β Δ =
      (α : ℂ) • (siteOp 2 0 spinX * siteOp 2 1 spinX) +
        (β : ℂ) • (siteOp 2 0 spinY * siteOp 2 1 spinY) +
        (Δ : ℂ) • (siteOp 2 0 spinZ * siteOp 2 1 spinZ) := by
  rfl

/-- Full XYZ spin-chain Hamiltonian
`H_XYZ = -∑_{i=0}^{L-2} h_{i,i+1} + ∑_{i=0}^{L-1} h_i S^z_i` (Eq. (1), `main.tex:86–88`). -/
noncomputable def xyzHamiltonian {L : ℕ} (p : XYZParams L) :
    Matrix (Fin L → Bool) (Fin L → Bool) ℂ :=
  -(∑ i : Fin (L - 1), twoSiteTerm p i) +
    ∑ i : Fin L, (p.field i : ℂ) • siteOp L i spinZ

/-- Odd-bond Hamiltonian `H_1 = -∑_{i odd} h_{i, i+1}` (`main.tex:101`). -/
noncomputable def oddBondHamiltonian {L : ℕ} (p : XYZParams L) :
    Matrix (Fin L → Bool) (Fin L → Bool) ℂ :=
  -(∑ i : Fin (L - 1) with i.1 % 2 = 1, twoSiteTerm p i)

/-- Even-bond Hamiltonian `H_2 = -∑_{i even} h_{i, i+1}` (`main.tex:101`). -/
noncomputable def evenBondHamiltonian {L : ℕ} (p : XYZParams L) :
    Matrix (Fin L → Bool) (Fin L → Bool) ℂ :=
  -(∑ i : Fin (L - 1) with i.1 % 2 = 0, twoSiteTerm p i)

/-- Longitudinal-field Hamiltonian `H_Z = ∑_{i=0}^{L-1} h_i S^z_i` (`main.tex:101`). -/
noncomputable def fieldHamiltonian {L : ℕ} (p : XYZParams L) :
    Matrix (Fin L → Bool) (Fin L → Bool) ℂ :=
  ∑ i : Fin L, (p.field i : ℂ) • siteOp L i spinZ

theorem xyzHamiltonian_eq {L : ℕ} (p : XYZParams L) :
    xyzHamiltonian p =
      -(∑ i : Fin (L - 1), twoSiteTerm p i) + ∑ i : Fin L, (p.field i : ℂ) • siteOp L i spinZ := by
  rfl

theorem oddBondHamiltonian_eq {L : ℕ} (p : XYZParams L) :
    oddBondHamiltonian p = -(∑ i : Fin (L - 1) with i.1 % 2 = 1, twoSiteTerm p i) := by
  rfl

theorem evenBondHamiltonian_eq {L : ℕ} (p : XYZParams L) :
    evenBondHamiltonian p = -(∑ i : Fin (L - 1) with i.1 % 2 = 0, twoSiteTerm p i) := by
  rfl

theorem fieldHamiltonian_eq {L : ℕ} (p : XYZParams L) :
    fieldHamiltonian p = ∑ i : Fin L, (p.field i : ℂ) • siteOp L i spinZ := by
  rfl

/-- Exact Schrödinger time-evolution operator `U(t) = exp(-i H_XYZ t)` (Eq. (2), `main.tex:95`). -/
noncomputable def exactTimeEvolution {L : ℕ} (p : XYZParams L) (t : ℝ) :
    Matrix (Fin L → Bool) (Fin L → Bool) ℂ :=
  NormedSpace.exp (-(Complex.I * (t : ℂ)) • xyzHamiltonian p)

theorem exactTimeEvolution_eq {L : ℕ} (p : XYZParams L) (t : ℝ) :
    exactTimeEvolution p t = NormedSpace.exp (-(Complex.I * (t : ℂ)) • xyzHamiltonian p) := by
  rfl

/-- Time-evolved Schrödinger state `|ψ(t)⟩ = e^{-i H_XYZ t} |ψ(0)⟩` (Eq. (2), `main.tex:95`). -/
noncomputable def schrodingerState {L : ℕ} (p : XYZParams L) (t : ℝ) (ψ₀ : Qubits L) : Qubits L :=
  Matrix.toEuclideanCLM (n := Fin L → Bool) (𝕜 := ℂ) (exactTimeEvolution p t) ψ₀

theorem schrodingerState_eq {L : ℕ} (p : XYZParams L) (t : ℝ) (ψ₀ : Qubits L) :
    schrodingerState p t ψ₀ =
      Matrix.toEuclideanCLM (n := Fin L → Bool) (𝕜 := ℂ) (exactTimeEvolution p t) ψ₀ := by
  rfl

/-- Néel bitstring `1010...10` on `L` qubits (`main.tex:98`). -/
def neelBitstring (L : ℕ) : Fin L → Bool :=
  fun i => decide (i.1 % 2 = 0)

theorem neelBitstring_apply (L : ℕ) (i : Fin L) :
    neelBitstring L i = decide (i.1 % 2 = 0) := by
  rfl

/-- Néel product state `|1010...10⟩` on `L` qubits (`main.tex:98`). -/
noncomputable def neelState (L : ℕ) : Qubits L :=
  ket (neelBitstring L)

theorem neelState_eq (L : ℕ) : neelState L = ket (neelBitstring L) := by
  rfl

/-- Two-site evolution unitary `U_{i, i+1}(dt) = exp(i h_{i, i+1} dt)` (`main.tex:101`). -/
noncomputable def twoSiteUnitary {L : ℕ} (p : XYZParams L) (i : Fin (L - 1)) (dt : ℝ) :
    Matrix (Fin L → Bool) (Fin L → Bool) ℂ :=
  NormedSpace.exp ((Complex.I * (dt : ℂ)) • twoSiteTerm p i)

theorem twoSiteUnitary_eq {L : ℕ} (p : XYZParams L) (i : Fin (L - 1)) (dt : ℝ) :
    twoSiteUnitary p i dt = NormedSpace.exp ((Complex.I * (dt : ℂ)) • twoSiteTerm p i) := by
  rfl

/-- Single-site half-step field unitary `exp(-i/2 h_j S^z_j dt)` (`main.tex:105`). -/
noncomputable def fieldHalfUnitary {L : ℕ} (p : XYZParams L) (j : Fin L) (dt : ℝ) :
    Matrix (Fin L → Bool) (Fin L → Bool) ℂ :=
  NormedSpace.exp (-(Complex.I * ((dt / 2 : ℝ) : ℂ) * (p.field j : ℂ)) • siteOp L j spinZ)

theorem fieldHalfUnitary_eq {L : ℕ} (p : XYZParams L) (j : Fin L) (dt : ℝ) :
    fieldHalfUnitary p j dt =
      NormedSpace.exp
        (-(Complex.I * ((dt / 2 : ℝ) : ℂ) * (p.field j : ℂ)) • siteOp L j spinZ) := by
  rfl

/-- Even-bond half-step layer `∏_{j=0}^{m-1} U_{2j, 2j+1}(dt / 2)` for `L = 2m` (`main.tex:105`). -/
noncomputable def trotterEvenHalf {m : ℕ} (p : XYZParams (2 * m)) (dt : ℝ) :
    Matrix (Fin (2 * m) → Bool) (Fin (2 * m) → Bool) ℂ :=
  (List.finRange m).foldr
    (fun j acc => twoSiteUnitary p ⟨2 * j.1, by omega⟩ (dt / 2) * acc) 1

/-- Even-bond full-step layer `∏_{j=0}^{m-1} U_{2j, 2j+1}(dt)` for `L = 2m` (`main.tex:115`). -/
noncomputable def trotterEvenFull {m : ℕ} (p : XYZParams (2 * m)) (dt : ℝ) :
    Matrix (Fin (2 * m) → Bool) (Fin (2 * m) → Bool) ℂ :=
  (List.finRange m).foldr
    (fun j acc => twoSiteUnitary p ⟨2 * j.1, by omega⟩ dt * acc) 1

/-- Longitudinal-field half-step layer `∏_{j=0}^{L-1} exp(-i/2 h_j S^z_j dt)` (`main.tex:105`). -/
noncomputable def trotterFieldHalf {L : ℕ} (p : XYZParams L) (dt : ℝ) :
    Matrix (Fin L → Bool) (Fin L → Bool) ℂ :=
  (List.finRange L).foldr (fun j acc => fieldHalfUnitary p j dt * acc) 1

/-- Odd-bond full-step layer `∏_{j=1}^{m-1} U_{2j-1, 2j}(dt)` for `L = 2m` (`main.tex:105`). -/
noncomputable def trotterOddFull {m : ℕ} (p : XYZParams (2 * m)) (dt : ℝ) :
    Matrix (Fin (2 * m) → Bool) (Fin (2 * m) → Bool) ℂ :=
  (List.finRange (m - 1)).foldr
    (fun j acc => twoSiteUnitary p ⟨2 * j.1 + 1, by omega⟩ dt * acc) 1

theorem trotterEvenHalf_eq {m : ℕ} (p : XYZParams (2 * m)) (dt : ℝ) :
    trotterEvenHalf p dt =
      (List.finRange m).foldr
        (fun j acc => twoSiteUnitary p ⟨2 * j.1, by omega⟩ (dt / 2) * acc) 1 := by
  rfl

theorem trotterEvenFull_eq {m : ℕ} (p : XYZParams (2 * m)) (dt : ℝ) :
    trotterEvenFull p dt =
      (List.finRange m).foldr
        (fun j acc => twoSiteUnitary p ⟨2 * j.1, by omega⟩ dt * acc) 1 := by
  rfl

theorem trotterFieldHalf_eq {L : ℕ} (p : XYZParams L) (dt : ℝ) :
    trotterFieldHalf p dt =
      (List.finRange L).foldr (fun j acc => fieldHalfUnitary p j dt * acc) 1 := by
  rfl

theorem trotterOddFull_eq {m : ℕ} (p : XYZParams (2 * m)) (dt : ℝ) :
    trotterOddFull p dt =
      (List.finRange (m - 1)).foldr
        (fun j acc => twoSiteUnitary p ⟨2 * j.1 + 1, by omega⟩ dt * acc) 1 := by
  rfl

/-- Symmetric second-order Suzuki–Trotter time-evolution operator `U_trott(dt)` on `L = 2m` qubits
(Eq. (3), `main.tex:103–107`). -/
noncomputable def suzukiTrotter2 {m : ℕ} (p : XYZParams (2 * m)) (dt : ℝ) :
    Matrix (Fin (2 * m) → Bool) (Fin (2 * m) → Bool) ℂ :=
  trotterEvenHalf p dt * trotterFieldHalf p dt * trotterOddFull p dt *
    trotterFieldHalf p dt * trotterEvenHalf p dt

theorem suzukiTrotter2_eq {m : ℕ} (p : XYZParams (2 * m)) (dt : ℝ) :
    suzukiTrotter2 p dt =
      trotterEvenHalf p dt * trotterFieldHalf p dt * trotterOddFull p dt *
        trotterFieldHalf p dt * trotterEvenHalf p dt := by
  rfl

/-! ### Matrix Product States and Tensor Network Contraction (§2.2, §3) -/

/-- Matrix Product State (MPS) representation of an `n`-qubit quantum state with open boundary
conditions `χ_0 = χ_n = 1` (Eq. (6), `main.tex:142–146`). -/
@[ext]
structure MatrixProductState (n : ℕ) where
  /-- Virtual bond dimension `χ_k` at cut `k ∈ {0, ..., n}`. -/
  bondDim : ℕ → ℕ
  /-- Left boundary bond dimension `χ_0 = 1`. -/
  leftBound : bondDim 0 = 1
  /-- Right boundary bond dimension `χ_n = 1`. -/
  rightBound : bondDim n = 1
  /-- Site tensor `A^{(k)}_b` of shape `χ_k × χ_{k+1}` for qubit `k : Fin n` and bit `b`. -/
  tensor : (k : Fin n) → Bool → Matrix (Fin (bondDim k.1)) (Fin (bondDim (k.1 + 1))) ℂ

/-- Maximum bond dimension `max_{0 ≤ k ≤ n} χ_k` of an MPS (`main.tex:146`). -/
def maxBondDim {n : ℕ} (mps : MatrixProductState n) : ℕ :=
  (Finset.range (n + 1)).sup mps.bondDim

theorem maxBondDim_eq {n : ℕ} (mps : MatrixProductState n) :
    maxBondDim mps = (Finset.range (n + 1)).sup mps.bondDim := by
  rfl

/-- Left-to-right matrix-vector contraction prefix `A^{(0)}_{x_0} ⋯ A^{(k-1)}_{x_{k-1}}`
(evaluating Eq. (6), `main.tex:143`). -/
noncomputable def mpsPrefixVec {n : ℕ} (mps : MatrixProductState n) (x : Fin n → Bool) :
    (k : ℕ) → (hk : k ≤ n) → (Fin (mps.bondDim k) → ℂ)
  | 0, _ => fun _ => 1
  | k + 1, hk =>
    fun β =>
      ∑ α : Fin (mps.bondDim k),
        mpsPrefixVec mps x k (Nat.le_of_succ_le hk) α *
          mps.tensor ⟨k, hk⟩ (x ⟨k, hk⟩) α β

@[simp] theorem mpsPrefixVec_zero {n : ℕ} (mps : MatrixProductState n) (x : Fin n → Bool)
    (hk : 0 ≤ n) (α : Fin (mps.bondDim 0)) :
    mpsPrefixVec mps x 0 hk α = 1 := by
  rfl

@[simp] theorem mpsPrefixVec_succ {n : ℕ} (mps : MatrixProductState n) (x : Fin n → Bool)
    (k : ℕ) (hk : k + 1 ≤ n) (β : Fin (mps.bondDim (k + 1))) :
    mpsPrefixVec mps x (k + 1) hk β =
      ∑ α : Fin (mps.bondDim k),
        mpsPrefixVec mps x k (Nat.le_of_succ_le hk) α *
          mps.tensor ⟨k, hk⟩ (x ⟨k, hk⟩) α β := by
  rfl

/-- Complex amplitude `c_{j_0, ..., j_{n-1}} = A^{(0)}_{j_0} ⋯ A^{(n-1)}_{j_{n-1}}` of an MPS
(Eq. (6), `main.tex:143`). -/
noncomputable def mpsAmplitude {n : ℕ} (mps : MatrixProductState n) (x : Fin n → Bool) : ℂ :=
  mpsPrefixVec mps x n le_rfl ⟨0, by rw [mps.rightBound]; exact Nat.zero_lt_one⟩

theorem mpsAmplitude_eq {n : ℕ} (mps : MatrixProductState n) (x : Fin n → Bool) :
    mpsAmplitude mps x =
      mpsPrefixVec mps x n le_rfl ⟨0, by rw [mps.rightBound]; exact Nat.zero_lt_one⟩ := by
  rfl

/-- The `n`-qubit quantum state `|ψ⟩ = ∑_x c_x |x⟩` represented by an MPS (`main.tex:137`). -/
noncomputable def mpsState {n : ℕ} (mps : MatrixProductState n) : Qubits n :=
  WithLp.toLp 2 (mpsAmplitude mps)

theorem mpsState_ofLp {n : ℕ} (mps : MatrixProductState n) (x : Fin n → Bool) :
    (mpsState mps).ofLp x = mpsAmplitude mps x := by
  rfl

/-- Left-to-right environment matrix contracting two MPS `A` and `B` up to cut `k ≤ n`
(Fig. 6, `main.tex:154–158`, `main.tex:235`). -/
noncomputable def mpsEnv {n : ℕ} (A B : MatrixProductState n) :
    (k : ℕ) → (hk : k ≤ n) → Matrix (Fin (A.bondDim k)) (Fin (B.bondDim k)) ℂ
  | 0, _ => fun _ _ => 1
  | k + 1, hk =>
    ∑ b : Bool,
      (A.tensor ⟨k, hk⟩ b)ᴴ * mpsEnv A B k (Nat.le_of_succ_le hk) * B.tensor ⟨k, hk⟩ b

@[simp] theorem mpsEnv_zero {n : ℕ} (A B : MatrixProductState n) (hk : 0 ≤ n)
    (α : Fin (A.bondDim 0)) (β : Fin (B.bondDim 0)) :
    mpsEnv A B 0 hk α β = 1 := by
  rfl

@[simp] theorem mpsEnv_succ {n : ℕ} (A B : MatrixProductState n) (k : ℕ) (hk : k + 1 ≤ n) :
    mpsEnv A B (k + 1) hk =
      ∑ b : Bool,
        (A.tensor ⟨k, hk⟩ b)ᴴ * mpsEnv A B k (Nat.le_of_succ_le hk) * B.tensor ⟨k, hk⟩ b := by
  rfl

/-- Final scalar contraction of two MPS via the left-to-right environment tensor network. -/
noncomputable def mpsContractInner {n : ℕ} (A B : MatrixProductState n) : ℂ :=
  mpsEnv A B n le_rfl
    ⟨0, by rw [A.rightBound]; exact Nat.zero_lt_one⟩
    ⟨0, by rw [B.rightBound]; exact Nat.zero_lt_one⟩

theorem mpsContractInner_eq {n : ℕ} (A B : MatrixProductState n) :
    mpsContractInner A B =
      mpsEnv A B n le_rfl
        ⟨0, by rw [A.rightBound]; exact Nat.zero_lt_one⟩
        ⟨0, by rw [B.rightBound]; exact Nat.zero_lt_one⟩ := by
  rfl

/-- Site-`k` Kronecker transfer matrix `E^{(k)} = ∑_b conj(A^{(k)}_b) ⊗ B^{(k)}_b`. -/
noncomputable def mpsTransferMatrix {n : ℕ} (A B : MatrixProductState n) (k : Fin n) :
    Matrix (Fin (A.bondDim k.1) × Fin (B.bondDim k.1))
      (Fin (A.bondDim (k.1 + 1)) × Fin (B.bondDim (k.1 + 1))) ℂ :=
  ∑ b : Bool, (A.tensor k b).map star ⊗ₖ B.tensor k b

theorem mpsTransferMatrix_eq {n : ℕ} (A B : MatrixProductState n) (k : Fin n) :
    mpsTransferMatrix A B k = ∑ b : Bool, (A.tensor k b).map star ⊗ₖ B.tensor k b := by
  rfl

/-- Prefix transfer-matrix product `E^{(0)} ⋯ E^{(k-1)}` (Fig. 6, `main.tex:157, 235`). -/
noncomputable def mpsTransferProd {n : ℕ} (A B : MatrixProductState n) :
    (k : ℕ) → (hk : k ≤ n) →
      Matrix (Fin (A.bondDim 0) × Fin (B.bondDim 0))
        (Fin (A.bondDim k) × Fin (B.bondDim k)) ℂ
  | 0, _ => (1 : Matrix (Fin (A.bondDim 0) × Fin (B.bondDim 0)) _ ℂ)
  | k + 1, hk => mpsTransferProd A B k (Nat.le_of_succ_le hk) * mpsTransferMatrix A B ⟨k, hk⟩

@[simp] theorem mpsTransferProd_zero {n : ℕ} (A B : MatrixProductState n) (hk : 0 ≤ n) :
    mpsTransferProd A B 0 hk = (1 : Matrix (Fin (A.bondDim 0) × Fin (B.bondDim 0)) _ ℂ) := by
  rfl

@[simp] theorem mpsTransferProd_succ {n : ℕ} (A B : MatrixProductState n) (k : ℕ)
    (hk : k + 1 ≤ n) :
    mpsTransferProd A B (k + 1) hk =
      mpsTransferProd A B k (Nat.le_of_succ_le hk) * mpsTransferMatrix A B ⟨k, hk⟩ := by
  rfl

/-- Pure-state fidelity `f(|ψ₁⟩, |ψ₂⟩) = |⟨ψ₁|ψ₂⟩|²` (Eq. (11), `main.tex:231–233`). -/
noncomputable def stateFidelity {n : ℕ} (ψ₁ ψ₂ : Qubits n) : ℝ :=
  ‖@inner ℂ _ _ ψ₁ ψ₂‖ ^ 2

theorem stateFidelity_eq {n : ℕ} (ψ₁ ψ₂ : Qubits n) :
    stateFidelity ψ₁ ψ₂ = ‖@inner ℂ _ _ ψ₁ ψ₂‖ ^ 2 := by
  rfl

/-! ### Parameterized circuits, circuit depth, brickwork & staircase layouts (§1, §3, App. A) -/

/-- Specification of one directed CNOT gate `(ctrl → tgt)` in a CNOT layout `ct`. -/
@[ext]
structure CnotSpec (n : ℕ) where
  /-- Control qubit index. -/
  ctrl : Fin n
  /-- Target qubit index. -/
  tgt : Fin n
  /-- Control and target wires are distinct. -/
  hne : ctrl ≠ tgt

/-- Initial single-qubit Euler rotation layer
`[R_z(θ_{3j}) R_y(θ_{3j+1}) R_z(θ_{3j+2})]_{j=0}^{n-1}` (App. A, Eq. (12), `main.tex:279`). -/
noncomputable def initEulerLayer (n : ℕ) (initAngles : Fin n → Fin 3 → ℝ) : Circuit n :=
  (List.finRange n).map fun j =>
    ⟨1, eulerSingleQubit (initAngles j 0) (initAngles j 1) (initAngles j 2), singleWire j⟩

theorem initEulerLayer_eq (n : ℕ) (initAngles : Fin n → Fin 3 → ℝ) :
    initEulerLayer n initAngles =
      (List.finRange n).map fun j =>
        ⟨1, eulerSingleQubit (initAngles j 0) (initAngles j 1) (initAngles j 2),
          singleWire j⟩ := by
  rfl

/-- Parameterized CNOT-block circuit `V_ct(θ)` of Appendix A, Eq. (12) (`main.tex:276–281`).
In `Cslib.Quantum.Circuit`, earlier list elements are applied first (`eval (g :: C) = eval C ∘ g`),
so the initial Euler layer precedes the sequence of `ct.length` CNOT blocks. -/
noncomputable def paramCircuit (n : ℕ) (ct : List (CnotSpec n))
    (initAngles : Fin n → Fin 3 → ℝ) (blockAngles : Fin ct.length → Fin 4 → ℝ) : Circuit n :=
  initEulerLayer n initAngles ++
    (List.finRange ct.length).map fun i =>
      let spec := ct.get i
      placedCnotBlock spec.ctrl spec.tgt spec.hne (blockAngles i)

theorem paramCircuit_eq (n : ℕ) (ct : List (CnotSpec n))
    (initAngles : Fin n → Fin 3 → ℝ) (blockAngles : Fin ct.length → Fin 4 → ℝ) :
    paramCircuit n ct initAngles blockAngles =
      initEulerLayer n initAngles ++
        (List.finRange ct.length).map fun i =>
          let spec := ct.get i
          placedCnotBlock spec.ctrl spec.tgt spec.hne (blockAngles i) := by
  rfl

/-- Free parameter count `3n + 4|ct|` of `V_ct(θ)` (Eq. (12), `main.tex:278–280`; Fig. 8 caption
`main.tex:173`). -/
def paramCount (n : ℕ) (ct : List (CnotSpec n)) : ℕ :=
  3 * n + 4 * ct.length

theorem paramCount_eq (n : ℕ) (ct : List (CnotSpec n)) :
    paramCount n ct = 3 * n + 4 * ct.length := by
  rfl

/-- Update wire-arrival times upon scheduling one placed gate `g`. -/
def stepWireTimes {n : ℕ} (t : Fin n → ℕ) (g : PlacedGate n) : Fin n → ℕ :=
  let start := Finset.univ.sup fun k : Fin g.arity => t (g.wires k)
  fun w => if ∃ k : Fin g.arity, g.wires k = w then start + 1 else t w

theorem stepWireTimes_apply {n : ℕ} (t : Fin n → ℕ) (g : PlacedGate n) (w : Fin n) :
    stepWireTimes t g w =
      if ∃ k : Fin g.arity, g.wires k = w then
        (Finset.univ.sup fun k : Fin g.arity => t (g.wires k)) + 1
      else t w := by
  rfl

/-- Wire-arrival schedule times of a `Cslib.Quantum.Circuit n` under ASAP parallel layering:
a gate acting on wires `S` starts at `max_{w ∈ S} t(w)` and finishes at `1 + max_{w ∈ S} t(w)`. -/
def circuitWireTimes {n : ℕ} (C : Circuit n) : Fin n → ℕ :=
  C.foldl stepWireTimes (fun _ => 0)

theorem circuitWireTimes_eq {n : ℕ} (C : Circuit n) :
    circuitWireTimes C = C.foldl stepWireTimes (fun _ => 0) := by
  rfl

/-- Parallel circuit depth of a `Cslib.Quantum.Circuit n` (maximum wire completion time). -/
def circuitDepth {n : ℕ} (C : Circuit n) : ℕ :=
  Finset.univ.sup (circuitWireTimes C)

theorem circuitDepth_eq {n : ℕ} (C : Circuit n) :
    circuitDepth C = Finset.univ.sup (circuitWireTimes C) := by
  rfl

/-- Reversed-outer 3-CNOT triplet on qubits `(i, i + 1)`:
`CNOT_{i+1 → i}`, then `CNOT_{i → i+1}`, then `CNOT_{i+1 → i}` (Fig. 8 caption `main.tex:173`). -/
def cnotTripletSpecs {n : ℕ} (i : ℕ) (hi : i + 1 < n) : List (CnotSpec n) :=
  let q0 : Fin n := ⟨i, Nat.lt_of_succ_lt hi⟩
  let q1 : Fin n := ⟨i + 1, hi⟩
  have h01 : q0 ≠ q1 := by simp [q0, q1, Fin.ext_iff]
  have h10 : q1 ≠ q0 := h01.symm
  [⟨q1, q0, h10⟩, ⟨q0, q1, h01⟩, ⟨q1, q0, h10⟩]

theorem cnotTripletSpecs_eq {n : ℕ} (i : ℕ) (hi : i + 1 < n) :
    cnotTripletSpecs i hi =
      [⟨⟨i + 1, hi⟩, ⟨i, Nat.lt_of_succ_lt hi⟩, by simp [Fin.ext_iff]⟩,
       ⟨⟨i, Nat.lt_of_succ_lt hi⟩, ⟨i + 1, hi⟩, by simp [Fin.ext_iff]⟩,
       ⟨⟨i + 1, hi⟩, ⟨i, Nat.lt_of_succ_lt hi⟩, by simp [Fin.ext_iff]⟩] := by
  rfl

/-- Even-bond layer of 3-CNOT triplets on `2m` qubits (`(0,1), (2,3), ..., (2m-2, 2m-1)`). -/
def brickworkEvenLayerSpecs (m : ℕ) : List (CnotSpec (2 * m)) :=
  (List.finRange m).flatMap fun j => cnotTripletSpecs (2 * j.1) (by omega)

/-- Odd-bond layer of 3-CNOT triplets on `2m` qubits (`(1,2), (3,4), ..., (2m-3, 2m-2)`). -/
def brickworkOddLayerSpecs (m : ℕ) : List (CnotSpec (2 * m)) :=
  (List.finRange (m - 1)).flatMap fun j => cnotTripletSpecs (2 * j.1 + 1) (by omega)

theorem brickworkEvenLayerSpecs_eq (m : ℕ) :
    brickworkEvenLayerSpecs m =
      (List.finRange m).flatMap fun j => cnotTripletSpecs (2 * j.1) (by omega) := by
  rfl

theorem brickworkOddLayerSpecs_eq (m : ℕ) :
    brickworkOddLayerSpecs m =
      (List.finRange (m - 1)).flatMap fun j => cnotTripletSpecs (2 * j.1 + 1) (by omega) := by
  rfl

/-- Second-order Trotter-inspired `l`-layer brickwork CNOT layout on `2m` qubits with `b = 3`
CNOT blocks per two-qubit gate (Fig. 8 `main.tex:170–175`, §3 `main.tex:192`):
`l + 1` even layers interleaved with `l` odd layers. -/
def brickworkCnotLayout (m : ℕ) : ℕ → List (CnotSpec (2 * m))
  | 0 => brickworkEvenLayerSpecs m
  | l + 1 => brickworkCnotLayout m l ++ brickworkOddLayerSpecs m ++ brickworkEvenLayerSpecs m

@[simp] theorem brickworkCnotLayout_zero (m : ℕ) :
    brickworkCnotLayout m 0 = brickworkEvenLayerSpecs m := by
  rfl

@[simp] theorem brickworkCnotLayout_succ (m l : ℕ) :
    brickworkCnotLayout m (l + 1) =
      brickworkCnotLayout m l ++ brickworkOddLayerSpecs m ++ brickworkEvenLayerSpecs m := by
  rfl

/-- Single staircase layer of adjacent two-qubit CNOT gates `(0,1), (1,2), ..., (n-2, n-1)`
(Fig. 1 `main.tex:57–63`). -/
def staircaseLayerSpecs (n : ℕ) : List (CnotSpec n) :=
  (List.finRange (n - 1)).map fun j =>
    ⟨⟨j.1, by omega⟩, ⟨j.1 + 1, by omega⟩, by simp [Fin.ext_iff]⟩

theorem staircaseLayerSpecs_eq (n : ℕ) :
    staircaseLayerSpecs n =
      (List.finRange (n - 1)).map fun j =>
        ⟨⟨j.1, by omega⟩, ⟨j.1 + 1, by omega⟩, by simp [Fin.ext_iff]⟩ := by
  rfl

/-- `L_sc`-layer staircase CNOT layout on `n` qubits (Fig. 1 `main.tex:57–63`). -/
def staircaseLayout (n L_sc : ℕ) : List (CnotSpec n) :=
  (List.replicate L_sc (staircaseLayerSpecs n)).flatten

theorem staircaseLayout_eq (n L_sc : ℕ) :
    staircaseLayout n L_sc = (List.replicate L_sc (staircaseLayerSpecs n)).flatten := by
  rfl

/-- Output unitary of Algorithm 1 (`AQCtensor`, `main.tex:179–188`):
`(U_trott(dt))^k V(θ₀)` obtained by appending `k` Trotter steps to the compiled unitary `V`. -/
noncomputable def aqcTensorOutput {m : ℕ} (p : XYZParams (2 * m)) (dt : ℝ) (k : ℕ)
    (V : Matrix (Fin (2 * m) → Bool) (Fin (2 * m) → Bool) ℂ) :
    Matrix (Fin (2 * m) → Bool) (Fin (2 * m) → Bool) ℂ :=
  (suzukiTrotter2 p dt) ^ k * V

theorem aqcTensorOutput_eq {m : ℕ} (p : XYZParams (2 * m)) (dt : ℝ) (k : ℕ)
    (V : Matrix (Fin (2 * m) → Bool) (Fin (2 * m) → Bool) ℂ) :
    aqcTensorOutput p dt k V = (suzukiTrotter2 p dt) ^ k * V := by
  rfl

/-! ### Global, local, and truncated local Hilbert–Schmidt cost functions (§3, App. A) -/

/-- All-zero computational basis state `|0⟩ = |0⋯0⟩` on `n` qubits (`main.tex:197, 312`). -/
noncomputable def zeroState (n : ℕ) : Qubits n :=
  ket (fun _ : Fin n => false)

theorem zeroState_eq (n : ℕ) : zeroState n = ket (fun _ : Fin n => false) := by
  rfl

/-- Multi-qubit bit-flip operator `∏_{j ∈ S} X_j` on `n` qubits, reusing
`Cslib.Quantum.pauliXPow` (`main.tex:206, 290–300`). -/
noncomputable def bitFlipOp (n : ℕ) (S : Finset (Fin n)) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  pauliXPow (fun j => decide (j ∈ S))

theorem bitFlipOp_eq (n : ℕ) (S : Finset (Fin n)) :
    bitFlipOp n S = pauliXPow (fun j => decide (j ∈ S)) := by
  rfl

/-- Overlap probability `|⟨0| (∏_{j ∈ S} X_j) V† |ψ⟩|²` appearing in Eqs. (9)–(10) and (15)–(16). -/
noncomputable def bitFlipOverlapSq {n : ℕ} (S : Finset (Fin n))
    (V : unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n) : ℝ :=
  ‖@inner ℂ _ _ (zeroState n)
    (Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ)
      (bitFlipOp n S * (V : Matrix _ _ ℂ)ᴴ) ψ)‖ ^ 2

theorem bitFlipOverlapSq_eq {n : ℕ} (S : Finset (Fin n))
    (V : unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n) :
    bitFlipOverlapSq S V ψ =
      ‖@inner ℂ _ _ (zeroState n)
        (Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ)
          (bitFlipOp n S * (V : Matrix _ _ ℂ)ᴴ) ψ)‖ ^ 2 := by
  rfl

/-- Global Hilbert–Schmidt state-preparation cost function
`C_hs^state = 1 - |⟨0| V† |ψ_t⟩|²` (Eq. (7), `main.tex:196–198`). -/
noncomputable def hilbertSchmidtStateCost {n : ℕ}
    (V : unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n) : ℝ :=
  1 - bitFlipOverlapSq ∅ V ψ

theorem hilbertSchmidtStateCost_eq {n : ℕ}
    (V : unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n) :
    hilbertSchmidtStateCost V ψ = 1 - bitFlipOverlapSq ∅ V ψ := by
  rfl

/-- Full local Hilbert–Schmidt cost function
`C_lhs^state = 1 - ∑_{r=0}^{n-1} ((n - r)/n) ∑_{|S|=r} |⟨0| (∏_{j∈S} X_j) V† |ψ_t⟩|²`
(Eq. (13), `main.tex:288–294`). -/
noncomputable def localHilbertSchmidtCost {n : ℕ}
    (V : unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n) : ℝ :=
  1 - ∑ r ∈ Finset.range n,
    (((n - r : ℕ) : ℝ) / (n : ℝ)) *
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, bitFlipOverlapSq S V ψ

theorem localHilbertSchmidtCost_eq {n : ℕ}
    (V : unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n) :
    localHilbertSchmidtCost V ψ =
      1 - ∑ r ∈ Finset.range n,
        (((n - r : ℕ) : ℝ) / (n : ℝ)) *
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, bitFlipOverlapSq S V ψ := by
  rfl

/-- Truncated `k`-local cost function `C_L^{(k)}(α₁, ..., α_k)`
(Eq. (14), `main.tex:297–302`), where `α 0` is unused (weight `1` is fixed on `r = 0`). -/
noncomputable def truncatedLocalCost {n : ℕ} (k : ℕ) (α : ℕ → ℝ)
    (V : unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n) : ℝ :=
  1 - bitFlipOverlapSq ∅ V ψ -
    ∑ r ∈ Finset.Icc 1 k,
      α r * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r, bitFlipOverlapSq S V ψ

theorem truncatedLocalCost_eq {n : ℕ} (k : ℕ) (α : ℕ → ℝ)
    (V : unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n) :
    truncatedLocalCost k α V ψ =
      1 - bitFlipOverlapSq ∅ V ψ -
        ∑ r ∈ Finset.Icc 1 k,
          α r * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
            bitFlipOverlapSq S V ψ := by
  rfl

/-- One-bit-flip truncated local cost function
`C_L^{(1)}(α) = 1 - |⟨0| V† |ψ_t⟩|² - α ∑_{j=1}^n |⟨0| X_j V† |ψ_t⟩|²`
used in Algorithm 1 (Eq. (8), `main.tex:204–207`). -/
noncomputable def truncatedLocalCost1 {n : ℕ} (α : ℝ)
    (V : unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n) : ℝ :=
  1 - bitFlipOverlapSq ∅ V ψ - α * ∑ j : Fin n, bitFlipOverlapSq {j} V ψ

theorem truncatedLocalCost1_eq {n : ℕ} (α : ℝ)
    (V : unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n) :
    truncatedLocalCost1 α V ψ =
      1 - bitFlipOverlapSq ∅ V ψ - α * ∑ j : Fin n, bitFlipOverlapSq {j} V ψ := by
  rfl

/-- Marginalized `k`-qubit bit-flip cost `1 - ∑_{S ⊆ {0, ..., k-1}} |⟨0| (∏_{j∈S} X_j) V† |ψ⟩|²`
(comparing with Eq. (17), `main.tex:318`). -/
noncomputable def marginalizedCost {n : ℕ} (k : ℕ)
    (V : unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n) : ℝ :=
  1 - ∑ S ∈ (Finset.univ.filter fun j : Fin n => j.1 < k).powerset, bitFlipOverlapSq S V ψ

theorem marginalizedCost_eq {n : ℕ} (k : ℕ)
    (V : unitaryGroup (Fin n → Bool) ℂ) (ψ : Qubits n) :
    marginalizedCost k V ψ =
      1 - ∑ S ∈ (Finset.univ.filter fun j : Fin n => j.1 < k).powerset,
        bitFlipOverlapSq S V ψ := by
  rfl

/-- Trivial product-of-X-rotations parametric ansatz `V(θ) = ⨂_{j=0}^{n-1} exp(-i θ_j σ^x / 2)`
(Eq. (15), `main.tex:305–307`). -/
noncomputable def rxProductAnsatz (n : ℕ) (θ : Fin n → ℝ) : unitaryGroup (Fin n → Bool) ℂ :=
  Circuit.matrix <|
    (List.finRange n).map fun j =>
      (⟨1, rotXGate (θ j), singleWire j⟩ : PlacedGate n)

theorem rxProductAnsatz_eq (n : ℕ) (θ : Fin n → ℝ) :
    rxProductAnsatz n θ =
      Circuit.matrix
        ((List.finRange n).map fun j =>
          (⟨1, rotXGate (θ j), singleWire j⟩ : PlacedGate n)) := by
  rfl

end Papers.arxiv_2301_08609

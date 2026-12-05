module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Craig Gidney, "Tetrationally Compact
   Entanglement Purification", arXiv:2311.10971, https://arxiv.org/abs/2311.10971. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_10971.NoiseModel
import Mathlib.Tactic

/-!
# Distance-2 Repetition Code Distillation Circuits and Error Propagation

Formalization of Section 2.2 ("Distilling with Rep Codes", `main.tex:197-337`) of Craig Gidney,
*Tetrationally Compact Entanglement Purification* (`arXiv:2311.10971`).

## Main definitions

* `Papers.arxiv_2311_10971.RepBasis`: the three distance-2 repetition-code bases (`X`, `Y`, `Z`).
* `Papers.arxiv_2311_10971.repStabilizer`, `repLogicalX`, `repLogicalZ`: the stabilizers and
  non-standard logical observables of `main.tex:201-203`.
* `Papers.arxiv_2311_10971.compareUnitary`: explicit `4 × 4` Clifford unitaries implementing
  `Compare_P` (`Figure 1`, `main.tex:207-223`) with measurement flow `+PP → (-1)^m` and decoding
  flows `X_L → XI`, `Z_L → ZI`.
* `Papers.arxiv_2311_10971.distillAgreeMap`: exact unnormalized post-selected 2-pair to 1-pair
  quantum channel induced by Alice and Bob applying `Compare_P` (with Bob's `P^{P ≠ Y}` sign fix),
  measuring their second qubits, and post-selecting on agreeing outcomes.
* `Papers.arxiv_2311_10971.discardProb`: Equations (3)–(5) (`main.tex:241-262`).
* `Papers.arxiv_2311_10971.distillOdds` and `PosOdds`: Equations (6)–(8) (`main.tex:269-304`).

## Main results

* `compareUnitary_mem_unitaryGroup`, `compareUnitary_stabilizer`, `compareUnitary_logicalX`,
  `compareUnitary_logicalZ`: exact unitary and Pauli-flow verification of `Compare_P`.
* `quantumDistill_discardProb` and `distillAgreeMap_eq_smul_errModelDensityMatrix`: exact
  derivation of Equations (3)–(5) (discard probabilities) and Equations (6)–(8) (post-selected
  output states) directly from the quantum distillation circuit.
* `disproof_distillOdds_oddsComponentLE_mono`, `disproof_distillOdds_decaysViaLOCC_mono`, and
  `disproof_discardProb_mono`: explicit `< 50%` infidelity counterexamples to the prose decay
  monotonicity claim (`main.tex:307`).
* `discardProb_mono_of_decaysViaPauli`, `distill_X_ratio_bounds`, `distill_Y_ratio_bounds`, and
  `distill_Z_ratio_bounds`: sharp repaired monotonicity and upper-bound propagation lemmas.
-/

public section

namespace Papers.arxiv_2311_10971

open Matrix Finset Cslib.Quantum
open scoped Kronecker BigOperators

/-! ### Repetition-code bases, stabilizers, and logical observables (`main.tex:200-204`) -/

/-- The three distance-2 repetition-code distillation bases: `X`, `Y`, and `Z`. -/
inductive RepBasis : Type
  | X | Y | Z
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance for `RepBasis`. -/
instance instFintypeRepBasis : Fintype RepBasis where
  elems := {.X, .Y, .Z}
  complete := fun b => by cases b <;> simp

/-- Underlying Pauli operator of a repetition-code basis. -/
@[expose] def RepBasis.toPauli : RepBasis → Pauli
  | .X => .X
  | .Y => .Y
  | .Z => .Z

/-- Stabilizer `P ⊗ P` of the basis-`P` distance-2 repetition code (`main.tex:201-203`). -/
noncomputable def repStabilizer (B : RepBasis) : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  pauliMatrix B.toPauli ⊗ₖ pauliMatrix B.toPauli

/-- Logical `X` observable `X_L` of each repetition code (`XI`, `XZ`, `XY`; `main.tex:201-203`). -/
noncomputable def repLogicalX : RepBasis → Matrix (Bool × Bool) (Bool × Bool) ℂ
  | .X => pauliX ⊗ₖ (1 : Matrix Bool Bool ℂ)
  | .Y => pauliX ⊗ₖ pauliZ
  | .Z => pauliX ⊗ₖ pauliY

/-- Logical `Z` observable `Z_L` of each repetition code (`ZY`, `ZZ`, `ZI`; `main.tex:201-203`). -/
noncomputable def repLogicalZ : RepBasis → Matrix (Bool × Bool) (Bool × Bool) ℂ
  | .X => pauliZ ⊗ₖ pauliY
  | .Y => pauliZ ⊗ₖ pauliZ
  | .Z => pauliZ ⊗ₖ (1 : Matrix Bool Bool ℂ)

/-- Bob's local sign-fix gate `P^{P ≠ Y}` (`X` for `X`, `I` for `Y`, `Z` for `Z`), compensating
for `-YY |B_I⟩ = |B_I⟩` (Figure 1, `main.tex:215-216`). -/
noncomputable def bobSignFix : RepBasis → Matrix Bool Bool ℂ
  | .X => pauliX
  | .Y => 1
  | .Z => pauliZ

theorem bobSignFix_mem_unitaryGroup (B : RepBasis) : bobSignFix B ∈ unitaryGroup Bool ℂ := by
  cases B
  · exact pauliX_mem_unitaryGroup
  · exact (unitaryGroup Bool ℂ).one_mem
  · exact pauliZ_mem_unitaryGroup

/-- The logical observables commute with the stabilizer and anticommute with each other. -/
theorem repCode_algebra (B : RepBasis) :
    repStabilizer B * repLogicalX B = repLogicalX B * repStabilizer B ∧
    repStabilizer B * repLogicalZ B = repLogicalZ B * repStabilizer B ∧
    repLogicalZ B * repLogicalX B = -(repLogicalX B * repLogicalZ B) := by
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨a, b⟩ ⟨c, d⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
    cases B <;> cases a <;> cases b <;> cases c <;> cases d <;>
      simp [repStabilizer, repLogicalX, RepBasis.toPauli,
        pauliX_apply, pauliY_apply, pauliZ_apply]
  · ext ⟨a, b⟩ ⟨c, d⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool]
    cases B <;> cases a <;> cases b <;> cases c <;> cases d <;>
      simp [repStabilizer, repLogicalZ, RepBasis.toPauli,
        pauliX_apply, pauliY_apply, pauliZ_apply]
  · ext ⟨a, b⟩ ⟨c, d⟩
    simp only [Matrix.mul_apply, Matrix.neg_apply, Fintype.sum_prod_type, Fintype.sum_bool]
    cases B <;> cases a <;> cases b <;> cases c <;> cases d <;>
      simp [repLogicalX, repLogicalZ, pauliX_apply, pauliY_apply, pauliZ_apply]

/-! ### Explicit `Compare_P` unitary circuits (Figure 1, `main.tex:207-223`) -/

/-- Explicit `4 × 4` Clifford unitary implementing `Compare_X`. -/
noncomputable def compareUnitaryX : Matrix (Bool × Bool) (Bool × Bool) ℂ
  | (false, false), (false, false) => (2 : ℂ)⁻¹
  | (false, false), (false, true) => -Complex.I * (2 : ℂ)⁻¹
  | (false, false), (true, false) => -Complex.I * (2 : ℂ)⁻¹
  | (false, false), (true, true) => (2 : ℂ)⁻¹
  | (false, true), (false, false) => (2 : ℂ)⁻¹
  | (false, true), (false, true) => -Complex.I * (2 : ℂ)⁻¹
  | (false, true), (true, false) => Complex.I * (2 : ℂ)⁻¹
  | (false, true), (true, true) => -(2 : ℂ)⁻¹
  | (true, false), (false, false) => -Complex.I * (2 : ℂ)⁻¹
  | (true, false), (false, true) => (2 : ℂ)⁻¹
  | (true, false), (true, false) => (2 : ℂ)⁻¹
  | (true, false), (true, true) => -Complex.I * (2 : ℂ)⁻¹
  | (true, true), (false, false) => Complex.I * (2 : ℂ)⁻¹
  | (true, true), (false, true) => -(2 : ℂ)⁻¹
  | (true, true), (true, false) => (2 : ℂ)⁻¹
  | (true, true), (true, true) => -Complex.I * (2 : ℂ)⁻¹

/-- Explicit `4 × 4` Clifford unitary implementing `Compare_Y`. -/
noncomputable def compareUnitaryY : Matrix (Bool × Bool) (Bool × Bool) ℂ
  | (false, false), (false, false) => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  | (false, false), (true, true) => -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  | (false, true), (false, false) => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  | (false, true), (true, true) => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  | (true, false), (false, true) => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  | (true, false), (true, false) => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  | (true, true), (false, true) => -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  | (true, true), (true, false) => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  | _, _ => 0

/-- Explicit `4 × 4` Clifford unitary implementing `Compare_Z` (`CX_{1→2} (I ⊗ S†)`). -/
noncomputable def compareUnitaryZ : Matrix (Bool × Bool) (Bool × Bool) ℂ
  | (false, false), (false, false) => 1
  | (false, true), (false, true) => -Complex.I
  | (true, false), (true, true) => -Complex.I
  | (true, true), (true, false) => 1
  | _, _ => 0

/-- The `Compare_P` unitary circuit for basis `B ∈ {X, Y, Z}` (Figure 1, `main.tex:207-223`). -/
noncomputable def compareUnitary : RepBasis → Matrix (Bool × Bool) (Bool × Bool) ℂ
  | .X => compareUnitaryX
  | .Y => compareUnitaryY
  | .Z => compareUnitaryZ

private theorem sqrt_two_sq_C : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private theorem inv_sqrt_two_sq_C : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
  rw [inv_pow, sqrt_two_sq_C]

/-- Each `Compare_P` circuit is a `4 × 4` unitary matrix. -/
theorem compareUnitary_mem_unitaryGroup (B : RepBasis) :
    compareUnitary B ∈ unitaryGroup (Bool × Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [star_eq_conjTranspose, Matrix.mul_apply, Fintype.sum_prod_type]
  cases B
  · cases a <;> cases b <;> cases c <;> cases d <;>
      simp [compareUnitary, compareUnitaryX, Matrix.conjTranspose_apply, map_ofNat] <;>
      ring_nf <;> simp [Complex.I_sq] <;> norm_num
  · cases a <;> cases b <;> cases c <;> cases d <;>
      simp [compareUnitary, compareUnitaryY, Matrix.conjTranspose_apply, Complex.conj_ofReal] <;>
      linear_combination 2 * inv_sqrt_two_sq_C
  · cases a <;> cases b <;> cases c <;> cases d <;>
      simp [compareUnitary, compareUnitaryZ, Matrix.conjTranspose_apply]

/-- Measurement flow `+PP → (-1)^m` of `Compare_P` (Figure 1, `main.tex:214`):
`U_P (P ⊗ P) U_Pᴴ = I ⊗ Z`. -/
theorem compareUnitary_stabilizer (B : RepBasis) :
    compareUnitary B * repStabilizer B * (compareUnitary B)ᴴ =
      (1 : Matrix Bool Bool ℂ) ⊗ₖ pauliZ := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
    Matrix.conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply]
  cases B
  · cases a <;> cases b <;> cases c <;> cases d <;>
      simp [compareUnitary, compareUnitaryX, repStabilizer, RepBasis.toPauli,
        pauliX_apply, pauliZ_apply] <;>
      ring_nf <;> simp [Complex.I_sq] <;> norm_num
  · cases a <;> cases b <;> cases c <;> cases d <;>
      simp [compareUnitary, compareUnitaryY, repStabilizer, RepBasis.toPauli,
        pauliY_apply, pauliZ_apply, Complex.conj_ofReal] <;>
      ring_nf <;> simp [sqrt_two_sq_C]
  · cases a <;> cases b <;> cases c <;> cases d <;>
      simp [compareUnitary, compareUnitaryZ, repStabilizer, RepBasis.toPauli,
        pauliZ_apply]

/-- Decoding flow `X_L → XI` of `Compare_P` (Figure 1, `main.tex:214`):
`U_P X_L U_Pᴴ = X ⊗ I`. -/
theorem compareUnitary_logicalX (B : RepBasis) :
    compareUnitary B * repLogicalX B * (compareUnitary B)ᴴ =
      pauliX ⊗ₖ (1 : Matrix Bool Bool ℂ) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
    Matrix.conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply]
  cases B
  · cases a <;> cases b <;> cases c <;> cases d <;>
      simp [compareUnitary, compareUnitaryX, repLogicalX, pauliX_apply] <;>
      ring_nf <;> simp [Complex.I_sq] <;> norm_num
  · cases a <;> cases b <;> cases c <;> cases d <;>
      simp [compareUnitary, compareUnitaryY, repLogicalX, pauliX_apply, pauliZ_apply,
        Complex.conj_ofReal] <;>
      linear_combination 2 * inv_sqrt_two_sq_C
  · cases a <;> cases b <;> cases c <;> cases d <;>
      simp [compareUnitary, compareUnitaryZ, repLogicalX, pauliX_apply, pauliY_apply]

/-- Decoding flow `Z_L → ZI` of `Compare_P` (Figure 1, `main.tex:214`):
`U_P Z_L U_Pᴴ = Z ⊗ I`. -/
theorem compareUnitary_logicalZ (B : RepBasis) :
    compareUnitary B * repLogicalZ B * (compareUnitary B)ᴴ =
      pauliZ ⊗ₖ (1 : Matrix Bool Bool ℂ) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool,
    Matrix.conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply]
  cases B
  · cases a <;> cases b <;> cases c <;> cases d <;>
      simp [compareUnitary, compareUnitaryX, repLogicalZ, pauliY_apply, pauliZ_apply] <;>
      ring_nf <;> simp [Complex.I_sq]
  · cases a <;> cases b <;> cases c <;> cases d <;>
      simp [compareUnitary, compareUnitaryY, repLogicalZ, pauliZ_apply, Complex.conj_ofReal] <;>
      ring_nf <;> simp [sqrt_two_sq_C]
  · cases a <;> cases b <;> cases c <;> cases d <;>
      simp [compareUnitary, compareUnitaryZ, repLogicalZ, pauliZ_apply]

/-! ### Quantum distillation channel and derivation of Equations (3)–(8) -/

/-- Bob's local `Compare_P` unitary combined with his `P^{P ≠ Y}` sign-fix gate on the kept qubit
(Figure 1, `main.tex:215-218`). -/
noncomputable def compareUnitaryBob (B : RepBasis) : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  (bobSignFix B ⊗ₖ (1 : Matrix Bool Bool ℂ)) * compareUnitary B

/-- Kraus operator `K_{m_A, m_B}` for Alice and Bob locally applying `Compare_P` (plus Bob's
sign-fix gate) to two shared EPR pairs `((a₁, b₁), (a₂, b₂))`, measuring their second qubits with
outcomes `(m_A, m_B)`, and retaining the first qubit pair `(a₁', b₁')`. -/
noncomputable def distillOutcomeKraus (B : RepBasis) (mA mB : Bool) :
    Matrix (Bool × Bool) ((Bool × Bool) × (Bool × Bool)) ℂ :=
  fun (a1', b1') ((a1, b1), (a2, b2)) =>
    compareUnitary B (a1', mA) (a1, a2) * compareUnitaryBob B (b1', mB) (b1, b2)

/-- Unnormalized post-selected quantum channel `Distill_P` keeping only agreeing measurement
outcomes `m_A = m_B` (Figure 1, `main.tex:218-220`). -/
noncomputable def distillAgreeMap (B : RepBasis)
    (ρ : Matrix ((Bool × Bool) × (Bool × Bool)) ((Bool × Bool) × (Bool × Bool)) ℂ) :
    Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  ∑ m : Bool,
    distillOutcomeKraus B m m * ρ * (distillOutcomeKraus B m m)ᴴ

theorem distillAgreeMap_smul (B : RepBasis) (c : ℂ)
    (ρ : Matrix ((Bool × Bool) × (Bool × Bool)) ((Bool × Bool) × (Bool × Bool)) ℂ) :
    distillAgreeMap B (c • ρ) = c • distillAgreeMap B ρ := by
  rw [distillAgreeMap, distillAgreeMap, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => by
    rw [Matrix.mul_smul, Matrix.smul_mul]

/-- Whether a pair `(P, Q)` of input Pauli errors anticommutes with the stabilizer `B ⊗ B` and
therefore triggers a detection event (`main.tex:227-229`, Figure 2). -/
@[expose] def repDetected (B : RepBasis) (P Q : Pauli) : Bool :=
  xor (pauliAnticomm P B.toPauli) (pauliAnticomm Q B.toPauli)

/-- Output Pauli error produced by an undetected input error pair `(P, Q)` under basis-`B`
repetition-code distillation (matching Equations (6)–(8), `main.tex:269-304`). -/
@[expose] def repOutPauli : RepBasis → Pauli → Pauli → Pauli
  | .X, .I, .I | .X, .X, .X => .I
  | .X, .I, .X | .X, .X, .I => .X
  | .X, .Y, .Y | .X, .Z, .Z => .Y
  | .X, .Y, .Z | .X, .Z, .Y => .Z
  | .Y, .I, .I | .Y, .Y, .Y => .I
  | .Y, .X, .Z | .Y, .Z, .X => .X
  | .Y, .I, .Y | .Y, .Y, .I => .Y
  | .Y, .X, .X | .Y, .Z, .Z => .Z
  | .Z, .I, .I | .Z, .Z, .Z => .I
  | .Z, .X, .Y | .Z, .Y, .X => .X
  | .Z, .X, .X | .Z, .Y, .Y => .Y
  | .Z, .I, .Z | .Z, .Z, .I => .Z
  | _, _, _ => .I

private noncomputable def distillPhase (B : RepBasis) (m : Bool) (P Q : Pauli) : ℂ :=
  match B, P, Q with
  | .X, .I, .I | .X, .X, .I => if m then Complex.I else -Complex.I
  | .X, .I, .X | .X, .X, .X => -Complex.I
  | .X, .Y, .Y | .X, .Z, .Y => if m then -1 else 1
  | .X, .Y, .Z | .X, .Z, .Z => 1
  | .Y, .I, .I | .Y, .X, .Z | .Y, .Y, .I | .Y, .Z, .Z => 1
  | .Y, .I, .Y | .Y, .Z, .X => if m then -1 else 1
  | .Y, .X, .X | .Y, .Y, .Y => if m then 1 else -1
  | .Z, .I, .I | .Z, .Z, .I => if m then -1 else 1
  | .Z, .I, .Z | .Z, .Z, .Z => 1
  | .Z, .X, .X | .Z, .Y, .X => Complex.I
  | .Z, .X, .Y | .Z, .Y, .Y => if m then -Complex.I else Complex.I
  | _, _, _ => 0

private theorem distillPhase_mul_star (B : RepBasis) (m : Bool) (P Q : Pauli)
    (h : repDetected B P Q = false) :
    distillPhase B m P Q * star (distillPhase B m P Q) = 1 := by
  cases B <;> cases m <;> cases P <;> cases Q <;>
    first
    | (exfalso; revert h; decide)
    | simp [distillPhase]

private noncomputable def bellPairVec (P Q : Pauli) : (Bool × Bool) × (Bool × Bool) → ℂ :=
  fun (p1, p2) => (bellState P).ofLp p1 * (bellState Q).ofLp p2

private theorem pureState_bell_kronecker (P Q : Pauli) :
    pureState (bellState P) ⊗ₖ pureState (bellState Q) =
      Matrix.vecMulVec (bellPairVec P Q) (star (bellPairVec P Q)) := by
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  simp only [kroneckerMap_apply, pureState_apply, Matrix.vecMulVec_apply, bellPairVec,
    Pi.star_apply, star_mul']
  ring

private theorem compareUnitaryBob_X_apply (b1' m b1 b2 : Bool) :
    compareUnitaryBob .X (b1', m) (b1, b2) = compareUnitaryX (!b1', m) (b1, b2) := by
  rw [compareUnitaryBob, Matrix.mul_apply, Fintype.sum_prod_type]
  cases b1' <;> cases m <;> simp [bobSignFix, compareUnitary, pauliX_apply]

private theorem compareUnitaryBob_Y_apply (b1' m b1 b2 : Bool) :
    compareUnitaryBob .Y (b1', m) (b1, b2) = compareUnitaryY (b1', m) (b1, b2) := by
  rw [compareUnitaryBob, bobSignFix, Matrix.one_kronecker_one, Matrix.one_mul, compareUnitary]

private theorem compareUnitaryBob_Z_apply (b1' m b1 b2 : Bool) :
    compareUnitaryBob .Z (b1', m) (b1, b2) =
      (if b1' then (-1 : ℂ) else 1) * compareUnitaryZ (b1', m) (b1, b2) := by
  rw [compareUnitaryBob, Matrix.mul_apply, Fintype.sum_prod_type]
  cases b1' <;> cases m <;> simp [bobSignFix, compareUnitary, pauliZ_apply]

private theorem sqrt_two_pow_four_C : (Real.sqrt 2 : ℂ) ^ 4 = 4 := by
  linear_combination ((Real.sqrt 2 : ℂ) ^ 2 + 2) * sqrt_two_sq_C

private theorem distillOutcomeKraus_mulVec_bellPair_X (m : Bool) (P Q : Pauli) :
    distillOutcomeKraus .X m m *ᵥ bellPairVec P Q =
      if repDetected .X P Q then 0
      else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (distillPhase .X m P Q • (bellState (repOutPauli .X P Q)).ofLp) := by
  cases hdet : repDetected .X P Q with
  | true =>
    simp only [ite_true]
    ext ⟨a1', b1'⟩
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, distillOutcomeKraus,
      compareUnitary, compareUnitaryBob_X_apply, bellPairVec, Pi.zero_apply]
    cases P <;> cases Q
    all_goals first
      | (exfalso; revert hdet; decide)
      | (cases m <;> cases a1' <;> cases b1' <;>
          simp only [compareUnitaryX, bellState_apply, Bool.not_true, Bool.not_false,
            Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
            mul_zero, zero_mul, add_zero, zero_add] <;>
          ring_nf)
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    ext ⟨a1', b1'⟩
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, distillOutcomeKraus,
      compareUnitary, compareUnitaryBob_X_apply, bellPairVec]
    cases P <;> cases Q
    all_goals first
      | (exfalso; revert hdet; decide)
      | (cases m <;> cases a1' <;> cases b1' <;>
          simp only [repOutPauli, distillPhase, compareUnitaryX, bellState_apply,
            Pi.smul_apply, smul_eq_mul, Bool.not_true, Bool.not_false,
            Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
            mul_zero, zero_mul, add_zero, zero_add] <;>
          ring_nf <;> simp only [Complex.I_sq] <;> ring)

private theorem distillOutcomeKraus_mulVec_bellPair_Y (m : Bool) (P Q : Pauli) :
    distillOutcomeKraus .Y m m *ᵥ bellPairVec P Q =
      if repDetected .Y P Q then 0
      else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (distillPhase .Y m P Q • (bellState (repOutPauli .Y P Q)).ofLp) := by
  cases hdet : repDetected .Y P Q with
  | true =>
    simp only [ite_true]
    ext ⟨a1', b1'⟩
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, distillOutcomeKraus,
      compareUnitary, compareUnitaryBob_Y_apply, bellPairVec, Pi.zero_apply]
    cases P <;> cases Q
    all_goals first
      | (exfalso; revert hdet; decide)
      | (cases m <;> cases a1' <;> cases b1' <;>
          simp only [compareUnitaryY, bellState_apply, Bool.not_true, Bool.not_false,
            Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
            mul_zero, zero_mul, add_zero, zero_add] <;>
          push_cast <;> ring_nf)
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    ext ⟨a1', b1'⟩
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, distillOutcomeKraus,
      compareUnitary, compareUnitaryBob_Y_apply, bellPairVec]
    cases P <;> cases Q
    all_goals first
      | (exfalso; revert hdet; decide)
      | (cases m <;> cases a1' <;> cases b1' <;>
          simp only [repOutPauli, distillPhase, compareUnitaryY, bellState_apply,
            Pi.smul_apply, smul_eq_mul, Bool.not_true, Bool.not_false,
            Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
            mul_zero, zero_mul, add_zero, zero_add] <;>
          push_cast <;> ring_nf <;> simp only [inv_pow, sqrt_two_sq_C, sqrt_two_pow_four_C] <;>
          norm_num)

private theorem distillOutcomeKraus_mulVec_bellPair_Z (m : Bool) (P Q : Pauli) :
    distillOutcomeKraus .Z m m *ᵥ bellPairVec P Q =
      if repDetected .Z P Q then 0
      else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (distillPhase .Z m P Q • (bellState (repOutPauli .Z P Q)).ofLp) := by
  cases hdet : repDetected .Z P Q with
  | true =>
    simp only [ite_true]
    ext ⟨a1', b1'⟩
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, distillOutcomeKraus,
      compareUnitary, compareUnitaryBob_Z_apply, bellPairVec, Pi.zero_apply]
    cases P <;> cases Q
    all_goals first
      | (exfalso; revert hdet; decide)
      | (cases m <;> cases a1' <;> cases b1' <;>
          simp only [compareUnitaryZ, bellState_apply, Bool.not_true, Bool.not_false,
            Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
            mul_zero, zero_mul, add_zero])
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    ext ⟨a1', b1'⟩
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, distillOutcomeKraus,
      compareUnitary, compareUnitaryBob_Z_apply, bellPairVec]
    cases P <;> cases Q
    all_goals first
      | (exfalso; revert hdet; decide)
      | (cases m <;> cases a1' <;> cases b1' <;>
          simp only [repOutPauli, distillPhase, compareUnitaryZ, bellState_apply,
            Pi.smul_apply, smul_eq_mul, Bool.not_true, Bool.not_false,
            Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
            mul_zero, zero_mul, add_zero, zero_add] <;>
          push_cast <;> ring_nf <;> simp only [Complex.I_sq, inv_pow, sqrt_two_sq_C] <;>
          norm_num)

private theorem distillOutcomeKraus_mulVec_bellPair (B : RepBasis) (m : Bool) (P Q : Pauli) :
    distillOutcomeKraus B m m *ᵥ bellPairVec P Q =
      if repDetected B P Q then 0
      else (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (distillPhase B m P Q • (bellState (repOutPauli B P Q)).ofLp) := by
  cases B
  · exact distillOutcomeKraus_mulVec_bellPair_X m P Q
  · exact distillOutcomeKraus_mulVec_bellPair_Y m P Q
  · exact distillOutcomeKraus_mulVec_bellPair_Z m P Q

/-- Exact action of the post-selected quantum distillation circuit `Distill_B` on any pure Bell
input pair `|B_P⟩⟨B_P| ⊗ |B_Q⟩⟨B_Q|`: detected pairs vanish and undetected pairs map cleanly to
`|B_{repOutPauli B P Q}⟩⟨B_{repOutPauli B P Q}|`. -/
theorem distillAgreeMap_pureState_bell (B : RepBasis) (P Q : Pauli) :
    distillAgreeMap B (pureState (bellState P) ⊗ₖ pureState (bellState Q)) =
      if repDetected B P Q then 0 else pureState (bellState (repOutPauli B P Q)) := by
  rw [distillAgreeMap, pureState_bell_kronecker]
  have hterm (m : Bool) :
      distillOutcomeKraus B m m *
          Matrix.vecMulVec (bellPairVec P Q) (star (bellPairVec P Q)) *
          (distillOutcomeKraus B m m)ᴴ =
        if repDetected B P Q then 0
        else ((2 : ℂ)⁻¹) • pureState (bellState (repOutPauli B P Q)) := by
    have hkv :
        distillOutcomeKraus B m m *
            Matrix.vecMulVec (bellPairVec P Q) (star (bellPairVec P Q)) *
            (distillOutcomeKraus B m m)ᴴ =
          Matrix.vecMulVec (distillOutcomeKraus B m m *ᵥ bellPairVec P Q)
            (star (distillOutcomeKraus B m m *ᵥ bellPairVec P Q)) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply,
        Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul',
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [hkv, distillOutcomeKraus_mulVec_bellPair]
    cases hdet : repDetected B P Q
    · simp only [Bool.false_eq_true, ite_false]
      ext i j
      simp only [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply, star_mul',
        Matrix.smul_apply, pureState_apply, Complex.star_def, Complex.conj_ofReal]
      have hph := distillPhase_mul_star B m P Q hdet
      push_cast
      calc
        ((Real.sqrt 2 : ℂ)⁻¹ * (distillPhase B m P Q * (bellState (repOutPauli B P Q)).ofLp i)) *
          ((Real.sqrt 2 : ℂ)⁻¹ * ((starRingEnd ℂ) (distillPhase B m P Q) *
            (starRingEnd ℂ) ((bellState (repOutPauli B P Q)).ofLp j)))
          = (((Real.sqrt 2 : ℂ)⁻¹) ^ 2) *
            (distillPhase B m P Q * star (distillPhase B m P Q)) *
            ((bellState (repOutPauli B P Q)).ofLp i *
              (starRingEnd ℂ) ((bellState (repOutPauli B P Q)).ofLp j)) := by
            simp only [Complex.star_def]; ring
        _ = (2 : ℂ)⁻¹ * ((bellState (repOutPauli B P Q)).ofLp i *
              (starRingEnd ℂ) ((bellState (repOutPauli B P Q)).ofLp j)) := by
            rw [inv_sqrt_two_sq_C, hph, mul_one]
    · simp only [ite_true]
      ext i j
      simp [Matrix.vecMulVec_apply]
  simp_rw [hterm]
  rw [Fintype.sum_bool]
  cases repDetected B P Q
  · simp only [Bool.false_eq_true, ite_false, ← add_smul]
    norm_num
  · simp

/-! ### Equations (3)–(8): Discard Probabilities and Output Odds (`main.tex:241-304`) -/

/-- Equations (3)–(5) (`main.tex:241-262`): probability `u ★_B v` that a basis-`B` repetition-code
distillation detects an error and discards. -/
noncomputable def discardProb (B : RepBasis) (u v : OddsVec) : ℝ :=
  match B with
  | .X => ((u.w + u.x) * (v.y + v.z) + (u.y + u.z) * (v.w + v.x)) / (u.total * v.total)
  | .Y => ((u.w + u.y) * (v.x + v.z) + (u.x + u.z) * (v.w + v.y)) / (u.total * v.total)
  | .Z => ((u.w + u.z) * (v.x + v.y) + (u.x + u.y) * (v.w + v.z)) / (u.total * v.total)

theorem discardProb_X (u v : OddsVec) :
    discardProb .X u v =
      ((u.w + u.x) * (v.y + v.z) + (u.y + u.z) * (v.w + v.x)) / (u.total * v.total) := by
  rw [discardProb]

theorem discardProb_Y (u v : OddsVec) :
    discardProb .Y u v =
      ((u.w + u.y) * (v.x + v.z) + (u.x + u.z) * (v.w + v.y)) / (u.total * v.total) := by
  rw [discardProb]

theorem discardProb_Z (u v : OddsVec) :
    discardProb .Z u v =
      ((u.w + u.z) * (v.x + v.y) + (u.x + u.y) * (v.w + v.z)) / (u.total * v.total) := by
  rw [discardProb]

/-- Unnormalized output coordinates of Equations (6)–(8) (`main.tex:269-304`). -/
def distillW (B : RepBasis) (u v : OddsVec) : ℝ :=
  match B with
  | .X => u.w * v.w + u.x * v.x
  | .Y => u.w * v.w + u.y * v.y
  | .Z => u.w * v.w + u.z * v.z

/-- Unnormalized `X` output coordinate of Equations (6)–(8). -/
def distillX (B : RepBasis) (u v : OddsVec) : ℝ :=
  match B with
  | .X => u.w * v.x + u.x * v.w
  | .Y => u.x * v.z + u.z * v.x
  | .Z => u.x * v.y + u.y * v.x

/-- Unnormalized `Y` output coordinate of Equations (6)–(8). -/
def distillY (B : RepBasis) (u v : OddsVec) : ℝ :=
  match B with
  | .X => u.y * v.y + u.z * v.z
  | .Y => u.w * v.y + u.y * v.w
  | .Z => u.x * v.x + u.y * v.y

/-- Unnormalized `Z` output coordinate of Equations (6)–(8). -/
def distillZ (B : RepBasis) (u v : OddsVec) : ℝ :=
  match B with
  | .X => u.y * v.z + u.z * v.y
  | .Y => u.x * v.x + u.z * v.z
  | .Z => u.w * v.z + u.z * v.w

theorem distillW_nonneg (B : RepBasis) (u v : OddsVec) : 0 ≤ distillW B u v := by
  cases B <;> simp only [distillW] <;>
    nlinarith [u.w_nonneg, u.x_nonneg, u.y_nonneg, u.z_nonneg,
      v.w_nonneg, v.x_nonneg, v.y_nonneg, v.z_nonneg]

theorem distillX_nonneg (B : RepBasis) (u v : OddsVec) : 0 ≤ distillX B u v := by
  cases B <;> simp only [distillX] <;>
    nlinarith [u.w_nonneg, u.x_nonneg, u.y_nonneg, u.z_nonneg,
      v.w_nonneg, v.x_nonneg, v.y_nonneg, v.z_nonneg]

theorem distillY_nonneg (B : RepBasis) (u v : OddsVec) : 0 ≤ distillY B u v := by
  cases B <;> simp only [distillY] <;>
    nlinarith [u.w_nonneg, u.x_nonneg, u.y_nonneg, u.z_nonneg,
      v.w_nonneg, v.x_nonneg, v.y_nonneg, v.z_nonneg]

theorem distillZ_nonneg (B : RepBasis) (u v : OddsVec) : 0 ≤ distillZ B u v := by
  cases B <;> simp only [distillZ] <;>
    nlinarith [u.w_nonneg, u.x_nonneg, u.y_nonneg, u.z_nonneg,
      v.w_nonneg, v.x_nonneg, v.y_nonneg, v.z_nonneg]

/-- Exact survival-probability identity:
`1 - (u ★_B v) = (distillW + distillX + distillY + distillZ) / (u.total * v.total)`. -/
theorem one_sub_discardProb_eq (B : RepBasis) (u v : OddsVec) :
    1 - discardProb B u v =
      (distillW B u v + distillX B u v + distillY B u v + distillZ B u v) /
        (u.total * v.total) := by
  have hne : u.total * v.total ≠ 0 := mul_ne_zero u.total_ne_zero v.total_ne_zero
  rw [sub_eq_iff_eq_add]
  cases B <;>
    simp only [discardProb, distillW, distillX, distillY, distillZ] <;>
    rw [← add_div, eq_comm, div_eq_one_iff_eq hne] <;>
    simp only [OddsVec.total_eq] <;>
    ring

theorem discardProb_nonneg (B : RepBasis) (u v : OddsVec) : 0 ≤ discardProb B u v := by
  cases B <;> simp only [discardProb] <;>
    exact div_nonneg (by
      nlinarith [u.w_nonneg, u.x_nonneg, u.y_nonneg, u.z_nonneg,
        v.w_nonneg, v.x_nonneg, v.y_nonneg, v.z_nonneg])
      (le_of_lt (mul_pos u.total_pos' v.total_pos'))

theorem discardProb_le_one (B : RepBasis) (u v : OddsVec) : discardProb B u v ≤ 1 := by
  have h := one_sub_discardProb_eq B u v
  have hnn : 0 ≤ (distillW B u v + distillX B u v + distillY B u v + distillZ B u v) /
      (u.total * v.total) :=
    div_nonneg (by linarith [distillW_nonneg B u v, distillX_nonneg B u v,
      distillY_nonneg B u v, distillZ_nonneg B u v])
      (le_of_lt (mul_pos u.total_pos' v.total_pos'))
  linarith

theorem discardProb_lt_one_of_w_pos (B : RepBasis) {u v : OddsVec}
    (hu : 0 < u.w) (hv : 0 < v.w) : discardProb B u v < 1 := by
  have h := one_sub_discardProb_eq B u v
  have hW : 0 < distillW B u v := by
    cases B <;> simp only [distillW] <;>
      nlinarith [u.x_nonneg, u.y_nonneg, u.z_nonneg, v.x_nonneg, v.y_nonneg, v.z_nonneg]
  have hnum : 0 < distillW B u v + distillX B u v + distillY B u v + distillZ B u v := by
    linarith [distillX_nonneg B u v, distillY_nonneg B u v, distillZ_nonneg B u v]
  have hpos : 0 < 1 - discardProb B u v := by
    rw [h]
    exact div_pos hnum (mul_pos u.total_pos' v.total_pos')
  linarith

/-- Equations (6)–(8) (`main.tex:269-304`): output odds vector `u ⊕_B v` conditioned on no
detection event (`discardProb B u v < 1`). -/
def distillOdds (B : RepBasis) (u v : OddsVec) (h : discardProb B u v < 1) : OddsVec where
  w := distillW B u v
  x := distillX B u v
  y := distillY B u v
  z := distillZ B u v
  w_nonneg := distillW_nonneg B u v
  x_nonneg := distillX_nonneg B u v
  y_nonneg := distillY_nonneg B u v
  z_nonneg := distillZ_nonneg B u v
  total_pos := by
    have h1 := one_sub_discardProb_eq B u v
    have hpos : 0 < 1 - discardProb B u v := by linarith
    rw [h1, div_pos_iff_of_pos_right (mul_pos u.total_pos' v.total_pos')] at hpos
    exact hpos

theorem distillOdds_w_pos (B : RepBasis) {u v : OddsVec} (hu : 0 < u.w) (hv : 0 < v.w) :
    0 < (distillOdds B u v (discardProb_lt_one_of_w_pos B hu hv)).w := by
  cases B <;> simp only [distillOdds, distillW] <;>
    nlinarith [u.x_nonneg, u.y_nonneg, u.z_nonneg, v.x_nonneg, v.y_nonneg, v.z_nonneg]

/-- Exact derivation of Equations (3)–(8) from the quantum circuit `distillAgreeMap`:
for any two Bell-diagonal states `errModelDensityMatrix u` and `errModelDensityMatrix v`,
the unnormalized post-selected state after `Distill_B` equals
`(1 - (u ★_B v)) • errModelDensityMatrix (u ⊕_B v)`. -/
theorem distillAgreeMap_eq_smul_errModelDensityMatrix (B : RepBasis) (u v : OddsVec)
    (h : discardProb B u v < 1) :
    distillAgreeMap B (errModelDensityMatrix u ⊗ₖ errModelDensityMatrix v) =
      ((1 - discardProb B u v : ℝ) : ℂ) • errModelDensityMatrix (distillOdds B u v h) := by
  -- Expand the Kronecker product by bilinearity over the 16 Pauli basis pairs.
  have hbilin :
      errModelDensityMatrix u ⊗ₖ errModelDensityMatrix v =
        ∑ P : Pauli, ∑ Q : Pauli,
          ((u.prob P * v.prob Q : ℝ) : ℂ) •
            (pureState (bellState P) ⊗ₖ pureState (bellState Q)) := by
    rw [errModelDensityMatrix_eq_sum, errModelDensityMatrix_eq_sum]
    ext ⟨p1, p2⟩ ⟨q1, q2⟩
    simp only [kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun P _ => Finset.sum_congr rfl fun Q _ => by
      push_cast; ring
  have hmap_lin :
      distillAgreeMap B (errModelDensityMatrix u ⊗ₖ errModelDensityMatrix v) =
        ∑ P : Pauli, ∑ Q : Pauli,
          ((u.prob P * v.prob Q : ℝ) : ℂ) •
            (if repDetected B P Q then (0 : Matrix (Bool × Bool) (Bool × Bool) ℂ)
             else pureState (bellState (repOutPauli B P Q))) := by
    rw [hbilin, distillAgreeMap]
    have hinner (m : Bool) :
        distillOutcomeKraus B m m *
            (∑ P : Pauli, ∑ Q : Pauli, ((u.prob P * v.prob Q : ℝ) : ℂ) •
              (pureState (bellState P) ⊗ₖ pureState (bellState Q))) *
            (distillOutcomeKraus B m m)ᴴ =
          ∑ P : Pauli, ∑ Q : Pauli, ((u.prob P * v.prob Q : ℝ) : ℂ) •
            (distillOutcomeKraus B m m *
              (pureState (bellState P) ⊗ₖ pureState (bellState Q)) *
              (distillOutcomeKraus B m m)ᴴ) := by
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Q _ => ?_
    rw [← Finset.smul_sum, ← distillAgreeMap, distillAgreeMap_pureState_bell]
  rw [hmap_lin, errModelDensityMatrix_eq_sum]
  -- Compare coefficients of each Bell pure state `pureState (bellState R)`.
  have hsum_pauli (f : Pauli → Matrix (Bool × Bool) (Bool × Bool) ℂ) :
      (∑ P : Pauli, f P) = f .I + f .X + f .Y + f .Z := by
    change ∑ P ∈ ({.I, .X, .Y, .Z} : Finset Pauli), f P = _
    simp [add_assoc]
  rw [Finset.smul_sum]
  simp_rw [smul_smul, hsum_pauli]
  -- Group the 16 terms on the LHS into the 4 Bell basis projectors and match coordinates!
  have hcoeff (R : Pauli) :
      ((1 - discardProb B u v : ℝ) : ℂ) * ((distillOdds B u v h).prob R : ℂ) =
        (((distillOdds B u v h).coord R / (u.total * v.total) : ℝ) : ℂ) := by
    have hsurv : 1 - discardProb B u v = (distillOdds B u v h).total / (u.total * v.total) := by
      simpa [distillOdds, OddsVec.total_eq] using one_sub_discardProb_eq B u v
    have hreal : (1 - discardProb B u v) * (distillOdds B u v h).prob R =
        (distillOdds B u v h).coord R / (u.total * v.total) := by
      rw [hsurv, OddsVec.prob_eq]
      field_simp [(distillOdds B u v h).total_ne_zero, u.total_ne_zero, v.total_ne_zero]
    exact_mod_cast hreal
  simp_rw [hcoeff]
  have hprob_mul (P Q : Pauli) :
      ((u.prob P * v.prob Q : ℝ) : ℂ) =
        (((u.coord P * v.coord Q) / (u.total * v.total) : ℝ) : ℂ) := by
    rw [OddsVec.prob_eq, OddsVec.prob_eq, div_mul_div_comm]
  simp_rw [hprob_mul]
  have hpa : ∀ P Q : Pauli,
      pauliAnticomm P Q =
        match P, Q with
        | .I, _ | _, .I | .X, .X | .Y, .Y | .Z, .Z => false
        | _, _ => true := by decide
  cases B <;>
    simp only [repDetected, RepBasis.toPauli, hpa, repOutPauli, Bool.xor_false, Bool.xor_self,
      Bool.xor_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, smul_zero,
      add_zero, zero_add, distillOdds, OddsVec.coord_I, OddsVec.coord_X, OddsVec.coord_Y,
      OddsVec.coord_Z, distillW, distillX, distillY, distillZ] <;>
    ext i j <;>
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] <;>
    push_cast <;>
    ring

/-- The quantum detection probability (`1 - tr(distillAgreeMap)`) equals `discardProb B u v`
(deriving Equations (3)–(5) directly from the circuit). -/
theorem quantumDistill_discardProb (B : RepBasis) (u v : OddsVec) (h : discardProb B u v < 1) :
    1 - (distillAgreeMap B (errModelDensityMatrix u ⊗ₖ errModelDensityMatrix v)).trace =
      (discardProb B u v : ℂ) := by
  rw [distillAgreeMap_eq_smul_errModelDensityMatrix B u v h, Matrix.trace_smul,
    (isDensityMatrix_errModelDensityMatrix _).trace_eq_one, smul_eq_mul, mul_one]
  push_cast
  ring

/-! ### Positive-identity odds vectors (`PosOdds`) for ergonomic iteration -/

/-- An odds vector with strictly positive identity weight `w > 0`. Closed under every basis-`B`
repetition-code distillation (`u ⊕_B v`) with zero junk values. -/
@[ext]
structure PosOdds extends OddsVec where
  /-- Strictly positive identity weight `w > 0`. -/
  w_pos : 0 < w

namespace PosOdds

/-- Lift an `OddsVec` with `0 < u.w` to `PosOdds`. -/
def ofOddsVec (u : OddsVec) (hw : 0 < u.w) : PosOdds where
  toOddsVec := u
  w_pos := hw

/-- Construct a normalized `PosOdds` `[1, x, y, z]` (`w = 1 > 0`). -/
def mkNorm (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) : PosOdds where
  toOddsVec := OddsVec.mkNorm x y z hx hy hz
  w_pos := by rw [OddsVec.mkNorm_w]; exact zero_lt_one

@[simp] theorem mkNorm_w (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (mkNorm x y z hx hy hz).w = 1 := by rw [mkNorm, OddsVec.mkNorm_w]

@[simp] theorem mkNorm_x (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (mkNorm x y z hx hy hz).x = x := by rw [mkNorm, OddsVec.mkNorm_x]

@[simp] theorem mkNorm_y (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (mkNorm x y z hx hy hz).y = y := by rw [mkNorm, OddsVec.mkNorm_y]

@[simp] theorem mkNorm_z (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    (mkNorm x y z hx hy hz).z = z := by rw [mkNorm, OddsVec.mkNorm_z]

/-- Depolarizing `PosOdds` `[1, a, a, a]`. -/
def depolarizing (a : ℝ) (ha : 0 ≤ a) : PosOdds :=
  mkNorm a a a ha ha ha

@[simp] theorem depolarizing_w (a : ℝ) (ha : 0 ≤ a) : (depolarizing a ha).w = 1 := by
  rw [depolarizing, mkNorm_w]

@[simp] theorem depolarizing_x (a : ℝ) (ha : 0 ≤ a) : (depolarizing a ha).x = a := by
  rw [depolarizing, mkNorm_x]

@[simp] theorem depolarizing_y (a : ℝ) (ha : 0 ≤ a) : (depolarizing a ha).y = a := by
  rw [depolarizing, mkNorm_y]

@[simp] theorem depolarizing_z (a : ℝ) (ha : 0 ≤ a) : (depolarizing a ha).z = a := by
  rw [depolarizing, mkNorm_z]

theorem toOddsVec_depolarizing (a : ℝ) (ha : 0 ≤ a) :
    (depolarizing a ha).toOddsVec = OddsVec.depolarizing a ha := by
  ext <;> simp

/-- Canonical `Inhabited` instance via the ideal noiseless EPR pair `[1, 0, 0, 0]`. -/
instance instInhabited : Inhabited PosOdds := ⟨depolarizing 0 le_rfl⟩

/-- Basis-`B` repetition-code distillation on `PosOdds`, always well-defined (`discardProb < 1`)
and preserving `w > 0`. -/
def distill (B : RepBasis) (u v : PosOdds) : PosOdds where
  toOddsVec := distillOdds B u.toOddsVec v.toOddsVec
    (discardProb_lt_one_of_w_pos B u.w_pos v.w_pos)
  w_pos := distillOdds_w_pos B u.w_pos v.w_pos

theorem distill_toOddsVec (B : RepBasis) (u v : PosOdds) :
    (distill B u v).toOddsVec =
      distillOdds B u.toOddsVec v.toOddsVec (discardProb_lt_one_of_w_pos B u.w_pos v.w_pos) := by
  rw [distill]

theorem distill_X_w (u v : PosOdds) : (distill .X u v).w = u.w * v.w + u.x * v.x := by
  simp only [distill, distillOdds, distillW]
theorem distill_X_x (u v : PosOdds) : (distill .X u v).x = u.w * v.x + u.x * v.w := by
  simp only [distill, distillOdds, distillX]
theorem distill_X_y (u v : PosOdds) : (distill .X u v).y = u.y * v.y + u.z * v.z := by
  simp only [distill, distillOdds, distillY]
theorem distill_X_z (u v : PosOdds) : (distill .X u v).z = u.y * v.z + u.z * v.y := by
  simp only [distill, distillOdds, distillZ]

theorem distill_Y_w (u v : PosOdds) : (distill .Y u v).w = u.w * v.w + u.y * v.y := by
  simp only [distill, distillOdds, distillW]
theorem distill_Y_x (u v : PosOdds) : (distill .Y u v).x = u.x * v.z + u.z * v.x := by
  simp only [distill, distillOdds, distillX]
theorem distill_Y_y (u v : PosOdds) : (distill .Y u v).y = u.w * v.y + u.y * v.w := by
  simp only [distill, distillOdds, distillY]
theorem distill_Y_z (u v : PosOdds) : (distill .Y u v).z = u.x * v.x + u.z * v.z := by
  simp only [distill, distillOdds, distillZ]

theorem distill_Z_w (u v : PosOdds) : (distill .Z u v).w = u.w * v.w + u.z * v.z := by
  simp only [distill, distillOdds, distillW]
theorem distill_Z_x (u v : PosOdds) : (distill .Z u v).x = u.x * v.y + u.y * v.x := by
  simp only [distill, distillOdds, distillX]
theorem distill_Z_y (u v : PosOdds) : (distill .Z u v).y = u.x * v.x + u.y * v.y := by
  simp only [distill, distillOdds, distillY]
theorem distill_Z_z (u v : PosOdds) : (distill .Z u v).z = u.w * v.z + u.z * v.w := by
  simp only [distill, distillOdds, distillZ]

end PosOdds

/-! ### Ratio-bound propagation and counterexamples to `main.tex:307` -/

/-- Direct error-ratio upper bounds for `PosOdds.distill` (dropping the nonnegative second term in
`w_out`), enabling monotone error-rate propagation for all downstream stages without requiring the
false general decay-monotonicity claim of `main.tex:307`. -/
theorem distill_X_ratio_bounds (u v : PosOdds) :
    (PosOdds.distill .X u v).xRatio ≤ u.xRatio + v.xRatio ∧
    (PosOdds.distill .X u v).yRatio ≤ u.yRatio * v.yRatio + u.zRatio * v.zRatio ∧
    (PosOdds.distill .X u v).zRatio ≤ u.yRatio * v.zRatio + u.zRatio * v.yRatio := by
  have huw : 0 < u.w := u.w_pos
  have hvw : 0 < v.w := v.w_pos
  have hden : u.w * v.w ≤ (PosOdds.distill .X u v).w := by
    rw [PosOdds.distill_X_w]; nlinarith [u.x_nonneg, v.x_nonneg]
  refine ⟨?_, ?_, ?_⟩
  · rw [OddsVec.xRatio_eq, OddsVec.xRatio_eq, OddsVec.xRatio_eq, PosOdds.distill_X_x]
    have h1 : (u.w * v.x + u.x * v.w) / (PosOdds.distill .X u v).w ≤
        (u.w * v.x + u.x * v.w) / (u.w * v.w) :=
      div_le_div_of_nonneg_left (by nlinarith [u.w_nonneg, u.x_nonneg, v.w_nonneg, v.x_nonneg])
        (mul_pos huw hvw) hden
    have h2 : (u.w * v.x + u.x * v.w) / (u.w * v.w) = u.x / u.w + v.x / v.w := by
      field_simp [ne_of_gt huw, ne_of_gt hvw]; ring
    linarith
  · rw [OddsVec.yRatio_eq, OddsVec.yRatio_eq, OddsVec.yRatio_eq, OddsVec.zRatio_eq,
      OddsVec.zRatio_eq, PosOdds.distill_X_y]
    have h1 : (u.y * v.y + u.z * v.z) / (PosOdds.distill .X u v).w ≤
        (u.y * v.y + u.z * v.z) / (u.w * v.w) :=
      div_le_div_of_nonneg_left (by nlinarith [u.y_nonneg, u.z_nonneg, v.y_nonneg, v.z_nonneg])
        (mul_pos huw hvw) hden
    have h2 : (u.y * v.y + u.z * v.z) / (u.w * v.w) =
        u.y / u.w * (v.y / v.w) + u.z / u.w * (v.z / v.w) := by
      field_simp [ne_of_gt huw, ne_of_gt hvw]
    linarith
  · rw [OddsVec.zRatio_eq, OddsVec.yRatio_eq, OddsVec.yRatio_eq, OddsVec.zRatio_eq,
      OddsVec.zRatio_eq, PosOdds.distill_X_z]
    have h1 : (u.y * v.z + u.z * v.y) / (PosOdds.distill .X u v).w ≤
        (u.y * v.z + u.z * v.y) / (u.w * v.w) :=
      div_le_div_of_nonneg_left (by nlinarith [u.y_nonneg, u.z_nonneg, v.y_nonneg, v.z_nonneg])
        (mul_pos huw hvw) hden
    have h2 : (u.y * v.z + u.z * v.y) / (u.w * v.w) =
        u.y / u.w * (v.z / v.w) + u.z / u.w * (v.y / v.w) := by
      field_simp [ne_of_gt huw, ne_of_gt hvw]
    linarith

/-- Direct error-ratio upper bounds for `PosOdds.distill .Y`. -/
theorem distill_Y_ratio_bounds (u v : PosOdds) :
    (PosOdds.distill .Y u v).xRatio ≤ u.xRatio * v.zRatio + u.zRatio * v.xRatio ∧
    (PosOdds.distill .Y u v).yRatio ≤ u.yRatio + v.yRatio ∧
    (PosOdds.distill .Y u v).zRatio ≤ u.xRatio * v.xRatio + u.zRatio * v.zRatio := by
  have huw : 0 < u.w := u.w_pos
  have hvw : 0 < v.w := v.w_pos
  have hden : u.w * v.w ≤ (PosOdds.distill .Y u v).w := by
    rw [PosOdds.distill_Y_w]; nlinarith [u.y_nonneg, v.y_nonneg]
  refine ⟨?_, ?_, ?_⟩
  · rw [OddsVec.xRatio_eq, OddsVec.xRatio_eq, OddsVec.xRatio_eq, OddsVec.zRatio_eq,
      OddsVec.zRatio_eq, PosOdds.distill_Y_x]
    have h1 : (u.x * v.z + u.z * v.x) / (PosOdds.distill .Y u v).w ≤
        (u.x * v.z + u.z * v.x) / (u.w * v.w) :=
      div_le_div_of_nonneg_left (by nlinarith [u.x_nonneg, u.z_nonneg, v.x_nonneg, v.z_nonneg])
        (mul_pos huw hvw) hden
    have h2 : (u.x * v.z + u.z * v.x) / (u.w * v.w) =
        u.x / u.w * (v.z / v.w) + u.z / u.w * (v.x / v.w) := by
      field_simp [ne_of_gt huw, ne_of_gt hvw]
    linarith
  · rw [OddsVec.yRatio_eq, OddsVec.yRatio_eq, OddsVec.yRatio_eq, PosOdds.distill_Y_y]
    have h1 : (u.w * v.y + u.y * v.w) / (PosOdds.distill .Y u v).w ≤
        (u.w * v.y + u.y * v.w) / (u.w * v.w) :=
      div_le_div_of_nonneg_left (by nlinarith [u.w_nonneg, u.y_nonneg, v.w_nonneg, v.y_nonneg])
        (mul_pos huw hvw) hden
    have h2 : (u.w * v.y + u.y * v.w) / (u.w * v.w) = u.y / u.w + v.y / v.w := by
      field_simp [ne_of_gt huw, ne_of_gt hvw]; ring
    linarith
  · rw [OddsVec.zRatio_eq, OddsVec.xRatio_eq, OddsVec.xRatio_eq, OddsVec.zRatio_eq,
      OddsVec.zRatio_eq, PosOdds.distill_Y_z]
    have h1 : (u.x * v.x + u.z * v.z) / (PosOdds.distill .Y u v).w ≤
        (u.x * v.x + u.z * v.z) / (u.w * v.w) :=
      div_le_div_of_nonneg_left (by nlinarith [u.x_nonneg, u.z_nonneg, v.x_nonneg, v.z_nonneg])
        (mul_pos huw hvw) hden
    have h2 : (u.x * v.x + u.z * v.z) / (u.w * v.w) =
        u.x / u.w * (v.x / v.w) + u.z / u.w * (v.z / v.w) := by
      field_simp [ne_of_gt huw, ne_of_gt hvw]
    linarith

/-- Direct error-ratio upper bounds for `PosOdds.distill .Z`. -/
theorem distill_Z_ratio_bounds (u v : PosOdds) :
    (PosOdds.distill .Z u v).xRatio ≤ u.xRatio * v.yRatio + u.yRatio * v.xRatio ∧
    (PosOdds.distill .Z u v).yRatio ≤ u.xRatio * v.xRatio + u.yRatio * v.yRatio ∧
    (PosOdds.distill .Z u v).zRatio ≤ u.zRatio + v.zRatio := by
  have huw : 0 < u.w := u.w_pos
  have hvw : 0 < v.w := v.w_pos
  have hden : u.w * v.w ≤ (PosOdds.distill .Z u v).w := by
    rw [PosOdds.distill_Z_w]; nlinarith [u.z_nonneg, v.z_nonneg]
  refine ⟨?_, ?_, ?_⟩
  · rw [OddsVec.xRatio_eq, OddsVec.xRatio_eq, OddsVec.xRatio_eq, OddsVec.yRatio_eq,
      OddsVec.yRatio_eq, PosOdds.distill_Z_x]
    have h1 : (u.x * v.y + u.y * v.x) / (PosOdds.distill .Z u v).w ≤
        (u.x * v.y + u.y * v.x) / (u.w * v.w) :=
      div_le_div_of_nonneg_left (by nlinarith [u.x_nonneg, u.y_nonneg, v.x_nonneg, v.y_nonneg])
        (mul_pos huw hvw) hden
    have h2 : (u.x * v.y + u.y * v.x) / (u.w * v.w) =
        u.x / u.w * (v.y / v.w) + u.y / u.w * (v.x / v.w) := by
      field_simp [ne_of_gt huw, ne_of_gt hvw]
    linarith
  · rw [OddsVec.yRatio_eq, OddsVec.xRatio_eq, OddsVec.xRatio_eq, OddsVec.yRatio_eq,
      OddsVec.yRatio_eq, PosOdds.distill_Z_y]
    have h1 : (u.x * v.x + u.y * v.y) / (PosOdds.distill .Z u v).w ≤
        (u.x * v.x + u.y * v.y) / (u.w * v.w) :=
      div_le_div_of_nonneg_left (by nlinarith [u.x_nonneg, u.y_nonneg, v.x_nonneg, v.y_nonneg])
        (mul_pos huw hvw) hden
    have h2 : (u.x * v.x + u.y * v.y) / (u.w * v.w) =
        u.x / u.w * (v.x / v.w) + u.y / u.w * (v.y / v.w) := by
      field_simp [ne_of_gt huw, ne_of_gt hvw]
    linarith
  · rw [OddsVec.zRatio_eq, OddsVec.zRatio_eq, OddsVec.zRatio_eq, PosOdds.distill_Z_z]
    have h1 : (u.w * v.z + u.z * v.w) / (PosOdds.distill .Z u v).w ≤
        (u.w * v.z + u.z * v.w) / (u.w * v.w) :=
      div_le_div_of_nonneg_left (by nlinarith [u.w_nonneg, u.z_nonneg, v.w_nonneg, v.z_nonneg])
        (mul_pos huw hvw) hden
    have h2 : (u.w * v.z + u.z * v.w) / (u.w * v.w) = u.z / u.w + v.z / v.w := by
      field_simp [ne_of_gt huw, ne_of_gt hvw]; ring
    linarith

/-- Counterexample to the componentwise/ratio decay monotonicity of `⊕_B` (`main.tex:307`):
with `a₁ = b₁ = [1, 0, 1/5, 0]` (infidelity `1/6 < 1/2`) and `a₂ = b₂ = [1, 1/2, 1/5, 0]`
(infidelity `7/17 < 1/2`), we have `OddsComponentLE a₁ a₂` and `OddsRatioLE a₁ a₂`, yet
`(a₁ ⊕_X b₁)` has `y/w = 1/25 > 4/125 = (a₂ ⊕_X b₂).y/w`, refuting both `OddsComponentLE` and
`OddsRatioLE` on the distilled outputs. -/
theorem disproof_distillOdds_oddsComponentLE_mono :
    ∃ (a₁ a₂ b₁ b₂ : PosOdds),
      a₁.infidelity < 1 / 2 ∧ a₂.infidelity < 1 / 2 ∧
      b₁.infidelity < 1 / 2 ∧ b₂.infidelity < 1 / 2 ∧
      OddsComponentLE a₁.toOddsVec a₂.toOddsVec ∧
      OddsComponentLE b₁.toOddsVec b₂.toOddsVec ∧
      ¬ OddsComponentLE (PosOdds.distill .X a₁ b₁).toOddsVec
          (PosOdds.distill .X a₂ b₂).toOddsVec ∧
      ¬ OddsRatioLE (PosOdds.distill .X a₁ b₁).toOddsVec
          (PosOdds.distill .X a₂ b₂).toOddsVec := by
  let a₁ : PosOdds := PosOdds.mkNorm 0 (1 / 5) 0 (by norm_num) (by norm_num) (by norm_num)
  let a₂ : PosOdds := PosOdds.mkNorm (1 / 2) (1 / 5) 0 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨a₁, a₂, a₁, a₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [OddsVec.infidelity_lt_half_iff]; simp [a₁]; norm_num
  · rw [OddsVec.infidelity_lt_half_iff]; simp [a₂]; norm_num
  · rw [OddsVec.infidelity_lt_half_iff]; simp [a₁]; norm_num
  · rw [OddsVec.infidelity_lt_half_iff]; simp [a₂]; norm_num
  · rw [oddsComponentLE_iff]
    refine ⟨by simp [a₁, a₂], by simp [a₁, a₂], by simp [a₁, a₂], by simp [a₁, a₂]⟩
  · rw [oddsComponentLE_iff]
    refine ⟨by simp [a₁, a₂], by simp [a₁, a₂], by simp [a₁, a₂], by simp [a₁, a₂]⟩
  · rw [oddsComponentLE_iff]
    intro h
    have hw := h.1
    simp only [PosOdds.distill_X_w, a₁, a₂, PosOdds.mkNorm_w, PosOdds.mkNorm_x] at hw
    norm_num at hw
  · rw [oddsRatioLE_iff]
    intro h
    have hy := h.2.2.2.1
    simp only [PosOdds.distill_X_w, PosOdds.distill_X_y, a₁, a₂,
      PosOdds.mkNorm_w, PosOdds.mkNorm_x, PosOdds.mkNorm_y, PosOdds.mkNorm_z] at hy
    norm_num at hy

/-- Counterexample to the LOCC artificial-noise decay monotonicity of `⊕_B` (`main.tex:307`):
mixing `a₁ = [3/5, 2/5, 0, 0]` (fidelity `60%`) equally with the separable state
`σ_{I,Z} = [1/2, 0, 0, 1/2]` produces `a₂ = [11/20, 1/5, 0, 1/4]` (fidelity `55%`), so
`DecaysViaLOCC a₁ a₂` holds with all states below `50%` infidelity. Distilling against the
noiseless pair `b₁ = b₂ = [1, 0, 0, 0]` in the `X` basis yields fidelities `3/5 = 60%` vs
`11/15 ≈ 73.3%`, refuting `DecaysViaLOCC (a₁ ⊕_X b₁) (a₂ ⊕_X b₂)`. -/
theorem disproof_distillOdds_decaysViaLOCC_mono :
    ∃ (a₁ a₂ b₁ b₂ : PosOdds),
      a₁.infidelity < 1 / 2 ∧ a₂.infidelity < 1 / 2 ∧
      b₁.infidelity < 1 / 2 ∧ b₂.infidelity < 1 / 2 ∧
      DecaysViaLOCC a₁.toOddsVec a₂.toOddsVec ∧
      DecaysViaLOCC b₁.toOddsVec b₂.toOddsVec ∧
      ¬ DecaysViaLOCC (PosOdds.distill .X a₁ b₁).toOddsVec
          (PosOdds.distill .X a₂ b₂).toOddsVec := by
  let a₁ : PosOdds :=
    ⟨⟨3 / 5, 2 / 5, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
      by norm_num⟩
  let a₂ : PosOdds :=
    ⟨⟨11 / 20, 1 / 5, 0, 1 / 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
      by norm_num⟩
  let b : PosOdds := PosOdds.depolarizing 0 le_rfl
  let sIZ : SeparableBellMix :=
    ⟨fun P => match P with | .I => 1 / 2 | .Z => 1 / 2 | _ => 0,
     fun P => by cases P <;> norm_num,
     by change ∑ P ∈ ({.I, .X, .Y, .Z} : Finset Pauli), _ = 1; norm_num,
     fun P => by cases P <;> norm_num⟩
  have hdec_a : DecaysViaLOCC a₁.toOddsVec a₂.toOddsVec := by
    rw [decaysViaLOCC_iff]
    refine ⟨1 / 2, sIZ, by norm_num, by norm_num, ?_⟩
    rw [errModelDensityMatrix_eq_sum, errModelDensityMatrix_eq_sum,
      SeparableBellMix.densityMatrix_eq_sum,
      Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [smul_smul, smul_smul, ← add_smul]
    congr 1
    cases P <;>
      simp [a₁, a₂, sIZ, OddsVec.prob_eq, OddsVec.total_eq] <;>
      norm_num
  have hdec_b : DecaysViaLOCC b.toOddsVec b.toOddsVec := by
    rw [decaysViaLOCC_iff]
    exact ⟨1, sIZ, by norm_num, by norm_num, by simp⟩
  refine ⟨a₁, a₂, b, b, ?_, ?_, ?_, ?_, hdec_a, hdec_b, ?_⟩
  · rw [OddsVec.infidelity_lt_half_iff]; norm_num [a₁]
  · rw [OddsVec.infidelity_lt_half_iff]; norm_num [a₂]
  · rw [OddsVec.infidelity_lt_half_iff]; simp [b]
  · rw [OddsVec.infidelity_lt_half_iff]; simp [b]
  · intro hdec_out
    have hfid1 : (PosOdds.distill .X a₁ b).fidelity = 3 / 5 := by
      rw [OddsVec.fidelity_eq, OddsVec.total_eq, PosOdds.distill_X_w, PosOdds.distill_X_x,
        PosOdds.distill_X_y, PosOdds.distill_X_z]
      simp [a₁, b]
      norm_num
    have hfid2 : (PosOdds.distill .X a₂ b).fidelity = 11 / 15 := by
      rw [OddsVec.fidelity_eq, OddsVec.total_eq, PosOdds.distill_X_w, PosOdds.distill_X_x,
        PosOdds.distill_X_y, PosOdds.distill_X_z]
      simp [a₂, b]
      norm_num
    have hge := decaysViaLOCC_fidelity_ge hdec_out
      (by linarith : 1 / 2 < (PosOdds.distill .X a₂ b).fidelity)
    linarith

/-- Counterexample to the decay monotonicity of the discard probability `★_B` (`main.tex:307`):
`a₁ = [1, 0, 2/5, 0]` decays to `a₂ = [1, 2/5, 2/5, 0]` under both `OddsComponentLE` and
`DecaysViaLOCC` with all infidelities `< 1/2`, yet with `b₁ = b₂ = [1, 0, 0, 0]` we have
`a₁ ★_X b₁ = 2/7 > 2/9 = a₂ ★_X b₂`. -/
theorem disproof_discardProb_mono :
    ∃ (a₁ a₂ b₁ b₂ : PosOdds),
      a₁.infidelity < 1 / 2 ∧ a₂.infidelity < 1 / 2 ∧
      b₁.infidelity < 1 / 2 ∧ b₂.infidelity < 1 / 2 ∧
      OddsComponentLE a₁.toOddsVec a₂.toOddsVec ∧
      DecaysViaLOCC a₁.toOddsVec a₂.toOddsVec ∧
      OddsComponentLE b₁.toOddsVec b₂.toOddsVec ∧
      DecaysViaLOCC b₁.toOddsVec b₂.toOddsVec ∧
      discardProb .X a₂.toOddsVec b₂.toOddsVec < discardProb .X a₁.toOddsVec b₁.toOddsVec := by
  let a₁ : PosOdds := PosOdds.mkNorm 0 (2 / 5) 0 (by norm_num) (by norm_num) (by norm_num)
  let a₂ : PosOdds := PosOdds.mkNorm (2 / 5) (2 / 5) 0 (by norm_num) (by norm_num) (by norm_num)
  let b : PosOdds := PosOdds.depolarizing 0 le_rfl
  have ha₁_inf : a₁.infidelity < 1 / 2 := by
    rw [OddsVec.infidelity_lt_half_iff]; simp [a₁]; norm_num
  have ha₂_inf : a₂.infidelity < 1 / 2 := by
    rw [OddsVec.infidelity_lt_half_iff]; simp [a₂]; norm_num
  have hb_inf : b.infidelity < 1 / 2 := by
    rw [OddsVec.infidelity_lt_half_iff]; simp [b]
  have hcomp_a : OddsComponentLE a₁.toOddsVec a₂.toOddsVec := by
    rw [oddsComponentLE_iff]
    exact ⟨by simp [a₁, a₂], by simp [a₁, a₂]; norm_num, by simp [a₁, a₂], by simp [a₁, a₂]⟩
  have hcomp_b : OddsComponentLE b.toOddsVec b.toOddsVec := by
    rw [oddsComponentLE_iff]
    exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  refine ⟨a₁, a₂, b, b, ha₁_inf, ha₂_inf, hb_inf, hb_inf, hcomp_a,
    oddsComponentLE_implies_decaysViaLOCC hcomp_a a₂.w_pos (le_of_lt ha₂_inf),
    hcomp_b, oddsComponentLE_implies_decaysViaLOCC hcomp_b b.w_pos (le_of_lt hb_inf), ?_⟩
  rw [discardProb_X, discardProb_X, OddsVec.total_eq, OddsVec.total_eq, OddsVec.total_eq]
  simp [a₁, a₂, b]
  norm_num

/-- Sharp repaired monotonicity of `discardProb`: under Pauli-channel artificial noise
(`DecaysViaPauli`), when `a₁, a₂, b₁` have infidelity `< 1/2`, the discard probability `u ★_B v`
is indeed monotone (`main.tex:307` repaired for Pauli channels). -/
theorem discardProb_mono_of_decaysViaPauli (B : RepBasis) {a₁ a₂ b₁ b₂ : OddsVec}
    (ha : DecaysViaPauli a₁ a₂) (hb : DecaysViaPauli b₁ b₂)
    (ha₁ : a₁.infidelity < 1 / 2) (ha₂ : a₂.infidelity < 1 / 2)
    (hb₁ : b₁.infidelity < 1 / 2) :
    discardProb B a₁ b₁ ≤ discardProb B a₂ b₂ := by
  -- Express `discardProb B u v = s u + s v - 2 * s u * s v` using the anticommuting weight `s`.
  let s : OddsVec → ℝ := fun u =>
    match B with
    | .X => u.prob .Y + u.prob .Z
    | .Y => u.prob .X + u.prob .Z
    | .Z => u.prob .X + u.prob .Y
  have hs_le_half : ∀ u : OddsVec, u.infidelity < 1 / 2 → s u ≤ 1 / 2 := by
    intro u hu
    have hinf : u.prob .X + u.prob .Y + u.prob .Z = u.infidelity := by
      simp [OddsVec.prob_eq, OddsVec.infidelity_eq, add_div]
    cases B <;> simp only [s] <;>
      linarith [u.prob_nonneg .X, u.prob_nonneg .Y, u.prob_nonneg .Z]
  have hstar_eq (u v : OddsVec) :
      discardProb B u v = s u + s v - 2 * s u * s v := by
    have hsum_u := u.sum_prob
    have hsum_v := v.sum_prob
    change ∑ P ∈ ({.I, .X, .Y, .Z} : Finset Pauli), u.prob P = 1 at hsum_u
    change ∑ P ∈ ({.I, .X, .Y, .Z} : Finset Pauli), v.prob P = 1 at hsum_v
    simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton] at hsum_u hsum_v
    cases B <;>
      simp only [discardProb, s, OddsVec.prob_eq, OddsVec.coord_X, OddsVec.coord_Y,
        OddsVec.coord_Z] <;>
      field_simp [u.total_ne_zero, v.total_ne_zero] <;>
      simp only [OddsVec.total_eq] <;>
      ring
  have hs_mono :
      ∀ {u₁ u₂ : OddsVec}, DecaysViaPauli u₁ u₂ → u₁.infidelity < 1 / 2 → s u₁ ≤ s u₂ := by
    intro u₁ u₂ hdec hu₁
    rw [decaysViaPauli_iff] at hdec
    rcases hdec with ⟨q, hq_nn, hq_sum, heq⟩
    change ∑ P ∈ ({.I, .X, .Y, .Z} : Finset Pauli), q P = 1 at hq_sum
    simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton] at hq_sum
    have hpX := decaysViaPauli_prob_eq heq .X
    have hpY := decaysViaPauli_prob_eq heq .Y
    have hpZ := decaysViaPauli_prob_eq heq .Z
    have hsum1 := u₁.sum_prob
    change ∑ P ∈ ({.I, .X, .Y, .Z} : Finset Pauli), u₁.prob P = 1 at hsum1
    simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
      not_false_eq_true, Finset.sum_insert, Finset.sum_singleton] at hsum1
    have hle1 : s u₁ ≤ 1 / 2 := hs_le_half u₁ hu₁
    have hsum4 (R : Pauli) :
        ∑ P : Pauli, q P * u₁.prob (pauliMul P R) =
          q .I * u₁.prob (pauliMul .I R) + q .X * u₁.prob (pauliMul .X R) +
          q .Y * u₁.prob (pauliMul .Y R) + q .Z * u₁.prob (pauliMul .Z R) := by
      change ∑ P ∈ ({.I, .X, .Y, .Z} : Finset Pauli), _ = _
      simp [add_assoc]
    rw [hsum4] at hpX hpY hpZ
    simp only [pauliMul_I_left, pauliMul_self, pauliMul_X_Y, pauliMul_Y_X, pauliMul_X_Z,
      pauliMul_Z_X, pauliMul_Y_Z, pauliMul_Z_Y] at hpX hpY hpZ
    cases B
    · simp only [s] at hle1 ⊢
      have hconv : u₂.prob .Y + u₂.prob .Z =
          (u₁.prob .Y + u₁.prob .Z) + (1 - 2 * (u₁.prob .Y + u₁.prob .Z)) * (q .Y + q .Z) := by
        linear_combination hpY + hpZ + (u₁.prob .Y + u₁.prob .Z) * hq_sum + (q .Y + q .Z) * hsum1
      nlinarith [hq_nn .Y, hq_nn .Z]
    · simp only [s] at hle1 ⊢
      have hconv : u₂.prob .X + u₂.prob .Z =
          (u₁.prob .X + u₁.prob .Z) + (1 - 2 * (u₁.prob .X + u₁.prob .Z)) * (q .X + q .Z) := by
        linear_combination hpX + hpZ + (u₁.prob .X + u₁.prob .Z) * hq_sum + (q .X + q .Z) * hsum1
      nlinarith [hq_nn .X, hq_nn .Z]
    · simp only [s] at hle1 ⊢
      have hconv : u₂.prob .X + u₂.prob .Y =
          (u₁.prob .X + u₁.prob .Y) + (1 - 2 * (u₁.prob .X + u₁.prob .Y)) * (q .X + q .Y) := by
        linear_combination hpX + hpY + (u₁.prob .X + u₁.prob .Y) * hq_sum + (q .X + q .Y) * hsum1
      nlinarith [hq_nn .X, hq_nn .Y]
  rw [hstar_eq a₁ b₁, hstar_eq a₂ b₂]
  have hsa := hs_mono ha ha₁
  have hsb := hs_mono hb hb₁
  have hsa2 := hs_le_half a₂ ha₂
  have hsb1 := hs_le_half b₁ hb₁
  nlinarith

end Papers.arxiv_2311_10971

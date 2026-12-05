module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Md. Rabiul Islam Khan, Shadman Shahriar,
   Shaikh Farhan Rafid, "A Linear Time Quantum Algorithm for Pairwise Sequence Alignment",
   arXiv:2307.04479, https://arxiv.org/abs/2307.04479. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import CslibFrontier.Foundations.Quantum.Fourier
public import Papers.arxiv_2307_04479.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Circuit Primitives: qRAM, Hadamard Path Generation, Draper Adder, and Profit Circuit

This module formalizes the quantum circuit building blocks from Sections 3.6 and 4.1–4.4 of
Khan, Shahriar, and Rafid (`arXiv:2307.04479`) on top of `Cslib.Quantum.Circuit`,
`Cslib.Quantum.Gate`, `Cslib.Quantum.Gate.controlled`, and `Cslib.Quantum.qft`:

* **Section 3.6 (qRAM, Eqs. 1–2, `main.tex:283-295`)**: `qramGate`, `qramGate_mul_self`,
  `qramGate_eval_ket_zero`, and `qramGate_eval_superposition`.
* **Section 4.1 (Hadamard Path Generation, Figure 5, `main.tex:297-345`)**: `hadamardLayer`,
  `hadamardLayer_run_zero`, and `hadamardLayer_step_register_uniform` (uniform superposition over
  all `4 ^ t` transition strings on `2 * t` step qubits).
* **Section 4.2 (Draper QFT Quantum Adder, Figure 6, Eq. 3, `main.tex:348-413`)**:
  `draperPhaseGate` (`R_k = diag(1, 1, 1, exp(i π / 2^k))`), `draperPhase_prod_eq_stdAddChar`,
  `draperAddUnitary`, `draperAddUnitary_eval_ket`, and `ctrlDraperIncUnitary_eval_ket`.
* **Section 4.3 (Character-Matching Circuit, Figure 7, `main.tex:415-460`)**: `fig7Circuit` and
  `fig7Circuit_target_both_one_iff` proving both target qubits are `|1⟩` iff the two characters
  fetched from `qRAM_h` and `qRAM_v` coincide.
* **Section 4.4 (Profit-Calculation Circuit, Figure 8, `main.tex:461-524`)**:
  `fig8LiteralStepUnitary`, the counterexample `fig8_literal_violates_table1` showing that omitting
  the diagonal-transition control on the match-bonus `+1` gate (`main.tex:511`) violates Table 1,
  and the repaired unitary `repairedStepUnitary` together with `repairedMultiStep_editPath`
  accumulating the exact `pathProfit 1 1 2` along any valid `EditPath`.
-/

public section

namespace Papers.arxiv_2307_04479

open Cslib.Quantum Matrix Finset
open scoped Real

/-! ### Bit-Register Concatenation Helpers -/

/-- Concatenate an `a`-bit register `x` and a `d`-bit register `y` into an `(a + d)`-bit word. -/
@[expose] def joinBits {a d : ℕ} (x : Fin a → Bool) (y : Fin d → Bool) :
    Fin (a + d) → Bool :=
  fun i => if h : i.val < a then x ⟨i.val, h⟩ else y ⟨i.val - a, by omega⟩

/-- Extract the leading `a` bits of an `(a + d)`-bit word. -/
@[expose] def leftBits {a d : ℕ} (w : Fin (a + d) → Bool) : Fin a → Bool :=
  fun i => w ⟨i.val, by omega⟩

/-- Extract the trailing `d` bits of an `(a + d)`-bit word. -/
@[expose] def rightBits {a d : ℕ} (w : Fin (a + d) → Bool) : Fin d → Bool :=
  fun j => w ⟨a + j.val, by omega⟩

@[simp] theorem leftBits_joinBits {a d : ℕ} (x : Fin a → Bool) (y : Fin d → Bool) :
    leftBits (joinBits x y) = x := by
  funext i
  simp [leftBits, joinBits, i.isLt]

@[simp] theorem rightBits_joinBits {a d : ℕ} (x : Fin a → Bool) (y : Fin d → Bool) :
    rightBits (joinBits x y) = y := by
  funext j
  have h : ¬ (a + j.val < a) := by omega
  simp [rightBits, joinBits, h]

@[simp] theorem joinBits_leftBits_rightBits {a d : ℕ} (w : Fin (a + d) → Bool) :
    joinBits (leftBits w) (rightBits w) = w := by
  funext i
  simp only [joinBits, leftBits, rightBits]
  split_ifs with h
  · rfl
  · congr 1
    apply Fin.ext
    dsimp only
    omega

/-! ### Section 3.6: Quantum Random Access Memory (qRAM, Eqs. 1–2, `main.tex:283-295`) -/

/-- Classical reversible involution underlying qRAM: `|j⟩|y⟩ ↦ |j⟩|y ⊕ D(j)⟩`. -/
def qramFlip {a d : ℕ} (D : (Fin a → Bool) → (Fin d → Bool))
    (w : Fin (a + d) → Bool) : Fin (a + d) → Bool :=
  joinBits (leftBits w) (fun j => rightBits w j ^^ D (leftBits w) j)

theorem qramFlip_involutive {a d : ℕ} (D : (Fin a → Bool) → (Fin d → Bool)) :
    Function.Involutive (qramFlip D) := by
  intro w
  simp only [qramFlip, leftBits_joinBits, rightBits_joinBits]
  have h : (fun j => (rightBits w j ^^ D (leftBits w) j) ^^ D (leftBits w) j) = rightBits w := by
    funext j
    cases rightBits w j <;> cases D (leftBits w) j <;> rfl
  rw [h, joinBits_leftBits_rightBits]

/-- The unitary qRAM gate on `a + d` qubits (`a` address qubits, `d` data qubits) implementing
`|j⟩_a |y⟩_d ↦ |j⟩_a |y ⊕ D_j⟩_d` (Section 3.6, `main.tex:283-295`). -/
noncomputable def qramGate {a d : ℕ} (D : (Fin a → Bool) → (Fin d → Bool)) : Gate (a + d) :=
  Gate.ofInvolutive (qramFlip D) (qramFlip_involutive D)

/-- The qRAM gate is self-inverse (`U² = I`), enabling clean uncomputation of data registers. -/
theorem qramGate_mul_self {a d : ℕ} (D : (Fin a → Bool) → (Fin d → Bool)) :
    qramGate D * qramGate D = 1 := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, Submonoid.coe_one, Matrix.mul_apply, Matrix.one_apply, qramGate,
    Gate.ofInvolutive, Gate.ofPerm_apply, Function.Involutive.coe_toPerm]
  rw [Finset.sum_eq_single (qramFlip D x)]
  · simp [qramFlip_involutive D x]
  · intro z _ hz
    simp [hz]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Action of `qramGate D` on any computational basis state `|addr⟩|data⟩`. -/
theorem qramGate_eval_ket {a d : ℕ} (D : (Fin a → Bool) → (Fin d → Bool))
    (addr : Fin a → Bool) (data : Fin d → Bool) :
    unitaryEquiv (qramGate D) (ket (joinBits addr data)) =
      ket (joinBits addr (fun j => data j ^^ D addr j)) := by
  ext y
  simp only [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, qramGate, Gate.ofInvolutive,
    Gate.ofPerm_apply, Function.Involutive.coe_toPerm, qramFlip, leftBits_joinBits,
    rightBits_joinBits]

/-- Equation (2) (`main.tex:292`): `qRAM` maps `|j⟩_a |0⟩_d` to `|j⟩_a |D_j⟩_d`. -/
theorem qramGate_eval_ket_zero {a d : ℕ} (D : (Fin a → Bool) → (Fin d → Bool))
    (addr : Fin a → Bool) :
    unitaryEquiv (qramGate D) (ket (joinBits addr (fun _ => false))) =
      ket (joinBits addr (D addr)) := by
  simpa using qramGate_eval_ket D addr (fun _ => false)

/-- Equation (1) (`main.tex:288`): `qRAM` maps a coherent address superposition
`∑_j ψ_j |j⟩_a |0⟩_d` to `∑_j ψ_j |j⟩_a |D_j⟩_d`. -/
theorem qramGate_eval_superposition {a d : ℕ} (D : (Fin a → Bool) → (Fin d → Bool))
    (ψ : (Fin a → Bool) → ℂ) :
    unitaryEquiv (qramGate D)
        (∑ addr : Fin a → Bool, ψ addr • ket (joinBits addr (fun _ => false))) =
      ∑ addr : Fin a → Bool, ψ addr • ket (joinBits addr (D addr)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun addr _ => ?_
  rw [map_smul, qramGate_eval_ket_zero]

/-! ### Section 4.1: Hadamard Path Generation (Figure 5, `main.tex:297-345`) -/

/-- Embedding of a single-qubit gate onto wire `i` of an `m`-qubit register. -/
def singleWireEmb {m : ℕ} (i : Fin m) : Fin 1 ↪ Fin m where
  toFun _ := i
  inj' _ _ _ := Subsingleton.elim _ _

@[simp] theorem singleWireEmb_apply {m : ℕ} (i : Fin m) (a : Fin 1) :
    singleWireEmb i a = i := by rfl

/-- Apply Hadamard gates sequentially to wires `0, 1, …, k - 1` of an `m`-qubit register. -/
noncomputable def hadamardPrefix (m : ℕ) : (k : ℕ) → k ≤ m → Circuit m
  | 0, _ => []
  | k + 1, hk =>
      hadamardPrefix m k (by omega) ++
        [PlacedGate.mk 1 Gate.hadamard (singleWireEmb ⟨k, hk⟩)]

/-- The full Hadamard layer `H^{⊗ m}` on an `m`-qubit register (Section 4.1, Figure 5). -/
noncomputable def hadamardLayer (m : ℕ) : Circuit m :=
  hadamardPrefix m m le_rfl

private theorem hadamard_eval_apply {m : ℕ} (i : Fin m) (ψ : Qubits m) (y : Fin m → Bool) :
    ((PlacedGate.mk 1 Gate.hadamard (singleWireEmb i)).eval ψ).ofLp y =
      ((Real.sqrt 2)⁻¹ : ℝ) *
        (ψ.ofLp (Function.update y i false) +
          (if y i then -1 else 1) * ψ.ofLp (Function.update y i true)) := by
  let g : PlacedGate m := PlacedGate.mk 1 Gate.hadamard (singleWireEmb i)
  change (unitaryEquiv g.matrix ψ).ofLp y = _
  rw [unitaryEquiv_apply, mulVec, dotProduct]
  have hsupp : ∀ x : Fin m → Bool,
      (g.matrix : Matrix _ _ ℂ) y x * ψ.ofLp x =
        if x = Function.update y i false then
          ((Real.sqrt 2)⁻¹ : ℝ) * ψ.ofLp (Function.update y i false)
        else if x = Function.update y i true then
          ((Real.sqrt 2)⁻¹ : ℝ) * (if y i then -1 else 1) * ψ.ofLp (Function.update y i true)
        else 0 := fun x => by
    have hag : (∀ j : Fin m, (¬ ∃ a : Fin 1, singleWireEmb i a = j) → y j = x j) ↔
        (x = Function.update y i false ∨ x = Function.update y i true) := by
      constructor
      · intro h
        cases hxi : x i
        · left
          funext j
          by_cases hji : j = i
          · subst hji; simp [hxi]
          · simp only [Function.update, hji]
            exact (h j (by rintro ⟨_, rfl⟩; exact hji rfl)).symm
        · right
          funext j
          by_cases hji : j = i
          · subst hji; simp [hxi]
          · simp only [Function.update, hji]
            exact (h j (by rintro ⟨_, rfl⟩; exact hji rfl)).symm
      · rintro (rfl | rfl) j hj
        · have hji : j ≠ i := fun h => hj ⟨0, h.symm⟩
          simp [Function.update, hji]
        · have hji : j ≠ i := fun h => hj ⟨0, h.symm⟩
          simp [Function.update, hji]
    rw [PlacedGate.matrix_apply]
    change (if ∀ j, (¬ ∃ a : Fin 1, singleWireEmb i a = j) → y j = x j then
        (Gate.hadamard : Matrix _ _ ℂ) (y ∘ singleWireEmb i) (x ∘ singleWireEmb i)
      else 0) * ψ.ofLp x = _
    by_cases h0 : x = Function.update y i false
    · subst h0
      have hcond : ∀ j, (¬ ∃ a : Fin 1, singleWireEmb i a = j) →
          y j = Function.update y i false j := hag.mpr (Or.inl rfl)
      rw [ite_eq_left_iff.mpr (fun hn => absurd hcond hn),
        ite_eq_left_iff.mpr (fun hn => absurd rfl hn)]
      simp only [Gate.hadamard_apply, Function.comp_apply, singleWireEmb_apply,
        Function.update_self, Bool.and_false, Bool.false_eq_true, ↓reduceIte, one_mul]
    · by_cases h1 : x = Function.update y i true
      · subst h1
        have hcond : ∀ j, (¬ ∃ a : Fin 1, singleWireEmb i a = j) →
            y j = Function.update y i true j := hag.mpr (Or.inr rfl)
        rw [ite_eq_left_iff.mpr (fun hn => absurd hcond hn),
          ite_eq_right_iff.mpr (fun hp => absurd hp h0),
          ite_eq_left_iff.mpr (fun hn => absurd rfl hn)]
        simp only [Gate.hadamard_apply, Function.comp_apply, singleWireEmb_apply,
          Function.update_self, Bool.and_true]
        ring
      · have hcond : ¬ ∀ j, (¬ ∃ a : Fin 1, singleWireEmb i a = j) → y j = x j := by
          intro hc
          rcases hag.mp hc with rfl | rfl
          · exact h0 rfl
          · exact h1 rfl
        rw [ite_eq_right_iff.mpr (fun hp => absurd hp hcond),
          ite_eq_right_iff.mpr (fun hp => absurd hp h0),
          ite_eq_right_iff.mpr (fun hp => absurd hp h1), zero_mul]
  rw [Finset.sum_congr rfl fun x _ => hsupp x]
  have hne : Function.update y i false ≠ Function.update y i true := by
    intro h
    have := congrFun h i
    simp at this
  rw [Finset.sum_ite, Finset.filter_eq',
    ite_eq_left_iff.mpr (fun hn => absurd (Finset.mem_univ _) hn),
    Finset.sum_singleton, Finset.sum_ite, Finset.filter_filter]
  have hfilt : (Finset.univ.filter fun x => x ≠ Function.update y i false ∧
      x = Function.update y i true) = {Function.update y i true} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => h.2, fun hx => ⟨hx ▸ hne.symm, hx⟩⟩
  rw [hfilt, Finset.sum_singleton, Finset.sum_const_zero, add_zero]
  ring

private theorem hadamardPrefix_run_zero (m : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ m) (y : Fin m → Bool),
      (Circuit.run (hadamardPrefix m k hk) (fun _ => false)).ofLp y =
        if ∀ j : Fin m, k ≤ j.val → y j = false then
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k
        else 0
  | 0, _, y => by
    simp only [hadamardPrefix, Circuit.run, Circuit.eval_nil, ket_apply, pow_zero]
    have hiff : (y = fun _ => false) ↔ ∀ j : Fin m, 0 ≤ j.val → y j = false := by
      simp [funext_iff]
    rw [if_congr hiff rfl rfl]
  | k + 1, hk, y => by
    simp only [hadamardPrefix, Circuit.run, Circuit.eval_append, Circuit.eval_cons,
      Circuit.eval_nil]
    rw [hadamard_eval_apply]
    have ih0 := hadamardPrefix_run_zero m k (by omega) (Function.update y ⟨k, hk⟩ false)
    have ih1 := hadamardPrefix_run_zero m k (by omega) (Function.update y ⟨k, hk⟩ true)
    change (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      ((Circuit.run (hadamardPrefix m k (by omega)) (fun _ => false)).ofLp
          (Function.update y ⟨k, hk⟩ false) +
        (if y ⟨k, hk⟩ then -1 else 1) *
          (Circuit.run (hadamardPrefix m k (by omega)) (fun _ => false)).ofLp
            (Function.update y ⟨k, hk⟩ true)) = _
    rw [ih0, ih1]
    have hnot1 : ¬ ∀ j : Fin m, k ≤ j.val → Function.update y ⟨k, hk⟩ true j = false := by
      intro h
      have := h ⟨k, hk⟩ (le_refl k)
      simp at this
    rw [ite_eq_right_iff.mpr (fun hp => absurd hp hnot1), mul_zero, add_zero]
    have hiff :
        (∀ j : Fin m, k ≤ j.val → Function.update y ⟨k, hk⟩ false j = false) ↔
        (∀ j : Fin m, k + 1 ≤ j.val → y j = false) := by
      constructor
      · intro h j hj
        have hne : j ≠ ⟨k, hk⟩ := fun heq => by
          rw [heq] at hj
          dsimp only at hj
          omega
        simpa [Function.update, hne] using h j (by omega)
      · intro h j hj
        by_cases hjk : j = ⟨k, hk⟩
        · subst hjk; simp
        · have hj1 : k + 1 ≤ j.val := by
            have : j.val ≠ k := fun heq => hjk (Fin.ext heq)
            omega
          simpa [Function.update, hjk] using h j hj1
    by_cases hcond : ∀ j : Fin m, k + 1 ≤ j.val → y j = false
    · rw [ite_eq_left_iff.mpr (fun hn => absurd (hiff.mpr hcond) hn),
        ite_eq_left_iff.mpr (fun hn => absurd hcond hn), pow_succ']
    · rw [ite_eq_right_iff.mpr (fun hp => absurd (hiff.mp hp) hcond),
        ite_eq_right_iff.mpr (fun hp => absurd hp hcond), mul_zero]

/-- Applying the Hadamard layer `H^{⊗ m}` to `|0⟩^{⊗ m}` prepares the exact uniform superposition
with amplitude `2^{-m/2}` on every computational basis state `y : Fin m → Bool`. -/
theorem hadamardLayer_run_zero (m : ℕ) (y : Fin m → Bool) :
    (Circuit.run (hadamardLayer m) (fun _ => false)).ofLp y =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ m := by
  have h := hadamardPrefix_run_zero m m le_rfl y
  have hv : ∀ j : Fin m, m ≤ j.val → y j = false := fun j hj => absurd hj (not_le_of_gt j.isLt)
  simpa [hadamardLayer, hv] using h

/-- **Section 4.1 Path-Generation Superposition (`main.tex:250, 298`)**:
Applying Hadamard gates to the `2 * t` step qubits produces a uniform superposition over all
`4 ^ t` transition bitstrings, each with amplitude `1 / 2^t` and measurement probability
`1 / 4^t`. -/
theorem hadamardLayer_step_register_uniform (t : ℕ) (y : Fin (2 * t) → Bool) :
    (Circuit.run (hadamardLayer (2 * t)) (fun _ => false)).ofLp y = ((2 ^ t : ℝ)⁻¹ : ℂ) ∧
      ‖(Circuit.run (hadamardLayer (2 * t)) (fun _ => false)).ofLp y‖ ^ 2 = (4 ^ t : ℝ)⁻¹ := by
  have hamp := hadamardLayer_run_zero (2 * t) y
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [sq, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have hval : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (2 * t) = (((2 ^ t : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [pow_mul, hsq, ← Complex.ofReal_pow, inv_pow]
  rw [hval] at hamp
  have hamp' : (Circuit.run (hadamardLayer (2 * t)) (fun _ => false)).ofLp y =
      ((2 ^ t : ℝ)⁻¹ : ℂ) := by
    simpa [Complex.ofReal_inv, Complex.ofReal_pow] using hamp
  refine ⟨hamp', ?_⟩
  rw [hamp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_pow,
    ← pow_mul, mul_comm t 2, pow_mul]
  norm_num

/-! ### Section 4.2: Draper Quantum Adder Circuit (Figure 6, Eq. 3, `main.tex:348-413`) -/

/-- Single-qubit phase gate `diag(1, exp(i θ))`. -/
noncomputable def phaseGate (θ : ℝ) : Gate 1 :=
  ⟨Matrix.diagonal fun b : Fin 1 → Bool => if b 0 then Complex.exp (Complex.I * θ) else 1, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single y]
    · by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte]
        cases y 0
        · simp
        · simp only [↓reduceIte, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
            Complex.conj_ofReal, ← Complex.exp_add]
          have h0 : Complex.I * (θ : ℂ) + -Complex.I * (θ : ℂ) = 0 := by ring
          rw [h0, Complex.exp_zero]
      · simp [hyx, Ne.symm hyx]
    · intro z _ hzy
      simp [Ne.symm hzy]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem⟩

@[simp] theorem phaseGate_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (phaseGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y = x then (if y 0 then Complex.exp (Complex.I * θ) else 1) else 0 := by
  simp only [phaseGate, Matrix.diagonal_apply]

/-- Controlled phase rotation matrix `R_k = diag(1, 1, 1, exp(i π / 2^k))` from Equation (3)
and Figure 6 (`main.tex:371-406`). -/
noncomputable def draperPhaseGate (k : ℕ) : Gate 2 :=
  Gate.controlled (phaseGate (Real.pi / (2 : ℝ) ^ k))

/-- Exact matrix entries of `R_k` (Equation (3), `main.tex:401-406`). -/
theorem draperPhaseGate_apply (k : ℕ) (y x : Fin 2 → Bool) :
    (draperPhaseGate k : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) y x =
      if y = x then
        if y 0 && y 1 then Complex.exp (Complex.I * (Real.pi / (2 : ℝ) ^ k)) else 1
      else 0 := by
  rw [draperPhaseGate, Gate.controlled_apply, phaseGate_apply]
  have h1 : ((fun _ : Fin 1 => y 1) = (fun _ : Fin 1 => x 1)) ↔ y 1 = x 1 :=
    ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
  have h2 : (y = x) ↔ (y 0 = x 0 ∧ y 1 = x 1) := by
    simp only [funext_iff, Fin.forall_fin_two, Fin.isValue]
  rw [if_congr h1 rfl rfl, if_congr h2 rfl rfl]
  cases hy0 : y 0 <;> cases hx0 : x 0 <;> cases hy1 : y 1 <;> cases hx1 : x 1 <;> simp

/-- Unsigned big-endian integer value of an `m`-qubit bitstring `w`:
`msbNat w = ∑_{k=0}^{m-1} w(k) · 2^{m - 1 - k}`. -/
def msbNat {m : ℕ} (w : Fin m → Bool) : ℕ :=
  ∑ k : Fin m, if w k then 2 ^ (m - 1 - k.val) else 0

/-- **Draper Phase Factorization Identity (Figure 6, Equation (3), `main.tex:371-406`)**:
When the control bit is `1`, applying `R_0, …, R_{m-1}` across the `m` qubits in the QFT basis
multiplies `|w⟩` by `exp(2πi · msbNat w / 2^m) = ZMod.stdAddChar (msbNat w : ZMod (2^m))`. -/
theorem draperPhase_prod_eq_stdAddChar (m : ℕ) (w : Fin m → Bool) :
    (∏ k : Fin m,
        (draperPhaseGate k.val : Matrix _ _ ℂ) (twoBits true (w k)) (twoBits true (w k))) =
      (ZMod.stdAddChar ((msbNat w : ℕ) : ZMod (2 ^ m)) : ℂ) := by
  have hfactor : ∀ k : Fin m,
      (draperPhaseGate k.val : Matrix _ _ ℂ) (twoBits true (w k)) (twoBits true (w k)) =
        Complex.exp (if w k then Complex.I * (Real.pi / (2 : ℝ) ^ k.val) else 0) := fun k => by
    rw [draperPhaseGate_apply]
    cases hwk : w k <;> simp
  rw [Finset.prod_congr rfl fun k _ => hfactor k, ← Complex.exp_sum,
    ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  congr 1
  rw [msbNat, Nat.cast_sum, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  cases hwk : w k
  · simp
  · simp only [↓reduceIte, Nat.cast_pow, Nat.cast_ofNat]
    have hpow : (2 : ℂ) ^ (m - 1 - k.val) * (2 : ℂ) ^ (k.val + 1) = (2 : ℂ) ^ m := by
      rw [← pow_add]
      congr 1
      omega
    have h2k : ((2 : ℂ) ^ k.val) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2m : ((2 : ℂ) ^ m) ≠ 0 := pow_ne_zero _ (by norm_num)
    push_cast
    rw [← mul_div_assoc, div_eq_div_iff h2k h2m]
    have hpow' : (2 : ℂ) ^ (m - 1 - k.val) * (2 : ℂ) ^ k.val * 2 = (2 : ℂ) ^ m := by
      rw [mul_assoc, ← pow_succ]
      exact hpow
    linear_combination Complex.I * Real.pi * hpow'.symm

/-- Diagonal Fourier-basis phase-shift unitary `Φ_N(b) : |j⟩ ↦ stdAddChar(b · j) |j⟩` on
`ZMod N`. -/
noncomputable def fourierPhaseShift (N : ℕ) [NeZero N] (b : ZMod N) : unitaryGroup (ZMod N) ℂ :=
  ⟨Matrix.diagonal fun j : ZMod N => (ZMod.stdAddChar (b * j) : ℂ), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext j k
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single j]
    · by_cases hjk : j = k
      · subst hjk
        simp only [↓reduceIte, Complex.star_def, ← AddChar.map_neg_eq_conj,
          ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
      · simp [hjk, eq_comm]
    · intro l _ hlj
      simp [Ne.symm hlj]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem⟩

/-- **Draper QFT Quantum Adder (`main.tex:396-410`)**:
`QFT_N† · Φ_N(b) · QFT_N` acting on `ZMod N`, using `Cslib.Quantum.qft`. -/
noncomputable def draperAddUnitary (N : ℕ) [NeZero N] (b : ZMod N) : unitaryGroup (ZMod N) ℂ :=
  star (qft N) * fourierPhaseShift N b * qft N

/-- **Correctness of Draper's QFT Adder (`main.tex:396-410`)**:
For every `a, b : ZMod N`, `QFT_N† · Φ_N(b) · QFT_N |a⟩ = |a + b⟩`. -/
theorem draperAddUnitary_eval_ket (N : ℕ) [NeZero N] (a b : ZMod N) :
    unitaryEquiv (draperAddUnitary N b) (ket a) = ket (a + b) := by
  ext c
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  simp only [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, draperAddUnitary, Submonoid.coe_mul,
    Matrix.mul_apply, Unitary.coe_star, Matrix.star_apply]
  have hinner : ∀ j : ZMod N,
      (∑ l : ZMod N, star ((qft N : Matrix _ _ ℂ) l c) *
          (fourierPhaseShift N b : Matrix _ _ ℂ) l j) * (qft N : Matrix _ _ ℂ) j a =
        (N : ℂ)⁻¹ * ZMod.stdAddChar (j * (a + b - c)) := fun j => by
    simp only [fourierPhaseShift, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, qft_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [← AddChar.map_neg_eq_conj]
    have hmul :
        ((Real.sqrt N)⁻¹ : ℝ) * (ZMod.stdAddChar (-(j * c)) : ℂ) *
            (ZMod.stdAddChar (b * j) : ℂ) *
            (((Real.sqrt N)⁻¹ : ℝ) * (ZMod.stdAddChar (j * a) : ℂ)) =
          (((Real.sqrt N)⁻¹ : ℝ) * ((Real.sqrt N)⁻¹ : ℝ)) *
            ((ZMod.stdAddChar (-(j * c)) : ℂ) * (ZMod.stdAddChar (b * j) : ℂ) *
              (ZMod.stdAddChar (j * a) : ℂ)) := by ring
    rw [hmul, sqrt_inv_mul_sqrt_inv, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  rw [Finset.sum_congr rfl fun j _ => hinner j, ← Finset.mul_sum,
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N), ZMod.card]
  by_cases hca : c = a + b
  · subst hca
    simp [hN]
  · have hne : a + b - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hca)
    simp [hca, hne]

/-- Controlled Draper `+1` quantum adder on `Bool × ZMod N` (Figure 6, `main.tex:352-394`):
applies `draperAddUnitary N 1` when the control bit is `true`, and identity when `false`. -/
noncomputable def ctrlDraperIncUnitary (N : ℕ) [NeZero N] :
    unitaryGroup (Bool × ZMod N) ℂ :=
  ⟨Matrix.of fun y x =>
      if y.1 = x.1 then
        if x.1 then (draperAddUnitary N 1 : Matrix (ZMod N) (ZMod N) ℂ) y.2 x.2
        else if y.2 = x.2 then 1 else 0
      else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    have hU : (draperAddUnitary N 1 : Matrix (ZMod N) (ZMod N) ℂ) *
        star (draperAddUnitary N 1 : Matrix (ZMod N) (ZMod N) ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff.mp (draperAddUnitary N 1).2
    ext ⟨cy, y⟩ ⟨cx, x⟩
    rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Matrix.star_apply, Matrix.of_apply]
    cases cy <;> cases cx
    · simp only [↓reduceIte, Bool.false_eq_true, zero_mul]
      rw [Finset.sum_const_zero, zero_add, Finset.sum_eq_single y]
      · by_cases hyx : y = x
        · subst hyx; simp
        · simp [hyx, Ne.symm hyx]
      · intro z _ hzy; simp [Ne.symm hzy]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp
    · simp
    · simp only [↓reduceIte, Bool.true_eq_false, zero_mul]
      rw [Finset.sum_const_zero, add_zero]
      have hentry := congrFun (congrFun hU y) x
      rw [Matrix.mul_apply, Matrix.one_apply] at hentry
      simpa [Matrix.star_apply] using hentry⟩

/-- **Correctness of Figure 6 (`main.tex:352-410`)**:
The controlled Draper `+1` adder leaves `|false, a⟩` unchanged and maps `|true, a⟩` to
`|true, a + 1⟩` modulo `N`. -/
theorem ctrlDraperIncUnitary_eval_ket (N : ℕ) [NeZero N] (c : Bool) (a : ZMod N) :
    unitaryEquiv (ctrlDraperIncUnitary N) (ket (c, a)) =
      ket (c, if c then a + 1 else a) := by
  ext ⟨cy, y⟩
  simp only [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ctrlDraperIncUnitary, Matrix.of_apply]
  cases c <;> cases cy
  · simp
  · simp
  · simp
  · have h := congrFun (congrArg WithLp.ofLp (draperAddUnitary_eval_ket N a 1)) y
    simp only [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    simpa using h

/-! ### Section 4.3: Circuit for Matching Characters (Figure 7, `main.tex:415-460`) -/

/-- Three-qubit negatively doubly-controlled NOT gate `|a, b, t⟩ ↦ |a, b, t ⊕ (¬a ∧ ¬b)⟩`,
corresponding to `cnot q[4] ~ q[2, 3]` in Figure 7 (`main.tex:448`). -/
noncomputable def cnotNegCtrl2 : Gate 3 :=
  Gate.ofInvolutive (fun x => Function.update x 2 (x 2 ^^ (!x 0 && !x 1))) fun x => by
    funext i
    fin_cases i
    · simp [Function.update]
    · simp [Function.update]
    · change Function.update (Function.update x 2 (x 2 ^^ (!x 0 && !x 1))) 2
          (Function.update x 2 (x 2 ^^ (!x 0 && !x 1)) 2 ^^
            (!Function.update x 2 (x 2 ^^ (!x 0 && !x 1)) 0 &&
              !Function.update x 2 (x 2 ^^ (!x 0 && !x 1)) 1)) 2 = x 2
      simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
        Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2)]
      cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl

/-- Helper embedding for placing `qRAM_h` on wires `[0, aH)` and `[aH + aV, aH + aV + 2)`. -/
def fig7QramHEmb (aH aV : ℕ) : Fin (aH + 2) ↪ Fin (aH + aV + 6) where
  toFun i := if h : i.val < aH then ⟨i.val, by omega⟩ else ⟨aH + aV + (i.val - aH), by omega⟩
  inj' i j hij := by
    simp only [Fin.ext_iff] at hij
    apply Fin.ext
    split_ifs at hij <;> dsimp only at hij <;> omega

private theorem fig7QramHEmb_apply (aH aV : ℕ) (i : Fin (aH + 2)) :
    fig7QramHEmb aH aV i =
      if h : i.val < aH then ⟨i.val, by omega⟩ else ⟨aH + aV + (i.val - aH), by omega⟩ := by rfl

/-- Helper embedding for placing `qRAM_v` on wires `[aH, aH + aV)` and
`[aH + aV + 2, aH + aV + 4)`. -/
def fig7QramVEmb (aH aV : ℕ) : Fin (aV + 2) ↪ Fin (aH + aV + 6) where
  toFun i :=
    if h : i.val < aV then ⟨aH + i.val, by omega⟩ else ⟨aH + aV + 2 + (i.val - aV), by omega⟩
  inj' i j hij := by
    simp only [Fin.ext_iff] at hij
    apply Fin.ext
    split_ifs at hij <;> dsimp only at hij <;> omega

private theorem fig7QramVEmb_apply (aH aV : ℕ) (i : Fin (aV + 2)) :
    fig7QramVEmb aH aV i =
      if h : i.val < aV then ⟨aH + i.val, by omega⟩ else ⟨aH + aV + 2 + (i.val - aV), by omega⟩ :=
  by rfl

/-- Helper embedding selecting `(charH[b], charV[b], target[b])` inside the `aH + aV + 6` register
of Figure 7. -/
def fig7BitMatchEmb (aH aV : ℕ) (b : Fin 2) : Fin 3 ↪ Fin (aH + aV + 6) where
  toFun
    | ⟨0, _⟩ => ⟨aH + aV + b.val, by omega⟩
    | ⟨1, _⟩ => ⟨aH + aV + 2 + b.val, by omega⟩
    | ⟨2, _⟩ => ⟨aH + aV + 4 + b.val, by omega⟩
  inj' i j hij := by
    fin_cases i <;> fin_cases j <;> simp only [Fin.ext_iff] at hij ⊢ <;> omega

/-- Pack the five registers `(addrH, addrV, charH, charV, target)` of Figure 7 into a single
`(aH + aV + 6)`-qubit computational basis string. -/
@[expose] def packFig7 {aH aV : ℕ} (addrH : Fin aH → Bool) (addrV : Fin aV → Bool)
    (charH charV target : Fin 2 → Bool) : Fin (aH + aV + 6) → Bool :=
  fun i =>
    if h1 : i.val < aH then addrH ⟨i.val, h1⟩
    else if h2 : i.val < aH + aV then addrV ⟨i.val - aH, by omega⟩
    else if h3 : i.val < aH + aV + 2 then charH ⟨i.val - (aH + aV), by omega⟩
    else if h4 : i.val < aH + aV + 4 then charV ⟨i.val - (aH + aV + 2), by omega⟩
    else target ⟨i.val - (aH + aV + 4), by omega⟩

private theorem packFig7_addrH {aH aV : ℕ} (addrH : Fin aH → Bool) (addrV : Fin aV → Bool)
    (cH cV t : Fin 2 → Bool) (j : Fin aH) :
    packFig7 addrH addrV cH cV t ⟨j.val, by omega⟩ = addrH j := by
  simp [packFig7, j.isLt]

private theorem packFig7_addrV {aH aV : ℕ} (addrH : Fin aH → Bool) (addrV : Fin aV → Bool)
    (cH cV t : Fin 2 → Bool) (j : Fin aV) :
    packFig7 addrH addrV cH cV t ⟨aH + j.val, by omega⟩ = addrV j := by
  have h1 : ¬ (aH + j.val < aH) := by omega
  have h2 : aH + j.val < aH + aV := by omega
  simp [packFig7, h1, h2]

private theorem packFig7_charH {aH aV : ℕ} (addrH : Fin aH → Bool) (addrV : Fin aV → Bool)
    (cH cV t : Fin 2 → Bool) (b : Fin 2) :
    packFig7 addrH addrV cH cV t ⟨aH + aV + b.val, by omega⟩ = cH b := by
  have h1 : ¬ (aH + aV + b.val < aH) := by omega
  have h2 : ¬ (aH + aV + b.val < aH + aV) := by omega
  have h3 : aH + aV + b.val < aH + aV + 2 := by omega
  simp [packFig7, h1, h2, h3]

private theorem packFig7_charV {aH aV : ℕ} (addrH : Fin aH → Bool) (addrV : Fin aV → Bool)
    (cH cV t : Fin 2 → Bool) (b : Fin 2) :
    packFig7 addrH addrV cH cV t ⟨aH + aV + 2 + b.val, by omega⟩ = cV b := by
  have h1 : ¬ (aH + aV + 2 + b.val < aH) := by omega
  have h2 : ¬ (aH + aV + 2 + b.val < aH + aV) := by omega
  have h3 : ¬ (aH + aV + 2 + b.val < aH + aV + 2) := by omega
  have h4 : aH + aV + 2 + b.val < aH + aV + 4 := by omega
  simp [packFig7, h1, h2, h3, h4]

private theorem packFig7_target {aH aV : ℕ} (addrH : Fin aH → Bool) (addrV : Fin aV → Bool)
    (cH cV t : Fin 2 → Bool) (b : Fin 2) :
    packFig7 addrH addrV cH cV t ⟨aH + aV + 4 + b.val, by omega⟩ = t b := by
  have h1 : ¬ (aH + aV + 4 + b.val < aH) := by omega
  have h2 : ¬ (aH + aV + 4 + b.val < aH + aV) := by omega
  have h3 : ¬ (aH + aV + 4 + b.val < aH + aV + 2) := by omega
  have h4 : ¬ (aH + aV + 4 + b.val < aH + aV + 4) := by omega
  simp [packFig7, h1, h2, h3, h4]

/-- **Figure 7 Character-Matching Quantum Circuit (`main.tex:417-458`)**:
1. `qRAM_h` loads `seqH addrH` into `charH` (line 438).
2. `qRAM_v` loads `seqV addrV` into `charV` (line 442).
3. Bitwise `cnotNegCtrl2` (`cnot target ~ (charH, charV)`, line 448) on bits `0` and `1`.
4. Bitwise `Gate.toffoli` (`cnot target | (charH, charV)`, line 449) on bits `0` and `1`. -/
noncomputable def fig7Circuit {aH aV : ℕ}
    (seqH : (Fin aH → Bool) → (Fin 2 → Bool))
    (seqV : (Fin aV → Bool) → (Fin 2 → Bool)) : Circuit (aH + aV + 6) :=
  [ PlacedGate.mk (aH + 2) (qramGate seqH) (fig7QramHEmb aH aV),
    PlacedGate.mk (aV + 2) (qramGate seqV) (fig7QramVEmb aH aV),
    PlacedGate.mk 3 cnotNegCtrl2 (fig7BitMatchEmb aH aV 0),
    PlacedGate.mk 3 cnotNegCtrl2 (fig7BitMatchEmb aH aV 1),
    PlacedGate.mk 3 Gate.toffoli (fig7BitMatchEmb aH aV 0),
    PlacedGate.mk 3 Gate.toffoli (fig7BitMatchEmb aH aV 1) ]

private theorem eval_ofInvolutive_ket {k n : ℕ} {f : (Fin k → Bool) → Fin k → Bool}
    (hf : Function.Involutive f) (A : Fin k ↪ Fin n) (x y : Fin n → Bool)
    (hon : ∀ i : Fin k, y (A i) = f (x ∘ A) i)
    (hoff : ∀ j : Fin n, (¬ ∃ i : Fin k, A i = j) → y j = x j) :
    (PlacedGate.mk k (Gate.ofInvolutive f hf) A).eval (ket x) = ket y := by
  rw [Gate.ofInvolutive, PlacedGate.eval_ofPerm_ket]
  congr 1
  funext j
  by_cases hj : ∃ i : Fin k, A i = j
  · rcases hj with ⟨i, rfl⟩
    rw [splitEquiv_symm_apply_wire, Function.Involutive.coe_toPerm, hon i]
  · rw [splitEquiv_symm_apply_of_not _ _ _ j hj, splitEquiv_apply_snd, hoff j hj]

private theorem fig7_step_qramH {aH aV : ℕ}
    (seqH : (Fin aH → Bool) → (Fin 2 → Bool))
    (addrH : Fin aH → Bool) (addrV : Fin aV → Bool) (cV t : Fin 2 → Bool) :
    (PlacedGate.mk (aH + 2) (qramGate seqH) (fig7QramHEmb aH aV)).eval
      (ket (packFig7 addrH addrV (fun _ => false) cV t)) =
    ket (packFig7 addrH addrV (seqH addrH) cV t) := by
  apply eval_ofInvolutive_ket (qramFlip_involutive seqH)
  · intro i
    have hl :
        leftBits (packFig7 addrH addrV (fun _ => false) cV t ∘ fig7QramHEmb aH aV) = addrH := by
      funext j
      change packFig7 addrH addrV (fun _ => false) cV t (fig7QramHEmb aH aV ⟨j.val, by omega⟩) = _
      simp only [fig7QramHEmb_apply, j.isLt, ↓reduceDIte]
      exact packFig7_addrH _ _ _ _ _ j
    have hr : rightBits (packFig7 addrH addrV (fun _ => false) cV t ∘ fig7QramHEmb aH aV) =
        fun _ => false := by
      funext j
      change packFig7 addrH addrV (fun _ => false) cV t
        (fig7QramHEmb aH aV ⟨aH + j.val, by omega⟩) = false
      have hge : ¬ (aH + j.val < aH) := by omega
      simp only [fig7QramHEmb_apply, hge, ↓reduceDIte, Nat.add_sub_cancel_left]
      exact packFig7_charH addrH addrV (fun _ => false) cV t j
    simp only [qramFlip, hl, hr, Bool.false_xor]
    by_cases hi : i.val < aH
    · simp only [fig7QramHEmb_apply, hi, ↓reduceDIte, joinBits]
      exact packFig7_addrH _ _ _ _ _ ⟨i.val, hi⟩
    · simp only [fig7QramHEmb_apply, hi, ↓reduceDIte, joinBits]
      exact packFig7_charH _ _ _ _ _ ⟨i.val - aH, by omega⟩
  · intro j hj
    simp only [packFig7]
    split_ifs with h1 h2 h3
    · exfalso
      refine hj ⟨⟨j.val, by omega⟩, ?_⟩
      apply Fin.ext
      simp only [fig7QramHEmb_apply, h1, ↓reduceDIte]
    · rfl
    · exfalso
      refine hj ⟨⟨aH + (j.val - (aH + aV)), by omega⟩, ?_⟩
      apply Fin.ext
      have hge : ¬ (aH + (j.val - (aH + aV)) < aH) := by omega
      simp only [fig7QramHEmb_apply, hge, ↓reduceDIte]
      omega
    · rfl
    · rfl

private theorem fig7_step_qramV {aH aV : ℕ}
    (seqV : (Fin aV → Bool) → (Fin 2 → Bool))
    (addrH : Fin aH → Bool) (addrV : Fin aV → Bool) (cH t : Fin 2 → Bool) :
    (PlacedGate.mk (aV + 2) (qramGate seqV) (fig7QramVEmb aH aV)).eval
      (ket (packFig7 addrH addrV cH (fun _ => false) t)) =
    ket (packFig7 addrH addrV cH (seqV addrV) t) := by
  apply eval_ofInvolutive_ket (qramFlip_involutive seqV)
  · intro i
    have hl :
        leftBits (packFig7 addrH addrV cH (fun _ => false) t ∘ fig7QramVEmb aH aV) = addrV := by
      funext j
      change packFig7 addrH addrV cH (fun _ => false) t (fig7QramVEmb aH aV ⟨j.val, by omega⟩) = _
      simp only [fig7QramVEmb_apply, j.isLt, ↓reduceDIte]
      exact packFig7_addrV _ _ _ _ _ j
    have hr : rightBits (packFig7 addrH addrV cH (fun _ => false) t ∘ fig7QramVEmb aH aV) =
        fun _ => false := by
      funext j
      change packFig7 addrH addrV cH (fun _ => false) t
        (fig7QramVEmb aH aV ⟨aV + j.val, by omega⟩) = false
      have hge : ¬ (aV + j.val < aV) := by omega
      simp only [fig7QramVEmb_apply, hge, ↓reduceDIte, Nat.add_sub_cancel_left]
      exact packFig7_charV addrH addrV cH (fun _ => false) t j
    simp only [qramFlip, hl, hr, Bool.false_xor]
    by_cases hi : i.val < aV
    · simp only [fig7QramVEmb_apply, hi, ↓reduceDIte, joinBits]
      exact packFig7_addrV _ _ _ _ _ ⟨i.val, hi⟩
    · simp only [fig7QramVEmb_apply, hi, ↓reduceDIte, joinBits]
      exact packFig7_charV _ _ _ _ _ ⟨i.val - aV, by omega⟩
  · intro j hj
    simp only [packFig7]
    split_ifs with h1 h2 h3 h4
    · rfl
    · exfalso
      refine hj ⟨⟨j.val - aH, by omega⟩, ?_⟩
      apply Fin.ext
      have hlt : j.val - aH < aV := by omega
      simp only [fig7QramVEmb_apply, hlt, ↓reduceDIte]
      omega
    · rfl
    · exfalso
      refine hj ⟨⟨aV + (j.val - (aH + aV + 2)), by omega⟩, ?_⟩
      apply Fin.ext
      have hge : ¬ (aV + (j.val - (aH + aV + 2)) < aV) := by omega
      simp only [fig7QramVEmb_apply, hge, ↓reduceDIte]
      omega
    · rfl

private theorem fig7_step_cnotNegCtrl2 {aH aV : ℕ}
    (addrH : Fin aH → Bool) (addrV : Fin aV → Bool) (cH cV : Fin 2 → Bool)
    (b : Fin 2) (tPre tPost : Fin 2 → Bool)
    (htb : tPost b = (tPre b ^^ (!cH b && !cV b)))
    (hother : ∀ b' : Fin 2, b' ≠ b → tPost b' = tPre b') :
    (PlacedGate.mk 3 cnotNegCtrl2 (fig7BitMatchEmb aH aV b)).eval
      (ket (packFig7 addrH addrV cH cV tPre)) =
    ket (packFig7 addrH addrV cH cV tPost) := by
  have hcomp :
      packFig7 addrH addrV cH cV tPre ∘ fig7BitMatchEmb aH aV b =
        fun r : Fin 3 => match r with
          | ⟨0, _⟩ => cH b
          | ⟨1, _⟩ => cV b
          | ⟨2, _⟩ => tPre b := by
    funext r
    fin_cases r
    · exact packFig7_charH addrH addrV cH cV tPre b
    · exact packFig7_charV addrH addrV cH cV tPre b
    · exact packFig7_target addrH addrV cH cV tPre b
  rw [cnotNegCtrl2]
  apply eval_ofInvolutive_ket
  · intro i
    rw [hcomp]
    fin_cases i
    · change packFig7 addrH addrV cH cV tPost ⟨aH + aV + b.val, _⟩ = _
      rw [packFig7_charH]; rfl
    · change packFig7 addrH addrV cH cV tPost ⟨aH + aV + 2 + b.val, _⟩ = _
      rw [packFig7_charV]; rfl
    · change packFig7 addrH addrV cH cV tPost ⟨aH + aV + 4 + b.val, _⟩ = _
      rw [packFig7_target, htb]; rfl
  · intro j hj
    simp only [packFig7]
    split_ifs with c1 c2 c3 c4
    · rfl
    · rfl
    · rfl
    · rfl
    · apply hother
      intro heq
      refine hj ⟨2, ?_⟩
      apply Fin.ext
      change aH + aV + 4 + b.val = j.val
      have hval := congrArg Fin.val heq
      dsimp only at hval
      omega

private theorem fig7_step_toffoli {aH aV : ℕ}
    (addrH : Fin aH → Bool) (addrV : Fin aV → Bool) (cH cV : Fin 2 → Bool)
    (b : Fin 2) (tPre tPost : Fin 2 → Bool)
    (htb : tPost b = (tPre b ^^ (cH b && cV b)))
    (hother : ∀ b' : Fin 2, b' ≠ b → tPost b' = tPre b') :
    (PlacedGate.mk 3 Gate.toffoli (fig7BitMatchEmb aH aV b)).eval
      (ket (packFig7 addrH addrV cH cV tPre)) =
    ket (packFig7 addrH addrV cH cV tPost) := by
  have hcomp :
      packFig7 addrH addrV cH cV tPre ∘ fig7BitMatchEmb aH aV b =
        fun r : Fin 3 => match r with
          | ⟨0, _⟩ => cH b
          | ⟨1, _⟩ => cV b
          | ⟨2, _⟩ => tPre b := by
    funext r
    fin_cases r
    · exact packFig7_charH addrH addrV cH cV tPre b
    · exact packFig7_charV addrH addrV cH cV tPre b
    · exact packFig7_target addrH addrV cH cV tPre b
  rw [Gate.toffoli]
  apply eval_ofInvolutive_ket
  · intro i
    rw [hcomp]
    fin_cases i
    · change packFig7 addrH addrV cH cV tPost ⟨aH + aV + b.val, _⟩ = _
      rw [packFig7_charH]; rfl
    · change packFig7 addrH addrV cH cV tPost ⟨aH + aV + 2 + b.val, _⟩ = _
      rw [packFig7_charV]; rfl
    · change packFig7 addrH addrV cH cV tPost ⟨aH + aV + 4 + b.val, _⟩ = _
      rw [packFig7_target, htb]; rfl
  · intro j hj
    simp only [packFig7]
    split_ifs with c1 c2 c3 c4
    · rfl
    · rfl
    · rfl
    · rfl
    · apply hother
      intro heq
      refine hj ⟨2, ?_⟩
      apply Fin.ext
      change aH + aV + 4 + b.val = j.val
      have hval := congrArg Fin.val heq
      dsimp only at hval
      omega

/-- **Exact state evolution of Figure 7 (`main.tex:415-460`)**:
Starting from `|addrH, addrV, 00, 00, 00⟩`, `fig7Circuit` outputs
`|addrH, addrV, seqH addrH, seqV addrV, target⟩` where
`target b = decide (seqH addrH b = seqV addrV b)`. -/
theorem fig7Circuit_run_ket {aH aV : ℕ}
    (seqH : (Fin aH → Bool) → (Fin 2 → Bool))
    (seqV : (Fin aV → Bool) → (Fin 2 → Bool))
    (addrH : Fin aH → Bool) (addrV : Fin aV → Bool) :
    Circuit.run (fig7Circuit seqH seqV)
        (packFig7 addrH addrV (fun _ => false) (fun _ => false) (fun _ => false)) =
      ket (packFig7 addrH addrV (seqH addrH) (seqV addrV)
        (fun b => decide (seqH addrH b = seqV addrV b))) := by
  let z2 : Fin 2 → Bool := fun _ => false
  let sH := seqH addrH
  let sV := seqV addrV
  let t1 : Fin 2 → Bool := twoBits (!sH 0 && !sV 0) false
  let t2 : Fin 2 → Bool := fun b => !sH b && !sV b
  let t3 : Fin 2 → Bool := twoBits ((!sH 0 && !sV 0) ^^ (sH 0 && sV 0)) (!sH 1 && !sV 1)
  let t4 : Fin 2 → Bool := fun b => decide (sH b = sV b)
  simp only [Circuit.run, fig7Circuit, Circuit.eval_cons, Circuit.eval_nil]
  rw [fig7_step_qramH seqH addrH addrV z2 z2, fig7_step_qramV seqV addrH addrV sH z2]
  rw [fig7_step_cnotNegCtrl2 addrH addrV sH sV 0 z2 t1
      (by simp [t1, z2]) (fun b' hb' => by fin_cases b' <;> simp [t1, z2] at hb' ⊢)]
  rw [fig7_step_cnotNegCtrl2 addrH addrV sH sV 1 t1 t2
      (by simp [t1, t2]) (fun b' hb' => by fin_cases b' <;> simp [t1, t2] at hb' ⊢)]
  rw [fig7_step_toffoli addrH addrV sH sV 0 t2 t3
      (by simp [t2, t3]) (fun b' hb' => by fin_cases b' <;> simp [t2, t3] at hb' ⊢)]
  rw [fig7_step_toffoli addrH addrV sH sV 1 t3 t4
      (by simp only [t3, t4, twoBits_one]; cases sH 1 <;> cases sV 1 <;> rfl)
      (fun b' hb' => by
        fin_cases b'
        · change t4 0 = t3 0
          simp only [t3, t4, twoBits_zero]
          cases sH 0 <;> cases sV 0 <;> rfl
        · exact absurd rfl hb')]

/-- **Section 4.3 Claim (`main.tex:459`)**:
Both target bits produced by Figure 7 equal `|1⟩` iff the two fetched characters match. -/
theorem fig7Circuit_target_both_one_iff {aH aV : ℕ}
    (seqH : (Fin aH → Bool) → (Fin 2 → Bool))
    (seqV : (Fin aV → Bool) → (Fin 2 → Bool))
    (addrH : Fin aH → Bool) (addrV : Fin aV → Bool) :
    (fun b : Fin 2 => decide (seqH addrH b = seqV addrV b)) = twoBits true true ↔
      seqH addrH = seqV addrV := by
  constructor
  · intro h
    funext b
    have hb := congrFun h b
    fin_cases b <;> simpa using hb
  · intro h
    funext b
    fin_cases b <;> simp [h]

/-! ### Section 4.4: Profit-Calculation Circuit (Figure 8, `main.tex:461-524`) -/

/-- State register for a single step of the Figure 8 profit-calculation circuit:
horizontal/vertical transition qubits (`stepH, stepV`), horizontal/vertical index counters
(`counterH, counterV`), accumulated profit (`profit`), and two-qubit character scratch registers
(`charH, charV`). -/
@[ext] structure ProfitReg (mh mv mp : ℕ) : Type where
  /-- Horizontal transition qubit (`step_horz`). -/
  stepH : Bool
  /-- Vertical transition qubit (`step_vert`). -/
  stepV : Bool
  /-- Horizontal sequence index counter (`counter_horz`). -/
  counterH : ZMod mh
  /-- Vertical sequence index counter (`counter_vert`). -/
  counterV : ZMod mv
  /-- Accumulated path profit (`profit`). -/
  profit : ZMod mp
  /-- Two-qubit horizontal character register (`char_horz`). -/
  charH : Bool × Bool
  /-- Two-qubit vertical character register (`char_vert`). -/
  charV : Bool × Bool
  deriving DecidableEq

/-- Equivalence between `ProfitReg mh mv mp` and its underlying product of finite registers. -/
def profitRegEquiv (mh mv mp : ℕ) :
    ProfitReg mh mv mp ≃
      Bool × Bool × ZMod mh × ZMod mv × ZMod mp × (Bool × Bool) × (Bool × Bool) where
  toFun r := (r.stepH, r.stepV, r.counterH, r.counterV, r.profit, r.charH, r.charV)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2⟩
  left_inv r := by cases r; rfl
  right_inv t := by rcases t with ⟨_, _, _, _, _, _, _⟩; rfl

/-- `ProfitReg mh mv mp` is finite whenever `mh, mv, mp` are nonzero. -/
instance instFintypeProfitReg (mh mv mp : ℕ) [NeZero mh] [NeZero mv] [NeZero mp] :
    Fintype (ProfitReg mh mv mp) :=
  Fintype.ofEquiv _ (profitRegEquiv mh mv mp).symm

/-- Bitwise XOR on a pair of qubits (`Bool × Bool`). -/
@[expose] def xorPair (a b : Bool × Bool) : Bool × Bool :=
  (a.1 ^^ b.1, a.2 ^^ b.2)

@[simp] theorem xorPair_false_left (a : Bool × Bool) : xorPair (false, false) a = a := by
  cases a; simp [xorPair]

@[simp] theorem xorPair_self (a : Bool × Bool) : xorPair a a = (false, false) := by
  cases a; simp [xorPair]

theorem xorPair_involutive_right (b : Bool × Bool) :
    Function.Involutive (fun a => xorPair a b) := by
  intro a
  rcases a with ⟨a0, a1⟩
  rcases b with ⟨b0, b1⟩
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> rfl

/-- Unitary permutation matrix associated with a bijection `σ` of a finite register `ι`. -/
noncomputable def permUnitary {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) :
    unitaryGroup ι ℂ :=
  ⟨σ⁻¹.permMatrix ℂ, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
      Matrix.permMatrix_one]⟩

/-- A permutation unitary maps computational basis state `|x⟩` to `|σ x⟩`. -/
theorem permUnitary_eval_ket {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) (x : ι) :
    unitaryEquiv (permUnitary σ) (ket x) = ket (σ x) := by
  ext y
  simp only [unitaryEquiv_apply, mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, permUnitary]
  by_cases h : y = σ x
  · simp [h]
  · simp [h, Equiv.symm_apply_eq]

/-- Encode a DNA sequence `u` into a 1-based qRAM lookup table on `ZMod m` returning a 2-qubit
pair (`Bool × Bool`) matching Table 2 (`nucleotideEquiv`). -/
def seqTable (m : ℕ) (u : List Nucleotide) (idx : ZMod m) : Bool × Bool :=
  if h : 0 < idx.val ∧ idx.val ≤ u.length then
    let w := nucleotideEquiv (u.get ⟨idx.val - 1, by omega⟩)
    (w 0, w 1)
  else
    (false, false)

/-- **Literal Figure 8 Single-Step Unitary (`main.tex:496-511`)**:
Follows the exact gate sequence drawn in Figure 8:
1. `+1` on `counterH` controlled on `stepH` (line 496) and `+1` on `counterV` controlled on
   `stepV` (line 497);
2. `+1` on `profit` controlled on `stepH` (line 500) and `+1` on `profit` controlled on `stepV`
   (line 501);
3. `qRAM_h` into `charH` (line 504) and `qRAM_v` into `charV` (line 505);
4. `CNOT` from `charH` to `charV` (line 510);
5. `+1` on `profit` negatively controlled on `charV = (false, false)` (line 511, without diagonal
   step control). -/
noncomputable def fig8LiteralStepUnitary {mh mv mp : ℕ} [NeZero mh] [NeZero mv] [NeZero mp]
    (seqH : ZMod mh → Bool × Bool) (seqV : ZMod mv → Bool × Bool) :
    unitaryGroup (ProfitReg mh mv mp) ℂ :=
  let gCounter : Equiv.Perm (ProfitReg mh mv mp) :=
    { toFun := fun r =>
        { r with
          counterH := if r.stepH then r.counterH + 1 else r.counterH
          counterV := if r.stepV then r.counterV + 1 else r.counterV }
      invFun := fun r =>
        { r with
          counterH := if r.stepH then r.counterH - 1 else r.counterH
          counterV := if r.stepV then r.counterV - 1 else r.counterV }
      left_inv := fun r => by
        rcases r with ⟨sh, sv, _, _, _, _, _⟩; cases sh <;> cases sv <;> simp
      right_inv := fun r => by
        rcases r with ⟨sh, sv, _, _, _, _, _⟩; cases sh <;> cases sv <;> simp }
  let gBaseProfit : Equiv.Perm (ProfitReg mh mv mp) :=
    { toFun := fun r =>
        let pr1 := if r.stepH then r.profit + 1 else r.profit
        { r with profit := if r.stepV then pr1 + 1 else pr1 }
      invFun := fun r =>
        let pr1 := if r.stepV then r.profit - 1 else r.profit
        { r with profit := if r.stepH then pr1 - 1 else pr1 }
      left_inv := fun r => by
        rcases r with ⟨sh, sv, _, _, _, _, _⟩; cases sh <;> cases sv <;> simp
      right_inv := fun r => by
        rcases r with ⟨sh, sv, _, _, _, _, _⟩; cases sh <;> cases sv <;> simp }
  let gQram : Equiv.Perm (ProfitReg mh mv mp) :=
    { toFun := fun r =>
        { r with charH := xorPair r.charH (seqH r.counterH),
                 charV := xorPair r.charV (seqV r.counterV) }
      invFun := fun r =>
        { r with charH := xorPair r.charH (seqH r.counterH),
                 charV := xorPair r.charV (seqV r.counterV) }
      left_inv := fun r => by
        cases r
        simp only [ProfitReg.mk.injEq, true_and]
        exact ⟨xorPair_involutive_right _ _, xorPair_involutive_right _ _⟩
      right_inv := fun r => by
        cases r
        simp only [ProfitReg.mk.injEq, true_and]
        exact ⟨xorPair_involutive_right _ _, xorPair_involutive_right _ _⟩ }
  let gCnot : Equiv.Perm (ProfitReg mh mv mp) :=
    { toFun := fun r => { r with charV := xorPair r.charV r.charH }
      invFun := fun r => { r with charV := xorPair r.charV r.charH }
      left_inv := fun r => by
        cases r
        simp only [ProfitReg.mk.injEq, true_and]
        exact xorPair_involutive_right _ _
      right_inv := fun r => by
        cases r
        simp only [ProfitReg.mk.injEq, true_and]
        exact xorPair_involutive_right _ _ }
  let gMatchBonus : Equiv.Perm (ProfitReg mh mv mp) :=
    { toFun := fun r =>
        { r with profit := if r.charV = (false, false) then r.profit + 1 else r.profit }
      invFun := fun r =>
        { r with profit := if r.charV = (false, false) then r.profit - 1 else r.profit }
      left_inv := fun r => by
        rcases r with ⟨_, _, _, _, _, _, cV⟩
        by_cases h : cV = (false, false) <;> simp [h]
      right_inv := fun r => by
        rcases r with ⟨_, _, _, _, _, _, cV⟩
        by_cases h : cV = (false, false) <;> simp [h] }
  permUnitary gMatchBonus * permUnitary gCnot * permUnitary gQram *
    permUnitary gBaseProfit * permUnitary gCounter

/-- **Counterexample to Literal Figure 8 (`main.tex:496-511`) vs. Table 1 (`main.tex:228-236`)**:
Because line 511 omits control on `(stepH, stepV) = (true, true)`, running the literal Figure 8
circuit on a no-transition step `|00⟩` (for `u = [A], v = [A]`) increments the profit register to
`1` instead of Table 1's `0` — and on a horizontal step `|10⟩` increments profit to `2` instead of
Table 1's `1`. -/
theorem fig8_literal_violates_table1 :
    let u : List Nucleotide := [.A]
    let v : List Nucleotide := [.A]
    let U := fig8LiteralStepUnitary (mh := 4) (mv := 4) (mp := 8) (seqTable 4 u) (seqTable 4 v)
    unitaryEquiv U (ket ⟨false, false, 0, 0, 0, (false, false), (false, false)⟩) =
      ket ⟨false, false, 0, 0, 1, (false, false), (false, false)⟩ ∧
    (1 : ZMod 8) ≠ (qubitStepProfit 1 1 2 true (twoBits false false) : ZMod 8) ∧
    unitaryEquiv U (ket ⟨true, false, 0, 0, 0, (false, false), (false, false)⟩) =
      ket ⟨true, false, 1, 0, 2, (false, false), (false, false)⟩ ∧
    (2 : ZMod 8) ≠ (qubitStepProfit 1 1 2 true (twoBits true false) : ZMod 8) := by
  dsimp only
  have htable0 : seqTable 4 [Nucleotide.A] (0 : ZMod 4) = (false, false) := by
    simp [seqTable]
  have htable1 : seqTable 4 [Nucleotide.A] (1 : ZMod 4) = (false, false) := by
    simp [seqTable]
  have hne0 : (1 : ZMod 8) ≠ (qubitStepProfit 1 1 2 true (twoBits false false) : ZMod 8) := by
    rw [qubitStepProfit_zero_zero]; decide
  have hne1 : (2 : ZMod 8) ≠ (qubitStepProfit 1 1 2 true (twoBits true false) : ZMod 8) := by
    rw [qubitStepProfit_one_zero]; decide
  have h11 : (1 : ZMod 8) + 1 = (2 : ZMod 8) := by decide
  refine ⟨?_, hne0, ?_, hne1⟩
  · simp [fig8LiteralStepUnitary, unitaryEquiv_mul, permUnitary_eval_ket, htable0]
  · simp [fig8LiteralStepUnitary, unitaryEquiv_mul, permUnitary_eval_ket, htable0, htable1, h11]

/-- **Repaired Figure 8 Single-Step Profit Unitary**:
Adds the missing `(stepH && stepV)` diagonal-step control to the match-bonus `+1` gate and
uncomputes the temporary `charH`/`charV` registers using the inverse `CNOT` and self-inverse
`qRAM` gates. -/
noncomputable def repairedStepUnitary {mh mv mp : ℕ} [NeZero mh] [NeZero mv] [NeZero mp]
    (seqH : ZMod mh → Bool × Bool) (seqV : ZMod mv → Bool × Bool) :
    unitaryGroup (ProfitReg mh mv mp) ℂ :=
  let gCounter : Equiv.Perm (ProfitReg mh mv mp) :=
    { toFun := fun r =>
        { r with
          counterH := if r.stepH then r.counterH + 1 else r.counterH
          counterV := if r.stepV then r.counterV + 1 else r.counterV }
      invFun := fun r =>
        { r with
          counterH := if r.stepH then r.counterH - 1 else r.counterH
          counterV := if r.stepV then r.counterV - 1 else r.counterV }
      left_inv := fun r => by
        rcases r with ⟨sh, sv, _, _, _, _, _⟩; cases sh <;> cases sv <;> simp
      right_inv := fun r => by
        rcases r with ⟨sh, sv, _, _, _, _, _⟩; cases sh <;> cases sv <;> simp }
  let gBaseProfit : Equiv.Perm (ProfitReg mh mv mp) :=
    { toFun := fun r =>
        let pr1 := if r.stepH then r.profit + 1 else r.profit
        { r with profit := if r.stepV then pr1 + 1 else pr1 }
      invFun := fun r =>
        let pr1 := if r.stepV then r.profit - 1 else r.profit
        { r with profit := if r.stepH then pr1 - 1 else pr1 }
      left_inv := fun r => by
        rcases r with ⟨sh, sv, _, _, _, _, _⟩; cases sh <;> cases sv <;> simp
      right_inv := fun r => by
        rcases r with ⟨sh, sv, _, _, _, _, _⟩; cases sh <;> cases sv <;> simp }
  let gQram : Equiv.Perm (ProfitReg mh mv mp) :=
    { toFun := fun r =>
        { r with charH := xorPair r.charH (seqH r.counterH),
                 charV := xorPair r.charV (seqV r.counterV) }
      invFun := fun r =>
        { r with charH := xorPair r.charH (seqH r.counterH),
                 charV := xorPair r.charV (seqV r.counterV) }
      left_inv := fun r => by
        cases r
        simp only [ProfitReg.mk.injEq, true_and]
        exact ⟨xorPair_involutive_right _ _, xorPair_involutive_right _ _⟩
      right_inv := fun r => by
        cases r
        simp only [ProfitReg.mk.injEq, true_and]
        exact ⟨xorPair_involutive_right _ _, xorPair_involutive_right _ _⟩ }
  let gCnot : Equiv.Perm (ProfitReg mh mv mp) :=
    { toFun := fun r => { r with charV := xorPair r.charV r.charH }
      invFun := fun r => { r with charV := xorPair r.charV r.charH }
      left_inv := fun r => by
        cases r
        simp only [ProfitReg.mk.injEq, true_and]
        exact xorPair_involutive_right _ _
      right_inv := fun r => by
        cases r
        simp only [ProfitReg.mk.injEq, true_and]
        exact xorPair_involutive_right _ _ }
  let gDiagMatchBonus : Equiv.Perm (ProfitReg mh mv mp) :=
    { toFun := fun r =>
        { r with
          profit :=
            if r.stepH && r.stepV && decide (r.charV = (false, false)) then r.profit + 1
            else r.profit }
      invFun := fun r =>
        { r with
          profit :=
            if r.stepH && r.stepV && decide (r.charV = (false, false)) then r.profit - 1
            else r.profit }
      left_inv := fun r => by
        rcases r with ⟨sh, sv, _, _, _, _, cV⟩
        by_cases h : (sh && sv && decide (cV = (false, false))) = true <;> simp [h]
      right_inv := fun r => by
        rcases r with ⟨sh, sv, _, _, _, _, cV⟩
        by_cases h : (sh && sv && decide (cV = (false, false))) = true <;> simp [h] }
  permUnitary gQram * permUnitary gCnot * permUnitary gDiagMatchBonus *
    permUnitary gCnot * permUnitary gQram * permUnitary gBaseProfit * permUnitary gCounter

/-- **Correctness of the Repaired Figure 8 Single-Step Unitary**:
Starting with clean character ancillas `(false, false)`, `repairedStepUnitary` advances the
horizontal and vertical counters according to `(stepH, stepV)`, adds the exact Table 1 transition
profit `qubitStepProfit 1 1 2 (decide (seqH cH' = seqV cV')) (twoBits stepH stepV)`, and
uncomputes both character registers back to `(false, false)`. -/
theorem repairedStepUnitary_eval_ket {mh mv mp : ℕ} [NeZero mh] [NeZero mv] [NeZero mp]
    (seqH : ZMod mh → Bool × Bool) (seqV : ZMod mv → Bool × Bool)
    (sh sv : Bool) (cH : ZMod mh) (cV : ZMod mv) (pr : ZMod mp) :
    let cH' : ZMod mh := if sh then cH + 1 else cH
    let cV' : ZMod mv := if sv then cV + 1 else cV
    unitaryEquiv (repairedStepUnitary seqH seqV)
        (ket ⟨sh, sv, cH, cV, pr, (false, false), (false, false)⟩) =
      ket ⟨sh, sv, cH', cV',
        pr + (qubitStepProfit 1 1 2 (decide (seqH cH' = seqV cV')) (twoBits sh sv) : ZMod mp),
        (false, false), (false, false)⟩ := by
  dsimp only
  set cH' : ZMod mh := if sh then cH + 1 else cH
  set cV' : ZMod mv := if sv then cV + 1 else cV
  have hxor_iff : (xorPair (seqV cV') (seqH cH') = (false, false)) ↔ seqH cH' = seqV cV' := by
    rcases seqH cH' with ⟨a0, a1⟩
    rcases seqV cV' with ⟨b0, b1⟩
    cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> decide
  have huncompV : xorPair (xorPair (xorPair (seqV cV') (seqH cH')) (seqH cH')) (seqV cV') =
      (false, false) := by
    have h1 : xorPair (xorPair (seqV cV') (seqH cH')) (seqH cH') = seqV cV' :=
      xorPair_involutive_right (seqH cH') (seqV cV')
    rw [h1, xorPair_self]
  simp only [repairedStepUnitary, unitaryEquiv_mul, permUnitary_eval_ket, Equiv.coe_fn_mk,
    xorPair_false_left, xorPair_self]
  congr 1
  apply ProfitReg.ext <;> dsimp only
  · cases sh <;> cases sv
    · simp [qubitStepProfit_zero_zero]
    · simp [qubitStepProfit_zero_one]
    · simp [qubitStepProfit_one_zero]
    · by_cases heq : seqH cH' = seqV cV'
      · have hdec : decide (xorPair (seqV cV') (seqH cH') = (false, false)) = true :=
          decide_eq_true (hxor_iff.mpr heq)
        simp only [Bool.and_self, Bool.true_and, ↓reduceIte,
          qubitStepProfit_one_one, decide_eq_true heq]
        change (if decide (xorPair (seqV cV') (seqH cH') = (false, false)) = true then
            pr + 1 + 1 + 1 else pr + 1 + 1) = _
        rw [hdec]
        simp only [↓reduceIte]
        push_cast
        ring
      · have hdec : decide (xorPair (seqV cV') (seqH cH') = (false, false)) = false :=
          decide_eq_false (mt hxor_iff.mp heq)
        simp only [Bool.and_self, Bool.true_and, ↓reduceIte,
          qubitStepProfit_one_one, decide_eq_false heq]
        change (if decide (xorPair (seqV cV') (seqH cH') = (false, false)) = true then
            pr + 1 + 1 + 1 else pr + 1 + 1) = _
        rw [hdec]
        simp only [Bool.false_eq_true, ↓reduceIte]
        push_cast
        ring
  · exact huncompV

/-- Iterative multi-step profit accumulation obtained by running `repairedStepUnitary` across a
list of 2-qubit transitions starting from `(cH, cV, pr)`. -/
def runRepairedSteps {mh mv mp : ℕ} [NeZero mh] [NeZero mv] [NeZero mp]
    (seqH : ZMod mh → Bool × Bool) (seqV : ZMod mv → Bool × Bool) :
    List (Fin 2 → Bool) → ZMod mh × ZMod mv × ZMod mp → ZMod mh × ZMod mv × ZMod mp
  | [], st => st
  | w :: ws, (cH, cV, pr) =>
      let cH' := if w 0 then cH + 1 else cH
      let cV' := if w 1 then cV + 1 else cV
      let pr' := pr + (qubitStepProfit 1 1 2 (decide (seqH cH' = seqV cV')) w : ZMod mp)
      runRepairedSteps seqH seqV ws (cH', cV', pr')

private theorem runRepairedSteps_moves {mh mv mp : ℕ} [NeZero mh] [NeZero mv] [NeZero mp]
    (u v : List Nucleotide) (hmu : u.length < mh) (hmv : v.length < mv) :
    ∀ (ms : List GridMove) (i j : ℕ) (pr : ZMod mp),
      i + horzSteps ms = u.length →
      j + vertSteps ms = v.length →
      runRepairedSteps (seqTable mh u) (seqTable mv v)
        (ms.map (fun g => qubitTransitionEquiv.symm (some g))) ((i : ZMod mh), (j : ZMod mv), pr) =
      ((u.length : ZMod mh), (v.length : ZMod mv),
        pr + (movesProfit 1 1 2 ms (u.drop i) (v.drop j) : ZMod mp))
  | [], i, j, pr, hi, hj => by
    simp only [horzSteps_nil, add_zero] at hi
    simp only [vertSteps_nil, add_zero] at hj
    subst hi; subst hj
    simp [runRepairedSteps]
  | .horz :: ms, i, j, pr, hi, hj => by
    simp only [horzSteps_cons, GridMove.dx_horz] at hi
    simp only [vertSteps_cons, GridMove.dy_horz, zero_add] at hj
    have hi_lt : i < u.length := by omega
    have hdrop : u.drop i = u[i] :: u.drop (i + 1) := List.drop_eq_getElem_cons hi_lt
    have hstep : qubitTransitionEquiv.symm (some GridMove.horz) = twoBits true false :=
      qubitTransitionEquiv.symm_apply_eq.mpr qubitTransitionEquiv_one_zero.symm
    simp only [List.map_cons, runRepairedSteps, hstep, twoBits_zero, twoBits_one,
      ↓reduceIte, Bool.false_eq_true, qubitStepProfit_one_zero]
    rw [show ((i : ZMod mh) + 1) = ((i + 1 : ℕ) : ZMod mh) by push_cast; rfl]
    rw [runRepairedSteps_moves u v hmu hmv ms (i + 1) j (pr + ((1 : ℕ) : ZMod mp)) (by omega) hj,
      hdrop, movesProfit_horz]
    push_cast
    ring_nf
  | .vert :: ms, i, j, pr, hi, hj => by
    simp only [horzSteps_cons, GridMove.dx_vert, zero_add] at hi
    simp only [vertSteps_cons, GridMove.dy_vert] at hj
    have hj_lt : j < v.length := by omega
    have hdrop : v.drop j = v[j] :: v.drop (j + 1) := List.drop_eq_getElem_cons hj_lt
    have hstep : qubitTransitionEquiv.symm (some GridMove.vert) = twoBits false true :=
      qubitTransitionEquiv.symm_apply_eq.mpr qubitTransitionEquiv_zero_one.symm
    simp only [List.map_cons, runRepairedSteps, hstep, twoBits_zero, twoBits_one,
      ↓reduceIte, Bool.false_eq_true, qubitStepProfit_zero_one]
    rw [show ((j : ZMod mv) + 1) = ((j + 1 : ℕ) : ZMod mv) by push_cast; rfl]
    rw [runRepairedSteps_moves u v hmu hmv ms i (j + 1) (pr + ((1 : ℕ) : ZMod mp)) hi (by omega),
      hdrop, movesProfit_vert]
    push_cast
    ring_nf
  | .diag :: ms, i, j, pr, hi, hj => by
    simp only [horzSteps_cons, GridMove.dx_diag] at hi
    simp only [vertSteps_cons, GridMove.dy_diag] at hj
    have hi_lt : i < u.length := by omega
    have hj_lt : j < v.length := by omega
    have hdropU : u.drop i = u[i] :: u.drop (i + 1) := List.drop_eq_getElem_cons hi_lt
    have hdropV : v.drop j = v[j] :: v.drop (j + 1) := List.drop_eq_getElem_cons hj_lt
    have hstep : qubitTransitionEquiv.symm (some GridMove.diag) = twoBits true true :=
      qubitTransitionEquiv.symm_apply_eq.mpr qubitTransitionEquiv_one_one.symm
    have hvalI : ((i + 1 : ℕ) : ZMod mh).val = i + 1 := ZMod.val_natCast_of_lt (by omega)
    have hvalJ : ((j + 1 : ℕ) : ZMod mv).val = j + 1 := ZMod.val_natCast_of_lt (by omega)
    have htabU : seqTable mh u ((i + 1 : ℕ) : ZMod mh) =
        (nucleotideEquiv u[i] 0, nucleotideEquiv u[i] 1) := by
      simp only [seqTable, hvalI, Nat.succ_pos, show i + 1 ≤ u.length by omega, and_self,
        ↓reduceDIte, Nat.add_sub_cancel]
      rfl
    have htabV : seqTable mv v ((j + 1 : ℕ) : ZMod mv) =
        (nucleotideEquiv v[j] 0, nucleotideEquiv v[j] 1) := by
      simp only [seqTable, hvalJ, Nat.succ_pos, show j + 1 ≤ v.length by omega, and_self,
        ↓reduceDIte, Nat.add_sub_cancel]
      rfl
    have hpair_eq :
        ((nucleotideEquiv u[i] 0, nucleotideEquiv u[i] 1) =
          (nucleotideEquiv v[j] 0, nucleotideEquiv v[j] 1)) ↔ u[i] = v[j] := by
      constructor
      · intro h
        apply nucleotideEquiv.injective
        rw [← twoBits_eta (nucleotideEquiv u[i]), ← twoBits_eta (nucleotideEquiv v[j])]
        rcases Prod.mk.inj h with ⟨h0, h1⟩
        rw [h0, h1]
      · intro h; rw [h]
    have hmatch :
        decide (seqTable mh u ((i + 1 : ℕ) : ZMod mh) = seqTable mv v ((j + 1 : ℕ) : ZMod mv)) =
          decide (u[i] = v[j]) := by
      rw [htabU, htabV]
      exact decide_eq_decide.mpr hpair_eq
    simp only [List.map_cons, runRepairedSteps, hstep, twoBits_zero, twoBits_one, ↓reduceIte,
      qubitStepProfit_one_one]
    rw [show ((i : ZMod mh) + 1) = ((i + 1 : ℕ) : ZMod mh) by push_cast; rfl,
      show ((j : ZMod mv) + 1) = ((j + 1 : ℕ) : ZMod mv) by push_cast; rfl, hmatch]
    rw [runRepairedSteps_moves u v hmu hmv ms (i + 1) (j + 1) _ (by omega) (by omega),
      hdropU, hdropV, movesProfit_diag]
    by_cases huv : u[i] = v[j]
    · simp only [huv, decide_true, ↓reduceIte]
      push_cast
      ring_nf
    · simp only [huv, decide_false, Bool.false_eq_true, ↓reduceIte]
      push_cast
      ring_nf

/-- **Multi-Step Correctness of the Repaired Figure 8 Circuit**:
Iterating `repairedStepUnitary` along the two-qubit encoding of any valid
`EditPath u.length v.length` with counter capacities `u.length < mh` and `v.length < mv` terminates
at counters `(u.length, v.length)` with exact accumulated profit
`(pathProfit 1 1 2 u v p : ZMod mp)`. -/
theorem repairedMultiStep_editPath {mh mv mp : ℕ} [NeZero mh] [NeZero mv] [NeZero mp]
    (u v : List Nucleotide) (hmu : u.length < mh) (hmv : v.length < mv)
    (p : EditPath u.length v.length) :
    runRepairedSteps (seqTable mh u) (seqTable mv v)
      (p.moves.map (fun g => qubitTransitionEquiv.symm (some g))) (0, 0, 0) =
      ((u.length : ZMod mh), (v.length : ZMod mv), (pathProfit 1 1 2 u v p : ZMod mp)) := by
  have h := runRepairedSteps_moves (mp := mp) u v hmu hmv p.moves 0 0 0
    (by simpa using p.horz_eq) (by simpa using p.vert_eq)
  simpa [pathProfit_eq] using h

end Papers.arxiv_2307_04479

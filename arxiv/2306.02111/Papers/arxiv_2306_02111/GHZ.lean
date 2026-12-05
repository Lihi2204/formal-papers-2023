module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahay Harshvardhan, Sanil Jain, James E.
   McClure, Caleb McIrvin, Ngoc Quy Tran, "Simulating Noisy Quantum Circuits for Cryptographic
   Algorithms", arXiv:2306.02111, https://arxiv.org/abs/2306.02111. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Bipartite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# GHZ Quantum Circuit, Gates, and Entanglement (`arXiv:2306.02111`, §3.2)

This module formalizes the quantum gate definitions, circuit construction, measurement distribution,
and entanglement properties of the Greenberger–Horne–Zeilinger (GHZ) state discussed in Section 3.2
(`sec:GHZ`, Equations (1)–(3)) and the state-vector dimension remark in Section 4 of
`arXiv:2306.02111`.

All constructions build directly on the canonical `CslibFrontier` quantum circuit and density-matrix
carriers (`Cslib.Quantum.Qubits`, `Cslib.Quantum.Gate.hadamard`, `Cslib.Quantum.Gate.cnot`,
`Cslib.Quantum.Circuit`, `Cslib.Quantum.pureState`, `Cslib.Quantum.partialTraceRight`).

## Main definitions

* `Papers.arxiv_2306_02111.singleWire`, `pairWire`: wire embeddings for 1- and 2-qubit gates.
* `Papers.arxiv_2306_02111.placedHadamard`, `placedCnot`: placed Hadamard and CNOT gates.
* `Papers.arxiv_2306_02111.ghzState`: the `n`-qubit GHZ state `(|0^n⟩ + |1^n⟩) / √2`.
* `Papers.arxiv_2306_02111.ghzCircuit`, `ghzCircuit3`: the `n`-qubit and 3-qubit GHZ circuits.
* `Papers.arxiv_2306_02111.ghzSplit`: bipartition of the `(m + 1)`-qubit GHZ state isolating
  qubit `0`.
* `Papers.arxiv_2306_02111.hadamardAllThenCnot3`: witness circuit applying Hadamard to every
  qubit before the CNOT cascade (for the prose clarification on `main.tex:332`).

## Main results

* `Papers.arxiv_2306_02111.qubitState_card`, `qubitState_card_ten`, `circuit_preserves_norm`:
  `Q` qubits span `2 ^ Q` computational basis states (`2 ^ 10 = 1024`) and circuits preserve norm.
* `Papers.arxiv_2306_02111.hadamard_entries`, `cnot_entries`: exact matrix entries matching
  Equations (1) and (2) (`main.tex:316–330`).
* `Papers.arxiv_2306_02111.run_ghzCircuit`, `run_ghzCircuit3`: executing the GHZ circuit on
  `|0^n⟩` prepares `ghzState n`, matching Equation (3) (`main.tex:334–337`).
* `Papers.arxiv_2306_02111.measure_ghzCircuit_allFalse`, `measure_ghzCircuit_allTrue`,
  `measure_ghzCircuit_other`: measuring the GHZ state yields `|0^n⟩` or `|1^n⟩` with probability
  `1/2` each (`main.tex:338`).
* `Papers.arxiv_2306_02111.partialTraceRight_pureState_ghzSplit`,
  `ghzSplit_not_prodState`: the reduced single-qubit state is maximally mixed and the GHZ state
  is genuinely entangled for `n ≥ 2`.
* `Papers.arxiv_2306_02111.hadamardAllThenCnot3_ne_ghzState3`: witness showing that applying `H`
  to all three qubits before CNOTs does not prepare the GHZ state.
-/

public section

namespace Papers.arxiv_2306_02111

open Cslib.Quantum Matrix Finset

/-! ### State-Space Dimension and Unitary Norm Preservation (`main.tex:309–311, 408`) -/

/-- A register of `Q` qubits has `2 ^ Q` computational basis amplitudes (`main.tex:309, 408`). -/
theorem qubitState_card (Q : ℕ) : Fintype.card (Fin Q → Bool) = 2 ^ Q := by
  simp

/-- Ten qubits require state vectors of length `1024` (`main.tex:408`). -/
theorem qubitState_card_ten : Fintype.card (Fin 10 → Bool) = 1024 := by
  simp

/-- Every quantum circuit acts as a unitary isometry preserving state-vector norm
(`main.tex:310–311`). -/
theorem circuit_preserves_norm {n : ℕ} (C : Circuit n) (ψ : Qubits n) :
    ‖C.eval ψ‖ = ‖ψ‖ :=
  Circuit.norm_eval C ψ

/-! ### Hadamard and CNOT Gates (Equations (1)–(2), `main.tex:316–330`) -/

/-- The single-qubit Hadamard gate (`main.tex:316–319`, Equation (1)), reusing
`Cslib.Quantum.Gate.hadamard`. -/
noncomputable abbrev hadamardGate : Gate 1 := Gate.hadamard

/-- The two-qubit Controlled-NOT gate (`main.tex:321–330`, Equation (2)), reusing
`Cslib.Quantum.Gate.cnot`. -/
noncomputable abbrev cnotGate : Gate 2 := Gate.cnot

/-- Explicit matrix entries of the Hadamard gate `H = (1/√2) [[1, 1], [1, -1]]`
(`main.tex:316–319`, Equation (1)). -/
theorem hadamard_entries :
    Gate.hadamardMatrix false false = ((Real.sqrt 2)⁻¹ : ℝ) ∧
    Gate.hadamardMatrix false true = ((Real.sqrt 2)⁻¹ : ℝ) ∧
    Gate.hadamardMatrix true false = ((Real.sqrt 2)⁻¹ : ℝ) ∧
    Gate.hadamardMatrix true true = -((Real.sqrt 2)⁻¹ : ℝ) := by
  simp [Gate.hadamardMatrix]

/-- The Hadamard gate is unitary and involutive (`H² = I`). -/
theorem hadamard_unitary_and_involutive :
    Gate.hadamardMatrix ∈ unitaryGroup Bool ℂ ∧
    hadamardGate * hadamardGate = 1 :=
  ⟨Gate.hadamardMatrix_mem_unitaryGroup, Gate.hadamard_mul_self⟩

/-- Explicit matrix entries of the Controlled-NOT gate `CX` matching Equation (2)
(`main.tex:321–330`). -/
theorem cnot_entries :
    Gate.cnotMatrix (false, false) (false, false) = 1 ∧
    Gate.cnotMatrix (false, true) (false, true) = 1 ∧
    Gate.cnotMatrix (true, false) (true, true) = 1 ∧
    Gate.cnotMatrix (true, true) (true, false) = 1 ∧
    ∀ p q : Bool × Bool,
      ¬(p.1 = q.1 ∧ p.2 = (q.2 ^^ q.1)) → Gate.cnotMatrix p q = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Gate.cnotMatrix_apply]
  · simp [Gate.cnotMatrix_apply]
  · simp [Gate.cnotMatrix_apply]
  · simp [Gate.cnotMatrix_apply]
  · intro p q h
    simp [Gate.cnotMatrix_apply, h]

/-- The Controlled-NOT gate is unitary and involutive (`CX² = I`). -/
theorem cnot_unitary_and_involutive :
    Gate.cnotMatrix ∈ unitaryGroup (Bool × Bool) ℂ ∧
    Gate.cnotMatrix * Gate.cnotMatrix = 1 :=
  ⟨Gate.cnotMatrix_mem_unitaryGroup, Gate.cnotMatrix_mul_self⟩

/-! ### Wire Placements and Gate Action Lemmas -/

/-- Embedding a single target wire `i : Fin n` as `Fin 1 ↪ Fin n`. -/
def singleWire {n : ℕ} (i : Fin n) : Fin 1 ↪ Fin n where
  toFun _ := i
  inj' a b _ := Subsingleton.elim a b

@[simp] theorem singleWire_apply {n : ℕ} (i : Fin n) (k : Fin 1) :
    singleWire i k = i := by
  rfl

/-- Embedding an ordered distinct pair `(c, t)` of control and target wires as `Fin 2 ↪ Fin n`. -/
def pairWire {n : ℕ} (c t : Fin n) (h : c ≠ t) : Fin 2 ↪ Fin n where
  toFun k := if k = 0 then c else t
  inj' a b hab := by
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab h
    · exact absurd hab.symm h
    · rfl

@[simp] theorem pairWire_zero {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    pairWire c t h 0 = c := by
  rfl

@[simp] theorem pairWire_one {n : ℕ} (c t : Fin n) (h : c ≠ t) :
    pairWire c t h 1 = t := by
  rfl

/-- A Hadamard gate placed on qubit `i` of an `n`-qubit register. -/
noncomputable def placedHadamard {n : ℕ} (i : Fin n) : PlacedGate n :=
  ⟨1, Gate.hadamard, singleWire i⟩

/-- A CNOT gate placed with control qubit `c` and target qubit `t` (`c ≠ t`). -/
noncomputable def placedCnot {n : ℕ} (c t : Fin n) (h : c ≠ t) : PlacedGate n :=
  ⟨2, Gate.cnot, pairWire c t h⟩

/-- Action of a placed Hadamard gate on qubit `i` on an arbitrary `n`-qubit state `ψ`. -/
theorem placedHadamard_eval_apply {n : ℕ} (i : Fin n) (ψ : Qubits n) (y : Fin n → Bool) :
    ((placedHadamard i).eval ψ).ofLp y =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (ψ.ofLp (Function.update y i false) +
          (if y i then (-1 : ℂ) else 1) * ψ.ofLp (Function.update y i true)) := by
  classical
  rw [PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct]
  have hmat : ∀ x : Fin n → Bool,
      ((placedHadamard i).matrix : Matrix _ _ ℂ) y x =
        if x = Function.update y i false then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
        else if x = Function.update y i true then
          (if y i then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
        else 0 := by
    intro x
    rw [PlacedGate.matrix_apply]
    change (if ∀ j : Fin n, (¬∃ k : Fin 1, singleWire i k = j) → y j = x j then
      (Gate.hadamard : Matrix _ _ ℂ) (y ∘ singleWire i) (x ∘ singleWire i) else 0) = _
    simp only [singleWire_apply, Gate.hadamard_apply, Function.comp_apply]
    have hcond : (∀ j : Fin n, (¬∃ _ : Fin 1, i = j) → y j = x j) ↔
        ∀ j : Fin n, j ≠ i → x j = y j := by
      constructor
      · intro h j hj
        exact (h j (fun ⟨_, hij⟩ => hj hij.symm)).symm
      · intro h j hj
        exact (h j (fun hji => hj ⟨0, hji.symm⟩)).symm
    simp only [hcond]
    by_cases hall : ∀ j : Fin n, j ≠ i → x j = y j
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
      have hne : Function.update y i true ≠ Function.update y i false := by
        intro heq
        have := congrFun heq i
        simp at this
      cases hxi : x i
      · have hx : x = Function.update y i false := by
          funext j
          by_cases hji : j = i
          · subst hji; simp [hxi]
          · simp [Function.update, hji, hall j hji]
        simp [hx]
      · have hx : x = Function.update y i true := by
          funext j
          by_cases hji : j = i
          · subst hji; simp [hxi]
          · simp [Function.update, hji, hall j hji]
        simp [hx, hne]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hall)]
      have h1 : x ≠ Function.update y i false := fun hx => hall (fun j hj => by simp [hx, hj])
      have h2 : x ≠ Function.update y i true := fun hx => hall (fun j hj => by simp [hx, hj])
      simp [h1, h2]
  have hne : Function.update y i false ≠ Function.update y i true := by
    intro heq
    have := congrFun heq i
    simp at this
  have hsum :
      ∑ x : Fin n → Bool, ((placedHadamard i).matrix : Matrix _ _ ℂ) y x * ψ.ofLp x =
        ∑ x : Fin n → Bool,
          ((if x = Function.update y i false then
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ψ.ofLp x else 0) +
           (if x = Function.update y i true then
              (if y i then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * ψ.ofLp x
            else 0)) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hmat x]
    by_cases h1 : x = Function.update y i false
    · subst h1; simp [hne]
    · by_cases h2 : x = Function.update y i true
      · subst h2; simp [h1]
      · simp [h1, h2]
  rw [hsum, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Action of a placed Hadamard gate on qubit `i` on a computational basis state `|x⟩`. -/
theorem placedHadamard_eval_ket {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    (placedHadamard i).eval (ket x) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket (Function.update x i false) +
          (if x i then (-1 : ℂ) else 1) • ket (Function.update x i true)) := by
  ext y
  rw [placedHadamard_eval_apply]
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, ket_apply]
  by_cases h : ∀ j, j ≠ i → y j = x j
  · have hup0 : Function.update y i false = x ↔ x i = false := by
      constructor
      · intro heq; simpa [Function.update_self] using (congrFun heq i).symm
      · intro hxi; funext j; by_cases hj : j = i
        · subst hj; simp [hxi]
        · simp [Function.update, hj, h j hj]
    have hup1 : Function.update y i true = x ↔ x i = true := by
      constructor
      · intro heq; simpa [Function.update_self] using (congrFun heq i).symm
      · intro hxi; funext j; by_cases hj : j = i
        · subst hj; simp [hxi]
        · simp [Function.update, hj, h j hj]
    have hy0 : y = Function.update x i false ↔ y i = false := by
      constructor
      · intro heq; simpa [Function.update_self] using congrFun heq i
      · intro hyi; funext j; by_cases hj : j = i
        · subst hj; simp [hyi]
        · simp [Function.update, hj, h j hj]
    have hy1 : y = Function.update x i true ↔ y i = true := by
      constructor
      · intro heq; simpa [Function.update_self] using congrFun heq i
      · intro hyi; funext j; by_cases hj : j = i
        · subst hj; simp [hyi]
        · simp [Function.update, hj, h j hj]
    rw [if_congr hup0 rfl rfl, if_congr hup1 rfl rfl, if_congr hy0 rfl rfl, if_congr hy1 rfl rfl]
    cases hxi : x i <;> cases hyi : y i <;> simp
  · push Not at h
    rcases h with ⟨j, hji, hyxj⟩
    have h1 : Function.update y i false ≠ x := fun heq =>
      hyxj (by simpa [Function.update_of_ne hji] using congrFun heq j)
    have h2 : Function.update y i true ≠ x := fun heq =>
      hyxj (by simpa [Function.update_of_ne hji] using congrFun heq j)
    have h3 : y ≠ Function.update x i false := fun heq =>
      hyxj (by simpa [Function.update_of_ne hji] using congrFun heq j)
    have h4 : y ≠ Function.update x i true := fun heq =>
      hyxj (by simpa [Function.update_of_ne hji] using congrFun heq j)
    simp [h1, h2, h3, h4]

/-- Action of a placed CNOT gate on a computational basis state `|x⟩`:
flips target bit `t` iff control bit `c` is `true`. -/
theorem placedCnot_eval_ket {n : ℕ} (c t : Fin n) (h : c ≠ t) (x : Fin n → Bool) :
    (placedCnot c t h).eval (ket x) = ket (Function.update x t (x t ^^ x c)) := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, ket_apply]
  change (if ∀ j, (¬∃ i : Fin 2, pairWire c t h i = j) → y j = x j then
      (Gate.cnot : Matrix _ _ ℂ) (y ∘ pairWire c t h) (x ∘ pairWire c t h) else 0) = _
  rw [Gate.cnot_apply]
  have heq : y = Function.update x t (x t ^^ x c) ↔
      (∀ j, (¬∃ i : Fin 2, pairWire c t h i = j) → y j = x j) ∧
      y ∘ pairWire c t h =
        Function.update (x ∘ pairWire c t h) 1
          ((x ∘ pairWire c t h) 1 ^^ (x ∘ pairWire c t h) 0) := by
    constructor
    · rintro rfl
      refine ⟨fun j hj => ?_, ?_⟩
      · have hjt : j ≠ t := fun hjt => hj ⟨1, hjt.symm⟩
        simp [Function.update, hjt]
      · funext k
        fin_cases k
        · simp [Function.update, h]
        · simp [Function.update]
    · rintro ⟨hoff, hon⟩
      funext j
      by_cases hjc : j = c
      · subst hjc
        simpa [Function.update_of_ne h] using congrFun hon 0
      · by_cases hjt : j = t
        · subst hjt
          simpa [Function.update_self] using congrFun hon 1
        · have hnot : ¬∃ i : Fin 2, pairWire c t h i = j := by
            rintro ⟨i, hi⟩
            fin_cases i
            · exact hjc hi.symm
            · exact hjt hi.symm
          simp [Function.update, hjt, hoff j hnot]
  simp only [heq, ite_and]

/-- Action of a placed CNOT gate on an arbitrary `n`-qubit state `ψ`. -/
theorem placedCnot_eval_apply {n : ℕ} (c t : Fin n) (h : c ≠ t) (ψ : Qubits n)
    (y : Fin n → Bool) :
    ((placedCnot c t h).eval ψ).ofLp y = ψ.ofLp (Function.update y t (y t ^^ y c)) := by
  refine PlacedGate.eval_apply_of_involutive (placedCnot c t h) ?_ (placedCnot_eval_ket c t h) ψ y
  intro x
  funext j
  by_cases hjt : j = t
  · subst hjt
    simp [Function.update, h]
  · simp [Function.update, hjt]

/-! ### The `n`-Qubit GHZ State and Circuit (Equation (3), `main.tex:332–338`) -/

/-- The `n`-qubit GHZ state `(|0^n⟩ + |1^n⟩) / √2` (`main.tex:334–337`, Equation (3) at `n = 3`). -/
noncomputable def ghzState (n : ℕ) : Qubits n :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (fun _ : Fin n => false) + ket (fun _ : Fin n => true))

/-- Component-wise amplitudes of `ghzState n` for `n ≥ 1`. -/
theorem ghzState_apply {n : ℕ} (hn : 1 ≤ n) (y : Fin n → Bool) :
    (ghzState n).ofLp y =
      if y = (fun _ => false) ∨ y = (fun _ => true) then
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      else 0 := by
  have hne : (fun _ : Fin n => false) ≠ (fun _ : Fin n => true) := by
    intro h
    have := congrFun h ⟨0, hn⟩
    simp at this
  simp only [ghzState, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, ket_apply]
  by_cases h0 : y = (fun _ => false)
  · subst h0; simp [hne]
  · by_cases h1 : y = (fun _ => true)
    · subst h1; simp [hne.symm]
    · simp [h0, h1]

/-- For `n ≥ 1`, `ghzState n` is a unit vector. -/
theorem norm_ghzState {n : ℕ} (hn : 1 ≤ n) : ‖ghzState n‖ = 1 := by
  have hne : (fun _ : Fin n => false) ≠ (fun _ : Fin n => true) := by
    intro h
    have := congrFun h ⟨0, hn⟩
    simp at this
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.norm_sq_eq]
  have hterm : ∀ y : Fin n → Bool,
      ‖(ghzState n).ofLp y‖ ^ 2 =
        (if y = (fun _ => false) then (2⁻¹ : ℝ) else 0) +
        (if y = (fun _ => true) then (2⁻¹ : ℝ) else 0) := by
    intro y
    rw [ghzState_apply hn]
    have hsq : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 = (2⁻¹ : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by norm_num)]
    by_cases h0 : y = (fun _ => false)
    · subst h0; simp only [true_or, ↓reduceIte, hne, add_zero, hsq]
    · by_cases h1 : y = (fun _ => true)
      · subst h1; simp only [or_true, ↓reduceIte, h0, zero_add, hsq]
      · simp [h0, h1]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  norm_num

/-- Prefix of the CNOT entangling cascade applying `CNOT(0, j)` for `1 ≤ j < k`. -/
noncomputable def ghzCnotPrefix (n : ℕ) (hn : 1 ≤ n) : (k : ℕ) → k ≤ n → Circuit n
  | 0, _ => []
  | 1, _ => []
  | k + 2, hk =>
      ghzCnotPrefix n hn (k + 1) (Nat.le_of_succ_le hk) ++
        [placedCnot ⟨0, hn⟩ ⟨k + 1, hk⟩ (by
          intro heq
          have hval : (0 : ℕ) = k + 1 := congrArg Fin.val heq
          omega)]

/-- The standard `n`-qubit GHZ circuit (`n ≥ 1`): Hadamard on qubit `0`, followed by `CNOT(0, j)`
for `j = 1, ..., n - 1`. -/
noncomputable def ghzCircuit (n : ℕ) (hn : 1 ≤ n) : Circuit n :=
  placedHadamard ⟨0, hn⟩ :: ghzCnotPrefix n hn n (le_refl n)

/-- The 3-qubit GHZ circuit (`main.tex:302–338`, Figure 3). -/
noncomputable def ghzCircuit3 : Circuit 3 :=
  ghzCircuit 3 (by decide)

private theorem ghzCnotPrefix_eval_allFalse {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (hk : k ≤ n) :
    (ghzCnotPrefix n hn k hk).eval (ket (fun _ : Fin n => false)) =
      ket (fun _ : Fin n => false) := by
  induction k with
  | zero => simp [ghzCnotPrefix]
  | succ m ih =>
    cases m with
    | zero => simp [ghzCnotPrefix]
    | succ r =>
      rw [ghzCnotPrefix, Circuit.eval_append, ih (Nat.le_of_succ_le hk)]
      simp only [Circuit.eval_cons, Circuit.eval_nil]
      rw [placedCnot_eval_ket]
      congr 1
      funext j
      by_cases hj : j = ⟨r + 1, hk⟩ <;> simp [Function.update, hj]

private theorem ghzCnotPrefix_eval_prefix {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (hk1 : 1 ≤ k)
    (hk : k ≤ n) :
    (ghzCnotPrefix n hn k hk).eval (ket (fun i : Fin n => decide (i.val = 0))) =
      ket (fun i : Fin n => decide (i.val < k)) := by
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [ghzCnotPrefix, Circuit.eval_nil]
      congr 1
      funext i
      simp only [zero_add, Nat.lt_one_iff]
    | succ r =>
      rw [ghzCnotPrefix, Circuit.eval_append, ih (by omega) (Nat.le_of_succ_le hk)]
      simp only [Circuit.eval_cons, Circuit.eval_nil]
      rw [placedCnot_eval_ket]
      congr 1
      funext i
      by_cases hi : i = ⟨r + 1, hk⟩
      · subst hi
        simp [Function.update]
      · have hval : i.val ≠ r + 1 := fun hv => hi (Fin.ext hv)
        simp only [Function.update_of_ne hi, decide_eq_decide]
        omega

/-- Executing the `n`-qubit GHZ circuit on `|0^n⟩` produces `ghzState n`
(`main.tex:332–337`). -/
theorem run_ghzCircuit {n : ℕ} (hn : 1 ≤ n) :
    (ghzCircuit n hn).run (fun _ => false) = ghzState n := by
  rw [Circuit.run, ghzCircuit, Circuit.eval_cons, placedHadamard_eval_ket]
  have hup0 : Function.update (fun _ : Fin n => false) ⟨0, hn⟩ false = fun _ => false := by
    funext i; by_cases hi : i = ⟨0, hn⟩ <;> simp [Function.update, hi]
  have hup1 : Function.update (fun _ : Fin n => false) ⟨0, hn⟩ true =
      fun i : Fin n => decide (i.val = 0) := by
    funext i
    by_cases hi : i = ⟨0, hn⟩
    · subst hi; simp [Function.update]
    · have hval : i.val ≠ 0 := fun hv => hi (Fin.ext hv)
      simp [Function.update, hi, hval]
  simp only [Bool.false_eq_true, ↓reduceIte, one_smul, hup0, hup1,
    LinearIsometryEquiv.map_smul, LinearIsometryEquiv.map_add]
  rw [ghzCnotPrefix_eval_allFalse hn n (le_refl n),
    ghzCnotPrefix_eval_prefix hn n hn (le_refl n)]
  have hall : (fun i : Fin n => decide (i.val < n)) = fun _ : Fin n => true := by
    funext i; simp [i.isLt]
  rw [hall, ghzState]

/-- Executing the 3-qubit GHZ circuit on `|000⟩` produces `(|000⟩ + |111⟩) / √2`
(`main.tex:334–337`, Equation (3)). -/
theorem run_ghzCircuit3 :
    ghzCircuit3.run (fun _ => false) = ghzState 3 :=
  run_ghzCircuit (by decide)

/-! ### Measurement Distribution of the GHZ Circuit (`main.tex:338`) -/

/-- Measuring the `n`-qubit GHZ circuit (`n ≥ 1`) yields `|0^n⟩` with probability `1/2`
(`main.tex:338`). -/
theorem measure_ghzCircuit_allFalse {n : ℕ} (hn : 1 ≤ n) :
    (ghzCircuit n hn).measure (fun _ => false) (fun _ => false) = 2⁻¹ := by
  rw [Circuit.measure_apply, run_ghzCircuit hn, ghzState_apply hn]
  simp only [true_or, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

/-- Measuring the `n`-qubit GHZ circuit (`n ≥ 1`) yields `|1^n⟩` with probability `1/2`
(`main.tex:338`). -/
theorem measure_ghzCircuit_allTrue {n : ℕ} (hn : 1 ≤ n) :
    (ghzCircuit n hn).measure (fun _ => false) (fun _ => true) = 2⁻¹ := by
  rw [Circuit.measure_apply, run_ghzCircuit hn, ghzState_apply hn]
  simp only [or_true, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

/-- Every bit string other than `0^n` and `1^n` has measurement probability `0`
(`main.tex:338`). -/
theorem measure_ghzCircuit_other {n : ℕ} (hn : 1 ≤ n) {y : Fin n → Bool}
    (h0 : y ≠ fun _ => false) (h1 : y ≠ fun _ => true) :
    (ghzCircuit n hn).measure (fun _ => false) y = 0 := by
  rw [Circuit.measure_apply, run_ghzCircuit hn, ghzState_apply hn]
  simp [h0, h1]

/-! ### Genuine Entanglement of the GHZ State (`main.tex:332, 338`) -/

/-- Reindexing the `(m + 1)`-qubit GHZ state across the bipartition `(qubit 0, remaining m qubits)`.
-/
noncomputable def ghzSplit (m : ℕ) : EuclideanSpace ℂ (Bool × (Fin m → Bool)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Fin.consEquiv (fun _ : Fin (m + 1) => Bool)).symm
    (ghzState (m + 1))

/-- Component-wise formula for the bipartitioned GHZ state `ghzSplit m`. -/
theorem ghzSplit_apply (m : ℕ) (b : Bool) (r : Fin m → Bool) :
    (ghzSplit m).ofLp (b, r) =
      if (b = false ∧ r = fun _ => false) ∨ (b = true ∧ r = fun _ => true) then
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
      else 0 := by
  change (ghzState (m + 1)).ofLp (Fin.cons b r) = _
  rw [ghzState_apply (Nat.succ_pos m)]
  have h0 : Fin.cons b r = (fun _ : Fin (m + 1) => false) ↔ b = false ∧ r = fun _ => false := by
    constructor
    · intro h
      refine ⟨by simpa using congrFun h 0, funext fun i => by simpa using congrFun h i.succ⟩
    · rintro ⟨rfl, rfl⟩
      funext i; refine Fin.cases ?_ ?_ i <;> simp
  have h1 : Fin.cons b r = (fun _ : Fin (m + 1) => true) ↔ b = true ∧ r = fun _ => true := by
    constructor
    · intro h
      refine ⟨by simpa using congrFun h 0, funext fun i => by simpa using congrFun h i.succ⟩
    · rintro ⟨rfl, rfl⟩
      funext i; refine Fin.cases ?_ ?_ i <;> simp
  simp only [h0, h1]

/-- For `m ≥ 1` (i.e., `n = m + 1 ≥ 2` qubits), tracing out the remaining `m` qubits of the GHZ
state yields the maximally mixed single-qubit state `(1/2) I₂`, proving maximal single-qubit
entanglement (`main.tex:332`). -/
theorem partialTraceRight_pureState_ghzSplit {m : ℕ} (hm : 1 ≤ m) :
    partialTraceRight (pureState (ghzSplit m)) = (2⁻¹ : ℂ) • (1 : Matrix Bool Bool ℂ) := by
  have hne : (fun _ : Fin m => false) ≠ (fun _ : Fin m => true) := by
    intro h
    have := congrFun h ⟨0, hm⟩
    simp at this
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (2⁻¹ : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by norm_num)]
    norm_num
  ext a b
  rw [partialTraceRight_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  cases a <;> cases b
  · simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (fun _ : Fin m => false)]
    · rw [pureState_apply, ghzSplit_apply]
      simpa using hsq
    · intro r _ hr
      rw [pureState_apply, ghzSplit_apply]
      simp [hr]
    · simp
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [pureState_apply, ghzSplit_apply, ghzSplit_apply]
    by_cases hr : r = fun _ => false
    · subst hr; simp [hne]
    · simp [hr]
  · simp only [Bool.true_eq_false, ↓reduceIte, mul_zero]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [pureState_apply, ghzSplit_apply, ghzSplit_apply]
    by_cases hr : r = fun _ => true
    · subst hr; simp [hne.symm]
    · simp [hr]
  · simp only [↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (fun _ : Fin m => true)]
    · rw [pureState_apply, ghzSplit_apply]
      simpa using hsq
    · intro r _ hr
      rw [pureState_apply, ghzSplit_apply]
      simp [hr]
    · simp

/-- For `m ≥ 1` (`n = m + 1 ≥ 2`), the GHZ state is genuinely entangled: it cannot be written as a
product state `φ ⊗ χ` across the `(qubit 0, remaining m qubits)` bipartition (`main.tex:332`). -/
theorem ghzSplit_not_prodState {m : ℕ} (hm : 1 ≤ m)
    (φ : EuclideanSpace ℂ Bool) (χ : EuclideanSpace ℂ (Fin m → Bool)) :
    ghzSplit m ≠ prodState φ χ := by
  intro heq
  have hne : (fun _ : Fin m => false) ≠ (fun _ : Fin m => true) := by
    intro h
    have := congrFun h ⟨0, hm⟩
    simp at this
  have h00 : φ.ofLp false * χ.ofLp (fun _ => false) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    have := congrArg (fun v : EuclideanSpace ℂ (Bool × (Fin m → Bool)) =>
      v.ofLp (false, fun _ => false)) heq
    rw [ghzSplit_apply, prodState_apply] at this
    simpa using this.symm
  have h11 : φ.ofLp true * χ.ofLp (fun _ => true) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    have := congrArg (fun v : EuclideanSpace ℂ (Bool × (Fin m → Bool)) =>
      v.ofLp (true, fun _ => true)) heq
    rw [ghzSplit_apply, prodState_apply] at this
    simpa using this.symm
  have h01 : φ.ofLp false * χ.ofLp (fun _ => true) = 0 := by
    have := congrArg (fun v : EuclideanSpace ℂ (Bool × (Fin m → Bool)) =>
      v.ofLp (false, fun _ => true)) heq
    rw [ghzSplit_apply, prodState_apply] at this
    simpa [hne.symm] using this.symm
  have hsqrt_ne : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ≠ 0 := by
    norm_num [Real.sqrt_eq_zero']
  have hprod :
      (φ.ofLp false * χ.ofLp (fun _ => false)) * (φ.ofLp true * χ.ofLp (fun _ => true)) =
        (φ.ofLp false * χ.ofLp (fun _ => true)) * (φ.ofLp true * χ.ofLp (fun _ => false)) := by
    ring
  rw [h00, h11, h01, zero_mul] at hprod
  exact mul_ne_zero hsqrt_ne hsqrt_ne hprod

/-! ### Formalization Note Witness (`main.tex:332`) -/

/-- Literal 3-qubit circuit applying Hadamard to every qubit before `CNOT(0, 1)` and `CNOT(1, 2)`,
witnessing the informal prose phrasing at `main.tex:332`. -/
noncomputable def hadamardAllThenCnot3 : Circuit 3 :=
  [placedHadamard 0, placedHadamard 1, placedHadamard 2,
    placedCnot 0 1 (by decide), placedCnot 1 2 (by decide)]

/-- Applying Hadamard to all 3 qubits followed by `CNOT(0, 1)` and `CNOT(1, 2)` leaves the uniform
superposition `|+⟩^{⊗ 3}` invariant with amplitude `(√2)⁻¹ ^ 3` on every basis state. -/
theorem hadamardAllThenCnot3_run_apply (y : Fin 3 → Bool) :
    (hadamardAllThenCnot3.run (fun _ => false)).ofLp y =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 3 := by
  rw [Circuit.run, hadamardAllThenCnot3]
  simp only [Circuit.eval_cons, Circuit.eval_nil, placedCnot_eval_apply]
  generalize Function.update (Function.update y 2 (y 2 ^^ y 1)) 1
    (Function.update y 2 (y 2 ^^ y 1) 1 ^^ Function.update y 2 (y 2 ^^ y 1) 0) = z
  rw [placedHadamard_eval_apply, placedHadamard_eval_apply, placedHadamard_eval_apply,
    placedHadamard_eval_apply, placedHadamard_eval_apply, placedHadamard_eval_apply,
    placedHadamard_eval_apply]
  have hket : ∀ (b0 b1 b2 : Bool),
      (ket (fun _ : Fin 3 => false)).ofLp
        (Function.update (Function.update (Function.update z 2 b2) 1 b1) 0 b0) =
        if b0 = false ∧ b1 = false ∧ b2 = false then 1 else 0 := by
    intro b0 b1 b2
    rw [ket_apply]
    have hiff : Function.update (Function.update (Function.update z 2 b2) 1 b1) 0 b0 =
        (fun _ : Fin 3 => false) ↔ b0 = false ∧ b1 = false ∧ b2 = false := by
      constructor
      · intro h
        exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1,
          by simpa using congrFun h 2⟩
      · rintro ⟨rfl, rfl, rfl⟩
        funext i; fin_cases i <;> simp
    simp only [hiff]
  simp only [hket, Bool.true_eq_false, and_false, and_true, ↓reduceIte,
    mul_zero, add_zero, mul_one]
  ring

/-- Applying Hadamard to every qubit before the CNOTs does not prepare `ghzState 3`
(`main.tex:332`). -/
theorem hadamardAllThenCnot3_ne_ghzState3 :
    hadamardAllThenCnot3.run (fun _ => false) ≠ ghzState 3 := by
  intro heq
  let y : Fin 3 → Bool := ![true, false, false]
  have hy := congrArg (fun v : Qubits 3 => v.ofLp y) heq
  rw [hadamardAllThenCnot3_run_apply, ghzState_apply (by decide)] at hy
  have h0 : y ≠ fun _ => false := fun h => by
    have := congrFun h 0; simp [y] at this
  have h1 : y ≠ fun _ => true := fun h => by
    have := congrFun h 1; simp [y] at this
  simp only [h0, h1, or_self, ↓reduceIte] at hy
  have hne : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ≠ 0 := by norm_num [Real.sqrt_eq_zero']
  exact pow_ne_zero 3 hne hy

end Papers.arxiv_2306_02111

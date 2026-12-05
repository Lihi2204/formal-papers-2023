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

public import Papers.arxiv_2304_03050.LayeredCircuits
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases

/-!
# Intermediate-Qudit Toffoli, Fredkin, and Multi-Controlled Toffoli Decompositions

Formalizes Sections 2.2, 2.3, and 3.1 of Amit Saha and Om Khanna, *Intermediate-qudit assisted
Improved quantum algorithm for string matching with an Advanced Decomposition of Fredkin gate*
(`arXiv:2304.03050`):

## Main definitions

* `qutritToffoliCircuit`: 3-ternary-CNOT intermediate-qutrit Toffoli circuit (§2.2, Fig. 3).
* `fredkinGate`, `qutritFredkinCircuit`: proposed intermediate-qutrit Fredkin gate decomposition
  with 2 binary CNOTs and 3 ternary CNOTs (§3.1, Fig. 5).
* `mctGate`, `ququartMCTCircuit`: zero-ancilla logarithmic-depth binary-tree intermediate-ququart
  decomposition of the `(c + 1)`-qubit multi-controlled Toffoli gate (§2.3, Fig. 4).

## Main results

* `qutritToffoli_realizes_toffoli`, `qutritToffoli_intermediate_qutrit_iff`: correctness and
  intermediate `|2⟩` characterization of the 3-gate intermediate-qutrit Toffoli gate.
* `fredkin_eq_cnot_toffoli_cnot`, `qutritFredkin_realizes_fredkin`: correctness of the proposed
  intermediate-qutrit Fredkin gate (`depth = 5`, `cnotCount = 2`, `ternaryCNOTCount = 3`,
  `tGateCount = 0`).
* `ququartMCT_realizes_mct`, `ququartMCT_gateCount`, `ququartMCT_depth_le`,
  `ququartMCT_tGateCount`: for all `c ≥ 1` (`n = c + 1` qubits), `ququartMCTCircuit c hc` realizes
  `mctGate c` with `0` ancillae, `0` T gates, exactly `2 * c - 1 = 2 * n - 3` generalized CNOT
  gates, and depth `≤ 4 * Nat.log 2 c + 1`.
* `quaternaryCNOTCount_ge_two_of_visits_level_three`: lower bound on quaternary gate count for
  circuits visiting level `|3⟩` and returning to `{0, 1, 2}^n`.
-/

public section

namespace Papers.arxiv_2304_03050

open Matrix Finset Cslib.Quantum

/-- Intermediate-qutrit Toffoli circuit on `d`-level qudits (`3 ≤ d`, 3 generalized ternary CNOT
gates, depth 3, 0 ancillae, 0 T gates; §2.2, Fig. 3 of `arXiv:2304.03050`, citing Gokhale et al.
2019). -/
def qutritToffoliCircuit {d : ℕ} (hd : 3 ≤ d) : LayeredCircuit d 3 :=
  [ layer2 (.ternaryCNOT hd ⟨1, by omega⟩ .addOne) (ElemGate.arity_ternaryCNOT _ _ _)
      0 1 (by decide),
    layer2 (.ternaryCNOT hd ⟨2, by omega⟩ .flip01) (ElemGate.arity_ternaryCNOT _ _ _)
      1 2 (by decide),
    layer2 (.ternaryCNOT hd ⟨1, by omega⟩ .subOne) (ElemGate.arity_ternaryCNOT _ _ _)
      0 1 (by decide) ]

/-- First layer of the intermediate-qutrit Toffoli raises wire `1` to `|2⟩` iff both control qubits
`x 0` and `x 1` are `true` (§2.2, line 266). -/
theorem qutritToffoli_intermediate_qutrit_iff {d : ℕ} (hd : 3 ≤ d) (x : Fin 3 → Bool) :
    let step1 := (layer2 (.ternaryCNOT hd ⟨1, by omega⟩ .addOne)
      (ElemGate.arity_ternaryCNOT _ _ _) 0 1 (by decide)).eval
      (ket (embedBits (by omega : 2 ≤ d) x))
    ∃ y : Fin 3 → Fin d, step1 = ket y ∧ ((y 1).val = 2 ↔ x 0 = true ∧ x 1 = true) := by
  refine ⟨Function.update (embedBits (by omega : 2 ≤ d) x) 1
    (if (embedBits (by omega : 2 ≤ d) x 0).val = 1 then
      TernaryOp.addOne.apply hd (embedBits (by omega : 2 ≤ d) x 1)
    else embedBits (by omega : 2 ≤ d) x 1), ?_, ?_⟩
  · exact eval_layer2_ternaryCNOT_ket hd ⟨1, by omega⟩ .addOne 0 1 (by decide)
      (embedBits (by omega : 2 ≤ d) x)
  · simp only [Function.update_self, embedBits_coord, embedBit_val]
    cases hx0 : x 0 <;> cases hx1 : x 1 <;>
      simp [TernaryOp.apply_addOne_of_lt]

private theorem eval_toffoli_ket (x : Fin 3 → Bool) :
    unitaryEquiv Gate.toffoli (ket x) = ket (Function.update x 2 (x 2 ^^ (x 0 && x 1))) := by
  ext y
  rw [unitaryEquiv_apply, mulVec, dotProduct, ket_apply]
  trans ∑ z : Fin 3 → Bool,
      (if y = Function.update z 2 (z 2 ^^ (z 0 && z 1)) then (1 : ℂ) else 0) *
        (if z = x then 1 else 0)
  · refine Finset.sum_congr rfl fun z _ ↦ ?_
    dsimp only [Gate.toffoli, Gate.ofInvolutive]
    rw [Gate.ofPerm_apply, ket_apply]; rfl
  · rw [Finset.sum_eq_single x]
    · simp
    · intro z _ hz; simp [hz]
    · intro hm; exact absurd (Finset.mem_univ _) hm

/-- **Intermediate-qutrit Toffoli correctness (§2.2, Fig. 3)**: `qutritToffoliCircuit hd` realizes
`Cslib.Quantum.Gate.toffoli` on all binary superpositions in `Cslib.Quantum.Qubits 3`. -/
theorem qutritToffoli_realizes_toffoli {d : ℕ} (hd : 3 ≤ d) :
    RealizesQubitUnitary (by omega : 2 ≤ d)
      (LayeredCircuit.matrix (qutritToffoliCircuit hd)) Gate.toffoli := by
  rw [realizesQubitUnitary_iff_ket]
  intro x
  rw [eval_toffoli_ket, bitToQuditIsometry_ket, ← LayeredCircuit.eval_eq_unitaryEquiv]
  simp only [qutritToffoliCircuit, LayeredCircuit.eval_cons, LayeredCircuit.eval_nil]
  rw [eval_layer2_ternaryCNOT_ket hd ⟨1, by omega⟩ .addOne 0 1 (by decide),
    eval_layer2_ternaryCNOT_ket hd ⟨2, by omega⟩ .flip01 1 2 (by decide),
    eval_layer2_ternaryCNOT_ket hd ⟨1, by omega⟩ .subOne 0 1 (by decide)]
  congr 1
  funext i
  fin_cases i <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
    exact Fin.ext (by
      simp [Function.update, embedBits_coord, TernaryOp.apply_addOne_of_lt,
        TernaryOp.apply_subOne_of_lt, TernaryOp.apply_flip01_of_lt, hx0, hx1, hx2])

@[simp] theorem qutritToffoli_depth {d : ℕ} (hd : 3 ≤ d) :
    (qutritToffoliCircuit hd).depth = 3 := by simp [qutritToffoliCircuit]
@[simp] theorem qutritToffoli_gateCount {d : ℕ} (hd : 3 ≤ d) :
    (qutritToffoliCircuit hd).gateCount = 3 := by simp [qutritToffoliCircuit]
@[simp] theorem qutritToffoli_cnotCount {d : ℕ} (hd : 3 ≤ d) :
    (qutritToffoliCircuit hd).cnotCount = 0 := by simp [qutritToffoliCircuit]
@[simp] theorem qutritToffoli_ternaryCNOTCount {d : ℕ} (hd : 3 ≤ d) :
    (qutritToffoliCircuit hd).ternaryCNOTCount = 3 := by simp [qutritToffoliCircuit]
@[simp] theorem qutritToffoli_quaternaryCNOTCount {d : ℕ} (hd : 3 ≤ d) :
    (qutritToffoliCircuit hd).quaternaryCNOTCount = 0 := by simp [qutritToffoliCircuit]
@[simp] theorem qutritToffoli_tGateCount {d : ℕ} (hd : 3 ≤ d) :
    (qutritToffoliCircuit hd).tGateCount = 0 := by simp [qutritToffoliCircuit]

/-! ### 5. Section 3.1: Proposed Advanced Fredkin Gate Decomposition with Intermediate Qutrits -/

/-- Classical controlled-SWAP permutation on 3 bits: swaps wires `1` and `2` iff control `0` is
`true`. -/
def fredkinFun (x : Fin 3 → Bool) : Fin 3 → Bool :=
  fun i ↦
    if x 0 then
      if i = 1 then x 2 else if i = 2 then x 1 else x 0
    else x i

theorem fredkinFun_involutive : Function.Involutive fredkinFun := by
  intro x; funext i; fin_cases i <;> cases hx0 : x 0 <;> simp [fredkinFun, hx0]

@[simp]
theorem fredkinFun_zero (x : Fin 3 → Bool) : fredkinFun x 0 = x 0 := by
  cases hx0 : x 0 <;> simp [fredkinFun, hx0]

@[simp]
theorem fredkinFun_one (x : Fin 3 → Bool) : fredkinFun x 1 = if x 0 then x 2 else x 1 := by
  cases hx0 : x 0 <;> simp [fredkinFun, hx0]

@[simp]
theorem fredkinFun_two (x : Fin 3 → Bool) : fredkinFun x 2 = if x 0 then x 1 else x 2 := by
  cases hx0 : x 0 <;> simp [fredkinFun, hx0]

/-- The canonical 3-qubit **Fredkin (controlled-SWAP) gate** in `Cslib.Quantum.Gate 3`. -/
noncomputable def fredkinGate : Gate 3 :=
  Gate.ofInvolutive fredkinFun fredkinFun_involutive

/-- Standard 3-gate qubit identity `Fredkin(0, 1, 2) = CNOT(2, 1) ; Toffoli(0, 1, 2) ; CNOT(2, 1)`
used at the start of Section 3.1 (`main.tex:302-306`). -/
theorem fredkin_eq_cnot_toffoli_cnot :
    let w21 : Fin 2 ↪ Fin 3 :=
      ⟨fun i ↦ if i.val = 0 then 2 else 1, by
        intro a b hab; fin_cases a <;> fin_cases b <;> simp_all⟩
    let cnot21 : PlacedGate 3 := ⟨2, Gate.cnot, w21⟩
    let tof012 : PlacedGate 3 := ⟨3, Gate.toffoli, Function.Embedding.refl (Fin 3)⟩
    Circuit.matrix [cnot21, tof012, cnot21] = fredkinGate := by
  intro w21 cnot21 tof012
  have hket : ∀ x : Fin 3 → Bool,
      Circuit.eval [cnot21, tof012, cnot21] (ket x) = unitaryEquiv fredkinGate (ket x) := by
    intro x
    have hcnot : ∀ z : Fin 3 → Bool,
        cnot21.eval (ket z) = ket (Function.update z 1 (z 1 ^^ z 2)) := by
      intro z
      ext y
      rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply, ket_apply]
      have hgate : (Gate.cnot : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) (y ∘ w21) (z ∘ w21) =
          if y ∘ w21 = Function.update (z ∘ w21) 1 (z 1 ^^ z 2) then 1 else 0 := by
        dsimp only [Gate.cnot, Gate.ofInvolutive]
        rw [Gate.ofPerm_apply]
        rfl
      change (if ∀ j, (¬∃ i, w21 i = j) → y j = z j then
          (Gate.cnot : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) (y ∘ w21) (z ∘ w21) else 0) = _
      rw [hgate]
      have key : y = Function.update z 1 (z 1 ^^ z 2) ↔
          (∀ j, (¬∃ i, w21 i = j) → y j = z j) ∧
            y ∘ w21 = Function.update (z ∘ w21) 1 (z 1 ^^ z 2) := by
        constructor
        · rintro rfl
          refine ⟨fun j hj ↦ ?_, funext fun i ↦ ?_⟩
          · fin_cases j
            · simp [Function.update]
            · exfalso; exact hj ⟨1, rfl⟩
            · exfalso; exact hj ⟨0, rfl⟩
          · fin_cases i <;> simp [w21, Function.update]
        · rintro ⟨hoff, hon⟩
          funext j; fin_cases j
          · have h0 : ¬∃ i, w21 i = 0 := by rintro ⟨i, hi⟩; fin_cases i <;> simp [w21] at hi
            simpa [Function.update] using hoff 0 h0
          · simpa [w21, Function.update] using congrFun hon 1
          · simpa [w21, Function.update] using congrFun hon 0
      by_cases h1 : ∀ j, (¬∃ i, w21 i = j) → y j = z j
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
        by_cases h2 : y ∘ w21 = Function.update (z ∘ w21) 1 (z 1 ^^ z 2)
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
            ite_eq_left_iff.mpr fun h ↦ absurd (key.mpr ⟨h1, h2⟩) h]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2,
            ite_eq_right_iff.mpr fun h ↦ absurd (key.mp h).2 h2]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
          ite_eq_right_iff.mpr fun h ↦ absurd (key.mp h).1 h1]
    have htof : ∀ z : Fin 3 → Bool,
        tof012.eval (ket z) = ket (Function.update z 2 (z 2 ^^ (z 0 && z 1))) := by
      intro z
      dsimp only [tof012, Gate.toffoli, Gate.ofInvolutive]
      rw [PlacedGate.eval_ofPerm_ket]
      congr 1
      funext i
      have hri : (Function.Embedding.refl (Fin 3)) i = i := rfl
      rw [← hri, splitEquiv_symm_apply_wire]
      rfl
    have hfred : unitaryEquiv fredkinGate (ket x) = ket (fredkinFun x) := by
      ext y
      rw [unitaryEquiv_apply, mulVec, dotProduct, ket_apply]
      trans ∑ z : Fin 3 → Bool, (if y = fredkinFun z then (1 : ℂ) else 0) * (if z = x then 1 else 0)
      · refine Finset.sum_congr rfl fun z _ ↦ ?_
        dsimp only [fredkinGate, Gate.ofInvolutive]
        rw [Gate.ofPerm_apply, ket_apply]; rfl
      · rw [Finset.sum_eq_single x]
        · simp
        · intro z _ hz; simp [hz]
        · intro hm; exact absurd (Finset.mem_univ _) hm
    simp only [Circuit.eval_cons, Circuit.eval_nil, hcnot, htof, hfred]
    congr 1
    funext i
    fin_cases i <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
      simp [Function.update, fredkinFun, hx0, hx1, hx2]
  apply Subtype.ext
  ext y x
  have hx := congrArg (fun v : Qubits 3 ↦ v.ofLp y) (hket x)
  simpa [Circuit.eval, unitaryEquiv_apply, mulVec, dotProduct, ket_apply] using hx

/-- **Proposed Advanced Fredkin Gate Decomposition with Intermediate Qutrits** (§3.1, Fig. 5,
`main.tex:315-321`): 2 binary CNOTs + 3 ternary CNOTs, depth 5, 0 ancillae, 0 T gates. -/
def qutritFredkinCircuit {d : ℕ} (hd : 3 ≤ d) : LayeredCircuit d 3 :=
  [ layer2 (.binaryCNOT (by omega)) (ElemGate.arity_binaryCNOT _) 2 1 (by decide) ] ++
  qutritToffoliCircuit hd ++
  [ layer2 (.binaryCNOT (by omega)) (ElemGate.arity_binaryCNOT _) 2 1 (by decide) ]

/-- **Correctness of the proposed intermediate-qutrit Fredkin gate (§3.1, Fig. 5)**:
`qutritFredkinCircuit hd` realizes `fredkinGate` on all superpositions in `Cslib.Quantum.Qubits 3`
for every qudit dimension `d ≥ 3` (in particular qutrits `d = 3` and ququarts `d = 4`). -/
theorem qutritFredkin_realizes_fredkin {d : ℕ} (hd : 3 ≤ d) :
    RealizesQubitUnitary (by omega : 2 ≤ d)
      (LayeredCircuit.matrix (qutritFredkinCircuit hd)) fredkinGate := by
  rw [realizesQubitUnitary_iff_ket]
  intro x
  have hfred : unitaryEquiv fredkinGate (ket x) = ket (fredkinFun x) := by
    ext y
    rw [unitaryEquiv_apply, mulVec, dotProduct, ket_apply]
    trans ∑ z : Fin 3 → Bool, (if y = fredkinFun z then (1 : ℂ) else 0) * (if z = x then 1 else 0)
    · refine Finset.sum_congr rfl fun z _ ↦ ?_
      dsimp only [fredkinGate, Gate.ofInvolutive]
      rw [Gate.ofPerm_apply, ket_apply]; rfl
    · rw [Finset.sum_eq_single x]
      · simp
      · intro z _ hz; simp [hz]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hfred, bitToQuditIsometry_ket, ← LayeredCircuit.eval_eq_unitaryEquiv]
  simp only [qutritFredkinCircuit, LayeredCircuit.eval_append, LayeredCircuit.eval_cons,
    LayeredCircuit.eval_nil]
  have hcnot : ∀ z : Fin 3 → Bool,
      (layer2 (.binaryCNOT (by omega : 2 ≤ d)) (ElemGate.arity_binaryCNOT _) 2 1 (by decide)).eval
        (ket (embedBits (by omega : 2 ≤ d) z)) =
        ket (embedBits (by omega : 2 ≤ d) (Function.update z 1 (z 1 ^^ z 2))) := by
    intro z
    rw [eval_layer2_binaryCNOT_ket (by omega : 2 ≤ d) 2 1 (by decide)]
    congr 1
    funext i
    fin_cases i <;> cases hz1 : z 1 <;> cases hz2 : z 2 <;>
      exact Fin.ext (by
        simp [Function.update, embedBits_coord, flip01Perm_apply, hz1, hz2])
  rw [hcnot x]
  have htof := (realizesQubitUnitary_iff_ket (by omega : 2 ≤ d) _ _).mp
    (qutritToffoli_realizes_toffoli hd) (Function.update x 1 (x 1 ^^ x 2))
  have htof_eval : LayeredCircuit.eval (qutritToffoliCircuit hd)
      (ket (embedBits (by omega : 2 ≤ d) (Function.update x 1 (x 1 ^^ x 2)))) =
      ket (embedBits (by omega : 2 ≤ d)
        (Function.update (Function.update x 1 (x 1 ^^ x 2)) 2
          ((Function.update x 1 (x 1 ^^ x 2)) 2 ^^
            ((Function.update x 1 (x 1 ^^ x 2)) 0 && (Function.update x 1 (x 1 ^^ x 2)) 1)))) := by
    rw [LayeredCircuit.eval_eq_unitaryEquiv, htof, eval_toffoli_ket, bitToQuditIsometry_ket]
  rw [htof_eval, hcnot]
  congr 1
  congr 1
  funext i
  fin_cases i <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;> cases hx2 : x 2 <;>
    simp [Function.update, fredkinFun, hx0, hx1, hx2]

/-- Explicit ket action of `qutritFredkinCircuit hd` on any 3-qubit computational basis state. -/
theorem qutritFredkin_eval_ket {d : ℕ} (hd : 3 ≤ d) (x : Fin 3 → Bool) :
    (qutritFredkinCircuit hd).eval (ket (embedBits (by omega : 2 ≤ d) x)) =
      ket (embedBits (by omega : 2 ≤ d) (fredkinFun x)) := by
  have h := (realizesQubitUnitary_iff_ket (by omega : 2 ≤ d) _ _).mp
    (qutritFredkin_realizes_fredkin hd) x
  have hfred : unitaryEquiv fredkinGate (ket x) = ket (fredkinFun x) := by
    ext y
    rw [unitaryEquiv_apply, mulVec, dotProduct, ket_apply]
    trans ∑ z : Fin 3 → Bool,
        (if y = fredkinFun z then (1 : ℂ) else 0) * (if z = x then 1 else 0)
    · refine Finset.sum_congr rfl fun z _ ↦ ?_
      dsimp only [fredkinGate, Gate.ofInvolutive]
      rw [Gate.ofPerm_apply, ket_apply]; rfl
    · rw [Finset.sum_eq_single x]
      · simp
      · intro z _ hz; simp [hz]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [LayeredCircuit.eval_eq_unitaryEquiv, h, hfred, bitToQuditIsometry_ket]

@[simp] theorem qutritFredkin_depth {d : ℕ} (hd : 3 ≤ d) :
    (qutritFredkinCircuit hd).depth = 5 := by simp [qutritFredkinCircuit]
@[simp] theorem qutritFredkin_gateCount {d : ℕ} (hd : 3 ≤ d) :
    (qutritFredkinCircuit hd).gateCount = 5 := by
  simp [qutritFredkinCircuit]
@[simp] theorem qutritFredkin_cnotCount {d : ℕ} (hd : 3 ≤ d) :
    (qutritFredkinCircuit hd).cnotCount = 2 := by simp [qutritFredkinCircuit]
@[simp] theorem qutritFredkin_ternaryCNOTCount {d : ℕ} (hd : 3 ≤ d) :
    (qutritFredkinCircuit hd).ternaryCNOTCount = 3 := by simp [qutritFredkinCircuit]
@[simp] theorem qutritFredkin_quaternaryCNOTCount {d : ℕ} (hd : 3 ≤ d) :
    (qutritFredkinCircuit hd).quaternaryCNOTCount = 0 := by simp [qutritFredkinCircuit]
@[simp] theorem qutritFredkin_tGateCount {d : ℕ} (hd : 3 ≤ d) :
    (qutritFredkinCircuit hd).tGateCount = 0 := by simp [qutritFredkinCircuit]

/-! ### 6. Section 2.3: Zero-Ancilla Logarithmic-Depth Intermediate-Ququart MCT Gate -/

/-- Classical `(c + 1)`-qubit multi-controlled Toffoli function: flips target wire `c` iff all
control wires `0, …, c - 1` are `true`. -/
def mctFun (c : ℕ) (x : Fin (c + 1) → Bool) : Fin (c + 1) → Bool :=
  Function.update x ⟨c, Nat.lt_succ_self c⟩
    (x ⟨c, Nat.lt_succ_self c⟩ ^^ (∀ i : Fin c, x i.castSucc = true))

theorem mctFun_involutive (c : ℕ) : Function.Involutive (mctFun c) := by
  intro x
  funext j
  by_cases hj : j = ⟨c, Nat.lt_succ_self c⟩
  · subst hj
    have hall : (∀ i : Fin c, mctFun c x i.castSucc = true) ↔
        (∀ i : Fin c, x i.castSucc = true) := by
      refine forall_congr' fun i ↦ ?_
      have hne : i.castSucc ≠ ⟨c, Nat.lt_succ_self c⟩ := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp [mctFun, Function.update_of_ne hne]
    rw [mctFun, Function.update_self]
    simp only [hall]
    rw [mctFun, Function.update_self]
    cases x ⟨c, Nat.lt_succ_self c⟩ <;> cases decide (∀ i : Fin c, x i.castSucc = true) <;> rfl
  · simp [mctFun, Function.update_of_ne hj]

@[simp]
theorem mctFun_ctrl (c : ℕ) (x : Fin (c + 1) → Bool) (i : Fin c) :
    mctFun c x i.castSucc = x i.castSucc := by
  have hne : i.castSucc ≠ ⟨c, Nat.lt_succ_self c⟩ := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  simp [mctFun, Function.update_of_ne hne]

@[simp]
theorem mctFun_target (c : ℕ) (x : Fin (c + 1) → Bool) :
    mctFun c x ⟨c, Nat.lt_succ_self c⟩ =
      (x ⟨c, Nat.lt_succ_self c⟩ ^^ decide (∀ i : Fin c, x i.castSucc = true)) := by
  simp [mctFun]

/-- Canonical `(c + 1)`-qubit multi-controlled Toffoli (MCT) gate (`c` controls, `1` target). -/
noncomputable def mctGate (c : ℕ) : Gate (c + 1) :=
  Gate.ofInvolutive (mctFun c) (mctFun_involutive c)

/-- Recursive output of the balanced binary-tree ququart compute phase on a contiguous range of
`len ≥ 1` control wires starting at `lo` inside an `n`-ququart register (`lo + len ≤ n`). -/
structure MCTTreeResult (n lo len : ℕ) where
  /-- Compute circuit on wires `[lo, lo + len)`. -/
  circuit : LayeredCircuit 4 n
  /-- Root wire carrying the subtree conjunction indicator. -/
  root : Fin n
  /-- Active level (`1`, `2`, or `3`) reached by `root` iff all controls in `[lo, lo + len)` are
  `1`. -/
  active : Fin 4
  /-- `active` is at least `1`. -/
  active_pos : 1 ≤ active.val
  /-- `root` lies inside `[lo, lo + len)`. -/
  root_mem : lo ≤ root.val ∧ root.val < lo + len
  /-- All wires touched by `circuit` lie inside `[lo, lo + len)`. -/
  wires_in : ∀ w ∈ LayeredCircuit.wireSet circuit, lo ≤ w.val ∧ w.val < lo + len
  /-- Exact gate count of compute phase: `len - 1`. -/
  gateCount_eq : circuit.gateCount = len - 1
  /-- Compute phase uses zero binary CNOT gates (all compute gates are ternary or quaternary). -/
  cnotCount_eq : circuit.cnotCount = 0
  /-- Compute phase uses zero T gates. -/
  tGateCount_eq : circuit.tGateCount = 0
  /-- Logarithmic depth bound of compute phase: `depth ≤ 2 * Nat.log 2 len`. -/
  depth_le : circuit.depth ≤ 2 * Nat.log 2 len
  /-- Basis-state semantics: starting from any state that is binary (`< 2`) on `[lo, lo + len)`,
  the compute phase maps `ket x` to `ket y` where `y` agrees with `x` outside `[lo, lo + len)` and
  `y root = active` iff all `x i = 1` for `i ∈ [lo, lo + len)`. -/
  spec : ∀ x : Fin n → Fin 4,
    (∀ i : Fin n, lo ≤ i.val → i.val < lo + len → (x i).val < 2) →
    ∃ y : Fin n → Fin 4,
      LayeredCircuit.eval circuit (ket x) = ket y ∧
      (∀ j : Fin n, j.val < lo ∨ lo + len ≤ j.val → y j = x j) ∧
      ((y root).val = active.val ↔
        ∀ i : Fin n, lo ≤ i.val → i.val < lo + len → (x i).val = 1)

/-- Helper: adding a controlled `+1` gate into a wire `r` in `{0,1}` (or `{0,1,2}`). -/
private def ctrlIncGate (a : Fin 4) (intoThree : Bool) : ElemGate 4 :=
  if h : a.val < 3 ∧ !intoThree then
    .ternaryCNOT (by omega) ⟨a.val, h.1⟩ .addOne
  else
    .quaternaryCNOT (by omega) a .addOne

private theorem ctrlIncGate_arity (a : Fin 4) (intoThree : Bool) :
    (ctrlIncGate a intoThree).arity = 2 := by
  unfold ctrlIncGate; split_ifs <;> rfl

private theorem ctrlIncGate_isCNOT (a : Fin 4) (intoThree : Bool) :
    (ctrlIncGate a intoThree).isCNOT = false := by
  unfold ctrlIncGate; split_ifs <;> rfl

private theorem ctrlIncGate_isTGate (a : Fin 4) (intoThree : Bool) :
    (ctrlIncGate a intoThree).isTGate = false := by
  unfold ctrlIncGate; split_ifs <;> rfl

private theorem eval_layer2_ctrlInc_ket {n : ℕ} (a : Fin 4) (intoThree : Bool)
    (w₀ w₁ : Fin n) (hne : w₀ ≠ w₁) (x : Fin n → Fin 4)
    (hx1 : (x w₁).val < if intoThree then 3 else 2) :
    ∃ y : Fin n → Fin 4,
      (layer2 (ctrlIncGate a intoThree) (ctrlIncGate_arity a intoThree) w₀ w₁ hne).eval (ket x) =
        ket y ∧
      (∀ j : Fin n, j ≠ w₁ → y j = x j) ∧
      (y w₁).val = if (x w₀).val = a.val then (x w₁).val + 1 else (x w₁).val := by
  unfold ctrlIncGate
  split_ifs with h
  · refine ⟨Function.update x w₁
      (if (x w₀).val = a.val then TernaryOp.addOne.apply (by omega) (x w₁) else x w₁), ?_, ?_, ?_⟩
    · exact eval_layer2_ternaryCNOT_ket (by omega) ⟨a.val, h.1⟩ .addOne w₀ w₁ hne x
    · intro j hj; exact Function.update_of_ne hj _ _
    · have hlt2 : (x w₁).val < 2 := by
        cases intoThree
        · simpa using hx1
        · simp at h
      simp only [Function.update_self]
      split_ifs with heq
      · rw [TernaryOp.apply_addOne_of_lt (by omega) (by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      · rfl
  · refine ⟨Function.update x w₁
      (if (x w₀).val = a.val then QuaternaryOp.addOne.apply (by omega) (x w₁) else x w₁),
      ?_, ?_, ?_⟩
    · exact eval_layer2_quaternaryCNOT_ket (by omega) a .addOne w₀ w₁ hne x
    · intro j hj; exact Function.update_of_ne hj _ _
    · have hlt3 : (x w₁).val < 3 := by cases intoThree <;> simp at hx1 <;> omega
      simp only [Function.update_self]
      split_ifs with heq
      · rw [QuaternaryOp.apply_addOne_of_lt (by omega) (by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      · rfl

/-- Lightweight structural data returned by `buildMCTTreeAux`. -/
private structure MCTTreeData (n lo len : ℕ) where
  circuit : LayeredCircuit 4 n
  root : Fin n
  active : Fin 4
  active_pos : 1 ≤ active.val
  root_mem : lo ≤ root.val ∧ root.val < lo + len
  wires_in : ∀ w ∈ LayeredCircuit.wireSet circuit, lo ≤ w.val ∧ w.val < lo + len

/-- Non-recursive step combining left and right subtree circuits into a single node with active
level `3`. -/
private def mctTreeCombine {n lo len lLen rLen : ℕ}
    (hl1 : 1 ≤ lLen) (hr1 : 1 ≤ rLen) (hsum : lLen + rLen + 1 = len) (hle : lo + len ≤ n)
    (resL : MCTTreeData n lo lLen) (resR : MCTTreeData n (lo + lLen) rLen) :
    MCTTreeData n lo len :=
  have hdisj : Disjoint (LayeredCircuit.wireSet resL.circuit)
      (LayeredCircuit.wireSet resR.circuit) :=
    Finset.disjoint_left.mpr fun w hwL hwR ↦ by
      have h1 := resL.wires_in w hwL
      have h2 := resR.wires_in w hwR
      omega
  let rWire : Fin n := ⟨lo + len - 1, by omega⟩
  have hneL : resL.root ≠ rWire := fun h ↦ by
    have h1 := resL.root_mem
    have := congrArg Fin.val h
    simp [rWire] at this; omega
  have hneR : resR.root ≠ rWire := fun h ↦ by
    have h2 := resR.root_mem
    have := congrArg Fin.val h
    simp [rWire] at this; omega
  let layerL : Layer 4 n :=
    layer2 (ctrlIncGate resL.active false) (ctrlIncGate_arity _ _) resL.root rWire hneL
  let layerR : Layer 4 n :=
    layer2 (ctrlIncGate resR.active true) (ctrlIncGate_arity _ _) resR.root rWire hneR
  let merged := LayeredCircuit.zipDisjoint resL.circuit resR.circuit hdisj
  { circuit := merged ++ [layerL, layerR]
    root := rWire
    active := ⟨3, by omega⟩
    active_pos := by simp
    root_mem := ⟨by simp [rWire]; omega, by simp [rWire]; omega⟩
    wires_in := fun w hw ↦ by
      rw [LayeredCircuit.mem_wireSet_iff] at hw
      obtain ⟨L, hL, hwL⟩ := hw
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with hM | rfl | rfl
      · have hsub := LayeredCircuit.wireSet_zipDisjoint_subset resL.circuit resR.circuit hdisj
          ((LayeredCircuit.mem_wireSet_iff merged w).mpr ⟨L, hM, hwL⟩)
        rcases Finset.mem_union.mp hsub with hw1 | hw2
        · have h1 := resL.wires_in w hw1; omega
        · have h2 := resR.wires_in w hw2; omega
      · simp only [layerL, wireSet_layer2, Finset.mem_insert, Finset.mem_singleton] at hwL
        have h1 := resL.root_mem
        rcases hwL with rfl | rfl
        · omega
        · simp [rWire]; omega
      · simp only [layerR, wireSet_layer2, Finset.mem_insert, Finset.mem_singleton] at hwL
        have h1 := resR.root_mem
        rcases hwL with rfl | rfl
        · omega
        · simp [rWire]; omega }

/-- Base case `len = 1`: empty compute circuit with active level `1`. -/
private def mctTreeBase1 {n lo : ℕ} (hle : lo + 1 ≤ n) : MCTTreeData n lo 1 :=
  { circuit := []
    root := ⟨lo, by omega⟩
    active := ⟨1, by omega⟩
    active_pos := by simp
    root_mem := ⟨le_rfl, by simp⟩
    wires_in := fun _ hw ↦ by simp at hw }

/-- Base case `len = 2`: single ternary `+1` CNOT gate with active level `2`. -/
private def mctTreeBase2 {n lo : ℕ} (hle : lo + 2 ≤ n) : MCTTreeData n lo 2 :=
  let w0 : Fin n := ⟨lo, by omega⟩
  let w1 : Fin n := ⟨lo + 1, by omega⟩
  have hne : w0 ≠ w1 := fun h ↦ by have := congrArg Fin.val h; simp [w0, w1] at this
  let L : Layer 4 n :=
    layer2 (.ternaryCNOT (by omega) ⟨1, by omega⟩ .addOne)
      (ElemGate.arity_ternaryCNOT _ _ _) w0 w1 hne
  { circuit := [L]
    root := w1
    active := ⟨2, by omega⟩
    active_pos := by simp
    root_mem := ⟨by simp [w1], by simp [w1]⟩
    wires_in := fun w hw ↦ by
      rw [LayeredCircuit.mem_wireSet_iff] at hw
      obtain ⟨L', hL', hwL⟩ := hw
      simp only [List.mem_singleton] at hL'; subst hL'
      dsimp only [L] at hwL
      rw [wireSet_layer2] at hwL
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwL
      rcases hwL with rfl | rfl <;> simp [w0, w1] }

/-- Plain `Nat.rec` structural recursion constructing the balanced binary-tree ququart compute
phase on `[lo, lo + len)` with fuel `fuel ≥ len`. -/
private def buildMCTTreeAux (n : ℕ) :
    (fuel : ℕ) → ∀ (len lo : ℕ), 1 ≤ len → len ≤ fuel → lo + len ≤ n → MCTTreeData n lo len
  | 0 => fun _ _ h1 hleF _ ↦ absurd (le_trans h1 hleF) (by omega)
  | fuel + 1 => fun len lo h1 hleF hle ↦
    match len, h1, hleF, hle with
    | 0, h1, _, _ => absurd h1 (by omega)
    | 1, _, _, hle => mctTreeBase1 hle
    | 2, _, _, hle => mctTreeBase2 hle
    | k + 3, _, hleF, hle =>
      let lLen := (k + 2) / 2
      let rLen := k + 2 - lLen
      mctTreeCombine (by omega) (by omega) (by omega) hle
        (buildMCTTreeAux n fuel lLen lo (by omega) (by omega) (by omega))
        (buildMCTTreeAux n fuel rLen (lo + lLen) (by omega) (by omega) (by omega))

/-- Correctness and cost invariants for a `MCTTreeData` block. -/
private def MCTTreeProps {n lo len : ℕ} (d : MCTTreeData n lo len) : Prop :=
  d.circuit.gateCount = len - 1 ∧
  d.circuit.cnotCount = 0 ∧
  d.circuit.tGateCount = 0 ∧
  d.circuit.depth ≤ 2 * Nat.log 2 len ∧
  ∀ x : Fin n → Fin 4,
    (∀ i : Fin n, lo ≤ i.val → i.val < lo + len → (x i).val < 2) →
    ∃ y : Fin n → Fin 4,
      LayeredCircuit.eval d.circuit (ket x) = ket y ∧
      (∀ j : Fin n, j.val < lo ∨ lo + len ≤ j.val → y j = x j) ∧
      ((y d.root).val = d.active.val ↔
        ∀ i : Fin n, lo ≤ i.val → i.val < lo + len → (x i).val = 1)

private theorem mctTreeBase1_props {n lo : ℕ} (hle : lo + 1 ≤ n) :
    MCTTreeProps (mctTreeBase1 hle) := by
  refine ⟨by simp [mctTreeBase1], by simp [mctTreeBase1], by simp [mctTreeBase1],
    by simp [mctTreeBase1], fun x _ ↦ ⟨x, by simp [mctTreeBase1], fun _ _ ↦ rfl, ?_⟩⟩
  dsimp only [mctTreeBase1]
  constructor
  · intro h i hi1 hi2
    have hi : i = ⟨lo, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hi]; exact h
  · intro h; exact h ⟨lo, by omega⟩ le_rfl (by simp)

private theorem mctTreeBase2_props {n lo : ℕ} (hle : lo + 2 ≤ n) :
    MCTTreeProps (mctTreeBase2 hle) := by
  refine ⟨by simp [mctTreeBase2], by simp [mctTreeBase2],
    by simp [mctTreeBase2], ?_, ?_⟩
  · dsimp only [mctTreeBase2]
    simp only [LayeredCircuit.depth_cons, LayeredCircuit.depth_nil, zero_add]
    have hlog2 : Nat.log 2 2 = 1 := by decide
    omega
  · intro x hbin
    dsimp only [mctTreeBase2]
    let w0 : Fin n := ⟨lo, by omega⟩
    let w1 : Fin n := ⟨lo + 1, by omega⟩
    have hne : w0 ≠ w1 := fun h ↦ by have := congrArg Fin.val h; simp [w0, w1] at this
    have hx1 : (x w1).val < 2 := hbin w1 (by simp [w1]) (by simp [w1])
    refine ⟨Function.update x w1
      (if (x w0).val = 1 then TernaryOp.addOne.apply (by omega) (x w1) else x w1), ?_, ?_, ?_⟩
    · simp only [LayeredCircuit.eval_cons, LayeredCircuit.eval_nil]
      exact eval_layer2_ternaryCNOT_ket (by omega) ⟨1, by omega⟩ .addOne w0 w1 hne x
    · intro j hj
      have hj1 : j ≠ w1 := fun h ↦ by subst h; simp [w1] at hj
      exact Function.update_of_ne hj1 _ _
    · change (Function.update x w1
        (if (x w0).val = 1 then TernaryOp.addOne.apply (by omega) (x w1) else x w1) w1).val = 2 ↔ _
      rw [Function.update_self]
      constructor
      · intro hy i hi1 hi2
        have h01 : (x w0).val = 1 ∧ (x w1).val = 1 := by
          by_cases h0 : (x w0).val = 1
          · simp only [h0, ↓reduceIte] at hy
            rw [TernaryOp.apply_addOne_of_lt (by omega) (by omega)] at hy
            dsimp only at hy
            exact ⟨h0, by omega⟩
          · simp [h0] at hy; omega
        have hi : i = w0 ∨ i = w1 := by
          by_cases h : i.val = lo
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext (by dsimp only [w1]; omega))
        rcases hi with rfl | rfl
        · exact h01.1
        · exact h01.2
      · intro hall
        have h0 : (x w0).val = 1 := hall w0 (by simp [w0]) (by simp [w0])
        have h1 : (x w1).val = 1 := hall w1 (by simp [w1]) (by simp [w1])
        simp only [h0, ↓reduceIte]
        rw [TernaryOp.apply_addOne_of_lt (by omega) (by omega)]
        simp [h1]

private theorem mctTreeCombine_props {n lo len lLen rLen : ℕ}
    (hl1 : 1 ≤ lLen) (hr1 : 1 ≤ rLen) (hsum : lLen + rLen + 1 = len)
    (hl_half : lLen ≤ len / 2) (hr_half : rLen ≤ len / 2) (hle : lo + len ≤ n)
    (resL : MCTTreeData n lo lLen) (resR : MCTTreeData n (lo + lLen) rLen)
    (hL : MCTTreeProps resL) (hR : MCTTreeProps resR) :
    MCTTreeProps (mctTreeCombine hl1 hr1 hsum hle resL resR) := by
  obtain ⟨hgcL, hcnL, htgL, hdL, hspL⟩ := hL
  obtain ⟨hgcR, hcnR, htgR, hdR, hspR⟩ := hR
  dsimp only [MCTTreeProps, mctTreeCombine]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [LayeredCircuit.gateCount_append, LayeredCircuit.gateCount_zipDisjoint,
      hgcL, hgcR, LayeredCircuit.gateCount_cons, LayeredCircuit.gateCount_nil, gateCount_layer2]
    omega
  · simp only [LayeredCircuit.cnotCount_append, LayeredCircuit.cnotCount_zipDisjoint,
      hcnL, hcnR, LayeredCircuit.cnotCount_cons, LayeredCircuit.cnotCount_nil, cnotCount_layer2,
      ctrlIncGate_isCNOT]
    simp
  · simp only [LayeredCircuit.tGateCount_append, LayeredCircuit.tGateCount_zipDisjoint,
      htgL, htgR, LayeredCircuit.tGateCount_cons, LayeredCircuit.tGateCount_nil, tGateCount_layer2,
      ctrlIncGate_isTGate]
    simp
  · simp only [LayeredCircuit.depth_append, LayeredCircuit.depth_zipDisjoint,
      LayeredCircuit.depth_cons, LayeredCircuit.depth_nil]
    have hlogL : Nat.log 2 lLen ≤ Nat.log 2 (len / 2) := Nat.log_mono_right hl_half
    have hlogR : Nat.log 2 rLen ≤ Nat.log 2 (len / 2) := Nat.log_mono_right hr_half
    have hlog_step : Nat.log 2 (len / 2) + 1 = Nat.log 2 len := by
      rw [Nat.log_div_base]
      have : 1 ≤ Nat.log 2 len := Nat.le_log_of_pow_le (by omega) (by omega)
      omega
    omega
  · intro x hbin
    let rWire : Fin n := ⟨lo + len - 1, by omega⟩
    have hdisj : Disjoint (LayeredCircuit.wireSet resL.circuit)
        (LayeredCircuit.wireSet resR.circuit) :=
      Finset.disjoint_left.mpr fun w hwL hwR ↦ by
        have h1 := resL.wires_in w hwL
        have h2 := resR.wires_in w hwR
        omega
    have hneL : resL.root ≠ rWire := fun h ↦ by
      have h1 := resL.root_mem; have := congrArg Fin.val h; simp [rWire] at this; omega
    have hneR : resR.root ≠ rWire := fun h ↦ by
      have h2 := resR.root_mem; have := congrArg Fin.val h; simp [rWire] at this; omega
    have hbinL : ∀ i : Fin n, lo ≤ i.val → i.val < lo + lLen → (x i).val < 2 :=
      fun i h1 h2 ↦ hbin i h1 (by omega)
    obtain ⟨y₁, hy₁_eval, hy₁_out, hy₁_root⟩ := hspL x hbinL
    have hbinR : ∀ i : Fin n, lo + lLen ≤ i.val → i.val < lo + lLen + rLen →
        (y₁ i).val < 2 := by
      intro i h1 h2
      rw [hy₁_out i (Or.inr h1)]
      exact hbin i (by omega) (by omega)
    obtain ⟨y₂, hy₂_eval, hy₂_out, hy₂_root⟩ := hspR y₁ hbinR
    have hy₂_r : y₂ rWire = x rWire := by
      have hr1' : lo + lLen + rLen ≤ rWire.val := by simp [rWire]; omega
      have hr2' : lo + lLen ≤ rWire.val := by simp [rWire]; omega
      rw [hy₂_out rWire (Or.inr hr1'), hy₁_out rWire (Or.inr hr2')]
    have hr_bin : (y₂ rWire).val < 2 := by
      rw [hy₂_r]; exact hbin rWire (by simp [rWire]; omega) (by simp [rWire]; omega)
    obtain ⟨y₃, hy₃_eval, hy₃_out, hy₃_val⟩ :=
      eval_layer2_ctrlInc_ket resL.active false resL.root rWire hneL y₂ (by simpa using hr_bin)
    have hy₃_r_lt3 : (y₃ rWire).val < 3 := by
      rw [hy₃_val]; split_ifs <;> omega
    obtain ⟨y₄, hy₄_eval, hy₄_out, hy₄_val⟩ :=
      eval_layer2_ctrlInc_ket resR.active true resR.root rWire hneR y₃ (by simpa using hy₃_r_lt3)
    refine ⟨y₄, ?_, ?_, ?_⟩
    · simp only [LayeredCircuit.eval_append, LayeredCircuit.eval_cons, LayeredCircuit.eval_nil]
      have hmerged :
          LayeredCircuit.eval (LayeredCircuit.zipDisjoint resL.circuit resR.circuit hdisj)
            (ket x) = ket y₂ := by
        rw [LayeredCircuit.eval_eq_unitaryEquiv, LayeredCircuit.matrix_zipDisjoint,
          unitaryEquiv_mul, ← LayeredCircuit.eval_eq_unitaryEquiv,
          ← LayeredCircuit.eval_eq_unitaryEquiv, hy₁_eval, hy₂_eval]
      rw [hmerged, hy₃_eval, hy₄_eval]
    · intro j hj
      have hjr : j ≠ rWire := fun h ↦ by subst h; simp [rWire] at hj; omega
      rw [hy₄_out j hjr, hy₃_out j hjr, hy₂_out j (by omega), hy₁_out j (by omega)]
    · have hy₂_rootL : y₂ resL.root = y₁ resL.root :=
        hy₂_out resL.root (Or.inl resL.root_mem.2)
      have hy₃_rootR : y₃ resR.root = y₂ resR.root := hy₃_out resR.root hneR
      have hy₂_xR : ∀ i : Fin n, lo + lLen ≤ i.val → i.val < lo + lLen + rLen →
          y₁ i = x i := fun i h1 _ ↦ hy₁_out i (Or.inr h1)
      have hL_iff : (y₂ resL.root).val = resL.active.val ↔
          ∀ i : Fin n, lo ≤ i.val → i.val < lo + lLen → (x i).val = 1 := by
        rw [hy₂_rootL]; exact hy₁_root
      have hR_iff : (y₃ resR.root).val = resR.active.val ↔
          ∀ i : Fin n, lo + lLen ≤ i.val → i.val < lo + lLen + rLen → (x i).val = 1 := by
        rw [hy₃_rootR, hy₂_root]
        exact forall_congr' fun i ↦ imp_congr_right fun h1 ↦ imp_congr_right fun h2 ↦ by
          rw [hy₂_xR i h1 h2]
      have h3_iff : (y₄ rWire).val = 3 ↔
          (y₃ resR.root).val = resR.active.val ∧
          (y₂ resL.root).val = resL.active.val ∧
          (x rWire).val = 1 := by
        rw [hy₄_val, hy₃_val, hy₂_r]
        have hxrw : (x rWire).val < 2 := by rw [← hy₂_r]; exact hr_bin
        by_cases hR' : (y₃ resR.root).val = resR.active.val <;>
          by_cases hL' : (y₂ resL.root).val = resL.active.val <;>
          simp [hR', hL'] <;> omega
      change (y₄ rWire).val = 3 ↔ _
      rw [h3_iff, hR_iff, hL_iff]
      constructor
      · rintro ⟨hR', hL', hr1'⟩ i hi1 hi2
        by_cases h1 : i.val < lo + lLen
        · exact hL' i hi1 h1
        · by_cases h2 : i.val < lo + lLen + rLen
          · exact hR' i (by omega) h2
          · have : i = rWire := Fin.ext (by simp [rWire]; omega)
            rw [this]; exact hr1'
      · intro hall
        refine ⟨fun i h1 h2 ↦ hall i (by omega) (by omega),
          fun i h1 h2 ↦ hall i h1 (by omega),
          hall rWire (by simp [rWire]; omega) (by simp [rWire]; omega)⟩

private theorem buildMCTTreeAux_props (n : ℕ) :
    ∀ (fuel len lo : ℕ) (h1 : 1 ≤ len) (hleF : len ≤ fuel) (hle : lo + len ≤ n),
      MCTTreeProps (buildMCTTreeAux n fuel len lo h1 hleF hle) := by
  intro fuel
  induction fuel with
  | zero =>
    intro len _ h1 hleF _
    exact absurd (le_trans h1 hleF) (by omega)
  | succ fuel ih =>
    intro len lo h1 hleF hle
    match len, h1, hleF, hle with
    | 0, h1, _, _ => exact absurd h1 (by omega)
    | 1, _, _, hle => exact mctTreeBase1_props hle
    | 2, _, _, hle => exact mctTreeBase2_props hle
    | k + 3, _, hleF, hle =>
      exact mctTreeCombine_props (by omega) (by omega) (by omega) (by omega) (by omega) hle _ _
        (ih _ _ (by omega) (by omega) (by omega))
        (ih _ _ (by omega) (by omega) (by omega))

/-- Constructs the balanced binary-tree intermediate-ququart compute phase on `[lo, lo + len)`
for any `len ≥ 1` (`lo + len ≤ n`). -/
def buildMCTTree (n len lo : ℕ) (h1 : 1 ≤ len) (hle : lo + len ≤ n) :
    MCTTreeResult n lo len :=
  let d := buildMCTTreeAux n len len lo h1 le_rfl hle
  let h := buildMCTTreeAux_props n len len lo h1 le_rfl hle
  { circuit := d.circuit
    root := d.root
    active := d.active
    active_pos := d.active_pos
    root_mem := d.root_mem
    wires_in := d.wires_in
    gateCount_eq := h.1
    cnotCount_eq := h.2.1
    tGateCount_eq := h.2.2.1
    depth_le := h.2.2.2.1
    spec := h.2.2.2.2 }

/-- Target gate flipping wire `c` conditioned on `root = active` (`ternaryCNOT` if `active < 3`,
`quaternaryCNOT` if `active = 3`). -/
private def mctTargetGate (a : Fin 4) : ElemGate 4 :=
  if h : a.val < 3 then
    .ternaryCNOT (by omega) ⟨a.val, h⟩ .flip01
  else
    .quaternaryCNOT (by omega) a .flip01

private theorem mctTargetGate_arity (a : Fin 4) : (mctTargetGate a).arity = 2 := by
  unfold mctTargetGate; split_ifs <;> rfl

private theorem mctTargetGate_isCNOT (a : Fin 4) : (mctTargetGate a).isCNOT = false := by
  unfold mctTargetGate; split_ifs <;> rfl

private theorem mctTargetGate_isTGate (a : Fin 4) : (mctTargetGate a).isTGate = false := by
  unfold mctTargetGate; split_ifs <;> rfl

private theorem eval_layer2_mctTarget_ket {n : ℕ} (a : Fin 4) (w₀ w₁ : Fin n) (hne : w₀ ≠ w₁)
    (x : Fin n → Fin 4) (hx1 : (x w₁).val < 2) :
    (layer2 (mctTargetGate a) (mctTargetGate_arity a) w₀ w₁ hne).eval (ket x) =
      ket (Function.update x w₁
        (if (x w₀).val = a.val then flip01Perm (by omega : 2 ≤ 4) (x w₁) else x w₁)) := by
  unfold mctTargetGate
  split_ifs with h
  · rw [eval_layer2_ternaryCNOT_ket (by omega) ⟨a.val, h⟩ .flip01 w₀ w₁ hne x]
    congr 1; funext j
    by_cases hj : j = w₁
    · subst hj; simp only [Function.update_self]
      split_ifs with heq
      · exact Fin.ext (by
          rw [flip01Perm_apply, TernaryOp.apply_flip01_of_lt (by omega) (by omega)])
      · rfl
    · simp [Function.update_of_ne hj]
  · rw [eval_layer2_quaternaryCNOT_ket (by omega) a .flip01 w₀ w₁ hne x]
    congr 1; funext j
    by_cases hj : j = w₁
    · subst hj; simp only [Function.update_self]
      split_ifs with heq
      · exact Fin.ext (by
          rw [flip01Perm_apply, QuaternaryOp.apply_flip01_of_lt (by omega) (by omega)])
      · rfl
    · simp [Function.update_of_ne hj]

/-- **Zero-ancilla logarithmic-depth intermediate-ququart `(c + 1)`-qubit MCT circuit**
(§2.3, `main.tex:278-296`, citing Saha et al., *Phys. Rev. A* 105, 062453):
uses `c` control wires `0, …, c - 1`, `1` target wire `c`, `0` ancillae, `0` T gates,
exact total gate count `2 * c - 1` (`= 2 * n - 3` for `n = c + 1`), and parallel depth
`≤ 4 * Nat.log 2 c + 1`. -/
def ququartMCTCircuit (c : ℕ) (hc : 1 ≤ c) : LayeredCircuit 4 (c + 1) :=
  let tree := buildMCTTree (c + 1) c 0 hc (by omega)
  let tgt : Fin (c + 1) := ⟨c, Nat.lt_succ_self c⟩
  have hne : tree.root ≠ tgt := fun h ↦ by
    have h1 := tree.root_mem
    have := congrArg Fin.val h
    simp [tgt] at this; omega
  let tgtLayer := layer2 (mctTargetGate tree.active) (mctTargetGate_arity tree.active)
    tree.root tgt hne
  tree.circuit ++ [tgtLayer] ++ tree.circuit.inverse

/-- **Correctness of `ququartMCTCircuit` (§2.3)**: for every `c ≥ 1`, `ququartMCTCircuit c hc`
realizes `mctGate c` on all superpositions in `Cslib.Quantum.Qubits (c + 1)` with zero ancillae. -/
theorem ququartMCT_realizes_mct (c : ℕ) (hc : 1 ≤ c) :
    RealizesQubitUnitary (by omega : 2 ≤ 4)
      (LayeredCircuit.matrix (ququartMCTCircuit c hc)) (mctGate c) := by
  rw [realizesQubitUnitary_iff_ket]
  intro x
  have hmct : unitaryEquiv (mctGate c) (ket x) = ket (mctFun c x) := by
    ext y
    rw [unitaryEquiv_apply, mulVec, dotProduct, ket_apply]
    trans ∑ z : Fin (c + 1) → Bool,
        (if y = mctFun c z then (1 : ℂ) else 0) * (if z = x then 1 else 0)
    · refine Finset.sum_congr rfl fun z _ ↦ ?_
      dsimp only [mctGate, Gate.ofInvolutive]
      rw [Gate.ofPerm_apply, ket_apply]; rfl
    · rw [Finset.sum_eq_single x]
      · simp
      · intro z _ hz; simp [hz]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hmct, bitToQuditIsometry_ket, ← LayeredCircuit.eval_eq_unitaryEquiv]
  unfold ququartMCTCircuit
  set tree := buildMCTTree (c + 1) c 0 hc (by omega)
  set tgt : Fin (c + 1) := ⟨c, Nat.lt_succ_self c⟩
  have hne : tree.root ≠ tgt := fun h ↦ by
    have h1 := tree.root_mem; have := congrArg Fin.val h; simp [tgt] at this; omega
  simp only [LayeredCircuit.eval_append, LayeredCircuit.eval_cons, LayeredCircuit.eval_nil]
  have hbin : ∀ i : Fin (c + 1), 0 ≤ i.val → i.val < 0 + c →
      (embedBits (by omega : 2 ≤ 4) x i).val < 2 := by
    intro i _ _; cases hxi : x i <;> simp [hxi]
  obtain ⟨y, hy_eval, hy_out, hy_root⟩ := tree.spec (embedBits (by omega : 2 ≤ 4) x) hbin
  rw [hy_eval]
  have hytgt : y tgt = embedBits (by omega : 2 ≤ 4) x tgt :=
    hy_out tgt (Or.inr (by simp [tgt]))
  have hytgt_lt2 : (y tgt).val < 2 := by
    rw [hytgt]; cases hxt : x tgt <;> simp [hxt]
  rw [eval_layer2_mctTarget_ket tree.active tree.root tgt hne y hytgt_lt2]
  have hdisj_tgt : Disjoint (LayeredCircuit.wireSet tree.circuit)
      (Layer.singleton (PlacedElemGate.mk1 (.pauliX (by omega : 2 ≤ 4))
        (ElemGate.arity_pauliX _) tgt)).wireSet := by
    rw [Layer.wireSet_singleton, PlacedElemGate.wireSet_mk1, Finset.disjoint_singleton_right]
    intro hwC
    have := tree.wires_in tgt hwC
    simp [tgt] at this
  have hcond_iff : (y tree.root).val = tree.active.val ↔ ∀ i : Fin c, x i.castSucc = true := by
    rw [hy_root]
    constructor
    · intro h i
      have hi := h i.castSucc (Nat.zero_le _) (by simp)
      cases hxi : x i.castSucc <;> simp [hxi] at hi ⊢
    · intro h i _ hi
      have hxi := h ⟨i.val, by omega⟩
      have hcast : (⟨i.val, by omega⟩ : Fin c).castSucc = i := Fin.ext rfl
      rw [hcast] at hxi
      simp [hxi]
  by_cases hall : ∀ i : Fin c, x i.castSucc = true
  · have hyr : (y tree.root).val = tree.active.val := hcond_iff.mpr hall
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hyr h]
    let Xtgt : Layer 4 (c + 1) :=
      Layer.singleton (PlacedElemGate.mk1 (.pauliX (by omega)) (ElemGate.arity_pauliX _) tgt)
    rw [← eval_layer1_pauliX_ket (by omega : 2 ≤ 4) tgt y, ← hy_eval]
    have hcomm := LayeredCircuit.matrix_comm_layer_of_disjoint tree.circuit Xtgt hdisj_tgt
    have hcomm_inv : LayeredCircuit.matrix tree.circuit.inverse * Xtgt.matrix =
        Xtgt.matrix * LayeredCircuit.matrix tree.circuit.inverse := by
      rw [LayeredCircuit.matrix_inverse]
      calc (LayeredCircuit.matrix tree.circuit)⁻¹ * Xtgt.matrix
          = (LayeredCircuit.matrix tree.circuit)⁻¹ *
              (Xtgt.matrix * LayeredCircuit.matrix tree.circuit) *
              (LayeredCircuit.matrix tree.circuit)⁻¹ := by simp [mul_assoc]
        _ = (LayeredCircuit.matrix tree.circuit)⁻¹ *
              (LayeredCircuit.matrix tree.circuit * Xtgt.matrix) *
              (LayeredCircuit.matrix tree.circuit)⁻¹ := by rw [hcomm]
        _ = Xtgt.matrix * (LayeredCircuit.matrix tree.circuit)⁻¹ := by simp
    rw [LayeredCircuit.eval_eq_unitaryEquiv, Layer.eval_eq_unitaryEquiv,
      LayeredCircuit.eval_eq_unitaryEquiv, ← unitaryEquiv_mul, hcomm_inv, unitaryEquiv_mul,
      ← unitaryEquiv_mul, LayeredCircuit.matrix_inverse, ← unitaryEquiv_mul, mul_assoc,
      inv_mul_cancel, mul_one, ← Layer.eval_eq_unitaryEquiv,
      eval_layer1_pauliX_ket (by omega : 2 ≤ 4) tgt]
    congr 1; funext j
    by_cases hj : j = tgt
    · subst hj
      simp [Function.update_self, mctFun, hall, embedBits_coord, tgt]
    · simp [Function.update_of_ne hj, mctFun, embedBits_coord, tgt]
  · have hyr : (y tree.root).val ≠ tree.active.val := mt hcond_iff.mp hall
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hyr, Function.update_eq_self, ← hy_eval,
      LayeredCircuit.eval_eq_unitaryEquiv, LayeredCircuit.eval_eq_unitaryEquiv,
      ← unitaryEquiv_mul, LayeredCircuit.matrix_inverse, inv_mul_cancel, unitaryEquiv_one]
    congr 1; funext j
    by_cases hj : j = tgt
    · subst hj
      simp [mctFun, hall, embedBits_coord, tgt]
    · simp [mctFun, Function.update_of_ne hj, embedBits_coord, tgt]

/-- Explicit ket action of `ququartMCTCircuit c hc` on any `(c + 1)`-qubit computational basis
state. -/
theorem ququartMCT_eval_ket (c : ℕ) (hc : 1 ≤ c) (x : Fin (c + 1) → Bool) :
    (ququartMCTCircuit c hc).eval (ket (embedBits (by omega : 2 ≤ 4) x)) =
      ket (embedBits (by omega : 2 ≤ 4) (mctFun c x)) := by
  have h := (realizesQubitUnitary_iff_ket (by omega : 2 ≤ 4) _ _).mp
    (ququartMCT_realizes_mct c hc) x
  have hmct : unitaryEquiv (mctGate c) (ket x) = ket (mctFun c x) := by
    ext y
    rw [unitaryEquiv_apply, mulVec, dotProduct, ket_apply]
    trans ∑ z : Fin (c + 1) → Bool,
        (if y = mctFun c z then (1 : ℂ) else 0) * (if z = x then 1 else 0)
    · refine Finset.sum_congr rfl fun z _ ↦ ?_
      dsimp only [mctGate, Gate.ofInvolutive]
      rw [Gate.ofPerm_apply, ket_apply]; rfl
    · rw [Finset.sum_eq_single x]
      · simp
      · intro z _ hz; simp [hz]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [LayeredCircuit.eval_eq_unitaryEquiv, h, hmct, bitToQuditIsometry_ket]

/-- Exact gate count of `ququartMCTCircuit c hc`: `2 * c - 1` (`= 2 * n - 3` where `n = c + 1`;
§2.3, line 295). -/
theorem ququartMCT_gateCount (c : ℕ) (hc : 1 ≤ c) :
    (ququartMCTCircuit c hc).gateCount = 2 * c - 1 := by
  unfold ququartMCTCircuit
  simp only [LayeredCircuit.gateCount_append, LayeredCircuit.gateCount_inverse,
    LayeredCircuit.gateCount_cons, LayeredCircuit.gateCount_nil, gateCount_layer2]
  have h1 := (buildMCTTree (c + 1) c 0 hc (by omega)).gateCount_eq
  omega

/-- Logarithmic parallel depth of `ququartMCTCircuit c hc`: `≤ 4 * Nat.log 2 c + 1` (§2.3). -/
theorem ququartMCT_depth_le (c : ℕ) (hc : 1 ≤ c) :
    (ququartMCTCircuit c hc).depth ≤ 4 * Nat.log 2 c + 1 := by
  unfold ququartMCTCircuit
  simp only [LayeredCircuit.depth_append, LayeredCircuit.depth_inverse,
    LayeredCircuit.depth_cons, LayeredCircuit.depth_nil]
  have h1 := (buildMCTTree (c + 1) c 0 hc (by omega)).depth_le
  omega

/-- `ququartMCTCircuit` uses zero T gates. -/
theorem ququartMCT_tGateCount (c : ℕ) (hc : 1 ≤ c) :
    (ququartMCTCircuit c hc).tGateCount = 0 := by
  unfold ququartMCTCircuit
  simp only [LayeredCircuit.tGateCount_append, LayeredCircuit.tGateCount_inverse,
    LayeredCircuit.tGateCount_cons, LayeredCircuit.tGateCount_nil, tGateCount_layer2,
    mctTargetGate_isTGate]
  have h1 := (buildMCTTree (c + 1) c 0 hc (by omega)).tGateCount_eq
  simp [h1]

/-- `ququartMCTCircuit` uses zero binary CNOT gates (all `2 * c - 1` gates are generalized ternary
or quaternary CNOT gates). -/
theorem ququartMCT_cnotCount (c : ℕ) (hc : 1 ≤ c) :
    (ququartMCTCircuit c hc).cnotCount = 0 := by
  unfold ququartMCTCircuit
  simp only [LayeredCircuit.cnotCount_append, LayeredCircuit.cnotCount_inverse,
    LayeredCircuit.cnotCount_cons, LayeredCircuit.cnotCount_nil, cnotCount_layer2,
    mctTargetGate_isCNOT]
  have h1 := (buildMCTTree (c + 1) c 0 hc (by omega)).cnotCount_eq
  simp [h1]

/-- Concrete 8-qubit Toffoli specialization (`c = 7`, `n = 8`, Fig. 4 / `main.tex:284-295`):
13 generalized CNOT gates, depth ≤ 9 (actually 9), 0 ancillae, 0 T gates. -/
theorem ququartMCT_eight_qubit_summary :
    (ququartMCTCircuit 7 (by omega)).gateCount = 13 ∧
    (ququartMCTCircuit 7 (by omega)).depth ≤ 9 ∧
    (ququartMCTCircuit 7 (by omega)).tGateCount = 0 := by
  refine ⟨?_, ?_, ququartMCT_tGateCount 7 (by omega)⟩
  · simpa using ququartMCT_gateCount 7 (by omega)
  · have h := ququartMCT_depth_le 7 (by omega)
    have hlog : Nat.log 2 7 = 2 := by decide
    omega

/-! ### 7. Formalization Note Witness: Quaternary Gate Parity Lower Bound -/

/-- A ququart state lies in the qutrit subspace if every coordinate is strictly less than `3`. -/
def InQutritSubspace {n : ℕ} (x : Fin n → Fin 4) : Prop :=
  ∀ i : Fin n, (x i).val < 3

/-- Action of a reversible elementary ququart gate on basis states (`Fin n → Fin 4`). -/
def ElemGate.isReversible : ElemGate 4 → Bool
  | .hadamard _ | .phaseT _ | .phaseTDag _ => false
  | _ => true

/-- Classical basis-state action of a reversible placed ququart gate. -/
noncomputable def PlacedElemGate.perm4 {n : ℕ} (g : PlacedElemGate 4 n) :
    Equiv.Perm (Fin n → Fin 4) :=
  match g with
  | ⟨.pauliX hd, w⟩ => liftPerm w (pauliXPerm hd)
  | ⟨.binaryCNOT hd, w⟩ => liftPerm w (binaryCNOTPerm hd)
  | ⟨.ternaryCNOT hd ctrl op, w⟩ => liftPerm w (ternaryCNOTPerm hd ctrl op)
  | ⟨.quaternaryCNOT hd ctrl op, w⟩ => liftPerm w (quaternaryCNOTPerm hd ctrl op)
  | ⟨.hadamard _, _⟩ => 1
  | ⟨.phaseT _, _⟩ => 1
  | ⟨.phaseTDag _, _⟩ => 1

/-- Every non-quaternary reversible gate preserves the qutrit subspace `{0, 1, 2}^n`. -/
theorem PlacedElemGate.perm4_preserves_qutrit {n : ℕ} (g : PlacedElemGate 4 n)
    (hnonq : g.gate.isQuaternaryCNOT = false) (x : Fin n → Fin 4) :
    InQutritSubspace (g.perm4 x) ↔ InQutritSubspace x := by
  have h1 : ∀ (g' : PlacedElemGate 4 n), g'.gate.isQuaternaryCNOT = false →
      ∀ z, InQutritSubspace z → InQutritSubspace (g'.perm4 z) := by
    rintro ⟨gate, w⟩ hnq z hz i
    cases gate with
    | hadamard _ | phaseT _ | phaseTDag _ => exact hz i
    | pauliX hd =>
      let w' : Fin 1 ↪ Fin n := w
      by_cases hi : ∃ l, w' l = i
      · obtain ⟨l, rfl⟩ := hi
        change (liftPerm w' (pauliXPerm hd) z (w' l)).val < 3
        rw [liftPerm_apply_wire, pauliXPerm_apply, Function.comp_apply, flip01Perm_apply]
        have hzl := hz (w' l)
        split_ifs <;> first | exact hzl | simp
      · change (liftPerm w' (pauliXPerm hd) z i).val < 3
        rw [liftPerm_apply_of_not _ _ _ hi]; exact hz i
    | binaryCNOT hd =>
      let w' : Fin 2 ↪ Fin n := w
      by_cases hi : ∃ l, w' l = i
      · obtain ⟨l, rfl⟩ := hi
        change (liftPerm w' (binaryCNOTPerm hd) z (w' l)).val < 3
        rw [liftPerm_apply_wire, binaryCNOTPerm_eq]
        have hzl := hz (w' l)
        fin_cases l
        · change ((ctrlPerm2 1 (flip01Perm hd)) (z ∘ w') 0).val < 3
          simpa [ctrlPerm2_apply_zero] using hzl
        · change ((ctrlPerm2 1 (flip01Perm hd)) (z ∘ w') 1).val < 3
          rw [ctrlPerm2_apply_one, Function.comp_apply, Function.comp_apply]
          split_ifs
          · rw [flip01Perm_apply]; split_ifs <;> first | exact hzl | simp
          · exact hzl
      · change (liftPerm w' (binaryCNOTPerm hd) z i).val < 3
        rw [liftPerm_apply_of_not _ _ _ hi]; exact hz i
    | ternaryCNOT hd ctrl op =>
      let w' : Fin 2 ↪ Fin n := w
      by_cases hi : ∃ l, w' l = i
      · obtain ⟨l, rfl⟩ := hi
        change (liftPerm w' (ternaryCNOTPerm hd ctrl op) z (w' l)).val < 3
        rw [liftPerm_apply_wire, ternaryCNOTPerm_eq]
        have hzl := hz (w' l)
        fin_cases l
        · change ((ctrlPerm2 ctrl.val (op.toPerm hd)) (z ∘ w') 0).val < 3
          simpa [ctrlPerm2_apply_zero] using hzl
        · change ((ctrlPerm2 ctrl.val (op.toPerm hd)) (z ∘ w') 1).val < 3
          have hzl1 : (z (w' 1)).val < 3 := by simpa using hzl
          rw [ctrlPerm2_apply_one, Function.comp_apply, Function.comp_apply, TernaryOp.toPerm_apply]
          split_ifs with heq
          · exact TernaryOp.apply_lt_three hd op hzl1
          · exact hzl1
      · change (liftPerm w' (ternaryCNOTPerm hd ctrl op) z i).val < 3
        rw [liftPerm_apply_of_not _ _ _ hi]; exact hz i
    | quaternaryCNOT _ _ _ => simp at hnq
  have hinv_perm : g.inverse.perm4 = (g.perm4)⁻¹ := by
    cases g with
    | mk gate w =>
      cases gate with
      | hadamard hd =>
        let w' : Fin 1 ↪ Fin n := w
        change (PlacedElemGate.mk (.hadamard hd) w').inverse.perm4 = _
        rw [PlacedElemGate.inverse_hadamard]; simp [PlacedElemGate.perm4]
      | phaseT hd =>
        let w' : Fin 1 ↪ Fin n := w
        change (PlacedElemGate.mk (.phaseT hd) w').inverse.perm4 = _
        rw [PlacedElemGate.inverse_phaseT]; simp [PlacedElemGate.perm4]
      | phaseTDag hd =>
        let w' : Fin 1 ↪ Fin n := w
        change (PlacedElemGate.mk (.phaseTDag hd) w').inverse.perm4 = _
        rw [PlacedElemGate.inverse_phaseTDag]; simp [PlacedElemGate.perm4]
      | pauliX hd =>
        let w' : Fin 1 ↪ Fin n := w
        change (PlacedElemGate.mk (.pauliX hd) w').inverse.perm4 = (liftPerm w' (pauliXPerm hd))⁻¹
        rw [PlacedElemGate.inverse_pauliX]
        change liftPerm w' (pauliXPerm hd) = (liftPerm w' (pauliXPerm hd))⁻¹
        rw [liftPerm_inv, pauliXPerm_inv]
      | binaryCNOT hd =>
        let w' : Fin 2 ↪ Fin n := w
        change (PlacedElemGate.mk (.binaryCNOT hd) w').inverse.perm4 =
          (liftPerm w' (binaryCNOTPerm hd))⁻¹
        rw [PlacedElemGate.inverse_binaryCNOT]
        change liftPerm w' (binaryCNOTPerm hd) = (liftPerm w' (binaryCNOTPerm hd))⁻¹
        rw [liftPerm_inv, binaryCNOTPerm_inv]
      | ternaryCNOT hd ctrl op =>
        let w' : Fin 2 ↪ Fin n := w
        change (PlacedElemGate.mk (.ternaryCNOT hd ctrl op) w').inverse.perm4 =
          (liftPerm w' (ternaryCNOTPerm hd ctrl op))⁻¹
        rw [PlacedElemGate.inverse_ternaryCNOT]
        change liftPerm w' (ternaryCNOTPerm hd ctrl op.inv) =
          (liftPerm w' (ternaryCNOTPerm hd ctrl op))⁻¹
        rw [liftPerm_inv, ternaryCNOTPerm_inv]
      | quaternaryCNOT hd ctrl op =>
        let w' : Fin 2 ↪ Fin n := w
        change (PlacedElemGate.mk (.quaternaryCNOT hd ctrl op) w').inverse.perm4 =
          (liftPerm w' (quaternaryCNOTPerm hd ctrl op))⁻¹
        rw [PlacedElemGate.inverse_quaternaryCNOT]
        change liftPerm w' (quaternaryCNOTPerm hd ctrl op.inv) =
          (liftPerm w' (quaternaryCNOTPerm hd ctrl op))⁻¹
        rw [liftPerm_inv, quaternaryCNOTPerm_inv]
  constructor
  · intro hy
    have hinv : g.inverse.perm4 (g.perm4 x) = x := by
      rw [hinv_perm]; exact g.perm4.symm_apply_apply x
    rw [← hinv]
    exact h1 g.inverse (by simpa [PlacedElemGate.gate_inverse] using hnonq) (g.perm4 x) hy
  · exact h1 g hnonq x

/-- Sequential state execution of a list of reversible ququart gates. -/
noncomputable def execPermList {n : ℕ} : List (PlacedElemGate 4 n) → (Fin n → Fin 4) → Fin n → Fin 4
  | [], x => x
  | g :: gs, x => execPermList gs (g.perm4 x)

private theorem exists_quaternary_of_enter_leave {n : ℕ} (gs : List (PlacedElemGate 4 n))
    (x : Fin n → Fin 4) (hin : InQutritSubspace x) (hout : ¬InQutritSubspace (execPermList gs x)) :
    1 ≤ gs.countP (fun g ↦ g.gate.isQuaternaryCNOT) := by
  induction gs generalizing x with
  | nil => exact absurd hin hout
  | cons g gs ih =>
    simp only [List.countP_cons]
    by_cases hq : g.gate.isQuaternaryCNOT = true
    · simp [hq]
    · simp only [hq]
      have hnq : g.gate.isQuaternaryCNOT = false := Bool.eq_false_iff.mpr hq
      have hnext : InQutritSubspace (g.perm4 x) :=
        (g.perm4_preserves_qutrit hnq x).mpr hin
      have hrec := ih (g.perm4 x) hnext hout
      omega

private theorem exists_quaternary_of_leave_enter {n : ℕ} (gs : List (PlacedElemGate 4 n))
    (x : Fin n → Fin 4) (hout : ¬InQutritSubspace x) (hin : InQutritSubspace (execPermList gs x)) :
    1 ≤ gs.countP (fun g ↦ g.gate.isQuaternaryCNOT) := by
  induction gs generalizing x with
  | nil => exact absurd hin hout
  | cons g gs ih =>
    simp only [List.countP_cons]
    by_cases hq : g.gate.isQuaternaryCNOT = true
    · simp [hq]
    · simp only [hq]
      have hnq : g.gate.isQuaternaryCNOT = false := Bool.eq_false_iff.mpr hq
      have hnext : ¬InQutritSubspace (g.perm4 x) :=
        fun h ↦ hout ((g.perm4_preserves_qutrit hnq x).mp h)
      have hrec := ih (g.perm4 x) hnext hin
      omega

/-- **Quaternary gate count lower bound (Formalization Note on `main.tex:295`)**: any reversible
ququart gate sequence that begins and ends in the qutrit/binary subspace `{0, 1, 2}^n` yet visits
an intermediate state inhabiting level `|3⟩` must contain at least **2** quaternary CNOT gates.
In particular, at `n = 5`, no circuit genuinely using level `|3⟩` can have `n - 4 = 1` quaternary
CNOT gate. -/
theorem quaternaryCNOTCount_ge_two_of_visits_level_three {n : ℕ}
    (gs₁ gs₂ : List (PlacedElemGate 4 n)) (x : Fin n → Fin 4)
    (hstart : InQutritSubspace x)
    (hmid : ¬InQutritSubspace (execPermList gs₁ x))
    (hend : InQutritSubspace (execPermList (gs₁ ++ gs₂) x)) :
    2 ≤ (gs₁ ++ gs₂).countP (fun g ↦ g.gate.isQuaternaryCNOT) := by
  have hexec : ∀ (a b : List (PlacedElemGate 4 n)) (z : Fin n → Fin 4),
      execPermList (a ++ b) z = execPermList b (execPermList a z) := by
    intro a; induction a with
    | nil => intro _ _; rfl
    | cons g a ih => intro b z; exact ih b (g.perm4 z)
  rw [hexec] at hend
  rw [List.countP_append]
  have h1 := exists_quaternary_of_enter_leave gs₁ x hstart hmid
  have h2 := exists_quaternary_of_leave_enter gs₂ (execPermList gs₁ x) hmid hend
  omega

/-- Non-vacuity and sharpness witness for `quaternaryCNOTCount_ge_two_of_visits_level_three`:
on `n ≥ 2` ququarts (in particular `n = 5`), there exists an explicit 2-gate sequence starting and
ending in `{0, 1, 2}^n` that visits level `|3⟩` at step `k = 1` and uses exactly `2` quaternary
CNOT gates. -/
theorem quaternaryCNOTCount_ge_two_witness {n : ℕ} (hn : 2 ≤ n) :
    ∃ (gs : List (PlacedElemGate 4 n)) (x : Fin n → Fin 4),
      InQutritSubspace x ∧
      InQutritSubspace (execPermList gs x) ∧
      (∃ k : ℕ, k ≤ gs.length ∧ ¬InQutritSubspace (execPermList (gs.take k) x)) ∧
      gs.countP (fun g ↦ g.gate.isQuaternaryCNOT) = 2 := by
  let w : Fin 2 ↪ Fin n :=
    ⟨fun i ↦ if i.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩, by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp at hab ⊢⟩
  let g₁ : PlacedElemGate 4 n := ⟨.quaternaryCNOT (by omega) ⟨2, by omega⟩ .addOne, w⟩
  let g₂ : PlacedElemGate 4 n := ⟨.quaternaryCNOT (by omega) ⟨2, by omega⟩ .subOne, w⟩
  let x : Fin n → Fin 4 := fun _ ↦ ⟨2, by omega⟩
  refine ⟨[g₁, g₂], x, fun _ ↦ by simp [x], ?_, ⟨1, by simp, ?_⟩, ?_⟩
  · have hstep : execPermList [g₁, g₂] x = x := by
      change g₂.perm4 (g₁.perm4 x) = x
      change liftPerm w (quaternaryCNOTPerm (by omega) ⟨2, by omega⟩ .subOne)
          (liftPerm w (quaternaryCNOTPerm (by omega) ⟨2, by omega⟩ .addOne) x) = x
      rw [← Equiv.Perm.mul_apply, ← liftPerm_mul,
        show quaternaryCNOTPerm (by omega : 4 ≤ 4) ⟨2, by omega⟩ .subOne =
          (quaternaryCNOTPerm (by omega : 4 ≤ 4) ⟨2, by omega⟩ .addOne)⁻¹ from
            (quaternaryCNOTPerm_inv (by omega) ⟨2, by omega⟩ .addOne).symm,
        inv_mul_cancel, liftPerm_one, Equiv.Perm.one_apply]
    rw [hstep]
    intro _; simp [x]
  · intro hmid
    have h1 := hmid (w 1)
    change (liftPerm w (quaternaryCNOTPerm (by omega) ⟨2, by omega⟩ .addOne) x (w 1)).val < 3 at h1
    rw [liftPerm_apply_wire, quaternaryCNOTPerm_eq, ctrlPerm2_apply_one] at h1
    simp only [Function.comp_apply, x, ↓reduceIte, QuaternaryOp.toPerm_apply] at h1
    rw [QuaternaryOp.apply_addOne_of_lt (by omega) (by simp)] at h1
    norm_num at h1
  · simp only [List.countP_cons, List.countP_nil, g₁, g₂, ElemGate.isQuat_quaternary, ↓reduceIte]

end Papers.arxiv_2304_03050

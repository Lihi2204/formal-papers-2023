module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Li, Hanxiang Shen, Weiguo Gao,
   Yingzhou Li, "Resource Efficient Boolean Function Solver on Quantum Computer",
   arXiv:2310.05013 (v3), https://arxiv.org/abs/2310.05013, DOI:
   https://doi.org/10.22331/q-2024-10-10-1500. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_05013.WCycleOracle

import Mathlib.Tactic.FinCases

/-!
# W-Cycle Circuit Examples, Non-Commutativity, and Empty-Queue Padding Erratum

Formalization of the concrete W-cycle circuit diagram expansions (Figures 7–10), the subcircuit
non-commutativity witness, and the empty-queue `f(x) ≡ 0` padding counterexample from Section 3.2
of `arXiv:2310.05013v3` under standard Lean axioms.

## Main declarations

- **Circuit diagram expansions**: `uCircuit_one_four`, `uCircuit_succ_four`, `wCycleOracle_four`,
  `fig10_wCycleOracle_two_three`, `fig10_wCycleOracle_two_three_block_count`.
- **Non-commutativity witness**: `uCircuit_noncomm_witness`.
- **Empty-queue padding erratum**: `emptyPaddingOracle`, `emptyPaddingOracle_def`,
  `emptyPadding_counterexample`.

## Source correspondence

From `main.tex` (`main.tex:761-840`) and `myCircuits.tex:74-125`:
- Figure 7 (`\label{fig:level-1-V-shape}`, `\qcExampleRecursiveLevelOne`): `uCircuit_one_four`.
- Figure 8 (`\label{fig:level-k-V-shape}`, `\qcExampleRecursiveLevelK`): `uCircuit_succ_four`.
- Figure 9 (`\label{fig:V-shape-circuit}`, `\qcExampleRecursiveCircuit`): `wCycleOracle_four`.
- Figure 10 (`\label{fig:level-2-oracle-example}`, `\qcExampleRecursiveLevelTwoExample`):
  `fig10_wCycleOracle_two_three`, `fig10_wCycleOracle_two_three_block_count`.
- Non-commutativity remark (`main.tex:785-787`): `uCircuit_noncomm_witness`.
-/

public section

namespace Papers.arxiv_2310_05013

open QuantumInformation

/-! ### Recursive Circuit Expansions, Non-Commutativity, and Empty-Padding Counterexample -/

/-- Explicit gate-block expansion of `uCircuit n m 1 4 hm (f₁ :: f₂ :: f₃ :: rest)` into
`funcCtrlNotGates` and `ancillaPrefixMCX`. -/
theorem uCircuit_one_four {n m : ℕ} (hm : 4 ≤ m) (f₁ f₂ f₃ : MvPolynomial (Fin n) (ZMod 2))
    (rest : List (MvPolynomial (Fin n) (ZMod 2))) :
    uCircuit n m 1 4 hm (f₁ :: f₂ :: f₃ :: rest) =
      funcCtrlNotGates n m f₁ ⟨2, by omega⟩ ++
      funcCtrlNotGates n m f₂ ⟨1, by omega⟩ ++
      funcCtrlNotGates n m f₃ ⟨0, by omega⟩ ++
      [ancillaPrefixMCX n m 4 (by omega) hm] ++
      funcCtrlNotGates n m f₃ ⟨0, by omega⟩ ++
      funcCtrlNotGates n m f₂ ⟨1, by omega⟩ ++
      funcCtrlNotGates n m f₁ ⟨2, by omega⟩ := by
  rw [uCircuit_def, uCircuitBuild_rec n m 1 4 (by omega) (by omega) (by omega) hm]
  simp [threadBlocks_succ, threadBlocks_zero, List.append_assoc]

/-- Explicit recursive subcircuit expansion of `uCircuit n m ℓ 4 hm eqs` for `2 ≤ ℓ ≤ 4`. -/
theorem uCircuit_succ_four {n m ℓ : ℕ} (hℓ2 : 2 ≤ ℓ) (hℓ4 : ℓ ≤ 4) (hm : 4 ≤ m)
    (eqs : List (MvPolynomial (Fin n) (ZMod 2))) :
    let u3 := uCircuitBuild n m (ℓ - 1) 3 (by omega) eqs
    let u2 := uCircuitBuild n m (ℓ - 1) 2 (by omega) u3.2
    let u1 := uCircuitBuild n m (ℓ - 1) 1 (by omega) u2.2
    uCircuit n m ℓ 4 hm eqs =
      u3.1 ++ u2.1 ++ u1.1 ++ [ancillaPrefixMCX n m 4 (by omega) hm] ++ u1.1 ++ u2.1 ++ u3.1 := by
  rw [uCircuit_def, uCircuitBuild_rec n m ℓ 4 (by omega) (by omega) hℓ4 hm eqs]
  simp [threadBlocks_succ, threadBlocks_zero, List.append_assoc]

/-- Explicit recursive subcircuit expansion of `wCycleOracle n 4 ℓ eqs` on four ancilla
qubits for `1 ≤ ℓ`. -/
theorem wCycleOracle_four {n ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (eqs : List (MvPolynomial (Fin n) (ZMod 2))) :
    let u4 := uCircuitBuild n 4 (ℓ - 1) 4 (by omega) eqs
    let u3 := uCircuitBuild n 4 (ℓ - 1) 3 (by omega) u4.2
    let u2 := uCircuitBuild n 4 (ℓ - 1) 2 (by omega) u3.2
    let u1 := uCircuitBuild n 4 (ℓ - 1) 1 (by omega) u2.2
    wCycleOracle n 4 ℓ eqs =
      u4.1 ++ u3.1 ++ u2.1 ++ u1.1 ++ [allAncillaMCZ n 4] ++ u1.1 ++ u2.1 ++ u3.1 ++ u4.1 := by
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
  rw [wCycleOracle_def, wCycleOracleBuild_succ]
  simp [threadBlocks_succ, threadBlocks_zero, List.append_assoc]

/-- Exact gate-block expansion of the level-`2` W-cycle oracle on `m = 3` ancilla qubits for
four equations `[f₁, f₂, f₃, f₄]`. -/
theorem fig10_wCycleOracle_two_three {n : ℕ}
    (f₁ f₂ f₃ f₄ : MvPolynomial (Fin n) (ZMod 2)) :
    let fn1 := funcCtrlNotGates n 3 f₁ 1
    let fn2 := funcCtrlNotGates n 3 f₂ 0
    let fn3 := funcCtrlNotGates n 3 f₃ 0
    let fn4 := funcCtrlNotGates n 3 f₄ 0
    let mcx3 := ancillaPrefixMCX n 3 3 (by decide) (by decide)
    let mcx2 := ancillaPrefixMCX n 3 2 (by decide) (by decide)
    let mcz3 := allAncillaMCZ n 3
    let u3 := fn1 ++ fn2 ++ [mcx3] ++ fn2 ++ fn1
    let u2 := fn3 ++ [mcx2] ++ fn3
    let u1 := fn4
    wCycleOracle n 3 2 [f₁, f₂, f₃, f₄] =
      u3 ++ u2 ++ u1 ++ [mcz3] ++ u1 ++ u2 ++ u3 := by
  have h1 : uCircuitBuild n 3 1 3 (by omega) [f₁, f₂, f₃, f₄] =
      (funcCtrlNotGates n 3 f₁ 1 ++ funcCtrlNotGates n 3 f₂ 0 ++
        [ancillaPrefixMCX n 3 3 (by decide) (by decide)] ++
        funcCtrlNotGates n 3 f₂ 0 ++ funcCtrlNotGates n 3 f₁ 1, [f₃, f₄]) := by
    rw [uCircuitBuild_rec n 3 1 3 (by omega) (by omega) (by omega) (by omega)]
    simp [threadBlocks_succ, threadBlocks_zero, List.append_assoc]
  have h2 : uCircuitBuild n 3 1 2 (by omega) [f₃, f₄] =
      (funcCtrlNotGates n 3 f₃ 0 ++ [ancillaPrefixMCX n 3 2 (by decide) (by decide)] ++
        funcCtrlNotGates n 3 f₃ 0, [f₄]) := by
    rw [uCircuitBuild_rec n 3 1 2 (by omega) (by omega) (by omega) (by omega)]
    simp [threadBlocks_succ, threadBlocks_zero, List.append_assoc]
  have h3 : uCircuitBuild n 3 1 1 (by omega) [f₄] = (funcCtrlNotGates n 3 f₄ 0, []) := by
    rw [uCircuitBuild_succ_one]; simp
  rw [wCycleOracle_def, wCycleOracleBuild_succ]
  simp only [threadBlocks_succ, threadBlocks_zero, List.nil_append, List.append_nil, h1, h2, h3,
    List.append_assoc]

/-- Exact block-count verification for the level-`2`, `m = 3` oracle example:
`wCycleOracleBlocks n 3 2 [f₁, f₂, f₃, f₄]` contains `14` `funcCtrlNot` blocks (matching
`cor_oracledepth_counterexample_2_3`). -/
theorem fig10_wCycleOracle_two_three_block_count {n : ℕ}
    (f₁ f₂ f₃ f₄ : MvPolynomial (Fin n) (ZMod 2)) :
    (wCycleOracleBlocks n 3 2 [f₁, f₂, f₃, f₄]).countP WCycleBlock.isFuncCtrlNot = 14 := by
  rw [wCycleOracleBlocks_count]
  exact cor_oracledepth_counterexample_2_3.1

/-- Non-commutativity witness: `uCircuit n m 1 1` and `uCircuit n m 1 2` do not commute even on a
1-variable, 2-ancilla system. -/
theorem uCircuit_noncomm_witness :
    ∃ (n m : ℕ) (hm : 2 ≤ m) (f₁ f₂ : MvPolynomial (Fin n) (ZMod 2)),
      evalCircuit (uCircuit n m 1 1 (by omega) [f₁] ++ uCircuit n m 1 2 (by omega) [f₂]) ≠
        evalCircuit (uCircuit n m 1 2 (by omega) [f₂] ++ uCircuit n m 1 1 (by omega) [f₁]) := by
  refine ⟨1, 2, le_rfl, MvPolynomial.X 0, MvPolynomial.X 0, ?_⟩
  intro h
  have hv := congrArg (fun E ↦ E (jointKet ![false] ![false, false])) h
  have hf : evalBoolPoly (MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) ![false] = 0 := by
    simp [BooleanFunction.boolEquivZMod2_apply]
  have hu1 : uCircuit 1 2 1 1 (by omega) [MvPolynomial.X 0] =
      funcCtrlNotGates 1 2 (MvPolynomial.X 0) 0 := by
    rw [uCircuit_def, uCircuitBuild_succ_one]; simp
  have hu2 : uCircuit 1 2 1 2 (by omega) [MvPolynomial.X 0] =
      funcCtrlNotGates 1 2 (MvPolynomial.X 0) 0 ++
        [ancillaPrefixMCX 1 2 2 (by decide) (by decide)] ++
        funcCtrlNotGates 1 2 (MvPolynomial.X 0) 0 := by
    rw [uCircuit_def, uCircuitBuild_rec 1 2 1 2 (by omega) (by omega) (by omega) (by omega)]
    simp [threadBlocks_succ, threadBlocks_zero]
  have hL :
      evalCircuit (uCircuit 1 2 1 1 (by omega) [MvPolynomial.X 0] ++
          uCircuit 1 2 1 2 (by omega) [MvPolynomial.X 0])
          (jointKet ![false] ![false, false]) =
        jointKet ![false] ![true, false] := by
    rw [evalCircuit_append_apply, hu1, hu2, funcCtrlNotGates_jointKet,
      ite_eq_left_iff.mpr fun hc ↦ absurd hf hc,
      evalCircuit_append_apply, evalCircuit_append_apply, funcCtrlNotGates_jointKet,
      ite_eq_left_iff.mpr fun hc ↦ absurd hf hc, bitFlip_bitFlip,
      evalCircuit_singleton, ancillaPrefixMCX_eval_jointKet]
    have hfalse0 :
        ¬ ∀ i : Fin 2, (i : ℕ) < 2 - 1 → (![false, false] : Fin 2 → Bool) i = true := by
      intro h0; exact Bool.false_ne_true (h0 0 (by decide))
    rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hfalse0, funcCtrlNotGates_jointKet,
      ite_eq_left_iff.mpr fun hc ↦ absurd hf hc]
    congr 1; decide
  have hR :
      evalCircuit (uCircuit 1 2 1 2 (by omega) [MvPolynomial.X 0] ++
          uCircuit 1 2 1 1 (by omega) [MvPolynomial.X 0])
          (jointKet ![false] ![false, false]) =
        jointKet ![false] ![true, true] := by
    rw [evalCircuit_append_apply]
    have h2 := uCircuit_jointKet 1 2 1 2 (by omega) (by omega) [MvPolynomial.X 0] ![false]
      ![false, false] (fun i _ ↦ by fin_cases i <;> rfl)
    have hsat : ∀ f ∈ [MvPolynomial.X 0].take (uCapacity 1 2), evalBoolPoly f ![false] = 0 := by
      simp [hf]
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd hsat hn] at h2
    rw [h2, hu1, funcCtrlNotGates_jointKet, ite_eq_left_iff.mpr fun hc ↦ absurd hf hc]
    congr 1; decide
  rw [hL, hR] at hv
  have hc := congrArg (fun v : QubitSpace (1 + 2) ↦
    v.ofLp (Fin.append ![false] ![true, false])) hv
  simp [jointKet_apply] at hc
  have hne : (Fin.append ![false] ![true, false] : Fin 3 → Bool) ≠
      Fin.append ![false] ![true, true] := by decide
  simp [hne] at hc

/-- Faulty 2-ancilla level-1 oracle where an empty-queue `f(x) ≡ 0` pop appends no gate (`[]`)
instead of `funcCtrlNotGates n 2 0`. -/
noncomputable def emptyPaddingOracle {n : ℕ} (f₁ : MvPolynomial (Fin n) (ZMod 2)) :
    List (OracleGate (n + 2)) :=
  funcCtrlNotGates n 2 f₁ 0 ++ [allAncillaMCZ n 2] ++ funcCtrlNotGates n 2 f₁ 0

theorem emptyPaddingOracle_def {n : ℕ} (f₁ : MvPolynomial (Fin n) (ZMod 2)) :
    emptyPaddingOracle f₁ =
      funcCtrlNotGates n 2 f₁ 0 ++ [allAncillaMCZ n 2] ++ funcCtrlNotGates n 2 f₁ 0 := by rfl

/-- Counterexample showing that for `f₁ = x₀` on `n = 1` variable and `m = 2` ancillae (capacity
`2`), omitting the `NOT` gate for the empty-queue trivial equation `0 ≡ 0` causes
`emptyPaddingOracle (X 0)` to leave the unique solution `![false]` with phase `+1` instead of the
required `-1` phase produced by `wCycleOracle 1 2 1 [X 0]`. -/
theorem emptyPadding_counterexample :
    let f₁ : MvPolynomial (Fin 1) (ZMod 2) := MvPolynomial.X 0
    let fs : Fin 1 → MvPolynomial (Fin 1) (ZMod 2) := fun _ ↦ f₁
    evalCircuit (wCycleOracle 1 2 1 (List.ofFn fs)) (jointKet ![false] (fun _ ↦ false)) =
        (-1 : ℂ) • jointKet ![false] (fun _ ↦ false) ∧
      evalCircuit (emptyPaddingOracle f₁) (jointKet ![false] (fun _ ↦ false)) =
        (1 : ℂ) • jointKet ![false] (fun _ ↦ false) ∧
      evalCircuit (emptyPaddingOracle f₁) (jointKet ![false] (fun _ ↦ false)) ≠
        evalCircuit (wCycleOracle 1 2 1 (List.ofFn fs)) (jointKet ![false] (fun _ ↦ false)) := by
  intro f₁ fs
  have hsol : ![false] ∈ solutionSet fs := by
    simp [mem_solutionSet_iff, isSystemSolution_iff, fs, f₁,
      BooleanFunction.boolEquivZMod2_apply]
  have hw : evalCircuit (wCycleOracle 1 2 1 (List.ofFn fs)) (jointKet ![false] (fun _ ↦ false)) =
      (-1 : ℂ) • jointKet ![false] (fun _ ↦ false) := by
    rw [wCycleOracle_correct (by omega) (by omega) fs (by rw [oracleCapacity_one]; omega)]
    simp [hsol]
  have hf1 : evalBoolPoly f₁ ![false] = 0 := by
    simp [f₁, BooleanFunction.boolEquivZMod2_apply]
  have hep : evalCircuit (emptyPaddingOracle f₁) (jointKet ![false] (fun _ ↦ false)) =
      (1 : ℂ) • jointKet ![false] (fun _ ↦ false) := by
    rw [emptyPaddingOracle_def, evalCircuit_append_apply, evalCircuit_append_apply,
      funcCtrlNotGates_jointKet, ite_eq_left_iff.mpr fun hc ↦ absurd hf1 hc,
      evalCircuit_singleton, allAncillaMCZ_eval_jointKet]
    have hfalse1 : ¬ ∀ i : Fin 2, bitFlip 0 (fun _ : Fin 2 ↦ false) i = true := by
      intro h; have h1 := h 1; simp [bitFlip_eval] at h1
    simp only [hfalse1, ↓reduceIte, one_smul, funcCtrlNotGates_jointKet, hf1, ↓reduceIte,
      bitFlip_bitFlip]
  refine ⟨hw, hep, ?_⟩
  rw [hw, hep]
  intro h
  have hc := congrArg (fun v : QubitSpace (1 + 2) ↦
    v.ofLp (Fin.append ![false] (fun _ : Fin 2 ↦ false))) h
  simp [jointKet_apply] at hc
  norm_num at hc

end Papers.arxiv_2310_05013

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shang-Wei Lin, Si-Han Chen, Tzu-Fan Wang,
   Yean-Ru Chen, "A Quantum SMT Solver for Bit-Vector Theory", arXiv:2303.09353,
   https://arxiv.org/abs/2303.09353. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09353.SatCircuit
public import Papers.arxiv_2303_09353.TheoryCircuit
public import CslibFrontier.Computability.QueryComplexity.Quantum.Grover
public import Mathlib.Data.FinEnum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Consistency Extractor, Solution Inverter, Reverse Circuit, and Grover Oracle (Sections 3.3–3.5)

This module formalizes the remaining components of the quantum $\mathcal{BV}$ SMT solver from
Sections 3.3–3.5 (and Section 2 / Section 4 Grover amplification) of Lin, Chen, Wang, and Chen,
*"A Quantum SMT Solver for Bit-Vector Theory"* (`arXiv:2303.09353`, `main.tex:522-698`):

* **Section 3.3 Consistency Extractor** (`subsec:Consistency_Extractor`): `CNOT(atom_i, v_{B_i})`
  followed by `X(v_{B_i})`, and **Theorem 4** (`thm:Consistency_Extractor_Correctness`,
  `main.tex:536-539`).
* **Section 3.4 Solution Inverter** (`subsec:solution_inverter`): two `(m + 1)-CNOT` gates
  flanking a `Z` gate on `q_SMT`, and **Theorem 5** (`thm:Solution_Inverter_Correctness`,
  `main.tex:612-616`), together with the superposition `S = S₀ ∪ S₁` phase-flip theorem and
  `CCNOT`-cascade compilation (`mcnotCascade`) and the doubled-space `CZ` variant (`q_addition`).
* **Section 3.5 Reverse Circuit & Full End-to-End Oracle $\Psi$**: complete `BVSMTInstance`
  quantum circuit combining `formulaCircuit`, `bvAtomCircuit`, `allConsistencyExtractors`,
  `solutionInverterMark`, `Z(q_SMT)` (or `CZ(q_addition, q_SMT)`), and the self-inverse reverse
  circuit (`theorem_smt_oracle_correctness`, `theorem_smt_oracle_superposition`,
  `theorem_smt_oracle_doubled_correctness`).
* **Grover Search Amplification**: connects the oracle's exact solution indicator to
  `Cslib.Quantum.run_grover_of_weight` (`theorem_smt_grover_amplification`,
  `theorem_smt_grover_optimal_iterations`, and the doubled-search-space `M / (2N) ≤ 1/2` bound).

## Main definitions

* `Papers.arxiv_2303_09353.consistencyExtractorCircuit`, `allConsistencyExtractors`: Section 3.3
  consistency extractor circuits.
* `Papers.arxiv_2303_09353.solutionInverterMark`, `solutionInverterPhase`,
  `solutionInverterCircuit`: Section 3.4 solution inverter circuits.
* `Papers.arxiv_2303_09353.BVSMTInstance`: a well-formed $\mathcal{BV}$ SMT problem instance
  `(F_B, {atom_i})`.
* `Papers.arxiv_2303_09353.BVSMTInstance.oracleCircuit`, `oracleCircuitDoubled`: complete
  compute–phase–uncompute quantum SMT oracles (Sections 3.1–3.5).

## Main results

* `Papers.arxiv_2303_09353.theorem_consistency_extractor_correctness`: Theorem 4
  (`thm:Consistency_Extractor_Correctness`, `main.tex:536-539`).
* `Papers.arxiv_2303_09353.theorem_solution_inverter_correctness`: Theorem 5
  (`thm:Solution_Inverter_Correctness`, `main.tex:612-616`).
* `Papers.arxiv_2303_09353.theorem_smt_oracle_correctness`: end-to-end phase inversion and
  complete ancilla/input restoration for the full SMT oracle $\Psi$.
* `Papers.arxiv_2303_09353.theorem_smt_grover_amplification`,
  `Papers.arxiv_2303_09353.theorem_smt_grover_optimal_iterations`: Grover amplitude amplification
  and `⌊π / (4θ)⌋ ≤ (π / 4) √(N / M)` iteration bound via `Cslib.Quantum.run_grover_of_weight`.
-/

public section

namespace Papers.arxiv_2303_09353

open Cslib.Quantum

/-! ### Section 3.3: Consistency Extractor and Theorem 4 -/

/-- Single-atom consistency extractor circuit (Section 3.3, `fig:SMT_extract_circuit` (a),
`main.tex:528`): `CNOT` controlled by `atomWire` targeting `vBWire`, followed by `X` on `vBWire`.
-/
noncomputable def consistencyExtractorCircuit {N : ℕ} (atomWire vBWire : Fin N)
    (hne : atomWire ≠ vBWire) : Circuit N :=
  [cnotGate atomWire vBWire hne, xGate vBWire]

/-- `consistencyExtractorCircuit` is self-inverse (uses `CNOT` and `X`). -/
theorem isSelfInverse_consistencyExtractorCircuit {N : ℕ} (atomWire vBWire : Fin N)
    (hne : atomWire ≠ vBWire) :
    IsSelfInverse (consistencyExtractorCircuit atomWire vBWire hne) :=
  isSelfInverse_cons (cnotGate_mul_self _ _ _) (isSelfInverse_xGate _)

/-- Exact computational-basis transition of `consistencyExtractorCircuit`: updates `vBWire` to
`!(x vBWire ^^ x atomWire)` (i.e., `decide (x vBWire = x atomWire)`), leaving all other wires
unchanged. -/
theorem eval_consistencyExtractorCircuit_ket {N : ℕ} (atomWire vBWire : Fin N)
    (hne : atomWire ≠ vBWire) (x : Fin N → Bool) :
    Circuit.eval (consistencyExtractorCircuit atomWire vBWire hne) (ket x) =
      ket (Function.update x vBWire (decide (x vBWire = x atomWire))) := by
  unfold consistencyExtractorCircuit
  simp only [Circuit.eval_cons, Circuit.eval_nil, eval_cnotGate_ket, eval_xGate_ket]
  congr 1
  funext u
  rcases eq_or_ne u vBWire with rfl | hu
  · simp only [Function.update_self]
    cases x u <;> cases x atomWire <;> rfl
  · simp [hu]

/-- **Theorem 4 (Correctness of Consistency Extractor, `thm:Consistency_Extractor_Correctness`,
`main.tex:536-539`)**: After applying `consistencyExtractorCircuit` with control `atomWire` and
target `vBWire` on any basis state `|x⟩`, the output qubit `v'_{B_i}` satisfies
`(v'_{B_i} = 1) ↔ (v_{B_i} = atom_i)`, and every other wire is unchanged. -/
theorem theorem_consistency_extractor_correctness {N : ℕ} (atomWire vBWire : Fin N)
    (hne : atomWire ≠ vBWire) (x : Fin N → Bool) :
    ∃ y : Fin N → Bool,
      Circuit.eval (consistencyExtractorCircuit atomWire vBWire hne) (ket x) = ket y ∧
      (y vBWire = true ↔ x vBWire = x atomWire) ∧
      (∀ u : Fin N, u ≠ vBWire → y u = x u) := by
  refine ⟨Function.update x vBWire (decide (x vBWire = x atomWire)),
    eval_consistencyExtractorCircuit_ket atomWire vBWire hne x, ?_, ?_⟩
  · simp
  · intro u hu
    exact Function.update_of_ne hu _ _

/-- Consistency extractor across all `m` Boolean abstract variables and their corresponding theory
atom wires. -/
noncomputable def allConsistencyExtractors {N m : ℕ} (atomWire vBWire : Fin m ↪ Fin N)
    (hdisj : ∀ i j, atomWire i ≠ vBWire j) : Circuit N :=
  (List.finRange m).flatMap fun i =>
    consistencyExtractorCircuit (atomWire i) (vBWire i) (hdisj i i)

/-- `allConsistencyExtractors` is self-inverse. -/
theorem isSelfInverse_allConsistencyExtractors {N m : ℕ} (atomWire vBWire : Fin m ↪ Fin N)
    (hdisj : ∀ i j, atomWire i ≠ vBWire j) :
    IsSelfInverse (allConsistencyExtractors atomWire vBWire hdisj) :=
  isSelfInverse_flatMap fun _ _ => isSelfInverse_consistencyExtractorCircuit _ _ _

/-- Exact computational-basis transition of `allConsistencyExtractors`: for every `i : Fin m`,
`y (vBWire i) = true ↔ x (vBWire i) = x (atomWire i)`, and every wire outside `vBWire` is
unchanged. -/
theorem eval_allConsistencyExtractors_ket {N m : ℕ} (atomWire vBWire : Fin m ↪ Fin N)
    (hdisj : ∀ i j, atomWire i ≠ vBWire j) (x : Fin N → Bool) :
    ∃ y : Fin N → Bool,
      Circuit.eval (allConsistencyExtractors atomWire vBWire hdisj) (ket x) = ket y ∧
      (∀ i : Fin m, y (vBWire i) = true ↔ x (vBWire i) = x (atomWire i)) ∧
      (∀ u : Fin N, (∀ i : Fin m, u ≠ vBWire i) → y u = x u) := by
  have hgen := eval_finRange_write_ket
    (fun i => consistencyExtractorCircuit (atomWire i) (vBWire i) (hdisj i i))
    vBWire
    (fun i => decide (x (vBWire i) = x (atomWire i)))
    x
    (fun i z hz => by
      rw [eval_consistencyExtractorCircuit_ket,
        hz (vBWire i) (fun j hj h => by
          have := congrArg Fin.val (vBWire.injective h); omega),
        hz (atomWire i) (fun j _ => hdisj i j)])
  obtain ⟨y, hev, hval, hrest⟩ := hgen
  refine ⟨y, hev, fun i => ?_, hrest⟩
  rw [hval i]
  simp

/-! ### Section 3.4: Solution Inverter and Theorem 5 -/

/-- Control-wire embedding of length `m + 1` for the solution inverter's `(m + 1)-CNOT` gate:
`v'_{B_0}, ..., v'_{B_{m-1}}` followed by the SAT formula output `q'_o(F_B)`. -/
@[expose] def inverterControls {N m : ℕ} (vBWire : Fin m ↪ Fin N) (qSat : Fin N)
    (hvs : ∀ i : Fin m, vBWire i ≠ qSat) : Fin (m + 1) ↪ Fin N where
  toFun j :=
    if hj : j.val < m then vBWire ⟨j.val, hj⟩ else qSat
  inj' j₁ j₂ h := by
    by_cases h1 : j₁.val < m <;> by_cases h2 : j₂.val < m
    · simp only [h1, h2, ↓reduceDIte] at h
      have hv := congrArg Fin.val (vBWire.injective h)
      exact Fin.ext hv
    · simp only [h1, h2, ↓reduceDIte] at h
      exact absurd h (hvs _)
    · simp only [h1, h2, ↓reduceDIte] at h
      exact absurd h.symm (hvs _)
    · exact Fin.ext (by omega)

theorem inverterControls_castSucc {N m : ℕ} (vBWire : Fin m ↪ Fin N) (qSat : Fin N)
    (hvs : ∀ i : Fin m, vBWire i ≠ qSat) (i : Fin m) :
    inverterControls vBWire qSat hvs i.castSucc = vBWire i := by
  change (if hj : i.val < m then vBWire ⟨i.val, hj⟩ else qSat) = vBWire i
  simp [i.isLt]

theorem inverterControls_last {N m : ℕ} (vBWire : Fin m ↪ Fin N) (qSat : Fin N)
    (hvs : ∀ i : Fin m, vBWire i ≠ qSat) :
    inverterControls vBWire qSat hvs (Fin.last m) = qSat := by
  change (if hj : m < m then vBWire ⟨m, hj⟩ else qSat) = qSat
  simp

theorem inverterControls_ne {N m : ℕ} (vBWire : Fin m ↪ Fin N) (qSat t : Fin N)
    (hvs : ∀ i : Fin m, vBWire i ≠ qSat)
    (hvt : ∀ i : Fin m, vBWire i ≠ t) (hst : qSat ≠ t) (j : Fin (m + 1)) :
    inverterControls vBWire qSat hvs j ≠ t := by
  change (if hj : j.val < m then vBWire ⟨j.val, hj⟩ else qSat) ≠ t
  split_ifs
  · exact hvt _
  · exact hst

/-- First `(m + 1)-CNOT` gate of the solution inverter (`fig:SMT_extract_circuit` (b),
`main.tex:582, 619`): writes the conjunction of all `m` consistency-extractor outputs `v'_{B_i}`
and `q'_o(F_B)` into `q_SMT`. -/
noncomputable def solutionInverterMark {N m : ℕ} (vBWire : Fin m ↪ Fin N) (qSat qSmt : Fin N)
    (hvs : ∀ i, vBWire i ≠ qSat) (hvSmt : ∀ i, vBWire i ≠ qSmt) (hsSmt : qSat ≠ qSmt) :
    Circuit N :=
  [mcnotGate (inverterControls vBWire qSat hvs) qSmt
    (inverterControls_ne vBWire qSat qSmt hvs hvSmt hsSmt)]

/-- First `(m + 1)-CNOT` followed by `Z` on `q_SMT` (intermediate stage in the proof of
Theorem 5, `main.tex:623`). -/
noncomputable def solutionInverterPhase {N m : ℕ} (vBWire : Fin m ↪ Fin N) (qSat qSmt : Fin N)
    (hvs : ∀ i, vBWire i ≠ qSat) (hvSmt : ∀ i, vBWire i ≠ qSmt) (hsSmt : qSat ≠ qSmt) :
    Circuit N :=
  solutionInverterMark vBWire qSat qSmt hvs hvSmt hsSmt ++ [zGate qSmt]

/-- Complete Solution Inverter circuit (Section 3.4, `fig:SMT_extract_circuit` (b),
`main.tex:582`): two `(m + 1)-CNOT` gates flanking a `Z` gate on `q_SMT`. -/
noncomputable def solutionInverterCircuit {N m : ℕ} (vBWire : Fin m ↪ Fin N) (qSat qSmt : Fin N)
    (hvs : ∀ i, vBWire i ≠ qSat) (hvSmt : ∀ i, vBWire i ≠ qSmt) (hsSmt : qSat ≠ qSmt) :
    Circuit N :=
  solutionInverterMark vBWire qSat qSmt hvs hvSmt hsSmt ++
    [zGate qSmt] ++
    solutionInverterMark vBWire qSat qSmt hvs hvSmt hsSmt

/-- `solutionInverterMark` is self-inverse. -/
theorem isSelfInverse_solutionInverterMark {N m : ℕ} (vBWire : Fin m ↪ Fin N) (qSat qSmt : Fin N)
    (hvs : ∀ i, vBWire i ≠ qSat) (hvSmt : ∀ i, vBWire i ≠ qSmt) (hsSmt : qSat ≠ qSmt) :
    IsSelfInverse (solutionInverterMark vBWire qSat qSmt hvs hvSmt hsSmt) :=
  isSelfInverse_mcnotGate _ _ _

/-- `solutionInverterCircuit` is self-inverse. -/
theorem isSelfInverse_solutionInverterCircuit {N m : ℕ} (vBWire : Fin m ↪ Fin N)
    (qSat qSmt : Fin N) (hvs : ∀ i, vBWire i ≠ qSat) (hvSmt : ∀ i, vBWire i ≠ qSmt)
    (hsSmt : qSat ≠ qSmt) :
    IsSelfInverse (solutionInverterCircuit vBWire qSat qSmt hvs hvSmt hsSmt) :=
  isSelfInverse_append
    (isSelfInverse_append (isSelfInverse_solutionInverterMark _ _ _ _ _ _) (isSelfInverse_zGate _))
    (isSelfInverse_solutionInverterMark _ _ _ _ _ _)

/-- Exact computational-basis transition of `solutionInverterMark`: flips `qSmt` iff `x qSat = true`
and `∀ i, x (vBWire i) = true`. -/
theorem eval_solutionInverterMark_ket {N m : ℕ} (vBWire : Fin m ↪ Fin N) (qSat qSmt : Fin N)
    (hvs : ∀ i, vBWire i ≠ qSat) (hvSmt : ∀ i, vBWire i ≠ qSmt) (hsSmt : qSat ≠ qSmt)
    (x : Fin N → Bool) :
    Circuit.eval (solutionInverterMark vBWire qSat qSmt hvs hvSmt hsSmt) (ket x) =
      ket (Function.update x qSmt
        (x qSmt ^^ decide (x qSat = true ∧ ∀ i : Fin m, x (vBWire i) = true))) := by
  unfold solutionInverterMark
  simp only [Circuit.eval_cons, Circuit.eval_nil, eval_mcnotGate_ket]
  congr 1
  funext u
  rcases eq_or_ne u qSmt with rfl | hu
  · simp only [Function.update_self]
    congr 1
    have hiff : (∀ j : Fin (m + 1), x (inverterControls vBWire qSat hvs j) = true) ↔
        (x qSat = true ∧ ∀ i : Fin m, x (vBWire i) = true) := by
      constructor
      · intro hall
        refine ⟨?_, fun i => ?_⟩
        · simpa [inverterControls_last] using hall (Fin.last m)
        · simpa [inverterControls_castSucc] using hall i.castSucc
      · rintro ⟨hsat, hv⟩ j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · rw [inverterControls_last]; exact hsat
        · rw [inverterControls_castSucc]; exact hv i
    simp only [decide_eq_decide]
    exact hiff
  · simp [hu]

/-- When `m ≥ 2` (so the `(m + 1)-CNOT` has `m + 1 = (m - 2) + 3` controls), `solutionInverterMark`
agrees identically on computational basis states with the `CCNOT`-cascade decomposition
`mcnotCascade` using `m - 1` clean ancillas. -/
theorem eval_solutionInverterMark_eq_mcnotCascade {N k : ℕ}
    (vBWire : Fin (k + 2) ↪ Fin N) (qSat qSmt : Fin N)
    (anc : Fin (k + 1) ↪ Fin N)
    (hvs : ∀ i, vBWire i ≠ qSat) (hvSmt : ∀ i, vBWire i ≠ qSmt) (hsSmt : qSat ≠ qSmt)
    (hva : ∀ i j, vBWire i ≠ anc j) (hsa : ∀ j, qSat ≠ anc j) (hSmtA : ∀ j, qSmt ≠ anc j)
    (x : Fin N → Bool) (hanc : ∀ j, x (anc j) = false) :
    Circuit.eval (mcnotCascade k (inverterControls vBWire qSat hvs) anc qSmt
        (fun j a => by
          refine Fin.lastCases ?_ (fun i => ?_) j
          · rw [inverterControls_last]; exact hsa a
          · rw [inverterControls_castSucc]; exact hva i a)
        (inverterControls_ne vBWire qSat qSmt hvs hvSmt hsSmt)
        (fun a => (hSmtA a).symm)) (ket x) =
      Circuit.eval (solutionInverterMark vBWire qSat qSmt hvs hvSmt hsSmt) (ket x) := by
  rw [eval_mcnotCascade_ket]
  · unfold solutionInverterMark
    simp only [Circuit.eval_cons, Circuit.eval_nil, eval_mcnotGate_ket]
  · exact hanc

/-- **Theorem 5 (Correctness of Solution Inverter, `thm:Solution_Inverter_Correctness`,
`main.tex:612-616`)**:
Given a computational basis state `|x⟩` after the SAT and theory circuits (with `q_SMT` initialized
to `0`), let `|x'⟩` be the state after `allConsistencyExtractors`. Then:
1. After the first `(m + 1)-CNOT` gate (`solutionInverterMark`), the resulting basis state `|y⟩`
   satisfies `y q_SMT = true ↔ x qSat = true ∧ ∀ i, x (vBWire i) = x (atomWire i)` (condition (1)).
2. Applying `Z` on `q_SMT` multiplies `|y⟩` by `-1` iff it is a solution (`S₁`) and by `+1`
   otherwise (`S₀`), and the complete `solutionInverterCircuit` (`(m + 1)-CNOT` + `Z` +
   `(m + 1)-CNOT`) imparts `-1` phase iff the state is a solution while restoring `|x'⟩` (including
   uncomputing `q_SMT` back to `0`) (condition (2)). -/
theorem theorem_solution_inverter_correctness {N m : ℕ}
    (atomWire vBWire : Fin m ↪ Fin N) (qSat qSmt : Fin N)
    (hav : ∀ i j, atomWire i ≠ vBWire j)
    (hvs : ∀ i, vBWire i ≠ qSat)
    (hvSmt : ∀ i, vBWire i ≠ qSmt)
    (hsSmt : qSat ≠ qSmt)
    (x : Fin N → Bool) (hqSmt : x qSmt = false) :
    ∃ x' y : Fin N → Bool,
      Circuit.eval (allConsistencyExtractors atomWire vBWire hav) (ket x) = ket x' ∧
      Circuit.eval (solutionInverterMark vBWire qSat qSmt hvs hvSmt hsSmt) (ket x') = ket y ∧
      (y qSmt = true ↔ x qSat = true ∧ ∀ i : Fin m, x (vBWire i) = x (atomWire i)) ∧
      Circuit.eval (solutionInverterPhase vBWire qSat qSmt hvs hvSmt hsSmt) (ket x') =
        (if x qSat = true ∧ ∀ i : Fin m, x (vBWire i) = x (atomWire i) then (-1 : ℂ) else 1) •
          ket y ∧
      Circuit.eval (solutionInverterCircuit vBWire qSat qSmt hvs hvSmt hsSmt) (ket x') =
        (if x qSat = true ∧ ∀ i : Fin m, x (vBWire i) = x (atomWire i) then (-1 : ℂ) else 1) •
          ket x' := by
  obtain ⟨x', hx'_eval, hx'_cons, hx'_rest⟩ :=
    eval_allConsistencyExtractors_ket atomWire vBWire hav x
  have hx'_sat : x' qSat = x qSat := hx'_rest qSat (fun i => (hvs i).symm)
  have hx'_smt : x' qSmt = false := by
    rw [hx'_rest qSmt (fun i => (hvSmt i).symm), hqSmt]
  have hcond : (x' qSat = true ∧ ∀ i : Fin m, x' (vBWire i) = true) ↔
      (x qSat = true ∧ ∀ i : Fin m, x (vBWire i) = x (atomWire i)) := by
    rw [hx'_sat]
    exact and_congr_right fun _ => forall_congr' fun i => hx'_cons i
  let y := Function.update x' qSmt
    (x' qSmt ^^ decide (x' qSat = true ∧ ∀ i : Fin m, x' (vBWire i) = true))
  have hy_eval : Circuit.eval (solutionInverterMark vBWire qSat qSmt hvs hvSmt hsSmt) (ket x') =
      ket y :=
    eval_solutionInverterMark_ket vBWire qSat qSmt hvs hvSmt hsSmt x'
  have hy_smt : y qSmt = true ↔ x qSat = true ∧ ∀ i : Fin m, x (vBWire i) = x (atomWire i) := by
    simp [y, hx'_smt, hcond]
  have hphase_eq : (if y qSmt = true then (-1 : ℂ) else 1) =
      (if x qSat = true ∧ ∀ i : Fin m, x (vBWire i) = x (atomWire i) then (-1 : ℂ) else 1) := by
    by_cases h : x qSat = true ∧ ∀ i : Fin m, x (vBWire i) = x (atomWire i)
    · simp [h, hy_smt.mpr h]
    · have hny : y qSmt = false := by
        cases hy : y qSmt
        · rfl
        · exact absurd (hy_smt.mp hy) h
      simp [h, hny]
  refine ⟨x', y, hx'_eval, hy_eval, hy_smt, ?_, ?_⟩
  · unfold solutionInverterPhase
    rw [Circuit.eval_append, hy_eval, Circuit.eval_cons, Circuit.eval_nil, eval_zGate_ket,
      hphase_eq]
  · have hmark_rev : (solutionInverterMark vBWire qSat qSmt hvs hvSmt hsSmt).reverse =
        solutionInverterMark vBWire qSat qSmt hvs hvSmt hsSmt := by
      simp [solutionInverterMark]
    have hcirc : solutionInverterCircuit vBWire qSat qSmt hvs hvSmt hsSmt =
        solutionInverterMark vBWire qSat qSmt hvs hvSmt hsSmt ++ [zGate qSmt] ++
          (solutionInverterMark vBWire qSat qSmt hvs hvSmt hsSmt).reverse := by
      unfold solutionInverterCircuit
      rw [hmark_rev]
    have hcomp := eval_compute_z_uncompute_ket
      (isSelfInverse_solutionInverterMark vBWire qSat qSmt hvs hvSmt hsSmt) qSmt hy_eval
    rw [hcirc, hcomp, hphase_eq]

/-- **Superposition decomposition (`S = S₀ ∪ S₁`, `main.tex:623`)**: on any superposition of
post-consistency-extractor basis states indexed by `ι` (with `q_SMT = 0`), applying the solution
inverter maps the non-solution component `S₀` with `+1` phase and the solution component `S₁` with
`-1` phase. -/
theorem theorem_solution_inverter_superposition {N m : ℕ} {ι : Type*} [Fintype ι]
    (vBWire : Fin m ↪ Fin N) (qSat qSmt : Fin N)
    (hvs : ∀ i, vBWire i ≠ qSat) (hvSmt : ∀ i, vBWire i ≠ qSmt) (hsSmt : qSat ≠ qSmt)
    (α : ι → ℂ) (x' : ι → Fin N → Bool) (hqSmt : ∀ s, x' s qSmt = false) :
    let isSol : ι → Prop := fun s => x' s qSat = true ∧ ∀ i : Fin m, x' s (vBWire i) = true
    Circuit.eval (solutionInverterCircuit vBWire qSat qSmt hvs hvSmt hsSmt)
        (∑ s : ι, α s • ket (x' s)) =
      (∑ s ∈ Finset.univ.filter (fun s => ¬isSol s), α s • ket (x' s)) -
      (∑ s ∈ Finset.univ.filter isSol, α s • ket (x' s)) := by
  intro isSol
  rw [map_sum]
  have hterm : ∀ s : ι,
      Circuit.eval (solutionInverterCircuit vBWire qSat qSmt hvs hvSmt hsSmt)
        (α s • ket (x' s)) =
      if isSol s then -(α s • ket (x' s)) else α s • ket (x' s) := by
    intro s
    rw [map_smul]
    have hmark_rev : (solutionInverterMark vBWire qSat qSmt hvs hvSmt hsSmt).reverse =
        solutionInverterMark vBWire qSat qSmt hvs hvSmt hsSmt := by
      simp [solutionInverterMark]
    have hcirc : solutionInverterCircuit vBWire qSat qSmt hvs hvSmt hsSmt =
        solutionInverterMark vBWire qSat qSmt hvs hvSmt hsSmt ++ [zGate qSmt] ++
          (solutionInverterMark vBWire qSat qSmt hvs hvSmt hsSmt).reverse := by
      unfold solutionInverterCircuit
      rw [hmark_rev]
    have hy_eval := eval_solutionInverterMark_ket vBWire qSat qSmt hvs hvSmt hsSmt (x' s)
    have hcomp := eval_compute_z_uncompute_ket
      (isSelfInverse_solutionInverterMark vBWire qSat qSmt hvs hvSmt hsSmt) qSmt hy_eval
    rw [hcirc, hcomp]
    simp only [Function.update_self, hqSmt s, Bool.false_xor]
    by_cases hs : isSol s
    · simp [hs, isSol]
    · simp [hs, isSol]
  rw [Finset.sum_congr rfl fun s _ => hterm s, Finset.sum_ite, Finset.sum_neg_distrib,
    sub_eq_add_neg, add_comm]

/-- Controlled-`Z` variant of the solution inverter using an extra `qAdd` qubit (`addition qubit`
in Table 1, `main.tex:261-263, 762`) to halve the solution density `M / (2N) ≤ 1/2`. -/
noncomputable def solutionInverterCZCircuit {N m : ℕ} (vBWire : Fin m ↪ Fin N)
    (qSat qSmt qAdd : Fin N)
    (hvs : ∀ i, vBWire i ≠ qSat) (hvSmt : ∀ i, vBWire i ≠ qSmt) (hsSmt : qSat ≠ qSmt)
    (hAddSmt : qAdd ≠ qSmt) : Circuit N :=
  solutionInverterMark vBWire qSat qSmt hvs hvSmt hsSmt ++
    [czGate qAdd qSmt hAddSmt] ++
    solutionInverterMark vBWire qSat qSmt hvs hvSmt hsSmt

/-! ### Section 3.5: End-to-End Quantum $\mathcal{BV}$ SMT Oracle and Reverse Circuit -/

/-- Parallel composition of all `m` concrete bit-vector theory atom circuits. -/
noncomputable def allAtomsCircuit {N w r m : ℕ}
    (atoms : Fin m → BVAtom w r)
    (bvVarWire : Fin r × Fin w ↪ Fin N)
    (atomWire : Fin m ↪ Fin N)
    (atomsWork : ∀ i : Fin m, Fin (atoms i).workCount ↪ Fin N)
    (hvw : ∀ i p j, bvVarWire p ≠ atomsWork i j)
    (haw : ∀ i j, atomWire i ≠ atomsWork i j) : Circuit N :=
  (List.finRange m).flatMap fun i =>
    bvAtomCircuit (atoms i) bvVarWire (atomWire i) (atomsWork i) (hvw i) (haw i)

/-- `allAtomsCircuit` is self-inverse. -/
theorem isSelfInverse_allAtomsCircuit {N w r m : ℕ}
    (atoms : Fin m → BVAtom w r)
    (bvVarWire : Fin r × Fin w ↪ Fin N)
    (atomWire : Fin m ↪ Fin N)
    (atomsWork : ∀ i : Fin m, Fin (atoms i).workCount ↪ Fin N)
    (hvw : ∀ i p j, bvVarWire p ≠ atomsWork i j)
    (haw : ∀ i j, atomWire i ≠ atomsWork i j) :
    IsSelfInverse (allAtomsCircuit atoms bvVarWire atomWire atomsWork hvw haw) :=
  isSelfInverse_flatMap fun _ _ => isSelfInverse_bvAtomCircuit _ _ _ _ _ _

/-- Exact computational-basis correctness of `allAtomsCircuit`: computes every atom truth value
into `atomWire i` while preserving all bit-vector inputs and all outside wires. -/
theorem eval_allAtomsCircuit_ket {N w r m : ℕ}
    (atoms : Fin m → BVAtom w r)
    (bvVarWire : Fin r × Fin w ↪ Fin N)
    (atomWire : Fin m ↪ Fin N)
    (atomsWork : ∀ i : Fin m, Fin (atoms i).workCount ↪ Fin N)
    (hva : ∀ p i, bvVarWire p ≠ atomWire i)
    (hvw : ∀ i p j, bvVarWire p ≠ atomsWork i j)
    (haaw : ∀ i₁ i₂ j, atomWire i₁ ≠ atomsWork i₂ j)
    (hww : ∀ i₁ i₂ j₁ j₂, i₁ ≠ i₂ → atomsWork i₁ j₁ ≠ atomsWork i₂ j₂)
    (x : Fin N → Bool)
    (hatom : ∀ i : Fin m, x (atomWire i) = false)
    (hwork : ∀ i : Fin m, ∀ j : Fin (atoms i).workCount, x (atomsWork i j) = false) :
    ∃ y : Fin N → Bool,
      Circuit.eval (allAtomsCircuit atoms bvVarWire atomWire atomsWork hvw (fun i => haaw i i))
        (ket x) = ket y ∧
      (∀ i : Fin m, y (atomWire i) = true ↔
        (atoms i).eval (fun v => readBV x (bvVarReg bvVarWire v)) = true) ∧
      (∀ u : Fin N, (∀ i : Fin m, u ≠ atomWire i) →
        (∀ i : Fin m, ∀ j : Fin (atoms i).workCount, u ≠ atomsWork i j) → y u = x u) := by
  let stepFn : Fin m → Circuit N := fun i =>
    bvAtomCircuit (atoms i) bvVarWire (atomWire i) (atomsWork i) (hvw i) (haaw i i)
  have hsteps : ∀ (k : ℕ) (hk : k ≤ m),
      ∃ y : Fin N → Bool,
        Circuit.eval (((List.finRange m).take k).flatMap stepFn) (ket x) = ket y ∧
        (∀ i : Fin m, i.val < k →
          (y (atomWire i) = true ↔
            (atoms i).eval (fun v => readBV x (bvVarReg bvVarWire v)) = true)) ∧
        (∀ i : Fin m, k ≤ i.val → y (atomWire i) = false) ∧
        (∀ i : Fin m, k ≤ i.val → ∀ j : Fin (atoms i).workCount, y (atomsWork i j) = false) ∧
        (∀ u : Fin N, (∀ i : Fin m, u ≠ atomWire i) →
          (∀ i : Fin m, ∀ j : Fin (atoms i).workCount, u ≠ atomsWork i j) → y u = x u) := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨x, by simp, fun _ hi => by omega, fun i _ => hatom i, fun i _ j => hwork i j,
        fun _ _ _ => rfl⟩
    | succ k ih =>
      obtain ⟨y, hy_eval, hy_done, hy_remA, hy_remW, hy_out⟩ := ih (by omega)
      let idx : Fin m := ⟨k, hk⟩
      have htake : (List.finRange m).take (k + 1) = (List.finRange m).take k ++ [idx] :=
        list_take_finRange_succ hk
      obtain ⟨y', hy'_eval, hy'_atom, hy'_rest⟩ :=
        theorem_bv_atom_circuit_correctness (atoms idx) bvVarWire (atomWire idx) (atomsWork idx)
          (hvw idx) (haaw idx idx) y (hy_remA idx (le_refl _)) (hy_remW idx (le_refl _))
      have hy_env : (fun v => readBV y (bvVarReg bvVarWire v)) =
          (fun v => readBV x (bvVarReg bvVarWire v)) :=
        funext fun v => readBV_congr _ fun b =>
          hy_out (bvVarReg bvVarWire v b) (fun i => hva (v, b) i) (fun i j => hvw i (v, b) j)
      refine ⟨y', ?_, ?_, ?_, ?_, ?_⟩
      · rw [htake, List.flatMap_append, List.flatMap_singleton, Circuit.eval_append, hy_eval]
        exact hy'_eval
      · intro i hi
        by_cases hik : i.val = k
        · have hEq : i = idx := Fin.ext hik
          subst hEq
          rw [hy'_atom, hy_env]
        · have hne : i ≠ idx := fun h => hik (congrArg Fin.val h)
          rw [hy'_rest (atomWire i) (fun h => hne (atomWire.injective h))
            (fun j => haaw i idx j)]
          exact hy_done i (by omega)
      · intro i hi
        have hne : i ≠ idx := fun h => by have := congrArg Fin.val h; simp [idx] at this; omega
        rw [hy'_rest (atomWire i) (fun h => hne (atomWire.injective h))
          (fun j => haaw i idx j)]
        exact hy_remA i (by omega)
      · intro i hi j
        have hne : i ≠ idx := fun h => by have := congrArg Fin.val h; simp [idx] at this; omega
        rw [hy'_rest (atomsWork i j) (haaw idx i j).symm (fun j' => hww i idx j j' hne)]
        exact hy_remW i (by omega) j
      · intro u hua huw
        rw [hy'_rest u (hua idx) (huw idx)]
        exact hy_out u hua huw
  obtain ⟨y, hev, hdone, _, _, hrest⟩ := hsteps m le_rfl
  have htake : (List.finRange m).take m = List.finRange m := List.take_of_length_le (by simp)
  rw [htake] at hev
  exact ⟨y, hev, fun i => hdone i i.isLt, hrest⟩

/-- A well-formed $\mathcal{BV}$ SMT problem instance `(F_B, {atom_i})` over `r` bit-vector
variables of width `w` and `m` Boolean abstract variables (`Section 3`). -/
@[ext] structure BVSMTInstance (w r m : ℕ) where
  /-- Boolean abstraction formula `F_B` in 3-SAT CNF over `m` Boolean abstract variables. -/
  formula : Formula3 m
  /-- Bit-vector theory atom `atom_i : E₁ ▷ E₂` associated with each Boolean variable `v_{B_i}`. -/
  atoms : Fin m → BVAtom w r
  /-- Every 3-SAT clause in `F_B` has pairwise distinct non-constant Boolean variable wires. -/
  distinctVars : formula.DistinctVars

/-- Semantic SMT solution predicate on joint assignments `(vB, bvEnv)`: `F_B(vB) = true` AND
every Boolean abstract variable `vB i` agrees with its theory atom `(atoms i).eval bvEnv`. -/
@[expose] def BVSMTInstance.isSolution {w r m : ℕ} (inst : BVSMTInstance w r m)
    (vB : Fin m → Bool) (bvEnv : Fin r → BitVec w) : Bool :=
  inst.formula.eval vB && decide (∀ i : Fin m, vB i = (inst.atoms i).eval bvEnv)

/-- Characterization of `BVSMTInstance.isSolution = true`. -/
theorem BVSMTInstance.isSolution_eq_true_iff {w r m : ℕ} (inst : BVSMTInstance w r m)
    (vB : Fin m → Bool) (bvEnv : Fin r → BitVec w) :
    inst.isSolution vB bvEnv = true ↔
      inst.formula.eval vB = true ∧ ∀ i : Fin m, vB i = (inst.atoms i).eval bvEnv := by
  simp [BVSMTInstance.isSolution]

/-- Characterization of `BVSMTInstance.isSolution = false`. -/
theorem BVSMTInstance.isSolution_eq_false_iff {w r m : ℕ} (inst : BVSMTInstance w r m)
    (vB : Fin m → Bool) (bvEnv : Fin r → BitVec w) :
    inst.isSolution vB bvEnv = false ↔
      ¬(inst.formula.eval vB = true ∧ ∀ i : Fin m, vB i = (inst.atoms i).eval bvEnv) := by
  rw [← Bool.not_eq_true, inst.isSolution_eq_true_iff]

/-- Soundness and completeness of the Boolean abstraction: a bit-vector assignment `bvEnv` extends
to a joint solution `(vB, bvEnv)` iff substituting `atom_i(bvEnv)` into `F_B` evaluates to `true`.
-/
theorem BVSMTInstance.exists_boolAssign_isSolution_iff {w r m : ℕ} (inst : BVSMTInstance w r m)
    (bvEnv : Fin r → BitVec w) :
    (∃ vB : Fin m → Bool, inst.isSolution vB bvEnv = true) ↔
      inst.formula.eval (fun i => (inst.atoms i).eval bvEnv) = true := by
  constructor
  · rintro ⟨vB, hsol⟩
    simp only [BVSMTInstance.isSolution, Bool.and_eq_true, decide_eq_true_eq] at hsol
    have hv : vB = fun i => (inst.atoms i).eval bvEnv := funext hsol.2
    exact hv ▸ hsol.1
  · intro hsat
    refine ⟨fun i => (inst.atoms i).eval bvEnv, ?_⟩
    simp [BVSMTInstance.isSolution, hsat]

/-- For each bit-vector assignment `bvEnv`, at most one Boolean abstract assignment `vB` can form
a consistent SMT solution. -/
theorem BVSMTInstance.isSolution_boolAssign_unique {w r m : ℕ} (inst : BVSMTInstance w r m)
    {vB₁ vB₂ : Fin m → Bool} {bvEnv : Fin r → BitVec w}
    (h₁ : inst.isSolution vB₁ bvEnv = true) (h₂ : inst.isSolution vB₂ bvEnv = true) :
    vB₁ = vB₂ := by
  simp only [BVSMTInstance.isSolution, Bool.and_eq_true, decide_eq_true_eq] at h₁ h₂
  funext i
  rw [h₁.2 i, h₂.2 i]

/-- Prefix sum of theory-atom work-qubit counts for the first `k` atoms. -/
@[expose] def BVSMTInstance.atomsWorkPrefix {w r m : ℕ} (inst : BVSMTInstance w r m) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    inst.atomsWorkPrefix k + if hk : k < m then (inst.atoms ⟨k, hk⟩).workCount else 0

private theorem atomsWorkPrefix_mono {w r m : ℕ} (inst : BVSMTInstance w r m) {a b : ℕ}
    (hab : a ≤ b) : inst.atomsWorkPrefix a ≤ inst.atomsWorkPrefix b := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact le_refl _
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_refl _
    · have h1 := ih (by omega)
      simp only [BVSMTInstance.atomsWorkPrefix]
      omega

/-- Total work-qubit count across all `m` theory atoms. -/
@[expose] def BVSMTInstance.atomsWorkCount {w r m : ℕ} (inst : BVSMTInstance w r m) : ℕ :=
  inst.atomsWorkPrefix m

/-- Disjoint embedding of atom `i`'s work register into `Fin inst.atomsWorkCount`. -/
@[expose] def BVSMTInstance.atomWorkSlice {w r m : ℕ} (inst : BVSMTInstance w r m) (i : Fin m) :
    Fin (inst.atoms i).workCount ↪ Fin inst.atomsWorkCount where
  toFun j :=
    ⟨inst.atomsWorkPrefix i.val + j.val, by
      have hstep : inst.atomsWorkPrefix (i.val + 1) =
          inst.atomsWorkPrefix i.val + (inst.atoms i).workCount := by
        simp [BVSMTInstance.atomsWorkPrefix, i.isLt]
      have hle := atomsWorkPrefix_mono inst (by omega : i.val + 1 ≤ m)
      unfold BVSMTInstance.atomsWorkCount
      omega⟩
  inj' j₁ j₂ h := Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)

private theorem atomWorkSlice_val {w r m : ℕ} (inst : BVSMTInstance w r m) (i : Fin m)
    (j : Fin (inst.atoms i).workCount) :
    (inst.atomWorkSlice i j).val = inst.atomsWorkPrefix i.val + j.val := rfl

private theorem atomWorkSlice_disj {w r m : ℕ} (inst : BVSMTInstance w r m)
    {i₁ i₂ : Fin m} (hne : i₁ ≠ i₂)
    (j₁ : Fin (inst.atoms i₁).workCount) (j₂ : Fin (inst.atoms i₂).workCount) :
    inst.atomWorkSlice i₁ j₁ ≠ inst.atomWorkSlice i₂ j₂ := by
  intro h
  have hv := congrArg Fin.val h
  rw [atomWorkSlice_val, atomWorkSlice_val] at hv
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hstep : inst.atomsWorkPrefix (i₁.val + 1) =
        inst.atomsWorkPrefix i₁.val + (inst.atoms i₁).workCount := by
      simp [BVSMTInstance.atomsWorkPrefix, i₁.isLt]
    have hle := atomsWorkPrefix_mono inst (by omega : i₁.val + 1 ≤ i₂.val)
    omega
  · have hstep : inst.atomsWorkPrefix (i₂.val + 1) =
        inst.atomsWorkPrefix i₂.val + (inst.atoms i₂).workCount := by
      simp [BVSMTInstance.atomsWorkPrefix, i₂.isLt]
    have hle := atomsWorkPrefix_mono inst (by omega : i₂.val + 1 ≤ i₁.val)
    omega

/-- Total qubit count of the end-to-end quantum SMT oracle register:
`m` Boolean abstract variables, `r * w` bit-vector variable bits, `m` atom outputs, `3` constant-0
SAT wires, `1` shared SAT ancilla `q_a`, `formula.nodeCount` SAT clause/gate outputs,
`atomsWorkCount` theory-atom work qubits, and `1` SMT output qubit `q_SMT`. -/
@[expose] def BVSMTInstance.totalQubits {w r m : ℕ} (inst : BVSMTInstance w r m) : ℕ :=
  m + r * w + m + 3 + 1 + inst.formula.nodeCount + inst.atomsWorkCount + 1

/-- Wire embedding for the `m` Boolean abstract variables `v_{B_0}, ..., v_{B_{m-1}}`. -/
@[expose] def BVSMTInstance.vBWire {w r m : ℕ} (inst : BVSMTInstance w r m) :
    Fin m ↪ Fin inst.totalQubits where
  toFun i := ⟨i.val, by unfold BVSMTInstance.totalQubits; omega⟩
  inj' _ _ h := Fin.ext (by have hv := congrArg Fin.val h; exact hv)

/-- Wire embedding for the `r` bit-vector input variables of width `w`. -/
@[expose] def BVSMTInstance.bvVarWire {w r m : ℕ} (inst : BVSMTInstance w r m) :
    Fin r × Fin w ↪ Fin inst.totalQubits where
  toFun p := ⟨m + (finProdFinEquiv p).val, by
    have := (finProdFinEquiv p).isLt; unfold BVSMTInstance.totalQubits; omega⟩
  inj' p₁ p₂ h := by
    have hv := congrArg Fin.val h; dsimp only at hv
    exact finProdFinEquiv.injective (Fin.ext (by omega))

/-- Wire embedding for the `m` theory atom output qubits `atom_0, ..., atom_{m-1}`. -/
@[expose] def BVSMTInstance.atomWire {w r m : ℕ} (inst : BVSMTInstance w r m) :
    Fin m ↪ Fin inst.totalQubits where
  toFun i := ⟨m + r * w + i.val, by unfold BVSMTInstance.totalQubits; omega⟩
  inj' _ _ h := Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)

/-- Wire embedding for the 3 constant-`0` literal ancilla qubits of the SAT circuit. -/
@[expose] def BVSMTInstance.satZeroWire {w r m : ℕ} (inst : BVSMTInstance w r m) :
    Fin 3 ↪ Fin inst.totalQubits where
  toFun k := ⟨m + r * w + m + k.val, by unfold BVSMTInstance.totalQubits; omega⟩
  inj' _ _ h := Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)

/-- Shared SAT ancilla qubit `q_a`. -/
@[expose] def BVSMTInstance.satAnc {w r m : ℕ} (inst : BVSMTInstance w r m) :
    Fin inst.totalQubits :=
  ⟨m + r * w + m + 3, by unfold BVSMTInstance.totalQubits; omega⟩

/-- Wire embedding for the `formula.nodeCount` SAT clause/internal/root output qubits. -/
@[expose] def BVSMTInstance.satOut {w r m : ℕ} (inst : BVSMTInstance w r m) :
    Fin inst.formula.nodeCount ↪ Fin inst.totalQubits where
  toFun j := ⟨m + r * w + m + 3 + 1 + j.val, by unfold BVSMTInstance.totalQubits; omega⟩
  inj' _ _ h := Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)

/-- Wire embedding for the theory-atom work register of atom `i`. -/
@[expose] def BVSMTInstance.atomWorkWire {w r m : ℕ} (inst : BVSMTInstance w r m) (i : Fin m) :
    Fin (inst.atoms i).workCount ↪ Fin inst.totalQubits where
  toFun j :=
    ⟨m + r * w + m + 3 + 1 + inst.formula.nodeCount + (inst.atomWorkSlice i j).val, by
      have := (inst.atomWorkSlice i j).isLt; unfold BVSMTInstance.totalQubits; omega⟩
  inj' _ _ h := by
    have hv := congrArg Fin.val h; dsimp only at hv
    exact (inst.atomWorkSlice i).injective (Fin.ext (by omega))

/-- SMT output qubit `q_SMT`. -/
@[expose] def BVSMTInstance.qSmt {w r m : ℕ} (inst : BVSMTInstance w r m) :
    Fin inst.totalQubits :=
  ⟨m + r * w + m + 3 + 1 + inst.formula.nodeCount + inst.atomsWorkCount, by
    unfold BVSMTInstance.totalQubits; omega⟩

/-- Initial computational basis assignment for the full SMT oracle register on inputs `(vB, bvEnv)`:
encodes `vB` on `vBWire`, `bvEnv` on `bvVarWire`, `formula.nodeInit` on `satOut`, and `false` (`0`)
on every other ancilla/output wire. -/
def BVSMTInstance.initState {w r m : ℕ} (inst : BVSMTInstance w r m)
    (vB : Fin m → Bool) (bvEnv : Fin r → BitVec w) : Fin inst.totalQubits → Bool :=
  fun q =>
    if h1 : q.val < m then
      vB ⟨q.val, h1⟩
    else if h2 : q.val - m < r * w then
      let p := finProdFinEquiv.symm ⟨q.val - m, h2⟩
      (bvEnv p.1)[p.2.val]
    else if hge : m + r * w + m + 3 + 1 ≤ q.val then
      if h3 : q.val - (m + r * w + m + 3 + 1) < inst.formula.nodeCount then
        inst.formula.nodeInit ⟨q.val - (m + r * w + m + 3 + 1), h3⟩
      else false
    else false

theorem BVSMTInstance.initState_vBWire {w r m : ℕ} (inst : BVSMTInstance w r m)
    (vB : Fin m → Bool) (bvEnv : Fin r → BitVec w) (i : Fin m) :
    inst.initState vB bvEnv (inst.vBWire i) = vB i := by
  have hval : (inst.vBWire i).val = i.val := rfl
  unfold BVSMTInstance.initState
  simp [hval, i.isLt]

theorem BVSMTInstance.initState_bvVarWire {w r m : ℕ} (inst : BVSMTInstance w r m)
    (vB : Fin m → Bool) (bvEnv : Fin r → BitVec w) (v : Fin r) (b : Fin w) :
    inst.initState vB bvEnv (inst.bvVarWire (v, b)) = (bvEnv v)[b.val] := by
  have hval : (inst.bvVarWire (v, b)).val = m + (finProdFinEquiv (v, b)).val := rfl
  have hlt : (finProdFinEquiv (v, b)).val < r * w := (finProdFinEquiv (v, b)).isLt
  have hnot1 : ¬(m + (finProdFinEquiv (v, b)).val < m) := by omega
  unfold BVSMTInstance.initState
  simp only [hval, hnot1, ↓reduceDIte, Nat.add_sub_cancel_left, hlt, Fin.eta,
    Equiv.symm_apply_apply]

theorem BVSMTInstance.readBV_initState {w r m : ℕ} (inst : BVSMTInstance w r m)
    (vB : Fin m → Bool) (bvEnv : Fin r → BitVec w) (v : Fin r) :
    readBV (inst.initState vB bvEnv) (bvVarReg inst.bvVarWire v) = bvEnv v := by
  rw [readBV_eq_iff]
  intro b
  exact inst.initState_bvVarWire vB bvEnv v b

theorem BVSMTInstance.initState_atomWire {w r m : ℕ} (inst : BVSMTInstance w r m)
    (vB : Fin m → Bool) (bvEnv : Fin r → BitVec w) (i : Fin m) :
    inst.initState vB bvEnv (inst.atomWire i) = false := by
  have hval : (inst.atomWire i).val = m + r * w + i.val := rfl
  have h1 : ¬(m + r * w + i.val < m) := by omega
  have h2 : ¬(m + r * w + i.val - m < r * w) := by omega
  have hge : ¬(m + r * w + m + 3 + 1 ≤ m + r * w + i.val) := by omega
  unfold BVSMTInstance.initState
  simp [hval, h1, h2, hge]

theorem BVSMTInstance.initState_satZeroWire {w r m : ℕ} (inst : BVSMTInstance w r m)
    (vB : Fin m → Bool) (bvEnv : Fin r → BitVec w) (k : Fin 3) :
    inst.initState vB bvEnv (inst.satZeroWire k) = false := by
  have hval : (inst.satZeroWire k).val = m + r * w + m + k.val := rfl
  have h1 : ¬(m + r * w + m + k.val < m) := by omega
  have h2 : ¬(m + r * w + m + k.val - m < r * w) := by omega
  have hge : ¬(m + r * w + m + 3 + 1 ≤ m + r * w + m + k.val) := by omega
  unfold BVSMTInstance.initState
  simp [hval, h1, h2, hge]

theorem BVSMTInstance.initState_satAnc {w r m : ℕ} (inst : BVSMTInstance w r m)
    (vB : Fin m → Bool) (bvEnv : Fin r → BitVec w) :
    inst.initState vB bvEnv inst.satAnc = false := by
  have hval : inst.satAnc.val = m + r * w + m + 3 := rfl
  have h1 : ¬(m + r * w + m + 3 < m) := by omega
  have h2 : ¬(m + r * w + m + 3 - m < r * w) := by omega
  have hge : ¬(m + r * w + m + 3 + 1 ≤ m + r * w + m + 3) := by omega
  unfold BVSMTInstance.initState
  simp [hval, h1, h2, hge]

theorem BVSMTInstance.initState_satOut {w r m : ℕ} (inst : BVSMTInstance w r m)
    (vB : Fin m → Bool) (bvEnv : Fin r → BitVec w) (j : Fin inst.formula.nodeCount) :
    inst.initState vB bvEnv (inst.satOut j) = inst.formula.nodeInit j := by
  have hval : (inst.satOut j).val = m + r * w + m + 3 + 1 + j.val := rfl
  have h1 : ¬(m + r * w + m + 3 + 1 + j.val < m) := by omega
  have h2 : ¬(m + r * w + m + 3 + 1 + j.val - m < r * w) := by omega
  have hge : m + r * w + m + 3 + 1 ≤ m + r * w + m + 3 + 1 + j.val := by omega
  unfold BVSMTInstance.initState
  simp only [hval, h1, h2, hge, ↓reduceDIte, Nat.add_sub_cancel_left, j.isLt, Fin.eta]

theorem BVSMTInstance.initState_atomWorkWire {w r m : ℕ} (inst : BVSMTInstance w r m)
    (vB : Fin m → Bool) (bvEnv : Fin r → BitVec w) (i : Fin m)
    (j : Fin (inst.atoms i).workCount) :
    inst.initState vB bvEnv (inst.atomWorkWire i j) = false := by
  have hval : (inst.atomWorkWire i j).val =
      m + r * w + m + 3 + 1 + inst.formula.nodeCount + (inst.atomWorkSlice i j).val := rfl
  have h1 : ¬(m + r * w + m + 3 + 1 + inst.formula.nodeCount +
      (inst.atomWorkSlice i j).val < m) := by omega
  have h2 : ¬(m + r * w + m + 3 + 1 + inst.formula.nodeCount +
      (inst.atomWorkSlice i j).val - m < r * w) := by omega
  have hge : m + r * w + m + 3 + 1 ≤
      m + r * w + m + 3 + 1 + inst.formula.nodeCount + (inst.atomWorkSlice i j).val := by omega
  have h3 : ¬(m + r * w + m + 3 + 1 + inst.formula.nodeCount +
      (inst.atomWorkSlice i j).val - (m + r * w + m + 3 + 1) <
      inst.formula.nodeCount) := by omega
  unfold BVSMTInstance.initState
  simp [hval, h1, h2, hge, h3]

theorem BVSMTInstance.initState_qSmt {w r m : ℕ} (inst : BVSMTInstance w r m)
    (vB : Fin m → Bool) (bvEnv : Fin r → BitVec w) :
    inst.initState vB bvEnv inst.qSmt = false := by
  have hval : inst.qSmt.val =
      m + r * w + m + 3 + 1 + inst.formula.nodeCount + inst.atomsWorkCount := rfl
  have h1 : ¬(m + r * w + m + 3 + 1 + inst.formula.nodeCount +
      inst.atomsWorkCount < m) := by omega
  have h2 : ¬(m + r * w + m + 3 + 1 + inst.formula.nodeCount +
      inst.atomsWorkCount - m < r * w) := by omega
  have hge : m + r * w + m + 3 + 1 ≤
      m + r * w + m + 3 + 1 + inst.formula.nodeCount + inst.atomsWorkCount := by omega
  have h3 : ¬(m + r * w + m + 3 + 1 + inst.formula.nodeCount +
      inst.atomsWorkCount - (m + r * w + m + 3 + 1) < inst.formula.nodeCount) := by omega
  unfold BVSMTInstance.initState
  simp [hval, h1, h2, hge, h3]

private theorem vBWire_val {w r m : ℕ} (inst : BVSMTInstance w r m) (i : Fin m) :
    (inst.vBWire i).val = i.val := rfl

private theorem bvVarWire_val {w r m : ℕ} (inst : BVSMTInstance w r m) (p : Fin r × Fin w) :
    (inst.bvVarWire p).val = m + (finProdFinEquiv p).val := rfl

private theorem atomWire_val {w r m : ℕ} (inst : BVSMTInstance w r m) (i : Fin m) :
    (inst.atomWire i).val = m + r * w + i.val := rfl

private theorem satZeroWire_val {w r m : ℕ} (inst : BVSMTInstance w r m) (k : Fin 3) :
    (inst.satZeroWire k).val = m + r * w + m + k.val := rfl

private theorem satAnc_val {w r m : ℕ} (inst : BVSMTInstance w r m) :
    inst.satAnc.val = m + r * w + m + 3 := rfl

private theorem satOut_val {w r m : ℕ} (inst : BVSMTInstance w r m)
    (j : Fin inst.formula.nodeCount) :
    (inst.satOut j).val = m + r * w + m + 3 + 1 + j.val := rfl

private theorem atomWorkWire_val {w r m : ℕ} (inst : BVSMTInstance w r m) (i : Fin m)
    (j : Fin (inst.atoms i).workCount) :
    (inst.atomWorkWire i j).val =
      m + r * w + m + 3 + 1 + inst.formula.nodeCount + (inst.atomWorkSlice i j).val := rfl

private theorem qSmt_val {w r m : ℕ} (inst : BVSMTInstance w r m) :
    inst.qSmt.val = m + r * w + m + 3 + 1 + inst.formula.nodeCount + inst.atomsWorkCount := rfl

/-- Forward compute circuit of the quantum SMT oracle (Sections 3.1–3.4):
1. SAT circuit (`formulaCircuit`),
2. Theory circuit (`allAtomsCircuit`),
3. Consistency extractor (`allConsistencyExtractors`),
4. First `(m + 1)-CNOT` of the solution inverter (`solutionInverterMark`). -/
noncomputable def BVSMTInstance.forwardCircuit {w r m : ℕ} (inst : BVSMTInstance w r m) :
    Circuit inst.totalQubits :=
  let cSat := formulaCircuit inst.formula inst.distinctVars
    inst.vBWire inst.satZeroWire inst.satAnc inst.satOut
    (fun i k h => by have hv := congrArg Fin.val h; rw [vBWire_val, satZeroWire_val] at hv; omega)
    (fun i h => by have hv := congrArg Fin.val h; rw [vBWire_val, satAnc_val] at hv; omega)
    (fun i j h => by have hv := congrArg Fin.val h; rw [vBWire_val, satOut_val] at hv; omega)
    (fun k h => by have hv := congrArg Fin.val h; rw [satZeroWire_val, satAnc_val] at hv; omega)
    (fun k j h => by have hv := congrArg Fin.val h; rw [satZeroWire_val, satOut_val] at hv; omega)
    (fun j h => by have hv := congrArg Fin.val h; rw [satAnc_val, satOut_val] at hv; omega)
  let cTheory := allAtomsCircuit inst.atoms inst.bvVarWire inst.atomWire inst.atomWorkWire
    (fun i p j h => by
      have hv := congrArg Fin.val h; rw [bvVarWire_val, atomWorkWire_val] at hv
      have := (finProdFinEquiv p).isLt; omega)
    (fun i j h => by
      have hv := congrArg Fin.val h; rw [atomWire_val, atomWorkWire_val] at hv; omega)
  let cCons := allConsistencyExtractors inst.atomWire inst.vBWire
    (fun i j h => by have hv := congrArg Fin.val h; rw [atomWire_val, vBWire_val] at hv; omega)
  let cMark := solutionInverterMark inst.vBWire (inst.satOut inst.formula.rootIdx) inst.qSmt
    (fun i h => by have hv := congrArg Fin.val h; rw [vBWire_val, satOut_val] at hv; omega)
    (fun i h => by have hv := congrArg Fin.val h; rw [vBWire_val, qSmt_val] at hv; omega)
    (fun h => by have hv := congrArg Fin.val h; rw [satOut_val, qSmt_val] at hv; omega)
  cSat ++ cTheory ++ cCons ++ cMark

/-- Every gate in `inst.forwardCircuit` is self-inverse (`X`, `CNOT`, `CCNOT`, `(m+1)-CNOT`). -/
theorem BVSMTInstance.isSelfInverse_forwardCircuit {w r m : ℕ} (inst : BVSMTInstance w r m) :
    IsSelfInverse inst.forwardCircuit := by
  unfold BVSMTInstance.forwardCircuit
  exact isSelfInverse_append
    (isSelfInverse_append
      (isSelfInverse_append
        (isSelfInverse_formulaCircuit _ _ _ _ _ _ _ _ _ _ _ _)
        (isSelfInverse_allAtomsCircuit _ _ _ _ _ _))
      (isSelfInverse_allConsistencyExtractors _ _ _))
    (isSelfInverse_solutionInverterMark _ _ _ _ _ _)

/-- Exact forward-circuit evaluation: `inst.forwardCircuit` maps `|inst.initState vB bvEnv⟩` to a
computational basis state `|y⟩` whose `q_SMT` bit equals `inst.isSolution vB bvEnv`. -/
theorem BVSMTInstance.eval_forwardCircuit_ket {w r m : ℕ} (inst : BVSMTInstance w r m)
    (vB : Fin m → Bool) (bvEnv : Fin r → BitVec w) :
    ∃ y : Fin inst.totalQubits → Bool,
      Circuit.eval inst.forwardCircuit (ket (inst.initState vB bvEnv)) = ket y ∧
      y inst.qSmt = inst.isSolution vB bvEnv := by
  let x := inst.initState vB bvEnv
  -- Stage 1: SAT circuit
  obtain ⟨y₁, hy₁_eval, hy₁_root, _, hy₁_vB, hy₁_out⟩ :=
    theorem_sat_formula_correctness inst.formula inst.distinctVars
      inst.vBWire inst.satZeroWire inst.satAnc inst.satOut
      (fun i k h => by have hv := congrArg Fin.val h; rw [vBWire_val, satZeroWire_val] at hv; omega)
      (fun i h => by have hv := congrArg Fin.val h; rw [vBWire_val, satAnc_val] at hv; omega)
      (fun i j h => by have hv := congrArg Fin.val h; rw [vBWire_val, satOut_val] at hv; omega)
      (fun k h => by have hv := congrArg Fin.val h; rw [satZeroWire_val, satAnc_val] at hv; omega)
      (fun k j h => by have hv := congrArg Fin.val h; rw [satZeroWire_val, satOut_val] at hv; omega)
      (fun j h => by have hv := congrArg Fin.val h; rw [satAnc_val, satOut_val] at hv; omega)
      x (inst.initState_satAnc vB bvEnv) (inst.initState_satZeroWire vB bvEnv)
      (inst.initState_satOut vB bvEnv)
  have hy₁_atom : ∀ i : Fin m, y₁ (inst.atomWire i) = false := fun i => by
    rw [hy₁_out (inst.atomWire i)
      (fun j h => by have hv := congrArg Fin.val h; rw [atomWire_val, satOut_val] at hv; omega)]
    exact inst.initState_atomWire vB bvEnv i
  have hy₁_work : ∀ i : Fin m, ∀ j : Fin (inst.atoms i).workCount,
      y₁ (inst.atomWorkWire i j) = false := fun i j => by
    rw [hy₁_out (inst.atomWorkWire i j)
      (fun k h => by have hv := congrArg Fin.val h; rw [atomWorkWire_val, satOut_val] at hv; omega)]
    exact inst.initState_atomWorkWire vB bvEnv i j
  -- Stage 2: Theory circuit (all `m` bit-vector atoms)
  obtain ⟨y₂, hy₂_eval, hy₂_atoms, hy₂_rest⟩ :=
    eval_allAtomsCircuit_ket inst.atoms inst.bvVarWire inst.atomWire inst.atomWorkWire
      (fun p i h => by
        have hv := congrArg Fin.val h; rw [bvVarWire_val, atomWire_val] at hv
        have := (finProdFinEquiv p).isLt; omega)
      (fun i p j h => by
        have hv := congrArg Fin.val h; rw [bvVarWire_val, atomWorkWire_val] at hv
        have := (finProdFinEquiv p).isLt; omega)
      (fun i₁ i₂ j h => by
        have hv := congrArg Fin.val h; rw [atomWire_val, atomWorkWire_val] at hv; omega)
      (fun i₁ i₂ j₁ j₂ hne h => by
        have hv := congrArg Fin.val h; rw [atomWorkWire_val, atomWorkWire_val] at hv
        exact atomWorkSlice_disj inst hne j₁ j₂ (Fin.ext (by omega)))
      y₁ hy₁_atom hy₁_work
  have hy₁_bvEnv : (fun v => readBV y₁ (bvVarReg inst.bvVarWire v)) = bvEnv := by
    funext v
    rw [readBV_eq_iff]
    intro b
    change y₁ (inst.bvVarWire (v, b)) = (bvEnv v)[b.val]
    rw [hy₁_out (inst.bvVarWire (v, b))
      (fun j h => by
        have hv := congrArg Fin.val h; rw [bvVarWire_val, satOut_val] at hv
        have := (finProdFinEquiv (v, b)).isLt; omega)]
    exact inst.initState_bvVarWire vB bvEnv v b
  have hy₂_sat : y₂ (inst.satOut inst.formula.rootIdx) = true ↔ inst.formula.eval vB = true := by
    rw [hy₂_rest (inst.satOut inst.formula.rootIdx)
        (fun i h => by have hv := congrArg Fin.val h; rw [satOut_val, atomWire_val] at hv; omega)
        (fun i j h => by
          have hv := congrArg Fin.val h; rw [satOut_val, atomWorkWire_val] at hv; omega),
      hy₁_root]
    have hv : (fun i => x (inst.vBWire i)) = vB := funext (inst.initState_vBWire vB bvEnv)
    rw [hv]
  have hy₂_vB : ∀ i : Fin m, y₂ (inst.vBWire i) = vB i := fun i => by
    rw [hy₂_rest (inst.vBWire i)
        (fun j h => by have hv := congrArg Fin.val h; rw [vBWire_val, atomWire_val] at hv; omega)
        (fun j k h => by
          have hv := congrArg Fin.val h; rw [vBWire_val, atomWorkWire_val] at hv; omega),
      hy₁_vB i]
    exact inst.initState_vBWire vB bvEnv i
  have hy₂_qSmt : y₂ inst.qSmt = false := by
    rw [hy₂_rest inst.qSmt
        (fun i h => by have hv := congrArg Fin.val h; rw [qSmt_val, atomWire_val] at hv; omega)
        (fun i j h => by
          have hv := congrArg Fin.val h; rw [qSmt_val, atomWorkWire_val] at hv
          have := (inst.atomWorkSlice i j).isLt; omega),
      hy₁_out inst.qSmt
        (fun j h => by have hv := congrArg Fin.val h; rw [qSmt_val, satOut_val] at hv; omega)]
    exact inst.initState_qSmt vB bvEnv
  -- Stages 3 & 4: Consistency extractor + first `(m + 1)-CNOT` of solution inverter
  obtain ⟨y₃, y₄, hy₃_eval, hy₄_eval, hy₄_smt, _, _⟩ :=
    theorem_solution_inverter_correctness inst.atomWire inst.vBWire
      (inst.satOut inst.formula.rootIdx) inst.qSmt
      (fun i j h => by have hv := congrArg Fin.val h; rw [atomWire_val, vBWire_val] at hv; omega)
      (fun i h => by have hv := congrArg Fin.val h; rw [vBWire_val, satOut_val] at hv; omega)
      (fun i h => by have hv := congrArg Fin.val h; rw [vBWire_val, qSmt_val] at hv; omega)
      (fun h => by have hv := congrArg Fin.val h; rw [satOut_val, qSmt_val] at hv; omega)
      y₂ hy₂_qSmt
  refine ⟨y₄, ?_, ?_⟩
  · unfold BVSMTInstance.forwardCircuit
    rw [Circuit.eval_append, Circuit.eval_append, Circuit.eval_append,
      hy₁_eval, hy₂_eval, hy₃_eval]
    exact hy₄_eval
  · apply Bool.eq_iff_iff.mpr
    rw [hy₄_smt, hy₂_sat]
    simp only [BVSMTInstance.isSolution, Bool.and_eq_true, decide_eq_true_eq]
    refine and_congr_right fun _ => forall_congr' fun i => ?_
    rw [hy₂_vB i]
    have ha : y₂ (inst.atomWire i) = (inst.atoms i).eval bvEnv := by
      apply Bool.eq_iff_iff.mpr
      rw [hy₂_atoms i, hy₁_bvEnv]
    rw [ha]

/-- **Full Quantum SMT Oracle Circuit $\Psi$ (Sections 3.1–3.5, `main.tex:167-176, 690-694`)**:
applies `forwardCircuit` (SAT + Theory + Consistency Extractor + first `(m+1)-CNOT`), `Z(q_SMT)`,
and `forwardCircuit.reverse` (second `(m+1)-CNOT` + reverse Consistency Extractor + reverse Theory
+ reverse SAT). -/
noncomputable def BVSMTInstance.oracleCircuit {w r m : ℕ} (inst : BVSMTInstance w r m) :
    Circuit inst.totalQubits :=
  inst.forwardCircuit ++ [zGate inst.qSmt] ++ inst.forwardCircuit.reverse

/-- **End-to-End Correctness of the Quantum SMT Oracle $\Psi$ (Sections 3.1–3.5)**:
On every computational basis input `|inst.initState vB bvEnv⟩`, `inst.oracleCircuit` multiplies the
state by `-1` iff `(vB, bvEnv)` is a consistent SMT solution (satisfying both `F_B(vB)` and
`∀ i, vB i = atom_i(bvEnv)`), multiplies non-solutions by `+1`, and restores all input and ancilla
qubits identically back to `inst.initState vB bvEnv`. -/
theorem theorem_smt_oracle_correctness {w r m : ℕ} (inst : BVSMTInstance w r m)
    (vB : Fin m → Bool) (bvEnv : Fin r → BitVec w) :
    Circuit.eval inst.oracleCircuit (ket (inst.initState vB bvEnv)) =
      (if inst.isSolution vB bvEnv then (-1 : ℂ) else 1) • ket (inst.initState vB bvEnv) := by
  obtain ⟨y, hy_eval, hy_smt⟩ := inst.eval_forwardCircuit_ket vB bvEnv
  have h := eval_compute_z_uncompute_ket inst.isSelfInverse_forwardCircuit inst.qSmt hy_eval
  rw [hy_smt] at h
  exact h

/-- **Superposition Correctness of the Full Quantum SMT Oracle $\Psi$ (`main.tex:167-176`)**:
Acting on an arbitrary superposition of `(vB, bvEnv)` assignments with clean ancillas,
`inst.oracleCircuit` flips the phase of every solution basis state and leaves every non-solution
basis state unchanged, with all ancillas cleanly uncomputed. -/
theorem theorem_smt_oracle_superposition {w r m : ℕ} (inst : BVSMTInstance w r m)
    (α : (Fin m → Bool) × (Fin r → BitVec w) → ℂ) :
    Circuit.eval inst.oracleCircuit
        (∑ p : (Fin m → Bool) × (Fin r → BitVec w), α p • ket (inst.initState p.1 p.2)) =
      ∑ p : (Fin m → Bool) × (Fin r → BitVec w),
        ((if inst.isSolution p.1 p.2 then (-1 : ℂ) else 1) * α p) •
          ket (inst.initState p.1 p.2) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, theorem_smt_oracle_correctness, smul_smul, mul_comm]

/-! ### Doubled-Search-Space Oracle with `q_addition` (Table 1, `main.tex:261-263, 762`) -/

/-- Tensor a quantum state `ψ : Qubits N` with a computational-basis qubit `|b⟩` on the extra
last wire `Fin.last N`. -/
private noncomputable def tensorBit {N : ℕ} (ψ : Qubits N) (b : Bool) : Qubits (N + 1) :=
  WithLp.toLp 2 fun s => if s (Fin.last N) = b then ψ.ofLp (fun i : Fin N => s i.castSucc) else 0

private theorem tensorBit_ket {N : ℕ} (x : Fin N → Bool) (b : Bool) :
    tensorBit (ket x) b = ket (Fin.snoc x b) := by
  ext s
  simp only [tensorBit, PiLp.toLp_apply, ket_apply]
  by_cases hb : s (Fin.last N) = b
  · have heq : ((fun i : Fin N => s i.castSucc) = x) ↔ (s = Fin.snoc x b) := by
      constructor
      · intro h
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · rw [Fin.snoc_last]; exact hb
        · rw [Fin.snoc_castSucc]; exact congrFun h j
      · intro h
        funext i
        rw [h, Fin.snoc_castSucc]
    simp [hb, heq]
  · have hne : s ≠ Fin.snoc x b := fun h => hb (by rw [h, Fin.snoc_last])
    simp [hb, hne]

private theorem tensorBit_sum {N : ℕ} {ι : Type*} (S : Finset ι) (f : ι → Qubits N) (b : Bool) :
    tensorBit (∑ i ∈ S, f i) b = ∑ i ∈ S, tensorBit (f i) b := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    ext s
    simp [tensorBit]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    ext s
    simp only [tensorBit, PiLp.toLp_apply, PiLp.add_apply]
    split_ifs <;> simp

private theorem tensorBit_smul {N : ℕ} (c : ℂ) (ψ : Qubits N) (b : Bool) :
    tensorBit (c • ψ) b = c • tensorBit ψ b := by
  ext s
  simp only [tensorBit, PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul]
  split_ifs <;> simp

private theorem ket_expansion {N : ℕ} (ψ : Qubits N) :
    ψ = ∑ x : Fin N → Bool, ψ.ofLp x • ket x := by
  have hofLp : ∀ (S : Finset (Fin N → Bool)) (f : (Fin N → Bool) → Qubits N)
      (s : Fin N → Bool), (∑ x ∈ S, f x).ofLp s = ∑ x ∈ S, (f x).ofLp s := by
    intro S f s
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]
  ext s
  rw [hofLp]
  simp only [PiLp.smul_apply, ket_apply, smul_eq_mul]
  rw [Finset.sum_eq_single s]
  · simp
  · intro x _ hxs
    simp [Ne.symm hxs]
  · intro hs
    exact absurd (Finset.mem_univ s) hs

/-- Lift a single placed gate on `N` qubits to `N + 1` qubits by appending the untouched `qAdd`
wire at index `Fin.last N`. -/
private noncomputable def liftPlacedGate {N : ℕ} (g : PlacedGate N) : PlacedGate (N + 1) where
  arity := g.arity
  gate := g.gate
  wires := g.wires.trans Fin.castSuccEmb

private theorem liftPlacedGate_eval_ket {N : ℕ} (g : PlacedGate N) (x : Fin N → Bool) (b : Bool) :
    (liftPlacedGate g).eval (ket (Fin.snoc (α := fun _ => Bool) x b)) =
      tensorBit (g.eval (ket x)) b := by
  have hcoeff : ∀ (M : ℕ) (pg : PlacedGate M) (a s : Fin M → Bool),
      (pg.eval (ket a)).ofLp s =
        if ∀ j : Fin M, (¬∃ k : Fin pg.arity, pg.wires k = j) → s j = a j then
          (pg.gate : Matrix _ _ ℂ) (s ∘ ⇑pg.wires) (a ∘ ⇑pg.wires)
        else 0 := by
    intro M pg a s
    rw [PlacedGate.eval, unitaryEquiv_apply]
    simp only [Matrix.mulVec, dotProduct, ket_apply]
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte, mul_one]
      exact PlacedGate.matrix_apply pg s a
    · intro c _ hca; simp [hca]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  ext s
  rw [hcoeff (N + 1) (liftPlacedGate g) (Fin.snoc (α := fun _ => Bool) x b) s]
  simp only [tensorBit, PiLp.toLp_apply, hcoeff N g x (fun i : Fin N => s i.castSucc)]
  have hlast_ne : ¬∃ k : Fin (liftPlacedGate g).arity,
      (liftPlacedGate g).wires k = Fin.last N := by
    rintro ⟨k, hk⟩
    exact Fin.castSucc_ne_last (g.wires k) hk
  by_cases hslast : s (Fin.last N) = b
  · have hcond :
        (∀ i : Fin (N + 1), (¬∃ k, (liftPlacedGate g).wires k = i) →
          s i = Fin.snoc (α := fun _ => Bool) x b i) ↔
        (∀ i : Fin N, (¬∃ k, g.wires k = i) → s i.castSucc = x i) := by
      constructor
      · intro h i hi
        have h' : ¬∃ k, (liftPlacedGate g).wires k = i.castSucc := by
          rintro ⟨k, hk⟩; exact hi ⟨k, Fin.castSucc_injective N hk⟩
        have := h i.castSucc h'
        simpa [Fin.snoc_castSucc] using this
      · intro h i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · intro _; rw [Fin.snoc_last]; exact hslast
        · intro hi
          rw [Fin.snoc_castSucc]
          exact h j fun ⟨k, hk⟩ => hi ⟨k, congrArg Fin.castSucc hk⟩
    simp only [hslast, ↓reduceIte]
    split_ifs with h1 h2 h3
    · have harg : (Fin.snoc (α := fun _ => Bool) x b ∘ ⇑(liftPlacedGate g).wires) =
          (x ∘ ⇑g.wires) := funext fun k => Fin.snoc_castSucc (α := fun _ => Bool) b x (g.wires k)
      rw [harg]
      rfl
    · exact absurd (hcond.mp h1) h2
    · exact absurd (hcond.mpr h3) h1
    · rfl
  · have hnot :
        ¬(∀ i : Fin (N + 1), (¬∃ k, (liftPlacedGate g).wires k = i) →
          s i = Fin.snoc (α := fun _ => Bool) x b i) := by
      intro h
      have := h (Fin.last N) hlast_ne
      rw [Fin.snoc_last] at this
      exact hslast this
    simp only [hslast, hnot, ↓reduceIte]

private theorem liftPlacedGate_eval_tensorBit {N : ℕ} (g : PlacedGate N) (ψ : Qubits N)
    (b : Bool) :
    (liftPlacedGate g).eval (tensorBit ψ b) = tensorBit (g.eval ψ) b := by
  conv_lhs => rw [ket_expansion ψ]
  conv_rhs => rw [ket_expansion ψ]
  rw [tensorBit_sum, map_sum, map_sum, tensorBit_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [tensorBit_smul, map_smul, map_smul, tensorBit_smul, tensorBit_ket,
    liftPlacedGate_eval_ket]

/-- Lift an entire circuit `C : Circuit N` to `N + 1` qubits, leaving wire `Fin.last N` untouched.
-/
private noncomputable def liftCircuit {N : ℕ} (C : Circuit N) : Circuit (N + 1) :=
  C.map liftPlacedGate

private theorem liftCircuit_reverse {N : ℕ} (C : Circuit N) :
    (liftCircuit C).reverse = liftCircuit C.reverse := by
  simp [liftCircuit, List.map_reverse]

private theorem liftCircuit_eval_tensorBit {N : ℕ} (C : Circuit N) (ψ : Qubits N) (b : Bool) :
    Circuit.eval (liftCircuit C) (tensorBit ψ b) = tensorBit (Circuit.eval C ψ) b := by
  induction C generalizing ψ with
  | nil => simp [liftCircuit]
  | cons g rest ih =>
    simp only [liftCircuit, List.map_cons, Circuit.eval_cons]
    rw [liftPlacedGate_eval_tensorBit]
    exact ih (g.eval ψ)

/-- Initial computational basis assignment for the doubled-search-space SMT oracle register on
`inst.totalQubits + 1` qubits, appending the `addition` qubit `qAdd` (`Fin.last inst.totalQubits`)
initialized to `addBit`. -/
def BVSMTInstance.initStateDoubled {w r m : ℕ} (inst : BVSMTInstance w r m)
    (vB : Fin m → Bool) (bvEnv : Fin r → BitVec w) (addBit : Bool) :
    Fin (inst.totalQubits + 1) → Bool :=
  Fin.snoc (inst.initState vB bvEnv) addBit

/-- **Doubled-Search-Space Quantum SMT Oracle Circuit (`Table 1`, `main.tex:261-263, 762`)**:
runs `forwardCircuit` on the first `totalQubits` wires, applies `CZ(q_addition, q_SMT)` so that
only solutions with `q_addition = 1` are inverted (halving the solution ratio to `M / (2N) ≤ 1/2`),
and runs the self-inverse reverse circuit. -/
noncomputable def BVSMTInstance.oracleCircuitDoubled {w r m : ℕ} (inst : BVSMTInstance w r m) :
    Circuit (inst.totalQubits + 1) :=
  let fwd := liftCircuit inst.forwardCircuit
  fwd ++
    [czGate (Fin.last inst.totalQubits) inst.qSmt.castSucc
      (Fin.castSucc_ne_last inst.qSmt).symm] ++
    fwd.reverse

/-- **Correctness of the Doubled-Search-Space Quantum SMT Oracle**:
`inst.oracleCircuitDoubled` applies `-1` phase iff `addBit = true ∧ inst.isSolution vB bvEnv = true`
and restores all input, addition, and ancilla qubits identically. -/
theorem theorem_smt_oracle_doubled_correctness {w r m : ℕ} (inst : BVSMTInstance w r m)
    (vB : Fin m → Bool) (bvEnv : Fin r → BitVec w) (addBit : Bool) :
    Circuit.eval inst.oracleCircuitDoubled (ket (inst.initStateDoubled vB bvEnv addBit)) =
      (if addBit && inst.isSolution vB bvEnv then (-1 : ℂ) else 1) •
        ket (inst.initStateDoubled vB bvEnv addBit) := by
  obtain ⟨y, hy_eval, hy_smt⟩ := inst.eval_forwardCircuit_ket vB bvEnv
  have hfwd : Circuit.eval (liftCircuit inst.forwardCircuit)
      (ket (inst.initStateDoubled vB bvEnv addBit)) = ket (Fin.snoc y addBit) := by
    unfold BVSMTInstance.initStateDoubled
    rw [← tensorBit_ket, liftCircuit_eval_tensorBit, hy_eval, tensorBit_ket]
  unfold BVSMTInstance.oracleCircuitDoubled
  rw [Circuit.eval_append, Circuit.eval_append, hfwd, Circuit.eval_cons, Circuit.eval_nil,
    eval_czGate_ket, map_smul, ← tensorBit_ket, liftCircuit_reverse, liftCircuit_eval_tensorBit,
    ← hy_eval, eval_reverse_cancel inst.isSelfInverse_forwardCircuit, tensorBit_ket]
  simp only [Fin.snoc_last, Fin.snoc_castSucc, hy_smt]
  rfl

/-! ### Grover Amplitude Amplification for the Quantum SMT Solver (Section 2 & Section 4) -/

/-- Size `N = 2^(m + r * w)` of the joint search space over `m` Boolean abstract variables and
`r` bit-vector variables of width `w`. -/
@[expose] def BVSMTInstance.searchSpaceSize {w r m : ℕ} (_inst : BVSMTInstance w r m) : ℕ :=
  2 ^ (m + r * w)

theorem BVSMTInstance.searchSpaceSize_pos {w r m : ℕ} (inst : BVSMTInstance w r m) :
    0 < inst.searchSpaceSize :=
  Nat.two_pow_pos (m + r * w)

/-- Explicit bijection between joint assignments `(vB, bvEnv)` and indices in
`Fin inst.searchSpaceSize`. -/
noncomputable def BVSMTInstance.assignmentEquiv {w r m : ℕ} (inst : BVSMTInstance w r m) :
    ((Fin m → Bool) × (Fin r → BitVec w)) ≃ Fin inst.searchSpaceSize :=
  Fintype.equivFinOfCardEq (by
    have hbv : Fintype.card (BitVec w) = 2 ^ w := by
      rw [Fintype.card_congr (Cslib.BitString.equivBitVec (w := w)).symm]
      simp [Cslib.BitString]
    simp only [BVSMTInstance.searchSpaceSize, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, hbv]
    rw [← pow_mul, ← pow_add, Nat.mul_comm])

/-- Boolean solution oracle predicate `Fin N → Bool` induced by `inst.isSolution`, matching the
phase oracle implemented by `inst.oracleCircuit` (`theorem_smt_oracle_correctness`). -/
noncomputable def BVSMTInstance.solutionPredicate {w r m : ℕ} (inst : BVSMTInstance w r m) :
    Fin inst.searchSpaceSize → Bool :=
  fun idx =>
    let p := inst.assignmentEquiv.symm idx
    inst.isSolution p.1 p.2

/-- Exact number `M` of consistent SMT solutions `(vB, bvEnv)` in the search space of size
`N = 2^(m + r * w)`. -/
noncomputable def BVSMTInstance.solutionCount {w r m : ℕ} (inst : BVSMTInstance w r m) : ℕ :=
  Cslib.BitString.weight inst.solutionPredicate

/-- `inst.solutionCount` equals the cardinality of the set of consistent joint assignments
`(vB, bvEnv)` satisfying `inst.isSolution vB bvEnv = true`. -/
theorem BVSMTInstance.solutionCount_eq_card {w r m : ℕ} (inst : BVSMTInstance w r m) :
    inst.solutionCount =
      (Finset.univ.filter fun p : (Fin m → Bool) × (Fin r → BitVec w) =>
        inst.isSolution p.1 p.2 = true).card := by
  unfold BVSMTInstance.solutionCount BVSMTInstance.solutionPredicate
  rw [Cslib.BitString.weight]
  refine Finset.card_bij (fun idx _ => inst.assignmentEquiv.symm idx) ?_ ?_ ?_
  · intro idx hidx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
    exact hidx
  · intro i₁ _ i₂ _ h
    exact inst.assignmentEquiv.symm.injective h
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨inst.assignmentEquiv p, ?_, Equiv.symm_apply_apply _ p⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
    exact hp

/-- **Grover Amplitude Amplification for the Quantum SMT Solver**:
Using `Cslib.Quantum.run_grover_of_weight`, after `k` Grover iterations with the SMT phase oracle
`inst.solutionPredicate` over the `N = 2^(m + r * w)` search space, the total measurement
probability of obtaining a consistent SMT solution is `sin²((2k + 1) θ)` when `M > 0` (where
`θ = arcsin(√(M / N))`), and `0` when the instance is unsatisfiable (`M = 0`). -/
theorem theorem_smt_grover_amplification {w r m : ℕ} (inst : BVSMTInstance w r m) (k : ℕ) :
    (∑ idx ∈ Finset.univ.filter (fun idx => inst.solutionPredicate idx = true),
        regProb (run (grover inst.searchSpaceSize) (uniform inst.searchSpaceSize)
          inst.solutionPredicate k) idx) =
      if inst.solutionCount = 0 then 0
      else Real.sin ((2 * k + 1) * searchAngle inst.searchSpaceSize inst.solutionCount) ^ 2 := by
  set N := inst.searchSpaceSize
  set x := inst.solutionPredicate
  set M := inst.solutionCount
  have hN : 0 < N := inst.searchSpaceSize_pos
  have hM : M = Cslib.BitString.weight x := rfl
  have hterm : ∀ idx ∈ Finset.univ.filter (fun idx => x idx = true),
      regProb (run (grover N) (uniform N) x k) idx =
        Real.sin ((2 * k + 1) * searchAngle N M) ^ 2 / M := by
    intro idx hidx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
    rw [regProb_eq_sum]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.univ_unit, Finset.sum_singleton,
      run_grover_of_weight hN x k, groverControl_mk, ite_true, Bool.false_eq_true, ite_false,
      hidx, norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, div_pow, ← hM]
    rw [Real.sq_sqrt (Nat.cast_nonneg M)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const]
  have hcard : (Finset.univ.filter (fun idx => x idx = true)).card = M := rfl
  rw [hcard, nsmul_eq_mul]
  by_cases hM0 : M = 0
  · simp [hM0]
  · have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM0
    simp only [hM0, ↓reduceIte]
    rw [mul_div_cancel₀ _ hM_ne]

/-- **Grover Optimal Iteration Count and Success Probability (`main.tex:259-260, 811`)**:
Whenever the SMT instance is satisfiable (`0 < M`), choosing `T = ⌊π / (4θ)⌋₊` Grover iterations
(where `θ = arcsin(√(M / N))`) satisfies:
1. `T ≤ (π / 4) * √(N / M)`, and
2. the total probability of measuring a consistent SMT solution after `T` iterations is at least
   `1 - M / N`. -/
theorem theorem_smt_grover_optimal_iterations {w r m : ℕ} (inst : BVSMTInstance w r m)
    (hsat : 0 < inst.solutionCount) :
    let N := inst.searchSpaceSize
    let M := inst.solutionCount
    let θ := searchAngle N M
    let T := ⌊Real.pi / (4 * θ)⌋₊
    (T : ℝ) ≤ Real.pi / 4 * Real.sqrt ((N : ℝ) / M) ∧
    1 - (M : ℝ) / N ≤
      ∑ idx ∈ Finset.univ.filter (fun idx => inst.solutionPredicate idx = true),
        regProb (run (grover N) (uniform N) inst.solutionPredicate T) idx := by
  intro N M θ T
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr inst.searchSpaceSize_pos
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hsat
  have hMN : M ≤ N := Cslib.BitString.weight_le_length inst.solutionPredicate
  have hratio_pos : 0 < (M : ℝ) / N := div_pos hM0 hN0
  have hs : Real.sin θ = Real.sqrt ((M : ℝ) / N) := sin_searchAngle hMN
  have hθ0 : 0 < θ := Real.arcsin_pos.mpr (Real.sqrt_pos.mpr hratio_pos)
  have hθpi : θ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hsinθ : Real.sin θ ≤ θ := Real.sin_le hθ0.le
  have hT1 : (T : ℝ) ≤ Real.pi / (4 * θ) := Nat.floor_le (by positivity)
  have hT2 : Real.pi / (4 * θ) < T + 1 := Nat.lt_floor_add_one _
  refine ⟨?_, ?_⟩
  · calc
      (T : ℝ) ≤ Real.pi / (4 * θ) := hT1
      _ ≤ Real.pi / (4 * Real.sin θ) := by gcongr; rw [hs]; positivity
      _ = Real.pi / 4 * Real.sqrt ((N : ℝ) / M) := by
        rw [hs, Real.sqrt_div hM0.le, Real.sqrt_div hN0.le]
        have hsM : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM0).ne'
        have hsN : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN0).ne'
        field_simp
  · rw [theorem_smt_grover_amplification]
    have hMne : inst.solutionCount ≠ 0 := hsat.ne'
    simp only [hMne, ↓reduceIte]
    set y := (2 * (T : ℝ) + 1) * θ
    have hy1 : y ≤ Real.pi / 2 + θ := by
      nlinarith [(le_div_iff₀ (by positivity)).mp hT1,
        show y = (2 * (T : ℝ) + 1) * θ from rfl]
    have hy2 : Real.pi / 2 - θ < y := by
      nlinarith [(div_lt_iff₀ (by positivity)).mp hT2,
        show y = (2 * (T : ℝ) + 1) * θ from rfl]
    have hcos : Real.cos y ^ 2 ≤ Real.sin θ ^ 2 := by
      rw [← Real.sin_pi_div_two_sub]
      have h1 : Real.sin (Real.pi / 2 - y) ≤ Real.sin θ :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hθpi (by linarith)
      have h2 : -Real.sin θ ≤ Real.sin (Real.pi / 2 - y) := by
        rw [← Real.sin_neg]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      nlinarith
    rw [hs, Real.sq_sqrt hratio_pos.le] at hcos
    nlinarith [Real.sin_sq_add_cos_sq y]

/-- Doubled search space oracle predicate with the `addition` qubit (`Fin (2 * N)`), marking
exactly the pairs `(true, idx)` with `inst.solutionPredicate idx = true`. -/
noncomputable def BVSMTInstance.doubledSolutionPredicate {w r m : ℕ} (inst : BVSMTInstance w r m) :
    Fin (2 * inst.searchSpaceSize) → Bool :=
  fun q =>
    let p := (finProdFinEquiv (m := 2) (n := inst.searchSpaceSize)).symm q
    decide (p.1 = 1) && inst.solutionPredicate p.2

/-- Adding the `addition` qubit (`q_addition`) preserves the exact solution count `M` while
doubling the search space to `2 * N`, ensuring `2 * M ≤ 2 * N`, i.e., `M / (2N) ≤ 1/2`
(`main.tex:261-263, 762`). -/
theorem BVSMTInstance.doubledSolutionPredicate_weight {w r m : ℕ} (inst : BVSMTInstance w r m) :
    Cslib.BitString.weight inst.doubledSolutionPredicate = inst.solutionCount := by
  unfold BVSMTInstance.doubledSolutionPredicate BVSMTInstance.solutionCount
  simp only [Cslib.BitString.weight]
  refine Finset.card_bij
    (fun q _ => ((finProdFinEquiv (m := 2) (n := inst.searchSpaceSize)).symm q).2) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
      decide_eq_true_eq] at hq ⊢
    exact hq.2
  · intro q₁ hq₁ q₂ hq₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
      decide_eq_true_eq] at hq₁ hq₂
    apply (finProdFinEquiv (m := 2) (n := inst.searchSpaceSize)).symm.injective
    exact Prod.ext (hq₁.1.trans hq₂.1.symm) heq
  · intro idx hidx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
    refine ⟨finProdFinEquiv (1, idx), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply,
        Bool.and_eq_true, decide_eq_true_eq]
      exact hidx
    · simp

/-- **Doubled-Search-Space Minority Guarantee (`main.tex:261-263, 762`)**:
With `q_addition`, the marked fraction `M / (2N)` is always at most `1 / 2`, so for any satisfiable
SMT instance (even a tautology with `M = N`), `T = ⌊π / (4θ₂)⌋₊` Grover iterations achieve success
probability at least `1 / 2`. -/
theorem theorem_smt_grover_doubled_half_bound {w r m : ℕ} (inst : BVSMTInstance w r m)
    (hsat : 0 < inst.solutionCount) :
    let N2 := 2 * inst.searchSpaceSize
    let M := inst.solutionCount
    let θ₂ := searchAngle N2 M
    let T₂ := ⌊Real.pi / (4 * θ₂)⌋₊
    2 * M ≤ N2 ∧
    (1 / 2 : ℝ) ≤
      ∑ idx ∈ Finset.univ.filter (fun idx => inst.doubledSolutionPredicate idx = true),
        regProb (run (grover N2) (uniform N2) inst.doubledSolutionPredicate T₂) idx := by
  intro N2 M θ₂ T₂
  have hMN : M ≤ inst.searchSpaceSize := Cslib.BitString.weight_le_length inst.solutionPredicate
  have h2M : 2 * M ≤ N2 := by omega
  have hN2pos : 0 < N2 := by have := inst.searchSpaceSize_pos; omega
  have hN2 : (0 : ℝ) < N2 := Nat.cast_pos.mpr hN2pos
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.mpr hsat
  have hMleN2 : M ≤ N2 := by omega
  have hratio_pos : 0 < (M : ℝ) / N2 := div_pos hM0 hN2
  have hratio_le : (M : ℝ) / N2 ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hN2 (by norm_num : (0 : ℝ) < 2)]
    have : (2 * M : ℝ) ≤ (N2 : ℝ) := by exact_mod_cast h2M
    linarith
  have hs : Real.sin θ₂ = Real.sqrt ((M : ℝ) / N2) := sin_searchAngle hMleN2
  have hθ0 : 0 < θ₂ := Real.arcsin_pos.mpr (Real.sqrt_pos.mpr hratio_pos)
  have hθpi : θ₂ ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hT1 : (T₂ : ℝ) ≤ Real.pi / (4 * θ₂) := Nat.floor_le (by positivity)
  have hT2 : Real.pi / (4 * θ₂) < T₂ + 1 := Nat.lt_floor_add_one _
  refine ⟨h2M, ?_⟩
  have hwt : Cslib.BitString.weight inst.doubledSolutionPredicate = M :=
    inst.doubledSolutionPredicate_weight
  have hprob :
      (∑ idx ∈ Finset.univ.filter (fun idx => inst.doubledSolutionPredicate idx = true),
        regProb (run (grover N2) (uniform N2) inst.doubledSolutionPredicate T₂) idx) =
      Real.sin ((2 * T₂ + 1) * θ₂) ^ 2 := by
    have hterm : ∀ idx ∈ Finset.univ.filter (fun idx => inst.doubledSolutionPredicate idx = true),
        regProb (run (grover N2) (uniform N2) inst.doubledSolutionPredicate T₂) idx =
          Real.sin ((2 * T₂ + 1) * θ₂) ^ 2 / M := by
      intro idx hidx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
      rw [regProb_eq_sum]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.univ_unit, Finset.sum_singleton,
        run_grover_of_weight hN2pos inst.doubledSolutionPredicate T₂, groverControl_mk, ite_true,
        Bool.false_eq_true, ite_false, hidx, norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, hwt]
      rw [Real.sq_sqrt (Nat.cast_nonneg M)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const]
    have hcard : (Finset.univ.filter
        (fun idx => inst.doubledSolutionPredicate idx = true)).card = M := hwt
    rw [hcard, nsmul_eq_mul]
    have hMne : (M : ℝ) ≠ 0 := hM0.ne'
    field_simp
  rw [hprob]
  set y := (2 * (T₂ : ℝ) + 1) * θ₂
  have hy1 : y ≤ Real.pi / 2 + θ₂ := by
    nlinarith [(le_div_iff₀ (by positivity)).mp hT1,
      show y = (2 * (T₂ : ℝ) + 1) * θ₂ from rfl]
  have hy2 : Real.pi / 2 - θ₂ < y := by
    nlinarith [(div_lt_iff₀ (by positivity)).mp hT2,
      show y = (2 * (T₂ : ℝ) + 1) * θ₂ from rfl]
  have hcos : Real.cos y ^ 2 ≤ Real.sin θ₂ ^ 2 := by
    rw [← Real.sin_pi_div_two_sub]
    have h1 : Real.sin (Real.pi / 2 - y) ≤ Real.sin θ₂ :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hθpi (by linarith)
    have h2 : -Real.sin θ₂ ≤ Real.sin (Real.pi / 2 - y) := by
      rw [← Real.sin_neg]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    nlinarith
  rw [hs, Real.sq_sqrt hratio_pos.le] at hcos
  nlinarith [Real.sin_sq_add_cos_sq y]

end Papers.arxiv_2303_09353

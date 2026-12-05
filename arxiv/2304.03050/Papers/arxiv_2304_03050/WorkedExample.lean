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

public import Papers.arxiv_2304_03050.StringMatching
import Mathlib.Tactic.FinCases

/-!
# Worked Example Verification (`N = 8, M = 5`, §3.2)

Formalizes the complete worked example in Section 3.2 (`main.tex:413-486`) of Amit Saha and
Om Khanna (`arXiv:2304.03050`):
text length `N = 8`, pattern length `M = 5`, `N - M + 1 = 4 = 2^2` valid shift offsets
(`n = 2` index qubits), `⌊8 / 2⌋ = 4` ancilla qubits, and `1` output qubit (`20` total physical
ququarts), with a unique match at offset `k = 2` (`|10⟩` in binary).

## Main definitions

* `ExampleLetter`, `exampleCharsText`, `exampleCharsPattern`: symbolic text `ABCDEFGH` and pattern
  `CDEFG` (`main.tex:413-453`).
* `exampleBinText`, `exampleBinPattern`: concrete binary instance with unique match at `k = 2`.

## Main results

* `exampleChars_halvingShift_steps`: verifies the 3-layer halving SWAP trace
  `ABCDEFGH ↦ BADCFEHG ↦ BCDAFGHE ↦ BCDEFGHA` (`main.tex:421-447`).
* `exampleChars_unique_match_at_two`: `CDEFG` matches `ABCDEFGH` uniquely at shift `k = 2`.
* `groverAngle_four`, `groverIterations_four`: exact Grover rotation angle `π / 6` and exact
  optimal iteration count `⌊π / (4 * (π / 6))⌋₊ = 1`.
* `workedExample_exact_certainty`: for **any** binary text `t : Fin 8 → Bool` and pattern
  `p : Fin 5 → Bool` with unique match at `z = 2`, a single Grover iteration finds `z = 2` with
  **exact probability `1`** (`main.tex:482-486`), and `stringMatchPhaseOracleCircuit 2 8 5` flips
  precisely the `|10⟩` phase with `0` T gates and `4` ancillas.
-/

public section

namespace Papers.arxiv_2304_03050

open Cslib.Quantum

/-! ### 1. Symbolic Worked Example (`ABCDEFGH` / `CDEFG`, `main.tex:413-453`) -/

/-- Eight-letter alphabet `{A, B, C, D, E, F, G, H}` for the Section 3.2 worked example. -/
inductive ExampleLetter where
  | A | B | C | D | E | F | G | H
  deriving DecidableEq

/-- Symbolic length-8 text `T = ABCDEFGH` (`main.tex:413`). -/
def exampleCharsText : Fin 8 → ExampleLetter
  | ⟨0, _⟩ => .A
  | ⟨1, _⟩ => .B
  | ⟨2, _⟩ => .C
  | ⟨3, _⟩ => .D
  | ⟨4, _⟩ => .E
  | ⟨5, _⟩ => .F
  | ⟨6, _⟩ => .G
  | ⟨7, _⟩ => .H

/-- Symbolic length-5 pattern `P = CDEFG` (`main.tex:413`). -/
def exampleCharsPattern : Fin 5 → ExampleLetter
  | ⟨0, _⟩ => .C
  | ⟨1, _⟩ => .D
  | ⟨2, _⟩ => .E
  | ⟨3, _⟩ => .F
  | ⟨4, _⟩ => .G

/-- Exact 3-layer halving SWAP trace on `ABCDEFGH`:
Layer 1 (`4` swaps): `BADCFEHG`; Layer 2 (`2` swaps): `BCDAFGHE`; Layer 3 (`1` swap): `BCDEFGHA`
(`main.tex:421-447`). -/
theorem exampleChars_halvingShift_steps :
    (fun i ↦ applySwapPairs halvingShift8Layer1 exampleCharsText i) =
      (fun i : Fin 8 ↦ match i with
        | ⟨0, _⟩ => .B | ⟨1, _⟩ => .A | ⟨2, _⟩ => .D | ⟨3, _⟩ => .C
        | ⟨4, _⟩ => .F | ⟨5, _⟩ => .E | ⟨6, _⟩ => .H | ⟨7, _⟩ => .G) ∧
    (fun i ↦ applySwapPairs halvingShift8Layer2
        (applySwapPairs halvingShift8Layer1 exampleCharsText) i) =
      (fun i : Fin 8 ↦ match i with
        | ⟨0, _⟩ => .B | ⟨1, _⟩ => .C | ⟨2, _⟩ => .D | ⟨3, _⟩ => .A
        | ⟨4, _⟩ => .F | ⟨5, _⟩ => .G | ⟨6, _⟩ => .H | ⟨7, _⟩ => .E) ∧
    halvingShift8 exampleCharsText = shiftStringLeft 1 exampleCharsText := by
  refine ⟨?_, ?_, halvingShift8_eq_shiftStringLeft_one exampleCharsText⟩
  · funext i
    rw [halvingShift8Layer1_apply]
    fin_cases i <;> rfl
  · funext i
    rw [halvingShift8Layer2_apply, halvingShift8Layer1_apply]
    fin_cases i <;> rfl

/-- In `ABCDEFGH`, the pattern `CDEFG` matches at shift `k ∈ Fin 4` iff `k = 2`
(`main.tex:450-453`). -/
theorem exampleChars_unique_match_at_two (k : Fin 4) :
    (∀ j : Fin 5, shiftStringLeft k.val exampleCharsText ⟨j.val, by omega⟩ =
      exampleCharsPattern j) ↔ k = ⟨2, by omega⟩ := by
  have hrew : ∀ j : Fin 5,
      shiftStringLeft k.val exampleCharsText ⟨j.val, by omega⟩ =
        exampleCharsText ⟨j.val + k.val, by omega⟩ := fun j ↦
    shiftStringLeft_apply_no_wrap k.val exampleCharsText ⟨j.val, by omega⟩ (by dsimp only; omega)
  simp only [hrew]
  fin_cases k
  · constructor
    · intro h; have h0 := h ⟨0, by omega⟩; cases h0
    · intro h; cases h
  · constructor
    · intro h; have h0 := h ⟨0, by omega⟩; cases h0
    · intro h; cases h
  · constructor
    · intro _; rfl
    · intro _ j; fin_cases j <;> rfl
  · constructor
    · intro h; have h0 := h ⟨0, by omega⟩; cases h0
    · intro h; cases h

/-! ### 2. Exact Grover Angle and Single-Iteration Certainty for `N - M + 1 = 4` -/

/-- Exact Grover rotation angle for search space size `K = 4`:
`arcsin(1 / √4) = arcsin(1 / 2) = π / 6`. -/
theorem groverAngle_four : Cslib.Quantum.groverAngle 4 = Real.pi / 6 := by
  rw [Cslib.Quantum.groverAngle]
  have hsqrt : (Real.sqrt (4 : ℕ))⁻¹ = (1 / 2 : ℝ) := by
    rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [hsqrt, ← Real.sin_pi_div_six,
    Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

/-- Exact optimal Grover iteration count for `K = 4`: `⌊π / (4 * (π / 6))⌋₊ = ⌊3 / 2⌋₊ = 1`
(`main.tex:482-486`). -/
theorem groverIterations_four :
    ⌊Real.pi / (4 * Cslib.Quantum.groverAngle 4)⌋₊ = 1 := by
  rw [groverAngle_four]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hval : Real.pi / (4 * (Real.pi / 6)) = (3 / 2 : ℝ) := by field_simp [hpi]; ring
  rw [hval]
  rw [Nat.floor_eq_iff (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  norm_num

/-- **Exact certainty for any `(N = 8, M = 5)` unique-match instance (`main.tex:482-486`)**:
after `1` Grover iteration, the measurement probability of the unique match `z : Fin 4` is
**identically `1`**, while the physical intermediate-ququart phase oracle uses `0` T gates, `4`
ancillas (`totalWires 2 8 5 = 20`), and negates precisely the marked amplitude. -/
theorem workedExample_exact_certainty (t : Fin 8 → Bool) (p : Fin 5 → Bool)
    (z : Fin (8 - 5 + 1)) (huniq : ∀ k : Fin (8 - 5 + 1), IsMatchAt t p k.val ↔ k = z) :
    Cslib.Quantum.regProb
      (Cslib.Quantum.run (Cslib.Quantum.grover (8 - 5 + 1))
        (Cslib.Quantum.uniform (8 - 5 + 1)) (matchOracleBits t p (by omega)) 1) z = 1 ∧
    totalWires 2 8 5 = 20 ∧
    (stringMatchPhaseOracleCircuit 2 8 5 (by omega) (by omega)).tGateCount = 0 ∧
    (∀ k : Fin 2 → Bool,
      (stringMatchPhaseOracleCircuit 2 8 5 (by omega) (by omega)).eval
        (minusOutState k t p (fun _ ↦ false)) =
        (if indexVal k = z.val then (-1 : ℂ) else 1) • minusOutState k t p (fun _ ↦ false)) := by
  refine ⟨?_, by decide, stringMatchPhaseOracle_tGateCount 2 8 5 (by omega) (by omega), ?_⟩
  · rw [stringMatch_grover_prob (by omega) (by omega) t p z huniq 1]
    have h4 : (8 - 5 + 1 : ℕ) = 4 := rfl
    rw [h4, groverAngle_four]
    have harg : (2 * (1 : ℕ) + 1 : ℝ) * (Real.pi / 6) = Real.pi / 2 := by ring
    rw [harg, Real.sin_pi_div_two]
    norm_num
  · intro k
    have hk_lt : indexVal k < 4 := by simpa using indexVal_lt k
    have hk_le : indexVal k + 5 ≤ 8 := by omega
    rw [stringMatchPhaseOracle_eval_minusOut 2 8 5 (by omega) (by omega) k hk_le t p]
    have hiff : matchBit t p (indexVal k) = true ↔ indexVal k = z.val := by
      rw [matchBit_eq_true_iff]
      have hfin := huniq ⟨indexVal k, by omega⟩
      simpa [Fin.ext_iff] using hfin
    by_cases heq : indexVal k = z.val
    · have ht : matchBit t p (indexVal k) = true := hiff.mpr heq
      rw [ht]
      simp [heq]
    · have hf : matchBit t p (indexVal k) = false :=
        Bool.eq_false_iff.mpr (mt hiff.mp heq)
      rw [hf]
      simp [heq]

/-- Concrete binary text (`00101100`) for the `N = 8, M = 5` worked example. -/
def exampleBinText : Fin 8 → Bool :=
  fun i ↦ decide (i.val = 2 ∨ i.val = 4 ∨ i.val = 5)

/-- Concrete binary pattern (`10110`) matching `exampleBinText` uniquely at `z = 2` (`|10⟩`). -/
def exampleBinPattern : Fin 5 → Bool :=
  fun j ↦ decide (j.val = 0 ∨ j.val = 2 ∨ j.val = 3)

/-- The concrete binary pattern `10110` matches `00101100` uniquely at shift `k = 2`. -/
theorem exampleBin_unique_match_at_two (k : Fin (8 - 5 + 1)) :
    IsMatchAt exampleBinText exampleBinPattern k.val ↔ k = ⟨2, by omega⟩ := by
  rw [← xorMatches_iff_isMatchAt exampleBinText exampleBinPattern k.val (by omega)]
  have hrew : ∀ j : Fin 5,
      shiftStringLeft k.val exampleBinText ⟨j.val, by omega⟩ =
        exampleBinText ⟨j.val + k.val, by omega⟩ := fun j ↦
    shiftStringLeft_apply_no_wrap k.val exampleBinText ⟨j.val, by omega⟩ (by dsimp only; omega)
  simp only [hrew]
  fin_cases k <;> simp [exampleBinText, exampleBinPattern, Fin.forall_fin_succ]

/-- End-to-end instantiation of `workedExample_exact_certainty` on `exampleBinText` and
`exampleBinPattern` (index `z = 2`, bitstring `|10⟩`: `k 0 = false`, `k 1 = true`,
`indexVal k = 2`, exact success probability `1` in `1` Grover iteration). -/
theorem exampleBin_end_to_end :
    let z : Fin (8 - 5 + 1) := ⟨2, by omega⟩
    let k₂ : Fin 2 → Bool := fun j ↦ decide (j.val = 1)
    indexVal k₂ = 2 ∧
    Cslib.Quantum.regProb
      (Cslib.Quantum.run (Cslib.Quantum.grover (8 - 5 + 1))
        (Cslib.Quantum.uniform (8 - 5 + 1))
        (matchOracleBits exampleBinText exampleBinPattern (by omega))
        ⌊Real.pi / (4 * Cslib.Quantum.groverAngle (8 - 5 + 1))⌋₊) z = 1 ∧
    (stringMatchPhaseOracleCircuit 2 8 5 (by omega) (by omega)).eval
      (minusOutState k₂ exampleBinText exampleBinPattern (fun _ ↦ false)) =
      (-1 : ℂ) • minusOutState k₂ exampleBinText exampleBinPattern (fun _ ↦ false) := by
  have hcert := workedExample_exact_certainty exampleBinText exampleBinPattern
    ⟨2, by omega⟩ exampleBin_unique_match_at_two
  have hk2 : indexVal (fun j : Fin 2 ↦ decide (j.val = 1)) = 2 := by
    rw [indexVal_succ, indexVal_succ, indexVal_zero]
    decide
  refine ⟨hk2, ?_, ?_⟩
  · have hiters : ⌊Real.pi / (4 * Cslib.Quantum.groverAngle (8 - 5 + 1))⌋₊ = 1 :=
      groverIterations_four
    rw [hiters]
    exact hcert.1
  · have hphase := hcert.2.2.2 (fun j : Fin 2 ↦ decide (j.val = 1))
    simpa [hk2] using hphase

end Papers.arxiv_2304_03050

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenhao Shi, Hao Chen, Ruibang Liu,
   Guoqiang Li, "Data-Flow-Based Normalization Generation Algorithm of R1CS for Zero-Knowledge
   Proof", arXiv:2309.04274, https://arxiv.org/abs/2309.04274. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_04274.Defs
public import Papers.arxiv_2309_04274.Normalization
public import Papers.arxiv_2309_04274.RNodeGraph
public import Papers.arxiv_2309_04274.WeightedPageRank

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Worked Examples and Non-Degenerate Witnesses (`arXiv:2309.04274`)

This module formalizes every concrete worked example in Sections 3, 4.1, and 4.6 of Shi, Chen,
Liu, and Li (`arXiv:2309.04274`, `main.tex`) together with
unconditional non-degenerate intended-domain witnesses for the main structures and theorems:

* Section 3 (`main.tex:272-290` → `main.tex:345-360`): Vitalik's `x^3 + x + 5 = out` R1CS
  (`4 × 6` input matrices) and its normalized paradigm (`3 × 5` output matrices), proving exact
  semantic equivalence over any commutative ring, Requirement-2 failure of the input, full
  `IsParadigm` satisfaction of the output over `PrimeField 7`, exact linear-tile variance weight
  `76 / 9`, and an explicit 8-gate `ArithmeticCircuit 1` (built on `Cslib.Circuits.Circuit`)
  computing `x^3 + x + 5`.
* Section 4.1 (`main.tex:411-458`): the 3-stage linear constraint merging example
  (`1 + x₁ = x₂, x₁ + x₂ = x₃ ⇒ 1 + 2 x₁ = x₃`), proving exact interface equivalence across all
  three stages.
* Section 4.6 (`main.tex:566-599`): the two `3 × 6` R1CS systems differing by swapping newly
  introduced linear variables, proving their `VarPermEquiv` equivalence and verifying that the
  Section 4.6 coefficient rule strictly breaks the tie.
* Joint non-degenerate canonicality witness applying `canonicalizeR1CS_unique_of_injective` to a
  nontrivially permuted and swapped variant of `vitalikParadigmR1CS (PrimeField 7)`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2309_04274

/-! ### Section 3: Vitalik's `x^3 + x + 5 = out` R1CS and Paradigm (`main.tex:272-360`) -/

section VitalikExample

variable (F : Type*) [CommRing F]

/-- Input R1CS from Section 3 (`main.tex:272-290`), with 4 constraints and 5 variables
`(1, x, out, sym₁, y, sym₂)` encoding `x^3 + x + 5 = out`. -/
def vitalikInputR1CS : R1CS F 4 5 where
  A := Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => 1
    | 1, 3 => 1
    | 2, 1 => 1
    | 2, 4 => 1
    | 3, 0 => 5
    | 3, 5 => 1
    | _, _ => 0
  B := Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => 1
    | 1, 1 => 1
    | 2, 0 => 1
    | 3, 0 => 1
    | _, _ => 0
  C := Matrix.of fun i j ↦
    match i, j with
    | 0, 3 => 1
    | 1, 4 => 1
    | 2, 5 => 1
    | 3, 2 => 1
    | _, _ => 0

/-- Output R1CS paradigm from Section 3 (`main.tex:345-360`), with 3 constraints and 4 variables
`(1, v₁, v₂, v₃, v₄)` representing `(1, x, x², x³, out)`. -/
def vitalikParadigmR1CS : R1CS F 3 4 where
  A := Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => 1
    | 1, 1 => 1
    | 2, 0 => 5
    | 2, 1 => 1
    | 2, 3 => 1
    | 2, 4 => -1
    | _, _ => 0
  B := Matrix.of fun i j ↦
    match i, j with
    | 0, 2 => 1
    | 1, 1 => 1
    | 2, 0 => 1
    | _, _ => 0
  C := Matrix.of fun i j ↦
    match i, j with
    | 0, 3 => 1
    | 1, 2 => 1
    | _, _ => 0

variable {F}

/-- Exact solution characterization of `vitalikInputR1CS` (`main.tex:272-290`). -/
theorem vitalikInputR1CS_satisfies_iff (x : Fin 6 → F) :
    (vitalikInputR1CS F).Satisfies x ↔
      x 0 = 1 ∧ x 3 = x 1 ^ 2 ∧ x 4 = x 1 ^ 3 ∧ x 5 = x 1 + x 1 ^ 3 ∧
        x 2 = x 1 ^ 3 + x 1 + 5 := by
  rw [R1CS.satisfies_iff]
  have hr0 : (vitalikInputR1CS F).SatisfiesRow 0 x ↔ x 1 * x 1 = x 3 := by
    simp [R1CS.satisfiesRow_iff, vitalikInputR1CS, dotProduct, Fin.sum_univ_six]
  have hr1 : (vitalikInputR1CS F).SatisfiesRow 1 x ↔ x 3 * x 1 = x 4 := by
    simp [R1CS.satisfiesRow_iff, vitalikInputR1CS, dotProduct, Fin.sum_univ_six]
  have hr2 : (vitalikInputR1CS F).SatisfiesRow 2 x ↔ (x 1 + x 4) * x 0 = x 5 := by
    simp [R1CS.satisfiesRow_iff, vitalikInputR1CS, dotProduct, Fin.sum_univ_six]
  have hr3 : (vitalikInputR1CS F).SatisfiesRow 3 x ↔ (5 * x 0 + x 5) * x 0 = x 2 := by
    simp [R1CS.satisfiesRow_iff, vitalikInputR1CS, dotProduct, Fin.sum_univ_six]
  constructor
  · rintro ⟨hx0, hrows⟩
    have h0 := hr0.mp (hrows 0)
    have h1 := hr1.mp (hrows 1)
    have h2 := hr2.mp (hrows 2)
    have h3 := hr3.mp (hrows 3)
    rw [hx0, mul_one] at h2 h3
    refine ⟨hx0, ?_, ?_, ?_, ?_⟩
    · rw [← h0]; ring
    · rw [← h1, ← h0]; ring
    · rw [← h2, ← h1, ← h0]; ring
    · rw [← h3, ← h2, ← h1, ← h0]; ring
  · rintro ⟨hx0, h3, h4, h5, h2⟩
    refine ⟨hx0, fun i ↦ ?_⟩
    fin_cases i
    · exact hr0.mpr (by rw [h3]; ring)
    · exact hr1.mpr (by rw [h3, h4]; ring)
    · exact hr2.mpr (by rw [hx0, h4, h5]; ring)
    · exact hr3.mpr (by rw [hx0, h5, h2]; ring)

/-- Exact solution characterization of `vitalikParadigmR1CS` (`main.tex:345-360`). -/
theorem vitalikParadigmR1CS_satisfies_iff (v : Fin 5 → F) :
    (vitalikParadigmR1CS F).Satisfies v ↔
      v 0 = 1 ∧ v 2 = v 1 ^ 2 ∧ v 3 = v 1 ^ 3 ∧ v 4 = v 1 ^ 3 + v 1 + 5 := by
  rw [R1CS.satisfies_iff]
  have hr0 : (vitalikParadigmR1CS F).SatisfiesRow 0 v ↔ v 1 * v 2 = v 3 := by
    simp [R1CS.satisfiesRow_iff, vitalikParadigmR1CS, dotProduct, Fin.sum_univ_five]
  have hr1 : (vitalikParadigmR1CS F).SatisfiesRow 1 v ↔ v 1 * v 1 = v 2 := by
    simp [R1CS.satisfiesRow_iff, vitalikParadigmR1CS, dotProduct, Fin.sum_univ_five]
  have hr2 : (vitalikParadigmR1CS F).SatisfiesRow 2 v ↔
      (5 * v 0 + v 1 + v 3 + (-1) * v 4) * v 0 = 0 := by
    simp [R1CS.satisfiesRow_iff, vitalikParadigmR1CS, dotProduct, Fin.sum_univ_five]
  constructor
  · rintro ⟨hv0, hrows⟩
    have h0 := hr0.mp (hrows 0)
    have h1 := hr1.mp (hrows 1)
    have h2 := hr2.mp (hrows 2)
    rw [hv0, mul_one, mul_one] at h2
    refine ⟨hv0, ?_, ?_, ?_⟩
    · rw [← h1]; ring
    · rw [← h0, ← h1]; ring
    · have hsub : 5 + v 1 + v 3 - v 4 = 0 := by
        have h2' : 5 + v 1 + v 3 + (-1) * v 4 = 5 + v 1 + v 3 - v 4 := by ring
        rwa [← h2']
      have h4 : v 4 = 5 + v 1 + v 3 := (eq_of_sub_eq_zero hsub).symm
      rw [h4, ← h0, ← h1]
      ring
  · rintro ⟨hv0, h2, h3, h4⟩
    refine ⟨hv0, fun i ↦ ?_⟩
    fin_cases i
    · exact hr0.mpr (by rw [h2, h3]; ring)
    · exact hr1.mpr (by rw [h2]; ring)
    · exact hr2.mpr (by rw [hv0, h3, h4]; ring)

/-- Interface embedding selecting `(x, out)` (`vars 0, 1`) in `vitalikInputR1CS`. -/
def vitalikInputIface : Fin 2 ↪ Fin 5 where
  toFun
    | 0 => 0
    | 1 => 1
  inj' a b h := by fin_cases a <;> fin_cases b <;> simp_all

/-- Interface embedding selecting `(v₁, v₄)` (`vars 0, 3`) in `vitalikParadigmR1CS`. -/
def vitalikParadigmIface : Fin 2 ↪ Fin 4 where
  toFun
    | 0 => 0
    | 1 => 3
  inj' a b h := by fin_cases a <;> fin_cases b <;> simp_all

/-- Exact semantic equivalence between the input and output R1CS systems of Section 3
(`main.tex:272-290` vs `main.tex:345-360`) on `(x, out)` over any commutative ring `F`. -/
theorem vitalik_semanticallyEquivOn :
    (vitalikInputR1CS F).SemanticallyEquivOn (vitalikParadigmR1CS F)
      vitalikInputIface vitalikParadigmIface := by
  rw [R1CS.semanticallyEquivOn_iff]
  intro y
  constructor
  · rintro ⟨x, hsat, hy⟩
    rw [vitalikInputR1CS_satisfies_iff] at hsat
    rcases hsat with ⟨_, _, _, _, hout⟩
    let v : Fin 5 → F := fun i ↦
      match i with
      | 0 => 1
      | 1 => x 1
      | 2 => x 1 ^ 2
      | 3 => x 1 ^ 3
      | 4 => x 2
    refine ⟨v, (vitalikParadigmR1CS_satisfies_iff v).mpr ⟨rfl, rfl, rfl, hout⟩, fun j ↦ ?_⟩
    fin_cases j
    · exact hy 0
    · exact hy 1
  · rintro ⟨v, hsat, hy⟩
    rw [vitalikParadigmR1CS_satisfies_iff] at hsat
    rcases hsat with ⟨_, _, _, hout⟩
    let x : Fin 6 → F := fun i ↦
      match i with
      | 0 => 1
      | 1 => v 1
      | 2 => v 4
      | 3 => v 1 ^ 2
      | 4 => v 1 ^ 3
      | 5 => v 1 + v 1 ^ 3
    refine ⟨x, (vitalikInputR1CS_satisfies_iff x).mpr ⟨rfl, rfl, rfl, rfl, hout⟩, fun j ↦ ?_⟩
    fin_cases j
    · exact hy 0
    · exact hy 1

/-- Over `PrimeField 7`, `vitalikInputR1CS` fails Requirement 2 of Definition 2.5 because
intermediate variable `sym₂` (index `4`) is linearly defined by row 2 (`x + y = sym₂`) and used
in row 3 (`5 + sym₂ = out`). -/
theorem vitalikInputR1CS_not_satisfiesReq2 :
    ¬ (vitalikInputR1CS (PrimeField 7)).SatisfiesReq2 (Set.range vitalikInputIface) := by
  rw [R1CS.satisfiesReq2_iff]
  intro hreq2
  have h23 : (2 : Fin 4) ≠ 3 := by decide
  have h4_ext : (4 : Fin 5) ∉ Set.range vitalikInputIface := by
    rintro ⟨j, hj⟩
    fin_cases j <;> exact absurd hj (by decide)
  have hlin2 : (vitalikInputR1CS (PrimeField 7)).IsLinearRow 2 := by
    rw [R1CS.isLinearRow_iff]
    right
    rw [R1CS.isConstVec_iff]
    intro j
    fin_cases j <;> rfl
  have hlin3 : (vitalikInputR1CS (PrimeField 7)).IsLinearRow 3 := by
    rw [R1CS.isLinearRow_iff]
    right
    rw [R1CS.isConstVec_iff]
    intro j
    fin_cases j <;> rfl
  have hnotq4 : ¬ (vitalikInputR1CS (PrimeField 7)).VarInQuadRow 4 := by
    rw [R1CS.varInQuadRow_iff]
    rintro ⟨i, hnl, hvar⟩
    rw [R1CS.varInRow_iff] at hvar
    fin_cases i
    · simp [vitalikInputR1CS] at hvar
    · simp [vitalikInputR1CS] at hvar
    · exact hnl hlin2
    · exact hnl hlin3
  have hunit4 : IsUnit ((vitalikInputR1CS (PrimeField 7)).linearRowVarCoeff 2 4) := by
    rw [R1CS.linearRowVarCoeff_eq]
    have hval : (vitalikInputR1CS (PrimeField 7)).A 2 (4 : Fin 5).succ *
          (vitalikInputR1CS (PrimeField 7)).B 2 0 +
        (vitalikInputR1CS (PrimeField 7)).A 2 0 *
          (vitalikInputR1CS (PrimeField 7)).B 2 (4 : Fin 5).succ -
        (vitalikInputR1CS (PrimeField 7)).C 2 (4 : Fin 5).succ = (-1 : PrimeField 7) := by
      decide
    rw [hval]
    exact isUnit_one.neg
  have hdef : (vitalikInputR1CS (PrimeField 7)).IsLinearDefinerOf 2 4 :=
    (R1CS.isLinearDefinerOf_iff).mpr ⟨hlin2, hnotq4, hunit4⟩
  have hzero := hreq2 2 3 h23 4 h4_ext hdef hlin3
  rw [R1CS.linearRowVarCoeff_eq] at hzero
  have hne : (vitalikInputR1CS (PrimeField 7)).A 3 (4 : Fin 5).succ *
        (vitalikInputR1CS (PrimeField 7)).B 3 0 +
      (vitalikInputR1CS (PrimeField 7)).A 3 0 *
        (vitalikInputR1CS (PrimeField 7)).B 3 (4 : Fin 5).succ -
      (vitalikInputR1CS (PrimeField 7)).C 3 (4 : Fin 5).succ ≠ (0 : PrimeField 7) := by
    decide
  exact hne hzero

/-- **Unconditional Non-Degenerate Paradigm Witness**: over `PrimeField 7`,
`vitalikParadigmR1CS` (`main.tex:345-360`) satisfies all three requirements of Definition 2.5
(`IsParadigm`) with descending row weights `(3, 2, 1)` and descending variable keys `(4, 3, 2, 1)`,
and is satisfied by the concrete assignment `(1, 3, 2, 6, 0)` (`3^3 + 3 + 5 = 35 ≡ 0 mod 7`). -/
theorem vitalikParadigmR1CS_isParadigm_and_witness :
    let rw : Fin 3 → ℝ := fun i ↦ match i with | 0 => 3 | 1 => 2 | 2 => 1
    let vk : Fin 4 → ℝ := fun v ↦ match v with | 0 => 4 | 1 => 3 | 2 => 2 | 3 => 1
    (vitalikParadigmR1CS (PrimeField 7)).IsParadigm (Set.range vitalikParadigmIface) rw vk ∧
    ∃ x : Fin 5 → PrimeField 7,
      (vitalikParadigmR1CS (PrimeField 7)).Satisfies x ∧ x 1 = 3 ∧ x 4 = 0 := by
  let rw : Fin 3 → ℝ := fun i ↦ match i with | 0 => 3 | 1 => 2 | 2 => 1
  let vk : Fin 4 → ℝ := fun v ↦ match v with | 0 => 4 | 1 => 3 | 2 => 2 | 3 => 1
  have hq0 : (vitalikParadigmR1CS (PrimeField 7)).IsPureQuadraticRow 0 := by
    rw [R1CS.isPureQuadraticRow_iff]
    refine ⟨0, 1, 2, ?_, ?_, ?_⟩ <;> funext j <;> fin_cases j <;> decide
  have hq1 : (vitalikParadigmR1CS (PrimeField 7)).IsPureQuadraticRow 1 := by
    rw [R1CS.isPureQuadraticRow_iff]
    refine ⟨0, 0, 1, ?_, ?_, ?_⟩ <;> funext j <;> fin_cases j <;> decide
  have hl2 : (vitalikParadigmR1CS (PrimeField 7)).IsLinearRow 2 := by
    rw [R1CS.isLinearRow_iff]
    right
    rw [R1CS.isConstVec_iff]
    intro j
    fin_cases j <;> rfl
  let _instNZ : NeZero (1 : PrimeField 7) := ⟨by decide⟩
  have hreq1 : (vitalikParadigmR1CS (PrimeField 7)).SatisfiesReq1 := by
    rw [R1CS.satisfiesReq1_iff]
    intro i
    fin_cases i
    · exact Or.inl hq0
    · exact Or.inl hq1
    · exact Or.inr hl2
  have hreq2 : (vitalikParadigmR1CS (PrimeField 7)).SatisfiesReq2
      (Set.range vitalikParadigmIface) := by
    rw [R1CS.satisfiesReq2_iff]
    intro i j hij v _ hdef hlin_j
    rw [R1CS.isLinearDefinerOf_iff] at hdef
    have hi2 : i = 2 := by
      fin_cases i
      · exact absurd hdef.1 hq0.not_isLinearRow
      · exact absurd hdef.1 hq1.not_isLinearRow
      · rfl
    have hj2 : j = 2 := by
      fin_cases j
      · exact absurd hlin_j hq0.not_isLinearRow
      · exact absurd hlin_j hq1.not_isLinearRow
      · rfl
    exact absurd (hi2.trans hj2.symm) hij
  have hreq3 : (vitalikParadigmR1CS (PrimeField 7)).SatisfiesReq3 rw vk := by
    rw [R1CS.satisfiesReq3_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j hi hj
      have hj2 : j = 2 := by
        fin_cases j
        · exact absurd hj hq0.not_isLinearRow
        · exact absurd hj hq1.not_isLinearRow
        · rfl
      fin_cases i
      · rw [hj2]; decide
      · rw [hj2]; decide
      · exact absurd hl2 hi.not_isLinearRow
    · intro i j hij _
      fin_cases i <;> fin_cases j <;> simp_all [rw]
      norm_num
    · intro i a b c hA hB hC
      fin_cases i
      · have ha : a = 0 := by
          have h := congrFun hA (1 : Fin 5)
          fin_cases a <;> simp [vitalikParadigmR1CS] at h ⊢
        have hb : b = 1 := by
          have h := congrFun hB (2 : Fin 5)
          fin_cases b <;> simp [vitalikParadigmR1CS] at h ⊢
        subst ha hb
        norm_num [vk]
      · have ha : a = 0 := by
          have h := congrFun hA (1 : Fin 5)
          fin_cases a <;> simp [vitalikParadigmR1CS] at h ⊢
        have hb : b = 0 := by
          have h := congrFun hB (1 : Fin 5)
          fin_cases b <;> simp [vitalikParadigmR1CS] at h ⊢
        subst ha hb
        norm_num [vk]
      · exact absurd hl2 ((R1CS.isPureQuadraticRow_iff).mpr ⟨a, b, c, hA, hB, hC⟩).not_isLinearRow
    · intro u v huv
      fin_cases u <;> fin_cases v <;> simp_all [vk]
      all_goals norm_num
  refine ⟨(R1CS.isParadigm_iff).mpr ⟨hreq1, hreq2, hreq3⟩, ?_⟩
  let x : Fin 5 → PrimeField 7 := fun i ↦
    match i with
    | 0 => 1
    | 1 => 3
    | 2 => 2
    | 3 => 6
    | 4 => 0
  refine ⟨x, (vitalikParadigmR1CS_satisfies_iff x).mpr ?_, rfl, rfl⟩
  decide

/-- Exact linear-tile variance weight (Eq. 7, `main.tex:528`) for the linear constraint
`5 + x + x³ = out` (`a = (5, 1, 1)`): `W = 76 / 9 > 0`. -/
theorem vitalik_linearTileWeight_eq :
    linearTileWeight (fun i : Fin 3 ↦ match i with | 0 => (5 : ℝ) | 1 => 1 | 2 => 1) = 76 / 9 := by
  rw [linearTileWeight_eq, linearTileMean_eq]
  simp only [Fin.sum_univ_three]
  norm_num

/-- Concrete 8-gate `ArithmeticCircuit 1` (built on `Cslib.Circuits.Circuit`) computing Vitalik's
polynomial `x^3 + x + 5` (Definition 2.3, `main.tex:125-133`), witnessing exact agreement between
`ArithmeticCircuit.eval` and `ArithmeticCircuit.toPoly` over every commutative ring. -/
theorem vitalik_arithmeticCircuit_witness :
    ∃ c : ArithmeticCircuit 1,
      c.size = 8 ∧
      ∀ (R : Type) [CommRing R] (x : Fin 1 → R),
        c.eval x = x 0 ^ 3 + x 0 + 5 ∧
        MvPolynomial.eval x (c.toPoly R) = x 0 ^ 3 + x 0 + 5 := by
  let g0 : Cslib.Circuits.Line arithSubSignature 1 0 :=
    ⟨.mul, fun _ ↦ .input 0⟩
  let g1 : Cslib.Circuits.Line arithSubSignature 1 1 :=
    ⟨.mul, fun j ↦ match j with | 0 => .gate 0 | 1 => .input 0⟩
  let g2 : Cslib.Circuits.Line arithSubSignature 1 2 :=
    ⟨.add, fun j ↦ match j with | 0 => .gate 1 | 1 => .input 0⟩
  let g3 : Cslib.Circuits.Line arithSubSignature 1 3 :=
    ⟨.one, Fin.elim0⟩
  let g4 : Cslib.Circuits.Line arithSubSignature 1 4 :=
    ⟨.add, fun _ ↦ .gate 3⟩
  let g5 : Cslib.Circuits.Line arithSubSignature 1 5 :=
    ⟨.add, fun _ ↦ .gate 4⟩
  let g6 : Cslib.Circuits.Line arithSubSignature 1 6 :=
    ⟨.add, fun j ↦ match j with | 0 => .gate 5 | 1 => .gate 3⟩
  let g7 : Cslib.Circuits.Line arithSubSignature 1 7 :=
    ⟨.add, fun j ↦ match j with | 0 => .gate 2 | 1 => .gate 6⟩
  let p : Cslib.Circuits.Program arithSubSignature 1 8 :=
    (((((((Cslib.Circuits.Program.empty.gate g0).gate g1).gate g2).gate g3).gate g4).gate
      g5).gate g6).gate g7
  let c : ArithmeticCircuit 1 := ⟨p, fun _ ↦ .gate 7⟩
  refine ⟨c, rfl, fun R _ x ↦ ?_⟩
  have heval : c.eval x = x 0 ^ 3 + x 0 + 5 := by
    have hred : c.eval x = x 0 * x 0 * x 0 + x 0 + (1 + 1 + (1 + 1) + 1) := rfl
    rw [hred]
    ring
  exact ⟨heval, (c.eval_toPoly x).trans heval⟩

/-- **Joint Non-Degenerate Canonicality Witness**: permuting rows `(0 ↔ 1)`, permuting variables
`(0 ↔ 2)`, and swapping `A ↔ B` on row `0` of `vitalikParadigmR1CS (PrimeField 7)` yields the
strictly identical canonical R1CS under `canonicalizeR1CS_unique_of_injective`. -/
theorem vitalik_canonicalize_unique_witness :
    let R := vitalikParadigmR1CS (PrimeField 7)
    let rw : Fin 3 → ℝ := fun i ↦ match i with | 0 => 3 | 1 => 2 | 2 => 1
    let vk : Fin 4 → ℝ := fun v ↦ match v with | 0 => 4 | 1 => 3 | 2 => 2 | 3 => 1
    let s : Fin 3 → Bool := fun i ↦ decide (i = 0)
    let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2
    canonicalizeR1CS (((R.swapRowAB s).permuteRows τ).permuteVars σ) (rw ∘ τ) (vk ∘ σ) =
      canonicalizeR1CS R rw vk := by
  let _instNZ : NeZero (1 : PrimeField 7) := ⟨by decide⟩
  refine canonicalizeR1CS_unique_of_injective _ ?_ _ _ _ _ ?_ ?_
  · intro i hi
    have hi0 : i = 0 := of_decide_eq_true hi
    subst hi0
    rw [R1CS.isPureQuadraticRow_iff]
    refine ⟨0, 1, 2, ?_, ?_, ?_⟩ <;> funext j <;> fin_cases j <;> decide
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first | rfl | norm_num at hij
  · intro u v huv
    fin_cases u <;> fin_cases v
    all_goals first | rfl | norm_num at huv

end VitalikExample

/-! ### Section 4.1: Linear Constraint Merging Example (`main.tex:411-458`) -/

section MergingExample

variable (F : Type*) [CommRing F]

/-- Step 1 of the Section 4.1 merging example (`main.tex:411-426`):
`1 + x₁ = x₂` and `x₁ + x₂ = x₃` on variables `(1, x₁, x₂, x₃)`. -/
def mergeStep1R1CS : R1CS F 2 3 where
  A := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 1
    | 1, 1 => 1
    | 1, 2 => 1
    | _, _ => 0
  B := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  C := Matrix.of fun i j ↦
    match i, j with
    | 0, 2 => 1
    | 1, 3 => 1
    | _, _ => 0

/-- Step 2 of the Section 4.1 merging example (`main.tex:431-442`):
`1 + 2 x₁ = x₃` on `(1, x₁, x₂, x₃)` with `x₂` eliminated from the equation. -/
def mergeStep2R1CS : R1CS F 1 3 where
  A := Matrix.of fun _ j ↦
    match j with
    | 0 => 1
    | 1 => 2
    | _ => 0
  B := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  C := Matrix.of fun _ j ↦ if j = 3 then 1 else 0

/-- Step 3 of the Section 4.1 merging example (`main.tex:447-458`):
`1 + 2 x₁ = x₃` on `(1, x₁, x₃)` with the unused variable `x₂` removed. -/
def mergeStep3R1CS : R1CS F 1 2 where
  A := Matrix.of fun _ j ↦
    match j with
    | 0 => 1
    | 1 => 2
    | _ => 0
  B := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  C := Matrix.of fun _ j ↦ if j = 2 then 1 else 0

/-- Interface embedding selecting `(x₁, x₃)` (`vars 0, 2`) in the 3-variable systems. -/
def mergeIface3 : Fin 2 ↪ Fin 3 where
  toFun
    | 0 => 0
    | 1 => 2
  inj' a b h := by fin_cases a <;> fin_cases b <;> simp_all

variable {F}

private theorem mergeStep1_satisfies_iff (x : Fin 4 → F) :
    (mergeStep1R1CS F).Satisfies x ↔ x 0 = 1 ∧ 1 + x 1 = x 2 ∧ x 1 + x 2 = x 3 := by
  rw [R1CS.satisfies_iff]
  have hr0 : (mergeStep1R1CS F).SatisfiesRow 0 x ↔ (x 0 + x 1) * x 0 = x 2 := by
    simp [R1CS.satisfiesRow_iff, mergeStep1R1CS, dotProduct, Fin.sum_univ_four]
  have hr1 : (mergeStep1R1CS F).SatisfiesRow 1 x ↔ (x 1 + x 2) * x 0 = x 3 := by
    simp [R1CS.satisfiesRow_iff, mergeStep1R1CS, dotProduct, Fin.sum_univ_four]
  constructor
  · rintro ⟨hx0, hrows⟩
    have h0 := hr0.mp (hrows 0)
    have h1 := hr1.mp (hrows 1)
    rw [hx0, mul_one] at h0 h1
    exact ⟨hx0, h0, h1⟩
  · rintro ⟨hx0, h0, h1⟩
    refine ⟨hx0, fun i ↦ ?_⟩
    fin_cases i
    · exact hr0.mpr (by rw [hx0, mul_one]; exact h0)
    · exact hr1.mpr (by rw [hx0, mul_one]; exact h1)

private theorem mergeStep2_satisfies_iff (x : Fin 4 → F) :
    (mergeStep2R1CS F).Satisfies x ↔ x 0 = 1 ∧ 1 + 2 * x 1 = x 3 := by
  rw [R1CS.satisfies_iff]
  have hr0 : (mergeStep2R1CS F).SatisfiesRow 0 x ↔ (x 0 + 2 * x 1) * x 0 = x 3 := by
    simp [R1CS.satisfiesRow_iff, mergeStep2R1CS, dotProduct, Fin.sum_univ_four]
  constructor
  · rintro ⟨hx0, hrows⟩
    have h0 := hr0.mp (hrows 0)
    rw [hx0, mul_one] at h0
    exact ⟨hx0, h0⟩
  · rintro ⟨hx0, h0⟩
    refine ⟨hx0, fun i ↦ ?_⟩
    fin_cases i
    exact hr0.mpr (by rw [hx0, mul_one]; exact h0)

private theorem mergeStep3_satisfies_iff (x : Fin 3 → F) :
    (mergeStep3R1CS F).Satisfies x ↔ x 0 = 1 ∧ 1 + 2 * x 1 = x 2 := by
  rw [R1CS.satisfies_iff]
  have hr0 : (mergeStep3R1CS F).SatisfiesRow 0 x ↔ (x 0 + 2 * x 1) * x 0 = x 2 := by
    simp [R1CS.satisfiesRow_iff, mergeStep3R1CS, dotProduct, Fin.sum_univ_three]
  constructor
  · rintro ⟨hx0, hrows⟩
    have h0 := hr0.mp (hrows 0)
    rw [hx0, mul_one] at h0
    exact ⟨hx0, h0⟩
  · rintro ⟨hx0, h0⟩
    refine ⟨hx0, fun i ↦ ?_⟩
    fin_cases i
    exact hr0.mpr (by rw [hx0, mul_one]; exact h0)

/-- Step 1 and Step 2 of the Section 4.1 merging example (`main.tex:411-442`) are semantically
equivalent on `(x₁, x₃)` over any commutative ring `F`. -/
theorem mergeStep1_semanticallyEquivOn_step2 :
    (mergeStep1R1CS F).SemanticallyEquivOn (mergeStep2R1CS F) mergeIface3 mergeIface3 := by
  rw [R1CS.semanticallyEquivOn_iff]
  intro y
  constructor
  · rintro ⟨x, hsat, hy⟩
    rw [mergeStep1_satisfies_iff] at hsat
    rcases hsat with ⟨hx0, h12, h23⟩
    refine ⟨x, (mergeStep2_satisfies_iff x).mpr ⟨hx0, ?_⟩, hy⟩
    rw [← h23, ← h12]
    ring
  · rintro ⟨x, hsat, hy⟩
    rw [mergeStep2_satisfies_iff] at hsat
    rcases hsat with ⟨_, h13⟩
    let x' : Fin 4 → F := fun i ↦
      match i with
      | 0 => 1
      | 1 => x 1
      | 2 => 1 + x 1
      | 3 => x 3
    refine ⟨x', (mergeStep1_satisfies_iff x').mpr ⟨rfl, rfl, ?_⟩, fun j ↦ ?_⟩
    · change x 1 + (1 + x 1) = x 3
      rw [← h13]
      ring
    · fin_cases j
      · exact hy 0
      · exact hy 1

/-- Step 2 and Step 3 of the Section 4.1 merging example (`main.tex:431-458`) are semantically
equivalent on `(x₁, x₃)` over any commutative ring `F`. -/
theorem mergeStep2_semanticallyEquivOn_step3 :
    (mergeStep2R1CS F).SemanticallyEquivOn (mergeStep3R1CS F) mergeIface3
      (Function.Embedding.refl (Fin 2)) := by
  rw [R1CS.semanticallyEquivOn_iff]
  intro y
  constructor
  · rintro ⟨x, hsat, hy⟩
    rw [mergeStep2_satisfies_iff] at hsat
    let x' : Fin 3 → F := fun i ↦ match i with | 0 => 1 | 1 => x 1 | 2 => x 3
    refine ⟨x', (mergeStep3_satisfies_iff x').mpr ⟨rfl, hsat.2⟩, fun j ↦ ?_⟩
    fin_cases j
    · exact hy 0
    · exact hy 1
  · rintro ⟨x, hsat, hy⟩
    rw [mergeStep3_satisfies_iff] at hsat
    let x' : Fin 4 → F := fun i ↦ match i with | 0 => 1 | 1 => x 1 | 2 => 0 | 3 => x 2
    refine ⟨x', (mergeStep2_satisfies_iff x').mpr ⟨rfl, hsat.2⟩, fun j ↦ ?_⟩
    fin_cases j
    · exact hy 0
    · exact hy 1

/-- End-to-end semantic equivalence across all three steps of the Section 4.1 merging example
(`main.tex:411-458`). -/
theorem mergeStep1_semanticallyEquivOn_step3 :
    (mergeStep1R1CS F).SemanticallyEquivOn (mergeStep3R1CS F) mergeIface3
      (Function.Embedding.refl (Fin 2)) :=
  (mergeStep1_semanticallyEquivOn_step2 (F := F)).trans
    (mergeStep2_semanticallyEquivOn_step3 (F := F))

end MergingExample

/-! ### Section 4.6: Linear Constraint Variable Adjustment Example (`main.tex:566-599`) -/

section LinearAdjustmentExample

variable (F : Type*) [CommRing F]

/-- First `3 × 6` R1CS in Section 4.6 (`main.tex:566-582`), with linear row coefficients
`(5, 1, 0, 1, -1, 1)`. -/
def linearAdjR1CS₁ : R1CS F 3 5 where
  A := Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => 1
    | 1, 1 => 1
    | 2, 0 => 5
    | 2, 1 => 1
    | 2, 3 => 1
    | 2, 4 => -1
    | 2, 5 => 1
    | _, _ => 0
  B := Matrix.of fun i j ↦
    match i, j with
    | 0, 2 => 1
    | 1, 1 => 1
    | 2, 0 => 1
    | _, _ => 0
  C := Matrix.of fun i j ↦
    match i, j with
    | 0, 3 => 1
    | 1, 2 => 1
    | _, _ => 0

/-- Second `3 × 6` R1CS in Section 4.6 (`main.tex:583-599`), with linear row coefficients
`(5, 1, 0, 1, 1, -1)` obtained by swapping the two newly introduced linear variables. -/
def linearAdjR1CS₂ : R1CS F 3 5 where
  A := Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => 1
    | 1, 1 => 1
    | 2, 0 => 5
    | 2, 1 => 1
    | 2, 3 => 1
    | 2, 4 => 1
    | 2, 5 => -1
    | _, _ => 0
  B := Matrix.of fun i j ↦
    match i, j with
    | 0, 2 => 1
    | 1, 1 => 1
    | 2, 0 => 1
    | _, _ => 0
  C := Matrix.of fun i j ↦
    match i, j with
    | 0, 3 => 1
    | 1, 2 => 1
    | _, _ => 0

variable {F}

/-- The two Section 4.6 R1CS systems (`main.tex:566-599`) are exact variable-permutation
equivalents via swapping variables `3` and `4` (columns `4` and `5`). -/
theorem linearAdjR1CS₁_permuteVars_eq_two :
    (linearAdjR1CS₁ F).permuteVars (Equiv.swap 3 4) = linearAdjR1CS₂ F := by
  ext i j
  · change (linearAdjR1CS₁ F).A i (liftPerm (Equiv.swap 3 4) j) = (linearAdjR1CS₂ F).A i j
    fin_cases i <;> fin_cases j <;> rfl
  · change (linearAdjR1CS₁ F).B i (liftPerm (Equiv.swap 3 4) j) = (linearAdjR1CS₂ F).B i j
    fin_cases i <;> fin_cases j <;> rfl
  · change (linearAdjR1CS₁ F).C i (liftPerm (Equiv.swap 3 4) j) = (linearAdjR1CS₂ F).C i j
    fin_cases i <;> fin_cases j <;> rfl

/-- Under the Section 4.6 sorting rule (`newLinearVarKey`, `main.tex:604-607`), when both newly
introduced variables appear only in the single linear tile with coefficients `-1` (var `3`) and
`+1` (var `4`), both have zero cross-tile weight and the descending coefficient tie-breaker
strictly prefers var `4` (`+1`) before var `3` (`-1`), uniquely selecting `linearAdjR1CS₂`. -/
theorem linearAdj_tieBreak_prefers_pos_coeff :
    let coeff : Fin 1 → Fin 5 → ℝ := fun _ v ↦
      match v with | 0 => 1 | 1 => 0 | 2 => 1 | 3 => -1 | 4 => 1
    let tileW : Fin 1 → ℝ := fun _ ↦ 76 / 9
    newLinearVarWeight coeff tileW 0 3 = 0 ∧
    newLinearVarWeight coeff tileW 0 4 = 0 ∧
    newLinearVarKey coeff tileW 0 3 < newLinearVarKey coeff tileW 0 4 := by
  intro coeff tileW
  have hw3 : newLinearVarWeight coeff tileW 0 3 = 0 := by
    rw [newLinearVarWeight_eq]
    simp
  have hw4 : newLinearVarWeight coeff tileW 0 4 = 0 := by
    rw [newLinearVarWeight_eq]
    simp
  refine ⟨hw3, hw4, ?_⟩
  rw [newLinearVarKey_eq, newLinearVarKey_eq, hw3, hw4, Prod.Lex.toLex_lt_toLex]
  right
  exact ⟨rfl, by norm_num [coeff]⟩

end LinearAdjustmentExample

end Papers.arxiv_2309_04274

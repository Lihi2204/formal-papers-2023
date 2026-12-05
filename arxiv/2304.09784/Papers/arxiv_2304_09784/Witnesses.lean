module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claude Crépeau, John Stuart,
   "Zero-Knowledge MIPs using Homomorphic Commitment Schemes", arXiv:2304.09784,
   https://arxiv.org/abs/2304.09784. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_09784.Commitment
public import Papers.arxiv_2304_09784.CoupledGame
public import Papers.arxiv_2304_09784.QuantumZK
public import Papers.arxiv_2304_09784.SubsetSum
public import Papers.arxiv_2304_09784.ThreeSAT
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

/-!
# Intended-Domain Non-Vacuity Witnesses and Running Examples

Concrete, non-degenerate intended-domain instantiations of every headline theorem in
`Papers.arxiv_2304_09784`, including the paper's own running examples from Section 4
(`main.tex:255`, $S = \{1, 4, 5, 7, 8\}, k = 14$) and Section 5 (`main.tex:571-590`,
5-variable 4-clause 3-CNF $\phi'$), concrete unsatisfiable instances proving non-trivial
quantum soundness bounds $\omega^*(G) \le 3/4 < 1$, and a concrete adaptive qubit
(`Fin 2`) malicious quantum verifier with a coherent $|+\rangle\langle +|$ state.

## Main results

* `Papers.arxiv_2304_09784.ssp_running_example_witness`: completeness and perfect zero
  knowledge (both query orders) on the paper's running Subset Sum example `{1, 4, 5, 7, 8}`,
  `k = 14`.
* `Papers.arxiv_2304_09784.ssp_soundness_witness`: joint non-vacuity of Proposition 4 on an
  unsatisfiable 3-element Subset Sum instance over `ZMod 32771`, yielding `ω*(G^SS) ≤ 3/4`.
* `Papers.arxiv_2304_09784.threeSAT_running_example_witness`: completeness, cyclic permutation
  verification (`Π(e') = (2, 1, 2, 1)`), and perfect zero knowledge (both query orders) on the
  paper's running 3-SAT example $\phi'$.
* `Papers.arxiv_2304_09784.threeSAT_soundness_witness`: joint non-vacuity of Proposition 7 on an
  unsatisfiable 2-variable 4-clause 3-CNF over `ZMod 331777`, yielding `ω*(G^3SAT) ≤ 3/4`.
-/

public section

namespace Papers.arxiv_2304_09784

open Cslib.Logic.PL Cslib.PCP Cslib.Quantum Matrix

/-! ### Nontrivial qubit state and adaptive malicious quantum verifier -/

/-- The Pauli-X unitary matrix on `Fin 2`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => if i = j then 0 else 1

/-- `pauliX` lies in the unitary group `unitaryGroup (Fin 2) ℂ`. -/
theorem pauliX_mem_unitaryGroup : pauliX ∈ unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]

/-- The coherent qubit state `|+⟩ = (1 / √2)(|0⟩ + |1⟩)` on `Fin 2`. -/
noncomputable def qubitPlusVec : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 fun _ => ((Real.sqrt 2)⁻¹ : ℂ)

/-- `qubitPlusVec` is a unit vector. -/
theorem norm_qubitPlusVec : ‖qubitPlusVec‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [qubitPlusVec, Fin.sum_univ_two, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- The coherent qubit density matrix `|+⟩⟨+|` on `Fin 2`. -/
noncomputable def qubitPlusDensity : Matrix (Fin 2) (Fin 2) ℂ :=
  pureState qubitPlusVec

/-- `qubitPlusDensity` is a valid density matrix (`Cslib.Quantum.IsDensityMatrix`). -/
theorem isDensityMatrix_qubitPlusDensity : IsDensityMatrix qubitPlusDensity :=
  isDensityMatrix_pureState norm_qubitPlusVec

/-- A concrete adaptive qubit malicious quantum verifier whose second-round query and unitary
(`1` vs `pauliX`) depend non-trivially on a Boolean predicate of the first-round response. -/
noncomputable def adaptiveQubitVerifier {Q₁ R₁ Q₂ R₂ : Type*}
    [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    (q₁ : Q₁) (q₂_true q₂_false : Q₂) (pred : R₁ → Bool) :
    MaliciousQuantumVerifier Q₁ R₁ Q₂ R₂ (Fin 2) (Fin 2) (Fin 2) Unit Unit where
  first := QuantumInstrument.ofUnitary q₁ pauliX pauliX_mem_unitaryGroup
  second _ r₁ :=
    if pred r₁ then
      QuantumInstrument.ofUnitary q₂_true pauliX pauliX_mem_unitaryGroup
    else
      QuantumInstrument.ofUnitary q₂_false 1 (Submonoid.one_mem _)

/-! ### Running Subset Sum YES-example (`main.tex:255`) and NO-example -/

/-- The paper's running Subset Sum set `{1, 4, 5, 7, 8}` (`main.tex:255`). -/
def sspExampleSet : Fin 5 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 4
  | ⟨2, _⟩ => 5
  | ⟨3, _⟩ => 7
  | ⟨4, _⟩ => 8

/-- Witness `{1, 5, 8}` summing to `14` for `sspExampleSet`. -/
def sspExampleWitness : Fin 5 → Bool
  | ⟨0, _⟩ => true
  | ⟨1, _⟩ => false
  | ⟨2, _⟩ => true
  | ⟨3, _⟩ => false
  | ⟨4, _⟩ => true

/-- `sspExampleWitness` is a solution to `(sspExampleSet, 14)`. -/
theorem sspExample_isSolution : IsSubsetSumSolution sspExampleSet 14 sspExampleWitness := by
  change (∑ i : Fin 5, if sspExampleWitness i then sspExampleSet i else 0) = 14
  decide

/-- Primality of the field size `7` used in the 3-SAT running example. -/
theorem prime_7 : Nat.Prime 7 := by norm_num

/-- Primality of the field size `32771` used in the Subset Sum soundness witness. -/
theorem prime_32771 : Nat.Prime 32771 := by norm_num

/-- Primality of the field size `331777` used in the 3-SAT soundness witness. -/
theorem prime_331777 : Nat.Prime 331777 := by norm_num

/-- Joint intended-domain non-vacuity witness for Subset Sum completeness (Proposition 3),
perfect zero knowledge in both query orders (Proposition 5), and coupled-game bounds
(Propositions 1–2) on the paper's running example `S = {1, 4, 5, 7, 8}`, `k = 14`, `Q = 29`. -/
theorem ssp_running_example_witness :
    let V1 := adaptiveQubitVerifier (Q₁ := ZMod 29)
      (R₁ := (Fin 5 → ZMod 29) × (Fin 5 → ZMod 29)) (Q₂ := Bool)
      (R₂ := SSPBobOutput 5 29) (7 : ZMod 29) true false (fun w => decide (w.1 0 = 0))
    let V2 := adaptiveQubitVerifier (Q₁ := Bool) (R₁ := SSPBobOutput 5 29)
      (Q₂ := ZMod 29) (R₂ := (Fin 5 → ZMod 29) × (Fin 5 → ZMod 29))
      true (3 : ZMod 29) (11 : ZMod 29)
      (fun b => match b with | .resp0 _ _ _ => false | .resp1 _ _ => true)
    (sspGame (Q := 29) sspExampleSet 14).value = 1 ∧
    (sspGame (Q := 29) sspExampleSet 14).quantumValue = 1 ∧
    IsDensityMatrix (sspHonestViewCase1 sspExampleSet sspExampleWitness V1 qubitPlusDensity) ∧
    sspHonestViewCase1 sspExampleSet sspExampleWitness V1 qubitPlusDensity =
      sspSimViewCase1 sspExampleSet 14 V1 qubitPlusDensity ∧
    sspHonestViewCase2 sspExampleSet sspExampleWitness V2 qubitPlusDensity =
      sspSimViewCase2 sspExampleSet 14 V2 qubitPlusDensity := by
  refine ⟨ssp_perfect_completeness ⟨sspExampleWitness, sspExample_isSolution⟩,
    ssp_perfect_completeness_quantum ⟨sspExampleWitness, sspExample_isSolution⟩,
    isDensityMatrix_sspHonestViewCase1 sspExampleSet sspExampleWitness _
      isDensityMatrix_qubitPlusDensity,
    ssp_perfect_zk_case1 sspExample_isSolution _ qubitPlusDensity,
    ssp_perfect_zk_case2 sspExample_isSolution _ qubitPlusDensity⟩

/-- Unsatisfiable Subset Sum instance `S = {2, 4, 6}`, target `k = 3` (even weights, odd target). -/
def sspUnsatSet : Fin 3 → ℕ
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 4
  | ⟨2, _⟩ => 6

/-- `(sspUnsatSet, 3)` has no Subset Sum solution. -/
theorem sspUnsat_no_solution : ¬ HasSubsetSumSolution sspUnsatSet 3 := by
  rintro ⟨v, hv⟩
  have heven : Even (∑ i : Fin 3, if v i then sspUnsatSet i else 0) := by
    rw [Fin.sum_univ_three]
    cases v 0 <;> cases v 1 <;> cases v 2 <;> decide
  have hv' : (∑ i : Fin 3, if v i then sspUnsatSet i else 0) = 3 := hv
  rw [hv'] at heven
  exact absurd heven (by decide)

/-- Joint intended-domain non-vacuity witness for Proposition 4 (Subset Sum quantum soundness):
on the unsatisfiable 3-element instance `{2, 4, 6}` with target `3` over `𝔽_{32771}` (`K = 2`),
the single-round entangled winning probability is strictly bounded by `3 / 4`. -/
theorem ssp_soundness_witness :
    (sspGame (Q := 32771) sspUnsatSet 3).quantumValue ≤ (3 : ℝ) / 4 := by
  have : Fact (Nat.Prime 32771) := ⟨prime_32771⟩
  have hsum : (∑ i : Fin 3, sspUnsatSet i) < 32771 := by decide
  have hk : (3 : ℕ) < 32771 := by norm_num
  have hQ : 64 * 2 ^ (3 + 3 * 2) ≤ 32771 := by norm_num
  have hbd := ssp_quantum_soundness_exp (Q := 32771) (K := 2) sspUnsat_no_solution hsum hk hQ
  have hval : (1 : ℝ) / 2 + (2 : ℝ) ^ (-(2 : ℤ)) = (3 : ℝ) / 4 := by norm_num
  linarith

/-! ### Running 3-SAT YES-example (`main.tex:571-590`) and NO-example -/

/-- The paper's running 5-variable 4-clause 3-CNF formula (`main.tex:571`):
`(x₃ ∨ ¬x₂ ∨ x₅) ∧ (¬x₁ ∨ ¬x₄ ∨ ¬x₅) ∧ (x₁ ∨ ¬x₂ ∨ x₅) ∧ (x₁ ∨ x₄ ∨ x₂)` (0-indexed). -/
def threeSATExampleFormula : ThreeCNF 5 4
  | ⟨0, _⟩, 0 => (⟨2, by omega⟩, true)
  | ⟨0, _⟩, 1 => (⟨1, by omega⟩, false)
  | ⟨0, _⟩, 2 => (⟨4, by omega⟩, true)
  | ⟨1, _⟩, 0 => (⟨0, by omega⟩, false)
  | ⟨1, _⟩, 1 => (⟨3, by omega⟩, false)
  | ⟨1, _⟩, 2 => (⟨4, by omega⟩, false)
  | ⟨2, _⟩, 0 => (⟨0, by omega⟩, true)
  | ⟨2, _⟩, 1 => (⟨1, by omega⟩, false)
  | ⟨2, _⟩, 2 => (⟨4, by omega⟩, true)
  | ⟨3, _⟩, 0 => (⟨0, by omega⟩, true)
  | ⟨3, _⟩, 1 => (⟨3, by omega⟩, true)
  | ⟨3, _⟩, 2 => (⟨1, by omega⟩, true)

/-- The paper's satisfying assignment `x = (1, 0, 1, 0, 0)` (`main.tex:574`). -/
def threeSATExampleAssign : Fin 5 → Bool
  | ⟨0, _⟩ => true
  | ⟨1, _⟩ => false
  | ⟨2, _⟩ => true
  | ⟨3, _⟩ => false
  | ⟨4, _⟩ => false

/-- The paper's clause witness `e' = (1, 2, 1, 1)` (0-indexed `(0, 1, 0, 0)`, `main.tex:576`). -/
def threeSATExampleClauseWitness : Fin 4 → ZMod 3
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 0

/-- The paper's example cyclic CNF permutation `Π` (`main.tex:587`) shifting clauses by
`(1, 2, 1, 0)` mod 3, which transforms `e' = (0, 1, 0, 0)` into `Π(e') = (1, 0, 1, 0)`
(1-indexed `(2, 1, 2, 1)`, `main.tex:590`). -/
def threeSATExamplePerm : CyclicCNFPerm 4
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 0

/-- Verification of the paper's running 3-SAT witness and cyclic permutation action
(`main.tex:574-590`). -/
theorem threeSATExample_isClauseWitness :
    IsClauseWitness threeSATExampleFormula threeSATExampleAssign threeSATExampleClauseWitness := by
  intro i
  fin_cases i <;> decide

/-- Verification of `Π(e') = (1, 0, 1, 0)` (1-indexed `(2, 1, 2, 1)`, `main.tex:590`). -/
theorem threeSATExample_perm_witness_eq :
    ∀ i : Fin 4,
      applyCyclicPermWitness threeSATExamplePerm threeSATExampleClauseWitness i =
        match i with
        | ⟨0, _⟩ => 1
        | ⟨1, _⟩ => 0
        | ⟨2, _⟩ => 1
        | ⟨3, _⟩ => 0 := by
  intro i
  fin_cases i <;> decide

/-- Joint intended-domain non-vacuity witness for 3-SAT completeness (Proposition 6) and perfect
zero knowledge in both query orders (Proposition 8) on the paper's running 3-CNF $\phi'$ over
`ZMod 7`. -/
theorem threeSAT_running_example_witness :
    let _ : Fact (Nat.Prime 7) := ⟨prime_7⟩
    let V1 := adaptiveQubitVerifier (Q₁ := ZMod 7)
      (R₁ := (Fin 5 → ZMod 7) × (Fin 4 × ZMod 3 → ZMod 7)) (Q₂ := Bool)
      (R₂ := ThreeSATBobOutput 4 (ZMod 7)) (2 : ZMod 7) true false (fun w => decide (w.1 0 = 0))
    let V2 := adaptiveQubitVerifier (Q₁ := Bool) (R₁ := ThreeSATBobOutput 4 (ZMod 7))
      (Q₂ := ZMod 7) (R₂ := (Fin 5 → ZMod 7) × (Fin 4 × ZMod 3 → ZMod 7))
      false (5 : ZMod 7) (1 : ZMod 7)
      (fun b => match b with | .resp0 _ _ => false | .resp1 _ _ => true)
    (threeSATGame (F := ZMod 7) threeSATExampleFormula).value = 1 ∧
    (threeSATGame (F := ZMod 7) threeSATExampleFormula).quantumValue = 1 ∧
    IsDensityMatrix (threeSATHonestViewCase1 threeSATExampleFormula threeSATExampleAssign
      threeSATExampleClauseWitness V1 qubitPlusDensity) ∧
    threeSATHonestViewCase1 threeSATExampleFormula threeSATExampleAssign
      threeSATExampleClauseWitness V1 qubitPlusDensity =
      threeSATSimViewCase1 threeSATExampleFormula V1 qubitPlusDensity ∧
    threeSATHonestViewCase2 threeSATExampleFormula threeSATExampleAssign
      threeSATExampleClauseWitness V2 qubitPlusDensity =
      threeSATSimViewCase2 threeSATExampleFormula V2 qubitPlusDensity := by
  let _ : Fact (Nat.Prime 7) := ⟨prime_7⟩
  have hsat : IsThreeCNFSatisfiable threeSATExampleFormula :=
    ⟨threeSATExampleAssign, fun i =>
      ⟨threeSATExampleClauseWitness i, threeSATExample_isClauseWitness i⟩⟩
  refine ⟨threeSAT_perfect_completeness hsat,
    threeSAT_perfect_completeness_quantum hsat,
    isDensityMatrix_threeSATHonestViewCase1 threeSATExampleFormula threeSATExampleAssign
      threeSATExampleClauseWitness _ isDensityMatrix_qubitPlusDensity,
    threeSAT_perfect_zk_case1 threeSATExample_isClauseWitness _ qubitPlusDensity,
    threeSAT_perfect_zk_case2 threeSATExample_isClauseWitness _ qubitPlusDensity⟩

/-- Unsatisfiable 2-variable 4-clause 3-CNF formula:
`(x₀ ∨ x₁ ∨ x₀) ∧ (x₀ ∨ ¬x₁ ∨ x₀) ∧ (¬x₀ ∨ x₁ ∨ ¬x₀) ∧ (¬x₀ ∨ ¬x₁ ∨ ¬x₀)`. -/
def threeSATUnsatFormula : ThreeCNF 2 4
  | ⟨0, _⟩, 0 => (⟨0, by omega⟩, true)
  | ⟨0, _⟩, 1 => (⟨1, by omega⟩, true)
  | ⟨0, _⟩, 2 => (⟨0, by omega⟩, true)
  | ⟨1, _⟩, 0 => (⟨0, by omega⟩, true)
  | ⟨1, _⟩, 1 => (⟨1, by omega⟩, false)
  | ⟨1, _⟩, 2 => (⟨0, by omega⟩, true)
  | ⟨2, _⟩, 0 => (⟨0, by omega⟩, false)
  | ⟨2, _⟩, 1 => (⟨1, by omega⟩, true)
  | ⟨2, _⟩, 2 => (⟨0, by omega⟩, false)
  | ⟨3, _⟩, 0 => (⟨0, by omega⟩, false)
  | ⟨3, _⟩, 1 => (⟨1, by omega⟩, false)
  | ⟨3, _⟩, 2 => (⟨0, by omega⟩, false)

/-- `threeSATUnsatFormula` is unsatisfiable. -/
theorem threeSATUnsat_not_satisfiable : ¬ IsThreeCNFSatisfiable threeSATUnsatFormula := by
  rintro ⟨s', hs'⟩
  cases h0 : s' 0 <;> cases h1 : s' 1
  · obtain ⟨r, hr⟩ := hs' ⟨0, by omega⟩
    fin_cases r <;> simp_all [threeSATUnsatFormula, Literal.eval]
  · obtain ⟨r, hr⟩ := hs' ⟨1, by omega⟩
    fin_cases r <;> simp_all [threeSATUnsatFormula, Literal.eval]
  · obtain ⟨r, hr⟩ := hs' ⟨2, by omega⟩
    fin_cases r <;> simp_all [threeSATUnsatFormula, Literal.eval]
  · obtain ⟨r, hr⟩ := hs' ⟨3, by omega⟩
    fin_cases r <;> simp_all [threeSATUnsatFormula, Literal.eval]

/-- Joint intended-domain non-vacuity witness for Proposition 7 (3-SAT quantum soundness):
on the unsatisfiable 2-variable 4-clause 3-CNF over `𝔽_{331777}` (`k = 2`), the single-round
entangled winning probability is strictly bounded by `3 / 4`. -/
theorem threeSAT_soundness_witness :
    let _ : Fact (Nat.Prime 331777) := ⟨prime_331777⟩
    (threeSATGame (F := ZMod 331777) threeSATUnsatFormula).quantumValue ≤ (3 : ℝ) / 4 := by
  let _ : Fact (Nat.Prime 331777) := ⟨prime_331777⟩
  have hQ : 64 * 3 ^ 4 * 2 ^ (3 * 2) ≤ Fintype.card (ZMod 331777) := by
    rw [ZMod.card]; norm_num
  have hbd := threeSAT_quantum_soundness_exp (F := ZMod 331777) (k := 2)
    threeSATUnsat_not_satisfiable hQ
  have hval : (1 : ℝ) / 2 + (2 : ℝ) ^ (-(2 : ℤ)) = (3 : ℝ) / 4 := by norm_num
  linarith

end Papers.arxiv_2304_09784

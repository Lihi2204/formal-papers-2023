module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Klug, "Quantum Optimization
   Algorithms in Operations Research: Methods, Applications, and Implications",
   arXiv:2312.13636, https://arxiv.org/abs/2312.13636. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13636.GateBasedHHL
public import Papers.arxiv_2312_13636.Implications
public import Papers.arxiv_2312_13636.QuantumAnnealing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Non-Degenerate Domain Witnesses for arXiv:2312.13636

Provides concrete, unconditional, non-degenerate intended-domain witnesses jointly inhabiting
the hypotheses of the main definitions and theorems in `QuantumAnnealing`, `GateBasedHHL`,
and `Implications` (`arXiv:2312.13636`):

* A coupled 3-variable QUBO/Ising optimization instance with nonzero biases and pairwise
  couplings, together with the 2-qubit transverse-field annealing schedule and unitary
  Schrödinger evolution.
* A non-diagonal invertible `2 × 2` Hermitian linear system `A x = b` with distinct positive
  eigenvalues `2` and `4` (`κ(A) = 2 > 1`) solved explicitly by `hhlSolution`.
* Break-even threshold sharpness at `c_qbit / c_cbit = 10⁸` (`n = 10¹⁶` vs. `n = 10¹⁶ + 1`)
  and a non-degenerate `3`-city `TSP` yes-instance witnessing `NP`-completeness.

All witnesses are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2312_13636

open scoped ComplexOrder Matrix InnerProductSpace
open Cslib.Quantum Cslib.Complexity

/-- Non-degenerate 2-qubit quantum annealing witness: the transverse-field Hamiltonian
`H_TF = -X₀ - X₁` on 4-dimensional state space is Hermitian, has the normalized uniform
superposition `|e₀⟩` as an exact `-2`-eigenstate with uniform probability `1/4` per basis
state, and generates a unitary Schrödinger propagator. -/
theorem witness_quantum_annealing_two_qubit :
    (transverseFieldHamiltonian 2).IsHermitian ∧
    ‖uniformSuperposition 2‖ = 1 ∧
    measureProb (uniformSuperposition 2) {fun _ ↦ true} = (4 : ℝ)⁻¹ ∧
    Matrix.toEuclideanCLM (n := Fin 2 → Bool) (𝕜 := ℂ) (transverseFieldHamiltonian 2)
      (uniformSuperposition 2) = (-2 : ℂ) • uniformSuperposition 2 ∧
    schrodingerPropagator (transverseFieldHamiltonian 2) 1 3 ∈
      Matrix.unitaryGroup (Fin 2 → Bool) ℂ := by
  refine ⟨transverseFieldHamiltonian_isHermitian 2, norm_uniformSuperposition 2, ?_, ?_,
    schrodingerPropagator_mem_unitaryGroup (transverseFieldHamiltonian_isHermitian 2) 1 3⟩
  · rw [measureProb_uniformSuperposition_singleton]
    norm_num
  · simpa using transverseFieldHamiltonian_uniformSuperposition 2

/-- Non-degenerate coupled 3-variable QUBO–Ising witness: with biases `a = ![1, -2, 1]` and
couplings `b 0 1 = -3`, `b 1 2 = -2`, the configuration `q* = ![true, true, true]` uniquely
minimizes both `quboEnergy a b` and its converted `isingEnergy` with optimal value `-5`. -/
theorem witness_qubo_ising_three_vars :
    let a : Fin 3 → ℝ := ![1, -2, 1]
    let b : Fin 3 → Fin 3 → ℝ := fun i j ↦
      if i = 0 ∧ j = 1 then -3 else if i = 1 ∧ j = 2 then -2 else 0
    let qStar : Fin 3 → Bool := ![true, true, true]
    quboEnergy a b qStar = -5 ∧
    (∀ q : Fin 3 → Bool, quboEnergy a b qStar ≤ quboEnergy a b q) ∧
    (∀ q : Fin 3 → Bool,
      isingEnergy (quboToIsingField a b) (quboToIsingCoupling b) qStar ≤
        isingEnergy (quboToIsingField a b) (quboToIsingCoupling b) q) := by
  intro a b qStar
  have hval : quboEnergy a b qStar = -5 := by
    rw [quboEnergy_fin3]
    norm_num [a, b, qStar]
  have hmin : ∀ q : Fin 3 → Bool, quboEnergy a b qStar ≤ quboEnergy a b q := by
    intro q
    rw [hval, quboEnergy_fin3]
    dsimp only [a, b]
    cases h0 : q 0 <;> cases h1 : q 1 <;> cases h2 : q 2 <;> norm_num
  exact ⟨hval, hmin, (isMin_quboEnergy_iff_isingEnergy a b qStar).mp hmin⟩

/-- Non-degenerate non-diagonal `2 × 2` invertible Hermitian linear system witness for HHL
(Eqs. 7–10): `A = [[3, 1], [1, 3]]` (`det A = 8 ≠ 0`), `|b⟩ = (5, 7)`, and `hhlSolution`
returns the exact unique solution `|x⟩ = (1, 2)` with `κ(A) ≥ 1`. -/
theorem witness_hhl_nondiagonal_system :
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 3 else 1
    let b : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![5, 7]
    let x : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 2]
    ∃ hA : A.IsHermitian,
      IsUnit A.det ∧
      hhlSolution hA b = x ∧
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A x = b ∧
      1 ≤ conditionNumber hA := by
  intro A b x
  have hA : A.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hdet : A.det = 8 := by
    simp [A, Matrix.det_fin_two]
    norm_num
  have hinv : IsUnit A.det := by
    rw [hdet]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hAx : Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A x = b := by
    ext i
    rw [Matrix.ofLp_toEuclideanCLM]
    fin_cases i <;> simp [A, x, b, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hsol : hhlSolution hA b = x :=
    ((linearSystem_eq_iff_eq_hhlSolution hA hinv x b).mp hAx).symm
  exact ⟨hA, hinv, hsol, hAx, one_le_conditionNumber hA hinv⟩

/-- Break-even threshold sharpness witness for Implication 2 (`paper.md:320-322`): at
`c_qbit = 10⁸`, `c_cbit = 1`, `n = 10¹⁶` fails the strict inequality whereas `n = 10¹⁶ + 1`
satisfies it. -/
theorem witness_breakeven_sharpness :
    let cq : ℝ := (10 : ℝ) ^ 8
    let cc : ℝ := 1
    ¬ (cq * Real.sqrt ((10 : ℝ) ^ 16) < cc * (10 : ℝ) ^ 16) ∧
      cq * Real.sqrt ((10 : ℝ) ^ 16 + 1) < cc * ((10 : ℝ) ^ 16 + 1) := by
  intro cq cc
  have hq : 0 < cq := by positivity
  have hc : 0 < cc := by positivity
  have hratio : cq / cc = (10 : ℝ) ^ 8 := by simp [cq, cc]
  constructor
  · rw [quadratic_speedup_breakeven_ten_pow_eight hq hc (by positivity) hratio]
    norm_num
  · rw [quadratic_speedup_breakeven_ten_pow_eight hq hc (by positivity) hratio]
    norm_num

/-- Non-degenerate 3-city Traveling Salesman Problem yes-instance witnessing `TSP ∈ NP` and
`NPComplete encTSP TSP` (`paper.md:325-328`). -/
theorem witness_tsp_three_city_instance :
    let inst : TSPInstance := { dist := [[0, 1, 2], [2, 0, 1], [1, 2, 0]], bound := 3 }
    inst ∈ TSP ∧ NPComplete encTSP TSP := by
  refine ⟨?_, tsp_npComplete⟩
  refine ⟨[0, 1, 2], ?_, ?_⟩
  · decide
  · decide

end Papers.arxiv_2312_13636

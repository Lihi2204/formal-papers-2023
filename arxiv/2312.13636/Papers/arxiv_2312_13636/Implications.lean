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

public import CslibFrontier.Computability.Complexity.Classes.BQP
public import CslibFrontier.Computability.Complexity.Classes.BQP.Amplification
public import CslibFrontier.Computability.Complexity.Classes.BQP.Classical
public import CslibFrontier.Computability.Complexity.Classes.BQP.Counting
public import CslibFrontier.Computability.Complexity.Classes.EXP.Decidable
public import CslibFrontier.Computability.Complexity.Classes.Inclusions
public import CslibFrontier.Computability.Complexity.Problems.TSP
public import CslibFrontier.Computability.Complexity.Problems.TSP.Symmetric
public import CslibFrontier.Computability.Complexity.Reduction
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complexity and Break-Even Implications from arXiv:2312.13636 (§3)

Formalizes the concrete mathematical and computational-complexity statements in Section 3
("Implications of applying QOAs in OR") of Florian Klug,
*"Quantum Optimization Algorithms in Operations Research: Methods, Applications, and
Implications"* (`arXiv:2312.13636`, `paper.md:305-351`):

* **Implication 1 (`paper.md:309-311`)**: Quantum polynomial-time decision problems (`BQP`)
  do not expand the class of Turing-decidable decision problems
  (`BQP enc ⊆ {A | IsDecidable A enc}`), derived via `BQP ⊆ PSPACE ⊆ EXP ⊆ Decidable`, while
  `P ⊆ BQP`.
* **Implication 2 (`paper.md:318-322`)**: Exact algebraic equivalence for the quadratic-speedup
  cost break-even threshold `c_qbit √n < c_cbit n ↔ n > (c_qbit / c_cbit)²`, together with
  the paper's `10⁸ ↦ 10¹⁶` numerical specialization.
* **Implication 3 and Fig. 6 (`paper.md:325-334`)**: Direct canonical complexity-class
  inclusions `p_subset_bqp` (`P ⊆ BQP`), `p_subset_np` (`P ⊆ NP`), `np_subset_pspace`
  (`NP ⊆ PSPACE`), `bqp_subset_pspace` (`BQP ⊆ PSPACE`), complement closure and
  error-amplification characterization of `BQP`, `NP`-completeness of the Traveling Salesman
  Problem (`tsp_npComplete` and `symTSP_npComplete`), and the reduction equivalence between
  `TSP ∈ P` and `P = NP` (`tsp_mem_P_iff_P_eq_NP`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
directly reusing canonical `CslibFrontier` complexity classes and `Mathlib` analysis.
-/

public section

namespace Papers.arxiv_2312_13636

open Cslib.Complexity Turing.MultiTapeTM

section Implication1Computability

variable {α : Type} {enc : α ↪ List Bool}

/-- **Implication 1 (`paper.md:309-311`)**: every decision problem solvable in bounded-error
quantum polynomial time (`BQP`) is decidable by a classical multi-tape Turing machine. -/
theorem bqp_subset_isDecidable {A : Set α} (hA : A ∈ BQP enc) : IsDecidable A enc :=
  isDecidable_of_mem_EXP (PSPACE_subset_EXP (BQP_subset_PSPACE hA))

/-- Every language in `P` lies in `BQP`, and every language in `BQP` is classically
Turing-decidable (`paper.md:309-311, 328`). -/
theorem p_subset_bqp_subset_isDecidable (enc : α ↪ List Bool) :
    P enc ⊆ BQP enc ∧ ∀ A ∈ BQP enc, IsDecidable A enc :=
  ⟨P_subset_BQP, fun _ hA ↦ bqp_subset_isDecidable hA⟩

end Implication1Computability

section Implication2BreakEven

/-- **Implication 2 break-even inequality (`paper.md:318-321`)**: under a quadratic quantum
speedup (`c_qbit √n` vs. `c_cbit n`) with strictly positive unit costs `c_qbit, c_cbit > 0`
and problem size `n > 0`, quantum processing is strictly cheaper than classical processing
if and only if `n > (c_qbit / c_cbit)²`. -/
theorem quadratic_speedup_breakeven {c_qbit c_cbit n : ℝ} (hq : 0 < c_qbit) (hc : 0 < c_cbit)
    (hn : 0 < n) :
    c_qbit * Real.sqrt n < c_cbit * n ↔ (c_qbit / c_cbit) ^ 2 < n := by
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have hsqrt_sq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn.le
  constructor
  · intro h
    have hdiv : c_qbit / c_cbit < Real.sqrt n := by
      rw [div_lt_iff₀ hc]
      have hmul : c_qbit * Real.sqrt n < (Real.sqrt n * c_cbit) * Real.sqrt n := by
        calc
          c_qbit * Real.sqrt n < c_cbit * n := h
          _ = c_cbit * (Real.sqrt n * Real.sqrt n) := by rw [← sq, hsqrt_sq]
          _ = (Real.sqrt n * c_cbit) * Real.sqrt n := by ring
      exact lt_of_mul_lt_mul_right hmul hsqrt_pos.le
    calc
      (c_qbit / c_cbit) ^ 2 < Real.sqrt n ^ 2 := by
        nlinarith [div_pos hq hc]
      _ = n := hsqrt_sq
  · intro h
    have hdiv : c_qbit / c_cbit < Real.sqrt n := by
      have hsq : (c_qbit / c_cbit) ^ 2 < Real.sqrt n ^ 2 := by rwa [hsqrt_sq]
      nlinarith [div_pos hq hc]
    have hmul : c_qbit < c_cbit * Real.sqrt n := by
      have h1 := (div_lt_iff₀ hc).mp hdiv
      linarith
    calc
      c_qbit * Real.sqrt n < (c_cbit * Real.sqrt n) * Real.sqrt n :=
        mul_lt_mul_of_pos_right hmul hsqrt_pos
      _ = c_cbit * (Real.sqrt n ^ 2) := by ring
      _ = c_cbit * n := by rw [hsqrt_sq]

/-- Non-strict break-even threshold: `c_qbit √n ≤ c_cbit n ↔ (c_qbit / c_cbit)² ≤ n`
for positive `c_qbit`, `c_cbit`, and `n` (`paper.md:318-321`). -/
theorem quadratic_speedup_breakeven_le {c_qbit c_cbit n : ℝ} (hq : 0 < c_qbit) (hc : 0 < c_cbit)
    (hn : 0 < n) :
    c_qbit * Real.sqrt n ≤ c_cbit * n ↔ (c_qbit / c_cbit) ^ 2 ≤ n := by
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have hsqrt_sq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn.le
  constructor
  · intro h
    have hdiv : c_qbit / c_cbit ≤ Real.sqrt n := by
      rw [div_le_iff₀ hc]
      have hmul : c_qbit * Real.sqrt n ≤ (Real.sqrt n * c_cbit) * Real.sqrt n := by
        calc
          c_qbit * Real.sqrt n ≤ c_cbit * n := h
          _ = c_cbit * (Real.sqrt n * Real.sqrt n) := by rw [← sq, hsqrt_sq]
          _ = (Real.sqrt n * c_cbit) * Real.sqrt n := by ring
      exact le_of_mul_le_mul_right hmul hsqrt_pos
    calc
      (c_qbit / c_cbit) ^ 2 ≤ Real.sqrt n ^ 2 := by
        nlinarith [div_pos hq hc]
      _ = n := hsqrt_sq
  · intro h
    have hdiv : c_qbit / c_cbit ≤ Real.sqrt n := by
      have hsq : (c_qbit / c_cbit) ^ 2 ≤ Real.sqrt n ^ 2 := by rwa [hsqrt_sq]
      nlinarith [div_pos hq hc]
    have hmul : c_qbit ≤ c_cbit * Real.sqrt n := by
      have h1 := (div_le_iff₀ hc).mp hdiv
      linarith
    calc
      c_qbit * Real.sqrt n ≤ (c_cbit * Real.sqrt n) * Real.sqrt n :=
        mul_le_mul_of_nonneg_right hmul hsqrt_pos.le
      _ = c_cbit * (Real.sqrt n ^ 2) := by ring
      _ = c_cbit * n := by rw [hsqrt_sq]

/-- **Implication 2 numerical specialization (`paper.md:322`)**: a quantum-to-classical cost
ratio `c_qbit / c_cbit = 10⁸` yields a break-even threshold of `10¹⁶`. -/
theorem quadratic_speedup_breakeven_ten_pow_eight {c_qbit c_cbit n : ℝ} (hq : 0 < c_qbit)
    (hc : 0 < c_cbit) (hn : 0 < n) (hratio : c_qbit / c_cbit = (10 : ℝ) ^ 8) :
    c_qbit * Real.sqrt n < c_cbit * n ↔ (10 : ℝ) ^ 16 < n := by
  rw [quadratic_speedup_breakeven hq hc hn, hratio]
  norm_num

end Implication2BreakEven

section Implication3Complexity

variable {α : Type} {enc : α ↪ List Bool}

/-- **Implication 3 (`paper.md:328`)**: `P ⊆ BQP` — every classically polynomial-time
decidable problem is solvable in bounded-error quantum polynomial time (1:1 recall of
`Cslib.Complexity.P_subset_BQP`). -/
theorem p_subset_bqp : P enc ⊆ BQP enc :=
  P_subset_BQP

/-- **Fig. 6 Euler diagram (`paper.md:327, 333`)**: `P ⊆ NP` (1:1 recall of
`Cslib.Complexity.P_subset_NP`). -/
theorem p_subset_np : P enc ⊆ NP enc :=
  P_subset_NP

/-- **Fig. 6 Euler diagram (`paper.md:327, 333`)**: `NP ⊆ PSPACE` (1:1 recall of
`Cslib.Complexity.NP_subset_PSPACE`). -/
theorem np_subset_pspace : NP enc ⊆ PSPACE enc :=
  NP_subset_PSPACE

/-- **Fig. 6 Euler diagram (`paper.md:327-334`)**: `BQP ⊆ PSPACE` (1:1 recall of
`Cslib.Complexity.BQP_subset_PSPACE`). -/
theorem bqp_subset_pspace : BQP enc ⊆ PSPACE enc :=
  BQP_subset_PSPACE

/-- Combined Fig. 6 complexity hierarchy (`paper.md:327-334`):
`P ⊆ NP ∩ BQP` and `NP ∪ BQP ⊆ PSPACE`. -/
theorem fig6_complexity_hierarchy (enc : α ↪ List Bool) :
    P enc ⊆ NP enc ∩ BQP enc ∧ NP enc ∪ BQP enc ⊆ PSPACE enc := by
  refine ⟨fun A hA ↦ ⟨P_subset_NP hA, P_subset_BQP hA⟩, ?_⟩
  rintro A (hA | hA)
  · exact NP_subset_PSPACE hA
  · exact BQP_subset_PSPACE hA

/-- **BQP complement closure (`paper.md:327-328`)**: `BQP` is closed under complementation
(1:1 recall of `Cslib.Complexity.compl_mem_BQP`). -/
theorem bqp_compl_closed {A : Set α} (hA : A ∈ BQP enc) : Aᶜ ∈ BQP enc :=
  compl_mem_BQP hA

/-- **BQP error-rate amplification (`paper.md:328`)**: the `1/3` bounded-error threshold in the
definition of `BQP` is equivalent to exponentially small error `2^(-q(n))` for every polynomial
`q` (1:1 recall of `Cslib.Complexity.mem_BQP_iff_forall_errorExponent`). -/
theorem bqp_error_amplification {A : Set α} :
    A ∈ BQP enc ↔
      ∀ q : Polynomial ℕ, ∃ F : Cslib.Quantum.UniformCircuitFamily,
        ∀ a,
          (a ∈ A → 1 - ((2 : ℝ) ^ q.eval (enc a).length)⁻¹ ≤ F.acceptProb (enc a)) ∧
          (a ∉ A → F.acceptProb (enc a) ≤ ((2 : ℝ) ^ q.eval (enc a).length)⁻¹) :=
  mem_BQP_iff_forall_errorExponent

/-- **Implication 3 (`paper.md:325, 328`)**: the Traveling Salesman Problem (`TSP`) is
`NP`-complete (1:1 recall of `Cslib.Complexity.TSP_npComplete`). -/
theorem tsp_npComplete : NPComplete encTSP TSP :=
  TSP_npComplete

/-- **Implication 3 (`paper.md:325, 328`)**: the symmetric Traveling Salesman Problem
(`SymTSP`) is `NP`-complete (1:1 recall of `Cslib.Complexity.SymTSP_npComplete`). -/
theorem symTSP_npComplete : NPComplete encSymTSP SymTSP :=
  SymTSP_npComplete

/-- **Implication 3 (`paper.md:327`)**: an `NP`-complete problem such as `TSP` lies in `P`
if and only if `P = NP` across all encoded domains. -/
theorem tsp_mem_P_iff_P_eq_NP :
    TSP ∈ P encTSP ↔ ∀ {β : Type} (encB : β ↪ List Bool), P encB = NP encB :=
  TSP_npComplete.mem_P_iff

/-- **Implication 3 open separation hypothesis (`paper.md:328`)**: the widely believed
statement `NP ⊈ BQP` expressed as a `Prop` predicate over an encoding `enc`. -/
def NPNotSubsetBQP (enc : α ↪ List Bool) : Prop :=
  ¬ NP enc ⊆ BQP enc

/-- Under the open hypothesis `NP ⊈ BQP`, `P` is a strict subset of `NP` (since `P ⊆ BQP`). -/
theorem p_ne_np_of_npNotSubsetBQP (hsep : NPNotSubsetBQP enc) : P enc ≠ NP enc := by
  intro heq
  exact hsep (heq ▸ P_subset_BQP)

/-- Under the open hypothesis `NP ⊈ BQP`, the Traveling Salesman Problem does not lie in `P`
(`paper.md:327-328`). -/
theorem tsp_not_mem_P_of_npNotSubsetBQP (hsep : NPNotSubsetBQP enc) : TSP ∉ P encTSP := by
  intro hTSP
  exact p_ne_np_of_npNotSubsetBQP hsep (tsp_mem_P_iff_P_eq_NP.mp hTSP enc)

end Implication3Complexity

end Papers.arxiv_2312_13636

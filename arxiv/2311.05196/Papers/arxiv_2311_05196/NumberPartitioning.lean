module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Ting Kao, Jia-Le Liao, Hsiu-Chuan Hsu,
   "Solving Combinatorial Optimization Problems on Fujitsu Digital Annealer", arXiv:2311.05196,
   https://arxiv.org/abs/2311.05196. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_05196.IsingQubo

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Number Partitioning Problem in QUBO and Ising Form (`arXiv:2311.05196`, Section II.A)

This module formalizes the number partitioning problem and its QUBO and fully-connected Ising
formulations from Section II.A (Equations (2)–(3)) and Section III.A of Yu-Ting Kao, Jia-Le Liao,
and Hsiu-Chuan Hsu, *Solving Combinatorial Optimization Problems on Fujitsu Digital Annealer*
(`arXiv:2311.05196`), proved under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2311_05196.totalSum`: total sum $c = \sum_j S_j$.
* `Papers.arxiv_2311_05196.sumA`, `Papers.arxiv_2311_05196.sumB`: subset sums
  $\mathrm{SUM}_A = \sum_j S_j x_j$ and $\mathrm{SUM}_B = c - \sum_j S_j x_j$.
* `Papers.arxiv_2311_05196.partitionDiff`: subset-sum discrepancy
  $D = |\mathrm{SUM}_B - \mathrm{SUM}_A|$ (Equation (2)).
* `Papers.arxiv_2311_05196.numPartQuboMatrix`: symmetric QUBO matrix $Q$ with
  $Q_{ii} = S_i(S_i - c)$ and $Q_{ij} = S_i S_j$ for $i \neq j$ (Equation (3)).
* `Papers.arxiv_2311_05196.numPartIsingWeight`,
  `Papers.arxiv_2311_05196.numPartIsingWeightNoDiag`: fully-connected antiferromagnetic Ising
  coupling matrices $w_{ij} = -S_i S_j$.

## Main results

* `Papers.arxiv_2311_05196.partitionDiff_eq_abs_totalSum_sub_two_mul`:
  Equation (2) identity $D = |c - 2 \sum_j S_j x_j|$.
* `Papers.arxiv_2311_05196.partitionDiff_sq_eq_totalSum_sq_add_four_mul_qubo`:
  Equation (3) identity $D^2 = c^2 + 4 X^T Q X$ for all binary $X \in \{0, 1\}^\iota$.
* `Papers.arxiv_2311_05196.partitionDiff_min_iff_qubo_min`:
  exact equivalence between minimizing $D$ and minimizing $X^T Q X$ over binary vectors.
* `Papers.arxiv_2311_05196.partitionDiff_sq_eq_isingEnergy`:
  exact equivalence with the zero-field fully-connected Ising model $E(s) = D^2$.
* `Papers.arxiv_2311_05196.one_le_partitionDiff_of_odd_sum`:
  parity lower bound $D \ge 1$ for integer instances with odd total sum (Section III.A).
-/

public section

open Finset Matrix

namespace Papers.arxiv_2311_05196

/-! ### 1. Subset Sums, Discrepancy (Eq. (2)), and QUBO Matrix -/

section Definitions

variable {ι R : Type*} [Fintype ι]

/-- Total sum $c = \sum_j S_j$ of the input sequence `S : ι → R`. -/
def totalSum [AddCommMonoid R] (S : ι → R) : R :=
  ∑ j : ι, S j

/-- Subset sum $\mathrm{SUM}_A = \sum_j S_j x_j$ for subset $A = \{j \mid x_j = 1\}$. -/
def sumA [Semiring R] (S x : ι → R) : R :=
  ∑ j : ι, S j * x j

/-- Complementary subset sum $\mathrm{SUM}_B = \sum_j S_j - \sum_j S_j x_j$. -/
def sumB [Ring R] (S x : ι → R) : R :=
  totalSum S - sumA S x

/-- The subset-sum discrepancy $D = |\mathrm{SUM}_B - \mathrm{SUM}_A|$
(`arXiv:2311.05196`, Equation (2)). -/
def partitionDiff (S x : ι → ℝ) : ℝ :=
  |sumB S x - sumA S x|

/-- The number-partitioning QUBO matrix $Q$ with $Q_{ii} = S_i(S_i - c)$ and $Q_{ij} = S_i S_j$
for $i \neq j$ (`arXiv:2311.05196`, Equation (3)). -/
def numPartQuboMatrix [Ring R] [DecidableEq ι] (S : ι → R) : Matrix ι ι R :=
  Matrix.of fun i j ↦ if i = j then S i * (S i - totalSum S) else S i * S j

/-- Diagonal entries of `numPartQuboMatrix`: $Q_{ii} = S_i(S_i - c)$. -/
@[simp]
theorem numPartQuboMatrix_diag [Ring R] [DecidableEq ι] (S : ι → R) (i : ι) :
    numPartQuboMatrix S i i = S i * (S i - totalSum S) := by
  simp [numPartQuboMatrix]

/-- Off-diagonal entries of `numPartQuboMatrix`: $Q_{ij} = S_i S_j$ for $i \neq j$. -/
theorem numPartQuboMatrix_offDiag [Ring R] [DecidableEq ι] (S : ι → R) {i j : ι} (hij : i ≠ j) :
    numPartQuboMatrix S i j = S i * S j := by
  simp [numPartQuboMatrix, hij]

/-- The number-partitioning QUBO matrix is symmetric ($Q_{ij} = Q_{ji}$). -/
theorem isSymm_numPartQuboMatrix [CommRing R] [DecidableEq ι] (S : ι → R) :
    (numPartQuboMatrix S).IsSymm := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [Matrix.transpose_apply, numPartQuboMatrix_offDiag S hij,
      numPartQuboMatrix_offDiag S hji, mul_comm]

/-- When every weight $S_i$ is nonzero over a domain, every off-diagonal QUBO coupling is nonzero
(full connectivity of the QUBO graph, `arXiv:2311.05196`, Abstract & §I). -/
theorem numPartQuboMatrix_offDiag_ne_zero [CommRing R] [IsDomain R] [DecidableEq ι]
    {S : ι → R} (hS : ∀ i : ι, S i ≠ 0) {i j : ι} (hij : i ≠ j) :
    numPartQuboMatrix S i j ≠ 0 := by
  rw [numPartQuboMatrix_offDiag S hij]
  exact mul_ne_zero (hS i) (hS j)

/-- `sumB S x` equals `sumA S (complBinary x) = ∑ j, S j * (1 - x j)`. -/
theorem sumB_eq_sumA_complBinary [Ring R] (S x : ι → R) :
    sumB S x = sumA S (complBinary x) := by
  simp only [sumB, totalSum, sumA, complBinary_apply, mul_sub, mul_one, Finset.sum_sub_distrib]

/-- Complementing `x` swaps `sumA` and `sumB`. -/
theorem sumA_complBinary [Ring R] (S x : ι → R) :
    sumA S (complBinary x) = sumB S x :=
  (sumB_eq_sumA_complBinary S x).symm

/-- Complementing `x` maps `sumB` to `sumA`. -/
theorem sumB_complBinary [Ring R] (S x : ι → R) :
    sumB S (complBinary x) = sumA S x := by
  rw [sumB_eq_sumA_complBinary, complBinary_involutive]

/-- Signed difference formula $\mathrm{SUM}_B - \mathrm{SUM}_A = c - 2 \sum_j S_j x_j$. -/
theorem sumB_sub_sumA [CommRing R] (S x : ι → R) :
    sumB S x - sumA S x = totalSum S - 2 * ∑ j : ι, S j * x j := by
  simp only [sumB, sumA]
  ring

/-- **Equation (2)** (`arXiv:2311.05196`, §II.A):
$D = |\mathrm{SUM}_B - \mathrm{SUM}_A| = |c - 2 \sum_j S_j x_j|$. -/
theorem partitionDiff_eq_abs_totalSum_sub_two_mul (S x : ι → ℝ) :
    partitionDiff S x = |totalSum S - 2 * ∑ j : ι, S j * x j| := by
  rw [partitionDiff, sumB_sub_sumA]

/-- Swapping subsets $A$ and $B$ leaves `partitionDiff` invariant. -/
theorem partitionDiff_complBinary (S x : ι → ℝ) :
    partitionDiff S (complBinary x) = partitionDiff S x := by
  rw [partitionDiff, partitionDiff, sumB_complBinary, sumA_complBinary, abs_sub_comm]

/-- Nonnegativity of `partitionDiff`. -/
theorem partitionDiff_nonneg (S x : ι → ℝ) : 0 ≤ partitionDiff S x :=
  abs_nonneg _

end Definitions

/-! ### 2. Equation (3) QUBO Identity and Optimization Equivalence -/

section QuboIdentity

variable {ι : Type*} [Fintype ι]

/-- **Algebraic Equation (3)** over any commutative ring `R`:
for any binary vector $x \in \{0, 1\}^\iota$,
$(\mathrm{SUM}_B - \mathrm{SUM}_A)^2 = c^2 + 4 X^T Q X$. -/
theorem sumB_sub_sumA_sq_eq_totalSum_sq_add_four_mul_qubo {R : Type*} [CommRing R]
    [DecidableEq ι] (S : ι → R) {x : ι → R} (hx : IsBinaryVector x) :
    (sumB S x - sumA S x) ^ 2 =
      (totalSum S) ^ 2 + 4 * quboEnergy (numPartQuboMatrix S) x := by
  have hq : quboEnergy (numPartQuboMatrix S) x =
      (∑ i : ι, S i * x i) ^ 2 - totalSum S * ∑ i : ι, S i * x i := by
    rw [quboEnergy_eq_sum]
    have hsplit : ∀ i j : ι,
        numPartQuboMatrix S i j * x i * x j =
          (S i * x i) * (S j * x j) - if i = j then totalSum S * (S i * (x i * x i)) else 0 := by
      intro i j
      by_cases hij : i = j
      · subst hij
        rw [numPartQuboMatrix_diag]
        simp only [↓reduceIte]
        ring
      · rw [numPartQuboMatrix_offDiag S hij]
        simp only [hij, ↓reduceIte, sub_zero]
        ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have hfirst : (∑ i : ι, ∑ j : ι, S i * x i * (S j * x j)) = (∑ i : ι, S i * x i) ^ 2 := by
      rw [sq, Finset.sum_mul_sum]
    have hsecond :
        (∑ i : ι, ∑ j : ι, if i = j then totalSum S * (S i * (x i * x i)) else 0) =
        totalSum S * ∑ i : ι, S i * x i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, hx.mul_self i]
    rw [hfirst, hsecond]
  rw [sumB_sub_sumA, hq]
  ring

/-- **Equation (3)** (`arXiv:2311.05196`, §II.A):
for every binary vector $X \in \{0, 1\}^\iota$,
$D^2 = c^2 + 4 X^T Q X$. -/
theorem partitionDiff_sq_eq_totalSum_sq_add_four_mul_qubo [DecidableEq ι] (S : ι → ℝ)
    {x : ι → ℝ} (hx : IsBinaryVector x) :
    (partitionDiff S x) ^ 2 = (totalSum S) ^ 2 + 4 * quboEnergy (numPartQuboMatrix S) x := by
  rw [partitionDiff, sq_abs]
  exact sumB_sub_sumA_sq_eq_totalSum_sq_add_four_mul_qubo S hx

/-- Complementing a binary vector preserves the number-partitioning QUBO objective. -/
theorem quboEnergy_numPartQuboMatrix_complBinary [DecidableEq ι] (S : ι → ℝ)
    {x : ι → ℝ} (hx : IsBinaryVector x) :
    quboEnergy (numPartQuboMatrix S) (complBinary x) = quboEnergy (numPartQuboMatrix S) x := by
  have h1 := partitionDiff_sq_eq_totalSum_sq_add_four_mul_qubo S hx.compl
  have h2 := partitionDiff_sq_eq_totalSum_sq_add_four_mul_qubo S hx
  rw [partitionDiff_complBinary] at h1
  linarith

/-- Universal QUBO lower bound: $X^T Q X \ge -c^2 / 4$ for every binary vector $X$. -/
theorem neg_totalSum_sq_div_four_le_quboEnergy [DecidableEq ι] (S : ι → ℝ)
    {x : ι → ℝ} (hx : IsBinaryVector x) :
    -(totalSum S) ^ 2 / 4 ≤ quboEnergy (numPartQuboMatrix S) x := by
  have hEq := partitionDiff_sq_eq_totalSum_sq_add_four_mul_qubo S hx
  have hsq : 0 ≤ (partitionDiff S x) ^ 2 := sq_nonneg _
  linarith

/-- Perfect-partition characterization:
$X^T Q X = -c^2 / 4$ iff $\mathrm{SUM}_A = \mathrm{SUM}_B$. -/
theorem quboEnergy_numPartQuboMatrix_eq_neg_div_four_iff [DecidableEq ι] (S : ι → ℝ)
    {x : ι → ℝ} (hx : IsBinaryVector x) :
    quboEnergy (numPartQuboMatrix S) x = -(totalSum S) ^ 2 / 4 ↔ sumA S x = sumB S x := by
  have hEq := partitionDiff_sq_eq_totalSum_sq_add_four_mul_qubo S hx
  constructor
  · intro hmin
    have hD2 : (partitionDiff S x) ^ 2 = 0 := by linarith
    have hD : partitionDiff S x = 0 := sq_eq_zero_iff.mp hD2
    rw [partitionDiff, abs_eq_zero, sub_eq_zero] at hD
    exact hD.symm
  · intro hAB
    have hD : partitionDiff S x = 0 := by
      rw [partitionDiff, hAB, sub_self, abs_zero]
    rw [hD] at hEq
    linarith

/-- Order equivalence: comparing discrepancies `partitionDiff` on binary vectors is equivalent
to comparing their QUBO objective values. -/
theorem partitionDiff_le_iff_quboEnergy_le [DecidableEq ι] (S : ι → ℝ)
    {x y : ι → ℝ} (hx : IsBinaryVector x) (hy : IsBinaryVector y) :
    partitionDiff S x ≤ partitionDiff S y ↔
      quboEnergy (numPartQuboMatrix S) x ≤ quboEnergy (numPartQuboMatrix S) y := by
  have h1 := partitionDiff_sq_eq_totalSum_sq_add_four_mul_qubo S hx
  have h2 := partitionDiff_sq_eq_totalSum_sq_add_four_mul_qubo S hy
  have hx0 : 0 ≤ partitionDiff S x := partitionDiff_nonneg S x
  have hy0 : 0 ≤ partitionDiff S y := partitionDiff_nonneg S y
  constructor
  · intro hle
    have hsq : (partitionDiff S x) ^ 2 ≤ (partitionDiff S y) ^ 2 :=
      pow_le_pow_left₀ hx0 hle 2
    linarith
  · intro hle
    have hsq : (partitionDiff S x) ^ 2 ≤ (partitionDiff S y) ^ 2 := by linarith
    nlinarith

/-- **Number-partitioning QUBO minimization equivalence**:
a binary vector `x` minimizes the subset-sum discrepancy $D$ over `{0, 1}^ι` if and only if
`x` minimizes $X^T Q X$ over `{0, 1}^ι`. -/
theorem partitionDiff_min_iff_qubo_min [DecidableEq ι] (S : ι → ℝ)
    {x : ι → ℝ} (hx : IsBinaryVector x) :
    (∀ y : ι → ℝ, IsBinaryVector y → partitionDiff S x ≤ partitionDiff S y) ↔
      (∀ y : ι → ℝ, IsBinaryVector y →
        quboEnergy (numPartQuboMatrix S) x ≤ quboEnergy (numPartQuboMatrix S) y) := by
  constructor <;> intro hmin y hy
  · exact (partitionDiff_le_iff_quboEnergy_le S hx hy).mp (hmin y hy)
  · exact (partitionDiff_le_iff_quboEnergy_le S hx hy).mpr (hmin y hy)

/-- Every finite number-partitioning instance admits a globally optimal binary partition. -/
theorem exists_numPart_minimizer (S : ι → ℝ) :
    ∃ x : ι → ℝ, IsBinaryVector x ∧
      ∀ y : ι → ℝ, IsBinaryVector y → partitionDiff S x ≤ partitionDiff S y := by
  classical
  obtain ⟨x, hx, hmin⟩ := exists_qubo_minimizer (numPartQuboMatrix S)
  exact ⟨x, hx, (partitionDiff_min_iff_qubo_min S hx).mpr hmin⟩

end QuboIdentity

/-! ### 3. Fully-Connected Ising Model Equivalence and Integer Parity Lower Bound -/

section IsingAndParity

variable {ι : Type*} [Fintype ι]

/-- Full antiferromagnetic Ising coupling matrix $w_{ij} = -S_i S_j$ for number partitioning. -/
def numPartIsingWeight {R : Type*} [Ring R] (S : ι → R) : Matrix ι ι R :=
  Matrix.of fun i j ↦ -(S i * S j)

/-- Zero-diagonal antiferromagnetic Ising coupling matrix ($w_{ii} = 0$, $w_{ij} = -S_i S_j$
for $i \neq j$). -/
def numPartIsingWeightNoDiag {R : Type*} [Ring R] [DecidableEq ι] (S : ι → R) : Matrix ι ι R :=
  Matrix.of fun i j ↦ if i = j then 0 else -(S i * S j)

/-- Signed sum identity under $s_j = 2 x_j - 1$:
$\mathrm{SUM}_B - \mathrm{SUM}_A = -\sum_j S_j s_j$. -/
theorem sumB_sub_sumA_eq_neg_sum_binaryToSpin (S x : ι → ℝ) :
    sumB S x - sumA S x = -∑ j : ι, S j * binaryToSpin x j := by
  rw [sumB_sub_sumA, totalSum]
  have hterm : ∀ j : ι, S j * binaryToSpin x j = 2 * (S j * x j) - S j := by
    intro j
    rw [binaryToSpin_apply]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- **Direct fully-connected Ising equivalence** (`arXiv:2311.05196`, §I & §II.A):
for every vector `x`, $D^2 = E_{\mathrm{Ising}}(w, 0; 2x - 1)$ with $w_{ij} = -S_i S_j$. -/
theorem partitionDiff_sq_eq_isingEnergy (S x : ι → ℝ) :
    (partitionDiff S x) ^ 2 = isingEnergy (numPartIsingWeight S) 0 (binaryToSpin x) := by
  rw [partitionDiff, sq_abs, sumB_sub_sumA_eq_neg_sum_binaryToSpin, neg_sq, sq, Finset.sum_mul_sum,
    isingEnergy_zero_field_eq_neg_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [numPartIsingWeight, Matrix.of_apply]
  ring

/-- Diagonal separation of the number-partitioning Ising Hamiltonian:
for every binary vector `x`, $D^2 =
  \sum_i S_i^2 + E_{\mathrm{Ising}}(w^{\mathrm{off}}, 0; 2x - 1)$. -/
theorem partitionDiff_sq_eq_sum_sq_add_isingEnergyNoDiag [DecidableEq ι] (S : ι → ℝ)
    {x : ι → ℝ} (hx : IsBinaryVector x) :
    (partitionDiff S x) ^ 2 =
      (∑ i : ι, S i ^ 2) + isingEnergy (numPartIsingWeightNoDiag S) 0 (binaryToSpin x) := by
  rw [partitionDiff_sq_eq_isingEnergy, isingEnergy_zero_field_eq_neg_sum,
    isingEnergy_zero_field_eq_neg_sum]
  have hdiff :
      (∑ i : ι, ∑ j : ι, numPartIsingWeight S i j * binaryToSpin x i * binaryToSpin x j) =
      -(∑ i : ι, S i ^ 2) +
      ∑ i : ι, ∑ j : ι, numPartIsingWeightNoDiag S i j * binaryToSpin x i * binaryToSpin x j := by
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrow : ∀ j : ι,
        numPartIsingWeight S i j * binaryToSpin x i * binaryToSpin x j =
          (if i = j then -(S i ^ 2) else 0) +
          numPartIsingWeightNoDiag S i j * binaryToSpin x i * binaryToSpin x j := by
      intro j
      by_cases hij : i = j
      · subst hij
        have hsq : binaryToSpin x i * binaryToSpin x i = 1 := by
          simpa [sq] using hx.binaryToSpin.sq i
        simp only [numPartIsingWeight, numPartIsingWeightNoDiag, Matrix.of_apply, ↓reduceIte,
          zero_mul, add_zero]
        calc
          -(S i * S i) * binaryToSpin x i * binaryToSpin x i
              = -(S i * S i) * (binaryToSpin x i * binaryToSpin x i) := by ring
          _ = -(S i ^ 2) := by rw [hsq]; ring
      · simp only [numPartIsingWeight, numPartIsingWeightNoDiag, Matrix.of_apply, hij,
          ↓reduceIte, zero_add]
    simp_rw [hrow, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hdiff]
  ring

/-- **Integer parity lower bound** (`arXiv:2311.05196`, §III.A):
for integer weights $S : \iota \to \mathbb{Z}$ whose total sum is odd, every binary partition
has discrepancy $D \ge 1$ (and hence minimum energy $D^2 \ge 1$). -/
theorem one_le_partitionDiff_of_odd_sum {S : ι → ℤ} (hodd : Odd (∑ j : ι, S j))
    {x : ι → ℝ} (hx : IsBinaryVector x) :
    1 ≤ partitionDiff (fun j ↦ (S j : ℝ)) x := by
  obtain ⟨b, rfl⟩ := exists_boolToBinary_eq hx
  let k : ℤ := ∑ j : ι, if b j then S j else 0
  have hA : (∑ j : ι, (S j : ℝ) * boolToBinary (R := ℝ) b j) = (k : ℝ) := by
    simp only [k, Int.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    cases hb : b j <;> simp [boolToBinary_true, boolToBinary_false, hb]
  have hc : totalSum (fun j ↦ (S j : ℝ)) = ((∑ j : ι, S j : ℤ) : ℝ) := by
    simp [totalSum]
  rw [partitionDiff_eq_abs_totalSum_sub_two_mul, hA, hc]
  have hcast : ((∑ j : ι, S j : ℤ) : ℝ) - 2 * (k : ℝ) = (((∑ j : ι, S j) - 2 * k : ℤ) : ℝ) := by
    push_cast; rfl
  rw [hcast]
  have hne : (∑ j : ι, S j) - 2 * k ≠ 0 := by
    obtain ⟨m, hm⟩ := hodd
    omega
  have habs_int : (1 : ℤ) ≤ |(∑ j : ι, S j) - 2 * k| := Int.one_le_abs hne
  exact_mod_cast habs_int

/-- Squared integer parity lower bound: odd total sum implies $D^2 \ge 1$. -/
theorem one_le_partitionDiff_sq_of_odd_sum {S : ι → ℤ} (hodd : Odd (∑ j : ι, S j))
    {x : ι → ℝ} (hx : IsBinaryVector x) :
    1 ≤ (partitionDiff (fun j ↦ (S j : ℝ)) x) ^ 2 := by
  have h1 := one_le_partitionDiff_of_odd_sum hodd hx
  nlinarith

/-! ### 4. Concrete Non-Degenerate Witnesses -/

/-- Non-degenerate even-sum number-partitioning witness `S = (3, 2, 1)`:
`x₀ = (1, 0, 0)` achieves exact balance `D = 0` and minimum QUBO energy `-9`. -/
theorem witness_numPart_even_fin_three :
    let S : Fin 3 → ℝ := ![3, 2, 1]
    let x₀ : Fin 3 → ℝ := ![1, 0, 0]
    (numPartQuboMatrix S).IsSymm ∧ IsBinaryVector x₀ ∧
      partitionDiff S x₀ = 0 ∧
      quboEnergy (numPartQuboMatrix S) x₀ = -9 ∧
      (∀ y : Fin 3 → ℝ, IsBinaryVector y →
        quboEnergy (numPartQuboMatrix S) x₀ ≤ quboEnergy (numPartQuboMatrix S) y) := by
  intro S x₀
  have hx₀ : IsBinaryVector x₀ := IsBinaryVector.of_forall fun i ↦ by
    fin_cases i
    · right; rfl
    · left; rfl
    · left; rfl
  have hc : totalSum S = 6 := by
    simp only [totalSum, S, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hA : sumA S x₀ = 3 := by
    simp only [sumA, S, x₀, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hB : sumB S x₀ = 3 := by
    rw [sumB, hc, hA]
    norm_num
  have hD : partitionDiff S x₀ = 0 := by
    rw [partitionDiff, hB, hA, sub_self, abs_zero]
  have hQ : quboEnergy (numPartQuboMatrix S) x₀ = -9 := by
    have hEq := partitionDiff_sq_eq_totalSum_sq_add_four_mul_qubo S hx₀
    rw [hD, hc] at hEq
    linarith
  have hmin : ∀ y : Fin 3 → ℝ, IsBinaryVector y →
      quboEnergy (numPartQuboMatrix S) x₀ ≤ quboEnergy (numPartQuboMatrix S) y := by
    intro y hy
    have hlb := neg_totalSum_sq_div_four_le_quboEnergy S hy
    rw [hc] at hlb
    linarith
  exact ⟨isSymm_numPartQuboMatrix S, hx₀, hD, hQ, hmin⟩

/-- Non-degenerate odd-sum number-partitioning witness `S = (4, 2, 1)`:
`x₀ = (1, 0, 0)` attains the parity-optimal discrepancy `D = 1` (`D² = 1`) and minimum QUBO energy
`-12`. -/
theorem witness_numPart_odd_fin_three :
    let S : Fin 3 → ℤ := ![4, 2, 1]
    let Sℝ : Fin 3 → ℝ := fun j ↦ (S j : ℝ)
    let x₀ : Fin 3 → ℝ := ![1, 0, 0]
    Odd (∑ j : Fin 3, S j) ∧ IsBinaryVector x₀ ∧
      partitionDiff Sℝ x₀ = 1 ∧
      quboEnergy (numPartQuboMatrix Sℝ) x₀ = -12 ∧
      (∀ y : Fin 3 → ℝ, IsBinaryVector y → partitionDiff Sℝ x₀ ≤ partitionDiff Sℝ y) ∧
      (∀ y : Fin 3 → ℝ, IsBinaryVector y →
        quboEnergy (numPartQuboMatrix Sℝ) x₀ ≤ quboEnergy (numPartQuboMatrix Sℝ) y) := by
  intro S Sℝ x₀
  have hodd : Odd (∑ j : Fin 3, S j) := by
    refine ⟨3, ?_⟩
    simp [S, Fin.sum_univ_three]
  have hx₀ : IsBinaryVector x₀ := IsBinaryVector.of_forall fun i ↦ by
    fin_cases i
    · right; rfl
    · left; rfl
    · left; rfl
  have hc : totalSum Sℝ = 7 := by
    simp only [totalSum, Sℝ, S, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hA : sumA Sℝ x₀ = 4 := by
    simp only [sumA, Sℝ, S, x₀, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hB : sumB Sℝ x₀ = 3 := by
    rw [sumB, hc, hA]
    norm_num
  have hD : partitionDiff Sℝ x₀ = 1 := by
    rw [partitionDiff, hB, hA]
    norm_num
  have hQ : quboEnergy (numPartQuboMatrix Sℝ) x₀ = -12 := by
    have hEq := partitionDiff_sq_eq_totalSum_sq_add_four_mul_qubo Sℝ hx₀
    rw [hD, hc] at hEq
    linarith
  have hminD : ∀ y : Fin 3 → ℝ, IsBinaryVector y → partitionDiff Sℝ x₀ ≤ partitionDiff Sℝ y := by
    intro y hy
    rw [hD]
    exact one_le_partitionDiff_of_odd_sum hodd hy
  exact ⟨hodd, hx₀, hD, hQ, hminD, (partitionDiff_min_iff_qubo_min Sℝ hx₀).mp hminD⟩

end IsingAndParity

end Papers.arxiv_2311_05196

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcos Salvatierra, Juan G. Colonna, Mario
   Salvatierra Jr., Alcides de C. Amorim Neto, "A note on improving the search of optimal prices in
   envy-free perfect matchings", arXiv:2308.12858, https://arxiv.org/abs/2308.12858. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.Mechanism.CombinatorialAuction.Walrasian
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Matrix.PEquiv
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Tactic.Linarith

/-!
# Envy-Free Perfect Matchings: Core Definitions

Core mathematical model for the unit-demand envy-free perfect matching problem studied in
Salvatierra, Colonna, Salvatierra, and Amorim Neto,
*A note on improving the search of optimal prices in envy-free perfect matchings*
(`arXiv:2308.12858`, Sections 1–2, `main.tex`).

An instance consists of a finite nonempty type `ι` indexing both the `n` consumers and the `n`
single-copy items, together with a valuation matrix `V : Matrix ι ι ℝ`. Each consumer `i` has
unit-demand valuation `unitDemandValuation V i S` equal to `V i j` for singleton bundles `{j}`
and `0` otherwise (`main.tex:94,107`). A perfect matching `σ : Equiv.Perm ι` allocates item `σ i`
to consumer `i`, realized as a `Cslib.GameTheory.CombinatorialAuction.Allocation` via
`permAllocation σ`. Envy-free perfect matchings with nonnegative prices coincide identically with
`Cslib.GameTheory.CombinatorialAuction.IsWalrasianEquilibrium` on `unitDemandValuation V` and
`permAllocation σ`.

Given a maximum-weight perfect matching `σ` with permutation matrix `X = permMatrixOfPerm σ`, the
permuted valuation matrix is `V' = Xᵀ * V` (`permutedValuation V σ`), the reduced-utility matrix
is `U = (v'_{ij} - v'_{jj})` (`utilityMatrix V'`), and the iterative utility sequence `y_j^{(t)}`
(`utilitySeq U t j`) evolves from `y_j^{(0)} = 0` by `y_j^{(t+1)} = max_k (y_k^{(t)} + u_{jk})`
(`main.tex:147,177-180`).

## Main definitions

* `unitDemandValuation`, `permAllocation`: unit-demand bundle valuations and perfect-matching
  allocations in `Cslib.GameTheory.CombinatorialAuction`.
* `IsEnvyFreePerfectMatching`, `IsEnvyFreePricing`, `revenue`, `IsRevenueOptimalEnvyFreePricing`:
  envy-free perfect matchings, envy-free price vectors, seller revenue, and revenue optimality.
* `matchingWeight`, `IsMaxWeightMatching`, `permutedValuation`: social welfare of a perfect
  matching, maximum-weight perfect matchings, and `V' = Xᵀ * V`.
* `utilityMatrix`, `IsUtilityFeasible`, `IsMinimalUtilityFeasible`: reduced-utility matrix
  `U_{ij} = v'_{ij} - v'_{jj}` and feasibility/minimality for equation `(1)`.
* `utilitySeq`, `optimalUtilities`, `optimalPrices`: the dynamic programming utility sequence
  `(2)`, its `(n - 1)`-th iterate, and the induced price vector `(4)`.
-/

public section

namespace Papers.arxiv_2308_12858

open Finset Matrix
open Cslib.GameTheory.CombinatorialAuction

section AuctionModel

variable {ι : Type*}

/-- Unit-demand bundle valuation induced by an `ι × ι` valuation matrix `V`: consumer `i` values a
singleton bundle `{j}` at `V i j`, and assigns valuation `0` to `∅` and to every bundle of size
greater than `1` (`main.tex:94,107`). -/
def unitDemandValuation (V : Matrix ι ι ℝ) (i : ι) (S : Finset ι) : ℝ :=
  if S.card = 1 then ∑ j ∈ S, V i j else 0

@[simp]
theorem unitDemandValuation_empty (V : Matrix ι ι ℝ) (i : ι) :
    unitDemandValuation V i ∅ = 0 := by
  simp [unitDemandValuation]

@[simp]
theorem unitDemandValuation_singleton (V : Matrix ι ι ℝ) (i j : ι) :
    unitDemandValuation V i {j} = V i j := by
  simp [unitDemandValuation]

/-- A unit-demand valuation vanishes on every bundle whose cardinality is not `1`. -/
theorem unitDemandValuation_of_card_ne_one (V : Matrix ι ι ℝ) (i : ι) {S : Finset ι}
    (hS : S.card ≠ 1) : unitDemandValuation V i S = 0 := by
  simp [unitDemandValuation, hS]

/-- The combinatorial-auction allocation associated with a perfect matching `σ : Equiv.Perm ι`:
each consumer `i` receives the singleton bundle `{σ i}` (`main.tex:107`). -/
def permAllocation (σ : Equiv.Perm ι) : Allocation ι ι where
  bundle i := {σ i}
  disjoint _ _ hne := Finset.disjoint_singleton.mpr (σ.injective.ne hne)

@[simp]
theorem permAllocation_bundle (σ : Equiv.Perm ι) (i : ι) :
    (permAllocation σ).bundle i = {σ i} := by rfl

/-- The social welfare of a perfect matching `σ : Equiv.Perm ι`, equal to `∑ i, V i (σ i)`
(`main.tex:134`). -/
def matchingWeight [Fintype ι] (V : Matrix ι ι ℝ) (σ : Equiv.Perm ι) : ℝ :=
  ∑ i : ι, V i (σ i)

/-- Expression of `matchingWeight` as the sum of matched consumer valuations. -/
theorem matchingWeight_eq_sum [Fintype ι] (V : Matrix ι ι ℝ) (σ : Equiv.Perm ι) :
    matchingWeight V σ = ∑ i : ι, V i (σ i) := by rfl

/-- The combinatorial-auction social welfare of `permAllocation σ` equals `matchingWeight V σ`. -/
@[simp]
theorem welfare_permAllocation [Fintype ι] (V : Matrix ι ι ℝ) (σ : Equiv.Perm ι) :
    welfare (unitDemandValuation V) (permAllocation σ) = matchingWeight V σ := by
  simp [welfare, matchingWeight]

/-- A perfect matching `σ` and price vector `p` form an *envy-free perfect matching* if `(p, σ)`
is a Walrasian equilibrium of the unit-demand combinatorial auction: prices are nonnegative and
each consumer's assigned item `{σ i}` lies in their demand set `D_i(p)` (`main.tex:94-107`). -/
def IsEnvyFreePerfectMatching (V : Matrix ι ι ℝ) (p : ι → ℝ) (σ : Equiv.Perm ι) : Prop :=
  IsWalrasianEquilibrium (unitDemandValuation V) p (permAllocation σ)

/-- Extract the underlying combinatorial-auction Walrasian equilibrium from an envy-free perfect
matching. -/
theorem IsEnvyFreePerfectMatching.toWalrasianEquilibrium {V : Matrix ι ι ℝ} {p : ι → ℝ}
    {σ : Equiv.Perm ι} (h : IsEnvyFreePerfectMatching V p σ) :
    IsWalrasianEquilibrium (unitDemandValuation V) p (permAllocation σ) := by exact h

/-- Characterization of an envy-free perfect matching in terms of itemwise inequalities:
nonnegative prices `p_j ≥ 0`, nonnegative buyer utilities `v_{i,σ(i)} - p_{σ(i)} ≥ 0`, and no
envy `v_{i,k} - p_k ≤ v_{i,σ(i)} - p_{σ(i)}` (`main.tex:95-107`). -/
theorem isEnvyFreePerfectMatching_iff (V : Matrix ι ι ℝ) (p : ι → ℝ) (σ : Equiv.Perm ι) :
    IsEnvyFreePerfectMatching V p σ ↔
      (∀ j, 0 ≤ p j) ∧
      (∀ i, 0 ≤ V i (σ i) - p (σ i)) ∧
      (∀ i k, V i k - p k ≤ V i (σ i) - p (σ i)) := by
  constructor
  · intro h
    refine ⟨h.price_nonneg, fun i ↦ ?_, fun i k ↦ ?_⟩
    · simpa using h.demand i ∅
    · simpa using h.demand i {k}
  · rintro ⟨hp, hir, hef⟩
    refine ⟨hp, fun i S ↦ ?_, fun j hj ↦ ?_⟩
    · simp only [permAllocation_bundle, unitDemandValuation_singleton, Finset.sum_singleton]
      by_cases hcard : S.card = 1
      · obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp hcard
        simpa using hef i k
      · rw [unitDemandValuation_of_card_ne_one V i hcard]
        have hsum : 0 ≤ ∑ j ∈ S, p j := Finset.sum_nonneg fun j _ ↦ hp j
        linarith [hir i]
    · exact False.elim (hj (σ.symm j) (by simp))

/-- A price vector `p` is *envy-free* (for the envy-free perfect matching problem) if it admits a
perfect matching `σ` such that `(p, σ)` is envy-free (`main.tex:99-107`). -/
def IsEnvyFreePricing (V : Matrix ι ι ℝ) (p : ι → ℝ) : Prop :=
  ∃ σ : Equiv.Perm ι, IsEnvyFreePerfectMatching V p σ

/-- Characterization of `IsEnvyFreePricing` by existence of a supporting perfect matching. -/
theorem isEnvyFreePricing_iff (V : Matrix ι ι ℝ) (p : ι → ℝ) :
    IsEnvyFreePricing V p ↔ ∃ σ : Equiv.Perm ι, IsEnvyFreePerfectMatching V p σ := by rfl

/-- Seller's total revenue `∑ j, p_j` when all `n` items are sold at prices `p`
(`main.tex:103,107`). -/
def revenue [Fintype ι] (p : ι → ℝ) : ℝ :=
  ∑ j : ι, p j

/-- Expression of `revenue` as the sum of all item prices. -/
theorem revenue_eq_sum [Fintype ι] (p : ι → ℝ) : revenue p = ∑ j : ι, p j := by rfl

/-- A price vector `p` is a *revenue-optimal envy-free pricing* for the envy-free perfect matching
problem if it is envy-free and maximizes total seller revenue among all envy-free price vectors
(`main.tex:103,253`). -/
structure IsRevenueOptimalEnvyFreePricing [Fintype ι] (V : Matrix ι ι ℝ) (p : ι → ℝ) : Prop where
  /-- The price vector `p` admits an envy-free perfect matching. -/
  envyFree : IsEnvyFreePricing V p
  /-- No envy-free price vector achieves strictly greater seller revenue than `p`. -/
  revenue_le : ∀ q : ι → ℝ, IsEnvyFreePricing V q → revenue q ≤ revenue p

/-- A perfect matching `σ : Equiv.Perm ι` is a *maximum-weight perfect matching* if its social
welfare `∑ i, V i (σ i)` is at least that of every other perfect matching (`main.tex:134`). -/
def IsMaxWeightMatching [Fintype ι] (V : Matrix ι ι ℝ) (σ : Equiv.Perm ι) : Prop :=
  ∀ τ : Equiv.Perm ι, matchingWeight V τ ≤ matchingWeight V σ

/-- Characterization of `IsMaxWeightMatching`. -/
theorem isMaxWeightMatching_iff [Fintype ι] (V : Matrix ι ι ℝ) (σ : Equiv.Perm ι) :
    IsMaxWeightMatching V σ ↔ ∀ τ : Equiv.Perm ι, matchingWeight V τ ≤ matchingWeight V σ := by
  rfl

/-- A maximum-weight perfect matching achieves at least the weight of any perfect matching `τ`. -/
theorem IsMaxWeightMatching.le [Fintype ι] {V : Matrix ι ι ℝ} {σ : Equiv.Perm ι}
    (h : IsMaxWeightMatching V σ) (τ : Equiv.Perm ι) :
    matchingWeight V τ ≤ matchingWeight V σ := by exact h τ

end AuctionModel

section PermutedMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The binary permutation matrix `X ∈ {0, 1}^{n × n}` associated with a perfect matching
`σ : Equiv.Perm ι`, with `X i j = 1` iff `j = σ i` (`main.tex:134`). Defined directly via
`PEquiv.toMatrix` (matching `Equiv.Perm.permMatrix`). -/
def permMatrixOfPerm (σ : Equiv.Perm ι) : Matrix ι ι ℝ :=
  σ.toPEquiv.toMatrix

/-- The row-permuted valuation matrix `V' = Xᵀ * V` associated with the permutation matrix
`X = permMatrixOfPerm σ` of a perfect matching `σ` (`main.tex:136`). Entry `(j, k)` is the
valuation of the consumer matched to item `j` for item `k`. -/
def permutedValuation (V : Matrix ι ι ℝ) (σ : Equiv.Perm ι) : Matrix ι ι ℝ :=
  (permMatrixOfPerm σ)ᵀ * V

/-- Entry `(j, k)` of `V' = Xᵀ * V` equals `V (σ.symm j) k`. -/
@[simp]
theorem permutedValuation_apply (V : Matrix ι ι ℝ) (σ : Equiv.Perm ι) (j k : ι) :
    permutedValuation V σ j k = V (σ.symm j) k := by
  simp only [permutedValuation, permMatrixOfPerm, ← PEquiv.toMatrix_symm, ← Equiv.toPEquiv_symm,
    Matrix.mul_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
    Option.some.injEq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- The trace `tr(Xᵀ * V)` equals the matching weight `∑ i, V i (σ i)` (`main.tex:143`). -/
@[simp]
theorem trace_permutedValuation (V : Matrix ι ι ℝ) (σ : Equiv.Perm ι) :
    (permutedValuation V σ).trace = matchingWeight V σ := by
  simp only [Matrix.trace, Matrix.diag_apply, permutedValuation_apply, matchingWeight]
  simpa only [Equiv.apply_symm_apply] using Equiv.sum_comp σ.symm (fun i ↦ V i (σ i))

/-- `σ` is a maximum-weight perfect matching iff `tr(Xᵀ * V)` is maximal over all permutation
matrices `Π = permMatrixOfPerm τ` (`main.tex:134,143`). -/
theorem isMaxWeightMatching_iff_trace (V : Matrix ι ι ℝ) (σ : Equiv.Perm ι) :
    IsMaxWeightMatching V σ ↔
      ∀ τ : Equiv.Perm ι,
        ((permMatrixOfPerm τ)ᵀ * V).trace ≤ ((permMatrixOfPerm σ)ᵀ * V).trace := by
  simp only [IsMaxWeightMatching, ← trace_permutedValuation, permutedValuation]

end PermutedMatrix

section UtilityMatrixAndSequence

variable {ι : Type*}

/-- The reduced-utility matrix `𝒰 = (u_{ij})` defined by `u_{ij} = v'_{ij} - v'_{jj}`
(`main.tex:147`). -/
def utilityMatrix (V' : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ V' i j - V' j j

@[simp]
theorem utilityMatrix_apply (V' : Matrix ι ι ℝ) (i j : ι) :
    utilityMatrix V' i j = V' i j - V' j j := by rfl

/-- Diagonal entries of the reduced-utility matrix `𝒰` vanish (`u_{jj} = 0`, `main.tex:155`). -/
theorem utilityMatrix_diag (V' : Matrix ι ι ℝ) (j : ι) :
    utilityMatrix V' j j = 0 :=
  sub_self (V' j j)

/-- A vector `y : ι → ℝ` is *utility-feasible* for `U` if its coordinates are nonnegative and
satisfy the difference-constraint inequalities `y_j ≥ y_k + u_{jk}` for all `j ≠ k`
(`main.tex:162-165`). -/
structure IsUtilityFeasible (U : Matrix ι ι ℝ) (y : ι → ℝ) : Prop where
  /-- Every consumer's utility is nonnegative. -/
  nonneg : ∀ j, 0 ≤ y j
  /-- Difference constraints `y_k + u_{jk} ≤ y_j` for distinct `j ≠ k`. -/
  diff_le : ∀ j k, j ≠ k → y k + U j k ≤ y j

/-- Under `U j j = 0`, utility feasibility holds for all pairs `(j, k)` including `j = k`. -/
theorem IsUtilityFeasible.le_of_diag_zero {U : Matrix ι ι ℝ} {y : ι → ℝ}
    (hy : IsUtilityFeasible U y) (hdiag : ∀ j, U j j = 0) (j k : ι) :
    y k + U j k ≤ y j := by
  by_cases hjk : j = k
  · subst hjk
    simp [hdiag j]
  · exact hy.diff_le j k hjk

/-- A vector `y : ι → ℝ` is a *minimal* utility-feasible vector for `U` if it is utility-feasible
and no utility-feasible `z ≤ y` differs from `y` (`main.tex:162,221`). -/
structure IsMinimalUtilityFeasible (U : Matrix ι ι ℝ) (y : ι → ℝ) : Prop where
  /-- The vector `y` is utility-feasible for `U`. -/
  feasible : IsUtilityFeasible U y
  /-- No utility-feasible vector `z ≤ y` is strictly smaller at any coordinate. -/
  minimal : ∀ z : ι → ℝ, IsUtilityFeasible U z → (∀ j, z j ≤ y j) → ∀ j, z j = y j

/-- The iterative utility sequence `(y_j^{(t)})_{t ∈ ℕ}` defined by `y_j^{(0)} = 0` and
`y_j^{(t+1)} = max_{k ∈ I} (y_k^{(t)} + u_{jk})` (`main.tex:177-180`). -/
def utilitySeq [Fintype ι] [Nonempty ι] (U : Matrix ι ι ℝ) : ℕ → ι → ℝ
  | 0, _ => 0
  | t + 1, j => Finset.univ.sup' Finset.univ_nonempty fun k ↦ utilitySeq U t k + U j k

@[simp]
theorem utilitySeq_zero [Fintype ι] [Nonempty ι] (U : Matrix ι ι ℝ) (j : ι) :
    utilitySeq U 0 j = 0 := by rfl

/-- Recursive step equation of `utilitySeq`. -/
theorem utilitySeq_succ [Fintype ι] [Nonempty ι] (U : Matrix ι ι ℝ) (t : ℕ) (j : ι) :
    utilitySeq U (t + 1) j =
      Finset.univ.sup' Finset.univ_nonempty fun k ↦ utilitySeq U t k + U j k := by rfl

/-- At `t = 1`, `y_j^{(1)} = max_{k ∈ I} u_{jk}`, matching Step 3 of `PricesEFPM`
(`main.tex:281`). -/
theorem utilitySeq_one [Fintype ι] [Nonempty ι] (U : Matrix ι ι ℝ) (j : ι) :
    utilitySeq U 1 j = Finset.univ.sup' Finset.univ_nonempty fun k ↦ U j k := by
  simp [utilitySeq]

/-- Step-wise relaxation inequality `y_k^{(t)} + u_{jk} ≤ y_j^{(t+1)}`. -/
theorem add_le_utilitySeq_succ [Fintype ι] [Nonempty ι] (U : Matrix ι ι ℝ) (t : ℕ) (j k : ι) :
    utilitySeq U t k + U j k ≤ utilitySeq U (t + 1) j :=
  Finset.le_sup' (f := fun l ↦ utilitySeq U t l + U j l) (Finset.mem_univ k)

/-- Every value `y_j^{(t+1)}` is attained by some maximizer `k ∈ ι`. -/
theorem exists_utilitySeq_succ_eq [Fintype ι] [Nonempty ι] (U : Matrix ι ι ℝ) (t : ℕ) (j : ι) :
    ∃ k : ι, utilitySeq U (t + 1) j = utilitySeq U t k + U j k := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun l ↦ utilitySeq U t l + U j l)
  exact ⟨k, hk⟩

/-- When the diagonal of `U` vanishes, each step is nondecreasing: `y_j^{(t)} ≤ y_j^{(t+1)}`. -/
theorem utilitySeq_le_succ [Fintype ι] [Nonempty ι] {U : Matrix ι ι ℝ}
    (hdiag : ∀ j, U j j = 0) (t : ℕ) (j : ι) :
    utilitySeq U t j ≤ utilitySeq U (t + 1) j := by
  have h := add_le_utilitySeq_succ U t j j
  simpa [hdiag j] using h

/-- When the diagonal of `U` vanishes, `t ↦ y_j^{(t)}` is monotone nondecreasing. -/
theorem utilitySeq_mono [Fintype ι] [Nonempty ι] {U : Matrix ι ι ℝ}
    (hdiag : ∀ j, U j j = 0) (j : ι) : Monotone fun t ↦ utilitySeq U t j :=
  monotone_nat_of_le_succ fun t ↦ utilitySeq_le_succ hdiag t j

/-- When the diagonal of `U` vanishes, every iterate `y_j^{(t)}` is nonnegative. -/
theorem utilitySeq_nonneg [Fintype ι] [Nonempty ι] {U : Matrix ι ι ℝ}
    (hdiag : ∀ j, U j j = 0) (t : ℕ) (j : ι) : 0 ≤ utilitySeq U t j := by
  simpa [utilitySeq_zero] using utilitySeq_mono hdiag j (Nat.zero_le t)

/-- If the sequence stabilizes at step `t` (`y^{(t+1)} = y^{(t)}`), then it remains constant for
all `s ≥ t`. -/
theorem utilitySeq_eq_of_eq_succ [Fintype ι] [Nonempty ι] {U : Matrix ι ι ℝ} {t : ℕ}
    (hstab : ∀ j, utilitySeq U (t + 1) j = utilitySeq U t j) :
    ∀ s ≥ t, ∀ j, utilitySeq U s j = utilitySeq U t j := by
  intro s hs
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs
  clear hs
  induction d with
  | zero => intro j; simp
  | succ d ih =>
    intro j
    rw [← add_assoc, utilitySeq_succ]
    have heq : (fun k ↦ utilitySeq U (t + d) k + U j k) = (fun k ↦ utilitySeq U t k + U j k) := by
      funext k
      rw [ih k]
    rw [heq]
    exact hstab j

/-- The `(n - 1)`-th iterate `y_j = y_j^{(n-1)}` produced from valuation matrix `V` and perfect
matching `σ` (`main.tex:183,221`). -/
def optimalUtilities [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (V : Matrix ι ι ℝ) (σ : Equiv.Perm ι) : ι → ℝ :=
  utilitySeq (utilityMatrix (permutedValuation V σ)) (Fintype.card ι - 1)

/-- Function-level formula for `optimalUtilities`. -/
theorem optimalUtilities_eq [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (V : Matrix ι ι ℝ) (σ : Equiv.Perm ι) :
    optimalUtilities V σ =
      utilitySeq (utilityMatrix (permutedValuation V σ)) (Fintype.card ι - 1) := by rfl

/-- Pointwise evaluation of `optimalUtilities`. -/
theorem optimalUtilities_apply [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (V : Matrix ι ι ℝ) (σ : Equiv.Perm ι) (j : ι) :
    optimalUtilities V σ j =
      utilitySeq (utilityMatrix (permutedValuation V σ)) (Fintype.card ι - 1) j := by rfl

/-- The price vector `p_j = v'_{jj} - y_j` induced by `optimalUtilities V σ`
(`main.tex:250-252`). -/
def optimalPrices [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (V : Matrix ι ι ℝ) (σ : Equiv.Perm ι) : ι → ℝ :=
  fun j ↦ permutedValuation V σ j j - optimalUtilities V σ j

/-- Function-level formula for `optimalPrices`. -/
theorem optimalPrices_eq [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (V : Matrix ι ι ℝ) (σ : Equiv.Perm ι) :
    optimalPrices V σ = fun j ↦ permutedValuation V σ j j - optimalUtilities V σ j := by rfl

/-- Pointwise evaluation of `optimalPrices`. -/
theorem optimalPrices_apply [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (V : Matrix ι ι ℝ) (σ : Equiv.Perm ι) (j : ι) :
    optimalPrices V σ j = permutedValuation V σ j j - optimalUtilities V σ j := by rfl

end UtilityMatrixAndSequence

end Papers.arxiv_2308_12858

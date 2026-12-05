module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannaneh Akrami, Bhaskar Ray Chaudhury,
   Jugal Garg, Kurt Mehlhorn, Ruta Mehta, "Fair and Efficient Allocation of Indivisible Chores
   with Surplus", arXiv:2305.04788, https://arxiv.org/abs/2305.04788. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.FairDivision.Indivisible.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Fair and Efficient Allocation of Indivisible Chores with Surplus

This module defines the mathematical objects of *Fair and Efficient Allocation of Indivisible
Chores with Surplus* (`arXiv:2305.04788`), Sections 1, 2, 4, and Appendix A, built on the
canonical `Cslib.GameTheory.FairDivision.Indivisible.BundleAllocation` and
`Cslib.GameTheory.FairDivision.Indivisible.AdditiveValuation` carriers.

## Main definitions

* `Papers.arxiv_2305_04788.IsFractionalAllocation`,
  `Papers.arxiv_2305_04788.fracDisutility`,
  `Papers.arxiv_2305_04788.integralToFractional`: fractional chore allocations and additive
  fractional disutility.
* `Papers.arxiv_2305_04788.IsChoreEF`, `Papers.arxiv_2305_04788.IsChoreEF1`,
  `Papers.arxiv_2305_04788.IsChoreEFX`, `Papers.arxiv_2305_04788.IsChoreTEFX`,
  `Papers.arxiv_2305_04788.IsChoreProportional`,
  `Papers.arxiv_2305_04788.IsChorePO`, `Papers.arxiv_2305_04788.IsChoreFPO`:
  fairness and efficiency notions for indivisible and fractional chore allocations.
* `Papers.arxiv_2305_04788.SurplusAllocation`: complete allocation with `surplus` copied
  chores (Section 1.1).
* `Papers.arxiv_2305_04788.ChoreFisherMarket`,
  `Papers.arxiv_2305_04788.mpb`,
  `Papers.arxiv_2305_04788.IsFisherEquilibrium`,
  `Papers.arxiv_2305_04788.IsApproxCEEI`,
  `Papers.arxiv_2305_04788.IsPEF1`,
  `Papers.arxiv_2305_04788.paymentGraph`: Fisher market equilibria, `(1 - ε)`-CEEI,
  payment-EF1, and bipartite payment graphs (Section 2).
* `Papers.arxiv_2305_04788.IsTEFXFeasible`, `Papers.arxiv_2305_04788.IsEFXFeasible`,
  `Papers.arxiv_2305_04788.IsNonDegenerate`: tEFX/EFX feasibility and non-degeneracy
  (Section 4, Appendix A).
-/

public section

namespace Papers.arxiv_2305_04788

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Fractional allocations and chore fairness/efficiency notions -/

/-- A fractional allocation `x : Fin n → Fin m → ℝ` assigns a nonnegative fraction `x i c` of
each chore `c` to agent `i` such that every chore clears (`∑ i, x i c = 1`). -/
structure IsFractionalAllocation {n m : ℕ} (x : Fin n → Fin m → ℝ) : Prop where
  /-- Every allocated fraction is nonnegative. -/
  nonneg : ∀ i c, 0 ≤ x i c
  /-- Every chore is completely allocated across agents. -/
  clears : ∀ c, ∑ i : Fin n, x i c = 1

/-- Additive disutility `∑ c, x i c * d.weight i c` incurred by agent `i` under fractional
allocation `x`. -/
@[expose] def fracDisutility {n m : ℕ} (d : AdditiveValuation n m ℝ)
    (x : Fin n → Fin m → ℝ) (i : Fin n) : ℝ :=
  ∑ c : Fin m, x i c * d.weight i c

/-- Embed an integral `BundleAllocation` as a `0`/`1`-valued fractional allocation. -/
@[expose] def integralToFractional {n m : ℕ} (A : BundleAllocation n m) : Fin n → Fin m → ℝ :=
  fun i c ↦ if c ∈ A.bundle i then 1 else 0

/-- Exact envy-freeness (`EF`) for indivisible chores: every agent weakly prefers her own bundle
(lower disutility) to every other agent's bundle. -/
@[expose] def IsChoreEF {n m : ℕ} (d : AdditiveValuation n m ℝ)
    (A : BundleAllocation n m) : Prop :=
  ∀ i j : Fin n, d.bundleVal i (A.bundle i) ≤ d.bundleVal i (A.bundle j)

/-- Envy-freeness up to one chore (`EF1`): for all `i, j`, either `d_i(A_i) ≤ d_i(A_j)` or some
chore `c ∈ A_i` satisfies `d_i(A_i \ {c}) ≤ d_i(A_j)`. -/
@[expose] def IsChoreEF1 {n m : ℕ} (d : AdditiveValuation n m ℝ)
    (A : BundleAllocation n m) : Prop :=
  ∀ i j : Fin n,
    d.bundleVal i (A.bundle i) ≤ d.bundleVal i (A.bundle j) ∨
      ∃ c ∈ A.bundle i, d.bundleVal i ((A.bundle i).erase c) ≤ d.bundleVal i (A.bundle j)

/-- Envy-freeness up to any chore (`EFX`): for all `i, j` and every chore `c ∈ A_i`,
`d_i(A_i \ {c}) ≤ d_i(A_j)`. -/
@[expose] def IsChoreEFX {n m : ℕ} (d : AdditiveValuation n m ℝ)
    (A : BundleAllocation n m) : Prop :=
  ∀ i j : Fin n, ∀ c ∈ A.bundle i,
    d.bundleVal i ((A.bundle i).erase c) ≤ d.bundleVal i (A.bundle j)

/-- Envy-freeness up to transferring any chore (`tEFX`): for all `i, j` and every `c ∈ A_i`,
`d_i(A_i \ {c}) ≤ d_i(A_j ∪ {c})`. -/
@[expose] def IsChoreTEFX {n m : ℕ} (d : AdditiveValuation n m ℝ)
    (A : BundleAllocation n m) : Prop :=
  ∀ i j : Fin n, ∀ c ∈ A.bundle i,
    d.bundleVal i ((A.bundle i).erase c) ≤ d.bundleVal i (insert c (A.bundle j))

/-- Proportionality for indivisible chores: every agent's disutility is at most a `1 / n` share
of her total disutility for all chores (`d_i(A_i) ≤ d_i(M) / n`). -/
@[expose] def IsChoreProportional {n m : ℕ} (d : AdditiveValuation n m ℝ)
    (A : BundleAllocation n m) : Prop :=
  ∀ i : Fin n, d.bundleVal i (A.bundle i) ≤ d.bundleVal i Finset.univ / (n : ℝ)

/-- Integral Pareto optimality (`PO`) for chores: `A` is complete and no complete integral
allocation makes every agent weakly better off (lower disutility) and at least one strictly
better off. -/
@[expose] def IsChorePO {n m : ℕ} (d : AdditiveValuation n m ℝ)
    (A : BundleAllocation n m) : Prop :=
  A.IsComplete ∧
    ¬ ∃ B : BundleAllocation n m,
      B.IsComplete ∧
      (∀ i : Fin n, d.bundleVal i (B.bundle i) ≤ d.bundleVal i (A.bundle i)) ∧
      ∃ j : Fin n, d.bundleVal j (B.bundle j) < d.bundleVal j (A.bundle j)

/-- Fractional Pareto optimality (`fPO`) for chores: `x` is a fractional allocation and no
fractional allocation `y` makes every agent weakly better off and at least one strictly
better off. -/
@[expose] def IsChoreFPO {n m : ℕ} (d : AdditiveValuation n m ℝ)
    (x : Fin n → Fin m → ℝ) : Prop :=
  IsFractionalAllocation x ∧
    ¬ ∃ y : Fin n → Fin m → ℝ,
      IsFractionalAllocation y ∧
      (∀ i : Fin n, fracDisutility d y i ≤ fracDisutility d x i) ∧
      ∃ j : Fin n, fracDisutility d y j < fracDisutility d x j

/-! ### Surplus allocations -/

/-- An allocation of `m` chores among `n` agents with `surplus` additional copied chores:
the expanded chore set `Fin (m + surplus)` extends the original chores `Fin m` via
`Fin.castAdd surplus`, each extra chore is a copy of an original chore given by `copyOf`,
and `alloc` is a complete integral allocation of `Fin (m + surplus)`. -/
@[ext]
structure SurplusAllocation (n m : ℕ) where
  /-- Number of extra copied chores beyond the `m` original chores. -/
  surplus : ℕ
  /-- Map identifying each chore in the expanded set with an original chore in `Fin m`. -/
  copyOf : Fin (m + surplus) → Fin m
  /-- The first `m` chores represent the `m` original chores identically. -/
  copyOf_orig : ∀ c : Fin m, copyOf (Fin.castAdd surplus c) = c
  /-- Complete integral allocation of the expanded chore set. -/
  alloc : BundleAllocation n (m + surplus)
  /-- Every original chore and every surplus copy is allocated to some agent. -/
  isComplete : alloc.IsComplete

/-- Additive disutility profile pulled back along `copyOf` to the expanded chore set
`Fin (m + S.surplus)`. -/
@[expose] def SurplusAllocation.expandedValuation {n m : ℕ} (d : AdditiveValuation n m ℝ)
    (S : SurplusAllocation n m) : AdditiveValuation n (m + S.surplus) ℝ where
  weight i c := d.weight i (S.copyOf c)
  weight_nonneg i c := d.weight_nonneg i (S.copyOf c)

/-! ### Fisher markets for chores, `(1 - ε)`-CEEI, pEF1, and payment graphs -/

/-- A chore Fisher market instance `F = ⟨N, M, D, L⟩` with `n` agents, `m` chores, nonnegative
additive disutilities `disutility`, and strictly positive agent liabilities `liability`. -/
structure ChoreFisherMarket (n m : ℕ) where
  /-- Additive nonnegative disutility profile of the agents. -/
  disutility : AdditiveValuation n m ℝ
  /-- Initial liability `ℓ_i > 0` specifying how much each agent must earn. -/
  liability : Fin n → ℝ
  /-- All agent liabilities are strictly positive. -/
  liability_pos : ∀ i : Fin n, 0 < liability i

/-- Income `p(x_i) = ∑ c, x i c * p c` earned by agent `i` under outcome `⟨x, p⟩`. -/
@[expose] def income {n m : ℕ} (p : Fin m → ℝ) (x : Fin n → Fin m → ℝ) (i : Fin n) : ℝ :=
  ∑ c : Fin m, x i c * p c

/-- Total payment `p(S) = ∑ c ∈ S, p c` of an integral bundle `S`. -/
@[expose] def bundlePayment {m : ℕ} (p : Fin m → ℝ) (S : Finset (Fin m)) : ℝ :=
  ∑ c ∈ S, p c

/-- Pain-per-buck `d_i(c) / p_c` of agent `i` for chore `c` at payment vector `p`. -/
@[expose] noncomputable def painPerBuck {n m : ℕ} (d : AdditiveValuation n m ℝ)
    (p : Fin m → ℝ) (i : Fin n) (c : Fin m) : ℝ :=
  d.weight i c / p c

/-- Minimum pain-per-buck `MPB_i = min_{c ∈ M} d_i(c) / p_c` of agent `i` at payment vector `p`
when the chore set is nonempty (`hm : 0 < m`). -/
noncomputable def mpb {n m : ℕ} (hm : 0 < m) (d : AdditiveValuation n m ℝ)
    (p : Fin m → ℝ) (i : Fin n) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) (fun c ↦ painPerBuck d p i c)

/-- Definition 1 (`main.tex:224-231`): `⟨x, p⟩` is a Fisher market equilibrium for chore market
`F` (with positive payments `p_c > 0`) if the market clears (`IsFractionalAllocation x`),
every agent earns exactly her liability (`income p x i = F.liability i`), and every agent
receives only minimum pain-per-buck chores. -/
structure IsFisherEquilibrium {n m : ℕ} (hm : 0 < m) (F : ChoreFisherMarket n m)
    (x : Fin n → Fin m → ℝ) (p : Fin m → ℝ) : Prop where
  /-- Chore payments are strictly positive so pain-per-buck is well-defined. -/
  price_pos : ∀ c, 0 < p c
  /-- Market clearing fractional allocation. -/
  isFractional : IsFractionalAllocation x
  /-- Each agent earns exactly her liability. -/
  income_eq : ∀ i, income p x i = F.liability i
  /-- Agents receive positive fractions only of minimum pain-per-buck chores. -/
  mpb_only : ∀ i c, 0 < x i c → painPerBuck F.disutility p i c = mpb hm F.disutility p i

/-- Definition 2 (`main.tex:256-263`): `⟨x, p⟩` is a `(1 - ε)`-CEEI for
`ε ∈ [0, 1]` if payments are positive, the market clears, every agent earns between `1 - ε` and
`1 + ε`, and every agent receives only minimum pain-per-buck chores. -/
structure IsApproxCEEI {n m : ℕ} (hm : 0 < m) (d : AdditiveValuation n m ℝ) (ε : ℝ)
    (x : Fin n → Fin m → ℝ) (p : Fin m → ℝ) : Prop where
  /-- Approximation parameter is nonnegative. -/
  eps_nonneg : 0 ≤ ε
  /-- Approximation parameter is at most `1`. -/
  eps_le_one : ε ≤ 1
  /-- Chore payments are strictly positive. -/
  price_pos : ∀ c, 0 < p c
  /-- Market clearing fractional allocation. -/
  isFractional : IsFractionalAllocation x
  /-- Each agent earns at least `1 - ε`. -/
  income_ge : ∀ i, 1 - ε ≤ income p x i
  /-- Each agent earns at most `1 + ε`. -/
  income_le : ∀ i, income p x i ≤ 1 + ε
  /-- Agents receive positive fractions only of minimum pain-per-buck chores. -/
  mpb_only : ∀ i c, 0 < x i c → painPerBuck d p i c = mpb hm d p i

/-- Payment envy-freeness up to one chore (`pEF1`, `main.tex:265`): for all agents `i, j`, either
`A_i = ∅` or there exists `c ∈ A_i` such that `p(A_i \ {c}) ≤ p(A_j)`. -/
@[expose] def IsPEF1 {n m : ℕ} (p : Fin m → ℝ) (A : BundleAllocation n m) : Prop :=
  ∀ i j : Fin n,
    A.bundle i = ∅ ∨
      ∃ c ∈ A.bundle i, bundlePayment p ((A.bundle i).erase c) ≤ bundlePayment p (A.bundle j)

/-- The bipartite undirected payment graph `G_{⟨x, p⟩}` (`main.tex:251`) on vertex set
`Fin n ⊕ Fin m`: there is an edge between agent `Sum.inl i` and chore `Sum.inr c` iff
`0 < x i c`. -/
def paymentGraph {n m : ℕ} (x : Fin n → Fin m → ℝ) : SimpleGraph (Fin n ⊕ Fin m) where
  Adj u v :=
    match u, v with
    | Sum.inl i, Sum.inr c => 0 < x i c
    | Sum.inr c, Sum.inl i => 0 < x i c
    | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> simp at h⟩

/-! ### Section 4 and Appendix A definitions -/

/-- Definition 3 (`main.tex:456-462`): given a partition `A`, bundle
`A_k` is `tEFX`-feasible to agent `i` iff for all `c ∈ A_k` and all `j`,
`d_i(A_k \ {c}) ≤ d_i(A_j ∪ {c})`. -/
@[expose] def IsTEFXFeasible {n m : ℕ} (d : AdditiveValuation n m ℝ)
    (A : BundleAllocation n m) (i k : Fin n) : Prop :=
  ∀ c ∈ A.bundle k, ∀ j : Fin n,
    d.bundleVal i ((A.bundle k).erase c) ≤ d.bundleVal i (insert c (A.bundle j))

/-- `EFX`-feasibility (`main.tex:467`): given a partition `A`, bundle `A_k` is `EFX`-feasible to
agent `i` iff for all `c ∈ A_k` and all `j`, `d_i(A_k \ {c}) ≤ d_i(A_j)`. -/
@[expose] def IsEFXFeasible {n m : ℕ} (d : AdditiveValuation n m ℝ)
    (A : BundleAllocation n m) (i k : Fin n) : Prop :=
  ∀ c ∈ A.bundle k, ∀ j : Fin n,
    d.bundleVal i ((A.bundle k).erase c) ≤ d.bundleVal i (A.bundle j)

/-- Non-degenerate chore instance (`main.tex:630`): no agent assigns equal disutility to two
distinct subsets of chores. -/
@[expose] def IsNonDegenerate {n m : ℕ} (d : AdditiveValuation n m ℝ) : Prop :=
  ∀ (i : Fin n) (S T : Finset (Fin m)), S ≠ T → d.bundleVal i S ≠ d.bundleVal i T

/-! ### Basic semantic API lemmas -/

/-- `fracDisutility` of an integral allocation equals `bundleVal`. -/
theorem fracDisutility_integralToFractional {n m : ℕ} (d : AdditiveValuation n m ℝ)
    (A : BundleAllocation n m) (i : Fin n) :
    fracDisutility d (integralToFractional A) i = d.bundleVal i (A.bundle i) := by
  simp only [fracDisutility, integralToFractional, AdditiveValuation.bundleVal,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]

/-- `income` of an integral allocation equals `bundlePayment`. -/
theorem income_integralToFractional {n m : ℕ} (p : Fin m → ℝ)
    (A : BundleAllocation n m) (i : Fin n) :
    income p (integralToFractional A) i = bundlePayment p (A.bundle i) := by
  simp only [income, integralToFractional, bundlePayment,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]

/-- A complete integral allocation embeds into a valid fractional allocation. -/
theorem isFractionalAllocation_integralToFractional {n m : ℕ} {A : BundleAllocation n m}
    (hA : A.IsComplete) : IsFractionalAllocation (integralToFractional A) where
  nonneg i c := by
    dsimp only [integralToFractional]
    split_ifs <;> norm_num
  clears c := by
    obtain ⟨i₀, hi₀⟩ := hA c
    dsimp only [integralToFractional]
    rw [Finset.sum_eq_single i₀]
    · simp [hi₀]
    · intro j _ hji
      have hnot : c ∉ A.bundle j := fun hj ↦ hji (A.eq_of_mem_bundle hj hi₀)
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ i₀) h

/-- `integralToFractional A i c` is positive iff `c ∈ A.bundle i`. -/
theorem integralToFractional_pos_iff {n m : ℕ} {A : BundleAllocation n m} {i : Fin n}
    {c : Fin m} : 0 < integralToFractional A i c ↔ c ∈ A.bundle i := by
  dsimp only [integralToFractional]
  split_ifs with h <;> simp [h]

/-- `mpb` is at most every chore's pain-per-buck. -/
theorem mpb_le {n m : ℕ} (hm : 0 < m) (d : AdditiveValuation n m ℝ)
    (p : Fin m → ℝ) (i : Fin n) (c : Fin m) :
    mpb hm d p i ≤ painPerBuck d p i c :=
  Finset.inf'_le _ (Finset.mem_univ c)

/-- If every chore has pain-per-buck at least `r` and some chore attains `r`, then `mpb = r`. -/
theorem mpb_eq_of_le_of_exists {n m : ℕ} (hm : 0 < m) (d : AdditiveValuation n m ℝ)
    (p : Fin m → ℝ) (i : Fin n) {r : ℝ}
    (hle : ∀ c : Fin m, r ≤ painPerBuck d p i c)
    (hex : ∃ c : Fin m, painPerBuck d p i c = r) :
    mpb hm d p i = r := by
  apply le_antisymm
  · obtain ⟨c, hc⟩ := hex
    exact (mpb_le hm d p i c).trans_eq hc
  · rw [mpb, Finset.le_inf'_iff]
    intro c _
    exact hle c

/-- `mpb` is nonnegative when payments are positive. -/
theorem mpb_nonneg {n m : ℕ} (hm : 0 < m) (d : AdditiveValuation n m ℝ)
    {p : Fin m → ℝ} (hp : ∀ c, 0 < p c) (i : Fin n) :
    0 ≤ mpb hm d p i := by
  rw [mpb, Finset.le_inf'_iff]
  intro c _
  exact div_nonneg (d.weight_nonneg i c) (hp c).le

/-- `mpb` is strictly positive when all disutilities and payments are strictly positive. -/
theorem mpb_pos_of_weight_pos {n m : ℕ} (hm : 0 < m) {d : AdditiveValuation n m ℝ}
    {p : Fin m → ℝ} {i : Fin n} (hd : ∀ c, 0 < d.weight i c) (hp : ∀ c, 0 < p c) :
    0 < mpb hm d p i := by
  rw [mpb, Finset.lt_inf'_iff]
  intro c _
  exact div_pos (hd c) (hp c)

/-- `mpb * p_c ≤ d_i(c)` for positive payments. -/
theorem mpb_mul_price_le {n m : ℕ} (hm : 0 < m) (d : AdditiveValuation n m ℝ)
    {p : Fin m → ℝ} (hp : ∀ c, 0 < p c) (i : Fin n) (c : Fin m) :
    mpb hm d p i * p c ≤ d.weight i c :=
  (le_div_iff₀ (hp c)).mp (mpb_le hm d p i c)

/-- Total income across all agents equals total price of all chores for any clearing allocation. -/
theorem sum_income_eq_sum_price {n m : ℕ} {x : Fin n → Fin m → ℝ}
    (hx : IsFractionalAllocation x) (p : Fin m → ℝ) :
    ∑ i : Fin n, income p x i = ∑ c : Fin m, p c := by
  simp only [income]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← Finset.sum_mul, hx.clears c, one_mul]

/-- An `EFX`-feasible bundle is `tEFX`-feasible. -/
theorem IsEFXFeasible.isTEFXFeasible {n m : ℕ} {d : AdditiveValuation n m ℝ}
    {A : BundleAllocation n m} {i k : Fin n} (h : IsEFXFeasible d A i k) :
    IsTEFXFeasible d A i k := by
  intro c hc j
  calc
    d.bundleVal i ((A.bundle k).erase c) ≤ d.bundleVal i (A.bundle j) := h c hc j
    _ ≤ d.bundleVal i (insert c (A.bundle j)) :=
      d.toMonotoneValuation.mono i (Finset.subset_insert c _)

/-- An allocation is `tEFX` iff every agent's own bundle is `tEFX`-feasible to her
(`main.tex:461`). -/
theorem isChoreTEFX_iff_forall_isTEFXFeasible {n m : ℕ} (d : AdditiveValuation n m ℝ)
    (A : BundleAllocation n m) :
    IsChoreTEFX d A ↔ ∀ i : Fin n, IsTEFXFeasible d A i i :=
  ⟨fun h i c hc j ↦ h i j c hc, fun h i j c hc ↦ h i c hc j⟩

/-- A bundle of minimum disutility for agent `i` is `EFX`-feasible (hence `tEFX`-feasible) to
agent `i`. -/
theorem isEFXFeasible_of_favorite {n m : ℕ} {d : AdditiveValuation n m ℝ}
    {A : BundleAllocation n m} {i k : Fin n}
    (hfav : ∀ j : Fin n, d.bundleVal i (A.bundle k) ≤ d.bundleVal i (A.bundle j)) :
    IsEFXFeasible d A i k := by
  intro c _ j
  exact (d.toMonotoneValuation.mono i (Finset.erase_subset c _)).trans (hfav j)

/-- Negation characterization of `IsTEFXFeasible`. -/
theorem not_isTEFXFeasible_iff {n m : ℕ} {d : AdditiveValuation n m ℝ}
    {A : BundleAllocation n m} {i k : Fin n} :
    ¬ IsTEFXFeasible d A i k ↔
      ∃ c ∈ A.bundle k, ∃ j : Fin n,
        d.bundleVal i (insert c (A.bundle j)) < d.bundleVal i ((A.bundle k).erase c) := by
  simp [IsTEFXFeasible]

/-- Weight projection for `SurplusAllocation.expandedValuation`. -/
theorem SurplusAllocation.expandedValuation_weight {n m : ℕ} (S : SurplusAllocation n m)
    (d : AdditiveValuation n m ℝ) (i : Fin n) (c' : Fin (m + S.surplus)) :
    (S.expandedValuation d).weight i c' = d.weight i (S.copyOf c') := rfl

/-- Multiplying pain-per-buck by a nonzero price recovers the chore disutility. -/
theorem painPerBuck_mul_price {n m : ℕ} (d : AdditiveValuation n m ℝ) {p : Fin m → ℝ}
    {i : Fin n} {c : Fin m} (hp : p c ≠ 0) :
    painPerBuck d p i c * p c = d.weight i c :=
  div_mul_cancel₀ _ hp

/-- Characterization of `r ≤ painPerBuck d p i c` for positive prices. -/
theorem le_painPerBuck_iff {n m : ℕ} (d : AdditiveValuation n m ℝ) {p : Fin m → ℝ}
    {i : Fin n} {c : Fin m} {r : ℝ} (hp : 0 < p c) :
    r ≤ painPerBuck d p i c ↔ r * p c ≤ d.weight i c :=
  le_div_iff₀ hp

/-- Characterization of `painPerBuck d p i c = r` for nonzero prices. -/
theorem painPerBuck_eq_iff {n m : ℕ} (d : AdditiveValuation n m ℝ) {p : Fin m → ℝ}
    {i : Fin n} {c : Fin m} {r : ℝ} (hp : p c ≠ 0) :
    painPerBuck d p i c = r ↔ d.weight i c = r * p c :=
  div_eq_iff hp

/-- Pain-per-buck on a surplus-expanded market pulls back along `S.copyOf`. -/
theorem painPerBuck_expandedValuation {n m : ℕ} (S : SurplusAllocation n m)
    (d : AdditiveValuation n m ℝ) (p : Fin m → ℝ) (i : Fin n) (c' : Fin (m + S.surplus)) :
    painPerBuck (S.expandedValuation d) (fun x ↦ p (S.copyOf x)) i c' =
      painPerBuck d p i (S.copyOf c') := rfl

/-- Payment of the empty bundle is `0`. -/
theorem bundlePayment_empty {m : ℕ} (p : Fin m → ℝ) : bundlePayment p ∅ = 0 :=
  Finset.sum_empty

/-- Payment of a singleton bundle `{c}` is `p c`. -/
theorem bundlePayment_singleton {m : ℕ} (p : Fin m → ℝ) (c : Fin m) :
    bundlePayment p {c} = p c :=
  Finset.sum_singleton p c

/-- Payment of a two-chore bundle `{c₁, c₂}` with `c₁ ≠ c₂` is `p c₁ + p c₂`. -/
theorem bundlePayment_pair {m : ℕ} (p : Fin m → ℝ) {c₁ c₂ : Fin m} (h : c₁ ≠ c₂) :
    bundlePayment p {c₁, c₂} = p c₁ + p c₂ :=
  Finset.sum_pair h

/-- Every bundle `S` satisfies `mpb_i * p(S) ≤ d_i(S)` for positive prices. -/
theorem mpb_mul_bundlePayment_le_bundleVal {n m : ℕ} (hm : 0 < m)
    (d : AdditiveValuation n m ℝ) {p : Fin m → ℝ} (hp : ∀ c, 0 < p c)
    (i : Fin n) (S : Finset (Fin m)) :
    mpb hm d p i * bundlePayment p S ≤ d.bundleVal i S := by
  simp only [AdditiveValuation.bundleVal, bundlePayment, Finset.mul_sum]
  exact Finset.sum_le_sum fun c _ ↦ mpb_mul_price_le hm d hp i c

/-- If every chore in `S` achieves `mpb_i`, then `d_i(S) = mpb_i * p(S)`. -/
theorem bundleVal_eq_mpb_mul_bundlePayment {n m : ℕ} (hm : 0 < m)
    (d : AdditiveValuation n m ℝ) {p : Fin m → ℝ} (hp : ∀ c, 0 < p c)
    (i : Fin n) (S : Finset (Fin m))
    (hmpb : ∀ c ∈ S, painPerBuck d p i c = mpb hm d p i) :
    d.bundleVal i S = mpb hm d p i * bundlePayment p S := by
  simp only [AdditiveValuation.bundleVal, bundlePayment, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  rw [← hmpb c hc, painPerBuck_mul_price d (hp c).ne']

/-- In a Fisher equilibrium, agent `i`'s fractional disutility equals `mpb_i * income_i`. -/
theorem fracDisutility_eq_mpb_mul_income {n m : ℕ} (hm : 0 < m)
    {F : ChoreFisherMarket n m} {x : Fin n → Fin m → ℝ} {p : Fin m → ℝ}
    (heq : IsFisherEquilibrium hm F x p) (i : Fin n) :
    fracDisutility F.disutility x i = mpb hm F.disutility p i * income p x i := by
  simp only [fracDisutility, income, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rcases eq_or_lt_of_le (heq.isFractional.nonneg i c) with h0 | hpos
  · simp [← h0]
  · have hd_eq : F.disutility.weight i c = mpb hm F.disutility p i * p c := by
      rw [← heq.mpb_only i c hpos, painPerBuck_mul_price _ (heq.price_pos c).ne']
    rw [hd_eq]
    ring

/-- For any fractional allocation `y` and positive prices `p`, `mpb_i * income p y i ≤ d_i(y_i)`. -/
theorem mpb_mul_income_le_fracDisutility {n m : ℕ} (hm : 0 < m)
    (d : AdditiveValuation n m ℝ) {p : Fin m → ℝ} (hp : ∀ c, 0 < p c)
    {y : Fin n → Fin m → ℝ} (hy : IsFractionalAllocation y) (i : Fin n) :
    mpb hm d p i * income p y i ≤ fracDisutility d y i := by
  simp only [income, fracDisutility, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  calc
    mpb hm d p i * (y i c * p c) = y i c * (mpb hm d p i * p c) := by ring
    _ ≤ y i c * d.weight i c :=
        mul_le_mul_of_nonneg_left (mpb_mul_price_le hm d hp i c) (hy.nonneg i c)

/-- Linearity of `fracDisutility` under linear combinations of fractional allocations. -/
theorem fracDisutility_add_smul {n m : ℕ} (d : AdditiveValuation n m ℝ) (a b : ℝ)
    (x y : Fin n → Fin m → ℝ) (i : Fin n) :
    fracDisutility d (fun j c ↦ a * x j c + b * y j c) i =
      a * fracDisutility d x i + b * fracDisutility d y i := by
  simp only [fracDisutility, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]

/-- Dividing `fracDisutility d x i` by `u` distributes into the chore weights. -/
theorem fracDisutility_div {n m : ℕ} (d : AdditiveValuation n m ℝ)
    (x : Fin n → Fin m → ℝ) (i : Fin n) (u : ℝ) :
    fracDisutility d x i / u = ∑ c : Fin m, x i c * (d.weight i c / u) := by
  simp only [fracDisutility, Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ ↦ by ring

/-- `fracDisutility` of assigning all chores to a single agent `i₀`. -/
theorem fracDisutility_const_agent {n m : ℕ} (d : AdditiveValuation n m ℝ) (i₀ i : Fin n) :
    fracDisutility d (fun j _ ↦ if j = i₀ then 1 else 0) i =
      if i = i₀ then ∑ c : Fin m, d.weight i c else 0 := by
  by_cases hi : i = i₀ <;> simp [fracDisutility, hi]

/-- `fracDisutility` of an assignment function `f : Fin m → Fin n` scaled by `u`. -/
theorem sum_fracDisutility_assign_div {n m : ℕ} (d : AdditiveValuation n m ℝ)
    (f : Fin m → Fin n) (u : Fin n → ℝ) :
    ∑ i : Fin n, fracDisutility d (fun j c ↦ if j = f c then 1 else 0) i / u i =
      ∑ c : Fin m, d.weight (f c) c / u (f c) := by
  simp only [fracDisutility, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.sum_eq_single (f c)]
  · simp
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `fracDisutility` expanded for `m = 2` chores. -/
theorem fracDisutility_fin_two {n : ℕ} (d : AdditiveValuation n 2 ℝ)
    (x : Fin n → Fin 2 → ℝ) (i : Fin n) :
    fracDisutility d x i = x i 0 * d.weight i 0 + x i 1 * d.weight i 1 := by
  simp [fracDisutility, Fin.sum_univ_two]

/-- `income` expanded for `m = 1` chore. -/
theorem income_fin_one {n : ℕ} (p : Fin 1 → ℝ) (x : Fin n → Fin 1 → ℝ) (i : Fin n) :
    income p x i = x i 0 * p 0 := by
  simp [income]

/-- `income` expanded for `m = 2` chores. -/
theorem income_fin_two {n : ℕ} (p : Fin 2 → ℝ) (x : Fin n → Fin 2 → ℝ) (i : Fin n) :
    income p x i = x i 0 * p 0 + x i 1 * p 1 := by
  simp [income, Fin.sum_univ_two]

/-- `income` expanded for `m = 3` chores. -/
theorem income_fin_three {n : ℕ} (p : Fin 3 → ℝ) (x : Fin n → Fin 3 → ℝ) (i : Fin n) :
    income p x i = x i 0 * p 0 + x i 1 * p 1 + x i 2 * p 2 := by
  simp [income, Fin.sum_univ_three]

/-- `income` expanded for `m = 4` chores. -/
theorem income_fin_four {n : ℕ} (p : Fin 4 → ℝ) (x : Fin n → Fin 4 → ℝ) (i : Fin n) :
    income p x i = x i 0 * p 0 + x i 1 * p 1 + x i 2 * p 2 + x i 3 * p 3 := by
  simp [income, Fin.sum_univ_four]

/-- Payment of `S.erase c` plus `p c` equals payment of `S` when `c ∈ S`. -/
theorem bundlePayment_erase_add {m : ℕ} (p : Fin m → ℝ) {S : Finset (Fin m)} {c : Fin m}
    (hc : c ∈ S) :
    bundlePayment p (S.erase c) + p c = bundlePayment p S :=
  Finset.sum_erase_add S p hc

/-- Payment of `insert c S` when `c ∉ S`. -/
theorem bundlePayment_insert_of_notMem {m : ℕ} (p : Fin m → ℝ) {S : Finset (Fin m)} {c : Fin m}
    (hc : c ∉ S) :
    bundlePayment p (insert c S) = bundlePayment p S + p c := by
  simp only [bundlePayment, Finset.sum_insert hc, add_comm]

/-- Payment is monotone for nonnegative prices. -/
@[gcongr]
theorem bundlePayment_mono {m : ℕ} {p : Fin m → ℝ} (hp : ∀ c, 0 ≤ p c)
    {S T : Finset (Fin m)} (hST : S ⊆ T) :
    bundlePayment p S ≤ bundlePayment p T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun c _ _ ↦ hp c

/-- Adjacency characterization of `paymentGraph` between an agent and a chore. -/
theorem paymentGraph_adj_inl_inr {n m : ℕ} (x : Fin n → Fin m → ℝ) (i : Fin n) (c : Fin m) :
    (paymentGraph x).Adj (Sum.inl i) (Sum.inr c) ↔ 0 < x i c :=
  Iff.rfl

/-- Adjacency characterization of `paymentGraph` between a chore and an agent. -/
theorem paymentGraph_adj_inr_inl {n m : ℕ} (x : Fin n → Fin m → ℝ) (c : Fin m) (i : Fin n) :
    (paymentGraph x).Adj (Sum.inr c) (Sum.inl i) ↔ 0 < x i c :=
  Iff.rfl

/-- No two agents are adjacent in `paymentGraph`. -/
theorem not_paymentGraph_adj_inl_inl {n m : ℕ} (x : Fin n → Fin m → ℝ) (i j : Fin n) :
    ¬ (paymentGraph x).Adj (Sum.inl i) (Sum.inl j) :=
  id

/-- No two chores are adjacent in `paymentGraph`. -/
theorem not_paymentGraph_adj_inr_inr {n m : ℕ} (x : Fin n → Fin m → ℝ) (c₁ c₂ : Fin m) :
    ¬ (paymentGraph x).Adj (Sum.inr c₁) (Sum.inr c₂) :=
  id

/-- Every `(1 - ε)`-CEEI with `ε < 1` induces a Fisher market with liabilities `income p x`. -/
def isApproxCEEI_toMarket {n m : ℕ} (hm : 0 < m) {d : AdditiveValuation n m ℝ} {ε : ℝ}
    {x : Fin n → Fin m → ℝ} {p : Fin m → ℝ} (hε : ε < 1)
    (hceei : IsApproxCEEI hm d ε x p) : ChoreFisherMarket n m where
  disutility := d
  liability := income p x
  liability_pos i := lt_of_lt_of_le (sub_pos.mpr hε) (hceei.income_ge i)

/-- A `(1 - ε)`-CEEI with `ε < 1` is a Fisher equilibrium of its induced market. -/
theorem IsApproxCEEI.isFisherEquilibrium {n m : ℕ} (hm : 0 < m)
    {d : AdditiveValuation n m ℝ} {ε : ℝ} {x : Fin n → Fin m → ℝ} {p : Fin m → ℝ}
    (hε : ε < 1) (hceei : IsApproxCEEI hm d ε x p) :
    IsFisherEquilibrium hm (isApproxCEEI_toMarket hm hε hceei) x p where
  price_pos := hceei.price_pos
  isFractional := hceei.isFractional
  income_eq _ := rfl
  mpb_only := hceei.mpb_only

/-- A Fisher equilibrium with unit liabilities (`ℓ_i = 1`) is a `(1 - ε)`-CEEI for every
`ε ∈ [0, 1]`. -/
theorem IsFisherEquilibrium.isApproxCEEI {n m : ℕ} (hm : 0 < m) {F : ChoreFisherMarket n m}
    {x : Fin n → Fin m → ℝ} {p : Fin m → ℝ}
    (heq : IsFisherEquilibrium hm F x p) (hunit : ∀ i, F.liability i = 1)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsApproxCEEI hm F.disutility ε x p where
  eps_nonneg := hε0
  eps_le_one := hε1
  price_pos := heq.price_pos
  isFractional := heq.isFractional
  income_ge i := by rw [heq.income_eq i, hunit i]; linarith
  income_le i := by rw [heq.income_eq i, hunit i]; linarith
  mpb_only := heq.mpb_only

end Papers.arxiv_2305_04788

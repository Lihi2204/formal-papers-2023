module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Se Wook Jang, Byeong Moon Kim, Kwang Hoon
   Kim, "The Euler-Glaisher Theorem over Totally Real Number Fields", arXiv:2311.18515,
   https://arxiv.org/abs/2311.18515v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_18515.FormalQSums
public import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
public import TauCeti.NumberTheory.NumberField.Quadratic.Model

import Mathlib.Data.PNat.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Maximal

/-!
# Chain Partitions and Generating Functions over Totally Real Number Fields

Let $K$ be a totally real number field with ring of integers $\mathcal{O}_K$ and totally positive
cone $\mathcal{O}_K^+$. Write $\alpha \succeq 0$ when $\alpha \in \mathcal{O}_K^+ \cup \{0\}$. A
partition $\lambda = (\lambda_1, \ldots, \lambda_r)$ of $\delta \in \mathcal{O}_K$ into totally
positive algebraic integers is a *chain partition* when $\lambda_{i+1} - \lambda_i \succeq 0$ for
all $1 \le i \le r - 1$. This module formalizes Section 5 of Jang, Kim, and Kim
(`arXiv:2311.18515`) under standard Lean axioms:

1. **Cone order and chain partitions**: `TotallyNonnegInt` ($\alpha \succeq 0$), partial-order laws,
   `IsChainList`, permutation uniqueness (`chainList_eq_of_perm`), and the partition families and
   counts `chainPartitions`, `chainPartitionsLe`, `chainPartitionsEq`, `chainPartCount`,
   `chainPartCountLe`, and `chainPartCountEq`.
2. **Weighted linear equations and $\phi \leftrightarrow \psi$**: finiteness of
   `weightedChainSolutions m δ` and the mutually inverse maps `chainPhiList` ($\phi$) and
   `chainPsiVec` ($\psi$), bundled as `chainPartitionWeightedSolEquiv`.
3. **Generating function identities**: `chainPartCountLe_eq_ncard_weightedChainSolutions`,
   `summable_qPow_nsmul_totallyPosOrZero`, `chainPartGenFunLe_eq_prod`, trace stabilization
   `chainPartCountLe_eq_chainPartCount_of_le`, `tendsto_chainPartCountLe`, and the infinite product
   `tsum_chainPartCount_eq_tprod`.
4. **Benchmarks and prime-ideal arithmetic over $\mathbb{Q}(\sqrt{3})$**: $\mathbb{Z}[\sqrt{3}]$
   coordinates `mkIntSqrt3`, total positivity $0 < a \wedge 3 b^2 < a^2$, uniqueness of the prime
   ideal $(1 + \sqrt{3})$ above $2$, and exact counts at $7 + 2\sqrt{3}$ and $9 + 2\sqrt{3}$.

## Main declarations

- `Papers.arxiv_2311_18515.TotallyNonnegInt`, `Papers.arxiv_2311_18515.IsChainList`,
  `Papers.arxiv_2311_18515.chainList_eq_of_perm`, `Papers.arxiv_2311_18515.chainPartitions`,
  `Papers.arxiv_2311_18515.chainPartitionsLe`, `Papers.arxiv_2311_18515.chainPartCount`,
  `Papers.arxiv_2311_18515.chainPartCountLe`: cone order, chain partitions, and counts.
- `Papers.arxiv_2311_18515.weightedChainSolutions`,
  `Papers.arxiv_2311_18515.finite_weightedChainSolutions`,
  `Papers.arxiv_2311_18515.chainPhiList`, `Papers.arxiv_2311_18515.chainPsiVec`,
  `Papers.arxiv_2311_18515.chainPartitionWeightedSolEquiv`: weighted solutions and $\phi, \psi$.
- `Papers.arxiv_2311_18515.chainPartCountLe_eq_ncard_weightedChainSolutions`,
  `Papers.arxiv_2311_18515.chainPartGenFunLe`, `Papers.arxiv_2311_18515.chainPartGenFun`,
  `Papers.arxiv_2311_18515.chainPartGenFunLe_eq_prod`,
  `Papers.arxiv_2311_18515.chainPartGenFun_eq_tprod`,
  `Papers.arxiv_2311_18515.tsum_chainPartCount_eq_tprod`: count equality and product identities.
- `Papers.arxiv_2311_18515.QSqrt3`, `Papers.arxiv_2311_18515.mkIntSqrt3`,
  `Papers.arxiv_2311_18515.mkIntSqrt3_mem_totallyPosIntegers_iff`,
  `Papers.arxiv_2311_18515.idealOneAddSqrt3`,
  `Papers.arxiv_2311_18515.mkIntSqrt3_notMem_idealOneAddSqrt3_iff`,
  `Papers.arxiv_2311_18515.chainPartCount_delta4`,
  `Papers.arxiv_2311_18515.distinct_ne_avoiding_idealOneAddSqrt3_delta4`,
  `Papers.arxiv_2311_18515.distinct_ne_avoiding_idealOneAddSqrt3_delta5`: $\mathbb{Q}(\sqrt{3})$
  benchmarks and non-validity of Euler's partition identity on chain partitions.

## Source correspondence

- `main.tex` (Section 5, lines 257–326):
  - Cone order and chain partitions (`main.tex`, lines 258–259): `TotallyNonnegInt`,
    `totallyNonnegInt_sub_self`, `totallyNonnegInt_sub_trans`, `eq_of_totallyNonnegInt_sub_of_sub`,
    `IsChainList`, `isChainList_iff_pairwise`, `chainList_eq_of_perm`, `chainPartitions`,
    `chainPartitionsLe`, `existsUnique_chainList_of_mem_chainPartitions`, `chainPartCount`,
    `chainPartCountLe`, `chainPartCountLe_eq_ncard_chainLists`.
  - Theorem 5.1 and $\phi \leftrightarrow \psi$ (`main.tex`, lines 260–309):
    `weightedChainSolutions`, `finite_weightedChainSolutions`, `chainPhiList`, `chainPsiVec`,
    `chainPartitionWeightedSolEquiv`, `chainPartCountLe_eq_ncard_weightedChainSolutions`,
    `summable_qPow_nsmul_totallyPosOrZero`, `chainPartGenFunLe`, `chainPartGenFun`,
    `chainPartGenFunLe_eq_tsum`, `chainPartGenFun_eq_tsum`, `chainPartGenFunLe_eq_prod`,
    `chainPartCountLe_eq_chainPartCount_of_le`, `tendsto_chainPartCountLe`,
    `multipliable_tsum_qPow_succ_nsmul`, `multipliable_tsum_qPow_pnat_nsmul`,
    `chainPartGenFun_eq_tprod`, `chainPartGenFun_eq_tprod_pnat`, `tsum_chainPartCount_eq_tprod`.
  - Example 4 and Remark (`main.tex`, lines 311–325): `QSqrt3`, `mkIntSqrt3`,
    `mkIntSqrt3_mem_totallyPosIntegers_iff`, `delta4_mem_totallyPosIntegers`,
    `chainPartCountLe_delta4_one`, `chainPartCountLe_delta4_two`, `chainPartCountLe_delta4_three`,
    `chainPartCount_delta4`, `chainPartCountEq_delta4_one`, `chainPartCountEq_delta4_two`,
    `chainPartCountEq_delta4_three`, `idealOneAddSqrt3`, `isMaximal_idealOneAddSqrt3`,
    `unique_prime_two_mem_qSqrt3`, `mkIntSqrt3_notMem_idealOneAddSqrt3_iff`,
    `distinctChainPartCount_delta4`, `avoidingIdealChainPartCount_delta4`,
    `distinct_ne_avoiding_idealOneAddSqrt3_delta4`, `distinctChainPartCount_delta5`,
    `avoidingIdealChainPartCount_delta5`, `distinct_ne_avoiding_idealOneAddSqrt3_delta5`.

## Formalization Notes

- Example 4 (`main.tex`, lines 311–321): line 258 defines
  $p(\succeq, m, \delta)$ for *at most* $m$ parts ($1, 4, 6$ at $7 + 2\sqrt{3}$ for $m = 1, 2, 3$),
  while lines 314–319 list *exact* lengths $1, 2, 3$ ($1, 3, 2$). Both counts are proved here.
- Closing Remark (`main.tex`, lines 323–325): besides an omitted
  clause in line 324, the counts of distinct-part versus $(1 + \sqrt{3})$-avoiding chain partitions
  are stated as $(4, 4)$ at $7 + 2\sqrt{3}$ and $(7, 5)$ at $9 + 2\sqrt{3}$, whereas the exact
  values over $\mathbb{Z}[\sqrt{3}]$ are $(4, 2)$ and $(8, 5)$, confirming at both elements that
  Euler's partition identity fails on chain partitions.
-/

@[expose] public section
open scoped NumberField Topology
open Filter
namespace Papers.arxiv_2311_18515

/-! ### 1. Totally Nonnegative Cone Order $\alpha \succeq 0$ and Chain Partitions -/

/-- The totally nonnegative cone predicate $\alpha \succeq 0$ ($\alpha \in \mathcal{O}_K^+ \cup
\{0\}$). -/
def TotallyNonnegInt {K : Type*} [Field K] (α : 𝓞 K) : Prop := α ∈ totallyPosOrZero K
theorem totallyNonnegInt_def {K : Type*} [Field K] (α : 𝓞 K) :
    TotallyNonnegInt α ↔ α ∈ totallyPosOrZero K := Iff.rfl
@[simp, grind =] theorem totallyNonnegInt_iff {K : Type*} [Field K] {α : 𝓞 K} :
    TotallyNonnegInt α ↔ α = 0 ∨ α ∈ totallyPosIntegers K := mem_totallyPosOrZero

section ConeOrder
variable {K : Type*} [Field K]

/-- Reflexivity of the cone order: $a - a \succeq 0$. -/
theorem totallyNonnegInt_sub_self (a : 𝓞 K) : TotallyNonnegInt (a - a) := by
  rw [sub_self, totallyNonnegInt_def]; exact zero_mem_totallyPosOrZero
/-- Transitivity of the cone order: $b - a \succeq 0$ and $c - b \succeq 0$ imply
$c - a \succeq 0$. -/
theorem totallyNonnegInt_sub_trans {a b c : 𝓞 K} (hab : TotallyNonnegInt (b - a))
    (hbc : TotallyNonnegInt (c - b)) : TotallyNonnegInt (c - a) := by
  rw [totallyNonnegInt_def] at hab hbc ⊢
  rw [show c - a = (c - b) + (b - a) by ring]; exact add_mem_totallyPosOrZero hbc hab
/-- Antisymmetry of the cone order over a totally real number field. -/
theorem eq_of_totallyNonnegInt_sub_of_sub [NumberField K] [NumberField.IsTotallyReal K]
    {a b : 𝓞 K} (hab : TotallyNonnegInt (b - a)) (hba : TotallyNonnegInt (a - b)) : a = b :=
  sub_mem_and_sub_mem_totallyPosOrZero_iff.mp
    ⟨(totallyNonnegInt_def _).mp hab, (totallyNonnegInt_def _).mp hba⟩

/-- An ordered list $(\lambda_1, \ldots, \lambda_r)$ in $\mathcal{O}_K$ satisfying
$\lambda_{i+1} - \lambda_i \succeq 0$ for all consecutive entries. -/
def IsChainList (l : List (𝓞 K)) : Prop := List.IsChain (fun a b ↦ TotallyNonnegInt (b - a)) l
theorem isChainList_def (l : List (𝓞 K)) :
    IsChainList l ↔ List.IsChain (fun a b ↦ TotallyNonnegInt (b - a)) l := Iff.rfl
@[simp] theorem isChainList_nil : IsChainList ([] : List (𝓞 K)) := List.isChain_nil
@[simp] theorem isChainList_singleton (a : 𝓞 K) : IsChainList [a] := List.isChain_singleton a
theorem isChainList_cons_cons {a b : 𝓞 K} {l : List (𝓞 K)} :
    IsChainList (a :: b :: l) ↔ TotallyNonnegInt (b - a) ∧ IsChainList (b :: l) :=
  List.isChain_cons_cons

/-- Adjacent comparison `IsChainList l` is equivalent to all-pairs comparison `List.Pairwise`. -/
theorem isChainList_iff_pairwise {l : List (𝓞 K)} :
    IsChainList l ↔ List.Pairwise (fun a b ↦ TotallyNonnegInt (b - a)) l := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b u =>
      rw [isChainList_cons_cons, ih, List.pairwise_cons (a := a)]
      refine ⟨fun ⟨hab, hbu⟩ ↦ ⟨fun x hx ↦ ?_, hbu⟩,
        fun ⟨hax, hbu⟩ ↦ ⟨hax b List.mem_cons_self, hbu⟩⟩
      exact (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hab) fun hxu ↦
        totallyNonnegInt_sub_trans hab ((List.pairwise_cons.mp hbu).1 x hxu)

/-- Permutation-equivalent chain lists over a totally real number field are equal. -/
theorem chainList_eq_of_perm [NumberField K] [NumberField.IsTotallyReal K]
    {l₁ l₂ : List (𝓞 K)} (h₁ : IsChainList l₁) (h₂ : IsChainList l₂) (hp : l₁.Perm l₂) :
    l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact hp.nil_eq
  | cons a t₁ ih =>
    have ha_mem : a ∈ l₂ := hp.subset List.mem_cons_self
    cases l₂ with
    | nil => cases ha_mem
    | cons b t₂ =>
      have hp₁ := List.pairwise_cons.mp (isChainList_iff_pairwise.mp h₁)
      have hp₂ := List.pairwise_cons.mp (isChainList_iff_pairwise.mp h₂)
      have hab := (List.mem_cons.mp ha_mem).elim (fun h ↦ h ▸ totallyNonnegInt_sub_self a) (hp₂.1 a)
      have hba := (List.mem_cons.mp (hp.symm.subset List.mem_cons_self)).elim
        (fun h ↦ h ▸ totallyNonnegInt_sub_self b) (hp₁.1 b)
      obtain rfl : a = b := eq_of_totallyNonnegInt_sub_of_sub hba hab
      exact congrArg (a :: ·)
        (ih (isChainList_iff_pairwise.mpr hp₁.2) (isChainList_iff_pairwise.mpr hp₂.2) hp.cons_inv)
end ConeOrder

/-- Unordered chain partitions over $K$. -/
def chainPartitions (K : Type*) [Field K] : Set (Partition K) :=
  {μ : Partition K | ∃ l : List (𝓞 K), Multiset.ofList l = μ.parts ∧ IsChainList l}
theorem chainPartitions_def (K : Type*) [Field K] :
    chainPartitions K =
      {μ : Partition K | ∃ l : List (𝓞 K), Multiset.ofList l = μ.parts ∧ IsChainList l} := rfl
/-- Chain partitions over $K$ with at most $m$ parts. -/
def chainPartitionsLe (K : Type*) [Field K] (m : ℕ) : Set (Partition K) :=
  {μ : Partition K | μ ∈ chainPartitions K ∧ μ.parts.card ≤ m}
theorem chainPartitionsLe_def (K : Type*) [Field K] (m : ℕ) :
    chainPartitionsLe K m = {μ : Partition K | μ ∈ chainPartitions K ∧ μ.parts.card ≤ m} := rfl
/-- Chain partitions over $K$ with exactly $r$ parts. -/
def chainPartitionsEq (K : Type*) [Field K] (r : ℕ) : Set (Partition K) :=
  {μ : Partition K | μ ∈ chainPartitions K ∧ μ.parts.card = r}
theorem chainPartitionsEq_def (K : Type*) [Field K] (r : ℕ) :
    chainPartitionsEq K r = {μ : Partition K | μ ∈ chainPartitions K ∧ μ.parts.card = r} := rfl

section ChainPartitionBasic
variable {K : Type*} [Field K]
@[simp, grind =] theorem mem_chainPartitions {μ : Partition K} :
    μ ∈ chainPartitions K ↔ ∃ l : List (𝓞 K), Multiset.ofList l = μ.parts ∧ IsChainList l := Iff.rfl
@[simp, grind =] theorem mem_chainPartitionsLe {m : ℕ} {μ : Partition K} :
    μ ∈ chainPartitionsLe K m ↔ μ ∈ chainPartitions K ∧ μ.parts.card ≤ m := Iff.rfl
@[simp, grind =] theorem mem_chainPartitionsEq {r : ℕ} {μ : Partition K} :
    μ ∈ chainPartitionsEq K r ↔ μ ∈ chainPartitions K ∧ μ.parts.card = r := Iff.rfl
/-- The empty partition is a chain partition. -/
theorem emptyPartition_mem_chainPartitions : emptyPartition K ∈ chainPartitions K :=
  ⟨[], by simp [emptyPartition_parts], isChainList_nil⟩
/-- The empty partition is a chain partition with at most $m$ parts. -/
theorem emptyPartition_mem_chainPartitionsLe (m : ℕ) : emptyPartition K ∈ chainPartitionsLe K m :=
  ⟨emptyPartition_mem_chainPartitions, by simp [emptyPartition_parts]⟩
/-- Every chain partition over a totally real number field has a unique chain-ordered part list. -/
theorem existsUnique_chainList_of_mem_chainPartitions [NumberField K] [NumberField.IsTotallyReal K]
    {μ : Partition K} (hμ : μ ∈ chainPartitions K) :
    ∃! l : List (𝓞 K), Multiset.ofList l = μ.parts ∧ IsChainList l := by
  obtain ⟨l, hl_parts, hl_chain⟩ := hμ
  exact ⟨l, ⟨hl_parts, hl_chain⟩, fun l' ⟨hl'_parts, hl'_chain⟩ ↦
    chainList_eq_of_perm hl'_chain hl_chain
      (Multiset.coe_eq_coe.mp (hl'_parts.trans hl_parts.symm))⟩
end ChainPartitionBasic

/-- The number $p(\succeq, \delta)$ of chain partitions of $\delta \in \mathcal{O}_K$. -/
noncomputable def chainPartCount (K : Type*) [Field K] (δ : 𝓞 K) : ℕ :=
  partCountSub (chainPartitions K) δ
theorem chainPartCount_def (K : Type*) [Field K] (δ : 𝓞 K) :
    chainPartCount K δ = partCountSub (chainPartitions K) δ := rfl
/-- The number $p(\succeq, m, \delta)$ of chain partitions of $\delta$ with at most $m$ parts. -/
noncomputable def chainPartCountLe (K : Type*) [Field K] (m : ℕ) (δ : 𝓞 K) : ℕ :=
  partCountSub (chainPartitionsLe K m) δ
theorem chainPartCountLe_def (K : Type*) [Field K] (m : ℕ) (δ : 𝓞 K) :
    chainPartCountLe K m δ = partCountSub (chainPartitionsLe K m) δ := rfl
/-- The number of chain partitions of $\delta \in \mathcal{O}_K$ with exactly $r$ parts. -/
noncomputable def chainPartCountEq (K : Type*) [Field K] (r : ℕ) (δ : 𝓞 K) : ℕ :=
  partCountSub (chainPartitionsEq K r) δ
theorem chainPartCountEq_def (K : Type*) [Field K] (r : ℕ) (δ : 𝓞 K) :
    chainPartCountEq K r δ = partCountSub (chainPartitionsEq K r) δ := rfl

section ChainPartCountLemmas
variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
@[simp] theorem chainPartCount_zero : chainPartCount K 0 = 1 :=
  partCountSub_zero_of_mem emptyPartition_mem_chainPartitions
@[simp] theorem chainPartCountLe_zero (m : ℕ) : chainPartCountLe K m 0 = 1 :=
  partCountSub_zero_of_mem (emptyPartition_mem_chainPartitionsLe m)
theorem chainPartCount_eq_zero_of_notMem {δ : 𝓞 K} (hδ : δ ∉ totallyPosOrZero K) :
    chainPartCount K δ = 0 := partCountSub_eq_zero_of_notMem hδ
theorem chainPartCountLe_eq_zero_of_notMem (m : ℕ) {δ : 𝓞 K} (hδ : δ ∉ totallyPosOrZero K) :
    chainPartCountLe K m δ = 0 := partCountSub_eq_zero_of_notMem hδ

/-- Equivalence between chain partitions of $\delta$ with at most $m$ parts and ordered chain lists
of length at most $m$ summing to $\delta$. -/
noncomputable def chainPartitionLeListEquiv (m : ℕ) (δ : 𝓞 K) :
    {μ : Partition K // μ.parts.sum = δ ∧ μ ∈ chainPartitionsLe K m} ≃
      {l : List (𝓞 K) // (∀ x ∈ l, x ∈ totallyPosIntegers K) ∧
        l.sum = δ ∧ IsChainList l ∧ l.length ≤ m} where
  toFun := fun ⟨μ, hsum, hmem⟩ ↦
    ⟨hmem.1.choose,
      fun x hx ↦ μ.parts_totallyPos x (hmem.1.choose_spec.1 ▸ Multiset.mem_coe.mpr hx),
      by rw [← Multiset.sum_coe, hmem.1.choose_spec.1, hsum], hmem.1.choose_spec.2,
      by have hc := congrArg Multiset.card hmem.1.choose_spec.1; simpa using hc.trans_le hmem.2⟩
  invFun := fun ⟨l, hpos, hsum, hchain, hlen⟩ ↦
    ⟨⟨Multiset.ofList l, fun x hx ↦ hpos x (Multiset.mem_coe.mp hx)⟩,
      by simpa using hsum, ⟨⟨l, rfl, hchain⟩, by simpa using hlen⟩⟩
  left_inv := fun ⟨μ, _, hmem⟩ ↦ Subtype.ext (Partition.ext hmem.1.choose_spec.1)
  right_inv := fun ⟨l, hpos, _, hchain, _⟩ ↦ by
    dsimp only
    let hmem : (⟨Multiset.ofList l, fun x hx ↦ hpos x (Multiset.mem_coe.mp hx)⟩ : Partition K) ∈
      chainPartitions K := ⟨l, rfl, hchain⟩
    exact Subtype.ext (chainList_eq_of_perm hmem.choose_spec.2 hchain
      (Multiset.coe_eq_coe.mp hmem.choose_spec.1))

/-- $p(\succeq, m, \delta)$ equals the count of ordered chain lists of length $\le m$ summing to
$\delta$. -/
theorem chainPartCountLe_eq_ncard_chainLists (m : ℕ) (δ : 𝓞 K) :
    chainPartCountLe K m δ =
      {l : List (𝓞 K) | (∀ x ∈ l, x ∈ totallyPosIntegers K) ∧
        l.sum = δ ∧ IsChainList l ∧ l.length ≤ m}.ncard := by
  rw [chainPartCountLe_def, partCountSub_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (chainPartitionLeListEquiv m δ)
end ChainPartCountLemmas

/-! ### 2. Weighted Linear Equation Solutions and the $\phi \leftrightarrow \psi$ Bijection -/

/-- The solution set to $\delta = x_1 + 2 x_2 + \cdots + m x_m$ with $x_i \succeq 0$. -/
def weightedChainSolutions {K : Type*} [Field K] (m : ℕ) (δ : 𝓞 K) : Set (Fin m → 𝓞 K) :=
  {x : Fin m → 𝓞 K | (∀ i : Fin m, TotallyNonnegInt (x i)) ∧
    ∑ i : Fin m, ((i : ℕ) + 1) • x i = δ}
theorem weightedChainSolutions_def {K : Type*} [Field K] (m : ℕ) (δ : 𝓞 K) :
    weightedChainSolutions m δ =
      {x : Fin m → 𝓞 K | (∀ i : Fin m, TotallyNonnegInt (x i)) ∧
        ∑ i : Fin m, ((i : ℕ) + 1) • x i = δ} := rfl
@[simp, grind =]
theorem mem_weightedChainSolutions {K : Type*} [Field K] {m : ℕ} {δ : 𝓞 K} {x : Fin m → 𝓞 K} :
    x ∈ weightedChainSolutions m δ ↔
      (∀ i : Fin m, TotallyNonnegInt (x i)) ∧ ∑ i : Fin m, ((i : ℕ) + 1) • x i = δ := Iff.rfl

/-- Over a totally real number field, `weightedChainSolutions m δ` is finite. -/
theorem finite_weightedChainSolutions {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (m : ℕ) (δ : 𝓞 K) :
    (weightedChainSolutions m δ).Finite := by
  refine (Set.Finite.pi fun _ : Fin m ↦
    finite_totallyPosOrZero_trace_le (Algebra.trace ℤ (𝓞 K) δ : ℝ)).subset fun x hx i _ ↦ ?_
  have hxi : x i ∈ totallyPosOrZero K := (totallyNonnegInt_def (x i)).mp (hx.1 i)
  refine ⟨hxi, ?_⟩; rw [trace_rat_eq_trace_int_real]; apply Int.cast_le.mpr
  have htr_le : Algebra.trace ℤ (𝓞 K) (x i) ≤ Algebra.trace ℤ (𝓞 K) (((i : ℕ) + 1) • x i) := by
    rw [← natCast_zsmul, map_zsmul, smul_eq_mul]
    exact le_mul_of_one_le_left (trace_int_nonneg_of_mem_totallyPosOrZero hxi) (by omega)
  have hsum_le : Algebra.trace ℤ (𝓞 K) (((i : ℕ) + 1) • x i) ≤
      ∑ j : Fin m, Algebra.trace ℤ (𝓞 K) (((j : ℕ) + 1) • x j) :=
    Finset.single_le_sum (fun (j : Fin m) _ ↦ trace_int_nonneg_of_mem_totallyPosOrZero
      (nsmul_mem_totallyPosOrZero ((j : ℕ) + 1) ((totallyNonnegInt_def (x j)).mp (hx.1 j))))
      (Finset.mem_univ i)
  rw [← map_sum, hx.2] at hsum_le; exact htr_le.trans hsum_le

/-- The difference map $\phi(\lambda_1, \ldots, \lambda_r) =
(\lambda_r - \lambda_{r-1}, \ldots, \lambda_2 - \lambda_1, \lambda_1, 0, \ldots, 0)$. -/
def chainPhiList {K : Type*} [Field K] (m : ℕ) (l : List (𝓞 K)) (i : Fin m) : 𝓞 K :=
  if h₁ : (i : ℕ) + 1 < l.length then l[l.length - 1 - (i : ℕ)] - l[l.length - 2 - (i : ℕ)]
  else if h₂ : (i : ℕ) + 1 = l.length then l[0] else 0
theorem chainPhiList_of_lt {K : Type*} [Field K] {m : ℕ} (l : List (𝓞 K)) {i : Fin m}
    (hi : (i : ℕ) + 1 < l.length) :
    chainPhiList m l i = l[l.length - 1 - (i : ℕ)] - l[l.length - 2 - (i : ℕ)] := by
  simp [chainPhiList, hi]
theorem chainPhiList_of_eq {K : Type*} [Field K] {m : ℕ} (l : List (𝓞 K)) {i : Fin m}
    (hi : (i : ℕ) + 1 = l.length) : chainPhiList m l i = l[0] := by simp [chainPhiList, hi]
theorem chainPhiList_of_le {K : Type*} [Field K] {m : ℕ} (l : List (𝓞 K)) {i : Fin m}
    (hi : l.length ≤ (i : ℕ)) : chainPhiList m l i = 0 := by
  have h₁ : ¬ (i : ℕ) + 1 < l.length := by omega
  have h₂ : ¬ (i : ℕ) + 1 = l.length := by omega
  simp [chainPhiList, h₁, h₂]

/-- Largest $1$-based index $r \le m$ with $\mu_r \ne 0$ (and $0$ when $\mu = 0$). -/
noncomputable def chainSupportLen {K : Type*} [Field K] {m : ℕ} (μ : Fin m → 𝓞 K) : ℕ := by
  classical exact Finset.univ.sup fun i : Fin m ↦ if μ i = 0 then 0 else (i : ℕ) + 1
/-- The suffix-sum map $\psi(\mu_1, \ldots, \mu_m) =
(\mu_r, \sum_{k=r-1}^r \mu_k, \ldots, \sum_{k=1}^r \mu_k)$, where $r$ is `chainSupportLen μ`. -/
noncomputable def chainPsiVec {K : Type*} [Field K] {m : ℕ} (μ : Fin m → 𝓞 K) : List (𝓞 K) :=
  let r := chainSupportLen μ
  List.ofFn fun j : Fin r ↦
    ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ r - 1 - (j : ℕ) ≤ (k : ℕ) ∧ (k : ℕ) < r), μ k

section BijectionLemmas
variable {K : Type*} [Field K]
private lemma list_getElem_eq {α : Type*} (l : List α) {i j : ℕ} {hi : i < l.length}
    {hj : j < l.length} (h : i = j) : l[i]'hi = l[j]'hj := by subst h; rfl
private lemma chainSupportLen_le {m : ℕ} (μ : Fin m → 𝓞 K) : chainSupportLen μ ≤ m := by
  classical rw [chainSupportLen]; refine Finset.sup_le fun i _ ↦ ?_; split_ifs <;> omega

private lemma eq_zero_of_chainSupportLen_le {m : ℕ} (μ : Fin m → 𝓞 K) {i : Fin m}
    (hi : chainSupportLen μ ≤ (i : ℕ)) : μ i = 0 := by
  classical
  by_contra hne
  have hle := Finset.le_sup (f := fun j : Fin m ↦ if μ j = 0 then 0 else (j : ℕ) + 1)
    (Finset.mem_univ i)
  rw [ite_eq_right hne] at hle; change (i : ℕ) + 1 ≤ chainSupportLen μ at hle; omega

private lemma ne_zero_at_pred_chainSupportLen {m : ℕ} (μ : Fin m → 𝓞 K)
    (hr : 0 < chainSupportLen μ) :
    μ ⟨chainSupportLen μ - 1, lt_of_lt_of_le (Nat.sub_lt hr Nat.one_pos) (chainSupportLen_le μ)⟩ ≠
      0 := by
  classical
  let f : Fin m → ℕ := fun i ↦ if μ i = 0 then 0 else (i : ℕ) + 1
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : chainSupportLen μ = 0 := by simp [chainSupportLen, hemp]
    omega
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne f
  have hfi : f i = chainSupportLen μ := hi.symm
  have hμi : μ i ≠ 0 := fun h0 ↦ by simp [f, h0] at hfi; omega
  simp only [f, ite_eq_right hμi] at hfi
  have hieq : i = ⟨chainSupportLen μ - 1,
      lt_of_lt_of_le (Nat.sub_lt hr Nat.one_pos) (chainSupportLen_le μ)⟩ :=
    Fin.ext (by dsimp only; omega)
  rwa [← hieq]

private lemma chainSupportLen_eq_iff {m k : ℕ} (hk : k ≤ m) (μ : Fin m → 𝓞 K) :
    chainSupportLen μ = k ↔ (∀ i : Fin m, k ≤ (i : ℕ) → μ i = 0) ∧
      (∀ h : 0 < k, μ ⟨k - 1, lt_of_lt_of_le (Nat.sub_lt h Nat.one_pos) hk⟩ ≠ 0) := by
  refine ⟨fun heq ↦ ?_, fun ⟨hzero, hlast⟩ ↦ le_antisymm ?_ ?_⟩
  · subst heq
    exact ⟨fun _ hi ↦ eq_zero_of_chainSupportLen_le μ hi, ne_zero_at_pred_chainSupportLen μ⟩
  · classical rw [chainSupportLen]; refine Finset.sup_le fun i _ ↦ ?_
    split_ifs with h0
    · exact Nat.zero_le k
    · by_contra hnot; exact h0 (hzero i (by omega))
  · rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact Nat.zero_le _
    · classical
      have hle := Finset.le_sup (f := fun i : Fin m ↦ if μ i = 0 then 0 else (i : ℕ) + 1)
        (Finset.mem_univ ⟨k - 1, lt_of_lt_of_le (Nat.sub_lt hkpos Nat.one_pos) hk⟩)
      rw [ite_eq_right (hlast hkpos)] at hle; change k - 1 + 1 ≤ chainSupportLen μ at hle; omega

@[simp] theorem length_chainPsiVec {m : ℕ} (μ : Fin m → 𝓞 K) :
    (chainPsiVec μ).length = chainSupportLen μ := by simp [chainPsiVec]
theorem length_chainPsiVec_le {m : ℕ} (μ : Fin m → 𝓞 K) :
    (chainPsiVec μ).length ≤ m := (length_chainPsiVec μ).trans_le (chainSupportLen_le μ)
private lemma getElem_chainPsiVec {m : ℕ} (μ : Fin m → 𝓞 K) {j : ℕ} (hj : j < chainSupportLen μ) :
    (chainPsiVec μ)[j]'(by simpa using hj) = ∑ k ∈ Finset.univ.filter
      (fun k : Fin m ↦ chainSupportLen μ - 1 - j ≤ (k : ℕ) ∧ (k : ℕ) < chainSupportLen μ), μ k := by
  simp [chainPsiVec]

private lemma getElem_chainPsiVec_zero {m : ℕ} (μ : Fin m → 𝓞 K) (hr : 0 < chainSupportLen μ) :
    (chainPsiVec μ)[0]'(by simpa using hr) =
      μ ⟨chainSupportLen μ - 1,
        lt_of_lt_of_le (Nat.sub_lt hr Nat.one_pos) (chainSupportLen_le μ)⟩ := by
  rw [getElem_chainPsiVec μ hr]
  let i₀ : Fin m :=
    ⟨chainSupportLen μ - 1, lt_of_lt_of_le (Nat.sub_lt hr Nat.one_pos) (chainSupportLen_le μ)⟩
  rw [show (Finset.univ.filter fun k : Fin m ↦
      chainSupportLen μ - 1 - 0 ≤ (k : ℕ) ∧ (k : ℕ) < chainSupportLen μ) = {i₀} by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, i₀]
    omega, Finset.sum_singleton]

private lemma getElem_chainPsiVec_succ_sub {m : ℕ} (μ : Fin m → 𝓞 K) {j : ℕ}
    (hj : j + 1 < chainSupportLen μ) :
    (chainPsiVec μ)[j + 1]'(by simpa using hj) -
      (chainPsiVec μ)[j]'(by simpa using Nat.lt_of_succ_lt hj) =
        μ ⟨chainSupportLen μ - 2 - j, lt_of_lt_of_le (by omega) (chainSupportLen_le μ)⟩ := by
  rw [getElem_chainPsiVec μ hj, getElem_chainPsiVec μ (Nat.lt_of_succ_lt hj)]
  let r := chainSupportLen μ
  let k₀ : Fin m := ⟨r - 2 - j, lt_of_lt_of_le (by omega) (chainSupportLen_le μ)⟩
  let S : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ r - 1 - j ≤ (k : ℕ) ∧ (k : ℕ) < r
  have hk₀S : k₀ ∉ S := by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, k₀]; omega
  have hins : (Finset.univ.filter fun k : Fin m ↦ r - 1 - (j + 1) ≤ (k : ℕ) ∧ (k : ℕ) < r) =
      insert k₀ S := by
    ext k
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, k₀]
    omega
  change (∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ r - 1 - (j + 1) ≤ (k : ℕ) ∧ (k : ℕ) < r),
    μ k) - (∑ k ∈ S, μ k) = μ k₀
  rw [hins, Finset.sum_insert hk₀S, add_sub_cancel_right]

/-- Applying $\phi$ after $\psi$ recovers any tuple $\mu \in (\mathcal{O}_K)^m$. -/
theorem chainPhiList_chainPsiVec {m : ℕ} (μ : Fin m → 𝓞 K) :
    chainPhiList m (chainPsiVec μ) = μ := by
  ext i; let r := chainSupportLen μ
  by_cases h₁ : (i : ℕ) + 1 < r
  · rw [chainPhiList_of_lt _ (by simpa [r] using h₁)]
    have hj : r - 2 - (i : ℕ) + 1 < r := by omega
    have hidx1 : (chainPsiVec μ).length - 1 - (i : ℕ) = r - 2 - (i : ℕ) + 1 := by
      rw [length_chainPsiVec]; omega
    have hidx2 : (chainPsiVec μ).length - 2 - (i : ℕ) = r - 2 - (i : ℕ) := by
      rw [length_chainPsiVec]
    rw [list_getElem_eq _ (hj := by simpa [r] using hj) hidx1,
      list_getElem_eq _ (hj := by simpa [r] using Nat.lt_of_succ_lt hj) hidx2,
      getElem_chainPsiVec_succ_sub μ hj]
    exact congrArg Subtype.val (congrArg μ (Fin.ext
      (by change r - 2 - (r - 2 - (i : ℕ)) = _; omega)))
  · by_cases h₂ : (i : ℕ) + 1 = r
    · rw [chainPhiList_of_eq _ (by simpa [r] using h₂), getElem_chainPsiVec_zero μ (by omega)]
      exact congrArg Subtype.val (congrArg μ (Fin.ext (by change r - 1 = (i : ℕ); omega)))
    · rw [chainPhiList_of_le _ (by rw [length_chainPsiVec]; omega),
        eq_zero_of_chainSupportLen_le μ (by omega)]

private lemma eq_of_length_eq_of_chainPhiList_eq {m : ℕ} {l₁ l₂ : List (𝓞 K)}
    (hlen : l₁.length = l₂.length) (hle : l₁.length ≤ m)
    (hphi : chainPhiList m l₁ = chainPhiList m l₂) : l₁ = l₂ := by
  refine List.ext_getElem hlen fun j hj₁ hj₂ ↦ ?_
  induction j with
  | zero =>
    let idx : Fin m := ⟨l₁.length - 1, by omega⟩
    have h₁ : (idx : ℕ) + 1 = l₁.length := by change l₁.length - 1 + 1 = l₁.length; omega
    have heval := congrFun hphi idx
    rwa [chainPhiList_of_eq l₁ h₁, chainPhiList_of_eq l₂ (h₁.trans hlen)] at heval
  | succ j ih =>
    have heq_prev : l₁[j] = l₂[j] := ih (Nat.lt_of_succ_lt hj₁) (Nat.lt_of_succ_lt hj₂)
    let idx : Fin m := ⟨l₁.length - 2 - j, by omega⟩
    have hlt₁ : (idx : ℕ) + 1 < l₁.length := by change l₁.length - 2 - j + 1 < l₁.length; omega
    have heval := congrFun hphi idx
    rw [chainPhiList_of_lt l₁ hlt₁, chainPhiList_of_lt l₂ (hlen ▸ hlt₁)] at heval
    have ha₁ : l₁.length - 1 - (idx : ℕ) = j + 1 := by
      change l₁.length - 1 - (l₁.length - 2 - j) = j + 1; omega
    have hb₁ : l₁.length - 2 - (idx : ℕ) = j := by
      change l₁.length - 2 - (l₁.length - 2 - j) = j; omega
    have ha₂ : l₂.length - 1 - (idx : ℕ) = j + 1 := by rw [← hlen]; exact ha₁
    have hb₂ : l₂.length - 2 - (idx : ℕ) = j := by rw [← hlen]; exact hb₁
    rw [list_getElem_eq l₁ (hj := hj₁) ha₁, list_getElem_eq l₁ (hj := Nat.lt_of_succ_lt hj₁) hb₁,
      list_getElem_eq l₂ (hj := hj₂) ha₂, list_getElem_eq l₂ (hj := Nat.lt_of_succ_lt hj₂) hb₂,
      heq_prev, sub_left_inj] at heval
    exact heval

private lemma sum_nsmul_chainPhiList {m : ℕ} (l : List (𝓞 K)) (hle : l.length ≤ m) :
    (∑ i : Fin m, ((i : ℕ) + 1) • chainPhiList m l i) = l.sum := by
  induction l with
  | nil =>
    exact Finset.sum_eq_zero fun i _ ↦ by rw [chainPhiList_of_le [] (Nat.zero_le _), smul_zero]
  | cons a t ih =>
    rw [List.sum_cons]
    cases t with
    | nil =>
      simp only [List.sum_nil, add_zero]
      let i₀ : Fin m := ⟨0, by simp only [List.length_singleton] at hle; omega⟩
      rw [Finset.sum_eq_single i₀]
      · rw [chainPhiList_of_eq [a] (show (i₀ : ℕ) + 1 = [a].length from rfl)]; simp [i₀]
      · intro i _ hi
        have hne : (i : ℕ) ≠ 0 := fun h0 ↦ hi (Fin.ext h0)
        rw [chainPhiList_of_le [a] (by change 1 ≤ (i : ℕ); omega), smul_zero]
      · exact fun h ↦ (h (Finset.mem_univ i₀)).elim
    | cons b u =>
      let k := (b :: u).length
      have hk_pos : 0 < k := by simp [k]
      have hk_lt : k < m := by simp only [List.length_cons] at hle; change k + 1 ≤ m at hle; omega
      let i₁ : Fin m := ⟨k - 1, by omega⟩
      let i₂ : Fin m := ⟨k, hk_lt⟩
      have hi₁₂ : i₁ ≠ i₂ := fun h ↦ by
        have hv := congrArg Fin.val h; dsimp only [i₁, i₂] at hv; omega
      have hagree : ∀ i : Fin m, i ≠ i₁ → i ≠ i₂ →
          chainPhiList m (a :: b :: u) i = chainPhiList m (b :: u) i := by
        intro i hne₁ hne₂
        have hv₁ : (i : ℕ) ≠ k - 1 := fun h ↦ hne₁ (Fin.ext h)
        have hv₂ : (i : ℕ) ≠ k := fun h ↦ hne₂ (Fin.ext h)
        by_cases hlt : (i : ℕ) + 1 < k
        · rw [chainPhiList_of_lt (a :: b :: u) (by change _ < k + 1; omega),
            chainPhiList_of_lt (b :: u) hlt,
            list_getElem_eq (a :: b :: u) (hj := by change _ < k + 1; omega)
              (show (a :: b :: u).length - 1 - (i : ℕ) = (k - 1 - (i : ℕ)) + 1 by
                change k + 1 - 1 - _ = _; omega),
            list_getElem_eq (a :: b :: u) (hj := by change _ < k + 1; omega)
              (show (a :: b :: u).length - 2 - (i : ℕ) = (k - 2 - (i : ℕ)) + 1 by
                change k + 1 - 2 - _ = _; omega)]
          rfl
        · rw [chainPhiList_of_le (a :: b :: u) (by change k + 1 ≤ _; omega),
            chainPhiList_of_le (b :: u) (by omega)]
      have hsplit : ∀ f : Fin m → 𝓞 K,
          (∑ i : Fin m, f i) = f i₁ + f i₂ + ∑ i ∈ (Finset.univ.erase i₂).erase i₁, f i :=
        fun f ↦ by
          rw [← Finset.add_sum_erase _ f (Finset.mem_univ i₂),
            ← Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨hi₁₂, Finset.mem_univ i₁⟩)]; abel
      rw [hsplit (fun i ↦ ((i : ℕ) + 1) • chainPhiList m (a :: b :: u) i),
        ← ih (Nat.le_of_lt hk_lt), hsplit (fun i ↦ ((i : ℕ) + 1) • chainPhiList m (b :: u) i),
        show (∑ i ∈ (Finset.univ.erase i₂).erase i₁,
            ((i : ℕ) + 1) • chainPhiList m (a :: b :: u) i) =
          ∑ i ∈ (Finset.univ.erase i₂).erase i₁, ((i : ℕ) + 1) • chainPhiList m (b :: u) i from
          Finset.sum_congr rfl fun i hi ↦ by
            obtain ⟨hne₁, hi'⟩ := Finset.mem_erase.mp hi
            rw [hagree i hne₁ (Finset.mem_erase.mp hi').1], ← add_assoc]
      congr 1
      rw [chainPhiList_of_lt (a :: b :: u) (by change k - 1 + 1 < k + 1; omega),
        chainPhiList_of_eq (a :: b :: u) (show (i₂ : ℕ) + 1 = (a :: b :: u).length from rfl),
        chainPhiList_of_eq (b :: u) (by change k - 1 + 1 = k; omega),
        chainPhiList_of_le (b :: u) (show (b :: u).length ≤ (i₂ : ℕ) from le_rfl),
        smul_zero, add_zero,
        list_getElem_eq (a :: b :: u) (hj := by simp)
          (show (a :: b :: u).length - 1 - (i₁ : ℕ) = 1 by change k + 1 - 1 - (k - 1) = 1; omega),
        list_getElem_eq (a :: b :: u) (hj := by simp)
          (show (a :: b :: u).length - 2 - (i₁ : ℕ) = 0 by change k + 1 - 2 - (k - 1) = 0; omega)]
      change ((k - 1) + 1) • (b - a) + (k + 1) • a = a + ((k - 1) + 1) • b
      rw [show k - 1 + 1 = k by omega]
      simp only [← natCast_zsmul, Nat.cast_add, Nat.cast_one, zsmul_sub, add_zsmul, one_zsmul]; abel

private lemma isChainList_iff_getElem {l : List (𝓞 K)} :
    IsChainList l ↔ ∀ (j : ℕ) (hj : j + 1 < l.length),
      TotallyNonnegInt (l[j + 1] - l[j]'(Nat.lt_of_succ_lt hj)) := by
  rw [isChainList_def, List.isChain_iff_getElem]

private lemma totallyNonnegInt_chainPhiList {m : ℕ} {l : List (𝓞 K)}
    (hpos : ∀ x ∈ l, x ∈ totallyPosIntegers K) (hchain : IsChainList l) (i : Fin m) :
    TotallyNonnegInt (chainPhiList m l i) := by
  by_cases h₁ : (i : ℕ) + 1 < l.length
  · rw [chainPhiList_of_lt l h₁]
    have hj : l.length - 2 - (i : ℕ) + 1 < l.length := by omega
    rw [list_getElem_eq l (hj := hj) (by omega)]
    exact (isChainList_iff_getElem.mp hchain) (l.length - 2 - (i : ℕ)) hj
  · by_cases h₂ : (i : ℕ) + 1 = l.length
    · rw [chainPhiList_of_eq l h₂, totallyNonnegInt_def]
      exact subset_totallyPosOrZero (hpos l[0] (List.getElem_mem (by omega)))
    · rw [chainPhiList_of_le l (by omega), totallyNonnegInt_def]; exact zero_mem_totallyPosOrZero

/-- Applying $\psi$ after $\phi$ recovers any chain list $l$ of totally positive integers of length
at most $m$. -/
theorem chainPsiVec_chainPhiList [NumberField K] [NumberField.IsTotallyReal K] {m : ℕ}
    {l : List (𝓞 K)} (hpos : ∀ x ∈ l, x ∈ totallyPosIntegers K) (hle : l.length ≤ m) :
    chainPsiVec (chainPhiList m l) = l := by
  have hr : chainSupportLen (chainPhiList m l) = l.length := by
    rw [chainSupportLen_eq_iff hle]; refine ⟨fun i hi ↦ chainPhiList_of_le l hi, fun hlen ↦ ?_⟩
    rw [chainPhiList_of_eq l (by change l.length - 1 + 1 = l.length; omega)]
    exact ne_zero_of_mem_totallyPosIntegers (hpos l[0] (List.getElem_mem hlen))
  have hlen_eq : (chainPsiVec (chainPhiList m l)).length = l.length :=
    (length_chainPsiVec _).trans hr
  exact eq_of_length_eq_of_chainPhiList_eq hlen_eq (hlen_eq.trans_le hle)
    (chainPhiList_chainPsiVec (chainPhiList m l))

private lemma chainPsiVec_mem_chainLists [NumberField K] [NumberField.IsTotallyReal K]
    {m : ℕ} {δ : 𝓞 K} {μ : Fin m → 𝓞 K} (hμ : μ ∈ weightedChainSolutions m δ) :
    (∀ x ∈ chainPsiVec μ, x ∈ totallyPosIntegers K) ∧
      (chainPsiVec μ).sum = δ ∧ IsChainList (chainPsiVec μ) ∧ (chainPsiVec μ).length ≤ m := by
  have hchain : IsChainList (chainPsiVec μ) := by
    rw [isChainList_iff_getElem]; intro j hj
    rw [length_chainPsiVec] at hj; rw [getElem_chainPsiVec_succ_sub μ hj]; exact hμ.1 _
  have hpos_idx : ∀ (j : ℕ) (hj : j < chainSupportLen μ),
      (chainPsiVec μ)[j]'(by simpa using hj) ∈ totallyPosIntegers K := by
    intro j; induction j with
    | zero =>
      intro hj; rw [getElem_chainPsiVec_zero μ hj,
        mem_totallyPosIntegers_iff_mem_totallyPosOrZero_and_ne_zero]
      exact ⟨(totallyNonnegInt_def _).mp (hμ.1 _), ne_zero_at_pred_chainSupportLen μ hj⟩
    | succ j ih =>
      intro hj; have hprev := ih (Nat.lt_of_succ_lt hj)
      have hdiff := getElem_chainPsiVec_succ_sub μ hj
      rw [show (chainPsiVec μ)[j + 1]'(by simpa using hj) =
        (chainPsiVec μ)[j]'(by simpa using Nat.lt_of_succ_lt hj) +
          μ ⟨chainSupportLen μ - 2 - j, lt_of_lt_of_le (by omega) (chainSupportLen_le μ)⟩ by
        rw [← hdiff]; ring]
      rcases totallyNonnegInt_iff.mp (hμ.1 _) with h0 | hpos'
      · rw [h0, add_zero]; exact hprev
      · exact add_mem_totallyPosIntegers hprev hpos'
  refine ⟨fun x hx ↦ ?_, ?_, hchain, length_chainPsiVec_le μ⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx; exact hpos_idx j ((length_chainPsiVec μ) ▸ hj)
  · rw [← sum_nsmul_chainPhiList (chainPsiVec μ) (length_chainPsiVec_le μ),
      chainPhiList_chainPsiVec, hμ.2]

end BijectionLemmas

/-- Explicit equivalence between chain partitions of $\delta$ with at most $m$ parts and solutions
to $\delta = x_1 + 2 x_2 + \cdots + m x_m$ with $x_i \succeq 0$. -/
noncomputable def chainPartitionWeightedSolEquiv {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (m : ℕ) (δ : 𝓞 K) :
    {μ : Partition K // μ.parts.sum = δ ∧ μ ∈ chainPartitionsLe K m} ≃
      weightedChainSolutions m δ :=
  (chainPartitionLeListEquiv m δ).trans
    { toFun := fun ⟨l, hpos, hsum, hchain, hlen⟩ ↦
        ⟨chainPhiList m l, by exact totallyNonnegInt_chainPhiList hpos hchain,
          by exact (sum_nsmul_chainPhiList l hlen).trans hsum⟩
      invFun := fun ⟨μ, hμ⟩ ↦ ⟨chainPsiVec μ, by exact chainPsiVec_mem_chainLists hμ⟩
      left_inv := fun ⟨_, hpos, _, _, hlen⟩ ↦ Subtype.ext (chainPsiVec_chainPhiList hpos hlen)
      right_inv := fun ⟨μ, _⟩ ↦ Subtype.ext (chainPhiList_chainPsiVec μ) }

/-! ### 3. Generating Functions and Product Identity for Chain Partitions -/

/-- The formal generating function $\sum_{\delta \succeq 0} p(\succeq, m, \delta) q^\delta$. -/
noncomputable def chainPartGenFunLe (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (m : ℕ) : FormalQSum K where
  coeff δ := (chainPartCountLe K m δ : ℝ)
  support_subset _ hδ := by
    by_contra hnot
    exact (Function.mem_support.mp hδ) (by simp [chainPartCountLe_eq_zero_of_notMem m hnot])

/-- The formal generating function $\sum_{\delta \succeq 0} p(\succeq, \delta) q^\delta$. -/
noncomputable def chainPartGenFun (K : Type*) [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] : FormalQSum K where
  coeff δ := (chainPartCount K δ : ℝ)
  support_subset _ hδ := by
    by_contra hnot
    exact (Function.mem_support.mp hδ) (by simp [chainPartCount_eq_zero_of_notMem hnot])

section GeneratingFunctions
variable {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]

/-- $p(\succeq, m, \delta)$ equals the number of solutions to
$\delta = x_1 + 2 x_2 + \cdots + m x_m$ with $x_i \succeq 0$. -/
theorem chainPartCountLe_eq_ncard_weightedChainSolutions (m : ℕ) (δ : 𝓞 K) :
    chainPartCountLe K m δ = (weightedChainSolutions m δ).ncard := by
  rw [chainPartCountLe_def, partCountSub_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (chainPartitionWeightedSolEquiv m δ)

omit [NumberField.IsTotallyReal K] in
private lemma nsmul_injective_ringOfIntegers {m : ℕ} (hm : 0 < m) :
    Function.Injective (fun α : 𝓞 K ↦ m • α) := fun α β h ↦ by
  have hK : (m : K) * (α : K) = (m : K) * (β : K) := by
    simpa [nsmul_eq_mul] using congrArg (algebraMap (𝓞 K) K) h
  exact FaithfulSMul.algebraMap_injective (𝓞 K) K
    (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hm.ne') hK)

/-- For $m > 0$, $\alpha \mapsto q^{m\alpha}$ over $\alpha \in \mathcal{O}_K^+ \cup \{0\}$ is
summable in `FormalQSum K`. -/
theorem summable_qPow_nsmul_totallyPosOrZero {m : ℕ} (hm : 0 < m) :
    Summable (fun α : totallyPosOrZero K ↦ qPow (K := K) (m • (α : 𝓞 K))) := by
  classical
  refine summable_iff_forall_coeff.mpr fun γ ↦ ?_
  have hfin : {α : totallyPosOrZero K |
      (qPow (K := K) (m • (α : 𝓞 K))).coeff γ ≠ 0}.Finite :=
    Set.Subsingleton.finite fun α hα β hβ ↦ by
      have heqα : γ = m • (α : 𝓞 K) := by by_contra hne; exact hα (coeff_qPow_of_ne hne)
      have heqβ : γ = m • (β : 𝓞 K) := by by_contra hne; exact hβ (coeff_qPow_of_ne hne)
      exact Subtype.ext (nsmul_injective_ringOfIntegers hm (heqα.symm.trans heqβ))
  exact summable_of_ne_finset_zero (s := hfin.toFinset) fun α hα ↦ by
    by_contra hne; exact hα (hfin.mem_toFinset.mpr hne)

private lemma coeff_tsum_qPow_nsmul_totallyPosOrZero {m : ℕ} (hm : 0 < m) (γ : 𝓞 K)
    [Decidable (∃ α ∈ totallyPosOrZero K, m • α = γ)] :
    (∑' α : totallyPosOrZero K, qPow (K := K) (m • (α : 𝓞 K))).coeff γ =
      if ∃ α ∈ totallyPosOrZero K, m • α = γ then 1 else 0 := by
  rw [coeff_tsum (summable_qPow_nsmul_totallyPosOrZero hm) γ]
  by_cases hex : ∃ α ∈ totallyPosOrZero K, m • α = γ
  · obtain ⟨α, hα, rfl⟩ := hex
    rw [ite_eq_left ⟨α, hα, rfl⟩, tsum_eq_single ⟨α, hα⟩]
    · exact coeff_qPow_self (nsmul_mem_totallyPosOrZero m hα)
    · exact fun β hβ ↦ coeff_qPow_of_ne fun heq ↦
        hβ (Subtype.ext (nsmul_injective_ringOfIntegers hm heq.symm))
  · rw [ite_eq_right hex]
    exact (tsum_congr fun α ↦ coeff_qPow_of_ne fun heq ↦ hex ⟨α.1, α.2, heq.symm⟩).trans tsum_zero

@[simp] theorem chainPartGenFunLe_coeff (m : ℕ) (δ : 𝓞 K) :
    (chainPartGenFunLe K m).coeff δ = (chainPartCountLe K m δ : ℝ) := rfl
@[simp] theorem chainPartGenFun_coeff (δ : 𝓞 K) :
    (chainPartGenFun K).coeff δ = (chainPartCount K δ : ℝ) := rfl

private lemma hasSum_coeff_smul_qPow (f : FormalQSum K) :
    HasSum (fun δ : totallyPosOrZero K ↦ f.coeff (δ : 𝓞 K) • qPow (K := K) (δ : 𝓞 K)) f := by
  refine hasSum_iff_forall_coeff.mpr fun γ ↦ ?_
  by_cases hγ : γ ∈ totallyPosOrZero K
  · let δ₀ : totallyPosOrZero K := ⟨γ, hγ⟩
    rw [show f.coeff γ = (f.coeff (δ₀ : 𝓞 K) • qPow (K := K) (δ₀ : 𝓞 K)).coeff γ by
      rw [FormalQSum.smul_coeff, coeff_qPow_self hγ, mul_one]]
    exact hasSum_single δ₀ fun δ hδ ↦ by
      rw [FormalQSum.smul_coeff, coeff_qPow_of_ne (Subtype.coe_ne_coe.mpr hδ.symm), mul_zero]
  · rw [FormalQSum.coeff_eq_zero_of_notMem hγ, show (fun δ : totallyPosOrZero K ↦
      (f.coeff (δ : 𝓞 K) • qPow (K := K) (δ : 𝓞 K)).coeff γ) = 0 by
        ext δ; rw [FormalQSum.smul_coeff, coeff_qPow_of_ne (fun heq ↦ hγ (by rw [heq]; exact δ.2)),
          mul_zero, Pi.zero_apply]]
    exact hasSum_zero

/-- Series expansion of `chainPartGenFunLe K m` in `FormalQSum K`. -/
theorem chainPartGenFunLe_eq_tsum (m : ℕ) :
    chainPartGenFunLe K m = ∑' δ : totallyPosOrZero K,
      (chainPartCountLe K m (δ : 𝓞 K) : ℝ) • qPow (K := K) (δ : 𝓞 K) :=
  (hasSum_coeff_smul_qPow (chainPartGenFunLe K m)).tsum_eq.symm

/-- Series expansion of `chainPartGenFun K` in `FormalQSum K`. -/
theorem chainPartGenFun_eq_tsum :
    chainPartGenFun K = ∑' δ : totallyPosOrZero K,
      (chainPartCount K (δ : 𝓞 K) : ℝ) • qPow (K := K) (δ : 𝓞 K) :=
  (hasSum_coeff_smul_qPow (chainPartGenFun K)).tsum_eq.symm

omit [NumberField K] [NumberField.IsTotallyReal K] in
private lemma ncard_weightedChainSolutions_zero (δ : 𝓞 K) [Decidable (δ = 0)] :
    ((weightedChainSolutions (K := K) 0 δ).ncard : ℝ) = if δ = 0 then 1 else 0 := by
  by_cases hδ : δ = 0
  · subst hδ; rw [ite_eq_left rfl, show weightedChainSolutions (K := K) 0 0 = Set.univ by ext; simp,
      Set.ncard_univ, Nat.card_unique, Nat.cast_one]
  · rw [ite_eq_right hδ, show weightedChainSolutions (K := K) 0 δ = ∅ by ext; simp [Ne.symm hδ],
      Set.ncard_empty, Nat.cast_zero]

private lemma ncard_weightedChainSolutions_succ (m : ℕ) (δ : 𝓞 K)
    [DecidablePred (fun p : 𝓞 K × 𝓞 K ↦ ∃ α ∈ totallyPosOrZero K, (m + 1) • α = p.2)] :
    (weightedChainSolutions (K := K) (m + 1) δ).ncard =
      ∑ p ∈ addAntidiag K δ, (weightedChainSolutions (K := K) m p.1).ncard *
        (if ∃ α ∈ totallyPosOrZero K, (m + 1) • α = p.2 then 1 else 0) := by
  classical
  let Q := (addAntidiag K δ).filter fun p ↦ ∃ α ∈ totallyPosOrZero K, (m + 1) • α = p.2
  let T : Finset (Σ p : 𝓞 K × 𝓞 K, Fin m → 𝓞 K) :=
    Q.sigma fun p ↦ (finite_weightedChainSolutions (K := K) m p.1).toFinset
  have hLHS : (weightedChainSolutions (K := K) (m + 1) δ).ncard =
      (finite_weightedChainSolutions (K := K) (m + 1) δ).toFinset.card := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hRHS : (∑ p ∈ addAntidiag K δ, (weightedChainSolutions (K := K) m p.1).ncard *
      (if ∃ α ∈ totallyPosOrZero K, (m + 1) • α = p.2 then 1 else 0)) = T.card := by
    rw [Finset.card_sigma]; simp only [Q, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← Set.ncard_coe_finset (finite_weightedChainSolutions (K := K) m p.1).toFinset,
      Set.Finite.coe_toFinset]; split_ifs <;> simp
  have hmemQ : ∀ x : Fin (m + 1) → 𝓞 K, x ∈ weightedChainSolutions (m + 1) δ →
      (∑ i : Fin m, ((i : ℕ) + 1) • x i.castSucc, (m + 1) • x (Fin.last m)) ∈ Q := fun x hx ↦ by
    have hcs := Fin.sum_univ_castSucc (fun i : Fin (m + 1) ↦ ((i : ℕ) + 1) • x i)
    simp only [Fin.val_castSucc, Fin.val_last] at hcs
    simp only [Q, Finset.mem_filter, mem_addAntidiag]
    exact ⟨⟨sum_mem_totallyPosOrZero Finset.univ fun i _ ↦
        nsmul_mem_totallyPosOrZero ((i : ℕ) + 1) ((totallyNonnegInt_def _).mp (hx.1 i.castSucc)),
      nsmul_mem_totallyPosOrZero (m + 1) ((totallyNonnegInt_def _).mp (hx.1 (Fin.last m))),
      hcs.symm.trans hx.2⟩, x (Fin.last m), (totallyNonnegInt_def _).mp (hx.1 (Fin.last m)), rfl⟩
  rw [hLHS, hRHS]
  refine Finset.card_nbij'
    (fun x ↦ ⟨(∑ i : Fin m, ((i : ℕ) + 1) • x i.castSucc, (m + 1) • x (Fin.last m)),
      fun i ↦ x i.castSucc⟩)
    (fun ⟨p, y⟩ ↦ if hp : p ∈ Q then Fin.snoc y (Finset.mem_filter.mp hp).2.choose else 0)
    ?_ ?_ ?_ ?_
  · intro x hx; rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hx
    simp only [T, Finset.mem_coe, Finset.mem_sigma, Set.Finite.mem_toFinset,
      mem_weightedChainSolutions]
    exact ⟨hmemQ x hx, fun i ↦ hx.1 i.castSucc, trivial⟩
  · rintro ⟨p, y⟩ hT
    simp only [T, Finset.mem_coe, Finset.mem_sigma, Set.Finite.mem_toFinset,
      mem_weightedChainSolutions] at hT
    obtain ⟨hpQ, hy_nonneg, hy_sum⟩ := hT; obtain ⟨hp_anti, hα⟩ := Finset.mem_filter.mp hpQ
    simp only [Finset.mem_coe, Set.Finite.mem_toFinset, mem_weightedChainSolutions,
      dite_eq_left hpQ]
    refine ⟨fun i ↦ Fin.lastCases
      (by rw [Fin.snoc_last, totallyNonnegInt_def]; exact hα.choose_spec.1)
      (fun j ↦ by rw [Fin.snoc_castSucc]; exact hy_nonneg j) i, ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.snoc_castSucc, Fin.val_last, Fin.snoc_last]
    rw [hy_sum, hα.choose_spec.2, (mem_addAntidiag.mp hp_anti).2.2]
  · intro x hx; rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hx
    have hq := hmemQ x hx; dsimp only; rw [dite_eq_left hq,
      nsmul_injective_ringOfIntegers (Nat.succ_pos m) (Finset.mem_filter.mp hq).2.choose_spec.2]
    ext i; exact Fin.lastCases (by simp) (fun _ ↦ by simp) i
  · rintro ⟨p, y⟩ hT
    simp only [T, Finset.mem_coe, Finset.mem_sigma, Set.Finite.mem_toFinset,
      mem_weightedChainSolutions] at hT
    obtain ⟨hpQ, _, hy_sum⟩ := hT; dsimp only; rw [dite_eq_left hpQ]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    exact Sigma.ext (Prod.ext hy_sum (Finset.mem_filter.mp hpQ).2.choose_spec.2) (heq_of_eq rfl)

/-- Finite-product generating function for bounded-length chain partitions. -/
theorem chainPartGenFunLe_eq_prod (m : ℕ) :
    chainPartGenFunLe K m = ∏ i ∈ Finset.range m,
      (∑' α : totallyPosOrZero K, qPow (K := K) ((i + 1) • (α : 𝓞 K))) := by
  classical
  induction m with
  | zero =>
    refine FormalQSum.ext_coeff fun δ ↦ ?_
    rw [Finset.prod_range_zero, chainPartGenFunLe_coeff,
      chainPartCountLe_eq_ncard_weightedChainSolutions, ncard_weightedChainSolutions_zero,
      FormalQSum.one_coeff]
  | succ m ih =>
    rw [Finset.prod_range_succ, ← ih]; refine FormalQSum.ext_coeff fun δ ↦ ?_
    rw [chainPartGenFunLe_coeff, chainPartCountLe_eq_ncard_weightedChainSolutions,
      ncard_weightedChainSolutions_succ, Nat.cast_sum, FormalQSum.mul_coeff]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Nat.cast_mul, chainPartGenFunLe_coeff, chainPartCountLe_eq_ncard_weightedChainSolutions,
      coeff_tsum_qPow_nsmul_totallyPosOrZero (Nat.succ_pos m)]; split_ifs <;> simp

/-- Once $|\mathrm{tr}_{\mathcal{O}_K/\mathbb{Z}}(\delta)| \le m$,
$p(\succeq, m, \delta) = p(\succeq, \delta)$. -/
theorem chainPartCountLe_eq_chainPartCount_of_le {δ : 𝓞 K} {m : ℕ}
    (hm : (Algebra.trace ℤ (𝓞 K) δ).natAbs ≤ m) :
    chainPartCountLe K m δ = chainPartCount K δ := by
  rw [chainPartCountLe_def, chainPartCount_def]; refine partCountSub_congr fun μ hsum ↦ ?_
  rw [mem_chainPartitionsLe, and_iff_left_iff_imp]
  exact fun _ ↦ (card_parts_le_natAbs_trace μ).trans (hsum.symm ▸ hm)
/-- $\lim_{m \to \infty} p(\succeq, m, \delta) = p(\succeq, \delta)$. -/
theorem tendsto_chainPartCountLe (δ : 𝓞 K) :
    Filter.Tendsto (fun m : ℕ ↦ chainPartCountLe K m δ) Filter.atTop (𝓝 (chainPartCount K δ)) :=
  tendsto_atTop_of_eventually_const (i₀ := (Algebra.trace ℤ (𝓞 K) δ).natAbs)
    fun _ hm ↦ chainPartCountLe_eq_chainPartCount_of_le hm

/-- Multipliability of $\prod_{i=0}^\infty \sum_{\alpha \succeq 0} q^{(i+1)\alpha}$ in
`FormalQSum K`. -/
theorem multipliable_tsum_qPow_succ_nsmul :
    Multipliable (fun i : ℕ ↦ ∑' α : totallyPosOrZero K, qPow (K := K) ((i + 1) • (α : 𝓞 K))) := by
  classical
  refine multipliable_of_finite_coeff_ne _ fun γ ↦ ?_
  by_cases hγ0 : γ = 0
  · subst hγ0; refine Set.Finite.subset Set.finite_empty fun i hi ↦ ?_
    rw [Set.mem_ofPred_eq, coeff_tsum_qPow_nsmul_totallyPosOrZero (Nat.succ_pos i),
      FormalQSum.one_coeff_zero, ite_eq_left ⟨0, zero_mem_totallyPosOrZero, smul_zero (i + 1)⟩]
      at hi; exact hi rfl
  · refine (Set.finite_Iio (Algebra.trace ℤ (𝓞 K) γ).natAbs).subset fun i hi ↦ ?_
    rw [Set.mem_ofPred_eq, coeff_tsum_qPow_nsmul_totallyPosOrZero (Nat.succ_pos i),
      FormalQSum.one_coeff_of_ne_zero hγ0] at hi
    obtain ⟨α, hα, rfl⟩ : ∃ α ∈ totallyPosOrZero K, (i + 1) • α = γ := by
      by_contra hno; rw [ite_eq_right hno] at hi; exact hi rfl
    have htr := one_le_trace_int_of_mem_totallyPosIntegers
      (mem_totallyPosIntegers_iff_mem_totallyPosOrZero_and_ne_zero.mpr
        ⟨hα, fun h0 ↦ by rw [h0, smul_zero] at hγ0; exact hγ0 rfl⟩)
    have htr_smul : ((i + 1 : ℕ) : ℤ) ≤ Algebra.trace ℤ (𝓞 K) ((i + 1) • α) := by
      rw [← natCast_zsmul, map_zsmul, smul_eq_mul]; nlinarith
    rw [Set.mem_Iio]; omega
/-- Multipliability of $\prod_{m \in \mathbb{N}^+} \sum_{\alpha \succeq 0} q^{m\alpha}$. -/
theorem multipliable_tsum_qPow_pnat_nsmul :
    Multipliable (fun m : ℕ+ ↦ ∑' α : totallyPosOrZero K, qPow (K := K) ((m : ℕ) • (α : 𝓞 K))) := by
  rw [← Equiv.pnatEquivNat.symm.multipliable_iff]
  exact multipliable_tsum_qPow_succ_nsmul.congr fun i ↦ by simp [Equiv.pnatEquivNat]

/-- Infinite product identity for `chainPartGenFun K` indexed over `i : ℕ`. -/
theorem chainPartGenFun_eq_tprod :
    chainPartGenFun K =
      ∏' i : ℕ, (∑' α : totallyPosOrZero K, qPow (K := K) ((i + 1) • (α : 𝓞 K))) := by
  have hrange : Tendsto Finset.range atTop atTop := Filter.tendsto_atTop_atTop.mpr fun s ↦
    ⟨s.sup id + 1, fun _ hn _ hx ↦
      Finset.mem_range.mpr (lt_of_le_of_lt (Finset.le_sup (f := id) hx) hn)⟩
  exact tendsto_nhds_unique
    ((tendsto_iff_forall_coeff_tendsto _ _ _).mpr fun δ ↦
      tendsto_atTop_of_eventually_const (i₀ := (Algebra.trace ℤ (𝓞 K) δ).natAbs) fun m hm ↦ by
        rw [chainPartGenFunLe_coeff, chainPartGenFun_coeff,
          chainPartCountLe_eq_chainPartCount_of_le hm])
    ((multipliable_tsum_qPow_succ_nsmul.hasProd.comp hrange).congr
      fun m ↦ (chainPartGenFunLe_eq_prod m).symm)
/-- Infinite product identity for `chainPartGenFun K` indexed over $m \in \mathbb{N}^+$. -/
theorem chainPartGenFun_eq_tprod_pnat :
    chainPartGenFun K =
      ∏' m : ℕ+, (∑' α : totallyPosOrZero K, qPow (K := K) ((m : ℕ) • (α : 𝓞 K))) := by
  rw [chainPartGenFun_eq_tprod, ← tprod_equiv Equiv.pnatEquivNat.symm]
  exact tprod_congr fun i ↦ by simp [Equiv.pnatEquivNat]
/-- **Generating function identity for chain partitions** over any totally real number field $K$. -/
theorem tsum_chainPartCount_eq_tprod :
    (∑' δ : totallyPosOrZero K,
        (chainPartCount K (δ : 𝓞 K) : ℝ) • qPow (K := K) (δ : 𝓞 K)) =
      ∏' m : ℕ+, (∑' α : totallyPosOrZero K, qPow (K := K) ((m : ℕ) • (α : 𝓞 K))) := by
  rw [← chainPartGenFun_eq_tsum, chainPartGenFun_eq_tprod_pnat]
end GeneratingFunctions

/-! ### 4. Benchmarks and Prime-Ideal Arithmetic over $\mathbb{Q}(\sqrt{3})$ -/

/-- The real quadratic field $\mathbb{Q}(\sqrt{3})$, modeled as `QuadraticAlgebra ℚ 3 0`. -/
abbrev QSqrt3 : Type := QuadraticAlgebra ℚ 3 0
instance instFactNotIsSquareThreeInt : Fact (¬ IsSquare (3 : ℤ)) :=
  ⟨by
    rintro ⟨k, hk⟩
    have h₁ : k ≤ 2 := by nlinarith
    have h₂ : -2 ≤ k := by nlinarith
    interval_cases k <;> omega⟩
instance instFactNoRatRootThree : Fact (∀ r : ℚ, r ^ 2 ≠ 3 + 0 * r) :=
  ⟨fun r hr ↦ instFactNotIsSquareThreeInt.out
    (Rat.isSquare_intCast_iff.mp ⟨r, by norm_num; linarith⟩)⟩
instance instIsTotallyRealQSqrt3 : NumberField.IsTotallyReal QSqrt3 :=
  NumberField.isTotallyReal_of_minpoly_eq_X_sq_sub_C_of_nonneg
    (QuadraticAlgebra.minpoly_integralSqrt_omega (d := 3))
    (QuadraticAlgebra.adjoin_integralSqrt_omega (d := 3)) (by norm_num)

/-- Canonical $\mathbb{Z}$-algebra isomorphism
$\mathcal{O}_{\mathbb{Q}(\sqrt{3})} \simeq \mathbb{Z}[\sqrt{3}]$. -/
noncomputable def ringOfIntegersQSqrt3Equiv : 𝓞 QSqrt3 ≃ₐ[ℤ] QuadraticAlgebra ℤ 3 0 :=
  QuadraticAlgebra.ringOfIntegersEquiv (d := 3) (by exact Int.prime_three.squarefree) (by omega)
/-- The algebraic integer $a + b\sqrt{3} \in \mathcal{O}_{\mathbb{Q}(\sqrt{3})}$. -/
noncomputable def mkIntSqrt3 (a b : ℤ) : 𝓞 QSqrt3 := ringOfIntegersQSqrt3Equiv.symm ⟨a, b⟩
theorem mkIntSqrt3_def (a b : ℤ) : mkIntSqrt3 a b = ringOfIntegersQSqrt3Equiv.symm ⟨a, b⟩ := rfl
@[simp] theorem ringOfIntegersQSqrt3Equiv_mkIntSqrt3 (a b : ℤ) :
    ringOfIntegersQSqrt3Equiv (mkIntSqrt3 a b) = ⟨a, b⟩ :=
  ringOfIntegersQSqrt3Equiv.apply_symm_apply ⟨a, b⟩
@[simp] theorem mkIntSqrt3_coe (a b : ℤ) : (mkIntSqrt3 a b : QSqrt3) = ⟨(a : ℚ), (b : ℚ)⟩ := by
  simpa [mkIntSqrt3_def, ringOfIntegersQSqrt3Equiv] using
    QuadraticAlgebra.ringOfIntegersEquiv_symm_apply_coe (d := 3) Int.prime_three.squarefree
      (by omega) ⟨a, b⟩
@[simp] theorem mkIntSqrt3_inj {a₁ b₁ a₂ b₂ : ℤ} :
    mkIntSqrt3 a₁ b₁ = mkIntSqrt3 a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨fun h ↦ by simpa using congrArg ringOfIntegersQSqrt3Equiv h,
    fun ⟨ha, hb⟩ ↦ by subst ha hb; rfl⟩
theorem exists_mkIntSqrt3 (α : 𝓞 QSqrt3) : ∃ a b : ℤ, α = mkIntSqrt3 a b :=
  ⟨(ringOfIntegersQSqrt3Equiv α).re, (ringOfIntegersQSqrt3Equiv α).im,
    (ringOfIntegersQSqrt3Equiv.symm_apply_apply α).symm⟩
@[simp] theorem mkIntSqrt3_zero : mkIntSqrt3 0 0 = 0 := map_zero ringOfIntegersQSqrt3Equiv.symm
@[simp] theorem mkIntSqrt3_one : mkIntSqrt3 1 0 = 1 := map_one ringOfIntegersQSqrt3Equiv.symm
theorem mkIntSqrt3_natCast (n : ℕ) : mkIntSqrt3 (n : ℤ) 0 = (n : 𝓞 QSqrt3) := by
  rw [mkIntSqrt3_def, show (⟨(n : ℤ), 0⟩ : QuadraticAlgebra ℤ 3 0) = n by ext <;> simp, map_natCast]
theorem mkIntSqrt3_add (a₁ b₁ a₂ b₂ : ℤ) :
    mkIntSqrt3 a₁ b₁ + mkIntSqrt3 a₂ b₂ = mkIntSqrt3 (a₁ + a₂) (b₁ + b₂) := by
  rw [mkIntSqrt3_def, mkIntSqrt3_def, ← map_add, mkIntSqrt3_def]; rfl
theorem mkIntSqrt3_sub (a₁ b₁ a₂ b₂ : ℤ) :
    mkIntSqrt3 a₁ b₁ - mkIntSqrt3 a₂ b₂ = mkIntSqrt3 (a₁ - a₂) (b₁ - b₂) := by
  rw [mkIntSqrt3_def, mkIntSqrt3_def, ← map_sub, mkIntSqrt3_def]; rfl
theorem mkIntSqrt3_mul (a₁ b₁ a₂ b₂ : ℤ) :
    mkIntSqrt3 a₁ b₁ * mkIntSqrt3 a₂ b₂ =
      mkIntSqrt3 (a₁ * a₂ + 3 * b₁ * b₂) (a₁ * b₂ + b₁ * a₂) := by
  rw [mkIntSqrt3_def, mkIntSqrt3_def, ← map_mul, mkIntSqrt3_def]; congr 1; ext <;> simp
theorem trace_mkIntSqrt3 (a b : ℤ) : Algebra.trace ℤ (𝓞 QSqrt3) (mkIntSqrt3 a b) = 2 * a := by
  simpa [mkIntSqrt3_def, ringOfIntegersQSqrt3Equiv] using
    QuadraticAlgebra.trace_ringOfIntegersEquiv_symm (d := 3) Int.prime_three.squarefree
      (by omega) ⟨a, b⟩

private noncomputable def realEmbPosSqrt3 : QSqrt3 →ₐ[ℚ] ℝ :=
  QuadraticAlgebra.lift ⟨Real.sqrt 3, by rw [Real.mul_self_sqrt (by norm_num)]; simp [Rat.smul_def]⟩
private noncomputable def realEmbNegSqrt3 : QSqrt3 →ₐ[ℚ] ℝ :=
  QuadraticAlgebra.lift ⟨-Real.sqrt 3, by
    rw [neg_mul_neg, Real.mul_self_sqrt (by norm_num)]; simp [Rat.smul_def]⟩
private lemma ringHom_qSqrt3_apply_gen (σ : QSqrt3 →+* ℝ) :
    σ ⟨0, 1⟩ = Real.sqrt 3 ∨ σ ⟨0, 1⟩ = -Real.sqrt 3 :=
  sq_eq_sq_iff_eq_or_eq_neg.mp <| by
    rw [Real.sq_sqrt (by norm_num), ← map_pow,
      show (⟨0, 1⟩ : QSqrt3) ^ 2 = (3 : QSqrt3) by ext <;> simp [sq], map_ofNat]
private lemma ringHom_qSqrt3_mk (σ : QSqrt3 →+* ℝ) (a b : ℚ) :
    σ ⟨a, b⟩ = (a : ℝ) + (b : ℝ) * σ ⟨0, 1⟩ := by
  rw [show (⟨a, b⟩ : QSqrt3) = (a : QSqrt3) + (b : QSqrt3) * ⟨0, 1⟩ by ext <;> simp,
    map_add, map_mul, map_ratCast, map_ratCast]

/-- $a + b\sqrt{3} \in \mathcal{O}_{\mathbb{Q}(\sqrt{3})}^+$ iff $0 < a$ and $3 b^2 < a^2$. -/
theorem mkIntSqrt3_mem_totallyPosIntegers_iff {a b : ℤ} :
    mkIntSqrt3 a b ∈ totallyPosIntegers QSqrt3 ↔ 0 < a ∧ 3 * b ^ 2 < a ^ 2 := by
  rw [mem_totallyPosIntegers, NumberField.isTotallyPositive_iff_forall_ringHom_real, mkIntSqrt3_coe]
  have hemb_iff : (∀ σ : QSqrt3 →+* ℝ, 0 < σ ⟨(a : ℚ), (b : ℚ)⟩) ↔
      0 < (a : ℝ) + (b : ℝ) * Real.sqrt 3 ∧ 0 < (a : ℝ) - (b : ℝ) * Real.sqrt 3 := by
    refine ⟨fun h ↦ ?_, fun ⟨hpos, hneg⟩ σ ↦ ?_⟩
    · have hp_eq : realEmbPosSqrt3.toRingHom ⟨(a : ℚ), (b : ℚ)⟩ =
          (a : ℝ) + (b : ℝ) * Real.sqrt 3 := by
        rw [ringHom_qSqrt3_mk, show realEmbPosSqrt3.toRingHom ⟨0, 1⟩ = Real.sqrt 3 by
          change realEmbPosSqrt3 ⟨0, 1⟩ = Real.sqrt 3; simp [realEmbPosSqrt3]]; push_cast; ring
      have hn_eq : realEmbNegSqrt3.toRingHom ⟨(a : ℚ), (b : ℚ)⟩ =
          (a : ℝ) - (b : ℝ) * Real.sqrt 3 := by
        rw [ringHom_qSqrt3_mk, show realEmbNegSqrt3.toRingHom ⟨0, 1⟩ = -Real.sqrt 3 by
          change realEmbNegSqrt3 ⟨0, 1⟩ = -Real.sqrt 3; simp [realEmbNegSqrt3]]; push_cast; ring
      exact ⟨hp_eq ▸ h realEmbPosSqrt3.toRingHom, hn_eq ▸ h realEmbNegSqrt3.toRingHom⟩
    · rw [ringHom_qSqrt3_mk]; push_cast
      rcases ringHom_qSqrt3_apply_gen σ with hω | hω
      · simpa [hω] using hpos
      · simpa [hω, sub_eq_add_neg] using hneg
  rw [hemb_iff]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun ⟨ha, hab⟩ ↦ ?_⟩
  · have haR : (0 : ℝ) < (a : ℝ) := by linarith
    have hprod : (0 : ℝ) < (a : ℝ) ^ 2 - 3 * (b : ℝ) ^ 2 := by nlinarith [mul_pos h₁ h₂, hsq3]
    exact ⟨by exact_mod_cast haR,
      by exact_mod_cast (show (3 : ℝ) * (b : ℝ) ^ 2 < (a : ℝ) ^ 2 by linarith)⟩
  · have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
    have habR : (3 : ℝ) * (b : ℝ) ^ 2 < (a : ℝ) ^ 2 := by exact_mod_cast hab
    have habs : -((a : ℝ)) < (b : ℝ) * Real.sqrt 3 ∧ (b : ℝ) * Real.sqrt 3 < (a : ℝ) :=
      abs_lt.mp (by rw [← abs_of_pos haR]; exact sq_lt_sq.mp (by nlinarith [hsq3]))
    exact ⟨by linarith, by linarith⟩

theorem totallyNonnegInt_mkIntSqrt3_iff {a b : ℤ} :
    TotallyNonnegInt (mkIntSqrt3 a b) ↔ (a = 0 ∧ b = 0) ∨ (0 < a ∧ 3 * b ^ 2 < a ^ 2) := by
  rw [totallyNonnegInt_iff, ← mkIntSqrt3_zero, mkIntSqrt3_inj,
    mkIntSqrt3_mem_totallyPosIntegers_iff]

/-! #### Verified Computable Chain-Partition Enumerator on $\mathbb{Z}[\sqrt{3}]$ -/

private def isTPosPair (p : ℤ × ℤ) : Bool := decide (0 < p.1 ∧ 3 * p.2 ^ 2 < p.1 ^ 2)
private def isTNonnegDiff (p q : ℤ × ℤ) : Bool :=
  decide (p = q ∨ (0 < q.1 - p.1 ∧ 3 * (q.2 - p.2) ^ 2 < (q.1 - p.1) ^ 2))
private def sumPairs : List (ℤ × ℤ) → ℤ × ℤ
  | [] => (0, 0)
  | p :: ps => ((p.1 + (sumPairs ps).1), (p.2 + (sumPairs ps).2))
private def tposCandidates (maxA : ℕ) : List (ℤ × ℤ) :=
  (List.range maxA).flatMap fun (aNat : ℕ) ↦
    let a : ℤ := (aNat : ℤ) + 1
    (List.range (2 * aNat + 3)).filterMap fun (bIdx : ℕ) ↦
      let b : ℤ := (bIdx : ℤ) - ((aNat : ℤ) + 1)
      if 3 * b ^ 2 < a ^ 2 then some (a, b) else none
private def enumChainLists : ℕ → ℤ × ℤ → ℤ × ℤ → List (List (ℤ × ℤ))
  | 0, _, _ => []
  | fuel + 1, lb, rem =>
    (if isTPosPair rem && isTNonnegDiff lb rem then [[rem]] else []) ++
      ((tposCandidates (rem.1 / 2).toNat).filter fun p ↦ isTNonnegDiff lb p).flatMap fun p ↦
        (enumChainLists fuel p (rem.1 - p.1, rem.2 - p.2)).map (p :: ·)

private lemma mem_tposCandidates_iff {maxA : ℕ} {p : ℤ × ℤ} :
    p ∈ tposCandidates maxA ↔ 0 < p.1 ∧ p.1 ≤ (maxA : ℤ) ∧ 3 * p.2 ^ 2 < p.1 ^ 2 := by
  rcases p with ⟨a, b⟩
  simp only [tposCandidates, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  refine ⟨?_, fun ⟨ha0, hamax, hab⟩ ↦ ?_⟩
  · rintro ⟨aNat, haNat, bIdx, _, hite⟩; split_ifs at hite with hsq
    simp only [Option.some.injEq, Prod.mk.injEq] at hite; rcases hite with ⟨rfl, rfl⟩
    exact ⟨by omega, by omega, hsq⟩
  · have habs : -a < b ∧ b < a :=
      abs_lt.mp (by rw [← abs_of_pos ha0]; exact sq_lt_sq.mp (by nlinarith))
    refine ⟨(a - 1).toNat, by omega, (b + a).toNat, by omega, ?_⟩
    rw [show ((a - 1).toNat : ℤ) + 1 = a by omega,
      show ((b + a).toNat : ℤ) - a = b by omega, ite_eq_left hab]

private lemma fst_sumPairs_pos_of_ne_nil {l : List (ℤ × ℤ)} (hne : l ≠ [])
    (hpos : ∀ p ∈ l, isTPosPair p = true) : 0 < (sumPairs l).1 := by
  induction l with
  | nil => exact (hne rfl).elim
  | cons p ps ih =>
    have hp : 0 < p.1 := (of_decide_eq_true (hpos p List.mem_cons_self)).1
    cases ps with
    | nil => change 0 < p.1 + 0; omega
    | cons q qs =>
      have := ih (by simp) fun x hx ↦ hpos x (List.mem_cons_of_mem p hx)
      change 0 < p.1 + (sumPairs (q :: qs)).1; omega

private lemma mem_enumChainLists_iff {fuel : ℕ} {lb rem : ℤ × ℤ} (hf : rem.1 ≤ (fuel : ℤ))
    {l : List (ℤ × ℤ)} :
    l ∈ enumChainLists fuel lb rem ↔
      l ≠ [] ∧ (∀ p ∈ l, isTPosPair p = true) ∧ sumPairs l = rem ∧
        List.IsChain (fun p q ↦ isTNonnegDiff p q = true) (lb :: l) := by
  induction fuel generalizing lb rem l with
  | zero =>
    simp only [enumChainLists, List.not_mem_nil, false_iff]
    rintro ⟨hne, hpos, rfl, _⟩; have := fst_sumPairs_pos_of_ne_nil hne hpos; omega
  | succ fuel ih =>
    rw [enumChainLists, List.mem_append]; refine ⟨?_, ?_⟩
    · rintro (h₁ | h₂)
      · split_ifs at h₁ with hcond
        · simp only [List.mem_singleton] at h₁; subst h₁; rw [Bool.and_eq_true] at hcond
          exact ⟨by simp, fun p hp ↦ (List.mem_singleton.mp hp) ▸ hcond.1,
            by simp [sumPairs], by simp [hcond.2]⟩
        · cases h₁
      · obtain ⟨p, hp_filt, t, ht_mem, rfl⟩ := by
          simpa only [List.mem_flatMap, List.mem_map] using h₂
        rw [List.mem_filter, mem_tposCandidates_iff] at hp_filt
        obtain ⟨_, ht_pos, ht_sum, ht_chain⟩ :=
          (ih (by dsimp only; have := hp_filt.1.1; omega)).mp ht_mem
        refine ⟨by simp, fun x hx ↦ (List.mem_cons.mp hx).elim
          (fun h ↦ h ▸ decide_eq_true ⟨hp_filt.1.1, hp_filt.1.2.2⟩) (ht_pos x), ?_,
          List.isChain_cons_cons.mpr ⟨hp_filt.2, ht_chain⟩⟩
        change (p.1 + (sumPairs t).1, p.2 + (sumPairs t).2) = rem
        rw [ht_sum]; ext <;> dsimp only <;> omega
    · rintro ⟨hne, hpos, hsum, hchain⟩
      cases l with
      | nil => exact (hne rfl).elim
      | cons p t =>
        cases t with
        | nil =>
          left; have hp_rem : p = rem := by simpa [sumPairs] using hsum
          subst hp_rem; simp [hpos p List.mem_cons_self, (List.isChain_cons_cons.mp hchain).1]
        | cons q u =>
          right; rw [List.mem_flatMap]
          obtain ⟨hlb_p, hp_chain⟩ := List.isChain_cons_cons.mp hchain
          obtain ⟨hp_q, _⟩ := List.isChain_cons_cons.mp hp_chain
          have hp_tpos := of_decide_eq_true (hpos p List.mem_cons_self)
          have hp_le_q : p.1 ≤ q.1 := by rcases of_decide_eq_true hp_q with rfl | ⟨_, _⟩ <;> omega
          have hq_le_tail : q.1 ≤ (sumPairs (q :: u)).1 := by
            cases u with
            | nil => simp [sumPairs]
            | cons r rs =>
              have := fst_sumPairs_pos_of_ne_nil (l := r :: rs) (by simp)
                fun x hx ↦ hpos x (List.mem_cons_of_mem p (List.mem_cons_of_mem q hx))
              change q.1 ≤ q.1 + (sumPairs (r :: rs)).1; omega
          have hrem1 : rem.1 = p.1 + (sumPairs (q :: u)).1 := congrArg Prod.fst hsum.symm
          refine ⟨p, List.mem_filter.mpr
            ⟨mem_tposCandidates_iff.mpr ⟨hp_tpos.1, by omega, hp_tpos.2⟩, hlb_p⟩, ?_⟩
          rw [List.mem_map]
          refine ⟨q :: u, (ih (by dsimp only; have := hp_tpos.1; omega)).mpr ⟨by simp,
            fun x hx ↦ hpos x (List.mem_cons_of_mem p hx), ?_, hp_chain⟩, rfl⟩
          ext <;> simp [← hsum, sumPairs]

private lemma mkIntSqrt3_sumPairs (l : List (ℤ × ℤ)) :
    (l.map fun p ↦ mkIntSqrt3 p.1 p.2).sum = mkIntSqrt3 (sumPairs l).1 (sumPairs l).2 := by
  induction l with
  | nil => simp [sumPairs]
  | cons p ps ih => rw [List.map_cons, List.sum_cons, ih, mkIntSqrt3_add]; rfl

private lemma list_isChain_congr {α : Type*} {R₁ R₂ : α → α → Prop} {l : List α}
    (h : ∀ x y, R₁ x y ↔ R₂ x y) : List.IsChain R₁ l ↔ List.IsChain R₂ l := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b u => rw [List.isChain_cons_cons, List.isChain_cons_cons, h, ih]

private lemma isChainList_map_mkIntSqrt3 {l : List (ℤ × ℤ)}
    (hpos : ∀ p ∈ l, isTPosPair p = true) :
    IsChainList (l.map fun p ↦ mkIntSqrt3 p.1 p.2) ↔
      List.IsChain (fun p q ↦ isTNonnegDiff p q = true) ((0, 0) :: l) := by
  cases l with
  | nil => simp
  | cons p ps =>
    rw [isChainList_def, List.isChain_map, List.isChain_cons_cons]
    have hp := of_decide_eq_true (hpos p List.mem_cons_self)
    have h0 : isTNonnegDiff (0, 0) p = true :=
      decide_eq_true (Or.inr ⟨by simpa using hp.1, by simpa using hp.2⟩)
    rw [and_iff_right h0]; refine list_isChain_congr fun x y ↦ ?_
    rw [mkIntSqrt3_sub, totallyNonnegInt_mkIntSqrt3_iff]
    simp only [isTNonnegDiff, decide_eq_true_eq, Prod.ext_iff]
    exact or_congr ⟨fun ⟨h₁, h₂⟩ ↦ ⟨by omega, by omega⟩, fun ⟨h₁, h₂⟩ ↦ ⟨by omega, by omega⟩⟩
      Iff.rfl

private lemma chainList_qSqrt3_iff_mem_map_enum {a b : ℤ} (ha : 0 < a) {L : List (𝓞 QSqrt3)} :
    ((∀ x ∈ L, x ∈ totallyPosIntegers QSqrt3) ∧ L.sum = mkIntSqrt3 a b ∧ IsChainList L) ↔
      L ∈ ((enumChainLists a.toNat (0, 0) (a, b)).dedup).map
        (fun l ↦ l.map fun p ↦ mkIntSqrt3 p.1 p.2) := by
  have hfuel : (a, b).1 ≤ (a.toNat : ℤ) := by dsimp only; omega
  rw [List.mem_map]; refine ⟨fun ⟨hpos, hsum, hchain⟩ ↦ ?_, ?_⟩
  · let coords : List (ℤ × ℤ) :=
      L.map fun x ↦ ((ringOfIntegersQSqrt3Equiv x).re, (ringOfIntegersQSqrt3Equiv x).im)
    have hL_eq : coords.map (fun p ↦ mkIntSqrt3 p.1 p.2) = L := by
      simp only [coords, List.map_map]; conv_rhs => rw [← List.map_id L]
      exact List.map_congr_left fun x _ ↦ ringOfIntegersQSqrt3Equiv.symm_apply_apply x
    have hcoords_pos : ∀ p ∈ coords, isTPosPair p = true := fun p hp ↦ by
      obtain ⟨x, hxL, rfl⟩ := List.mem_map.mp hp
      have hx_pos := hpos x hxL
      rw [← ringOfIntegersQSqrt3Equiv.symm_apply_apply x, ← mkIntSqrt3_def,
        mkIntSqrt3_mem_totallyPosIntegers_iff] at hx_pos
      exact decide_eq_true hx_pos
    have hcoords_ne : coords ≠ [] := fun hemp ↦ by
      have hL0 : L = [] := by rw [← hL_eq, hemp]; rfl
      subst hL0; rw [List.sum_nil, ← mkIntSqrt3_zero, mkIntSqrt3_inj] at hsum; omega
    have hs := mkIntSqrt3_sumPairs coords; rw [hL_eq, hsum, mkIntSqrt3_inj] at hs
    exact ⟨coords, List.mem_dedup.mpr ((mem_enumChainLists_iff hfuel).mpr
      ⟨hcoords_ne, hcoords_pos, Prod.ext hs.1.symm hs.2.symm,
        by rwa [← isChainList_map_mkIntSqrt3 hcoords_pos, hL_eq]⟩), hL_eq⟩
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨_, hl_pos, hl_sum, hl_chain⟩ := (mem_enumChainLists_iff hfuel).mp (List.mem_dedup.mp hl)
    refine ⟨fun x hx ↦ ?_, by rw [mkIntSqrt3_sumPairs, hl_sum],
      (isChainList_map_mkIntSqrt3 hl_pos).mpr hl_chain⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact mkIntSqrt3_mem_totallyPosIntegers_iff.mpr (of_decide_eq_true (hl_pos p hp))

private lemma map_mkIntSqrt3_injective :
    Function.Injective (fun l : List (ℤ × ℤ) ↦ l.map fun p ↦ mkIntSqrt3 p.1 p.2) :=
  List.map_injective_iff.mpr fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by obtain ⟨rfl, rfl⟩ := mkIntSqrt3_inj.mp h; rfl

private lemma partCountSub_chain_inter_eq_length_filter {a b : ℤ} (ha : 0 < a)
    (P : Partition QSqrt3 → Prop) (q : List (ℤ × ℤ) → Bool)
    (hq : ∀ (l : List (ℤ × ℤ)) (hl : l ∈ (enumChainLists a.toNat (0, 0) (a, b)).dedup),
      (P ⟨Multiset.ofList (l.map fun p ↦ mkIntSqrt3 p.1 p.2), fun x hx ↦ by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hx)
        have hfuel : (a, b).1 ≤ (a.toNat : ℤ) := by dsimp only; omega
        exact mkIntSqrt3_mem_totallyPosIntegers_iff.mpr
          (of_decide_eq_true (((mem_enumChainLists_iff hfuel).mp (List.mem_dedup.mp hl)).2.1 p
            hp))⟩ ↔ q l = true)) :
    partCountSub (chainPartitions QSqrt3 ∩ {μ | P μ}) (mkIntSqrt3 a b) =
      (((enumChainLists a.toNat (0, 0) (a, b)).dedup).filter q).length := by
  classical
  let raw := ((enumChainLists a.toNat (0, 0) (a, b)).dedup).filter q
  let toPart : {l : List (ℤ × ℤ) // l ∈ raw} →
      {μ : Partition QSqrt3 //
        μ.parts.sum = mkIntSqrt3 a b ∧ μ ∈ chainPartitions QSqrt3 ∩ {μ | P μ}} := fun ⟨l, hl⟩ ↦
    let hl_enum := (List.mem_filter.mp hl).1
    let hL := (chainList_qSqrt3_iff_mem_map_enum ha).mpr (List.mem_map_of_mem hl_enum)
    ⟨⟨Multiset.ofList (l.map fun p ↦ mkIntSqrt3 p.1 p.2),
        fun x hx ↦ hL.1 x (Multiset.mem_coe.mp hx)⟩,
      by simpa using hL.2.1, ⟨⟨_, rfl, hL.2.2⟩, (hq l hl_enum).mpr (List.mem_filter.mp hl).2⟩⟩
  have hbij : Function.Bijective toPart := by
    refine ⟨fun ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ heq ↦ ?_, fun ⟨μ, hsum, hchain, hPμ⟩ ↦ ?_⟩
    · have hms := congrArg Partition.parts (congrArg Subtype.val heq)
      have hl₁_c := ((chainList_qSqrt3_iff_mem_map_enum ha).mpr
        (List.mem_map_of_mem (List.mem_filter.mp hl₁).1)).2.2
      have hl₂_c := ((chainList_qSqrt3_iff_mem_map_enum ha).mpr
        (List.mem_map_of_mem (List.mem_filter.mp hl₂).1)).2.2
      exact Subtype.ext (map_mkIntSqrt3_injective
        (chainList_eq_of_perm hl₁_c hl₂_c (Multiset.coe_eq_coe.mp hms)))
    · obtain ⟨L, hL_parts, hL_chain⟩ := hchain
      have hL_pos := fun x hx ↦ μ.parts_totallyPos x (hL_parts ▸ Multiset.mem_coe.mpr hx)
      have hL_sum : L.sum = mkIntSqrt3 a b := by rw [← Multiset.sum_coe, hL_parts, hsum]
      obtain ⟨l, hl_enum, rfl⟩ := List.mem_map.mp
        ((chainList_qSqrt3_iff_mem_map_enum ha).mp ⟨hL_pos, hL_sum, hL_chain⟩)
      have hμ_eq : (⟨Multiset.ofList (l.map fun p ↦ mkIntSqrt3 p.1 p.2),
          fun x hx ↦ hL_pos x (Multiset.mem_coe.mp hx)⟩ : Partition QSqrt3) = μ :=
        Partition.ext hL_parts
      exact ⟨⟨l, List.mem_filter.mpr ⟨hl_enum, (hq l hl_enum).mp (hμ_eq.symm ▸ hPμ)⟩⟩,
        Subtype.ext hμ_eq⟩
  rw [partCountSub_def, ← Nat.card_coe_set_eq]
  exact (Nat.card_congr (Equiv.ofBijective toPart hbij)).symm.trans (by
    rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype raw.toFinset fun _ ↦ List.mem_toFinset,
      List.toFinset_card_of_nodup ((List.nodup_dedup _).filter q)])

private lemma chainPartCountLe_mkIntSqrt3 {a b : ℤ} (ha : 0 < a) (m : ℕ) :
    chainPartCountLe QSqrt3 m (mkIntSqrt3 a b) =
      (((enumChainLists a.toNat (0, 0) (a, b)).dedup).filter
        (fun l ↦ decide (l.length ≤ m))).length := by
  rw [show chainPartCountLe QSqrt3 m (mkIntSqrt3 a b) =
    partCountSub (chainPartitions QSqrt3 ∩ {μ | μ.parts.card ≤ m}) (mkIntSqrt3 a b) from
    partCountSub_congr fun _ _ ↦ Iff.rfl,
    partCountSub_chain_inter_eq_length_filter ha _ (fun l ↦ decide (l.length ≤ m))
      (fun _ _ ↦ by simp)]

private lemma chainPartCount_mkIntSqrt3 {a b : ℤ} (ha : 0 < a) :
    chainPartCount QSqrt3 (mkIntSqrt3 a b) =
      ((enumChainLists a.toNat (0, 0) (a, b)).dedup).length := by
  rw [show chainPartCount QSqrt3 (mkIntSqrt3 a b) =
    partCountSub (chainPartitions QSqrt3 ∩ {μ | True}) (mkIntSqrt3 a b) from
    partCountSub_congr fun _ _ ↦ by simp,
    partCountSub_chain_inter_eq_length_filter ha _ (fun _ ↦ true) (fun _ _ ↦ by simp),
    List.filter_true]

private lemma chainPartCountEq_mkIntSqrt3 {a b : ℤ} (ha : 0 < a) (r : ℕ) :
    chainPartCountEq QSqrt3 r (mkIntSqrt3 a b) =
      (((enumChainLists a.toNat (0, 0) (a, b)).dedup).filter
        (fun l ↦ decide (l.length = r))).length := by
  rw [show chainPartCountEq QSqrt3 r (mkIntSqrt3 a b) =
    partCountSub (chainPartitions QSqrt3 ∩ {μ | μ.parts.card = r}) (mkIntSqrt3 a b) from
    partCountSub_congr fun _ _ ↦ Iff.rfl,
    partCountSub_chain_inter_eq_length_filter ha _ (fun l ↦ decide (l.length = r))
      (fun _ _ ↦ by simp)]

/-! #### Example 4: Chain Partitions of $7 + 2\sqrt{3}$ in $\mathbb{Q}(\sqrt{3})$ -/

/-- The benchmark element $\delta_4 = 7 + 2\sqrt{3} \in \mathcal{O}_{\mathbb{Q}(\sqrt{3})}$. -/
noncomputable def delta4 : 𝓞 QSqrt3 := mkIntSqrt3 7 2
theorem delta4_def : delta4 = mkIntSqrt3 7 2 := rfl

/-- $\delta_4 = 7 + 2\sqrt{3} \in \mathcal{O}_{\mathbb{Q}(\sqrt{3})}^+$. -/
theorem delta4_mem_totallyPosIntegers : delta4 ∈ totallyPosIntegers QSqrt3 := by
  rw [delta4_def, mkIntSqrt3_mem_totallyPosIntegers_iff]; omega
/-- $p(\succeq, 1, 7 + 2\sqrt{3}) = 1$. -/
theorem chainPartCountLe_delta4_one : chainPartCountLe QSqrt3 1 delta4 = 1 := by
  rw [delta4_def, chainPartCountLe_mkIntSqrt3 (by omega)]; decide
/-- $p(\succeq, 2, 7 + 2\sqrt{3}) = 4$. -/
theorem chainPartCountLe_delta4_two : chainPartCountLe QSqrt3 2 delta4 = 4 := by
  rw [delta4_def, chainPartCountLe_mkIntSqrt3 (by omega)]; decide
/-- $p(\succeq, 3, 7 + 2\sqrt{3}) = 6$. -/
theorem chainPartCountLe_delta4_three : chainPartCountLe QSqrt3 3 delta4 = 6 := by
  rw [delta4_def, chainPartCountLe_mkIntSqrt3 (by omega)]; decide
/-- Total chain partition count $p(\succeq, 7 + 2\sqrt{3}) = 6$. -/
theorem chainPartCount_delta4 : chainPartCount QSqrt3 delta4 = 6 := by
  rw [delta4_def, chainPartCount_mkIntSqrt3 (by omega)]; decide
/-- Exact-length-$1$ chain partition count of $7 + 2\sqrt{3}$ is $1$. -/
theorem chainPartCountEq_delta4_one : chainPartCountEq QSqrt3 1 delta4 = 1 := by
  rw [delta4_def, chainPartCountEq_mkIntSqrt3 (by omega)]; decide
/-- Exact-length-$2$ chain partition count of $7 + 2\sqrt{3}$ is $3$. -/
theorem chainPartCountEq_delta4_two : chainPartCountEq QSqrt3 2 delta4 = 3 := by
  rw [delta4_def, chainPartCountEq_mkIntSqrt3 (by omega)]; decide
/-- Exact-length-$3$ chain partition count of $7 + 2\sqrt{3}$ is $2$. -/
theorem chainPartCountEq_delta4_three : chainPartCountEq QSqrt3 3 delta4 = 2 := by
  rw [delta4_def, chainPartCountEq_mkIntSqrt3 (by omega)]; decide

/-! #### Prime Ideal $(1 + \sqrt{3})$ and Failure of Euler's Identity on Chain Partitions -/

/-- The ramified prime ideal $\mathfrak{a} = (1 + \sqrt{3})$ of
$\mathcal{O}_{\mathbb{Q}(\sqrt{3})}$. -/
noncomputable def idealOneAddSqrt3 : Ideal (𝓞 QSqrt3) := Ideal.span {mkIntSqrt3 1 1}
theorem idealOneAddSqrt3_def : idealOneAddSqrt3 = Ideal.span {mkIntSqrt3 1 1} := rfl

private noncomputable def parityHomQSqrt3 : 𝓞 QSqrt3 →+* ZMod 2 where
  toFun α := ((ringOfIntegersQSqrt3Equiv α).re + (ringOfIntegersQSqrt3Equiv α).im : ZMod 2)
  map_one' := by simp only [map_one]; decide
  map_mul' x y := by
    obtain ⟨a₁, b₁, rfl⟩ := exists_mkIntSqrt3 x; obtain ⟨a₂, b₂, rfl⟩ := exists_mkIntSqrt3 y
    rw [mkIntSqrt3_mul]
    simp only [ringOfIntegersQSqrt3Equiv_mkIntSqrt3, Int.cast_add, Int.cast_mul]
    rw [show ((3 : ℤ) : ZMod 2) = 1 by decide]; ring
  map_zero' := by simp
  map_add' x y := by
    obtain ⟨a₁, b₁, rfl⟩ := exists_mkIntSqrt3 x; obtain ⟨a₂, b₂, rfl⟩ := exists_mkIntSqrt3 y
    rw [mkIntSqrt3_add]; simp only [ringOfIntegersQSqrt3Equiv_mkIntSqrt3, Int.cast_add]; ring
private lemma parityHomQSqrt3_mkIntSqrt3 (a b : ℤ) :
    parityHomQSqrt3 (mkIntSqrt3 a b) = ((a + b : ℤ) : ZMod 2) := by simp [parityHomQSqrt3]
private lemma parityHomQSqrt3_surjective : Function.Surjective parityHomQSqrt3 :=
  fun z ↦ ⟨z.val, (map_natCast parityHomQSqrt3 z.val).trans (ZMod.natCast_zmod_val z)⟩
private lemma ker_parityHomQSqrt3 : RingHom.ker parityHomQSqrt3 = idealOneAddSqrt3 := by
  ext α; obtain ⟨a, b, rfl⟩ := exists_mkIntSqrt3 α
  rw [RingHom.mem_ker, idealOneAddSqrt3_def, Ideal.mem_span_singleton, dvd_iff_exists_eq_mul_left,
    parityHomQSqrt3_mkIntSqrt3, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat,
    ← even_iff_two_dvd]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨mkIntSqrt3 (2 * b - k) (k - b), ?_⟩, fun ⟨q, hq⟩ ↦ ?_⟩
  · rw [mkIntSqrt3_mul, mkIntSqrt3_inj]; omega
  · obtain ⟨u, v, rfl⟩ := exists_mkIntSqrt3 q
    rw [mkIntSqrt3_mul, mkIntSqrt3_inj] at hq; exact ⟨u + 2 * v, by omega⟩

/-- $(1 + \sqrt{3})$ is a maximal ideal of $\mathcal{O}_{\mathbb{Q}(\sqrt{3})}$. -/
theorem isMaximal_idealOneAddSqrt3 : idealOneAddSqrt3.IsMaximal := by
  rw [← ker_parityHomQSqrt3]
  exact RingHom.ker_isMaximal_of_surjective parityHomQSqrt3 parityHomQSqrt3_surjective
instance isPrime_idealOneAddSqrt3 : idealOneAddSqrt3.IsPrime := isMaximal_idealOneAddSqrt3.isPrime
/-- $(1 + \sqrt{3})$ is the unique prime ideal of $\mathcal{O}_{\mathbb{Q}(\sqrt{3})}$ containing
$2$. -/
theorem unique_prime_two_mem_qSqrt3 :
    (2 : 𝓞 QSqrt3) ∈ idealOneAddSqrt3 ∧
      ∀ 𝔭 : Ideal (𝓞 QSqrt3), 𝔭.IsPrime → (2 : 𝓞 QSqrt3) ∈ 𝔭 → 𝔭 = idealOneAddSqrt3 := by
  have h2_eq : (2 : 𝓞 QSqrt3) = mkIntSqrt3 2 0 := (mkIntSqrt3_natCast 2).symm
  have h2_mem : (2 : 𝓞 QSqrt3) ∈ idealOneAddSqrt3 := by
    rw [h2_eq, idealOneAddSqrt3_def, Ideal.mem_span_singleton, dvd_iff_exists_eq_mul_left]
    exact ⟨mkIntSqrt3 (-1) 1, by rw [mkIntSqrt3_mul, mkIntSqrt3_inj]; omega⟩
  refine ⟨h2_mem, fun 𝔭 h𝔭 h2𝔭 ↦ ?_⟩
  have hsq : mkIntSqrt3 1 1 ^ 2 = (2 : 𝓞 QSqrt3) * mkIntSqrt3 2 1 := by
    rw [sq, mkIntSqrt3_mul, h2_eq, mkIntSqrt3_mul, mkIntSqrt3_inj]; omega
  have hgen_mem := h𝔭.mem_of_pow_mem 2 (hsq ▸ 𝔭.mul_mem_right (mkIntSqrt3 2 1) h2𝔭)
  exact (isMaximal_idealOneAddSqrt3.eq_of_le h𝔭.ne_top
    (by rwa [idealOneAddSqrt3_def, Ideal.span_singleton_le_iff_mem])).symm
/-- $a + b\sqrt{3} \in (1 + \sqrt{3})$ iff $a + b$ is even. -/
theorem mkIntSqrt3_mem_idealOneAddSqrt3_iff {a b : ℤ} :
    mkIntSqrt3 a b ∈ idealOneAddSqrt3 ↔ Even (a + b) := by
  rw [← ker_parityHomQSqrt3, RingHom.mem_ker, parityHomQSqrt3_mkIntSqrt3,
    ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat, even_iff_two_dvd]
/-- $a + b\sqrt{3} \notin (1 + \sqrt{3})$ iff $a + b$ is odd. -/
theorem mkIntSqrt3_notMem_idealOneAddSqrt3_iff {a b : ℤ} :
    mkIntSqrt3 a b ∉ idealOneAddSqrt3 ↔ Odd (a + b) := by
  rw [mkIntSqrt3_mem_idealOneAddSqrt3_iff, Int.not_even_iff_odd]

private lemma distinctChainPartCount_mkIntSqrt3 {a b : ℤ} (ha : 0 < a) :
    partCountSub (chainPartitions QSqrt3 ∩ partsInCountLe (totallyPosIntegers QSqrt3) 1)
        (mkIntSqrt3 a b) =
      (((enumChainLists a.toNat (0, 0) (a, b)).dedup).filter
        (fun l ↦ decide l.Nodup)).length := by
  classical
  rw [show chainPartitions QSqrt3 ∩ partsInCountLe (totallyPosIntegers QSqrt3) 1 =
    chainPartitions QSqrt3 ∩ {μ | μ ∈ partsInCountLe (totallyPosIntegers QSqrt3) 1} from rfl,
    partCountSub_chain_inter_eq_length_filter ha _ (fun l ↦ decide l.Nodup)]
  intro l _; rw [mem_partsInCountLe_iff_forall, decide_eq_true_eq]
  have hinj : Function.Injective (fun p : ℤ × ℤ ↦ mkIntSqrt3 p.1 p.2) :=
    fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by obtain ⟨rfl, rfl⟩ := mkIntSqrt3_inj.mp h; rfl
  refine ⟨fun ⟨_, hle⟩ ↦ (List.nodup_map_iff hinj).mp ?_, fun hnodup ↦ ⟨fun x hx ↦ ?_, fun x ↦ ?_⟩⟩
  · rw [← Multiset.coe_nodup, Multiset.nodup_iff_count_le_one]
    exact fun x ↦ by simpa [partMult_eq_count] using hle x
  · exact (⟨Multiset.ofList (l.map fun p ↦ mkIntSqrt3 p.1 p.2), _⟩ :
      Partition QSqrt3).parts_totallyPos x hx
  · rw [partMult_eq_count]
    exact Multiset.nodup_iff_count_le_one.mp
      (Multiset.coe_nodup.mpr ((List.nodup_map_iff hinj).mpr hnodup)) x
private lemma avoidingSetChainPartCount_mkIntSqrt3 {a b : ℤ} (ha : 0 < a)
    (S : Set (𝓞 QSqrt3)) (q : ℤ × ℤ → Bool)
    (hq : ∀ p : ℤ × ℤ, mkIntSqrt3 p.1 p.2 ∉ S ↔ q p = true) :
    partCountSub (chainPartitions QSqrt3 ∩ partsIn (totallyPosIntegers QSqrt3 \ S))
        (mkIntSqrt3 a b) =
      (((enumChainLists a.toNat (0, 0) (a, b)).dedup).filter (fun l ↦ l.all q)).length := by
  rw [show chainPartitions QSqrt3 ∩ partsIn (totallyPosIntegers QSqrt3 \ S) =
    chainPartitions QSqrt3 ∩ {μ | μ ∈ partsIn (totallyPosIntegers QSqrt3 \ S)} from rfl,
    partCountSub_chain_inter_eq_length_filter ha _ (fun l ↦ l.all q)]
  intro l hl
  have hfuel : (a, b).1 ≤ (a.toNat : ℤ) := by dsimp only; omega
  have hl_pos := ((mem_enumChainLists_iff hfuel).mp (List.mem_dedup.mp hl)).2.1
  rw [mem_partsIn, List.all_eq_true]
  refine ⟨fun h p hp ↦ (hq p).mp
      (h (mkIntSqrt3 p.1 p.2) (Multiset.mem_coe.mpr (List.mem_map_of_mem hp))).2,
    fun h x hx ↦ ?_⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hx)
  exact ⟨mkIntSqrt3_mem_totallyPosIntegers_iff.mpr (of_decide_eq_true (hl_pos p hp)),
    (hq p).mpr (h p hp)⟩
private lemma avoidingIdealChainPartCount_mkIntSqrt3 {a b : ℤ} (ha : 0 < a) :
    partCountSub (chainPartitions QSqrt3 ∩
        partsIn (totallyPosIntegers QSqrt3 \ (idealOneAddSqrt3 : Set (𝓞 QSqrt3))))
        (mkIntSqrt3 a b) =
      (((enumChainLists a.toNat (0, 0) (a, b)).dedup).filter
        (fun l ↦ l.all fun p ↦ decide (Odd (p.1 + p.2)))).length :=
  avoidingSetChainPartCount_mkIntSqrt3 ha _ (fun p ↦ decide (Odd (p.1 + p.2))) fun p ↦ by
    rw [SetLike.mem_coe, mkIntSqrt3_notMem_idealOneAddSqrt3_iff, decide_eq_true_eq]

/-- Distinct-part chain partition count of $\delta_4 = 7 + 2\sqrt{3}$ is $4$. -/
theorem distinctChainPartCount_delta4 :
    partCountSub (chainPartitions QSqrt3 ∩ partsInCountLe (totallyPosIntegers QSqrt3) 1) delta4 =
      4 := by rw [delta4_def, distinctChainPartCount_mkIntSqrt3 (by omega)]; decide
/-- $(1 + \sqrt{3})$-avoiding chain partition count of $\delta_4 = 7 + 2\sqrt{3}$ is $2$. -/
theorem avoidingIdealChainPartCount_delta4 :
    partCountSub (chainPartitions QSqrt3 ∩
        partsIn (totallyPosIntegers QSqrt3 \ (idealOneAddSqrt3 : Set (𝓞 QSqrt3)))) delta4 =
      2 := by rw [delta4_def, avoidingIdealChainPartCount_mkIntSqrt3 (by omega)]; decide
/-- Distinct-part ($4$) and $(1 + \sqrt{3})$-avoiding ($2$) chain partition counts differ at
$\delta_4 = 7 + 2\sqrt{3}$. -/
theorem distinct_ne_avoiding_idealOneAddSqrt3_delta4 :
    partCountSub (chainPartitions QSqrt3 ∩ partsInCountLe (totallyPosIntegers QSqrt3) 1) delta4 ≠
      partCountSub (chainPartitions QSqrt3 ∩
        partsIn (totallyPosIntegers QSqrt3 \ (idealOneAddSqrt3 : Set (𝓞 QSqrt3)))) delta4 := by
  rw [distinctChainPartCount_delta4, avoidingIdealChainPartCount_delta4]; decide
/-- Distinct-part ($4$) and $(2)$-avoiding ($5$) chain partition counts differ at $\delta_4$. -/
theorem distinct_ne_avoiding_two_delta4 :
    partCountSub (chainPartitions QSqrt3 ∩ partsInCountLe (totallyPosIntegers QSqrt3) 1) delta4 ≠
      partCountSub (chainPartitions QSqrt3 ∩
        partsIn (totallyPosIntegers QSqrt3 \ (Ideal.span {(2 : 𝓞 QSqrt3)} : Set (𝓞 QSqrt3))))
        delta4 := by
  have h2_eq : (2 : 𝓞 QSqrt3) = mkIntSqrt3 2 0 := (mkIntSqrt3_natCast 2).symm
  have h2_cnt : partCountSub (chainPartitions QSqrt3 ∩
      partsIn (totallyPosIntegers QSqrt3 \ (Ideal.span {(2 : 𝓞 QSqrt3)} : Set (𝓞 QSqrt3))))
      delta4 = 5 := by
    rw [delta4_def, avoidingSetChainPartCount_mkIntSqrt3 (by omega) _
      (fun p ↦ decide (¬ (2 ∣ p.1 ∧ 2 ∣ p.2))) fun p ↦ by
        rw [SetLike.mem_coe, Ideal.mem_span_singleton, dvd_iff_exists_eq_mul_left, h2_eq,
          decide_eq_true_eq]
        refine not_congr ⟨fun ⟨q, hq⟩ ↦ ?_, fun ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ ↦ ⟨mkIntSqrt3 k₁ k₂, ?_⟩⟩
        · obtain ⟨q₁, q₂, rfl⟩ := exists_mkIntSqrt3 q
          rw [mkIntSqrt3_mul, mkIntSqrt3_inj] at hq; exact ⟨⟨q₁, by omega⟩, ⟨q₂, by omega⟩⟩
        · rw [mkIntSqrt3_mul, mkIntSqrt3_inj]; omega]; decide
  rw [distinctChainPartCount_delta4, h2_cnt]; decide

/-- The benchmark element $\delta_5 = 9 + 2\sqrt{3} \in \mathcal{O}_{\mathbb{Q}(\sqrt{3})}$. -/
noncomputable def delta5 : 𝓞 QSqrt3 := mkIntSqrt3 9 2
theorem delta5_def : delta5 = mkIntSqrt3 9 2 := rfl
/-- $\delta_5 = 9 + 2\sqrt{3} \in \mathcal{O}_{\mathbb{Q}(\sqrt{3})}^+$. -/
theorem delta5_mem_totallyPosIntegers : delta5 ∈ totallyPosIntegers QSqrt3 := by
  rw [delta5_def, mkIntSqrt3_mem_totallyPosIntegers_iff]; omega
/-- Total chain partition count $p(\succeq, 9 + 2\sqrt{3}) = 15$. -/
theorem chainPartCount_delta5 : chainPartCount QSqrt3 delta5 = 15 := by
  rw [delta5_def, chainPartCount_mkIntSqrt3 (by omega)]; decide
/-- Distinct-part chain partition count of $\delta_5 = 9 + 2\sqrt{3}$ is $8$. -/
theorem distinctChainPartCount_delta5 :
    partCountSub (chainPartitions QSqrt3 ∩ partsInCountLe (totallyPosIntegers QSqrt3) 1) delta5 =
      8 := by rw [delta5_def, distinctChainPartCount_mkIntSqrt3 (by omega)]; decide
/-- $(1 + \sqrt{3})$-avoiding chain partition count of $\delta_5 = 9 + 2\sqrt{3}$ is $5$. -/
theorem avoidingIdealChainPartCount_delta5 :
    partCountSub (chainPartitions QSqrt3 ∩
        partsIn (totallyPosIntegers QSqrt3 \ (idealOneAddSqrt3 : Set (𝓞 QSqrt3)))) delta5 =
      5 := by rw [delta5_def, avoidingIdealChainPartCount_mkIntSqrt3 (by omega)]; decide
/-- Distinct-part ($8$) and $(1 + \sqrt{3})$-avoiding ($5$) chain partition counts differ at
$\delta_5 = 9 + 2\sqrt{3}$, confirming Euler's identity fails on chain partitions. -/
theorem distinct_ne_avoiding_idealOneAddSqrt3_delta5 :
    partCountSub (chainPartitions QSqrt3 ∩ partsInCountLe (totallyPosIntegers QSqrt3) 1) delta5 ≠
      partCountSub (chainPartitions QSqrt3 ∩
        partsIn (totallyPosIntegers QSqrt3 \ (idealOneAddSqrt3 : Set (𝓞 QSqrt3)))) delta5 := by
  rw [distinctChainPartCount_delta5, avoidingIdealChainPartCount_delta5]; decide

end Papers.arxiv_2311_18515

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Gaitanas, "On subset sums of
   $\mathbb{Z}_n^{\times}$ which are equally distributed modulo $n$", arXiv:2304.14141 (v1),
   https://arxiv.org/abs/2304.14141, DOI: https://doi.org/10.1007/s00013-023-01853-2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_2304_14141.Defs

/-!
# Preliminary Theorem on $\mathbb{Z}_n^{\times}$ and Polynomial Criteria for Equidistribution

This module formalizes Section 1.1 (Theorem 1.1) and the first part of Section 2
(Theorem 2.1, parts `\label{part1}`) of
`arXiv:2304.14141v1`:

1. **Disjoint union and coset equidistribution**: adding two multisets in `ZMod n` whose non-empty
   subset sums are equally distributed modulo `n` yields a multiset whose non-empty subset sums are
   equally distributed modulo `n` (`isZModEquidistributed_add`), and for odd `n`, each coset
   $B(b) = \{b \cdot 2^j \pmod n : 0 \le j < r\}$ of
   $\langle 2 \rangle \le (\mathbb{Z}/n\mathbb{Z})^{\times}$ has non-empty subset sums coinciding
   with $\{b \cdot x \pmod n : 1 \le x \le 2^r - 1\}$ via binary representation
   (`nonemptyMultisetSubsetSums_cosetPowTwoFinset`) and is equally distributed modulo
   `n` (`isFinsetEquidistributedMod_cosetPowTwoFinset`).
2. **Theorem 1.1** (`nonemptySubsetSums_units_equidistributed`,
   `zmodSubsetSumCount_units_eq`): for any odd natural number `n`, the non-empty subset sums of
   $\mathbb{Z}_n^{\times}$ are equally distributed modulo `n`, and every residue class in `ZMod n`
   appears $(2^{\varphi(n)} - 1) / n$ times.
3. **Theorem 2.1** (`exists_poly_subsetSumGeneratingPoly_eq`,
   `two_pow_card_modEq_one_of_isEquidistributedMod`, `odd_of_isEquidistributedMod`,
   `orderOfTwoMod_dvd_card_of_isEquidistributedMod`, `sum_modEq_zero_of_isEquidistributedMod`,
   `theorem_2_1`): for a multiset $A$ of natural numbers with $|A| = k$ whose non-empty subset sums
   are equally distributed modulo $n \ge 3$,
   - $\prod_{a \in A} (1 + x^a) = 1 + R(x) \cdot \frac{x^n - 1}{x - 1}$ for some
     $R(x) \in \mathbb{Z}[x]$;
   - $2^k \equiv 1 \pmod n$, so $r \mid k$ (where $r$ is the multiplicative order
     of $2 \pmod n$) and $n$ is odd whenever $A \ne \emptyset$;
   - $\sum_{a \in A} a \equiv 0 \pmod n$, proved by differentiating the generating
     polynomial identity at $x = 1$.

## Main declarations

- `Papers.arxiv_2304_14141.isZModEquidistributed_add`
- `Papers.arxiv_2304_14141.cosetPowTwoFinset`
- `Papers.arxiv_2304_14141.isFinsetEquidistributedMod_cosetPowTwoFinset`
- `Papers.arxiv_2304_14141.nonemptySubsetSums_units_equidistributed`
- `Papers.arxiv_2304_14141.zmodSubsetSumCount_units_eq`
- `Papers.arxiv_2304_14141.geomSumPoly`
- `Papers.arxiv_2304_14141.subsetSumGeneratingPoly`
- `Papers.arxiv_2304_14141.exists_poly_subsetSumGeneratingPoly_eq`
- `Papers.arxiv_2304_14141.two_pow_card_modEq_one_of_isEquidistributedMod`
- `Papers.arxiv_2304_14141.odd_of_isEquidistributedMod`
- `Papers.arxiv_2304_14141.orderOfTwoMod_dvd_card_of_isEquidistributedMod`
- `Papers.arxiv_2304_14141.sum_modEq_zero_of_isEquidistributedMod`
- `Papers.arxiv_2304_14141.sum_eq_zero_of_isZModEquidistributed`
- `Papers.arxiv_2304_14141.theorem_2_1`

## Source correspondence

- `main.tex` (`arXiv:2304.14141v1`):
  - Lines 72–79 (Theorem 1.1): `cosetPowTwoFinset`,
    `cosetPowTwoFinset_eq_or_disjoint`, `nonemptyMultisetSubsetSums_cosetPowTwoFinset`,
    `isFinsetEquidistributedMod_cosetPowTwoFinset`, `isZModEquidistributed_add`,
    `nonemptySubsetSums_units_equidistributed`, `zmodSubsetSumCount_units_eq`.
  - Lines 84–96 (Theorem 2.1, parts `\label{part1}`): `geomSumPoly`, `subsetSumGeneratingPoly`,
    `exists_poly_subsetSumGeneratingPoly_eq`, `two_pow_card_modEq_one_of_isEquidistributedMod`,
    `odd_of_isEquidistributedMod`, `orderOfTwoMod_dvd_card_of_isEquidistributedMod`,
    `sum_modEq_zero_of_isEquidistributedMod`, `sum_eq_zero_of_isZModEquidistributed`,
    `theorem_2_1`.
-/

public section

open scoped BigOperators
open Polynomial

namespace Papers.arxiv_2304_14141

/-! ### 1. Subset Sum Decomposition and Additivity of Equidistribution -/

section SubsetSumAdditivity

variable {M : Type*} [AddCommMonoid M]

@[simp, grind =]
theorem multisetSubsetSums_zero :
    multisetSubsetSums (0 : Multiset M) = {0} := by
  simp [multisetSubsetSums_def]

theorem multisetSubsetSums_cons (a : M) (A : Multiset M) :
    multisetSubsetSums (a ::ₘ A) =
      multisetSubsetSums A + (multisetSubsetSums A).map (a + ·) := by
  rw [multisetSubsetSums_def, Multiset.powerset_cons, Multiset.map_add, Multiset.map_map,
    multisetSubsetSums_def, Multiset.map_map]
  congr 2
  ext B
  simp

theorem multisetSubsetSums_add (A₁ A₂ : Multiset M) :
    multisetSubsetSums (A₁ + A₂) =
      (multisetSubsetSums A₂).bind (fun s₂ ↦ (multisetSubsetSums A₁).map (· + s₂)) := by
  induction A₂ using Multiset.induction_on with
  | empty =>
    simp
  | cons a A₂ ih =>
    rw [Multiset.add_cons, multisetSubsetSums_cons, multisetSubsetSums_cons, ih,
      Multiset.add_bind, Multiset.bind_map]
    congr 1
    rw [Multiset.map_bind]
    refine Multiset.bind_congr fun s₂ _ ↦ ?_
    rw [Multiset.map_map]
    congr 1
    ext s₁
    simp [add_left_comm]

theorem nonemptyMultisetSubsetSums_add [DecidableEq M] (A₁ A₂ : Multiset M) :
    nonemptyMultisetSubsetSums (A₁ + A₂) =
      nonemptyMultisetSubsetSums A₂ +
        (multisetSubsetSums A₂).bind (fun s₂ ↦ (nonemptyMultisetSubsetSums A₁).map (· + s₂)) := by
  rw [← Multiset.cons_inj_right (0 : M)]
  rw [zero_add_nonemptyMultisetSubsetSums, ← Multiset.cons_add,
    zero_add_nonemptyMultisetSubsetSums]
  rw [multisetSubsetSums_add]
  have h : ∀ S : Multiset M,
      S + S.bind (fun s₂ ↦ (nonemptyMultisetSubsetSums A₁).map (· + s₂)) =
        S.bind (fun s₂ ↦ (multisetSubsetSums A₁).map (· + s₂)) := by
    intro S
    induction S using Multiset.induction_on with
    | empty => simp
    | cons s S ih =>
      rw [Multiset.cons_bind, Multiset.cons_bind, ← ih, ← zero_add_nonemptyMultisetSubsetSums A₁,
        Multiset.map_cons, zero_add, Multiset.cons_add, Multiset.cons_add]
      congr 1
      ac_rfl
  exact (h (multisetSubsetSums A₂)).symm

private lemma count_map_add_right {G : Type*} [AddGroup G] [DecidableEq G]
    (S : Multiset G) (a m : G) :
    (S.map (· + a)).count m = S.count (m - a) := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons x S ih =>
    rw [Multiset.map_cons, Multiset.count_cons, Multiset.count_cons, ih]
    simp [sub_eq_iff_eq_add]

private lemma count_bind_eq_sum_map {α : Type*} [DecidableEq α] {β : Type*}
    (S : Multiset β) (f : β → Multiset α) (m : α) :
    (S.bind f).count m = (S.map (fun b ↦ (f b).count m)).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons b S ih =>
    rw [Multiset.cons_bind, Multiset.count_add, ih, Multiset.map_cons, Multiset.sum_cons]

theorem zmodSubsetSumCount_add (n : ℕ) (A₁ A₂ : Multiset (ZMod n)) (m : ZMod n) :
    zmodSubsetSumCount n (A₁ + A₂) m =
      zmodSubsetSumCount n A₂ m +
        ((multisetSubsetSums A₂).map (fun s₂ ↦ zmodSubsetSumCount n A₁ (m - s₂))).sum := by
  rw [zmodSubsetSumCount_def, nonemptyMultisetSubsetSums_add, Multiset.count_add,
    ← zmodSubsetSumCount_def, count_bind_eq_sum_map]
  congr 1
  congr 1
  refine Multiset.map_congr rfl fun s₂ _ ↦ ?_
  rw [count_map_add_right, zmodSubsetSumCount_def]

/-- If `A₁` and `A₂` both have non-empty subset sums equally distributed modulo `n`, then their
multiset sum `A₁ + A₂` also has non-empty subset sums equally distributed modulo `n`
(`main.tex:77`). -/
theorem isZModEquidistributed_add {n : ℕ} {A₁ A₂ : Multiset (ZMod n)}
    (h₁ : IsZModEquidistributed n A₁) (h₂ : IsZModEquidistributed n A₂) :
    IsZModEquidistributed n (A₁ + A₂) := by
  rw [isZModEquidistributed_iff] at h₁ h₂ ⊢
  intro m₁ m₂
  rw [zmodSubsetSumCount_add, zmodSubsetSumCount_add, h₂ m₁ m₂]
  congr 1
  congr 1
  refine Multiset.map_congr rfl fun s₂ _ ↦ ?_
  exact h₁ (m₁ - s₂) (m₂ - s₂)

theorem isFinsetEquidistributedMod_disjoint_union {n : ℕ} {S₁ S₂ : Finset (ZMod n)}
    (hdisj : Disjoint S₁ S₂)
    (h₁ : IsFinsetEquidistributedMod n S₁) (h₂ : IsFinsetEquidistributedMod n S₂) :
    IsFinsetEquidistributedMod n (S₁ ∪ S₂) := by
  rw [isFinsetEquidistributedMod_iff] at h₁ h₂ ⊢
  have hval : (S₁ ∪ S₂).val = S₁.val + S₂.val := by
    rw [← Finset.disjUnion_eq_union S₁ S₂ hdisj, Finset.disjUnion_val]
  rw [hval]
  exact isZModEquidistributed_add h₁ h₂

end SubsetSumAdditivity

/-! ### 2. Section 1.1: Proof of Theorem 1.1 -/

section Theorem1_1

/-- Binary representation identity (`main.tex:77`): the subset sums of
$\{2^0, 2^1, \dots, 2^{r-1}\}$ are precisely $\{0, 1, \dots, 2^r - 1\}$ with multiplicity $1$. -/
private lemma count_range_val (n x : ℕ) :
    (Finset.range n).val.count x = if x < n then 1 else 0 := by
  by_cases hx : x < n
  · have hmem : x ∈ (Finset.range n).val := Finset.mem_val.mpr (Finset.mem_range.mpr hx)
    rw [Multiset.count_eq_one_of_mem (Finset.range n).nodup hmem]
    simp [hx]
  · have hnotMem : x ∉ (Finset.range n).val := by
      rw [Finset.mem_val, Finset.mem_range]
      exact hx
    rw [Multiset.count_eq_zero.mpr hnotMem]
    simp [hx]

private lemma multisetSubsetSums_range_two_pow (r : ℕ) :
    multisetSubsetSums ((Finset.range r).val.map (fun j : ℕ ↦ 2 ^ j)) =
      (Finset.range (2 ^ r)).val := by
  induction r with
  | zero =>
    simp
  | succ r ih =>
    rw [Finset.range_add_one, Finset.insert_val_of_notMem Finset.notMem_range_self,
      Multiset.map_cons, multisetSubsetSums_cons, ih]
    refine Multiset.ext.mpr fun x ↦ ?_
    rw [Multiset.count_add, count_range_val]
    have hmap :
        ((Finset.range (2 ^ r)).val.map (2 ^ r + ·)).count x =
          if 2 ^ r ≤ x ∧ x < 2 ^ (r + 1) then 1 else 0 := by
      by_cases hle : 2 ^ r ≤ x
      · obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hle
        rw [Multiset.count_map_eq_count' (fun z ↦ 2 ^ r + z) _
          (fun _ _ h ↦ Nat.add_left_cancel h), count_range_val]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso
          exact h2 ⟨Nat.le_add_right _ _, by rw [Nat.pow_succ]; omega⟩
        · exfalso
          rcases h2 with ⟨_, hlt⟩
          rw [Nat.pow_succ] at hlt
          omega
        · rfl
      · have hnotMem : x ∉ (Finset.range (2 ^ r)).val.map (2 ^ r + ·) := by
          rw [Multiset.mem_map]
          rintro ⟨y, _, rfl⟩
          exact hle (Nat.le_add_right _ _)
        rw [Multiset.count_eq_zero.mpr hnotMem]
        simp [hle]
    rw [hmap, count_range_val]
    have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by rw [Nat.pow_succ]; ring
    split_ifs <;> omega

private lemma nonemptyMultisetSubsetSums_range_two_pow {r : ℕ} (hr : 0 < r) :
    nonemptyMultisetSubsetSums ((Finset.range r).val.map (fun j : ℕ ↦ 2 ^ j)) =
      (Finset.Ico 1 (2 ^ r)).val := by
  rw [← Multiset.cons_inj_right (0 : ℕ), zero_add_nonemptyMultisetSubsetSums,
    multisetSubsetSums_range_two_pow]
  have h1 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have hEq : insert 0 (Finset.Ico 1 (2 ^ r)) = Finset.range (2 ^ r) := by
    ext x
    rw [Finset.mem_insert, Finset.mem_Ico, Finset.mem_range]
    have : 2 ^ r ≠ 1 := by
      have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
      omega
    omega
  have hnotMem : (0 : ℕ) ∉ Finset.Ico 1 (2 ^ r) := by simp
  rw [← hEq, Finset.insert_val_of_notMem hnotMem]

/-- The coset block $B(b) = \{b \cdot 2^{j} \pmod n : 0 \le j < r\} \subseteq \mathbb{Z}_n^{\times}$
from the proof of Theorem 1.1 (`main.tex:75`). -/
noncomputable def cosetPowTwoFinset (n : ℕ) (b : ZMod n) : Finset (ZMod n) :=
  (Finset.range (orderOfTwoMod n)).image (fun j : ℕ ↦ b * (2 : ZMod n) ^ j)

lemma cosetPowTwoFinset_def (n : ℕ) (b : ZMod n) :
    cosetPowTwoFinset n b =
      (Finset.range (orderOfTwoMod n)).image (fun j : ℕ ↦ b * (2 : ZMod n) ^ j) := by rfl

private lemma injOn_mul_two_pow {n : ℕ} {b : ZMod n} (hb : IsUnit b) :
    Set.InjOn (fun j : ℕ ↦ b * (2 : ZMod n) ^ j) (Finset.range (orderOfTwoMod n)) := by
  intro i hi j hj hij
  rw [Finset.mem_coe, Finset.mem_range, orderOfTwoMod_def] at hi hj
  have hpow : (2 : ZMod n) ^ i = (2 : ZMod n) ^ j := hb.mul_left_cancel hij
  exact pow_injOn_Iio_orderOf hi hj hpow

theorem cosetPowTwoFinset_val {n : ℕ} {b : ZMod n} (hb : IsUnit b) :
    (cosetPowTwoFinset n b).val =
      (Finset.range (orderOfTwoMod n)).val.map (fun j : ℕ ↦ b * (2 : ZMod n) ^ j) := by
  rw [cosetPowTwoFinset_def, Finset.image_val_of_injOn (injOn_mul_two_pow hb)]

@[simp, grind =]
theorem card_cosetPowTwoFinset {n : ℕ} {b : ZMod n} (hb : IsUnit b) :
    (cosetPowTwoFinset n b).card = orderOfTwoMod n := by
  rw [Finset.card_def, cosetPowTwoFinset_val hb, Multiset.card_map, Finset.card_val,
    Finset.card_range]

theorem self_mem_cosetPowTwoFinset {n : ℕ} (hn : Odd n) (b : ZMod n) :
    b ∈ cosetPowTwoFinset n b := by
  rw [cosetPowTwoFinset_def, Finset.mem_image]
  exact ⟨0, Finset.mem_range.mpr (orderOfTwoMod_pos hn), by simp⟩

theorem cosetPowTwoFinset_subset_units {n : ℕ} (hn : Odd n) [NeZero n]
    {b : ZMod n} (hb : IsUnit b) :
    cosetPowTwoFinset n b ⊆ zmodUnitsFinset n := by
  intro x hx
  rw [cosetPowTwoFinset_def, Finset.mem_image] at hx
  rcases hx with ⟨j, _, rfl⟩
  rw [mem_zmodUnitsFinset_iff]
  have h2 : IsUnit (2 : ZMod n) := by
    rw [← coe_unitTwoMod n hn]
    exact (unitTwoMod n hn).isUnit
  exact hb.mul (h2.pow j)

theorem mul_two_mem_cosetPowTwoFinset_iff {n : ℕ} (hn : Odd n) (b x : ZMod n) :
    x * (2 : ZMod n) ∈ cosetPowTwoFinset n b ↔ x ∈ cosetPowTwoFinset n b := by
  have hr : 0 < orderOfTwoMod n := orderOfTwoMod_pos hn
  have h2 : IsUnit (2 : ZMod n) := by
    rw [← coe_unitTwoMod n hn]
    exact (unitTwoMod n hn).isUnit
  constructor
  · intro hx
    rw [cosetPowTwoFinset_def, Finset.mem_image] at hx ⊢
    rcases hx with ⟨j, hj, hjEq⟩
    rw [Finset.mem_range] at hj
    by_cases hj0 : j = 0
    · refine ⟨orderOfTwoMod n - 1, Finset.mem_range.mpr (Nat.sub_lt hr Nat.one_pos), ?_⟩
      apply h2.mul_right_cancel
      rw [← hjEq, hj0, pow_zero, mul_one, mul_assoc, ← pow_succ, Nat.sub_add_cancel hr,
        two_pow_orderOfTwoMod_eq_one, mul_one]
    · refine ⟨j - 1, Finset.mem_range.mpr (by omega), ?_⟩
      apply h2.mul_right_cancel
      rw [← hjEq, mul_assoc, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)]
  · intro hx
    rw [cosetPowTwoFinset_def, Finset.mem_image] at hx ⊢
    rcases hx with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj
    by_cases hlast : j + 1 = orderOfTwoMod n
    · refine ⟨0, Finset.mem_range.mpr hr, ?_⟩
      rw [pow_zero, mul_one, mul_assoc, ← pow_succ, hlast, two_pow_orderOfTwoMod_eq_one, mul_one]
    · refine ⟨j + 1, Finset.mem_range.mpr (by omega), ?_⟩
      rw [mul_assoc, ← pow_succ]

/-- Two cosets $B(b_1)$ and $B(b_2)$ of $\langle 2 \rangle \le (\mathbb{Z}/n\mathbb{Z})^{\times}$
are either equal or disjoint (`main.tex:76`). -/
theorem cosetPowTwoFinset_eq_or_disjoint {n : ℕ} (hn : Odd n) (b₁ b₂ : ZMod n) :
    cosetPowTwoFinset n b₁ = cosetPowTwoFinset n b₂ ∨
      Disjoint (cosetPowTwoFinset n b₁) (cosetPowTwoFinset n b₂) := by
  by_cases hdisj : Disjoint (cosetPowTwoFinset n b₁) (cosetPowTwoFinset n b₂)
  · exact Or.inr hdisj
  · left
    rw [Finset.not_disjoint_iff] at hdisj
    rcases hdisj with ⟨x, hx1, hx2⟩
    have hclosed : ∀ b y : ZMod n, y ∈ cosetPowTwoFinset n b →
        ∀ k : ℕ, y * (2 : ZMod n) ^ k ∈ cosetPowTwoFinset n b := by
      intro b y hy k
      induction k with
      | zero => simpa using hy
      | succ k ih =>
        rw [pow_succ, ← mul_assoc]
        exact (mul_two_mem_cosetPowTwoFinset_iff hn b _).mpr ih
    have hsub : ∀ a b : ZMod n, x ∈ cosetPowTwoFinset n a → x ∈ cosetPowTwoFinset n b →
        cosetPowTwoFinset n a ⊆ cosetPowTwoFinset n b := by
      intro a b hxa hxb z hz
      rw [cosetPowTwoFinset_def, Finset.mem_image] at hxa hz
      rcases hxa with ⟨i, hi, rfl⟩
      rcases hz with ⟨j, _, rfl⟩
      rw [Finset.mem_range] at hi
      have h1 : a * (2 : ZMod n) ^ i * (2 : ZMod n) ^ (orderOfTwoMod n - i) = a := by
        rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_lt hi),
          two_pow_orderOfTwoMod_eq_one, mul_one]
      have ha : a ∈ cosetPowTwoFinset n b := by
        rw [← h1]
        exact hclosed b _ hxb (orderOfTwoMod n - i)
      exact hclosed b a ha j
    exact Finset.Subset.antisymm (hsub b₁ b₂ hx1 hx2) (hsub b₂ b₁ hx2 hx1)

/-- The non-empty subset sums of $B(b)$ produce the multiset
$X(b) = \{b \cdot x \pmod n : 1 \le x \le 2^r - 1\}$ (`main.tex:77`). -/
theorem nonemptyMultisetSubsetSums_cosetPowTwoFinset {n : ℕ} (hn : Odd n)
    {b : ZMod n} (hb : IsUnit b) :
    nonemptyMultisetSubsetSums (cosetPowTwoFinset n b).val =
      (Finset.Ico 1 (2 ^ orderOfTwoMod n)).val.map (fun x : ℕ ↦ b * (x : ZMod n)) := by
  let f : ℕ →+ ZMod n :=
    { toFun := fun x : ℕ ↦ b * (x : ZMod n)
      map_zero' := by simp
      map_add' := fun x y ↦ by push_cast; ring }
  have hval : (cosetPowTwoFinset n b).val =
      ((Finset.range (orderOfTwoMod n)).val.map (fun j : ℕ ↦ 2 ^ j)).map f := by
    rw [cosetPowTwoFinset_val hb, Multiset.map_map]
    congr 1
    ext j
    simp [f]
  rw [hval, ← map_nonemptyMultisetSubsetSums f,
    nonemptyMultisetSubsetSums_range_two_pow (orderOfTwoMod_pos hn)]
  rfl

private lemma count_range_map_natCast (n : ℕ) [NeZero n] (a : ℕ) (m : ZMod n) :
    ((Finset.range n).val.map (fun j : ℕ ↦ ((a + j : ℕ) : ZMod n))).count m = 1 := by
  let r : ℕ := (m - (a : ZMod n)).val
  have hr_lt : r < n := ZMod.val_lt (m - (a : ZMod n))
  have hr_eq : ((a + r : ℕ) : ZMod n) = m := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, add_sub_cancel]
  have hnodup : ((Finset.range n).val.map (fun j : ℕ ↦ ((a + j : ℕ) : ZMod n))).Nodup := by
    refine (Finset.range n).nodup.map_on ?_
    intro i hi j hj hij
    rw [Finset.mem_val, Finset.mem_range] at hi hj
    rw [Nat.cast_add, Nat.cast_add, add_right_inj] at hij
    have hval := congrArg ZMod.val hij
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hval
    exact hval
  have hmem : m ∈ (Finset.range n).val.map (fun j : ℕ ↦ ((a + j : ℕ) : ZMod n)) := by
    rw [Multiset.mem_map]
    exact ⟨r, Finset.mem_range.mpr hr_lt, hr_eq⟩
  exact Multiset.count_eq_one_of_mem hnodup hmem

private lemma count_Ico_mul_map_natCast (n : ℕ) [NeZero n] (k : ℕ) (m : ZMod n) :
    ((Finset.Ico 1 (k * n + 1)).val.map (Nat.cast : ℕ → ZMod n)).count m = k := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hsplit : Finset.Ico 1 ((k + 1) * n + 1) =
        Finset.Ico 1 (k * n + 1) ∪ Finset.Ico (k * n + 1) ((k + 1) * n + 1) := by
      rw [add_mul, one_mul, add_right_comm (k * n) n 1]
      exact (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
    have hdisj : Disjoint (Finset.Ico 1 (k * n + 1))
        (Finset.Ico (k * n + 1) ((k + 1) * n + 1)) := by
      rw [Finset.disjoint_iff_ne]
      intro x hx y hy
      rw [Finset.mem_Ico] at hx hy
      omega
    have hval : (Finset.Ico 1 (k * n + 1) ∪
          Finset.Ico (k * n + 1) ((k + 1) * n + 1)).val =
        (Finset.Ico 1 (k * n + 1)).val +
          (Finset.Ico (k * n + 1) ((k + 1) * n + 1)).val := by
      rw [← Finset.disjUnion_eq_union _ _ hdisj, Finset.disjUnion_val]
    rw [hsplit, hval, Multiset.map_add, Multiset.count_add, ih]
    have hIco : (Finset.Ico (k * n + 1) ((k + 1) * n + 1)).val =
        (Finset.range n).val.map (fun j : ℕ ↦ (k * n + 1) + j) := by
      have hmul : (k + 1) * n = k * n + n := add_one_mul k n
      refine Multiset.ext.mpr fun x ↦ ?_
      by_cases hx : k * n + 1 ≤ x ∧ x < (k + 1) * n + 1
      · have hmem1 : x ∈ (Finset.Ico (k * n + 1) ((k + 1) * n + 1)).val :=
          Finset.mem_val.mpr (Finset.mem_Ico.mpr hx)
        rw [Multiset.count_eq_one_of_mem (Finset.Ico _ _).nodup hmem1]
        obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le hx.1
        rw [Multiset.count_map_eq_count' (fun j : ℕ ↦ (k * n + 1) + j) _
          (fun _ _ h ↦ Nat.add_left_cancel h), count_range_val]
        have hy : y < n := by omega
        simp [hy]
      · have hnotMem1 : x ∉ (Finset.Ico (k * n + 1) ((k + 1) * n + 1)).val := by
          rw [Finset.mem_val, Finset.mem_Ico]
          exact hx
        have hnotMem2 : x ∉ (Finset.range n).val.map (fun j : ℕ ↦ (k * n + 1) + j) := by
          rw [Multiset.mem_map]
          rintro ⟨j, hj, rfl⟩
          rw [Finset.mem_val, Finset.mem_range] at hj
          exact hx ⟨Nat.le_add_right _ _, by omega⟩
        rw [Multiset.count_eq_zero.mpr hnotMem1, Multiset.count_eq_zero.mpr hnotMem2]
    rw [hIco, Multiset.map_map]
    have h1 := count_range_map_natCast n (k * n + 1) m
    exact congrArg (k + ·) h1

/-- Each coset $B(b) = \{b \cdot 2^j \pmod n : 0 \le j < r\}$ has non-empty subset sums equally
distributed modulo `n`, with every residue class appearing $(2^r - 1)/n$ times (`main.tex:77`). -/
theorem zmodSubsetSumCount_cosetPowTwoFinset {n : ℕ} (hn : Odd n)
    {b : ZMod n} (hb : IsUnit b) (m : ZMod n) :
    zmodSubsetSumCount n (cosetPowTwoFinset n b).val m = (2 ^ orderOfTwoMod n - 1) / n := by
  have : NeZero n := ⟨by rintro rfl; exact Nat.not_odd_zero hn⟩
  rw [zmodSubsetSumCount_def, nonemptyMultisetSubsetSums_cosetPowTwoFinset hn hb]
  have h1 : 1 ≤ 2 ^ orderOfTwoMod n := Nat.one_le_two_pow
  have hdvd : n ∣ 2 ^ orderOfTwoMod n - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_two, Nat.cast_one,
      two_pow_orderOfTwoMod_eq_one, sub_self]
  let k := (2 ^ orderOfTwoMod n - 1) / n
  have h2pow : 2 ^ orderOfTwoMod n = k * n + 1 := by
    have hk : k * n = 2 ^ orderOfTwoMod n - 1 := Nat.div_mul_cancel hdvd
    omega
  conv_lhs => rw [h2pow]
  rcases hb with ⟨u, rfl⟩
  have hmap :
      (Finset.Ico 1 (k * n + 1)).val.map (fun x : ℕ ↦ (u : ZMod n) * (x : ZMod n)) =
        ((Finset.Ico 1 (k * n + 1)).val.map (Nat.cast : ℕ → ZMod n)).map
          (fun z : ZMod n ↦ (u : ZMod n) * z) := by
    rw [Multiset.map_map]
    rfl
  rw [hmap]
  have htarget : m = (u : ZMod n) * ((↑u⁻¹ : ZMod n) * m) := by simp
  conv_lhs => rw [htarget]
  rw [Multiset.count_map_eq_count' (fun z : ZMod n ↦ (u : ZMod n) * z) _
    (fun _ _ h ↦ u.isUnit.mul_left_cancel h)]
  exact count_Ico_mul_map_natCast n k ((↑u⁻¹ : ZMod n) * m)

theorem isFinsetEquidistributedMod_cosetPowTwoFinset {n : ℕ} (hn : Odd n)
    {b : ZMod n} (hb : IsUnit b) :
    IsFinsetEquidistributedMod n (cosetPowTwoFinset n b) := by
  rw [isFinsetEquidistributedMod_iff, isZModEquidistributed_iff]
  intro m₁ m₂
  rw [zmodSubsetSumCount_cosetPowTwoFinset hn hb m₁,
    zmodSubsetSumCount_cosetPowTwoFinset hn hb m₂]

private lemma isFinsetEquidistributedMod_of_mul_two_closed {n : ℕ} (hn : Odd n) :
    ∀ c : ℕ, ∀ S : Finset (ZMod n), S.card = c →
      (∀ x ∈ S, IsUnit x) → (∀ x ∈ S, x * (2 : ZMod n) ∈ S) →
      IsFinsetEquidistributedMod n S := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
    intro S hcard hunits hclosed
    by_cases hEmpty : S = ∅
    · subst hEmpty
      rw [isFinsetEquidistributedMod_iff, isZModEquidistributed_iff]
      intro m₁ m₂
      simp
    · obtain ⟨b, hbS⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
      have hb : IsUnit b := hunits b hbS
      have hB_sub : cosetPowTwoFinset n b ⊆ S := by
        intro x hx
        rw [cosetPowTwoFinset_def, Finset.mem_image] at hx
        rcases hx with ⟨j, hj, rfl⟩
        clear hj
        induction j with
        | zero => simpa using hbS
        | succ j ihj =>
          rw [pow_succ, ← mul_assoc]
          exact hclosed _ ihj
      let S' := S \ cosetPowTwoFinset n b
      have hunion : S = cosetPowTwoFinset n b ∪ S' :=
        (Finset.union_sdiff_of_subset hB_sub).symm
      have hdisj : Disjoint (cosetPowTwoFinset n b) S' := Finset.disjoint_sdiff
      have hb_in_B : b ∈ cosetPowTwoFinset n b := self_mem_cosetPowTwoFinset hn b
      have hb_not_S' : b ∉ S' := fun h ↦ (Finset.mem_sdiff.mp h).2 hb_in_B
      have hS'_ssub : S' ⊂ S :=
        Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun hEq ↦ hb_not_S' (hEq ▸ hbS)⟩
      have hS'_lt : S'.card < c := hcard ▸ Finset.card_lt_card hS'_ssub
      have hS'_units : ∀ x ∈ S', IsUnit x :=
        fun x hx ↦ hunits x (Finset.sdiff_subset hx)
      have hS'_closed : ∀ x ∈ S', x * (2 : ZMod n) ∈ S' := by
        intro x hx
        rw [Finset.mem_sdiff] at hx ⊢
        exact ⟨hclosed x hx.1,
          fun h ↦ hx.2 ((mul_two_mem_cosetPowTwoFinset_iff hn b x).mp h)⟩
      have hS'_eq : IsFinsetEquidistributedMod n S' :=
        ih S'.card hS'_lt S' rfl hS'_units hS'_closed
      rw [hunion]
      exact isFinsetEquidistributedMod_disjoint_union hdisj
        (isFinsetEquidistributedMod_cosetPowTwoFinset hn hb) hS'_eq

/-- **Theorem 1.1 (`\label{th}`, part 1, `main.tex:74-78`)**: For any odd natural number $n$, the
non-empty subset sums of $\mathbb{Z}_n^{\times}$ are equally distributed modulo $n$. -/
theorem nonemptySubsetSums_units_equidistributed {n : ℕ} [NeZero n] (hn : Odd n) :
    IsFinsetEquidistributedMod n (zmodUnitsFinset n) := by
  refine isFinsetEquidistributedMod_of_mul_two_closed hn (zmodUnitsFinset n).card
    (zmodUnitsFinset n) rfl (fun x hx ↦ (mem_zmodUnitsFinset_iff.mp hx)) ?_
  intro x hx
  rw [mem_zmodUnitsFinset_iff] at hx ⊢
  have h2 : IsUnit (2 : ZMod n) := by
    rw [← coe_unitTwoMod n hn]
    exact (unitTwoMod n hn).isUnit
  exact hx.mul h2

/-- **Theorem 1.1 (`\label{th}`, part 2, `main.tex:74-78`)**: For any odd natural number $n$, every
residue class $m \in \mathbb{Z}/n\mathbb{Z}$ appears $(2^{\varphi(n)} - 1) / n$ times among the
non-empty subset sums of $\mathbb{Z}_n^{\times}$. -/
theorem zmodSubsetSumCount_units_eq {n : ℕ} [NeZero n] (hn : Odd n) (m : ZMod n) :
    zmodSubsetSumCount n (zmodUnitsFinset n).val m = (2 ^ n.totient - 1) / n := by
  have hEq : IsZModEquidistributed n (zmodUnitsFinset n).val :=
    (isFinsetEquidistributedMod_iff n (zmodUnitsFinset n)).mp
      (nonemptySubsetSums_units_equidistributed hn)
  have heq := zmodSubsetSumCount_eq_of_isZModEquidistributed hEq m
  rw [heq, ← Finset.card_def, card_zmodUnitsFinset]

end Theorem1_1

/-! ### 3. Section 2: Polynomial Criterion and Proof of Theorem 2.1 -/

section Theorem2_1

/-- The geometric-series polynomial $\frac{x^n - 1}{x - 1} = \sum_{j=0}^{n-1} x^j \in \mathbb{Z}[x]$
appearing in Theorem 2.1 (`main.tex:88`). -/
noncomputable def geomSumPoly (n : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range n, (Polynomial.X : Polynomial ℤ) ^ j

lemma geomSumPoly_def (n : ℕ) :
    geomSumPoly n = ∑ j ∈ Finset.range n, (Polynomial.X : Polynomial ℤ) ^ j := by rfl

@[simp, grind =]
theorem geomSumPoly_zero : geomSumPoly 0 = 0 := by
  simp [geomSumPoly_def]

theorem geomSumPoly_succ (n : ℕ) :
    geomSumPoly (n + 1) = geomSumPoly n + (Polynomial.X : Polynomial ℤ) ^ n := by
  rw [geomSumPoly_def, Finset.sum_range_succ, ← geomSumPoly_def]

theorem X_sub_one_mul_geomSumPoly (n : ℕ) :
    (Polynomial.X - 1) * geomSumPoly n = (Polynomial.X : Polynomial ℤ) ^ n - 1 := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [geomSumPoly_succ, mul_add, ih, pow_succ]
    ring

@[simp, grind =]
theorem eval_one_geomSumPoly (n : ℕ) :
    Polynomial.eval 1 (geomSumPoly n) = (n : ℤ) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [geomSumPoly_succ, Polynomial.eval_add, ih, Polynomial.eval_pow, Polynomial.eval_X,
      one_pow, Nat.cast_add, Nat.cast_one]

private lemma eval_one_derivative_X_pow (m : ℕ) :
    Polynomial.eval 1 (Polynomial.derivative ((Polynomial.X : Polynomial ℤ) ^ m)) = (m : ℤ) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [pow_succ, Polynomial.derivative_mul, Polynomial.derivative_X, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_mul, ih, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, one_pow, mul_one, mul_one, Nat.cast_add, Nat.cast_one]

theorem two_mul_eval_one_derivative_geomSumPoly (n : ℕ) :
    2 * Polynomial.eval 1 (Polynomial.derivative (geomSumPoly n)) =
      (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [geomSumPoly_succ, map_add, Polynomial.eval_add, mul_add, ih,
      eval_one_derivative_X_pow, Nat.cast_add, Nat.cast_one]
    ring

theorem eval_one_derivative_geomSumPoly (n : ℕ) :
    Polynomial.eval 1 (Polynomial.derivative (geomSumPoly n)) =
      (n : ℤ) * ((n : ℤ) - 1) / 2 := by
  rw [← two_mul_eval_one_derivative_geomSumPoly n, Int.mul_ediv_cancel_left _ (by decide)]

/-- The subset-sum generating polynomial $\prod_{a \in A} (1 + x^a) \in \mathbb{Z}[x]$ of a
multiset $A$ of natural numbers (`main.tex:88`). -/
noncomputable def subsetSumGeneratingPoly (A : Multiset ℕ) : Polynomial ℤ :=
  (A.map (fun a : ℕ ↦ 1 + (Polynomial.X : Polynomial ℤ) ^ a)).prod

lemma subsetSumGeneratingPoly_def (A : Multiset ℕ) :
    subsetSumGeneratingPoly A =
      (A.map (fun a : ℕ ↦ 1 + (Polynomial.X : Polynomial ℤ) ^ a)).prod := by rfl

@[simp, grind =]
theorem subsetSumGeneratingPoly_zero :
    subsetSumGeneratingPoly 0 = 1 := by
  simp [subsetSumGeneratingPoly_def]

@[simp, grind =]
theorem subsetSumGeneratingPoly_cons (a : ℕ) (A : Multiset ℕ) :
    subsetSumGeneratingPoly (a ::ₘ A) =
      (1 + (Polynomial.X : Polynomial ℤ) ^ a) * subsetSumGeneratingPoly A := by
  simp [subsetSumGeneratingPoly_def]

@[simp, grind =]
theorem eval_one_subsetSumGeneratingPoly (A : Multiset ℕ) :
    Polynomial.eval 1 (subsetSumGeneratingPoly A) = (2 : ℤ) ^ A.card := by
  induction A using Multiset.induction_on with
  | empty =>
    simp
  | cons a A ih =>
    rw [subsetSumGeneratingPoly_cons, Multiset.card_cons, pow_succ', Polynomial.eval_mul, ih]
    congr 1
    simp [ one_add_one_eq_two]

theorem two_mul_eval_one_derivative_subsetSumGeneratingPoly (A : Multiset ℕ) :
    2 * Polynomial.eval 1 (Polynomial.derivative (subsetSumGeneratingPoly A)) =
      (2 : ℤ) ^ A.card * (A.sum : ℤ) := by
  induction A using Multiset.induction_on with
  | empty =>
    simp
  | cons a A ih =>
    rw [subsetSumGeneratingPoly_cons, Polynomial.derivative_mul, map_add, Polynomial.derivative_one,
      zero_add, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
      eval_one_derivative_X_pow, eval_one_subsetSumGeneratingPoly]
    have h1 : Polynomial.eval 1 (1 + (Polynomial.X : Polynomial ℤ) ^ a) = 2 := by
      simp [one_add_one_eq_two]
    rw [h1, mul_add, ih, Multiset.card_cons, Multiset.sum_cons, Nat.cast_add, pow_succ']
    ring

theorem eval_one_derivative_subsetSumGeneratingPoly {A : Multiset ℕ} (hne : A ≠ 0) :
    Polynomial.eval 1 (Polynomial.derivative (subsetSumGeneratingPoly A)) =
      (2 : ℤ) ^ (A.card - 1) * (A.sum : ℤ) := by
  have hpos : 0 < A.card := Multiset.card_pos.mpr hne
  have hmul := two_mul_eval_one_derivative_subsetSumGeneratingPoly A
  have hpow : (2 : ℤ) ^ A.card = 2 * (2 : ℤ) ^ (A.card - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
  rw [hpow, mul_assoc] at hmul
  exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hmul

private lemma sum_map_X_pow_add (a : ℕ) (S : Multiset ℕ) :
    ((S.map (a + ·)).map (fun s : ℕ ↦ (Polynomial.X : Polynomial ℤ) ^ s)).sum =
      (Polynomial.X : Polynomial ℤ) ^ a *
        (S.map (fun s : ℕ ↦ (Polynomial.X : Polynomial ℤ) ^ s)).sum := by
  induction S using Multiset.induction_on with
  | empty =>
    simp
  | cons s S ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, ih,
      Multiset.map_cons, Multiset.sum_cons, pow_add, mul_add]

theorem subsetSumGeneratingPoly_eq_sum_multisetSubsetSums (A : Multiset ℕ) :
    subsetSumGeneratingPoly A =
      ((multisetSubsetSums A).map (fun s : ℕ ↦ (Polynomial.X : Polynomial ℤ) ^ s)).sum := by
  induction A using Multiset.induction_on with
  | empty =>
    simp
  | cons a A ih =>
    rw [subsetSumGeneratingPoly_cons, ih, multisetSubsetSums_cons, Multiset.map_add,
      Multiset.sum_add, sum_map_X_pow_add, add_mul, one_mul]

/-- Expansion of $\prod_{a \in A} (1 + x^a)$ into $1 + \sum_{s \in \sum^*(A)} x^s$
(`main.tex:92`). -/
theorem subsetSumGeneratingPoly_eq_one_add_sum_nonemptyMultisetSubsetSums (A : Multiset ℕ) :
    subsetSumGeneratingPoly A =
      1 + ((nonemptyMultisetSubsetSums A).map
        (fun s : ℕ ↦ (Polynomial.X : Polynomial ℤ) ^ s)).sum := by
  rw [subsetSumGeneratingPoly_eq_sum_multisetSubsetSums,
    ← zero_add_nonemptyMultisetSubsetSums A, Multiset.map_cons, Multiset.sum_cons, pow_zero]

private lemma exists_X_pow_mul_eq_one_add_mul_geomSumPoly (n q : ℕ) :
    ∃ P : Polynomial ℤ,
      (Polynomial.X : Polynomial ℤ) ^ (n * q) = 1 + P * geomSumPoly n := by
  induction q with
  | zero =>
    exact ⟨0, by simp⟩
  | succ q ih =>
    rcases ih with ⟨P, hP⟩
    refine ⟨P * (Polynomial.X : Polynomial ℤ) ^ n + (Polynomial.X - 1), ?_⟩
    rw [Nat.mul_succ, pow_add, hP]
    have hXn : (Polynomial.X : Polynomial ℤ) ^ n = 1 + (Polynomial.X - 1) * geomSumPoly n := by
      rw [X_sub_one_mul_geomSumPoly]
      ring
    calc (1 + P * geomSumPoly n) * (Polynomial.X : Polynomial ℤ) ^ n
        = (Polynomial.X : Polynomial ℤ) ^ n +
            P * (Polynomial.X : Polynomial ℤ) ^ n * geomSumPoly n := by ring
      _ = 1 + (Polynomial.X - 1) * geomSumPoly n +
            P * (Polynomial.X : Polynomial ℤ) ^ n * geomSumPoly n := by rw [hXn]
      _ = 1 + (P * (Polynomial.X : Polynomial ℤ) ^ n + (Polynomial.X - 1)) *
            geomSumPoly n := by ring

private lemma exists_X_pow_eq_X_pow_mod_add_mul_geomSumPoly (n s : ℕ) :
    ∃ Q : Polynomial ℤ,
      (Polynomial.X : Polynomial ℤ) ^ s =
        (Polynomial.X : Polynomial ℤ) ^ (s % n) + Q * geomSumPoly n := by
  obtain ⟨P, hP⟩ := exists_X_pow_mul_eq_one_add_mul_geomSumPoly n (s / n)
  refine ⟨(Polynomial.X : Polynomial ℤ) ^ (s % n) * P, ?_⟩
  conv_lhs => rw [← Nat.mod_add_div s n]
  rw [pow_add, hP]
  ring

private lemma exists_sum_X_pow_eq_sum_X_pow_mod (n : ℕ) (S : Multiset ℕ) :
    ∃ Q : Polynomial ℤ,
      (S.map (fun s : ℕ ↦ (Polynomial.X : Polynomial ℤ) ^ s)).sum =
        (S.map (fun s : ℕ ↦ (Polynomial.X : Polynomial ℤ) ^ (s % n))).sum +
          Q * geomSumPoly n := by
  induction S using Multiset.induction_on with
  | empty =>
    exact ⟨0, by simp⟩
  | cons s S ih =>
    rcases ih with ⟨Q, hQ⟩
    obtain ⟨Q₁, hQ₁⟩ := exists_X_pow_eq_X_pow_mod_add_mul_geomSumPoly n s
    refine ⟨Q₁ + Q, ?_⟩
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons, hQ, hQ₁]
    ring

private lemma sum_multiset_zmod_eq_sum_count (n : ℕ) [NeZero n]
    (M : Multiset (ZMod n)) (f : ZMod n → Polynomial ℤ) :
    (M.map f).sum = ∑ m : ZMod n, (M.count m : Polynomial ℤ) * f m := by
  induction M using Multiset.induction_on with
  | empty =>
    simp
  | cons a M ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih]
    have hsplit :
        ∑ m : ZMod n, ((a ::ₘ M).count m : Polynomial ℤ) * f m =
          ∑ m : ZMod n,
            ((M.count m : Polynomial ℤ) * f m + (if m = a then f a else 0)) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hma : m = a
      · subst hma
        simp [add_mul, add_comm]
      · simp [Multiset.count_cons_of_ne hma, hma]
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ a]
    simp [add_comm]

private lemma sum_zmod_X_pow_val (n : ℕ) [NeZero n] :
    (∑ m : ZMod n, (Polynomial.X : Polynomial ℤ) ^ m.val) = geomSumPoly n := by
  rw [geomSumPoly_def]
  refine Finset.sum_bij (fun (m : ZMod n) _ ↦ m.val) ?_ ?_ ?_ ?_
  · intro m _
    exact Finset.mem_range.mpr (ZMod.val_lt m)
  · intro m₁ _ m₂ _ h
    exact ZMod.val_injective n h
  · intro j hj
    rw [Finset.mem_range] at hj
    exact ⟨(j : ZMod n), Finset.mem_univ _, by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hj]⟩
  · intro m _
    rfl

/-- Expansion of $\prod_{a \in A} (1 + x^a)$ modulo $\frac{x^n - 1}{x - 1}$ in terms of the
residue counts $A_m$ (`main.tex:92`). -/
theorem exists_subsetSumGeneratingPoly_eq_sum_subsetSumModCount (n : ℕ) [NeZero n]
    (A : Multiset ℕ) :
    ∃ Q : Polynomial ℤ,
      subsetSumGeneratingPoly A =
        1 + (∑ m : ZMod n, (subsetSumModCount n A m : Polynomial ℤ) *
              (Polynomial.X : Polynomial ℤ) ^ m.val) +
          Q * geomSumPoly n := by
  rw [subsetSumGeneratingPoly_eq_one_add_sum_nonemptyMultisetSubsetSums]
  obtain ⟨Q, hQ⟩ := exists_sum_X_pow_eq_sum_X_pow_mod n (nonemptyMultisetSubsetSums A)
  refine ⟨Q, ?_⟩
  rw [hQ, ← add_assoc]
  congr 2
  have hmap :
      (nonemptyMultisetSubsetSums A).map
          (fun s : ℕ ↦ (Polynomial.X : Polynomial ℤ) ^ (s % n)) =
        ((nonemptyMultisetSubsetSums A).map (Nat.cast : ℕ → ZMod n)).map
          (fun m : ZMod n ↦ (Polynomial.X : Polynomial ℤ) ^ m.val) := by
    rw [Multiset.map_map]
    congr 1
    ext s
    rw [Function.comp_apply, ZMod.val_natCast]
  rw [hmap, sum_multiset_zmod_eq_sum_count]
  simp_rw [← subsetSumModCount_def]

/-- **Theorem 2.1, Part 1 (`\label{part1}`, `main.tex:88, 92`)**: If $n \ge 3$ and the non-empty
subset sums of $A$ are equally distributed modulo $n$, then
$\prod_{a \in A} (1 + x^a) = 1 + R(x) \cdot \frac{x^n - 1}{x - 1}$ for some
$R(x) \in \mathbb{Z}[x]$. -/
theorem exists_poly_subsetSumGeneratingPoly_eq {n : ℕ} (hn : 3 ≤ n) {A : Multiset ℕ}
    (hA : IsEquidistributedMod n A) :
    ∃ R : Polynomial ℤ,
      subsetSumGeneratingPoly A = 1 + R * geomSumPoly n ∧
      (Polynomial.X - 1) * subsetSumGeneratingPoly A =
        (Polynomial.X - 1) + R * ((Polynomial.X : Polynomial ℤ) ^ n - 1) := by
  have : NeZero n := ⟨by omega⟩
  have hA' := (isEquidistributedMod_iff n A).mp hA
  obtain ⟨Q, hQ⟩ := exists_subsetSumGeneratingPoly_eq_sum_subsetSumModCount n A
  have hconst :
      (∑ m : ZMod n, (subsetSumModCount n A m : Polynomial ℤ) *
          (Polynomial.X : Polynomial ℤ) ^ m.val) =
        (subsetSumModCount n A 0 : Polynomial ℤ) * geomSumPoly n := by
    calc (∑ m : ZMod n, (subsetSumModCount n A m : Polynomial ℤ) *
            (Polynomial.X : Polynomial ℤ) ^ m.val)
        = ∑ m : ZMod n, (subsetSumModCount n A 0 : Polynomial ℤ) *
            (Polynomial.X : Polynomial ℤ) ^ m.val :=
          Finset.sum_congr rfl fun m _ ↦ by rw [hA' m 0]
      _ = (subsetSumModCount n A 0 : Polynomial ℤ) *
            ∑ m : ZMod n, (Polynomial.X : Polynomial ℤ) ^ m.val := by
          rw [Finset.mul_sum]
      _ = (subsetSumModCount n A 0 : Polynomial ℤ) * geomSumPoly n := by
          rw [sum_zmod_X_pow_val]
  have h1 :
      subsetSumGeneratingPoly A =
        1 + ((subsetSumModCount n A 0 : Polynomial ℤ) + Q) * geomSumPoly n := by
    rw [hQ, hconst]
    ring
  refine ⟨(subsetSumModCount n A 0 : Polynomial ℤ) + Q, h1, ?_⟩
  rw [h1, mul_add, mul_one, mul_left_comm, X_sub_one_mul_geomSumPoly]

/-- **Theorem 2.1, Part 2a (`\label{part2}`, `main.tex:89, 93`)**: If $n \ge 3$ and the non-empty
subset sums of $A$ are equally distributed modulo $n$, then $2^{|A|} \equiv 1 \pmod n$. -/
theorem two_pow_card_modEq_one_of_isEquidistributedMod {n : ℕ} (hn : 3 ≤ n) {A : Multiset ℕ}
    (hA : IsEquidistributedMod n A) :
    2 ^ A.card ≡ 1 [MOD n] := by
  obtain ⟨R, hR, _⟩ := exists_poly_subsetSumGeneratingPoly_eq hn hA
  have heval := congrArg (Polynomial.eval 1) hR
  rw [eval_one_subsetSumGeneratingPoly, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_mul, eval_one_geomSumPoly] at heval
  rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd]
  push_cast
  refine ⟨-Polynomial.eval 1 R, ?_⟩
  linarith

/-- **Theorem 2.1, Part 2b (`\label{part2}`, `main.tex:89, 93`)**: If $n \ge 3$ and $A$ is a
non-empty multiset whose non-empty subset sums are equally distributed modulo $n$, then $n$ is
odd. -/
theorem odd_of_isEquidistributedMod {n : ℕ} (hn : 3 ≤ n) {A : Multiset ℕ}
    (hA : IsEquidistributedMod n A) (hne : A ≠ 0) :
    Odd n := by
  have hmod := two_pow_card_modEq_one_of_isEquidistributedMod hn hA
  have hpos : 0 < A.card := Multiset.card_pos.mpr hne
  by_contra hnotOdd
  have heven : 2 ∣ n := Nat.dvd_of_mod_eq_zero (Nat.not_odd_iff.mp hnotOdd)
  have hmod2 : 2 ^ A.card ≡ 1 [MOD 2] := hmod.of_dvd heven
  have hdvd2 : 2 ∣ 2 ^ A.card := dvd_pow_self 2 hpos.ne'
  rw [Nat.ModEq, Nat.dvd_iff_mod_eq_zero.mp hdvd2] at hmod2
  omega

/-- **Theorem 2.1, Part 2c (`\label{part2}`, `main.tex:89, 93`)**: If $n \ge 3$ and the non-empty
subset sums of $A$ are equally distributed modulo $n$, then the multiplicative order $r$ of
$2 \pmod n$ divides $|A|$. -/
theorem orderOfTwoMod_dvd_card_of_isEquidistributedMod {n : ℕ} (hn : 3 ≤ n) {A : Multiset ℕ}
    (hA : IsEquidistributedMod n A) :
    orderOfTwoMod n ∣ A.card := by
  rw [orderOfTwoMod_dvd_iff]
  have hmod := two_pow_card_modEq_one_of_isEquidistributedMod hn hA
  have hcast := (ZMod.natCast_eq_natCast_iff (2 ^ A.card) 1 n).mpr hmod
  simpa using hcast

/-- **Theorem 2.1, Part 3 (`\label{part3}`, `main.tex:90, 94`)**: If $n \ge 3$ and the non-empty
subset sums of $A$ are equally distributed modulo $n$, then $\sum_{a \in A} a \equiv 0 \pmod n$. -/
theorem sum_modEq_zero_of_isEquidistributedMod {n : ℕ} (hn : 3 ≤ n) {A : Multiset ℕ}
    (hA : IsEquidistributedMod n A) :
    A.sum ≡ 0 [MOD n] := by
  by_cases hne : A = 0
  · subst hne
    simp [Nat.ModEq]
  · have hodd : Odd n := odd_of_isEquidistributedMod hn hA hne
    obtain ⟨R, hR, _⟩ := exists_poly_subsetSumGeneratingPoly_eq hn hA
    have hderiv := congrArg (fun P : Polynomial ℤ ↦ Polynomial.eval 1 (Polynomial.derivative P)) hR
    rw [eval_one_derivative_subsetSumGeneratingPoly hne, map_add, Polynomial.derivative_one,
      zero_add, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul, eval_one_geomSumPoly] at hderiv
    rcases hodd with ⟨m, hm⟩
    have hgeom_deriv :
        Polynomial.eval 1 (Polynomial.derivative (geomSumPoly n)) = (n : ℤ) * (m : ℤ) := by
      have h2 := two_mul_eval_one_derivative_geomSumPoly n
      have hsub : (n : ℤ) - 1 = 2 * (m : ℤ) := by omega
      rw [hsub] at h2
      linarith
    rw [hgeom_deriv] at hderiv
    have hdvd_int : (n : ℤ) ∣ (2 : ℤ) ^ (A.card - 1) * (A.sum : ℤ) := by
      refine ⟨Polynomial.eval 1 (Polynomial.derivative R) + Polynomial.eval 1 R * (m : ℤ), ?_⟩
      linarith
    have hdvd_nat : n ∣ 2 ^ (A.card - 1) * A.sum := by
      exact_mod_cast hdvd_int
    have hcop : Nat.Coprime (2 ^ (A.card - 1)) n :=
      (Nat.coprime_two_left.mpr ⟨m, hm⟩).pow_left (A.card - 1)
    have hdvd_sum : n ∣ A.sum := hcop.symm.dvd_of_dvd_mul_left hdvd_nat
    simpa [Nat.ModEq] using Nat.dvd_iff_mod_eq_zero.mp hdvd_sum

/-- **Theorem 2.1 (`\label{theore}`, `main.tex:84-96`)**: Combined three-part statement of
Theorem 2.1 for a multiset $A$ of natural numbers with non-empty subset sums equally distributed
modulo $n \ge 3$. -/
theorem theorem_2_1 {n : ℕ} (hn : 3 ≤ n) {A : Multiset ℕ}
    (hA : IsEquidistributedMod n A) :
    (∃ R : Polynomial ℤ, subsetSumGeneratingPoly A = 1 + R * geomSumPoly n) ∧
    (2 ^ A.card ≡ 1 [MOD n] ∧ orderOfTwoMod n ∣ A.card ∧ (A ≠ 0 → Odd n)) ∧
    A.sum ≡ 0 [MOD n] := by
  obtain ⟨R, hR, _⟩ := exists_poly_subsetSumGeneratingPoly_eq hn hA
  exact ⟨⟨R, hR⟩,
    ⟨two_pow_card_modEq_one_of_isEquidistributedMod hn hA,
     orderOfTwoMod_dvd_card_of_isEquidistributedMod hn hA,
     odd_of_isEquidistributedMod hn hA⟩,
    sum_modEq_zero_of_isEquidistributedMod hn hA⟩

/-! ### 4. `ZMod n` Specializations of Theorem 2.1 -/

theorem isEquidistributedMod_map_val_iff {n : ℕ} [NeZero n] (A : Multiset (ZMod n)) :
    IsEquidistributedMod n (A.map ZMod.val) ↔ IsZModEquidistributed n A := by
  rw [← isZModEquidistributed_map_natCast_iff, Multiset.map_map]
  have hid : ((Nat.cast : ℕ → ZMod n) ∘ ZMod.val) = fun x ↦ x := by
    ext x
    simp
  rw [hid, Multiset.map_id']

theorem two_pow_card_modEq_one_of_isZModEquidistributed {n : ℕ} (hn : 3 ≤ n)
    {A : Multiset (ZMod n)} (hA : IsZModEquidistributed n A) :
    2 ^ A.card ≡ 1 [MOD n] := by
  have : NeZero n := ⟨by omega⟩
  have hA' : IsEquidistributedMod n (A.map ZMod.val) :=
    (isEquidistributedMod_map_val_iff A).mpr hA
  simpa using two_pow_card_modEq_one_of_isEquidistributedMod hn hA'

theorem odd_of_isZModEquidistributed {n : ℕ} (hn : 3 ≤ n) {A : Multiset (ZMod n)}
    (hA : IsZModEquidistributed n A) (hne : A ≠ 0) :
    Odd n := by
  have : NeZero n := ⟨by omega⟩
  have hA' : IsEquidistributedMod n (A.map ZMod.val) :=
    (isEquidistributedMod_map_val_iff A).mpr hA
  have hne' : A.map ZMod.val ≠ 0 := by
    intro h0
    exact hne (Multiset.map_eq_zero.mp h0)
  exact odd_of_isEquidistributedMod hn hA' hne'

theorem orderOfTwoMod_dvd_card_of_isZModEquidistributed {n : ℕ} (hn : 3 ≤ n)
    {A : Multiset (ZMod n)} (hA : IsZModEquidistributed n A) :
    orderOfTwoMod n ∣ A.card := by
  have : NeZero n := ⟨by omega⟩
  have hA' : IsEquidistributedMod n (A.map ZMod.val) :=
    (isEquidistributedMod_map_val_iff A).mpr hA
  simpa using orderOfTwoMod_dvd_card_of_isEquidistributedMod hn hA'

theorem sum_eq_zero_of_isZModEquidistributed {n : ℕ} (hn : 3 ≤ n) {A : Multiset (ZMod n)}
    (hA : IsZModEquidistributed n A) :
    A.sum = 0 := by
  have : NeZero n := ⟨by omega⟩
  have hA' : IsEquidistributedMod n (A.map ZMod.val) :=
    (isEquidistributedMod_map_val_iff A).mpr hA
  have hsum := sum_modEq_zero_of_isEquidistributedMod hn hA'
  have hcast : (((A.map ZMod.val).sum : ℕ) : ZMod n) = (0 : ZMod n) := by
    simpa using (ZMod.natCast_eq_natCast_iff (A.map ZMod.val).sum 0 n).mpr hsum
  have hmap_sum : (((A.map ZMod.val).sum : ℕ) : ZMod n) = A.sum := by
    rw [Nat.cast_multiset_sum, Multiset.map_map]
    have hid : ((Nat.cast : ℕ → ZMod n) ∘ ZMod.val) = fun x ↦ x := by
      ext x
      simp
    rw [hid, Multiset.map_id']
  rw [← hmap_sum, hcast]

end Theorem2_1

end Papers.arxiv_2304_14141

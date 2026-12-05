module

/- Source paper attribution (adapted work):
   Katie Anders, Madeline Locus Dawsey, Bruce Reznick, and Simone Sisneros-Thiry,
   "Representations of integers as quotients of sums of distinct powers of three",
   arXiv:2308.07252v1 (2023-08-14), https://arxiv.org/abs/2308.07252v1.
   Copyright © 2023 Katie Anders, Madeline Locus Dawsey, Bruce Reznick, Simone Sisneros-Thiry.
   Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode) without warranties (Section 5).
   This Lean 4 formalization is an AI-generated adapted work derived from the source preprint.
   The authors and licensors do not endorse this formalization (no endorsement is implied). -/

public import Papers.arxiv_2308_07252.NewmanCompat

/-!
# Core Definitions, Feasible Intervals, and Introductory Examples

Foundational definitions, feasible-interval bounds, and introductory examples for representations
of integers as quotients of sums of distinct powers of $3$ (Section 1 and Section 1.1 of Anders,
Dawsey, Reznick, and Sisneros-Thiry, `arXiv:2308.07252v1`).

## Main declarations

- **Newman polynomials of degree $r$, distinct-power sets, and quotient set**:
  - `Papers.arxiv_2308_07252.isNewmanPolyOfDeg`,
    `Papers.arxiv_2308_07252.ternaryDistinctPowSetOfDeg`,
    `Papers.arxiv_2308_07252.ternaryDistinctPowSet`,
    `Papers.arxiv_2308_07252.ternaryQuotientSet`.
  - `Papers.arxiv_2308_07252.ternaryDistinctPowSet_eq_insert_iUnion`,
    `Papers.arxiv_2308_07252.mem_ternaryDistinctPowSet_iff_finset`,
    `Papers.arxiv_2308_07252.mem_ternaryDistinctPowSet_iff_digits`,
    `Papers.arxiv_2308_07252.natCast_mem_ternaryQuotientSet_of_mem`,
    `Papers.arxiv_2308_07252.mem_ternaryQuotientSet_iff_exists_distinctPow`,
    `Papers.arxiv_2308_07252.pos_of_mem_ternaryQuotientSet`.
- **Reduction to $m_1 \equiv 1 \pmod{3}$**:
  - `Papers.arxiv_2308_07252.eq_three_pow_mul_of_sum_pow_div_sum_pow`,
    `Papers.arxiv_2308_07252.sum_pow_div_sum_pow_of_mem_ternaryQuotientSet`,
    `Papers.arxiv_2308_07252.pow_mul_sum_pow_div_sum_pow_of_mem_ternaryQuotientSet`.
- **Universal and local representations**:
  - `Papers.arxiv_2308_07252.IsTernaryQuotientRep`, `Papers.arxiv_2308_07252.IsUniversalRep`,
    `Papers.arxiv_2308_07252.IsTrivialUniversalRep`, `Papers.arxiv_2308_07252.IsLocalRep`,
    `Papers.arxiv_2308_07252.HasUniversalRep`, `Papers.arxiv_2308_07252.HasLocalRep`,
    `Papers.arxiv_2308_07252.HasOnlyUniversalReps`, `Papers.arxiv_2308_07252.HasOnlyLocalReps`,
    `Papers.arxiv_2308_07252.isUniversalRep_or_isLocalRep`,
    `Papers.arxiv_2308_07252.not_isLocalRep_of_isUniversalRep`.
- **Feasible intervals and degree relation**:
  - `Papers.arxiv_2308_07252.feasibleInterval`,
    `Papers.arxiv_2308_07252.disjoint_feasibleInterval_of_ne`,
    `Papers.arxiv_2308_07252.nonneg_of_int_mem_feasibleInterval`,
    `Papers.arxiv_2308_07252.div_mem_feasibleInterval_of_isNewmanPoly`,
    `Papers.arxiv_2308_07252.mem_feasibleInterval_of_mem_ternaryQuotientSet`,
    `Papers.arxiv_2308_07252.exists_isNewmanPolyOfDeg_of_isTernaryQuotientRep`,
    `Papers.arxiv_2308_07252.natDegree_eq_of_isTernaryQuotientRep_mem_feasibleInterval`,
    `Papers.arxiv_2308_07252.natDegree_cast_eq_of_isTernaryQuotientRep_mem_feasibleInterval`.
- **Introductory examples**:
  - `Papers.arxiv_2308_07252.two_notMem_ternaryQuotientSet`,
    `Papers.arxiv_2308_07252.seven_isUniversalRep`,
    `Papers.arxiv_2308_07252.seven_mem_ternaryQuotientSet_diff`,
    `Papers.arxiv_2308_07252.example_22_initial_local`,
    `Papers.arxiv_2308_07252.example_31_trivial_and_local`,
    `Papers.arxiv_2308_07252.example_37_trivial_and_local`,
    `Papers.arxiv_2308_07252.example_841_two_universal`.

## Source correspondence

- `arXiv:2308.07252v1`:
  - Section 1:
    `Papers.arxiv_2308_07252.eq_three_pow_mul_of_sum_pow_div_sum_pow`,
    `Papers.arxiv_2308_07252.sum_pow_div_sum_pow_of_mem_ternaryQuotientSet`,
    `Papers.arxiv_2308_07252.feasibleInterval`.
  - Section 1.1:
    `Papers.arxiv_2308_07252.isNewmanPolyOfDeg` ($\mathcal{P}_r$),
    `Papers.arxiv_2308_07252.ternaryDistinctPowSetOfDeg` ($\mathcal{A}_r$),
    `Papers.arxiv_2308_07252.ternaryDistinctPowSet` ($\mathcal{A}$),
    `Papers.arxiv_2308_07252.ternaryQuotientSet` ($\mathcal{A}/\mathcal{A}$),
    `Papers.arxiv_2308_07252.IsTernaryQuotientRep`, `Papers.arxiv_2308_07252.IsUniversalRep`,
    `Papers.arxiv_2308_07252.IsTrivialUniversalRep`, `Papers.arxiv_2308_07252.IsLocalRep`,
    `Papers.arxiv_2308_07252.seven_mem_ternaryQuotientSet_diff`,
    `Papers.arxiv_2308_07252.example_22_initial_local`,
    `Papers.arxiv_2308_07252.two_notMem_ternaryQuotientSet`.
  - Theorem `\label{T:feasible}`:
    `Papers.arxiv_2308_07252.mem_feasibleInterval_of_mem_ternaryQuotientSet`,
    `Papers.arxiv_2308_07252.exists_isNewmanPolyOfDeg_of_isTernaryQuotientRep`.
  - Examples `\label{31 example}`, `\label{841 example}`:
    `Papers.arxiv_2308_07252.example_31_trivial_and_local`,
    `Papers.arxiv_2308_07252.example_37_trivial_and_local`,
    `Papers.arxiv_2308_07252.example_841_two_universal`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_07252

open Polynomial

/-! ### Newman Polynomials of Fixed Degree, Distinct-Power Sets, and Quotient Set -/

section CoreSets

/-- A polynomial $p \in \mathbb{Z}[X]$ belongs to $\mathcal{P}_r$ if it is a Newman polynomial
of natural degree $r$. For $r = 0$, this consists solely of the constant polynomial $1$. -/
def isNewmanPolyOfDeg (r : ℕ) (p : ℤ[X]) : Prop :=
  p.IsNewmanPoly ∧ p.natDegree = r

/-- Unfolding characterization of `Papers.arxiv_2308_07252.isNewmanPolyOfDeg`. -/
theorem isNewmanPolyOfDeg_def (r : ℕ) (p : ℤ[X]) :
    isNewmanPolyOfDeg r p ↔ p.IsNewmanPoly ∧ p.natDegree = r := Iff.rfl

/-- Coefficient-wise characterization of `Papers.arxiv_2308_07252.isNewmanPolyOfDeg`. -/
theorem isNewmanPolyOfDeg_iff (r : ℕ) (p : ℤ[X]) :
    isNewmanPolyOfDeg r p ↔
      (∀ k, p.coeff k = 0 ∨ p.coeff k = 1) ∧ p.coeff 0 = 1 ∧ p.natDegree = r := by
  rw [isNewmanPolyOfDeg_def, isNewmanPoly_iff, and_assoc]

/-- Extraction of `Polynomial.IsNewmanPoly` from `Papers.arxiv_2308_07252.isNewmanPolyOfDeg`. -/
theorem isNewmanPoly_of_isNewmanPolyOfDeg {r : ℕ} {p : ℤ[X]} (hp : isNewmanPolyOfDeg r p) :
    p.IsNewmanPoly := hp.1

/-- Extraction of `Polynomial.natDegree` from `Papers.arxiv_2308_07252.isNewmanPolyOfDeg`. -/
theorem natDegree_eq_of_isNewmanPolyOfDeg {r : ℕ} {p : ℤ[X]} (hp : isNewmanPolyOfDeg r p) :
    p.natDegree = r := hp.2

/-- A polynomial belongs to $\mathcal{P}_0$ if and only if it equals $1$. -/
@[simp, grind =]
theorem isNewmanPolyOfDeg_zero_iff (p : ℤ[X]) : isNewmanPolyOfDeg 0 p ↔ p = 1 := by
  constructor
  · rintro ⟨hp, hdeg⟩
    rw [eq_C_of_natDegree_eq_zero hdeg, hp.coeff_zero_eq_one, map_one]
  · rintro rfl
    exact ⟨isNewmanPoly_one, natDegree_one⟩

/-- The set $\mathcal{A}_r$ of natural numbers of the form $p(3)$ for $p \in \mathcal{P}_r$. -/
def ternaryDistinctPowSetOfDeg (r : ℕ) : Set ℕ :=
  {m : ℕ | ∃ p : ℤ[X], isNewmanPolyOfDeg r p ∧ (m : ℤ) = p.eval 3}

/-- Unfolding equation for `Papers.arxiv_2308_07252.ternaryDistinctPowSetOfDeg`. -/
theorem ternaryDistinctPowSetOfDeg_def (r : ℕ) :
    ternaryDistinctPowSetOfDeg r =
      {m : ℕ | ∃ p : ℤ[X], isNewmanPolyOfDeg r p ∧ (m : ℤ) = p.eval 3} := rfl

/-- Membership characterization for `Papers.arxiv_2308_07252.ternaryDistinctPowSetOfDeg`. -/
@[simp, grind =]
theorem mem_ternaryDistinctPowSetOfDeg_iff (r m : ℕ) :
    m ∈ ternaryDistinctPowSetOfDeg r ↔
      ∃ p : ℤ[X], isNewmanPolyOfDeg r p ∧ (m : ℤ) = p.eval 3 := Iff.rfl

/-- For degree $0$, $\mathcal{A}_0 = \{1\}$. -/
@[simp]
theorem ternaryDistinctPowSetOfDeg_zero : ternaryDistinctPowSetOfDeg 0 = {1} := by
  ext m
  simp only [mem_ternaryDistinctPowSetOfDeg_iff, isNewmanPolyOfDeg_zero_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨p, rfl, hm⟩
    simp only [eval_one] at hm
    exact Int.ofNat.inj hm
  · rintro rfl
    exact ⟨1, rfl, by simp⟩

/-- The set $\mathcal{A}$ of sums of distinct powers of $3$ including $3^0 = 1$, realized as
evaluations $p(3)$ of Newman polynomials $p \in \mathbb{Z}[X]$. -/
def ternaryDistinctPowSet : Set ℕ :=
  {m : ℕ | ∃ p : ℤ[X], p.IsNewmanPoly ∧ (m : ℤ) = p.eval 3}

/-- Unfolding equation for `Papers.arxiv_2308_07252.ternaryDistinctPowSet`. -/
theorem ternaryDistinctPowSet_def :
    ternaryDistinctPowSet = {m : ℕ | ∃ p : ℤ[X], p.IsNewmanPoly ∧ (m : ℤ) = p.eval 3} := rfl

/-- Membership characterization for `Papers.arxiv_2308_07252.ternaryDistinctPowSet`. -/
@[simp, grind =]
theorem mem_ternaryDistinctPowSet_iff (m : ℕ) :
    m ∈ ternaryDistinctPowSet ↔ ∃ p : ℤ[X], p.IsNewmanPoly ∧ (m : ℤ) = p.eval 3 := Iff.rfl

/-- Every $\mathcal{A}_r$ is contained in $\mathcal{A}$. -/
theorem ternaryDistinctPowSetOfDeg_subset (r : ℕ) :
    ternaryDistinctPowSetOfDeg r ⊆ ternaryDistinctPowSet :=
  fun _ ⟨p, hp, hm⟩ ↦ ⟨p, hp.1, hm⟩

/-- The number $1$ belongs to $\mathcal{A}$. -/
theorem one_mem_ternaryDistinctPowSet : 1 ∈ ternaryDistinctPowSet :=
  ⟨1, isNewmanPoly_one, by simp⟩

/-- Decomposition $\mathcal{A} = \{1\} \cup \bigcup_{r \ge 1} \mathcal{A}_r$. -/
theorem ternaryDistinctPowSet_eq_insert_iUnion :
    ternaryDistinctPowSet = insert 1 (⋃ r ≥ 1, ternaryDistinctPowSetOfDeg r) := by
  ext m
  simp only [mem_ternaryDistinctPowSet_iff, Set.mem_insert_iff, Set.mem_iUnion,
    mem_ternaryDistinctPowSetOfDeg_iff, exists_prop]
  constructor
  · rintro ⟨p, hp, hm⟩
    rcases Nat.eq_zero_or_pos p.natDegree with hdeg | hdeg
    · left
      have hp1 : p = 1 := (isNewmanPolyOfDeg_zero_iff p).mp ⟨hp, hdeg⟩
      rw [hp1, eval_one] at hm
      exact Int.ofNat.inj hm
    · right
      exact ⟨p.natDegree, hdeg, p, ⟨hp, rfl⟩, hm⟩
  · rintro (rfl | ⟨r, -, p, hp, hm⟩)
    · exact ⟨1, isNewmanPoly_one, by simp⟩
    · exact ⟨p, hp.1, hm⟩

private lemma isNewmanPoly_sum_X_pow {S : Finset ℕ} (h0 : 0 ∈ S) :
    (∑ k ∈ S, (X : ℤ[X]) ^ k).IsNewmanPoly := by
  classical
  rw [isNewmanPoly_iff]
  constructor
  · intro j
    rw [finsetSum_coeff]
    simp_rw [coeff_X_pow]
    by_cases hj : j ∈ S
    · right
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        rw [ite_eq_right hkj.symm]
      · intro hnot
        exact absurd hj hnot
    · left
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hne : j ≠ k := fun h ↦ hj (h ▸ hk)
      rw [ite_eq_right hne]
  · rw [finsetSum_coeff]
    simp_rw [coeff_X_pow]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0
      rw [ite_eq_right hk0.symm]
    · intro hnot
      exact absurd h0 hnot

/-- Finset characterization of $\mathcal{A}$: $m \in \mathcal{A}$ if and only if $m$ is a sum of
distinct powers $3^k$ over a finite set $S \subseteq \mathbb{N}$ containing $0$. -/
theorem mem_ternaryDistinctPowSet_iff_finset (m : ℕ) :
    m ∈ ternaryDistinctPowSet ↔ ∃ S : Finset ℕ, 0 ∈ S ∧ ∑ k ∈ S, 3 ^ k = m := by
  constructor
  · rintro ⟨p, hp, hm⟩
    refine ⟨p.support, ?_, ?_⟩
    · rw [mem_support_iff, hp.coeff_zero_eq_one]
      exact one_ne_zero
    · have hsum_int : ((∑ k ∈ p.support, 3 ^ k : ℕ) : ℤ) = (m : ℤ) := by
        rw [hm, eval_eq_sum, sum_def]
        push_cast
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkne : p.coeff k ≠ 0 := mem_support_iff.mp hk
        rcases hp.coeff_eq_zero_or_one k with h0 | h1
        · exact absurd h0 hkne
        · rw [h1, one_mul]
      exact Int.ofNat.inj hsum_int
  · rintro ⟨S, h0S, hsum⟩
    refine ⟨∑ k ∈ S, (X : ℤ[X]) ^ k, isNewmanPoly_sum_X_pow h0S, ?_⟩
    rw [eval_finsetSum]
    simp_rw [eval_pow, eval_X]
    exact_mod_cast hsum.symm

/-- Base-$3$ digit characterization of $\mathcal{A}$: $m \in \mathcal{A}$ if and only if $m > 0$,
$m \equiv 1 \pmod{3}$, and all base-$3$ digits of $m$ belong to $\{0, 1\}$. -/
theorem mem_ternaryDistinctPowSet_iff_digits (m : ℕ) :
    m ∈ ternaryDistinctPowSet ↔
      0 < m ∧ m % 3 = 1 ∧ ∀ d ∈ Nat.digits 3 m, d = 0 ∨ d = 1 := by
  rw [mem_ternaryDistinctPowSet_iff]
  simp_rw [eq_comm (a := (m : ℤ))]
  exact exists_isNewmanPoly_eval_eq_iff (b := 3) (by decide) m

/-- The set $\mathcal{A}/\mathcal{A}$ of integers $m \equiv 1 \pmod{3}$ representable as $p(3)/q(3)$
with Newman polynomials $p, q \in \mathbb{Z}[X]$. -/
def ternaryQuotientSet : Set ℤ :=
  {m | m ≡ 1 [ZMOD 3] ∧ ∃ p q : ℤ[X], p.IsNewmanPoly ∧ q.IsNewmanPoly ∧ m * q.eval 3 = p.eval 3}

/-- Unfolding equation for `Papers.arxiv_2308_07252.ternaryQuotientSet`. -/
theorem ternaryQuotientSet_def :
    ternaryQuotientSet =
      {m | m ≡ 1 [ZMOD 3] ∧
        ∃ p q : ℤ[X], p.IsNewmanPoly ∧ q.IsNewmanPoly ∧ m * q.eval 3 = p.eval 3} := rfl

/-- Membership characterization for `Papers.arxiv_2308_07252.ternaryQuotientSet`. -/
@[simp, grind =]
theorem mem_ternaryQuotientSet_iff (m : ℤ) :
    m ∈ ternaryQuotientSet ↔
      m ≡ 1 [ZMOD 3] ∧
        ∃ p q : ℤ[X], p.IsNewmanPoly ∧ q.IsNewmanPoly ∧ m * q.eval 3 = p.eval 3 := Iff.rfl

/-- Inclusion $\mathcal{A} \subseteq \mathcal{A}/\mathcal{A}$ via natural-number casting. -/
theorem natCast_mem_ternaryQuotientSet_of_mem {m : ℕ} (hm : m ∈ ternaryDistinctPowSet) :
    (m : ℤ) ∈ ternaryQuotientSet := by
  obtain ⟨p, hp, hpe⟩ := (mem_ternaryDistinctPowSet_iff m).mp hm
  refine ⟨?_, p, 1, hp, isNewmanPoly_one, ?_⟩
  · rw [hpe]
    exact hp.eval_modEq_one 3
  · rw [eval_one, mul_one, hpe]

/-- Equivalence between membership in $\mathcal{A}/\mathcal{A}$ and being a quotient of two
elements of $\mathcal{A}$ with $m \equiv 1 \pmod{3}$. -/
theorem mem_ternaryQuotientSet_iff_exists_distinctPow (m : ℤ) :
    m ∈ ternaryQuotientSet ↔
      m ≡ 1 [ZMOD 3] ∧
        ∃ u ∈ ternaryDistinctPowSet, ∃ v ∈ ternaryDistinctPowSet, m * (v : ℤ) = (u : ℤ) := by
  constructor
  · rintro ⟨hmod, p, q, hp, hq, heq⟩
    have hp_pos : 0 < p.eval 3 := hp.eval_pos (by decide)
    have hq_pos : 0 < q.eval 3 := hq.eval_pos (by decide)
    refine ⟨hmod, (p.eval 3).toNat, ?_, (q.eval 3).toNat, ?_, ?_⟩
    · refine ⟨p, hp, ?_⟩
      exact Int.toNat_of_nonneg hp_pos.le
    · refine ⟨q, hq, ?_⟩
      exact Int.toNat_of_nonneg hq_pos.le
    · rw [Int.toNat_of_nonneg hp_pos.le, Int.toNat_of_nonneg hq_pos.le]
      exact heq
  · rintro ⟨hmod, u, ⟨p, hp, hu⟩, v, ⟨q, hq, hv⟩, heq⟩
    refine ⟨hmod, p, q, hp, hq, ?_⟩
    rw [← hu, ← hv]
    exact heq

/-- Every element of $\mathcal{A}/\mathcal{A}$ is strictly positive. -/
theorem pos_of_mem_ternaryQuotientSet {m : ℤ} (hm : m ∈ ternaryQuotientSet) : 0 < m := by
  obtain ⟨_, p, q, hp, hq, heq⟩ := hm
  have hp_pos : 0 < p.eval 3 := hp.eval_pos (by decide)
  have hq_pos : 0 < q.eval 3 := hq.eval_pos (by decide)
  nlinarith

/-- Congruence modulo $3$ for elements of $\mathcal{A}/\mathcal{A}$. -/
theorem modEq_one_of_mem_ternaryQuotientSet {m : ℤ} (hm : m ∈ ternaryQuotientSet) :
    m ≡ 1 [ZMOD 3] := hm.1

end CoreSets

/-! ### Reduction of Integer Quotients of Sums of Distinct Powers of Three -/

section Reduction

private lemma sum_pow_three_factor_min {S : Finset ℕ} (hS : S.Nonempty) :
    ∃ T : Finset ℕ, 0 ∈ T ∧ ∑ a ∈ S, 3 ^ a = 3 ^ S.min' hS * ∑ x ∈ T, 3 ^ x := by
  let a₀ := S.min' hS
  refine ⟨S.image (fun a ↦ a - a₀), ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨a₀, Finset.min'_mem S hS, Nat.sub_self a₀⟩
  · have hinj : Set.InjOn (fun a ↦ a - a₀) S := by
      intro a ha b hb hab
      have ha' : a₀ ≤ a := Finset.min'_le S a ha
      have hb' : a₀ ≤ b := Finset.min'_le S b hb
      dsimp only at hab
      omega
    rw [Finset.sum_image hinj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha' : a₀ ≤ a := Finset.min'_le S a ha
    rw [← pow_add, Nat.add_sub_of_le ha']

/-- Reduction of an integer quotient of sums of distinct powers of $3$:
if $m = \bigl(\sum_{a \in S_1} 3^a\bigr) / \bigl(\sum_{b \in S_2} 3^b\bigr) \in \mathbb{Z}$ for
nonempty finite sets $S_1, S_2 \subseteq \mathbb{N}$, then $m > 0$, $\min S_2 \le \min S_1$, and
writing $k = \min S_1 - \min S_2$ and $m_1 = m / 3^k$ gives $m = 3^k m_1$ with
$m_1 \in \mathcal{A}/\mathcal{A}$, and $m \equiv 1 \pmod{3}$ if and only if $\min S_1 = \min S_2$.
-/
theorem eq_three_pow_mul_of_sum_pow_div_sum_pow {S₁ S₂ : Finset ℕ}
    (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty) {m : ℤ}
    (hm : (m : ℚ) = (∑ a ∈ S₁, (3 : ℚ) ^ a) / (∑ b ∈ S₂, (3 : ℚ) ^ b)) :
    0 < m ∧ S₂.min' hS₂ ≤ S₁.min' hS₁ ∧
      let k := S₁.min' hS₁ - S₂.min' hS₂
      let m₁ := m / (3 : ℤ) ^ k
      m = (3 : ℤ) ^ k * m₁ ∧ m₁ ∈ ternaryQuotientSet ∧
        (m ≡ 1 [ZMOD 3] ↔ S₁.min' hS₁ = S₂.min' hS₂) := by
  obtain ⟨T₁, h0₁, hsum₁⟩ := sum_pow_three_factor_min hS₁
  obtain ⟨T₂, h0₂, hsum₂⟩ := sum_pow_three_factor_min hS₂
  set a₀ := S₁.min' hS₁
  set b₀ := S₂.min' hS₂
  set u : ℕ := ∑ x ∈ T₁, 3 ^ x
  set v : ℕ := ∑ y ∈ T₂, 3 ^ y
  have hu_mem : u ∈ ternaryDistinctPowSet :=
    (mem_ternaryDistinctPowSet_iff_finset u).mpr ⟨T₁, h0₁, rfl⟩
  have hv_mem : v ∈ ternaryDistinctPowSet :=
    (mem_ternaryDistinctPowSet_iff_finset v).mpr ⟨T₂, h0₂, rfl⟩
  have hu_dig := (mem_ternaryDistinctPowSet_iff_digits u).mp hu_mem
  have hv_dig := (mem_ternaryDistinctPowSet_iff_digits v).mp hv_mem
  have hu_pos : 0 < u := hu_dig.1
  have hv_pos : 0 < v := hv_dig.1
  have hu_mod : (u : ℤ) ≡ 1 [ZMOD 3] := by
    change (u : ℤ) % 3 = 1 % 3
    omega
  have hv_mod : (v : ℤ) ≡ 1 [ZMOD 3] := by
    change (v : ℤ) % 3 = 1 % 3
    omega
  have hden_pos : (0 : ℚ) < ∑ b ∈ S₂, (3 : ℚ) ^ b := by
    refine Finset.sum_pos (fun b _ ↦ by positivity) hS₂
  have hrat_mul : (m : ℚ) * (∑ b ∈ S₂, (3 : ℚ) ^ b) = ∑ a ∈ S₁, (3 : ℚ) ^ a :=
    (eq_div_iff hden_pos.ne').mp hm
  have hcast₁ : (∑ a ∈ S₁, (3 : ℚ) ^ a) = ((3 ^ a₀ * u : ℕ) : ℚ) := by
    rw [← hsum₁]
    push_cast
    rfl
  have hcast₂ : (∑ b ∈ S₂, (3 : ℚ) ^ b) = ((3 ^ b₀ * v : ℕ) : ℚ) := by
    rw [← hsum₂]
    push_cast
    rfl
  rw [hcast₁, hcast₂] at hrat_mul
  have hint_mul : m * ((3 : ℤ) ^ b₀ * (v : ℤ)) = (3 : ℤ) ^ a₀ * (u : ℤ) := by
    exact_mod_cast hrat_mul
  have hu_pos_int : (0 : ℤ) < (u : ℤ) := Int.natCast_pos.mpr hu_pos
  have hv_pos_int : (0 : ℤ) < (v : ℤ) := Int.natCast_pos.mpr hv_pos
  have h1_pos : (0 : ℤ) < (3 : ℤ) ^ a₀ * (u : ℤ) := mul_pos (by positivity) hu_pos_int
  have h2_pos : (0 : ℤ) < (3 : ℤ) ^ b₀ * (v : ℤ) := mul_pos (by positivity) hv_pos_int
  have hm_pos : 0 < m := by nlinarith
  have hba : b₀ ≤ a₀ := by
    by_contra hlt
    have hab : a₀ < b₀ := Nat.lt_of_not_ge hlt
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hab
    have hexp : (3 : ℤ) ^ b₀ = (3 : ℤ) ^ a₀ * (3 : ℤ) ^ (d + 1) := by
      rw [hd, add_assoc, pow_add]
    rw [hexp] at hint_mul
    have hmul' : (3 : ℤ) ^ a₀ * (m * (3 : ℤ) ^ (d + 1) * (v : ℤ)) = (3 : ℤ) ^ a₀ * (u : ℤ) := by
      linarith
    have hcancel := mul_left_cancel₀ (pow_ne_zero a₀ (by decide : (3 : ℤ) ≠ 0)) hmul'
    have h3dvd : (3 : ℤ) ∣ (u : ℤ) := by
      refine ⟨m * (3 : ℤ) ^ d * (v : ℤ), ?_⟩
      rw [← hcancel, pow_succ]
      ring
    omega
  let k := a₀ - b₀
  have hak : a₀ = b₀ + k := (Nat.add_sub_of_le hba).symm
  have hcancel_b : m * (v : ℤ) = (3 : ℤ) ^ k * (u : ℤ) := by
    rw [hak, pow_add] at hint_mul
    have hmul' : (3 : ℤ) ^ b₀ * (m * (v : ℤ)) = (3 : ℤ) ^ b₀ * ((3 : ℤ) ^ k * (u : ℤ)) := by
      linarith
    exact mul_left_cancel₀ (pow_ne_zero b₀ (by decide : (3 : ℤ) ≠ 0)) hmul'
  have hcop : IsCoprime ((3 : ℤ) ^ k) (v : ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_pow, Int.natAbs_natCast]
    have hcop3v : Nat.Coprime 3 v := by
      refine Nat.prime_three.coprime_iff_not_dvd.mpr ?_
      omega
    exact hcop3v.pow_left k
  have hdvd_m : (3 : ℤ) ^ k ∣ m := hcop.dvd_of_dvd_mul_right ⟨(u : ℤ), hcancel_b⟩
  let m₁ := m / (3 : ℤ) ^ k
  have hm_eq : m = (3 : ℤ) ^ k * m₁ := (Int.mul_ediv_cancel' hdvd_m).symm
  have hm₁_mul : m₁ * (v : ℤ) = (u : ℤ) := by
    rw [hm_eq] at hcancel_b
    have hmul' : (3 : ℤ) ^ k * (m₁ * (v : ℤ)) = (3 : ℤ) ^ k * (u : ℤ) := by linarith
    exact mul_left_cancel₀ (pow_ne_zero k (by decide : (3 : ℤ) ≠ 0)) hmul'
  have hm₁_mod : m₁ ≡ 1 [ZMOD 3] := by
    have h1 : m₁ * (v : ℤ) ≡ m₁ * 1 [ZMOD 3] := Int.ModEq.mul_left m₁ hv_mod
    rw [mul_one, hm₁_mul] at h1
    exact h1.symm.trans hu_mod
  have hm₁_mem : m₁ ∈ ternaryQuotientSet :=
    (mem_ternaryQuotientSet_iff_exists_distinctPow m₁).mpr
      ⟨hm₁_mod, u, hu_mem, v, hv_mem, hm₁_mul⟩
  have hmod_iff : m ≡ 1 [ZMOD 3] ↔ a₀ = b₀ := by
    constructor
    · intro hmod
      by_contra hne
      have hk_pos : 0 < k := Nat.sub_pos_of_lt (lt_of_le_of_ne hba (Ne.symm hne))
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
      have h3dvd : (3 : ℤ) ∣ m := ⟨(3 : ℤ) ^ j * m₁, by rw [hm_eq, hj, pow_succ']; ring⟩
      have hm0 : m % 3 = 0 := Int.emod_eq_zero_of_dvd h3dvd
      change m % 3 = 1 % 3 at hmod
      omega
    · intro heq
      have hk0 : k = 0 := Nat.sub_eq_zero_of_le heq.le
      rw [hm_eq, hk0, pow_zero, one_mul]
      exact hm₁_mod
  exact ⟨hm_pos, hba, hm_eq, hm₁_mem, hmod_iff⟩

/-- Converse to `Papers.arxiv_2308_07252.eq_three_pow_mul_of_sum_pow_div_sum_pow`: every
$m \in \mathcal{A}/\mathcal{A}$ is a quotient of sums of distinct powers of $3$ containing $3^0$. -/
theorem sum_pow_div_sum_pow_of_mem_ternaryQuotientSet {m : ℤ} (hm : m ∈ ternaryQuotientSet) :
    ∃ S₁ S₂ : Finset ℕ, 0 ∈ S₁ ∧ 0 ∈ S₂ ∧
      (m : ℚ) = (∑ a ∈ S₁, (3 : ℚ) ^ a) / (∑ b ∈ S₂, (3 : ℚ) ^ b) := by
  obtain ⟨_, u, hu, v, hv, heq⟩ := (mem_ternaryQuotientSet_iff_exists_distinctPow m).mp hm
  obtain ⟨S₁, h0₁, hsum₁⟩ := (mem_ternaryDistinctPowSet_iff_finset u).mp hu
  obtain ⟨S₂, h0₂, hsum₂⟩ := (mem_ternaryDistinctPowSet_iff_finset v).mp hv
  refine ⟨S₁, S₂, h0₁, h0₂, ?_⟩
  have hden_pos : (0 : ℚ) < ∑ b ∈ S₂, (3 : ℚ) ^ b :=
    Finset.sum_pos (fun b _ ↦ by positivity) ⟨0, h0₂⟩
  rw [eq_div_iff hden_pos.ne']
  have h1 : (∑ a ∈ S₁, (3 : ℚ) ^ a) = (u : ℚ) := by
    rw [← hsum₁]
    push_cast
    rfl
  have h2 : (∑ b ∈ S₂, (3 : ℚ) ^ b) = (v : ℚ) := by
    rw [← hsum₂]
    push_cast
    rfl
  rw [h1, h2]
  exact_mod_cast heq

/-- Shifted converse to `Papers.arxiv_2308_07252.eq_three_pow_mul_of_sum_pow_div_sum_pow`: for
every $k \in
\mathbb{N}$ and $m_1 \in \mathcal{A}/\mathcal{A}$, $3^k m_1$ is a quotient of sums of distinct
powers of $3$ with $\min S_1 = k$ and $\min S_2 = 0$. -/
theorem pow_mul_sum_pow_div_sum_pow_of_mem_ternaryQuotientSet (k : ℕ) {m₁ : ℤ}
    (hm₁ : m₁ ∈ ternaryQuotientSet) :
    ∃ S₁ S₂ : Finset ℕ, ∃ hS₁ : S₁.Nonempty, ∃ hS₂ : S₂.Nonempty,
      S₁.min' hS₁ = k ∧ S₂.min' hS₂ = 0 ∧
        ((3 : ℤ) ^ k * m₁ : ℚ) = (∑ a ∈ S₁, (3 : ℚ) ^ a) / (∑ b ∈ S₂, (3 : ℚ) ^ b) := by
  obtain ⟨T₁, S₂, h0₁, h0₂, hdiv⟩ := sum_pow_div_sum_pow_of_mem_ternaryQuotientSet hm₁
  let S₁ := T₁.image (fun a ↦ a + k)
  have hS₁ : S₁.Nonempty := ⟨k, Finset.mem_image.mpr ⟨0, h0₁, Nat.zero_add k⟩⟩
  have hS₂ : S₂.Nonempty := ⟨0, h0₂⟩
  have hmin₁ : S₁.min' hS₁ = k := by
    apply le_antisymm
    · exact Finset.min'_le S₁ k (Finset.mem_image.mpr ⟨0, h0₁, Nat.zero_add k⟩)
    · refine Finset.le_min' S₁ hS₁ k fun a ha ↦ ?_
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ha
      omega
  have hmin₂ : S₂.min' hS₂ = 0 := by
    apply le_antisymm
    · exact Finset.min'_le S₂ 0 h0₂
    · exact Finset.le_min' S₂ hS₂ 0 fun _ _ ↦ Nat.zero_le _
  refine ⟨S₁, S₂, hS₁, hS₂, hmin₁, hmin₂, ?_⟩
  have hinj : Set.InjOn (fun a ↦ a + k) T₁ := fun x _ y _ h ↦ by dsimp only at h; omega
  have hsum₁ : (∑ a ∈ S₁, (3 : ℚ) ^ a) = (3 : ℚ) ^ k * ∑ a ∈ T₁, (3 : ℚ) ^ a := by
    rw [Finset.sum_image hinj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [pow_add, mul_comm]
  calc
    ((3 : ℤ) ^ k * m₁ : ℚ) = (3 : ℚ) ^ k * (m₁ : ℚ) := by push_cast; rfl
    _ = (3 : ℚ) ^ k * ((∑ a ∈ T₁, (3 : ℚ) ^ a) / (∑ b ∈ S₂, (3 : ℚ) ^ b)) := by rw [hdiv]
    _ = (∑ a ∈ S₁, (3 : ℚ) ^ a) / (∑ b ∈ S₂, (3 : ℚ) ^ b) := by rw [mul_div_assoc', hsum₁]

end Reduction

/-! ### Universal, Trivial Universal, and Local Representations -/

section Representations

/-- A pair of Newman polynomials $(p, q)$ is a **ternary quotient representation** of $m \in
\mathbb{Z}$ if $m \cdot q(3) = p(3)$. -/
def IsTernaryQuotientRep (m : ℤ) (p q : ℤ[X]) : Prop :=
  p.IsNewmanPoly ∧ q.IsNewmanPoly ∧ m * q.eval 3 = p.eval 3

/-- Unfolding equation for `Papers.arxiv_2308_07252.IsTernaryQuotientRep`. -/
theorem isTernaryQuotientRep_def (m : ℤ) (p q : ℤ[X]) :
    IsTernaryQuotientRep m p q ↔ p.IsNewmanPoly ∧ q.IsNewmanPoly ∧ m * q.eval 3 = p.eval 3 :=
  Iff.rfl

/-- Characterization of `Papers.arxiv_2308_07252.IsTernaryQuotientRep` with explicit polynomial
coefficients. -/
theorem isTernaryQuotientRep_iff (m : ℤ) (p q : ℤ[X]) :
    IsTernaryQuotientRep m p q ↔
      (∀ k, p.coeff k = 0 ∨ p.coeff k = 1) ∧ p.coeff 0 = 1 ∧
      (∀ k, q.coeff k = 0 ∨ q.coeff k = 1) ∧ q.coeff 0 = 1 ∧ m * q.eval 3 = p.eval 3 := by
  rw [isTernaryQuotientRep_def, isNewmanPoly_iff, isNewmanPoly_iff]
  tauto

/-- Every integer admitting a ternary quotient representation satisfies $m \equiv 1 \pmod{3}$. -/
theorem IsTernaryQuotientRep.modEq_one {m : ℤ} {p q : ℤ[X]}
    (h : IsTernaryQuotientRep m p q) : m ≡ 1 [ZMOD 3] := by
  have hp_mod : p.eval 3 ≡ 1 [ZMOD 3] := h.1.eval_modEq_one 3
  have hq_mod : q.eval 3 ≡ 1 [ZMOD 3] := h.2.1.eval_modEq_one 3
  have h1 : m * q.eval 3 ≡ m * 1 [ZMOD 3] := Int.ModEq.mul_left m hq_mod
  rw [mul_one, h.2.2] at h1
  exact h1.symm.trans hp_mod

/-- Every integer admitting a ternary quotient representation is strictly positive. -/
theorem IsTernaryQuotientRep.pos {m : ℤ} {p q : ℤ[X]}
    (h : IsTernaryQuotientRep m p q) : 0 < m := by
  have hp_pos : 0 < p.eval 3 := h.1.eval_pos (by decide)
  have hq_pos : 0 < q.eval 3 := h.2.1.eval_pos (by decide)
  nlinarith [h.2.2]

/-- Every integer admitting a ternary quotient representation belongs to $\mathcal{A}/\mathcal{A}$.
-/
theorem IsTernaryQuotientRep.mem_ternaryQuotientSet {m : ℤ} {p q : ℤ[X]}
    (h : IsTernaryQuotientRep m p q) : m ∈ ternaryQuotientSet :=
  ⟨h.modEq_one, p, q, h.1, h.2.1, h.2.2⟩

/-- Natural-number positivity from a ternary quotient representation of `(n : ℤ)`. -/
theorem IsTernaryQuotientRep.nat_pos {n : ℕ} {p q : ℤ[X]}
    (h : IsTernaryQuotientRep (n : ℤ) p q) : 0 < n :=
  Int.natCast_pos.mp h.pos

/-- Positivity of `m.toNat` from a ternary quotient representation of `m : ℤ`. -/
theorem IsTernaryQuotientRep.toNat_pos {m : ℤ} {p q : ℤ[X]}
    (h : IsTernaryQuotientRep m p q) : 0 < m.toNat :=
  Int.lt_toNat.mpr h.pos

/-- Real quotient identity `p(3) / q(3) = m` for a ternary quotient representation. -/
theorem IsTernaryQuotientRep.real_div_eq {m : ℤ} {p q : ℤ[X]}
    (h : IsTernaryQuotientRep m p q) :
    ((p.eval 3 : ℤ) : ℝ) / ((q.eval 3 : ℤ) : ℝ) = (m : ℝ) := by
  have hq_pos : (0 : ℝ) < ((q.eval 3 : ℤ) : ℝ) := by exact_mod_cast h.2.1.eval_pos (by decide)
  rw [div_eq_iff hq_pos.ne']
  exact_mod_cast h.2.2.symm

/-- Membership in $\mathcal{A}/\mathcal{A}$ in terms of
`Papers.arxiv_2308_07252.IsTernaryQuotientRep`. -/
theorem mem_ternaryQuotientSet_iff_exists_rep (m : ℤ) :
    m ∈ ternaryQuotientSet ↔ ∃ p q : ℤ[X], IsTernaryQuotientRep m p q :=
  ⟨fun ⟨_, p, q, hp, hq, heq⟩ ↦ ⟨p, q, hp, hq, heq⟩, fun ⟨_, _, h⟩ ↦ h.mem_ternaryQuotientSet⟩

/-- A ternary quotient representation $(p, q)$ of $m$ is **universal** if $q \mid p$ in
$\mathbb{Z}[X]$. -/
def IsUniversalRep (m : ℤ) (p q : ℤ[X]) : Prop :=
  IsTernaryQuotientRep m p q ∧ q ∣ p

/-- Unfolding equation for `Papers.arxiv_2308_07252.IsUniversalRep`. -/
theorem isUniversalRep_def (m : ℤ) (p q : ℤ[X]) :
    IsUniversalRep m p q ↔ IsTernaryQuotientRep m p q ∧ q ∣ p := Iff.rfl

/-- Expanded characterization of `Papers.arxiv_2308_07252.IsUniversalRep`. -/
theorem isUniversalRep_iff (m : ℤ) (p q : ℤ[X]) :
    IsUniversalRep m p q ↔
      p.IsNewmanPoly ∧ q.IsNewmanPoly ∧ m * q.eval 3 = p.eval 3 ∧ q ∣ p := by
  simp only [isUniversalRep_def, isTernaryQuotientRep_def, and_assoc]

/-- Extraction of the underlying `Papers.arxiv_2308_07252.IsTernaryQuotientRep` from
`Papers.arxiv_2308_07252.IsUniversalRep`. -/
theorem IsUniversalRep.toRep {m : ℤ} {p q : ℤ[X]} (h : IsUniversalRep m p q) :
    IsTernaryQuotientRep m p q := h.1

/-- Extraction of polynomial divisibility $q \mid p$ from
`Papers.arxiv_2308_07252.IsUniversalRep`. -/
theorem IsUniversalRep.dvd {m : ℤ} {p q : ℤ[X]} (h : IsUniversalRep m p q) : q ∣ p := h.2

/-- In a universal representation $(p, q)$, $q(x) \mid p(x)$ for every integer $x$. -/
theorem IsUniversalRep.eval_dvd_eval {m : ℤ} {p q : ℤ[X]} (h : IsUniversalRep m p q) (x : ℤ) :
    q.eval x ∣ p.eval x := by
  obtain ⟨t, ht⟩ := h.dvd
  exact ⟨t.eval x, by rw [ht, eval_mul]⟩

/-- A universal representation $(p, q)$ is **trivial** if $q = 1$. -/
def IsTrivialUniversalRep (m : ℤ) (p q : ℤ[X]) : Prop :=
  IsUniversalRep m p q ∧ q = 1

/-- Unfolding equation for `Papers.arxiv_2308_07252.IsTrivialUniversalRep`. -/
theorem isTrivialUniversalRep_def (m : ℤ) (p q : ℤ[X]) :
    IsTrivialUniversalRep m p q ↔ IsUniversalRep m p q ∧ q = 1 := Iff.rfl

/-- Characterization of `Papers.arxiv_2308_07252.IsTrivialUniversalRep`. -/
theorem isTrivialUniversalRep_iff (m : ℤ) (p q : ℤ[X]) :
    IsTrivialUniversalRep m p q ↔ p.IsNewmanPoly ∧ q = 1 ∧ m = p.eval 3 := by
  rw [isTrivialUniversalRep_def, isUniversalRep_iff]
  constructor
  · rintro ⟨⟨hp, -, heq, -⟩, rfl⟩
    refine ⟨hp, rfl, ?_⟩
    simpa using heq
  · rintro ⟨hp, rfl, rfl⟩
    exact ⟨⟨hp, isNewmanPoly_one, by simp, one_dvd p⟩, rfl⟩

/-- Extraction of `Papers.arxiv_2308_07252.IsUniversalRep` from
`Papers.arxiv_2308_07252.IsTrivialUniversalRep`. -/
theorem IsTrivialUniversalRep.toUniversalRep {m : ℤ} {p q : ℤ[X]}
    (h : IsTrivialUniversalRep m p q) : IsUniversalRep m p q := h.1

/-- Every Newman polynomial $p$ gives a trivial universal representation of $p(3)$ with $q = 1$. -/
@[simp]
theorem isTrivialUniversalRep_self_one {p : ℤ[X]} (hp : p.IsNewmanPoly) :
    IsTrivialUniversalRep (p.eval 3) p 1 :=
  (isTrivialUniversalRep_iff _ _ _).mpr ⟨hp, rfl, rfl⟩

/-- A ternary quotient representation $(p, q)$ of $m$ is **local** if $q \nmid p$ in
$\mathbb{Z}[X]$. -/
def IsLocalRep (m : ℤ) (p q : ℤ[X]) : Prop :=
  IsTernaryQuotientRep m p q ∧ ¬ q ∣ p

/-- Unfolding equation for `Papers.arxiv_2308_07252.IsLocalRep`. -/
theorem isLocalRep_def (m : ℤ) (p q : ℤ[X]) :
    IsLocalRep m p q ↔ IsTernaryQuotientRep m p q ∧ ¬ q ∣ p := Iff.rfl

/-- Expanded characterization of `Papers.arxiv_2308_07252.IsLocalRep`. -/
theorem isLocalRep_iff (m : ℤ) (p q : ℤ[X]) :
    IsLocalRep m p q ↔
      p.IsNewmanPoly ∧ q.IsNewmanPoly ∧ m * q.eval 3 = p.eval 3 ∧ ¬ q ∣ p := by
  simp only [isLocalRep_def, isTernaryQuotientRep_def, and_assoc]

/-- Extraction of the underlying `Papers.arxiv_2308_07252.IsTernaryQuotientRep` from
`Papers.arxiv_2308_07252.IsLocalRep`. -/
theorem IsLocalRep.toRep {m : ℤ} {p q : ℤ[X]} (h : IsLocalRep m p q) :
    IsTernaryQuotientRep m p q := h.1

/-- No representation with denominator $q = 1$ is local. -/
@[simp]
theorem not_isLocalRep_one_right (m : ℤ) (p : ℤ[X]) : ¬ IsLocalRep m p 1 :=
  fun h ↦ h.2 (one_dvd p)

/-- Every ternary quotient representation is either universal or local. -/
theorem isUniversalRep_or_isLocalRep {m : ℤ} {p q : ℤ[X]}
    (h : IsTernaryQuotientRep m p q) : IsUniversalRep m p q ∨ IsLocalRep m p q := by
  by_cases hdvd : q ∣ p
  · exact Or.inl ⟨h, hdvd⟩
  · exact Or.inr ⟨h, hdvd⟩

/-- No representation is simultaneously universal and local. -/
theorem not_isLocalRep_of_isUniversalRep {m : ℤ} {p q : ℤ[X]}
    (h : IsUniversalRep m p q) : ¬ IsLocalRep m p q :=
  fun hloc ↦ hloc.2 h.2

/-- An integer $m$ **has a universal representation** if there exist $p, q \in \mathbb{Z}[X]$
forming a universal representation of $m$. -/
def HasUniversalRep (m : ℤ) : Prop :=
  ∃ p q : ℤ[X], IsUniversalRep m p q

/-- Unfolding equation for `Papers.arxiv_2308_07252.HasUniversalRep`. -/
theorem hasUniversalRep_def (m : ℤ) :
    HasUniversalRep m ↔ ∃ p q : ℤ[X], IsUniversalRep m p q := Iff.rfl

/-- Characterization of `Papers.arxiv_2308_07252.HasUniversalRep`. -/
@[simp, grind =]
theorem hasUniversalRep_iff (m : ℤ) :
    HasUniversalRep m ↔ ∃ p q : ℤ[X], IsUniversalRep m p q := Iff.rfl

/-- Every element of $\mathcal{A}$ admits a universal representation. -/
theorem hasUniversalRep_of_mem_ternaryDistinctPowSet {m : ℕ}
    (hm : m ∈ ternaryDistinctPowSet) : HasUniversalRep (m : ℤ) := by
  obtain ⟨p, hp, hpe⟩ := (mem_ternaryDistinctPowSet_iff m).mp hm
  exact ⟨p, 1, ⟨hp, isNewmanPoly_one, by simp [hpe]⟩, one_dvd p⟩

/-- An integer $m$ **has a local representation** if there exist $p, q \in \mathbb{Z}[X]$ forming a
local representation of $m$. -/
def HasLocalRep (m : ℤ) : Prop :=
  ∃ p q : ℤ[X], IsLocalRep m p q

/-- Unfolding equation for `Papers.arxiv_2308_07252.HasLocalRep`. -/
theorem hasLocalRep_def (m : ℤ) :
    HasLocalRep m ↔ ∃ p q : ℤ[X], IsLocalRep m p q := Iff.rfl

/-- Characterization of `Papers.arxiv_2308_07252.HasLocalRep`. -/
@[simp, grind =]
theorem hasLocalRep_iff (m : ℤ) :
    HasLocalRep m ↔ ∃ p q : ℤ[X], IsLocalRep m p q := Iff.rfl

/-- An integer $m$ **has only universal representations** if $m \in \mathcal{A}/\mathcal{A}$ and
every ternary quotient representation of $m$ is universal. -/
def HasOnlyUniversalReps (m : ℤ) : Prop :=
  m ∈ ternaryQuotientSet ∧ ∀ p q : ℤ[X], IsTernaryQuotientRep m p q → IsUniversalRep m p q

/-- Unfolding equation for `Papers.arxiv_2308_07252.HasOnlyUniversalReps`. -/
theorem hasOnlyUniversalReps_def (m : ℤ) :
    HasOnlyUniversalReps m ↔
      m ∈ ternaryQuotientSet ∧ ∀ p q : ℤ[X], IsTernaryQuotientRep m p q → IsUniversalRep m p q :=
  Iff.rfl

/-- Characterization of `Papers.arxiv_2308_07252.HasOnlyUniversalReps` in terms of polynomial
divisibility. -/
theorem hasOnlyUniversalReps_iff (m : ℤ) :
    HasOnlyUniversalReps m ↔
      (∃ p q : ℤ[X], IsTernaryQuotientRep m p q) ∧
        ∀ p q : ℤ[X], IsTernaryQuotientRep m p q → q ∣ p := by
  rw [hasOnlyUniversalReps_def, mem_ternaryQuotientSet_iff_exists_rep]
  constructor
  · rintro ⟨hex, hall⟩
    exact ⟨hex, fun p q h ↦ (hall p q h).2⟩
  · rintro ⟨hex, hall⟩
    exact ⟨hex, fun p q h ↦ ⟨h, hall p q h⟩⟩

/-- Every integer having only universal representations belongs to $\mathcal{A}/\mathcal{A}$. -/
theorem HasOnlyUniversalReps.mem_ternaryQuotientSet {m : ℤ} (h : HasOnlyUniversalReps m) :
    m ∈ ternaryQuotientSet := h.1

/-- Every integer having only universal representations admits at least one universal
representation. -/
theorem HasOnlyUniversalReps.hasUniversalRep {m : ℤ} (h : HasOnlyUniversalReps m) :
    HasUniversalRep m := by
  obtain ⟨p, q, hrep⟩ := (mem_ternaryQuotientSet_iff_exists_rep m).mp h.1
  exact ⟨p, q, h.2 p q hrep⟩

/-- An integer with only universal representations admits no local representation. -/
theorem HasOnlyUniversalReps.not_hasLocalRep {m : ℤ} (h : HasOnlyUniversalReps m) :
    ¬ HasLocalRep m := by
  rintro ⟨p, q, hloc⟩
  exact not_isLocalRep_of_isUniversalRep (h.2 p q hloc.1) hloc

/-- An integer $m$ **has only local representations** if $m \in \mathcal{A}/\mathcal{A}$ and every
ternary quotient representation of $m$ is local. -/
def HasOnlyLocalReps (m : ℤ) : Prop :=
  m ∈ ternaryQuotientSet ∧ ∀ p q : ℤ[X], IsTernaryQuotientRep m p q → IsLocalRep m p q

/-- Unfolding equation for `Papers.arxiv_2308_07252.HasOnlyLocalReps`. -/
theorem hasOnlyLocalReps_def (m : ℤ) :
    HasOnlyLocalReps m ↔
      m ∈ ternaryQuotientSet ∧ ∀ p q : ℤ[X], IsTernaryQuotientRep m p q → IsLocalRep m p q :=
  Iff.rfl

/-- Characterization of `Papers.arxiv_2308_07252.HasOnlyLocalReps` in terms of non-divisibility.
-/
theorem hasOnlyLocalReps_iff (m : ℤ) :
    HasOnlyLocalReps m ↔
      (∃ p q : ℤ[X], IsTernaryQuotientRep m p q) ∧
        ∀ p q : ℤ[X], IsTernaryQuotientRep m p q → ¬ q ∣ p := by
  rw [hasOnlyLocalReps_def, mem_ternaryQuotientSet_iff_exists_rep]
  constructor
  · rintro ⟨hex, hall⟩
    exact ⟨hex, fun p q h ↦ (hall p q h).2⟩
  · rintro ⟨hex, hall⟩
    exact ⟨hex, fun p q h ↦ ⟨h, hall p q h⟩⟩

/-- Every integer having only local representations belongs to $\mathcal{A}/\mathcal{A}$. -/
theorem HasOnlyLocalReps.mem_ternaryQuotientSet {m : ℤ} (h : HasOnlyLocalReps m) :
    m ∈ ternaryQuotientSet := h.1

/-- Every integer having only local representations admits at least one local representation. -/
theorem HasOnlyLocalReps.hasLocalRep {m : ℤ} (h : HasOnlyLocalReps m) : HasLocalRep m := by
  obtain ⟨p, q, hrep⟩ := (mem_ternaryQuotientSet_iff_exists_rep m).mp h.1
  exact ⟨p, q, h.2 p q hrep⟩

/-- An integer with only local representations admits no universal representation. -/
theorem HasOnlyLocalReps.not_hasUniversalRep {m : ℤ} (h : HasOnlyLocalReps m) :
    ¬ HasUniversalRep m := by
  rintro ⟨p, q, huniv⟩
  exact not_isLocalRep_of_isUniversalRep huniv (h.2 p q huniv.1)

end Representations

/-! ### Feasible Intervals and Degree Relation (`T:feasible`) -/

section FeasibleIntervals

/-- For $r \in \mathbb{Z}$, the $r$-th feasible open interval
$\mathcal{I}_r = \bigl(\tfrac{2}{3} \cdot 3^r, \tfrac{3}{2} \cdot 3^r\bigr) \subseteq \mathbb{R}$.
-/
noncomputable def feasibleInterval (r : ℤ) : Set ℝ :=
  Set.Ioo ((2 / 3 : ℝ) * (3 : ℝ) ^ r) ((3 / 2 : ℝ) * (3 : ℝ) ^ r)

/-- Unfolding equation for `Papers.arxiv_2308_07252.feasibleInterval`. -/
theorem feasibleInterval_def (r : ℤ) :
    feasibleInterval r = Set.Ioo ((2 / 3 : ℝ) * (3 : ℝ) ^ r) ((3 / 2 : ℝ) * (3 : ℝ) ^ r) := rfl

/-- Membership characterization for `Papers.arxiv_2308_07252.feasibleInterval`. -/
@[simp, grind =]
theorem mem_feasibleInterval_iff (r : ℤ) (x : ℝ) :
    x ∈ feasibleInterval r ↔
      (2 / 3 : ℝ) * (3 : ℝ) ^ r < x ∧ x < (3 / 2 : ℝ) * (3 : ℝ) ^ r := Iff.rfl

/-- Every real number in a feasible interval is strictly positive. -/
theorem pos_of_mem_feasibleInterval {r : ℤ} {x : ℝ} (hx : x ∈ feasibleInterval r) : 0 < x := by
  have hlo : (0 : ℝ) < (2 / 3 : ℝ) * (3 : ℝ) ^ r := by positivity
  exact lt_trans hlo hx.1

/-- Distinct feasible intervals $\mathcal{I}_r$ and $\mathcal{I}_s$ ($r \ne s$) are disjoint. -/
theorem disjoint_feasibleInterval_of_ne {r s : ℤ} (hrs : r ≠ s) :
    Disjoint (feasibleInterval r) (feasibleInterval s) := by
  wlog hlt : r < s
  · exact (this hrs.symm (lt_of_le_of_ne (not_lt.mp hlt) hrs.symm)).symm
  rw [Set.disjoint_left]
  intro x hxr hxs
  have hr1 : r + 1 ≤ s := Int.add_one_le_of_lt hlt
  have hpow : (3 : ℝ) ^ (r + 1) ≤ (3 : ℝ) ^ s := zpow_le_zpow_right₀ (by norm_num) hr1
  have hpow_pos : (0 : ℝ) < (3 : ℝ) ^ r := by positivity
  have hmul : (3 / 2 : ℝ) * (3 : ℝ) ^ r < (2 / 3 : ℝ) * (3 : ℝ) ^ (r + 1) := by
    rw [zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one]
    linarith
  have hle : (2 / 3 : ℝ) * (3 : ℝ) ^ (r + 1) ≤ (2 / 3 : ℝ) * (3 : ℝ) ^ s := by
    linarith
  linarith [hxr.2, hxs.1]

/-- Any integer lying in $\mathcal{I}_r$ is positive and forces $r \ge 0$. -/
theorem nonneg_of_int_mem_feasibleInterval {m r : ℤ} (hm : (m : ℝ) ∈ feasibleInterval r) :
    0 < m ∧ 0 ≤ r := by
  have hm_pos_real : (0 : ℝ) < (m : ℝ) := pos_of_mem_feasibleInterval hm
  have hm_pos : 0 < m := Int.cast_pos.mp hm_pos_real
  have hm_ge_one : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
  have hr_nonneg : 0 ≤ r := by
    by_contra hneg
    have hr_le : r ≤ -1 := Int.le_sub_one_of_lt (not_le.mp hneg)
    have hpow : (3 : ℝ) ^ r ≤ (3 : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hr_le
    have hpow' : (3 : ℝ) ^ (-1 : ℤ) = 1 / 3 := by norm_num
    rw [hpow'] at hpow
    linarith [hm.2]
  exact ⟨hm_pos, hr_nonneg⟩

/-- For any Newman polynomials $p, q \in \mathbb{Z}[X]$, the quotient $p(3) / q(3)$ belongs to the
feasible interval $\mathcal{I}_{\mathrm{natDegree}(p) - \mathrm{natDegree}(q)}$. -/
theorem div_mem_feasibleInterval_of_isNewmanPoly {p q : ℤ[X]}
    (hp : p.IsNewmanPoly) (hq : q.IsNewmanPoly) :
    ((p.eval 3 : ℤ) : ℝ) / ((q.eval 3 : ℤ) : ℝ) ∈
      feasibleInterval ((p.natDegree : ℤ) - (q.natDegree : ℤ)) := by
  have hp_lo : (3 : ℝ) ^ p.natDegree ≤ ((p.eval 3 : ℤ) : ℝ) := by
    exact_mod_cast hp.eval_ge_pow (by decide : (1 : ℤ) ≤ 3)
  have hq_lo : (3 : ℝ) ^ q.natDegree ≤ ((q.eval 3 : ℤ) : ℝ) := by
    exact_mod_cast hq.eval_ge_pow (by decide : (1 : ℤ) ≤ 3)
  have hp_hi_raw := hp.eval_lt_div_sub_one_mul_pow (by decide : (2 : ℤ) ≤ 3)
  have hq_hi_raw := hq.eval_lt_div_sub_one_mul_pow (by decide : (2 : ℤ) ≤ 3)
  have h3 : ((3 : ℤ) : ℝ) / (((3 : ℤ) : ℝ) - 1) = (3 / 2 : ℝ) := by norm_num
  have h3pow_p : (((3 : ℤ) : ℝ) ^ p.natDegree) = (3 : ℝ) ^ p.natDegree := by norm_num
  have h3pow_q : (((3 : ℤ) : ℝ) ^ q.natDegree) = (3 : ℝ) ^ q.natDegree := by norm_num
  have hp_hi : ((p.eval 3 : ℤ) : ℝ) < (3 / 2 : ℝ) * (3 : ℝ) ^ p.natDegree := by
    rwa [h3, h3pow_p] at hp_hi_raw
  have hq_hi : ((q.eval 3 : ℤ) : ℝ) < (3 / 2 : ℝ) * (3 : ℝ) ^ q.natDegree := by
    rwa [h3, h3pow_q] at hq_hi_raw
  have hq_pos : (0 : ℝ) < ((q.eval 3 : ℤ) : ℝ) := by exact_mod_cast hq.eval_pos (by decide)
  have hp_pow_pos : (0 : ℝ) < (3 : ℝ) ^ p.natDegree := by positivity
  have hq_pow_pos : (0 : ℝ) < (3 : ℝ) ^ q.natDegree := by positivity
  have hsub :
      (3 : ℝ) ^ ((p.natDegree : ℤ) - (q.natDegree : ℤ)) =
        (3 : ℝ) ^ p.natDegree / (3 : ℝ) ^ q.natDegree := by
    rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]
  rw [mem_feasibleInterval_iff, hsub]
  constructor
  · have hstep1 :
        (2 / 3 : ℝ) * ((3 : ℝ) ^ p.natDegree / (3 : ℝ) ^ q.natDegree) <
          (3 : ℝ) ^ p.natDegree / ((q.eval 3 : ℤ) : ℝ) := by
      have hdiv_lt : (3 : ℝ) ^ p.natDegree / ((3 / 2 : ℝ) * (3 : ℝ) ^ q.natDegree) <
          (3 : ℝ) ^ p.natDegree / ((q.eval 3 : ℤ) : ℝ) :=
        div_lt_div_of_pos_left hp_pow_pos hq_pos hq_hi
      have heq :
          (2 / 3 : ℝ) * ((3 : ℝ) ^ p.natDegree / (3 : ℝ) ^ q.natDegree) =
            (3 : ℝ) ^ p.natDegree / ((3 / 2 : ℝ) * (3 : ℝ) ^ q.natDegree) := by
        ring
      rwa [heq]
    have hstep2 :
        (3 : ℝ) ^ p.natDegree / ((q.eval 3 : ℤ) : ℝ) ≤
          ((p.eval 3 : ℤ) : ℝ) / ((q.eval 3 : ℤ) : ℝ) :=
      div_le_div_of_nonneg_right hp_lo hq_pos.le
    exact lt_of_lt_of_le hstep1 hstep2
  · have hstep1 :
        ((p.eval 3 : ℤ) : ℝ) / ((q.eval 3 : ℤ) : ℝ) ≤
          ((p.eval 3 : ℤ) : ℝ) / (3 : ℝ) ^ q.natDegree :=
      div_le_div_of_nonneg_left (le_trans hp_pow_pos.le hp_lo) hq_pow_pos hq_lo
    have hstep2 :
        ((p.eval 3 : ℤ) : ℝ) / (3 : ℝ) ^ q.natDegree <
          (3 / 2 : ℝ) * ((3 : ℝ) ^ p.natDegree / (3 : ℝ) ^ q.natDegree) := by
      have hdiv_lt :
          ((p.eval 3 : ℤ) : ℝ) / (3 : ℝ) ^ q.natDegree <
            ((3 / 2 : ℝ) * (3 : ℝ) ^ p.natDegree) / (3 : ℝ) ^ q.natDegree :=
        div_lt_div_of_pos_right hp_hi hq_pow_pos
      have heq :
          ((3 / 2 : ℝ) * (3 : ℝ) ^ p.natDegree) / (3 : ℝ) ^ q.natDegree =
            (3 / 2 : ℝ) * ((3 : ℝ) ^ p.natDegree / (3 : ℝ) ^ q.natDegree) := by
        ring
      rwa [heq] at hdiv_lt
    exact lt_of_le_of_lt hstep1 hstep2

/-- **Feasible-interval necessary condition (Part 1)**: every element of $\mathcal{A}/\mathcal{A}$
lies in $\mathcal{I}_r$ for some integer $r \ge 0$. -/
theorem mem_feasibleInterval_of_mem_ternaryQuotientSet {m : ℤ} (hm : m ∈ ternaryQuotientSet) :
    ∃ r : ℤ, 0 ≤ r ∧ (m : ℝ) ∈ feasibleInterval r := by
  obtain ⟨p, q, hrep⟩ := (mem_ternaryQuotientSet_iff_exists_rep m).mp hm
  let r : ℤ := (p.natDegree : ℤ) - (q.natDegree : ℤ)
  have hm_mem : (m : ℝ) ∈ feasibleInterval r := by
    rw [← hrep.real_div_eq]
    exact div_mem_feasibleInterval_of_isNewmanPoly hrep.1 hrep.2.1
  exact ⟨r, (nonneg_of_int_mem_feasibleInterval hm_mem).2, hm_mem⟩

/-- Integer-degree relation for a ternary quotient representation whose value lies in
$\mathcal{I}_r$. -/
theorem natDegree_cast_eq_of_isTernaryQuotientRep_mem_feasibleInterval {m r : ℤ} {p q : ℤ[X]}
    (hrep : IsTernaryQuotientRep m p q) (hm : (m : ℝ) ∈ feasibleInterval r) :
    (p.natDegree : ℤ) = (q.natDegree : ℤ) + r := by
  have hm' : (m : ℝ) ∈ feasibleInterval ((p.natDegree : ℤ) - (q.natDegree : ℤ)) := by
    rw [← hrep.real_div_eq]
    exact div_mem_feasibleInterval_of_isNewmanPoly hrep.1 hrep.2.1
  have hr_eq : r = (p.natDegree : ℤ) - (q.natDegree : ℤ) := by
    by_contra hne
    exact Set.disjoint_left.mp (disjoint_feasibleInterval_of_ne hne) hm hm'
  omega

/-- Natural-degree relation for a ternary quotient representation whose value lies in
$\mathcal{I}_r$. -/
theorem natDegree_eq_of_isTernaryQuotientRep_mem_feasibleInterval {m r : ℤ} {p q : ℤ[X]}
    (hrep : IsTernaryQuotientRep m p q) (hm : (m : ℝ) ∈ feasibleInterval r) :
    p.natDegree = q.natDegree + r.toNat := by
  have hr_nonneg : 0 ≤ r := (nonneg_of_int_mem_feasibleInterval hm).2
  have hcast := natDegree_cast_eq_of_isTernaryQuotientRep_mem_feasibleInterval hrep hm
  omega

/-- **Feasible-interval degree relation (Part 2)**: if $(p, q)$ is a ternary quotient
representation of $m \in \mathcal{I}_r$, then $r \ge 0$ and there exists $e \in \mathbb{N}$ such
that $p \in \mathcal{P}_{e + r}$ and $q \in \mathcal{P}_e$. -/
theorem exists_isNewmanPolyOfDeg_of_isTernaryQuotientRep {m r : ℤ} {p q : ℤ[X]}
    (hrep : IsTernaryQuotientRep m p q) (hm : (m : ℝ) ∈ feasibleInterval r) :
    0 ≤ r ∧ ∃ e : ℕ, isNewmanPolyOfDeg (e + r.toNat) p ∧ isNewmanPolyOfDeg e q := by
  have hr_nonneg : 0 ≤ r := (nonneg_of_int_mem_feasibleInterval hm).2
  have hdeg := natDegree_eq_of_isTernaryQuotientRep_mem_feasibleInterval hrep hm
  exact ⟨hr_nonneg, q.natDegree, ⟨hrep.1, hdeg⟩, ⟨hrep.2.1, rfl⟩⟩

end FeasibleIntervals

/-! ### Introductory Examples -/

section Examples

private lemma not_dvd_of_eval_not_dvd {p q : ℤ[X]} (x : ℤ) (h : ¬ q.eval x ∣ p.eval x) :
    ¬ q ∣ p :=
  fun ⟨t, ht⟩ ↦ h ⟨t.eval x, by rw [ht, eval_mul]⟩

/-- The integer $2$ does not belong to $\mathcal{A}/\mathcal{A}$ because $2 \not\equiv 1 \pmod{3}$.
-/
theorem two_notMem_ternaryQuotientSet : (2 : ℤ) ∉ ternaryQuotientSet := by
  intro hm
  have hmod : (2 : ℤ) ≡ 1 [ZMOD 3] := modEq_one_of_mem_ternaryQuotientSet hm
  change (2 : ℤ) % 3 = 1 % 3 at hmod
  omega

/-- Explicit universal representation $7 = (3^3 + 1)/(3 + 1)$ using Newman polynomials $X^3 + 1$
and $X + 1$. -/
theorem seven_isUniversalRep : IsUniversalRep 7 (X ^ 3 + 1) (X + 1) := by
  refine ⟨⟨isNewmanPoly_X_pow_add_one (by decide), isNewmanPoly_X_add_one, ?_⟩, ?_⟩
  · norm_num [eval_add, eval_pow, eval_X, eval_one]
  · refine ⟨X ^ 2 - X + 1, ?_⟩
    ring

/-- The integer $7$ belongs to $(\mathcal{A}/\mathcal{A}) \setminus \mathcal{A}$: it has the
universal representation $(3^3 + 1)/(3 + 1)$, while its base-$3$ expansion $[21]_3$ contains digit
$2$. -/
theorem seven_mem_ternaryQuotientSet_diff :
    (7 : ℤ) ∈ ternaryQuotientSet ∧ 7 ∉ ternaryDistinctPowSet := by
  refine ⟨seven_isUniversalRep.toRep.mem_ternaryQuotientSet, ?_⟩
  intro hmem
  have hdig := ((mem_ternaryDistinctPowSet_iff_digits 7).mp hmem).2.2
  have h2mem : 2 ∈ Nat.digits 3 7 := by decide
  rcases hdig 2 h2mem with h0 | h1 <;> omega

private lemma isNewmanPoly_of_eq_sum {p : ℤ[X]} {S : Finset ℕ} (h0 : 0 ∈ S)
    (hp : ∑ k ∈ S, (X : ℤ[X]) ^ k = p) : p.IsNewmanPoly :=
  hp ▸ isNewmanPoly_sum_X_pow h0

/-- Introductory local example (`m = 22`): $22 = 814/37 = (3^6 + 3^4 + 3 + 1)/(3^3 + 3^2 + 1)$
gives a local representation via $p(X) = X^6 + X^4 + X + 1$ and $q(X) = X^3 + X^2 + 1$,
satisfying $p(X) = q(X)(X^3 - X^2 + X + 1) + X^3(X - 3)$ and $p(1) = 4$, $q(1) = 3$. -/
theorem example_22_initial_local :
    IsLocalRep 22 (X ^ 6 + X ^ 4 + X + 1) (X ^ 3 + X ^ 2 + 1) ∧
      (X ^ 6 + X ^ 4 + X + 1 : ℤ[X]).eval 3 = 814 ∧
      (X ^ 3 + X ^ 2 + 1 : ℤ[X]).eval 3 = 37 ∧
      (X ^ 6 + X ^ 4 + X + 1 : ℤ[X]) =
        (X ^ 3 + X ^ 2 + 1) * (X ^ 3 - X ^ 2 + X + 1) + X ^ 3 * (X - 3) ∧
      (X ^ 6 + X ^ 4 + X + 1 : ℤ[X]).eval 1 = 4 ∧
      (X ^ 3 + X ^ 2 + 1 : ℤ[X]).eval 1 = 3 := by
  have hp : (X ^ 6 + X ^ 4 + X + 1 : ℤ[X]).IsNewmanPoly :=
    isNewmanPoly_of_eq_sum (S := {6, 4, 1, 0}) (by simp) (by simp [add_assoc])
  have hq : (X ^ 3 + X ^ 2 + 1 : ℤ[X]).IsNewmanPoly :=
    isNewmanPoly_of_eq_sum (S := {3, 2, 0}) (by simp) (by simp [add_assoc])
  refine ⟨⟨⟨hp, hq, ?_⟩, not_dvd_of_eval_not_dvd 1 ?_⟩, ?_, ?_, by ring, ?_, ?_⟩ <;>
    norm_num [eval_add, eval_pow, eval_X, eval_one]

/-- Introductory example (`m = 31`): $31$ admits both the trivial universal representation
$(X^3 + X + 1)/1$ and the local representation
$(X^9 + X^8 + X^2 + X + 1) / (X^6 + X^4 + X^3 + X^2 + 1)$. -/
theorem example_31_trivial_and_local :
    IsTrivialUniversalRep 31 (X ^ 3 + X + 1) 1 ∧
      IsLocalRep 31 (X ^ 9 + X ^ 8 + X ^ 2 + X + 1) (X ^ 6 + X ^ 4 + X ^ 3 + X ^ 2 + 1) := by
  have hp₀ : (X ^ 3 + X + 1 : ℤ[X]).IsNewmanPoly :=
    isNewmanPoly_of_eq_sum (S := {3, 1, 0}) (by simp) (by simp [add_assoc])
  have hp₁ : (X ^ 9 + X ^ 8 + X ^ 2 + X + 1 : ℤ[X]).IsNewmanPoly :=
    isNewmanPoly_of_eq_sum (S := {9, 8, 2, 1, 0}) (by simp) (by simp [add_assoc])
  have hq₁ : (X ^ 6 + X ^ 4 + X ^ 3 + X ^ 2 + 1 : ℤ[X]).IsNewmanPoly :=
    isNewmanPoly_of_eq_sum (S := {6, 4, 3, 2, 0}) (by simp) (by simp [add_assoc])
  constructor
  · exact (isTrivialUniversalRep_iff _ _ _).mpr
      ⟨hp₀, rfl, by norm_num [eval_add, eval_pow, eval_X, eval_one]⟩
  · refine ⟨⟨hp₁, hq₁, ?_⟩, not_dvd_of_eval_not_dvd (-1) ?_⟩
    · norm_num [eval_add, eval_pow, eval_X, eval_one]
    · norm_num [eval_add, eval_pow, eval_X, eval_one]

/-- Introductory example (`m = 37`): $37$ admits both the trivial universal representation
$(X^3 + X^2 + 1)/1$ and the local representation
$(X^{11} + X^{10} + X^9 + X^2 + X + 1) / (X^8 + X^5 + X^4 + X^3 + X + 1)$, with non-divisibility
witnessed at $x = 2$ by $315 \nmid 3591$. -/
theorem example_37_trivial_and_local :
    IsTrivialUniversalRep 37 (X ^ 3 + X ^ 2 + 1) 1 ∧
      IsLocalRep 37 (X ^ 11 + X ^ 10 + X ^ 9 + X ^ 2 + X + 1)
        (X ^ 8 + X ^ 5 + X ^ 4 + X ^ 3 + X + 1) := by
  have hp₀ : (X ^ 3 + X ^ 2 + 1 : ℤ[X]).IsNewmanPoly :=
    isNewmanPoly_of_eq_sum (S := {3, 2, 0}) (by simp) (by simp [add_assoc])
  have hp₁ : (X ^ 11 + X ^ 10 + X ^ 9 + X ^ 2 + X + 1 : ℤ[X]).IsNewmanPoly :=
    isNewmanPoly_of_eq_sum (S := {11, 10, 9, 2, 1, 0}) (by simp) (by simp [add_assoc])
  have hq₁ : (X ^ 8 + X ^ 5 + X ^ 4 + X ^ 3 + X + 1 : ℤ[X]).IsNewmanPoly :=
    isNewmanPoly_of_eq_sum (S := {8, 5, 4, 3, 1, 0}) (by simp) (by simp [add_assoc])
  constructor
  · exact (isTrivialUniversalRep_iff _ _ _).mpr
      ⟨hp₀, rfl, by norm_num [eval_add, eval_pow, eval_X, eval_one]⟩
  · refine ⟨⟨hp₁, hq₁, ?_⟩, not_dvd_of_eval_not_dvd 2 ?_⟩
    · norm_num [eval_add, eval_pow, eval_X, eval_one]
    · norm_num [eval_add, eval_pow, eval_X, eval_one]

/-- Introductory example (`m = 841`): $841$ admits two universal representations with distinct
polynomial quotients: the trivial universal representation with quotient $X^6 + X^4 + X^3 + X + 1$
and a nontrivial universal representation with quotient $X^6 + X^5 - X^4 - 2 X^3 + X + 1$. -/
theorem example_841_two_universal :
    IsTrivialUniversalRep 841 (X ^ 6 + X ^ 4 + X ^ 3 + X + 1) 1 ∧
      IsUniversalRep 841
        (X ^ 15 + X ^ 14 + X ^ 11 + X ^ 5 + X ^ 4 + X ^ 2 + X + 1)
        (X ^ 9 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + 1) ∧
      (X ^ 9 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + 1 : ℤ[X]) ≠ 1 ∧
      (X ^ 15 + X ^ 14 + X ^ 11 + X ^ 5 + X ^ 4 + X ^ 2 + X + 1 : ℤ[X]) =
        (X ^ 9 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + 1) *
          (X ^ 6 + X ^ 5 - X ^ 4 - 2 * X ^ 3 + X + 1) ∧
      (X ^ 6 + X ^ 4 + X ^ 3 + X + 1 : ℤ[X]) ≠ X ^ 6 + X ^ 5 - X ^ 4 - 2 * X ^ 3 + X + 1 := by
  have hp₀ : (X ^ 6 + X ^ 4 + X ^ 3 + X + 1 : ℤ[X]).IsNewmanPoly :=
    isNewmanPoly_of_eq_sum (S := {6, 4, 3, 1, 0}) (by simp) (by simp [add_assoc])
  have hp₁ : (X ^ 15 + X ^ 14 + X ^ 11 + X ^ 5 + X ^ 4 + X ^ 2 + X + 1 : ℤ[X]).IsNewmanPoly :=
    isNewmanPoly_of_eq_sum (S := {15, 14, 11, 5, 4, 2, 1, 0}) (by simp) (by simp [add_assoc])
  have hq₁ : (X ^ 9 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + 1 : ℤ[X]).IsNewmanPoly :=
    isNewmanPoly_of_eq_sum (S := {9, 7, 6, 5, 4, 3, 2, 0}) (by simp) (by simp [add_assoc])
  have hfac :
      (X ^ 15 + X ^ 14 + X ^ 11 + X ^ 5 + X ^ 4 + X ^ 2 + X + 1 : ℤ[X]) =
        (X ^ 9 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + 1) *
          (X ^ 6 + X ^ 5 - X ^ 4 - 2 * X ^ 3 + X + 1) := by
    ring
  refine ⟨?_, ?_, ?_, hfac, ?_⟩
  · exact (isTrivialUniversalRep_iff _ _ _).mpr
      ⟨hp₀, rfl, by norm_num [eval_add, eval_pow, eval_X, eval_one]⟩
  · refine ⟨⟨hp₁, hq₁, ?_⟩, _, hfac⟩
    norm_num [eval_add, eval_pow, eval_X, eval_one]
  · intro heq
    have hval := congrArg (eval 3) heq
    norm_num [eval_add, eval_pow, eval_X, eval_one] at hval
  · intro heq
    have hcoeff := congrArg (fun p ↦ p.coeff 5) heq
    simp [coeff_X, coeff_one] at hcoeff

end Examples

end Papers.arxiv_2308_07252

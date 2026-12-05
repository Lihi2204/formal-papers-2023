module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruce E. Sagan, "Rooted partitions and
   number-theoretic functions", arXiv:2310.19098v1, https://arxiv.org/abs/2310.19098v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19098.RootedPartition

import Mathlib.Algebra.Order.Field.Basic

/-!
# Bijective Proofs of the Merca–Schmidt Euler Totient Partition Identities

This module formalizes Section 2 (*"Connections with Euler's totient function"*) of Bruce E. Sagan,
*"Rooted partitions and number-theoretic functions"* (`arXiv:2310.19098v1`,
`main.tex`), establishing Sagan's explicit bijections and the two
Merca–Schmidt identities relating partition statistics to Euler's totient function $\phi(k)$.

## Main declarations

- **First Merca–Schmidt totient identity and bijection (`Nat.RootedPartition`, `Nat.Partition`)**:
  - `Nat.RootedPartition.totientRootedPairs`, `Nat.RootedPartition.mem_totientRootedPairs`,
    `Nat.RootedPartition.toRootedAt`, `Nat.RootedPartition.mkTotientRootedPair`,
    `Nat.RootedPartition.card_totientRootedPairs`,
    `Nat.RootedPartition.card_totientRootedPairs_succ`: the target finset
    $\mathcal{S}'(m) = \{(\lambda', r) \mid \lambda' \in \mathcal{S}_k^{\ge 2}(m)
    \text{ for some } k \text{ and } r \in \Phi(k)\}$, subtype constructors, and cardinality
    expansion.
  - `Nat.RootedPartition.onesToTotientPair`, `Nat.RootedPartition.totientPairToOnes`,
    `Nat.RootedPartition.rootedAtOneEquivTotientPairs`: Sagan's explicit forward map, inverse map,
    and bijection $\mathcal{S}_1(n) \simeq \mathcal{S}'(n + 1)$.
  - `Nat.RootedPartition.exampleOnesRooted15`, `Nat.RootedPartition.exampleTotientRooted16`,
    `Nat.RootedPartition.rootedAtOneEquivTotientPairs_example15`,
    `Nat.RootedPartition.rootedAtOneEquivTotientPairs_symm_example16`: worked example mapping
    $(4, 4, 2, 1, 1, \hat{1}, 1, 1) \in \mathcal{S}_1(15)$ to
    $((4, 4, 2, \hat{2}, 2, 2), 1) \in \mathcal{S}'(16)$ (`\eqref{La'O}`).
  - `Nat.Partition.partCountSum_one_eq_sum_totient_mul`: the first Merca–Schmidt identity
    $S_1(n) = \sum_{k=2}^{n+1} \phi(k) S_k^{\ge 2}(n + 1)$ for all $n \ge 0$.
- **Half-interval coprime residues and second Merca–Schmidt totient identity
  (`Nat`, `Nat.RootedPartition`, `Nat.Partition`)**:
  - `Nat.psiFinset`, `Nat.mem_psiFinset`, `Nat.two_mul_card_psiFinset`,
    `Nat.card_psiFinset_eq_div`, `Nat.cast_card_psiFinset`: the half-interval coprime finset
    $\Psi(n) = \{k \in [n] \mid k < n / 2 \text{ and } \gcd(k, n) = 1\}$ and the combinatorial
    identity $\#\Psi(n) = \phi(n) / 2$ for $n \ge 3$ proved via $k \mapsto n - k$.
  - `Nat.RootedPartition.halfTotientRootedPairs`,
    `Nat.RootedPartition.mem_halfTotientRootedPairs`,
    `Nat.RootedPartition.mkHalfTotientRootedPair`,
    `Nat.RootedPartition.card_halfTotientRootedPairs`,
    `Nat.RootedPartition.card_halfTotientRootedPairs_add_three`,
    `Nat.RootedPartition.cast_card_halfTotientRootedPairs_add_three`: the target finset
    $\mathcal{Q}^{\ge 3}(m) = \{(\lambda', r) \mid \lambda' \in \mathcal{S}_k^{\ge 3}(m)
    \text{ for some } k \text{ and } r \in \Psi(k)\}$ and its cardinality formulas.
  - `Nat.RootedPartition.partitionToHalfTotientPair`,
    `Nat.RootedPartition.halfTotientPairToPartition`,
    `Nat.RootedPartition.partitionEquivHalfTotientPairs`: Sagan's explicit forward map, inverse
    map, and bijection $\mathcal{P}(n) \simeq \mathcal{Q}^{\ge 3}(n + 3)$.
  - `Nat.RootedPartition.examplePartition17`, `Nat.RootedPartition.exampleHalfTotientRooted20`,
    `Nat.RootedPartition.partitionEquivHalfTotientPairs_example17`,
    `Nat.RootedPartition.partitionEquivHalfTotientPairs_symm_example20`: worked example mapping
    $(4, 4, 3, 2, 2, 1, 1) \vdash 17$ to
    $((4, 4, 3, \hat{3}, 3, 3), 1) \in \mathcal{Q}^{\ge 3}(20)$.
  - `Nat.Partition.card_partition_eq_sum_half_totient_mul`,
    `Nat.Partition.card_partition_eq_sum_totient_div_two_mul`: the second Merca–Schmidt identity
    $p(n) = \sum_{k=3}^{n+3} \frac{\phi(k)}{2} S_k^{\ge 3}(n + 3)$ in both $\mathbb{Q}$ and
    exact $\mathbb{N}$-quotient forms.

## Source correspondence

- `main.tex`, Section 1 (`\label{main}`, items 1–2, lines 671–672)
  and Section 2 (*"Connections with Euler's totient function"*, lines 718–892):
  - Bijection $\mathcal{S}_1(n) \simeq \mathcal{S}'(n + 1)$ and identity
    $S_1(n) = \sum_{k=2}^{n+1} \phi(k) S_k^{\ge 2}(n + 1)$ (lines 722–768):
    `Nat.RootedPartition.totientRootedPairs`, `Nat.RootedPartition.onesToTotientPair`,
    `Nat.RootedPartition.totientPairToOnes`, `Nat.RootedPartition.rootedAtOneEquivTotientPairs`,
    `Nat.Partition.partCountSum_one_eq_sum_totient_mul`.
  - Worked example `\eqref{La'O}` at $n = 15$ (lines 770–787):
    `Nat.RootedPartition.exampleOnesRooted15`, `Nat.RootedPartition.exampleTotientRooted16`,
    `Nat.RootedPartition.rootedAtOneEquivTotientPairs_example15`,
    `Nat.RootedPartition.rootedAtOneEquivTotientPairs_symm_example16`.
  - Half-interval coprime set $\Psi(n)$ and $\#\Psi(n) = \phi(n) / 2$ for $n \ge 3$
    (lines 790–796): `Nat.psiFinset`, `Nat.two_mul_card_psiFinset`, `Nat.card_psiFinset_eq_div`,
    `Nat.cast_card_psiFinset`.
  - Bijection $\mathcal{P}(n) \simeq \mathcal{Q}^{\ge 3}(n + 3)$ and identity
    $p(n) = \sum_{k=3}^{n+3} \frac{\phi(k)}{2} S_k^{\ge 3}(n + 3)$ (lines 797–865):
    `Nat.RootedPartition.halfTotientRootedPairs`, `Nat.RootedPartition.partitionToHalfTotientPair`,
    `Nat.RootedPartition.halfTotientPairToPartition`,
    `Nat.RootedPartition.partitionEquivHalfTotientPairs`,
    `Nat.Partition.card_partition_eq_sum_half_totient_mul`,
    `Nat.Partition.card_partition_eq_sum_totient_div_two_mul`.
  - Worked example at $n = 17$ (lines 867–891): `Nat.RootedPartition.examplePartition17`,
    `Nat.RootedPartition.exampleHalfTotientRooted20`,
    `Nat.RootedPartition.partitionEquivHalfTotientPairs_example17`,
    `Nat.RootedPartition.partitionEquivHalfTotientPairs_symm_example20`.

-/

@[expose] public section

open scoped BigOperators Finset

namespace Papers.arxiv_2310_19098

/-! ### Section 1: First Merca–Schmidt Totient Identity and Bijection -/

namespace RootedPartition

private lemma disjoint_restrictedRootedAt_product {r k₁ k₂ m : ℕ} (hne : k₁ ≠ k₂)
    (s₁ s₂ : Finset ℕ) :
    Disjoint (restrictedRootedAt r k₁ m ×ˢ s₁) (restrictedRootedAt r k₂ m ×ˢ s₂) := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  rw [Finset.mem_product, mem_restrictedRootedAt] at hp₁ hp₂
  exact hne (hp₁.1.1.symm.trans hp₂.1.1)

/-- Target finset $\mathcal{S}'(m) = \{(\lambda', r) \mid \lambda' \in \mathcal{S}_k^{\ge 2}(m)
\text{ for some } k \text{ and } r \in \Phi(k)\}$ of pairs consisting of a rooted partition of `m`
with all parts at least `2` and a residue `r ∈ Nat.phiFinset k` coprime to its root `k`. -/
def totientRootedPairs (m : ℕ) : Finset (RootedPartition m × ℕ) :=
  (Finset.Icc 2 m).biUnion fun k ↦ (restrictedRootedAt 2 k m) ×ˢ (phiFinset k)

/-- Definitional unfolding of `RootedPartition.totientRootedPairs`. -/
theorem totientRootedPairs_def (m : ℕ) :
    totientRootedPairs m =
      (Finset.Icc 2 m).biUnion fun k ↦ (restrictedRootedAt 2 k m) ×ˢ (phiFinset k) :=
  rfl

@[simp, grind =]
theorem mem_totientRootedPairs {m : ℕ} {p : RootedPartition m × ℕ} :
    p ∈ totientRootedPairs m ↔
      (∀ x ∈ p.1.base.parts, 2 ≤ x) ∧ p.2 ∈ phiFinset p.1.root := by
  rw [totientRootedPairs_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨k, _, hprod⟩
    rw [Finset.mem_product, mem_restrictedRootedAt] at hprod
    rcases hprod with ⟨⟨rfl, hge⟩, hphi⟩
    exact ⟨hge, hphi⟩
  · rintro ⟨hge, hphi⟩
    refine ⟨p.1.root, Finset.mem_Icc.mpr ⟨hge _ p.1.root_mem_parts, p.1.root_le⟩, ?_⟩
    rw [Finset.mem_product, mem_restrictedRootedAt]
    exact ⟨⟨rfl, hge⟩, hphi⟩

/-- Construct an element of `{μ : RootedPartition n // μ ∈ rootedAt k n}` from `μ.root = k`. -/
def toRootedAt {k n : ℕ} (μ : RootedPartition n) (h : μ.root = k) :
    {μ : RootedPartition n // μ ∈ rootedAt k n} :=
  ⟨μ, mem_rootedAt.mpr h⟩

@[simp] theorem toRootedAt_coe {k n : ℕ} (μ : RootedPartition n) (h : μ.root = k) :
    (toRootedAt μ h).1 = μ := rfl

/-- Construct an element of `{p : RootedPartition m × ℕ // p ∈ totientRootedPairs m}` from the part
lower bound `2 ≤ x` and coprime residue membership `r ∈ phiFinset ν.root`. -/
def mkTotientRootedPair {m : ℕ} (ν : RootedPartition m) (r : ℕ)
    (hge : ∀ x ∈ ν.base.parts, 2 ≤ x) (hphi : r ∈ phiFinset ν.root) :
    {p : RootedPartition m × ℕ // p ∈ totientRootedPairs m} :=
  ⟨(ν, r), mem_totientRootedPairs.mpr ⟨hge, hphi⟩⟩

@[simp] theorem mkTotientRootedPair_coe {m : ℕ} (ν : RootedPartition m) (r : ℕ)
    (hge : ∀ x ∈ ν.base.parts, 2 ≤ x) (hphi : r ∈ phiFinset ν.root) :
    (mkTotientRootedPair ν r hge hphi).1 = (ν, r) := rfl

/-- For every `m : ℕ`, the cardinality of `totientRootedPairs m` equals
`∑ k ∈ Finset.Icc 2 m, k.totient * Nat.Partition.restrictedPartCountSum 2 k m`. -/
theorem card_totientRootedPairs (m : ℕ) :
    #(totientRootedPairs m) =
      ∑ k ∈ Finset.Icc 2 m, k.totient * Nat.Partition.restrictedPartCountSum 2 k m := by
  rw [totientRootedPairs_def, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := by rw [Finset.mem_Icc] at hk; omega
    rw [Finset.card_product, card_restrictedRootedAt, card_phiFinset_of_pos hk1, mul_comm]
  · exact fun _ _ _ _ hne ↦ disjoint_restrictedRootedAt_product hne _ _

/-- Cardinality of $\mathcal{S}'(n + 1)$ as the totient-weighted sum
$\sum_{k=2}^{n+1} \phi(k) S_k^{\ge 2}(n + 1)$. -/
theorem card_totientRootedPairs_succ (n : ℕ) :
    #(totientRootedPairs (n + 1)) =
      ∑ k ∈ Finset.Icc 2 (n + 1),
        k.totient * Nat.Partition.restrictedPartCountSum 2 k (n + 1) :=
  card_totientRootedPairs (n + 1)

private lemma two_le_div_gcd_succ_of_le {o p : ℕ} (hp1 : 1 ≤ p) (hpo : p ≤ o) :
    2 ≤ (o + 1) / Nat.gcd (o + 1) p := by
  set g := Nat.gcd (o + 1) p
  have hg_le_p : g ≤ p := Nat.le_of_dvd hp1 (Nat.gcd_dvd_right (o + 1) p)
  have hmul : g * ((o + 1) / g) = o + 1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left (o + 1) p)
  by_contra hlt
  have hprod : g * ((o + 1) / g) ≤ g * 1 := Nat.mul_le_mul_left g (by omega)
  omega

private lemma ones_upper_add_gcd_mul_div {n : ℕ} (μ : RootedPartition n) :
    (μ.base.parts.filter (2 ≤ ·)).sum +
        Nat.gcd (μ.base.parts.count 1 + 1) μ.rootPos *
          ((μ.base.parts.count 1 + 1) / Nat.gcd (μ.base.parts.count 1 + 1) μ.rootPos) =
      n + 1 := by
  have hmul := Nat.mul_div_cancel' (Nat.gcd_dvd_left (μ.base.parts.count 1 + 1) μ.rootPos)
  have hsum := sum_filter_two_le_add_count_one μ.base
  omega

private lemma rootPos_le_count_one_of_mem_rootedAt {n : ℕ}
    (μ : {μ : RootedPartition n // μ ∈ rootedAt 1 n}) :
    μ.1.rootPos ≤ μ.1.base.parts.count 1 := by
  have h := μ.1.rootPos_le_count
  rwa [mem_rootedAt.mp μ.2] at h

/-- Sagan's forward map $f : \mathcal{S}_1(n) \to \mathcal{S}'(n + 1)$: given a partition `μ` of
`n` rooted at `1` with `o` ones and `1`-indexed root position `p = μ.rootPos`, let
`g = gcd(o + 1, p)`, replace all ones of `μ` by `g` copies of `(o + 1) / g` with the first copy as
root, and pair the resulting rooted partition of `n + 1` with `r = p / g`. -/
def onesToTotientPair {n : ℕ} (μ : {μ : RootedPartition n // μ ∈ rootedAt 1 n}) :
    RootedPartition (n + 1) × ℕ :=
  let o := μ.1.base.parts.count 1
  let p := μ.1.rootPos
  let g := Nat.gcd (o + 1) p
  let μRest := μ.1.base.upperPartition 2
  let ω' := replicateFirst g ((o + 1) / g)
    (by exact Nat.gcd_pos_of_pos_right (o + 1) μ.1.rootPos_pos)
    (by
      have hk2 := two_le_div_gcd_succ_of_le μ.1.one_le_rootPos
        (rootPos_le_count_one_of_mem_rootedAt μ)
      dsimp only [g, o, p]; omega)
  ((prepend μRest ω').cast (by exact ones_upper_add_gcd_mul_div μ.1), p / g)

@[simp] theorem onesToTotientPair_fst_base_parts {n : ℕ}
    (μ : {μ : RootedPartition n // μ ∈ rootedAt 1 n}) :
    (onesToTotientPair μ).1.base.parts =
      μ.1.base.parts.filter (2 ≤ ·) +
        Multiset.replicate (Nat.gcd (μ.1.base.parts.count 1 + 1) μ.1.rootPos)
          ((μ.1.base.parts.count 1 + 1) /
            Nat.gcd (μ.1.base.parts.count 1 + 1) μ.1.rootPos) := by
  have hk2 := two_le_div_gcd_succ_of_le μ.1.one_le_rootPos (rootPos_le_count_one_of_mem_rootedAt μ)
  dsimp only [onesToTotientPair]
  rw [cast_base_parts, prepend_base, Nat.Partition.add_parts, Nat.Partition.upperPartition_parts,
    replicateFirst_base, Nat.Partition.replicateParts_parts_of_pos (by omega)]

@[simp] theorem onesToTotientPair_fst_root {n : ℕ}
    (μ : {μ : RootedPartition n // μ ∈ rootedAt 1 n}) :
    (onesToTotientPair μ).1.root =
      (μ.1.base.parts.count 1 + 1) / Nat.gcd (μ.1.base.parts.count 1 + 1) μ.1.rootPos := by
  dsimp only [onesToTotientPair]; simp only [cast_root, prepend_root, replicateFirst_root]

@[simp] theorem onesToTotientPair_fst_rootIdx {n : ℕ}
    (μ : {μ : RootedPartition n // μ ∈ rootedAt 1 n}) :
    (onesToTotientPair μ).1.rootIdx =
      (μ.1.base.parts.filter (2 ≤ ·)).count
        ((μ.1.base.parts.count 1 + 1) /
          Nat.gcd (μ.1.base.parts.count 1 + 1) μ.1.rootPos) := by
  dsimp only [onesToTotientPair]
  simp only [cast_rootIdx, prepend_rootIdx, replicateFirst_root, replicateFirst_rootIdx,
    Nat.Partition.upperPartition_parts, add_zero]

@[simp] theorem onesToTotientPair_fst_tailCount {n : ℕ}
    (μ : {μ : RootedPartition n // μ ∈ rootedAt 1 n}) :
    (onesToTotientPair μ).1.tailCount = Nat.gcd (μ.1.base.parts.count 1 + 1) μ.1.rootPos := by
  dsimp only [onesToTotientPair]; simp only [cast_tailCount, prepend_tailCount,
    replicateFirst_tailCount]

/-- Taking `tailComplement` of `(onesToTotientPair μ).1` recovers the parts of
`μ.1.base.upperPartition 2`. -/
theorem onesToTotientPair_fst_tailComplement_parts {n : ℕ}
    (μ : {μ : RootedPartition n // μ ∈ rootedAt 1 n}) :
    (onesToTotientPair μ).1.tailComplement.parts = (μ.1.base.upperPartition 2).parts := by
  dsimp only [onesToTotientPair]
  simp only [cast_tailComplement_parts, tailComplement_prepend_replicateFirst_parts]

@[simp] theorem onesToTotientPair_snd {n : ℕ} (μ : {μ : RootedPartition n // μ ∈ rootedAt 1 n}) :
    (onesToTotientPair μ).2 =
      μ.1.rootPos / Nat.gcd (μ.1.base.parts.count 1 + 1) μ.1.rootPos := rfl

/-- Sagan's forward map `onesToTotientPair` lands in `totientRootedPairs (n + 1)`. -/
theorem onesToTotientPair_mem {n : ℕ} (μ : {μ : RootedPartition n // μ ∈ rootedAt 1 n}) :
    onesToTotientPair μ ∈ totientRootedPairs (n + 1) := by
  rw [mem_totientRootedPairs]
  have hp1 : 1 ≤ μ.1.rootPos := μ.1.one_le_rootPos
  have hpo : μ.1.rootPos ≤ μ.1.base.parts.count 1 := rootPos_le_count_one_of_mem_rootedAt μ
  have hg_pos : 0 < Nat.gcd (μ.1.base.parts.count 1 + 1) μ.1.rootPos :=
    Nat.gcd_pos_of_pos_right _ μ.1.rootPos_pos
  have hk2 := two_le_div_gcd_succ_of_le hp1 hpo
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · rw [onesToTotientPair_fst_base_parts, Multiset.mem_add] at hx
    exact hx.elim (fun hmu ↦ (Multiset.mem_filter.mp hmu).2)
      (fun hom ↦ (Multiset.mem_replicate.mp hom).2 ▸ hk2)
  · rw [onesToTotientPair_fst_root, onesToTotientPair_snd, mem_phiFinset]
    have hg_le_p := Nat.le_of_dvd hp1 (Nat.gcd_dvd_right (μ.1.base.parts.count 1 + 1) μ.1.rootPos)
    exact ⟨Nat.div_pos hg_le_p hg_pos, Nat.div_le_div_right (by omega),
      (Nat.coprime_div_gcd_div_gcd hg_pos).symm⟩

private lemma mul_tailCount_div_root {m : ℕ} (ν : RootedPartition m) (r : ℕ) :
    r * (ν.tailCount * ν.root) / ν.root = r * ν.tailCount := by
  rw [← mul_assoc, Nat.mul_div_cancel _ ν.root_pos]

private lemma one_le_pos_of_totientRootedPairs {m : ℕ} {p : RootedPartition m × ℕ}
    (hp : p ∈ totientRootedPairs m) :
    1 ≤ p.2 * (p.1.tailCount * p.1.root) / p.1.root := by
  rw [mul_tailCount_div_root]
  exact Nat.mul_pos (mem_phiFinset.mp (mem_totientRootedPairs.mp hp).2).1 p.1.tailCount_pos

private lemma pos_le_sub_one_of_totientRootedPairs {m : ℕ} {p : RootedPartition m × ℕ}
    (hp : p ∈ totientRootedPairs m) :
    p.2 * (p.1.tailCount * p.1.root) / p.1.root ≤ p.1.tailCount * p.1.root - 1 := by
  rw [mul_tailCount_div_root]
  obtain ⟨hge, hphi⟩ := mem_totientRootedPairs.mp hp
  obtain ⟨_, hr_le, hcop⟩ := mem_phiFinset.mp hphi
  have hk2 : 2 ≤ p.1.root := hge _ p.1.root_mem_parts
  have hr_lt : p.2 < p.1.root := by
    rcases eq_or_lt_of_le hr_le with heq | hlt
    · have hgcd := hcop.gcd_eq_one; rw [heq, Nat.gcd_self] at hgcd; omega
    · exact hlt
  have hmul : (p.2 + 1) * p.1.tailCount ≤ p.1.root * p.1.tailCount :=
    Nat.mul_le_mul_right p.1.tailCount hr_lt
  rw [add_mul, one_mul, mul_comm p.1.root] at hmul
  have hm1 := p.1.one_le_tailCount
  omega

private lemma sub_add_pred_of_totientRootedPairs {n : ℕ} {p : RootedPartition (n + 1) × ℕ}
    (hp : p ∈ totientRootedPairs (n + 1)) :
    (n + 1 - p.1.tailCount * p.1.root) + (p.1.tailCount * p.1.root - 1) = n := by
  have hk2 : 2 ≤ p.1.root := (mem_totientRootedPairs.mp hp).1 _ p.1.root_mem_parts
  have hs1 : 1 ≤ p.1.tailCount * p.1.root := Nat.mul_pos p.1.one_le_tailCount (by omega)
  have hle := p.1.tailCount_mul_root_le
  omega

/-- Sagan's inverse map $f^{-1} : \mathcal{S}'(n + 1) \to \mathcal{S}_1(n)$: given
`pair = (ν', r) ∈ totientRootedPairs (n + 1)` with root `k = ν'.root` and right-tail copy count
`m' = ν'.tailCount`, let `s = m' * k`, replace the `m'` right-tail copies of `k` by `s - 1` ones,
and single out the `1` at `1`-indexed position `r * s / k`. -/
def totientPairToOnes {n : ℕ}
    (pair : {p : RootedPartition (n + 1) × ℕ // p ∈ totientRootedPairs (n + 1)}) :
    RootedPartition n :=
  let ν' := pair.1.1
  let s := ν'.tailCount * ν'.root
  (ofOnesAtPos ν'.tailComplement (s - 1) (pair.1.2 * s / ν'.root)
    (by exact one_le_pos_of_totientRootedPairs pair.2)
    (by exact pos_le_sub_one_of_totientRootedPairs pair.2)).cast
      (by exact sub_add_pred_of_totientRootedPairs pair.2)

@[simp] theorem totientPairToOnes_base_parts {n : ℕ}
    (pair : {p : RootedPartition (n + 1) × ℕ // p ∈ totientRootedPairs (n + 1)}) :
    (totientPairToOnes pair).base.parts =
      pair.1.1.tailComplement.parts +
        Multiset.replicate (pair.1.1.tailCount * pair.1.1.root - 1) 1 := by
  dsimp only [totientPairToOnes]; rw [cast_base_parts, ofOnesAtPos_base_parts]

@[simp] theorem totientPairToOnes_root {n : ℕ}
    (pair : {p : RootedPartition (n + 1) × ℕ // p ∈ totientRootedPairs (n + 1)}) :
    (totientPairToOnes pair).root = 1 := by
  dsimp only [totientPairToOnes]; rw [cast_root, ofOnesAtPos_root]

@[simp] theorem totientPairToOnes_rootPos {n : ℕ}
    (pair : {p : RootedPartition (n + 1) × ℕ // p ∈ totientRootedPairs (n + 1)}) :
    (totientPairToOnes pair).rootPos = pair.1.2 * pair.1.1.tailCount := by
  dsimp only [totientPairToOnes]; rw [cast_rootPos, ofOnesAtPos_rootPos, mul_tailCount_div_root]

/-- Sagan's inverse map `totientPairToOnes` produces a rooted partition of `n` rooted at `1`. -/
theorem totientPairToOnes_mem {n : ℕ}
    (pair : {p : RootedPartition (n + 1) × ℕ // p ∈ totientRootedPairs (n + 1)}) :
    totientPairToOnes pair ∈ rootedAt 1 n := by
  rw [mem_rootedAt, totientPairToOnes_root]

/-- Sagan's explicit bijection $\mathcal{S}_1(n) \simeq \mathcal{S}'(n + 1)$ between rooted
partitions of `n` rooted at `1` and pairs `(ν', r) ∈ totientRootedPairs (n + 1)`. -/
def rootedAtOneEquivTotientPairs (n : ℕ) :
    {μ : RootedPartition n // μ ∈ rootedAt 1 n} ≃
      {p : RootedPartition (n + 1) × ℕ // p ∈ totientRootedPairs (n + 1)} where
  toFun μ := ⟨onesToTotientPair μ, onesToTotientPair_mem μ⟩
  invFun pair := ⟨totientPairToOnes pair, totientPairToOnes_mem pair⟩
  left_inv μ := by
    apply Subtype.ext
    have hroot : μ.1.root = 1 := mem_rootedAt.mp μ.2
    set o := μ.1.base.parts.count 1
    set p := μ.1.rootPos
    set g := Nat.gcd (o + 1) p
    have hs : g * ((o + 1) / g) = o + 1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left (o + 1) p)
    have hp_eq : (p / g) * g = p := Nat.div_mul_cancel (Nat.gcd_dvd_right (o + 1) p)
    have hcanon := congrArg (fun ν ↦ ν.base.parts) (ofOnesAtPos_upperPartition_two μ.1 hroot)
    rw [cast_base_parts, ofOnesAtPos_base_parts] at hcanon
    refine ext_parts_rootPos ?_ (by rw [totientPairToOnes_root, hroot]) ?_
    · rw [totientPairToOnes_base_parts, onesToTotientPair_fst_tailComplement_parts,
        onesToTotientPair_fst_tailCount, onesToTotientPair_fst_root, hs, Nat.add_sub_cancel,
        hcanon]
    · rw [totientPairToOnes_rootPos, onesToTotientPair_snd, onesToTotientPair_fst_tailCount, hp_eq]
  right_inv pair := by
    apply Subtype.ext
    obtain ⟨hge, hphi⟩ := mem_totientRootedPairs.mp pair.2
    obtain ⟨_, _, hcop⟩ := mem_phiFinset.mp hphi
    set ν' := pair.1.1
    set r := pair.1.2
    set k := ν'.root
    set m' := ν'.tailCount
    have hk2 : 2 ≤ k := hge _ ν'.root_mem_parts
    have hm_pos : 0 < m' := ν'.tailCount_pos
    have hs_pos : 1 ≤ m' * k := Nat.mul_pos hm_pos (by omega)
    have htail_ge : ∀ x ∈ ν'.tailComplement.parts, 2 ≤ x := forall_ge_mem_tailComplement hge
    let μ₀ : {μ : RootedPartition n // μ ∈ rootedAt 1 n} :=
      ⟨totientPairToOnes pair, totientPairToOnes_mem pair⟩
    have ho : μ₀.1.base.parts.count 1 = m' * k - 1 := by
      have hzero : ν'.tailComplement.parts.count 1 = 0 :=
        Multiset.count_eq_zero.mpr fun hmem ↦ by have := htail_ge 1 hmem; omega
      change (totientPairToOnes pair).base.parts.count 1 = m' * k - 1
      rw [totientPairToOnes_base_parts, Multiset.count_add, hzero, zero_add,
        Multiset.count_replicate_self]
    have ho_succ : μ₀.1.base.parts.count 1 + 1 = m' * k := by omega
    have hp : μ₀.1.rootPos = r * m' := totientPairToOnes_rootPos pair
    have hgcd : Nat.gcd (μ₀.1.base.parts.count 1 + 1) μ₀.1.rootPos = m' := by
      rw [ho_succ, hp, mul_comm m' k, Nat.gcd_mul_right, hcop.symm.gcd_eq_one, one_mul]
    have hk_out : (onesToTotientPair μ₀).1.root = k := by
      rw [onesToTotientPair_fst_root, hgcd, ho_succ, mul_comm m' k, Nat.mul_div_cancel _ hm_pos]
    have hm_out : (onesToTotientPair μ₀).1.tailCount = m' := by
      rw [onesToTotientPair_fst_tailCount, hgcd]
    have hr_out : (onesToTotientPair μ₀).2 = r := by
      rw [onesToTotientPair_snd, hgcd, hp, Nat.mul_div_cancel _ hm_pos]
    refine Prod.ext (ext_parts_tailCount ?_ hk_out hm_out) hr_out
    have hupper : μ₀.1.base.parts.filter (2 ≤ ·) = ν'.tailComplement.parts := by
      have hfilt_ones : (Multiset.replicate (m' * k - 1) 1).filter (2 ≤ ·) = 0 :=
        Multiset.filter_eq_nil.mpr fun x hx ↦ by rw [Multiset.mem_replicate] at hx; omega
      change (totientPairToOnes pair).base.parts.filter (2 ≤ ·) = ν'.tailComplement.parts
      rw [totientPairToOnes_base_parts, Multiset.filter_add, Multiset.filter_eq_self.mpr htail_ge,
        hfilt_ones, add_zero]
    rw [onesToTotientPair_fst_base_parts, hgcd, ho_succ,
      show m' * k / m' = k by rw [mul_comm, Nat.mul_div_cancel _ hm_pos], hupper,
      tailComplement_parts]
    exact Multiset.sub_add_cancel (Multiset.le_count_iff_replicate_le.mp ν'.tailCount_le_count)

@[simp] theorem rootedAtOneEquivTotientPairs_apply_coe {n : ℕ}
    (μ : {μ : RootedPartition n // μ ∈ rootedAt 1 n}) :
    (rootedAtOneEquivTotientPairs n μ).1 = onesToTotientPair μ := rfl

@[simp] theorem rootedAtOneEquivTotientPairs_symm_apply_coe {n : ℕ}
    (pair : {p : RootedPartition (n + 1) × ℕ // p ∈ totientRootedPairs (n + 1)}) :
    ((rootedAtOneEquivTotientPairs n).symm pair).1 = totientPairToOnes pair := rfl

/-! #### Worked Example at `n = 15` (`\eqref{La'O}`) -/

/-- The rooted partition $\lambda = (4, 4, 2, 1, 1, \hat{1}, 1, 1) \in \mathcal{S}_1(15)$ with
`o = 5` ones and `1`-indexed root position `p = 3` (`rootIdx = 2`). -/
def exampleOnesRooted15 : RootedPartition 15 where
  base := { parts := ↑[4, 4, 2, 1, 1, 1, 1, 1], parts_pos := by decide, parts_sum := by decide }
  root := 1
  rootIdx := 2
  rootIdx_lt := by decide

@[simp] theorem exampleOnesRooted15_base_parts :
    exampleOnesRooted15.base.parts = ([4, 4, 2, 1, 1, 1, 1, 1] : List ℕ) := rfl

@[simp] theorem exampleOnesRooted15_root : exampleOnesRooted15.root = 1 := rfl
@[simp] theorem exampleOnesRooted15_rootIdx : exampleOnesRooted15.rootIdx = 2 := rfl
@[simp] theorem exampleOnesRooted15_rootPos : exampleOnesRooted15.rootPos = 3 := rfl

/-- `exampleOnesRooted15` belongs to `rootedAt 1 15`. -/
theorem exampleOnesRooted15_mem : exampleOnesRooted15 ∈ rootedAt 1 15 := by simp

/-- The rooted partition $\lambda' = (4, 4, 2, \hat{2}, 2, 2) \in \mathcal{S}_2^{\ge 2}(16)$
with `root = 2`, `rootIdx = 1`, and `tailCount = 3`. -/
def exampleTotientRooted16 : RootedPartition 16 where
  base := { parts := ↑[4, 4, 2, 2, 2, 2], parts_pos := by decide, parts_sum := by decide }
  root := 2
  rootIdx := 1
  rootIdx_lt := by decide

@[simp] theorem exampleTotientRooted16_base_parts :
    exampleTotientRooted16.base.parts = ([4, 4, 2, 2, 2, 2] : List ℕ) := rfl

@[simp] theorem exampleTotientRooted16_root : exampleTotientRooted16.root = 2 := rfl
@[simp] theorem exampleTotientRooted16_rootIdx : exampleTotientRooted16.rootIdx = 1 := rfl

@[simp] theorem exampleTotientRooted16_tailCount : exampleTotientRooted16.tailCount = 3 := by
  rw [tailCount_def, exampleTotientRooted16_base_parts, exampleTotientRooted16_root,
    exampleTotientRooted16_rootIdx]; decide

/-- The pair `(exampleTotientRooted16, 1)` belongs to `totientRootedPairs 16`. -/
theorem exampleTotientRooted16_pair_mem :
    (exampleTotientRooted16, 1) ∈ totientRootedPairs 16 := by
  rw [mem_totientRootedPairs]; dsimp only
  rw [exampleTotientRooted16_base_parts, exampleTotientRooted16_root, mem_phiFinset]
  simp only [Multiset.mem_coe]; decide

/-- Forward evaluation of Sagan's bijection on `exampleOnesRooted15`:
`rootedAtOneEquivTotientPairs 15` maps $(4, 4, 2, 1, 1, \hat{1}, 1, 1)$ to
$((4, 4, 2, \hat{2}, 2, 2), 1)$. -/
theorem rootedAtOneEquivTotientPairs_example15 :
    (rootedAtOneEquivTotientPairs 15
        (toRootedAt exampleOnesRooted15 exampleOnesRooted15_root)).1 =
      (exampleTotientRooted16, 1) := by
  rw [rootedAtOneEquivTotientPairs_apply_coe]
  refine Prod.ext (ext_parts ?_ ?_ ?_) ?_
  · rw [onesToTotientPair_fst_base_parts, toRootedAt_coe, exampleTotientRooted16_base_parts,
      exampleOnesRooted15_base_parts, exampleOnesRooted15_rootPos]; decide
  · rw [onesToTotientPair_fst_root, toRootedAt_coe, exampleTotientRooted16_root,
      exampleOnesRooted15_base_parts, exampleOnesRooted15_rootPos]; decide
  · rw [onesToTotientPair_fst_rootIdx, toRootedAt_coe, exampleTotientRooted16_rootIdx,
      exampleOnesRooted15_base_parts, exampleOnesRooted15_rootPos]; decide
  · rw [onesToTotientPair_snd, toRootedAt_coe, exampleOnesRooted15_base_parts,
      exampleOnesRooted15_rootPos]; decide

/-- Inverse evaluation of Sagan's bijection on `(exampleTotientRooted16, 1)`:
`(rootedAtOneEquivTotientPairs 15).symm` recovers `exampleOnesRooted15`. -/
theorem rootedAtOneEquivTotientPairs_symm_example16 :
    ((rootedAtOneEquivTotientPairs 15).symm
        (mkTotientRootedPair exampleTotientRooted16 1
          (by rw [exampleTotientRooted16_base_parts]; simp only [Multiset.mem_coe]; decide)
          (by rw [exampleTotientRooted16_root, mem_phiFinset]; decide))).1 =
      exampleOnesRooted15 := by
  have hsymm :
      (rootedAtOneEquivTotientPairs 15).symm
          (mkTotientRootedPair exampleTotientRooted16 1
            (by rw [exampleTotientRooted16_base_parts]; simp only [Multiset.mem_coe]; decide)
            (by rw [exampleTotientRooted16_root, mem_phiFinset]; decide)) =
        toRootedAt exampleOnesRooted15 exampleOnesRooted15_root :=
    (rootedAtOneEquivTotientPairs 15).symm_apply_eq.mpr
      (Subtype.ext
        (by rw [mkTotientRootedPair_coe]; exact rootedAtOneEquivTotientPairs_example15.symm))
  exact (congrArg Subtype.val hsymm).trans (toRootedAt_coe _ _)

end RootedPartition

/-- **First Merca–Schmidt Euler totient partition identity**: for every `n : ℕ`, the total number
of ones across all partitions of `n` equals
$\sum_{k=2}^{n+1} \phi(k) S_k^{\ge 2}(n + 1)$, proved bijectively via
`RootedPartition.rootedAtOneEquivTotientPairs`. -/
theorem partCountSum_one_eq_sum_totient_mul (n : ℕ) :
    Nat.Partition.partCountSum 1 n =
      ∑ k ∈ Finset.Icc 2 (n + 1), k.totient * Nat.Partition.restrictedPartCountSum 2 k (n + 1) := by
  rw [← RootedPartition.card_rootedAt, ← RootedPartition.card_totientRootedPairs_succ]
  simpa only [Fintype.card_coe] using
    Fintype.card_congr (RootedPartition.rootedAtOneEquivTotientPairs n)

/-! ### Section 2: Half-Interval Coprime Set $\Psi(n)$ and Second Merca–Schmidt Identity -/

/-- The half-interval coprime residue finset
$\Psi(n) = \{k \in \{1, \dots, n\} \mid k < n / 2 \text{ and } \gcd(k, n) = 1\}$. -/
def psiFinset (n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun (k : ℕ) ↦ (k : ℚ) < (n : ℚ) / 2 ∧ k.Coprime n

/-- Definitional unfolding of `Nat.psiFinset`. -/
theorem psiFinset_def (n : ℕ) :
    psiFinset n = (Finset.Icc 1 n).filter fun (k : ℕ) ↦ (k : ℚ) < (n : ℚ) / 2 ∧ k.Coprime n :=
  rfl

@[simp, grind =]
theorem mem_psiFinset {n k : ℕ} :
    k ∈ psiFinset n ↔ 1 ≤ k ∧ 2 * k < n ∧ k.Coprime n := by
  rw [psiFinset_def, Finset.mem_filter, Finset.mem_Icc]
  have hrat : (k : ℚ) < (n : ℚ) / 2 ↔ 2 * k < n := by
    rw [lt_div_iff₀ (by norm_num : (0 : ℚ) < 2), mul_comm]
    exact_mod_cast Iff.rfl
  rw [hrat]
  exact ⟨fun ⟨⟨hk1, _⟩, hlt, hcop⟩ ↦ ⟨hk1, hlt, hcop⟩,
    fun ⟨hk1, hlt, hcop⟩ ↦ ⟨⟨hk1, by omega⟩, hlt, hcop⟩⟩

@[simp] theorem psiFinset_zero : psiFinset 0 = ∅ := by
  ext k; simp only [mem_psiFinset, Finset.notMem_empty, iff_false, not_and]; omega

@[simp] theorem psiFinset_one : psiFinset 1 = ∅ := by
  ext k; simp only [mem_psiFinset, Finset.notMem_empty, iff_false, not_and]; omega

@[simp] theorem psiFinset_two : psiFinset 2 = ∅ := by
  ext k; simp only [mem_psiFinset, Finset.notMem_empty, iff_false, not_and]; omega

private lemma coprime_sub_self_of_le {n k : ℕ} (hkn : k ≤ n) (hcop : k.Coprime n) :
    (n - k).Coprime n := by
  rw [Nat.coprime_iff_gcd_eq_one]
  apply Nat.eq_one_of_dvd_one
  rw [← hcop.gcd_eq_one]
  refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_right (n - k) n)
  have hd₃ : Nat.gcd (n - k) n ∣ n - (n - k) :=
    Nat.dvd_sub (Nat.gcd_dvd_right (n - k) n) (Nat.gcd_dvd_left (n - k) n)
  rwa [show n - (n - k) = k by omega] at hd₃

/-- For `3 ≤ n`, the involution `k ↦ n - k` partitions `phiFinset n` into `psiFinset n` and its
disjoint image `(psiFinset n).image (n - ·)`, yielding `2 * #(psiFinset n) = n.totient`. -/
theorem two_mul_card_psiFinset {n : ℕ} (hn : 3 ≤ n) : 2 * #(psiFinset n) = n.totient := by
  let U : Finset ℕ := (psiFinset n).image (n - ·)
  have hcardU : #U = #(psiFinset n) := by
    refine Finset.card_image_of_injOn fun k₁ hk₁ k₂ hk₂ heq ↦ ?_
    rw [Finset.mem_coe, mem_psiFinset] at hk₁ hk₂
    change n - k₁ = n - k₂ at heq; omega
  have hdisj : Disjoint (psiFinset n) U := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [mem_psiFinset] at hx₁
    simp only [U, Finset.mem_image, mem_psiFinset] at hx₂
    rcases hx₂ with ⟨k, ⟨_, _, _⟩, rfl⟩; omega
  have hunion : psiFinset n ∪ U = phiFinset n := by
    ext x
    simp only [Finset.mem_union, U, Finset.mem_image, mem_psiFinset, mem_phiFinset]
    refine ⟨?_, ?_⟩
    · rintro (⟨hx1, h2x, hcop⟩ | ⟨k, ⟨hk1, h2k, hcop⟩, rfl⟩)
      · exact ⟨hx1, by omega, hcop⟩
      · exact ⟨by omega, by omega, coprime_sub_self_of_le (by omega) hcop⟩
    · rintro ⟨hx1, hxn, hcop⟩
      rcases lt_trichotomy (2 * x) n with hlt | heq | hgt
      · exact Or.inl ⟨hx1, hlt, hcop⟩
      · exfalso
        have hdvd : x ∣ Nat.gcd x n := Nat.dvd_gcd (dvd_refl x) ⟨2, by omega⟩
        rw [hcop.gcd_eq_one, Nat.dvd_one] at hdvd; omega
      · refine Or.inr ⟨n - x, ⟨?_, by omega, coprime_sub_self_of_le hxn hcop⟩, by omega⟩
        rcases eq_or_lt_of_le hxn with rfl | hlt_xn
        · have hgcd := hcop.gcd_eq_one; rw [Nat.gcd_self] at hgcd; omega
        · omega
  have htot := card_phiFinset_of_pos (by omega : 1 ≤ n)
  rw [← hunion, Finset.card_union_of_disjoint hdisj, hcardU] at htot
  omega

/-- For `3 ≤ n`, the cardinality of `psiFinset n` equals `n.totient / 2`. -/
theorem card_psiFinset_eq_div {n : ℕ} (hn : 3 ≤ n) : #(psiFinset n) = n.totient / 2 := by
  rw [← two_mul_card_psiFinset hn, Nat.mul_div_right _ (by decide : 0 < 2)]

/-- Over `ℚ`, for `3 ≤ n`, the cardinality of `psiFinset n` equals `(n.totient : ℚ) / 2`. -/
theorem cast_card_psiFinset {n : ℕ} (hn : 3 ≤ n) :
    (#(psiFinset n) : ℚ) = (n.totient : ℚ) / 2 := by
  have hmul : (2 : ℚ) * (#(psiFinset n) : ℚ) = (n.totient : ℚ) := by
    exact_mod_cast two_mul_card_psiFinset hn
  rw [eq_div_iff (by norm_num : (2 : ℚ) ≠ 0), mul_comm]
  exact hmul

namespace RootedPartition

/-- Target finset
$\mathcal{Q}^{\ge 3}(m) = \{(\lambda', r) \mid \lambda' \in \mathcal{S}_k^{\ge 3}(m)
\text{ for some } k,\text{ and } r \in \Psi(k)\}$ of pairs consisting of a rooted partition of `m`
with all parts at least `3` and a half-interval coprime residue `r ∈ psiFinset k`. -/
def halfTotientRootedPairs (m : ℕ) : Finset (RootedPartition m × ℕ) :=
  (Finset.Icc 3 m).biUnion fun k ↦ (restrictedRootedAt 3 k m) ×ˢ (psiFinset k)

/-- Definitional unfolding of `RootedPartition.halfTotientRootedPairs`. -/
theorem halfTotientRootedPairs_def (m : ℕ) :
    halfTotientRootedPairs m =
      (Finset.Icc 3 m).biUnion fun k ↦ (restrictedRootedAt 3 k m) ×ˢ (psiFinset k) :=
  rfl

@[simp, grind =]
theorem mem_halfTotientRootedPairs {m : ℕ} {p : RootedPartition m × ℕ} :
    p ∈ halfTotientRootedPairs m ↔
      (∀ x ∈ p.1.base.parts, 3 ≤ x) ∧ p.2 ∈ psiFinset p.1.root := by
  rw [halfTotientRootedPairs_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨k, _, hprod⟩
    rw [Finset.mem_product, mem_restrictedRootedAt] at hprod
    rcases hprod with ⟨⟨rfl, hge⟩, hpsi⟩
    exact ⟨hge, hpsi⟩
  · rintro ⟨hge, hpsi⟩
    refine ⟨p.1.root, Finset.mem_Icc.mpr ⟨hge _ p.1.root_mem_parts, p.1.root_le⟩, ?_⟩
    rw [Finset.mem_product, mem_restrictedRootedAt]
    exact ⟨⟨rfl, hge⟩, hpsi⟩

/-- Construct an element of `{p : RootedPartition m × ℕ // p ∈ halfTotientRootedPairs m}` from the
part lower bound `3 ≤ x` and half-interval coprime residue membership `r ∈ psiFinset ν.root`. -/
def mkHalfTotientRootedPair {m : ℕ} (ν : RootedPartition m) (r : ℕ)
    (hge : ∀ x ∈ ν.base.parts, 3 ≤ x) (hpsi : r ∈ psiFinset ν.root) :
    {p : RootedPartition m × ℕ // p ∈ halfTotientRootedPairs m} :=
  ⟨(ν, r), mem_halfTotientRootedPairs.mpr ⟨hge, hpsi⟩⟩

@[simp] theorem mkHalfTotientRootedPair_coe {m : ℕ} (ν : RootedPartition m) (r : ℕ)
    (hge : ∀ x ∈ ν.base.parts, 3 ≤ x) (hpsi : r ∈ psiFinset ν.root) :
    (mkHalfTotientRootedPair ν r hge hpsi).1 = (ν, r) := rfl

/-- For every `m : ℕ`, the cardinality of `halfTotientRootedPairs m` equals
`∑ k ∈ Finset.Icc 3 m, (k.totient / 2) * Nat.Partition.restrictedPartCountSum 3 k m`. -/
theorem card_halfTotientRootedPairs (m : ℕ) :
    #(halfTotientRootedPairs m) =
      ∑ k ∈ Finset.Icc 3 m, (k.totient / 2) * Nat.Partition.restrictedPartCountSum 3 k m := by
  rw [halfTotientRootedPairs_def, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.card_product, card_restrictedRootedAt,
      card_psiFinset_eq_div (Finset.mem_Icc.mp hk).1, mul_comm]
  · exact fun _ _ _ _ hne ↦ disjoint_restrictedRootedAt_product hne _ _

/-- Cardinality of $\mathcal{Q}^{\ge 3}(n + 3)$ in natural-number quotient form:
`∑ k ∈ Finset.Icc 3 (n + 3), (k.totient / 2) * Nat.Partition.restrictedPartCountSum 3 k (n + 3)`. -/
theorem card_halfTotientRootedPairs_add_three (n : ℕ) :
    #(halfTotientRootedPairs (n + 3)) =
      ∑ k ∈ Finset.Icc 3 (n + 3),
        (k.totient / 2) * Nat.Partition.restrictedPartCountSum 3 k (n + 3) :=
  card_halfTotientRootedPairs (n + 3)

/-- Rational cardinality of $\mathcal{Q}^{\ge 3}(n + 3)$ matching the exact half-totient weight
$\frac{\phi(k)}{2}$:
`∑ k ∈ Finset.Icc 3 (n + 3), ((k.totient : ℚ) / 2) * (restrictedPartCountSum 3 k (n + 3) : ℚ)`. -/
theorem cast_card_halfTotientRootedPairs_add_three (n : ℕ) :
    (#(halfTotientRootedPairs (n + 3)) : ℚ) =
      ∑ k ∈ Finset.Icc 3 (n + 3),
        ((k.totient : ℚ) / 2) * (Nat.Partition.restrictedPartCountSum 3 k (n + 3) : ℚ) := by
  rw [halfTotientRootedPairs_def, Finset.card_biUnion]
  · push_cast
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.card_product, card_restrictedRootedAt, Nat.cast_mul,
      cast_card_psiFinset (Finset.mem_Icc.mp hk).1, mul_comm]
  · exact fun _ _ _ _ hne ↦ disjoint_restrictedRootedAt_product hne _ _

private lemma filter_lt_three_parts_eq_replicate {n : ℕ} (p : n.Partition) :
    p.parts.filter (· < 3) =
      Multiset.replicate (p.parts.count 2) 2 + Multiset.replicate (p.parts.count 1) 1 := by
  ext a
  rw [Multiset.count_filter, Multiset.count_add, Multiset.count_replicate,
    Multiset.count_replicate]
  by_cases ha2 : a = 2
  · subst ha2; simp
  by_cases ha1 : a = 1
  · subst ha1; simp
  rw [ite_eq_right (Ne.symm ha2), ite_eq_right (Ne.symm ha1), add_zero]
  split_ifs with hlt
  · have ha0 : a = 0 := by omega
    subst ha0; exact p.count_parts_zero
  · rfl

private lemma sum_filter_lt_three {n : ℕ} (p : n.Partition) :
    (p.parts.filter (· < 3)).sum = 2 * p.parts.count 2 + p.parts.count 1 := by
  have h := congrArg Multiset.sum (filter_lt_three_parts_eq_replicate p)
  rw [Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate, smul_eq_mul,
    smul_eq_mul] at h
  omega

private lemma lower_three_div_gcd_mem_psiFinset {n : ℕ} (p : n.Partition) :
    ((p.lowerPartition 3).parts.count 2 + 1) /
        Nat.gcd ((p.parts.filter (· < 3)).sum + 3)
          ((p.lowerPartition 3).parts.count 2 + 1) ∈
      psiFinset
        (((p.parts.filter (· < 3)).sum + 3) /
          Nat.gcd ((p.parts.filter (· < 3)).sum + 3)
            ((p.lowerPartition 3).parts.count 2 + 1)) := by
  rw [mem_psiFinset]
  set s := (p.parts.filter (· < 3)).sum + 3
  set t := (p.lowerPartition 3).parts.count 2 + 1
  set g := Nat.gcd s t
  have ht_eq : t = p.parts.count 2 + 1 := by
    dsimp only [t]; rw [Nat.Partition.count_lowerPartition_of_lt (by decide : 2 < 3)]
  have hs_eq : s = 2 * t + p.parts.count 1 + 1 := by
    dsimp only [s]; have hsum := sum_filter_lt_three p; omega
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right s (Nat.succ_pos _)
  have hg_le_t : g ≤ t := Nat.le_of_dvd (Nat.succ_pos _) (Nat.gcd_dvd_right s t)
  have hgk : g * (s / g) = s := Nat.mul_div_cancel' (Nat.gcd_dvd_left s t)
  have hgr : g * (t / g) = t := Nat.mul_div_cancel' (Nat.gcd_dvd_right s t)
  have hlt_mul : g * (2 * (t / g)) < g * (s / g) := by
    calc
      g * (2 * (t / g)) = 2 * (g * (t / g)) := Nat.mul_left_comm g 2 (t / g)
      _ = 2 * t := by rw [hgr]
      _ < s := by omega
      _ = g * (s / g) := hgk.symm
  exact ⟨Nat.div_pos hg_le_t hg_pos, Nat.lt_of_mul_lt_mul_left hlt_mul,
    (Nat.coprime_div_gcd_div_gcd hg_pos).symm⟩

private lemma three_le_div_gcd_lower_three {n : ℕ} (p : n.Partition) :
    3 ≤ ((p.parts.filter (· < 3)).sum + 3) /
      Nat.gcd ((p.parts.filter (· < 3)).sum + 3)
        ((p.lowerPartition 3).parts.count 2 + 1) := by
  obtain ⟨hr1, h2rk, _⟩ := mem_psiFinset.mp (lower_three_div_gcd_mem_psiFinset p)
  omega

private lemma upper_three_add_gcd_mul_div {n : ℕ} (p : n.Partition) :
    (p.parts.filter (3 ≤ ·)).sum +
        Nat.gcd ((p.parts.filter (· < 3)).sum + 3)
            ((p.lowerPartition 3).parts.count 2 + 1) *
          (((p.parts.filter (· < 3)).sum + 3) /
            Nat.gcd ((p.parts.filter (· < 3)).sum + 3)
              ((p.lowerPartition 3).parts.count 2 + 1)) =
      n + 3 := by
  have hmul := Nat.mul_div_cancel'
    (Nat.gcd_dvd_left ((p.parts.filter (· < 3)).sum + 3)
      ((p.lowerPartition 3).parts.count 2 + 1))
  have hsum := p.upper_add_lower_sum 3
  omega

/-- Sagan's forward map $f : \mathcal{P}(n) \to \mathcal{Q}^{\ge 3}(n + 3)$: decompose `p = ν ⊕ σ`
into parts `≥ 3` (`ν = p.upperPartition 3`) and parts `< 3` (`σ = p.lowerPartition 3`), set
`s = |σ| + 3`, `t = (σ.parts.count 2) + 1`, `g = gcd(s, t)`, `k = s / g`, replace `σ` by `g`
copies of `k` with the first copy singled out as root, and pair the resulting rooted partition of
`n + 3` with `r = t / g`. -/
def partitionToHalfTotientPair {n : ℕ} (p : n.Partition) : RootedPartition (n + 3) × ℕ :=
  let ν := p.upperPartition 3
  let σ := p.lowerPartition 3
  let s := (p.parts.filter (· < 3)).sum + 3
  let t := σ.parts.count 2 + 1
  let g := Nat.gcd s t
  let σ' := replicateFirst g (s / g)
    (by exact Nat.gcd_pos_of_pos_right s (Nat.succ_pos _))
    (by have hk3 := three_le_div_gcd_lower_three p; dsimp only [g, s, t, σ]; omega)
  ((prepend ν σ').cast (by exact upper_three_add_gcd_mul_div p), t / g)

@[simp] theorem partitionToHalfTotientPair_fst_base_parts {n : ℕ} (p : n.Partition) :
    (partitionToHalfTotientPair p).1.base.parts =
      p.parts.filter (3 ≤ ·) +
        Multiset.replicate
          (Nat.gcd ((p.parts.filter (· < 3)).sum + 3)
            ((p.lowerPartition 3).parts.count 2 + 1))
          (((p.parts.filter (· < 3)).sum + 3) /
            Nat.gcd ((p.parts.filter (· < 3)).sum + 3)
              ((p.lowerPartition 3).parts.count 2 + 1)) := by
  have hk3 := three_le_div_gcd_lower_three p
  dsimp only [partitionToHalfTotientPair]
  rw [cast_base_parts, prepend_base, Nat.Partition.add_parts, Nat.Partition.upperPartition_parts,
    replicateFirst_base, Nat.Partition.replicateParts_parts_of_pos (by omega)]

@[simp] theorem partitionToHalfTotientPair_fst_root {n : ℕ} (p : n.Partition) :
    (partitionToHalfTotientPair p).1.root =
      ((p.parts.filter (· < 3)).sum + 3) /
        Nat.gcd ((p.parts.filter (· < 3)).sum + 3)
          ((p.lowerPartition 3).parts.count 2 + 1) := by
  dsimp only [partitionToHalfTotientPair]; simp only [cast_root, prepend_root, replicateFirst_root]

@[simp] theorem partitionToHalfTotientPair_fst_rootIdx {n : ℕ} (p : n.Partition) :
    (partitionToHalfTotientPair p).1.rootIdx =
      (p.parts.filter (3 ≤ ·)).count
        (((p.parts.filter (· < 3)).sum + 3) /
          Nat.gcd ((p.parts.filter (· < 3)).sum + 3)
            ((p.lowerPartition 3).parts.count 2 + 1)) := by
  dsimp only [partitionToHalfTotientPair]
  simp only [cast_rootIdx, prepend_rootIdx, replicateFirst_root, replicateFirst_rootIdx,
    Nat.Partition.upperPartition_parts, add_zero]

@[simp] theorem partitionToHalfTotientPair_fst_tailCount {n : ℕ} (p : n.Partition) :
    (partitionToHalfTotientPair p).1.tailCount =
      Nat.gcd ((p.parts.filter (· < 3)).sum + 3)
        ((p.lowerPartition 3).parts.count 2 + 1) := by
  dsimp only [partitionToHalfTotientPair]
  simp only [cast_tailCount, prepend_tailCount, replicateFirst_tailCount]

/-- Taking `tailComplement` of `(partitionToHalfTotientPair p).1` recovers the parts of
`p.upperPartition 3`. -/
theorem partitionToHalfTotientPair_fst_tailComplement_parts {n : ℕ} (p : n.Partition) :
    (partitionToHalfTotientPair p).1.tailComplement.parts = (p.upperPartition 3).parts := by
  dsimp only [partitionToHalfTotientPair]
  simp only [cast_tailComplement_parts, tailComplement_prepend_replicateFirst_parts]

@[simp] theorem partitionToHalfTotientPair_snd {n : ℕ} (p : n.Partition) :
    (partitionToHalfTotientPair p).2 =
      ((p.lowerPartition 3).parts.count 2 + 1) /
        Nat.gcd ((p.parts.filter (· < 3)).sum + 3)
          ((p.lowerPartition 3).parts.count 2 + 1) := rfl

/-- Sagan's forward map `partitionToHalfTotientPair` lands in `halfTotientRootedPairs (n + 3)`. -/
theorem partitionToHalfTotientPair_mem {n : ℕ} (p : n.Partition) :
    partitionToHalfTotientPair p ∈ halfTotientRootedPairs (n + 3) := by
  rw [mem_halfTotientRootedPairs]
  have hk3 := three_le_div_gcd_lower_three p
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · rw [partitionToHalfTotientPair_fst_base_parts, Multiset.mem_add] at hx
    exact hx.elim (fun hnu ↦ (Multiset.mem_filter.mp hnu).2)
      (fun hsig ↦ (Multiset.mem_replicate.mp hsig).2 ▸ hk3)
  · rw [partitionToHalfTotientPair_fst_root, partitionToHalfTotientPair_snd]
    exact lower_three_div_gcd_mem_psiFinset p

private lemma two_mul_twos_add_three_le_of_halfTotientRootedPairs {m : ℕ}
    {q : RootedPartition m × ℕ} (hq : q ∈ halfTotientRootedPairs m) :
    2 * (q.2 * (q.1.tailCount * q.1.root) / q.1.root - 1) + 3 ≤
      q.1.tailCount * q.1.root := by
  obtain ⟨hr1, h2rk, _⟩ := mem_psiFinset.mp (mem_halfTotientRootedPairs.mp hq).2
  have hm1 := q.1.one_le_tailCount
  have hb_eq := mul_tailCount_div_root q.1 q.2
  have hrm_pos : 1 ≤ q.2 * q.1.tailCount := Nat.mul_pos hr1 hm1
  have hmul : (2 * q.2 + 1) * q.1.tailCount ≤ q.1.root * q.1.tailCount :=
    Nat.mul_le_mul_right q.1.tailCount h2rk
  rw [add_mul, one_mul, mul_assoc, mul_comm q.1.root] at hmul
  omega

private lemma sub_add_sub_three_of_halfTotientRootedPairs {n : ℕ}
    {q : RootedPartition (n + 3) × ℕ} (hq : q ∈ halfTotientRootedPairs (n + 3)) :
    (n + 3 - q.1.tailCount * q.1.root) + (q.1.tailCount * q.1.root - 3) = n := by
  have hbound := two_mul_twos_add_three_le_of_halfTotientRootedPairs hq
  have hle := q.1.tailCount_mul_root_le
  omega

/-- Sagan's inverse map $f^{-1} : \mathcal{Q}^{\ge 3}(n + 3) \to \mathcal{P}(n)$: given
`pair = (ν', r) ∈ halfTotientRootedPairs (n + 3)` with root `k = ν'.root` and right-tail copy
count `m' = ν'.tailCount`, let `s = m' * k`, form the partition `σ` of `s - 3` into ones and twos
containing `b = r * s / k - 1` twos and `(s - 3) - 2 * b` ones, and return `ν ⊕ σ` where
`ν = ν'.tailComplement`. -/
def halfTotientPairToPartition {n : ℕ}
    (pair : {q : RootedPartition (n + 3) × ℕ // q ∈ halfTotientRootedPairs (n + 3)}) :
    n.Partition :=
  let ν' := pair.1.1
  let r := pair.1.2
  let s := ν'.tailCount * ν'.root
  let b := r * s / ν'.root - 1
  let σ : (s - 3).Partition :=
    { parts := Multiset.replicate b 2 + Multiset.replicate (s - 3 - 2 * b) 1
      parts_pos := fun hx ↦ by
        rcases Multiset.mem_add.mp hx with h2 | h1
        · rw [(Multiset.mem_replicate.mp h2).2]; decide
        · rw [(Multiset.mem_replicate.mp h1).2]; decide
      parts_sum := by
        have h := two_mul_twos_add_three_le_of_halfTotientRootedPairs pair.2
        dsimp only [b, s, r, ν']
        rw [Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate, smul_eq_mul,
          smul_eq_mul]; omega }
  Equiv.cast (congrArg Nat.Partition (by exact sub_add_sub_three_of_halfTotientRootedPairs pair.2))
    (ν'.tailComplement.add σ)

/-- Explicit multiset of parts produced by `RootedPartition.halfTotientPairToPartition`. -/
@[simp] theorem halfTotientPairToPartition_parts {n : ℕ}
    (pair : {q : RootedPartition (n + 3) × ℕ // q ∈ halfTotientRootedPairs (n + 3)}) :
    (halfTotientPairToPartition pair).parts =
      pair.1.1.tailComplement.parts +
        (Multiset.replicate
            (pair.1.2 * (pair.1.1.tailCount * pair.1.1.root) / pair.1.1.root - 1) 2 +
          Multiset.replicate
            (pair.1.1.tailCount * pair.1.1.root - 3 -
              2 * (pair.1.2 * (pair.1.1.tailCount * pair.1.1.root) / pair.1.1.root - 1)) 1) := by
  dsimp only [halfTotientPairToPartition]
  rw [TauCeti.parts_equivCast (sub_add_sub_three_of_halfTotientRootedPairs pair.2),
    Nat.Partition.add_parts]

/-- Sagan's explicit bijection $\mathcal{P}(n) \simeq \mathcal{Q}^{\ge 3}(n + 3)$ between integer
partitions of `n` and half-totient rooted pairs in `halfTotientRootedPairs (n + 3)`. -/
def partitionEquivHalfTotientPairs (n : ℕ) :
    n.Partition ≃ {p : RootedPartition (n + 3) × ℕ // p ∈ halfTotientRootedPairs (n + 3)} where
  toFun p := ⟨partitionToHalfTotientPair p, partitionToHalfTotientPair_mem p⟩
  invFun pair := halfTotientPairToPartition pair
  left_inv p := by
    apply Nat.Partition.ext
    rw [halfTotientPairToPartition_parts]; dsimp only
    set s₀ := (p.parts.filter (· < 3)).sum + 3
    set t₀ := (p.lowerPartition 3).parts.count 2 + 1
    set g := Nat.gcd s₀ t₀
    have hs : g * (s₀ / g) = s₀ := Nat.mul_div_cancel' (Nat.gcd_dvd_left s₀ t₀)
    have ht : (t₀ / g) * g = t₀ := Nat.div_mul_cancel (Nat.gcd_dvd_right s₀ t₀)
    have ht_eq : t₀ = p.parts.count 2 + 1 := by
      dsimp only [t₀]; rw [Nat.Partition.count_lowerPartition_of_lt (by decide : 2 < 3)]
    have hdiv : (t₀ / g) * (g * (s₀ / g)) / (s₀ / g) = t₀ := by
      have hk_pos := Nat.lt_of_lt_of_le (by decide : 0 < 3) (three_le_div_gcd_lower_three p)
      rw [← mul_assoc, Nat.mul_div_cancel _ hk_pos, ht]
    rw [partitionToHalfTotientPair_fst_tailComplement_parts,
      partitionToHalfTotientPair_fst_tailCount, partitionToHalfTotientPair_fst_root,
      partitionToHalfTotientPair_snd, hdiv, hs]
    have hb : t₀ - 1 = p.parts.count 2 := by omega
    have hs_sub : s₀ - 3 = 2 * p.parts.count 2 + p.parts.count 1 := by
      dsimp only [s₀]; rw [Nat.add_sub_cancel, sum_filter_lt_three]
    have ha : s₀ - 3 - 2 * (t₀ - 1) = p.parts.count 1 := by omega
    rw [ha, hb, ← filter_lt_three_parts_eq_replicate, ← Nat.Partition.lowerPartition_parts,
      p.upper_parts_add_lower_parts 3]
  right_inv pair := by
    apply Subtype.ext
    obtain ⟨hge, hpsi⟩ := mem_halfTotientRootedPairs.mp pair.2
    obtain ⟨hr1, _, hcop⟩ := mem_psiFinset.mp hpsi
    set ν' := pair.1.1
    set r := pair.1.2
    set k := ν'.root
    set m' := ν'.tailCount
    set s := m' * k
    set b := r * s / k - 1
    have hk3 : 3 ≤ k := hge _ ν'.root_mem_parts
    have hm_pos : 0 < m' := ν'.tailCount_pos
    have hb_succ : b + 1 = r * m' := by
      have hdiv : r * s / k = r * m' := mul_tailCount_div_root ν' r
      have hrm_pos : 1 ≤ r * m' := Nat.mul_pos hr1 hm_pos
      dsimp only [b]; omega
    have h2b_bound : 2 * b + 3 ≤ s := two_mul_twos_add_three_le_of_halfTotientRootedPairs pair.2
    have htail_ge : ∀ x ∈ ν'.tailComplement.parts, 3 ≤ x := forall_ge_mem_tailComplement hge
    let p₀ : n.Partition := halfTotientPairToPartition pair
    have hp₀_parts : p₀.parts =
        ν'.tailComplement.parts +
          (Multiset.replicate b 2 + Multiset.replicate (s - 3 - 2 * b) 1) :=
      halfTotientPairToPartition_parts pair
    have hlow_lt : ∀ x ∈ Multiset.replicate b 2 + Multiset.replicate (s - 3 - 2 * b) 1, x < 3 :=
      fun x hx ↦ (Multiset.mem_add.mp hx).elim
        (fun h2 ↦ by rw [(Multiset.mem_replicate.mp h2).2]; decide)
        (fun h1 ↦ by rw [(Multiset.mem_replicate.mp h1).2]; decide)
    have hfilt_upper_low :
        (Multiset.replicate b 2 + Multiset.replicate (s - 3 - 2 * b) 1).filter (3 ≤ ·) = 0 :=
      Multiset.filter_eq_nil.mpr fun x hx ↦ not_le_of_gt (hlow_lt x hx)
    have hfilt_lower_high : ν'.tailComplement.parts.filter (· < 3) = 0 :=
      Multiset.filter_eq_nil.mpr fun x hx ↦ not_lt_of_ge (htail_ge x hx)
    have hupper : p₀.parts.filter (3 ≤ ·) = ν'.tailComplement.parts := by
      rw [hp₀_parts, Multiset.filter_add, Multiset.filter_eq_self.mpr htail_ge, hfilt_upper_low,
        add_zero]
    have hlower : p₀.parts.filter (· < 3) =
        Multiset.replicate b 2 + Multiset.replicate (s - 3 - 2 * b) 1 := by
      rw [hp₀_parts, Multiset.filter_add, hfilt_lower_high, Multiset.filter_eq_self.mpr hlow_lt,
        zero_add]
    have hs_out : (p₀.parts.filter (· < 3)).sum + 3 = s := by
      rw [hlower, Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate, smul_eq_mul,
        smul_eq_mul]; omega
    have ht_out : (p₀.lowerPartition 3).parts.count 2 + 1 = r * m' := by
      rw [Nat.Partition.lowerPartition_parts, hlower, Multiset.count_add,
        Multiset.count_replicate_self, Multiset.count_replicate, ite_eq_right (by decide : 1 ≠ 2),
        add_zero, hb_succ]
    have hgcd : Nat.gcd ((p₀.parts.filter (· < 3)).sum + 3)
        ((p₀.lowerPartition 3).parts.count 2 + 1) = m' := by
      rw [hs_out, ht_out, show s = k * m' by dsimp only [s]; exact mul_comm m' k,
        Nat.gcd_mul_right, hcop.symm.gcd_eq_one, one_mul]
    have hk_out : (partitionToHalfTotientPair p₀).1.root = k := by
      rw [partitionToHalfTotientPair_fst_root, hgcd, hs_out]; dsimp only [s]
      rw [mul_comm m' k, Nat.mul_div_cancel _ hm_pos]
    have hm_out : (partitionToHalfTotientPair p₀).1.tailCount = m' := by
      rw [partitionToHalfTotientPair_fst_tailCount, hgcd]
    have hr_out : (partitionToHalfTotientPair p₀).2 = r := by
      rw [partitionToHalfTotientPair_snd, hgcd, ht_out, Nat.mul_div_cancel _ hm_pos]
    refine Prod.ext (ext_parts_tailCount ?_ hk_out hm_out) hr_out
    rw [partitionToHalfTotientPair_fst_base_parts, hgcd, hs_out,
      show s / m' = k by dsimp only [s]; rw [mul_comm, Nat.mul_div_cancel _ hm_pos], hupper,
      tailComplement_parts]
    exact Multiset.sub_add_cancel (Multiset.le_count_iff_replicate_le.mp ν'.tailCount_le_count)

@[simp] theorem partitionEquivHalfTotientPairs_apply_coe {n : ℕ} (p : n.Partition) :
    (partitionEquivHalfTotientPairs n p).1 = partitionToHalfTotientPair p := rfl

@[simp] theorem partitionEquivHalfTotientPairs_symm_apply {n : ℕ}
    (pair : {p : RootedPartition (n + 3) × ℕ // p ∈ halfTotientRootedPairs (n + 3)}) :
    (partitionEquivHalfTotientPairs n).symm pair = halfTotientPairToPartition pair := rfl

/-! #### Worked Example at `n = 17` -/

/-- The integer partition $\lambda = (4, 4, 3, 2, 2, 1, 1) \vdash 17$, with parts `< 3` summing to
`6` and two copies of `2`. -/
def examplePartition17 : (17 : ℕ).Partition where
  parts := ↑[4, 4, 3, 2, 2, 1, 1]
  parts_pos := by decide
  parts_sum := by decide

@[simp] theorem examplePartition17_parts :
    examplePartition17.parts = ([4, 4, 3, 2, 2, 1, 1] : List ℕ) := rfl

/-- The rooted partition $\lambda' = (4, 4, 3, \hat{3}, 3, 3) \in \mathcal{S}_3^{\ge 3}(20)$
with `root = 3`, `rootIdx = 1`, and `tailCount = 3`. -/
def exampleHalfTotientRooted20 : RootedPartition 20 where
  base := { parts := ↑[4, 4, 3, 3, 3, 3], parts_pos := by decide, parts_sum := by decide }
  root := 3
  rootIdx := 1
  rootIdx_lt := by decide

@[simp] theorem exampleHalfTotientRooted20_base_parts :
    exampleHalfTotientRooted20.base.parts = ([4, 4, 3, 3, 3, 3] : List ℕ) := rfl

@[simp] theorem exampleHalfTotientRooted20_root : exampleHalfTotientRooted20.root = 3 := rfl
@[simp] theorem exampleHalfTotientRooted20_rootIdx : exampleHalfTotientRooted20.rootIdx = 1 := rfl

@[simp]
theorem exampleHalfTotientRooted20_tailCount : exampleHalfTotientRooted20.tailCount = 3 := by
  rw [tailCount_def, exampleHalfTotientRooted20_base_parts, exampleHalfTotientRooted20_root,
    exampleHalfTotientRooted20_rootIdx]; decide

/-- The pair `(exampleHalfTotientRooted20, 1)` belongs to `halfTotientRootedPairs 20`. -/
theorem exampleHalfTotientRooted20_pair_mem :
    (exampleHalfTotientRooted20, 1) ∈ halfTotientRootedPairs 20 := by
  rw [mem_halfTotientRootedPairs]; dsimp only
  rw [exampleHalfTotientRooted20_base_parts, exampleHalfTotientRooted20_root, mem_psiFinset]
  simp only [Multiset.mem_coe]; decide

/-- Forward evaluation of Sagan's half-totient bijection on `examplePartition17`:
`partitionEquivHalfTotientPairs 17` maps $(4, 4, 3, 2, 2, 1, 1)$ to
$((4, 4, 3, \hat{3}, 3, 3), 1)$. -/
theorem partitionEquivHalfTotientPairs_example17 :
    (partitionEquivHalfTotientPairs 17 examplePartition17).1 =
      (exampleHalfTotientRooted20, 1) := by
  rw [partitionEquivHalfTotientPairs_apply_coe]
  refine Prod.ext (ext_parts ?_ ?_ ?_) ?_
  · rw [partitionToHalfTotientPair_fst_base_parts, Nat.Partition.lowerPartition_parts,
      examplePartition17_parts, exampleHalfTotientRooted20_base_parts]; decide
  · rw [partitionToHalfTotientPair_fst_root, Nat.Partition.lowerPartition_parts,
      examplePartition17_parts, exampleHalfTotientRooted20_root]; decide
  · rw [partitionToHalfTotientPair_fst_rootIdx, Nat.Partition.lowerPartition_parts,
      examplePartition17_parts, exampleHalfTotientRooted20_rootIdx]; decide
  · rw [partitionToHalfTotientPair_snd, Nat.Partition.lowerPartition_parts,
      examplePartition17_parts]; decide

/-- Inverse evaluation of Sagan's half-totient bijection on `(exampleHalfTotientRooted20, 1)`:
`(partitionEquivHalfTotientPairs 17).symm` recovers `examplePartition17`. -/
theorem partitionEquivHalfTotientPairs_symm_example20 :
    (partitionEquivHalfTotientPairs 17).symm
        (mkHalfTotientRootedPair exampleHalfTotientRooted20 1
          (by rw [exampleHalfTotientRooted20_base_parts]; simp only [Multiset.mem_coe]; decide)
          (by rw [exampleHalfTotientRooted20_root, mem_psiFinset]; decide)) =
      examplePartition17 :=
  (partitionEquivHalfTotientPairs 17).symm_apply_eq.mpr
    (Subtype.ext
      (by rw [mkHalfTotientRootedPair_coe]; exact partitionEquivHalfTotientPairs_example17.symm))

end RootedPartition

/-- **Second Merca–Schmidt Euler totient partition identity** (rational form): for every `n : ℕ`,
$$p(n) = \sum_{k=3}^{n+3} \frac{\phi(k)}{2} S_k^{\ge 3}(n + 3),$$
proved bijectively via `RootedPartition.partitionEquivHalfTotientPairs`. -/
theorem card_partition_eq_sum_half_totient_mul (n : ℕ) :
    (Fintype.card n.Partition : ℚ) =
      ∑ k ∈ Finset.Icc 3 (n + 3),
        ((k.totient : ℚ) / 2) * (Nat.Partition.restrictedPartCountSum 3 k (n + 3) : ℚ) := by
  have hcard : Fintype.card n.Partition = #(RootedPartition.halfTotientRootedPairs (n + 3)) := by
    simpa only [Fintype.card_coe] using
      Fintype.card_congr (RootedPartition.partitionEquivHalfTotientPairs n)
  rw [hcard, RootedPartition.cast_card_halfTotientRootedPairs_add_three]

/-- **Second Merca–Schmidt Euler totient partition identity** (exact natural-number quotient form):
for every `n : ℕ`, `Fintype.card n.Partition` equals
`∑ k ∈ Finset.Icc 3 (n + 3), (k.totient / 2) * Nat.Partition.restrictedPartCountSum 3 k (n + 3)`. -/
theorem card_partition_eq_sum_totient_div_two_mul (n : ℕ) :
    Fintype.card n.Partition =
      ∑ k ∈ Finset.Icc 3 (n + 3),
        (k.totient / 2) * Nat.Partition.restrictedPartCountSum 3 k (n + 3) := by
  rw [← RootedPartition.card_halfTotientRootedPairs_add_three]
  simpa only [Fintype.card_coe] using
    Fintype.card_congr (RootedPartition.partitionEquivHalfTotientPairs n)

end Papers.arxiv_2310_19098

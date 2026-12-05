module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Chand Bhoria, Pramod Eyyunni,
   Runqiao Li, "On the combinatorics of r-chain minimal and maximal excludants",
   arXiv:2312.02620, https://arxiv.org/abs/2312.02620v1, DOI:
   https://doi.org/10.1016/j.disc.2024.114187. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02620.PartitionClasses
public import PaperLib.Combinatorics.Partition.PartMultiplicity

/-!
# Combinatorial Operator $\Phi$ and Bijection $\Delta$ for $r$-Chain Maximal Excludants

Combinatorial part-transfer operator $\Phi$ and cut-and-conjugate bijection $\Delta$ proving the
partition-pair identity behind the $r$-chain maximal excludant generating function in Section 4 of
`main.tex` (`arXiv:2312.02620`, *On the combinatorics of $r$-chain
minimal and maximal excludants*, Bhoria--Eyyunni--Li), verified under standard Lean axioms.

## Main declarations

All declarations live in the `Papers.arxiv_2312_02620` namespace:
* Part-transfer operator $\Phi$: `phiTransferParts`, `phiRetainParts`, `count_phiTransferParts`,
  `count_phiRetainParts`, `phiTransferParts_add_phiRetainParts`, `phiFirstSum`, `phiSecondSum`,
  `phiFirst`, `phiSecond`, `smallestPart_phiSecond`, `phiSecond_mem_minPartModPartitions`,
  `phiFirst_mem_countRestricted_of_forall_le`.
* Weighted pairs, modular pairs, and bijection $\Delta$:
  `intCast_largestPart_sub_maexChain_add_omegaCapWeight`, `maexWeightedPairs`,
  `maexStrictModPairs`, `deltaCutIndex_ge_of_mem_unboundedGapPartitions`, `deltaCutIndex_bounds`,
  `lowerCut_conjugate_mem_countRestricted`, `deltaMap`, `deltaInvIndex`, `deltaInvIndex_bounds`,
  `deltaInv`, `deltaEquiv`, `sum_largestPart_sub_maexChain_add_omegaCapWeight_eq`,
  `deltaEquiv_five_two_witness`.

## Source correspondence

* `main.tex` (`arXiv:2312.02620`), Section 4
  (, , operator $\Phi$, bijective proof of
  Theorem  via $\Delta$, lines 593--629): `phiFirst`, `phiSecond`,
  `maexWeightedPairs`, `maexStrictModPairs`, `deltaEquiv`,
  `sum_largestPart_sub_maexChain_add_omegaCapWeight_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_02620

open Nat.Partition
open scoped BigOperators Finset

/-! ### Section 1: Multiset Helpers and the Part-Transfer Operator $\Phi$ -/

private theorem count_finset_sum_replicate (s : Finset ℕ) (f : ℕ → ℕ) (x : ℕ) :
    (∑ t ∈ s, Multiset.replicate (f t) t).count x = if x ∈ s then f x else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.count_add, ih, Multiset.count_replicate]
    rcases eq_or_ne a x with rfl | hax <;> [simp [ha]; simp [hax, Ne.symm hax]]

private theorem card_filter_mono {s : Multiset ℕ} {P Q : ℕ → Prop} [DecidablePred P]
    [DecidablePred Q] (h : ∀ x, P x → Q x) : (s.filter P).card ≤ (s.filter Q).card := by
  have heq : (s.filter Q).filter P = s.filter P := by
    rw [Multiset.filter_filter]
    exact Multiset.filter_congr fun x _ ↦ ⟨And.left, fun hp ↦ ⟨hp, h x hp⟩⟩
  exact heq ▸ Multiset.card_le_card (Multiset.filter_le P (s.filter Q))

/-- Parts moved from `β` to `α` by the operator $\Phi$: for each distinct part `t` of `β` strictly
greater than `β.smallestPart`, `β.parts.count t % (r + 1)` copies of `t`. -/
def phiTransferParts {b : ℕ} (r : ℕ) (β : b.Partition) : Multiset ℕ :=
  ∑ t ∈ β.parts.toFinset.filter (β.smallestPart < ·),
    Multiset.replicate (β.parts.count t % (r + 1)) t

/-- Definitional unfolding of `phiTransferParts`. -/
theorem phiTransferParts_def {b : ℕ} (r : ℕ) (β : b.Partition) :
    phiTransferParts r β = ∑ t ∈ β.parts.toFinset.filter (β.smallestPart < ·),
      Multiset.replicate (β.parts.count t % (r + 1)) t := by rfl

/-- Parts kept in `β` by the operator $\Phi$: all copies of `β.smallestPart`, together with
`(β.parts.count t / (r + 1)) * (r + 1)` copies of each distinct part `t > β.smallestPart` of `β`. -/
def phiRetainParts {b : ℕ} (r : ℕ) (β : b.Partition) : Multiset ℕ :=
  Multiset.replicate (β.parts.count β.smallestPart) β.smallestPart +
    ∑ t ∈ β.parts.toFinset.filter (β.smallestPart < ·),
      Multiset.replicate ((β.parts.count t / (r + 1)) * (r + 1)) t

/-- Definitional unfolding of `phiRetainParts`. -/
theorem phiRetainParts_def {b : ℕ} (r : ℕ) (β : b.Partition) :
    phiRetainParts r β = Multiset.replicate (β.parts.count β.smallestPart) β.smallestPart +
      ∑ t ∈ β.parts.toFinset.filter (β.smallestPart < ·),
        Multiset.replicate ((β.parts.count t / (r + 1)) * (r + 1)) t := by rfl

/-- Multiplicity formula for `phiTransferParts r β`. -/
theorem count_phiTransferParts {b : ℕ} (r : ℕ) (β : b.Partition) (x : ℕ) :
    (phiTransferParts r β).count x =
      if β.smallestPart < x then β.parts.count x % (r + 1) else 0 := by
  rw [phiTransferParts_def, count_finset_sum_replicate]
  by_cases hlt : β.smallestPart < x <;>
    [by_cases hmem : x ∈ β.parts <;> simp [hlt, hmem]; simp [hlt]]

/-- Multiplicity formula for `phiRetainParts r β`. -/
theorem count_phiRetainParts {b : ℕ} (r : ℕ) (β : b.Partition) (x : ℕ) :
    (phiRetainParts r β).count x =
      if x = β.smallestPart then β.parts.count x
      else if β.smallestPart < x then (β.parts.count x / (r + 1)) * (r + 1) else 0 := by
  rw [phiRetainParts_def, Multiset.count_add, Multiset.count_replicate, count_finset_sum_replicate]
  by_cases hxs : x = β.smallestPart
  · subst hxs; simp
  · simp only [Ne.symm hxs, hxs, ↓reduceIte, zero_add]
    by_cases hlt : β.smallestPart < x <;>
      [by_cases hmem : x ∈ β.parts <;> simp [hlt, hmem]; simp [hlt]]

/-- The transferred and retained multisets partition `β.parts`. -/
@[simp] theorem phiTransferParts_add_phiRetainParts {b : ℕ} (r : ℕ) (β : b.Partition) :
    phiTransferParts r β + phiRetainParts r β = β.parts := by
  ext x; rw [Multiset.count_add, count_phiTransferParts, count_phiRetainParts]
  rcases lt_trichotomy x β.smallestPart with hlt | rfl | hgt
  · simp [show ¬ β.smallestPart < x by omega, hlt.ne,
      show x ∉ β.parts from fun h ↦ (smallestPart_le_of_mem h).not_gt hlt]
  · simp
  · simp only [hgt, hgt.ne', ↓reduceIte]; rw [add_comm, mul_comm, Nat.div_add_mod]

/-- Size of the first output partition $\Phi(\alpha)$ under $\Phi(\alpha, \beta)$. -/
def phiFirstSum {b : ℕ} (r : ℕ) (a : ℕ) (β : b.Partition) : ℕ := a + (phiTransferParts r β).sum

/-- Definitional unfolding of `phiFirstSum`. -/
theorem phiFirstSum_def {b : ℕ} (r : ℕ) (a : ℕ) (β : b.Partition) :
    phiFirstSum r a β = a + (phiTransferParts r β).sum := by rfl

/-- Size of the second output partition $\Phi(\beta)$ under $\Phi(\alpha, \beta)$. -/
def phiSecondSum {b : ℕ} (r : ℕ) (β : b.Partition) : ℕ := (phiRetainParts r β).sum

/-- Definitional unfolding of `phiSecondSum`. -/
theorem phiSecondSum_def {b : ℕ} (r : ℕ) (β : b.Partition) :
    phiSecondSum r β = (phiRetainParts r β).sum := by rfl

/-- Total size preservation `phiFirstSum r a β + phiSecondSum r β = a + b` under $\Phi$. -/
theorem phiFirstSum_add_phiSecondSum {b : ℕ} (r : ℕ) (a : ℕ) (β : b.Partition) :
    phiFirstSum r a β + phiSecondSum r β = a + b := by
  rw [phiFirstSum_def, phiSecondSum_def, add_assoc, ← Multiset.sum_add,
    phiTransferParts_add_phiRetainParts, β.parts_sum]

/-- First component $\Phi(\alpha)$ of $\Phi(\alpha, \beta)$, adjoining `phiTransferParts r β`. -/
def phiFirst {a b : ℕ} (r : ℕ) (α : a.Partition) (β : b.Partition) :
    (phiFirstSum r a β).Partition where
  parts := α.parts + phiTransferParts r β
  parts_pos hx := (Multiset.mem_add.mp hx).elim α.parts_pos fun htr ↦
    β.parts_pos (phiTransferParts_add_phiRetainParts r β ▸ Multiset.mem_add.mpr (Or.inl htr))
  parts_sum := by rw [Multiset.sum_add, α.parts_sum, phiFirstSum_def]

@[simp] theorem phiFirst_parts {a b : ℕ} (r : ℕ) (α : a.Partition) (β : b.Partition) :
    (phiFirst r α β).parts = α.parts + phiTransferParts r β := by rfl

/-- Second component $\Phi(\beta)$ of $\Phi(\alpha, \beta)$, keeping `phiRetainParts r β`. -/
def phiSecond {b : ℕ} (r : ℕ) (β : b.Partition) : (phiSecondSum r β).Partition where
  parts := phiRetainParts r β
  parts_pos hx := β.parts_pos
    (phiTransferParts_add_phiRetainParts r β ▸ Multiset.mem_add.mpr (Or.inr hx))
  parts_sum := by rw [phiSecondSum_def]

@[simp] theorem phiSecond_parts {b : ℕ} (r : ℕ) (β : b.Partition) :
    (phiSecond r β).parts = phiRetainParts r β := by rfl

/-- `phiSecondSum r β = 0` if and only if `b = 0`. -/
@[simp] theorem phiSecondSum_eq_zero_iff {b : ℕ} (r : ℕ) (β : b.Partition) :
    phiSecondSum r β = 0 ↔ b = 0 := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · have := phiFirstSum_add_phiSecondSum r 0 β; omega
  · refine ⟨fun h0 ↦ ?_, fun hb0 ↦ absurd hb0 hb.ne'⟩
    have hmem : β.smallestPart ∈ phiRetainParts r β := by
      rw [← Multiset.count_pos, count_phiRetainParts]; simp only [↓reduceIte]
      exact Multiset.count_pos.mpr (smallestPart_mem_parts hb β)
    have := smallestPart_pos hb β
    have : β.smallestPart ≤ phiSecondSum r β := phiSecondSum_def r β ▸ Multiset.le_sum_of_mem hmem
    omega

/-- The operator $\Phi$ preserves `smallestPart`:
`(phiSecond r β).smallestPart = β.smallestPart`. -/
@[simp] theorem smallestPart_phiSecond {b : ℕ} (r : ℕ) (β : b.Partition) :
    (phiSecond r β).smallestPart = β.smallestPart := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [smallestPart_zero, smallestPart_eq_zero_iff]; exact (phiSecondSum_eq_zero_iff r β).mpr rfl
  · rw [smallestPart_eq_iff (smallestPart_pos hb β), phiSecond_parts]
    refine ⟨?_, fun a ha ↦ smallestPart_le_of_mem
      (phiTransferParts_add_phiRetainParts r β ▸ Multiset.mem_add.mpr (Or.inr ha))⟩
    rw [← Multiset.count_pos, count_phiRetainParts]; simp only [↓reduceIte]
    exact Multiset.count_pos.mpr (smallestPart_mem_parts hb β)

/-- `phiSecond r β` always belongs to `minPartModPartitions (phiSecondSum r β) (r + 1)`. -/
theorem phiSecond_mem_minPartModPartitions {b : ℕ} (r : ℕ) (β : b.Partition) :
    phiSecond r β ∈ minPartModPartitions (phiSecondSum r β) (r + 1) := by
  rw [mem_minPartModPartitions, smallestPart_phiSecond]; intro t ht
  rw [phiSecond_parts, count_phiRetainParts]; simp only [ht.ne', ht, ↓reduceIte]
  exact dvd_mul_left (r + 1) _

/-- If `α` is `(r + 1)`-strict and every part of `α` is at most every part of `β`, then
`phiFirst r α β` is `(r + 1)`-strict. -/
theorem phiFirst_mem_countRestricted_of_forall_le {a b : ℕ} (r : ℕ)
    {α : a.Partition} {β : b.Partition} (hα : α ∈ countRestricted a (r + 1))
    (hle : ∀ x ∈ α.parts, ∀ y ∈ β.parts, x ≤ y) :
    phiFirst r α β ∈ countRestricted (phiFirstSum r a β) (r + 1) := by
  rw [countRestricted, Finset.mem_filter] at hα ⊢; refine ⟨Finset.mem_univ _, fun t ht ↦ ?_⟩
  rw [phiFirst_parts] at ht ⊢; rw [← Multiset.count_pos] at ht
  rw [Multiset.count_add, count_phiTransferParts] at ht ⊢
  split_ifs at ht ⊢ with hgt
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp only [partition_zero_parts, Multiset.count_zero, Nat.zero_mod, add_zero] at ht ⊢
      exact hα.2 t (Multiset.count_pos.mp ht)
    · have ht_not : t ∉ α.parts := fun hta ↦
        (hle t hta β.smallestPart (smallestPart_mem_parts hb β)).not_gt hgt
      rw [Multiset.count_eq_zero.mpr ht_not, zero_add]; exact Nat.mod_lt _ (Nat.succ_pos r)
  · rw [add_zero] at ht ⊢; exact hα.2 t (Multiset.count_pos.mp ht)

/-! ### Section 2: Domain, Codomain, and Cut Properties for the Bijection $\Delta$ -/

/-- Exact integer-cast formula confirming that `p.largestPart - maexChain p r + omegaCapWeight r p`
has no truncated natural-number subtraction. -/
theorem intCast_largestPart_sub_maexChain_add_omegaCapWeight {n : ℕ} (p : n.Partition) (r : ℕ) :
    ((p.largestPart - maexChain p r + omegaCapWeight r p : ℕ) : ℤ) =
      (p.largestPart : ℤ) - (maexChain p r : ℤ) + (omegaCapWeight r p : ℤ) := by
  have := maexChain_le_largestPart p r; omega

/-- Domain finset of pairs `(p, i)` with `p : n.Partition` and
`1 ≤ i ≤ p.largestPart - maexChain p r + omegaCapWeight r p`. -/
def maexWeightedPairs (n r : ℕ) : Finset (Σ _ : n.Partition, ℕ) :=
  (Finset.univ : Finset n.Partition).sigma fun p ↦
    Finset.Icc 1 (p.largestPart - maexChain p r + omegaCapWeight r p)

/-- Definitional unfolding of `maexWeightedPairs`. -/
theorem maexWeightedPairs_def (n r : ℕ) :
    maexWeightedPairs n r = (Finset.univ : Finset n.Partition).sigma fun p ↦
      Finset.Icc 1 (p.largestPart - maexChain p r + omegaCapWeight r p) := by rfl

@[simp, grind =] theorem mem_maexWeightedPairs {n r : ℕ} {x : Σ _ : n.Partition, ℕ} :
    x ∈ maexWeightedPairs n r ↔
      1 ≤ x.2 ∧ x.2 ≤ x.1.largestPart - maexChain x.1 r + omegaCapWeight r x.1 := by
  simp [maexWeightedPairs_def]

/-- Cardinality of `maexWeightedPairs n r`. -/
theorem card_maexWeightedPairs (n r : ℕ) :
    (maexWeightedPairs n r).card =
      ∑ p : n.Partition, (p.largestPart - maexChain p r + omegaCapWeight r p) := by
  rw [maexWeightedPairs_def, Finset.card_sigma]; exact Finset.sum_congr rfl fun _ _ ↦ by simp

/-- Codomain finset of pairs `(ab, (α, β))` with `ab.1 + ab.2 = n`,
`α ∈ countRestricted ab.1 (r + 1)`, and `β ∈ minPartModPartitions ab.2 (r + 1)`. -/
def maexStrictModPairs (n r : ℕ) : Finset (Σ ab : ℕ × ℕ, ab.1.Partition × ab.2.Partition) :=
  (Finset.antidiagonal n).sigma fun ab ↦
    countRestricted ab.1 (r + 1) ×ˢ minPartModPartitions ab.2 (r + 1)

/-- Definitional unfolding of `maexStrictModPairs`. -/
theorem maexStrictModPairs_def (n r : ℕ) :
    maexStrictModPairs n r = (Finset.antidiagonal n).sigma fun ab ↦
      countRestricted ab.1 (r + 1) ×ˢ minPartModPartitions ab.2 (r + 1) := by rfl

@[simp, grind =] theorem mem_maexStrictModPairs {n r : ℕ}
    {y : Σ ab : ℕ × ℕ, ab.1.Partition × ab.2.Partition} :
    y ∈ maexStrictModPairs n r ↔ y.1.1 + y.1.2 = n ∧ y.2.1 ∈ countRestricted y.1.1 (r + 1) ∧
      y.2.2 ∈ minPartModPartitions y.1.2 (r + 1) := by simp [maexStrictModPairs_def]

/-- Cardinality of `maexStrictModPairs n r`. -/
theorem card_maexStrictModPairs (n r : ℕ) :
    (maexStrictModPairs n r).card = ∑ ab ∈ Finset.antidiagonal n,
      (countRestricted ab.1 (r + 1)).card * (minPartModPartitions ab.2 (r + 1)).card := by
  rw [maexStrictModPairs_def, Finset.card_sigma]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.card_product _ _

/-- Sharp cut-index lower bound `2 + maexChain p r - r ≤ p.largestPart + 2 - i` when
`p ∈ unboundedGapPartitions n r`. -/
theorem deltaCutIndex_ge_of_mem_unboundedGapPartitions {n r i : ℕ} (hr : 0 < r)
    {p : n.Partition} (hp : p ∈ unboundedGapPartitions n r)
    (hi : i ≤ p.largestPart - maexChain p r + omegaCapWeight r p) :
    2 + maexChain p r - r ≤ p.largestPart + 2 - i := by
  have hmpos : 0 < maexChain p r := (mem_unboundedGapPartitions_iff_maexChain_pos hr).mp hp
  have := le_maexChain_of_pos hmpos; have := maexChain_lt_largestPart_of_pos hmpos
  rw [omegaCapWeight_of_mem_unboundedGapPartitions hp] at hi; omega

/-- Well-definedness bounds `1 ≤ p.largestPart + 2 - i ≤ p.largestPart + 1` and
`i ≤ p.largestPart + 1` for every `(p, i) ∈ maexWeightedPairs n r` when `0 < r`. -/
theorem deltaCutIndex_bounds {n r i : ℕ} (hr : 0 < r) {p : n.Partition}
    (hi1 : 1 ≤ i) (hi2 : i ≤ p.largestPart - maexChain p r + omegaCapWeight r p) :
    1 ≤ p.largestPart + 2 - i ∧ p.largestPart + 2 - i ≤ p.largestPart + 1 ∧
      i ≤ p.largestPart + 1 := by
  by_cases hp : p ∈ boundedGapPartitions n r
  · rw [(mem_boundedGapPartitions_iff_maexChain_eq_zero hr).mp hp,
      omegaCapWeight_of_mem_boundedGapPartitions hp] at hi2; omega
  · have hp' : p ∈ unboundedGapPartitions n r := mem_unboundedGapPartitions.mpr hp
    have hmpos : 0 < maexChain p r := (mem_unboundedGapPartitions_iff_maexChain_pos hr).mp hp'
    have := le_maexChain_of_pos hmpos; have := maexChain_lt_largestPart_of_pos hmpos
    rw [omegaCapWeight_of_mem_unboundedGapPartitions hp'] at hi2; omega

private theorem exists_getElem_eq_of_sortedGE_count_ge {D : List ℕ} (hD : D.SortedGE)
    {v r : ℕ} (hv : r + 1 ≤ D.count v) :
    ∃ j, ∃ hj : j + r < D.length, D[j] = D[j + r] := by
  induction D with
  | nil => simp at hv
  | cons a tl ih =>
    by_cases hva : v = a
    · subst hva
      have hjr : 0 + r < (v :: tl).length := by have := hv.trans List.count_le_length; omega
      refine ⟨0, hjr, ?_⟩
      have hle := hD.getElem_ge_getElem_of_le (hi := hjr) (hj := by simp) (Nat.zero_le _)
      by_contra hne
      have hdrop0 : ((v :: tl).drop r).count v = 0 := by
        rw [List.count_eq_zero]; intro hx
        obtain ⟨t, ht, hvt⟩ := List.getElem_of_mem hx; rw [List.getElem_drop] at hvt
        have hrt : r + t < (v :: tl).length := by rw [List.length_drop] at ht; omega
        have := hD.getElem_ge_getElem_of_le (hi := hrt) (hj := hjr) (by omega)
        simp only [List.getElem_cons_zero] at hle hne; omega
      have hcnt : (v :: tl).count v ≤ r := by
        conv_lhs => rw [← List.take_append_drop r (v :: tl), List.count_append, hdrop0, add_zero]
        exact List.count_le_length.trans (List.length_take_le r (v :: tl))
      omega
    · rw [List.count_cons_of_ne (Ne.symm hva)] at hv
      obtain ⟨j, hj, heq⟩ := ih hD.pairwise.tail.sortedGE hv
      refine ⟨j + 1, by simp; omega, ?_⟩
      simp only [List.getElem_cons_succ, show j + 1 + r = (j + r) + 1 by omega]; exact heq

/-- For `0 < r` and `i ≤ p.largestPart - maexChain p r + omegaCapWeight r p`, the lower cut
`lowerCut p.conjugate (p.largestPart + 2 - i)` is `(r + 1)`-strict. -/
theorem lowerCut_conjugate_mem_countRestricted {n r i : ℕ} (hr : 0 < r) {p : n.Partition}
    (hi2 : i ≤ p.largestPart - maexChain p r + omegaCapWeight r p) :
    lowerCut p.conjugate (p.largestPart + 2 - i) ∈
      countRestricted (lowerCutSum p.conjugate (p.largestPart + 2 - i)) (r + 1) := by
  set c := p.largestPart + 2 - i
  by_cases hp : p ∈ boundedGapPartitions n r
  · have hconj := mem_boundedGapPartitions_iff_conjugate_mem_countRestricted.mp hp
    rw [countRestricted, Finset.mem_filter] at hconj ⊢; refine ⟨Finset.mem_univ _, fun v hv ↦ ?_⟩
    have hsum := upperCut_parts_add_lowerCut_parts p.conjugate c
    have hv_mem : v ∈ p.conjugate.parts := hsum ▸ Multiset.mem_add.mpr (Or.inr hv)
    have hcnt := congrArg (Multiset.count v) hsum; rw [Multiset.count_add] at hcnt
    exact lt_of_le_of_lt (by omega) (hconj.2 v hv_mem)
  · have hp' : p ∈ unboundedGapPartitions n r := mem_unboundedGapPartitions.mpr hp
    have hmpos : 0 < maexChain p r := (mem_unboundedGapPartitions_iff_maexChain_pos hr).mp hp'
    have hrle := le_maexChain_of_pos hmpos
    have hcge := deltaCutIndex_ge_of_mem_unboundedGapPartitions hr hp' hi2
    rw [countRestricted, Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun v _ ↦ ?_⟩
    by_contra! hvge; rw [lowerCut_parts, Multiset.coe_count] at hvge
    obtain ⟨j₀, hj₀, heqD⟩ := exists_getElem_eq_of_sortedGE_count_ge
      (Multiset.pairwise_sort p.conjugate.parts (· ≥ ·)).drop.sortedGE hvge
    rw [List.length_drop, length_conjugate_parts_sort] at hj₀
    rw [List.getElem_drop, List.getElem_drop] at heqD; set j := c - 1 + j₀
    have hd1 : (p.conjugate.parts.sort (· ≥ ·))[c - 1 + j₀]'(by
        rw [length_conjugate_parts_sort]; omega) = (p.parts.filter (fun x ↦ j < x)).card := by
      rw [← List.getD_eq_getElem _ 0 (by rw [length_conjugate_parts_sort]; omega),
        getD_conjugate_parts_sort]
    have hd2 : (p.conjugate.parts.sort (· ≥ ·))[c - 1 + (j₀ + r)]'(by
        rw [length_conjugate_parts_sort]; omega) = (p.parts.filter (fun x ↦ j + r < x)).card := by
      rw [← List.getD_eq_getElem _ 0 (by rw [length_conjugate_parts_sort]; omega),
        show c - 1 + (j₀ + r) = j + r by omega, getD_conjugate_parts_sort]
    have hcard_eq := hd1.symm.trans (heqD.trans hd2)
    obtain ⟨m, hmI, hmp⟩ := ((maexChain_eq_iff hmpos).mp rfl).2.2.2 (j + r) (by omega) (by omega)
    rw [Finset.mem_Icc] at hmI
    have hsp := congrArg Multiset.card
      (Multiset.filter_add_not (fun x ↦ j + r < x) (p.parts.filter (fun x ↦ j < x)))
    rw [Multiset.card_add, Multiset.filter_filter,
      Multiset.filter_congr (fun _ _ ↦ by omega : ∀ x ∈ p.parts, (j + r < x ∧ j < x) ↔ j + r < x),
      ← hcard_eq] at hsp
    have hrem0 := Nat.add_left_cancel (hsp.trans (add_zero _).symm)
    have hm_in : m ∈ (p.parts.filter (fun x ↦ j < x)).filter (fun x ↦ ¬ j + r < x) :=
      Multiset.mem_filter.mpr ⟨Multiset.mem_filter.mpr ⟨hmp, by omega⟩, by omega⟩
    exact absurd hm_in (Multiset.card_eq_zero.mp hrem0 ▸ Multiset.notMem_zero m)

/-! ### Section 3: Forward Map $\Delta$, Inverse Map $\Delta^{-1}$, and Equivalence `deltaEquiv` -/

private def castPartition {m n : ℕ} (h : m = n) (p : m.Partition) : n.Partition :=
  ⟨p.parts, p.parts_pos, h ▸ p.parts_sum⟩

@[simp] private theorem castPartition_parts {m n : ℕ} (h : m = n) (p : m.Partition) :
    (castPartition h p).parts = p.parts := by rfl

private theorem conjugate_parts_eq_of_parts_eq {m n : ℕ} {q : m.Partition} {p : n.Partition}
    (h : q.parts = p.parts) : q.conjugate.parts = p.conjugate.parts := by
  have hmn : m = n := by rw [← q.parts_sum, h, p.parts_sum]
  subst hmn; rw [Nat.Partition.ext h]

private theorem take_drop_sort_eq_of_ge_le {A B : Multiset ℕ} {s : ℕ}
    (hA : ∀ a ∈ A, s ≤ a) (hB : ∀ b ∈ B, b ≤ s) :
    (↑(((A + B).sort (· ≥ ·)).take A.card) : Multiset ℕ) = A ∧
      (↑(((A + B).sort (· ≥ ·)).drop A.card) : Multiset ℕ) = B := by
  let T : Multiset ℕ := ↑(((A + B).sort (· ≥ ·)).take A.card)
  let D : Multiset ℕ := ↑(((A + B).sort (· ≥ ·)).drop A.card)
  have hTD : T + D = A + B := by
    dsimp only [T, D]; rw [Multiset.coe_add, List.take_append_drop, Multiset.sort_eq]
  have hTcard : T.card = A.card := by
    dsimp only [T]; rw [Multiset.coe_card, List.length_take, Multiset.length_sort,
      Multiset.card_add]; omega
  have hDcard : D.card = B.card := by
    have hc := congrArg Multiset.card hTD; rw [Multiset.card_add, Multiset.card_add, hTcard] at hc
    omega
  have hpair : ∀ t ∈ T, ∀ d ∈ D, d ≤ t := by
    have hp := Multiset.pairwise_sort (A + B) (· ≥ ·)
    rw [← List.take_append_drop A.card ((A + B).sort (· ≥ ·)), List.pairwise_append] at hp
    exact fun t ht d hd ↦ hp.2.2 t (Multiset.mem_coe.mp ht) d (Multiset.mem_coe.mp hd)
  have hT_ge : ∀ t ∈ T, s ≤ t := fun t ht ↦ by
    by_contra! hlt
    have hf := congrArg (fun M : Multiset ℕ ↦ (M.filter (fun x ↦ x < s)).card) hTD
    rw [Multiset.filter_add, Multiset.filter_add,
      Multiset.filter_eq_self.mpr (fun d hd ↦ lt_of_le_of_lt (hpair t ht d hd) hlt),
      Multiset.filter_eq_nil.mpr (fun a ha has ↦ (hA a ha).not_gt has), zero_add,
      Multiset.card_add, hDcard] at hf
    have : 1 ≤ (T.filter (fun x ↦ x < s)).card :=
      Multiset.card_pos_iff_exists_mem.mpr ⟨t, Multiset.mem_filter.mpr ⟨ht, hlt⟩⟩
    have := Multiset.card_le_card (Multiset.filter_le (fun x ↦ x < s) B); omega
  have hD_le : ∀ d ∈ D, d ≤ s := fun d hd ↦ by
    by_contra! hgt
    have hf := congrArg (fun M : Multiset ℕ ↦ (M.filter (fun x ↦ s < x)).card) hTD
    rw [Multiset.filter_add, Multiset.filter_add,
      Multiset.filter_eq_self.mpr (fun t ht ↦ lt_of_lt_of_le hgt (hpair t ht d hd)),
      Multiset.filter_eq_nil.mpr (fun b hb hbs ↦ (hB b hb).not_gt hbs), add_zero,
      Multiset.card_add, hTcard] at hf
    have : 1 ≤ (D.filter (fun x ↦ s < x)).card :=
      Multiset.card_pos_iff_exists_mem.mpr ⟨d, Multiset.mem_filter.mpr ⟨hd, hgt⟩⟩
    have := Multiset.card_le_card (Multiset.filter_le (fun x ↦ s < x) A); omega
  have hgt_eq : T.filter (fun x ↦ s < x) = A.filter (fun x ↦ s < x) := by
    have hf := congrArg (Multiset.filter (fun x ↦ s < x)) hTD
    rwa [Multiset.filter_add, Multiset.filter_add,
      Multiset.filter_eq_nil.mpr (fun d hd h ↦ (hD_le d hd).not_gt h),
      Multiset.filter_eq_nil.mpr (fun b hb h ↦ (hB b hb).not_gt h), add_zero, add_zero] at hf
  have hTA : T = A := by
    have hcT := congrArg Multiset.card (Multiset.filter_add_not (fun x ↦ s < x) T)
    have hcA := congrArg Multiset.card (Multiset.filter_add_not (fun x ↦ s < x) A)
    rw [Multiset.card_add, Multiset.filter_congr (fun x hx ↦ by have := hT_ge x hx; omega :
      ∀ x ∈ T, ¬ s < x ↔ s = x), ← Multiset.count_eq_card_filter_eq, hgt_eq, hTcard] at hcT
    rw [Multiset.card_add, Multiset.filter_congr (fun x hx ↦ by have := hA x hx; omega :
      ∀ x ∈ A, ¬ s < x ↔ s = x), ← Multiset.count_eq_card_filter_eq] at hcA
    ext x; rcases lt_trichotomy x s with hlt | rfl | hgt
    · rw [Multiset.count_eq_zero.mpr (fun h ↦ (hT_ge x h).not_gt hlt),
        Multiset.count_eq_zero.mpr (fun h ↦ (hA x h).not_gt hlt)]
    · omega
    · have hc := congrArg (Multiset.count x) hgt_eq
      rwa [Multiset.count_filter_of_pos hgt, Multiset.count_filter_of_pos hgt] at hc
  exact ⟨hTA, add_left_cancel (hTA ▸ hTD)⟩

/-- Forward map $\Delta(\lambda, i) = \Phi(\lambda'\downarrow^{(\ell(\lambda) + 2 - i)},
\lambda'\uparrow^{(\ell(\lambda) + 2 - i)})$ from `maexWeightedPairs n r` to
`maexStrictModPairs n r` for `0 < r`. -/
def deltaMap (n : ℕ) {r : ℕ} (hr : 0 < r) (x : ↥(maexWeightedPairs n r)) :
    ↥(maexStrictModPairs n r) :=
  let p := x.1.1; let c := p.largestPart + 2 - x.1.2
  let α₀ := lowerCut p.conjugate c; let β₀ := upperCut p.conjugate c
  ⟨⟨(phiFirstSum r (lowerCutSum p.conjugate c) β₀, phiSecondSum r β₀),
    (phiFirst r α₀ β₀, phiSecond r β₀)⟩, by
    obtain ⟨_, hi2⟩ := mem_maexWeightedPairs.mp x.2
    rw [mem_maexStrictModPairs]
    exact ⟨by rw [phiFirstSum_add_phiSecondSum, add_comm, upperCutSum_add_lowerCutSum],
      phiFirst_mem_countRestricted_of_forall_le r (lowerCut_conjugate_mem_countRestricted hr hi2)
        (fun a ha b hb ↦ forall_mem_lowerCut_le_of_mem_upperCut p.conjugate c b hb a ha),
      phiSecond_mem_minPartModPartitions r β₀⟩⟩

/-- Recovered index `i` for $\Delta^{-1}(\alpha, \beta)$: `α.parts.card + 1` when `b = 0`, and
`(α.parts.filter (· ≤ β.smallestPart)).card + 1` when `b > 0`. -/
def deltaInvIndex {a b : ℕ} (α : a.Partition) (β : b.Partition) : ℕ :=
  if b = 0 then α.parts.card + 1 else (α.parts.filter (· ≤ β.smallestPart)).card + 1

/-- Definitional unfolding of `deltaInvIndex`. -/
theorem deltaInvIndex_def {a b : ℕ} (α : a.Partition) (β : b.Partition) :
    deltaInvIndex α β =
      if b = 0 then α.parts.card + 1
      else (α.parts.filter (· ≤ β.smallestPart)).card + 1 := by rfl

/-- For `0 < r`, `α ∈ countRestricted a (r + 1)`, and `β : b.Partition`, the recovered pair
`((α.add β).conjugate, deltaInvIndex α β)` satisfies the `maexWeightedPairs` bounds. -/
theorem deltaInvIndex_bounds {a b r : ℕ} (hr : 0 < r)
    {α : a.Partition} (hα : α ∈ countRestricted a (r + 1)) {β : b.Partition} :
    1 ≤ deltaInvIndex α β ∧
      deltaInvIndex α β ≤
        (α.add β).conjugate.largestPart - maexChain (α.add β).conjugate r +
          omegaCapWeight r (α.add β).conjugate := by
  set q := α.add β; set p := q.conjugate
  have hplen : p.largestPart = q.parts.card := largestPart_conjugate q
  rw [deltaInvIndex_def]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp only [↓reduceIte]
    have hqp : q.parts = α.parts := by rw [add_parts, partition_zero_parts, add_zero]
    have hp_bg : p ∈ boundedGapPartitions (a + 0) r := by
      rw [mem_boundedGapPartitions_iff_conjugate_mem_countRestricted, conjugate_conjugate]
      rw [countRestricted, Finset.mem_filter] at hα ⊢
      exact ⟨Finset.mem_univ _, fun i hi ↦ hqp ▸ hα.2 i (hqp ▸ hi)⟩
    rw [(mem_boundedGapPartitions_iff_maexChain_eq_zero hr).mp hp_bg,
      omegaCapWeight_of_mem_boundedGapPartitions hp_bg, hplen, hqp]; omega
  · simp only [hb.ne', ↓reduceIte]; refine ⟨Nat.succ_pos _, ?_⟩
    by_cases hp_bg : p ∈ boundedGapPartitions (a + b) r
    · rw [(mem_boundedGapPartitions_iff_maexChain_eq_zero hr).mp hp_bg,
        omegaCapWeight_of_mem_boundedGapPartitions hp_bg, hplen, card_add_parts]
      have := Multiset.card_le_card (Multiset.filter_le (· ≤ β.smallestPart) α.parts); omega
    · have hp_ub : p ∈ unboundedGapPartitions (a + b) r := mem_unboundedGapPartitions.mpr hp_bg
      set M := maexChain p r
      have hM_pos : 0 < M := (mem_unboundedGapPartitions_iff_maexChain_pos hr).mp hp_ub
      have hrM := le_maexChain_of_pos hM_pos; have hMl := maexChain_lt_largestPart_of_pos hM_pos
      rw [omegaCapWeight_of_mem_unboundedGapPartitions hp_ub]
      set H := (p.parts.filter (M < ·)).card
      have hLlen : (p.conjugate.parts.sort (· ≥ ·)).length = p.largestPart :=
        length_conjugate_parts_sort p
      have hget_ge : ∀ j ≤ M, H ≤ (p.conjugate.parts.sort (· ≥ ·)).getD j 0 := fun j hj ↦ by
        rw [getD_conjugate_parts_sort]; exact card_filter_mono fun _ hx ↦ lt_of_le_of_lt hj hx
      have hH_cnt : r + 1 ≤ q.parts.count H := by
        let S := ((p.conjugate.parts.sort (· ≥ ·)).take (M + 1)).drop (M - r)
        have hSlen : S.length = r + 1 := by
          dsimp only [S]; rw [List.length_drop, List.length_take]; omega
        have hSall : ∀ x ∈ S, H = x := fun x hx ↦ by
          obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx
          have hidx : M - r + t < (p.conjugate.parts.sort (· ≥ ·)).length := by
            rw [hSlen] at ht; omega
          dsimp only [S]
          rw [List.getElem_drop, List.getElem_take, ← List.getD_eq_getElem _ 0 hidx,
            getD_conjugate_parts_sort]
          refine congrArg Multiset.card (Multiset.filter_congr fun y hy ↦ ⟨by omega, fun hyj ↦ ?_⟩)
          by_contra! hyle; rw [hSlen] at ht
          exact notMem_parts_of_maexChain_pos hM_pos y (Finset.mem_Icc.mpr ⟨by omega, hyle⟩) hy
        have hL_cnt : r + 1 ≤ (p.conjugate.parts.sort (· ≥ ·)).count H := by
          rw [← hSlen, ← List.count_eq_length.mpr hSall]
          exact ((List.drop_sublist _ _).trans (List.take_sublist _ _)).count_le H
        rwa [← Multiset.coe_count, Multiset.sort_eq, conjugate_conjugate] at hL_cnt
      have hαH : α.parts.count H ≤ r := by
        rw [countRestricted, Finset.mem_filter] at hα
        by_cases hmem : H ∈ α.parts
        · exact Nat.lt_succ_iff.mp (hα.2 H hmem)
        · rw [Multiset.count_eq_zero.mpr hmem]; exact Nat.zero_le r
      have hsH : β.smallestPart ≤ H := smallestPart_le_of_mem <|
        Multiset.count_pos.mp (by rw [count_add_parts] at hH_cnt; omega)
      have hq_ltH : (q.parts.filter (· < H)).card ≤ p.largestPart - (M + 1) := by
        let Lt := (p.conjugate.parts.sort (· ≥ ·)).take (M + 1)
        let Ld := (p.conjugate.parts.sort (· ≥ ·)).drop (M + 1)
        have hLt_nil : (↑Lt : Multiset ℕ).filter (· < H) = 0 :=
          Multiset.filter_eq_nil.mpr fun x hx hlt ↦ by
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (Multiset.mem_coe.mp hx)
            have hjlen : Lt.length = M + 1 := List.length_take_of_le (by omega)
            have hval : Lt[j] = (p.conjugate.parts.sort (· ≥ ·)).getD j 0 := by
              dsimp only [Lt]; rw [List.getElem_take, ← List.getD_eq_getElem _ 0 (by omega)]
            have := hget_ge j (by omega); omega
        have hqL : q.parts = ↑Lt + ↑Ld := by
          dsimp only [Lt, Ld]; rw [Multiset.coe_add, List.take_append_drop, Multiset.sort_eq,
            conjugate_conjugate]
        rw [hqL, Multiset.filter_add, hLt_nil, zero_add]
        exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans
          (by dsimp only [Ld]; rw [Multiset.coe_card, List.length_drop, hLlen])
      have hB_le : (α.parts.filter (· ≤ β.smallestPart)).card ≤
          (α.parts.filter (· < H)).card + α.parts.count H := by
        have hle1 : (α.parts.filter (· ≤ β.smallestPart)).card ≤
            (α.parts.filter (· ≤ H)).card := card_filter_mono fun _ hx ↦ le_trans hx hsH
        have hsp := congrArg Multiset.card
          (Multiset.filter_add_not (· < H) (α.parts.filter (· ≤ H)))
        rw [Multiset.card_add, Multiset.filter_filter, Multiset.filter_filter,
          Multiset.filter_congr (fun _ _ ↦ by omega : ∀ x ∈ α.parts, (x < H ∧ x ≤ H) ↔ x < H),
          Multiset.filter_congr (fun _ _ ↦ by omega : ∀ x ∈ α.parts, (¬ x < H ∧ x ≤ H) ↔ H = x),
          ← Multiset.count_eq_card_filter_eq] at hsp; omega
      have hαq : (α.parts.filter (· < H)).card ≤ (q.parts.filter (· < H)).card := by
        rw [add_parts, Multiset.filter_add, Multiset.card_add]; omega
      omega

/-- Inverse map $\Delta^{-1}(\alpha, \beta)$ from `maexStrictModPairs n r` to
`maexWeightedPairs n r` for `0 < r`. -/
def deltaInv (n : ℕ) {r : ℕ} (hr : 0 < r) (y : ↥(maexStrictModPairs n r)) :
    ↥(maexWeightedPairs n r) :=
  ⟨⟨castPartition (mem_maexStrictModPairs.mp y.2).1 (y.1.2.1.add y.1.2.2).conjugate,
    deltaInvIndex y.1.2.1 y.1.2.2⟩, by
    rcases y with ⟨⟨⟨a, b⟩, ⟨α', β'⟩⟩, hy⟩
    obtain ⟨hab, hα, _⟩ := mem_maexStrictModPairs.mp hy; dsimp only at hab hα; subst hab
    have hc : castPartition rfl (α'.add β').conjugate = (α'.add β').conjugate :=
      Nat.Partition.ext rfl
    rw [mem_maexWeightedPairs]; dsimp only; rw [hc]; exact deltaInvIndex_bounds hr hα⟩

/-- Explicit combinatorial equivalence $\Delta$ between `maexWeightedPairs n r` and
`maexStrictModPairs n r` for `0 < r`. -/
def deltaEquiv (n : ℕ) {r : ℕ} (hr : 0 < r) :
    ↥(maexWeightedPairs n r) ≃ ↥(maexStrictModPairs n r) where
  toFun := deltaMap n hr
  invFun := deltaInv n hr
  left_inv x := by
    rcases x with ⟨⟨p, i⟩, hx⟩
    obtain ⟨hi1, hi2⟩ := mem_maexWeightedPairs.mp hx; dsimp only at hi1 hi2
    obtain ⟨hc1, hc2, hi_le⟩ := deltaCutIndex_bounds hr hi1 hi2
    let c := p.largestPart + 2 - i
    let α₀ := lowerCut p.conjugate c; let β₀ := upperCut p.conjugate c
    have hconcat : ((phiFirst r α₀ β₀).add (phiSecond r β₀)).parts = p.conjugate.parts := by
      rw [add_parts, phiFirst_parts, phiSecond_parts, add_assoc,
        phiTransferParts_add_phiRetainParts, add_comm, upperCut_parts_add_lowerCut_parts]
    have hp_eq : castPartition
        (by rw [phiFirstSum_add_phiSecondSum, add_comm, upperCutSum_add_lowerCutSum])
        ((phiFirst r α₀ β₀).add (phiSecond r β₀)).conjugate = p :=
      Nat.Partition.ext ((conjugate_parts_eq_of_parts_eq hconcat).trans
        (by rw [conjugate_conjugate]))
    have hi_eq : deltaInvIndex (phiFirst r α₀ β₀) (phiSecond r β₀) = i := by
      simp only [deltaInvIndex_def, phiSecondSum_eq_zero_iff]
      rcases eq_or_lt_of_le hc1 with hceq | hcgt
      · have huc0 : upperCutSum p.conjugate c = 0 := by dsimp only [c]; rw [← hceq, upperCutSum_one]
        simp only [huc0, ↓reduceIte, phiFirst_parts]
        have htr0 : phiTransferParts r β₀ = 0 := by
          ext t; rw [count_phiTransferParts]; split_ifs
          · dsimp only [β₀, c]; rw [← hceq, upperCut_one_parts]; simp
          · rfl
        rw [htr0, add_zero]; dsimp only [α₀, c]
        rw [← hceq, lowerCut_one_parts, card_conjugate_parts]; omega
      · have huc_pos : 0 < upperCutSum p.conjugate c := by
          have hc_card : β₀.parts.card = c - 1 :=
            card_upperCut_parts (by rw [card_conjugate_parts]; exact hc2)
          obtain ⟨m, hm⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < β₀.parts.card)
          have := β₀.parts_pos hm
          have : m ≤ upperCutSum p.conjugate c := β₀.parts_sum ▸ Multiset.le_sum_of_mem hm; omega
        simp only [huc_pos.ne', ↓reduceIte, smallestPart_phiSecond, phiFirst_parts,
          Multiset.filter_add]
        have hα_filt : α₀.parts.filter (· ≤ β₀.smallestPart) = α₀.parts :=
          Multiset.filter_eq_self.mpr fun a ha ↦ forall_mem_lowerCut_le_of_mem_upperCut
            p.conjugate c β₀.smallestPart (smallestPart_mem_parts huc_pos β₀) a ha
        have htr_filt : (phiTransferParts r β₀).filter (· ≤ β₀.smallestPart) = 0 :=
          Multiset.filter_eq_nil.mpr fun t ht hle ↦ by
            have hcnt := Multiset.count_pos.mpr ht; rw [count_phiTransferParts] at hcnt
            simp only [show ¬ β₀.smallestPart < t by omega, ↓reduceIte] at hcnt; omega
        rw [hα_filt, htr_filt, add_zero]; dsimp only [α₀]
        rw [card_lowerCut_parts hc1, card_conjugate_parts]; omega
    apply Subtype.ext
    change (⟨castPartition _ ((phiFirst r α₀ β₀).add (phiSecond r β₀)).conjugate,
      deltaInvIndex (phiFirst r α₀ β₀) (phiSecond r β₀)⟩ : Σ _ : n.Partition, ℕ) = ⟨p, i⟩
    rw [hp_eq, hi_eq]
  right_inv y := by
    rcases y with ⟨⟨⟨a, b⟩, ⟨α, β⟩⟩, hy⟩
    obtain ⟨hab, hα, hβ⟩ := mem_maexStrictModPairs.mp hy
    dsimp only at hab hα hβ α β; subst hab; apply Subtype.ext
    let q := α.add β
    have hcast_id : ∀ p₀ : (a + b).Partition, castPartition rfl p₀ = p₀ :=
      fun _ ↦ Nat.Partition.ext rfl
    dsimp only [deltaMap, deltaInv]; rw [hcast_id]
    have hconj : q.conjugate.conjugate = q := conjugate_conjugate q
    have hplen : q.conjugate.largestPart = q.parts.card := largestPart_conjugate q
    let c := q.conjugate.largestPart + 2 - deltaInvIndex α β
    suffices hparts : (phiFirst r (lowerCut q.conjugate.conjugate c)
        (upperCut q.conjugate.conjugate c)).parts = α.parts ∧
        (phiSecond r (upperCut q.conjugate.conjugate c)).parts = β.parts by
      have ha_eq : phiFirstSum r (lowerCutSum q.conjugate.conjugate c)
          (upperCut q.conjugate.conjugate c) = a := by
        rw [← (phiFirst r _ _).parts_sum, hparts.1, α.parts_sum]
      have hb_eq : phiSecondSum r (upperCut q.conjugate.conjugate c) = b := by
        rw [← (phiSecond r _).parts_sum, hparts.2, β.parts_sum]
      rcases hparts with ⟨h1, h2⟩; revert h1 h2 ha_eq hb_eq
      generalize phiFirst r (lowerCut q.conjugate.conjugate c)
        (upperCut q.conjugate.conjugate c) = p₁
      generalize phiSecond r (upperCut q.conjugate.conjugate c) = p₂
      generalize phiFirstSum r (lowerCutSum q.conjugate.conjugate c)
        (upperCut q.conjugate.conjugate c) = a' at p₁
      generalize phiSecondSum r (upperCut q.conjugate.conjugate c) = b' at p₂
      rintro rfl rfl h1 h2
      exact Sigma.ext rfl (heq_of_eq (Prod.ext (Nat.Partition.ext h1) (Nat.Partition.ext h2)))
    rw [hconj]
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · have hc1 : c = 1 := by
        dsimp only [c]
        have : deltaInvIndex α β = α.parts.card + 1 := by simp [deltaInvIndex_def]
        have : q.parts.card = α.parts.card := by
          dsimp only [q]; rw [card_add_parts, partition_zero_parts, Multiset.card_zero, add_zero]
        omega
      rw [phiFirst_parts, phiSecond_parts, hc1]
      have htr0 : phiTransferParts r (upperCut q 1) = 0 := by
        ext t; rw [count_phiTransferParts, upperCut_one_parts]; simp
      have hret0 : phiRetainParts r (upperCut q 1) = 0 := by
        ext t; rw [count_phiRetainParts, upperCut_one_parts]; simp
      rw [htr0, hret0, add_zero, lowerCut_one_parts]; dsimp only [q]
      rw [add_parts, partition_zero_parts, add_zero]; exact ⟨rfl, rfl⟩
    · let s := β.smallestPart
      let A := α.parts.filter (s < ·) + β.parts; let B := α.parts.filter (· ≤ s)
      have hnot : α.parts.filter (fun x ↦ ¬ s < x) = B := Multiset.filter_congr fun _ _ ↦ not_lt
      have hAB : A + B = q.parts :=
        calc A + B = (α.parts.filter (s < ·) + B) + β.parts := by dsimp only [A, B]; ac_rfl
          _ = α.parts + β.parts := by rw [← hnot, Multiset.filter_add_not]
          _ = q.parts := (add_parts α β).symm
      have hs_mem : s ∈ β.parts := smallestPart_mem_parts hb β
      have hA_pos : 1 ≤ A.card :=
        Multiset.card_pos_iff_exists_mem.mpr ⟨s, Multiset.mem_add.mpr (Or.inr hs_mem)⟩
      have hc_sub : c - 1 = A.card := by
        dsimp only [c]
        have : deltaInvIndex α β = B.card + 1 := by simp [deltaInvIndex_def, hb.ne', B, s]
        have : q.parts.card = A.card + B.card := by rw [← hAB, Multiset.card_add]
        omega
      have hA_ge : ∀ x ∈ A, s ≤ x := fun x hx ↦ (Multiset.mem_add.mp hx).elim
        (fun h1 ↦ (Multiset.mem_filter.mp h1).2.le) smallestPart_le_of_mem
      obtain ⟨hup, hlow⟩ := take_drop_sort_eq_of_ge_le hA_ge
        (fun _ hx ↦ (Multiset.mem_filter.mp hx).2)
      have hup' : (upperCut q c).parts = A := by rw [upperCut_parts, hc_sub, ← hAB]; exact hup
      have hlow' : (lowerCut q c).parts = B := by rw [lowerCut_parts, hc_sub, ← hAB]; exact hlow
      have hup_sm : (upperCut q c).smallestPart = s :=
        (smallestPart_eq_iff (smallestPart_pos hb β)).mpr
          (hup' ▸ ⟨Multiset.mem_add.mpr (Or.inr hs_mem), hA_ge⟩)
      have hα_lt : ∀ t, α.parts.count t < r + 1 := fun t ↦ by
        rw [countRestricted, Finset.mem_filter] at hα
        by_cases hmem : t ∈ α.parts
        · exact hα.2 t hmem
        · rw [Multiset.count_eq_zero.mpr hmem]; exact Nat.succ_pos r
      have hβ_dvd := mem_minPartModPartitions.mp hβ
      have htr_eq : phiTransferParts r (upperCut q c) = α.parts.filter (s < ·) := by
        ext t; rw [count_phiTransferParts, hup_sm, hup', Multiset.count_filter]
        split_ifs with hst
        · obtain ⟨k, hk⟩ := hβ_dvd t hst; dsimp only [A]
          rw [Multiset.count_add, Multiset.count_filter_of_pos hst, hk, mul_comm (r + 1) k,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hα_lt t)]
        · rfl
      have hret_eq : phiRetainParts r (upperCut q c) = β.parts := by
        ext t; rw [count_phiRetainParts, hup_sm, hup']
        split_ifs with hts hst
        · subst hts; dsimp only [A]
          rw [Multiset.count_add, Multiset.count_filter_of_neg (lt_irrefl _), zero_add]
        · obtain ⟨k, hk⟩ := hβ_dvd t hst; dsimp only [A]
          rw [Multiset.count_add, Multiset.count_filter_of_pos hst, hk, mul_comm (r + 1) k,
            Nat.add_mul_div_right _ _ (Nat.succ_pos r), Nat.div_eq_of_lt (hα_lt t), zero_add]
        · exact (Multiset.count_eq_zero.mpr fun hmem ↦
            (smallestPart_le_of_mem hmem).not_gt (by omega)).symm
      rw [phiFirst_parts, phiSecond_parts, hlow', htr_eq, hret_eq]
      exact ⟨by rw [add_comm, ← hnot, Multiset.filter_add_not], rfl⟩

@[simp] theorem deltaEquiv_apply (n : ℕ) {r : ℕ} (hr : 0 < r) (x : ↥(maexWeightedPairs n r)) :
    deltaEquiv n hr x = deltaMap n hr x := by rfl

@[simp] theorem deltaEquiv_symm_apply (n : ℕ) {r : ℕ} (hr : 0 < r)
    (y : ↥(maexStrictModPairs n r)) : (deltaEquiv n hr).symm y = deltaInv n hr y := by rfl

/-- Exact coefficient identity proved bijectively via `deltaEquiv`: for `0 < r`, the sum of
`p.largestPart - maexChain p r + omegaCapWeight r p` over all partitions of `n` equals the Cauchy
convolution of `(countRestricted a (r + 1)).card` and `(minPartModPartitions b (r + 1)).card`. -/
theorem sum_largestPart_sub_maexChain_add_omegaCapWeight_eq (n : ℕ) {r : ℕ} (hr : 0 < r) :
    (∑ p : n.Partition, (p.largestPart - maexChain p r + omegaCapWeight r p)) =
      ∑ ab ∈ Finset.antidiagonal n,
        (countRestricted ab.1 (r + 1)).card * (minPartModPartitions ab.2 (r + 1)).card := by
  rw [← card_maexWeightedPairs, ← card_maexStrictModPairs]
  simpa only [Fintype.card_coe] using Fintype.card_congr (deltaEquiv n hr)

/-- Concrete benchmark witness at `n = 5`, `r = 2`: `deltaEquiv` maps `((4, 1), 2)` (with
`maexChain (4, 1) 2 = 3`, `omegaCapWeight 2 (4, 1) = 2`, cut index `c = 4`, and nontrivial part
transfer of `2` from `(2, 1, 1)` to `(1)`) to `((3, 2), ((2, 1), (1, 1)))`, and `deltaEquiv.symm`
maps it back. -/
theorem deltaEquiv_five_two_witness :
    ∃ (x : ↥(maexWeightedPairs 5 2)) (y : ↥(maexStrictModPairs 5 2)),
      x.1.1.parts = {4, 1} ∧ x.1.2 = 2 ∧
      y.1.1 = (3, 2) ∧ y.1.2.1.parts = {2, 1} ∧ y.1.2.2.parts = {1, 1} ∧
      deltaEquiv 5 (by omega : 0 < 2) x = y ∧
      (deltaEquiv 5 (by omega : 0 < 2)).symm y = x := by
  let p₀ : (5 : ℕ).Partition := ⟨{4, 1}, by decide, by decide⟩
  have hp₀_lp : p₀.largestPart = 4 :=
    (largestPart_eq_iff (m := 4) (by omega)).mpr (by change 4 ∈ ({4, 1} : Multiset ℕ) ∧ _; decide)
  have hp₀_maex : maexChain p₀ 2 = 3 := by
    rw [maexChain_eq_iff (by omega), hp₀_lp]; refine ⟨by omega, by omega, ?_, fun _ _ _ ↦ by omega⟩
    change ∀ m ∈ Finset.Icc 2 3, m ∉ ({4, 1} : Multiset ℕ); decide
  have hx₀ : (⟨p₀, 2⟩ : Σ _ : (5 : ℕ).Partition, ℕ) ∈ maexWeightedPairs 5 2 := by
    have hp₀_ub : p₀ ∈ unboundedGapPartitions 5 2 :=
      (mem_unboundedGapPartitions_iff_maexChain_pos (by omega)).mpr (by omega)
    rw [mem_maexWeightedPairs]; dsimp only
    rw [hp₀_lp, hp₀_maex, omegaCapWeight_of_mem_unboundedGapPartitions hp₀_ub]; omega
  let α₀ : (3 : ℕ).Partition := ⟨{2, 1}, by decide, by decide⟩
  let β₀ : (2 : ℕ).Partition := ⟨{1, 1}, by decide, by decide⟩
  have hβ₀_sm : β₀.smallestPart = 1 :=
    (smallestPart_eq_iff (m := 1) (by omega)).mpr (by change 1 ∈ ({1, 1} : Multiset ℕ) ∧ _; decide)
  have hy₀ : (⟨(3, 2), (α₀, β₀)⟩ : Σ ab : ℕ × ℕ, ab.1.Partition × ab.2.Partition) ∈
      maexStrictModPairs 5 2 := by
    rw [mem_maexStrictModPairs]; refine ⟨rfl, ?_, ?_⟩
    · rw [countRestricted, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      change ∀ i ∈ ({2, 1} : Multiset ℕ), ({2, 1} : Multiset ℕ).count i < 3; decide
    · rw [mem_minPartModPartitions, hβ₀_sm]; intro t ht
      change 3 ∣ ({1, 1} : Multiset ℕ).count t
      rw [Multiset.count_eq_zero.mpr (by simp; omega)]; exact dvd_zero 3
  have hsymm : (deltaEquiv 5 (by omega : 0 < 2)).symm ⟨⟨(3, 2), (α₀, β₀)⟩, hy₀⟩ =
      ⟨⟨p₀, 2⟩, hx₀⟩ := by
    apply Subtype.ext
    have hidx : deltaInvIndex α₀ β₀ = 2 := by
      simp only [deltaInvIndex_def, show (2 : ℕ) ≠ 0 by omega, ↓reduceIte, hβ₀_sm]
      change (({2, 1} : Multiset ℕ).filter (· ≤ 1)).card + 1 = 2; decide
    have hconj : (α₀.add β₀).conjugate.parts = ({4, 1} : Multiset ℕ) := by
      let q₀ := α₀.add β₀
      have hqp : q₀.parts = ({2, 1, 1, 1} : Multiset ℕ) := by
        dsimp only [q₀]; rw [add_parts]; change ({2, 1} : Multiset ℕ) + {1, 1} = _; decide
      have hLlen : (q₀.conjugate.parts.sort (· ≥ ·)).length = 2 := by
        rw [length_conjugate_parts_sort,
          (largestPart_eq_iff (m := 2) (by omega)).mpr (by rw [hqp]; decide)]
      have hL0 : (q₀.conjugate.parts.sort (· ≥ ·)).getD 0 0 = 4 := by
        rw [getD_conjugate_parts_sort, hqp]; decide
      have hL1 : (q₀.conjugate.parts.sort (· ≥ ·)).getD 1 0 = 1 := by
        rw [getD_conjugate_parts_sort, hqp]; decide
      have hL_eq : q₀.conjugate.parts.sort (· ≥ ·) = [4, 1] := by
        generalize q₀.conjugate.parts.sort (· ≥ ·) = L at hLlen hL0 hL1
        rcases L with _ | ⟨x0, _ | ⟨x1, _ | _⟩⟩ <;> simp_all
      rw [← Multiset.sort_eq q₀.conjugate.parts (· ≥ ·), hL_eq]; rfl
    have hp_eq : castPartition rfl (α₀.add β₀).conjugate = p₀ := Nat.Partition.ext hconj
    change (⟨castPartition rfl (α₀.add β₀).conjugate, deltaInvIndex α₀ β₀⟩ :
      Σ _ : (5 : ℕ).Partition, ℕ) = ⟨p₀, 2⟩
    rw [hp_eq, hidx]
  exact ⟨⟨⟨p₀, 2⟩, hx₀⟩, ⟨⟨(3, 2), (α₀, β₀)⟩, hy₀⟩, rfl, rfl, rfl, rfl, rfl,
    by rw [← hsymm, Equiv.apply_symm_apply], hsymm⟩

end Papers.arxiv_2312_02620

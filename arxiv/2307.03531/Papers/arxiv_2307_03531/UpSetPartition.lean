module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junyao Pan, "A Note On The Cross-Sperner
   Families", arXiv:2307.03531, https://arxiv.org/abs/2307.03531. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03531.Defs
public import Papers.arxiv_2307_03531.DownSetWeight
public import Papers.arxiv_2307_03531.OddLargeArith

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Upward Closures, Common-Intersection Partitions, and Colex Weight Bridges

This module separates out the upward-closure partition infrastructure used in the coatom existence
proofs (`upSet`, `partition_upSet_bounds`, `exists_partition_of_inter_upSet_eq_one`,
`no_coatom_of_inter_upSet_eq_one`, `even_no_coatom_inter_one`) together with the bridge connecting
`upSet` complement weights `(7 / 3) ^ #(groundSet n \ S)`, down-set compression (`colexSum`),
and the arithmetic inequalities of `OddLargeArith`. All results are proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2307_03531.upSet`: the upward closure $\{S \subseteq [n] : \exists A \in
  \mathcal{F},\, A \subseteq S\}$ inside $2^{[n]}$.
* `Papers.arxiv_2307_03531.partition_upSet_bounds`: fundamental partition inequalities for
  `upSet n ℱ` and `upSet n 𝒢`.
* `Papers.arxiv_2307_03531.exists_partition_of_inter_upSet_eq_one`: partition representation
  when `upSet n ℱ ∩ upSet n 𝒢` is a singleton.
* `Papers.arxiv_2307_03531.no_coatom_of_inter_upSet_eq_one`,
  `Papers.arxiv_2307_03531.even_no_coatom_inter_one`: coatom obstructions in the singleton case.
* `Papers.arxiv_2307_03531.sum_pow_upSet_compl_le_colexSum`: complement-weight domination of
  `upSet n ℱ` by `colexSum (7 / 3) #(upSet n ℱ)`.
* `Papers.arxiv_2307_03531.sum_pow_inter_upSet_ge_of_card_ge`: lower bound on the common
  upward-closure weight from its cardinality.
* `Papers.arxiv_2307_03531.weight_contradiction_of_lt_pow`: full odd-$n$ colex weight inequality
  comparing `2 ^ (2 * d + 1)` complement weights against `interFamily`, `upSet`, and gap counts.

## Source correspondence

* Section 2 (`main.tex`, lines 177–207): upward-closure partition and colex-weight bridge
  supporting Lemma 2.1 and the odd-$n$ non-coatom elimination.
-/

public section

open Finset

namespace Papers.arxiv_2307_03531

section UpSet

/-- The upward closure $\{S \subseteq [n] : \exists A \in \mathcal{F},\, A \subseteq S\}$ of a
family $\mathcal{F}$ inside $2^{[n]}$. -/
def upSet (n : ℕ) (ℱ : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  (groundSet n).powerset.filter fun S ↦ ∃ A ∈ ℱ, A ⊆ S

theorem upSet_def (n : ℕ) (ℱ : Finset (Finset ℕ)) :
    upSet n ℱ = (groundSet n).powerset.filter fun S ↦ ∃ A ∈ ℱ, A ⊆ S := by
  rfl

@[simp]
theorem mem_upSet {n : ℕ} {ℱ : Finset (Finset ℕ)} {S : Finset ℕ} :
    S ∈ upSet n ℱ ↔ S ⊆ groundSet n ∧ ∃ A ∈ ℱ, A ⊆ S := by
  simp [upSet]

theorem upSet_subset_powerset (n : ℕ) (ℱ : Finset (Finset ℕ)) :
    upSet n ℱ ⊆ (groundSet n).powerset :=
  filter_subset _ _

theorem subset_upSet {n : ℕ} {ℱ : Finset (Finset ℕ)} (hℱ : ℱ ⊆ (groundSet n).powerset) :
    ℱ ⊆ upSet n ℱ := by
  intro A hA
  exact mem_upSet.2 ⟨mem_powerset.1 (hℱ hA), A, hA, Subset.rfl⟩

theorem disjoint_interFamily_upSet_left {n : ℕ} {ℱ 𝒢 : Finset (Finset ℕ)}
    (h : IsCrossSpernerPair n ℱ 𝒢) :
    Disjoint (interFamily ℱ 𝒢) (upSet n ℱ) := by
  obtain ⟨_, _, hcs⟩ := isCrossSpernerPair_iff.1 h
  rw [disjoint_left]
  intro C hC hCU
  rcases mem_interFamily.1 hC with ⟨A, hA, B, hB, rfl⟩
  rcases mem_upSet.1 hCU with ⟨_, A', hA', hA'sub⟩
  exact (isCrossSperner_iff.1 hcs A' hA' B hB).1 (hA'sub.trans inter_subset_right)

theorem disjoint_interFamily_upSet_right {n : ℕ} {ℱ 𝒢 : Finset (Finset ℕ)}
    (h : IsCrossSpernerPair n ℱ 𝒢) :
    Disjoint (interFamily ℱ 𝒢) (upSet n 𝒢) := by
  rw [interFamily_comm]
  exact disjoint_interFamily_upSet_left h.symm

end UpSet

section UpSetPartition

/-- Balanced split maximizes $(2^P - 1)(2^Q - 1)$ over $P + Q = n$. -/
theorem half_mul_ceil_half_bounds {P Q n : ℕ} (hPQ : P + Q = n) :
    (2 ^ P - 1) * (2 ^ Q - 1) ≤ (2 ^ (n / 2) - 1) * (2 ^ ((n + 1) / 2) - 1) := by
  have h1 : ∀ k, 1 ≤ 2 ^ k := fun _ ↦ Nat.one_le_two_pow
  have hpow : 2 ^ P * 2 ^ Q = 2 ^ (n / 2) * 2 ^ ((n + 1) / 2) := by
    rw [← pow_add, ← pow_add, hPQ]; congr 1; omega
  have hpz : (2 : ℤ) ^ P * 2 ^ Q = 2 ^ (n / 2) * 2 ^ ((n + 1) / 2) := by exact_mod_cast hpow
  have hposR : (0 : ℤ) < (2 : ℤ) ^ ((n + 1) / 2) := by positivity
  have hsum_le : ∀ {A B : ℕ}, A ≤ B → A + B = n → (2 : ℤ) ^ A * 2 ^ B =
      2 ^ (n / 2) * 2 ^ ((n + 1) / 2) → 2 ^ (n / 2) + 2 ^ ((n + 1) / 2) ≤ 2 ^ A + 2 ^ B := by
    intro A B hAB hABn hpAB
    have hA : (2 : ℤ) ^ A ≤ (2 : ℤ) ^ (n / 2) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega)
    have hB : (2 : ℤ) ^ ((n + 1) / 2) ≤ (2 : ℤ) ^ B := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega)
    have hLR : (2 : ℤ) ^ (n / 2) ≤ (2 : ℤ) ^ ((n + 1) / 2) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega)
    zify at hpAB ⊢; nlinarith
  have hsum : 2 ^ (n / 2) + 2 ^ ((n + 1) / 2) ≤ 2 ^ P + 2 ^ Q := by
    rcases le_total P Q with hle | hle
    · exact hsum_le hle hPQ hpz
    · rw [add_comm (2 ^ P)]
      exact hsum_le hle (add_comm Q P ▸ hPQ) (mul_comm ((2 : ℤ) ^ Q) _ ▸ hpz)
  zify [h1 P, h1 Q, h1 (n / 2), h1 ((n + 1) / 2)] at hpz hsum ⊢
  linarith

private theorem unbalanced_coatom_mul_le {p q d : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hpq : p + q = 2 * d) (hne : p ≠ d) :
    (2 ^ p - 1 - p) * (2 ^ q - 1) ≤ (2 ^ d - 1) * (2 ^ d - 2) := by
  have hd3 : 3 ≤ d := by omega
  have hpow_d : 2 ^ d = 2 * 2 ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ d), pow_succ, mul_comm]
  have hpow_pq : 2 ^ p * 2 ^ q = 2 ^ d * 2 ^ d := by
    rw [← pow_add, ← pow_add, hpq]
    congr 1
    omega
  have hp_lt_pow : p < 2 ^ p := Nat.lt_two_pow_self
  have hq_le : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  have hp1_le : 1 + p ≤ 2 ^ p := by omega
  have h2d_ge3 : 2 ≤ 2 ^ d := by
    have : 2 ^ 3 ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd3
    omega
  have hmain : 3 * 2 ^ d + p ≤ 2 ^ p + (p + 1) * 2 ^ q + 1 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hq_ge : d + 1 ≤ q := by omega
      have h2q : 2 * 2 ^ d ≤ 2 ^ q := by
        have : 2 ^ (d + 1) ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) hq_ge
        rw [pow_succ, mul_comm] at this
        exact this
      have hp3 : 3 ≤ p + 1 := by omega
      have hmul : 3 * (2 * 2 ^ d) ≤ (p + 1) * 2 ^ q := Nat.mul_le_mul hp3 h2q
      omega
    · by_cases hp1 : p = d + 1
      · subst hp1
        have hq_eq : q = d - 1 := by omega
        subst hq_eq
        have h2p : 2 ^ (d + 1) = 4 * 2 ^ (d - 1) := by rw [pow_succ, hpow_d]; ring
        have hdm1 : 4 ≤ 2 ^ (d - 1) := by
          have : 2 ^ 2 ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hdm1_lt : d - 1 < 2 ^ (d - 1) := Nat.lt_two_pow_self
        have hmul : 5 * 2 ^ (d - 1) ≤ (d + 1 + 1) * 2 ^ (d - 1) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      · have hp_ge : d + 2 ≤ p := by omega
        have h2p : 4 * 2 ^ d ≤ 2 ^ p := by
          have hle : 2 ^ (d + 2) ≤ 2 ^ p := Nat.pow_le_pow_right (by omega) hp_ge
          have h4 : 2 ^ (d + 2) = 4 * 2 ^ d := by rw [pow_add, pow_two]; ring
          linarith
        have h2q4 : 4 ≤ 2 ^ q := by
          have : 2 ^ 2 ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) hq
          omega
        have hmul : (p + 1) * 4 ≤ (p + 1) * 2 ^ q := Nat.mul_le_mul_left _ h2q4
        omega
  rw [Nat.sub_sub]
  zify [hp1_le, hq_le, h2d_ge3, Nat.one_le_two_pow] at hpow_pq hmain ⊢
  nlinarith

/-- Partition bounds relating `interFamily ℱ 𝒢` to the upward closures `upSet n ℱ` and
`upSet n 𝒢` inside $2^{[n]}$. -/
theorem partition_upSet_bounds {n : ℕ} {ℱ 𝒢 : Finset (Finset ℕ)}
    (h : IsCrossSpernerPair n ℱ 𝒢) (hℱne : ℱ.Nonempty) (h𝒢ne : 𝒢.Nonempty) :
    let 𝒰 := upSet n ℱ
    let 𝒱 := upSet n 𝒢
    1 ≤ #(𝒰 ∩ 𝒱) ∧
    #(interFamily ℱ 𝒢) ≤ #(𝒰 \ 𝒱) * #(𝒱 \ 𝒰) ∧
    #(interFamily ℱ 𝒢) + #(𝒰 \ 𝒱) + #(𝒱 \ 𝒰) + #(𝒰 ∩ 𝒱) ≤ 2 ^ n := by
  intro 𝒰 𝒱
  obtain ⟨hℱn, h𝒢n, hcs⟩ := isCrossSpernerPair_iff.1 h
  have hgnU : groundSet n ∈ 𝒰 := by
    obtain ⟨A, hA⟩ := hℱne
    exact mem_upSet.2 ⟨Subset.rfl, A, hA, mem_powerset.1 (hℱn hA)⟩
  have hgnV : groundSet n ∈ 𝒱 := by
    obtain ⟨B, hB⟩ := h𝒢ne
    exact mem_upSet.2 ⟨Subset.rfl, B, hB, mem_powerset.1 (h𝒢n hB)⟩
  have hc1 : 1 ≤ #(𝒰 ∩ 𝒱) := card_pos.2 ⟨groundSet n, mem_inter.2 ⟨hgnU, hgnV⟩⟩
  have hℱ_sub : ℱ ⊆ 𝒰 \ 𝒱 := by
    intro A hA
    refine mem_sdiff.2 ⟨subset_upSet hℱn hA, fun hAV ↦ ?_⟩
    obtain ⟨_, B, hB, hBA⟩ := mem_upSet.1 hAV
    exact (isCrossSperner_iff.1 hcs A hA B hB).2 hBA
  have h𝒢_sub : 𝒢 ⊆ 𝒱 \ 𝒰 := by
    intro B hB
    refine mem_sdiff.2 ⟨subset_upSet h𝒢n hB, fun hBU ↦ ?_⟩
    obtain ⟨_, A, hA, hAB⟩ := mem_upSet.1 hBU
    exact (isCrossSperner_iff.1 hcs A hA B hB).1 hAB
  have hmul : #(interFamily ℱ 𝒢) ≤ #(𝒰 \ 𝒱) * #(𝒱 \ 𝒰) :=
    (card_interFamily_le_mul ℱ 𝒢).trans
      (Nat.mul_le_mul (card_le_card hℱ_sub) (card_le_card h𝒢_sub))
  have hdisj1 : Disjoint (𝒰 \ 𝒱) (𝒱 \ 𝒰) :=
    disjoint_left.2 fun _ hx hy ↦ (mem_sdiff.1 hy).2 (mem_sdiff.1 hx).1
  have hdisj2 : Disjoint ((𝒰 \ 𝒱) ∪ (𝒱 \ 𝒰)) (𝒰 ∩ 𝒱) := by
    rw [disjoint_union_left]
    exact ⟨disjoint_left.2 fun _ hx hy ↦ (mem_sdiff.1 hx).2 (mem_inter.1 hy).2,
      disjoint_left.2 fun _ hx hy ↦ (mem_sdiff.1 hx).2 (mem_inter.1 hy).1⟩
  have hdisj3 : Disjoint (interFamily ℱ 𝒢) (((𝒰 \ 𝒱) ∪ (𝒱 \ 𝒰)) ∪ (𝒰 ∩ 𝒱)) := by
    rw [disjoint_union_right]
    refine ⟨?_, (disjoint_interFamily_upSet_left h).mono_right inter_subset_left⟩
    rw [disjoint_union_right]
    exact ⟨(disjoint_interFamily_upSet_left h).mono_right sdiff_subset,
      (disjoint_interFamily_upSet_right h).mono_right sdiff_subset⟩
  have hunion_sub :
      interFamily ℱ 𝒢 ∪ (((𝒰 \ 𝒱) ∪ (𝒱 \ 𝒰)) ∪ (𝒰 ∩ 𝒱)) ⊆ (groundSet n).powerset := by
    refine union_subset ?_ (union_subset (union_subset ?_ ?_) ?_)
    · intro C hC
      rcases mem_interFamily.1 hC with ⟨A, hA, _, _, rfl⟩
      exact mem_powerset.2 (inter_subset_left.trans (mem_powerset.1 (hℱn hA)))
    · exact sdiff_subset.trans (upSet_subset_powerset n ℱ)
    · exact sdiff_subset.trans (upSet_subset_powerset n 𝒢)
    · exact inter_subset_left.trans (upSet_subset_powerset n ℱ)
  have hsum : #(interFamily ℱ 𝒢) + #(𝒰 \ 𝒱) + #(𝒱 \ 𝒰) + #(𝒰 ∩ 𝒱) ≤ 2 ^ n := by
    have hcard : #(interFamily ℱ 𝒢 ∪ (((𝒰 \ 𝒱) ∪ (𝒱 \ 𝒰)) ∪ (𝒰 ∩ 𝒱))) ≤ 2 ^ n :=
      (card_le_card hunion_sub).trans (by simp)
    rw [card_union_of_disjoint hdisj3, card_union_of_disjoint hdisj2,
      card_union_of_disjoint hdisj1] at hcard
    omega
  exact ⟨hc1, hmul, hsum⟩

/-- When `upSet n ℱ ∩ upSet n 𝒢` is a singleton, `ℱ` and `𝒢` sit inside a complementary
type-`(I₀, J₀)` partition of `[n]`. -/
theorem exists_partition_of_inter_upSet_eq_one {n : ℕ} {ℱ 𝒢 : Finset (Finset ℕ)}
    (h : IsCrossSpernerPair n ℱ 𝒢) (hℱne : ℱ.Nonempty) (h𝒢ne : 𝒢.Nonempty)
    (hc1 : #(upSet n ℱ ∩ upSet n 𝒢) = 1) :
    ∃ I₀ J₀ : Finset ℕ,
      I₀ ∪ J₀ = groundSet n ∧ Disjoint I₀ J₀ ∧ I₀.Nonempty ∧ J₀.Nonempty ∧
      ℱ ⊆ typeLeft I₀ J₀ ∧ 𝒢 ⊆ typeRight I₀ J₀ := by
  obtain ⟨hℱn, h𝒢n, hcs⟩ := isCrossSpernerPair_iff.1 h
  have hgnℱ : groundSet n ∉ ℱ := by
    intro hg
    obtain ⟨B, hB⟩ := h𝒢ne
    exact (isCrossSperner_iff.1 hcs _ hg B hB).2 (mem_powerset.1 (h𝒢n hB))
  have hgn𝒢 : groundSet n ∉ 𝒢 := by
    intro hg
    obtain ⟨A, hA⟩ := hℱne
    exact (isCrossSperner_iff.1 hcs A hA _ hg).1 (mem_powerset.1 (hℱn hA))
  have hgn_uv : groundSet n ∈ upSet n ℱ ∩ upSet n 𝒢 := by
    obtain ⟨A, hA⟩ := hℱne
    obtain ⟨B, hB⟩ := h𝒢ne
    exact mem_inter.2 ⟨mem_upSet.2 ⟨Subset.rfl, A, hA, mem_powerset.1 (hℱn hA)⟩,
      mem_upSet.2 ⟨Subset.rfl, B, hB, mem_powerset.1 (h𝒢n hB)⟩⟩
  have hsing : upSet n ℱ ∩ upSet n 𝒢 = {groundSet n} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.2 hgn_uv) (by simp [hc1])).symm
  let I₀ := (groundSet n).filter fun i ↦ (groundSet n).erase i ∈ upSet n ℱ
  let J₀ := groundSet n \ I₀
  have hIJ : Disjoint I₀ J₀ := disjoint_sdiff
  have hU_IJ : I₀ ∪ J₀ = groundSet n := union_sdiff_of_subset (filter_subset _ _)
  have hI₀_sub_B : ∀ B ∈ 𝒢, I₀ ⊆ B := by
    intro B hB i hiI
    have hi := mem_filter.1 hiI
    have hnotV : (groundSet n).erase i ∉ upSet n 𝒢 := by
      intro hV
      have hmem : (groundSet n).erase i ∈ upSet n ℱ ∩ upSet n 𝒢 := mem_inter.2 ⟨hi.2, hV⟩
      rw [hsing, mem_singleton] at hmem
      have hcard := congr_arg Finset.card hmem
      have hn_pos : 0 < n := card_groundSet n ▸ card_pos.2 ⟨i, hi.1⟩
      simp [hi.1] at hcard
      omega
    by_contra hiB
    exact hnotV (mem_upSet.2 ⟨erase_subset _ _, B, hB,
      subset_erase.2 ⟨mem_powerset.1 (h𝒢n hB), hiB⟩⟩)
  have hJ₀_sub_A : ∀ A ∈ ℱ, J₀ ⊆ A := by
    intro A hA j hjJ
    have hj := mem_sdiff.1 hjJ
    have hnotU : (groundSet n).erase j ∉ upSet n ℱ := fun hU ↦ hj.2 (mem_filter.2 ⟨hj.1, hU⟩)
    by_contra hjA
    exact hnotU (mem_upSet.2 ⟨erase_subset _ _, A, hA,
      subset_erase.2 ⟨mem_powerset.1 (hℱn hA), hjA⟩⟩)
  have hI₀_ne : I₀.Nonempty := by
    by_contra hIe
    rw [not_nonempty_iff_eq_empty] at hIe
    have hJ_eq : J₀ = groundSet n := by simpa [hIe] using hU_IJ
    obtain ⟨A, hA⟩ := hℱne
    exact hgnℱ ((eq_of_subset_of_card_le (mem_powerset.1 (hℱn hA))
      (card_le_card (hJ_eq ▸ hJ₀_sub_A A hA))) ▸ hA)
  have hJ₀_ne : J₀.Nonempty := by
    by_contra hJe
    rw [not_nonempty_iff_eq_empty] at hJe
    have hI_eq : I₀ = groundSet n := by simpa [hJe] using hU_IJ
    obtain ⟨B, hB⟩ := h𝒢ne
    exact hgn𝒢 ((eq_of_subset_of_card_le (mem_powerset.1 (h𝒢n hB))
      (card_le_card (hI_eq ▸ hI₀_sub_B B hB))) ▸ hB)
  have hℱ_sub : ℱ ⊆ typeLeft I₀ J₀ := by
    intro A hA
    have hAn : A ⊆ groundSet n := mem_powerset.1 (hℱn hA)
    have hJA : J₀ ⊆ A := hJ₀_sub_A A hA
    refine mem_typeLeft.2 ⟨A ∩ I₀, Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_right, ?_⟩, ?_⟩
    · intro hEq
      have hIA : I₀ ⊆ A := hEq ▸ inter_subset_left
      have hgA : groundSet n ⊆ A := hU_IJ ▸ union_subset hIA hJA
      exact hgnℱ ((eq_of_subset_of_card_le hAn (card_le_card hgA)) ▸ hA)
    · ext z
      simp only [mem_union, mem_inter]
      constructor
      · rintro (⟨hzA, _⟩ | hzJ)
        · exact hzA
        · exact hJA hzJ
      · intro hzA
        rcases mem_union.1 (hU_IJ ▸ hAn hzA) with hzI | hzJ
        · exact Or.inl ⟨hzA, hzI⟩
        · exact Or.inr hzJ
  have h𝒢_sub : 𝒢 ⊆ typeRight I₀ J₀ := by
    intro B hB
    have hBn : B ⊆ groundSet n := mem_powerset.1 (h𝒢n hB)
    have hIB : I₀ ⊆ B := hI₀_sub_B B hB
    refine mem_typeRight.2 ⟨B ∩ J₀, Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_right, ?_⟩, ?_⟩
    · intro hEq
      have hJB : J₀ ⊆ B := hEq ▸ inter_subset_left
      have hgB : groundSet n ⊆ B := hU_IJ ▸ union_subset hIB hJB
      exact hgn𝒢 ((eq_of_subset_of_card_le hBn (card_le_card hgB)) ▸ hB)
    · ext z
      simp only [mem_union, mem_inter]
      constructor
      · rintro (⟨hzB, _⟩ | hzI)
        · exact hzB
        · exact hIB hzI
      · intro hzB
        rcases mem_union.1 (hU_IJ ▸ hBn hzB) with hzI | hzJ
        · exact Or.inr hzI
        · exact Or.inl ⟨hzB, hzJ⟩
  exact ⟨I₀, J₀, hU_IJ, hIJ, hI₀_ne, hJ₀_ne, hℱ_sub, h𝒢_sub⟩

/-- No Cross-Sperner pair meeting the balanced bound and avoiding coatoms of `[n]` can have
`#(upSet n ℱ ∩ upSet n 𝒢) = 1`. -/
theorem no_coatom_of_inter_upSet_eq_one {n : ℕ} {ℱ 𝒢 : Finset (Finset ℕ)}
    (h : IsCrossSpernerPair n ℱ 𝒢) (hℱne : ℱ.Nonempty) (h𝒢ne : 𝒢.Nonempty)
    (hge : (2 ^ (n / 2) - 1) * (2 ^ ((n + 1) / 2) - 1) ≤ #(interFamily ℱ 𝒢))
    (hc1 : #(upSet n ℱ ∩ upSet n 𝒢) = 1)
    (hno : ℱ ∩ (groundSet n).powersetCard (n - 1) = ∅) : False := by
  obtain ⟨I₀, J₀, hU_IJ, hIJ, hI₀_ne, hJ₀_ne, hℱ_sub, h𝒢_sub⟩ :=
    exists_partition_of_inter_upSet_eq_one h hℱne h𝒢ne hc1
  have hcard_sum : #I₀ + #J₀ = n := by
    rw [← card_union_of_disjoint hIJ, hU_IJ, card_groundSet]
  have hI_le : #ℱ ≤ 2 ^ #I₀ - 1 := (card_le_card hℱ_sub).trans (by rw [card_typeLeft hIJ])
  have hJ_le : #𝒢 ≤ 2 ^ #J₀ - 1 := (card_le_card h𝒢_sub).trans (by rw [card_typeRight hIJ])
  have hle_bal := half_mul_ceil_half_bounds hcard_sum
  have heq_prod : #ℱ * #𝒢 = (2 ^ #I₀ - 1) * (2 ^ #J₀ - 1) := by
    have h1 := hge.trans (card_interFamily_le_mul ℱ 𝒢)
    have h2 := Nat.mul_le_mul hI_le hJ_le
    omega
  have hℱ_eq_card : #ℱ = 2 ^ #I₀ - 1 := by
    by_contra hne
    have hlt : #ℱ < 2 ^ #I₀ - 1 := lt_of_le_of_ne hI_le hne
    have hmul_lt : #ℱ * #𝒢 < (2 ^ #I₀ - 1) * (2 ^ #J₀ - 1) :=
      Nat.mul_lt_mul_of_lt_of_le' hlt hJ_le h𝒢ne.card_pos
    omega
  have hℱ_eq : ℱ = typeLeft I₀ J₀ :=
    eq_of_subset_of_card_le hℱ_sub (by rw [card_typeLeft hIJ, hℱ_eq_card])
  obtain ⟨i, hiI⟩ := hI₀_ne
  have hi_not_J : i ∉ J₀ := disjoint_left.1 hIJ hiI
  have hi_g : i ∈ groundSet n := hU_IJ ▸ mem_union_left J₀ hiI
  have her_mem : (groundSet n).erase i ∈ typeLeft I₀ J₀ := by
    refine mem_typeLeft.2 ⟨I₀.erase i, erase_ssubset hiI, ?_⟩
    rw [← hU_IJ]
    ext z
    simp only [mem_union, mem_erase]
    constructor
    · rintro (⟨hzi, hzI⟩ | hzJ)
      · exact ⟨hzi, Or.inl hzI⟩
      · exact ⟨fun hzj ↦ hi_not_J (hzj ▸ hzJ), Or.inr hzJ⟩
    · rintro ⟨hzi, hzI | hzJ⟩
      · exact Or.inl ⟨hzi, hzI⟩
      · exact Or.inr hzJ
  rw [← hℱ_eq] at her_mem
  have hmem_no : (groundSet n).erase i ∈ ℱ ∩ (groundSet n).powersetCard (n - 1) :=
    mem_inter.2 ⟨her_mem, mem_powersetCard.2 ⟨erase_subset _ _, by simp [hi_g]⟩⟩
  rw [hno] at hmem_no
  exact notMem_empty _ hmem_no

/-- Even-$n$ singleton-intersection bound when `ℱ` contains no `(2 * d - 1)`-subset. -/
theorem even_no_coatom_inter_one {d : ℕ} (hd : 1 ≤ d) {ℱ 𝒢 : Finset (Finset ℕ)}
    (h : IsCrossSpernerPair (2 * d) ℱ 𝒢) (hℱne : ℱ.Nonempty) (h𝒢ne : 𝒢.Nonempty)
    (hce : #(upSet (2 * d) ℱ ∩ upSet (2 * d) 𝒢) = 1)
    (hno : ℱ ∩ (groundSet (2 * d)).powersetCard (2 * d - 1) = ∅) :
    #(interFamily ℱ 𝒢) ≤ (2 ^ d - 1) * (2 ^ d - 2) := by
  have h2d : 2 ≤ 2 ^ d := calc
    2 = 2 ^ 1 := by ring
    _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) hd
  obtain ⟨I₀, J₀, hU_IJ, hIJ, hI₀_ne, hJ₀_ne, hℱ_sub, h𝒢_sub⟩ :=
    exists_partition_of_inter_upSet_eq_one h hℱne h𝒢ne hce
  have hcard_sum : #I₀ + #J₀ = 2 * d := by
    rw [← card_union_of_disjoint hIJ, hU_IJ, card_groundSet]
  let coatoms := I₀.image fun i ↦ (I₀.erase i) ∪ J₀
  have hcoatoms_sub : coatoms ⊆ typeLeft I₀ J₀ \ ℱ := by
    intro S hS
    rcases mem_image.1 hS with ⟨i, hiI, rfl⟩
    have hi_not_J : i ∉ J₀ := disjoint_left.1 hIJ hiI
    have hi_g : i ∈ groundSet (2 * d) := hU_IJ ▸ mem_union_left J₀ hiI
    have h_eq_er : (I₀.erase i) ∪ J₀ = (groundSet (2 * d)).erase i := by
      rw [← hU_IJ]
      ext z
      simp only [mem_union, mem_erase]
      constructor
      · rintro (⟨hzi, hzI⟩ | hzJ)
        · exact ⟨hzi, Or.inl hzI⟩
        · exact ⟨fun hzj ↦ hi_not_J (hzj ▸ hzJ), Or.inr hzJ⟩
      · rintro ⟨hzi, hzI | hzJ⟩
        · exact Or.inl ⟨hzi, hzI⟩
        · exact Or.inr hzJ
    refine mem_sdiff.2 ⟨mem_typeLeft.2 ⟨I₀.erase i, erase_ssubset hiI, rfl⟩, fun hmem ↦ ?_⟩
    have hmem_no :
        (I₀.erase i) ∪ J₀ ∈ ℱ ∩ (groundSet (2 * d)).powersetCard (2 * d - 1) := by
      rw [h_eq_er]
      exact mem_inter.2 ⟨h_eq_er ▸ hmem, mem_powersetCard.2 ⟨erase_subset _ _, by simp [hi_g]⟩⟩
    rw [hno] at hmem_no
    exact notMem_empty _ hmem_no
  have hcoatoms_card : #coatoms = #I₀ := by
    rw [card_image_of_injOn]
    intro i₁ hi₁ i₂ hi₂ hEq
    dsimp only at hEq
    by_contra hne
    have hi₁_mem : i₁ ∈ (I₀.erase i₂) ∪ J₀ :=
      mem_union_left J₀ (mem_erase.2 ⟨hne, mem_coe.1 hi₁⟩)
    rw [← hEq] at hi₁_mem
    rcases mem_union.1 hi₁_mem with h1 | h2
    · exact (mem_erase.1 h1).1 rfl
    · exact disjoint_left.1 hIJ (mem_coe.1 hi₁) h2
  have hℱ_sub_sdiff : ℱ ⊆ typeLeft I₀ J₀ \ coatoms := by
    intro A hA
    refine mem_sdiff.2 ⟨hℱ_sub hA, fun hAc ↦ ?_⟩
    exact (mem_sdiff.1 (hcoatoms_sub hAc)).2 hA
  have hI_le : #ℱ ≤ 2 ^ #I₀ - 1 - #I₀ := by
    calc #ℱ ≤ #(typeLeft I₀ J₀ \ coatoms) := card_le_card hℱ_sub_sdiff
      _ = #(typeLeft I₀ J₀) - #coatoms := card_sdiff_of_subset (hcoatoms_sub.trans sdiff_subset)
      _ = 2 ^ #I₀ - 1 - #I₀ := by rw [card_typeLeft hIJ, hcoatoms_card]
  have hJ_le : #𝒢 ≤ 2 ^ #J₀ - 1 := (card_le_card h𝒢_sub).trans (by rw [card_typeRight hIJ])
  by_cases hId : #I₀ = d
  · have hJd : #J₀ = d := by omega
    have hℱ_le' : #ℱ ≤ 2 ^ d - 2 := by
      rw [hId] at hI_le
      omega
    have h𝒢_le' : #𝒢 ≤ 2 ^ d - 1 := by rwa [hJd] at hJ_le
    calc
      #(interFamily ℱ 𝒢) ≤ #ℱ * #𝒢 := card_interFamily_le_mul ℱ 𝒢
      _ ≤ (2 ^ d - 2) * (2 ^ d - 1) := Nat.mul_le_mul hℱ_le' h𝒢_le'
      _ = (2 ^ d - 1) * (2 ^ d - 2) := Nat.mul_comm _ _
  · by_cases hI1 : #I₀ = 1
    · have hℱ0 : #ℱ = 0 := by
        rw [hI1] at hI_le
        omega
      rw [card_eq_zero.1 hℱ0] at hℱne
      exact False.elim (not_nonempty_empty hℱne)
    by_cases hJ1 : #J₀ = 1
    · have h𝒢1 : #𝒢 ≤ 1 := by
        rw [hJ1] at hJ_le
        omega
      have hI2d : #I₀ = 2 * d - 1 := by omega
      have hℱ_le' : #ℱ ≤ 2 ^ (2 * d - 1) - 2 * d := by
        rw [hI2d] at hI_le
        omega
      have hd2 : 2 ≤ d := by
        have := hI₀_ne.card_pos
        omega
      have hpow_d : 2 ^ d = 2 * 2 ^ (d - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ, mul_comm]
      have hpow_2d1 : 2 ^ (2 * d - 1) = 2 * 2 ^ (d - 1) * 2 ^ (d - 1) := by
        have hexp : 2 * d - 1 = 1 + (d - 1) + (d - 1) := by omega
        rw [hexp, pow_add, pow_add, pow_one]
      have hdm1 : 2 ≤ 2 ^ (d - 1) := calc
        2 = 2 ^ 1 := by ring
        _ ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hstep1 : 2 ^ (2 * d - 1) - 2 * d ≤ (2 ^ d - 1) * (2 ^ d - 2) := by
        rw [hpow_2d1, hpow_d]
        have h1dm1 : 1 ≤ 2 * 2 ^ (d - 1) := by omega
        have h2dm1 : 2 ≤ 2 * 2 ^ (d - 1) := by omega
        have hlin : d ≤ 2 ^ (d - 1) := by
          have := Nat.lt_two_pow_self (n := d - 1)
          omega
        have h2d1_ge : 2 * d ≤ 2 * 2 ^ (d - 1) * 2 ^ (d - 1) := by nlinarith
        zify [Nat.one_le_two_pow, hdm1, h1dm1, h2dm1, h2d1_ge]
        have hd_z : (2 : ℤ) ≤ d := by exact_mod_cast hd2
        nlinarith [sq_nonneg ((2 : ℤ) ^ (d - 1) - 2)]
      calc
        #(interFamily ℱ 𝒢) ≤ #ℱ * #𝒢 := card_interFamily_le_mul ℱ 𝒢
        _ ≤ (2 ^ (2 * d - 1) - 2 * d) * 1 := Nat.mul_le_mul hℱ_le' h𝒢1
        _ = 2 ^ (2 * d - 1) - 2 * d := Nat.mul_one _
        _ ≤ (2 ^ d - 1) * (2 ^ d - 2) := hstep1
    · have hI2 : 2 ≤ #I₀ := by
        have := hI₀_ne.card_pos
        omega
      have hJ2 : 2 ≤ #J₀ := by
        have := hJ₀_ne.card_pos
        omega
      exact (card_interFamily_le_mul ℱ 𝒢).trans
        ((Nat.mul_le_mul hI_le hJ_le).trans (unbalanced_coatom_mul_le hI2 hJ2 hcard_sum hId))

end UpSetPartition

section ColexWeightBridge

/-- The popcount helper `bc` from `OddLargeArith` equals `bitCount` from `DownSetWeight`. -/
theorem bc_eq_bitCount (k : ℕ) : bc k = bitCount k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => rw [bc_zero, bitCount_zero]
    | succ m =>
      rw [bc_succ, bitCount_succ, ih ((m + 1) / 2) (Nat.div_lt_self (Nat.succ_pos m) (by decide))]

/-- Scaling identity connecting `colexSum (7 / 3)` to `OddLargeArith.weight73`. -/
theorem colexSum_seven_thirds_mul_pow_two (q m : ℕ) :
    colexSum (7 / 3 : ℚ) (q * 2 ^ m) =
      (∑ i ∈ Finset.range q, (7 / 3 : ℚ) ^ bc i) * (10 / 3 : ℚ) ^ m := by
  have h := colexSum_mul_pow_two_add (7 / 3 : ℚ) q (m := m) (t := 0) (Nat.zero_le _)
  simp only [add_zero, colexSum_zero, mul_zero] at h
  have h10 : (1 + (7 / 3 : ℚ)) = (10 / 3 : ℚ) := by norm_num
  rw [h, h10, colexSum_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [bc_eq_bitCount]

private theorem bitCount_pow_two_sub_one (k : ℕ) : bitCount (2 ^ k - 1) = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have heq : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
      rw [pow_succ']
      omega
    rw [heq, bitCount_two_mul_add_one, ih]

/-- Exact formula for `colexSum (7 / 3)` at `2 ^ (d + 1) - 2 ^ m` when `m ≤ d + 1`. -/
theorem colexSum_seven_thirds_sub_pow_two {d m : ℕ} (hm : m ≤ d + 1) :
    colexSum (7 / 3 : ℚ) (2 ^ (d + 1) - 2 ^ m) =
      (10 / 3 : ℚ) ^ (d + 1) - (7 / 3 : ℚ) ^ (d + 1 - m) * (10 / 3 : ℚ) ^ m := by
  set k := d + 1 - m
  have hk_add : k + m = d + 1 := Nat.sub_add_cancel hm
  have hk_split : 2 ^ k = (2 ^ k - 1) + 1 := (Nat.sub_add_cancel Nat.one_le_two_pow).symm
  have hpow_split : 2 ^ (d + 1) = (2 ^ k - 1) * 2 ^ m + 2 ^ m := by
    conv_lhs => rw [← hk_add, pow_add, hk_split, Nat.add_mul, one_mul]
  have hsub_eq : 2 ^ (d + 1) - 2 ^ m = (2 ^ k - 1) * 2 ^ m := by omega
  have hadd := colexSum_mul_pow_two_add (7 / 3 : ℚ) (2 ^ k - 1) (m := m) (t := 2 ^ m) le_rfl
  have hzero := colexSum_mul_pow_two_add (7 / 3 : ℚ) (2 ^ k - 1) (m := m) (t := 0) (Nat.zero_le _)
  simp only [add_zero, colexSum_zero, mul_zero] at hzero
  rw [← hpow_split, colexSum_pow_two] at hadd
  rw [colexSum_pow_two, bitCount_pow_two_sub_one, ← hzero] at hadd
  have h10 : (1 + (7 / 3 : ℚ)) = (10 / 3 : ℚ) := by norm_num
  rw [h10] at hadd
  rw [hsub_eq]
  linarith

/-- Upper bound for `colexSum (7 / 3)` at `2 ^ d + r` when `r ≤ 2 ^ k` and `k ≤ d`. -/
theorem colexSum_seven_thirds_pow_add_le {d k r : ℕ} (hk : k ≤ d) (hr : r ≤ 2 ^ k) :
    colexSum (7 / 3 : ℚ) (2 ^ d + r) ≤ (10 / 3 : ℚ) ^ d + (7 / 3 : ℚ) * (10 / 3 : ℚ) ^ k := by
  rw [colexSum_pow_two_add (7 / 3 : ℚ) (hr.trans (Nat.pow_le_pow_right (by omega) hk))]
  have h10 : (1 + (7 / 3 : ℚ)) = (10 / 3 : ℚ) := by norm_num
  have hr_le : colexSum (7 / 3 : ℚ) r ≤ (10 / 3 : ℚ) ^ k := by
    calc colexSum (7 / 3 : ℚ) r
      _ ≤ colexSum (7 / 3 : ℚ) (2 ^ k) := colexSum_mono (by norm_num) hr
      _ = (10 / 3 : ℚ) ^ k := by rw [colexSum_pow_two, h10]
  rw [h10]
  linarith [mul_le_mul_of_nonneg_left hr_le (by norm_num : (0 : ℚ) ≤ 7 / 3)]

/-- Upper bound for `colexSum (7 / 3)` at `2 ^ d - 1 + 2 * s` when `m + 2 ≤ d` and
`s < 2 ^ (m + 1)`. -/
theorem colexSum_seven_thirds_add_pow_lt_bound {d m s : ℕ} (hmd : m + 2 ≤ d)
    (hs : s < 2 ^ (m + 1)) :
    colexSum (7 / 3 : ℚ) (2 ^ d - 1 + 2 * s) ≤
      (10 / 3 : ℚ) ^ d + (7 / 3 : ℚ) * (10 / 3 : ℚ) ^ (m + 2) := by
  have h2s : 2 * s < 2 ^ (m + 2) := by rw [show m + 2 = (m + 1) + 1 by omega, pow_succ']; omega
  have h1d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  exact (colexSum_mono (by norm_num) (by omega : 2 ^ d - 1 + 2 * s ≤ 2 ^ d + 2 ^ (m + 2))).trans
    (colexSum_seven_thirds_pow_add_le hmd le_rfl)

/-- Complement-weight upper bound on `upSet n ℱ` via down-set compression. -/
theorem sum_pow_upSet_compl_le_colexSum {n : ℕ} (ℱ : Finset (Finset ℕ)) :
    ∑ S ∈ upSet n ℱ, (7 / 3 : ℚ) ^ #(groundSet n \ S) ≤ colexSum (7 / 3 : ℚ) #(upSet n ℱ) := by
  classical
  let 𝒟 : Finset (Finset ℕ) := (upSet n ℱ).image fun S ↦ groundSet n \ S
  have hinj : Set.InjOn (fun S ↦ groundSet n \ S) (upSet n ℱ : Set (Finset ℕ)) := by
    intro S₁ hS₁ S₂ hS₂ hEq
    dsimp only at hEq
    rw [← Finset.sdiff_sdiff_eq_self (mem_upSet.1 (mem_coe.1 hS₁)).1,
      ← Finset.sdiff_sdiff_eq_self (mem_upSet.1 (mem_coe.1 hS₂)).1, hEq]
  have h𝒟 : IsDownSet (groundSet n) 𝒟 := by
    refine isDownSet_iff.2 ⟨fun E hE ↦ ?_, fun E B hE hBE ↦ ?_⟩
    · rcases mem_image.1 hE with ⟨S, _, rfl⟩; exact mem_powerset.2 sdiff_subset
    · rcases mem_image.1 hE with ⟨S, hS, rfl⟩
      obtain ⟨hSG, A, hA, hAS⟩ := mem_upSet.1 hS
      have hS_sub : S ⊆ groundSet n \ B := fun x hxS ↦
        mem_sdiff.2 ⟨hSG hxS, fun hxB ↦ (mem_sdiff.1 (hBE hxB)).2 hxS⟩
      exact mem_image.2 ⟨groundSet n \ B,
        mem_upSet.2 ⟨sdiff_subset, A, hA, hAS.trans hS_sub⟩,
        Finset.sdiff_sdiff_eq_self (hBE.trans sdiff_subset)⟩
  rw [← sum_image (f := fun E : Finset ℕ ↦ (7 / 3 : ℚ) ^ #E) hinj, ← card_image_of_injOn hinj]
  exact sum_pow_le_colexSum_of_isDownSet (by norm_num) h𝒟

/-- Lower bound on the complement-weight sum over `upSet n ℱ ∩ upSet n 𝒢` from its cardinality. -/
theorem sum_pow_inter_upSet_ge_of_card_ge {n k : ℕ} {ℱ 𝒢 : Finset (Finset ℕ)}
    (hℱn : ℱ ⊆ (groundSet n).powerset) (h𝒢n : 𝒢 ⊆ (groundSet n).powerset)
    (hℱne : ℱ.Nonempty) (h𝒢ne : 𝒢.Nonempty)
    (hk : k + 1 ≤ #(upSet n ℱ ∩ upSet n 𝒢)) :
    1 + (k : ℚ) * (7 / 3 : ℚ) ≤
      ∑ S ∈ upSet n ℱ ∩ upSet n 𝒢, (7 / 3 : ℚ) ^ #(groundSet n \ S) := by
  let 𝒵 := upSet n ℱ ∩ upSet n 𝒢
  have hgnZ : groundSet n ∈ 𝒵 := by
    obtain ⟨A, hA⟩ := hℱne; obtain ⟨B, hB⟩ := h𝒢ne
    exact mem_inter.2 ⟨mem_upSet.2 ⟨Subset.rfl, A, hA, mem_powerset.1 (hℱn hA)⟩,
      mem_upSet.2 ⟨Subset.rfl, B, hB, mem_powerset.1 (h𝒢n hB)⟩⟩
  have hsplit := Finset.add_sum_erase 𝒵 (fun S ↦ (7 / 3 : ℚ) ^ #(groundSet n \ S)) hgnZ
  have htop : (7 / 3 : ℚ) ^ #(groundSet n \ groundSet n) = 1 := by simp
  have hterm : ∀ S ∈ 𝒵.erase (groundSet n), (7 / 3 : ℚ) ≤ (7 / 3 : ℚ) ^ #(groundSet n \ S) := by
    intro S hS
    have hSG : S ⊆ groundSet n := (mem_upSet.1 (mem_inter.1 (mem_erase.1 hS).2).1).1
    have hpos : 1 ≤ #(groundSet n \ S) := by
      have hcard : #S < #(groundSet n) :=
        card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hSG, (mem_erase.1 hS).1⟩)
      rw [card_sdiff_of_subset hSG]; omega
    calc (7 / 3 : ℚ) = (7 / 3 : ℚ) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hpos
  have hk_er : k ≤ #(𝒵.erase (groundSet n)) := by
    rw [card_erase_of_mem hgnZ]; dsimp only [𝒵]; omega
  have hsum_er : (k : ℚ) * (7 / 3 : ℚ) ≤
      ∑ S ∈ 𝒵.erase (groundSet n), (7 / 3 : ℚ) ^ #(groundSet n \ S) := by
    calc (k : ℚ) * (7 / 3 : ℚ)
      _ ≤ (#(𝒵.erase (groundSet n)) : ℚ) * (7 / 3 : ℚ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hk_er) (by norm_num)
      _ = ∑ _S ∈ 𝒵.erase (groundSet n), (7 / 3 : ℚ) := by simp
      _ ≤ _ := Finset.sum_le_sum hterm
  linarith [hsplit, htop, hsum_er]

/-- The complement-weight sum over `G.powerset` equals `(1 + r) ^ #G`. -/
theorem sum_pow_powerset_compl_eq (G : Finset ℕ) (r : ℚ) :
    ∑ S ∈ G.powerset, r ^ #(G \ S) = (1 + r) ^ #G := by
  induction G using Finset.induction_on with
  | empty => simp
  | @insert x G₀ hx ih =>
    rw [Finset.powerset_insert]
    have hdisj : Disjoint G₀.powerset (G₀.powerset.image (insert x)) := by
      rw [disjoint_left]
      intro S hS1 hS2
      rcases mem_image.1 hS2 with ⟨E, _, rfl⟩
      exact hx (mem_powerset.1 hS1 (mem_insert_self x E))
    have hinj : Set.InjOn (insert x) (G₀.powerset : Set (Finset ℕ)) := by
      intro E₁ hE₁ E₂ hE₂ hEq
      have hx₁ : x ∉ E₁ := fun h ↦ hx (mem_powerset.1 (mem_coe.1 hE₁) h)
      have hx₂ : x ∉ E₂ := fun h ↦ hx (mem_powerset.1 (mem_coe.1 hE₂) h)
      rw [← erase_insert hx₁, ← erase_insert hx₂, hEq]
    have hsum1 : ∑ S ∈ G₀.powerset, r ^ #(insert x G₀ \ S) = r * (1 + r) ^ #G₀ := by
      calc ∑ S ∈ G₀.powerset, r ^ #(insert x G₀ \ S)
        _ = ∑ S ∈ G₀.powerset, r * r ^ #(G₀ \ S) := by
          refine Finset.sum_congr rfl fun S hS ↦ ?_
          have hxS : x ∉ S := fun h ↦ hx (mem_powerset.1 hS h)
          have heq : insert x G₀ \ S = insert x (G₀ \ S) := by
            ext z
            simp only [mem_sdiff, mem_insert]
            exact ⟨fun ⟨h, hzS⟩ ↦ h.imp id fun hzG ↦ ⟨hzG, hzS⟩,
              fun h ↦ h.elim (fun hzx ↦ ⟨Or.inl hzx, hzx ▸ hxS⟩)
                fun ⟨hzG, hzS⟩ ↦ ⟨Or.inr hzG, hzS⟩⟩
          rw [heq, card_insert_of_notMem fun h ↦ hx (sdiff_subset h), pow_succ']
        _ = r * ∑ S ∈ G₀.powerset, r ^ #(G₀ \ S) := (Finset.mul_sum _ _ _).symm
        _ = r * (1 + r) ^ #G₀ := by rw [ih]
    have hsum2 : ∑ S ∈ G₀.powerset.image (insert x), r ^ #(insert x G₀ \ S) = (1 + r) ^ #G₀ := by
      rw [sum_image hinj, ← ih]
      refine Finset.sum_congr rfl fun E hE ↦ ?_
      have heq : insert x G₀ \ insert x E = G₀ \ E := by
        ext z
        simp only [mem_sdiff, mem_insert, not_or]
        exact ⟨fun ⟨h, hzx, hzE⟩ ↦ ⟨h.resolve_left hzx, hzE⟩,
          fun ⟨hzG, hzE⟩ ↦ ⟨Or.inr hzG, fun hzx ↦ hx (hzx ▸ hzG), hzE⟩⟩
      rw [heq]
    rw [sum_union hdisj, hsum1, hsum2, card_insert_of_notMem hx, pow_succ]
    ring

/-- The complement-weight `(7 / 3)` sum over `(groundSet n).powerset` equals `(10 / 3) ^ n`. -/
theorem sum_pow_groundSet_powerset_compl (n : ℕ) :
    ∑ S ∈ (groundSet n).powerset, (7 / 3 : ℚ) ^ #(groundSet n \ S) = (10 / 3 : ℚ) ^ n := by
  rw [sum_pow_powerset_compl_eq, card_groundSet]
  norm_num

private theorem card_ge_of_upSet_lt_pow {d : ℕ} {ℱ : Finset (Finset ℕ)}
    (hℱn : ℱ ⊆ (groundSet (2 * d + 1)).powerset)
    (hℱ_lt : #(upSet (2 * d + 1) ℱ) < 2 ^ (d + 1)) :
    ∀ A ∈ ℱ, d + 1 ≤ #A := by
  intro A hA
  by_contra hlt
  have hAG : A ⊆ groundSet (2 * d + 1) := mem_powerset.1 (hℱn hA)
  have hsub : (groundSet (2 * d + 1) \ A).powerset.image (A ∪ ·) ⊆ upSet (2 * d + 1) ℱ := by
    intro S hS
    rcases mem_image.1 hS with ⟨K, hK, rfl⟩
    exact mem_upSet.2
      ⟨union_subset hAG ((mem_powerset.1 hK).trans sdiff_subset), A, hA, subset_union_left⟩
  have hinj :
      Set.InjOn (A ∪ ·) ((groundSet (2 * d + 1) \ A).powerset : Set (Finset ℕ)) := by
    intro K₁ hK₁ K₂ hK₂ hEq
    dsimp only at hEq
    have h1 : (A ∪ K₁) \ A = K₁ := by
      simp [(disjoint_sdiff_self_right.mono_right (mem_powerset.1 hK₁)).sdiff_eq_right]
    have h2 : (A ∪ K₂) \ A = K₂ := by
      simp [(disjoint_sdiff_self_right.mono_right (mem_powerset.1 hK₂)).sdiff_eq_right]
    rw [← h1, ← h2, hEq]
  have h2 : 2 ^ (d + 1) ≤ #(upSet (2 * d + 1) ℱ) := by
    calc 2 ^ (d + 1)
      _ ≤ 2 ^ (2 * d + 1 - #A) := Nat.pow_le_pow_right (by omega) (by omega)
      _ = #((groundSet (2 * d + 1) \ A).powerset) := by
        rw [card_powerset, card_sdiff_of_subset hAG, card_groundSet]
      _ = #((groundSet (2 * d + 1) \ A).powerset.image (A ∪ ·)) :=
        (card_image_of_injOn hinj).symm
      _ ≤ #(upSet (2 * d + 1) ℱ) := card_le_card hsub
  omega

private theorem sum_compl_upSet_sdiff_le {n : ℕ} {ℱ 𝒢 : Finset (Finset ℕ)}
    (hℱ_sub : ℱ ⊆ upSet n ℱ \ upSet n 𝒢) :
    ∑ A ∈ ℱ, (7 / 3 : ℚ) ^ #(groundSet n \ A) ≤
      colexSum (7 / 3 : ℚ) #(upSet n ℱ) -
        ∑ S ∈ upSet n ℱ ∩ upSet n 𝒢, (7 / 3 : ℚ) ^ #(groundSet n \ S) := by
  let w : Finset ℕ → ℚ := fun S ↦ (7 / 3 : ℚ) ^ #(groundSet n \ S)
  have h1 : ∑ A ∈ ℱ, w A ≤ ∑ S ∈ upSet n ℱ \ upSet n 𝒢, w S :=
    Finset.sum_le_sum_of_subset_of_nonneg hℱ_sub fun _ _ _ ↦ by positivity
  have hsd := Finset.sum_sdiff (f := w) (s₁ := upSet n ℱ ∩ upSet n 𝒢)
    (s₂ := upSet n ℱ) inter_subset_left
  have heq : upSet n ℱ \ (upSet n ℱ ∩ upSet n 𝒢) = upSet n ℱ \ upSet n 𝒢 := by
    ext z; simp only [mem_sdiff, mem_inter]; tauto
  rw [heq] at hsd
  linarith [h1, hsd, sum_pow_upSet_compl_le_colexSum (n := n) ℱ]

private theorem sum_interFamily_compl_le {n : ℕ} {ℱ 𝒢 : Finset (Finset ℕ)}
    (h : IsCrossSpernerPair n ℱ 𝒢) {c_lb : ℚ}
    (hc_lb : c_lb ≤ ∑ S ∈ upSet n ℱ ∩ upSet n 𝒢, (7 / 3 : ℚ) ^ #(groundSet n \ S)) :
    ∑ S ∈ interFamily ℱ 𝒢, (7 / 3 : ℚ) ^ #(groundSet n \ S) ≤
      (colexSum (7 / 3 : ℚ) #(upSet n ℱ) - c_lb) *
        (colexSum (7 / 3 : ℚ) #(upSet n 𝒢) - c_lb) := by
  obtain ⟨hℱn, h𝒢n, hcs⟩ := isCrossSpernerPair_iff.1 h
  let w : Finset ℕ → ℚ := fun S ↦ (7 / 3 : ℚ) ^ #(groundSet n \ S)
  have hw_nn : ∀ S, 0 ≤ w S := fun S ↦ by positivity
  have hfw :
      ∑ C ∈ interFamily ℱ 𝒢, ∑ x ∈ (ℱ ×ˢ 𝒢).filter (fun x ↦ x.1 ∩ x.2 = C), w (x.1 ∩ x.2) =
        ∑ x ∈ ℱ ×ˢ 𝒢, w (x.1 ∩ x.2) :=
    Finset.sum_fiberwise_of_maps_to (s := ℱ ×ˢ 𝒢) (t := interFamily ℱ 𝒢)
      (g := fun x : Finset ℕ × Finset ℕ ↦ x.1 ∩ x.2)
      (f := fun x : Finset ℕ × Finset ℕ ↦ w (x.1 ∩ x.2))
      fun x hx ↦ inter_mem_interFamily (mem_product.1 hx).1 (mem_product.1 hx).2
  have hfib : ∑ C ∈ interFamily ℱ 𝒢, w C ≤ ∑ x ∈ ℱ ×ˢ 𝒢, w (x.1 ∩ x.2) := by
    rw [← hfw]
    refine Finset.sum_le_sum fun C hC ↦ ?_
    rcases mem_interFamily.1 hC with ⟨A, hA, B, hB, rfl⟩
    have hmem : (A, B) ∈ (ℱ ×ˢ 𝒢).filter fun x ↦ x.1 ∩ x.2 = A ∩ B :=
      mem_filter.2 ⟨mem_product.2 ⟨hA, hB⟩, rfl⟩
    exact Finset.single_le_sum (s := (ℱ ×ˢ 𝒢).filter fun x ↦ x.1 ∩ x.2 = A ∩ B)
      (f := fun x : Finset ℕ × Finset ℕ ↦ w (x.1 ∩ x.2)) (a := (A, B))
      (fun x _ ↦ hw_nn (x.1 ∩ x.2)) hmem
  have hprod_sum : ∑ x ∈ ℱ ×ˢ 𝒢, w (x.1 ∩ x.2) ≤ (∑ A ∈ ℱ, w A) * (∑ B ∈ 𝒢, w B) := by
    have hterm : ∀ x ∈ ℱ ×ˢ 𝒢, w (x.1 ∩ x.2) ≤ w x.1 * w x.2 := by
      intro x _
      have hsub : groundSet n \ (x.1 ∩ x.2) = (groundSet n \ x.1) ∪ (groundSet n \ x.2) := by
        ext z; simp only [mem_sdiff, mem_inter, mem_union]; tauto
      have hcard_le : #(groundSet n \ (x.1 ∩ x.2)) ≤
          #(groundSet n \ x.1) + #(groundSet n \ x.2) := by
        rw [hsub]; exact card_union_le _ _
      calc w (x.1 ∩ x.2)
        _ ≤ (7 / 3 : ℚ) ^ (#(groundSet n \ x.1) + #(groundSet n \ x.2)) :=
          pow_le_pow_right₀ (by norm_num) hcard_le
        _ = w x.1 * w x.2 := by dsimp only [w]; rw [pow_add]
    calc ∑ x ∈ ℱ ×ˢ 𝒢, w (x.1 ∩ x.2)
      _ ≤ ∑ x ∈ ℱ ×ˢ 𝒢, w x.1 * w x.2 := Finset.sum_le_sum hterm
      _ = (∑ A ∈ ℱ, w A) * (∑ B ∈ 𝒢, w B) := by rw [sum_product, sum_mul_sum]
  have hℱ_sub : ℱ ⊆ upSet n ℱ \ upSet n 𝒢 := fun A hA ↦
    mem_sdiff.2 ⟨subset_upSet hℱn hA, fun hAV ↦ by
      obtain ⟨_, B, hB, hBA⟩ := mem_upSet.1 hAV
      exact (isCrossSperner_iff.1 hcs A hA B hB).2 hBA⟩
  have h𝒢_sub : 𝒢 ⊆ upSet n 𝒢 \ upSet n ℱ := fun B hB ↦
    mem_sdiff.2 ⟨subset_upSet h𝒢n hB, fun hBU ↦ by
      obtain ⟨_, A, hA, hAB⟩ := mem_upSet.1 hBU
      exact (isCrossSperner_iff.1 hcs A hA B hB).1 hAB⟩
  have hsum_ℱ : ∑ A ∈ ℱ, w A ≤ colexSum (7 / 3 : ℚ) #(upSet n ℱ) - c_lb := by
    linarith [sum_compl_upSet_sdiff_le hℱ_sub, hc_lb]
  have hsum_𝒢 : ∑ B ∈ 𝒢, w B ≤ colexSum (7 / 3 : ℚ) #(upSet n 𝒢) - c_lb := by
    have h := sum_compl_upSet_sdiff_le h𝒢_sub
    rw [inter_comm] at h
    linarith
  exact (hfib.trans hprod_sum).trans (mul_le_mul hsum_ℱ hsum_𝒢
    (Finset.sum_nonneg fun B _ ↦ hw_nn B) ((Finset.sum_nonneg fun A _ ↦ hw_nn A).trans hsum_ℱ))

/-- Odd-$n$ colex-weight lower bound relating `(10 / 3) ^ (2 * d + 1)` to the upward-closure
colex bounds and remaining gap count when `#(upSet (2 * d + 1) ℱ) < 2 ^ (d + 1)` and
`#(upSet (2 * d + 1) 𝒢) < 2 ^ (d + 1)`. -/
theorem weight_contradiction_of_lt_pow {d : ℕ} (hd : 2 ≤ d) {ℱ 𝒢 : Finset (Finset ℕ)}
    (h : IsCrossSpernerPair (2 * d + 1) ℱ 𝒢) (hℱne : ℱ.Nonempty) (h𝒢ne : 𝒢.Nonempty)
    (hge : (2 ^ d - 1) * (2 ^ (d + 1) - 1) ≤ #(interFamily ℱ 𝒢))
    (ha_ub : #(upSet (2 * d + 1) ℱ \ upSet (2 * d + 1) 𝒢) +
      #(upSet (2 * d + 1) ℱ ∩ upSet (2 * d + 1) 𝒢) < 2 ^ (d + 1))
    (hb_ub : #(upSet (2 * d + 1) 𝒢 \ upSet (2 * d + 1) ℱ) +
      #(upSet (2 * d + 1) ℱ ∩ upSet (2 * d + 1) 𝒢) < 2 ^ (d + 1))
    {c_lb : ℚ} (_hc0 : 0 ≤ c_lb)
    (hc_lb : c_lb ≤ ∑ S ∈ upSet (2 * d + 1) ℱ ∩ upSet (2 * d + 1) 𝒢,
      (7 / 3 : ℚ) ^ #(groundSet (2 * d + 1) \ S)) :
    (10 / 3 : ℚ) ^ (2 * d + 1) ≤
      (colexSum (7 / 3 : ℚ) #(upSet (2 * d + 1) ℱ) - c_lb) *
        (colexSum (7 / 3 : ℚ) #(upSet (2 * d + 1) 𝒢) - c_lb) +
        (3 * (2 : ℚ) ^ d - 1) * (7 / 3 : ℚ) ^ d +
        ((3 * 2 ^ d - 1 - (#(upSet (2 * d + 1) ℱ \ upSet (2 * d + 1) 𝒢) +
          #(upSet (2 * d + 1) 𝒢 \ upSet (2 * d + 1) ℱ) +
          #(upSet (2 * d + 1) ℱ ∩ upSet (2 * d + 1) 𝒢)) : ℕ) : ℚ) *
          (7 / 3 : ℚ) ^ (2 * d + 1) := by
  let n := 2 * d + 1
  let G := groundSet n
  let 𝒰 := upSet n ℱ
  let 𝒱 := upSet n 𝒢
  let ℐ := interFamily ℱ 𝒢
  let w : Finset ℕ → ℚ := fun S ↦ (7 / 3 : ℚ) ^ #(G \ S)
  obtain ⟨hℱn, h𝒢n, _⟩ := isCrossSpernerPair_iff.1 h
  obtain ⟨_, _, hsum_bnd⟩ := partition_upSet_bounds h hℱne h𝒢ne
  have hℐ_sub : ℐ ⊆ G.powerset := fun _ hC ↦ by
    rcases mem_interFamily.1 hC with ⟨A, hA, _, _, rfl⟩
    exact mem_powerset.2 (inter_subset_left.trans (mem_powerset.1 (hℱn hA)))
  have h𝒰𝒱_sub : 𝒰 ∪ 𝒱 ⊆ G.powerset :=
    union_subset (upSet_subset_powerset n ℱ) (upSet_subset_powerset n 𝒢)
  have hdisj_ℐ : Disjoint ℐ (𝒰 ∪ 𝒱) :=
    disjoint_union_right.2 ⟨disjoint_interFamily_upSet_left h, disjoint_interFamily_upSet_right h⟩
  let ℛ := G.powerset \ (ℐ ∪ (𝒰 ∪ 𝒱))
  have hpart_eq : (ℐ ∪ (𝒰 ∪ 𝒱)) ∪ ℛ = G.powerset :=
    union_sdiff_of_subset (union_subset hℐ_sub h𝒰𝒱_sub)
  have hdisj_ℛ : Disjoint (ℐ ∪ (𝒰 ∪ 𝒱)) ℛ := disjoint_sdiff_self_right
  have htotal : (10 / 3 : ℚ) ^ n = (∑ S ∈ ℐ, w S) + (∑ S ∈ 𝒰 ∪ 𝒱, w S) + (∑ S ∈ ℛ, w S) := by
    rw [← sum_pow_groundSet_powerset_compl n, ← hpart_eq, sum_union hdisj_ℛ, sum_union hdisj_ℐ]
  have hcard_𝒰 : #𝒰 = #(𝒰 \ 𝒱) + #(𝒰 ∩ 𝒱) := (card_sdiff_add_card_inter 𝒰 𝒱).symm
  have hcard_𝒱 : #𝒱 = #(𝒱 \ 𝒰) + #(𝒰 ∩ 𝒱) := by
    rw [inter_comm]; exact (card_sdiff_add_card_inter 𝒱 𝒰).symm
  have hcard_𝒰𝒱 : #(𝒰 ∪ 𝒱) = #(𝒰 \ 𝒱) + #(𝒱 \ 𝒰) + #(𝒰 ∩ 𝒱) := by
    have h := card_union_add_card_inter 𝒰 𝒱; omega
  have h𝒰_lt : #𝒰 < 2 ^ (d + 1) := by dsimp only [𝒰, 𝒱, n] at hcard_𝒰 ⊢; omega
  have h𝒱_lt : #𝒱 < 2 ^ (d + 1) := by dsimp only [𝒰, 𝒱, n] at hcard_𝒱 ⊢; omega
  have hℱ_card : ∀ A ∈ ℱ, d + 1 ≤ #A := card_ge_of_upSet_lt_pow hℱn h𝒰_lt
  have h𝒢_card : ∀ B ∈ 𝒢, d + 1 ≤ #B := card_ge_of_upSet_lt_pow h𝒢n h𝒱_lt
  have hℐ_ub := sum_interFamily_compl_le h hc_lb
  have hpow_split : (2 ^ d - 1) * (2 ^ (d + 1) - 1) + (3 * 2 ^ d - 1) = 2 ^ n := by
    have h3 : 1 ≤ 3 * 2 ^ d := by have := Nat.one_le_two_pow (n := d); omega
    zify [Nat.one_le_two_pow (n := d), Nat.one_le_two_pow (n := d + 1), h3]
    dsimp [n]; rw [pow_succ (2 : ℤ) d, pow_succ (2 : ℤ) (2 * d), two_mul, pow_add]; ring
  have hcard_tot : #ℐ + #(𝒰 ∪ 𝒱) + #ℛ = 2 ^ n := by
    have h1 := card_union_of_disjoint hdisj_ℛ
    have h2 := card_union_of_disjoint hdisj_ℐ
    rw [hpart_eq, card_powerset, card_groundSet] at h1; omega
  have h𝒰𝒱_le : #(𝒰 ∪ 𝒱) ≤ 3 * 2 ^ d - 1 := by
    dsimp only [𝒰, 𝒱, ℐ, n] at hsum_bnd hpow_split hcard_𝒰𝒱 ⊢; omega
  have hℛ_le : #ℛ ≤ 3 * 2 ^ d - 1 - #(𝒰 ∪ 𝒱) := by
    dsimp only [𝒰, 𝒱, ℐ, n] at hcard_tot hpow_split ⊢; omega
  have h𝒰𝒱_ub : ∑ S ∈ 𝒰 ∪ 𝒱, w S ≤ (3 * (2 : ℚ) ^ d - 1) * (7 / 3 : ℚ) ^ d := by
    have hterm : ∀ S ∈ 𝒰 ∪ 𝒱, w S ≤ (7 / 3 : ℚ) ^ d := fun S hS ↦ by
      have hcard_S : d + 1 ≤ #S ∧ S ⊆ G := by
        rcases mem_union.1 hS with hSU | hSV
        · obtain ⟨hSG, A, hA, hAS⟩ := mem_upSet.1 hSU
          exact ⟨(hℱ_card A hA).trans (card_le_card hAS), hSG⟩
        · obtain ⟨hSG, B, hB, hBS⟩ := mem_upSet.1 hSV
          exact ⟨(h𝒢_card B hB).trans (card_le_card hBS), hSG⟩
      exact pow_le_pow_right₀ (by norm_num) (by
        rw [card_sdiff_of_subset hcard_S.2, card_groundSet]; dsimp [n]; omega)
    have hsum1 : ∑ S ∈ 𝒰 ∪ 𝒱, w S ≤ (#(𝒰 ∪ 𝒱) : ℚ) * (7 / 3 : ℚ) ^ d := by
      simpa using Finset.sum_le_sum hterm
    have h1_3 : 1 ≤ 3 * 2 ^ d := by have := Nat.one_le_two_pow (n := d); omega
    have hle_q : (#(𝒰 ∪ 𝒱) : ℚ) ≤ 3 * (2 : ℚ) ^ d - 1 := by
      have : (#(𝒰 ∪ 𝒱) : ℚ) ≤ ((3 * 2 ^ d - 1 : ℕ) : ℚ) := by exact_mod_cast h𝒰𝒱_le
      rwa [Nat.cast_sub h1_3, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_one] at this
    exact hsum1.trans (mul_le_mul_of_nonneg_right hle_q (by positivity))
  have hℛ_ub : ∑ S ∈ ℛ, w S ≤
      ((3 * 2 ^ d - 1 - #(𝒰 ∪ 𝒱) : ℕ) : ℚ) * (7 / 3 : ℚ) ^ n := by
    have hterm : ∀ S ∈ ℛ, w S ≤ (7 / 3 : ℚ) ^ n := fun S hS ↦ pow_le_pow_right₀ (by norm_num) (by
      rw [card_sdiff_of_subset (mem_powerset.1 (sdiff_subset hS)), card_groundSet]
      exact Nat.sub_le _ _)
    have hsum1 : ∑ S ∈ ℛ, w S ≤ (#ℛ : ℚ) * (7 / 3 : ℚ) ^ n := by
      simpa using Finset.sum_le_sum hterm
    exact hsum1.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hℛ_le) (by positivity))
  rw [← hcard_𝒰𝒱]
  linarith [htotal, hℐ_ub, h𝒰𝒱_ub, hℛ_ub]

end ColexWeightBridge

end Papers.arxiv_2307_03531

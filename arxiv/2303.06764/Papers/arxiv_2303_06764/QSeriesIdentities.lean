module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristina Ballantine, "Combinatorial proofs
   of theorems of Merca on the sum of different parts congruent to $r$ modulo $m$ in all
   partitions of $n$", arXiv:2303.06764v2 (arXiv:2303.06764), https://arxiv.org/abs/2303.06764v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06764.Defs
public import PaperLib.NumberTheory.QSeries.Lebesgue
public import PaperLib.Combinatorics.Overpartition.GeneratingSeries
public import Mathlib.Combinatorics.Enumerative.Partition.GenFun

import Mathlib.Combinatorics.Enumerative.Partition.Glaisher

/-!
# Combinatorial Involutions and $q$-Series Identities for Overpartitions, Gupta, and PED

Formalization under standard Lean axioms of the combinatorial involutions, bijections, and
generating-series identities underlying Section 2 (Corollaries 4.2–4.10) of `arXiv:2303.06764v2`
(`arXiv:2303.06764`).

## Main declarations

- **Ballantine's $\mathcal{PQ}(n)$ involution and part-halving bijection**: `pqFinset`,
  `ballantinePsi`, `ballantinePsi_mem_pqFinset`, `ballantinePsi_involutive`,
  `ballantinePsi_ne_self`, `ballantinePsi_sign_reversing`, `sum_pqFinset_neg_one_pow_eq_zero`,
  `sum_pqFinset_neg_one_pow_zero`, `sum_pqFinset_neg_one_pow`, `distinctsAltSeries`,
  `partitionSeries_mul_distinctsAltSeries`, `distinctsAltSeries_eq_pentagonalSeries`,
  `evenDistinctsEquiv`, `evenDistinctsCount_eq_ite`, `halfDistinctsCount`,
  `halfDistinctsCount_natCast`, and `halfDistinctsCount_eq_extendZero_evenDistinctsCount`.
- **Andrews' overpartition parity-difference identity**:
  `overpartitionParityDiffSeries`,
  `overpartitionParityDiffSeries_eq_distinctsAltSeries_mul_parityDiffSeries`,
  `overpartitionParityDiffSeries_eq_rescale_neg_one_ramanujanPhi`, and
  `partitionSeries_mul_rescale_neg_one_ramanujanPhi`.
- **Odd/even part-splitting bijection and Gupta's even-part parity identity**:
  `paritySplitEquiv`, `partitionSeries_eq_oddsSeries_mul_expand_two`,
  `evenEvenPartPartitionCount` ($p_e(n, 2)$), `oddEvenPartPartitionCount` ($p_o(n, 2)$),
  `parityDiffEvenPartPartitionCount` ($p_e(n, 2) - p_o(n, 2)$), `evenPartParityDiffSeries`,
  `evenPartParityDiffSeries_eq_oddsSeries_mul_expand_parityDiffSeries`,
  `evenPartParityDiffSeries_eq_oddDistinctsSeries`,
  `parityDiffEvenPartPartitionCount_eq_oddDistinctsCount`, and
  `partitionSeries_mul_expand_two_rescale_neg_one_ramanujanPhi`.
- **Andrews' $\mathrm{ped}_{e,o}$ signed-triangular identity and Ballantine–Welch Proposition 4**:
  `evenLengthPedCount` ($\mathrm{ped}_e(n)$), `oddLengthPedCount` ($\mathrm{ped}_o(n)$),
  `parityDiffPedCount` ($\mathrm{ped}_{e,o}(n)$), `pedParityDiffSeries`,
  `pedParityDiffSeries_eq_rescale_oddsSeries_mul_expand_distinctsAltSeries`,
  `pedParityDiffSeries_eq_signedTriangularSeries`, `oddPairs`, `evenOddPairCount`,
  `oddOddPairCount`, `oddPairParityDiffCount`, `oddPairParityDiffSeries`,
  `oddPairParityDiffSeries_eq_oddsSeries_mul_rescale_oddsSeries`,
  `oddPairParityDiffSeries_eq_expand_two_distinctsSeries`,
  `oddPairParityDiffCount_eq_evenDistinctsCount`, and
  `partitionSeries_mul_signedTriangularSeries`.

## Source correspondence

Corresponds to Section 2 ( and the combinatorial decomposition proofs of
, , and ) of
`main.tex` (`arXiv:2303.06764v2`, `arXiv:2303.06764`).

## Formalization Notes

None in the combinatorial bijections or generating-series identities (see
`MercaThetaCorollaries.lean` for the summation-limit and shift notes on Corollaries 4.7(i), 4.9,
and 4.10).
-/

public section

open scoped BigOperators Finset PowerSeries PowerSeries.WithPiTopology

namespace Papers.arxiv_2303_06764

/-! ### Ballantine's $\mathcal{PQ}(n)$ Involution and Part-Halving Bijection -/

/-- Ballantine's finite set $\mathcal{PQ}(n)$ of pairs $(\alpha, \eta)$ of partitions summing to
`n` where $\alpha \vdash k$ ($k \le n$) and $\eta \vdash n - k$ has distinct parts. -/
@[expose] def pqFinset (n : ℕ) : Finset (Σ k : ℕ, k.Partition × (n - k).Partition) :=
  (Finset.range (n + 1)).sigma fun k ↦
    (Finset.univ : Finset k.Partition) ×ˢ Nat.Partition.distincts (n - k)

theorem pqFinset_def (n : ℕ) :
    pqFinset n = (Finset.range (n + 1)).sigma fun k ↦
      (Finset.univ : Finset k.Partition) ×ˢ Nat.Partition.distincts (n - k) :=
  rfl

@[simp, grind =]
theorem mem_pqFinset {n : ℕ} {x : Σ k : ℕ, k.Partition × (n - k).Partition} :
    x ∈ pqFinset n ↔ x.1 ≤ n ∧ x.2.2.parts.Nodup := by
  simp [pqFinset_def, Nat.Partition.distincts]

private theorem pqSigma_ext {n : ℕ}
    {x y : Σ k : ℕ, k.Partition × (n - k).Partition}
    (hk : x.1 = y.1)
    (h1 : (x.2.1.parts : Multiset ℕ) = y.2.1.parts)
    (h2 : (x.2.2.parts : Multiset ℕ) = y.2.2.parts) : x = y := by
  obtain ⟨k₁, α₁, η₁⟩ := x
  obtain ⟨k₂, α₂, η₂⟩ := y
  dsimp at hk h1 h2
  subst hk
  exact congrArg (Sigma.mk k₁) (Prod.ext (Nat.Partition.ext h1) (Nat.Partition.ext h2))

private lemma pos_of_lt_largestPart {k m : ℕ} {α : k.Partition} {η : m.Partition}
    (hlt : η.largestPart < α.largestPart) : 0 < k := by
  by_contra h0
  have hk0 : k = 0 := by omega
  have ha0 : α.largestPart = 0 := Nat.Partition.largestPart_eq_zero_iff.mpr hk0
  omega

private lemma sub_pos_of_largestPart_le {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n)
    {α : k.Partition} {η : (n - k).Partition} (hle : α.largestPart ≤ η.largestPart) :
    0 < n - k := by
  by_contra h0
  have hnk0 : n - k = 0 := by omega
  have hk_pos : 0 < k := by omega
  have ha_pos : 0 < α.largestPart := α.largestPart_pos hk_pos
  have hb_zero : η.largestPart = 0 := Nat.Partition.largestPart_eq_zero_iff.mpr hnk0
  omega

private def psiMoveLeft {n k : ℕ} (hk : k ≤ n) (α : k.Partition) (η : (n - k).Partition)
    (hlt : η.largestPart < α.largestPart) :
    Σ m : ℕ, m.Partition × (n - m).Partition :=
  let a₁ := α.largestPart
  have ha₁_pos : 0 < a₁ := lt_of_le_of_lt (Nat.zero_le _) hlt
  have hk_pos : 0 < k := pos_of_lt_largestPart hlt
  have ha₁_mem : a₁ ∈ α.parts := α.largestPart_mem_parts hk_pos
  have ha₁_le : a₁ ≤ k := α.largestPart_le
  let α' : (k - a₁).Partition :=
    { parts := α.parts.erase a₁
      parts_pos := fun hi ↦ α.parts_pos (Multiset.mem_of_mem_erase hi)
      parts_sum := by
        have h := congrArg Multiset.sum (Multiset.cons_erase ha₁_mem)
        rw [Multiset.sum_cons, α.parts_sum] at h
        omega }
  let η' : (n - (k - a₁)).Partition :=
    { parts := a₁ ::ₘ η.parts
      parts_pos := fun hi ↦ (Multiset.mem_cons.mp hi).elim (fun h ↦ h ▸ ha₁_pos) η.parts_pos
      parts_sum := by
        rw [Multiset.sum_cons, η.parts_sum]
        omega }
  ⟨k - a₁, α', η'⟩

private def psiMoveRight {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) (α : k.Partition)
    (η : (n - k).Partition) (hle : α.largestPart ≤ η.largestPart) :
    Σ m : ℕ, m.Partition × (n - m).Partition :=
  let b₁ := η.largestPart
  have hnk_pos : 0 < n - k := sub_pos_of_largestPart_le hn hk hle
  have hb₁_pos : 0 < b₁ := η.largestPart_pos hnk_pos
  have hb₁_mem : b₁ ∈ η.parts := η.largestPart_mem_parts hnk_pos
  have hb₁_le : b₁ ≤ n - k := η.largestPart_le
  let α' : (k + b₁).Partition :=
    { parts := b₁ ::ₘ α.parts
      parts_pos := fun hi ↦ (Multiset.mem_cons.mp hi).elim (fun h ↦ h ▸ hb₁_pos) α.parts_pos
      parts_sum := by
        rw [Multiset.sum_cons, α.parts_sum, add_comm] }
  let η' : (n - (k + b₁)).Partition :=
    { parts := η.parts.erase b₁
      parts_pos := fun hi ↦ η.parts_pos (Multiset.mem_of_mem_erase hi)
      parts_sum := by
        have h := congrArg Multiset.sum (Multiset.cons_erase hb₁_mem)
        rw [Multiset.sum_cons, η.parts_sum] at h
        omega }
  ⟨k + b₁, α', η'⟩

/-- Ballantine's largest-part involution $\psi$ on $\mathcal{PQ}(n)$ for $n \ge 1$, moving the
overall largest part between $\alpha$ and $\eta$. -/
def ballantinePsi (n : ℕ)
    (x : Σ k : ℕ, k.Partition × (n - k).Partition) :
    Σ k : ℕ, k.Partition × (n - k).Partition :=
  if h : 1 ≤ n ∧ x.1 ≤ n then
    if hlt : x.2.2.largestPart < x.2.1.largestPart then
      psiMoveLeft h.2 x.2.1 x.2.2 hlt
    else
      psiMoveRight h.1 h.2 x.2.1 x.2.2 (not_lt.mp hlt)
  else
    x

private theorem psiMoveLeft_largestPart {n k : ℕ} (hk : k ≤ n) (α : k.Partition)
    (η : (n - k).Partition) (hlt : η.largestPart < α.largestPart) :
    (psiMoveLeft hk α η hlt).2.1.largestPart ≤ (psiMoveLeft hk α η hlt).2.2.largestPart := by
  have ha₁_pos : 0 < α.largestPart := lt_of_le_of_lt (Nat.zero_le _) hlt
  have hη' : (psiMoveLeft hk α η hlt).2.2.largestPart = α.largestPart := by
    dsimp [psiMoveLeft]
    rw [Nat.Partition.largestPart_eq_iff ha₁_pos]
    refine ⟨Multiset.mem_cons_self _ _, fun b hb ↦ ?_⟩
    rcases Multiset.mem_cons.mp hb with rfl | hb
    · exact le_rfl
    · exact (η.le_largestPart_of_mem hb).trans hlt.le
  rw [hη']
  rcases Nat.eq_zero_or_pos (k - α.largestPart) with hk0 | hkpos
  · dsimp [psiMoveLeft]
    rw [Nat.Partition.largestPart_eq_zero_iff.mpr hk0]
    exact Nat.zero_le _
  · exact α.le_largestPart_of_mem
      (Multiset.mem_of_mem_erase ((psiMoveLeft hk α η hlt).2.1.largestPart_mem_parts hkpos))

private theorem psiMoveRight_largestPart {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) (α : k.Partition)
    (η : (n - k).Partition) (hle : α.largestPart ≤ η.largestPart) (hnodup : η.parts.Nodup) :
    (psiMoveRight hn hk α η hle).2.2.largestPart <
      (psiMoveRight hn hk α η hle).2.1.largestPart := by
  have hnk_pos : 0 < n - k := sub_pos_of_largestPart_le hn hk hle
  have hb₁_pos : 0 < η.largestPart := η.largestPart_pos hnk_pos
  have hα' : (psiMoveRight hn hk α η hle).2.1.largestPart = η.largestPart := by
    dsimp [psiMoveRight]
    rw [Nat.Partition.largestPart_eq_iff hb₁_pos]
    refine ⟨Multiset.mem_cons_self _ _, fun a ha ↦ ?_⟩
    rcases Multiset.mem_cons.mp ha with rfl | ha
    · exact le_rfl
    · exact (α.le_largestPart_of_mem ha).trans hle
  rw [hα']
  rcases Nat.eq_zero_or_pos (n - (k + η.largestPart)) with hnk0 | hnkpos
  · dsimp [psiMoveRight]
    rw [Nat.Partition.largestPart_eq_zero_iff.mpr hnk0]
    exact hb₁_pos
  · have hmem : (psiMoveRight hn hk α η hle).2.2.largestPart ∈ η.parts.erase η.largestPart :=
      (psiMoveRight hn hk α η hle).2.2.largestPart_mem_parts hnkpos
    have hle' : (psiMoveRight hn hk α η hle).2.2.largestPart ≤ η.largestPart :=
      η.le_largestPart_of_mem (Multiset.mem_of_mem_erase hmem)
    have hne : (psiMoveRight hn hk α η hle).2.2.largestPart ≠ η.largestPart := fun heq ↦
      Multiset.Nodup.notMem_erase hnodup (heq ▸ hmem)
    omega

/-- Ballantine's map `ballantinePsi n` preserves membership in $\mathcal{PQ}(n)$ for $n \ge 1$. -/
theorem ballantinePsi_mem_pqFinset {n : ℕ} (hn : 1 ≤ n)
    {x : Σ k : ℕ, k.Partition × (n - k).Partition} (hx : x ∈ pqFinset n) :
    ballantinePsi n x ∈ pqFinset n := by
  obtain ⟨hk, hnodup⟩ := mem_pqFinset.mp hx
  rw [ballantinePsi, dite_eq_left ⟨hn, hk⟩]
  split_ifs with hlt
  · rw [mem_pqFinset]
    refine ⟨by dsimp [psiMoveLeft]; omega, ?_⟩
    dsimp [psiMoveLeft]
    exact Multiset.nodup_cons.mpr
      ⟨fun ha ↦ absurd (x.2.2.le_largestPart_of_mem ha) (not_le.mpr hlt), hnodup⟩
  · rw [mem_pqFinset]
    have hb₁_le : x.2.2.largestPart ≤ n - x.1 := x.2.2.largestPart_le
    refine ⟨by dsimp [psiMoveRight]; omega, ?_⟩
    dsimp [psiMoveRight]
    exact hnodup.erase _

/-- Ballantine's map `ballantinePsi n` is an involution on $\mathcal{PQ}(n)$ for $n \ge 1$. -/
theorem ballantinePsi_involutive {n : ℕ} (hn : 1 ≤ n)
    {x : Σ k : ℕ, k.Partition × (n - k).Partition} (hx : x ∈ pqFinset n) :
    ballantinePsi n (ballantinePsi n x) = x := by
  obtain ⟨hk, hnodup⟩ := mem_pqFinset.mp hx
  nth_rw 2 [ballantinePsi]
  rw [dite_eq_left ⟨hn, hk⟩]
  split_ifs with hlt
  · set y := psiMoveLeft hk x.2.1 x.2.2 hlt
    have hy_le : y.1 ≤ n := by dsimp [y, psiMoveLeft]; omega
    have hlt' := psiMoveLeft_largestPart hk x.2.1 x.2.2 hlt
    have hcmp : ¬ y.2.2.largestPart < y.2.1.largestPart := not_lt.mpr hlt'
    rw [ballantinePsi, dite_eq_left ⟨hn, hy_le⟩, dite_eq_right hcmp]
    have ha₁_pos : 0 < x.2.1.largestPart := lt_of_le_of_lt (Nat.zero_le _) hlt
    have hk_pos : 0 < x.1 := pos_of_lt_largestPart hlt
    have ha₁_mem : x.2.1.largestPart ∈ x.2.1.parts := x.2.1.largestPart_mem_parts hk_pos
    have ha₁_le : x.2.1.largestPart ≤ x.1 := x.2.1.largestPart_le
    have hy_eta : y.2.2.largestPart = x.2.1.largestPart := by
      dsimp [y, psiMoveLeft]
      rw [Nat.Partition.largestPart_eq_iff ha₁_pos]
      refine ⟨Multiset.mem_cons_self _ _, fun b hb ↦ ?_⟩
      rcases Multiset.mem_cons.mp hb with rfl | hb
      · exact le_rfl
      · exact (x.2.2.le_largestPart_of_mem hb).trans hlt.le
    refine pqSigma_ext ?_ ?_ ?_
    · dsimp [psiMoveRight]
      rw [hy_eta]
      dsimp [y, psiMoveLeft]
      omega
    · dsimp [psiMoveRight]
      rw [hy_eta]
      dsimp [y, psiMoveLeft]
      exact Multiset.cons_erase ha₁_mem
    · dsimp [psiMoveRight]
      rw [hy_eta]
      dsimp [y, psiMoveLeft]
      exact Multiset.erase_cons_head _ _
  · set y := psiMoveRight hn hk x.2.1 x.2.2 (not_lt.mp hlt)
    have hnk_pos : 0 < n - x.1 := sub_pos_of_largestPart_le hn hk (not_lt.mp hlt)
    have hb₁_pos : 0 < x.2.2.largestPart := x.2.2.largestPart_pos hnk_pos
    have hb₁_mem : x.2.2.largestPart ∈ x.2.2.parts := x.2.2.largestPart_mem_parts hnk_pos
    have hb₁_le : x.2.2.largestPart ≤ n - x.1 := x.2.2.largestPart_le
    have hy_le : y.1 ≤ n := by dsimp [y, psiMoveRight]; omega
    have hcmp : y.2.2.largestPart < y.2.1.largestPart :=
      psiMoveRight_largestPart hn hk x.2.1 x.2.2 (not_lt.mp hlt) hnodup
    rw [ballantinePsi, dite_eq_left ⟨hn, hy_le⟩, dite_eq_left hcmp]
    have hy_alpha : y.2.1.largestPart = x.2.2.largestPart := by
      dsimp [y, psiMoveRight]
      rw [Nat.Partition.largestPart_eq_iff hb₁_pos]
      refine ⟨Multiset.mem_cons_self _ _, fun a ha ↦ ?_⟩
      rcases Multiset.mem_cons.mp ha with rfl | ha
      · exact le_rfl
      · exact (x.2.1.le_largestPart_of_mem ha).trans (not_lt.mp hlt)
    refine pqSigma_ext ?_ ?_ ?_
    · dsimp [psiMoveLeft]
      rw [hy_alpha]
      dsimp [y, psiMoveRight]
      omega
    · dsimp [psiMoveLeft]
      rw [hy_alpha]
      dsimp [y, psiMoveRight]
      exact Multiset.erase_cons_head _ _
    · dsimp [psiMoveLeft]
      rw [hy_alpha]
      dsimp [y, psiMoveRight]
      exact Multiset.cons_erase hb₁_mem

/-- Ballantine's involution `ballantinePsi n` has no fixed points on $\mathcal{PQ}(n)$ for
$n \ge 1$. -/
theorem ballantinePsi_ne_self {n : ℕ} (hn : 1 ≤ n)
    {x : Σ k : ℕ, k.Partition × (n - k).Partition} (hx : x ∈ pqFinset n) :
    ballantinePsi n x ≠ x := by
  obtain ⟨hk, _⟩ := mem_pqFinset.mp hx
  rw [ballantinePsi, dite_eq_left ⟨hn, hk⟩]
  split_ifs with hlt
  · have ha₁_pos : 0 < x.2.1.largestPart := lt_of_le_of_lt (Nat.zero_le _) hlt
    have hk_pos : 0 < x.1 := pos_of_lt_largestPart hlt
    have ha₁_le : x.2.1.largestPart ≤ x.1 := x.2.1.largestPart_le
    exact ne_of_apply_ne Sigma.fst (by dsimp [psiMoveLeft]; omega)
  · have hnk_pos : 0 < n - x.1 := sub_pos_of_largestPart_le hn hk (not_lt.mp hlt)
    have hb₁_pos : 0 < x.2.2.largestPart := x.2.2.largestPart_pos hnk_pos
    exact ne_of_apply_ne Sigma.fst (by dsimp [psiMoveRight]; omega)

/-- Ballantine's involution `ballantinePsi n` reverses the sign $(-1)^{\ell(\eta)}$ on
$\mathcal{PQ}(n)$ for $n \ge 1$. -/
theorem ballantinePsi_sign_reversing {n : ℕ} (hn : 1 ≤ n)
    {x : Σ k : ℕ, k.Partition × (n - k).Partition} (hx : x ∈ pqFinset n) :
    (-1 : ℤ) ^ (ballantinePsi n x).2.2.parts.card = -((-1 : ℤ) ^ x.2.2.parts.card) := by
  obtain ⟨hk, _⟩ := mem_pqFinset.mp hx
  rw [ballantinePsi, dite_eq_left ⟨hn, hk⟩]
  by_cases hlt : x.2.2.largestPart < x.2.1.largestPart
  · rw [dite_eq_left hlt]
    dsimp [psiMoveLeft]
    rw [Multiset.card_cons, pow_succ]
    ring
  · rw [dite_eq_right hlt]
    dsimp [psiMoveRight]
    have hnk_pos : 0 < n - x.1 := sub_pos_of_largestPart_le hn hk (not_lt.mp hlt)
    have hb₁_mem : x.2.2.largestPart ∈ x.2.2.parts := x.2.2.largestPart_mem_parts hnk_pos
    have hcard : (x.2.2.parts.erase x.2.2.largestPart).card + 1 = x.2.2.parts.card :=
      Multiset.card_erase_add_one hb₁_mem
    rw [← hcard, pow_succ]
    ring

/-- Cancellation on $\mathcal{PQ}(n)$ for $n \ge 1$ via Ballantine's sign-reversing involution
$\psi$. -/
theorem sum_pqFinset_neg_one_pow_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    ∑ x ∈ pqFinset n, (-1 : ℤ) ^ x.2.2.parts.card = 0 :=
  Finset.sum_eq_zero_of_fixedPointFree_signReversing (pqFinset n)
    (fun x ↦ (-1 : ℤ) ^ x.2.2.parts.card) (ballantinePsi n)
    (fun _ hx ↦ ballantinePsi_mem_pqFinset hn hx)
    (fun _ hx ↦ ballantinePsi_involutive hn hx)
    (fun _ hx ↦ ballantinePsi_ne_self hn hx)
    (fun _ hx ↦ ballantinePsi_sign_reversing hn hx)

/-- Evaluation of the signed sum on $\mathcal{PQ}(0) = \{(\emptyset, \emptyset)\}$. -/
@[simp]
theorem sum_pqFinset_neg_one_pow_zero :
    ∑ x ∈ pqFinset 0, (-1 : ℤ) ^ x.2.2.parts.card = 1 := by
  have huniv : pqFinset 0 = {⟨0, (default, default)⟩} := by
    ext x
    rw [mem_pqFinset, Finset.mem_singleton]
    constructor
    · rcases x with ⟨k, α, η⟩
      rintro ⟨hk, _⟩
      dsimp at hk
      obtain rfl : k = 0 := Nat.le_zero.mp hk
      change (0 : ℕ).Partition at η
      exact pqSigma_ext rfl
        (congrArg Nat.Partition.parts (Subsingleton.elim α default))
        (congrArg Nat.Partition.parts (Subsingleton.elim η default))
    · rintro rfl
      simp
  rw [huniv, Finset.sum_singleton]
  simp

/-- Combined evaluation
$\sum_{(\alpha, \eta) \in \mathcal{PQ}(n)} (-1)^{\ell(\eta)} = \mathbf{1}_{n = 0}$. -/
theorem sum_pqFinset_neg_one_pow (n : ℕ) :
    ∑ x ∈ pqFinset n, (-1 : ℤ) ^ x.2.2.parts.card = if n = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [ite_eq_right hn.ne']
    exact sum_pqFinset_neg_one_pow_eq_zero hn

private theorem even_sum_of_forall_even {s : Multiset ℕ} (h : ∀ a ∈ s, Even a) : Even s.sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.sum_cons]
    exact (h a (Multiset.mem_cons_self a s)).add
      (ih fun b hb ↦ h b (Multiset.mem_cons_of_mem hb))

private theorem map_two_mul_div_two {s : Multiset ℕ} (h : ∀ a ∈ s, Even a) :
    (s.map (· / 2)).map (2 * ·) = s := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id s]
  refine Multiset.map_congr rfl fun a ha ↦ ?_
  obtain ⟨m, rfl⟩ := h a ha
  dsimp
  omega

private theorem sum_map_div_two {s : Multiset ℕ} (h : ∀ a ∈ s, Even a) :
    (s.map (· / 2)).sum = s.sum / 2 := by
  have hsum : (Multiset.map (fun i ↦ 2 * i) (s.map (· / 2))).sum =
      2 * (Multiset.map (fun i ↦ i) (s.map (· / 2))).sum := Multiset.sum_map_mul_left
  rw [Multiset.map_id', map_two_mul_div_two h] at hsum
  omega

/-- Explicit part-halving equivalence between partitions of `n` into distinct even parts and
partitions of `n / 2` into distinct parts when `n` is even. -/
def evenDistinctsEquiv (n : ℕ) :
    {p // p ∈ evenDistincts n} ≃
      {q : Nat.Partition (n / 2) // Even n ∧ q ∈ Nat.Partition.distincts (n / 2)} where
  toFun x :=
    have hx := mem_evenDistincts.mp x.2
    have hn : Even n := x.1.parts_sum ▸ even_sum_of_forall_even hx.2
    ⟨{ parts := x.1.parts.map (· / 2)
       parts_pos := fun hb ↦ by
         obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
         have hapos := x.1.parts_pos ha
         obtain ⟨m, rfl⟩ := hx.2 a ha
         omega
       parts_sum := by
         rw [sum_map_div_two hx.2, x.1.parts_sum] },
     ⟨hn, by
       simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
       refine hx.1.map_on fun a ha b hb hab ↦ ?_
       obtain ⟨m₁, rfl⟩ := hx.2 a ha
       obtain ⟨m₂, rfl⟩ := hx.2 b hb
       omega⟩⟩
  invFun y :=
    ⟨{ parts := y.1.parts.map (2 * ·)
       parts_pos := fun ha ↦ by
         obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
         have := y.1.parts_pos hb
         omega
       parts_sum := by
         have hsum : (Multiset.map (fun i ↦ 2 * i) y.1.parts).sum =
             2 * (Multiset.map (fun i ↦ i) y.1.parts).sum := Multiset.sum_map_mul_left
         rw [Multiset.map_id', y.1.parts_sum] at hsum
         rw [hsum]
         obtain ⟨m, hm⟩ := y.2.1
         omega },
     by
       rw [mem_evenDistincts]
       have hnodup : y.1.parts.Nodup := by
         simpa [Nat.Partition.distincts] using y.2.2
       refine ⟨hnodup.map fun a b h ↦ by omega, fun a ha ↦ ?_⟩
       obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp ha
       exact even_two_mul b⟩
  left_inv x := by
    have hx := mem_evenDistincts.mp x.2
    exact Subtype.ext (Nat.Partition.ext (map_two_mul_div_two hx.2))
  right_inv y := by
    refine Subtype.ext (Nat.Partition.ext ?_)
    dsimp
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id y.1.parts]
    refine Multiset.map_congr rfl fun b _ ↦ ?_
    dsimp
    omega

/-- Part-halving identity $q_{\mathrm{even}}(n) = \mathbf{1}_{2 \mid n}\, q(n / 2)$. -/
theorem evenDistinctsCount_eq_ite (n : ℕ) :
    evenDistinctsCount n = if Even n then distinctsCount (n / 2) else 0 := by
  rw [evenDistinctsCount_def, distinctsCount_def, ← Fintype.card_coe,
    Fintype.card_congr (evenDistinctsEquiv n)]
  split_ifs with hn
  · rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ and_iff_right hn)
  · have hempty : IsEmpty {q : Nat.Partition (n / 2) //
        Even n ∧ q ∈ Nat.Partition.distincts (n / 2)} :=
      ⟨fun x ↦ hn x.2.1⟩
    exact Fintype.card_eq_zero

/-- Half-argument distinct-partition count $q(z / 2)$ for $z \in \mathbb{Z}$, returning
`(distinctsCount (z / 2).toNat : ℤ)` when $z \ge 0$ is even and `0` otherwise. -/
@[expose] def halfDistinctsCount (z : ℤ) : ℤ :=
  if 0 ≤ z ∧ (2 : ℤ) ∣ z then (distinctsCount (z / 2).toNat : ℤ) else 0

theorem halfDistinctsCount_def (z : ℤ) :
    halfDistinctsCount z =
      if 0 ≤ z ∧ (2 : ℤ) ∣ z then (distinctsCount (z / 2).toNat : ℤ) else 0 :=
  rfl

@[simp]
theorem halfDistinctsCount_zero : halfDistinctsCount 0 = 1 := by
  simp [halfDistinctsCount_def]

@[simp]
theorem halfDistinctsCount_neg {z : ℤ} (hz : z < 0) : halfDistinctsCount z = 0 := by
  rw [halfDistinctsCount_def, ite_eq_right (fun h ↦ absurd h.1 (not_le.mpr hz))]

@[simp]
theorem halfDistinctsCount_two_mul (n : ℕ) :
    halfDistinctsCount (2 * (n : ℤ)) = (distinctsCount n : ℤ) := by
  rw [halfDistinctsCount_def, ite_eq_left ⟨by omega, dvd_mul_right 2 (n : ℤ)⟩]
  congr 2
  omega

@[simp]
theorem halfDistinctsCount_two_mul_add_one (n : ℕ) :
    halfDistinctsCount (2 * (n : ℤ) + 1) = 0 := by
  rw [halfDistinctsCount_def, ite_eq_right (fun h ↦ by omega)]

/-- On natural numbers, `halfDistinctsCount (n : ℤ)` agrees with `evenDistinctsCount n`. -/
theorem halfDistinctsCount_natCast (n : ℕ) :
    halfDistinctsCount (n : ℤ) = (evenDistinctsCount n : ℤ) := by
  rw [evenDistinctsCount_eq_ite]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hev : Even (2 * m) := even_two_mul m
    rw [ite_eq_left hev, Nat.mul_div_cancel_left m Nat.two_pos, Nat.cast_mul, Nat.cast_ofNat,
      halfDistinctsCount_two_mul]
  · have hodd : ¬ Even (2 * m + 1) := by simp
    rw [ite_eq_right hodd, Nat.cast_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      halfDistinctsCount_two_mul_add_one]

/-- `halfDistinctsCount` equals the zero-extension `Int.extendZero` of `evenDistinctsCount`. -/
theorem halfDistinctsCount_eq_extendZero_evenDistinctsCount (z : ℤ) :
    halfDistinctsCount z = Int.extendZero (fun k ↦ (evenDistinctsCount k : ℤ)) z := by
  rcases le_or_gt 0 z with hz | hz
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hz
    rw [Int.extendZero_of_nonneg _ (Int.natCast_nonneg n), Int.toNat_natCast,
      halfDistinctsCount_natCast]
  · rw [halfDistinctsCount_neg hz, Int.extendZero_of_neg _ hz]

/-! ### Formal $q$-Series Identities -/

/-- Ordinary generating series $\sum_{n = 0}^{\infty} p_{e,o}(n) X^n \in R\llbracket X \rrbracket$
of the partition length-parity difference $p_{e,o}(n) = p_e(n) - p_o(n)$. -/
@[expose] noncomputable def parityDiffSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (parityDiffPartitionCount n : R)

theorem parityDiffSeries_def (R : Type*) [CommRing R] :
    parityDiffSeries R = PowerSeries.mk fun n ↦ (parityDiffPartitionCount n : R) :=
  rfl

@[simp, grind =]
theorem coeff_parityDiffSeries (R : Type*) [CommRing R] (n : ℕ) :
    (parityDiffSeries R).coeff n = (parityDiffPartitionCount n : R) :=
  PowerSeries.coeff_mk n _

@[simp]
theorem constantCoeff_parityDiffSeries (R : Type*) [CommRing R] :
    (parityDiffSeries R).constantCoeff = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_parityDiffSeries,
    parityDiffPartitionCount_zero, Int.cast_one]

@[simp]
theorem map_parityDiffSeries {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (parityDiffSeries R) = parityDiffSeries S :=
  PowerSeries.ext fun _ ↦ by simp

/-- Identification of `parityDiffSeries R` with `Nat.Partition.genFun` at weight `(-1)^c`. -/
theorem parityDiffSeries_eq_genFun (R : Type*) [CommRing R] :
    parityDiffSeries R = Nat.Partition.genFun fun _ c ↦ (-1 : R) ^ c := by
  ext n
  rw [coeff_parityDiffSeries, Nat.Partition.coeff_genFun,
    parityDiffPartitionCount_eq_sum_neg_one_pow, Int.cast_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finsupp.prod]
  simp [Finset.prod_pow_eq_pow_sum]

/-- Generating-series reciprocity $\sum_{n \ge 0} p_{e,o}(n) X^n \cdot \sum_{n \ge 0} q(n) X^n = 1$
over any commutative ring `R`. -/
theorem parityDiffSeries_mul_distinctsSeries (R : Type*) [CommRing R] :
    parityDiffSeries R * Nat.Partition.distinctsSeries R = 1 := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have hterm : ∀ i j : ℕ,
      ((-1 : R) ^ (j + 1)) • (PowerSeries.X : R⟦X⟧) ^ ((i + 1) * (j + 1)) =
        (-(PowerSeries.X : R⟦X⟧) ^ (i + 1)) ^ (j + 1) := fun i j ↦ by
    rw [PowerSeries.smul_eq_C_mul, pow_mul, map_pow, map_neg, map_one, ← neg_pow]
  have h1 : HasProd (fun i : ℕ ↦ ∑' j : ℕ, (-(PowerSeries.X : R⟦X⟧) ^ (i + 1)) ^ j)
      (parityDiffSeries R) := by
    rw [parityDiffSeries_eq_genFun]
    refine (Nat.Partition.hasProd_genFun fun _ c ↦ (-1 : R) ^ c).congr_fun fun i ↦ ?_
    have hsum : Summable fun j : ℕ ↦ (-(PowerSeries.X : R⟦X⟧) ^ (i + 1)) ^ j := by
      rw [← summable_nat_add_iff 1]
      exact (Nat.Partition.summable_genFun_term (fun _ c ↦ (-1 : R) ^ c) i).congr
        fun j ↦ hterm i j
    rw [hsum.tsum_eq_zero_add, pow_zero]
    congr 1
    exact tsum_congr fun j ↦ (hterm i j).symm
  have h2 : HasProd (fun i : ℕ ↦ (1 - (-(PowerSeries.X : R⟦X⟧) ^ (i + 1))))
      (Nat.Partition.distinctsSeries R) :=
    (Nat.Partition.hasProd_distinctsSeries R).congr_fun fun i ↦ by rw [sub_neg_eq_add]
  have hmul := h1.mul h2
  have hunit : (fun i : ℕ ↦
      (∑' j : ℕ, (-(PowerSeries.X : R⟦X⟧) ^ (i + 1)) ^ j) *
        (1 - (-(PowerSeries.X : R⟦X⟧) ^ (i + 1)))) = fun _ ↦ (1 : R⟦X⟧) := by
    ext1 i
    exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
  rw [hunit] at hmul
  exact hmul.unique hasProd_one

/-- Generating-series reciprocity between odd-part partitions and alternating distinct-odd-part
partitions over any commutative ring `R`. -/
theorem oddsSeries_mul_rescale_neg_one_oddDistinctsSeries (R : Type*) [CommRing R] :
    Nat.Partition.oddsSeries R * PowerSeries.rescale (-1) (Nat.Partition.oddDistinctsSeries R) =
      1 := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have hr : HasProd (fun i : ℕ ↦
      if ¬ Even (i + 1) then ∑' j : ℕ, (PowerSeries.X : R⟦X⟧) ^ ((i + 1) * j) else 1)
      (Nat.Partition.oddsSeries R) := by
    simpa only [Nat.Partition.odds, Nat.Partition.oddsSeries_def] using
      Nat.Partition.hasProd_powerSeriesMk_card_restricted R (¬ Even ·)
  have hinj : Function.Injective (fun n : ℕ ↦ 2 * n) := fun a b h ↦ by dsimp at h; omega
  have h1 : HasProd (fun n : ℕ ↦ ∑' j : ℕ, ((PowerSeries.X : R⟦X⟧) ^ (2 * n + 1)) ^ j)
      (Nat.Partition.oddsSeries R) := by
    refine ((hinj.hasProd_iff fun i hi ↦ ?_).mpr hr).congr_fun fun n ↦ ?_
    · have hnot : ¬ Even i := fun ⟨k, hk⟩ ↦ hi ⟨k, by dsimp; omega⟩
      obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hnot
      have hev : Even (2 * k + 1 + 1) := ⟨k + 1, by ring⟩
      simp [hev]
    · simp [pow_mul]
  have hmul := h1.mul (Nat.Partition.hasProd_one_sub_X_pow_odd R)
  have hunit : (fun n : ℕ ↦
      (∑' j : ℕ, ((PowerSeries.X : R⟦X⟧) ^ (2 * n + 1)) ^ j) *
        (1 - (PowerSeries.X : R⟦X⟧) ^ (2 * n + 1))) = fun _ ↦ (1 : R⟦X⟧) := by
    ext1 n
    exact PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (by simp)
  rw [hunit] at hmul
  exact hmul.unique hasProd_one

/-- Equality $p_{e,o}(n) = (-1)^n q_{\mathrm{odd}}(n)$ in generating-series form over any
commutative ring `R`. -/
theorem parityDiffSeries_eq_rescale_neg_one_oddDistinctsSeries (R : Type*) [CommRing R] :
    parityDiffSeries R = PowerSeries.rescale (-1) (Nat.Partition.oddDistinctsSeries R) := by
  calc parityDiffSeries R
      = parityDiffSeries R * (Nat.Partition.distinctsSeries R *
          PowerSeries.rescale (-1) (Nat.Partition.oddDistinctsSeries R)) := by
          rw [← Nat.Partition.oddsSeries_eq_distinctsSeries,
            oddsSeries_mul_rescale_neg_one_oddDistinctsSeries, mul_one]
    _ = (parityDiffSeries R * Nat.Partition.distinctsSeries R) *
          PowerSeries.rescale (-1) (Nat.Partition.oddDistinctsSeries R) := by ring
    _ = PowerSeries.rescale (-1) (Nat.Partition.oddDistinctsSeries R) := by
          rw [parityDiffSeries_mul_distinctsSeries, one_mul]

/-- Alternating distinct-part generating series
$\sum_{n = 0}^{\infty} \left(\sum_{\eta \in \mathcal{Q}(n)} (-1)^{\ell(\eta)}\right) X^n \in
R\llbracket X \rrbracket$. -/
@[expose] noncomputable def distinctsAltSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ∑ η ∈ Nat.Partition.distincts n, (-1 : R) ^ η.parts.card

theorem distinctsAltSeries_def (R : Type*) [CommRing R] :
    distinctsAltSeries R =
      PowerSeries.mk fun n ↦ ∑ η ∈ Nat.Partition.distincts n, (-1 : R) ^ η.parts.card :=
  rfl

@[simp, grind =]
theorem coeff_distinctsAltSeries (R : Type*) [CommRing R] (n : ℕ) :
    (distinctsAltSeries R).coeff n =
      ∑ η ∈ Nat.Partition.distincts n, (-1 : R) ^ η.parts.card :=
  PowerSeries.coeff_mk n _

/-- Generating-series reciprocity
$\sum_{n \ge 0} p(n) X^n \cdot \sum_{n \ge 0} \left(\sum_{\eta \in \mathcal{Q}(n)}
(-1)^{\ell(\eta)}\right) X^n = 1$ via Ballantine's involution $\psi$ on $\mathcal{PQ}(n)$. -/
theorem partitionSeries_mul_distinctsAltSeries (R : Type*) [CommRing R] :
    Nat.Partition.partitionSeries R * distinctsAltSeries R = 1 := by
  ext n
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one]
  have hsum : (∑ x ∈ Finset.antidiagonal n,
      (Nat.Partition.partitionSeries R).coeff x.1 * (distinctsAltSeries R).coeff x.2) =
      ((∑ x ∈ pqFinset n, (-1 : ℤ) ^ x.2.2.parts.card : ℤ) : R) := by
    rw [pqFinset_def, Finset.sum_sigma]
    simp_rw [Finset.sum_product, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [distinctsAltSeries]
  rw [hsum, sum_pqFinset_neg_one_pow]
  split_ifs <;> simp

/-- Identification of `distinctsAltSeries R` with `PowerSeries.pentagonalSeries R` via
Ballantine's involution $\psi$. -/
theorem distinctsAltSeries_eq_pentagonalSeries (R : Type*) [CommRing R] :
    distinctsAltSeries R = PowerSeries.pentagonalSeries R := by
  calc distinctsAltSeries R
      = (PowerSeries.pentagonalSeries R * Nat.Partition.partitionSeries R) *
          distinctsAltSeries R := by
          rw [Nat.Partition.pentagonalSeries_mul_partitionSeries, one_mul]
    _ = PowerSeries.pentagonalSeries R *
          (Nat.Partition.partitionSeries R * distinctsAltSeries R) := by ring
    _ = PowerSeries.pentagonalSeries R := by
          rw [partitionSeries_mul_distinctsAltSeries, mul_one]

/-! ### Andrews' Overpartition Identity  -/

/-- Ordinary generating series
$\sum_{n = 0}^{\infty} \overline{p}_{e,o}(n) X^n \in R\llbracket X \rrbracket$ of the
overpartition length-parity difference $\overline{p}_{e,o}(n) = \overline{p}_e(n) -
\overline{p}_o(n)$. -/
@[expose] noncomputable def overpartitionParityDiffSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (parityDiffOverpartitionCount n : R)

theorem overpartitionParityDiffSeries_def (R : Type*) [CommRing R] :
    overpartitionParityDiffSeries R =
      PowerSeries.mk fun n ↦ (parityDiffOverpartitionCount n : R) :=
  rfl

@[simp, grind =]
theorem coeff_overpartitionParityDiffSeries (R : Type*) [CommRing R] (n : ℕ) :
    (overpartitionParityDiffSeries R).coeff n = (parityDiffOverpartitionCount n : R) :=
  PowerSeries.coeff_mk n _

/-- Combinatorial decomposition of $\overline{p}_{e,o}(n)$ into overlined distinct parts
$\overline{\beta}$ and non-overlined unrestricted parts $\widetilde{\beta}$ via
`Nat.Partition.overpartitionsEquiv`. -/
theorem parityDiffOverpartitionCount_eq_sum_antidiagonal (n : ℕ) :
    parityDiffOverpartitionCount n =
      ∑ x ∈ Finset.antidiagonal n,
        (∑ η ∈ Nat.Partition.distincts x.1, (-1 : ℤ) ^ η.parts.card) *
          parityDiffPartitionCount x.2 := by
  rw [parityDiffOverpartitionCount_eq_sum_neg_one_pow,
    ← Finset.sum_coe_sort (Nat.Partition.overpartitions n),
    ← Equiv.sum_comp (Nat.Partition.overpartitionsEquiv n).symm]
  have hcard : ∀ y : Σ k : Fin (n + 1),
      {p // p ∈ Nat.Partition.distincts k.1} × (n - k.1).Partition,
      (-1 : ℤ) ^ (((Nat.Partition.overpartitionsEquiv n).symm y).1.1.parts.card) =
        (-1 : ℤ) ^ y.2.1.1.parts.card * (-1 : ℤ) ^ y.2.2.parts.card := fun y ↦ by
    rw [Nat.Partition.overpartitionsEquiv_symm_apply_fst_parts, Multiset.card_add, pow_add]
  simp_rw [hcard]
  rw [Fintype.sum_sigma]
  have hprod : ∀ k : Fin (n + 1),
      (∑ x : {p // p ∈ Nat.Partition.distincts k.1} × (n - k.1).Partition,
        (-1 : ℤ) ^ x.1.1.parts.card * (-1 : ℤ) ^ x.2.parts.card) =
      (∑ η ∈ Nat.Partition.distincts k.1, (-1 : ℤ) ^ η.parts.card) *
        parityDiffPartitionCount (n - k.1) := fun k ↦ by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul,
      ← Finset.sum_coe_sort (Nat.Partition.distincts k.1),
      ← parityDiffPartitionCount_eq_sum_neg_one_pow]
  simp_rw [hprod]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦
      (∑ η ∈ Nat.Partition.distincts k, (-1 : ℤ) ^ η.parts.card) *
        parityDiffPartitionCount (n - k)),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
      (∑ η ∈ Nat.Partition.distincts a, (-1 : ℤ) ^ η.parts.card) *
        parityDiffPartitionCount b)]

/-- Generating-series factorization `overpartitionParityDiffSeries R =
distinctsAltSeries R * parityDiffSeries R` from decomposing an overpartition into overlined
distinct parts and non-overlined parts. -/
theorem overpartitionParityDiffSeries_eq_distinctsAltSeries_mul_parityDiffSeries
    (R : Type*) [CommRing R] :
    overpartitionParityDiffSeries R = distinctsAltSeries R * parityDiffSeries R := by
  ext n
  rw [coeff_overpartitionParityDiffSeries, PowerSeries.coeff_mul,
    parityDiffOverpartitionCount_eq_sum_antidiagonal, Int.cast_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [coeff_distinctsAltSeries, coeff_parityDiffSeries, Int.cast_mul, Int.cast_sum]
  simp

/-- **Andrews' overpartition parity-difference identity**:
$\sum_{n = 0}^\infty \overline{p}_{e,o}(n) X^n = \varphi(-X) =
\sum_{k \in \mathbb{Z}} (-1)^k X^{k^2}$. -/
theorem overpartitionParityDiffSeries_eq_rescale_neg_one_ramanujanPhi (R : Type*) [CommRing R] :
    overpartitionParityDiffSeries R = PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi R) := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  rw [overpartitionParityDiffSeries_eq_distinctsAltSeries_mul_parityDiffSeries, mul_comm,
    PowerSeries.rescale_neg_one_ramanujanPhi_eq_tprod, sq, mul_assoc,
    PowerSeries.tprod_one_sub_odd_mul_expand_two,
    (Nat.Partition.hasProd_one_sub_X_pow_odd R).tprod_eq,
    ← parityDiffSeries_eq_rescale_neg_one_oddDistinctsSeries,
    distinctsAltSeries_eq_pentagonalSeries]

/-- Generating-series identity
$\sum_{n \ge 0} p(n) X^n \cdot \varphi(-X) = \sum_{n \ge 0} p_{e,o}(n) X^n$ over any commutative
ring `R`, proved via Andrews' overpartition parity-difference identity and Ballantine's involution
$\psi$ on $(\alpha, \overline{\beta})$. -/
theorem partitionSeries_mul_rescale_neg_one_ramanujanPhi (R : Type*) [CommRing R] :
    Nat.Partition.partitionSeries R * PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi R) =
      parityDiffSeries R := by
  calc Nat.Partition.partitionSeries R * PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi R)
      = Nat.Partition.partitionSeries R *
          (distinctsAltSeries R * parityDiffSeries R) := by
          rw [← overpartitionParityDiffSeries_eq_rescale_neg_one_ramanujanPhi,
            overpartitionParityDiffSeries_eq_distinctsAltSeries_mul_parityDiffSeries]
    _ = (Nat.Partition.partitionSeries R * distinctsAltSeries R) * parityDiffSeries R := by
          ring
    _ = parityDiffSeries R := by
          rw [partitionSeries_mul_distinctsAltSeries, one_mul]

/-! ### Odd/Even Part-Splitting Bijection and Gupta's Identity -/

private theorem even_sum_filter_even (s : Multiset ℕ) : Even (s.filter Even).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases ha : Even a
    · rw [Multiset.filter_cons_of_pos s ha, Multiset.sum_cons]; exact ha.add ih
    · rw [Multiset.filter_cons_of_neg s ha]; exact ih

private theorem map_two_mul_div_two_of_even {s : Multiset ℕ} (h : ∀ a ∈ s, Even a) :
    (s.map (· / 2)).map (2 * ·) = s := by
  rw [Multiset.map_map]; conv_rhs => rw [← Multiset.map_id s]
  refine Multiset.map_congr rfl fun a ha ↦ ?_
  obtain ⟨k, rfl⟩ := h a ha; dsimp; omega

private theorem sum_map_div_two_of_even {s : Multiset ℕ} (h : ∀ a ∈ s, Even a) :
    (s.map (· / 2)).sum = s.sum / 2 := by
  have h1 : (Multiset.map (fun i ↦ 2 * i) (s.map (· / 2))).sum =
      2 * (Multiset.map (fun i ↦ i) (s.map (· / 2))).sum := Multiset.sum_map_mul_left
  rw [Multiset.map_id', map_two_mul_div_two_of_even h] at h1; omega

private theorem filter_not_even_add_two_mul {d q : Multiset ℕ} (hd : ∀ a ∈ d, ¬ Even a) :
    (d + q.map (2 * ·)).filter (¬ Even ·) = d := by
  rw [Multiset.filter_add, Multiset.filter_eq_self.mpr hd, Multiset.filter_eq_nil.mpr, add_zero]
  intro a ha; obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp ha; simp

private theorem filter_even_add_two_mul {d q : Multiset ℕ} (hd : ∀ a ∈ d, ¬ Even a) :
    (d + q.map (2 * ·)).filter Even = q.map (2 * ·) := by
  rw [Multiset.filter_add, Multiset.filter_eq_nil.mpr hd, zero_add, Multiset.filter_eq_self.mpr]
  intro a ha; obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp ha; exact even_two_mul b

private theorem map_div_two_map_two_mul (q : Multiset ℕ) : (q.map (2 * ·)).map (· / 2) = q := by
  rw [Multiset.map_map]; conv_rhs => rw [← Multiset.map_id q]
  refine Multiset.map_congr rfl fun b _ ↦ ?_; dsimp; omega

private theorem sigma_sub_left_ext {α : Type*} {f g : α → ℕ}
    {P : ∀ a, Nat.Partition (f a) → Prop}
    {x y : Σ a : α, {p : Nat.Partition (f a) // P a p} × Nat.Partition (g a)}
    (h1 : x.1 = y.1) (h2 : x.2.1.1.parts = y.2.1.1.parts) (h3 : x.2.2.parts = y.2.2.parts) :
    x = y := by
  obtain ⟨a₁, ⟨p₁, _⟩, q₁⟩ := x; obtain ⟨a₂, ⟨p₂, _⟩, q₂⟩ := y
  dsimp at h1 h2 h3; subst h1
  exact congrArg (Sigma.mk a₁)
    (Prod.ext (Subtype.ext (Nat.Partition.ext h2)) (Nat.Partition.ext h3))

/-- Bijection splitting a partition $\alpha \vdash n$ into its odd-part subpartition $\alpha^o
\vdash k$ ($n - k$ even) and the part-halved partition of its even parts $\alpha^e \vdash n - k$.
-/
def paritySplitEquiv (n : ℕ) :
    n.Partition ≃
      Σ k : {k : Fin (n + 1) // Even (n - k.1)},
        {o // o ∈ Nat.Partition.odds k.1.1} × ((n - k.1.1) / 2).Partition where
  toFun p :=
    let oParts := p.parts.filter (¬ Even ·)
    let eParts := p.parts.filter Even
    have hsum : oParts.sum + eParts.sum = n := by
      rw [← Multiset.sum_add, add_comm, Multiset.filter_add_not, p.parts_sum]
    let k : {k : Fin (n + 1) // Even (n - k.1)} :=
      ⟨⟨oParts.sum, Nat.lt_succ_of_le (by omega)⟩, by
        have : n - oParts.sum = eParts.sum := by omega
        rw [this]; exact even_sum_filter_even p.parts⟩
    ⟨k, ⟨⟨oParts, fun hi ↦ p.parts_pos (Multiset.mem_of_mem_filter hi), rfl⟩, by
      simp only [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact fun a ha ↦ (Multiset.mem_filter.mp ha).2⟩,
      ⟨eParts.map (· / 2), fun ha ↦ by
        obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
        have hbpos := p.parts_pos (Multiset.mem_of_mem_filter hb)
        obtain ⟨m, rfl⟩ := (Multiset.mem_filter.mp hb).2; omega,
        by
          have hsub : n - k.1.1 = eParts.sum := by change n - oParts.sum = eParts.sum; omega
          rw [hsub]; exact sum_map_div_two_of_even fun a ha ↦ (Multiset.mem_filter.mp ha).2⟩⟩
  invFun y :=
    have hk_le : y.1.1.1 ≤ n := Nat.lt_succ_iff.mp y.1.1.2
    have hmul_div : 2 * ((n - y.1.1.1) / 2) = n - y.1.1.1 := by obtain ⟨m, hm⟩ := y.1.2; omega
    ⟨y.2.1.1.parts + y.2.2.parts.map (2 * ·), fun ha ↦ by
      rcases Multiset.mem_add.mp ha with ha | ha
      · exact y.2.1.1.parts_pos ha
      · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha; have := y.2.2.parts_pos hb; omega,
      by
        have h1 : (Multiset.map (fun i ↦ 2 * i) y.2.2.parts).sum =
            2 * (Multiset.map (fun i ↦ i) y.2.2.parts).sum := Multiset.sum_map_mul_left
        rw [Multiset.map_id'] at h1
        rw [Multiset.sum_add, y.2.1.1.parts_sum, h1, y.2.2.parts_sum, hmul_div,
          Nat.add_sub_of_le hk_le]⟩
  left_inv p := Nat.Partition.ext (by
    dsimp; rw [map_two_mul_div_two_of_even fun a ha ↦ (Multiset.mem_filter.mp ha).2,
      add_comm, Multiset.filter_add_not])
  right_inv y := by
    obtain ⟨⟨k, hk⟩, ⟨o, ho⟩, q⟩ := y
    have ho_odd : ∀ a ∈ o.parts, ¬ Even a := by
      simpa [Nat.Partition.odds, Nat.Partition.restricted] using ho
    have hfilt_odd := filter_not_even_add_two_mul (q := q.parts) ho_odd
    have hfilt_even := filter_even_add_two_mul (q := q.parts) ho_odd
    refine sigma_sub_left_ext (Subtype.ext (Fin.ext ?_)) hfilt_odd ?_
    · dsimp; rw [hfilt_odd, o.parts_sum]
    · dsimp; rw [hfilt_even, map_div_two_map_two_mul]

@[simp]
theorem paritySplitEquiv_symm_apply_parts (n : ℕ)
    (y : Σ k : {k : Fin (n + 1) // Even (n - k.1)},
      {o // o ∈ Nat.Partition.odds k.1.1} × ((n - k.1.1) / 2).Partition) :
    ((paritySplitEquiv n).symm y).parts = y.2.1.1.parts + y.2.2.parts.map (2 * ·) := by
  rfl

private theorem sum_subtype_even_eq_antidiagonal_ring {R : Type*} [CommRing R]
    (n : ℕ) (f g : ℕ → R) :
    ∑ k : {k : Fin (n + 1) // Even (n - k.1)}, f k.1.1 * g ((n - k.1.1) / 2) =
      ∑ x ∈ Finset.antidiagonal n, f x.1 * (if Even x.2 then g (x.2 / 2) else 0) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ f a * (if Even b then g (b / 2) else 0)),
    ← Fin.sum_univ_eq_sum_range (fun k ↦ f k * (if Even (n - k) then g ((n - k) / 2) else 0))]
  have hite :
      ∑ k : Fin (n + 1), f k.1 * (if Even (n - k.1) then g ((n - k.1) / 2) else 0) =
        ∑ k : Fin (n + 1), if Even (n - k.1) then f k.1 * g ((n - k.1) / 2) else 0 :=
    Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
  rw [hite, ← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter fun k : Fin (n + 1) ↦ Even (n - k.1))
    (fun _ ↦ by simp) (fun k ↦ f k.1 * g ((n - k.1) / 2))).symm

private theorem coeff_expand_two_eq_ite {R : Type*} [CommRing R] (F : R⟦X⟧) (m : ℕ) :
    (PowerSeries.expand 2 (NeZero.ne 2) F).coeff m =
      if Even m then F.coeff (m / 2) else 0 := by
  rw [PowerSeries.coeff_expand 2 (NeZero.ne 2)]
  have hev : (2 ∣ m) ↔ Even m := even_iff_two_dvd.symm
  by_cases hm : Even m
  · rw [ite_eq_left (hev.mpr hm), ite_eq_left hm]
  · rw [ite_eq_right (mt hev.mp hm), ite_eq_right hm]

/-- Generating-series factorization
`partitionSeries R = oddsSeries R * expand 2 (partitionSeries R)` corresponding to splitting every
partition $\alpha$ into $(\alpha^o, \alpha^e)$. -/
theorem partitionSeries_eq_oddsSeries_mul_expand_two (R : Type*) [CommRing R] :
    Nat.Partition.partitionSeries R =
      Nat.Partition.oddsSeries R *
        PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.partitionSeries R) := by
  ext n
  have hcard : Fintype.card n.Partition =
      ∑ k : {k : Fin (n + 1) // Even (n - k.1)},
        (Nat.Partition.odds k.1.1).card * Fintype.card ((n - k.1.1) / 2).Partition := by
    rw [Fintype.card_congr (paritySplitEquiv n), Fintype.card_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fintype.card_prod, Fintype.card_coe]
  rw [Nat.Partition.coeff_partitionSeries, PowerSeries.coeff_mul, hcard, Nat.cast_sum]
  simp_rw [Nat.cast_mul]
  rw [sum_subtype_even_eq_antidiagonal_ring n
    (fun m ↦ ((Nat.Partition.odds m).card : R))
    (fun m ↦ (Fintype.card m.Partition : R))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Nat.Partition.coeff_oddsSeries, coeff_expand_two_eq_ite]
  split_ifs <;> simp [Nat.Partition.coeff_partitionSeries]

/-- Number $p_e(n, 2)$ of partitions of `n` having an even number of even parts. -/
def evenEvenPartPartitionCount (n : ℕ) : ℕ :=
  #{p : n.Partition | Even (p.parts.filter Even).card}

theorem evenEvenPartPartitionCount_def (n : ℕ) :
    evenEvenPartPartitionCount n = #{p : n.Partition | Even (p.parts.filter Even).card} := by
  rfl

/-- Number $p_o(n, 2)$ of partitions of `n` having an odd number of even parts. -/
def oddEvenPartPartitionCount (n : ℕ) : ℕ :=
  #{p : n.Partition | Odd (p.parts.filter Even).card}

theorem oddEvenPartPartitionCount_def (n : ℕ) :
    oddEvenPartPartitionCount n = #{p : n.Partition | Odd (p.parts.filter Even).card} := by
  rfl

/-- Parity difference $p_e(n, 2) - p_o(n, 2)$ of partitions of `n` weighted by the parity of the
number of even parts (Gupta's statistic). -/
def parityDiffEvenPartPartitionCount (n : ℕ) : ℤ :=
  (evenEvenPartPartitionCount n : ℤ) - (oddEvenPartPartitionCount n : ℤ)

theorem parityDiffEvenPartPartitionCount_def (n : ℕ) :
    parityDiffEvenPartPartitionCount n =
      (evenEvenPartPartitionCount n : ℤ) - (oddEvenPartPartitionCount n : ℤ) := by
  rfl

/-- Signed sum formula $p_e(n, 2) - p_o(n, 2) =
\sum_{\lambda \vdash n} (-1)^{\ell(\lambda^e)}$. -/
theorem parityDiffEvenPartPartitionCount_eq_sum_neg_one_pow (n : ℕ) :
    parityDiffEvenPartPartitionCount n =
      ∑ p : n.Partition, (-1 : ℤ) ^ (p.parts.filter Even).card := by
  rw [parityDiffEvenPartPartitionCount_def, evenEvenPartPartitionCount_def,
    oddEvenPartPartitionCount_def,
    ← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset n.Partition)
      (fun p ↦ Even (p.parts.filter Even).card)]
  have heven : ∑ p ∈ {p : n.Partition | Even (p.parts.filter Even).card},
      (-1 : ℤ) ^ (p.parts.filter Even).card =
      (#{p : n.Partition | Even (p.parts.filter Even).card} : ℤ) := by
    calc ∑ p ∈ {p : n.Partition | Even (p.parts.filter Even).card},
          (-1 : ℤ) ^ (p.parts.filter Even).card
        = ∑ _ ∈ {p : n.Partition | Even (p.parts.filter Even).card}, (1 : ℤ) :=
          Finset.sum_congr rfl fun p hp ↦ (Finset.mem_filter.mp hp).2.neg_one_pow
      _ = (#{p : n.Partition | Even (p.parts.filter Even).card} : ℤ) := by simp
  have hodd : ∑ p ∈ {p : n.Partition | ¬ Even (p.parts.filter Even).card},
      (-1 : ℤ) ^ (p.parts.filter Even).card =
      -(#{p : n.Partition | Odd (p.parts.filter Even).card} : ℤ) := by
    rw [Finset.filter_congr (q := fun p : n.Partition ↦ Odd (p.parts.filter Even).card)
      (fun _ _ ↦ Nat.not_even_iff_odd)]
    calc ∑ p ∈ {p : n.Partition | Odd (p.parts.filter Even).card},
          (-1 : ℤ) ^ (p.parts.filter Even).card
        = ∑ _ ∈ {p : n.Partition | Odd (p.parts.filter Even).card}, (-1 : ℤ) :=
          Finset.sum_congr rfl fun p hp ↦ (Finset.mem_filter.mp hp).2.neg_one_pow
      _ = -(#{p : n.Partition | Odd (p.parts.filter Even).card} : ℤ) := by simp
  rw [heven, hodd, sub_eq_add_neg]

/-- Generating series $\sum_{n = 0}^\infty (p_e(n, 2) - p_o(n, 2)) X^n \in R\llbracket X \rrbracket$
of Gupta's even-part parity difference. -/
@[expose] noncomputable def evenPartParityDiffSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (parityDiffEvenPartPartitionCount n : R)

theorem evenPartParityDiffSeries_def (R : Type*) [CommRing R] :
    evenPartParityDiffSeries R =
      PowerSeries.mk fun n ↦ (parityDiffEvenPartPartitionCount n : R) :=
  rfl

@[simp, grind =]
theorem coeff_evenPartParityDiffSeries (R : Type*) [CommRing R] (n : ℕ) :
    (evenPartParityDiffSeries R).coeff n = (parityDiffEvenPartPartitionCount n : R) :=
  PowerSeries.coeff_mk n _

/-- Combinatorial decomposition of `evenPartParityDiffSeries R` into odd-part subpartitions
$\alpha^o$ and even-part subpartitions $\widetilde{\beta}$ via `paritySplitEquiv`. -/
theorem evenPartParityDiffSeries_eq_oddsSeries_mul_expand_parityDiffSeries
    (R : Type*) [CommRing R] :
    evenPartParityDiffSeries R =
      Nat.Partition.oddsSeries R * PowerSeries.expand 2 (NeZero.ne 2) (parityDiffSeries R) := by
  ext n
  rw [coeff_evenPartParityDiffSeries, PowerSeries.coeff_mul,
    parityDiffEvenPartPartitionCount_eq_sum_neg_one_pow,
    ← Equiv.sum_comp (paritySplitEquiv n).symm]
  have hcard : ∀ y : Σ k : {k : Fin (n + 1) // Even (n - k.1)},
      {o // o ∈ Nat.Partition.odds k.1.1} × ((n - k.1.1) / 2).Partition,
      (-1 : ℤ) ^ ((((paritySplitEquiv n).symm y).parts.filter Even).card) =
        (-1 : ℤ) ^ y.2.2.parts.card := fun y ↦ by
    have ho_odd : ∀ a ∈ y.2.1.1.parts, ¬ Even a := by
      simpa [Nat.Partition.odds, Nat.Partition.restricted] using y.2.1.2
    rw [paritySplitEquiv_symm_apply_parts, filter_even_add_two_mul ho_odd, Multiset.card_map]
  simp_rw [hcard]
  rw [Fintype.sum_sigma]
  have hprod : ∀ k : {k : Fin (n + 1) // Even (n - k.1)},
      (∑ x : {o // o ∈ Nat.Partition.odds k.1.1} × ((n - k.1.1) / 2).Partition,
        (-1 : ℤ) ^ x.2.parts.card) =
      ((Nat.Partition.odds k.1.1).card : ℤ) *
        parityDiffPartitionCount ((n - k.1.1) / 2) := fun k ↦ by
    rw [Fintype.sum_prod_type]
    simp_rw [← parityDiffPartitionCount_eq_sum_neg_one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_coe, nsmul_eq_mul]
  simp_rw [hprod]
  rw [Int.cast_sum]
  simp_rw [Int.cast_mul, Int.cast_natCast]
  rw [sum_subtype_even_eq_antidiagonal_ring n
    (fun m ↦ ((Nat.Partition.odds m).card : R))
    (fun m ↦ (parityDiffPartitionCount m : R))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Nat.Partition.coeff_oddsSeries, coeff_expand_two_eq_ite]
  split_ifs <;> simp [coeff_parityDiffSeries]

/-- **Gupta's identity** in generating-series form:
$\sum_{n \ge 0} (p_e(n, 2) - p_o(n, 2)) X^n = \sum_{n \ge 0} q_{\mathrm{odd}}(n) X^n$. -/
theorem evenPartParityDiffSeries_eq_oddDistinctsSeries (R : Type*) [CommRing R] :
    evenPartParityDiffSeries R = Nat.Partition.oddDistinctsSeries R := by
  have hdist := Nat.Partition.distinctsSeries_eq_oddDistinctsSeries_mul_expand R
  rw [← Nat.Partition.oddsSeries_eq_distinctsSeries R] at hdist
  calc evenPartParityDiffSeries R
      = (Nat.Partition.oddDistinctsSeries R *
          PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.distinctsSeries R)) *
          PowerSeries.expand 2 (NeZero.ne 2) (parityDiffSeries R) := by
          rw [evenPartParityDiffSeries_eq_oddsSeries_mul_expand_parityDiffSeries, hdist,
            Nat.Partition.oddsSeries_eq_distinctsSeries]
    _ = Nat.Partition.oddDistinctsSeries R *
          PowerSeries.expand 2 (NeZero.ne 2)
            (Nat.Partition.distinctsSeries R * parityDiffSeries R) := by
          rw [map_mul]; ring
    _ = Nat.Partition.oddDistinctsSeries R := by
          rw [mul_comm (Nat.Partition.distinctsSeries R), parityDiffSeries_mul_distinctsSeries,
            map_one, mul_one]

/-- **Gupta's identity**: $p_e(n, 2) - p_o(n, 2) = q_{\mathrm{odd}}(n)$ for all $n \ge 0$. -/
theorem parityDiffEvenPartPartitionCount_eq_oddDistinctsCount (n : ℕ) :
    parityDiffEvenPartPartitionCount n = (oddDistinctsCount n : ℤ) := by
  have h := congrArg (PowerSeries.coeff n) (evenPartParityDiffSeries_eq_oddDistinctsSeries ℤ)
  simpa [oddDistinctsCount_def] using h

/-- Generating-series identity
$\sum_{n \ge 0} p(n) X^n \cdot \varphi(-X^2) = \sum_{n \ge 0} q_{\mathrm{odd}}(n) X^n$ over any
commutative ring `R`, proved by part-doubling Andrews' overpartition parity-difference identity,
splitting $\alpha = (\alpha^o, \alpha^e)$, cancelling $(\alpha^e, \overline{\beta})$ via
Ballantine's involution $\psi$, and applying Gupta's identity. -/
theorem partitionSeries_mul_expand_two_rescale_neg_one_ramanujanPhi (R : Type*) [CommRing R] :
    Nat.Partition.partitionSeries R *
        PowerSeries.expand 2 (NeZero.ne 2)
          (PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi R)) =
      Nat.Partition.oddDistinctsSeries R := by
  calc Nat.Partition.partitionSeries R *
        PowerSeries.expand 2 (NeZero.ne 2)
          (PowerSeries.rescale (-1) (PowerSeries.ramanujanPhi R))
      = (Nat.Partition.oddsSeries R *
          PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.partitionSeries R)) *
        (PowerSeries.expand 2 (NeZero.ne 2) (distinctsAltSeries R) *
          PowerSeries.expand 2 (NeZero.ne 2) (parityDiffSeries R)) := by
          rw [← partitionSeries_eq_oddsSeries_mul_expand_two,
            ← overpartitionParityDiffSeries_eq_rescale_neg_one_ramanujanPhi,
            overpartitionParityDiffSeries_eq_distinctsAltSeries_mul_parityDiffSeries, map_mul]
    _ = Nat.Partition.oddsSeries R *
          PowerSeries.expand 2 (NeZero.ne 2)
            (Nat.Partition.partitionSeries R * distinctsAltSeries R) *
          PowerSeries.expand 2 (NeZero.ne 2) (parityDiffSeries R) := by
          rw [map_mul]; ring
    _ = evenPartParityDiffSeries R := by
          rw [partitionSeries_mul_distinctsAltSeries, map_one, mul_one,
            evenPartParityDiffSeries_eq_oddsSeries_mul_expand_parityDiffSeries]
    _ = Nat.Partition.oddDistinctsSeries R :=
          evenPartParityDiffSeries_eq_oddDistinctsSeries R

/-! ### Andrews' $\mathrm{ped}_{e,o}$ Identity and Ballantine–Welch Proposition 4 -/

private theorem neg_one_pow_card_eq_neg_one_pow_sum_of_odd {s : Multiset ℕ}
    (h : ∀ a ∈ s, ¬ Even a) : (-1 : ℤ) ^ s.card = (-1 : ℤ) ^ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : Odd a := Nat.not_even_iff_odd.mp (h a (Multiset.mem_cons_self a s))
    have hs : ∀ b ∈ s, ¬ Even b := fun b hb ↦ h b (Multiset.mem_cons_of_mem hb)
    rw [Multiset.card_cons, Multiset.sum_cons, pow_succ, pow_add, ih hs, ha.neg_one_pow, mul_comm]

private theorem neg_one_pow_card_of_mem_odds {k : ℕ} {o : k.Partition}
    (ho : o ∈ Nat.Partition.odds k) : (-1 : ℤ) ^ o.parts.card = (-1 : ℤ) ^ k := by
  have hodd : ∀ a ∈ o.parts, ¬ Even a := by
    simpa [Nat.Partition.odds, Nat.Partition.restricted] using ho
  rw [neg_one_pow_card_eq_neg_one_pow_sum_of_odd hodd, o.parts_sum]

/-- Number $\mathrm{ped}_e(n)$ of partitions of `n` with even parts distinct and an even total
number of parts. -/
def evenLengthPedCount (n : ℕ) : ℕ :=
  ((Nat.Partition.evenDistinctParts n).filter fun p ↦ Even p.parts.card).card

theorem evenLengthPedCount_def (n : ℕ) :
    evenLengthPedCount n =
      ((Nat.Partition.evenDistinctParts n).filter fun p ↦ Even p.parts.card).card := by
  rfl

/-- Number $\mathrm{ped}_o(n)$ of partitions of `n` with even parts distinct and an odd total
number of parts. -/
def oddLengthPedCount (n : ℕ) : ℕ :=
  ((Nat.Partition.evenDistinctParts n).filter fun p ↦ Odd p.parts.card).card

theorem oddLengthPedCount_def (n : ℕ) :
    oddLengthPedCount n =
      ((Nat.Partition.evenDistinctParts n).filter fun p ↦ Odd p.parts.card).card := by
  rfl

/-- Parity difference $\mathrm{ped}_{e,o}(n) = \mathrm{ped}_e(n) - \mathrm{ped}_o(n)$ of PED
partitions of `n`. -/
def parityDiffPedCount (n : ℕ) : ℤ :=
  (evenLengthPedCount n : ℤ) - (oddLengthPedCount n : ℤ)

theorem parityDiffPedCount_def (n : ℕ) :
    parityDiffPedCount n = (evenLengthPedCount n : ℤ) - (oddLengthPedCount n : ℤ) := by
  rfl

/-- Signed sum formula $\mathrm{ped}_{e,o}(n) =
\sum_{\mu \in \mathcal{PED}(n)} (-1)^{\ell(\mu)}$. -/
theorem parityDiffPedCount_eq_sum_neg_one_pow (n : ℕ) :
    parityDiffPedCount n =
      ∑ p ∈ Nat.Partition.evenDistinctParts n, (-1 : ℤ) ^ p.parts.card := by
  rw [parityDiffPedCount_def, evenLengthPedCount_def, oddLengthPedCount_def,
    ← Finset.sum_filter_add_sum_filter_not (Nat.Partition.evenDistinctParts n)
      (fun p ↦ Even p.parts.card)]
  have heven : ∑ p ∈ (Nat.Partition.evenDistinctParts n).filter (fun p ↦ Even p.parts.card),
      (-1 : ℤ) ^ p.parts.card =
      (((Nat.Partition.evenDistinctParts n).filter (fun p ↦ Even p.parts.card)).card : ℤ) := by
    calc ∑ p ∈ (Nat.Partition.evenDistinctParts n).filter (fun p ↦ Even p.parts.card),
          (-1 : ℤ) ^ p.parts.card
        = ∑ _ ∈ (Nat.Partition.evenDistinctParts n).filter (fun p ↦ Even p.parts.card), (1 : ℤ) :=
          Finset.sum_congr rfl fun p hp ↦ (Finset.mem_filter.mp hp).2.neg_one_pow
      _ = (((Nat.Partition.evenDistinctParts n).filter (fun p ↦ Even p.parts.card)).card : ℤ) := by
          simp
  have hodd : ∑ p ∈ (Nat.Partition.evenDistinctParts n).filter (fun p ↦ ¬ Even p.parts.card),
      (-1 : ℤ) ^ p.parts.card =
      -(((Nat.Partition.evenDistinctParts n).filter (fun p ↦ Odd p.parts.card)).card : ℤ) := by
    rw [Finset.filter_congr (q := fun p : n.Partition ↦ Odd p.parts.card)
      (fun _ _ ↦ Nat.not_even_iff_odd)]
    calc ∑ p ∈ (Nat.Partition.evenDistinctParts n).filter (fun p ↦ Odd p.parts.card),
          (-1 : ℤ) ^ p.parts.card
        = ∑ _ ∈ (Nat.Partition.evenDistinctParts n).filter (fun p ↦ Odd p.parts.card), (-1 : ℤ) :=
          Finset.sum_congr rfl fun p hp ↦ (Finset.mem_filter.mp hp).2.neg_one_pow
      _ = -(((Nat.Partition.evenDistinctParts n).filter (fun p ↦ Odd p.parts.card)).card : ℤ) := by
          simp
  rw [heven, hodd, sub_eq_add_neg]

/-- Generating series $\sum_{n = 0}^\infty \mathrm{ped}_{e,o}(n) X^n \in R\llbracket X \rrbracket$
of the PED length-parity difference. -/
@[expose] noncomputable def pedParityDiffSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (parityDiffPedCount n : R)

theorem pedParityDiffSeries_def (R : Type*) [CommRing R] :
    pedParityDiffSeries R = PowerSeries.mk fun n ↦ (parityDiffPedCount n : R) :=
  rfl

@[simp, grind =]
theorem coeff_pedParityDiffSeries (R : Type*) [CommRing R] (n : ℕ) :
    (pedParityDiffSeries R).coeff n = (parityDiffPedCount n : R) :=
  PowerSeries.coeff_mk n _

/-- Combinatorial decomposition of `pedParityDiffSeries R` into odd parts $\mu^o$ and distinct even
parts $\mu^e$ via `Nat.Partition.evenDistinctPartsEquiv`. -/
theorem pedParityDiffSeries_eq_rescale_oddsSeries_mul_expand_distinctsAltSeries
    (R : Type*) [CommRing R] :
    pedParityDiffSeries R =
      PowerSeries.rescale (-1) (Nat.Partition.oddsSeries R) *
        PowerSeries.expand 2 (NeZero.ne 2) (distinctsAltSeries R) := by
  ext n
  rw [coeff_pedParityDiffSeries, PowerSeries.coeff_mul, parityDiffPedCount_eq_sum_neg_one_pow,
    ← Finset.sum_coe_sort (Nat.Partition.evenDistinctParts n),
    ← Equiv.sum_comp (Nat.Partition.evenDistinctPartsEquiv n).symm]
  have hcard : ∀ y : Σ k : {k : Fin (n + 1) // Even (n - k.1)},
      {o // o ∈ Nat.Partition.odds k.1.1} × {d // d ∈ Nat.Partition.distincts ((n - k.1.1) / 2)},
      (-1 : ℤ) ^ (((Nat.Partition.evenDistinctPartsEquiv n).symm y).1.parts.card) =
        (-1 : ℤ) ^ y.1.1.1 * (-1 : ℤ) ^ y.2.2.1.parts.card := fun y ↦ by
    rw [Nat.Partition.evenDistinctPartsEquiv_symm_apply_parts, Multiset.card_add,
      Multiset.card_map, pow_add, neg_one_pow_card_of_mem_odds y.2.1.2]
  simp_rw [hcard]
  rw [Fintype.sum_sigma]
  have hprod : ∀ k : {k : Fin (n + 1) // Even (n - k.1)},
      (∑ x : {o // o ∈ Nat.Partition.odds k.1.1} ×
          {d // d ∈ Nat.Partition.distincts ((n - k.1.1) / 2)},
        (-1 : ℤ) ^ k.1.1 * (-1 : ℤ) ^ x.2.1.parts.card) =
      ((-1 : ℤ) ^ k.1.1 * ((Nat.Partition.odds k.1.1).card : ℤ)) *
        (∑ d ∈ Nat.Partition.distincts ((n - k.1.1) / 2), (-1 : ℤ) ^ d.parts.card) := fun k ↦ by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_coe_sort (Nat.Partition.distincts ((n - k.1.1) / 2)),
      Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    ring
  simp_rw [hprod]
  rw [Int.cast_sum]
  simp_rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  rw [sum_subtype_even_eq_antidiagonal_ring n
    (fun m ↦ (-1 : R) ^ m * ((Nat.Partition.odds m).card : R))
    (fun m ↦ ((∑ d ∈ Nat.Partition.distincts m, (-1 : ℤ) ^ d.parts.card : ℤ) : R))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [PowerSeries.coeff_rescale, Nat.Partition.coeff_oddsSeries, coeff_expand_two_eq_ite]
  split_ifs <;> simp [coeff_distinctsAltSeries]

private theorem rescale_neg_one_oddsSeries_mul_oddDistinctsSeries (R : Type*) [CommRing R] :
    PowerSeries.rescale (-1) (Nat.Partition.oddsSeries R) *
      Nat.Partition.oddDistinctsSeries R = 1 := by
  have h := congrArg (PowerSeries.rescale (-1 : R))
    (oddsSeries_mul_rescale_neg_one_oddDistinctsSeries R)
  have hmul : ∀ F G : R⟦X⟧,
      PowerSeries.rescale (-1 : R) (F * G) =
        PowerSeries.rescale (-1 : R) F * PowerSeries.rescale (-1 : R) G :=
    map_mul (PowerSeries.rescale (-1 : R))
  rw [hmul, PowerSeries.rescale_rescale, neg_mul_neg, one_mul, PowerSeries.rescale_one,
    map_one (PowerSeries.rescale (-1 : R))] at h
  exact h

/-- **Andrews' $\mathrm{ped}_{e,o}$ signed-triangular identity**:
$\sum_{n = 0}^\infty \mathrm{ped}_{e,o}(n) X^n = \sum_{j = 0}^\infty (-1)^{j(j+1)/2} X^{j(j+1)/2}$.
-/
theorem pedParityDiffSeries_eq_signedTriangularSeries (R : Type*) [CommRing R] :
    pedParityDiffSeries R = PowerSeries.signedTriangularSeries R := by
  let _ : TopologicalSpace R := ⊥
  have _ : DiscreteTopology R := ⟨rfl⟩
  have hexp : PowerSeries.expand 4 (NeZero.ne 4) (distinctsAltSeries R) =
      PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.distinctsSeries R) *
        PowerSeries.expand 2 (NeZero.ne 2) (distinctsAltSeries R) := by
    rw [distinctsAltSeries_eq_pentagonalSeries, ← map_mul,
      Nat.Partition.distinctsSeries_mul_pentagonalSeries,
      ← PowerSeries.expand_mul 2 (NeZero.ne 2) 2 (NeZero.ne 2)]
  have htri : PowerSeries.signedTriangularSeries R =
      PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.distinctsSeries R) *
        distinctsAltSeries R := by
    rw [PowerSeries.signedTriangularSeries_eq_tprod_odd_mul_expand_four,
      ← distinctsAltSeries_eq_pentagonalSeries, hexp, mul_left_comm,
      distinctsAltSeries_eq_pentagonalSeries, PowerSeries.tprod_one_sub_odd_mul_expand_two]
  have hdist := Nat.Partition.distinctsSeries_eq_oddDistinctsSeries_mul_expand R
  calc pedParityDiffSeries R
      = PowerSeries.rescale (-1) (Nat.Partition.oddsSeries R) *
          PowerSeries.expand 2 (NeZero.ne 2) (PowerSeries.pentagonalSeries R) := by
          rw [pedParityDiffSeries_eq_rescale_oddsSeries_mul_expand_distinctsAltSeries,
            distinctsAltSeries_eq_pentagonalSeries]
    _ = PowerSeries.rescale (-1) (Nat.Partition.oddsSeries R) *
          (Nat.Partition.distinctsSeries R * PowerSeries.pentagonalSeries R) := by
          rw [Nat.Partition.distinctsSeries_mul_pentagonalSeries]
    _ = (PowerSeries.rescale (-1) (Nat.Partition.oddsSeries R) *
          Nat.Partition.oddDistinctsSeries R) *
          (PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.distinctsSeries R) *
            distinctsAltSeries R) := by
          conv_lhs => rw [hdist]
          rw [distinctsAltSeries_eq_pentagonalSeries]
          ring
    _ = PowerSeries.signedTriangularSeries R := by
          rw [rescale_neg_one_oddsSeries_mul_oddDistinctsSeries, one_mul, htri]

/-- Finite set of pairs $(\alpha, \beta) \vdash n$ where both $\alpha \vdash k$ ($k \le n$) and
$\beta \vdash n - k$ have only odd parts. -/
@[expose] def oddPairs (n : ℕ) : Finset (Σ k : ℕ, k.Partition × (n - k).Partition) :=
  (Finset.range (n + 1)).sigma fun k ↦ Nat.Partition.odds k ×ˢ Nat.Partition.odds (n - k)

theorem oddPairs_def (n : ℕ) :
    oddPairs n =
      (Finset.range (n + 1)).sigma fun k ↦ Nat.Partition.odds k ×ˢ Nat.Partition.odds (n - k) :=
  rfl

/-- Number of odd-part partition pairs $(\alpha, \beta) \vdash n$ with $\ell(\beta)$ even. -/
def evenOddPairCount (n : ℕ) : ℕ :=
  ((oddPairs n).filter fun x ↦ Even x.2.2.parts.card).card

theorem evenOddPairCount_def (n : ℕ) :
    evenOddPairCount n = ((oddPairs n).filter fun x ↦ Even x.2.2.parts.card).card := by
  rfl

/-- Number of odd-part partition pairs $(\alpha, \beta) \vdash n$ with $\ell(\beta)$ odd. -/
def oddOddPairCount (n : ℕ) : ℕ :=
  ((oddPairs n).filter fun x ↦ Odd x.2.2.parts.card).card

theorem oddOddPairCount_def (n : ℕ) :
    oddOddPairCount n = ((oddPairs n).filter fun x ↦ Odd x.2.2.parts.card).card := by
  rfl

/-- Parity difference $|\{(\alpha, \beta) \vdash n \mid \alpha, \beta \text{ odd parts},
\ell(\beta) \text{ even}\}| - |\{(\alpha, \beta) \vdash n \mid \alpha, \beta \text{ odd parts},
\ell(\beta) \text{ odd}\}|$ of odd-part partition pairs summing to `n`. -/
def oddPairParityDiffCount (n : ℕ) : ℤ :=
  (evenOddPairCount n : ℤ) - (oddOddPairCount n : ℤ)

theorem oddPairParityDiffCount_def (n : ℕ) :
    oddPairParityDiffCount n = (evenOddPairCount n : ℤ) - (oddOddPairCount n : ℤ) := by
  rfl

/-- Signed sum formula for `oddPairParityDiffCount n`. -/
theorem oddPairParityDiffCount_eq_sum_neg_one_pow (n : ℕ) :
    oddPairParityDiffCount n = ∑ x ∈ oddPairs n, (-1 : ℤ) ^ x.2.2.parts.card := by
  rw [oddPairParityDiffCount_def, evenOddPairCount_def, oddOddPairCount_def,
    ← Finset.sum_filter_add_sum_filter_not (oddPairs n) (fun x ↦ Even x.2.2.parts.card)]
  have heven : ∑ x ∈ (oddPairs n).filter (fun x ↦ Even x.2.2.parts.card),
      (-1 : ℤ) ^ x.2.2.parts.card =
      (((oddPairs n).filter (fun x ↦ Even x.2.2.parts.card)).card : ℤ) := by
    calc ∑ x ∈ (oddPairs n).filter (fun x ↦ Even x.2.2.parts.card),
          (-1 : ℤ) ^ x.2.2.parts.card
        = ∑ _ ∈ (oddPairs n).filter (fun x ↦ Even x.2.2.parts.card), (1 : ℤ) :=
          Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2.neg_one_pow
      _ = (((oddPairs n).filter (fun x ↦ Even x.2.2.parts.card)).card : ℤ) := by simp
  have hodd : ∑ x ∈ (oddPairs n).filter (fun x ↦ ¬ Even x.2.2.parts.card),
      (-1 : ℤ) ^ x.2.2.parts.card =
      -(((oddPairs n).filter (fun x ↦ Odd x.2.2.parts.card)).card : ℤ) := by
    rw [Finset.filter_congr
      (q := fun x : Σ k : ℕ, k.Partition × (n - k).Partition ↦ Odd x.2.2.parts.card)
      (fun _ _ ↦ Nat.not_even_iff_odd)]
    calc ∑ x ∈ (oddPairs n).filter (fun x ↦ Odd x.2.2.parts.card),
          (-1 : ℤ) ^ x.2.2.parts.card
        = ∑ _ ∈ (oddPairs n).filter (fun x ↦ Odd x.2.2.parts.card), (-1 : ℤ) :=
          Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2.neg_one_pow
      _ = -(((oddPairs n).filter (fun x ↦ Odd x.2.2.parts.card)).card : ℤ) := by simp
  rw [heven, hodd, sub_eq_add_neg]

/-- Generating series of `oddPairParityDiffCount`. -/
@[expose] noncomputable def oddPairParityDiffSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (oddPairParityDiffCount n : R)

theorem oddPairParityDiffSeries_def (R : Type*) [CommRing R] :
    oddPairParityDiffSeries R = PowerSeries.mk fun n ↦ (oddPairParityDiffCount n : R) :=
  rfl

@[simp, grind =]
theorem coeff_oddPairParityDiffSeries (R : Type*) [CommRing R] (n : ℕ) :
    (oddPairParityDiffSeries R).coeff n = (oddPairParityDiffCount n : R) :=
  PowerSeries.coeff_mk n _

/-- Factorization `oddPairParityDiffSeries R = oddsSeries R * rescale (-1) (oddsSeries R)`. -/
theorem oddPairParityDiffSeries_eq_oddsSeries_mul_rescale_oddsSeries (R : Type*) [CommRing R] :
    oddPairParityDiffSeries R =
      Nat.Partition.oddsSeries R * PowerSeries.rescale (-1) (Nat.Partition.oddsSeries R) := by
  ext n
  rw [coeff_oddPairParityDiffSeries, PowerSeries.coeff_mul,
    oddPairParityDiffCount_eq_sum_neg_one_pow, oddPairs_def, Finset.sum_sigma,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Int.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_product]
  have hinner : ∀ α ∈ Nat.Partition.odds k,
      (∑ β ∈ Nat.Partition.odds (n - k), (-1 : ℤ) ^ β.parts.card) =
        (-1 : ℤ) ^ (n - k) * ((Nat.Partition.odds (n - k)).card : ℤ) := fun _ _ ↦ by
    have hc : ∀ β ∈ Nat.Partition.odds (n - k),
        (-1 : ℤ) ^ β.parts.card = (-1 : ℤ) ^ (n - k) :=
      fun β hβ ↦ neg_one_pow_card_of_mem_odds hβ
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul,
    Nat.Partition.coeff_oddsSeries, PowerSeries.coeff_rescale, Nat.Partition.coeff_oddsSeries]
  push_cast
  ring

private theorem rescale_neg_one_expand_two {R : Type*} [CommRing R] (f : R⟦X⟧) :
    PowerSeries.rescale (-1 : R) (PowerSeries.expand 2 (NeZero.ne 2) f) =
      PowerSeries.expand 2 (NeZero.ne 2) f := by
  ext n
  rw [PowerSeries.coeff_rescale, coeff_expand_two_eq_ite]
  by_cases hn : Even n
  · rw [ite_eq_left hn, hn.neg_one_pow, one_mul]
  · rw [ite_eq_right hn, mul_zero]

/-- **Ballantine–Welch odd-pair parity-difference identity** in generating-series form:
`oddPairParityDiffSeries R = expand 2 (distinctsSeries R)`. -/
theorem oddPairParityDiffSeries_eq_expand_two_distinctsSeries (R : Type*) [CommRing R] :
    oddPairParityDiffSeries R =
      PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.distinctsSeries R) := by
  have hdist := Nat.Partition.distinctsSeries_eq_oddDistinctsSeries_mul_expand R
  conv_lhs at hdist => rw [← Nat.Partition.oddsSeries_eq_distinctsSeries R]
  have hres := congrArg (PowerSeries.rescale (-1 : R)) hdist
  rw [map_mul (PowerSeries.rescale (-1 : R)), rescale_neg_one_expand_two] at hres
  calc oddPairParityDiffSeries R
      = (Nat.Partition.oddsSeries R *
          PowerSeries.rescale (-1) (Nat.Partition.oddDistinctsSeries R)) *
          PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.distinctsSeries R) := by
          rw [oddPairParityDiffSeries_eq_oddsSeries_mul_rescale_oddsSeries, hres, mul_assoc]
    _ = PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.distinctsSeries R) := by
          rw [oddsSeries_mul_rescale_neg_one_oddDistinctsSeries, one_mul]

/-- **Ballantine–Welch odd-pair parity-difference identity**: for every $n \ge 0$, the parity
difference of odd-part partition pairs $(\alpha, \beta) \vdash n$ equals $q_{\mathrm{even}}(n)$. -/
theorem oddPairParityDiffCount_eq_evenDistinctsCount (n : ℕ) :
    oddPairParityDiffCount n = (evenDistinctsCount n : ℤ) := by
  have h := congrArg (PowerSeries.coeff n)
    (oddPairParityDiffSeries_eq_expand_two_distinctsSeries ℤ)
  rw [coeff_oddPairParityDiffSeries, coeff_expand_two_eq_ite] at h
  rw [evenDistinctsCount_eq_ite]
  by_cases hn : Even n
  · simpa [hn, distinctsCount_def] using h
  · simpa [hn] using h

/-- Generating-series identity
$\sum_{n \ge 0} p(n) X^n \cdot \sum_{k \ge 0} (-1)^{k(k+1)/2} X^{k(k+1)/2} =
\sum_{n \ge 0} q(n) X^{2n}$ over any commutative ring `R`, proved via Andrews' $\mathrm{ped}_{e,o}$
identity, splitting $\lambda = (\lambda^o, \lambda^e)$ and $\mu = (\mu^o, \mu^e)$, cancelling
$(\lambda^e, \mu^e)$ via Ballantine's involution $\psi$, and applying the Ballantine–Welch odd-pair
parity-difference identity. -/
theorem partitionSeries_mul_signedTriangularSeries (R : Type*) [CommRing R] :
    Nat.Partition.partitionSeries R * PowerSeries.signedTriangularSeries R =
      PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.distinctsSeries R) := by
  calc Nat.Partition.partitionSeries R * PowerSeries.signedTriangularSeries R
      = (Nat.Partition.oddsSeries R *
          PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.partitionSeries R)) *
        (PowerSeries.rescale (-1) (Nat.Partition.oddsSeries R) *
          PowerSeries.expand 2 (NeZero.ne 2) (distinctsAltSeries R)) := by
          rw [← partitionSeries_eq_oddsSeries_mul_expand_two,
            ← pedParityDiffSeries_eq_signedTriangularSeries,
            pedParityDiffSeries_eq_rescale_oddsSeries_mul_expand_distinctsAltSeries]
    _ = (Nat.Partition.oddsSeries R * PowerSeries.rescale (-1) (Nat.Partition.oddsSeries R)) *
          PowerSeries.expand 2 (NeZero.ne 2)
            (Nat.Partition.partitionSeries R * distinctsAltSeries R) := by
          rw [map_mul]; ring
    _ = oddPairParityDiffSeries R := by
          rw [partitionSeries_mul_distinctsAltSeries, map_one, mul_one,
            oddPairParityDiffSeries_eq_oddsSeries_mul_rescale_oddsSeries]
    _ = PowerSeries.expand 2 (NeZero.ne 2) (Nat.Partition.distinctsSeries R) :=
          oddPairParityDiffSeries_eq_expand_two_distinctsSeries R

end Papers.arxiv_2303_06764

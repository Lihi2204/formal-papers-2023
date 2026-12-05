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

public import Papers.arxiv_2312_02620.BoundedGapCuts

/-!
# Restricted Multiplicity, Divisibility, and Excludant-Threshold Partition Classes

Canonical finset definitions and membership characterizations for all partition classes studied in
Sections 1--4 of `main.tex` (`arXiv:2312.02620`, *On the
combinatorics of $r$-chain minimal and maximal excludants*, Bhoria--Eyyunni--Li).

## Main declarations

All declarations live in the `Papers.arxiv_2312_02620` namespace:
* Section 2 classes:
  `multiplesCountPartitions`, `largestRepeatingPart`, `largestRepeatingPartitions`,
  `partsGtMexChainPartitions`, `largestMultiple`, `largestMultipleCountPartitions`,
  `smallestRepeatingPart`, `smallestRepeatingPartitions`, `partsGtMaexChainPartitions`,
  and their `@[simp]` membership and order characterizations.
* Section 3 & 4 classes:
  `partsGtMexChainCount`, `maxPartModPartitions`, `minPartModPartitions`,
  `maexChainEqPartitions`, and their `@[simp]` membership lemmas.

## Source correspondence

* `main.tex` (`arXiv:2312.02620`):
  - Section 1 & Section 2 (, , lines 167--171, 219--222, 259, 317):
    `multiplesCountPartitions` ($E_{j,r}(n)$), `largestRepeatingPart`,
    `largestRepeatingPartitions` ($L_{j,r}(n)$), `partsGtMexChainPartitions`,
    `largestMultiple`, `largestMultipleCountPartitions` ($H_{j,r}(n)$),
    `smallestRepeatingPart`, `smallestRepeatingPartitions` ($S_{j,r}(n)$),
    `partsGtMaexChainPartitions`.
  - Section 3 (`M_r(n)`, , $G(\lambda)$, lines 376, 401, 453):
    `maxPartModPartitions`, `partsGtMexChainCount`.
  - Section 4 ($\mathcal{P}_r^+(m, n)$, $W_r(n)$, , lines 522, 577, 601):
    `maexChainEqPartitions`, `minPartModPartitions`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_02620

open Nat.Partition
open scoped BigOperators Finset

/-! ### Section 1: Divisibility and Repeating-Part Statistics -/

/-- The finset $E_{j, r}(n)$ of partitions of `n` having `j` parts (counted with multiplicity)
divisible by `r`. -/
def multiplesCountPartitions (n r j : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦ (p.parts.filter (r ∣ ·)).card = j

/-- Definitional unfolding of `multiplesCountPartitions`. -/
theorem multiplesCountPartitions_def (n r j : ℕ) :
    multiplesCountPartitions n r j =
      Finset.univ.filter fun p ↦ (p.parts.filter (r ∣ ·)).card = j := by rfl

@[simp, grind =] theorem mem_multiplesCountPartitions {n r j : ℕ} {p : n.Partition} :
    p ∈ multiplesCountPartitions n r j ↔ (p.parts.filter (r ∣ ·)).card = j := by
  simp [multiplesCountPartitions_def]

/-- The largest $r$-repeating part of `p` (largest part size occurring at least `r` times in
`p.parts`), or `0` if every integer occurs fewer than `r` times in `p.parts`. -/
def largestRepeatingPart {n : ℕ} (r : ℕ) (p : n.Partition) : ℕ :=
  ((p.parts.toFinset.filter fun t ↦ r ≤ p.parts.count t).max).getD 0

/-- Definitional unfolding of `largestRepeatingPart`. -/
theorem largestRepeatingPart_def {n : ℕ} (r : ℕ) (p : n.Partition) :
    largestRepeatingPart r p =
      ((p.parts.toFinset.filter fun t ↦ r ≤ p.parts.count t).max).getD 0 := by rfl

/-- `largestRepeatingPart r p = 0` iff `p ∈ countRestricted n r`. -/
theorem largestRepeatingPart_eq_zero_iff {n r : ℕ} {p : n.Partition} :
    largestRepeatingPart r p = 0 ↔ p ∈ countRestricted n r := by
  set S := p.parts.toFinset.filter fun t ↦ r ≤ p.parts.count t
  rw [countRestricted, Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
  rcases S.eq_empty_or_nonempty with hS | hS
  · have h0 : largestRepeatingPart r p = 0 := congrArg (fun T : Finset ℕ ↦ T.max.getD 0) hS
    simp only [h0, true_iff]; intro t ht
    by_contra! hge
    exact Finset.eq_empty_iff_forall_notMem.mp hS t
      (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ht, hge⟩)
  · have hmax : largestRepeatingPart r p = S.max' hS := by
      rw [largestRepeatingPart_def, ← Finset.coe_max' hS]; rfl
    have hmem := Finset.mem_filter.mp (Finset.max'_mem S hS)
    have hpos : 0 < S.max' hS := p.parts_pos (Multiset.mem_toFinset.mp hmem.1)
    rw [hmax]; refine ⟨fun h ↦ by omega, fun hall ↦ ?_⟩
    have hlt := hall (S.max' hS) (Multiset.mem_toFinset.mp hmem.1)
    have hge := hmem.2; omega

/-- For `0 < r` and `0 < j`, `largestRepeatingPart r p = j` iff `r ≤ p.parts.count j` and every
`t > j` satisfies `p.parts.count t < r`. -/
theorem largestRepeatingPart_eq_iff_of_pos {n r j : ℕ} (hr : 0 < r) (hj : 0 < j)
    {p : n.Partition} :
    largestRepeatingPart r p = j ↔
      r ≤ p.parts.count j ∧ ∀ t, j < t → p.parts.count t < r := by
  set S := p.parts.toFinset.filter fun t ↦ r ≤ p.parts.count t
  constructor
  · rintro rfl
    rcases S.eq_empty_or_nonempty with hS | hS
    · have h0 : largestRepeatingPart r p = 0 := congrArg (fun T : Finset ℕ ↦ T.max.getD 0) hS
      omega
    · have hmax : largestRepeatingPart r p = S.max' hS := by
        rw [largestRepeatingPart_def, ← Finset.coe_max' hS]; rfl
      rw [hmax]
      refine ⟨(Finset.mem_filter.mp (Finset.max'_mem S hS)).2, fun t ht ↦ ?_⟩
      by_contra! hge
      have ht_mem : t ∈ p.parts := Multiset.count_pos.mp (lt_of_lt_of_le hr hge)
      have htS : t ∈ S := Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ht_mem, hge⟩
      exact (Finset.le_max' S t htS).not_gt ht
  · rintro ⟨hge, hlt⟩
    have hj_mem : j ∈ p.parts := Multiset.count_pos.mp (lt_of_lt_of_le hr hge)
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hj_mem, hge⟩
    have hne : S.Nonempty := ⟨j, hjS⟩
    have hmax : largestRepeatingPart r p = S.max' hne := by
      rw [largestRepeatingPart_def, ← Finset.coe_max' hne]; rfl
    rw [hmax]; refine le_antisymm ?_ (Finset.le_max' S j hjS)
    by_contra! hgt
    have hm := (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
    exact (hlt (S.max' hne) hgt).not_ge hm

/-- The finset $L_{j, r}(n)$ of partitions of `n` whose largest $r$-repeating part equals `j`. -/
def largestRepeatingPartitions (n r j : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦ largestRepeatingPart r p = j

/-- Definitional unfolding of `largestRepeatingPartitions`. -/
theorem largestRepeatingPartitions_def (n r j : ℕ) :
    largestRepeatingPartitions n r j =
      Finset.univ.filter fun p ↦ largestRepeatingPart r p = j := by rfl

@[simp, grind =] theorem mem_largestRepeatingPartitions {n r j : ℕ} {p : n.Partition} :
    p ∈ largestRepeatingPartitions n r j ↔ largestRepeatingPart r p = j := by
  simp [largestRepeatingPartitions_def]

/-- The finset of partitions of `n` having `j` parts strictly greater than `mexChain p (r - 1)`. -/
noncomputable def partsGtMexChainPartitions (n r j : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦ (p.parts.filter (mexChain p (r - 1) < ·)).card = j

/-- Definitional unfolding of `partsGtMexChainPartitions`. -/
theorem partsGtMexChainPartitions_def (n r j : ℕ) :
    partsGtMexChainPartitions n r j =
      Finset.univ.filter fun p ↦ (p.parts.filter (mexChain p (r - 1) < ·)).card = j := by rfl

@[simp, grind =] theorem mem_partsGtMexChainPartitions {n r j : ℕ} {p : n.Partition} :
    p ∈ partsGtMexChainPartitions n r j ↔
      (p.parts.filter (mexChain p (r - 1) < ·)).card = j := by
  simp [partsGtMexChainPartitions_def]

/-- The largest part of `p` divisible by `r`, or `0` if `p` has no part divisible by `r`. -/
def largestMultiple {n : ℕ} (r : ℕ) (p : n.Partition) : ℕ :=
  ((p.parts.toFinset.filter (r ∣ ·)).max).getD 0

/-- Definitional unfolding of `largestMultiple`. -/
theorem largestMultiple_def {n : ℕ} (r : ℕ) (p : n.Partition) :
    largestMultiple r p = ((p.parts.toFinset.filter (r ∣ ·)).max).getD 0 := by rfl

/-- Characterization of `largestMultiple r p = m` for `0 < m`: `m ∈ p.parts`, `r ∣ m`, and every
multiple of `r` in `p.parts` is at most `m`. -/
theorem largestMultiple_eq_iff_of_pos {n r m : ℕ} (hm : 0 < m) {p : n.Partition} :
    largestMultiple r p = m ↔
      m ∈ p.parts ∧ r ∣ m ∧ ∀ x ∈ p.parts, r ∣ x → x ≤ m := by
  set S := p.parts.toFinset.filter (r ∣ ·)
  constructor
  · rintro rfl
    rcases S.eq_empty_or_nonempty with hS | hS
    · have h0 : largestMultiple r p = 0 := congrArg (fun T : Finset ℕ ↦ T.max.getD 0) hS
      omega
    · have hmax : largestMultiple r p = S.max' hS := by
        rw [largestMultiple_def, ← Finset.coe_max' hS]; rfl
      rw [hmax]
      obtain ⟨hmem, hdvd⟩ := Finset.mem_filter.mp (Finset.max'_mem S hS)
      exact ⟨Multiset.mem_toFinset.mp hmem, hdvd, fun x hx hxd ↦
        Finset.le_max' S x (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hx, hxd⟩)⟩
  · rintro ⟨hm_mem, hm_dvd, hall⟩
    have hmS : m ∈ S := Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hm_mem, hm_dvd⟩
    have hne : S.Nonempty := ⟨m, hmS⟩
    have hmax : largestMultiple r p = S.max' hne := by
      rw [largestMultiple_def, ← Finset.coe_max' hne]; rfl
    rw [hmax]; refine le_antisymm ?_ (Finset.le_max' S m hmS)
    obtain ⟨hx_mem, hx_dvd⟩ := Finset.mem_filter.mp (Finset.max'_mem S hne)
    exact hall _ (Multiset.mem_toFinset.mp hx_mem) hx_dvd

/-- The finset $H_{j, r}(n)$ of partitions of `n` containing a multiple of `r` whose largest
multiple of `r` occurs `j` times. -/
def largestMultipleCountPartitions (n r j : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦ 0 < largestMultiple r p ∧ p.parts.count (largestMultiple r p) = j

/-- Definitional unfolding of `largestMultipleCountPartitions`. -/
theorem largestMultipleCountPartitions_def (n r j : ℕ) :
    largestMultipleCountPartitions n r j =
      Finset.univ.filter fun p ↦
        0 < largestMultiple r p ∧ p.parts.count (largestMultiple r p) = j := by rfl

@[simp, grind =] theorem mem_largestMultipleCountPartitions {n r j : ℕ} {p : n.Partition} :
    p ∈ largestMultipleCountPartitions n r j ↔
      0 < largestMultiple r p ∧ p.parts.count (largestMultiple r p) = j := by
  simp [largestMultipleCountPartitions_def]

/-- The smallest $r$-repeating part of `p` (smallest part size occurring at least `r` times in
`p.parts`), or `0` if every integer occurs fewer than `r` times in `p.parts`. -/
def smallestRepeatingPart {n : ℕ} (r : ℕ) (p : n.Partition) : ℕ :=
  ((p.parts.toFinset.filter fun t ↦ r ≤ p.parts.count t).min).getD 0

/-- Definitional unfolding of `smallestRepeatingPart`. -/
theorem smallestRepeatingPart_def {n : ℕ} (r : ℕ) (p : n.Partition) :
    smallestRepeatingPart r p =
      ((p.parts.toFinset.filter fun t ↦ r ≤ p.parts.count t).min).getD 0 := by rfl

/-- For `0 < r` and `0 < j`, `smallestRepeatingPart r p = j` iff `r ≤ p.parts.count j` and every
`t < j` satisfies `p.parts.count t < r`. -/
theorem smallestRepeatingPart_eq_iff_of_pos {n r j : ℕ} (hr : 0 < r) (hj : 0 < j)
    {p : n.Partition} :
    smallestRepeatingPart r p = j ↔
      r ≤ p.parts.count j ∧ ∀ t, t < j → p.parts.count t < r := by
  set S := p.parts.toFinset.filter fun t ↦ r ≤ p.parts.count t
  constructor
  · rintro rfl
    rcases S.eq_empty_or_nonempty with hS | hS
    · have h0 : smallestRepeatingPart r p = 0 := congrArg (fun T : Finset ℕ ↦ T.min.getD 0) hS
      omega
    · have hmin : smallestRepeatingPart r p = S.min' hS := by
        rw [smallestRepeatingPart_def, ← Finset.coe_min' hS]; rfl
      rw [hmin]
      refine ⟨(Finset.mem_filter.mp (Finset.min'_mem S hS)).2, fun t ht ↦ ?_⟩
      by_contra! hge
      have ht_mem : t ∈ p.parts := Multiset.count_pos.mp (lt_of_lt_of_le hr hge)
      have htS : t ∈ S := Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ht_mem, hge⟩
      exact (Finset.min'_le S t htS).not_gt ht
  · rintro ⟨hge, hlt⟩
    have hj_mem : j ∈ p.parts := Multiset.count_pos.mp (lt_of_lt_of_le hr hge)
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hj_mem, hge⟩
    have hne : S.Nonempty := ⟨j, hjS⟩
    have hmin : smallestRepeatingPart r p = S.min' hne := by
      rw [smallestRepeatingPart_def, ← Finset.coe_min' hne]; rfl
    rw [hmin]; refine le_antisymm (Finset.min'_le S j hjS) ?_
    by_contra! hlt_min
    have hm := (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
    exact (hlt (S.min' hne) hlt_min).not_ge hm

/-- The finset $S_{j, r}(n)$ of partitions of `n` whose smallest $r$-repeating part equals `j`. -/
def smallestRepeatingPartitions (n r j : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦ smallestRepeatingPart r p = j

/-- Definitional unfolding of `smallestRepeatingPartitions`. -/
theorem smallestRepeatingPartitions_def (n r j : ℕ) :
    smallestRepeatingPartitions n r j =
      Finset.univ.filter fun p ↦ smallestRepeatingPart r p = j := by rfl

@[simp, grind =] theorem mem_smallestRepeatingPartitions {n r j : ℕ} {p : n.Partition} :
    p ∈ smallestRepeatingPartitions n r j ↔ smallestRepeatingPart r p = j := by
  simp [smallestRepeatingPartitions_def]

/-- The finset of partitions in $\mathcal{P}_{r - 1}^+(n)$ having `j` parts strictly greater than
`maexChain p (r - 1)`. -/
def partsGtMaexChainPartitions (n r j : ℕ) : Finset n.Partition :=
  (unboundedGapPartitions n (r - 1)).filter fun p ↦
    (p.parts.filter (maexChain p (r - 1) < ·)).card = j

/-- Definitional unfolding of `partsGtMaexChainPartitions`. -/
theorem partsGtMaexChainPartitions_def (n r j : ℕ) :
    partsGtMaexChainPartitions n r j =
      (unboundedGapPartitions n (r - 1)).filter fun p ↦
        (p.parts.filter (maexChain p (r - 1) < ·)).card = j := by rfl

@[simp, grind =] theorem mem_partsGtMaexChainPartitions {n r j : ℕ} {p : n.Partition} :
    p ∈ partsGtMaexChainPartitions n r j ↔
      p ∈ unboundedGapPartitions n (r - 1) ∧
        (p.parts.filter (maexChain p (r - 1) < ·)).card = j := by
  simp [partsGtMaexChainPartitions_def]

/-! ### Section 2: Modular Multiplicity and Excludant-Slice Classes -/

/-- Number of parts $G(\lambda)$ of `p` strictly greater than `mexChain p r`. -/
noncomputable def partsGtMexChainCount {n : ℕ} (p : n.Partition) (r : ℕ) : ℕ :=
  (p.parts.filter (mexChain p r < ·)).card

/-- Definitional unfolding of `partsGtMexChainCount`. -/
theorem partsGtMexChainCount_def {n : ℕ} (p : n.Partition) (r : ℕ) :
    partsGtMexChainCount p r = (p.parts.filter (mexChain p r < ·)).card := by rfl

/-- The finset of partitions of `n` counted by $M_m(n)$: every part strictly below the largest part
has multiplicity divisible by `m`, and when `0 < n`, the largest part has multiplicity not
divisible by `m` (with the empty partition included at `n = 0`). -/
def maxPartModPartitions (n m : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun β ↦
    (∀ t < β.largestPart, m ∣ β.parts.count t) ∧ (0 < n → ¬ m ∣ β.parts.count β.largestPart)

/-- Definitional unfolding of `maxPartModPartitions`. -/
theorem maxPartModPartitions_def (n m : ℕ) :
    maxPartModPartitions n m =
      Finset.univ.filter fun β ↦
        (∀ t < β.largestPart, m ∣ β.parts.count t) ∧
          (0 < n → ¬ m ∣ β.parts.count β.largestPart) := by rfl

@[simp, grind =] theorem mem_maxPartModPartitions {n m : ℕ} {β : n.Partition} :
    β ∈ maxPartModPartitions n m ↔
      (∀ t < β.largestPart, m ∣ β.parts.count t) ∧
        (0 < n → ¬ m ∣ β.parts.count β.largestPart) := by
  simp [maxPartModPartitions_def]

/-- The finset of partitions of `n` counted by $W_m(n)$: every integer strictly above
`β.smallestPart` has multiplicity divisible by `m` (including the empty partition at `n = 0`). -/
def minPartModPartitions (n m : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun β ↦ ∀ t ∈ β.parts, β.smallestPart < t → m ∣ β.parts.count t

/-- Definitional unfolding of `minPartModPartitions`. -/
theorem minPartModPartitions_def (n m : ℕ) :
    minPartModPartitions n m =
      Finset.univ.filter fun β ↦ ∀ t ∈ β.parts, β.smallestPart < t → m ∣ β.parts.count t := by rfl

@[simp, grind =] theorem mem_minPartModPartitions {n m : ℕ} {β : n.Partition} :
    β ∈ minPartModPartitions n m ↔ ∀ t, β.smallestPart < t → m ∣ β.parts.count t := by
  rw [minPartModPartitions_def, Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
  refine ⟨fun h t ht ↦ ?_, fun h t _ ht ↦ h t ht⟩
  by_cases hmem : t ∈ β.parts
  · exact h t hmem ht
  · rw [Multiset.count_eq_zero.mpr hmem]; exact dvd_zero m

/-- The subcollection $\mathcal{P}_r^+(m, n)$ of partitions in `unboundedGapPartitions n r` whose
$r$-chain maximal excludant equals `m`. -/
def maexChainEqPartitions (n r m : ℕ) : Finset n.Partition :=
  (unboundedGapPartitions n r).filter fun p ↦ maexChain p r = m

/-- Definitional unfolding of `maexChainEqPartitions`. -/
theorem maexChainEqPartitions_def (n r m : ℕ) :
    maexChainEqPartitions n r m =
      (unboundedGapPartitions n r).filter fun p ↦ maexChain p r = m := by rfl

@[simp, grind =] theorem mem_maexChainEqPartitions {n r m : ℕ} {p : n.Partition} :
    p ∈ maexChainEqPartitions n r m ↔ p ∈ unboundedGapPartitions n r ∧ maexChain p r = m := by
  simp [maexChainEqPartitions_def]

end Papers.arxiv_2312_02620

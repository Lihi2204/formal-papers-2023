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

/-!
# Combinatorial Operators and Bijections for $r$-Chain Minimal Excludants

Combinatorial operators, conjugate plateau lemmas, and bijections $\Psi$, $\Gamma$, and $\Gamma^*$
from Section 3 of `main.tex` (`arXiv:2312.02620`, *On the
combinatorics of $r$-chain minimal and maximal excludants*, Bhoria--Eyyunni--Li).

## Main declarations

* $\Psi$ operator: `psiTransferParts`, `psiRetainParts`,
  `psiTransferParts_add_psiRetainParts`, `psiUpperSum`, `psiLowerSum`, `psiUpper`, `psiLower`,
  `psiPair`, `psiUpper_mem_countRestricted_of_forall_le`, `psiUpper_mem_countRestricted`,
  `largestPart_psiLower`, `count_psiLower_largestPart`, `dvd_count_psiLower_of_lt_largestPart`,
  `dvd_count_psiLower_of_ne_largestPart`.
* Bijection $\Gamma$: `partsGtMexChainCount_pos`,
  `add_one_le_count_conjugate_partsGtMexChainCount`,
  `count_conjugate_lt_of_partsGtMexChainCount_lt`,
  `getElem_conjugate_sort_eq_partsGtMexChainCount_iff`, `mexWeightedPairs`, `mexStrictModPairs`,
  `gammaForward`, `gammaBackward`, `gammaEquiv`,
  `sum_mexChain_add_omegaWeight_eq_sum_antidiagonal`, `gamma_inverse_subcase32_counterexample`.
* Conjugation and $\Gamma^*$: `residueClassPartitions`,
  `maxPartModConjugateEquiv`, `card_maxPartModPartitions_of_pos`, `mexShiftedPairs`,
  `coloredModPartitions`, `mexColoredStrictModPairs`, `gammaStarEquiv`,
  `sum_mexChain_add_pred_eq`, `sum_mexChain_add_pred_eq_sum_residueClassPartitions`,
  `sum_mexChain_add_omegaWeight_add_boundedGap`, `sum_mexChain_add_pred_eq_sum_mexChain_add`.

## Source correspondence

* `main.tex` (`arXiv:2312.02620`), Section 3, lines 391--477.

## Formalization Notes

* **Section 3, line 464 (`\Gamma^{-1}` Subcase 3.2 test)**: In `arXiv:2312.02620`, line 464
  identifies Subcase 3.2 solely by $\nu_\alpha(G(\lambda)) = r$. In Case 2 ($1 \le i <
  \mathrm{mex}(\lambda; r)$ on $\mathcal{P}_r^+(n)$), $\ell(\beta) > G(\lambda)$, so $\Psi$ moves
  $k \bmod (r + 1)$ copies of $G(\lambda)$ to $\alpha$; when $k \equiv r \pmod{r + 1}$,
  $\nu_\alpha(G(\lambda)) = r$ even though $(\alpha, \beta)$ came from Case 2 and no
  $j \in [\mathrm{mex}(\lambda; r), \mathrm{mex}(\lambda; r) + r - 1]$ satisfies
  $j - \mathrm{mex}(\lambda; r) \equiv k \pmod{r + 1}$ (`gamma_inverse_subcase32_counterexample`
  at $n = 7, r = 2, \lambda = (6, 1), i = 1$). `gammaBackward` tests $\lambda \in
  \mathcal{P}_r^+(n) \wedge \ell(\beta) = G(\lambda) \wedge \nu_\alpha(G(\lambda)) = r$.
-/

public section

namespace Papers.arxiv_2312_02620

open Nat.Partition
open scoped BigOperators Finset

/-! ### Section 1: The $\Psi$ Operator and Multiplicity-Transfer Lemmas -/

private theorem count_finset_sum_replicate (s : Multiset ℕ) (P : ℕ → Prop) [DecidablePred P]
    (f : ℕ → ℕ) (h0 : f 0 = 0) (x : ℕ) :
    (∑ t ∈ s.toFinset.filter P, Multiset.replicate (f (s.count t)) t).count x =
      if P x then f (s.count x) else 0 := by
  have hs : ∀ T : Finset ℕ, (∑ t ∈ T, Multiset.replicate (f (s.count t)) t).count x =
      ∑ t ∈ T, (Multiset.replicate (f (s.count t)) t).count x := fun T ↦ by
    induction T using Finset.induction_on with
    | empty => simp
    | insert _ _ ha ih => rw [Finset.sum_insert ha, Multiset.count_add, ih, Finset.sum_insert ha]
  rw [hs]; split_ifs with hPx
  · by_cases hx : x ∈ s
    · have hm := Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hx, hPx⟩
      rw [Finset.sum_eq_single x (fun t _ hne ↦ by simp [Multiset.count_replicate, hne])
        (fun hn ↦ absurd hm hn), Multiset.count_replicate_self]
    · rw [Multiset.count_eq_zero.mpr hx, h0]
      exact Finset.sum_eq_zero fun t ht ↦ by
        have hne : t ≠ x := fun h ↦ hx (h ▸ Multiset.mem_toFinset.mp (Finset.mem_filter.mp ht).1)
        simp [Multiset.count_replicate, hne]
  · exact Finset.sum_eq_zero fun t ht ↦ by
      have hne : t ≠ x := fun h ↦ hPx (h ▸ (Finset.mem_filter.mp ht).2)
      simp [Multiset.count_replicate, hne]

/-- Remainder copies of parts `< β.largestPart` transferred from `β` to `α` by $\Psi$. -/
def psiTransferParts (r : ℕ) {b : ℕ} (β : b.Partition) : Multiset ℕ :=
  ∑ t ∈ β.parts.toFinset.filter (· < β.largestPart),
    Multiset.replicate (β.parts.count t % (r + 1)) t

/-- Copies retained in `β` by $\Psi$: `β.largestPart` copies and `(r + 1)`-multiples below. -/
def psiRetainParts (r : ℕ) {b : ℕ} (β : b.Partition) : Multiset ℕ :=
  Multiset.replicate (β.parts.count β.largestPart) β.largestPart +
    ∑ t ∈ β.parts.toFinset.filter (· < β.largestPart),
      Multiset.replicate ((β.parts.count t / (r + 1)) * (r + 1)) t

@[simp] theorem count_psiTransferParts (r : ℕ) {b : ℕ} (β : b.Partition) (x : ℕ) :
    (psiTransferParts r β).count x =
      if x < β.largestPart then β.parts.count x % (r + 1) else 0 :=
  count_finset_sum_replicate β.parts (· < β.largestPart) (· % (r + 1)) (Nat.zero_mod _) x

@[simp] theorem count_psiRetainParts (r : ℕ) {b : ℕ} (β : b.Partition) (x : ℕ) :
    (psiRetainParts r β).count x =
      if x < β.largestPart then (β.parts.count x / (r + 1)) * (r + 1) else β.parts.count x := by
  rw [psiRetainParts, Multiset.count_add, count_finset_sum_replicate β.parts
    (· < β.largestPart) (fun c ↦ (c / (r + 1)) * (r + 1)) (by simp) x]
  split_ifs with hlt
  · rw [Multiset.count_replicate, ite_eq_right (by omega), zero_add]
  · rw [add_zero]; rcases eq_or_lt_of_le (Nat.le_of_not_lt hlt) with rfl | hgt
    · exact Multiset.count_replicate_self _ _
    · rw [Multiset.count_replicate, ite_eq_right (by omega),
        Multiset.count_eq_zero.mpr fun hx ↦ (le_largestPart_of_mem hx).not_gt hgt]

/-- Partitioning `β.parts` into transferred remainders and retained multiples under $\Psi$. -/
theorem psiTransferParts_add_psiRetainParts (r : ℕ) {b : ℕ} (β : b.Partition) :
    psiTransferParts r β + psiRetainParts r β = β.parts := by
  ext x; rw [Multiset.count_add, count_psiTransferParts, count_psiRetainParts]
  split_ifs <;> [rw [add_comm, mul_comm, Nat.div_add_mod]; exact zero_add _]

/-- Total size of the upper output $\Psi(\alpha)$. -/
def psiUpperSum (r : ℕ) {a b : ℕ} (_ : a.Partition) (β : b.Partition) : ℕ :=
  a + (psiTransferParts r β).sum

/-- Total size of the lower output $\Psi(\beta)$. -/
def psiLowerSum (r : ℕ) {b : ℕ} (β : b.Partition) : ℕ := (psiRetainParts r β).sum

/-- The sizes of $\Psi(\alpha)$ and $\Psi(\beta)$ sum to `a + b`. -/
theorem psiUpperSum_add_psiLowerSum (r : ℕ) {a b : ℕ} (α : a.Partition) (β : b.Partition) :
    psiUpperSum r α β + psiLowerSum r β = a + b := by
  rw [psiUpperSum, psiLowerSum, add_assoc, ← Multiset.sum_add,
    psiTransferParts_add_psiRetainParts, β.parts_sum]

/-- Upper partition $\Psi(\alpha)$ obtained by adjoining `psiTransferParts r β` to `α`. -/
def psiUpper (r : ℕ) {a b : ℕ} (α : a.Partition) (β : b.Partition) :
    (psiUpperSum r α β).Partition :=
  ⟨α.parts + psiTransferParts r β, fun hx ↦ (Multiset.mem_add.mp hx).elim α.parts_pos fun htr ↦
    β.parts_pos (psiTransferParts_add_psiRetainParts r β ▸ Multiset.mem_add.mpr (Or.inl htr)),
   by rw [Multiset.sum_add, α.parts_sum]; rfl⟩

@[simp] theorem psiUpper_parts (r : ℕ) {a b : ℕ} (α : a.Partition) (β : b.Partition) :
    (psiUpper r α β).parts = α.parts + psiTransferParts r β := by rfl

/-- Lower partition $\Psi(\beta)$ formed by `psiRetainParts r β`. -/
def psiLower (r : ℕ) {b : ℕ} (β : b.Partition) : (psiLowerSum r β).Partition :=
  ⟨psiRetainParts r β, fun hx ↦ β.parts_pos
    (psiTransferParts_add_psiRetainParts r β ▸ Multiset.mem_add.mpr (Or.inr hx)), rfl⟩

@[simp] theorem psiLower_parts (r : ℕ) {b : ℕ} (β : b.Partition) :
    (psiLower r β).parts = psiRetainParts r β := by rfl

/-- Paired operator $\Psi(\alpha, \beta) = (\Psi(\alpha), \Psi(\beta))$. -/
def psiPair (r : ℕ) {a b : ℕ} (α : a.Partition) (β : b.Partition) :
    (psiUpperSum r α β).Partition × (psiLowerSum r β).Partition := (psiUpper r α β, psiLower r β)

/-- Conservation of combined parts under $\Psi$. -/
theorem psiUpper_parts_add_psiLower_parts (r : ℕ) {a b : ℕ} (α : a.Partition) (β : b.Partition) :
    (psiUpper r α β).parts + (psiLower r β).parts = α.parts + β.parts := by
  rw [psiUpper_parts, psiLower_parts, add_assoc, psiTransferParts_add_psiRetainParts]

/-- If every part of `β` is at most every part of `α` and `α` is `(r + 1)`-strict, so is
`psiUpper r α β`. -/
theorem psiUpper_mem_countRestricted_of_forall_le {r a b : ℕ} {α : a.Partition} {β : b.Partition}
    (hle : ∀ x ∈ α.parts, ∀ y ∈ β.parts, y ≤ x) (hα : α ∈ countRestricted a (r + 1)) :
    psiUpper r α β ∈ countRestricted (psiUpperSum r α β) (r + 1) := by
  rw [countRestricted, Finset.mem_filter] at hα ⊢; refine ⟨Finset.mem_univ _, fun t _ ↦ ?_⟩
  rw [psiUpper_parts, Multiset.count_add, count_psiTransferParts]; split_ifs with hlt
  · have hb : 0 < b := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at hlt
    rw [Multiset.count_eq_zero.mpr fun ht ↦ (hle t ht _ (largestPart_mem_parts hb β)).not_gt hlt,
      zero_add]; exact Nat.mod_lt _ (Nat.succ_pos r)
  · rw [add_zero]; exact if ht : t ∈ α.parts then hα.2 t ht else by
      rw [Multiset.count_eq_zero.mpr ht]; exact Nat.succ_pos r

/-- If the smallest part of `α` is greater than or equal to the largest part of `β` and `α` is
`(r + 1)`-strict, then `psiUpper r α β` is `(r + 1)`-strict. -/
theorem psiUpper_mem_countRestricted {r a b : ℕ} {α : a.Partition} {β : b.Partition}
    (hle : β.largestPart ≤ α.smallestPart) (hα : α ∈ countRestricted a (r + 1)) :
    psiUpper r α β ∈ countRestricted (psiUpperSum r α β) (r + 1) :=
  psiUpper_mem_countRestricted_of_forall_le
    (fun _ hx _ hy ↦ (le_largestPart_of_mem hy).trans (hle.trans (smallestPart_le_of_mem hx))) hα

/-- The operator $\Psi$ preserves the largest part of `β`. -/
@[simp] theorem largestPart_psiLower (r : ℕ) {b : ℕ} (β : b.Partition) :
    (psiLower r β).largestPart = β.largestPart := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · have hp : (psiLower r β).parts = 0 := by
      ext x; simp [psiLower_parts, count_psiRetainParts, partition_zero_parts]
    have h0 : psiLowerSum r β = 0 := by rw [← (psiLower r β).parts_sum, hp, Multiset.sum_zero]
    exact (largestPart_eq_zero_iff.mpr h0).trans (largestPart_zero β).symm
  · rw [largestPart_eq_iff (largestPart_pos hb β)]
    refine ⟨Multiset.count_pos.mp ?_, fun x hx ↦ le_largestPart_of_mem
      (psiTransferParts_add_psiRetainParts r β ▸ Multiset.mem_add.mpr (Or.inr hx))⟩
    rw [psiLower_parts, count_psiRetainParts, ite_eq_right (lt_irrefl _)]
    exact Multiset.count_pos.mpr (largestPart_mem_parts hb β)

/-- The operator $\Psi$ preserves the multiplicity of `β.largestPart` in `psiLower r β`. -/
theorem count_psiLower_largestPart (r : ℕ) {b : ℕ} (β : b.Partition) :
    (psiLower r β).parts.count β.largestPart = β.parts.count β.largestPart := by
  rw [psiLower_parts, count_psiRetainParts, ite_eq_right (lt_irrefl _)]

/-- Every `t < (psiLower r β).largestPart` has multiplicity divisible by `r + 1` in
`psiLower r β`. -/
theorem dvd_count_psiLower_of_lt_largestPart (r : ℕ) {b : ℕ} (β : b.Partition) {t : ℕ}
    (ht : t < (psiLower r β).largestPart) : (r + 1) ∣ (psiLower r β).parts.count t := by
  rw [largestPart_psiLower] at ht
  rw [psiLower_parts, count_psiRetainParts, ite_eq_left ht]; exact dvd_mul_left (r + 1) _

/-- Every `t ≠ (psiLower r β).largestPart` has multiplicity divisible by `r + 1` in
`psiLower r β`. -/
theorem dvd_count_psiLower_of_ne_largestPart (r : ℕ) {b : ℕ} (β : b.Partition) {t : ℕ}
    (ht : t ≠ (psiLower r β).largestPart) : (r + 1) ∣ (psiLower r β).parts.count t := by
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · exact dvd_count_psiLower_of_lt_largestPart r β hlt
  · rw [largestPart_psiLower] at hgt
    rw [psiLower_parts, count_psiRetainParts, ite_eq_right (by omega),
      Multiset.count_eq_zero.mpr fun hm ↦ (le_largestPart_of_mem hm).not_gt hgt]
    exact dvd_zero (r + 1)

@[simp] theorem psiLowerSum_eq_zero_iff (r : ℕ) {b : ℕ} (β : b.Partition) :
    psiLowerSum r β = 0 ↔ b = 0 :=
  (largestPart_eq_zero_iff (p := psiLower r β)).symm.trans
    (by rw [largestPart_psiLower]; exact largestPart_eq_zero_iff)

/-! ### Section 2: Domain/Codomain Finsets and Conjugate Plateau Structure -/

/-- Pairs $(\lambda, i)$ with $1 \le i \le \mathrm{mex}(\lambda; r) + \omega_r(\lambda)$. -/
noncomputable def mexWeightedPairs (n r : ℕ) : Finset (Σ _ : n.Partition, ℕ) :=
  (Finset.univ : Finset n.Partition).sigma fun p ↦ Finset.Icc 1 (mexChain p r + omegaWeight r p)

@[simp, grind =] theorem mem_mexWeightedPairs {n r : ℕ} {x : Σ _ : n.Partition, ℕ} :
    x ∈ mexWeightedPairs n r ↔ 1 ≤ x.2 ∧ x.2 ≤ mexChain x.1 r + omegaWeight r x.1 := by
  simp [mexWeightedPairs]

/-- Antidiagonal pairs $(\alpha, \beta) \in \mathcal{D}_{r+1}(a) \times M_{r+1}(b)$, $a + b = n$. -/
def mexStrictModPairs (n r : ℕ) : Finset ((ab : ℕ × ℕ) × ab.1.Partition × ab.2.Partition) :=
  (Finset.antidiagonal n).sigma fun ab ↦
    countRestricted ab.1 (r + 1) ×ˢ maxPartModPartitions ab.2 (r + 1)

@[simp, grind =] theorem mem_mexStrictModPairs {n r : ℕ}
    {y : (ab : ℕ × ℕ) × ab.1.Partition × ab.2.Partition} :
    y ∈ mexStrictModPairs n r ↔ y.1.1 + y.1.2 = n ∧
      y.2.1 ∈ countRestricted y.1.1 (r + 1) ∧ y.2.2 ∈ maxPartModPartitions y.1.2 (r + 1) := by
  simp [mexStrictModPairs]

private theorem card_filter_ge_eq (s : Multiset ℕ) (L : ℕ) :
    (s.filter (L ≤ ·)).card = (s.filter (L < ·)).card + s.count L := by
  have hs := congrArg Multiset.card (Multiset.filter_add_not (L < ·) (s.filter (L ≤ ·))).symm
  have h1 : (s.filter (L ≤ ·)).filter (L < ·) = s.filter (L < ·) := by
    rw [Multiset.filter_filter]; exact Multiset.filter_congr fun _ _ ↦ by omega
  have h2 : (s.filter (L ≤ ·)).filter (fun x ↦ ¬ L < x) = s.filter (L = ·) := by
    rw [Multiset.filter_filter]; exact Multiset.filter_congr fun _ _ ↦ by omega
  rwa [Multiset.card_add, h1, h2, ← Multiset.count_eq_card_filter_eq] at hs

private theorem card_filter_mono {s : Multiset ℕ} {P Q : ℕ → Prop} [DecidablePred P]
    [DecidablePred Q] (h : ∀ x, P x → Q x) : (s.filter P).card ≤ (s.filter Q).card :=
  Multiset.card_le_card <| Multiset.le_iff_count.mpr fun a ↦ by
    simp only [Multiset.count_filter]; split_ifs with hp hq <;>
      [exact le_rfl; exact absurd (h a hp) hq; exact Nat.zero_le _; exact le_rfl]

private theorem card_upperCut_parts_le {n : ℕ} (q : n.Partition) (i : ℕ) :
    (upperCut q i).parts.card ≤ i - 1 := by
  rw [upperCut_parts, Multiset.coe_card]; exact List.length_take_le _ _

private theorem lt_getElem_sort_iff {n L j : ℕ} (q : n.Partition)
    (hj : j < (q.parts.sort (· ≥ ·)).length) :
    L < (q.parts.sort (· ≥ ·))[j] ↔ j < (q.parts.filter (L < ·)).card := by
  have hjc : j + 1 ≤ q.parts.card := by rw [← Multiset.length_sort (r := (· ≥ ·))]; omega
  have hlp := (largestPart_lowerCut (p := q) (i := j + 1) (Nat.succ_pos j) hjc).symm
  simp only [Nat.add_sub_cancel] at hlp
  have hUc := card_upperCut_parts (p := q) (i := j + 1) (by omega)
  have hc := congrArg Multiset.card (show (upperCut q (j + 1)).parts.filter (L < ·) +
      (lowerCut q (j + 1)).parts.filter (L < ·) = q.parts.filter (L < ·) by
    rw [← Multiset.filter_add, upperCut_parts_add_lowerCut_parts])
  rw [Multiset.card_add] at hc; rw [hlp]; refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
  · have hD_pos : 0 < lowerCutSum q (j + 1) := Nat.pos_of_ne_zero fun h0 ↦
      by rw [largestPart_eq_zero_iff.mpr h0] at hlt; omega
    have hm := largestPart_mem_parts hD_pos (lowerCut q (j + 1))
    have hU_eq : (upperCut q (j + 1)).parts.filter (L < ·) = (upperCut q (j + 1)).parts :=
      Multiset.filter_eq_self.mpr fun u hu ↦
        lt_of_lt_of_le hlt (forall_mem_lowerCut_le_of_mem_upperCut q (j + 1) u hu _ hm)
    have hD1 : 1 ≤ ((lowerCut q (j + 1)).parts.filter (L < ·)).card :=
      Multiset.card_pos_iff_exists_mem.mpr ⟨_, Multiset.mem_filter.mpr ⟨hm, hlt⟩⟩
    rw [hU_eq, hUc] at hc; omega
  · have hU_le : ((upperCut q (j + 1)).parts.filter (L < ·)).card ≤ j := by
      simpa only [hUc, Nat.add_sub_cancel] using
        Multiset.card_le_card (Multiset.filter_le _ (upperCut q (j + 1)).parts)
    obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp
      (show 0 < ((lowerCut q (j + 1)).parts.filter (L < ·)).card by omega)
    exact lt_of_lt_of_le (Multiset.mem_filter.mp hx).2
      (le_largestPart_of_mem (Multiset.mem_filter.mp hx).1)

private theorem getElem_sort_eq_iff {n L j : ℕ} (q : n.Partition) (hL : 0 < L)
    (hj : j < (q.parts.sort (· ≥ ·)).length) :
    (q.parts.sort (· ≥ ·))[j] = L ↔ (q.parts.filter (L < ·)).card ≤ j ∧
      j < (q.parts.filter (L < ·)).card + q.parts.count L := by
  have h1 := lt_getElem_sort_iff (L := L) q hj
  have h2 := lt_getElem_sort_iff (L := L - 1) q hj
  rw [show q.parts.filter (L - 1 < ·) = q.parts.filter (L ≤ ·) from
    Multiset.filter_congr fun _ _ ↦ by omega, card_filter_ge_eq] at h2; omega

private theorem mexChain_le_of_getElem_conjugate_eq {n r : ℕ} (p : n.Partition) {j : ℕ}
    (hjr : j + r < (p.conjugate.parts.sort (· ≥ ·)).length)
    (heq : (p.conjugate.parts.sort (· ≥ ·))[j] = (p.conjugate.parts.sort (· ≥ ·))[j + r]) :
    mexChain p r ≤ j + 1 := by
  rw [getElem_conjugate_parts_sort p (by omega), getElem_conjugate_parts_sort p hjr] at heq
  by_contra! hlt
  obtain ⟨x, hxI, hxp⟩ := exists_mem_parts_of_lt_mexChain (p := p) (r := r) (Nat.succ_pos j) hlt
  rw [Finset.mem_Ico] at hxI
  have h1 := card_filter_mono (s := p.parts) (P := (j + r < ·)) (Q := (x < ·)) fun _ _ ↦ by omega
  have h2 := card_filter_mono (s := p.parts) (P := (x ≤ ·)) (Q := (j < ·)) fun _ _ ↦ by omega
  rw [card_filter_ge_eq] at h2; have := Multiset.count_pos.mpr hxp; omega

private theorem upperCut_conjugate_mem_countRestricted {n r i : ℕ} {p : n.Partition}
    (hi : i ≤ mexChain p r + r) :
    upperCut p.conjugate i ∈ countRestricted (upperCutSum p.conjugate i) (r + 1) := by
  rw [countRestricted, Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun v hv ↦ ?_⟩
  by_contra! hge
  have hv_pos := (upperCut p.conjugate i).parts_pos hv
  have hsum := upperCut_parts_add_lowerCut_parts p.conjugate i
  have hD0 : p.conjugate.parts.filter (v < ·) =
      (upperCut p.conjugate i).parts.filter (v < ·) := by
    rw [← hsum, Multiset.filter_add, Multiset.filter_eq_nil.mpr fun y hy hvy ↦
      (forall_mem_lowerCut_le_of_mem_upperCut p.conjugate i v hv y hy).not_gt hvy, add_zero]
  let j := (p.conjugate.parts.filter (v < ·)).card
  have hU_le : j + (r + 1) ≤ i - 1 := by
    have hle := (Multiset.card_le_card (Multiset.filter_le (v ≤ ·)
      (upperCut p.conjugate i).parts)).trans (card_upperCut_parts_le p.conjugate i)
    rw [card_filter_ge_eq, ← hD0] at hle; omega
  have hvc : r + 1 ≤ p.conjugate.parts.count v := by
    have hc := congrArg (fun M : Multiset ℕ ↦ M.count v) hsum
    rw [Multiset.count_add] at hc; omega
  have hj_lt : j + r < (p.conjugate.parts.sort (· ≥ ·)).length := by
    rw [Multiset.length_sort]
    have := Multiset.card_le_card (Multiset.filter_le (v ≤ ·) p.conjugate.parts)
    rw [card_filter_ge_eq] at this; omega
  have h1 := (getElem_sort_eq_iff p.conjugate hv_pos (by omega : j < _)).mpr ⟨le_rfl, by omega⟩
  have h2 := (getElem_sort_eq_iff p.conjugate hv_pos hj_lt).mpr ⟨by omega, by omega⟩
  have := mexChain_le_of_getElem_conjugate_eq p hj_lt (h1.trans h2.symm); omega

/-- For any `p ∈ unboundedGapPartitions n r` with `0 < r`, `partsGtMexChainCount p r > 0`. -/
theorem partsGtMexChainCount_pos {n r : ℕ} (hr : 0 < r) {p : n.Partition}
    (hp : p ∈ unboundedGapPartitions n r) : 0 < partsGtMexChainCount p r := by
  have hle := mexChain_add_le_largestPart_of_mem_unboundedGapPartitions hp
  have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; rw [largestPart_zero] at hle; omega
  rw [partsGtMexChainCount_def, Multiset.card_pos_iff_exists_mem]
  exact ⟨p.largestPart, Multiset.mem_filter.mpr ⟨largestPart_mem_parts hn p, by omega⟩⟩

private theorem card_conjugate_filter_gt_partsGtMexChainCount {n r : ℕ} (hr : 0 < r)
    {p : n.Partition} (hp : p ∈ unboundedGapPartitions n r) :
    (p.conjugate.parts.filter (partsGtMexChainCount p r < ·)).card = mexChain p r - 1 := by
  have hm := mexChain_pos p r
  have hle := mexChain_add_le_largestPart_of_mem_unboundedGapPartitions hp
  have hsl := length_conjugate_parts_sort p
  have h1 : ¬ partsGtMexChainCount p r <
      (p.conjugate.parts.sort (· ≥ ·))[mexChain p r - 1]'(by omega) := by
    rw [getElem_conjugate_parts_sort p, card_filter_pred_lt_parts p hm, partsGtMexChainCount_def,
      Multiset.count_eq_zero.mpr (notMem_parts_of_mem_Ico_mexChain
        (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)), add_zero]; exact lt_irrefl _
  rw [lt_getElem_sort_iff] at h1
  rcases eq_or_lt_of_le (Nat.one_le_of_lt hm) with hm1 | hm2
  · omega
  · have h2 : partsGtMexChainCount p r <
        (p.conjugate.parts.sort (· ≥ ·))[mexChain p r - 2]'(by omega) := by
      rw [getElem_conjugate_parts_sort p, show mexChain p r - 2 = (mexChain p r - 1) - 1 by omega,
        card_filter_pred_lt_parts p (by omega), card_filter_pred_lt_parts p hm,
        partsGtMexChainCount_def]
      have := Multiset.count_pos.mpr (pred_mexChain_mem_parts (p := p) (r := r) hm2); omega
    rw [lt_getElem_sort_iff] at h2; omega

/-- For `p ∈ unboundedGapPartitions n r` and `0 < r`, `partsGtMexChainCount p r` occurs at least
`r + 1` times in `p.conjugate.parts`. -/
theorem add_one_le_count_conjugate_partsGtMexChainCount {n r : ℕ} (hr : 0 < r) {p : n.Partition}
    (hp : p ∈ unboundedGapPartitions n r) :
    r + 1 ≤ p.conjugate.parts.count (partsGtMexChainCount p r) := by
  have hm := mexChain_pos p r
  have hle := mexChain_add_le_largestPart_of_mem_unboundedGapPartitions hp
  have hj : mexChain p r + r - 1 < (p.conjugate.parts.sort (· ≥ ·)).length := by
    rw [length_conjugate_parts_sort]; omega
  have heq : (p.conjugate.parts.sort (· ≥ ·))[mexChain p r + r - 1] =
      partsGtMexChainCount p r := by
    rw [getElem_conjugate_parts_sort p hj, partsGtMexChainCount_def]
    refine congrArg Multiset.card (Multiset.filter_congr fun x hx ↦
      ⟨fun _ ↦ by omega, fun _ ↦ ?_⟩)
    by_contra! hc; exact notMem_parts_of_mem_Ico_mexChain (p := p) (r := r)
      (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hx
  rw [getElem_sort_eq_iff p.conjugate (partsGtMexChainCount_pos hr hp) hj,
    card_conjugate_filter_gt_partsGtMexChainCount hr hp] at heq; omega

/-- For `p ∈ unboundedGapPartitions n r` and `0 < r`, every `v > partsGtMexChainCount p r` occurs
fewer than `r + 1` times in `p.conjugate.parts`. -/
theorem count_conjugate_lt_of_partsGtMexChainCount_lt {n r : ℕ} (hr : 0 < r) {p : n.Partition}
    (hp : p ∈ unboundedGapPartitions n r) {v : ℕ} (hv : partsGtMexChainCount p r < v) :
    p.conjugate.parts.count v < r + 1 := by
  by_contra! hge
  have hv_pos := lt_of_lt_of_le (partsGtMexChainCount_pos hr hp) hv.le
  let j := (p.conjugate.parts.filter (v < ·)).card
  have hj_le : j + (r + 1) ≤ mexChain p r - 1 := by
    rw [← card_conjugate_filter_gt_partsGtMexChainCount hr hp]
    have hm := card_filter_mono (s := p.conjugate.parts) (P := (v ≤ ·))
      (Q := (partsGtMexChainCount p r < ·)) fun _ hx ↦ lt_of_lt_of_le hv hx
    rw [card_filter_ge_eq] at hm; omega
  have hlen := length_conjugate_parts_sort p
  have hlp := mexChain_add_le_largestPart_of_mem_unboundedGapPartitions hp
  have hj_lt : j + r < (p.conjugate.parts.sort (· ≥ ·)).length := by omega
  have h1 := (getElem_sort_eq_iff p.conjugate hv_pos (by omega : j < _)).mpr ⟨le_rfl, by omega⟩
  have h2 := (getElem_sort_eq_iff p.conjugate hv_pos hj_lt).mpr ⟨by omega, by omega⟩
  have := mexChain_le_of_getElem_conjugate_eq p hj_lt (h1.trans h2.symm); omega

/-- In `p.conjugate.parts.sort (· ≥ ·)` for `p ∈ unboundedGapPartitions n r` (`0 < r`), entry `j`
equals `G = partsGtMexChainCount p r` iff `j ∈ [mexChain p r - 1, mexChain p r - 1 + k)`. -/
theorem getElem_conjugate_sort_eq_partsGtMexChainCount_iff {n r : ℕ} (hr : 0 < r)
    {p : n.Partition} (hp : p ∈ unboundedGapPartitions n r) {j : ℕ}
    (hj : j < (p.conjugate.parts.sort (· ≥ ·)).length) :
    (p.conjugate.parts.sort (· ≥ ·))[j] = partsGtMexChainCount p r ↔
      mexChain p r - 1 ≤ j ∧
        j < mexChain p r - 1 + p.conjugate.parts.count (partsGtMexChainCount p r) := by
  rw [getElem_sort_eq_iff p.conjugate (partsGtMexChainCount_pos hr hp) hj,
    card_conjugate_filter_gt_partsGtMexChainCount hr hp]

/-! ### Section 3: Bijection $\Gamma$ and Source-Step Counterexample -/

private theorem cuts_at_threshold {n L c₁ c₂ i : ℕ} (q : n.Partition) (hL : 0 < L) (hc₂ : 0 < c₂)
    (hcnt : q.parts.count L = c₁ + c₂) (hi1 : 1 ≤ i)
    (hi : i - 1 = (q.parts.filter (L < ·)).card + c₁) :
    (lowerCut q i).largestPart = L ∧ (upperCut q i).parts.count L = c₁ ∧
      (lowerCut q i).parts.count L = c₂ ∧
      ∀ t < L, (lowerCut q i).parts.count t = q.parts.count t := by
  have hi_le : i ≤ q.parts.card := by
    have hle := Multiset.card_le_card (Multiset.filter_le (L ≤ ·) q.parts)
    rw [card_filter_ge_eq, hcnt] at hle; omega
  have hD_lp : (lowerCut q i).largestPart = L := by
    rw [largestPart_lowerCut hi1 hi_le]
    exact (getElem_sort_eq_iff q hL (by rw [Multiset.length_sort]; omega)).mpr
      ⟨by omega, by omega⟩
  have hD_pos : 0 < lowerCutSum q i := Nat.pos_of_ne_zero fun h0 ↦
    hL.ne' (hD_lp.symm.trans (largestPart_eq_zero_iff.mpr h0))
  have hL_mem := hD_lp ▸ largestPart_mem_parts hD_pos (lowerCut q i)
  have hsum := upperCut_parts_add_lowerCut_parts q i
  have hlt : ∀ t < L, (lowerCut q i).parts.count t = q.parts.count t := fun t ht ↦ by
    have h0 : (upperCut q i).parts.count t = 0 := Multiset.count_eq_zero.mpr fun hu ↦
      (forall_mem_lowerCut_le_of_mem_upperCut q i t hu _ hL_mem).not_gt ht
    have hc := congrArg (fun M : Multiset ℕ ↦ M.count t) hsum
    rw [Multiset.count_add, h0, zero_add] at hc; exact hc
  have hflt_ge : (upperCut q i).parts.filter (L ≤ ·) = (upperCut q i).parts :=
    Multiset.filter_eq_self.mpr fun u hu ↦
      forall_mem_lowerCut_le_of_mem_upperCut q i u hu _ hL_mem
  have hflt_gt : (upperCut q i).parts.filter (L < ·) = q.parts.filter (L < ·) := by
    have hD0 : (lowerCut q i).parts.filter (L < ·) = 0 :=
      Multiset.filter_eq_nil.mpr fun y hy hLy ↦
        (le_largestPart_of_mem hy).not_gt (by rwa [hD_lp])
    rw [← hsum, Multiset.filter_add, hD0, add_zero]
  have hU_card := (card_upperCut_parts (p := q) (by omega : i ≤ q.parts.card + 1)).symm
  rw [← hflt_ge, card_filter_ge_eq, hflt_gt] at hU_card
  have hcL := congrArg (fun M : Multiset ℕ ↦ M.count L) hsum; rw [Multiset.count_add] at hcL
  exact ⟨hD_lp, by omega, by omega, hlt⟩

private theorem cuts_unbounded_case3 {n r i : ℕ} (hr : 0 < r) {p : n.Partition}
    (hp : p ∈ unboundedGapPartitions n r) (hmi : mexChain p r ≤ i)
    (hir : i ≤ mexChain p r + r - 1) :
    (lowerCut p.conjugate i).largestPart = partsGtMexChainCount p r ∧
      (upperCut p.conjugate i).parts.count (partsGtMexChainCount p r) = i - mexChain p r ∧
      (lowerCut p.conjugate i).parts.count (partsGtMexChainCount p r) =
        p.conjugate.parts.count (partsGtMexChainCount p r) - (i - mexChain p r) := by
  have hk := add_one_le_count_conjugate_partsGtMexChainCount hr hp
  have hm := mexChain_pos p r
  have hc := card_conjugate_filter_gt_partsGtMexChainCount hr hp
  obtain ⟨h1, h2, h3, _⟩ := cuts_at_threshold p.conjugate (partsGtMexChainCount_pos hr hp)
    (i := i) (c₁ := i - mexChain p r)
    (c₂ := p.conjugate.parts.count (partsGtMexChainCount p r) - (i - mexChain p r))
    (by omega) (by omega) (by omega) (by rw [hc]; omega)
  exact ⟨h1, h2, h3⟩

private noncomputable def isSubcase32 {n : ℕ} (r : ℕ) (p : n.Partition) (i : ℕ) : Prop :=
  p ∈ unboundedGapPartitions n r ∧ mexChain p r ≤ i ∧
    (r + 1) ∣ (p.conjugate.parts.count (partsGtMexChainCount p r) - (i - mexChain p r))

private noncomputable instance instDecidableIsSubcase32 {n : ℕ} (r : ℕ) (p : n.Partition)
    (i : ℕ) : Decidable (isSubcase32 r p i) := Classical.propDecidable _

private noncomputable def gammaForwardParts {n : ℕ} (r : ℕ) (p : n.Partition) (i : ℕ) :
    Multiset ℕ × Multiset ℕ :=
  if isSubcase32 r p i then
    ((psiUpper r (upperCut p.conjugate i) (lowerCut p.conjugate i)).parts +
        Multiset.replicate (r - (i - mexChain p r)) (partsGtMexChainCount p r),
     (psiLower r (lowerCut p.conjugate i)).parts -
        Multiset.replicate (r - (i - mexChain p r)) (partsGtMexChainCount p r))
  else
    ((psiUpper r (upperCut p.conjugate i) (lowerCut p.conjugate i)).parts,
     (psiLower r (lowerCut p.conjugate i)).parts)

private theorem gammaForwardParts_spec {n r : ℕ} (hr : 0 < r) {p : n.Partition} {i : ℕ}
    (hx : ⟨p, i⟩ ∈ mexWeightedPairs n r) :
    let P := gammaForwardParts r p i
    P.1 + P.2 = p.conjugate.parts ∧ (∀ t, P.1.count t < r + 1) ∧
      (0 < P.2.sum → ∃ L ∈ P.2, (∀ u ∈ P.2, u ≤ L) ∧
        ¬ (r + 1) ∣ P.2.count L ∧ ∀ t < L, (r + 1) ∣ P.2.count t) ∧
      (isSubcase32 r p i → P.1.count (partsGtMexChainCount p r) = r ∧
        partsGtMexChainCount p r ∈ P.2 ∧ ∀ u ∈ P.2, u ≤ partsGtMexChainCount p r) := by
  dsimp only [gammaForwardParts]; have hx' := mem_mexWeightedPairs.mp hx; dsimp only at hx'
  have hw_le : omegaWeight r p ≤ r - 1 := by rw [omegaWeight_def]; split_ifs <;> omega
  have hpsiU := psiUpper_mem_countRestricted_of_forall_le (r := r)
    (forall_mem_lowerCut_le_of_mem_upperCut p.conjugate i)
    (upperCut_conjugate_mem_countRestricted (p := p) (r := r) (i := i) (by omega))
  split_ifs with h32
  · obtain ⟨hub, hmi, hdvd⟩ := h32
    obtain ⟨hD_lp, hU_cnt, hD_cnt⟩ := cuts_unbounded_case3 hr hub hmi (by omega)
    have hk := add_one_le_count_conjugate_partsGtMexChainCount hr hub
    have hlow_G : (psiLower r (lowerCut p.conjugate i)).parts.count
        (partsGtMexChainCount p r) =
        p.conjugate.parts.count (partsGtMexChainCount p r) - (i - mexChain p r) := by
      rw [← hD_lp, count_psiLower_largestPart, hD_lp, hD_cnt]
    have hsum : ((psiUpper r (upperCut p.conjugate i) (lowerCut p.conjugate i)).parts +
        Multiset.replicate (r - (i - mexChain p r)) (partsGtMexChainCount p r)) +
        ((psiLower r (lowerCut p.conjugate i)).parts -
          Multiset.replicate (r - (i - mexChain p r)) (partsGtMexChainCount p r)) =
        p.conjugate.parts := by
      rw [← upperCut_parts_add_lowerCut_parts p.conjugate i,
        ← psiUpper_parts_add_psiLower_parts r (upperCut p.conjugate i) (lowerCut p.conjugate i)]
      ext x; simp only [Multiset.count_add, Multiset.count_sub, Multiset.count_replicate]
      split_ifs with hxG <;> [subst hxG; skip] <;> omega
    have hcntG : ((psiUpper r (upperCut p.conjugate i) (lowerCut p.conjugate i)).parts +
        Multiset.replicate (r - (i - mexChain p r)) (partsGtMexChainCount p r)).count
        (partsGtMexChainCount p r) = r := by
      rw [Multiset.count_add, Multiset.count_replicate_self, psiUpper_parts, Multiset.count_add,
        count_psiTransferParts, hD_lp, ite_eq_right (lt_irrefl _), add_zero, hU_cnt]; omega
    have hG_in : partsGtMexChainCount p r ∈ (psiLower r (lowerCut p.conjugate i)).parts -
        Multiset.replicate (r - (i - mexChain p r)) (partsGtMexChainCount p r) := by
      rw [← Multiset.count_pos, Multiset.count_sub, Multiset.count_replicate_self, hlow_G]; omega
    have hleG : ∀ u ∈ (psiLower r (lowerCut p.conjugate i)).parts -
        Multiset.replicate (r - (i - mexChain p r)) (partsGtMexChainCount p r),
        u ≤ partsGtMexChainCount p r := fun u hu ↦ by
      have hc := Multiset.count_pos.mpr hu; rw [Multiset.count_sub] at hc
      have hle_lp := le_largestPart_of_mem (Multiset.count_pos.mp
        (show 0 < (psiLower r (lowerCut p.conjugate i)).parts.count u by omega))
      rwa [largestPart_psiLower, hD_lp] at hle_lp
    refine ⟨hsum, fun t ↦ ?_, fun _ ↦ ⟨partsGtMexChainCount p r, hG_in, hleG, ?_, ?_⟩,
      fun _ ↦ ⟨hcntG, hG_in, hleG⟩⟩
    · dsimp only; by_cases htG : t = partsGtMexChainCount p r
      · subst htG; rw [hcntG]; omega
      · rw [Multiset.count_add, Multiset.count_replicate, ite_eq_right (Ne.symm htG), add_zero]
        exact if h : t ∈ (psiUpper r (upperCut p.conjugate i) (lowerCut p.conjugate i)).parts
          then (Finset.mem_filter.mp hpsiU).2 t h
          else by rw [Multiset.count_eq_zero.mpr h]; exact Nat.succ_pos r
    · dsimp only; rw [Multiset.count_sub, Multiset.count_replicate_self, hlow_G]
      rintro ⟨q2, hq2⟩; obtain ⟨q1, hq1⟩ := hdvd
      have hle_dvd := Nat.le_of_dvd (by omega : 0 < r - (i - mexChain p r))
        ⟨q1 - q2, by rw [Nat.mul_sub, ← hq1, ← hq2]; omega⟩
      omega
    · intro t ht; dsimp only
      rw [Multiset.count_sub, Multiset.count_replicate, ite_eq_right (by omega), Nat.sub_zero]
      exact dvd_count_psiLower_of_lt_largestPart r _ (by rwa [largestPart_psiLower, hD_lp])
  · refine ⟨(psiUpper_parts_add_psiLower_parts r _ _).trans
      (upperCut_parts_add_lowerCut_parts p.conjugate i), fun t ↦ ?_, fun hpos ↦ ?_,
      fun h ↦ absurd h h32⟩
    · exact if ht : t ∈ (psiUpper r (upperCut p.conjugate i) (lowerCut p.conjugate i)).parts
        then (Finset.mem_filter.mp hpsiU).2 t ht
        else by rw [Multiset.count_eq_zero.mpr ht]; exact Nat.succ_pos r
    · dsimp only at hpos
      have hD_pos : 0 < lowerCutSum p.conjugate i := Nat.pos_of_ne_zero fun h0 ↦
        hpos.ne' ((psiLower r (lowerCut p.conjugate i)).parts_sum.trans
          ((psiLowerSum_eq_zero_iff r _).mpr h0))
      have hi_card : i ≤ p.conjugate.parts.card := by
        by_contra! hgt
        have h0 : (lowerCut p.conjugate i).parts.card = 0 := by
          rw [card_lowerCut_parts hx'.1]; omega
        exact hD_pos.ne' (by
          rw [← (lowerCut p.conjugate i).parts_sum, Multiset.card_eq_zero.mp h0, Multiset.sum_zero])
      refine ⟨(lowerCut p.conjugate i).largestPart,
        largestPart_psiLower r (lowerCut p.conjugate i) ▸
          largestPart_mem_parts hpos (psiLower r (lowerCut p.conjugate i)),
        fun u hu ↦ largestPart_psiLower r (lowerCut p.conjugate i) ▸ le_largestPart_of_mem hu, ?_,
        fun t ht ↦ dvd_count_psiLower_of_lt_largestPart r (lowerCut p.conjugate i)
          (largestPart_psiLower r (lowerCut p.conjugate i) ▸ ht)⟩
      rw [count_psiLower_largestPart]
      rcases lt_or_ge i (mexChain p r) with hlt_m | hge_m
      · intro hdvd; set L := (lowerCut p.conjugate i).largestPart
        have hL_pos := largestPart_pos hD_pos (lowerCut p.conjugate i)
        have hge_r1 : r + 1 ≤ (lowerCut p.conjugate i).parts.count L :=
          Nat.le_of_dvd (Multiset.count_pos.mpr (largestPart_mem_parts hD_pos _)) hdvd
        have hLP := largestPart_lowerCut (p := p.conjugate) hx'.1 hi_card
        have hbnd := (getElem_sort_eq_iff p.conjugate hL_pos
          (by rw [Multiset.length_sort]; omega)).mp hLP.symm
        have hge_all : i - 1 + (r + 1) ≤ (p.conjugate.parts.filter (L ≤ ·)).card := by
          rw [← upperCut_parts_add_lowerCut_parts p.conjugate i, Multiset.filter_add,
            Multiset.card_add, Multiset.filter_eq_self.mpr (fun u hu ↦
              forall_mem_lowerCut_le_of_mem_upperCut p.conjugate i u hu _
                (largestPart_mem_parts hD_pos _)),
            card_upperCut_parts (by omega), card_filter_ge_eq]; omega
        have hj_lt : i - 1 + r < (p.conjugate.parts.sort (· ≥ ·)).length := by
          rw [Multiset.length_sort]
          have := Multiset.card_le_card (Multiset.filter_le (L ≤ ·) p.conjugate.parts); omega
        have h2 := (getElem_sort_eq_iff p.conjugate hL_pos hj_lt).mpr
          ⟨by omega, by rw [← card_filter_ge_eq]; dsimp only [L] at hge_all; omega⟩
        have := mexChain_le_of_getElem_conjugate_eq p hj_lt (hLP.symm.trans h2.symm); omega
      · have hub : p ∈ unboundedGapPartitions n r := mem_unboundedGapPartitions.mpr fun hbg ↦ by
          rw [card_conjugate_parts p] at hi_card
          have := mem_boundedGapPartitions_iff_mexChain_eq.mp hbg; omega
        obtain ⟨hD_lp, _, hD_cnt⟩ := cuts_unbounded_case3 hr hub hge_m (by omega)
        rw [hD_lp, hD_cnt]; exact fun hd ↦ h32 ⟨hub, hge_m, hd⟩

private def mkPairVal {n : ℕ} (p : n.Partition) (P : Multiset ℕ × Multiset ℕ)
    (hsum : P.1 + P.2 = p.conjugate.parts) :
    (ab : ℕ × ℕ) × ab.1.Partition × ab.2.Partition :=
  ⟨(P.1.sum, P.2.sum),
    (⟨P.1, fun hx ↦ p.conjugate.parts_pos (hsum ▸ Multiset.mem_add.mpr (Or.inl hx)), rfl⟩,
     ⟨P.2, fun hx ↦ p.conjugate.parts_pos (hsum ▸ Multiset.mem_add.mpr (Or.inr hx)), rfl⟩)⟩

private theorem gammaForward_mem {n r : ℕ} (hr : 0 < r) (x : ↥(mexWeightedPairs n r)) :
    mkPairVal x.1.1 (gammaForwardParts r x.1.1 x.1.2) (gammaForwardParts_spec hr x.2).1 ∈
      mexStrictModPairs n r := by
  have hs := gammaForwardParts_spec hr x.2; rw [mem_mexStrictModPairs]; dsimp only [mkPairVal]
  refine ⟨by rw [← Multiset.sum_add, hs.1, x.1.1.conjugate.parts_sum],
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t _ ↦ hs.2.1 t⟩,
    mem_maxPartModPartitions.mpr ?_⟩
  rcases Nat.eq_zero_or_pos (gammaForwardParts r x.1.1 x.1.2).2.sum with h0 | hpos
  · exact ⟨fun t ht ↦ by rw [largestPart_eq_zero_iff.mpr h0] at ht; omega,
      fun hp ↦ absurd hp h0.not_gt⟩
  · obtain ⟨L, hLm, hLle, hnd, hdvd⟩ := hs.2.2.1 hpos
    have hlp := (largestPart_eq_iff
      (p := (mkPairVal x.1.1 (gammaForwardParts r x.1.1 x.1.2) hs.1).2.2)
      (x.1.1.conjugate.parts_pos (hs.1 ▸ Multiset.mem_add.mpr (Or.inr hLm)))).mpr ⟨hLm, hLle⟩
    dsimp only [mkPairVal] at hlp; rw [hlp]; exact ⟨hdvd, fun _ ↦ hnd⟩

/-- Forward bijection $\Gamma$ mapping `mexWeightedPairs n r` to `mexStrictModPairs n r`. -/
noncomputable def gammaForward (n : ℕ) {r : ℕ} (hr : 0 < r)
    (x : ↥(mexWeightedPairs n r)) : ↥(mexStrictModPairs n r) :=
  ⟨mkPairVal x.1.1 (gammaForwardParts r x.1.1 x.1.2) (gammaForwardParts_spec hr x.2).1,
   gammaForward_mem hr x⟩

private theorem gammaForward_fst_parts (n : ℕ) {r : ℕ} (hr : 0 < r)
    (x : ↥(mexWeightedPairs n r)) :
    (gammaForward n hr x).1.2.1.parts = (gammaForwardParts r x.1.1 x.1.2).1 := rfl

private theorem gammaForward_snd_parts (n : ℕ) {r : ℕ} (hr : 0 < r)
    (x : ↥(mexWeightedPairs n r)) :
    (gammaForward n hr x).1.2.2.parts = (gammaForwardParts r x.1.1 x.1.2).2 := rfl

private def combineParts {n a b : ℕ} (hab : a + b = n) (α : a.Partition) (β : b.Partition) :
    n.Partition :=
  ⟨α.parts + β.parts, fun hx ↦ (Multiset.mem_add.mp hx).elim α.parts_pos β.parts_pos,
    by rw [Multiset.sum_add, α.parts_sum, β.parts_sum, hab]⟩

private theorem parts_eq_zero_of_eq_zero {d : ℕ} (hd : d = 0) (β : d.Partition) :
    β.parts = 0 := by subst hd; exact partition_zero_parts β

private theorem sigma_prod_partition_ext {u v : (ab : ℕ × ℕ) × ab.1.Partition × ab.2.Partition}
    (h1 : u.2.1.parts = v.2.1.parts) (h2 : u.2.2.parts = v.2.2.parts) : u = v := by
  rcases u with ⟨⟨a₁, b₁⟩, α₁, β₁⟩; rcases v with ⟨⟨a₂, b₂⟩, α₂, β₂⟩
  dsimp only at α₁ β₁ α₂ β₂ h1 h2
  obtain rfl : a₁ = a₂ := by rw [← α₁.parts_sum, h1, α₂.parts_sum]
  obtain rfl : b₁ = b₂ := by rw [← β₁.parts_sum, h2, β₂.parts_sum]
  exact Sigma.ext rfl (heq_of_eq (Prod.ext (Nat.Partition.ext h1) (Nat.Partition.ext h2)))

private noncomputable def isImageSubcase32 {n a b : ℕ} (r : ℕ) (p : n.Partition)
    (α : a.Partition) (β : b.Partition) : Prop :=
  p ∈ unboundedGapPartitions n r ∧ β.largestPart = partsGtMexChainCount p r ∧
    α.parts.count (partsGtMexChainCount p r) = r

private noncomputable instance instDecidableIsImageSubcase32 {n a b : ℕ} (r : ℕ)
    (p : n.Partition) (α : a.Partition) (β : b.Partition) :
    Decidable (isImageSubcase32 r p α β) := Classical.propDecidable _

private noncomputable def gammaBackwardIndex {n a b : ℕ} (r : ℕ) (p : n.Partition)
    (α : a.Partition) (β : b.Partition) : ℕ :=
  if isImageSubcase32 r p α β then
    mexChain p r + p.conjugate.parts.count (partsGtMexChainCount p r) % (r + 1)
  else (α.parts.filter (β.largestPart ≤ ·)).card + 1

private theorem gammaBackwardIndex_mem {n r : ℕ} (hr : 0 < r) (y : ↥(mexStrictModPairs n r)) :
    let hy := mem_mexStrictModPairs.mp y.2
    let p := (combineParts hy.1 y.1.2.1 y.1.2.2).conjugate
    ⟨p, gammaBackwardIndex r p y.1.2.1 y.1.2.2⟩ ∈ mexWeightedPairs n r := by
  dsimp only [gammaBackwardIndex]; rw [mem_mexWeightedPairs]; dsimp only
  have hy := mem_mexStrictModPairs.mp y.2
  let α := y.1.2.1; let β := y.1.2.2; let p := (combineParts hy.1 α β).conjugate
  have hcp : p.conjugate.parts = α.parts + β.parts := by simp [p, combineParts]
  have hα_lt : ∀ t, α.parts.count t < r + 1 := fun t ↦
    if ht : t ∈ α.parts then (Finset.mem_filter.mp hy.2.1).2 t ht
    else by rw [Multiset.count_eq_zero.mpr ht]; exact Nat.succ_pos r
  split_ifs with h32
  · obtain ⟨hub, hβ_lp, hαG⟩ := h32
    have hm_pos := mexChain_pos p r; have hG_pos := partsGtMexChainCount_pos hr hub
    have hb_pos : 0 < y.1.1.2 := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [largestPart_eq_zero_iff.mpr h0] at hβ_lp; omega
    have hβ_nd := hβ_lp ▸ (mem_maxPartModPartitions.mp hy.2.2).2 hb_pos
    change ¬ (r + 1) ∣ β.parts.count (partsGtMexChainCount p r) at hβ_nd
    have hk_eq : p.conjugate.parts.count (partsGtMexChainCount p r) =
        r + β.parts.count (partsGtMexChainCount p r) := by rw [hcp, Multiset.count_add, hαG]
    have hmod_lt : p.conjugate.parts.count (partsGtMexChainCount p r) % (r + 1) < r := by
      have hlt := Nat.mod_lt (p.conjugate.parts.count (partsGtMexChainCount p r))
        (by omega : 0 < r + 1)
      by_contra! hge
      have hdm := Nat.div_add_mod (p.conjugate.parts.count (partsGtMexChainCount p r)) (r + 1)
      exact hβ_nd ⟨p.conjugate.parts.count (partsGtMexChainCount p r) / (r + 1), by omega⟩
    change 1 ≤ mexChain p r + p.conjugate.parts.count (partsGtMexChainCount p r) % (r + 1) ∧
      mexChain p r + p.conjugate.parts.count (partsGtMexChainCount p r) % (r + 1) ≤
        mexChain p r + omegaWeight r p
    rw [omegaWeight_of_mem_unboundedGapPartitions hub]; omega
  · refine ⟨Nat.succ_pos _, ?_⟩
    change (α.parts.filter (β.largestPart ≤ ·)).card + 1 ≤ mexChain p r + omegaWeight r p
    by_cases hbg : p ∈ boundedGapPartitions n r
    · rw [mem_boundedGapPartitions_iff_mexChain_eq.mp hbg, ← card_conjugate_parts p, hcp,
        Multiset.card_add]
      have := Multiset.card_le_card (Multiset.filter_le (β.largestPart ≤ ·) α.parts); omega
    · have hub := mem_unboundedGapPartitions.mpr hbg
      have hb_pos : 0 < y.1.1.2 := Nat.pos_of_ne_zero fun hb0 ↦ hbg <| by
        have hce : p.conjugate.parts = α.parts := by
          rw [hcp, parts_eq_zero_of_eq_zero hb0 β, add_zero]
        exact mem_boundedGapPartitions_iff_conjugate_mem_countRestricted.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t _ ↦ hce ▸ hα_lt t⟩)
      have hβL := Multiset.count_pos.mpr (largestPart_mem_parts hb_pos β)
      rw [omegaWeight_of_mem_unboundedGapPartitions hub]
      have hc_gt := card_conjugate_filter_gt_partsGtMexChainCount hr hub
      rcases lt_trichotomy β.largestPart (partsGtMexChainCount p r) with hlt | hLG | hgt
      · have hk := add_one_le_count_conjugate_partsGtMexChainCount hr hub
        rw [hcp, Multiset.count_add,
          Multiset.count_eq_zero.mpr (fun hm ↦ (le_largestPart_of_mem hm).not_gt hlt)] at hk
        have := hα_lt (partsGtMexChainCount p r); omega
      · have hα_ne : α.parts.count (partsGtMexChainCount p r) ≠ r := fun hc ↦ h32 ⟨hub, hLG, hc⟩
        have hβ_gt : β.parts.filter (partsGtMexChainCount p r < ·) = 0 :=
          Multiset.filter_eq_nil.mpr fun _ hx hGx ↦
            (le_largestPart_of_mem hx).not_gt (hLG.symm ▸ hGx)
        rw [hcp, Multiset.filter_add, hβ_gt, add_zero] at hc_gt
        rw [hLG, card_filter_ge_eq, hc_gt]
        have := hα_lt (partsGtMexChainCount p r); have := mexChain_pos p r; omega
      · have h1 := card_filter_mono (s := α.parts) (P := (β.largestPart ≤ ·))
          (Q := (partsGtMexChainCount p r < ·)) fun _ hLx ↦ lt_of_lt_of_le hgt hLx
        have h2 : β.parts.count β.largestPart ≤
            (β.parts.filter (partsGtMexChainCount p r < ·)).card := by
          rw [Multiset.count_eq_card_filter_eq]; exact card_filter_mono fun _ hx ↦ hx ▸ hgt
        rw [hcp, Multiset.filter_add, Multiset.card_add] at hc_gt; omega

/-- Repaired inverse $\Gamma^{-1}$ mapping `mexStrictModPairs n r` to `mexWeightedPairs n r`. -/
noncomputable def gammaBackward (n : ℕ) {r : ℕ} (hr : 0 < r)
    (y : ↥(mexStrictModPairs n r)) : ↥(mexWeightedPairs n r) :=
  let hy := mem_mexStrictModPairs.mp y.2
  let p := (combineParts hy.1 y.1.2.1 y.1.2.2).conjugate
  ⟨⟨p, gammaBackwardIndex r p y.1.2.1 y.1.2.2⟩, gammaBackwardIndex_mem hr y⟩

private theorem gammaBackward_gammaForward (n : ℕ) {r : ℕ} (hr : 0 < r)
    (x : ↥(mexWeightedPairs n r)) : gammaBackward n hr (gammaForward n hr x) = x := by
  rcases x with ⟨⟨p, i⟩, hx⟩; have hx' := mem_mexWeightedPairs.mp hx; dsimp only at hx'
  let y := gammaForward n hr ⟨⟨p, i⟩, hx⟩; have hspec := gammaForwardParts_spec hr hx
  have hp_eq : (combineParts (mem_mexStrictModPairs.mp y.2).1 y.1.2.1 y.1.2.2).conjugate = p := by
    rw [show combineParts (mem_mexStrictModPairs.mp y.2).1 y.1.2.1 y.1.2.2 = p.conjugate from
      Nat.Partition.ext hspec.1, conjugate_conjugate]
  apply Subtype.ext; dsimp only [gammaBackward]; apply Sigma.ext hp_eq; refine heq_of_eq ?_
  dsimp only [gammaBackwardIndex]; rw [hp_eq]
  by_cases h32 : isSubcase32 r p i
  · obtain ⟨hcntG, hG_in, hleG⟩ := hspec.2.2.2 h32
    have hβ_lp := (largestPart_eq_iff (p := y.1.2.2)
      (partsGtMexChainCount_pos hr h32.1)).mpr ⟨hG_in, hleG⟩
    rw [ite_eq_left ⟨h32.1, hβ_lp, hcntG⟩]; have hm_le := h32.2.1
    have hd_le : i - mexChain p r ≤ r - 1 := by
      have := omegaWeight_of_mem_unboundedGapPartitions h32.1; omega
    obtain ⟨q, hq⟩ := h32.2.2; have hk := add_one_le_count_conjugate_partsGtMexChainCount hr h32.1
    rw [show p.conjugate.parts.count (partsGtMexChainCount p r) =
        (i - mexChain p r) + (r + 1) * q by omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; omega
  · have hyα : y.1.2.1.parts =
        (psiUpper r (upperCut p.conjugate i) (lowerCut p.conjugate i)).parts := by
      rw [gammaForward_fst_parts, gammaForwardParts, ite_eq_right h32]
    have hyβ : y.1.2.2.parts = (psiLower r (lowerCut p.conjugate i)).parts := by
      rw [gammaForward_snd_parts, gammaForwardParts, ite_eq_right h32]
    have hyβ_lp : y.1.2.2.largestPart = (lowerCut p.conjugate i).largestPart := by
      rw [largestPart_def, hyβ, ← largestPart_def, largestPart_psiLower]
    have hnot_img : ¬ isImageSubcase32 r p y.1.2.1 y.1.2.2 := by
      rintro ⟨hub, hlp_eq, hcnt_r⟩; have hw := omegaWeight_of_mem_unboundedGapPartitions hub
      rcases lt_or_ge i (mexChain p r) with hlt_m | hge_m
      · have hle_lp := mexChain_add_le_largestPart_of_mem_unboundedGapPartitions hub
        have hD_lp := largestPart_lowerCut (p := p.conjugate) hx'.1
          (by rw [card_conjugate_parts p]; omega)
        have hgt : partsGtMexChainCount p r < (p.conjugate.parts.sort (· ≥ ·))[i - 1]'(by
            rw [length_conjugate_parts_sort]; omega) := by
          rw [lt_getElem_sort_iff, card_conjugate_filter_gt_partsGtMexChainCount hr hub]; omega
        rw [hyβ_lp, hD_lp] at hlp_eq; omega
      · obtain ⟨hD_lp, hU_cnt, _⟩ := cuts_unbounded_case3 hr hub hge_m (by omega)
        rw [hyα, psiUpper_parts, Multiset.count_add, count_psiTransferParts, hD_lp,
          ite_eq_right (lt_irrefl _), add_zero, hU_cnt] at hcnt_r; omega
    rw [ite_eq_right hnot_img, hyβ_lp]
    have hi_le : i ≤ p.conjugate.parts.card + 1 := by
      rw [card_conjugate_parts p]
      by_cases hbg : p ∈ boundedGapPartitions n r
      · rw [omegaWeight_of_mem_boundedGapPartitions hbg, add_zero,
          mem_boundedGapPartitions_iff_mexChain_eq.mp hbg] at hx'; exact hx'.2
      · have hub := mem_unboundedGapPartitions.mpr hbg
        have := omegaWeight_of_mem_unboundedGapPartitions hub
        have := mexChain_add_le_largestPart_of_mem_unboundedGapPartitions hub; omega
    have htr0 : (psiTransferParts r (lowerCut p.conjugate i)).filter
        ((lowerCut p.conjugate i).largestPart ≤ ·) = 0 :=
      Multiset.filter_eq_nil.mpr fun u hu _ ↦ by
        have hc := Multiset.count_pos.mpr hu
        rw [count_psiTransferParts, ite_eq_right (by omega)] at hc; omega
    have hU_flt : (upperCut p.conjugate i).parts.filter
        ((lowerCut p.conjugate i).largestPart ≤ ·) = (upperCut p.conjugate i).parts :=
      Multiset.filter_eq_self.mpr fun u hu ↦ by
        rcases Nat.eq_zero_or_pos (lowerCutSum p.conjugate i) with h0 | hpos
        · rw [largestPart_eq_zero_iff.mpr h0]; exact Nat.zero_le u
        · exact forall_mem_lowerCut_le_of_mem_upperCut p.conjugate i u hu _
            (largestPart_mem_parts hpos (lowerCut p.conjugate i))
    rw [hyα, psiUpper_parts, Multiset.filter_add, hU_flt, htr0, add_zero,
      card_upperCut_parts hi_le]; omega

private theorem psiLower_lowerCut_eq_replicate_add {n a b r c₂ i : ℕ} {p : n.Partition}
    {α : a.Partition} {β : b.Partition} (hcp : p.conjugate.parts = α.parts + β.parts)
    (hα : α ∈ countRestricted a (r + 1)) (hβ : β ∈ maxPartModPartitions b (r + 1))
    (hD_lp : (lowerCut p.conjugate i).largestPart = β.largestPart)
    (hD_L : (lowerCut p.conjugate i).parts.count β.largestPart = c₂)
    (hD_lt : ∀ t < β.largestPart,
      (lowerCut p.conjugate i).parts.count t = p.conjugate.parts.count t)
    (hc₂ : β.parts.count β.largestPart ≤ c₂) :
    (psiLower r (lowerCut p.conjugate i)).parts =
      Multiset.replicate (c₂ - β.parts.count β.largestPart) β.largestPart + β.parts := by
  ext t; rw [psiLower_parts, count_psiRetainParts, hD_lp, Multiset.count_add]
  rcases lt_trichotomy t β.largestPart with hlt | rfl | hgt
  · rw [ite_eq_left hlt, Multiset.count_replicate, ite_eq_right hlt.ne', zero_add, hD_lt t hlt,
      hcp, Multiset.count_add]
    obtain ⟨q, hq⟩ := (mem_maxPartModPartitions.mp hβ).1 t hlt
    have hαt : α.parts.count t < r + 1 := if hm : t ∈ α.parts
      then (Finset.mem_filter.mp hα).2 t hm
      else by rw [Multiset.count_eq_zero.mpr hm]; exact Nat.succ_pos r
    rw [hq, mul_comm (r + 1) q, Nat.add_mul_div_right _ _ (Nat.succ_pos r),
      Nat.div_eq_zero_iff.mpr (Or.inr hαt), zero_add, mul_comm]
  · rw [ite_eq_right (lt_irrefl _), Multiset.count_replicate_self, hD_L]; omega
  · rw [ite_eq_right (by omega), Multiset.count_replicate, ite_eq_right hgt.ne, zero_add,
      Multiset.count_eq_zero.mpr (fun hm ↦ (le_largestPart_of_mem hm).not_gt (hD_lp ▸ hgt)),
      Multiset.count_eq_zero.mpr (fun hm ↦ (le_largestPart_of_mem hm).not_gt hgt)]

private theorem gammaForward_gammaBackward (n : ℕ) {r : ℕ} (hr : 0 < r)
    (y : ↥(mexStrictModPairs n r)) : gammaForward n hr (gammaBackward n hr y) = y := by
  have hy := mem_mexStrictModPairs.mp y.2
  let α := y.1.2.1; let β := y.1.2.2; let p := (combineParts hy.1 α β).conjugate
  have hcp : p.conjugate.parts = α.parts + β.parts := by simp [p, combineParts]
  let x := gammaBackward n hr y
  suffices hβ_eq : (gammaForwardParts r p x.1.2).2 = β.parts by
    have hsum : (gammaForwardParts r p x.1.2).1 + (gammaForwardParts r p x.1.2).2 =
        p.conjugate.parts := (gammaForwardParts_spec hr x.2).1
    have hα_eq : (gammaForwardParts r p x.1.2).1 = α.parts := by
      ext t; have hc := congrArg (fun M : Multiset ℕ ↦ M.count t) (hsum.trans hcp)
      rw [Multiset.count_add, Multiset.count_add, hβ_eq] at hc; omega
    exact Subtype.ext (sigma_prod_partition_ext hα_eq hβ_eq)
  have hxm : x.1.2 ≤ mexChain p r + omegaWeight r p := (mem_mexWeightedPairs.mp x.2).2
  by_cases himg : isImageSubcase32 r p α β
  · have ⟨hub, hβ_lp, hαG⟩ := himg
    have hxi : x.1.2 = mexChain p r +
        p.conjugate.parts.count (partsGtMexChainCount p r) % (r + 1) := by
      change gammaBackwardIndex r p α β = _; rw [gammaBackwardIndex, ite_eq_left himg]
    have hk_ge := add_one_le_count_conjugate_partsGtMexChainCount hr hub
    have hmod_le := Nat.mod_le (p.conjugate.parts.count (partsGtMexChainCount p r)) (r + 1)
    have h32 : isSubcase32 r p x.1.2 := ⟨hub, hxi ▸ Nat.le_add_right _ _, by
      rw [hxi, Nat.add_sub_cancel_left]
      have hdm := Nat.div_add_mod (p.conjugate.parts.count (partsGtMexChainCount p r)) (r + 1)
      exact ⟨p.conjugate.parts.count (partsGtMexChainCount p r) / (r + 1), by omega⟩⟩
    rw [omegaWeight_of_mem_unboundedGapPartitions hub] at hxm
    have hm_pos := mexChain_pos p r
    have hc_gt := card_conjugate_filter_gt_partsGtMexChainCount hr hub
    obtain ⟨hD_lp, _, hD_cnt, hD_lt⟩ := cuts_at_threshold p.conjugate
      (partsGtMexChainCount_pos hr hub) (i := x.1.2) (c₁ := x.1.2 - mexChain p r)
      (c₂ := p.conjugate.parts.count (partsGtMexChainCount p r) - (x.1.2 - mexChain p r))
      (by omega) (by omega) (by omega) (by rw [hc_gt]; omega)
    have hk_ab : p.conjugate.parts.count (partsGtMexChainCount p r) =
        r + β.parts.count (partsGtMexChainCount p r) := by rw [hcp, Multiset.count_add, hαG]
    have hpsi := psiLower_lowerCut_eq_replicate_add hcp hy.2.1 hy.2.2
      (hD_lp.trans hβ_lp.symm) (by rw [hβ_lp]) (fun t ht ↦ hD_lt t (hβ_lp ▸ ht))
      (by rw [hβ_lp]; omega)
    rw [gammaForwardParts, ite_eq_left h32]; dsimp only; rw [hpsi, hβ_lp]; ext t
    simp only [Multiset.count_sub, Multiset.count_add, Multiset.count_replicate]
    split_ifs <;> omega
  · have hxi : x.1.2 = (α.parts.filter (β.largestPart ≤ ·)).card + 1 := by
      change gammaBackwardIndex r p α β = _; rw [gammaBackwardIndex, ite_eq_right himg]
    rcases Nat.eq_zero_or_pos y.1.1.2 with hb0 | hb_pos
    · have hβ0 := parts_eq_zero_of_eq_zero hb0 β
      have hce : p.conjugate.parts = α.parts := by rw [hcp, hβ0, add_zero]
      have hbg : p ∈ boundedGapPartitions n r :=
        mem_boundedGapPartitions_iff_conjugate_mem_countRestricted.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ht ↦
            hce ▸ (Finset.mem_filter.mp hy.2.1).2 t (hce ▸ ht)⟩)
      have hnot32 : ¬ isSubcase32 r p x.1.2 := fun h ↦ mem_unboundedGapPartitions.mp h.1 hbg
      rw [gammaForwardParts, ite_eq_right hnot32]; dsimp only
      rw [psiLower_parts, hβ0, hxi, largestPart_eq_zero_iff.mpr hb0,
        Multiset.filter_eq_self.mpr (fun _ _ ↦ Nat.zero_le _), ← hce]
      ext t; rw [count_psiRetainParts, lowerCut_card_succ_parts, Multiset.count_zero]
      split_ifs <;> simp
    · have hβ_gt0 : β.parts.filter (β.largestPart < ·) = 0 :=
        Multiset.filter_eq_nil.mpr fun _ hu hLu ↦ (le_largestPart_of_mem hu).not_gt hLu
      obtain ⟨hD_lp, _, hD_cnt, hD_lt⟩ := cuts_at_threshold p.conjugate (largestPart_pos hb_pos β)
        (i := x.1.2) (c₁ := α.parts.count β.largestPart) (c₂ := β.parts.count β.largestPart)
        (Multiset.count_pos.mpr (largestPart_mem_parts hb_pos β))
        (by rw [hcp, Multiset.count_add]) (by omega)
        (by rw [hxi, Nat.add_sub_cancel, card_filter_ge_eq, hcp,
              Multiset.filter_add, hβ_gt0, add_zero])
      have hnot32 : ¬ isSubcase32 r p x.1.2 := by
        rintro ⟨hub, hmi, hdvd⟩; rw [omegaWeight_of_mem_unboundedGapPartitions hub] at hxm
        obtain ⟨hG_lp, _, hG_cnt⟩ := cuts_unbounded_case3 hr hub hmi (by omega)
        rw [← hG_cnt, ← hD_lp.symm.trans hG_lp, hD_cnt] at hdvd
        exact (mem_maxPartModPartitions.mp hy.2.2).2 hb_pos hdvd
      rw [gammaForwardParts, ite_eq_right hnot32]; dsimp only
      rw [psiLower_lowerCut_eq_replicate_add hcp hy.2.1 hy.2.2 hD_lp hD_cnt hD_lt le_rfl,
        Nat.sub_self, Multiset.replicate_zero, zero_add]

/-- Combinatorial bijection $\Gamma$ between `mexWeightedPairs n r` and `mexStrictModPairs n r`
for `0 < r`. -/
noncomputable def gammaEquiv (n : ℕ) {r : ℕ} (hr : 0 < r) :
    ↥(mexWeightedPairs n r) ≃ ↥(mexStrictModPairs n r) :=
  ⟨gammaForward n hr, gammaBackward n hr, gammaBackward_gammaForward n hr,
    gammaForward_gammaBackward n hr⟩

@[simp] theorem gammaEquiv_apply (n : ℕ) {r : ℕ} (hr : 0 < r) (x : ↥(mexWeightedPairs n r)) :
    gammaEquiv n hr x = gammaForward n hr x := by rfl

@[simp] theorem gammaEquiv_symm_apply (n : ℕ) {r : ℕ} (hr : 0 < r)
    (y : ↥(mexStrictModPairs n r)) : (gammaEquiv n hr).symm y = gammaBackward n hr y := by rfl

/-- Exact coefficient identity proved bijectively via `gammaEquiv` (`0 < r`). -/
theorem sum_mexChain_add_omegaWeight_eq_sum_antidiagonal (n : ℕ) {r : ℕ} (hr : 0 < r) :
    (∑ p : n.Partition, (mexChain p r + omegaWeight r p)) =
      ∑ ab ∈ Finset.antidiagonal n,
        (countRestricted ab.1 (r + 1)).card * (maxPartModPartitions ab.2 (r + 1)).card := by
  have hL : (mexWeightedPairs n r).card =
      ∑ p : n.Partition, (mexChain p r + omegaWeight r p) := by
    rw [mexWeightedPairs, Finset.card_sigma]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
  have hR : (mexStrictModPairs n r).card = ∑ ab ∈ Finset.antidiagonal n,
      (countRestricted ab.1 (r + 1)).card * (maxPartModPartitions ab.2 (r + 1)).card := by
    rw [mexStrictModPairs, Finset.card_sigma]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.card_product _ _
  rw [← hL, ← hR]; simpa only [Fintype.card_coe] using Fintype.card_congr (gammaEquiv n hr)

private theorem gamma_inverse_subcase32_counterexample_of_eq (n : ℕ) (hn : n = 7) :
    ∃ x : ↥(mexWeightedPairs n 2),
      x.1.1 = ofSums n {6, 1} (by rw [hn]; rfl) ∧ x.1.2 = 1 ∧
      x.1.1 ∈ unboundedGapPartitions n 2 ∧
      mexChain x.1.1 2 = 2 ∧ partsGtMexChainCount x.1.1 2 = 1 ∧
      x.1.1.conjugate.parts.count 1 = 5 ∧ 5 % 3 = 2 ∧
      (gammaEquiv n two_pos x).1.2.1.parts = {1, 1} ∧
      (gammaEquiv n two_pos x).1.2.2.parts = {2, 1, 1, 1} ∧
      (gammaEquiv n two_pos x).1.2.1.parts.count (partsGtMexChainCount x.1.1 2) = 2 ∧
      ¬ ∃ j : ℕ, j ∈ Finset.Icc (mexChain x.1.1 2) (mexChain x.1.1 2 + 2 - 1) ∧
        (j - mexChain x.1.1 2) % 3 = x.1.1.conjugate.parts.count 1 % 3 := by
  let lam : n.Partition := ⟨{6, 1}, by decide, by rw [hn]; decide⟩
  have hlam : lam = ofSums n {6, 1} (by rw [hn]; rfl) := Nat.Partition.ext rfl
  have hparts : lam.parts = {6, 1} := rfl
  have hlp : lam.largestPart = 6 := by rw [largestPart_eq_iff (by omega), hparts]; simp
  have hsp : lam.smallestPart = 1 := by rw [smallestPart_eq_iff (by omega), hparts]; simp
  have hmaex : maexChain lam 2 = 5 :=
    (maexChain_eq_iff (by omega)).mpr ⟨by omega, by rw [hlp]; omega,
      fun m hm ↦ by rw [Finset.mem_Icc] at hm; rw [hparts]; simp; omega,
      fun _ _ h2 ↦ by rw [hlp] at h2; omega⟩
  have hub : lam ∈ unboundedGapPartitions n 2 :=
    (mem_unboundedGapPartitions_iff_maexChain_pos (by omega)).mpr (by omega)
  have hmex : mexChain lam 2 = 2 := mexChain_eq_iff.mpr ⟨by omega,
    fun m hm ↦ by rw [Finset.mem_Ico] at hm; rw [hparts]; simp; omega,
    fun j hj0 hj2 ↦ by obtain rfl : j = 1 := by omega
                       exact ⟨1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by rw [hparts]; simp⟩⟩
  have hG : partsGtMexChainCount lam 2 = 1 := by
    rw [partsGtMexChainCount_def, hmex, hparts]; rfl
  have hlen : (lam.parts.sort (· ≥ ·)).length = 2 := by rw [Multiset.length_sort, hparts]; rfl
  have hsort : lam.parts.sort (· ≥ ·) = [6, 1] := by
    have h0 := getElem_zero_parts_sort (by omega : 0 < n) lam
    have h1 := getElem_pred_length_parts_sort (by omega : 0 < n) lam
    rcases hs : lam.parts.sort (· ≥ ·) with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;>
      simp only [hs, List.length_cons, List.length_nil] at hlen <;> try omega
    simp only [hs, hlp, hsp] at h0 h1; exact congrArg₂ List.cons h0 (congrArg (· :: []) h1)
  have hcnt1 : lam.conjugate.parts.count 1 = 5 := by
    rw [count_conjugate_parts_eq_getD_sub lam (by omega), hsort]; rfl
  have hcnt2 : lam.conjugate.parts.count 2 = 1 := by
    rw [count_conjugate_parts_eq_getD_sub lam (by omega), hsort]; rfl
  have hcnt_gt : ∀ t, 3 ≤ t → lam.conjugate.parts.count t = 0 := fun t ht ↦
    count_conjugate_parts_of_length_lt lam (by omega)
  have hl_p : (lowerCut lam.conjugate 1).parts = lam.conjugate.parts := lowerCut_one_parts _
  have hl_lp : (lowerCut lam.conjugate 1).largestPart = 2 := by
    rw [largestPart_eq_iff (by omega), hl_p]
    refine ⟨Multiset.count_pos.mp (by omega), fun x hx ↦ ?_⟩
    by_contra! hgt; exact (Multiset.count_pos.mpr hx).ne' (hcnt_gt x (by omega))
  let pair0 : Σ _ : n.Partition, ℕ := ⟨lam, 1⟩
  have hmem : pair0 ∈ mexWeightedPairs n 2 := by
    rw [mem_mexWeightedPairs]; dsimp only [pair0]
    rw [hmex, omegaWeight_of_mem_unboundedGapPartitions hub]; omega
  let x0 : ↥(mexWeightedPairs n 2) := ⟨pair0, hmem⟩
  have hx0 : x0.1 = pair0 := rfl
  have hnot32 : ¬ isSubcase32 2 lam 1 := fun h ↦ by have := h.2.1; omega
  have himg_α : (gammaEquiv n two_pos x0).1.2.1.parts = {1, 1} := by
    rw [gammaEquiv_apply, gammaForward_fst_parts, hx0]; dsimp only [pair0]
    rw [gammaForwardParts, ite_eq_right hnot32]; dsimp only
    rw [psiUpper_parts, upperCut_one_parts, zero_add]; ext t
    rw [count_psiTransferParts, hl_lp, hl_p]
    rcases (by omega : t = 0 ∨ t = 1 ∨ 2 ≤ t) with rfl | rfl | ht2
    · rw [ite_eq_left (by omega),
        Multiset.count_eq_zero.mpr fun h0 ↦ (lam.conjugate.parts_pos h0).ne' rfl]; simp
    · rw [ite_eq_left (by omega), hcnt1]; simp
    · rw [ite_eq_right (by omega), Multiset.count_eq_zero.mpr (by simp; omega)]
  have himg_β : (gammaEquiv n two_pos x0).1.2.2.parts = {2, 1, 1, 1} := by
    rw [gammaEquiv_apply, gammaForward_snd_parts, hx0]; dsimp only [pair0]
    rw [gammaForwardParts, ite_eq_right hnot32]; dsimp only; rw [psiLower_parts]
    ext t; rw [count_psiRetainParts, hl_lp, hl_p]
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ 3 ≤ t) with rfl | rfl | rfl | ht3
    · rw [ite_eq_left (by omega),
        Multiset.count_eq_zero.mpr fun h0 ↦ (lam.conjugate.parts_pos h0).ne' rfl]; simp
    · rw [ite_eq_left (by omega), hcnt1]; simp
    · rw [ite_eq_right (by omega), hcnt2]; simp
    · rw [ite_eq_right (by omega), hcnt_gt t ht3, Multiset.count_eq_zero.mpr (by simp; omega)]
  refine ⟨x0, ?_, ?_, ?_, ?_, ?_, ?_, rfl, himg_α, himg_β, ?_, ?_⟩
  · rw [hx0]; exact hlam
  · rw [hx0]
  · rw [hx0]; exact hub
  · rw [hx0]; exact hmex
  · rw [hx0]; exact hG
  · rw [hx0]; exact hcnt1
  · rw [himg_α, hx0]; dsimp only [pair0]; rw [hG]; simp
  · rw [hx0]; dsimp only [pair0]; rw [hmex, hcnt1]
    rintro ⟨j, hj, hmod⟩; rw [Finset.mem_Icc] at hj; omega

/-- Concrete counterexample on `n = 7`, `r = 2`, `λ = (6, 1)`, `i = 1` showing that in Case 2
`G(λ)` can have multiplicity `r` in `α` even though `k ≡ r (mod r + 1)` and no
`j ∈ [mexChain λ r, mexChain λ r + r - 1]` satisfies
`(j - mexChain λ r) % (r + 1) = k % (r + 1)`. -/
theorem gamma_inverse_subcase32_counterexample :
    ∃ x : ↥(mexWeightedPairs 7 2),
      x.1.1 = ofSums 7 {6, 1} rfl ∧ x.1.2 = 1 ∧
      x.1.1 ∈ unboundedGapPartitions 7 2 ∧
      mexChain x.1.1 2 = 2 ∧ partsGtMexChainCount x.1.1 2 = 1 ∧
      x.1.1.conjugate.parts.count 1 = 5 ∧ 5 % 3 = 2 ∧
      (gammaEquiv 7 two_pos x).1.2.1.parts = {1, 1} ∧
      (gammaEquiv 7 two_pos x).1.2.2.parts = {2, 1, 1, 1} ∧
      (gammaEquiv 7 two_pos x).1.2.1.parts.count (partsGtMexChainCount x.1.1 2) = 2 ∧
      ¬ ∃ j : ℕ, j ∈ Finset.Icc (mexChain x.1.1 2) (mexChain x.1.1 2 + 2 - 1) ∧
        (j - mexChain x.1.1 2) % 3 = x.1.1.conjugate.parts.count 1 % 3 :=
  gamma_inverse_subcase32_counterexample_of_eq 7 rfl

/-! ### Section 4: Conjugation on $M_{r+1}(b)$ and Extended Bijection $\Gamma^*$ -/

private theorem card_univ_partition_zero : (Finset.univ : Finset (Nat.Partition 0)).card = 1 :=
  Finset.card_eq_one.mpr ⟨⟨0, by simp, rfl⟩, Finset.eq_singleton_iff_unique_mem.mpr
    ⟨Finset.mem_univ _, fun p _ ↦ Nat.Partition.ext (partition_zero_parts p)⟩⟩

/-- Partitions of `n` in which every part satisfies `x % M = m`. -/
def residueClassPartitions (n m M : ℕ) : Finset n.Partition :=
  Finset.univ.filter fun p ↦ ∀ x ∈ p.parts, x % M = m

/-- Definitional unfolding of `residueClassPartitions`. -/
theorem residueClassPartitions_def (n m M : ℕ) :
    residueClassPartitions n m M = Finset.univ.filter fun p ↦ ∀ x ∈ p.parts, x % M = m := by rfl

@[simp, grind =] theorem mem_residueClassPartitions {n m M : ℕ} {p : n.Partition} :
    p ∈ residueClassPartitions n m M ↔ ∀ x ∈ p.parts, x % M = m := by
  simp [residueClassPartitions_def]

@[simp] theorem card_residueClassPartitions_zero (m M : ℕ) :
    (residueClassPartitions 0 m M).card = 1 := by
  rw [Finset.eq_univ_of_forall (s := residueClassPartitions 0 m M) fun _ ↦ by simp,
    card_univ_partition_zero]

private theorem maxPartMod_conjugate_spec {b r : ℕ} (hb : 0 < b) {β : b.Partition}
    (hβ : β ∈ maxPartModPartitions b (r + 1)) :
    let m := β.conjugate.smallestPart % (r + 1)
    m ∈ Finset.Icc 1 r ∧ β.conjugate ∈ residueClassPartitions b m (r + 1) := by
  dsimp only; rw [mem_maxPartModPartitions] at hβ
  have hsp : β.conjugate.smallestPart = β.parts.count β.largestPart := by
    rw [← count_conjugate_parts_card hb β.conjugate, conjugate_conjugate, card_conjugate_parts]
  have hm_lt := Nat.mod_lt β.conjugate.smallestPart (by omega : 0 < r + 1)
  have hm_ne : β.conjugate.smallestPart % (r + 1) ≠ 0 :=
    fun h0 ↦ hβ.2 hb (hsp ▸ Nat.dvd_of_mod_eq_zero h0)
  refine ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, mem_residueClassPartitions.mpr ?_⟩
  let l := β.conjugate.parts.sort (· ≥ ·)
  have hl_ge : l.SortedGE := (Multiset.pairwise_sort β.conjugate.parts (· ≥ ·)).sortedGE
  have hl_len : l.length = β.largestPart := by rw [Multiset.length_sort, card_conjugate_parts]
  suffices h : ∀ d k (hk : k < l.length), l.length - 1 - k = d →
      l[k] % (r + 1) = β.conjugate.smallestPart % (r + 1) by
    intro x hx; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ((Multiset.mem_sort (· ≥ ·)).mpr hx)
    exact h (l.length - 1 - k) k hk rfl
  intro d; induction d with
  | zero =>
    intro k hk hd; obtain rfl : k = l.length - 1 := by omega
    exact congrArg (· % (r + 1)) (getElem_pred_length_parts_sort hb β.conjugate)
  | succ d ih =>
    intro k hk hd; have hk1 : k + 1 < l.length := by omega
    have hcnt : β.parts.count (k + 1) = l[k] - l[k + 1] := by
      have hc := count_conjugate_parts_of_lt_length β.conjugate (t := k + 1) (Nat.succ_pos k) hk1
      rwa [conjugate_conjugate] at hc
    obtain ⟨q, hq⟩ := hβ.1 (k + 1) (by omega)
    have hle := hl_ge.getElem_ge_getElem_of_le (hi := hk1) (hj := hk) (Nat.le_succ k)
    rw [show l[k] = l[k + 1] + (r + 1) * q by omega, Nat.add_mul_mod_self_left]
    exact ih (k + 1) hk1 (by omega)

private theorem residueClass_conjugate_spec {b r m : ℕ} (hb : 0 < b) (hm : m ∈ Finset.Icc 1 r)
    {π : b.Partition} (hπ : π ∈ residueClassPartitions b m (r + 1)) :
    π.conjugate ∈ maxPartModPartitions b (r + 1) ∧ π.smallestPart % (r + 1) = m := by
  rw [Finset.mem_Icc] at hm; have hπm := mem_residueClassPartitions.mp hπ
  refine ⟨mem_maxPartModPartitions.mpr ⟨fun t ht ↦ ?_, fun _ ↦ ?_⟩,
    hπm _ (smallestPart_mem_parts hb π)⟩
  · rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · rw [Multiset.count_eq_zero.mpr fun h0 ↦ (π.conjugate.parts_pos h0).ne' rfl]
      exact dvd_zero (r + 1)
    · rw [largestPart_conjugate, ← Multiset.length_sort (r := (· ≥ ·)) (s := π.parts)] at ht
      rw [count_conjugate_parts_of_lt_length π ht_pos ht]
      have h1 : (π.parts.sort (· ≥ ·))[t - 1]'(by omega) % (r + 1) = m :=
        hπm _ ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem _))
      have h2 : (π.parts.sort (· ≥ ·))[t]'ht % (r + 1) = m :=
        hπm _ ((Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem _))
      have hle := (Multiset.pairwise_sort π.parts (· ≥ ·)).sortedGE.getElem_ge_getElem_of_le
        (hi := ht) (hj := by omega) (by omega)
      have hd1 := Nat.div_add_mod ((π.parts.sort (· ≥ ·))[t - 1]'(by omega)) (r + 1)
      have hd2 := Nat.div_add_mod ((π.parts.sort (· ≥ ·))[t]'ht) (r + 1)
      exact ⟨(π.parts.sort (· ≥ ·))[t - 1] / (r + 1) - (π.parts.sort (· ≥ ·))[t] / (r + 1),
        by rw [Nat.mul_sub]; omega⟩
  · rw [largestPart_conjugate, count_conjugate_parts_card hb π]
    have := hπm _ (smallestPart_mem_parts hb π)
    exact fun hd ↦ by have := Nat.mod_eq_zero_of_dvd hd; omega

/-- Conjugation bijection for `0 < b` and `0 < r` between `maxPartModPartitions b (r + 1)` and
single-residue partitions in `residueClassPartitions b m (r + 1)` over `m ∈ [1, r]`. -/
def maxPartModConjugateEquiv {b r : ℕ} (hb : 0 < b) (_hr : 0 < r) :
    ↥(maxPartModPartitions b (r + 1)) ≃
      ↥((Finset.Icc 1 r).sigma fun m ↦ residueClassPartitions b m (r + 1)) where
  toFun β := ⟨⟨β.1.conjugate.smallestPart % (r + 1), β.1.conjugate⟩,
    Finset.mem_sigma.mpr (maxPartMod_conjugate_spec hb β.2)⟩
  invFun z := ⟨z.1.2.conjugate, (residueClass_conjugate_spec hb
    (Finset.mem_sigma.mp z.2).1 (Finset.mem_sigma.mp z.2).2).1⟩
  left_inv β := Subtype.ext (conjugate_conjugate β.1)
  right_inv z := by
    have hsp := (residueClass_conjugate_spec hb
      (Finset.mem_sigma.mp z.2).1 (Finset.mem_sigma.mp z.2).2).2
    apply Subtype.ext; rcases z with ⟨⟨m, π⟩, _⟩; dsimp only at hsp ⊢
    rw [conjugate_conjugate, hsp]

/-- For `0 < b` and `0 < r`, `M_{r+1}(b)` equals the sum over `m ∈ [1, r]` of
`(residueClassPartitions b m (r + 1)).card`. -/
theorem card_maxPartModPartitions_of_pos {b r : ℕ} (hb : 0 < b) (hr : 0 < r) :
    (maxPartModPartitions b (r + 1)).card =
      ∑ m ∈ Finset.Icc 1 r, (residueClassPartitions b m (r + 1)).card := by
  simpa only [Fintype.card_coe, Finset.card_sigma] using
    Fintype.card_congr (maxPartModConjugateEquiv hb hr)

@[simp] theorem card_maxPartModPartitions_zero (m : ℕ) : (maxPartModPartitions 0 m).card = 1 := by
  rw [Finset.eq_univ_of_forall (s := maxPartModPartitions 0 m) fun _ ↦ by simp,
    card_univ_partition_zero]

/-- Shifted pairs $(\lambda, i)$ with $1 \le i \le \mathrm{mex}(\lambda; r) + r - 1$. -/
noncomputable def mexShiftedPairs (n r : ℕ) : Finset (Σ _ : n.Partition, ℕ) :=
  (Finset.univ : Finset n.Partition).sigma fun p ↦ Finset.Icc 1 (mexChain p r + r - 1)

@[simp, grind =] theorem mem_mexShiftedPairs {n r : ℕ} {x : Σ _ : n.Partition, ℕ} :
    x ∈ mexShiftedPairs n r ↔ 1 ≤ x.2 ∧ x.2 ≤ mexChain x.1 r + r - 1 := by
  simp [mexShiftedPairs]

/-- Colored lower partitions: `maxPartModPartitions b (r + 1)` if `0 < b`, else `Fin r`. -/
def coloredModPartitions (b r : ℕ) : Finset (b.Partition ⊕ Fin r) :=
  if 0 < b then (maxPartModPartitions b (r + 1)).map Function.Embedding.inl
  else (Finset.univ : Finset (Fin r)).map Function.Embedding.inr

/-- `(coloredModPartitions b r).card` equals the sum over `m ∈ [1, r]` of
`(residueClassPartitions b m (r + 1)).card` (`0 < r`). -/
theorem card_coloredModPartitions_eq_sum_residueClassPartitions (b : ℕ) {r : ℕ} (hr : 0 < r) :
    (coloredModPartitions b r).card =
      ∑ m ∈ Finset.Icc 1 r, (residueClassPartitions b m (r + 1)).card := by
  rw [coloredModPartitions]; rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [Nat.card_Icc, show r + 1 - 1 = r by omega]
  · rw [ite_eq_left hb, Finset.card_map, card_maxPartModPartitions_of_pos hb hr]

/-- Antidiagonal pairs $(\alpha, \tilde\beta)$ for $\Gamma^*$ over $a + b = n$. -/
def mexColoredStrictModPairs (n r : ℕ) :
    Finset ((ab : ℕ × ℕ) × ab.1.Partition × (ab.2.Partition ⊕ Fin r)) :=
  (Finset.antidiagonal n).sigma fun ab ↦
    countRestricted ab.1 (r + 1) ×ˢ coloredModPartitions ab.2 r

private theorem gammaEquiv_snd_eq_zero_iff {n r : ℕ} (hr : 0 < r) (x : ↥(mexWeightedPairs n r)) :
    (gammaEquiv n hr x).1.1.2 = 0 ↔
      x.1.1 ∈ boundedGapPartitions n r ∧ x.1.2 = mexChain x.1.1 r := by
  change (gammaForwardParts r x.1.1 x.1.2).2.sum = 0 ↔ _
  have hx := mem_mexWeightedPairs.mp x.2
  by_cases h32 : isSubcase32 r x.1.1 x.1.2
  · obtain ⟨_, hG_in, _⟩ := (gammaForwardParts_spec hr x.2).2.2.2 h32
    have hpos := lt_of_lt_of_le (partsGtMexChainCount_pos hr h32.1) (Multiset.le_sum_of_mem hG_in)
    exact ⟨fun h0 ↦ absurd h0 hpos.ne', fun h ↦ absurd h.1 (mem_unboundedGapPartitions.mp h32.1)⟩
  · rw [gammaForwardParts, ite_eq_right h32]; dsimp only
    rw [(psiLower r _).parts_sum, psiLowerSum_eq_zero_iff]
    refine ⟨fun h0 ↦ ?_, fun ⟨hbg, hi⟩ ↦ by
      rw [hi, mem_boundedGapPartitions_iff_mexChain_eq.mp hbg, ← card_conjugate_parts,
        lowerCutSum_card_succ]⟩
    have hc0 : (lowerCut x.1.1.conjugate x.1.2).parts.card = 0 :=
      Multiset.card_eq_zero.mpr <| Multiset.eq_zero_of_forall_notMem fun u hu ↦
        ((lowerCut x.1.1.conjugate x.1.2).parts_pos hu).ne' <| Nat.eq_zero_of_le_zero <|
          (Multiset.le_sum_of_mem hu).trans
            ((lowerCut x.1.1.conjugate x.1.2).parts_sum.trans h0).le
    rw [card_lowerCut_parts hx.1, card_conjugate_parts] at hc0
    by_cases hbg : x.1.1 ∈ boundedGapPartitions n r
    · have := omegaWeight_of_mem_boundedGapPartitions hbg
      have := mem_boundedGapPartitions_iff_mexChain_eq.mp hbg; exact ⟨hbg, by omega⟩
    · have hub := mem_unboundedGapPartitions.mpr hbg
      have := omegaWeight_of_mem_unboundedGapPartitions hub
      have := mexChain_add_le_largestPart_of_mem_unboundedGapPartitions hub; omega

private noncomputable def gammaStarForward (n : ℕ) {r : ℕ} (hr : 0 < r)
    (x : ↥(mexShiftedPairs n r)) : ↥(mexColoredStrictModPairs n r) :=
  have hx := mem_mexShiftedPairs.mp x.2
  if hc : x.1.1 ∈ boundedGapPartitions n r ∧ mexChain x.1.1 r ≤ x.1.2 then
    let c : Fin r := ⟨x.1.2 - mexChain x.1.1 r, by omega⟩
    ⟨⟨(n, 0), (x.1.1.conjugate, Sum.inr c)⟩, by
      rw [mexColoredStrictModPairs, Finset.mem_sigma, Finset.mem_antidiagonal,
        Finset.mem_product, coloredModPartitions, ite_eq_right (Nat.lt_irrefl 0)]
      exact ⟨add_zero n, mem_boundedGapPartitions_iff_conjugate_mem_countRestricted.mp hc.1,
        Finset.mem_map.mpr ⟨c, Finset.mem_univ _, rfl⟩⟩⟩
  else
    have hw : x.1.2 ≤ mexChain x.1.1 r + omegaWeight r x.1.1 := by
      by_cases hbg : x.1.1 ∈ boundedGapPartitions n r
      · have : x.1.2 < mexChain x.1.1 r := Nat.lt_of_not_ge fun hge ↦ hc ⟨hbg, hge⟩
        omega
      · have := omegaWeight_of_mem_unboundedGapPartitions (mem_unboundedGapPartitions.mpr hbg)
        omega
    let xw : ↥(mexWeightedPairs n r) := ⟨x.1, mem_mexWeightedPairs.mpr ⟨hx.1, hw⟩⟩
    let y := gammaEquiv n hr xw
    have hy := mem_mexStrictModPairs.mp y.2
    have hb : 0 < y.1.1.2 := Nat.pos_of_ne_zero fun h0 ↦
      hc ⟨((gammaEquiv_snd_eq_zero_iff hr xw).mp h0).1,
          ((gammaEquiv_snd_eq_zero_iff hr xw).mp h0).2.ge⟩
    ⟨⟨y.1.1, (y.1.2.1, Sum.inl y.1.2.2)⟩, by
      rw [mexColoredStrictModPairs, Finset.mem_sigma, Finset.mem_antidiagonal,
        Finset.mem_product, coloredModPartitions, ite_eq_left hb]
      exact ⟨hy.1, hy.2.1, Finset.mem_map.mpr ⟨y.1.2.2, hy.2.2, rfl⟩⟩⟩

private noncomputable def gammaStarBackward (n : ℕ) {r : ℕ} (hr : 0 < r)
    (z : ↥(mexColoredStrictModPairs n r)) : ↥(mexShiftedPairs n r) :=
  have hz := Finset.mem_sigma.mp z.2
  have hab : z.1.1.1 + z.1.1.2 = n := Finset.mem_antidiagonal.mp hz.1
  have hprod := Finset.mem_product.mp hz.2
  match hsum : z.1.2.2 with
  | Sum.inl β =>
    have hb_pos : 0 < z.1.1.2 := by
      have hm := hprod.2; rw [hsum, coloredModPartitions] at hm
      split_ifs at hm with hb <;> [exact hb; simp at hm]
    have hβ_mem : β ∈ maxPartModPartitions z.1.1.2 (r + 1) := by
      have hm := hprod.2; rw [hsum, coloredModPartitions, ite_eq_left hb_pos] at hm; simpa using hm
    let x := (gammaEquiv n hr).symm ⟨⟨z.1.1, (z.1.2.1, β)⟩,
      mem_mexStrictModPairs.mpr ⟨hab, hprod.1, hβ_mem⟩⟩
    have hx := mem_mexWeightedPairs.mp x.2
    ⟨x.1, mem_mexShiftedPairs.mpr ⟨hx.1, by
      have : omegaWeight r x.1.1 ≤ r - 1 := by rw [omegaWeight_def]; split_ifs <;> omega
      omega⟩⟩
  | Sum.inr c =>
    have hb0 : z.1.1.2 = 0 := by
      have hm := hprod.2; rw [hsum, coloredModPartitions] at hm
      split_ifs at hm with hb <;> [simp at hm; exact Nat.eq_zero_of_not_pos hb]
    let p : Nat.Partition n :=
      (⟨z.1.2.1.parts, z.1.2.1.parts_pos, by have := z.1.2.1.parts_sum; omega⟩ :
        Nat.Partition n).conjugate
    ⟨⟨p, mexChain p r + c.1⟩, mem_mexShiftedPairs.mpr ⟨by
      dsimp only; have := mexChain_pos p r; omega, by dsimp only; have := c.2; omega⟩⟩

private theorem gammaStar_left_inv (n : ℕ) {r : ℕ} (hr : 0 < r)
    (x : ↥(mexShiftedPairs n r)) : gammaStarBackward n hr (gammaStarForward n hr x) = x := by
  apply Subtype.ext; let z := gammaStarForward n hr x
  change (gammaStarBackward n hr z).1 = x.1
  by_cases hc : x.1.1 ∈ boundedGapPartitions n r ∧ mexChain x.1.1 r ≤ x.1.2
  · have hz1 : z.1 = ⟨(n, 0), (x.1.1.conjugate,
        Sum.inr ⟨x.1.2 - mexChain x.1.1 r, by have := (mem_mexShiftedPairs.mp x.2).2; omega⟩)⟩ := by
      dsimp only [z, gammaStarForward]; rw [dite_eq_left hc]
    rcases z with ⟨⟨⟨a, b⟩, ⟨α, yβ⟩⟩, hz⟩; dsimp only at hz1
    injection hz1 with hab hpair; injection hab with ha hb; subst hb; subst ha
    rcases yβ with β | c
    · injection hpair with _ hsum; cases hsum
    · injection hpair with hα hc_eq; subst hα; injection hc_eq with hc_eq; subst hc_eq
      dsimp only [gammaStarBackward]
      have hp_eq : (⟨x.1.1.conjugate.parts, x.1.1.conjugate.parts_pos,
          by have := x.1.1.conjugate.parts_sum; omega⟩ : Nat.Partition a).conjugate = x.1.1 :=
        conjugate_conjugate x.1.1
      rcases x with ⟨⟨p, i⟩, hx⟩; dsimp only at hc hp_eq ⊢
      exact Sigma.ext hp_eq (heq_of_eq (by dsimp only; rw [hp_eq]; omega))
  · have hx' := mem_mexShiftedPairs.mp x.2
    have hw : x.1.2 ≤ mexChain x.1.1 r + omegaWeight r x.1.1 := by
      by_cases hbg : x.1.1 ∈ boundedGapPartitions n r
      · have : x.1.2 < mexChain x.1.1 r := Nat.lt_of_not_ge fun hge ↦ hc ⟨hbg, hge⟩
        omega
      · have := omegaWeight_of_mem_unboundedGapPartitions (mem_unboundedGapPartitions.mpr hbg)
        omega
    let xw : ↥(mexWeightedPairs n r) := ⟨x.1, mem_mexWeightedPairs.mpr ⟨hx'.1, hw⟩⟩
    let y := gammaEquiv n hr xw
    have hz1 : z.1 = ⟨y.1.1, (y.1.2.1, Sum.inl y.1.2.2)⟩ := by
      dsimp only [z, gammaStarForward]; rw [dite_eq_right hc]
    rcases z with ⟨⟨⟨a, b⟩, ⟨α, yβ⟩⟩, hz⟩; rcases hy_def : y with ⟨⟨⟨ya, yb⟩, ⟨yα, yβ'⟩⟩, hy⟩
    rw [hy_def] at hz1; dsimp only at hz1
    injection hz1 with hab hpair; injection hab with ha hb
    subst ha; subst hb
    rcases yβ with β | c
    · injection hpair with hα hβ; subst hα; injection hβ with hβ; subst hβ
      dsimp only [gammaStarBackward]
      exact (congrArg (fun u ↦ ((gammaEquiv n hr).symm u).1)
        (Subtype.ext (congrArg Subtype.val hy_def.symm))).trans
        (congrArg Subtype.val ((gammaEquiv n hr).symm_apply_apply xw))
    · injection hpair with _ hsum; cases hsum

private theorem gammaStar_right_inv (n : ℕ) {r : ℕ} (hr : 0 < r)
    (z : ↥(mexColoredStrictModPairs n r)) :
    gammaStarForward n hr (gammaStarBackward n hr z) = z := by
  apply Subtype.ext; rcases z with ⟨⟨⟨a, b⟩, ⟨α, yβ⟩⟩, hz⟩
  have hz' := Finset.mem_sigma.mp hz
  have hab : a + b = n := Finset.mem_antidiagonal.mp hz'.1
  have hprod := Finset.mem_product.mp hz'.2
  cases yβ with
  | inl β =>
    have hb_pos : 0 < b := by
      have hm := hprod.2; rw [coloredModPartitions] at hm
      split_ifs at hm with hb <;> [exact hb; simp at hm]
    have hβ_mem : β ∈ maxPartModPartitions b (r + 1) := by
      have hm := hprod.2; rw [coloredModPartitions, ite_eq_left hb_pos] at hm; simpa using hm
    let w : ↥(mexStrictModPairs n r) :=
      ⟨⟨(a, b), (α, β)⟩, mem_mexStrictModPairs.mpr ⟨hab, hprod.1, hβ_mem⟩⟩
    let xw := (gammaEquiv n hr).symm w
    let xs := gammaStarBackward n hr ⟨⟨(a, b), (α, Sum.inl β)⟩, hz⟩
    have hxs : xs.1 = xw.1 := rfl
    have hnot_c : ¬ (xs.1.1 ∈ boundedGapPartitions n r ∧ mexChain xs.1.1 r ≤ xs.1.2) := by
      rw [hxs]; rintro ⟨hbg, hmi⟩
      have hw0 := omegaWeight_of_mem_boundedGapPartitions hbg
      have hxm := (mem_mexWeightedPairs.mp xw.2).2
      have hb0 : (gammaEquiv n hr xw).1.1.2 = 0 :=
        (gammaEquiv_snd_eq_zero_iff hr xw).mpr ⟨hbg, by omega⟩
      rw [(gammaEquiv n hr).apply_symm_apply w] at hb0; exact hb_pos.ne' hb0
    have hw : xs.1.2 ≤ mexChain xs.1.1 r + omegaWeight r xs.1.1 := by
      rw [hxs]; exact (mem_mexWeightedPairs.mp xw.2).2
    change (gammaStarForward n hr xs).1 = _
    dsimp only [gammaStarForward]; rw [dite_eq_right hnot_c]; dsimp only
    have hxw_eq : (⟨xs.1, mem_mexWeightedPairs.mpr ⟨(mem_mexShiftedPairs.mp xs.2).1, hw⟩⟩ :
        ↥(mexWeightedPairs n r)) = xw := Subtype.ext hxs
    rw [hxw_eq, (gammaEquiv n hr).apply_symm_apply]
  | inr c =>
    have hb0 : b = 0 := by
      have hm := hprod.2; dsimp only at hm; rw [coloredModPartitions] at hm
      split_ifs at hm with hb <;> [simp at hm; exact Nat.eq_zero_of_not_pos hb]
    subst hb0; obtain rfl : a = n := by omega
    let xs := gammaStarBackward a hr ⟨⟨(a, 0), (α, Sum.inr c)⟩, hz⟩
    have hα_eq : (⟨α.parts, α.parts_pos, by have := α.parts_sum; omega⟩ : Nat.Partition a) = α :=
      Nat.Partition.ext rfl
    have hxs : xs.1 = ⟨α.conjugate, mexChain α.conjugate r + c.1⟩ := by
      dsimp only [xs, gammaStarBackward]
    have hp_conj : α.conjugate.conjugate = α := conjugate_conjugate α
    have hbg : α.conjugate ∈ boundedGapPartitions a r := by
      rw [mem_boundedGapPartitions_iff_conjugate_mem_countRestricted, hp_conj]; exact hprod.1
    have hc : xs.1.1 ∈ boundedGapPartitions a r ∧ mexChain xs.1.1 r ≤ xs.1.2 := by
      rw [hxs]; exact ⟨hbg, Nat.le_add_right _ _⟩
    change (gammaStarForward a hr xs).1 = _
    dsimp only [gammaStarForward]; rw [dite_eq_left hc]
    rcases xs with ⟨⟨p, i⟩, _⟩; injection hxs with hp hi; subst hp; subst hi
    dsimp only; rw [hp_conj]
    exact Sigma.ext rfl (heq_of_eq (Prod.ext rfl (congrArg Sum.inr
      (Fin.ext (Nat.add_sub_cancel_left _ _)))))

/-- Extended combinatorial bijection $\Gamma^*$ between `mexShiftedPairs n r` and
`mexColoredStrictModPairs n r` for `0 < r`. -/
noncomputable def gammaStarEquiv (n : ℕ) {r : ℕ} (hr : 0 < r) :
    ↥(mexShiftedPairs n r) ≃ ↥(mexColoredStrictModPairs n r) :=
  ⟨gammaStarForward n hr, gammaStarBackward n hr,
    gammaStar_left_inv n hr, gammaStar_right_inv n hr⟩

/-- Exact coefficient identity proved bijectively via `gammaStarEquiv` (`0 < r`). -/
theorem sum_mexChain_add_pred_eq (n : ℕ) {r : ℕ} (hr : 0 < r) :
    (∑ p : n.Partition, (mexChain p r + r - 1)) =
      ∑ ab ∈ Finset.antidiagonal n,
        (countRestricted ab.1 (r + 1)).card * (coloredModPartitions ab.2 r).card := by
  have hL : (mexShiftedPairs n r).card = ∑ p : n.Partition, (mexChain p r + r - 1) := by
    rw [mexShiftedPairs, Finset.card_sigma]
    exact Finset.sum_congr rfl fun p _ ↦ by have := mexChain_pos p r; simp
  have hR : (mexColoredStrictModPairs n r).card = ∑ ab ∈ Finset.antidiagonal n,
      (countRestricted ab.1 (r + 1)).card * (coloredModPartitions ab.2 r).card := by
    rw [mexColoredStrictModPairs, Finset.card_sigma]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.card_product _ _
  rw [← hL, ← hR]; simpa only [Fintype.card_coe] using Fintype.card_congr (gammaStarEquiv n hr)

/-- Residue-class expansion of `∑ p : n.Partition, (mexChain p r + r - 1)` for `0 < r`. -/
theorem sum_mexChain_add_pred_eq_sum_residueClassPartitions (n : ℕ) {r : ℕ} (hr : 0 < r) :
    (∑ p : n.Partition, (mexChain p r + r - 1)) =
      ∑ ab ∈ Finset.antidiagonal n,
        (countRestricted ab.1 (r + 1)).card *
          (∑ m ∈ Finset.Icc 1 r, (residueClassPartitions ab.2 m (r + 1)).card) := by
  rw [sum_mexChain_add_pred_eq n hr]
  exact Finset.sum_congr rfl fun ab _ ↦ by
    rw [card_coloredModPartitions_eq_sum_residueClassPartitions ab.2 hr]

/-- Partition-level relation between `mexChain p r + omegaWeight r p`, `boundedGapPartitions n r`,
and `mexChain p r + r - 1` (`0 < r`). -/
theorem sum_mexChain_add_omegaWeight_add_boundedGap (n : ℕ) {r : ℕ} (hr : 0 < r) :
    (∑ p : n.Partition, (mexChain p r + omegaWeight r p)) +
        (r - 1) * (boundedGapPartitions n r).card =
      ∑ p : n.Partition, (mexChain p r + r - 1) := by
  rw [← boundedGapPartitions_union_unboundedGapPartitions n r,
    Finset.sum_union (disjoint_boundedGapPartitions_unboundedGapPartitions n r),
    Finset.sum_union (disjoint_boundedGapPartitions_unboundedGapPartitions n r)]
  have h1 : (∑ p ∈ boundedGapPartitions n r, (mexChain p r + omegaWeight r p)) +
      (r - 1) * (boundedGapPartitions n r).card =
      ∑ p ∈ boundedGapPartitions n r, (mexChain p r + r - 1) := by
    rw [show (r - 1) * (boundedGapPartitions n r).card =
      ∑ _ ∈ boundedGapPartitions n r, (r - 1) by rw [Finset.sum_const, smul_eq_mul, mul_comm],
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p hp ↦ by
      rw [omegaWeight_of_mem_boundedGapPartitions hp]; omega
  have h2 : (∑ p ∈ unboundedGapPartitions n r, (mexChain p r + omegaWeight r p)) =
      ∑ p ∈ unboundedGapPartitions n r, (mexChain p r + r - 1) :=
    Finset.sum_congr rfl fun p hp ↦ by rw [omegaWeight_of_mem_unboundedGapPartitions hp]; omega
  omega

/-- Partition-level relation between `∑ p, mexChain p r` and `∑ p, (mexChain p r + r - 1)`
(`0 < r`). -/
theorem sum_mexChain_add_pred_eq_sum_mexChain_add (n : ℕ) {r : ℕ} (hr : 0 < r) :
    (∑ p : n.Partition, (mexChain p r + r - 1)) =
      (∑ p : n.Partition, mexChain p r) + (r - 1) * Fintype.card n.Partition := by
  have h : ∀ p : n.Partition, mexChain p r + r - 1 = mexChain p r + (r - 1) := fun _ ↦ by omega
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

end Papers.arxiv_2312_02620

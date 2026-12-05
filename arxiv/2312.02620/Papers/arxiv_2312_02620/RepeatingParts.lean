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
public import Papers.arxiv_2312_02620.GlaisherBijection

/-!
# Combinatorial Bijections for Largest and Smallest $r$-Repeating Parts

Combinatorial bijections and worked partition evaluations for Section 2 of
`main.tex` (`arXiv:2312.02620`, Bhoria--Eyyunni--Li).

## Main declarations

* Conjugation bijections: `largestRepeatingPart_conjugate`,
  `mem_partsGtMexChainPartitions_iff_conjugate_mem_largestRepeatingPartitions`,
  `partsGtMexChainEquivLargestRepeating`, `smallestRepeatingPart_conjugate`,
  `mem_partsGtMaexChainPartitions_iff_conjugate_mem_smallestRepeatingPartitions`,
  `partsGtMaexChainEquivSmallestRepeating`.
* Merge-split + conjugation bijections and cardinalities: `count_conjugate_map_mul`, `bem1Forward`,
  `bem1Backward`, `bem1Equiv`, `bem1_card_eq`,
  `card_multiplesCountPartitions_eq_card_largestRepeatingPartitions`,
  `card_largestRepeatingPartitions_eq_card_partsGtMexChainPartitions`,
  `card_multiplesCountPartitions_eq_card_partsGtMexChainPartitions`, `bem2Forward`, `bem2Backward`,
  `bem2Equiv`, `bem2_card_eq`,
  `card_largestMultipleCountPartitions_eq_card_smallestRepeatingPartitions`,
  `card_smallestRepeatingPartitions_eq_card_partsGtMaexChainPartitions`,
  `card_largestMultipleCountPartitions_eq_card_partsGtMaexChainPartitions`.
* Worked examples and sharpness: `bem1Equiv_example_thirty_eight_three_four`,
  `bem2_example_seven_three_one`, `bem1_sharpness_at_r_eq_one`, `bem2_sharpness_at_j_eq_zero`.

## Source correspondence

* `main.tex` (`arXiv:2312.02620`, lines 167--172, 219--271,
  316--327): , , , .

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_02620

open Nat.Partition
open scoped BigOperators Finset

/-! ### Section 1: Conjugate Multiplicity Plateaus and Excludant-Threshold Bijections -/

private theorem card_filter_lt_antitone {n : ℕ} (p : n.Partition) {a b : ℕ} (hab : a ≤ b) :
    (p.parts.filter (b < ·)).card ≤ (p.parts.filter (a < ·)).card :=
  Multiset.card_le_card <| Multiset.le_iff_count.mpr fun x ↦ by
    by_cases hx : b < x <;> [simp [hx, lt_of_le_of_lt hab hx]; simp [hx]]

private theorem card_filter_lt_eq_iff_disjoint_Ico {n : ℕ} (p : n.Partition) (a d : ℕ) :
    (p.parts.filter (a < ·)).card = (p.parts.filter (a + d < ·)).card ↔
      ∀ x ∈ Finset.Ico (a + 1) (a + 1 + d), x ∉ p.parts := by
  have hsplit := Multiset.filter_add_not (a + d < ·) (p.parts.filter (a < ·))
  have h1 : (p.parts.filter (a < ·)).filter (a + d < ·) = p.parts.filter (a + d < ·) := by
    rw [Multiset.filter_filter]; exact Multiset.filter_congr fun _ _ ↦ by omega
  have hcard : (p.parts.filter (a < ·)).card = (p.parts.filter (a + d < ·)).card +
      ((p.parts.filter (a < ·)).filter fun x ↦ ¬ a + d < x).card := by
    conv_lhs => rw [← hsplit, Multiset.card_add, h1]
  rw [hcard, Nat.add_eq_left, Multiset.card_eq_zero, Multiset.filter_eq_nil]
  refine ⟨fun h x hx hxp ↦ ?_, fun h x hx hle ↦ ?_⟩
  · rw [Finset.mem_Ico] at hx; exact h x (Multiset.mem_filter.mpr ⟨hxp, by omega⟩) (by omega)
  · obtain ⟨hxp, hax⟩ := Multiset.mem_filter.mp hx
    exact h x (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hxp

private theorem count_map_range (L : ℕ) (f : ℕ → ℕ) (v : ℕ) :
    ((List.range L).map f).count v = ((Finset.range L).filter fun i ↦ f i = v).card := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [List.range_succ, List.map_append, List.count_append, ih, Finset.range_add_one,
      Finset.filter_insert]; split_ifs with h <;> simp [h, add_comm]

private theorem le_count_conjugate_parts_iff {n r : ℕ} (hr : 2 ≤ r) (p : n.Partition) (v : ℕ) :
    r ≤ p.conjugate.parts.count v ↔
      ∃ a, a + (r - 1) < p.largestPart ∧ (p.parts.filter (a + (r - 1) < ·)).card = v ∧
        ∀ x ∈ Finset.Ico (a + 1) (a + 1 + (r - 1)), x ∉ p.parts := by
  have hsort : p.conjugate.parts.sort (· ≥ ·) =
      (List.range p.largestPart).map fun i ↦ (p.parts.filter (i < ·)).card :=
    List.ext_getElem (by rw [length_conjugate_parts_sort, List.length_map, List.length_range])
      fun i h1 _ ↦ by rw [List.getElem_map, List.getElem_range, getElem_conjugate_parts_sort p h1]
  have hcnt : p.conjugate.parts.count v =
      ((Finset.range p.largestPart).filter fun i ↦ (p.parts.filter (i < ·)).card = v).card := by
    rw [← Multiset.sort_eq p.conjugate.parts (· ≥ ·), Multiset.coe_count, hsort, count_map_range]
  set T := (Finset.range p.largestPart).filter fun i ↦ (p.parts.filter (i < ·)).card = v
  rw [hcnt]; refine ⟨fun hcard ↦ ?_, fun ⟨a, ha_lt, hv_eq, hdisj⟩ ↦ ?_⟩
  · have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    set a := T.min' hne; set b := T.max' hne
    have haT := T.min'_mem hne; have hbT := T.max'_mem hne
    have hle_card : r ≤ (Finset.Icc a b).card := hcard.trans
      (Finset.card_le_card fun i hi ↦ Finset.mem_Icc.mpr ⟨T.min'_le i hi, T.le_max' i hi⟩)
    rw [Nat.card_Icc] at hle_card
    have hb_lt : b < p.largestPart := Finset.mem_range.mp (Finset.mem_filter.mp hbT).1
    have ha_eq : (p.parts.filter (a < ·)).card = v := (Finset.mem_filter.mp haT).2
    have hb_eq : (p.parts.filter (b < ·)).card = v := (Finset.mem_filter.mp hbT).2
    have := card_filter_lt_antitone p (show a ≤ a + (r - 1) by omega)
    have := card_filter_lt_antitone p (show a + (r - 1) ≤ b by omega)
    have hmid_eq : (p.parts.filter (a + (r - 1) < ·)).card = v := by omega
    exact ⟨a, by omega, hmid_eq,
      (card_filter_lt_eq_iff_disjoint_Ico p a (r - 1)).mp (ha_eq.trans hmid_eq.symm)⟩
  · have ha_eq := ((card_filter_lt_eq_iff_disjoint_Ico p a (r - 1)).mpr hdisj).trans hv_eq
    have hsub : Finset.Icc a (a + (r - 1)) ⊆ T := fun i hi ↦ by
      rw [Finset.mem_Icc] at hi
      have := card_filter_lt_antitone p hi.1; have := card_filter_lt_antitone p hi.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
    exact (by rw [Nat.card_Icc]; omega : r ≤ (Finset.Icc a (a + (r - 1))).card).trans
      (Finset.card_le_card hsub)

/-- For `2 ≤ r`, `largestRepeatingPart r p.conjugate` counts parts of `p` above
`mexChain p (r - 1)`. -/
theorem largestRepeatingPart_conjugate {n r : ℕ} (hr : 2 ≤ r) (p : n.Partition) :
    largestRepeatingPart r p.conjugate = (p.parts.filter (mexChain p (r - 1) < ·)).card := by
  set m := mexChain p (r - 1); set j := (p.parts.filter (m < ·)).card
  rcases Nat.eq_zero_or_pos j with hj0 | hj_pos
  · rw [hj0, largestRepeatingPart_eq_zero_iff, show r = (r - 1) + 1 by omega,
      ← mem_boundedGapPartitions_iff_conjugate_mem_countRestricted,
      mem_boundedGapPartitions_iff_mexChain_eq]
    have hall : ∀ x ∈ p.parts, x ≤ m := fun x hx ↦ by
      by_contra! hgt; exact Multiset.filter_eq_nil.mp (Multiset.card_eq_zero.mp hj0) x hx hgt
    have := mexChain_le_largestPart_succ p (r - 1)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [largestPart_zero, mexChain_zero_part]
    · have hmem := largestPart_mem_parts hn p; have := hall _ hmem
      have : p.largestPart ≠ m := fun heq ↦
        notMem_parts_of_mem_Ico_mexChain (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩) (heq ▸ hmem)
      omega
  · rw [largestRepeatingPart_eq_iff_of_pos (by omega) hj_pos]
    have hm_pos : 0 < m := mexChain_pos p (r - 1)
    have hunb : p ∈ unboundedGapPartitions n (r - 1) := by
      rw [mem_unboundedGapPartitions, mem_boundedGapPartitions_iff_mexChain_eq]; intro heq
      obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp hj_pos
      obtain ⟨hxp, _⟩ := Multiset.mem_filter.mp hx; have := le_largestPart_of_mem hxp; omega
    have := mexChain_add_le_largestPart_of_mem_unboundedGapPartitions hunb
    have hdisj : ∀ x ∈ Finset.Ico m (m + (r - 1)), x ∉ p.parts :=
      fun _ hx ↦ notMem_parts_of_mem_Ico_mexChain hx
    refine ⟨(le_count_conjugate_parts_iff hr p j).mpr ⟨m - 1, by omega, ?_,
        by simpa [show m - 1 + 1 = m by omega] using hdisj⟩, fun v hv ↦ ?_⟩
    · have := (card_filter_lt_eq_iff_disjoint_Ico p (m - 1) (r - 1)).mpr
        (by simpa [show m - 1 + 1 = m by omega] using hdisj)
      have := card_filter_pred_lt_parts p hm_pos
      have := Multiset.count_eq_zero.mpr (hdisj m (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)); omega
    · by_contra! hge
      obtain ⟨a, _, _, ha_disj⟩ := (le_count_conjugate_parts_iff hr p v).mp hge
      have hlt_m : a + (r - 1) < m := by
        by_contra! hle_m; have := card_filter_lt_antitone p hle_m; omega
      obtain ⟨x, hxI, hxp⟩ := exists_mem_parts_of_lt_mexChain (p := p) (r := r - 1)
        (k := a + 1) (by omega) (by omega)
      exact ha_disj x hxI hxp

/-- For `2 ≤ r`, `p ∈ partsGtMexChainPartitions n r j` iff `p.conjugate` has largest $r$-repeating
part `j`. -/
theorem mem_partsGtMexChainPartitions_iff_conjugate_mem_largestRepeatingPartitions
    {n j r : ℕ} (hr : 2 ≤ r) {p : n.Partition} :
    p ∈ partsGtMexChainPartitions n r j ↔ p.conjugate ∈ largestRepeatingPartitions n r j := by
  rw [mem_partsGtMexChainPartitions, mem_largestRepeatingPartitions,
    largestRepeatingPart_conjugate hr]

/-- Conjugation equivalence `partsGtMexChainPartitions n r j ≃ largestRepeatingPartitions n r j`. -/
noncomputable def partsGtMexChainEquivLargestRepeating (n j : ℕ) {r : ℕ} (hr : 2 ≤ r) :
    ↥(partsGtMexChainPartitions n r j) ≃ ↥(largestRepeatingPartitions n r j) where
  toFun p := ⟨p.1.conjugate,
    (mem_partsGtMexChainPartitions_iff_conjugate_mem_largestRepeatingPartitions hr).mp p.2⟩
  invFun q := ⟨q.1.conjugate, by
    rw [mem_partsGtMexChainPartitions_iff_conjugate_mem_largestRepeatingPartitions hr,
      conjugate_conjugate]; exact q.2⟩
  left_inv p := Subtype.ext (conjugate_conjugate p.1)
  right_inv q := Subtype.ext (conjugate_conjugate q.1)

@[simp] theorem partsGtMexChainEquivLargestRepeating_apply (n j : ℕ) {r : ℕ} (hr : 2 ≤ r)
    (p : ↥(partsGtMexChainPartitions n r j)) :
    (partsGtMexChainEquivLargestRepeating n j hr p).1 = p.1.conjugate := by rfl
@[simp] theorem partsGtMexChainEquivLargestRepeating_symm_apply (n j : ℕ) {r : ℕ} (hr : 2 ≤ r)
    (q : ↥(largestRepeatingPartitions n r j)) :
    ((partsGtMexChainEquivLargestRepeating n j hr).symm q).1 = q.1.conjugate := by rfl

/-- For `2 ≤ r`, `smallestRepeatingPart r p.conjugate` counts parts of `p` above
`maexChain p (r - 1)` on `unboundedGapPartitions n (r - 1)`, and `0` otherwise. -/
theorem smallestRepeatingPart_conjugate {n r : ℕ} (hr : 2 ≤ r) (p : n.Partition) :
    smallestRepeatingPart r p.conjugate =
      if p ∈ unboundedGapPartitions n (r - 1) then
        (p.parts.filter (maexChain p (r - 1) < ·)).card else 0 := by
  split_ifs with hunb
  · set k := maexChain p (r - 1); set j := (p.parts.filter (k < ·)).card
    have hk_pos : 0 < k := (mem_unboundedGapPartitions_iff_maexChain_pos (by omega)).mp hunb
    have hkl : k < p.largestPart := maexChain_lt_largestPart_of_pos hk_pos
    have hrk : r - 1 ≤ k := le_maexChain_of_pos hk_pos
    have hn : 0 < n := by
      by_contra h0; obtain rfl : n = 0 := by omega
      rw [largestPart_zero] at hkl; omega
    have hj_pos : 0 < j := Multiset.card_pos_iff_exists_mem.mpr
      ⟨p.largestPart, Multiset.mem_filter.mpr ⟨largestPart_mem_parts hn p, hkl⟩⟩
    rw [smallestRepeatingPart_eq_iff_of_pos (by omega) hj_pos]
    refine ⟨(le_count_conjugate_parts_iff hr p j).mpr ⟨k - (r - 1), by omega,
        by rw [Nat.sub_add_cancel hrk], fun x hx ↦ ?_⟩, fun v hv ↦ ?_⟩
    · rw [Finset.mem_Ico] at hx
      exact notMem_parts_of_maexChain_pos hk_pos x (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    · by_contra! hge
      obtain ⟨a, ha_lt, _, ha_disj⟩ := (le_count_conjugate_parts_iff hr p v).mp hge
      have hgt_k : k < a + (r - 1) := by
        by_contra! hle_k; have := card_filter_lt_antitone p hle_k; omega
      obtain ⟨x, hxI, hxp⟩ := ((maexChain_eq_iff hk_pos).mp rfl).2.2.2 (a + (r - 1)) hgt_k ha_lt
      rw [Finset.mem_Icc] at hxI
      exact ha_disj x (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hxp
  · have hbg : p ∈ boundedGapPartitions n (r - 1) := by
      simpa [mem_unboundedGapPartitions] using hunb
    have hcr : p.conjugate ∈ countRestricted n r := by
      simpa [show (r - 1) + 1 = r by omega] using
        mem_boundedGapPartitions_iff_conjugate_mem_countRestricted.mp hbg
    have hlr0 : largestRepeatingPart r p.conjugate = 0 := largestRepeatingPart_eq_zero_iff.mpr hcr
    set S := p.conjugate.parts.toFinset.filter fun t ↦ r ≤ p.conjugate.parts.count t
    rcases S.eq_empty_or_nonempty with hS | hS
    · rw [smallestRepeatingPart_def]; exact congrArg (fun T : Finset ℕ ↦ T.min.getD 0) hS
    · have hmax : largestRepeatingPart r p.conjugate = S.max' hS := by
        rw [largestRepeatingPart_def, ← Finset.coe_max' hS]; rfl
      have := p.conjugate.parts_pos
        (Multiset.mem_toFinset.mp (Finset.mem_filter.mp (S.max'_mem hS)).1); omega

/-- For `2 ≤ r` and `1 ≤ j`, `p ∈ partsGtMaexChainPartitions n r j` iff `p.conjugate` has smallest
$r$-repeating part `j`. -/
theorem mem_partsGtMaexChainPartitions_iff_conjugate_mem_smallestRepeatingPartitions
    {n r j : ℕ} (hr : 2 ≤ r) (hj : 1 ≤ j) {p : n.Partition} :
    p ∈ partsGtMaexChainPartitions n r j ↔ p.conjugate ∈ smallestRepeatingPartitions n r j := by
  rw [mem_partsGtMaexChainPartitions, mem_smallestRepeatingPartitions,
    smallestRepeatingPart_conjugate hr]
  split_ifs with hunb <;> simp [hunb, show (0 : ℕ) ≠ j by omega]

/-- Computable conjugation equivalence between `partsGtMaexChainPartitions n r j` and
`smallestRepeatingPartitions n r j` (`2 ≤ r`, `1 ≤ j`). -/
def partsGtMaexChainEquivSmallestRepeating (n : ℕ) {r j : ℕ} (hr : 2 ≤ r) (hj : 1 ≤ j) :
    ↥(partsGtMaexChainPartitions n r j) ≃ ↥(smallestRepeatingPartitions n r j) where
  toFun p := ⟨p.1.conjugate,
    (mem_partsGtMaexChainPartitions_iff_conjugate_mem_smallestRepeatingPartitions hr hj).mp p.2⟩
  invFun q := ⟨q.1.conjugate, by
    rw [mem_partsGtMaexChainPartitions_iff_conjugate_mem_smallestRepeatingPartitions hr hj,
      conjugate_conjugate]; exact q.2⟩
  left_inv p := Subtype.ext (conjugate_conjugate p.1)
  right_inv q := Subtype.ext (conjugate_conjugate q.1)

@[simp] theorem partsGtMaexChainEquivSmallestRepeating_apply (n : ℕ) {r j : ℕ} (hr : 2 ≤ r)
    (hj : 1 ≤ j) (p : ↥(partsGtMaexChainPartitions n r j)) :
    (partsGtMaexChainEquivSmallestRepeating n hr hj p).1 = p.1.conjugate := by rfl
@[simp] theorem partsGtMaexChainEquivSmallestRepeating_symm_apply (n : ℕ) {r j : ℕ} (hr : 2 ≤ r)
    (hj : 1 ≤ j) (q : ↥(smallestRepeatingPartitions n r j)) :
    ((partsGtMaexChainEquivSmallestRepeating n hr hj).symm q).1 = q.1.conjugate := by rfl

/-! ### Section 2: Scaled Conjugation and Explicit Merge-Split + Conjugation Bijections -/

private theorem getD_map_mul (r : ℕ) (L : List ℕ) (i : ℕ) :
    (L.map (r * ·)).getD i 0 = r * L.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases L[i]? <;> simp
private theorem sort_eq_map_mul {c m : ℕ} (r : ℕ) {μ : c.Partition} {P : m.Partition}
    (hP : P.parts = μ.parts.map (r * ·)) :
    P.parts.sort (· ≥ ·) = (μ.parts.sort (· ≥ ·)).map (r * ·) := by
  have hp2 : ((μ.parts.sort (· ≥ ·)).map (r * ·)).Pairwise (· ≥ ·) :=
    List.Pairwise.map (r * ·) (fun _ _ h ↦ Nat.mul_le_mul_left r h) (Multiset.pairwise_sort _ _)
  have hperm : (P.parts.sort (· ≥ ·)).Perm ((μ.parts.sort (· ≥ ·)).map (r * ·)) := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq, hP, ← Multiset.map_coe, Multiset.sort_eq]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1) (Multiset.pairwise_sort _ _)
    hp2

/-- Multiplying every part of `μ` by `r` scales every conjugate part multiplicity by `r`. -/
theorem count_conjugate_map_mul {c m r : ℕ} {μ : c.Partition} {P : m.Partition}
    (hP : P.parts = μ.parts.map (r * ·)) (t : ℕ) :
    P.conjugate.parts.count t = r * μ.conjugate.parts.count t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [Multiset.count_eq_zero.mpr fun h0 ↦ (P.conjugate.parts_pos h0).ne' rfl,
      Multiset.count_eq_zero.mpr fun h0 ↦ (μ.conjugate.parts_pos h0).ne' rfl, mul_zero]
  · rw [count_conjugate_parts_eq_getD_sub P ht, count_conjugate_parts_eq_getD_sub μ ht,
      sort_eq_map_mul r hP, getD_map_mul, getD_map_mul, Nat.mul_sub_left_distrib]

private theorem conjugate_parts_eq_of_parts_eq {a b : ℕ} {p : a.Partition} {q : b.Partition}
    (h : p.parts = q.parts) : p.conjugate.parts = q.conjugate.parts := by
  ext t; rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [Multiset.count_eq_zero.mpr fun h0 ↦ (p.conjugate.parts_pos h0).ne' rfl,
      Multiset.count_eq_zero.mpr fun h0 ↦ (q.conjugate.parts_pos h0).ne' rfl]
  · rw [count_conjugate_parts_eq_getD_sub p ht, count_conjugate_parts_eq_getD_sub q ht, h]
private theorem multiset_sum_finset_sum {α : Type*} (s : Finset α) (f : α → Multiset ℕ) :
    (∑ a ∈ s, f a).sum = ∑ a ∈ s, (f a).sum := by
  classical induction s using Finset.induction_on <;> simp_all
private theorem multiset_count_finset_sum {α : Type*} (s : Finset α) (f : α → Multiset ℕ)
    (x : ℕ) : (∑ a ∈ s, f a).count x = ∑ a ∈ s, (f a).count x := by
  classical induction s using Finset.induction_on <;> simp_all
private theorem mem_finset_sum_multiset {α : Type*} {s : Finset α} {f : α → Multiset ℕ} {x : ℕ} :
    x ∈ ∑ a ∈ s, f a ↔ ∃ a ∈ s, x ∈ f a := by
  classical induction s using Finset.induction_on <;> simp_all
private theorem count_sum_toFinset_replicate (s : Multiset ℕ) (c : ℕ → ℕ)
    (hc : ∀ t, t ∉ s → c t = 0) (a : ℕ) :
    (∑ t ∈ s.toFinset, Multiset.replicate (c t) t).count a = c a := by
  rw [multiset_count_finset_sum]
  by_cases ha : a ∈ s.toFinset
  · rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [Multiset.count_replicate, hba])
      (fun hna ↦ absurd ha hna), Multiset.count_replicate_self]
  · rw [Finset.sum_eq_zero fun b hb ↦ by
      simp [Multiset.count_replicate, show b ≠ a from fun hba ↦ ha (hba ▸ hb)],
      hc a (Multiset.mem_toFinset.not.mp ha)]
private theorem card_eq_sum_toFinset_count (M : Multiset ℕ) :
    M.card = ∑ t ∈ M.toFinset, M.count t := by
  have h : M = ∑ t ∈ M.toFinset, Multiset.replicate (M.count t) t := by
    ext a; exact (count_sum_toFinset_replicate M M.count
      (fun _ hm ↦ Multiset.count_eq_zero.mpr hm) a).symm
  conv_lhs => rw [h]
  classical
  induction M.toFinset using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih => simp [Finset.sum_insert hxs, ih]

private def divPiece {n : ℕ} (r : ℕ) (p : n.Partition) :
    (p.parts.filter (r ∣ ·)).sum.Partition :=
  ⟨p.parts.filter (r ∣ ·), fun hx ↦ p.parts_pos (Multiset.mem_of_mem_filter hx), rfl⟩
private def quotPiece {n : ℕ} (r : ℕ) (ν : n.Partition) :
    (∑ i ∈ ν.parts.toFinset, Multiset.replicate (r * (ν.parts.count i / r)) i).sum.Partition :=
  ⟨_, fun hx ↦ by
    obtain ⟨i, hi, hxi⟩ := mem_finset_sum_multiset.mp hx
    exact (Multiset.mem_replicate.mp hxi).2 ▸ ν.parts_pos (Multiset.mem_toFinset.mp hi), rfl⟩
private def remPiece {n : ℕ} (r : ℕ) (ν : n.Partition) :
    (∑ i ∈ ν.parts.toFinset, Multiset.replicate (ν.parts.count i % r) i).sum.Partition :=
  ⟨_, fun hx ↦ by
    obtain ⟨i, hi, hxi⟩ := mem_finset_sum_multiset.mp hx
    exact (Multiset.mem_replicate.mp hxi).2 ▸ ν.parts_pos (Multiset.mem_toFinset.mp hi), rfl⟩
private theorem quotPiece_parts {n : ℕ} (r : ℕ) (ν : n.Partition) :
    (quotPiece r ν).parts =
      ∑ i ∈ ν.parts.toFinset, Multiset.replicate (r * (ν.parts.count i / r)) i := rfl
private theorem remPiece_parts {n : ℕ} (r : ℕ) (ν : n.Partition) :
    (remPiece r ν).parts =
      ∑ i ∈ ν.parts.toFinset, Multiset.replicate (ν.parts.count i % r) i := rfl
private theorem count_quotPiece {n : ℕ} (r : ℕ) (ν : n.Partition) (t : ℕ) :
    (quotPiece r ν).parts.count t = r * (ν.parts.count t / r) :=
  count_sum_toFinset_replicate ν.parts _ (fun _ h ↦ by simp [Multiset.count_eq_zero.mpr h]) t
private theorem count_remPiece {n : ℕ} (r : ℕ) (ν : n.Partition) (t : ℕ) :
    (remPiece r ν).parts.count t = ν.parts.count t % r :=
  count_sum_toFinset_replicate ν.parts _ (fun _ h ↦ by simp [Multiset.count_eq_zero.mpr h]) t
private def unscaledPiece {n r : ℕ} (hr : 0 < r) (p : n.Partition) :
    ((p.parts.filter (r ∣ ·)).map (· / r)).sum.Partition :=
  ⟨(p.parts.filter (r ∣ ·)).map (· / r), fun hx ↦ by
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
    exact Nat.div_pos
      (Nat.le_of_dvd (p.parts_pos (Multiset.mem_of_mem_filter hy)) (Multiset.mem_filter.mp hy).2)
      hr, rfl⟩
private theorem divPiece_parts_eq_map {n r : ℕ} (hr : 0 < r) (p : n.Partition) :
    (divPiece r p).parts = (unscaledPiece hr p).parts.map (r * ·) := by
  simp only [divPiece, unscaledPiece, Multiset.map_map]
  conv_lhs => rw [← Multiset.map_id' (p.parts.filter (r ∣ ·))]
  exact (Multiset.map_congr rfl fun y hy ↦ Nat.mul_div_cancel' (Multiset.mem_filter.mp hy).2).symm

private theorem pos_of_mem_glaisherExpandParts {r : ℕ} (hr : 2 ≤ r) {s : Multiset ℕ}
    (hs : ∀ x ∈ s, 0 < x) {y : ℕ} (hy : y ∈ glaisherExpandParts r s) : 0 < y := by
  obtain ⟨x, hxs, rfl⟩ := (mem_glaisherExpandParts hr).mp hy
  exact Nat.splitBase_snd_pos hr (hs x hxs)
private theorem not_dvd_of_mem_glaisherExpandParts {r : ℕ} (hr : 2 ≤ r) {s : Multiset ℕ}
    (hs : ∀ x ∈ s, 0 < x) {y : ℕ} (hy : y ∈ glaisherExpandParts r s) : ¬ r ∣ y := by
  obtain ⟨x, hxs, rfl⟩ := (mem_glaisherExpandParts hr).mp hy
  exact Nat.not_dvd_splitBase_snd hr (hs x hxs)
private def mergeConjForwardPartition {n r : ℕ} (hr : 2 ≤ r) (p : n.Partition) : n.Partition where
  parts := glaisherContractParts r (p.parts.filter (¬ r ∣ ·)) + (divPiece r p).conjugate.parts
  parts_pos hx := (Multiset.mem_add.mp hx).elim
    (pos_of_mem_glaisherContractParts hr
      fun _ hm ↦ p.parts_pos (Multiset.mem_of_mem_filter hm))
    (divPiece r p).conjugate.parts_pos
  parts_sum := by
    rw [Multiset.sum_add, sum_glaisherContractParts, (divPiece r p).conjugate.parts_sum, add_comm,
      ← Multiset.sum_add, Multiset.filter_add_not, p.parts_sum]
private def splitConjBackwardPartition {n r : ℕ} (hr : 2 ≤ r) (ν : n.Partition) : n.Partition where
  parts := glaisherExpandParts r (remPiece r ν).parts + (quotPiece r ν).conjugate.parts
  parts_pos hx := (Multiset.mem_add.mp hx).elim
    (pos_of_mem_glaisherExpandParts hr fun _ hm ↦ (remPiece r ν).parts_pos hm)
    (quotPiece r ν).conjugate.parts_pos
  parts_sum := by
    rw [Multiset.sum_add, sum_glaisherExpandParts hr, (quotPiece r ν).conjugate.parts_sum,
      remPiece_parts, multiset_sum_finset_sum, multiset_sum_finset_sum, ← Finset.sum_add_distrib]
    refine ((Finset.sum_congr rfl fun i _ ↦ ?_).trans
      (by simpa only [smul_eq_mul] using (Finset.sum_multiset_count ν.parts).symm)).trans
      ν.parts_sum
    rw [Multiset.sum_replicate, Multiset.sum_replicate, smul_eq_mul, smul_eq_mul,
      ← add_mul, Nat.mod_add_div]
private theorem count_mergeConjForward_mod_and_div {n r : ℕ} (hr : 2 ≤ r) (p : n.Partition)
    (t : ℕ) :
    (mergeConjForwardPartition hr p).parts.count t % r =
        (glaisherContractParts r (p.parts.filter (¬ r ∣ ·))).count t ∧
      (mergeConjForwardPartition hr p).parts.count t / r =
        (unscaledPiece (by omega : 0 < r) p).conjugate.parts.count t := by
  have hcnt : (mergeConjForwardPartition hr p).parts.count t =
      (glaisherContractParts r (p.parts.filter (¬ r ∣ ·))).count t +
        r * (unscaledPiece (by omega : 0 < r) p).conjugate.parts.count t := by
    change (glaisherContractParts r _ + _).count t = _
    rw [Multiset.count_add, count_conjugate_map_mul (divPiece_parts_eq_map (by omega) p) t]
  have hlt : (glaisherContractParts r (p.parts.filter (¬ r ∣ ·))).count t < r :=
    count_glaisherContractParts_lt hr
      (fun x hm ↦ ⟨p.parts_pos (Multiset.mem_of_mem_filter hm), (Multiset.mem_filter.mp hm).2⟩) t
  rw [hcnt, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt,
    Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hlt, zero_add]; exact ⟨rfl, rfl⟩
private theorem dvd_of_mem_conjugate_quotPiece {n r : ℕ} (ν : n.Partition) {x : ℕ}
    (hx : x ∈ (quotPiece r ν).conjugate.parts) : r ∣ x := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ((Multiset.mem_sort (· ≥ ·)).mpr hx)
  rw [getElem_conjugate_parts_sort _ hj, card_eq_sum_toFinset_count]
  refine Finset.dvd_sum fun t _ ↦ ?_
  by_cases hjt : j < t
  · rw [Multiset.count_filter_of_pos hjt, count_quotPiece]; exact dvd_mul_right r _
  · rw [Multiset.count_filter_of_neg hjt]; exact dvd_zero r
private theorem splitConjBackward_mergeConjForward {n r : ℕ} (hr : 2 ≤ r) (p : n.Partition) :
    splitConjBackwardPartition hr (mergeConjForwardPartition hr p) = p := by
  apply Nat.Partition.ext; set ν := mergeConjForwardPartition hr p
  have hrem : (remPiece r ν).parts = glaisherContractParts r (p.parts.filter (¬ r ∣ ·)) := by
    ext t; rw [count_remPiece, (count_mergeConjForward_mod_and_div hr p t).1]
  have hquot : (quotPiece r ν).parts = (divPiece r p).conjugate.parts := by
    ext t; rw [count_quotPiece, (count_mergeConjForward_mod_and_div hr p t).2,
      count_conjugate_map_mul (divPiece_parts_eq_map (by omega) p) t]
  change glaisherExpandParts r (remPiece r ν).parts + (quotPiece r ν).conjugate.parts = p.parts
  rw [hrem, glaisherExpandParts_glaisherContractParts hr
      (fun x hm ↦ ⟨p.parts_pos (Multiset.mem_of_mem_filter hm), (Multiset.mem_filter.mp hm).2⟩) rfl,
    conjugate_parts_eq_of_parts_eq hquot, conjugate_conjugate]
  exact (add_comm _ _).trans (Multiset.filter_add_not (r ∣ ·) p.parts)
private theorem mergeConjForward_splitConjBackward {n r : ℕ} (hr : 2 ≤ r) (ν : n.Partition) :
    mergeConjForwardPartition hr (splitConjBackwardPartition hr ν) = ν := by
  apply Nat.Partition.ext; set p := splitConjBackwardPartition hr ν
  have hndvd : ∀ x ∈ glaisherExpandParts r (remPiece r ν).parts, ¬ r ∣ x :=
    fun _ hx ↦ not_dvd_of_mem_glaisherExpandParts hr (fun _ hm ↦ (remPiece r ν).parts_pos hm) hx
  have hdvd : ∀ x ∈ (quotPiece r ν).conjugate.parts, r ∣ x :=
    fun _ hx ↦ dvd_of_mem_conjugate_quotPiece ν hx
  have hfilt_not : p.parts.filter (¬ r ∣ ·) = glaisherExpandParts r (remPiece r ν).parts := by
    change (glaisherExpandParts r _ + _).filter (¬ r ∣ ·) = _
    rw [Multiset.filter_add, Multiset.filter_eq_self.mpr hndvd,
      Multiset.filter_eq_nil.mpr (fun _ hx h ↦ h (hdvd _ hx)), add_zero]
  have hfilt_dvd : (divPiece r p).parts = (quotPiece r ν).conjugate.parts := by
    change (glaisherExpandParts r _ + _).filter (r ∣ ·) = _
    rw [Multiset.filter_add, Multiset.filter_eq_nil.mpr (fun _ hx h ↦ hndvd _ hx h),
      Multiset.filter_eq_self.mpr hdvd, zero_add]
  change glaisherContractParts r (p.parts.filter (¬ r ∣ ·)) +
    (divPiece r p).conjugate.parts = ν.parts
  rw [hfilt_not, glaisherContractParts_glaisherExpandParts hr
      (fun _ hm ↦ (remPiece r ν).parts_pos hm)
      (fun t _ ↦ by rw [count_remPiece]; exact Nat.mod_lt _ (by omega)) rfl,
    conjugate_parts_eq_of_parts_eq hfilt_dvd, conjugate_conjugate]
  ext t; rw [Multiset.count_add, count_remPiece, count_quotPiece, Nat.mod_add_div]
private theorem repeating_finset_mergeConjForward {n r : ℕ} (hr : 2 ≤ r) (p : n.Partition) :
    ((mergeConjForwardPartition hr p).parts.toFinset.filter
      fun t ↦ r ≤ (mergeConjForwardPartition hr p).parts.count t) =
      (unscaledPiece (by omega : 0 < r) p).conjugate.parts.toFinset := by
  set ν := mergeConjForwardPartition hr p; set μ := unscaledPiece (by omega : 0 < r) p
  ext t; rw [Finset.mem_filter, Multiset.mem_toFinset, Multiset.mem_toFinset]
  have hdiv := (count_mergeConjForward_mod_and_div hr p t).2
  refine ⟨fun ⟨_, hge⟩ ↦ ?_, fun ht ↦ ?_⟩
  · rw [← Multiset.count_pos, ← hdiv, Nat.div_pos_iff]; exact ⟨by omega, hge⟩
  · have hpos : 1 ≤ μ.conjugate.parts.count t := Multiset.count_pos.mpr ht
    have hge : r ≤ ν.parts.count t := by
      have := Nat.div_mul_le_self (ν.parts.count t) r; rw [hdiv] at this
      exact (one_mul r).symm.trans_le ((Nat.mul_le_mul_right r hpos).trans this)
    exact ⟨Multiset.count_pos.mp (by omega), hge⟩
private theorem largestRepeatingPart_mergeConjForward {n r : ℕ} (hr : 2 ≤ r) (p : n.Partition) :
    largestRepeatingPart r (mergeConjForwardPartition hr p) = (p.parts.filter (r ∣ ·)).card := by
  rw [largestRepeatingPart_def, repeating_finset_mergeConjForward hr p, ← largestPart_def,
    largestPart_conjugate]; simp [unscaledPiece]

/-- Forward bijection $\phi_r : E_{j, r}(n) \to L_{j, r}(n)$ (`2 ≤ r`). -/
def bem1Forward (n j : ℕ) {r : ℕ} (hr : 2 ≤ r) (p : ↥(multiplesCountPartitions n r j)) :
    ↥(largestRepeatingPartitions n r j) :=
  ⟨mergeConjForwardPartition hr p.1, by
    rw [mem_largestRepeatingPartitions, largestRepeatingPart_mergeConjForward hr]
    exact mem_multiplesCountPartitions.mp p.2⟩

/-- Inverse bijection $\psi_r : L_{j, r}(n) \to E_{j, r}(n)$ (`2 ≤ r`). -/
def bem1Backward (n j : ℕ) {r : ℕ} (hr : 2 ≤ r) (ν : ↥(largestRepeatingPartitions n r j)) :
    ↥(multiplesCountPartitions n r j) :=
  ⟨splitConjBackwardPartition hr ν.1, by
    rw [mem_multiplesCountPartitions, ← largestRepeatingPart_mergeConjForward hr,
      mergeConjForward_splitConjBackward hr]; exact mem_largestRepeatingPartitions.mp ν.2⟩

/-- Combinatorial equivalence $E_{j, r}(n) \simeq L_{j, r}(n)$ (`2 ≤ r`). -/
def bem1Equiv (n j : ℕ) {r : ℕ} (hr : 2 ≤ r) :
    ↥(multiplesCountPartitions n r j) ≃ ↥(largestRepeatingPartitions n r j) where
  toFun := bem1Forward n j hr
  invFun := bem1Backward n j hr
  left_inv p := Subtype.ext (splitConjBackward_mergeConjForward hr p.1)
  right_inv ν := Subtype.ext (mergeConjForward_splitConjBackward hr ν.1)

@[simp] theorem bem1Equiv_apply (n j : ℕ) {r : ℕ} (hr : 2 ≤ r)
    (p : ↥(multiplesCountPartitions n r j)) : bem1Equiv n j hr p = bem1Forward n j hr p := by rfl
@[simp] theorem bem1Equiv_symm_apply (n j : ℕ) {r : ℕ} (hr : 2 ≤ r)
    (ν : ↥(largestRepeatingPartitions n r j)) :
    (bem1Equiv n j hr).symm ν = bem1Backward n j hr ν := by rfl

/-- Equinumerosity of `multiplesCountPartitions n r j` and `largestRepeatingPartitions n r j`. -/
theorem card_multiplesCountPartitions_eq_card_largestRepeatingPartitions (n j : ℕ) {r : ℕ}
    (hr : 2 ≤ r) :
    (multiplesCountPartitions n r j).card = (largestRepeatingPartitions n r j).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (bem1Equiv n j hr)

/-- Equinumerosity of `largestRepeatingPartitions n r j` and `partsGtMexChainPartitions n r j`. -/
theorem card_largestRepeatingPartitions_eq_card_partsGtMexChainPartitions (n j : ℕ) {r : ℕ}
    (hr : 2 ≤ r) :
    (largestRepeatingPartitions n r j).card = (partsGtMexChainPartitions n r j).card := by
  simpa only [Fintype.card_coe] using
    (Fintype.card_congr (partsGtMexChainEquivLargestRepeating n j hr)).symm

/-- Equinumerosity of `multiplesCountPartitions n r j` and `partsGtMexChainPartitions n r j`. -/
theorem card_multiplesCountPartitions_eq_card_partsGtMexChainPartitions (n j : ℕ) {r : ℕ}
    (hr : 2 ≤ r) :
    (multiplesCountPartitions n r j).card = (partsGtMexChainPartitions n r j).card :=
  (card_multiplesCountPartitions_eq_card_largestRepeatingPartitions n j hr).trans
    (card_largestRepeatingPartitions_eq_card_partsGtMexChainPartitions n j hr)

/-- Combined three-way equinumerosity for multiples of `r`, largest $r$-repeating parts, and parts
exceeding `mexChain p (r - 1)` (`2 ≤ r`). -/
theorem bem1_card_eq (n j : ℕ) {r : ℕ} (hr : 2 ≤ r) :
    (multiplesCountPartitions n r j).card = (largestRepeatingPartitions n r j).card ∧
      (largestRepeatingPartitions n r j).card = (partsGtMexChainPartitions n r j).card :=
  ⟨card_multiplesCountPartitions_eq_card_largestRepeatingPartitions n j hr,
   card_largestRepeatingPartitions_eq_card_partsGtMexChainPartitions n j hr⟩

/-! ### Section 3: Smallest $r$-Repeating Part Bijection ($\Phi_r, \Psi_r$) -/

private theorem count_map_div_eq_count_mul {r : ℕ} (hr : 0 < r) {u : Multiset ℕ}
    (hu : ∀ x ∈ u, r ∣ x) (m : ℕ) : (u.map (· / r)).count m = u.count (r * m) := by
  induction u using Multiset.induction_on with
  | empty => simp
  | cons a u ih =>
    obtain ⟨k, rfl⟩ := hu a (Multiset.mem_cons_self a u)
    rw [Multiset.map_cons, Nat.mul_div_cancel_left k hr, Multiset.count_cons, Multiset.count_cons,
      ih (fun x hx ↦ hu x (Multiset.mem_cons_of_mem hx))]; simp [mul_right_inj' hr.ne']
private theorem largestMultiple_eq_mul_largestPart_unscaled {n r : ℕ} (hr : 0 < r)
    (p : n.Partition) : largestMultiple r p = r * (unscaledPiece hr p).largestPart := by
  rcases Nat.eq_zero_or_pos (unscaledPiece hr p).largestPart with h0 | hpos
  · rw [h0, mul_zero]
    have hc0 := largestPart_eq_zero_iff.mp h0
    have hS : p.parts.toFinset.filter (r ∣ ·) = ∅ := by
      ext x; simp only [Finset.mem_filter, Multiset.mem_toFinset, Finset.notMem_empty, iff_false,
        not_and]; intro hx hdvd
      have hx_μ : x / r ∈ (unscaledPiece hr p).parts :=
        Multiset.mem_map.mpr ⟨x, Multiset.mem_filter.mpr ⟨hx, hdvd⟩, rfl⟩
      have := (unscaledPiece hr p).parts_pos hx_μ
      have := (Multiset.le_sum_of_mem hx_μ).trans ((unscaledPiece hr p).parts_sum.trans hc0).le
      omega
    rw [largestMultiple_def, hS]; rfl
  · rw [largestMultiple_eq_iff_of_pos (Nat.mul_pos hr hpos)]
    have hc_pos := Nat.pos_of_ne_zero (mt largestPart_eq_zero_iff.mpr hpos.ne')
    obtain ⟨y, hy, hy_eq⟩ :=
      Multiset.mem_map.mp (largestPart_mem_parts hc_pos (unscaledPiece hr p))
    have hry : r * (unscaledPiece hr p).largestPart = y :=
      hy_eq ▸ Nat.mul_div_cancel' (Multiset.mem_filter.mp hy).2
    refine ⟨hry ▸ Multiset.mem_of_mem_filter hy, dvd_mul_right r _, fun x hx hxd ↦ ?_⟩
    exact (Nat.mul_div_cancel' hxd).symm.trans_le (Nat.mul_le_mul_left r (le_largestPart_of_mem
      (Multiset.mem_map.mpr ⟨x, Multiset.mem_filter.mpr ⟨hx, hxd⟩, rfl⟩)))
private theorem smallestRepeatingPart_mergeConjForward {n r : ℕ} (hr : 2 ≤ r) (p : n.Partition) :
    smallestRepeatingPart r (mergeConjForwardPartition hr p) =
      if 0 < largestMultiple r p then p.parts.count (largestMultiple r p) else 0 := by
  have hr0 : 0 < r := by omega
  rw [smallestRepeatingPart_def, repeating_finset_mergeConjForward hr p, ← smallestPart_def,
    largestMultiple_eq_mul_largestPart_unscaled hr0 p]
  rcases Nat.eq_zero_or_pos (unscaledPiece hr0 p).largestPart with h0 | hpos
  · simp only [h0, mul_zero, lt_irrefl, ↓reduceIte]
    exact smallestPart_eq_zero_iff.mpr (largestPart_eq_zero_iff.mp h0)
  · simp only [Nat.mul_pos hr0 hpos, ↓reduceIte]
    have hc_pos := Nat.pos_of_ne_zero (mt largestPart_eq_zero_iff.mpr hpos.ne')
    have hcard_conj := count_conjugate_parts_card hc_pos (unscaledPiece hr0 p).conjugate
    rw [conjugate_conjugate, card_conjugate_parts] at hcard_conj; rw [← hcard_conj]
    change ((p.parts.filter (r ∣ ·)).map (· / r)).count _ = _
    rw [count_map_div_eq_count_mul hr0 (fun _ hx ↦ (Multiset.mem_filter.mp hx).2),
      Multiset.count_filter_of_pos (dvd_mul_right r _)]

/-- Forward bijection $\Phi_r : H_{j, r}(n) \to S_{j, r}(n)$ (`2 ≤ r`). -/
def bem2Forward (n j : ℕ) {r : ℕ} (hr : 2 ≤ r)
    (p : ↥(largestMultipleCountPartitions n r j)) : ↥(smallestRepeatingPartitions n r j) :=
  ⟨mergeConjForwardPartition hr p.1, by
    obtain ⟨hpos, hcnt⟩ := mem_largestMultipleCountPartitions.mp p.2
    rw [mem_smallestRepeatingPartitions, smallestRepeatingPart_mergeConjForward hr]
    simp only [hpos, ↓reduceIte, hcnt]⟩

/-- Inverse bijection $\Psi_r : S_{j, r}(n) \to H_{j, r}(n)$ (`2 ≤ r`, `1 ≤ j`). -/
def bem2Backward (n : ℕ) {r j : ℕ} (hr : 2 ≤ r) (hj : 1 ≤ j)
    (ν : ↥(smallestRepeatingPartitions n r j)) : ↥(largestMultipleCountPartitions n r j) :=
  ⟨splitConjBackwardPartition hr ν.1, by
    rw [mem_largestMultipleCountPartitions]
    have hsr : smallestRepeatingPart r
        (mergeConjForwardPartition hr (splitConjBackwardPartition hr ν.1)) = j := by
      rw [mergeConjForward_splitConjBackward hr]; exact mem_smallestRepeatingPartitions.mp ν.2
    rw [smallestRepeatingPart_mergeConjForward hr] at hsr
    split_ifs at hsr with hpos <;> [exact ⟨hpos, hsr⟩; omega]⟩

/-- Combinatorial equivalence $H_{j, r}(n) \simeq S_{j, r}(n)$ (`2 ≤ r`, `1 ≤ j`). -/
def bem2Equiv (n : ℕ) {r j : ℕ} (hr : 2 ≤ r) (hj : 1 ≤ j) :
    ↥(largestMultipleCountPartitions n r j) ≃ ↥(smallestRepeatingPartitions n r j) where
  toFun := bem2Forward n j hr
  invFun := bem2Backward n hr hj
  left_inv p := Subtype.ext (splitConjBackward_mergeConjForward hr p.1)
  right_inv ν := Subtype.ext (mergeConjForward_splitConjBackward hr ν.1)

@[simp] theorem bem2Equiv_apply (n : ℕ) {r j : ℕ} (hr : 2 ≤ r) (hj : 1 ≤ j)
    (p : ↥(largestMultipleCountPartitions n r j)) :
    bem2Equiv n hr hj p = bem2Forward n j hr p := by rfl
@[simp] theorem bem2Equiv_symm_apply (n : ℕ) {r j : ℕ} (hr : 2 ≤ r) (hj : 1 ≤ j)
    (ν : ↥(smallestRepeatingPartitions n r j)) :
    (bem2Equiv n hr hj).symm ν = bem2Backward n hr hj ν := by rfl

/-- Equinumerosity of `largestMultipleCountPartitions` and `smallestRepeatingPartitions`. -/
theorem card_largestMultipleCountPartitions_eq_card_smallestRepeatingPartitions (n : ℕ)
    {r j : ℕ} (hr : 2 ≤ r) (hj : 1 ≤ j) :
    (largestMultipleCountPartitions n r j).card = (smallestRepeatingPartitions n r j).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (bem2Equiv n hr hj)

/-- Equinumerosity of `smallestRepeatingPartitions` and `partsGtMaexChainPartitions`. -/
theorem card_smallestRepeatingPartitions_eq_card_partsGtMaexChainPartitions (n : ℕ)
    {r j : ℕ} (hr : 2 ≤ r) (hj : 1 ≤ j) :
    (smallestRepeatingPartitions n r j).card = (partsGtMaexChainPartitions n r j).card := by
  simpa only [Fintype.card_coe] using
    (Fintype.card_congr (partsGtMaexChainEquivSmallestRepeating n hr hj)).symm

/-- Equinumerosity of `largestMultipleCountPartitions` and `partsGtMaexChainPartitions`. -/
theorem card_largestMultipleCountPartitions_eq_card_partsGtMaexChainPartitions (n : ℕ)
    {r j : ℕ} (hr : 2 ≤ r) (hj : 1 ≤ j) :
    (largestMultipleCountPartitions n r j).card = (partsGtMaexChainPartitions n r j).card :=
  (card_largestMultipleCountPartitions_eq_card_smallestRepeatingPartitions n hr hj).trans
    (card_smallestRepeatingPartitions_eq_card_partsGtMaexChainPartitions n hr hj)

/-- Three-way equinumerosity for largest multiple of `r` multiplicity, smallest $r$-repeating
part, and parts exceeding `maexChain p (r - 1)` (`2 ≤ r`, `1 ≤ j`). -/
theorem bem2_card_eq (n : ℕ) {r j : ℕ} (hr : 2 ≤ r) (hj : 1 ≤ j) :
    (largestMultipleCountPartitions n r j).card = (smallestRepeatingPartitions n r j).card ∧
      (smallestRepeatingPartitions n r j).card = (partsGtMaexChainPartitions n r j).card :=
  ⟨card_largestMultipleCountPartitions_eq_card_smallestRepeatingPartitions n hr hj,
   card_smallestRepeatingPartitions_eq_card_partsGtMaexChainPartitions n hr hj⟩

/-! ### Section 4: Worked Partition Examples and Sharpness Witnesses -/

private theorem multiset_eq_sum_Icc (s : Multiset ℕ) (K : ℕ) (hpos : ∀ x ∈ s, 0 < x)
    (hle : ∀ x ∈ s, x ≤ K) :
    s = ∑ x ∈ Finset.Icc 1 K, Multiset.replicate (s.count x) x := by
  ext a; rw [multiset_count_finset_sum]
  by_cases ha : a ∈ Finset.Icc 1 K
  · rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [Multiset.count_replicate, hba])
      (fun hna ↦ absurd ha hna), Multiset.count_replicate_self]
  · rw [Finset.sum_eq_zero fun b hb ↦ by
        simp [Multiset.count_replicate, show b ≠ a from fun h ↦ ha (h ▸ hb)],
      Multiset.count_eq_zero.mpr fun hmem ↦ ha (Finset.mem_Icc.mpr ⟨hpos a hmem, hle a hmem⟩)]

/-- Worked evaluation of `bem1Equiv` at `n = 38`, `r = 3`, `j = 4`: `(9, 7, 6, 6, 6, 1, 1, 1, 1)`
maps to `(7, 4, 4, 4, 4, 4, 4, 3, 1, 1, 1, 1)` and back under `bem1Equiv.symm`. -/
theorem bem1Equiv_example_thirty_eight_three_four :
    ∃ (π : ↥(multiplesCountPartitions 38 3 4)) (ν : ↥(largestRepeatingPartitions 38 3 4)),
      π.1.parts = {9, 7, 6, 6, 6, 1, 1, 1, 1} ∧
      ν.1.parts = {7, 4, 4, 4, 4, 4, 4, 3, 1, 1, 1, 1} ∧
      bem1Equiv 38 4 (by omega : 2 ≤ 3) π = ν ∧
      (bem1Equiv 38 4 (by omega : 2 ≤ 3)).symm ν = π := by
  let π₀ : (38 : ℕ).Partition := ⟨{9, 7, 6, 6, 6, 1, 1, 1, 1}, by decide, by decide⟩
  have hπ₀ : π₀ ∈ multiplesCountPartitions 38 3 4 := by
    rw [mem_multiplesCountPartitions]
    change (({9, 7, 6, 6, 6, 1, 1, 1, 1} : Multiset ℕ).filter (3 ∣ ·)).card = 4; decide
  let ν₀ : (38 : ℕ).Partition := ⟨{7, 4, 4, 4, 4, 4, 4, 3, 1, 1, 1, 1}, by decide, by decide⟩
  have hν₀ : ν₀ ∈ largestRepeatingPartitions 38 3 4 := by
    rw [mem_largestRepeatingPartitions, largestRepeatingPart_def]
    change ((({7, 4, 4, 4, 4, 4, 4, 3, 1, 1, 1, 1} : Multiset ℕ).toFinset.filter
      fun t ↦ 3 ≤ ({7, 4, 4, 4, 4, 4, 4, 3, 1, 1, 1, 1} : Multiset ℕ).count t).max).getD 0 = 4
    decide
  let γ₀ : (27 : ℕ).Partition := ⟨{9, 6, 6, 6}, by decide, by decide⟩
  have hγ₀_sort : γ₀.parts.sort (· ≥ ·) = [9, 6, 6, 6] :=
    (Multiset.coe_eq_coe.mp (by rw [Multiset.sort_eq]; decide)).eq_of_pairwise
      (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1) (Multiset.pairwise_sort _ _) (by decide)
  have hγ₀_conj : γ₀.conjugate.parts = {4, 4, 4, 4, 4, 4, 1, 1, 1} := by
    have hle : ∀ x ∈ γ₀.conjugate.parts, x ≤ 4 := fun x hx ↦
      (le_largestPart_of_mem hx).trans (by rw [largestPart_conjugate]; decide)
    rw [multiset_eq_sum_Icc γ₀.conjugate.parts 4 (fun _ hx ↦ γ₀.conjugate.parts_pos hx) hle]
    have hc (t : ℕ) (ht : 1 ≤ t) : γ₀.conjugate.parts.count t =
        ([9, 6, 6, 6] : List ℕ).getD (t - 1) 0 - ([9, 6, 6, 6] : List ℕ).getD t 0 := by
      rw [count_conjugate_parts_eq_getD_sub γ₀ ht, hγ₀_sort]
    simp only [Finset.sum_Icc_succ_top (by omega : 1 ≤ 4),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ 3), Finset.sum_Icc_succ_top (by omega : 1 ≤ 2),
      Finset.Icc_self, Finset.sum_singleton, hc 1 (by omega), hc 2 (by omega), hc 3 (by omega),
      hc 4 (by omega)]; decide
  have hback : (bem1Backward 38 4 (by omega : 2 ≤ 3) ⟨ν₀, hν₀⟩).1.parts = π₀.parts := by
    change glaisherExpandParts 3 (remPiece 3 ν₀).parts + (quotPiece 3 ν₀).conjugate.parts = _
    have hrem : (remPiece 3 ν₀).parts = {7, 3, 1} := by rw [remPiece_parts]; decide
    have hquot_conj : (quotPiece 3 ν₀).conjugate.parts = {9, 6, 6, 6} := by
      rw [conjugate_parts_eq_of_parts_eq (q := γ₀.conjugate)
        (by rw [quotPiece_parts, hγ₀_conj]; decide), conjugate_conjugate]
    have h7 : Nat.splitBase 3 7 = (0, 7) :=
      Nat.splitBase_eq_of_pow_mul (by omega) (by omega) (by norm_num) (by decide)
    have h3 : Nat.splitBase 3 3 = (1, 1) :=
      Nat.splitBase_eq_of_pow_mul (by omega) (by omega) (by norm_num) (by decide)
    have h1 : Nat.splitBase 3 1 = (0, 1) :=
      Nat.splitBase_eq_of_pow_mul (by omega) (by omega) (by norm_num) (by decide)
    rw [hrem, hquot_conj, show ({7, 3, 1} : Multiset ℕ) = 7 ::ₘ 3 ::ₘ 1 ::ₘ 0 from rfl,
      glaisherExpandParts_cons, glaisherExpandParts_cons, glaisherExpandParts_cons,
      glaisherExpandParts_zero, h7, h3, h1]; decide
  have hsymm : (bem1Equiv 38 4 (by omega : 2 ≤ 3)).symm ⟨ν₀, hν₀⟩ = ⟨π₀, hπ₀⟩ :=
    Subtype.ext (Nat.Partition.ext hback)
  exact ⟨⟨π₀, hπ₀⟩, ⟨ν₀, hν₀⟩, rfl, rfl, by rw [← hsymm, Equiv.apply_symm_apply], hsymm⟩

/-- Complete classification at `n = 7`, `r = 3`, `j = 1`: each of
`partsGtMaexChainPartitions 7 3 1`, `smallestRepeatingPartitions 7 3 1`, and
`largestMultipleCountPartitions 7 3 1` has cardinality `5` and equals the explicit 5-element set. -/
theorem bem2_example_seven_three_one :
    let mSet : Finset (7 : ℕ).Partition :=
      {⟨{7}, by decide, by decide⟩, ⟨{6, 1}, by decide, by decide⟩, ⟨{5, 2}, by decide, by decide⟩,
       ⟨{5, 1, 1}, by decide, by decide⟩, ⟨{4, 1, 1, 1}, by decide, by decide⟩}
    let sSet : Finset (7 : ℕ).Partition :=
      {⟨{4, 1, 1, 1}, by decide, by decide⟩, ⟨{3, 1, 1, 1, 1}, by decide, by decide⟩,
       ⟨{2, 2, 1, 1, 1}, by decide, by decide⟩, ⟨{2, 1, 1, 1, 1, 1}, by decide, by decide⟩,
       ⟨{1, 1, 1, 1, 1, 1, 1}, by decide, by decide⟩}
    let hSet : Finset (7 : ℕ).Partition :=
      {⟨{6, 1}, by decide, by decide⟩, ⟨{4, 3}, by decide, by decide⟩,
       ⟨{3, 2, 2}, by decide, by decide⟩, ⟨{3, 2, 1, 1}, by decide, by decide⟩,
       ⟨{3, 1, 1, 1, 1}, by decide, by decide⟩}
    partsGtMaexChainPartitions 7 3 1 = mSet ∧ smallestRepeatingPartitions 7 3 1 = sSet ∧
      largestMultipleCountPartitions 7 3 1 = hSet ∧ (partsGtMaexChainPartitions 7 3 1).card = 5 ∧
      (smallestRepeatingPartitions 7 3 1).card = 5 ∧
      (largestMultipleCountPartitions 7 3 1).card = 5 := by
  intro mSet sSet hSet
  have hh_sub1 : hSet ⊆ largestMultipleCountPartitions 7 3 1 := by
    intro p hp; simp only [hSet, Finset.mem_insert, Finset.mem_singleton] at hp
    rw [mem_largestMultipleCountPartitions, largestMultiple_def]
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
  have hh_sub2 : largestMultipleCountPartitions 7 3 1 ⊆ hSet := by
    intro p hp; obtain ⟨hm_pos, hm_cnt⟩ := mem_largestMultipleCountPartitions.mp hp
    obtain ⟨hm_mem, hm_dvd, _⟩ := (largestMultiple_eq_iff_of_pos hm_pos).mp rfl
    have hm_le : largestMultiple 3 p ≤ 7 := p.le_of_mem_parts hm_mem
    simp only [hSet, Finset.mem_insert, Finset.mem_singleton, Nat.Partition.ext_iff]
    rcases (by omega : largestMultiple 3 p = 6 ∨ largestMultiple 3 p = 3) with hm6 | hm3
    · rw [hm6] at hm_mem hm_cnt; set s := p.parts.erase 6
      have hcons : 6 ::ₘ s = p.parts := Multiset.cons_erase hm_mem
      have hs_sum : s.sum = 1 := by
        have := congrArg Multiset.sum hcons; rw [Multiset.sum_cons, p.parts_sum] at this; omega
      have hs_rep := multiset_eq_sum_Icc s 1 (fun x hx ↦ p.parts_pos (Multiset.mem_of_mem_erase hx))
        (fun x hx ↦ hs_sum ▸ Multiset.le_sum_of_mem hx)
      have hc1 : s.count 1 = 1 := by rw [hs_rep] at hs_sum; simpa using hs_sum
      left; rw [← hcons, hs_rep, Finset.Icc_self, Finset.sum_singleton, hc1]; rfl
    · rw [hm3] at hm_mem hm_cnt; set s := p.parts.erase 3
      have hcons : 3 ::ₘ s = p.parts := Multiset.cons_erase hm_mem
      have hs_sum : s.sum = 4 := by
        have := congrArg Multiset.sum hcons; rw [Multiset.sum_cons, p.parts_sum] at this; omega
      have hs_not3 : s.count 3 = 0 := by
        have h3 := congrArg (Multiset.count 3) hcons
        rw [Multiset.count_cons_self, hm_cnt] at h3; omega
      have hs_rep := multiset_eq_sum_Icc s 4 (fun x hx ↦ p.parts_pos (Multiset.mem_of_mem_erase hx))
        (fun x hx ↦ hs_sum ▸ Multiset.le_sum_of_mem hx)
      have hlin : s.count 1 + 2 * s.count 2 + 4 * s.count 4 = 4 := by
        rw [hs_rep] at hs_sum; simp [Finset.sum_Icc_succ_top, hs_not3] at hs_sum; omega
      have hexp {c1 c2 c4 : ℕ} (h1 : s.count 1 = c1) (h2 : s.count 2 = c2) (h4 : s.count 4 = c4) :
          p.parts = 3 ::ₘ (Multiset.replicate c1 1 + Multiset.replicate c2 2 +
            Multiset.replicate c4 4) := by
        rw [← hcons, hs_rep]; simp [Finset.sum_Icc_succ_top, h1, h2, hs_not3, h4]
      rcases (by omega : (s.count 1 = 0 ∧ s.count 2 = 0 ∧ s.count 4 = 1) ∨
          (s.count 1 = 0 ∧ s.count 2 = 2 ∧ s.count 4 = 0) ∨
          (s.count 1 = 2 ∧ s.count 2 = 1 ∧ s.count 4 = 0) ∨
          (s.count 1 = 4 ∧ s.count 2 = 0 ∧ s.count 4 = 0)) with
        ⟨h1, h2, h4⟩ | ⟨h1, h2, h4⟩ | ⟨h1, h2, h4⟩ | ⟨h1, h2, h4⟩
      · right; left; rw [hexp h1 h2 h4]; decide
      · right; right; left; rw [hexp h1 h2 h4]; decide
      · right; right; right; left; rw [hexp h1 h2 h4]; decide
      · right; right; right; right; rw [hexp h1 h2 h4]; decide
  have hh_eq := Finset.Subset.antisymm hh_sub2 hh_sub1
  have hcards := bem2_card_eq 7 (by omega : 2 ≤ 3) (by omega : 1 ≤ 1)
  have hh_c5 : (largestMultipleCountPartitions 7 3 1).card = 5 :=
    hh_eq ▸ (by decide : hSet.card = 5)
  have hs_c5 := hcards.1.symm.trans hh_c5; have hm_c5 := hcards.2.symm.trans hs_c5
  have hs_sub : sSet ⊆ smallestRepeatingPartitions 7 3 1 := by
    intro p hp; simp only [sSet, Finset.mem_insert, Finset.mem_singleton] at hp
    rw [mem_smallestRepeatingPartitions, smallestRepeatingPart_def]
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
  have hm_sub : mSet ⊆ partsGtMaexChainPartitions 7 3 1 := by
    intro p hp; simp only [mSet, Finset.mem_insert, Finset.mem_singleton] at hp
    rw [mem_partsGtMaexChainPartitions, mem_unboundedGapPartitions_iff_maexChain_pos (by omega),
      maexChain_def, largestPart_def]
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
  exact ⟨(Finset.eq_of_subset_of_card_le hm_sub (by rw [hm_c5]; decide)).symm,
    (Finset.eq_of_subset_of_card_le hs_sub (by rw [hs_c5]; decide)).symm,
    hh_eq, hm_c5, hs_c5, hh_c5⟩

/-- Sharpness of `2 ≤ r` in `bem1_card_eq` (`r = 1, n = 1, j = 1`). -/
theorem bem1_sharpness_at_r_eq_one :
    (multiplesCountPartitions 1 1 1).card = 1 ∧ (partsGtMexChainPartitions 1 1 1).card = 0 := by
  have hm : multiplesCountPartitions 1 1 1 = Finset.univ := by
    ext p; rw [mem_multiplesCountPartitions]; simp only [Finset.mem_univ, iff_true]
    rw [Subsingleton.elim p (indiscrete 1), indiscrete_parts one_ne_zero]; decide
  have hx : partsGtMexChainPartitions 1 1 1 = ∅ := by
    ext p; rw [mem_partsGtMexChainPartitions]; simp only [Finset.notMem_empty, iff_false]
    have hm0 : mexChain p 0 = 1 := mexChain_eq_iff.mpr ⟨Nat.one_pos, by simp, fun _ _ _ ↦ by omega⟩
    rw [hm0, Subsingleton.elim p (indiscrete 1), indiscrete_parts one_ne_zero]; decide
  rw [hm, hx, Finset.card_univ, Fintype.card_unique, Finset.card_empty]; exact ⟨rfl, rfl⟩

/-- Sharpness of `1 ≤ j` in `bem2_card_eq` (`j = 0, r = 2, n = 0`). -/
theorem bem2_sharpness_at_j_eq_zero :
    (largestMultipleCountPartitions 0 2 0).card = 0 ∧
      (smallestRepeatingPartitions 0 2 0).card = 1 := by
  have hl : largestMultipleCountPartitions 0 2 0 = ∅ := by
    ext p; rw [mem_largestMultipleCountPartitions]; simp only [Finset.notMem_empty, iff_false]
    rw [largestMultiple_def, partition_zero_parts]; decide
  have hs : smallestRepeatingPartitions 0 2 0 = Finset.univ := by
    ext p; rw [mem_smallestRepeatingPartitions]; simp only [Finset.mem_univ, iff_true]
    rw [smallestRepeatingPart_def, partition_zero_parts]; rfl
  rw [hl, hs, Finset.card_empty, Finset.card_univ, Fintype.card_unique]; exact ⟨rfl, rfl⟩

end Papers.arxiv_2312_02620

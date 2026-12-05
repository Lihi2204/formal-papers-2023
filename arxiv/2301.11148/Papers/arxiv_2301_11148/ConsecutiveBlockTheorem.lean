module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-Qiang Chen, Csaba Sándor, Quan-Hui
   Yang, "On a problem of Nathanson related to minimal asymptotic bases of order $h$",
   arXiv:2301.11148, https://arxiv.org/abs/2301.11148, DOI: https://doi.org/10.5802/crmath.530.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2301_11148.Lemmas
public import Papers.arxiv_2301_11148.BinarySums
import Papers.arxiv_2301_11148.BalancedPrefixTheorem
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Consecutive-Block Minimal Asymptotic Bases of Order `h`

Formalization of the consecutive-block sufficient condition for minimal binary power asymptotic
bases of order `h` (Theorem 1.3, Remark, and Section 4 of Shi-Qiang Chen, Csaba Sándor, and
Quan-Hui Yang, *On a problem of Nathanson related to minimal asymptotic bases of order $h$*,
`arXiv:2301.11148`, `main.tex`), Chen–Chen's universal criterion
(Theorem E), an explicit `h = 3` partition separating Theorem 1.3 from Theorem E, and the
complete order-`2` iff characterization (Theorem B), all under standard Lean axioms.

## Main declarations (in `Papers.arxiv_2301_11148`)

- `isMinimalAsymptoticAddBasisOfOrder_of_zero_mem_and_consecutive`,
  `isMinimalAsymptoticAddBasisOfOrder_of_zero_mem_first_and_consecutive`,
  `isMinimalAsymptoticAddBasisOfOrder_of_zero_mem_and_logb_consecutive`,
  `isMinimalAsymptoticAddBasisOfOrder_of_zero_mem_first_and_logb_consecutive`,
  `isMinimalAsymptoticAddBasisOfOrder_of_zero_mem_first_and_int_consecutive`:
  consecutive-block criteria for minimal binary power asymptotic bases of order `h`.
- `isMinimalAsymptoticAddBasisOfOrder_of_nat_isLeast_consecutive`,
  `isMinimalAsymptoticAddBasisOfOrder_of_int_isLeast_consecutive`:
  universal consecutive-block criteria via the least integer above `log h / log 2`.
- `strictGenPartition`, `isMinimalAsymptoticAddBasisOfOrder_strictGenPartition`,
  `not_exists_consecutive_two_strictGenPartition_zero`,
  `exists_partition_minimal_not_all_consecutive`: explicit `h = 3` partition witnessing strict
  generalization beyond universal consecutive blocks.
- `not_isMinimalAsymptoticAddBasisOfOrder_two_of_consecutive`,
  `eq_even_odd_of_zero_mem_of_no_consecutive`,
  `isMinimalAsymptoticAddBasisOfOrder_two_of_zero_mem_and_consecutive_right`,
  `isMinimalAsymptoticAddBasisOfOrder_two_iff`: order-`2` non-minimality, parity rigidity, and
  complete iff characterization.
- `int_isLeast_log_div_log_lt_ceil_add_one`, `nat_isLeast_log_div_log_lt_ceil_add_one`:
  `IsLeast` characterizations of `⌈Real.log (h + 1) / Real.log 2⌉` over `ℤ` and `ℕ`.

## Source correspondence

- `theoremB` (`main.tex`, lines 97–98):
  `isMinimalAsymptoticAddBasisOfOrder_two_iff`, deduced from
  `not_isMinimalAsymptoticAddBasisOfOrder_two_of_consecutive`,
  `eq_even_odd_of_zero_mem_of_no_consecutive`, and
  `isMinimalAsymptoticAddBasisOfOrder_two_of_zero_mem_and_consecutive_right`.
- `theoremE` (`main.tex`, lines 111–113):
  `isMinimalAsymptoticAddBasisOfOrder_of_nat_isLeast_consecutive` and
  `isMinimalAsymptoticAddBasisOfOrder_of_int_isLeast_consecutive`.
- `\label{thm2}` and Section 4 (`Proof of Theorem \ref{thm2}`, lines 124–126 and 197–236):
  `isMinimalAsymptoticAddBasisOfOrder_of_zero_mem_first_and_consecutive`,
  `isMinimalAsymptoticAddBasisOfOrder_of_zero_mem_first_and_int_consecutive`,
  `isMinimalAsymptoticAddBasisOfOrder_of_zero_mem_and_consecutive`,
  `isMinimalAsymptoticAddBasisOfOrder_of_zero_mem_and_logb_consecutive`,
  `isMinimalAsymptoticAddBasisOfOrder_of_zero_mem_first_and_logb_consecutive`, and the strict
  separation witness `exists_partition_minimal_not_all_consecutive` (`strictGenPartition`).
- Remark 1.4 after `\label{thm2}` (`main.tex`, lines 127–128):
  `int_isLeast_log_div_log_lt_ceil_add_one` and `nat_isLeast_log_div_log_lt_ceil_add_one`.
-/

public section
open scoped Pointwise
namespace Papers.arxiv_2301_11148

/-! ### 1. Auxiliary lemmas on dyadic consecutive sums, ceilings, and integer intervals -/

private lemma ceil_logb_two_add_one_eq_clog (h : ℕ) :
    ⌈Real.logb 2 ((h : ℝ) + 1)⌉₊ = Nat.clog 2 (h + 1) := by
  simpa using Real.natCeil_logb_natCast 2 (h + 1)

private lemma sum_two_pow_Ico_add_two_pow (a L : ℕ) :
    (∑ u ∈ Finset.Ico a (a + L), 2 ^ u) + 2 ^ a = 2 ^ a * 2 ^ L := by
  have hr (n : ℕ) : (∑ k ∈ Finset.range n, 2 ^ k) + 1 = 2 ^ n := by
    induction n with | zero => simp | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, ← hr L, mul_add_one, Finset.mul_sum]
  exact congrArg (· + 2 ^ a) (Finset.sum_congr rfl fun k _ ↦ pow_add 2 a k)

private lemma exists_nat_Ico_subset_of_int_Ico_subset_image {W : Set ℕ} {r : ℕ}
    {a : ℤ} (ha : Set.Ico a (a + (r : ℤ)) ⊆ ((↑) : ℕ → ℤ) '' W) :
    ∃ a₀ : ℕ, Set.Ico a₀ (a₀ + r) ⊆ W := by
  rcases Nat.eq_zero_or_pos r with rfl | _
  · exact ⟨0, fun k hk ↦ by simp only [Set.mem_Ico, add_zero] at hk; omega⟩
  · obtain ⟨a₀, -, _⟩ := ha ⟨le_refl a, by omega⟩
    refine ⟨a₀, fun k hk ↦ ?_⟩; rw [Set.mem_Ico] at hk
    obtain ⟨m, hmW, hmk⟩ := ha (⟨by omega, by omega⟩ : (k : ℤ) ∈ Set.Ico a (a + (r : ℤ)))
    exact Nat.cast_injective hmk ▸ hmW

/-! ### 2. Consecutive-block sufficient condition for minimal bases of order `h` -/

private lemma exists_mem_binaryPowerBasis_of_zero_mem {h : ℕ} {W : Fin h → Set ℕ}
    (hdisj : Pairwise fun i j ↦ Disjoint (W i) (W j)) {i₀ i₁ : Fin h}
    (h0 : 0 ∈ W i₀) (hne : i₀ ≠ i₁) {a T : ℕ} (ha : a ∈ (W i₁).binaryPowerBasis)
    {b : Fin h → ℕ} (hb : ∀ r, b r ∈ ⋃ i, (W i).binaryPowerBasis)
    (hsum : ∑ r, b r = a + ∑ m ∈ Finset.univ.erase i₁, binaryTruncSum (W m) T) :
    ∃ r, b r ∈ (W i₀).binaryPowerBasis := by
  classical
  have ha_even := even_of_mem_binaryPowerBasis_of_zero_notMem
    (fun h0₁ ↦ Set.disjoint_left.mp (hdisj hne) h0 h0₁) ha
  have hi₀_odd : Odd (binaryTruncSum (W i₀) T) := by
    rw [odd_iff_zero_mem_bitSupport, ← Finset.mem_coe, coe_bitSupport_binaryTruncSum]
    exact ⟨h0, Set.mem_Iic.mpr (Nat.zero_le T)⟩
  have htr {m : Fin h} {v : ℕ} (hv : v ∈ (binaryTruncSum (W m) T).bitSupport) : v ∈ W m :=
    (coe_bitSupport_binaryTruncSum (W := W m) (T := T) ▸ Finset.mem_coe.mpr hv).1
  have hrest_even : Even (∑ m ∈ (Finset.univ.erase i₁).erase i₀, binaryTruncSum (W m) T) :=
    Finset.even_sum _ fun m hm ↦ Nat.not_odd_iff_even.mp fun hodd ↦
      Set.disjoint_left.mp (hdisj (Finset.mem_erase.mp hm).1)
        (htr (odd_iff_zero_mem_bitSupport.mp hodd)) h0
  have hsum_odd : Odd (∑ r, b r) := by
    rw [hsum, ← Finset.add_sum_erase (Finset.univ.erase i₁) (fun m ↦ binaryTruncSum (W m) T)
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i₀⟩), ← add_assoc]
    exact (ha_even.add_odd hi₀_odd).add_even hrest_even
  obtain ⟨r, hr_odd⟩ : ∃ r : Fin h, Odd (b r) := by
    by_contra hall; push Not at hall
    exact (Nat.not_even_iff_odd.mpr hsum_odd) (Finset.even_sum _ fun r _ ↦ hall r)
  obtain ⟨m, hbm⟩ := Set.mem_iUnion.mp (hb r)
  have hm_eq : m = i₀ := by
    by_contra hm_ne; exact Set.disjoint_left.mp (hdisj hm_ne)
      (zero_mem_of_mem_binaryPowerBasis_of_odd hbm hr_odd) h0
  exact ⟨r, hm_eq ▸ hbm⟩

private lemma exists_mem_binaryPowerBasis_of_consecutive_block {h : ℕ} (hh : 1 ≤ h)
    {W : Fin h → Set ℕ} (hdisj : Pairwise fun i j ↦ Disjoint (W i) (W j))
    {i₁ j : Fin h} (hjne : j ≠ i₁) {a T a_j L : ℕ}
    (ha : a ∈ (W i₁).binaryPowerBasis) (hL : h + 1 ≤ 2 ^ L)
    (hblk : Set.Ico a_j (a_j + L) ⊆ W j ∩ Set.Iic T)
    {b : Fin h → ℕ} (hb : ∀ r, b r ∈ ⋃ i, (W i).binaryPowerBasis)
    (hsum : ∑ r, b r = a + ∑ m ∈ Finset.univ.erase i₁, binaryTruncSum (W m) T) :
    ∃ r, b r ∈ (W j).binaryPowerBasis := by
  classical
  by_contra hnot; push Not at hnot
  have hbr_not_Wj : ∀ r : Fin h, ∀ x ∈ (b r).bitSupport, x ∉ W j := fun r x hx hxWj ↦ by
    obtain ⟨m, hbm⟩ := Set.mem_iUnion.mp (hb r)
    exact Set.disjoint_left.mp (hdisj fun hmj ↦ by rw [hmj] at hbm; exact hnot r hbm)
      (Set.bitSupport_subset_of_mem_binaryPowerBasis hbm hx) hxWj
  let n_T := a + ∑ m ∈ Finset.univ.erase i₁, binaryTruncSum (W m) T
  have htr {m : Fin h} {v : ℕ} (hv : v ∈ (binaryTruncSum (W m) T).bitSupport) : v ∈ W m :=
    (coe_bitSupport_binaryTruncSum (W := W m) (T := T) ▸ Finset.mem_coe.mpr hv).1
  have htr_disj : ((Finset.univ.erase i₁ : Finset (Fin h)) : Set (Fin h)).PairwiseDisjoint
      (fun m ↦ (binaryTruncSum (W m) T).bitSupport) := fun _ _ _ _ hm ↦
    Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ Set.disjoint_left.mp (hdisj hm) (htr h₁) (htr h₂)
  have hnT_supp : n_T.bitSupport = a.bitSupport ∪
      (Finset.univ.erase i₁).biUnion (fun m ↦ (binaryTruncSum (W m) T).bitSupport) := by
    have ha_disj : Disjoint a.bitSupport
        (∑ m ∈ Finset.univ.erase i₁, binaryTruncSum (W m) T).bitSupport := by
      rw [Nat.bitSupport_finset_sum_of_pairwiseDisjoint htr_disj]
      refine Finset.disjoint_left.mpr fun v hva hvU ↦ ?_
      obtain ⟨m, hm, hvm⟩ := Finset.mem_biUnion.mp hvU
      exact Set.disjoint_left.mp (hdisj (Finset.mem_erase.mp hm).1.symm)
        (Set.bitSupport_subset_of_mem_binaryPowerBasis ha hva) (htr hvm)
    dsimp only [n_T]; rw [Nat.bitSupport_add_of_disjoint ha_disj,
      Nat.bitSupport_finset_sum_of_pairwiseDisjoint htr_disj]
  let M := a_j + L; let I := Finset.Ico a_j M; let S := n_T.bitSupport.filter (· < M)
  have hI_sub_S : I ⊆ S := fun u hu ↦ Finset.mem_filter.mpr ⟨hnT_supp ▸ Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨j, Finset.mem_erase.mpr ⟨hjne, Finset.mem_univ j⟩,
      by rw [← Finset.mem_coe, coe_bitSupport_binaryTruncSum]; exact hblk (Finset.mem_Ico.mp hu)⟩),
    (Finset.mem_Ico.mp hu).2⟩
  let T_idx := Finset.univ.sigma (fun r : Fin h ↦ (b r).bitSupport)
  have hS_cong : (∑ u ∈ S, 2 ^ u) ≡ (∑ p ∈ T_idx, 2 ^ p.2) [MOD 2 ^ M] := by
    have hrem := Nat.sum_two_pow_mod_two_pow n_T.bitSupport M
    rw [Nat.sum_two_pow_bitSupport n_T] at hrem
    rw [Finset.sum_sigma, show ∑ r : Fin h, ∑ x ∈ (b r).bitSupport, 2 ^ x = ∑ r : Fin h, b r
      from Finset.sum_congr rfl fun r _ ↦ Nat.sum_two_pow_bitSupport (b r), hsum, Nat.ModEq,
      Nat.mod_eq_of_lt (Nat.sum_two_pow_lt_two_pow fun u hu ↦ (Finset.mem_filter.mp hu).2),
      ← hrem]
  obtain ⟨J, hJ_spec, hJ_disj⟩ := exists_disjoint_nonempty_subset_sum_two_pow_eq_of_modEq
    S T_idx Sigma.snd M (fun u hu ↦ (Finset.mem_filter.mp hu).2) hS_cong
  let F' (r : Fin h) := (b r).bitSupport.filter (fun x ↦ (⟨r, x⟩ : Σ _ : Fin h, ℕ) ∈ I.biUnion J)
  have hF'_lt : ∀ r : Fin h, ∀ x ∈ F' r, x < a_j := fun r x hx ↦ by
    obtain ⟨hx_supp, hx_biU⟩ := Finset.mem_filter.mp hx
    obtain ⟨u, huI, hxu⟩ := Finset.mem_biUnion.mp hx_biU
    have hx_le_u : x ≤ u := (Nat.pow_le_pow_iff_right (by omega)).mp
      ((hJ_spec u (hI_sub_S huI)).2.2 ▸ Finset.single_le_sum
        (f := fun p : Σ _ : Fin h, ℕ ↦ 2 ^ p.2) (fun _ _ ↦ Nat.zero_le _) hxu)
    by_contra hx_ge; push Not at hx_ge
    exact hbr_not_Wj r x hx_supp
      (hblk ⟨hx_ge, lt_of_le_of_lt hx_le_u (Finset.mem_Ico.mp huI).2⟩).1
  have hI_sum_eq : ∑ u ∈ I, 2 ^ u = ∑ r : Fin h, ∑ x ∈ F' r, 2 ^ x := by
    have hbiU : I.biUnion J = Finset.univ.sigma F' := by
      ext ⟨r, x⟩; simp only [F', Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨fun hp ↦ let ⟨_, huI, hpu⟩ := Finset.mem_biUnion.mp hp
        ⟨(Finset.mem_sigma.mp ((hJ_spec _ (hI_sub_S huI)).1 hpu)).2, hp⟩, (·.2)⟩
    rw [Finset.sum_congr rfl (fun u hu ↦ ((hJ_spec u (hI_sub_S hu)).2.2).symm),
      ← Finset.sum_biUnion (hJ_disj.subset (Finset.coe_subset.mpr hI_sub_S)),
      hbiU, Finset.sum_sigma]
  have hsum_lt : ∑ r : Fin h, ∑ x ∈ F' r, 2 ^ x < h * 2 ^ a_j :=
    (Finset.sum_lt_sum_of_nonempty ⟨⟨0, hh⟩, Finset.mem_univ _⟩
      fun r _ ↦ Nat.sum_two_pow_lt_two_pow (hF'_lt r)).trans_eq (by simp)
  have hI_id := sum_two_pow_Ico_add_two_pow a_j L
  change (∑ u ∈ I, 2 ^ u) + 2 ^ a_j = 2 ^ a_j * 2 ^ L at hI_id; rw [hI_sum_eq] at hI_id
  have := Nat.lt_of_mul_lt_mul_left (show 2 ^ a_j * 2 ^ L < 2 ^ a_j * (h + 1) by
    linarith [hI_id, hsum_lt, show h * 2 ^ a_j + 2 ^ a_j = 2 ^ a_j * (h + 1) by ring])
  omega

/-- **Consecutive-block criterion for minimal binary power asymptotic bases.**
If `2 ≤ h` and `W : Fin h → Set ℕ` partitions `ℕ` into pairwise disjoint infinite sets with
`0 ∈ W i₀` and `⌈Real.log ((h : ℝ) + 1) / Real.log 2⌉₊` consecutive integers in every `W i`
(`i ≠ i₀`), then `⋃ i, (W i).binaryPowerBasis` is a minimal asymptotic basis of order `h`. -/
theorem isMinimalAsymptoticAddBasisOfOrder_of_zero_mem_and_consecutive
    {h : ℕ} (hh : 2 ≤ h) {W : Fin h → Set ℕ} (hdisj : Pairwise fun i j ↦ Disjoint (W i) (W j))
    (hcov : ⋃ i, W i = Set.univ) (hinf : ∀ i, (W i).Infinite) {i₀ : Fin h} (h0 : 0 ∈ W i₀)
    (hcons : ∀ i : Fin h, i ≠ i₀ →
      ∃ a : ℕ, Set.Ico a (a + ⌈Real.log ((h : ℝ) + 1) / Real.log 2⌉₊) ⊆ W i) :
    (⋃ i, (W i).binaryPowerBasis).IsMinimalAsymptoticAddBasisOfOrder h := by
  classical
  let L := ⌈Real.log ((h : ℝ) + 1) / Real.log 2⌉₊
  have hL : h + 1 ≤ 2 ^ L := by
    dsimp only [L]; rw [Real.log_div_log, ceil_logb_two_add_one_eq_clog]
    exact Nat.le_pow_clog (by omega) (h + 1)
  rw [Set.isMinimalAsymptoticAddBasisOfOrder_iff_infinite_essentialSumset]
  refine ⟨isAsymptoticAddBasisOfOrder_iUnion_binaryPowerBasis hcov, fun a haA ↦ ?_⟩
  obtain ⟨i₁, ha⟩ := Set.mem_iUnion.mp haA
  by_contra hfin; obtain ⟨N, hN⟩ := (Set.not_infinite.mp hfin).bddAbove
  choose w hwW hwN using fun j : Fin h ↦ (hinf j).exists_gt N
  let c (j : Fin h) := if hj : j ≠ i₀ then (hcons j hj).choose else 0
  have hc_sub (j : Fin h) (hj : j ≠ i₀) : Set.Ico (c j) (c j + L) ⊆ W j := by
    dsimp only [c]; split_ifs; exact (hcons j hj).choose_spec
  let T := a + N + (∑ j : Fin h, w j) + ∑ j : Fin h, (c j + L)
  have hw_le_T (j : Fin h) : w j ≤ T := by
    have := Finset.single_le_sum (f := w) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j); omega
  have hc_le_T (j : Fin h) : c j + L ≤ T := by
    have := Finset.single_le_sum (f := fun m ↦ c m + L) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ j); omega
  have haT : a < 2 ^ (T + 1) := lt_of_le_of_lt (by omega : a ≤ T)
    (lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self T)))
  let n_T := a + ∑ m ∈ Finset.univ.erase i₁, binaryTruncSum (W m) T
  let j₁ : Fin h := if i₁ = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hj₁_ne : j₁ ≠ i₁ := by
    by_cases hi₁0 : i₁ = ⟨0, by omega⟩ <;> simp [j₁, hi₁0, Ne.symm, Fin.ext_iff]
  have hn_gt_N : N < n_T := by
    have h1 : 2 ^ w j₁ ≤ binaryTruncSum (W j₁) T :=
      binaryTruncSum_eq_sum_filter (W := W j₁) (T := T) ▸ Finset.single_le_sum (f := fun v ↦ 2 ^ v)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (hw_le_T j₁), hwW j₁⟩)
    have h2 := Finset.single_le_sum (f := fun m ↦ binaryTruncSum (W m) T)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hj₁_ne, Finset.mem_univ j₁⟩)
    have := Nat.lt_two_pow_self (n := w j₁); have := hwN j₁; dsimp only [n_T]; omega
  refine Nat.lt_irrefl N (lt_of_lt_of_le hn_gt_N (hN (Set.mem_essentialSumset_iff.mpr
    ⟨add_sum_binaryTruncSum_erase_mem_nsmul_iUnion ha fun j _ ↦
        ⟨w j, hwW j, Set.mem_Iic.mpr (hw_le_T j)⟩, fun hn_erase ↦ ?_⟩)))
  obtain ⟨b, hb_mem, hb_sum⟩ := (Set.mem_nsmul_iff_exists_fin_sum _ h n_T).mp hn_erase
  have hbA (r : Fin h) : b r ∈ ⋃ i, (W i).binaryPowerBasis := (hb_mem r).1
  have hsurj (j : Fin h) (hjne : j ≠ i₁) : ∃ r, b r ∈ (W j).binaryPowerBasis := by
    by_cases hji₀ : j = i₀
    · subst hji₀; exact exists_mem_binaryPowerBasis_of_zero_mem hdisj h0 hjne ha hbA hb_sum
    · exact exists_mem_binaryPowerBasis_of_consecutive_block (by omega) hdisj hjne (a_j := c j)
        ha hL (fun u hu ↦ ⟨hc_sub j hji₀ hu,
          Set.mem_Iic.mpr (by have := hu.2; have := hc_le_T j; omega)⟩) hbA hb_sum
  obtain ⟨r₀, hr₀⟩ := exists_eq_of_sum_eq_add_binaryTruncSum_compl hdisj ha haT hbA hsurj hb_sum
  exact Set.mem_singleton_iff.not.mp (hb_mem r₀).2 hr₀

/-- Specialization with `0` in the first block `W ⟨0, _⟩`. -/
theorem isMinimalAsymptoticAddBasisOfOrder_of_zero_mem_first_and_consecutive
    {h : ℕ} (hh : 2 ≤ h) {W : Fin h → Set ℕ} (hdisj : Pairwise fun i j ↦ Disjoint (W i) (W j))
    (hcov : ⋃ i, W i = Set.univ) (hinf : ∀ i, (W i).Infinite) (h0 : 0 ∈ W ⟨0, by omega⟩)
    (hcons : ∀ i : Fin h, i ≠ ⟨0, by omega⟩ →
      ∃ a : ℕ, Set.Ico a (a + ⌈Real.log ((h : ℝ) + 1) / Real.log 2⌉₊) ⊆ W i) :
    (⋃ i, (W i).binaryPowerBasis).IsMinimalAsymptoticAddBasisOfOrder h :=
  isMinimalAsymptoticAddBasisOfOrder_of_zero_mem_and_consecutive hh hdisj hcov hinf h0 hcons

/-- Base-`2` logarithm (`Real.logb 2`) formulation of the consecutive-block criterion. -/
theorem isMinimalAsymptoticAddBasisOfOrder_of_zero_mem_and_logb_consecutive
    {h : ℕ} (hh : 2 ≤ h) {W : Fin h → Set ℕ} (hdisj : Pairwise fun i j ↦ Disjoint (W i) (W j))
    (hcov : ⋃ i, W i = Set.univ) (hinf : ∀ i, (W i).Infinite) {i₀ : Fin h} (h0 : 0 ∈ W i₀)
    (hcons : ∀ i : Fin h, i ≠ i₀ → ∃ a : ℕ, Set.Ico a (a + ⌈Real.logb 2 ((h : ℝ) + 1)⌉₊) ⊆ W i) :
    (⋃ i, (W i).binaryPowerBasis).IsMinimalAsymptoticAddBasisOfOrder h :=
  isMinimalAsymptoticAddBasisOfOrder_of_zero_mem_and_consecutive hh hdisj hcov hinf h0
    fun i hi ↦ by rw [Real.log_div_log]; exact hcons i hi

/-- Base-`2` logarithm (`Real.logb 2`) formulation with `0` in `W ⟨0, _⟩`. -/
theorem isMinimalAsymptoticAddBasisOfOrder_of_zero_mem_first_and_logb_consecutive
    {h : ℕ} (hh : 2 ≤ h) {W : Fin h → Set ℕ} (hdisj : Pairwise fun i j ↦ Disjoint (W i) (W j))
    (hcov : ⋃ i, W i = Set.univ) (hinf : ∀ i, (W i).Infinite) (h0 : 0 ∈ W ⟨0, by omega⟩)
    (hcons : ∀ i : Fin h, i ≠ ⟨0, by omega⟩ →
      ∃ a : ℕ, Set.Ico a (a + ⌈Real.logb 2 ((h : ℝ) + 1)⌉₊) ⊆ W i) :
    (⋃ i, (W i).binaryPowerBasis).IsMinimalAsymptoticAddBasisOfOrder h :=
  isMinimalAsymptoticAddBasisOfOrder_of_zero_mem_and_logb_consecutive hh hdisj hcov hinf h0 hcons

/-- Integer-ceiling (`⌈Real.log ((h : ℝ) + 1) / Real.log 2⌉ : ℤ`) formulation of the
consecutive-block criterion for minimal binary power asymptotic bases of order `h`. -/
theorem isMinimalAsymptoticAddBasisOfOrder_of_zero_mem_first_and_int_consecutive
    {h : ℕ} (hh : 2 ≤ h) {W : Fin h → Set ℕ} (hdisj : Pairwise fun i j ↦ Disjoint (W i) (W j))
    (hcov : ⋃ i, W i = Set.univ) (hinf : ∀ i, (W i).Infinite) (h0 : 0 ∈ W ⟨0, by omega⟩)
    (hcons : ∀ i : Fin h, i ≠ ⟨0, by omega⟩ →
      ∃ a : ℤ, Set.Ico a (a + ⌈Real.log ((h : ℝ) + 1) / Real.log 2⌉) ⊆ ((↑) : ℕ → ℤ) '' W i) :
    (⋃ i, (W i).binaryPowerBasis).IsMinimalAsymptoticAddBasisOfOrder h := by
  have hceil : (⌈Real.log ((h : ℝ) + 1) / Real.log 2⌉₊ : ℤ) =
      ⌈Real.log ((h : ℝ) + 1) / Real.log 2⌉ := Int.natCast_ceil_eq_ceil <| by
    rw [Real.log_div_log]
    exact Real.logb_nonneg (by norm_num) (by linarith [show (0 : ℝ) ≤ h from Nat.cast_nonneg h])
  refine isMinimalAsymptoticAddBasisOfOrder_of_zero_mem_first_and_consecutive
    hh hdisj hcov hinf h0 fun i hi ↦ ?_
  obtain ⟨a, ha⟩ := hcons i hi; rw [← hceil] at ha
  exact exists_nat_Ico_subset_of_int_Ico_subset_image ha

/-! ### 3. Universal consecutive-block criterion via the least integer above `log h / log 2` -/

/-- **Universal consecutive-block criterion over `ℕ`.**
If `h ≥ 2`, `r : ℕ` is the least natural number exceeding `Real.log h / Real.log 2`, and every
block of a partition `W : Fin h → Set ℕ` into infinite sets contains `r` consecutive natural
numbers, then `⋃ i, (W i).binaryPowerBasis` is a minimal asymptotic basis of order `h`. -/
theorem isMinimalAsymptoticAddBasisOfOrder_of_nat_isLeast_consecutive
    {h r : ℕ} (hh : 2 ≤ h) (hr : IsLeast {m : ℕ | Real.log (h : ℝ) / Real.log 2 < (m : ℝ)} r)
    {W : Fin h → Set ℕ} (hdisj : Pairwise fun i j ↦ Disjoint (W i) (W j))
    (hcov : ⋃ i, W i = Set.univ) (hinf : ∀ i, (W i).Infinite)
    (hcons : ∀ i, ∃ a : ℕ, Set.Ico a (a + r) ⊆ W i) :
    (⋃ i, (W i).binaryPowerBasis).IsMinimalAsymptoticAddBasisOfOrder h := by
  have hr_eq := (show IsLeast {m : ℕ | Real.logb 2 (h : ℝ) < (m : ℝ)} r by
    simpa only [Real.log_div_log] using hr).unique (nat_isLeast_logb_two_lt_ceil_add_one (by omega))
  obtain ⟨i₀, h0⟩ := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ (0 : ℕ))
  exact isMinimalAsymptoticAddBasisOfOrder_of_zero_mem_and_logb_consecutive
    hh hdisj hcov hinf h0 fun i _ ↦ hr_eq ▸ hcons i

/-- Universal consecutive-block criterion over `ℤ`.
If `h ≥ 2`, `r : ℤ` is the least integer exceeding `Real.log h / Real.log 2`, and every block of
a partition `W : Fin h → Set ℕ` into infinite sets contains `r` consecutive integers, then
`⋃ i, (W i).binaryPowerBasis` is a minimal asymptotic basis of order `h`. -/
theorem isMinimalAsymptoticAddBasisOfOrder_of_int_isLeast_consecutive {h : ℕ} (hh : 2 ≤ h) {r : ℤ}
    (hr : IsLeast {m : ℤ | Real.log (h : ℝ) / Real.log 2 < (m : ℝ)} r)
    {W : Fin h → Set ℕ} (hdisj : Pairwise fun i j ↦ Disjoint (W i) (W j))
    (hcov : ⋃ i, W i = Set.univ) (hinf : ∀ i, (W i).Infinite)
    (hcons : ∀ i, ∃ a : ℤ, Set.Ico a (a + r) ⊆ ((↑) : ℕ → ℤ) '' W i) :
    (⋃ i, (W i).binaryPowerBasis).IsMinimalAsymptoticAddBasisOfOrder h := by
  have hr_eq := (show IsLeast {m : ℤ | Real.logb 2 (h : ℝ) < (m : ℝ)} r by
    simpa only [Real.log_div_log] using hr).unique (int_isLeast_logb_two_lt_ceil_add_one (by omega))
  have hL_int : (⌈Real.logb 2 ((h : ℝ) + 1)⌉₊ : ℤ) = r :=
    hr_eq ▸ Int.natCast_ceil_eq_ceil (Real.logb_nonneg (by norm_num) (by linarith))
  refine isMinimalAsymptoticAddBasisOfOrder_of_nat_isLeast_consecutive hh (by
    simpa only [Real.log_div_log] using nat_isLeast_logb_two_lt_ceil_add_one (h := h) (by omega))
    hdisj hcov hinf fun i ↦ ?_
  obtain ⟨a, ha⟩ := hcons i; rw [← hL_int] at ha
  exact exists_nat_Ico_subset_of_int_Ico_subset_image ha

/-! ### 4. Concrete `h = 3` partition separating the zero-block criterion from universal blocks -/

/-- Explicit `3`-block partition of `ℕ`: `W 0 = {0} ∪ {n ≥ 5 | n % 3 = 0}`,
`W 1 = {1, 2} ∪ {n ≥ 5 | n % 3 = 1}`, and `W 2 = {3, 4} ∪ {n ≥ 5 | n % 3 = 2}`. -/
@[expose] def strictGenPartition (i : Fin 3) : Set ℕ :=
  match i.val with
  | 0 => {0} ∪ {n : ℕ | 5 ≤ n ∧ n % 3 = 0}
  | 1 => {1, 2} ∪ {n : ℕ | 5 ≤ n ∧ n % 3 = 1}
  | _ => {3, 4} ∪ {n : ℕ | 5 ≤ n ∧ n % 3 = 2}

/-- Definitional formula for `strictGenPartition`. -/
theorem strictGenPartition_def : strictGenPartition = fun i : Fin 3 ↦ match i.val with
    | 0 => {0} ∪ {n : ℕ | 5 ≤ n ∧ n % 3 = 0}
    | 1 => {1, 2} ∪ {n : ℕ | 5 ≤ n ∧ n % 3 = 1}
    | _ => {3, 4} ∪ {n : ℕ | 5 ≤ n ∧ n % 3 = 2} := rfl

/-- Evaluation of `strictGenPartition` at index `0`. -/
@[simp] theorem strictGenPartition_zero :
    strictGenPartition 0 = {0} ∪ {n | 5 ≤ n ∧ n % 3 = 0} := rfl

/-- Evaluation of `strictGenPartition` at index `1`. -/
@[simp] theorem strictGenPartition_one :
    strictGenPartition 1 = {1, 2} ∪ {n | 5 ≤ n ∧ n % 3 = 1} := rfl

/-- Evaluation of `strictGenPartition` at index `2`. -/
@[simp] theorem strictGenPartition_two :
    strictGenPartition 2 = {3, 4} ∪ {n | 5 ≤ n ∧ n % 3 = 2} := rfl

/-- The blocks `strictGenPartition 0`, `1`, and `2` are pairwise disjoint. -/
theorem pairwise_disjoint_strictGenPartition :
    Pairwise fun i j ↦ Disjoint (strictGenPartition i) (strictGenPartition j) := by
  intro i j _; rw [Set.disjoint_left]; intro n _ _
  fin_cases i <;> fin_cases j <;> simp_all [strictGenPartition] <;> omega

/-- The blocks `strictGenPartition i` (`i : Fin 3`) cover `ℕ`. -/
theorem iUnion_strictGenPartition : ⋃ i, strictGenPartition i = Set.univ := by
  ext n; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  rcases (by omega : 5 ≤ n ∨ n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4) with
      h5 | rfl | rfl | rfl | rfl | rfl
  · rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with r | r | r
    exacts [⟨0, by simp [h5, r]⟩, ⟨1, by simp [h5, r]⟩, ⟨2, by simp [h5, r]⟩]
  exacts [⟨0, by simp⟩, ⟨1, by simp⟩, ⟨1, by simp⟩, ⟨2, by simp⟩, ⟨2, by simp⟩]

/-- Each block `strictGenPartition i` (`i : Fin 3`) is infinite. -/
theorem infinite_strictGenPartition (i : Fin 3) : (strictGenPartition i).Infinite := by
  refine Set.infinite_of_not_bddAbove fun ⟨B, hB⟩ ↦ ?_
  have := hB (show 3 * (B + 2) + i.val ∈ strictGenPartition i by
    fin_cases i <;> simp [strictGenPartition] <;> omega); omega

/-- `0` belongs to `strictGenPartition 0`. -/
theorem zero_mem_strictGenPartition_zero : 0 ∈ strictGenPartition 0 := by simp

/-- `strictGenPartition 1` and `2` contain `⌈Real.log ((3 : ℝ) + 1) / Real.log 2⌉₊ = 2`
consecutive natural numbers. -/
theorem consecutive_strictGenPartition (i : Fin 3) (hi : i ≠ 0) :
    ∃ a : ℕ, Set.Ico a (a + ⌈Real.log ((3 : ℝ) + 1) / Real.log 2⌉₊) ⊆ strictGenPartition i := by
  rw [show ⌈Real.log ((3 : ℝ) + 1) / Real.log 2⌉₊ = 2 by
    change ⌈Real.log (((3 : ℕ) : ℝ) + 1) / Real.log 2⌉₊ = 2
    rw [Real.log_div_log, ceil_logb_two_add_one_eq_clog]; decide]
  fin_cases i
  · contradiction
  · exact ⟨1, fun n hn ↦ by rw [Set.mem_Ico] at hn; simp [strictGenPartition]; omega⟩
  · exact ⟨3, fun n hn ↦ by rw [Set.mem_Ico] at hn; simp [strictGenPartition]; omega⟩

/-- The binary power basis associated with `strictGenPartition` is a minimal asymptotic additive
basis of order `3`. -/
theorem isMinimalAsymptoticAddBasisOfOrder_strictGenPartition :
    (⋃ i, (strictGenPartition i).binaryPowerBasis).IsMinimalAsymptoticAddBasisOfOrder 3 :=
  isMinimalAsymptoticAddBasisOfOrder_of_zero_mem_first_and_consecutive (by omega)
    pairwise_disjoint_strictGenPartition iUnion_strictGenPartition infinite_strictGenPartition
    zero_mem_strictGenPartition_zero consecutive_strictGenPartition

/-- `strictGenPartition 0` contains no two consecutive natural numbers. -/
theorem not_exists_consecutive_two_strictGenPartition_zero :
    ¬ ∃ a : ℕ, Set.Ico a (a + 2) ⊆ strictGenPartition 0 := by
  rintro ⟨a, ha⟩
  have h0 : a ∈ strictGenPartition 0 := ha ⟨le_refl a, by omega⟩
  have h1 : a + 1 ∈ strictGenPartition 0 := ha ⟨by omega, by omega⟩
  simp only [strictGenPartition_zero, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    at h0 h1; omega

/-- Combined separation witness at `h = 3`: `strictGenPartition` yields a minimal basis of
order `3` even though `strictGenPartition 0` contains no `r = 2` consecutive natural numbers. -/
theorem exists_partition_minimal_not_all_consecutive :
    ∃ (W : Fin 3 → Set ℕ) (r : ℕ),
      Pairwise (fun i j ↦ Disjoint (W i) (W j)) ∧ (⋃ i, W i = Set.univ) ∧
      (∀ i, (W i).Infinite) ∧ 0 ∈ W 0 ∧
      IsLeast {m : ℕ | Real.log (3 : ℝ) / Real.log 2 < (m : ℝ)} r ∧
      (∀ i : Fin 3, i ≠ 0 → ∃ a : ℕ, Set.Ico a (a + r) ⊆ W i) ∧
      ¬ (∃ a : ℕ, Set.Ico a (a + r) ⊆ W 0) ∧
      (⋃ i, (W i).binaryPowerBasis).IsMinimalAsymptoticAddBasisOfOrder 3 := by
  have hleast : IsLeast {m : ℕ | Real.log (3 : ℝ) / Real.log 2 < (m : ℝ)} 2 := by
    have h := nat_isLeast_logb_two_lt_ceil_add_one (h := 3) (by omega)
    rw [show ⌈Real.logb 2 (((3 : ℕ) : ℝ) + 1)⌉₊ = 2 by
      rw [ceil_logb_two_add_one_eq_clog]; decide] at h
    simpa only [Real.log_div_log, Nat.cast_ofNat] using h
  exact ⟨strictGenPartition, 2, pairwise_disjoint_strictGenPartition, iUnion_strictGenPartition,
    infinite_strictGenPartition, zero_mem_strictGenPartition_zero, hleast, fun i hi ↦ by
      fin_cases i
      · contradiction
      · exact ⟨1, fun n hn ↦ by rw [Set.mem_Ico] at hn; simp [strictGenPartition]; omega⟩
      · exact ⟨3, fun n hn ↦ by rw [Set.mem_Ico] at hn; simp [strictGenPartition]; omega⟩,
    not_exists_consecutive_two_strictGenPartition_zero,
    isMinimalAsymptoticAddBasisOfOrder_strictGenPartition⟩

/-! ### 5. Order-`2` consecutive-integer non-minimality, parity rigidity, and sufficiency -/

private lemma notMem_two_nsmul_of_mem_left_of_consecutive {W₁ W₂ : Set ℕ} {k : ℕ}
    (hkW₁ : k ∈ W₁) (hk1W₁ : k + 1 ∈ W₁) {b : ℕ} (hbW₁ : b ∈ W₁.binaryPowerBasis)
    (hb_ne : 2 ^ (k + 1) + b ∉ ({3 * 2 ^ k, 5 * 2 ^ k} : Set ℕ)) :
    2 ^ (k + 1) + b ∈ 2 • ((W₁.binaryPowerBasis ∪ W₂.binaryPowerBasis) \ {2 ^ (k + 1)}) := by
  classical
  let F := b.bitSupport; have hFsum := Nat.sum_two_pow_bitSupport b
  have hFW₁ := Set.bitSupport_subset_of_mem_binaryPowerBasis hbW₁
  have hne (S : Finset ℕ) (hk : k ∈ S) : ∑ u ∈ S, 2 ^ u ≠ 2 ^ (k + 1) := fun h ↦ by
    have := congrArg Nat.bitSupport h
    rw [Nat.bitSupport_sum_two_pow, Nat.bitSupport_two_pow, Finset.ext_iff] at this
    simpa using (this k).mp hk
  have h2 {x y : ℕ} (hx : x ∈ (W₁.binaryPowerBasis ∪ W₂.binaryPowerBasis) \ {2 ^ (k + 1)})
      (hy : y ∈ (W₁.binaryPowerBasis ∪ W₂.binaryPowerBasis) \ {2 ^ (k + 1)}) :
      x + y ∈ 2 • ((W₁.binaryPowerBasis ∪ W₂.binaryPowerBasis) \ {2 ^ (k + 1)}) :=
    (Fin.sum_univ_two ![x, y]) ▸ Set.sum_mem_nsmul fun p ↦ by fin_cases p <;> simp [hx, hy]
  by_cases hkF : k ∈ F
  · let F' := F.erase k
    have hb_split : b = 2 ^ k + ∑ u ∈ F', 2 ^ u := by
      rw [← hFsum, ← Finset.add_sum_erase F (fun u ↦ 2 ^ u) hkF]
    by_cases hF'emp : F' = ∅
    · exfalso; exact hb_ne (Or.inl (by rw [hb_split, hF'emp]; simp [pow_succ]; ring))
    · by_cases hF'sing : F' = {k + 1}
      · exfalso; exact hb_ne (Or.inr (by rw [hb_split, hF'sing]; simp [pow_succ]; ring))
      · have hy₁_ne : ∑ u ∈ F', 2 ^ u ≠ 2 ^ (k + 1) := fun h ↦ hF'sing <| by
          simpa only [Nat.bitSupport_sum_two_pow, Nat.bitSupport_two_pow] using
            congrArg Nat.bitSupport h
        have hn_sum : (∑ u ∈ ({k, k + 1} : Finset ℕ), 2 ^ u) + ∑ u ∈ F', 2 ^ u =
            2 ^ (k + 1) + b := by
          have := Finset.sum_pair (f := fun u ↦ 2 ^ u) (by omega : k ≠ k + 1); rw [hb_split]; omega
        exact hn_sum ▸ h2
          ⟨Or.inl (Set.sum_two_pow_mem_binaryPowerBasis (fun u hu ↦ (Finset.mem_insert.mp hu).elim
            (· ▸ hkW₁) fun hu' ↦ (Finset.mem_singleton.mp hu') ▸ hk1W₁) ⟨k, by simp⟩),
            hne _ (Finset.mem_insert_self k _)⟩
          ⟨Or.inl (Set.sum_two_pow_mem_binaryPowerBasis
            ((Finset.coe_subset.mpr (Finset.erase_subset k F)).trans hFW₁)
            (Finset.nonempty_iff_ne_empty.mpr hF'emp)), hy₁_ne⟩
  · exact (by rw [Finset.sum_insert hkF, hFsum, pow_succ]; ring :
        2 ^ k + ∑ u ∈ insert k F, 2 ^ u = 2 ^ (k + 1) + b) ▸ h2
      ⟨Or.inl (Set.two_pow_mem_binaryPowerBasis hkW₁),
        ne_of_lt (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self k))⟩
      ⟨Or.inl (Set.sum_two_pow_mem_binaryPowerBasis (fun u hu ↦ (Finset.mem_insert.mp hu).elim
        (· ▸ hkW₁) fun h ↦ hFW₁ h) ⟨k, by simp⟩), hne _ (Finset.mem_insert_self k F)⟩

private lemma notMem_two_nsmul_of_mem_right_of_no_consecutive {W₁ W₂ : Set ℕ} {k : ℕ}
    (hdisj : Disjoint W₁ W₂) (hcov : W₁ ∪ W₂ = Set.univ) (h0 : 0 ∈ W₁)
    (hkW₁ : k ∈ W₁) (hk1W₁ : k + 1 ∈ W₁) (hcons₂ : ¬ ∃ n : ℕ, n ∈ W₂ ∧ n + 1 ∈ W₂)
    {b : ℕ} (hbW₂ : b ∈ W₂.binaryPowerBasis) :
    2 ^ (k + 1) + b ∈ 2 • ((W₁.binaryPowerBasis ∪ W₂.binaryPowerBasis) \ {2 ^ (k + 1)}) := by
  classical
  let F := b.bitSupport; have hFW₂ := Set.bitSupport_subset_of_mem_binaryPowerBasis hbW₂
  have hu_pos (u : ℕ) (hu : u ∈ F) : 1 ≤ u := by
    by_contra hu0; exact Set.disjoint_left.mp hdisj h0 ((by omega : u = 0) ▸ hFW₂ hu)
  let x₀ := ∑ v ∈ insert k (F.image (· - 1)), 2 ^ v
  have hx₀A : x₀ ∈ W₁.binaryPowerBasis ∪ W₂.binaryPowerBasis :=
    Or.inl (Set.sum_two_pow_mem_binaryPowerBasis (fun v hv ↦ by
      rcases Finset.mem_insert.mp hv with rfl | hvG
      · exact hkW₁
      · obtain ⟨u, huF, rfl⟩ := Finset.mem_image.mp hvG
        have huW₂ : (u - 1) + 1 ∈ W₂ := by
          rw [show (u - 1) + 1 = u by have := hu_pos u huF; omega]; exact hFW₂ huF
        exact ((hcov ▸ Set.mem_univ (u - 1)) : u - 1 ∈ W₁ ∪ W₂).resolve_right
          fun hp ↦ hcons₂ ⟨u - 1, hp, huW₂⟩) ⟨k, by simp⟩)
  have hx₀_ne : x₀ ≠ 2 ^ (k + 1) := fun h ↦ by
    have := congrArg Nat.bitSupport h
    rw [Nat.bitSupport_sum_two_pow, Nat.bitSupport_two_pow, Finset.ext_iff] at this
    simpa using (this k).mp (Finset.mem_insert_self k _)
  have hkG : k ∉ F.image (· - 1) := fun hk_mem ↦ by
    obtain ⟨u, huF, huk⟩ := Finset.mem_image.mp hk_mem
    exact Set.disjoint_left.mp hdisj hk1W₁
      ((by have := hu_pos u huF; omega : k + 1 = u) ▸ (hFW₂ huF : u ∈ W₂))
  have hx₀_double : x₀ + x₀ = 2 ^ (k + 1) + b := by
    have hsplit : x₀ = 2 ^ k + ∑ u ∈ F, 2 ^ (u - 1) := by
      dsimp only [x₀]; rw [Finset.sum_insert hkG]; congr 1
      exact Finset.sum_image fun u₁ h₁ u₂ h₂ _ ↦ by
        have := hu_pos u₁ h₁; have := hu_pos u₂ h₂; omega
    have htwo : 2 * ∑ u ∈ F, 2 ^ (u - 1) = b := by
      rw [Finset.mul_sum, ← Nat.sum_two_pow_bitSupport b]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have h1 : (u - 1) + 1 = u := by have := hu_pos u hu; omega
      rw [show 2 * 2 ^ (u - 1) = 2 ^ ((u - 1) + 1) by rw [pow_succ]; ring, h1]
    rw [hsplit]; linarith [htwo, show 2 ^ (k + 1) = 2 * 2 ^ k by rw [pow_succ]; ring]
  exact hx₀_double ▸ (Fin.sum_univ_two ![x₀, x₀]) ▸ Set.sum_mem_nsmul fun p ↦ by
    fin_cases p <;> exact ⟨hx₀A, hx₀_ne⟩

/-- **Order-`2` non-minimality when only the zero-containing block has consecutive integers.**
If `W₁` and `W₂` partition `ℕ` with `0 ∈ W₁`, `W₁` contains consecutive natural numbers, and `W₂`
does not, then `W₁.binaryPowerBasis ∪ W₂.binaryPowerBasis` is not a minimal basis of order `2`. -/
theorem not_isMinimalAsymptoticAddBasisOfOrder_two_of_consecutive
    {W₁ W₂ : Set ℕ} (hdisj : Disjoint W₁ W₂) (hcov : W₁ ∪ W₂ = Set.univ)
    (h0 : 0 ∈ W₁) (hcons₁ : ∃ k : ℕ, k ∈ W₁ ∧ k + 1 ∈ W₁)
    (hcons₂ : ¬ ∃ n : ℕ, n ∈ W₂ ∧ n + 1 ∈ W₂) :
    ¬ (W₁.binaryPowerBasis ∪ W₂.binaryPowerBasis).IsMinimalAsymptoticAddBasisOfOrder 2 := by
  classical
  obtain ⟨k, hkW₁, hk1W₁⟩ := hcons₁
  let A := W₁.binaryPowerBasis ∪ W₂.binaryPowerBasis; let a₀ := 2 ^ (k + 1); intro hmin
  have hess_inf : (A.essentialSumset 2 a₀).Infinite :=
    (Set.isMinimalAsymptoticAddBasisOfOrder_iff_infinite_essentialSumset.mp hmin).2 a₀
      (Set.mem_union_left _ (Set.two_pow_mem_binaryPowerBasis hk1W₁))
  have hess_sub : A.essentialSumset 2 a₀ ⊆ {3 * 2 ^ k, 5 * 2 ^ k} := fun n hn ↦ by
    obtain ⟨hn2A, hn2A'⟩ := Set.mem_essentialSumset_iff.mp hn
    obtain ⟨f, hfA, hfsum⟩ := (Set.mem_nsmul_iff_exists_fin_sum A 2 n).mp hn2A
    rw [Fin.sum_univ_two] at hfsum
    have hhit : f 0 = a₀ ∨ f 1 = a₀ := by
      by_contra hboth; push Not at hboth
      exact hn2A' (hfsum ▸ (Fin.sum_univ_two ![f 0, f 1]) ▸ Set.sum_mem_nsmul fun p ↦ by
        fin_cases p <;> exact ⟨hfA _, by tauto⟩)
    obtain ⟨b, hbA, hn_eq⟩ : ∃ b ∈ A, n = a₀ + b := hhit.elim
      (fun h ↦ ⟨f 1, hfA 1, by rw [← hfsum, h]⟩)
      (fun h ↦ ⟨f 0, hfA 0, by rw [← hfsum, h, add_comm]⟩)
    rcases hbA with hbW₁ | hbW₂
    · by_contra hb_ne; rw [hn_eq] at hb_ne
      exact hn2A' (hn_eq ▸ notMem_two_nsmul_of_mem_left_of_consecutive hkW₁ hk1W₁ hbW₁ hb_ne)
    · exact False.elim (hn2A' (hn_eq ▸
        notMem_two_nsmul_of_mem_right_of_no_consecutive hdisj hcov h0 hkW₁ hk1W₁ hcons₂ hbW₂))
  exact hess_inf (((Set.finite_singleton (5 * 2 ^ k)).insert (3 * 2 ^ k)).subset hess_sub)

/-- **Parity rigidity of consecutive-free partitions of `ℕ`.**
If `W₁` and `W₂` partition `ℕ` with `0 ∈ W₁` and neither block contains consecutive natural
numbers, then `W₁ = {n | n % 2 = 0}` and `W₂ = {n | n % 2 = 1}`. -/
theorem eq_even_odd_of_zero_mem_of_no_consecutive
    {W₁ W₂ : Set ℕ} (hdisj : Disjoint W₁ W₂) (hcov : W₁ ∪ W₂ = Set.univ)
    (h0 : 0 ∈ W₁) (hcons₁ : ¬ ∃ n : ℕ, n ∈ W₁ ∧ n + 1 ∈ W₁)
    (hcons₂ : ¬ ∃ n : ℕ, n ∈ W₂ ∧ n + 1 ∈ W₂) :
    W₁ = {n : ℕ | n % 2 = 0} ∧ W₂ = {n : ℕ | n % 2 = 1} := by
  have halt (n : ℕ) : (n % 2 = 0 → n ∈ W₁) ∧ (n % 2 = 1 → n ∈ W₂) := by
    induction n with
    | zero => exact ⟨fun _ ↦ h0, fun h ↦ by omega⟩
    | succ n ih => exact ⟨fun _ ↦ ((hcov ▸ Set.mem_univ (n + 1)) : n + 1 ∈ W₁ ∪ W₂).resolve_right
      fun hn1 ↦ hcons₂ ⟨n, ih.2 (by omega), hn1⟩, fun _ ↦ ((hcov ▸ Set.mem_univ (n + 1)) :
      n + 1 ∈ W₁ ∪ W₂).resolve_left fun hn1 ↦ hcons₁ ⟨n, ih.1 (by omega), hn1⟩⟩
  refine ⟨Set.ext fun n ↦ ⟨fun hn ↦ ?_, (halt n).1⟩, Set.ext fun n ↦ ⟨fun hn ↦ ?_, (halt n).2⟩⟩
  · simp only [Set.mem_ofPred_eq]; by_contra
    exact Set.disjoint_left.mp hdisj hn ((halt n).2 (by omega))
  · simp only [Set.mem_ofPred_eq]; by_contra
    exact Set.disjoint_left.mp hdisj ((halt n).1 (by omega)) hn

/-- **Order-`2` sufficiency when the zero-free block contains consecutive integers.**
If `W₁` and `W₂` are disjoint infinite subsets covering `ℕ` with `0 ∈ W₁` and `W₂` contains
consecutive natural numbers, then `W₁.binaryPowerBasis ∪ W₂.binaryPowerBasis` is a minimal
asymptotic additive basis of order `2`. -/
theorem isMinimalAsymptoticAddBasisOfOrder_two_of_zero_mem_and_consecutive_right
    {W₁ W₂ : Set ℕ} (hdisj : Disjoint W₁ W₂) (hcov : W₁ ∪ W₂ = Set.univ)
    (hinf₁ : W₁.Infinite) (hinf₂ : W₂.Infinite) (h0 : 0 ∈ W₁)
    (hcons₂ : ∃ n : ℕ, n ∈ W₂ ∧ n + 1 ∈ W₂) :
    (W₁.binaryPowerBasis ∪ W₂.binaryPowerBasis).IsMinimalAsymptoticAddBasisOfOrder 2 := by
  let W : Fin 2 → Set ℕ := ![W₁, W₂]
  have hiU_eq (S₁ S₂ : Set ℕ) : (⋃ i : Fin 2, ![S₁, S₂] i) = S₁ ∪ S₂ := by
    ext n; simp only [Set.mem_iUnion, Set.mem_union]
    exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp_all, fun h ↦ h.elim (⟨0, ·⟩) (⟨1, ·⟩)⟩
  have hiU : (⋃ i, (W i).binaryPowerBasis) = W₁.binaryPowerBasis ∪ W₂.binaryPowerBasis := by
    rw [show (fun i ↦ (W i).binaryPowerBasis) = ![W₁.binaryPowerBasis, W₂.binaryPowerBasis] from
      funext fun i ↦ by fin_cases i <;> rfl]; exact hiU_eq _ _
  rw [← hiU]
  refine isMinimalAsymptoticAddBasisOfOrder_of_zero_mem_first_and_consecutive (by omega)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [W, hdisj.symm])
    ((hiU_eq W₁ W₂).trans hcov) (fun i ↦ by fin_cases i <;> simp [W, hinf₁, hinf₂])
    (by simpa [W] using h0) fun i hi ↦ ?_
  fin_cases i
  · contradiction
  · obtain ⟨a, ha0, ha1⟩ := hcons₂
    rw [show ⌈Real.log (((2 : ℕ) : ℝ) + 1) / Real.log 2⌉₊ = 2 by
      rw [Real.log_div_log, ceil_logb_two_add_one_eq_clog]; decide]
    exact ⟨a, fun u hu ↦ by
      rw [Set.mem_Ico] at hu; rcases (by omega : u = a ∨ u = a + 1) with rfl | rfl <;> simpa [W]⟩

/-- **Complete order-`2` characterization of minimal binary power asymptotic bases.**
If `W₁` and `W₂` are disjoint infinite sets covering `ℕ` with `0 ∈ W₁`, then
`W₁.binaryPowerBasis ∪ W₂.binaryPowerBasis` is a minimal asymptotic additive basis of order `2`
if and only if either `W₁` contains no consecutive natural numbers or `W₂` contains consecutive
natural numbers. -/
theorem isMinimalAsymptoticAddBasisOfOrder_two_iff
    {W₁ W₂ : Set ℕ} (hdisj : Disjoint W₁ W₂) (hcov : W₁ ∪ W₂ = Set.univ)
    (hinf₁ : W₁.Infinite) (hinf₂ : W₂.Infinite) (h0 : 0 ∈ W₁) :
    (W₁.binaryPowerBasis ∪ W₂.binaryPowerBasis).IsMinimalAsymptoticAddBasisOfOrder 2 ↔
      (¬ ∃ n : ℕ, n ∈ W₁ ∧ n + 1 ∈ W₁) ∨ (∃ n : ℕ, n ∈ W₂ ∧ n + 1 ∈ W₂) := by
  constructor
  · intro hmin
    by_contra hnot
    rw [not_or, not_not] at hnot
    exact not_isMinimalAsymptoticAddBasisOfOrder_two_of_consecutive
      hdisj hcov h0 hnot.1 hnot.2 hmin
  · rintro (hno₁ | hcons₂)
    · by_cases hcons₂ : ∃ n : ℕ, n ∈ W₂ ∧ n + 1 ∈ W₂
      · exact isMinimalAsymptoticAddBasisOfOrder_two_of_zero_mem_and_consecutive_right
          hdisj hcov hinf₁ hinf₂ h0 hcons₂
      · obtain ⟨hW₁, hW₂⟩ := eq_even_odd_of_zero_mem_of_no_consecutive hdisj hcov h0 hno₁ hcons₂
        have hiU : (⋃ i : Fin 2, {n : ℕ | n % 2 = i.1}.binaryPowerBasis) =
            W₁.binaryPowerBasis ∪ W₂.binaryPowerBasis := by
          ext x
          simp only [Set.mem_iUnion, Set.mem_union, hW₁, hW₂]
          exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> [exact Or.inl hi; exact Or.inr hi],
            fun hx ↦ hx.elim (⟨0, ·⟩) (⟨1, ·⟩)⟩
        exact hiU ▸ isMinimalAsymptoticAddBasisOfOrder_modPartition (h := 2) (le_refl 2)
    · exact isMinimalAsymptoticAddBasisOfOrder_two_of_zero_mem_and_consecutive_right
        hdisj hcov hinf₁ hinf₂ h0 hcons₂

/-- For every natural number `h ≥ 1`, `⌈Real.log ((h : ℝ) + 1) / Real.log 2⌉` is the least
integer `r` strictly greater than `Real.log (h : ℝ) / Real.log 2`. -/
theorem int_isLeast_log_div_log_lt_ceil_add_one {h : ℕ} (hh : 1 ≤ h) :
    IsLeast {r : ℤ | Real.log (h : ℝ) / Real.log 2 < (r : ℝ)}
      ⌈Real.log ((h : ℝ) + 1) / Real.log 2⌉ := by
  simpa only [Real.log_div_log] using int_isLeast_logb_two_lt_ceil_add_one hh

/-- For every natural number `h ≥ 1`, `⌈Real.log ((h : ℝ) + 1) / Real.log 2⌉₊` is the least
natural number `r` strictly greater than `Real.log (h : ℝ) / Real.log 2`. -/
theorem nat_isLeast_log_div_log_lt_ceil_add_one {h : ℕ} (hh : 1 ≤ h) :
    IsLeast {r : ℕ | Real.log (h : ℝ) / Real.log 2 < (r : ℝ)}
      ⌈Real.log ((h : ℝ) + 1) / Real.log 2⌉₊ := by
  simpa only [Real.log_div_log] using nat_isLeast_logb_two_lt_ceil_add_one hh

end Papers.arxiv_2301_11148

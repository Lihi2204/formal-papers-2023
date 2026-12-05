module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shoichi Kamada, "On the construction of a family of sets of positive integers closed under taking
subsets", arXiv:2306.10895v2, https://arxiv.org/abs/2306.10895. Original paper copyright (c) 2023
Shoichi Kamada, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2306_10895.NormKDynamics

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finsupp.Single

/-!
# Norm-$k$ Counterexamples and Ultimate Completeness Boundary Witness

This module formalizes compiling counterexamples and boundary witnesses for the norm-$k$ operator
$\mathcal{J}^{(k)}$ and the dynamical map $\mathcal{G}_k$ from Sections 4 and 5 of Shoichi Kamada,
*On the construction of a family of sets of positive integers closed under taking subsets*
(`arXiv:2306.10895v2`).

## Main declarations

- `Papers.arxiv_2306_10895.normKGSet_fourteen_four_nine_eq`: finite-set counterexample at
  `k = 14`, `a = 4` to the proof claims `|𝒥_1^{(k)}({a, 2a + 1, ...})| = 1`,
  `𝒢_k({a, 2a + 1, ...}) = {a, 2a, ...}`, and `𝒢_k({a, 2a}) = {a, 2a}`.
- `Papers.arxiv_2306_10895.normKGSet_fourteen_four_ge_nine_counterexample`: infinite-set witness
  `A = insert 4 {x : ℕ+ | 9 ≤ (x : ℕ)}` at `k = 14`, `a = 4` showing
  `prefixOp (normKOp 14) A 1 = {6, 8}` and `normKGSet 14 A ∩ Set.Iic 7 = {4, 7}`.
- `Papers.arxiv_2306_10895.exists_ultimatelyComplete_not_forall_prefixOp`: intended-domain
  witness showing that `IsUltimatelyComplete (normKOp 7) A` holds while `(1 : ℕ+) ∉ A` and
  `(1 : ℕ+) ∉ ⋃ i, prefixOp (normKOp 7) A i`.

## Source correspondence

- `Construction2025.tex`:
  - Section 4, ultimate completeness (`lines 670-671`):
    `Papers.arxiv_2306_10895.exists_ultimatelyComplete_not_forall_prefixOp`.
  - Subsection 5.3, Limit & Fixed-Point Partition Prop proof (`lines 922-967`):
    `Papers.arxiv_2306_10895.normKGSet_fourteen_four_nine_eq`,
    `Papers.arxiv_2306_10895.normKGSet_fourteen_four_ge_nine_counterexample`.

## Formalization notes

- `Papers.arxiv_2306_10895.normKGSet_fourteen_four_nine_eq` and
  `Papers.arxiv_2306_10895.normKGSet_fourteen_four_ge_nine_counterexample` witness the proof
  discrepancy at `k = 14`, `a = 4` in `Construction2025.tex` (`lines 943-952`).
- `Papers.arxiv_2306_10895.exists_ultimatelyComplete_not_forall_prefixOp` witnesses the missing
  "sufficiently large" qualifier in `Construction2025.tex` (`lines 670-671`).
- See `Papers/arxiv_2306_10895/README.md` for details.
-/

@[expose] public section

namespace Papers.arxiv_2306_10895

open Filter Set

private lemma pnat_one_le (x : ℕ+) : (1 : ℕ+) ≤ x :=
  Nat.succ_le_of_lt x.2

private lemma greedyNext_eq_of_mem_cover {J : Set ℕ+ → Set ℕ+} (hcoinf : CoInfiniteOnFinset J)
    {A B : Finset ℕ+} {c : ℕ+}
    (hcov : ∀ x < c, x ∈ (A : Set ℕ+) ∪ J (A : Set ℕ+) ∪ (B : Set ℕ+))
    (hc : c ∉ (A : Set ℕ+) ∪ J (A : Set ℕ+) ∪ (B : Set ℕ+)) :
    greedyNext J A B = c :=
  le_antisymm ((isLeast_greedyNext hcoinf A B).2 hc)
    (not_lt.mp fun hlt ↦ greedyNext_notMem hcoinf A B (hcov _ hlt))

private lemma greedyElem_one_eq_one {J : Set ℕ+ → Set ℕ+} (h0 : J ∅ = ∅)
    (hcoinf : CoInfiniteOnFinset J) (σ : ℕ+ → Fin 2) :
    greedyElem J σ 1 = 1 := by
  rw [greedyElem_def, show (1 : ℕ+).natPred = 0 from rfl, greedyA_zero, greedyB_zero]
  refine greedyNext_eq_of_mem_cover hcoinf (fun x hx ↦ (not_lt_of_ge (pnat_one_le x) hx).elim) ?_
  simp [h0]

private lemma mod_four_notMem_normKOp_four {k : ℕ} (hk : k ≤ 16) {x : ℕ+}
    (hx : ¬ 2 ∣ (x : ℕ)) :
    x ∉ normKOp k ({4} : Set ℕ+) := by
  rw [mem_normKOp_iff]
  rintro ⟨y, w, hsupp, hnorm, hsum, hw⟩
  have hdiv4 : (4 : ℤ) ∣ ∑ b ∈ y.support, y b * (b : ℤ) := by
    refine Finset.dvd_sum fun b hb ↦ ?_
    have hb4 : b = 4 := Set.mem_singleton_iff.mp (hsupp (Finset.mem_coe.mpr hb))
    rw [hb4]
    exact dvd_mul_of_dvd_right (by norm_num : (4 : ℤ) ∣ ((4 : ℕ+) : ℤ)) _
  have hsum_eq : w * (x : ℤ) = - ∑ b ∈ y.support, y b * (b : ℤ) :=
    eq_neg_of_add_eq_zero_right hsum
  have hdvd4 : 4 ∣ w.natAbs * (x : ℕ) := by
    have h1 : (4 : ℤ) ∣ w * (x : ℤ) := hsum_eq ▸ dvd_neg.mpr hdiv4
    have h2 : ((4 : ℕ) : ℤ) ∣ (((w.natAbs * (x : ℕ) : ℕ) : ℤ)) := by
      have h3 : (((w.natAbs * (x : ℕ) : ℕ) : ℤ)) = (w * (x : ℤ)).natAbs := by
        rw [Int.natAbs_mul]; push_cast; simp
      rw [h3]
      exact Int.dvd_natAbs.mpr h1
    exact Int.natCast_dvd_natCast.mp h2
  have hcop : Nat.Coprime 4 (x : ℕ) :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hx).pow_left 2
  have hdvd_w : 4 ∣ w.natAbs := hcop.dvd_of_dvd_mul_right hdvd4
  have h4_le : 4 ≤ w.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hw) hdvd_w
  have hsq16 : (16 : ℤ) ≤ w ^ 2 := by
    have hnat16 : 16 ≤ w.natAbs ^ 2 := by nlinarith
    have h16' : (16 : ℤ) ≤ (w.natAbs : ℤ) ^ 2 := by exact_mod_cast hnat16
    rwa [Int.natAbs_sq] at h16'
  have hnonneg : (0 : ℤ) ≤ ∑ b ∈ y.support, (y b) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hk16 : (k : ℤ) ≤ 16 := by exact_mod_cast hk
  linarith

private lemma mem_normKOp_of_pair {k : ℕ} {A : Set ℕ+} {a b : ℕ+} (ha : a ∈ A)
    (ca cb : ℤ) (hcb : cb ≠ 0) (hnorm : ca ^ 2 + cb ^ 2 < (k : ℤ))
    (hsum : ca * (a : ℤ) + cb * (b : ℤ) = 0) :
    b ∈ normKOp k A := by
  rw [mem_normKOp_iff]
  let y : ℕ+ →₀ ℤ := Finsupp.single a ca
  have hsupp : y.support ⊆ ({a} : Finset ℕ+) := Finsupp.support_single_subset
  refine ⟨y, cb, fun c hc ↦ ?_, ?_, ?_, hcb⟩
  · rw [Finset.mem_singleton.mp (hsupp (Finset.mem_coe.mp hc))]
    exact ha
  · have hs : (∑ c ∈ y.support, (y c) ^ 2) = ca ^ 2 := by
      rw [Finset.sum_subset hsupp fun c _ hcn ↦ by
            rw [Finsupp.notMem_support_iff.mp hcn]; norm_num,
        Finset.sum_singleton]
      simp [y]
    rw [hs]; exact hnorm
  · have hs : (∑ c ∈ y.support, y c * (c : ℤ)) = ca * (a : ℤ) := by
      rw [Finset.sum_subset hsupp fun c _ hcn ↦ by
            rw [Finsupp.notMem_support_iff.mp hcn, zero_mul],
        Finset.sum_singleton]
      simp [y]
    rw [hs]; exact hsum

private lemma mem_nonStarSet_iff_of_empty {J : Set ℕ+ → Set ℕ+} (h0 : J ∅ = ∅)
    {A : Set ℕ+} {a : ℕ+} :
    a ∈ nonStarSet J A ↔ a ∈ A ∨ a ∉ J (A ∩ Set.Iio a) := by
  rw [mem_nonStarSet_iff, mem_iUnion_prefixOp_iff_of_empty h0]
  tauto

private lemma nthPos_range_strictMono_apply {f : ℕ+ → ℕ+} (hf : StrictMono f) (r : ℕ+) :
    nthPos (Set.range f) r = f r := by
  have hT : (Set.range f).Infinite := Set.infinite_range_of_injective hf.injective
  have hnat : ∀ m : ℕ, nthPos (Set.range f) m.succPNat = f m.succPNat := fun m ↦ by
    induction m with
    | zero =>
      have h0 : (0 : ℕ).succPNat = 1 := rfl
      rw [h0]
      refine le_antisymm ?_ ?_
      · obtain ⟨j, hj⟩ := (mem_iff_exists_nthPos hT).mp ⟨1, rfl⟩
        rw [← hj]; exact (nthPos_le_nthPos_iff hT).mpr (pnat_one_le j)
      · obtain ⟨k, hk⟩ : ∃ k : ℕ+, f k = nthPos (Set.range f) 1 := nthPos_mem hT 1
        rw [← hk]; exact hf.monotone (pnat_one_le k)
    | succ m ih =>
      refine le_antisymm ?_ ?_
      · obtain ⟨i, hi⟩ := (mem_iff_exists_nthPos hT).mp ⟨(m + 1).succPNat, rfl⟩
        have hlt_m : m.succPNat < i := (nthPos_lt_nthPos_iff hT).mp
          (by rw [ih, hi]; exact hf (Nat.succPNat_lt_succPNat.mpr (Nat.lt_succ_self m)))
        rw [← hi]; exact (nthPos_le_nthPos_iff hT).mpr (by
          change m + 1 < (i : ℕ) at hlt_m; change m + 1 + 1 ≤ (i : ℕ); omega)
      · obtain ⟨j, hj⟩ : ∃ j : ℕ+, f j = nthPos (Set.range f) (m + 1).succPNat :=
          nthPos_mem hT (m + 1).succPNat
        have hlt_m : m.succPNat < j := hf.lt_iff_lt.mp (by
          rw [← ih, hj]
          exact strictMono_nthPos hT (Nat.succPNat_lt_succPNat.mpr (Nat.lt_succ_self m)))
        rw [← hj]; exact hf.monotone (by
          change m + 1 < (j : ℕ) at hlt_m; change m + 1 + 1 ≤ (j : ℕ); omega)
  simpa [PNat.succPNat_natPred] using hnat r.natPred

private lemma nthPos_eq_of_prefix_strictMono {S : Set ℕ+} (hS : S.Infinite) {f : ℕ+ → ℕ+}
    (hf : StrictMono f) (n : ℕ+)
    (hagree : S ∩ Set.Iic (f n) = Set.range f ∩ Set.Iic (f n)) :
    ∀ k ≤ n, nthPos S k = f k := by
  have hT : (Set.range f).Infinite := Set.infinite_range_of_injective hf.injective
  intro k hk
  rw [← nthPos_range_strictMono_apply hf k]
  refine (nthPos_prefix_eq hT hS n ?_ k hk).symm
  rw [nthPos_range_strictMono_apply hf n]
  exact hagree.symm

private lemma normKGSet_fourteen_four_b {b : ℕ+} (hb4 : 4 < b) {f : ℕ+ → ℕ+}
    (hf : StrictMono f) (hf4 : f 4 = 4) (hf7 : f 7 = b)
    (hagree : nonStarSet (normKOp 14) ({4, b} : Set ℕ+) ∩ Set.Iic (f 7) =
      Set.range f ∩ Set.Iic (f 7)) :
    normKGSet 14 ({4, b} : Set ℕ+) = {4, 7} := by
  let S := nonStarSet (normKOp 14) ({4, b} : Set ℕ+)
  have hSinf : S.Infinite := nonStarSet_infinite (coInfiniteOnFinset_normKOp 14) {4, b}
  have hpre := nthPos_eq_of_prefix_strictMono hSinf hf 7 hagree
  ext n
  rw [mem_normKGSet_iff]
  by_cases hn7 : n ≤ 7
  · rw [hpre n hn7]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    have h4 : f n = 4 ↔ n = 4 := by nth_rw 1 [← hf4]; exact hf.injective.eq_iff
    have h7 : f n = b ↔ n = 7 := by nth_rw 1 [← hf7]; exact hf.injective.eq_iff
    exact or_congr h4 h7
  · have h7lt : (7 : ℕ+) < n := lt_of_not_ge hn7
    have hblt : b < nthPos S n := by
      have h7eq : nthPos S 7 = b := (hpre 7 le_rfl).trans hf7
      rw [← h7eq]
      exact (nthPos_lt_nthPos_iff hSinf).mpr h7lt
    constructor
    · intro hnA
      rcases hnA with h | h
      · exact absurd (lt_trans hb4 (h ▸ hblt)) (lt_irrefl _)
      · exact absurd (h ▸ hblt) (lt_irrefl _)
    · intro hn47
      rcases hn47 with rfl | rfl <;> exact absurd hn7 (by decide)

private lemma normKOp_fourteen_four_facts :
    (5 : ℕ+) ∉ normKOp 14 ({4} : Set ℕ+) ∧
    (6 : ℕ+) ∈ normKOp 14 ({4} : Set ℕ+) ∧
    (7 : ℕ+) ∉ normKOp 14 ({4} : Set ℕ+) ∧
    (8 : ℕ+) ∈ normKOp 14 ({4} : Set ℕ+) :=
  ⟨mod_four_notMem_normKOp_four (by norm_num) (by decide),
   mem_normKOp_of_pair (Set.mem_singleton 4) 3 (-2) (by norm_num)
     (by norm_num) (by norm_num),
   mod_four_notMem_normKOp_four (by norm_num) (by decide),
   mem_normKOp_of_pair (Set.mem_singleton 4) 2 (-1) (by norm_num)
     (by norm_num) (by norm_num)⟩

private lemma inter_Iio_four_b_eq_empty {b x : ℕ+} (hb : 4 ≤ b) (hx : x < 4) :
    ({4, b} : Set ℕ+) ∩ Set.Iio x = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro z ⟨hz, hzx⟩
  have hlt4 : z < 4 := lt_trans hzx hx
  rcases hz with rfl | rfl
  · exact absurd hlt4 (lt_irrefl _)
  · exact absurd (lt_of_le_of_lt hb hlt4) (lt_irrefl _)

private lemma inter_Iio_four_b_eq_singleton {b x : ℕ+} (hx4 : 4 < x) (hxb : x ≤ b) :
    ({4, b} : Set ℕ+) ∩ Set.Iio x = {4} := by
  ext z
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Iio]
  refine ⟨fun ⟨hz, hzx⟩ ↦ hz.elim id fun hzb ↦ absurd (hzb ▸ hzx) (not_lt_of_ge hxb),
    fun hz ↦ ?_⟩
  subst hz; exact ⟨Or.inl rfl, hx4⟩

private lemma mem_nonStarSet_fourteen_four_b_le4 {b x : ℕ+} (hb : 4 ≤ b) (hx4 : (x : ℕ) ≤ 4) :
    x ∈ nonStarSet (normKOp 14) ({4, b} : Set ℕ+) := by
  rw [mem_nonStarSet_iff_of_empty (normKOp_empty 14)]
  by_cases hx_eq : x = 4
  · exact Or.inl (hx_eq ▸ Or.inl rfl)
  · right
    have hxlt4 : x < 4 := lt_of_le_of_ne (by exact_mod_cast hx4) hx_eq
    rw [inter_Iio_four_b_eq_empty hb hxlt4, normKOp_empty]
    exact id

private lemma mem_nonStarSet_fourteen_four_b_five_six_seven {b : ℕ+} (hb : 8 ≤ b) :
    (5 : ℕ+) ∈ nonStarSet (normKOp 14) ({4, b} : Set ℕ+) ∧
    (6 : ℕ+) ∉ nonStarSet (normKOp 14) ({4, b} : Set ℕ+) ∧
    (7 : ℕ+) ∈ nonStarSet (normKOp 14) ({4, b} : Set ℕ+) := by
  obtain ⟨h5, h6, h7, _⟩ := normKOp_fourteen_four_facts
  have hb5 : (5 : ℕ+) ≤ b := le_trans (by decide) hb
  have hb6 : (6 : ℕ+) ≤ b := le_trans (by decide) hb
  have hb7 : (7 : ℕ+) ≤ b := le_trans (by decide) hb
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_nonStarSet_iff_of_empty (normKOp_empty 14)]
    right; rw [inter_Iio_four_b_eq_singleton (by decide) hb5]; exact h5
  · rw [mem_nonStarSet_iff_of_empty (normKOp_empty 14)]
    rintro (hmem | hnot)
    · rcases hmem with h | h
      · simp at h
      · exact not_lt_of_ge hb (h ▸ (by decide : (6 : ℕ+) < 8))
    · exact absurd (by rwa [inter_Iio_four_b_eq_singleton (by decide) hb6] at hnot)
        (not_not.mpr h6)
  · rw [mem_nonStarSet_iff_of_empty (normKOp_empty 14)]
    right; rw [inter_Iio_four_b_eq_singleton (by decide) hb7]; exact h7

private lemma nonStarSet_fourteen_four_nine_agree :
    let f : ℕ+ → ℕ+ := fun k ↦ if (k : ℕ) ≤ 5 then k else if (k : ℕ) = 6 then 7 else k + 2
    StrictMono f ∧ f 4 = 4 ∧ f 7 = 9 ∧
      nonStarSet (normKOp 14) ({4, 9} : Set ℕ+) ∩ Set.Iic (f 7) =
        Set.range f ∩ Set.Iic (f 7) := by
  obtain ⟨hns5, hns6, hns7⟩ := mem_nonStarSet_fourteen_four_b_five_six_seven (b := 9) (by decide)
  let f : ℕ+ → ℕ+ := fun k ↦ if (k : ℕ) ≤ 5 then k else if (k : ℕ) = 6 then 7 else k + 2
  have hfv : ∀ k : ℕ+, (f k : ℕ) =
      if (k : ℕ) ≤ 5 then (k : ℕ) else if (k : ℕ) = 6 then 7 else (k : ℕ) + 2 := fun k ↦ by
    dsimp only [f]; split_ifs <;> rfl
  have hf : StrictMono f := fun k₁ k₂ hlt ↦ by
    change (f k₁ : ℕ) < (f k₂ : ℕ)
    rw [hfv k₁, hfv k₂]
    change (k₁ : ℕ) < (k₂ : ℕ) at hlt
    split_ifs <;> omega
  have hf4 : f 4 = 4 := by simp [f]
  have hf7 : f 7 = 9 := PNat.coe_injective (by simp [f])
  have hagree : nonStarSet (normKOp 14) ({4, 9} : Set ℕ+) ∩ Set.Iic (f 7) =
      Set.range f ∩ Set.Iic (f 7) := by
    rw [hf7]; ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_range]
    refine and_congr_left fun hx9 ↦ ?_
    change (x : ℕ) ≤ 9 at hx9
    have hx1 : 1 ≤ (x : ℕ) := x.2
    rcases (by omega : (x : ℕ) ≤ 4 ∨ (x : ℕ) = 5 ∨ (x : ℕ) = 6 ∨
      (x : ℕ) = 7 ∨ (x : ℕ) = 8 ∨ (x : ℕ) = 9) with hx4 | h5' | h6' | h7' | h8' | h9'
    · exact ⟨fun _ ↦ ⟨x, PNat.coe_injective (by
          have : (x : ℕ) ≤ 5 := by omega
          simp [f, this])⟩, fun _ ↦ mem_nonStarSet_fourteen_four_b_le4 (by decide) hx4⟩
    · have hx5 : x = 5 := PNat.coe_injective h5'; subst hx5
      exact ⟨fun _ ↦ ⟨5, by simp [f]⟩, fun _ ↦ hns5⟩
    · have hx6 : x = 6 := PNat.coe_injective h6'; subst hx6
      refine ⟨fun h ↦ absurd h hns6, fun ⟨k, hk⟩ ↦ by
        exfalso; have hkv := (hfv k).symm.trans (congrArg PNat.val hk); change _ = 6 at hkv
        split_ifs at hkv <;> omega⟩
    · have hx7 : x = 7 := PNat.coe_injective h7'; subst hx7
      exact ⟨fun _ ↦ ⟨6, by simp [f]⟩, fun _ ↦ hns7⟩
    · have hx8 : x = 8 := PNat.coe_injective h8'; subst hx8
      obtain ⟨_, _, _, h8⟩ := normKOp_fourteen_four_facts
      constructor
      · rw [mem_nonStarSet_iff_of_empty (normKOp_empty 14)]
        rintro (hmem | hnot)
        · rcases hmem with h | h <;> simp at h
        · exact absurd (by rwa [inter_Iio_four_b_eq_singleton (by decide) (by decide)] at hnot)
            (not_not.mpr h8)
      · rintro ⟨k, hk⟩
        exfalso; have hkv := (hfv k).symm.trans (congrArg PNat.val hk)
        change _ = 8 at hkv
        split_ifs at hkv <;> omega
    · have hx9' : x = 9 := PNat.coe_injective h9'; subst hx9'
      refine ⟨fun _ ↦ ⟨7, hf7⟩, fun _ ↦ ?_⟩
      rw [mem_nonStarSet_iff_of_empty (normKOp_empty 14)]
      exact Or.inl (Or.inr rfl)
  exact ⟨hf, hf4, hf7, hagree⟩

/-! ### 1. Counterexamples and Ultimate Completeness Witness -/

/-- Finite-set counterexample at `k = 14`, `a = 4` showing that in the proof of the
limit/partition proposition, `prefixOp (normKOp 14) {4, 9} 1 = {6, 8}` (cardinality `2 ≠ 1`),
`normKGSet 14 {4, 9} = {4, 7} ≠ {4, 8}`, and `normKGSet 14 {4, 8} = {4, 7} ≠ {4, 8}`. -/
theorem normKGSet_fourteen_four_nine_eq :
    prefixOp (normKOp 14) ({4, 9} : Set ℕ+) 1 = {6, 8} ∧
      normKGSet 14 ({4, 9} : Set ℕ+) = {4, 7} ∧
      normKGSet 14 ({4, 8} : Set ℕ+) = {4, 7} := by
  obtain ⟨h5, h6, h7, h8⟩ := normKOp_fourteen_four_facts
  obtain ⟨hf9, hf9_4, hf9_7, hagree9⟩ := nonStarSet_fourteen_four_nine_agree
  have hpre49 : prefixOp (normKOp 14) ({4, 9} : Set ℕ+) 1 = {6, 8} := by
    classical
    ext x
    rw [prefixOp_def, Set.mem_ofPred_eq]
    have hnotinf : ¬ ({4, 9} : Set ℕ+).Infinite :=
      Set.Finite.not_infinite (Set.Finite.insert 4 (Set.finite_singleton 9))
    rw [ite_eq_right hnotinf]
    have hcard : ({4, 9} : Set ℕ+).ncard = 2 := by
      rw [← Finset.coe_singleton (9 : ℕ+), ← Finset.coe_insert, Set.ncard_coe_finset]
      decide
    constructor
    · rintro ⟨hxA, hpos, hnc, hxJ⟩
      have hle4 : 4 < x := by
        by_contra! hle
        have hI : ({4, 9} : Set ℕ+) ∩ Set.Iio x = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          intro z ⟨hzA, hzx⟩
          rcases hzA with rfl | rfl
          · exact not_lt_of_ge hle hzx
          · exact not_lt_of_ge (hle.trans (by decide : (4 : ℕ+) ≤ 9)) hzx
        rw [hI, Set.ncard_empty] at hpos
        exact Nat.lt_irrefl 0 hpos
      have hlt9 : x < 9 := by
        by_contra! hge
        have h9x : (9 : ℕ+) < x := lt_of_le_of_ne hge fun heq ↦ hxA (heq ▸ Or.inr rfl)
        have hI : ({4, 9} : Set ℕ+) ∩ Set.Iio x = {4, 9} := Set.inter_eq_left.mpr fun z hz ↦
          hz.elim (fun h ↦ h ▸ lt_trans (by decide : (4 : ℕ+) < 9) h9x) (fun h ↦ h ▸ h9x)
        have h1coe : ((1 : ℕ+) : ℕ) = 1 := rfl
        rw [hI, hcard, h1coe] at hnc
        rcases hnc with h | ⟨_, hle⟩ <;> omega
      rw [inter_Iio_four_b_eq_singleton hle4 (le_of_lt hlt9)] at hxJ
      change (4 : ℕ) < (x : ℕ) at hle4; change (x : ℕ) < 9 at hlt9
      rcases (by omega : (x : ℕ) = 5 ∨ (x : ℕ) = 6 ∨ (x : ℕ) = 7 ∨ (x : ℕ) = 8) with
        h | h | h | h
      · exact absurd ((PNat.coe_injective h : x = 5) ▸ hxJ) h5
      · exact Or.inl (PNat.coe_injective h)
      · exact absurd ((PNat.coe_injective h : x = 7) ▸ hxJ) h7
      · exact Or.inr (PNat.coe_injective h)
    · rintro (rfl | rfl)
      · refine ⟨by decide, ?_, Or.inl ?_, ?_⟩
        · simp [inter_Iio_four_b_eq_singleton (b := 9) (x := 6) (by decide) (by decide)]
        · simp [inter_Iio_four_b_eq_singleton (b := 9) (x := 6) (by decide) (by decide)]
        · simp [inter_Iio_four_b_eq_singleton (b := 9) (x := 6) (by decide) (by decide), h6]
      · refine ⟨by decide, ?_, Or.inl ?_, ?_⟩
        · simp [inter_Iio_four_b_eq_singleton (b := 9) (x := 8) (by decide) (by decide)]
        · simp [inter_Iio_four_b_eq_singleton (b := 9) (x := 8) (by decide) (by decide)]
        · simp [inter_Iio_four_b_eq_singleton (b := 9) (x := 8) (by decide) (by decide), h8]
  have hg49 : normKGSet 14 ({4, 9} : Set ℕ+) = {4, 7} :=
    normKGSet_fourteen_four_b (by decide) hf9 hf9_4 hf9_7 hagree9
  have hg48 : normKGSet 14 ({4, 8} : Set ℕ+) = {4, 7} := by
    obtain ⟨hns5, hns6, hns7⟩ := mem_nonStarSet_fourteen_four_b_five_six_seven (b := 8) (by decide)
    let f : ℕ+ → ℕ+ := fun k ↦ if (k : ℕ) ≤ 5 then k else k + 1
    have hfv : ∀ k : ℕ+, (f k : ℕ) = if (k : ℕ) ≤ 5 then (k : ℕ) else (k : ℕ) + 1 := fun k ↦ by
      dsimp only [f]; split_ifs <;> rfl
    have hf : StrictMono f := fun k₁ k₂ hlt ↦ by
      change (f k₁ : ℕ) < (f k₂ : ℕ)
      rw [hfv k₁, hfv k₂]
      change (k₁ : ℕ) < (k₂ : ℕ) at hlt
      split_ifs <;> omega
    have hf4 : f 4 = 4 := by simp [f]
    have hf7 : f 7 = 8 := PNat.coe_injective (by simp [f])
    have hagree : nonStarSet (normKOp 14) ({4, 8} : Set ℕ+) ∩ Set.Iic (f 7) =
        Set.range f ∩ Set.Iic (f 7) := by
      rw [hf7]; ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_range]
      refine and_congr_left fun hx8 ↦ ?_
      change (x : ℕ) ≤ 8 at hx8
      have hx1 : 1 ≤ (x : ℕ) := x.2
      rcases (by omega : (x : ℕ) ≤ 4 ∨ (x : ℕ) = 5 ∨ (x : ℕ) = 6 ∨
        (x : ℕ) = 7 ∨ (x : ℕ) = 8) with hx4 | h5' | h6' | h7' | h8'
      · exact ⟨fun _ ↦ ⟨x, PNat.coe_injective (by
            have : (x : ℕ) ≤ 5 := by omega
            simp [f, this])⟩, fun _ ↦ mem_nonStarSet_fourteen_four_b_le4 (by decide) hx4⟩
      · have hx5 : x = 5 := PNat.coe_injective h5'; subst hx5
        exact ⟨fun _ ↦ ⟨5, by simp [f]⟩, fun _ ↦ hns5⟩
      · have hx6 : x = 6 := PNat.coe_injective h6'; subst hx6
        refine ⟨fun h ↦ absurd h hns6, fun ⟨k, hk⟩ ↦ by
          exfalso; have hkv := (hfv k).symm.trans (congrArg PNat.val hk); change _ = 6 at hkv
          split_ifs at hkv <;> omega⟩
      · have hx7 : x = 7 := PNat.coe_injective h7'; subst hx7
        exact ⟨fun _ ↦ ⟨6, PNat.coe_injective (by simp [f])⟩, fun _ ↦ hns7⟩
      · have hx8' : x = 8 := PNat.coe_injective h8'; subst hx8'
        refine ⟨fun _ ↦ ⟨7, hf7⟩, fun _ ↦ ?_⟩
        rw [mem_nonStarSet_iff_of_empty (normKOp_empty 14)]
        exact Or.inl (Or.inr rfl)
    exact normKGSet_fourteen_four_b (by decide) hf hf4 hf7 hagree
  exact ⟨hpre49, hg49, hg48⟩

/-- Infinite-set witness at `k = 14`, `a = 4` showing that on `A = insert 4 {x : ℕ+ | 9 ≤ (x : ℕ)}`
(satisfying every standing hypothesis `k ≥ 7`, `a ≥ 3`, `A.Infinite`), `nthPos A 1 = 4`,
`nthPos A 2 = 9`, `prefixOp (normKOp 14) A 1 = {6, 8}`, and `normKGSet 14 A ∩ Set.Iic 7 =
  {4, 7}`. -/
theorem normKGSet_fourteen_four_ge_nine_counterexample :
    let A : Set ℕ+ := insert 4 {x : ℕ+ | 9 ≤ (x : ℕ)}
    A.Infinite ∧ nthPos A 1 = 4 ∧ nthPos A 2 = 9 ∧
      prefixOp (normKOp 14) A 1 = {6, 8} ∧
      normKGSet 14 A ∩ Set.Iic 7 = {4, 7} := by
  let A : Set ℕ+ := insert 4 {x : ℕ+ | 9 ≤ (x : ℕ)}
  let g : ℕ+ → ℕ+ := fun k ↦ if k = 1 then 4 else k + 7
  have hgv : ∀ k : ℕ+, (g k : ℕ) = if k = 1 then 4 else (k : ℕ) + 7 := fun k ↦ by
    dsimp only [g]; split_ifs <;> rfl
  have hg_mono : StrictMono g := fun k₁ k₂ hlt ↦ by
    change (g k₁ : ℕ) < (g k₂ : ℕ)
    rw [hgv k₁, hgv k₂]
    have hlt' : (k₁ : ℕ) < (k₂ : ℕ) := hlt
    have hk1_pos : 1 ≤ (k₁ : ℕ) := k₁.2
    by_cases h1 : k₁ = 1 <;> by_cases h2 : k₂ = 1
    · subst h1; subst h2; exact absurd rfl (ne_of_lt hlt)
    · have hk2_ne : (k₂ : ℕ) ≠ 1 := fun h ↦ h2 (PNat.coe_injective h)
      simp only [h1, ↓reduceIte, h2]; omega
    · subst h2; have hk1_val : ((1 : ℕ+) : ℕ) = 1 := rfl; omega
    · simp only [h1, ↓reduceIte, h2]; omega
  have hg_range : Set.range g = A := by
    ext x
    simp only [Set.mem_range, A, Set.mem_insert_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨k, rfl⟩
      by_cases hk1 : k = 1
      · exact Or.inl (by simp [g, hk1])
      · right; change (g k : ℕ) ≥ 9; rw [hgv k, ite_eq_right (fun h ↦ hk1 h)]
        have hk_ne : (k : ℕ) ≠ 1 := fun h ↦ hk1 (PNat.coe_injective h)
        have hk_pos : 1 ≤ (k : ℕ) := k.2; omega
    · rintro (rfl | hx9)
      · exact ⟨1, by simp [g]⟩
      · change 9 ≤ (x : ℕ) at hx9
        let k : ℕ+ := ⟨(x : ℕ) - 7, by omega⟩
        have hk1 : k ≠ 1 := fun h ↦ by
          have hv := congrArg PNat.val h; dsimp only [k] at hv; change (x : ℕ) - 7 = 1 at hv; omega
        refine ⟨k, PNat.coe_injective ?_⟩
        rw [hgv k, ite_eq_right (fun h ↦ hk1 h)]; change (x : ℕ) - 7 + 7 = (x : ℕ); omega
  have hA_inf : A.Infinite := hg_range ▸ Set.infinite_range_of_injective hg_mono.injective
  have hnthA : ∀ r : ℕ+, nthPos A r = g r := fun r ↦
    hg_range ▸ nthPos_range_strictMono_apply hg_mono r
  have hnth1 : nthPos A 1 = 4 := (hnthA 1).trans (by simp [g])
  have hnth2 : nthPos A 2 = 9 := (hnthA 2).trans (PNat.coe_injective (by simp [g]))
  obtain ⟨h5, h6, h7, h8⟩ := normKOp_fourteen_four_facts
  have himg1 : nthPos A '' Set.Iic 1 = ({4} : Set ℕ+) := by
    ext z
    simp only [Set.mem_image, Set.mem_Iic, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ ⟨1, le_rfl, h ▸ hnth1⟩⟩
    rintro ⟨r, hr1, rfl⟩
    rw [le_antisymm hr1 (pnat_one_le r), hnth1]
  have h11 : (1 : ℕ+) + 1 = 2 := rfl
  have hpreA : prefixOp (normKOp 14) A 1 = {6, 8} := by
    ext x
    rw [mem_prefixOp_iff_nthPos hA_inf 1 x, h11, hnth1, hnth2, himg1]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx4, hx9, hxJ⟩
      change (4 : ℕ) < (x : ℕ) at hx4; change (x : ℕ) < 9 at hx9
      rcases (by omega : (x : ℕ) = 5 ∨ (x : ℕ) = 6 ∨ (x : ℕ) = 7 ∨ (x : ℕ) = 8) with
        h | h | h | h
      · exact absurd ((PNat.coe_injective h : x = 5) ▸ hxJ) h5
      · exact Or.inl (PNat.coe_injective h)
      · exact absurd ((PNat.coe_injective h : x = 7) ▸ hxJ) h7
      · exact Or.inr (PNat.coe_injective h)
    · rintro (rfl | rfl)
      · exact ⟨by decide, by decide, h6⟩
      · exact ⟨by decide, by decide, h8⟩
  have hA_cap9 : A ∩ Set.Iic 9 = ({4, 9} : Set ℕ+) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, A, Set.mem_insert_iff, Set.mem_ofPred_eq,
      Set.mem_singleton_iff]
    change (x = 4 ∨ 9 ≤ (x : ℕ)) ∧ (x : ℕ) ≤ 9 ↔ x = 4 ∨ x = 9
    have h9val : ((9 : ℕ+) : ℕ) = 9 := rfl
    refine ⟨?_, fun h ↦ h.elim (fun h4 ↦ ⟨Or.inl h4, h4 ▸ by decide⟩)
      (fun h9 ↦ ⟨Or.inr (h9 ▸ by decide), h9 ▸ le_rfl⟩)⟩
    rintro ⟨rfl | hx9, hx_le⟩
    · exact Or.inl rfl
    · exact Or.inr (PNat.coe_injective (by omega))
  obtain ⟨hf9, hf9_4, hf9_7, hagree9⟩ := nonStarSet_fourteen_four_nine_agree
  have hns_cap9 : nonStarSet (normKOp 14) A ∩ Set.Iic 9 =
      nonStarSet (normKOp 14) ({4, 9} : Set ℕ+) ∩ Set.Iic 9 := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Iic, mem_nonStarSet_iff_of_empty (normKOp_empty 14)]
    refine and_congr_left fun hx9 ↦ ?_
    have hxA_iff : x ∈ A ↔ x ∈ ({4, 9} : Set ℕ+) := by
      have hmem : x ∈ A ∩ Set.Iic 9 ↔ x ∈ ({4, 9} : Set ℕ+) := by rw [hA_cap9]
      simpa [Set.mem_inter_iff, hx9] using hmem
    have hIio_eq : A ∩ Set.Iio x = ({4, 9} : Set ℕ+) ∩ Set.Iio x := by
      rw [← hA_cap9]
      ext z
      simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Iic]
      exact ⟨fun ⟨hzA, hzx⟩ ↦ ⟨⟨hzA, le_trans (le_of_lt hzx) hx9⟩, hzx⟩,
        fun ⟨⟨hzA, _⟩, hzx⟩ ↦ ⟨hzA, hzx⟩⟩
    rw [hxA_iff, hIio_eq]
  have hSinf : (nonStarSet (normKOp 14) A).Infinite :=
    nonStarSet_infinite (coInfiniteOnFinset_normKOp 14) A
  let f9 : ℕ+ → ℕ+ := fun k ↦ if (k : ℕ) ≤ 5 then k else if (k : ℕ) = 6 then 7 else k + 2
  have hf9_4' : f9 4 = 4 := hf9_4
  have hf9_7' : f9 7 = 9 := hf9_7
  have hagreeA : nonStarSet (normKOp 14) A ∩ Set.Iic (f9 7) = Set.range f9 ∩ Set.Iic (f9 7) := by
    rw [hf9_7', hns_cap9, ← hf9_7]
    exact hagree9
  have hpre_ns : ∀ k ≤ 7, nthPos (nonStarSet (normKOp 14) A) k = f9 k :=
    nthPos_eq_of_prefix_strictMono hSinf hf9 7 hagreeA
  have hgA_cap7 : normKGSet 14 A ∩ Set.Iic 7 = {4, 7} := by
    ext n
    simp only [Set.mem_inter_iff, Set.mem_Iic, mem_normKGSet_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    refine ⟨fun ⟨hnG, hn7⟩ ↦ ?_, fun hn47 ↦ ?_⟩
    · rw [hpre_ns n hn7] at hnG
      have hfn_le9 : f9 n ≤ 9 := (hf9_7' ▸ hf9.monotone hn7)
      have hfn49 : f9 n ∈ ({4, 9} : Set ℕ+) := hA_cap9 ▸ ⟨hnG, hfn_le9⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hfn49
      have h4 : f9 n = 4 ↔ n = 4 := by nth_rw 1 [← hf9_4']; exact hf9.injective.eq_iff
      have h7 : f9 n = 9 ↔ n = 7 := by nth_rw 1 [← hf9_7']; exact hf9.injective.eq_iff
      exact (or_congr h4 h7).mp hfn49
    · rcases hn47 with rfl | rfl
      · exact ⟨by rw [hpre_ns 4 (by decide), hf9_4']; exact Set.mem_insert 4 _, by decide⟩
      · exact ⟨by rw [hpre_ns 7 le_rfl, hf9_7']; exact Set.mem_insert_of_mem 4 (by decide), le_rfl⟩
  exact ⟨hA_inf, hnth1, hnth2, hpreA, hgA_cap7⟩

/-- Intended-domain witness showing that ultimate completeness (`IsUltimatelyComplete`) cannot
require `a ∈ ⋃ i, prefixOp J A i` for all `a ∉ A` without "sufficiently large": for
`A = greedyF (normKOp 7) (charEquiv {x : ℕ+ | 2 ≤ (x : ℕ)})`, we have `A ∈ normKFamily 7` and
`IsUltimatelyComplete (normKOp 7) A`, yet `(1 : ℕ+) ∉ A` and
`(1 : ℕ+) ∉ ⋃ i : ℕ+, prefixOp (normKOp 7) A i`. -/
theorem exists_ultimatelyComplete_not_forall_prefixOp :
    let A : Set ℕ+ := greedyF (normKOp 7) (charEquiv {x : ℕ+ | 2 ≤ (x : ℕ)})
    A ∈ normKFamily 7 ∧ IsUltimatelyComplete (normKOp 7) A ∧
      (1 : ℕ+) ∉ A ∧ (1 : ℕ+) ∉ ⋃ i : ℕ+, prefixOp (normKOp 7) A i := by
  let S₂ : Set ℕ+ := {x : ℕ+ | 2 ≤ (x : ℕ)}
  let σ : ℕ+ → Fin 2 := charEquiv S₂
  let A : Set ℕ+ := greedyF (normKOp 7) σ
  have hAk : A ∈ normKFamily 7 :=
    greedyF_mem_forbFamily (normKOp_mono 7) (coInfiniteOnFinset_normKOp 7) σ
  have huc : IsUltimatelyComplete (normKOp 7) A := by
    rw [isUltimatelyComplete_iff_zeros_finite (coInfiniteOnFinset_normKOp 7) A,
      greedyG_greedyF (normKOp_empty 7) (normKOp_mono 7) (coInfiniteOnFinset_normKOp 7) σ]
    refine (Set.finite_singleton (1 : ℕ+)).subset fun n hn ↦ ?_
    rw [Set.mem_ofPred_eq, charEquiv_eq_zero_iff] at hn
    change ¬ 2 ≤ (n : ℕ) at hn
    have hnp : 1 ≤ (n : ℕ) := n.2
    exact Set.mem_singleton_iff.mpr (PNat.coe_injective (show (n : ℕ) = 1 by omega))
  have h1A : (1 : ℕ+) ∉ A := by
    have he1 : greedyElem (normKOp 7) σ 1 = 1 :=
      greedyElem_one_eq_one (normKOp_empty 7) (coInfiniteOnFinset_normKOp 7) σ
    rw [mem_greedyF_iff]
    rintro ⟨n, hn1, hnσ⟩
    rcases le_or_gt n 1 with hle | hlt
    · have : n = 1 := le_antisymm hle (pnat_one_le n)
      rw [this] at hnσ
      simp [σ, S₂] at hnσ
    · have hgt1 : (1 : ℕ+) < greedyElem (normKOp 7) σ n := by
        rw [← he1]
        exact strictMono_greedyElem (normKOp_mono 7) (coInfiniteOnFinset_normKOp 7) σ hlt
      exact absurd hn1 (ne_of_gt hgt1)
  have h1_not_pre : (1 : ℕ+) ∉ ⋃ i : ℕ+, prefixOp (normKOp 7) A i := by
    rw [mem_iUnion_prefixOp_iff_of_empty (normKOp_empty 7)]
    rintro ⟨_, h1J⟩
    have hI : A ∩ Set.Iio 1 = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z ⟨_, hz1⟩ ↦
      not_lt_of_ge (pnat_one_le z) hz1
    rw [hI, normKOp_empty] at h1J
    exact h1J
  exact ⟨hAk, huc, h1A, h1_not_pre⟩

end Papers.arxiv_2306_10895

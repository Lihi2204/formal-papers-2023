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
# Intended-Domain Witnesses and Sharpness Examples for $\mathcal{F}_k(A_\infty)$

This module proves intended-domain fixed-point and joint-satisfiability witnesses, together with
the sharpness counterexample showing that witness support stability in $A_\infty$ is necessary in
Subsection 5.3 (lines 969–1032) of Shoichi Kamada, *On the construction of a family of sets of
positive integers closed under taking subsets* (`arXiv:2306.10895v2`).

## Main declarations

- `Papers.arxiv_2306_10895.fixedPoint_seven_two_three`: non-singleton fixed point
  `{2, 3} ∈ Papers.arxiv_2306_10895.normKFamily 7` of `Papers.arxiv_2306_10895.greedyF`.
- `Papers.arxiv_2306_10895.exists_not_ultimatelyComplete_of_normK_conditions`: counterexample at
  `k = 8` to the literal ultimate completeness proposition when the witness support shifts under
  iterates of `Papers.arxiv_2306_10895.normKGSet 8`.
- `Papers.arxiv_2306_10895.ultimatelyComplete_greedyF_normKLimit_seven_ge_two_witness`:
  intended-domain joint-satisfiability witness at `k = 7` for
  `Papers.arxiv_2306_10895.ultimatelyComplete_greedyF_normKLimit_of_limit_witness`.

## Source correspondence

- `Construction2025.tex`:
  - Subsection `5.1`, Proposition (`\label{prop:fixed_point}`, lines 746–755):
    `Papers.arxiv_2306_10895.fixedPoint_seven_two_three`.
  - Subsection `5.3` (`\label{subsec:norm_k}`, lines 969–1032), Ultimate Completeness Proposition:
    `Papers.arxiv_2306_10895.exists_not_ultimatelyComplete_of_normK_conditions`,
    `Papers.arxiv_2306_10895.ultimatelyComplete_greedyF_normKLimit_seven_ge_two_witness`.

## Formalization notes

See `Papers/arxiv_2306_10895/README.md` for details on the unstable-support counterexample
formalized by `Papers.arxiv_2306_10895.exists_not_ultimatelyComplete_of_normK_conditions`.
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

private lemma infinite_greedyF_of_infinite {J : Set ℕ+ → Set ℕ+} (hmono : Monotone J)
    (hcoinf : CoInfiniteOnFinset J) {σ : ℕ+ → Fin 2} (hσ : {n : ℕ+ | σ n = 1}.Infinite) :
    (greedyF J σ).Infinite := by
  have himg : greedyElem J σ '' {n : ℕ+ | σ n = 1} ⊆ greedyF J σ := by
    rintro x ⟨n, hn, rfl⟩
    exact (mem_greedyF_iff σ).mpr ⟨n, rfl, hn⟩
  exact (hσ.image (strictMono_greedyElem hmono hcoinf σ).injective.injOn).mono himg

private lemma mod_three_notMem_normKOp {k : ℕ} (hk : k ≤ 9) {S : Set ℕ+}
    (hS : ∀ b ∈ S, 3 ∣ (b : ℕ)) {x : ℕ+} (hx3 : ¬ 3 ∣ (x : ℕ)) :
    x ∉ normKOp k S := by
  rw [mem_normKOp_iff]
  rintro ⟨y, w, hsupp, hnorm, hsum, hw⟩
  have hdiv_sum : (3 : ℤ) ∣ ∑ b ∈ y.support, y b * (b : ℤ) := by
    refine Finset.dvd_sum fun b hb ↦ ?_
    have hbS : b ∈ S := hsupp (Finset.mem_coe.mpr hb)
    exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr (hS b hbS)) _
  have hsum_eq : w * (x : ℤ) = - ∑ b ∈ y.support, y b * (b : ℤ) :=
    eq_neg_of_add_eq_zero_right hsum
  have hdvd_nat : 3 ∣ w.natAbs * (x : ℕ) := by
    have h1 : (3 : ℤ) ∣ w * (x : ℤ) := hsum_eq ▸ dvd_neg.mpr hdiv_sum
    have h2 : ((3 : ℕ) : ℤ) ∣ (((w.natAbs * (x : ℕ) : ℕ) : ℤ)) := by
      have h3 : ((w.natAbs * (x : ℕ) : ℕ) : ℤ) = (w * (x : ℤ)).natAbs := by
        rw [Int.natAbs_mul]; push_cast; simp
      rw [h3]
      exact Int.dvd_natAbs.mpr h1
    exact Int.natCast_dvd_natCast.mp h2
  have hdvd_w : 3 ∣ w.natAbs :=
    ((by decide : Nat.Prime 3).dvd_mul.mp hdvd_nat).resolve_right hx3
  have h3_le : 3 ≤ w.natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hw) hdvd_w
  have hsq9 : (9 : ℤ) ≤ w ^ 2 := by
    have hnat9 : 9 ≤ w.natAbs ^ 2 := by nlinarith
    have h9' : (9 : ℤ) ≤ (w.natAbs : ℤ) ^ 2 := by exact_mod_cast hnat9
    rwa [Int.natAbs_sq] at h9'
  have hsum_nonneg : (0 : ℤ) ≤ ∑ b ∈ y.support, (y b) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hk9 : (k : ℤ) ≤ 9 := by exact_mod_cast hk
  linarith

private lemma mem_normKOp_of_pair {k : ℕ} {A : Set ℕ+} {a b : ℕ+} (ha : a ∈ A)
    (ca cb : ℤ) (hcb : cb ≠ 0) (hnorm : ca ^ 2 + cb ^ 2 < (k : ℤ))
    (hsum : ca * (a : ℤ) + cb * (b : ℤ) = 0) :
    b ∈ normKOp k A := by
  rw [mem_normKOp_iff]
  let y : ℕ+ →₀ ℤ := Finsupp.single a ca
  have hsupp : y.support ⊆ ({a} : Finset ℕ+) := Finsupp.support_single_subset
  refine ⟨y, cb, fun c hc ↦ ?_, ?_, ?_, hcb⟩
  · rw [Finset.mem_singleton.mp (hsupp (Finset.mem_coe.mp hc))]; exact ha
  · have hs : (∑ c ∈ y.support, (y c) ^ 2) = ca ^ 2 := by
      rw [Finset.sum_subset hsupp
        (fun c _ hcn ↦ by rw [Finsupp.notMem_support_iff.mp hcn]; norm_num),
        Finset.sum_singleton, Finsupp.single_eq_same]
    rw [hs]; exact hnorm
  · have hs : (∑ c ∈ y.support, y c * (c : ℤ)) = ca * (a : ℤ) := by
      rw [Finset.sum_subset hsupp
        (fun c _ hcn ↦ by rw [Finsupp.notMem_support_iff.mp hcn, zero_mul]),
        Finset.sum_singleton, Finsupp.single_eq_same]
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

private lemma normK_pair_witness {a b : ℕ+} (hab : a < b) (ca cb : ℤ) :
    let y : ℕ+ →₀ ℤ := Finsupp.single a ca + Finsupp.single b cb
    y.support ⊆ ({a, b} : Finset ℕ+) ∧ y a = ca ∧ y b = cb ∧
      (∑ c ∈ y.support, (y c) ^ 2) = ca ^ 2 + cb ^ 2 ∧
      (∑ c ∈ y.support, y c * (c : ℤ)) = ca * (a : ℤ) + cb * (b : ℤ) := by
  let y : ℕ+ →₀ ℤ := Finsupp.single a ca + Finsupp.single b cb
  have hneab : a ≠ b := ne_of_lt hab
  have hsupp : y.support ⊆ ({a, b} : Finset ℕ+) := fun c hc ↦ by
    rw [Finsupp.mem_support_iff] at hc
    simp only [y, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Finset.mem_insert,
      Finset.mem_singleton] at hc ⊢
    by_cases ha : a = c
    · exact Or.inl ha.symm
    · by_cases hb : b = c
      · exact Or.inr hb.symm
      · simp [ha, hb] at hc
  have hya : y a = ca := by simp [y, hneab.symm]
  have hyb : y b = cb := by simp [y, hneab]
  refine ⟨hsupp, hya, hyb, ?_, ?_⟩
  · have hs : (∑ c ∈ y.support, (y c) ^ 2) = ∑ c ∈ ({a, b} : Finset ℕ+), (y c) ^ 2 :=
      Finset.sum_subset hsupp fun c _ hcn ↦ by rw [Finsupp.notMem_support_iff.mp hcn]; norm_num
    rw [hs, Finset.sum_pair hneab, hya, hyb]
  · have hs : (∑ c ∈ y.support, y c * (c : ℤ)) =
        ∑ c ∈ ({a, b} : Finset ℕ+), y c * (c : ℤ) :=
      Finset.sum_subset hsupp fun c _ hcn ↦ by rw [Finsupp.notMem_support_iff.mp hcn, zero_mul]
    rw [hs, Finset.sum_pair hneab, hya, hyb]

private lemma notMem_normKFamily_insert_one_of_pair {k : ℕ} {A : Set ℕ+} {a b : ℕ+}
    (h1a : (1 : ℕ+) < a) (hab : a < b) (ha : a ∈ A) (hb : b ∈ A) {ca cb : ℤ}
    (hnorm : (ca ^ 2 + cb ^ 2) + 1 < (k : ℤ))
    (hsum : ca * (a : ℤ) + cb * (b : ℤ) + 1 = 0) :
    insert 1 A ∉ normKFamily k := by
  let y : ℕ+ →₀ ℤ := Finsupp.single a ca + Finsupp.single b cb
  let z : ℕ+ →₀ ℤ := Finsupp.single 1 1 + y
  obtain ⟨hy_supp, _, _, hy_sq, hy_lin⟩ := normK_pair_witness hab ca cb
  have h1_not_y : (1 : ℕ+) ∉ y.support := fun h1 ↦ by
    rcases Finset.mem_insert.mp (hy_supp h1) with h | h
    · exact ne_of_lt h1a h
    · exact ne_of_lt (lt_trans h1a hab) (Finset.mem_singleton.mp h)
  have hz_supp : z.support = insert 1 y.support := by
    ext c
    simp only [z, Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply,
      Finset.mem_insert]
    by_cases h1c : (1 : ℕ+) = c
    · subst h1c
      simp [Finsupp.notMem_support_iff.mp h1_not_y]
    · simp [h1c, Ne.symm h1c]
  have hz1 : z 1 = 1 := by simp [z, Finsupp.notMem_support_iff.mp h1_not_y]
  have hzc : ∀ c ∈ y.support, z c = y c := fun c hc ↦ by
    have hne : (1 : ℕ+) ≠ c := fun h ↦ h1_not_y (h ▸ hc)
    simp [z, hne]
  rw [mem_normKFamily_iff, not_not]
  refine ⟨z, fun h0 ↦ one_ne_zero (hz1 ▸ congrArg (fun f : ℕ+ →₀ ℤ ↦ f 1) h0), ?_, ?_, ?_⟩
  · intro c hc
    rw [Finset.mem_coe, hz_supp, Finset.mem_insert] at hc
    rcases hc with rfl | hcy
    · exact Set.mem_insert _ _
    · rcases Finset.mem_insert.mp (hy_supp hcy) with rfl | hcb
      · exact Set.mem_insert_of_mem _ ha
      · rw [Finset.mem_singleton.mp hcb]; exact Set.mem_insert_of_mem _ hb
  · rw [hz_supp, Finset.sum_insert h1_not_y, hz1,
      Finset.sum_congr rfl fun c hc ↦ by rw [hzc c hc], hy_sq]
    linarith
  · rw [hz_supp, Finset.sum_insert h1_not_y, hz1,
      Finset.sum_congr rfl fun c hc ↦ by rw [hzc c hc], hy_lin]
    push_cast; linarith

private lemma int_pair_eq_zero_of_sq_lt_seven {a b : ℤ} (hsq : a ^ 2 + b ^ 2 < 7)
    (hlin : 2 * a + 3 * b = 0) : a = 0 ∧ b = 0 := by
  have ha : -2 ≤ a ∧ a ≤ 2 := by
    have : a ^ 2 ≤ 6 := by nlinarith [sq_nonneg b]
    constructor <;> nlinarith
  have hb : -2 ≤ b ∧ b ≤ 2 := by
    have : b ^ 2 ≤ 6 := by nlinarith [sq_nonneg a]
    constructor <;> nlinarith
  omega

private lemma normKLimit_eq_of_step_fixed {k : ℕ} {A S : Set ℕ+} (hA : normKGSet k A = S)
    (hS : normKGSet k S = S) : normKLimit k A = S := by
  have hiter : ∀ n ≥ 1, (normKGSet k)^[n] A = S := fun n hn ↦ by
    induction n with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_or_lt_of_le hn with h1 | hgt
      · rw [← h1]; simpa using hA
      · rw [Function.iterate_succ_apply', ih (Nat.lt_succ_iff.mp hgt), hS]
  ext x
  rw [mem_normKLimit_iff]
  refine ⟨fun hev ↦ ?_, fun hxS ↦ eventually_atTop.mpr ⟨1, fun n hn ↦ (hiter n hn).symm ▸ hxS⟩⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  exact (hiter (max N 1) (le_max_right _ _)) ▸ hN (max N 1) (le_max_left _ _)

/-! ### Subsections 5.1 and 5.3 Witnesses and Sharpness Example -/

/-- Non-singleton intended-domain fixed point
`{2, 3} ∈ Papers.arxiv_2306_10895.normKFamily 7` of `Papers.arxiv_2306_10895.greedyF`. -/
theorem fixedPoint_seven_two_three :
    ({2, 3} : Set ℕ+) ∈ normKFamily 7 ∧ IsLeast ({2, 3} : Set ℕ+) 2 ∧
      greedyF (normKOp 7) (charEquiv ({2, 3} : Set ℕ+)) = {2, 3} ∧
      ∀ a ∈ ({2, 3} : Set ℕ+), a < 2 * 2 := by
  have hmem : ({2, 3} : Set ℕ+) ∈ normKFamily 7 := by
    rw [mem_normKFamily_iff]
    rintro ⟨y, hy0, hsupp, hnorm, hsum⟩
    have hy_sub : y.support ⊆ ({2, 3} : Finset ℕ+) := fun b hb ↦ by
      simpa only [Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] using hsupp (Finset.mem_coe.mpr hb)
    have h23 : (2 : ℕ+) ≠ 3 := by decide
    have hsq : (y 2) ^ 2 + (y 3) ^ 2 < 7 := by
      have hs : (∑ b ∈ y.support, (y b) ^ 2) = ∑ b ∈ ({2, 3} : Finset ℕ+), (y b) ^ 2 :=
        Finset.sum_subset hy_sub fun b _ hbn ↦ by rw [Finsupp.notMem_support_iff.mp hbn]; norm_num
      rwa [hs, Finset.sum_pair h23] at hnorm
    have hlin : 2 * y 2 + 3 * y 3 = 0 := by
      have hs : (∑ b ∈ y.support, y b * (b : ℤ)) =
          ∑ b ∈ ({2, 3} : Finset ℕ+), y b * (b : ℤ) :=
        Finset.sum_subset hy_sub fun b _ hbn ↦ by rw [Finsupp.notMem_support_iff.mp hbn, zero_mul]
      rw [hs, Finset.sum_pair h23] at hsum
      have h2v : ((2 : ℕ+) : ℤ) = 2 := rfl
      have h3v : ((3 : ℕ+) : ℤ) = 3 := rfl
      rw [h2v, h3v] at hsum; linarith
    obtain ⟨hy2_0, hy3_0⟩ := int_pair_eq_zero_of_sq_lt_seven hsq hlin
    apply hy0
    ext b
    by_cases hb : b ∈ y.support
    · rcases Finset.mem_insert.mp (hy_sub hb) with rfl | hb'
      · simpa using hy2_0
      · rw [Finset.mem_singleton.mp hb']; simpa using hy3_0
    · exact Finsupp.notMem_support_iff.mp hb
  have hleast : IsLeast ({2, 3} : Set ℕ+) 2 :=
    ⟨Or.inl rfl, fun x hx ↦ hx.elim (fun h ↦ h ▸ le_rfl) (fun h ↦ h ▸ by decide)⟩
  have hfix : greedyF (normKOp 7) (charEquiv ({2, 3} : Set ℕ+)) = {2, 3} := by
    let S := nonStarSet (normKOp 7) ({2, 3} : Set ℕ+)
    have hSinf : S.Infinite := nonStarSet_infinite (coInfiniteOnFinset_normKOp 7) {2, 3}
    have hagree : S ∩ Set.Iic 3 = Set.range (id : ℕ+ → ℕ+) ∩ Set.Iic 3 := by
      rw [Set.range_id]
      ext x
      simp only [Set.univ_inter, Set.mem_inter_iff, Set.mem_Iic, S,
        mem_nonStarSet_iff_of_empty (normKOp_empty 7)]
      refine and_iff_right_of_imp fun hx3 ↦ ?_
      change (x : ℕ) ≤ 3 at hx3
      have hx1 : 1 ≤ (x : ℕ) := x.2
      rcases (by omega : (x : ℕ) = 1 ∨ (x : ℕ) = 2 ∨ (x : ℕ) = 3) with h | h | h
      · have hx_eq : x = 1 := PNat.coe_injective h; subst hx_eq
        right
        have hI : ({2, 3} : Set ℕ+) ∩ Set.Iio 1 = ∅ := Set.eq_empty_iff_forall_notMem.mpr
          fun z ⟨_, hz1⟩ ↦ not_lt_of_ge (pnat_one_le z) hz1
        rw [hI, normKOp_empty]
        exact id
      · exact Or.inl (Or.inl (PNat.coe_injective h))
      · exact Or.inl (Or.inr (PNat.coe_injective h))
    have hpre : ∀ k ≤ (3 : ℕ+), nthPos S k = k :=
      nthPos_eq_of_prefix_strictMono hSinf strictMono_id 3 hagree
    have hG : greedyG (normKOp 7) ({2, 3} : Set ℕ+) = charEquiv ({2, 3} : Set ℕ+) := by
      ext n
      by_cases hn3 : n ≤ 3
      · rw [greedyG_def, charEquiv_def, hpre n hn3]
      · have h3lt : (3 : ℕ+) < n := lt_of_not_ge hn3
        have h3lt_nth : (3 : ℕ+) < nthPos S n := by
          rw [← hpre 3 le_rfl]
          exact (nthPos_lt_nthPos_iff hSinf).mpr h3lt
        have hn_not : n ∉ ({2, 3} : Set ℕ+) := fun h ↦ by
          rcases h with rfl | rfl <;> exact hn3 (by decide)
        have hnth_not : nthPos S n ∉ ({2, 3} : Set ℕ+) := fun h ↦ by
          rcases h with h | h
          · exact not_lt_of_ge (h.symm ▸ (by decide : (2 : ℕ+) ≤ 3)) h3lt_nth
          · exact not_lt_of_ge (h.symm ▸ (by decide : (3 : ℕ+) ≤ 3)) h3lt_nth
        rw [greedyG_eq_zero_iff.mpr hnth_not, (charEquiv_eq_zero_iff _ _).mpr hn_not]
    rw [← hG]
    exact greedyF_greedyG (normKOp_empty 7) (normKOp_mono 7) (coInfiniteOnFinset_normKOp 7) hmem
  refine ⟨hmem, hleast, hfix, fun a ha ↦ ?_⟩
  rcases ha with rfl | rfl <;> decide

/-- Counterexample at `k = 8 ≥ 7` to the literal ultimate completeness proposition when the
witness support in `A` shifts under iterates of `Papers.arxiv_2306_10895.normKGSet 8`. -/
theorem exists_not_ultimatelyComplete_of_normK_conditions :
    let k : ℕ := 8
    let A : Set ℕ+ := greedyF (normKOp 8) (charEquiv {x : ℕ+ | 3 ∣ (x : ℕ)})
    7 ≤ k ∧ A.Infinite ∧ A ∈ normKFamily k ∧ insert 1 A ∉ normKFamily (k - 1) ∧
      (∃ (y : ℕ+ →₀ ℤ) (w₁ : ℤ), (y.support : Set ℕ+) ⊆ A ∧
        (∑ b ∈ y.support, (y b) ^ 2) + w₁ ^ 2 ≤ (k : ℤ) - 2 ∧
        (∑ b ∈ y.support, y b * (b : ℤ)) + w₁ = 0 ∧ w₁ = 1) ∧
      ¬ IsUltimatelyComplete (normKOp k) (greedyF (normKOp k) (charEquiv (normKLimit k A))) := by
  let M₃ : Set ℕ+ := {x : ℕ+ | 3 ∣ (x : ℕ)}
  let σ : ℕ+ → Fin 2 := charEquiv M₃
  let A : Set ℕ+ := greedyF (normKOp 8) σ
  have hM3_inf : M₃.Infinite := by
    have hinj : Function.Injective (fun m : ℕ+ ↦ 3 * m) := fun m₁ m₂ h ↦ by
      have hv := congrArg PNat.val h
      simp only [PNat.mul_coe, PNat.val_ofNat] at hv
      exact PNat.coe_injective (by omega)
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro x ⟨m, rfl⟩
    simp [M₃]
  have hσ_inf : {n : ℕ+ | σ n = 1}.Infinite := by
    simpa [σ, charEquiv_eq_one_iff] using hM3_inf
  have hA_inf : A.Infinite :=
    infinite_greedyF_of_infinite (normKOp_mono 8) (coInfiniteOnFinset_normKOp 8) hσ_inf
  have hAk : A ∈ normKFamily 8 :=
    greedyF_mem_forbFamily (normKOp_mono 8) (coInfiniteOnFinset_normKOp 8) σ
  have hσ_vals : σ 1 ≠ 1 ∧ σ 2 ≠ 1 ∧ σ 3 = 1 ∧ σ 4 ≠ 1 ∧ σ 5 ≠ 1 ∧ σ 6 = 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [σ, M₃]
  have he1 : greedyElem (normKOp 8) σ 1 = 1 :=
    greedyElem_one_eq_one (normKOp_empty 8) (coInfiniteOnFinset_normKOp 8) σ
  have hAB1 : greedyA (normKOp 8) σ 1 = ∅ ∧ greedyB (normKOp 8) σ 1 = {1} := by
    rw [greedyA_succ, greedyB_succ, show (0 : ℕ).succPNat = 1 from rfl, greedyA_zero,
      greedyB_zero, he1, ite_eq_right hσ_vals.1, ite_eq_right hσ_vals.1]
    simp
  have he2 : greedyElem (normKOp 8) σ 2 = 2 := by
    rw [greedyElem_def, show (2 : ℕ+).natPred = 1 from rfl, hAB1.1, hAB1.2]
    refine greedyNext_eq_of_mem_cover (coInfiniteOnFinset_normKOp 8) (fun x hx ↦ ?_) ?_
    · change (x : ℕ) < 2 at hx; have hxp : 1 ≤ (x : ℕ) := x.2
      have hx1 : x = 1 := PNat.coe_injective (show (x : ℕ) = 1 by omega)
      subst hx1; exact Or.inr (Finset.mem_singleton_self 1)
    · simp [normKOp_empty]
  have hAB2 : greedyA (normKOp 8) σ 2 = ∅ ∧ greedyB (normKOp 8) σ 2 = {1, 2} := by
    rw [greedyA_succ, greedyB_succ, show (1 : ℕ).succPNat = 2 from rfl, he2,
      ite_eq_right hσ_vals.2.1, ite_eq_right hσ_vals.2.1, hAB1.1, hAB1.2]
    refine ⟨rfl, ?_⟩
    ext x; simp [or_comm]
  have he3 : greedyElem (normKOp 8) σ 3 = 3 := by
    rw [greedyElem_def, show (3 : ℕ+).natPred = 2 from rfl, hAB2.1, hAB2.2]
    refine greedyNext_eq_of_mem_cover (coInfiniteOnFinset_normKOp 8) (fun x hx ↦ ?_) ?_
    · change (x : ℕ) < 3 at hx; have hxp : 1 ≤ (x : ℕ) := x.2
      rcases (by omega : (x : ℕ) = 1 ∨ (x : ℕ) = 2) with h | h
      · exact Or.inr (by rw [(PNat.coe_injective h : x = 1)]; simp)
      · exact Or.inr (by rw [(PNat.coe_injective h : x = 2)]; simp)
    · simp [normKOp_empty]
  have hAB3 : greedyA (normKOp 8) σ 3 = {3} ∧ greedyB (normKOp 8) σ 3 = {1, 2} := by
    rw [greedyA_succ, greedyB_succ, show (2 : ℕ).succPNat = 3 from rfl, he3,
      ite_eq_left hσ_vals.2.2.1, ite_eq_left hσ_vals.2.2.1, hAB2.1, hAB2.2]
    simp
  have hnot3 : ∀ x : ℕ+, ¬ 3 ∣ (x : ℕ) → x ∉ normKOp 8 ({3} : Set ℕ+) := fun x hx ↦
    mod_three_notMem_normKOp (by norm_num) (fun b hb ↦ by rw [hb]; decide) hx
  have he4 : greedyElem (normKOp 8) σ 4 = 4 := by
    rw [greedyElem_def, show (4 : ℕ+).natPred = 3 from rfl, hAB3.1, hAB3.2]
    refine greedyNext_eq_of_mem_cover (coInfiniteOnFinset_normKOp 8) (fun x hx ↦ ?_) ?_
    · change (x : ℕ) < 4 at hx; have hxp : 1 ≤ (x : ℕ) := x.2
      rcases (by omega : (x : ℕ) = 1 ∨ (x : ℕ) = 2 ∨ (x : ℕ) = 3) with h | h | h
      · exact Or.inr (by rw [(PNat.coe_injective h : x = 1)]; simp)
      · exact Or.inr (by rw [(PNat.coe_injective h : x = 2)]; simp)
      · exact Or.inl (Or.inl (by rw [(PNat.coe_injective h : x = 3)]; simp))
    · rw [Finset.coe_singleton]; simp [hnot3 4 (by decide)]
  have hAB4 : greedyA (normKOp 8) σ 4 = {3} ∧ greedyB (normKOp 8) σ 4 = {1, 2, 4} := by
    rw [greedyA_succ, greedyB_succ, show (3 : ℕ).succPNat = 4 from rfl, he4,
      ite_eq_right hσ_vals.2.2.2.1, ite_eq_right hσ_vals.2.2.2.1, hAB3.1, hAB3.2]
    refine ⟨rfl, ?_⟩
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have he5 : greedyElem (normKOp 8) σ 5 = 5 := by
    rw [greedyElem_def, show (5 : ℕ+).natPred = 4 from rfl, hAB4.1, hAB4.2]
    refine greedyNext_eq_of_mem_cover (coInfiniteOnFinset_normKOp 8) (fun x hx ↦ ?_) ?_
    · change (x : ℕ) < 5 at hx; have hxp : 1 ≤ (x : ℕ) := x.2
      rcases (by omega : (x : ℕ) = 1 ∨ (x : ℕ) = 2 ∨ (x : ℕ) = 3 ∨ (x : ℕ) = 4) with
        h | h | h | h
      · exact Or.inr (by rw [(PNat.coe_injective h : x = 1)]; simp)
      · exact Or.inr (by rw [(PNat.coe_injective h : x = 2)]; simp)
      · exact Or.inl (Or.inl (by rw [(PNat.coe_injective h : x = 3)]; simp))
      · exact Or.inr (by rw [(PNat.coe_injective h : x = 4)]; simp)
    · rw [Finset.coe_singleton]; simp [hnot3 5 (by decide)]
  have hAB5 : greedyA (normKOp 8) σ 5 = {3} ∧ greedyB (normKOp 8) σ 5 = {1, 2, 4, 5} := by
    rw [greedyA_succ, greedyB_succ, show (4 : ℕ).succPNat = 5 from rfl, he5,
      ite_eq_right hσ_vals.2.2.2.2.1, ite_eq_right hσ_vals.2.2.2.2.1, hAB4.1, hAB4.2]
    refine ⟨rfl, ?_⟩
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have h6_in_J : (6 : ℕ+) ∈ normKOp 8 ({3} : Set ℕ+) :=
    mem_normKOp_of_pair (Set.mem_singleton 3) 2 (-1) (by norm_num) (by norm_num) (by norm_num)
  have he6 : greedyElem (normKOp 8) σ 6 = 7 := by
    rw [greedyElem_def, show (6 : ℕ+).natPred = 5 from rfl, hAB5.1, hAB5.2]
    refine greedyNext_eq_of_mem_cover (coInfiniteOnFinset_normKOp 8) (fun x hx ↦ ?_) ?_
    · change (x : ℕ) < 7 at hx; have hxp : 1 ≤ (x : ℕ) := x.2
      rcases (by omega : (x : ℕ) = 1 ∨ (x : ℕ) = 2 ∨ (x : ℕ) = 3 ∨ (x : ℕ) = 4 ∨
        (x : ℕ) = 5 ∨ (x : ℕ) = 6) with h | h | h | h | h | h
      · exact Or.inr (by rw [(PNat.coe_injective h : x = 1)]; simp)
      · exact Or.inr (by rw [(PNat.coe_injective h : x = 2)]; simp)
      · exact Or.inl (Or.inl (by rw [(PNat.coe_injective h : x = 3)]; simp))
      · exact Or.inr (by rw [(PNat.coe_injective h : x = 4)]; simp)
      · exact Or.inr (by rw [(PNat.coe_injective h : x = 5)]; simp)
      · exact Or.inl (Or.inr (by
          rw [(PNat.coe_injective h : x = 6), Finset.coe_singleton]; exact h6_in_J))
    · rw [Finset.coe_singleton]; simp [hnot3 7 (by decide)]
  have h3A : (3 : ℕ+) ∈ A := (mem_greedyF_iff σ).mpr ⟨3, he3, hσ_vals.2.2.1⟩
  have h7A : (7 : ℕ+) ∈ A := (mem_greedyF_iff σ).mpr ⟨6, he6, hσ_vals.2.2.2.2.2⟩
  obtain ⟨hy_supp, _, _, hy_sq, hy_lin⟩ :=
    normK_pair_witness (a := 3) (b := 7) (by decide) 2 (-1)
  let y : ℕ+ →₀ ℤ := Finsupp.single 3 2 + Finsupp.single 7 (-1)
  have hy_sub : (y.support : Set ℕ+) ⊆ A := fun b hb ↦ by
    rcases Finset.mem_insert.mp (hy_supp (Finset.mem_coe.mp hb)) with rfl | hb'
    · exact h3A
    · rw [Finset.mem_singleton.mp hb']; exact h7A
  have hy_sq' : (∑ b ∈ y.support, (y b) ^ 2) = 5 := by rw [hy_sq]; norm_num
  have hy_lin' : (∑ b ∈ y.support, y b * (b : ℤ)) = -1 := by rw [hy_lin]; norm_num
  have hnot_norm7 : insert 1 A ∉ normKFamily (8 - 1) :=
    notMem_normKFamily_insert_one_of_pair (by decide) (by decide) h3A h7A
      (ca := 2) (cb := -1) (by norm_num) (by norm_num)
  have hg_A : normKGSet 8 A = M₃ := by
    rw [normKGSet_def,
      greedyG_greedyF (normKOp_empty 8) (normKOp_mono 8) (coInfiniteOnFinset_normKOp 8) σ,
      Equiv.symm_apply_apply]
  have hg_M3 : normKGSet 8 M₃ = M₃ := by
    have hns : nonStarSet (normKOp 8) M₃ = Set.univ := by
      rw [Set.eq_univ_iff_forall]
      intro x
      rw [mem_nonStarSet_iff_of_empty (normKOp_empty 8)]
      by_cases hx3 : 3 ∣ (x : ℕ)
      · exact Or.inl hx3
      · exact Or.inr (mod_three_notMem_normKOp (S := M₃ ∩ Set.Iio x)
          (by norm_num) (fun _ (hb : _ ∈ M₃ ∩ Set.Iio x) ↦ hb.1) hx3)
    ext n
    rw [mem_normKGSet_iff, hns, ← Set.range_id, nthPos_range_strictMono_apply strictMono_id]
    exact Iff.rfl
  have hlim : normKLimit 8 A = M₃ := normKLimit_eq_of_step_fixed hg_A hg_M3
  have hnot_uc :
      ¬ IsUltimatelyComplete (normKOp 8) (greedyF (normKOp 8) (charEquiv (normKLimit 8 A))) := by
    rw [hlim]
    change ¬ IsUltimatelyComplete (normKOp 8) A
    rw [isUltimatelyComplete_iff_zeros_finite (coInfiniteOnFinset_normKOp 8) A,
      greedyG_greedyF (normKOp_empty 8) (normKOp_mono 8) (coInfiniteOnFinset_normKOp 8) σ]
    have hzeros : M₃ᶜ ⊆ {n : ℕ+ | σ n = 0} := fun n hn ↦
      (charEquiv_eq_zero_iff M₃ n).mpr hn
    have hmc_inf : M₃ᶜ.Infinite := by
      have hinj : Function.Injective (fun m : ℕ+ ↦ 3 * m + 1) := fun m₁ m₂ h ↦ by
        have hv := congrArg PNat.val h
        simp only [PNat.add_coe, PNat.mul_coe, PNat.val_ofNat] at hv
        exact PNat.coe_injective (by omega)
      refine (Set.infinite_range_of_injective hinj).mono ?_
      rintro x ⟨m, rfl⟩
      simp only [Set.mem_compl_iff, M₃, Set.mem_ofPred_eq, PNat.add_coe, PNat.mul_coe,
        PNat.val_ofNat]
      omega
    exact fun hfin ↦ hmc_inf (hfin.subset hzeros)
  exact ⟨by decide, hA_inf, hAk, hnot_norm7,
    ⟨y, 1, hy_sub, by rw [hy_sq']; norm_num, by rw [hy_lin']; norm_num, rfl⟩, hnot_uc⟩

/-- Intended-domain joint witness at `k = 7` for
`Papers.arxiv_2306_10895.ultimatelyComplete_greedyF_normKLimit_of_limit_witness`. -/
theorem ultimatelyComplete_greedyF_normKLimit_seven_ge_two_witness :
    let k : ℕ := 7
    let A : Set ℕ+ := greedyF (normKOp 7) (charEquiv {x : ℕ+ | 2 ≤ (x : ℕ)})
    let y : ℕ+ →₀ ℤ := Finsupp.single 2 1 + Finsupp.single 3 (-1)
    let w₁ : ℤ := 1
    A.Infinite ∧ A ∈ normKFamily k ∧ (1 : ℕ+) ∉ A ∧ insert 1 A ∉ normKFamily (k - 1) ∧
      (y.support : Set ℕ+) ⊆ A ∧ (∑ b ∈ y.support, (y b) ^ 2) + w₁ ^ 2 ≤ (k : ℤ) - 2 ∧
      (∑ b ∈ y.support, y b * (b : ℤ)) + w₁ = 0 ∧ w₁ = 1 ∧
      (y.support : Set ℕ+) ⊆ normKLimit k A ∧
      IsUltimatelyComplete (normKOp k) (greedyF (normKOp k) (charEquiv (normKLimit k A))) := by
  let S₂ : Set ℕ+ := {x : ℕ+ | 2 ≤ (x : ℕ)}
  let σ : ℕ+ → Fin 2 := charEquiv S₂
  let A : Set ℕ+ := greedyF (normKOp 7) σ
  let y : ℕ+ →₀ ℤ := Finsupp.single 2 1 + Finsupp.single 3 (-1)
  have hS2_inf : S₂.Infinite := by
    have hinj : Function.Injective (fun m : ℕ+ ↦ m + 1) := fun m₁ m₂ h ↦ by
      have hv := congrArg PNat.val h
      simp only [PNat.add_coe, PNat.val_ofNat] at hv
      exact PNat.coe_injective (by omega)
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro x ⟨m, rfl⟩
    change 2 ≤ (m : ℕ) + 1; have hmp : 1 ≤ (m : ℕ) := m.2; omega
  have hσ_inf : {n : ℕ+ | σ n = 1}.Infinite := by
    simpa [σ, charEquiv_eq_one_iff] using hS2_inf
  have hA_inf : A.Infinite :=
    infinite_greedyF_of_infinite (normKOp_mono 7) (coInfiniteOnFinset_normKOp 7) hσ_inf
  have hAk : A ∈ normKFamily 7 :=
    greedyF_mem_forbFamily (normKOp_mono 7) (coInfiniteOnFinset_normKOp 7) σ
  have hσ1 : σ 1 ≠ 1 := by simp [σ, S₂]
  have hσ2 : σ 2 = 1 := by simp [σ, S₂]
  have hσ3 : σ 3 = 1 := by simp [σ, S₂]
  have he1 : greedyElem (normKOp 7) σ 1 = 1 :=
    greedyElem_one_eq_one (normKOp_empty 7) (coInfiniteOnFinset_normKOp 7) σ
  have h1A : (1 : ℕ+) ∉ A := by
    rw [mem_greedyF_iff]
    rintro ⟨n, hn1, hnσ⟩
    rcases (le_or_gt n 1) with hle | hlt
    · have : n = 1 := le_antisymm hle (pnat_one_le n)
      exact hσ1 (this ▸ hnσ)
    · have hgt1 : (1 : ℕ+) < greedyElem (normKOp 7) σ n := by
        rw [← he1]
        exact strictMono_greedyElem (normKOp_mono 7) (coInfiniteOnFinset_normKOp 7) σ hlt
      exact absurd hn1 (ne_of_gt hgt1)
  have hAB1 : greedyA (normKOp 7) σ 1 = ∅ ∧ greedyB (normKOp 7) σ 1 = {1} := by
    rw [greedyA_succ, greedyB_succ, show (0 : ℕ).succPNat = 1 from rfl, greedyA_zero,
      greedyB_zero, he1, ite_eq_right hσ1, ite_eq_right hσ1]
    simp
  have he2 : greedyElem (normKOp 7) σ 2 = 2 := by
    rw [greedyElem_def, show (2 : ℕ+).natPred = 1 from rfl, hAB1.1, hAB1.2]
    refine greedyNext_eq_of_mem_cover (coInfiniteOnFinset_normKOp 7) (fun x hx ↦ ?_) ?_
    · change (x : ℕ) < 2 at hx; have hxp : 1 ≤ (x : ℕ) := x.2
      have hx1 : x = 1 := PNat.coe_injective (show (x : ℕ) = 1 by omega)
      subst hx1; exact Or.inr (Finset.mem_singleton_self 1)
    · simp [normKOp_empty]
  have hAB2 : greedyA (normKOp 7) σ 2 = {2} ∧ greedyB (normKOp 7) σ 2 = {1} := by
    rw [greedyA_succ, greedyB_succ, show (1 : ℕ).succPNat = 2 from rfl, he2, ite_eq_left hσ2,
      ite_eq_left hσ2, hAB1.1, hAB1.2]
    simp
  have h3_not_J : (3 : ℕ+) ∉ normKOp 7 ({2} : Set ℕ+) := by
    rw [mem_normKOp_iff]
    rintro ⟨z, w, hz_supp, hz_norm, hz_sum, hw⟩
    have hz_sub : z.support ⊆ ({2} : Finset ℕ+) := fun b hb ↦ by
      simpa only [Finset.mem_singleton, Set.mem_singleton_iff] using
        hz_supp (Finset.mem_coe.mpr hb)
    have hsq : (z 2) ^ 2 + w ^ 2 < 7 := by
      have hs : (∑ b ∈ z.support, (z b) ^ 2) = (z 2) ^ 2 := by
        rw [Finset.sum_subset hz_sub
          (fun b _ hbn ↦ by rw [Finsupp.notMem_support_iff.mp hbn]; norm_num),
          Finset.sum_singleton]
      rwa [hs] at hz_norm
    have hlin : 2 * z 2 + 3 * w = 0 := by
      have hs : (∑ b ∈ z.support, z b * (b : ℤ)) = z 2 * ((2 : ℕ+) : ℤ) := by
        rw [Finset.sum_subset hz_sub
          (fun b _ hbn ↦ by rw [Finsupp.notMem_support_iff.mp hbn, zero_mul]),
          Finset.sum_singleton]
      rw [hs] at hz_sum
      have h2v : ((2 : ℕ+) : ℤ) = 2 := rfl
      have h3v : ((3 : ℕ+) : ℤ) = 3 := rfl
      rw [h2v, h3v] at hz_sum; linarith
    exact hw (int_pair_eq_zero_of_sq_lt_seven hsq hlin).2
  have he3 : greedyElem (normKOp 7) σ 3 = 3 := by
    rw [greedyElem_def, show (3 : ℕ+).natPred = 2 from rfl, hAB2.1, hAB2.2]
    refine greedyNext_eq_of_mem_cover (coInfiniteOnFinset_normKOp 7) (fun x hx ↦ ?_) ?_
    · change (x : ℕ) < 3 at hx; have hxp : 1 ≤ (x : ℕ) := x.2
      rcases (by omega : (x : ℕ) = 1 ∨ (x : ℕ) = 2) with h | h
      · exact Or.inr (by rw [(PNat.coe_injective h : x = 1)]; simp)
      · exact Or.inl (Or.inl (by rw [(PNat.coe_injective h : x = 2)]; simp))
    · rw [Finset.coe_singleton]; simp [h3_not_J]
  have h2A : (2 : ℕ+) ∈ A := (mem_greedyF_iff σ).mpr ⟨2, he2, hσ2⟩
  have h3A : (3 : ℕ+) ∈ A := (mem_greedyF_iff σ).mpr ⟨3, he3, hσ3⟩
  obtain ⟨hy_supp, _, _, hy_sq, hy_lin⟩ :=
    normK_pair_witness (a := 2) (b := 3) (by decide) 1 (-1)
  have hy_sub : (y.support : Set ℕ+) ⊆ A := fun b hb ↦ by
    rcases Finset.mem_insert.mp (hy_supp (Finset.mem_coe.mp hb)) with rfl | hb'
    · exact h2A
    · rw [Finset.mem_singleton.mp hb']; exact h3A
  have hy_sq' : (∑ b ∈ y.support, (y b) ^ 2) = 2 := by rw [hy_sq]; norm_num
  have hy_lin' : (∑ b ∈ y.support, y b * (b : ℤ)) = -1 := by rw [hy_lin]; norm_num
  have hnot_norm6 : insert 1 A ∉ normKFamily (7 - 1) :=
    notMem_normKFamily_insert_one_of_pair (by decide) (by decide) h2A h3A
      (ca := 1) (cb := -1) (by norm_num) (by norm_num)
  have hg_A : normKGSet 7 A = S₂ := by
    rw [normKGSet_def,
      greedyG_greedyF (normKOp_empty 7) (normKOp_mono 7) (coInfiniteOnFinset_normKOp 7) σ,
      Equiv.symm_apply_apply]
  have hg_S2 : normKGSet 7 S₂ = S₂ := by
    have hns : nonStarSet (normKOp 7) S₂ = Set.univ := by
      rw [Set.eq_univ_iff_forall]
      intro x
      rw [mem_nonStarSet_iff_of_empty (normKOp_empty 7)]
      by_cases hx2 : 2 ≤ (x : ℕ)
      · exact Or.inl hx2
      · have hx1 : x = 1 := PNat.coe_injective (show (x : ℕ) = 1 by
          have hxp : 1 ≤ (x : ℕ) := x.2; omega)
        subst hx1
        right
        have hI : S₂ ∩ Set.Iio 1 = ∅ := Set.eq_empty_iff_forall_notMem.mpr
          fun z ⟨_, hz1⟩ ↦ not_lt_of_ge (pnat_one_le z) hz1
        rw [hI, normKOp_empty]
        exact id
    ext n
    rw [mem_normKGSet_iff, hns, ← Set.range_id, nthPos_range_strictMono_apply strictMono_id]
    exact Iff.rfl
  have hlim : normKLimit 7 A = S₂ := normKLimit_eq_of_step_fixed hg_A hg_S2
  have hstab : (y.support : Set ℕ+) ⊆ normKLimit 7 A := by
    rw [hlim]
    intro b hb
    rcases Finset.mem_insert.mp (hy_supp (Finset.mem_coe.mp hb)) with rfl | hb'
    · change (2 : ℕ) ≤ 2; omega
    · rw [Finset.mem_singleton.mp hb']; change (2 : ℕ) ≤ 3; omega
  have huc :
      IsUltimatelyComplete (normKOp 7) (greedyF (normKOp 7) (charEquiv (normKLimit 7 A))) :=
    ultimatelyComplete_greedyF_normKLimit_of_limit_witness hA_inf hstab
      (w₁ := 1) (by rw [hy_sq']; norm_num) (by rw [hy_lin']; norm_num) rfl
  exact ⟨hA_inf, hAk, h1A, hnot_norm6, hy_sub, by rw [hy_sq']; norm_num, by rw [hy_lin']; norm_num,
    rfl, hstab, huc⟩

end Papers.arxiv_2306_10895

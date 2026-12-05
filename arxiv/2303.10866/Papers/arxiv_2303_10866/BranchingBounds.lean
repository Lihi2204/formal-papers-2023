module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajaykrishnan E S, Soumen Maity, Abhishek
   Sahu, Saket Saurabh, "An Improved Exact Algorithm for Knot-Free Vertex Deletion",
   arXiv:2303.10866, https://arxiv.org/abs/2303.10866. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BranchingVector
public import Papers.arxiv_2303_10866.Subroutines
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Measure & Conquer Branching-Vector Bounds (`arXiv:2303.10866`)

This module proves that every branching step in Subroutines 1–4 of Algorithm `KFVD` achieves a
characteristic sum at most `1` at the rational fourth-root base
`branchBase4 = 1098267 / 1000000` (which satisfies `branchBase4 ^ 4 ≤ 1.4549`), reusing
`Cslib.BranchingVector.charSum` from `CslibFrontier.Foundations.Data.BranchingVector`.

All 2-cycle edge cases are handled unconditionally:
* Subroutine 1: `(15, 3)` (`(3.75, 0.75)`).
* Subroutine 2: `[5]`, `[8, 12]`, `[12, 12, 12]` or `[11, 13, 13]`, and when `|𝒞ₓ| = 3` (solitary
  semi-decided 2-cycle), `[18, 14, 14, 14]` after the forced sink deletion by Reduction Rule 3.
* Subroutine 3 (preferring `y ∈ 𝒮ₓ ∩ U` when nonempty): `[8]`, `[8, 8]`, and for `|Bₓ| = 2`,
  `[12, 12, 12]`, `[12, 13, 11]`, `[11, 13, 12]`, `[13, 12, 12]`, `[12, 13, 12]`, or `[13, 10, 13]`.
* Subroutine 4: `[5]` or `[8, 10]`.
-/

public section

namespace Papers.arxiv_2303_10866

open Cslib.BranchingVector

variable {V : Type*}

/-! ### Exact rational base and `Cslib.BranchingVector.charSum` certificates -/

/-- Exact rational fourth-root base `1.098267` with `branchBase4 ^ 4 ≤ 1.4549`. -/
@[expose] noncomputable def branchBase4 : ℝ := (1098267 / 1000000 : ℝ)

/-- Published base `1.4549` of the Measure & Conquer running-time and enumeration upper bounds. -/
@[expose] noncomputable def kfvdBase : ℝ := (14549 / 10000 : ℝ)

theorem one_le_branchBase4 : (1 : ℝ) ≤ branchBase4 := by
  unfold branchBase4; norm_num

theorem branchBase4_pos : (0 : ℝ) < branchBase4 := by
  unfold branchBase4; norm_num

theorem branchBase4_pow_four_le : branchBase4 ^ 4 ≤ kfvdBase := by
  unfold branchBase4 kfvdBase; norm_num

theorem branchBase4_pow_four_mul_le (n : ℕ) : branchBase4 ^ (4 * n) ≤ kfvdBase ^ n := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ branchBase4 ^ 4) branchBase4_pow_four_le n

/-- Characteristic sum is antitone in each branching decrease when `1 ≤ r`. -/
theorem charSum_le_of_forall₂ {ds₁ ds₂ : List ℕ} {r : ℝ} (hr : 1 ≤ r)
    (h : List.Forall₂ (· ≤ ·) ds₁ ds₂) :
    charSum ds₂ r ≤ charSum ds₁ r := by
  have hr0 : 0 < r := by linarith
  have hinv_le : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
  have hinv_nonneg : 0 ≤ r⁻¹ := inv_nonneg.mpr hr0.le
  induction h with
  | nil => exact le_rfl
  | @cons a b as bs hab _ ih =>
    rw [charSum_cons, charSum_cons, rpow_neg_natCast_eq_inv_pow hr0.le,
      rpow_neg_natCast_eq_inv_pow hr0.le]
    have hpow : (r⁻¹) ^ b ≤ (r⁻¹) ^ a := pow_le_pow_of_le_one hinv_nonneg hinv_le hab
    linarith

/-- Characteristic sum is invariant under list permutation. -/
theorem charSum_perm {ds₁ ds₂ : List ℕ} (hp : ds₁.Perm ds₂) (r : ℝ) :
    charSum ds₁ r = charSum ds₂ r := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [charSum_cons, ih]
  | swap x y l => simp [charSum_cons]; ring
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Helper proving `charSum [a] branchBase4 ≤ 1` for any `1 ≤ a`. -/
theorem charSum_singleton_le_one {a : ℕ} (ha : 1 ≤ a) :
    charSum [a] branchBase4 ≤ 1 := by
  have h1 : charSum [1] branchBase4 ≤ 1 := by
    rw [charSum_eq_sum_inv_pow _ branchBase4_pos.le, branchBase4]
    norm_num
  exact (charSum_le_of_forall₂ one_le_branchBase4 (List.Forall₂.cons ha .nil)).trans h1

/-- Helper proving `charSum [a, b] branchBase4 ≤ 1` from a nominal pair `[a₀, b₀]`. -/
theorem charSum_pair_le_one {a b a₀ b₀ : ℕ} (ha : a₀ ≤ a) (hb : b₀ ≤ b)
    (h0 : charSum [a₀, b₀] branchBase4 ≤ 1) :
    charSum [a, b] branchBase4 ≤ 1 :=
  (charSum_le_of_forall₂ one_le_branchBase4
    (List.Forall₂.cons ha (List.Forall₂.cons hb .nil))).trans h0

/-- Helper proving `charSum [a, b, c] branchBase4 ≤ 1` from a nominal triple `[a₀, b₀, c₀]`. -/
theorem charSum_triple_le_one {a b c a₀ b₀ c₀ : ℕ} (ha : a₀ ≤ a) (hb : b₀ ≤ b) (hc : c₀ ≤ c)
    (h0 : charSum [a₀, b₀, c₀] branchBase4 ≤ 1) :
    charSum [a, b, c] branchBase4 ≤ 1 :=
  (charSum_le_of_forall₂ one_le_branchBase4
    (List.Forall₂.cons ha (List.Forall₂.cons hb (List.Forall₂.cons hc .nil)))).trans h0

/-- Helper proving `charSum [a, b, c, d] branchBase4 ≤ 1` from a nominal quadruple. -/
theorem charSum_quad_le_one {a b c d a₀ b₀ c₀ d₀ : ℕ}
    (ha : a₀ ≤ a) (hb : b₀ ≤ b) (hc : c₀ ≤ c) (hd : d₀ ≤ d)
    (h0 : charSum [a₀, b₀, c₀, d₀] branchBase4 ≤ 1) :
    charSum [a, b, c, d] branchBase4 ≤ 1 :=
  (charSum_le_of_forall₂ one_le_branchBase4
    (List.Forall₂.cons ha (List.Forall₂.cons hb
      (List.Forall₂.cons hc (List.Forall₂.cons hd .nil))))).trans h0

theorem charSum_15_3_le_one : charSum [15, 3] branchBase4 ≤ 1 := by
  rw [charSum_eq_sum_inv_pow _ branchBase4_pos.le, branchBase4]; norm_num

theorem charSum_8_12_le_one : charSum [8, 12] branchBase4 ≤ 1 := by
  rw [charSum_eq_sum_inv_pow _ branchBase4_pos.le, branchBase4]; norm_num

theorem charSum_12_12_12_le_one : charSum [12, 12, 12] branchBase4 ≤ 1 := by
  rw [charSum_eq_sum_inv_pow _ branchBase4_pos.le, branchBase4]; norm_num

theorem charSum_11_13_13_le_one : charSum [11, 13, 13] branchBase4 ≤ 1 := by
  rw [charSum_eq_sum_inv_pow _ branchBase4_pos.le, branchBase4]; norm_num

theorem charSum_18_14_14_14_le_one : charSum [18, 14, 14, 14] branchBase4 ≤ 1 := by
  rw [charSum_eq_sum_inv_pow _ branchBase4_pos.le, branchBase4]; norm_num

theorem charSum_8_8_le_one : charSum [8, 8] branchBase4 ≤ 1 := by
  rw [charSum_eq_sum_inv_pow _ branchBase4_pos.le, branchBase4]; norm_num

theorem charSum_12_13_11_le_one : charSum [12, 13, 11] branchBase4 ≤ 1 := by
  rw [charSum_eq_sum_inv_pow _ branchBase4_pos.le, branchBase4]; norm_num

theorem charSum_12_11_13_le_one : charSum [12, 11, 13] branchBase4 ≤ 1 := by
  rw [charSum_eq_sum_inv_pow _ branchBase4_pos.le, branchBase4]; norm_num

theorem charSum_11_13_12_le_one : charSum [11, 13, 12] branchBase4 ≤ 1 := by
  rw [charSum_eq_sum_inv_pow _ branchBase4_pos.le, branchBase4]; norm_num

theorem charSum_11_12_13_le_one : charSum [11, 12, 13] branchBase4 ≤ 1 := by
  rw [charSum_eq_sum_inv_pow _ branchBase4_pos.le, branchBase4]; norm_num

theorem charSum_13_10_13_le_one : charSum [13, 10, 13] branchBase4 ≤ 1 := by
  rw [charSum_eq_sum_inv_pow _ branchBase4_pos.le, branchBase4]; norm_num

theorem charSum_8_10_le_one : charSum [8, 10] branchBase4 ≤ 1 := by
  rw [charSum_eq_sum_inv_pow _ branchBase4_pos.le, branchBase4]; norm_num

/-- For the formalization note on Subroutine 3 Subcase 2.2: `[12, 10, 13]` (`(3.0, 2.5, 3.25)`)
has characteristic sum strictly exceeding `1` at `1.4549 ^ (1 / 4)`. -/
theorem one_lt_charSum_12_10_13_at_kfvdBase :
    1 < charSum [12, 10, 13] (kfvdBase ^ (1 / 4 : ℝ)) := by
  have hq : kfvdBase ^ (1 / 4 : ℝ) ≤ (1099 / 1000 : ℝ) := by
    have h4 : (kfvdBase ^ (1 / 4 : ℝ)) ^ 4 ≤ (1099 / 1000 : ℝ) ^ 4 := by
      have hkf : (0 : ℝ) ≤ kfvdBase := by unfold kfvdBase; norm_num
      rw [← Real.rpow_natCast, ← Real.rpow_mul hkf]
      norm_num [kfvdBase]
    have hpos : (0 : ℝ) ≤ kfvdBase ^ (1 / 4 : ℝ) :=
      Real.rpow_nonneg (by unfold kfvdBase; norm_num) _
    nlinarith [sq_nonneg ((kfvdBase ^ (1 / 4 : ℝ)) ^ 2 - (1099 / 1000 : ℝ) ^ 2),
      sq_nonneg (kfvdBase ^ (1 / 4 : ℝ) - (1099 / 1000 : ℝ)),
      pow_nonneg hpos 2, pow_nonneg hpos 3]
  have hlt : 1 < charSum [12, 10, 13] (1099 / 1000 : ℝ) := by
    rw [charSum_eq_sum_inv_pow _ (by norm_num)]; norm_num
  have hrpos : 0 < kfvdBase ^ (1 / 4 : ℝ) := by unfold kfvdBase; positivity
  exact lt_of_lt_of_le hlt (charSum_antitone [12, 10, 13] hrpos hq)

/-! ### Reusable `phi4` and `drop4` lower-bound helpers -/

theorem drop4_ge_phi4 [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (W U : Finset V) (v : V) :
    phi4 (reachSet D W v) U ≤ drop4 D W U v := by
  rw [drop4_eq]; omega

theorem drop4_ge_phi4_add_three [DecidableEq V] {D : Digraph V} [DecidableRel D.Adj]
    {W U : Finset V} {v s : V} (hs : s ∈ outReach D W U v) (hnot : s ∉ reachSet D W v) :
    phi4 (reachSet D W v) U + 3 ≤ drop4 D W U v := by
  rw [drop4_eq]
  have h1 : 1 ≤ (outReach D W U v \ reachSet D W v).card :=
    Finset.card_pos.mpr ⟨s, Finset.mem_sdiff.mpr ⟨hs, hnot⟩⟩
  omega

theorem drop4_ge_phi4_add_six [DecidableEq V] {D : Digraph V} [DecidableRel D.Adj]
    {W U : Finset V} {v s₁ s₂ : V} (hs₁ : s₁ ∈ outReach D W U v) (hnot₁ : s₁ ∉ reachSet D W v)
    (hs₂ : s₂ ∈ outReach D W U v) (hnot₂ : s₂ ∉ reachSet D W v) (hne : s₁ ≠ s₂) :
    phi4 (reachSet D W v) U + 6 ≤ drop4 D W U v := by
  rw [drop4_eq]
  have hsub : ({s₁, s₂} : Finset V) ⊆ outReach D W U v \ reachSet D W v := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact Finset.mem_sdiff.mpr ⟨hs₁, hnot₁⟩
    · rw [Finset.mem_singleton.mp hw]; exact Finset.mem_sdiff.mpr ⟨hs₂, hnot₂⟩
  have h2 : 2 ≤ (outReach D W U v \ reachSet D W v).card := by
    calc 2 = ({s₁, s₂} : Finset V).card := (Finset.card_pair hne).symm
      _ ≤ _ := Finset.card_le_card hsub
  omega

private theorem phi4_ge_of_subset [DecidableEq V] {R U A : Finset V} (hA : A ⊆ R) :
    phi4 A U ≤ phi4 R U :=
  phi4_mono hA (Finset.Subset.refl U)

theorem phi4_ge_five_of_mem_U_and_other [DecidableEq V] {R U : Finset V} {a w : V}
    (haR : a ∈ R) (hwR : w ∈ R) (haU : a ∈ U) (hne : a ≠ w) : 5 ≤ phi4 R U := by
  have hle := phi4_ge_of_subset (R := R) (U := U) (A := {a, w})
    (by simp [Finset.insert_subset_iff, haR, hwR])
  rw [phi4_eq_sum, Finset.sum_pair hne, phi4Val_of_mem haU] at hle
  have := phi4Val_ge_one U w; omega

theorem phi4_ge_eight_of_two_U [DecidableEq V] {R U : Finset V} {a b : V}
    (haR : a ∈ R) (hbR : b ∈ R) (haU : a ∈ U) (hbU : b ∈ U) (hne : a ≠ b) : 8 ≤ phi4 R U := by
  have hle := phi4_ge_of_subset (R := R) (U := U) (A := {a, b})
    (by simp [Finset.insert_subset_iff, haR, hbR])
  rw [phi4_eq_sum, Finset.sum_pair hne, phi4Val_of_mem haU, phi4Val_of_mem hbU] at hle; omega

theorem phi4_ge_nine_of_two_U_one [DecidableEq V] {R U : Finset V} {a b w : V}
    (haR : a ∈ R) (hbR : b ∈ R) (hwR : w ∈ R) (haU : a ∈ U) (hbU : b ∈ U)
    (hab : a ≠ b) (haw : a ≠ w) (hbw : b ≠ w) : 9 ≤ phi4 R U := by
  have hle := phi4_ge_of_subset (R := R) (U := U) (A := {a, b, w})
    (by simp [Finset.insert_subset_iff, haR, hbR, hwR])
  rw [phi4_eq_sum, Finset.sum_insert (by simp [hab, haw]), Finset.sum_pair hbw,
    phi4Val_of_mem haU, phi4Val_of_mem hbU] at hle
  have := phi4Val_ge_one U w; omega

theorem phi4_ge_ten_of_two_U_two [DecidableEq V] {R U : Finset V} {a b w₁ w₂ : V}
    (haR : a ∈ R) (hbR : b ∈ R) (hw₁R : w₁ ∈ R) (hw₂R : w₂ ∈ R) (haU : a ∈ U) (hbU : b ∈ U)
    (hab : a ≠ b) (haw₁ : a ≠ w₁) (haw₂ : a ≠ w₂) (hbw₁ : b ≠ w₁) (hbw₂ : b ≠ w₂)
    (hw₁₂ : w₁ ≠ w₂) : 10 ≤ phi4 R U := by
  have hle := phi4_ge_of_subset (R := R) (U := U) (A := {a, b, w₁, w₂})
    (by simp [Finset.insert_subset_iff, haR, hbR, hw₁R, hw₂R])
  rw [phi4_eq_sum, Finset.sum_insert (by simp [hab, haw₁, haw₂]),
    Finset.sum_insert (by simp [hbw₁, hbw₂]), Finset.sum_pair hw₁₂,
    phi4Val_of_mem haU, phi4Val_of_mem hbU] at hle
  have := phi4Val_ge_one U w₁; have := phi4Val_ge_one U w₂; omega

theorem phi4_ge_twelve_of_three_U [DecidableEq V] {R U : Finset V} {a b c : V}
    (haR : a ∈ R) (hbR : b ∈ R) (hcR : c ∈ R) (haU : a ∈ U) (hbU : b ∈ U) (hcU : c ∈ U)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 12 ≤ phi4 R U := by
  have hle := phi4_ge_of_subset (R := R) (U := U) (A := {a, b, c})
    (by simp [Finset.insert_subset_iff, haR, hbR, hcR])
  rw [phi4_eq_sum, Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc,
    phi4Val_of_mem haU, phi4Val_of_mem hbU, phi4Val_of_mem hcU] at hle; omega

theorem phi4_ge_thirteen_of_three_U_one [DecidableEq V] {R U : Finset V} {a b c w : V}
    (haR : a ∈ R) (hbR : b ∈ R) (hcR : c ∈ R) (hwR : w ∈ R)
    (haU : a ∈ U) (hbU : b ∈ U) (hcU : c ∈ U) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (haw : a ≠ w) (hbw : b ≠ w) (hcw : c ≠ w) : 13 ≤ phi4 R U := by
  have hle := phi4_ge_of_subset (R := R) (U := U) (A := {a, b, c, w})
    (by simp [Finset.insert_subset_iff, haR, hbR, hcR, hwR])
  rw [phi4_eq_sum, Finset.sum_insert (by simp [hab, hac, haw]),
    Finset.sum_insert (by simp [hbc, hbw]), Finset.sum_pair hcw,
    phi4Val_of_mem haU, phi4Val_of_mem hbU, phi4Val_of_mem hcU] at hle
  have := phi4Val_ge_one U w; omega

theorem phi4_ge_fourteen_of_three_U_two [DecidableEq V] {R U : Finset V} {a b c w₁ w₂ : V}
    (haR : a ∈ R) (hbR : b ∈ R) (hcR : c ∈ R) (hw₁R : w₁ ∈ R) (hw₂R : w₂ ∈ R)
    (haU : a ∈ U) (hbU : b ∈ U) (hcU : c ∈ U) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (haw₁ : a ≠ w₁) (hbw₁ : b ≠ w₁) (hcw₁ : c ≠ w₁)
    (haw₂ : a ≠ w₂) (hbw₂ : b ≠ w₂) (hcw₂ : c ≠ w₂) (hw₁₂ : w₁ ≠ w₂) : 14 ≤ phi4 R U := by
  have hle := phi4_ge_of_subset (R := R) (U := U) (A := {a, b, c, w₁, w₂})
    (by simp [Finset.insert_subset_iff, haR, hbR, hcR, hw₁R, hw₂R])
  rw [phi4_eq_sum, Finset.sum_insert (by simp [hab, hac, haw₁, haw₂]),
    Finset.sum_insert (by simp [hbc, hbw₁, hbw₂]), Finset.sum_insert (by simp [hcw₁, hcw₂]),
    Finset.sum_pair hw₁₂, phi4Val_of_mem haU, phi4Val_of_mem hbU, phi4Val_of_mem hcU] at hle
  have := phi4Val_ge_one U w₁; have := phi4Val_ge_one U w₂; omega

/-- Basic reachability helper: if `u ∈ W` has an arc to `y ∈ R⁻(s)` (`s ∈ W`), then `u ∈ R(s)`. -/
theorem mem_reachSet_of_adj_inReach [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj]
    [DecidableRel D.Adj] {W : Finset V} {u y s : V}
    (huW : u ∈ W) (hadj : D.Adj u y) (hy_in : y ∈ inReach D W s) :
    u ∈ reachSet D W s := by
  by_cases hus : u ∈ outNbrs D W s
  · exact outNbrs_subset_reachSet D W s hus
  · refine inReach_subset_reachSet D W s ?_
    obtain ⟨hsW, hpath⟩ := mem_inReach_iff.mp hy_in
    have hy_mem : y ∈ W \ outNbrs D W s :=
      reachesIn_mem_left (Finset.mem_sdiff.mpr ⟨hsW, not_mem_outNbrs_self W s⟩) hpath
    exact mem_inReach_iff.mpr ⟨hsW,
      reachesIn_trans (reachesIn_single (Finset.mem_sdiff.mpr ⟨huW, hus⟩) hy_mem hadj) hpath⟩

/-- Every undecided vertex in a source/sink-free graph has `4 * ψ(x) ≥ 5`. -/
theorem five_le_drop4_of_noSourceSink [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj]
    [DecidableRel D.Adj] {W U : Finset V} {x : V}
    (hU : U ⊆ W) (hnss : NoSourceSink D W) (hxU : x ∈ U) :
    5 ≤ drop4 D W U x := by
  obtain ⟨y, hy_out⟩ := hnss.out_nonempty x (hU hxU)
  have hxy : x ≠ y := by rintro rfl; exact not_mem_outNbrs_self W x hy_out
  exact (phi4_ge_five_of_mem_U_and_other (self_mem_reachSet (hU hxU))
    (outNbrs_subset_reachSet D W x hy_out) hxU hxy).trans (drop4_ge_phi4 D W U x)

/-! ### Subroutine 1 branching bound -/

/-- Subroutine 1 branching bound: `(3.75, 0.75)` scaled by `4` is `[15, 3]`, with
`charSum [drop4 x, 3] branchBase4 ≤ 1`. -/
theorem sub1_charSum_le_one [DecidableEq V] {D : Digraph V} [DecidableRel D.Adj]
    {W U : Finset V} {x : V} (h15 : 15 ≤ drop4 D W U x) :
    charSum [drop4 D W U x, 3] branchBase4 ≤ 1 :=
  charSum_pair_le_one h15 le_rfl charSum_15_3_le_one

/-! ### Subroutine 2 branching bounds -/

/-- When `𝒮ₓ = ∅` and `y ∈ N⁺(x)`, `y` must have another undecided in-neighbor `z ≠ x`. -/
private theorem exists_other_inNbr_undecided_of_survivingSet_empty [DecidableEq V] {D : Digraph V}
    [DecidableRel D.Adj] {W U : Finset V} {x y : V}
    (hxW : x ∈ W) (hxU : x ∈ U) (hy_out : y ∈ outNbrs D W x)
    (hSx : survivingSet D W U x = ∅) :
    ∃ z ∈ inNbrs D W y ∩ U, z ≠ x := by
  have hx_in_inter : x ∈ inNbrs D W y ∩ U :=
    Finset.mem_inter.mpr ⟨mem_inNbrs_iff.mpr ⟨hxW, (mem_outNbrs_iff.mp hy_out).2⟩, hxU⟩
  have hnot_eq : inNbrs D W y ∩ U ≠ {x} := fun heq ↦
    Finset.notMem_empty y (hSx ▸ mem_survivingSet_iff.mpr ⟨hy_out, heq⟩)
  by_contra hno
  push Not at hno
  apply hnot_eq
  ext z
  simp only [Finset.mem_singleton]
  exact ⟨fun hz ↦ hno z hz, fun h ↦ h ▸ hx_in_inter⟩

/-- Helper for Subroutine 2: when `𝒮ₓ = ∅`, every `s ∈ 𝒞ₓ` has `4 * ψ(s) ≥ 12`, and if `y ∈ W \ U`
witnesses `s ∈ R⁺(y)` then `4 * ψ(s) ≥ 13`. -/
theorem sub2_drop4_cand_ge_twelve [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj]
    [DecidableRel D.Adj] {W U : Finset V} {x s : V}
    (hU : U ⊆ W) (hxU : x ∈ U) (hSx : survivingSet D W U x = ∅) (hs : s ∈ candSinkSet D W U x) :
    12 ≤ drop4 D W U s := by
  obtain ⟨y, hy_out, hs_or⟩ := mem_candSinkSet_iff.mp hs
  obtain ⟨hsU, hy_in⟩ := mem_outReach_iff.mp hs_or
  have hxW : x ∈ W := hU hxU
  have hsW : s ∈ W := hU hsU
  have hxs : x ≠ s := by rintro rfl; exact not_mem_candSinkSet_self W U x hs
  obtain ⟨z, hz_inter, hzx⟩ :=
    exists_other_inNbr_undecided_of_survivingSet_empty hxW hxU hy_out hSx
  have hz_in : z ∈ inNbrs D W y := (Finset.mem_inter.mp hz_inter).1
  have hzU : z ∈ U := (Finset.mem_inter.mp hz_inter).2
  have hzs : z ≠ s := by
    intro h; subst h
    exact Finset.disjoint_left.mp (inReach_disjoint_outNbrs W z) hy_in
      (mem_outNbrs_iff.mpr ⟨(mem_outNbrs_iff.mp hy_out).1, (mem_inNbrs_iff.mp hz_in).2⟩)
  have hxR : x ∈ reachSet D W s :=
    mem_reachSet_of_adj_inReach hxW (mem_outNbrs_iff.mp hy_out).2 hy_in
  have hzR : z ∈ reachSet D W s :=
    mem_reachSet_of_adj_inReach (hU hzU) (mem_inNbrs_iff.mp hz_in).2 hy_in
  exact (phi4_ge_twelve_of_three_U (self_mem_reachSet hsW) hxR hzR hsU hxU hzU
    hxs.symm hzs.symm hzx.symm).trans (drop4_ge_phi4 D W U s)

/-- Helper for Subroutine 2: when `𝒮ₓ = ∅` and `N⁺(x) = {y}` with `y ∉ U`, every `s ∈ 𝒞ₓ` has
`4 * ψ(s) ≥ 13`. -/
private theorem sub2_drop4_cand_ge_thirteen_of_semidec [DecidableEq V] {D : Digraph V}
    [Std.Irrefl D.Adj] [DecidableRel D.Adj] {W U : Finset V} {x y s : V}
    (hU : U ⊆ W) (hxU : x ∈ U) (hSx : survivingSet D W U x = ∅)
    (hy_out : y ∈ outNbrs D W x) (hy_notU : y ∉ U) (hs_or : s ∈ outReach D W U y) :
    13 ≤ drop4 D W U s := by
  obtain ⟨hsU, hy_in⟩ := mem_outReach_iff.mp hs_or
  have hxW : x ∈ W := hU hxU
  have hsW : s ∈ W := hU hsU
  have hs_C : s ∈ candSinkSet D W U x := mem_candSinkSet_iff.mpr ⟨y, hy_out, hs_or⟩
  have hxs : x ≠ s := by rintro rfl; exact not_mem_candSinkSet_self W U x hs_C
  obtain ⟨z, hz_inter, hzx⟩ :=
    exists_other_inNbr_undecided_of_survivingSet_empty hxW hxU hy_out hSx
  have hz_in : z ∈ inNbrs D W y := (Finset.mem_inter.mp hz_inter).1
  have hzU : z ∈ U := (Finset.mem_inter.mp hz_inter).2
  have hzs : z ≠ s := fun h ↦ Finset.disjoint_left.mp (inReach_disjoint_outNbrs W s) hy_in
    (mem_outNbrs_iff.mpr ⟨(mem_outNbrs_iff.mp hy_out).1, (mem_inNbrs_iff.mp hz_in).2 |> (h ▸ ·)⟩)
  have hsy : s ≠ y := fun h ↦ hy_notU (h ▸ hsU)
  have hxy : x ≠ y := fun h ↦ hy_notU (h ▸ hxU)
  have hzy : z ≠ y := fun h ↦ hy_notU (h ▸ hzU)
  have hxR : x ∈ reachSet D W s :=
    mem_reachSet_of_adj_inReach hxW (mem_outNbrs_iff.mp hy_out).2 hy_in
  have hzR : z ∈ reachSet D W s :=
    mem_reachSet_of_adj_inReach (hU hzU) (mem_inNbrs_iff.mp hz_in).2 hy_in
  exact (phi4_ge_thirteen_of_three_U_one (self_mem_reachSet hsW) hxR hzR
    (inReach_subset_reachSet D W s hy_in) hsU hxU hzU hxs.symm hzs.symm hzx.symm hsy hxy hzy).trans
    (drop4_ge_phi4 D W U s)

/-- Subroutine 2 branching bound for `|𝒞ₓ| ≤ 2`: every candidate list `L` enumerating `𝒞ₓ` yields
`charSum (drop4 x :: L.map (drop4 ·)) branchBase4 ≤ 1`. -/
theorem sub2_charSum_le_one_of_card_le_two [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj]
    [DecidableRel D.Adj] {W U : Finset V} {x : V} {L : List V}
    (hU : U ⊆ W) (hnss : NoSourceSink D W) (hsub1 : Sub1Done D W U) (hxU : x ∈ U)
    (hSx : survivingSet D W U x = ∅) (hL_nd : L.Nodup)
    (hL : ∀ v, v ∈ L ↔ v ∈ candSinkSet D W U x) (hcard : (candSinkSet D W U x).card ≤ 2) :
    charSum (drop4 D W U x :: L.map (drop4 D W U)) branchBase4 ≤ 1 := by
  have hxW : x ∈ W := hU hxU
  have hlen : L.length = (candSinkSet D W U x).card := by
    have heq : L.toFinset = candSinkSet D W U x := by
      ext v; rw [List.mem_toFinset]; exact hL v
    rw [← heq, List.toFinset_card_of_nodup hL_nd]
  match L with
  | [] =>
    exact charSum_singleton_le_one (by have := five_le_drop4_of_noSourceSink hU hnss hxU; omega)
  | [s] =>
    have hsC : s ∈ candSinkSet D W U x := (hL s).mp List.mem_cons_self
    have hsU : s ∈ U := candSinkSet_subset_U D W U x hsC
    have hxs : x ≠ s := by rintro rfl; exact not_mem_candSinkSet_self W U x hsC
    have hdx : 8 ≤ drop4 D W U x := by
      by_cases hsR : s ∈ reachSet D W x
      · exact (phi4_ge_eight_of_two_U (self_mem_reachSet hxW) hsR hxU hsU hxs).trans
          (drop4_ge_phi4 D W U x)
      · have hs_or : s ∈ outReach D W U x := by
          rcases Finset.mem_union.mp (candSinkSet_subset_inNbrs_union_outReach hxW hsC) with h | h
          · exact (hsR (inNbrs_subset_reachSet hxW h)).elim
          · exact h
        obtain ⟨y, hy_out⟩ := hnss.out_nonempty x hxW
        have hxy : x ≠ y := by rintro rfl; exact not_mem_outNbrs_self W x hy_out
        have h5 : 5 ≤ phi4 (reachSet D W x) U :=
          phi4_ge_five_of_mem_U_and_other (self_mem_reachSet hxW)
            (outNbrs_subset_reachSet D W x hy_out) hxU hxy
        have h8 := drop4_ge_phi4_add_three hs_or hsR
        omega
    have hds : 12 ≤ drop4 D W U s := sub2_drop4_cand_ge_twelve hU hxU hSx hsC
    simpa only [List.map_cons, List.map_nil] using charSum_pair_le_one hdx hds charSum_8_12_le_one
  | [s₁, s₂] =>
    have hs₁C : s₁ ∈ candSinkSet D W U x := (hL s₁).mp List.mem_cons_self
    have hs₂C : s₂ ∈ candSinkSet D W U x := (hL s₂).mp (List.mem_cons_of_mem _ List.mem_cons_self)
    have hs₁U : s₁ ∈ U := candSinkSet_subset_U D W U x hs₁C
    have hs₂U : s₂ ∈ U := candSinkSet_subset_U D W U x hs₂C
    have hne : s₁ ≠ s₂ := by
      rw [List.nodup_cons] at hL_nd
      exact fun h ↦ hL_nd.1 (h ▸ List.mem_cons_self)
    have hxs₁ : x ≠ s₁ := by rintro rfl; exact not_mem_candSinkSet_self W U x hs₁C
    have hxs₂ : x ≠ s₂ := by rintro rfl; exact not_mem_candSinkSet_self W U x hs₂C
    have hds₁ : 12 ≤ drop4 D W U s₁ := sub2_drop4_cand_ge_twelve hU hxU hSx hs₁C
    have hds₂ : 12 ≤ drop4 D W U s₂ := sub2_drop4_cand_ge_twelve hU hxU hSx hs₂C
    have hs_or : ∀ s ∈ candSinkSet D W U x, s ∉ reachSet D W x → s ∈ outReach D W U x := by
      intro s hs hnot
      rcases Finset.mem_union.mp (candSinkSet_subset_inNbrs_union_outReach hxW hs) with h | h
      · exact (hnot (inNbrs_subset_reachSet hxW h)).elim
      · exact h
    by_cases hR3 : 3 ≤ (reachSet D W x).card
    · have hdx : 12 ≤ drop4 D W U x := by
        by_cases h1 : s₁ ∈ reachSet D W x <;> by_cases h2 : s₂ ∈ reachSet D W x
        · exact (phi4_ge_twelve_of_three_U (self_mem_reachSet hxW) h1 h2 hxU hs₁U hs₂U
            hxs₁ hxs₂ hne).trans (drop4_ge_phi4 D W U x)
        · have hex : ∃ w ∈ reachSet D W x, w ≠ x ∧ w ≠ s₁ := by
            have hlt : ({x, s₁} : Finset V).card < (reachSet D W x).card := by
              rw [Finset.card_pair hxs₁]; omega
            obtain ⟨w, hwR, hwnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwnot
            exact ⟨w, hwR, hwnot.1, hwnot.2⟩
          obtain ⟨w, hwR, hwx, hws₁⟩ := hex
          have h9 := phi4_ge_nine_of_two_U_one (self_mem_reachSet hxW) h1 hwR hxU hs₁U
            hxs₁ hwx.symm hws₁.symm
          have h12 := drop4_ge_phi4_add_three (hs_or s₂ hs₂C h2) h2
          omega
        · have hex : ∃ w ∈ reachSet D W x, w ≠ x ∧ w ≠ s₂ := by
            have hlt : ({x, s₂} : Finset V).card < (reachSet D W x).card := by
              rw [Finset.card_pair hxs₂]; omega
            obtain ⟨w, hwR, hwnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwnot
            exact ⟨w, hwR, hwnot.1, hwnot.2⟩
          obtain ⟨w, hwR, hwx, hws₂⟩ := hex
          have h9 := phi4_ge_nine_of_two_U_one (self_mem_reachSet hxW) h2 hwR hxU hs₂U
            hxs₂ hwx.symm hws₂.symm
          have h12 := drop4_ge_phi4_add_three (hs_or s₁ hs₁C h1) h1
          omega
        · have hphi6 : 6 ≤ phi4 (reachSet D W x) U := by
            rw [phi4_reachSet_eq hxU hxW]
            have hsplit : (reachSet D W x \ U).card + (reachSet D W x ∩ U).card =
                (reachSet D W x).card := Finset.card_sdiff_add_card_inter _ _
            have hxRU : x ∈ reachSet D W x ∩ U := Finset.mem_inter.mpr ⟨self_mem_reachSet hxW, hxU⟩
            have her : ((reachSet D W x ∩ U).erase x).card + 1 = (reachSet D W x ∩ U).card := by
              rw [Finset.card_erase_of_mem hxRU]
              have := Finset.card_pos.mpr ⟨x, hxRU⟩; omega
            omega
          have h12 := drop4_ge_phi4_add_six (hs_or s₁ hs₁C h1) h1 (hs_or s₂ hs₂C h2) h2 hne
          omega
      simpa only [List.map_cons, List.map_nil] using
        charSum_triple_le_one hdx hds₁ hds₂ charSum_12_12_12_le_one
    · -- `|R(x)| = 2`, so `R(x) = {x, y}` and `outNbrs D W x = {y}`!
      obtain ⟨y, hy_out⟩ := hnss.out_nonempty x hxW
      have hxy : x ≠ y := by rintro rfl; exact not_mem_outNbrs_self W x hy_out
      have hpair_sub : ({x, y} : Finset V) ⊆ reachSet D W x := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact self_mem_reachSet hxW
        · rw [Finset.mem_singleton.mp hv]; exact outNbrs_subset_reachSet D W x hy_out
      have hR_eq : reachSet D W x = {x, y} :=
        (Finset.eq_of_subset_of_card_le hpair_sub (by rw [Finset.card_pair hxy]; omega)).symm
      have hout_eq : outNbrs D W x = {y} := by
        apply Finset.Subset.antisymm
        · intro v hv
          have hvR : v ∈ reachSet D W x := outNbrs_subset_reachSet D W x hv
          rw [hR_eq, Finset.mem_insert, Finset.mem_singleton] at hvR
          rcases hvR with rfl | rfl
          · exact (not_mem_outNbrs_self W v hv).elim
          · exact Finset.mem_singleton_self v
        · exact Finset.singleton_subset_iff.mpr hy_out
      by_cases hyU : y ∈ U
      · -- If `y ∈ U`, then `drop4 y ≥ 15`, contradicting `Sub1Done`!
        -- Wait: either `y ∈ {s₁, s₂}` (then `y` has `x, z, other_s` in `R/R⁺` -> `drop4 y ≥ 15`)
        -- or `y ∉ {s₁, s₂}` (impossible since `y ∈ R⁺(y) = 𝒞ₓ`, so `y ∈ {s₁, s₂}`!).
        exfalso
        have hy_in_y : y ∈ outReach D W U y :=
          mem_outReach_iff.mpr ⟨hyU, self_mem_inReach (hU hyU)⟩
        have hyC : y ∈ candSinkSet D W U x := mem_candSinkSet_iff.mpr ⟨y, hy_out, hy_in_y⟩
        have hy_L : y ∈ [s₁, s₂] := (hL y).mpr hyC
        have hother : ∃ s ∈ candSinkSet D W U x, s ≠ y ∧ s ≠ x := by
          rcases List.mem_cons.mp hy_L with rfl | hy2
          · exact ⟨s₂, hs₂C, hne.symm, hxs₂.symm⟩
          · rw [List.mem_singleton.mp hy2]
            exact ⟨s₁, hs₁C, hne, hxs₁.symm⟩
        obtain ⟨s, hsC, hsy, hsx⟩ := hother
        have hsU : s ∈ U := candSinkSet_subset_U D W U x hsC
        have hs_or_y : s ∈ outReach D W U y := by
          obtain ⟨y', hy'_out, hs'⟩ := mem_candSinkSet_iff.mp hsC
          rw [hout_eq, Finset.mem_singleton] at hy'_out
          exact hy'_out ▸ hs'
        obtain ⟨z, hz_inter, hzx⟩ :=
          exists_other_inNbr_undecided_of_survivingSet_empty hxW hxU hy_out hSx
        have hz_in : z ∈ inNbrs D W y := (Finset.mem_inter.mp hz_inter).1
        have hzU : z ∈ U := (Finset.mem_inter.mp hz_inter).2
        have hzy : z ≠ y := fun h ↦ not_mem_inNbrs_self W y (h ▸ hz_in)
        have hzs : z ≠ s := fun h ↦ Finset.disjoint_left.mp (inReach_disjoint_outNbrs W s)
          (mem_outReach_iff.mp hs_or_y).2
          (mem_outNbrs_iff.mpr ⟨hU hyU, (mem_inNbrs_iff.mp hz_in).2 |> (h ▸ ·)⟩)
        have hxRy : x ∈ reachSet D W y :=
          inNbrs_subset_reachSet (hU hyU) (mem_inNbrs_iff.mpr ⟨hxW, (mem_outNbrs_iff.mp hy_out).2⟩)
        have hzRy : z ∈ reachSet D W y := inNbrs_subset_reachSet (hU hyU) hz_in
        have h12y : 12 ≤ phi4 (reachSet D W y) U :=
          phi4_ge_twelve_of_three_U (self_mem_reachSet (hU hyU)) hxRy hzRy hyU hxU hzU
            hxy.symm hzy.symm hzx.symm
        have h15y : 15 ≤ drop4 D W U y := by
          by_cases hsRy : s ∈ reachSet D W y
          · have h16 : 16 ≤ phi4 (reachSet D W y) U := by
              have hsub : ({y, x, z, s} : Finset V) ⊆ reachSet D W y := by
                intro v hv
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact self_mem_reachSet (hU hyU)
                · exact hxRy
                · exact hzRy
                · exact hsRy
              have hnot1 : y ∉ ({x, z, s} : Finset V) := by simp [hxy.symm, hzy.symm, hsy.symm]
              have hnot2 : x ∉ ({z, s} : Finset V) := by simp [hzx.symm, hsx.symm]
              have hsum : phi4 {y, x, z, s} U =
                  phi4Val U y + phi4Val U x + phi4Val U z + phi4Val U s := by
                rw [phi4_eq_sum, Finset.sum_insert hnot1, Finset.sum_insert hnot2,
                  Finset.sum_pair hzs]; omega
              have := phi4_ge_of_subset (U := U) hsub
              rw [hsum, phi4Val_of_mem hyU, phi4Val_of_mem hxU, phi4Val_of_mem hzU,
                phi4Val_of_mem hsU] at this
              omega
            exact (by omega : 15 ≤ phi4 (reachSet D W y) U).trans (drop4_ge_phi4 D W U y)
          · have := drop4_ge_phi4_add_three hs_or_y hsRy
            omega
        have := hsub1 y hyU
        omega
      · -- `y ∉ U`: `s₁, s₂ ∉ R(x) = {x, y}` so `drop4 x ≥ 11`, and `drop4 s₁, s₂ ≥ 13`!
        have hs₁_notR : s₁ ∉ reachSet D W x := by
          rw [hR_eq, Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl)
          · exact hxs₁ rfl
          · exact hyU hs₁U
        have hs₂_notR : s₂ ∉ reachSet D W x := by
          rw [hR_eq, Finset.mem_insert, Finset.mem_singleton]
          rintro (rfl | rfl)
          · exact hxs₂ rfl
          · exact hyU hs₂U
        have h5 : 5 ≤ phi4 (reachSet D W x) U :=
          phi4_ge_five_of_mem_U_and_other (self_mem_reachSet hxW)
            (outNbrs_subset_reachSet D W x hy_out) hxU hxy
        have hdx : 11 ≤ drop4 D W U x := by
          have := drop4_ge_phi4_add_six (hs_or s₁ hs₁C hs₁_notR) hs₁_notR
            (hs_or s₂ hs₂C hs₂_notR) hs₂_notR hne
          omega
        have hs₁_ry : s₁ ∈ outReach D W U y := by
          obtain ⟨y', hy'_out, hs'⟩ := mem_candSinkSet_iff.mp hs₁C
          rw [hout_eq, Finset.mem_singleton] at hy'_out
          exact hy'_out ▸ hs'
        have hs₂_ry : s₂ ∈ outReach D W U y := by
          obtain ⟨y', hy'_out, hs'⟩ := mem_candSinkSet_iff.mp hs₂C
          rw [hout_eq, Finset.mem_singleton] at hy'_out
          exact hy'_out ▸ hs'
        have hds₁' : 13 ≤ drop4 D W U s₁ :=
          sub2_drop4_cand_ge_thirteen_of_semidec hU hxU hSx hy_out hyU hs₁_ry
        have hds₂' : 13 ≤ drop4 D W U s₂ :=
          sub2_drop4_cand_ge_thirteen_of_semidec hU hxU hSx hy_out hyU hs₂_ry
        simpa only [List.map_cons, List.map_nil] using
          charSum_triple_le_one hdx hds₁' hds₂' charSum_11_13_13_le_one
  | _ :: _ :: _ :: _ =>
    simp at hlen
    omega

/-- Subroutine 2 branching bound for the solitary semi-decided 2-cycle case `|𝒞ₓ| = 3`:
1. `4 * ψ(x) = 14`,
2. every `s ∈ 𝒞ₓ` satisfies `4 * ψ(s) ≥ 14`, and
3. there exists an undecided vertex `z ∈ (updateSink D W U x).2` that immediately becomes a sink
   (`outNbrs D (updateSink D W U x).1 z = ∅`), so any `NoSourceSink` reduced child `(W', U')` of
   `updateSink D W U x` drops at least `14 + 4 = 18`, giving `[18, 14, 14, 14]` (`charSum ≤ 1`). -/
theorem sub2_card_eq_three_post_rr [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj]
    [DecidableRel D.Adj] {W U : Finset V} {x : V}
    (hU : U ⊆ W) (hnss : NoSourceSink D W) (hsub1 : Sub1Done D W U) (hxU : x ∈ U)
    (hSx : survivingSet D W U x = ∅) (hcard3 : (candSinkSet D W U x).card = 3) :
    drop4 D W U x = 14 ∧
      (∀ s ∈ candSinkSet D W U x, 14 ≤ drop4 D W U s) ∧
      ∃ z ∈ (updateSink D W U x).2, outNbrs D (updateSink D W U x).1 z = ∅ := by
  have hxW : x ∈ W := hU hxU
  obtain ⟨y, hy_sdiff, hout_x, hin_x, hR_x, hC_eq, hdx14⟩ :=
    (card_candSinkSet_le_three_and_structure hU hnss hsub1 hxU).2 hcard3
  have hyW : y ∈ W := (Finset.mem_sdiff.mp hy_sdiff).1
  have hy_notU : y ∉ U := (Finset.mem_sdiff.mp hy_sdiff).2
  have hy_out_x : y ∈ outNbrs D W x := hout_x ▸ Finset.mem_singleton_self y
  obtain ⟨z, hz_inter, hzx⟩ :=
    exists_other_inNbr_undecided_of_survivingSet_empty hxW hxU hy_out_x hSx
  have hz_in_y : z ∈ inNbrs D W y := (Finset.mem_inter.mp hz_inter).1
  have hzU : z ∈ U := (Finset.mem_inter.mp hz_inter).2
  have hzW : z ∈ W := hU hzU
  have hadj_zy : D.Adj z y := (mem_inNbrs_iff.mp hz_in_y).2
  have hzy : z ≠ y := fun h ↦ hy_notU (h ▸ hzU)
  have hxy : x ≠ y := fun h ↦ hy_notU (h ▸ hxU)
  -- Every `s ∈ 𝒞ₓ` satisfies `y ∈ R⁻(s)` and `z ≠ s`.
  have hy_in_all : ∀ s ∈ candSinkSet D W U x, y ∈ inReach D W s := by
    intro s hs
    obtain ⟨y', hy'_out, hs'⟩ := mem_candSinkSet_iff.mp hs
    rw [hout_x, Finset.mem_singleton] at hy'_out
    exact (mem_outReach_iff.mp (hy'_out ▸ hs')).2
  have hz_ne_all : ∀ s ∈ candSinkSet D W U x, z ≠ s := by
    intro s hs h
    subst h
    exact Finset.disjoint_left.mp (inReach_disjoint_outNbrs W z) (hy_in_all z hs)
      (mem_outNbrs_iff.mpr ⟨hyW, hadj_zy⟩)
  -- Show `𝒞ₓ ⊆ outReach D W U z \ reachSet D W z`:
  -- First, for every `s ∈ 𝒞ₓ`, `s ∉ reachSet D W z` (otherwise `drop4 z ≥ 15`).
  have hC_sub_Rz_or : ∀ s ∈ candSinkSet D W U x,
      s ∈ (reachSet D W z ∩ U).erase z ∨ s ∈ outReach D W U z \ reachSet D W z := by
    intro s hs
    have hsU := candSinkSet_subset_U D W U x hs
    have hsz : s ≠ z := (hz_ne_all s hs).symm
    by_cases hsR : s ∈ reachSet D W z
    · exact Or.inl (Finset.mem_erase.mpr ⟨hsz, Finset.mem_inter.mpr ⟨hsR, hsU⟩⟩)
    · right
      refine Finset.mem_sdiff.mpr ⟨mem_outReach_iff.mpr ⟨hsU, ?_⟩, hsR⟩
      by_cases hzs : z ∈ outNbrs D W s
      · exact (hsR (inNbrs_subset_reachSet hzW (mem_inNbrs_iff.mpr
          ⟨hU hsU, (mem_outNbrs_iff.mp hzs).2⟩))).elim
      · obtain ⟨hsW, hpath⟩ := mem_inReach_iff.mp (hy_in_all s hs)
        have hy_mem : y ∈ W \ outNbrs D W s :=
          reachesIn_mem_left (Finset.mem_sdiff.mpr ⟨hsW, not_mem_outNbrs_self W s⟩) hpath
        exact mem_inReach_iff.mpr ⟨hsW,
          reachesIn_trans (reachesIn_single (Finset.mem_sdiff.mpr ⟨hzW, hzs⟩) hy_mem hadj_zy) hpath⟩
  have hC_sub_split : candSinkSet D W U x ⊆
      ((reachSet D W z ∩ U).erase z) ∪ (outReach D W U z \ reachSet D W z) := fun s hs ↦ by
    rcases hC_sub_Rz_or s hs with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ h
  have hyRz : y ∈ reachSet D W z :=
    outNbrs_subset_reachSet D W z (mem_outNbrs_iff.mpr ⟨hyW, hadj_zy⟩)
  have hc_z : 1 ≤ (reachSet D W z \ U).card :=
    Finset.card_pos.mpr ⟨y, Finset.mem_sdiff.mpr ⟨hyRz, hy_notU⟩⟩
  have hdrop_z : drop4 D W U z < 15 := hsub1 z hzU
  rw [drop4_eq, phi4_reachSet_eq hzU hzW] at hdrop_z
  have hcard_union : 3 ≤ ((reachSet D W z ∩ U).erase z).card +
      (outReach D W U z \ reachSet D W z).card := by
    calc 3 = (candSinkSet D W U x).card := hcard3.symm
      _ ≤ _ := (Finset.card_le_card hC_sub_split).trans (Finset.card_union_le _ _)
  -- From `4 + 4a + c + 3b < 15`, `c ≥ 1`, `a + b ≥ 3`: forces `a = 0`, `c = 1`, `b = 3`!
  have ha_z : ((reachSet D W z ∩ U).erase z).card = 0 := by omega
  have hc_z_eq : (reachSet D W z \ U).card = 1 := by omega
  have hRz_eq : reachSet D W z = {z, y} := by
    have hpair : ({z, y} : Finset V) ⊆ reachSet D W z := by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact self_mem_reachSet hzW
      · rw [Finset.mem_singleton.mp hv]; exact hyRz
    have hcard_Rz : (reachSet D W z).card = 2 := by
      have h1 : (reachSet D W z \ U).card + (reachSet D W z ∩ U).card =
          (reachSet D W z).card := Finset.card_sdiff_add_card_inter _ _
      have hzRU : z ∈ reachSet D W z ∩ U := Finset.mem_inter.mpr ⟨self_mem_reachSet hzW, hzU⟩
      have h2 : ((reachSet D W z ∩ U).erase z).card + 1 = (reachSet D W z ∩ U).card := by
        rw [Finset.card_erase_of_mem hzRU]
        have := Finset.card_pos.mpr ⟨z, hzRU⟩; omega
      omega
    exact (Finset.eq_of_subset_of_card_le hpair (by rw [Finset.card_pair hzy]; omega)).symm
  have hout_z : outNbrs D W z = {y} := by
    apply Finset.Subset.antisymm
    · intro v hv
      have hvR := outNbrs_subset_reachSet D W z hv
      rw [hRz_eq, Finset.mem_insert, Finset.mem_singleton] at hvR
      rcases hvR with rfl | rfl
      · exact (not_mem_outNbrs_self W v hv).elim
      · exact Finset.mem_singleton_self v
    · exact Finset.singleton_subset_iff.mpr (mem_outNbrs_iff.mpr ⟨hyW, hadj_zy⟩)
  refine ⟨hdx14, ?_, ?_⟩
  · -- Prove `14 ≤ drop4 D W U s` for every `s ∈ 𝒞ₓ`!
    intro s hs
    have hsU := candSinkSet_subset_U D W U x hs
    have hsW := hU hsU
    have hy_in_s := hy_in_all s hs
    have hxs : x ≠ s := by rintro rfl; exact not_mem_candSinkSet_self W U x hs
    have hzs : z ≠ s := hz_ne_all s hs
    obtain ⟨t, ht_out⟩ := hnss.out_nonempty s hsW
    have htW := (mem_outNbrs_iff.mp ht_out).1
    have hadj_st := (mem_outNbrs_iff.mp ht_out).2
    have hts : t ≠ s := fun h ↦ not_mem_outNbrs_self W s (h ▸ ht_out)
    have hty : t ≠ y := fun h ↦ Finset.disjoint_left.mp (inReach_disjoint_outNbrs W s)
      hy_in_s (h ▸ ht_out)
    have htx : t ≠ x := by
      intro h; subst h
      have hs_in_x : s ∈ inNbrs D W t := mem_inNbrs_iff.mpr ⟨hsW, hadj_st⟩
      rw [hin_x, Finset.mem_singleton] at hs_in_x
      exact hy_notU (hs_in_x ▸ hsU)
    have htz : t ≠ z := by
      intro h; subst h
      have hs_in_z : s ∈ reachSet D W t :=
        inNbrs_subset_reachSet hzW (mem_inNbrs_iff.mpr ⟨hsW, hadj_st⟩)
      rw [hRz_eq, Finset.mem_insert, Finset.mem_singleton] at hs_in_z
      rcases hs_in_z with rfl | rfl
      · exact hts rfl
      · exact hy_notU hsU
    have hxRs : x ∈ reachSet D W s :=
      mem_reachSet_of_adj_inReach hxW (mem_outNbrs_iff.mp hy_out_x).2 hy_in_s
    have hzRs : z ∈ reachSet D W s := mem_reachSet_of_adj_inReach hzW hadj_zy hy_in_s
    have hsy : s ≠ y := fun h ↦ hy_notU (h ▸ hsU)
    exact (phi4_ge_fourteen_of_three_U_two (self_mem_reachSet hsW) hxRs hzRs
      (inReach_subset_reachSet D W s hy_in_s) (outNbrs_subset_reachSet D W s ht_out)
      hsU hxU hzU hxs.symm hzs.symm hzx.symm hsy hxy hzy hts.symm htx.symm htz.symm hty.symm).trans
      (drop4_ge_phi4 D W U s)
  · -- Prove `z ∈ (updateSink D W U x).2` and `outNbrs D (updateSink D W U x).1 z = ∅`!
    have hz_notRx : z ∉ reachSet D W x := by
      rw [hR_x, Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl)
      · exact hzx rfl
      · exact hzy rfl
    have hz_notORx : z ∉ outReach D W U x := by
      intro hmem
      have hx_in_z : x ∈ inReach D W z := (mem_outReach_iff.mp hmem).2
      have hx_Rz : x ∈ reachSet D W z := inReach_subset_reachSet D W z hx_in_z
      rw [hRz_eq, Finset.mem_insert, Finset.mem_singleton] at hx_Rz
      rcases hx_Rz with rfl | rfl
      · exact hzx rfl
      · exact hxy rfl
    refine ⟨z, ?_, ?_⟩
    · rw [updateSink_snd, Finset.mem_sdiff, Finset.mem_sdiff]
      exact ⟨⟨hzU, hz_notRx⟩, hz_notORx⟩
    · ext v
      rw [updateSink_fst, mem_outNbrs_iff, Finset.mem_sdiff]
      simp only [Finset.notMem_empty, iff_false, not_and]
      rintro ⟨hvW, hv_notR⟩ hadj
      have hv_out : v ∈ outNbrs D W z := mem_outNbrs_iff.mpr ⟨hvW, hadj⟩
      rw [hout_z, Finset.mem_singleton] at hv_out
      exact hv_notR (hv_out ▸ outNbrs_subset_reachSet D W x hy_out_x)

/-! ### Subroutine 3 branching bounds (with `y ∈ 𝒮ₓ ∩ U` preferred when nonempty) -/

/-- Helper for Subroutine 3 `|Bₓ| = 2`: bounds when both `s₁, s₂ ∈ R(x)`. -/
private theorem sub3_pair_both_in_R [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj]
    [DecidableRel D.Adj] {W U : Finset V} {x y s₁ s₂ : V}
    (hU : U ⊆ W) (hnss : NoSourceSink D W) (hxU : x ∈ U)
    (hy_out : y ∈ outNbrs D W x) (hs₁_or : s₁ ∈ outReach D W U y) (hs₂_or : s₂ ∈ outReach D W U y)
    (hne : s₁ ≠ s₂) (hinc₁₂ : ¬ outNbrs D W s₁ ⊆ outNbrs D W s₂)
    (hinc₂₁ : ¬ outNbrs D W s₂ ⊆ outNbrs D W s₁)
    (h1R : s₁ ∈ reachSet D W x) (h2R : s₂ ∈ reachSet D W x) :
    let d₂ := drop4 D W U s₂ +
      3 * (({s₁} ∩ U) \ (reachSet D W s₂ ∪ outReach D W U s₂)).card
    charSum [drop4 D W U x, drop4 D W U s₁, d₂] branchBase4 ≤ 1 := by
  intro d₂
  have hxW := hU hxU
  obtain ⟨hs₁U, hy_in₁⟩ := mem_outReach_iff.mp hs₁_or
  obtain ⟨hs₂U, hy_in₂⟩ := mem_outReach_iff.mp hs₂_or
  have hs₁W := hU hs₁U
  have hs₂W := hU hs₂U
  have hadj_xy := (mem_outNbrs_iff.mp hy_out).2
  have hxs₁ : x ≠ s₁ := fun h ↦
    Finset.disjoint_left.mp (inReach_disjoint_outNbrs W x) (h ▸ hy_in₁) hy_out
  have hxs₂ : x ≠ s₂ := fun h ↦
    Finset.disjoint_left.mp (inReach_disjoint_outNbrs W x) (h ▸ hy_in₂) hy_out
  have hxR₁ : x ∈ reachSet D W s₁ := mem_reachSet_of_adj_inReach hxW hadj_xy hy_in₁
  have hxR₂ : x ∈ reachSet D W s₂ := mem_reachSet_of_adj_inReach hxW hadj_xy hy_in₂
  have hdx12 : 12 ≤ drop4 D W U x :=
    (phi4_ge_twelve_of_three_U (self_mem_reachSet hxW) h1R h2R hxU hs₁U hs₂U
      hxs₁ hxs₂ hne).trans (drop4_ge_phi4 D W U x)
  -- Helper for Subcase I.1 (`a ∈ R⁻(b)`): gives `(12, 12, 12)` or `(12, 13, 11)`.
  have hcase_reach : ∀ {a b : V}, a ∈ U → b ∈ U → a ≠ b → x ≠ a → x ≠ b →
      x ∈ reachSet D W a → x ∈ reachSet D W b →
      y ∈ inReach D W a → y ∈ inReach D W b →
      ¬ outNbrs D W a ⊆ outNbrs D W b → a ∈ inReach D W b →
      (12 ≤ drop4 D W U b ∧ 12 ≤ drop4 D W U a) ∨
        (13 ≤ drop4 D W U b ∧ 11 ≤ drop4 D W U a) := by
    intro a b haU hbU hab hxa hxb hxRa hxRb hy_ina hy_inb hinc_ab ha_in_b
    have haW := hU haU
    have hbW := hU hbU
    have hdb12 : 12 ≤ drop4 D W U b :=
      (phi4_ge_twelve_of_three_U (self_mem_reachSet hbW) hxRb
        (inReach_subset_reachSet D W b ha_in_b) hbU hxU haU hxb.symm hab.symm hxa).trans
        (drop4_ge_phi4 D W U b)
    have hb_or_a : b ∈ outReach D W U a := mem_outReach_iff.mpr ⟨hbU, ha_in_b⟩
    by_cases hbRa : b ∈ reachSet D W a
    · left
      exact ⟨hdb12, (phi4_ge_twelve_of_three_U (self_mem_reachSet haW) hxRa hbRa haU hxU hbU
        hxa.symm hab hxb).trans (drop4_ge_phi4 D W U a)⟩
    · have hda11 : 11 ≤ drop4 D W U a := by
        have h8 := phi4_ge_eight_of_two_U (self_mem_reachSet haW) hxRa haU hxU hxa.symm
        have := drop4_ge_phi4_add_three hb_or_a hbRa
        omega
      by_cases hya : y = a
      · by_cases hout_only : ∃ t ∈ outNbrs D W a, t ≠ x
        · obtain ⟨t, ht_out, htx⟩ := hout_only
          have hta : t ≠ a := fun h ↦ not_mem_outNbrs_self W a (h ▸ ht_out)
          have h9 := phi4_ge_nine_of_two_U_one (self_mem_reachSet haW) hxRa
            (outNbrs_subset_reachSet D W a ht_out) haU hxU hxa.symm hta.symm htx.symm
          have := drop4_ge_phi4_add_three hb_or_a hbRa
          exact Or.inl ⟨hdb12, by omega⟩
        · push Not at hout_only
          obtain ⟨t₀, ht₀_out⟩ := hnss.out_nonempty a haW
          have ht₀_eq : t₀ = x := hout_only t₀ ht₀_out
          have hx_out_a : x ∈ outNbrs D W a := ht₀_eq ▸ ht₀_out
          have hx_not_out_b : x ∉ outNbrs D W b := by
            intro hx_ob
            apply hinc_ab
            intro w hw
            rw [hout_only w hw]
            exact hx_ob
          obtain ⟨w, hw_out⟩ := hnss.out_nonempty b hbW
          have hwb : w ≠ b := fun h ↦ not_mem_outNbrs_self W b (h ▸ hw_out)
          have hwx : w ≠ x := fun h ↦ hx_not_out_b (h ▸ hw_out)
          have hwa : w ≠ a := fun h ↦ hbRa (inNbrs_subset_reachSet haW
            (mem_inNbrs_iff.mpr ⟨hbW, (mem_outNbrs_iff.mp (h ▸ hw_out)).2⟩))
          have hdb13 : 13 ≤ drop4 D W U b :=
            (phi4_ge_thirteen_of_three_U_one (self_mem_reachSet hbW) hxRb
              (inReach_subset_reachSet D W b ha_in_b) (outNbrs_subset_reachSet D W b hw_out)
              hbU hxU haU hxb.symm hab.symm hxa hwb.symm hwx.symm hwa.symm).trans
              (drop4_ge_phi4 D W U b)
          exact Or.inr ⟨hdb13, hda11⟩
      · have hyx : y ≠ x := fun h ↦ not_mem_outNbrs_self W x (h ▸ hy_out)
        have h9 := phi4_ge_nine_of_two_U_one (self_mem_reachSet haW) hxRa
          (inReach_subset_reachSet D W a hy_ina) haU hxU hxa.symm (Ne.symm hya) hyx.symm
        have := drop4_ge_phi4_add_three hb_or_a hbRa
        exact Or.inl ⟨hdb12, by omega⟩
  by_cases h21 : s₂ ∈ inReach D W s₁
  · rcases hcase_reach hs₂U hs₁U hne.symm hxs₂ hxs₁ hxR₂ hxR₁ hy_in₂ hy_in₁ hinc₂₁ h21 with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact charSum_triple_le_one hdx12 h1 (by omega) charSum_12_12_12_le_one
    · exact charSum_triple_le_one hdx12 h1 (by omega) charSum_12_13_11_le_one
  · by_cases h12 : s₁ ∈ inReach D W s₂
    · rcases hcase_reach hs₁U hs₂U hne hxs₁ hxs₂ hxR₁ hxR₂ hy_in₁ hy_in₂ hinc₁₂ h12 with
        ⟨h2, h1⟩ | ⟨h2, h1⟩
      · exact charSum_triple_le_one hdx12 h1 (by omega) charSum_12_12_12_le_one
      · exact charSum_triple_le_one hdx12 h1 (by omega) charSum_12_11_13_le_one
    · -- Subcase I.2: `s₁ ∉ R⁻(s₂)` and `s₂ ∉ R⁻(s₁)`!
      have hyx : y ≠ x := fun h ↦ not_mem_outNbrs_self W x (h ▸ hy_out)
      have hys₁ : y ≠ s₁ := fun h ↦ h12 (h ▸ hy_in₂)
      have hys₂ : y ≠ s₂ := fun h ↦ h21 (h ▸ hy_in₁)
      have hdx13 : 13 ≤ drop4 D W U x :=
        (phi4_ge_thirteen_of_three_U_one (self_mem_reachSet hxW) h1R h2R
          (outNbrs_subset_reachSet D W x hy_out) hxU hs₁U hs₂U hxs₁ hxs₂ hne
          hyx.symm hys₁.symm hys₂.symm).trans (drop4_ge_phi4 D W U x)
      by_cases h1out2 : s₁ ∈ outNbrs D W s₂
      · by_cases h2out1 : s₂ ∈ outNbrs D W s₁
        · have hd1 : 12 ≤ drop4 D W U s₁ :=
            (phi4_ge_twelve_of_three_U (self_mem_reachSet hs₁W) hxR₁
              (outNbrs_subset_reachSet D W s₁ h2out1) hs₁U hxU hs₂U hxs₁.symm hne hxs₂).trans
              (drop4_ge_phi4 D W U s₁)
          have hd2 : 12 ≤ drop4 D W U s₂ :=
            (phi4_ge_twelve_of_three_U (self_mem_reachSet hs₂W) hxR₂
              (outNbrs_subset_reachSet D W s₂ h1out2) hs₂U hxU hs₁U hxs₂.symm hne.symm hxs₁).trans
              (drop4_ge_phi4 D W U s₂)
          exact charSum_triple_le_one (by omega) hd1 (by omega) charSum_12_12_12_le_one
        · exfalso
          exact h21 (mem_inReach_iff.mpr ⟨hs₁W, reachesIn_single
            (Finset.mem_sdiff.mpr ⟨hs₂W, h2out1⟩)
            (Finset.mem_sdiff.mpr ⟨hs₁W, not_mem_outNbrs_self W s₁⟩)
            (mem_outNbrs_iff.mp h1out2).2⟩)
      · -- `s₁ ∉ R(s₂)` and `s₁ ∉ R⁺(s₂)`, so `d₂ ≥ drop4 s₂ + 3`!
        have h1_notR2 : s₁ ∉ reachSet D W s₂ := fun h ↦
          (mem_reachSet_iff.mp h).elim h1out2 h12
        have h1_notOR2 : s₁ ∉ outReach D W U s₂ := fun h ↦ h21 (mem_outReach_iff.mp h).2
        have hns_add : 1 ≤ (({s₁} ∩ U) \ (reachSet D W s₂ ∪ outReach D W U s₂)).card := by
          refine Finset.card_pos.mpr ⟨s₁, Finset.mem_sdiff.mpr
            ⟨Finset.mem_inter.mpr ⟨Finset.mem_singleton_self s₁, hs₁U⟩, ?_⟩⟩
          rw [Finset.mem_union]
          rintro (h | h)
          · exact h1_notR2 h
          · exact h1_notOR2 h
        have hd_ten : ∀ {a b : V}, a ∈ U → b ∈ U → a ≠ b → x ≠ a → x ≠ b →
            y ≠ a → y ≠ b → x ∈ reachSet D W a → y ∈ inReach D W a → y ∈ inReach D W b →
            ¬ outNbrs D W a ⊆ outNbrs D W b → a ∉ inReach D W b → a ∉ outNbrs D W b →
            10 ≤ drop4 D W U a := by
          intro a b haU hbU hab hxa hxb hya hyb hxRa hy_ina hy_inb hinc_ab ha_not_inb ha_not_ob
          have haW := hU haU
          have hbW := hU hbU
          have hex_w : ∃ w ∈ outNbrs D W a, w ≠ x := by
            by_contra hno
            push Not at hno
            obtain ⟨t₀, ht₀⟩ := hnss.out_nonempty a haW
            have hx_oa : x ∈ outNbrs D W a := (hno t₀ ht₀) ▸ ht₀
            have hx_not_ob : x ∉ outNbrs D W b := fun hx_ob ↦ hinc_ab fun w hw ↦
              (hno w hw) ▸ hx_ob
            obtain ⟨_, hpath_yb⟩ := mem_inReach_iff.mp hy_inb
            have hy_mem : y ∈ W \ outNbrs D W b :=
              reachesIn_mem_left (Finset.mem_sdiff.mpr ⟨hbW, not_mem_outNbrs_self W b⟩) hpath_yb
            exact ha_not_inb (mem_inReach_iff.mpr ⟨hbW,
              reachesIn_trans (reachesIn_single (Finset.mem_sdiff.mpr ⟨haW, ha_not_ob⟩)
                (Finset.mem_sdiff.mpr ⟨hxW, hx_not_ob⟩) (mem_outNbrs_iff.mp hx_oa).2)
                (reachesIn_trans (reachesIn_single (Finset.mem_sdiff.mpr ⟨hxW, hx_not_ob⟩)
                  hy_mem hadj_xy) hpath_yb)⟩)
          obtain ⟨w, hw_out, hwx⟩ := hex_w
          have hwa : w ≠ a := fun h ↦ not_mem_outNbrs_self W a (h ▸ hw_out)
          have hwy : w ≠ y := fun h ↦
            Finset.disjoint_left.mp (inReach_disjoint_outNbrs W a) hy_ina (h ▸ hw_out)
          exact (phi4_ge_ten_of_two_U_two (self_mem_reachSet haW) hxRa
            (inReach_subset_reachSet D W a hy_ina) (outNbrs_subset_reachSet D W a hw_out)
            haU hxU hxa.symm hya.symm hwa.symm hyx.symm hwx.symm hwy.symm).trans
            (drop4_ge_phi4 D W U a)
        have hd1 : 10 ≤ drop4 D W U s₁ :=
          hd_ten hs₁U hs₂U hne hxs₁ hxs₂ hys₁ hys₂ hxR₁ hy_in₁ hy_in₂ hinc₁₂ h12 h1out2
        have h2out1 : s₂ ∉ outNbrs D W s₁ := fun h21o ↦
          h12 (mem_inReach_iff.mpr ⟨hs₂W, reachesIn_single
            (Finset.mem_sdiff.mpr ⟨hs₁W, h1out2⟩)
            (Finset.mem_sdiff.mpr ⟨hs₂W, not_mem_outNbrs_self W s₂⟩)
            (mem_outNbrs_iff.mp h21o).2⟩)
        have hd2 : 10 ≤ drop4 D W U s₂ :=
          hd_ten hs₂U hs₁U hne.symm hxs₂ hxs₁ hys₂ hys₁ hxR₂ hy_in₂ hy_in₁ hinc₂₁ h21 h2out1
        exact charSum_triple_le_one hdx13 hd1 (by omega) charSum_13_10_13_le_one

/-- Helper for Subroutine 3 Case `|Bₓ| = 2`: bounds when `a ∈ R(x)` and `b ∉ R(x)`
(covers both orderings `[a, b]` and `[b, a]` via `perm`, using `y ∈ 𝒮ₓ ∩ U` preference!). -/
private theorem sub3_pair_one_in_R [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj]
    [DecidableRel D.Adj] {W U : Finset V} {x y a b : V}
    (hU : U ⊆ W) (hnss : NoSourceSink D W)
    (hmax : ∀ v ∈ U, (nbrs D W v ∩ U).card ≤ (nbrs D W x ∩ U).card)
    (hxU : x ∈ U) (hyS : y ∈ survivingSet D W U x)
    (hy_pref : (survivingSet D W U x ∩ U).Nonempty → y ∈ U)
    (ha_or : a ∈ outReach D W U y) (hb_or : b ∈ outReach D W U y)
    (hne : a ≠ b) (hinc_ab : ¬ outNbrs D W a ⊆ outNbrs D W b)
    (hinc_ba : ¬ outNbrs D W b ⊆ outNbrs D W a)
    (haR : a ∈ reachSet D W x) (hb_notR : b ∉ reachSet D W x) :
    let d_a_ns := drop4 D W U a + 3 * (({b} ∩ U) \ (reachSet D W a ∪ outReach D W U a)).card
    let d_b_ns := drop4 D W U b + 3 * (({a} ∩ U) \ (reachSet D W b ∪ outReach D W U b)).card
    charSum [drop4 D W U x, drop4 D W U a, d_b_ns] branchBase4 ≤ 1 ∧
      charSum [drop4 D W U x, drop4 D W U b, d_a_ns] branchBase4 ≤ 1 := by
  intro d_a_ns d_b_ns
  have hxW := hU hxU
  have hy_out : y ∈ outNbrs D W x := (mem_survivingSet_iff.mp hyS).1
  have hadj_xy := (mem_outNbrs_iff.mp hy_out).2
  obtain ⟨haU, hy_ina⟩ := mem_outReach_iff.mp ha_or
  obtain ⟨hbU, hy_inb⟩ := mem_outReach_iff.mp hb_or
  have haW := hU haU
  have hbW := hU hbU
  have hxa : x ≠ a := fun h ↦
    Finset.disjoint_left.mp (inReach_disjoint_outNbrs W x) (h ▸ hy_ina) hy_out
  have hxb : x ≠ b := fun h ↦ hb_notR (h ▸ self_mem_reachSet hxW)
  have hxRa : x ∈ reachSet D W a := mem_reachSet_of_adj_inReach hxW hadj_xy hy_ina
  have hx_not_ob : x ∉ outNbrs D W b := fun hx_ob ↦
    hb_notR (inNbrs_subset_reachSet hxW (mem_inNbrs_iff.mpr ⟨hbW, (mem_outNbrs_iff.mp hx_ob).2⟩))
  have hx_inb : x ∈ inReach D W b := by
    obtain ⟨_, hpath⟩ := mem_inReach_iff.mp hy_inb
    have hy_mem : y ∈ W \ outNbrs D W b :=
      reachesIn_mem_left (Finset.mem_sdiff.mpr ⟨hbW, not_mem_outNbrs_self W b⟩) hpath
    exact mem_inReach_iff.mpr ⟨hbW,
      reachesIn_trans (reachesIn_single (Finset.mem_sdiff.mpr ⟨hxW, hx_not_ob⟩) hy_mem hadj_xy)
        hpath⟩
  have hxRb : x ∈ reachSet D W b := inReach_subset_reachSet D W b hx_inb
  have hb_or_x : b ∈ outReach D W U x := mem_outReach_iff.mpr ⟨hbU, hx_inb⟩
  have hdx11 : 11 ≤ drop4 D W U x := by
    have h8 := phi4_ge_eight_of_two_U (self_mem_reachSet hxW) haR hxU haU hxa
    have := drop4_ge_phi4_add_three hb_or_x hb_notR
    omega
  -- Split on `a ∈ R⁻(b)`, `b ∈ R⁻(a)`, or neither!
  by_cases hab_in : a ∈ inReach D W b
  · -- Subcase II.1(i): `a ∈ R⁻(b)` (so `b ∈ R⁺(a)`).
    obtain ⟨tb, htb_out⟩ := hnss.out_nonempty b hbW
    have htbb : tb ≠ b := fun h ↦ not_mem_outNbrs_self W b (h ▸ htb_out)
    have htbx : tb ≠ x := fun h ↦ hx_not_ob (h ▸ htb_out)
    have htba : tb ≠ a := fun h ↦
      Finset.disjoint_left.mp (inReach_disjoint_outNbrs W b) hab_in (h ▸ htb_out)
    have hdb13 : 13 ≤ drop4 D W U b :=
      (phi4_ge_thirteen_of_three_U_one (self_mem_reachSet hbW) hxRb
        (inReach_subset_reachSet D W b hab_in) (outNbrs_subset_reachSet D W b htb_out)
        hbU hxU haU hxb.symm hne.symm hxa htbb.symm htbx.symm htba.symm).trans
        (drop4_ge_phi4 D W U b)
    have hb_or_a : b ∈ outReach D W U a := mem_outReach_iff.mpr ⟨hbU, hab_in⟩
    have hda11 : 11 ≤ drop4 D W U a := by
      by_cases hbRa : b ∈ reachSet D W a
      · exact (by have := (phi4_ge_twelve_of_three_U (self_mem_reachSet haW) hxRa hbRa
          haU hxU hbU hxa.symm hne hxb).trans (drop4_ge_phi4 D W U a); omega)
      · have h8 := phi4_ge_eight_of_two_U (self_mem_reachSet haW) hxRa haU hxU hxa.symm
        have := drop4_ge_phi4_add_three hb_or_a hbRa
        omega
    by_cases hR3x : 3 ≤ (reachSet D W x).card
    · have hex : ∃ w ∈ reachSet D W x, w ≠ x ∧ w ≠ a := by
        have hlt : ({x, a} : Finset V).card < (reachSet D W x).card := by
          rw [Finset.card_pair hxa]; omega
        obtain ⟨w, hwR, hwnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwnot
        exact ⟨w, hwR, hwnot.1, hwnot.2⟩
      obtain ⟨w, hwR, hwx, hwa⟩ := hex
      have hdx12 : 12 ≤ drop4 D W U x := by
        have h9 := phi4_ge_nine_of_two_U_one (self_mem_reachSet hxW) haR hwR hxU haU
          hxa hwx.symm hwa.symm
        have := drop4_ge_phi4_add_three hb_or_x hb_notR
        omega
      exact ⟨charSum_triple_le_one hdx12 hda11 (by omega) charSum_12_11_13_le_one,
        charSum_triple_le_one hdx12 hdb13 (by omega) charSum_12_13_11_le_one⟩
    · -- `R(x) = {x, a}`, so `y = a`, and `a` has an out-neighbor `w ≠ x` on `a ~> b`.
      have hR_eq : reachSet D W x = {x, a} := by
        have hpair : ({x, a} : Finset V) ⊆ reachSet D W x := by
          intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact self_mem_reachSet hxW
          · rw [Finset.mem_singleton.mp hv]; exact haR
        exact (Finset.eq_of_subset_of_card_le hpair (by rw [Finset.card_pair hxa]; omega)).symm
      have hya : y = a := by
        have hyR := outNbrs_subset_reachSet D W x hy_out
        rw [hR_eq, Finset.mem_insert, Finset.mem_singleton] at hyR
        exact hyR.resolve_left (fun h ↦ not_mem_outNbrs_self W x (h ▸ hy_out))
      have hex_wa : ∃ w ∈ outNbrs D W a, w ≠ x := by
        obtain ⟨_, hpath⟩ := mem_inReach_iff.mp hab_in
        have hkey : ∀ u, ReachesIn D (W \ outNbrs D W b) u b → u ∈ ({x, a} : Finset V) →
            ∃ w ∈ outNbrs D W a, w ≠ x := by
          intro u hp
          induction hp using Relation.ReflTransGen.head_induction_on with
          | refl => intro hb_xy; exact (hb_notR (hR_eq ▸ hb_xy)).elim
          | @head u v hstep _ ih =>
            intro hu_xy
            have hvW := (Finset.mem_sdiff.mp hstep.2.1).1
            by_cases hv_xy : v ∈ ({x, a} : Finset V)
            · exact ih hv_xy
            · rcases Finset.mem_insert.mp hu_xy with rfl | hua
              · exact (hv_xy (hR_eq ▸ outNbrs_subset_reachSet D W u
                  (mem_outNbrs_iff.mpr ⟨hvW, hstep.2.2⟩))).elim
              · rw [Finset.mem_singleton.mp hua] at hstep
                exact ⟨v, mem_outNbrs_iff.mpr ⟨hvW, hstep.2.2⟩, fun h ↦ hv_xy (by simp [h])⟩
        exact hkey a hpath (by simp)
      obtain ⟨w, hw_oa, hwx⟩ := hex_wa
      have hwa : w ≠ a := fun h ↦ not_mem_outNbrs_self W a (h ▸ hw_oa)
      have hda12 : 12 ≤ drop4 D W U a := by
        by_cases hbRa : b ∈ reachSet D W a
        · exact (phi4_ge_twelve_of_three_U (self_mem_reachSet haW) hxRa hbRa haU hxU hbU
            hxa.symm hne hxb).trans (drop4_ge_phi4 D W U a)
        · have h9 := phi4_ge_nine_of_two_U_one (self_mem_reachSet haW) hxRa
            (outNbrs_subset_reachSet D W a hw_oa) haU hxU hxa.symm hwa.symm hwx.symm
          have := drop4_ge_phi4_add_three hb_or_a hbRa
          omega
      exact ⟨charSum_triple_le_one hdx11 hda12 (by omega) charSum_11_12_13_le_one,
        charSum_triple_le_one hdx11 hdb13 (by omega) charSum_11_13_12_le_one⟩
  · by_cases hba_in : b ∈ inReach D W a
    · -- Subcase II.1(ii): `b ∈ R⁻(a)` (so `a ∈ R⁺(b)` and `y ≠ a` else `a ∈ R⁻(b)`!).
      have hya : y ≠ a := fun h ↦ hab_in (h ▸ hy_inb)
      have hyx : y ≠ x := fun h ↦ not_mem_outNbrs_self W x (h ▸ hy_out)
      have hdx12 : 12 ≤ drop4 D W U x := by
        have h9 := phi4_ge_nine_of_two_U_one (self_mem_reachSet hxW) haR
          (outNbrs_subset_reachSet D W x hy_out) hxU haU hxa hyx.symm hya.symm
        have := drop4_ge_phi4_add_three hb_or_x hb_notR
        omega
      have hda12 : 12 ≤ drop4 D W U a :=
        (phi4_ge_twelve_of_three_U (self_mem_reachSet haW) hxRa
          (inReach_subset_reachSet D W a hba_in) haU hxU hbU hxa.symm hne hxb).trans
          (drop4_ge_phi4 D W U a)
      have ha_or_b : a ∈ outReach D W U b := mem_outReach_iff.mpr ⟨haU, hba_in⟩
      have hdb12 : 12 ≤ drop4 D W U b := by
        by_cases haRb : a ∈ reachSet D W b
        · exact (phi4_ge_twelve_of_three_U (self_mem_reachSet hbW) hxRb haRb hbU hxU haU
            hxb.symm hne.symm hxa).trans (drop4_ge_phi4 D W U b)
        · obtain ⟨tb, htb_out⟩ := hnss.out_nonempty b hbW
          have htbb : tb ≠ b := fun h ↦ not_mem_outNbrs_self W b (h ▸ htb_out)
          have htbx : tb ≠ x := fun h ↦ hx_not_ob (h ▸ htb_out)
          have h9 := phi4_ge_nine_of_two_U_one (self_mem_reachSet hbW) hxRb
            (outNbrs_subset_reachSet D W b htb_out) hbU hxU hxb.symm htbb.symm htbx.symm
          have := drop4_ge_phi4_add_three ha_or_b haRb
          omega
      exact ⟨charSum_triple_le_one hdx12 hda12 (by omega) charSum_12_12_12_le_one,
        charSum_triple_le_one hdx12 hdb12 (by omega) charSum_12_12_12_le_one⟩
    · -- Subcase II.2: `a ∉ R⁻(b)` and `b ∉ R⁻(a)`.
      have hya : y ≠ a := fun h ↦ hab_in (h ▸ hy_inb)
      have hyb : y ≠ b := fun h ↦ hba_in (h ▸ hy_ina)
      have hyx : y ≠ x := fun h ↦ not_mem_outNbrs_self W x (h ▸ hy_out)
      have hdx12 : 12 ≤ drop4 D W U x := by
        have h9 := phi4_ge_nine_of_two_U_one (self_mem_reachSet hxW) haR
          (outNbrs_subset_reachSet D W x hy_out) hxU haU hxa hyx.symm hya.symm
        have := drop4_ge_phi4_add_three hb_or_x hb_notR
        omega
      by_cases ha_ob : a ∈ outNbrs D W b
      · by_cases hb_oa : b ∈ outNbrs D W a
        · have hda12 : 12 ≤ drop4 D W U a :=
            (phi4_ge_twelve_of_three_U (self_mem_reachSet haW) hxRa
              (outNbrs_subset_reachSet D W a hb_oa) haU hxU hbU hxa.symm hne hxb).trans
              (drop4_ge_phi4 D W U a)
          have hdb12 : 12 ≤ drop4 D W U b :=
            (phi4_ge_twelve_of_three_U (self_mem_reachSet hbW) hxRb
              (outNbrs_subset_reachSet D W b ha_ob) hbU hxU haU hxb.symm hne.symm hxa).trans
              (drop4_ge_phi4 D W U b)
          exact ⟨charSum_triple_le_one hdx12 hda12 (by omega) charSum_12_12_12_le_one,
            charSum_triple_le_one hdx12 hdb12 (by omega) charSum_12_12_12_le_one⟩
        · exfalso
          exact hba_in (mem_inReach_iff.mpr ⟨haW, reachesIn_single
            (Finset.mem_sdiff.mpr ⟨hbW, hb_oa⟩)
            (Finset.mem_sdiff.mpr ⟨haW, not_mem_outNbrs_self W a⟩)
            (mem_outNbrs_iff.mp ha_ob).2⟩)
      · have hb_not_oa : b ∉ outNbrs D W a := fun hboa ↦
          hab_in (mem_inReach_iff.mpr ⟨hbW, reachesIn_single
            (Finset.mem_sdiff.mpr ⟨haW, ha_ob⟩)
            (Finset.mem_sdiff.mpr ⟨hbW, not_mem_outNbrs_self W b⟩)
            (mem_outNbrs_iff.mp hboa).2⟩)
        -- Neither `a` nor `b` is in `R ∪ R⁺` of the other!
        have ha_ns : 1 ≤ (({a} ∩ U) \ (reachSet D W b ∪ outReach D W U b)).card := by
          refine Finset.card_pos.mpr ⟨a, Finset.mem_sdiff.mpr
            ⟨Finset.mem_inter.mpr ⟨Finset.mem_singleton_self a, haU⟩, ?_⟩⟩
          rw [Finset.mem_union]
          rintro (h | h)
          · exact (mem_reachSet_iff.mp h).elim ha_ob hab_in
          · exact hba_in (mem_outReach_iff.mp h).2
        have hb_ns : 1 ≤ (({b} ∩ U) \ (reachSet D W a ∪ outReach D W U a)).card := by
          refine Finset.card_pos.mpr ⟨b, Finset.mem_sdiff.mpr
            ⟨Finset.mem_inter.mpr ⟨Finset.mem_singleton_self b, hbU⟩, ?_⟩⟩
          rw [Finset.mem_union]
          rintro (h | h)
          · exact (mem_reachSet_iff.mp h).elim hb_not_oa hba_in
          · exact hab_in (mem_outReach_iff.mp h).2
        -- Prove `drop4 b ≥ 10` and `drop4 a ≥ 10`!
        obtain ⟨tb, htb_out⟩ := hnss.out_nonempty b hbW
        have htbb : tb ≠ b := fun h ↦ not_mem_outNbrs_self W b (h ▸ htb_out)
        have htbx : tb ≠ x := fun h ↦ hx_not_ob (h ▸ htb_out)
        have htby : tb ≠ y := fun h ↦
          Finset.disjoint_left.mp (inReach_disjoint_outNbrs W b) hy_inb (h ▸ htb_out)
        have hdb10 : 10 ≤ drop4 D W U b :=
          (phi4_ge_ten_of_two_U_two (self_mem_reachSet hbW) hxRb
            (inReach_subset_reachSet D W b hy_inb) (outNbrs_subset_reachSet D W b htb_out)
            hbU hxU hxb.symm hyb.symm htbb.symm hyx.symm htbx.symm htby.symm).trans
            (drop4_ge_phi4 D W U b)
        have hda10 : 10 ≤ drop4 D W U a := by
          have hex_ta : ∃ ta ∈ outNbrs D W a, ta ≠ x := by
            by_contra hno; push Not at hno
            obtain ⟨t₀, ht₀⟩ := hnss.out_nonempty a haW
            have hx_oa : x ∈ outNbrs D W a := (hno t₀ ht₀) ▸ ht₀
            exact hab_in (mem_inReach_iff.mpr ⟨hbW,
              reachesIn_trans (reachesIn_single (Finset.mem_sdiff.mpr ⟨haW, ha_ob⟩)
                (Finset.mem_sdiff.mpr ⟨hxW, hx_not_ob⟩) (mem_outNbrs_iff.mp hx_oa).2)
                (mem_inReach_iff.mp hx_inb).2⟩)
          obtain ⟨ta, hta_out, htax⟩ := hex_ta
          have htaa : ta ≠ a := fun h ↦ not_mem_outNbrs_self W a (h ▸ hta_out)
          have htay : ta ≠ y := fun h ↦
            Finset.disjoint_left.mp (inReach_disjoint_outNbrs W a) hy_ina (h ▸ hta_out)
          exact (phi4_ge_ten_of_two_U_two (self_mem_reachSet haW) hxRa
            (inReach_subset_reachSet D W a hy_ina) (outNbrs_subset_reachSet D W a hta_out)
            haU hxU hxa.symm hya.symm htaa.symm hyx.symm htax.symm htay.symm).trans
            (drop4_ge_phi4 D W U a)
        -- Key step: prove `drop4 x ≥ 13` using `hy_pref`!
        have hdx13 : 13 ≤ drop4 D W U x := by
          by_cases hyU : y ∈ U
          · have h12phi := phi4_ge_twelve_of_three_U (self_mem_reachSet hxW) haR
              (outNbrs_subset_reachSet D W x hy_out) hxU haU hyU hxa hyx.symm hya.symm
            have := drop4_ge_phi4_add_three hb_or_x hb_notR
            omega
          · -- Since `y ∉ U`, `hy_pref` implies `survivingSet D W U x ∩ U = ∅`!
            -- Suppose for contradiction `reachSet D W x = {x, a, y}`:
            by_cases hR4 : 4 ≤ (reachSet D W x).card
            · have hlt : ({x, a, y} : Finset V).card < (reachSet D W x).card := by
                have h3 : ({x, a, y} : Finset V).card = 3 := by
                  rw [Finset.card_insert_of_notMem, Finset.card_pair hya.symm]
                  simp [hxa, hyx.symm]
                omega
              obtain ⟨w, hwR, hwnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwnot
              have h10 := phi4_ge_ten_of_two_U_two (self_mem_reachSet hxW) haR
                (outNbrs_subset_reachSet D W x hy_out) hwR hxU haU
                hxa hyx.symm (Ne.symm hwnot.1) hya.symm (Ne.symm hwnot.2.1) (Ne.symm hwnot.2.2)
              have := drop4_ge_phi4_add_three hb_or_x hb_notR
              omega
            · exfalso
              have h3sub : ({x, a, y} : Finset V) ⊆ reachSet D W x := by
                intro v hv
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl | rfl
                · exact self_mem_reachSet hxW
                · exact haR
                · exact outNbrs_subset_reachSet D W x hy_out
              have hR_eq : reachSet D W x = {x, a, y} := by
                have h3 : ({x, a, y} : Finset V).card = 3 := by
                  rw [Finset.card_insert_of_notMem, Finset.card_pair hya.symm]
                  simp [hxa, hyx.symm]
                exact (Finset.eq_of_subset_of_card_le h3sub (by omega)).symm
              -- Show `a ∈ outNbrs D W x` (else `a → x`, contradicting `a ∉ R⁻(b)`).
              have ha_out_x : a ∈ outNbrs D W x := by
                rcases mem_reachSet_iff.mp haR with h | ha_in_x
                · exact h
                · obtain ⟨_, hp⟩ := mem_inReach_iff.mp ha_in_x
                  obtain ⟨w', hw'_mem, hadj_aw', hp_w'x⟩ := exists_step_of_reachesIn_ne hp hxa.symm
                  have hw'_in_x : w' ∈ inReach D W x := mem_inReach_iff.mpr ⟨hxW, hp_w'x⟩
                  have hw'_R : w' ∈ reachSet D W x := inReach_subset_reachSet D W x hw'_in_x
                  rw [hR_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hw'_R
                  have hw'_eq_x : w' = x := by
                    rcases hw'_R with rfl | rfl | rfl
                    · rfl
                    · exact (irrefl w' hadj_aw').elim
                    · exact ((Finset.mem_sdiff.mp hw'_mem).2 hy_out).elim
                  subst hw'_eq_x
                  exact (hab_in (mem_inReach_iff.mpr ⟨hbW,
                    reachesIn_trans (reachesIn_single (Finset.mem_sdiff.mpr ⟨haW, ha_ob⟩)
                      (Finset.mem_sdiff.mpr ⟨hxW, hx_not_ob⟩) hadj_aw')
                      (mem_inReach_iff.mp hx_inb).2⟩)).elim
              -- Show `nbrs D W x ∩ U = {a}` (card = 1), so by `hmax`, `inNbrs D W a ∩ U = {x}`!
              have hnbr_x : nbrs D W x ∩ U = {a} := by
                ext v
                simp only [Finset.mem_inter, Finset.mem_singleton]
                constructor
                · rintro ⟨hv_n, hvU⟩
                  have hvR := closedNbrs_subset_reachSet hxW (mem_closedNbrs_iff.mpr (Or.inr hv_n))
                  rw [hR_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hvR
                  rcases hvR with rfl | rfl | rfl
                  · rcases (mem_nbrs_iff.mp hv_n).2 with h | h <;> exact (irrefl v h).elim
                  · rfl
                  · exact (hyU hvU).elim
                · rintro rfl
                  exact ⟨mem_nbrs_iff.mpr ⟨haW, Or.inl (mem_outNbrs_iff.mp ha_out_x).2⟩, haU⟩
              have ha_deg : (nbrs D W a ∩ U).card ≤ 1 := by
                have := hmax a haU
                rw [hnbr_x, Finset.card_singleton] at this
                exact this
              have hx_in_a : x ∈ inNbrs D W a ∩ U := Finset.mem_inter.mpr
                ⟨mem_inNbrs_iff.mpr ⟨hxW, (mem_outNbrs_iff.mp ha_out_x).2⟩, hxU⟩
              have hin_a_sub : inNbrs D W a ∩ U ⊆ nbrs D W a ∩ U :=
                Finset.inter_subset_inter_right fun v hv ↦
                  mem_nbrs_iff.mpr ⟨(mem_inNbrs_iff.mp hv).1, Or.inr (mem_inNbrs_iff.mp hv).2⟩
              have hin_a_eq : inNbrs D W a ∩ U = {x} := by
                have hcard1 : (inNbrs D W a ∩ U).card ≤ 1 :=
                  (Finset.card_le_card hin_a_sub).trans ha_deg
                exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hx_in_a)
                  (by rw [Finset.card_singleton]; exact hcard1)).symm
              have ha_S : a ∈ survivingSet D W U x ∩ U :=
                Finset.mem_inter.mpr ⟨mem_survivingSet_iff.mpr ⟨ha_out_x, hin_a_eq⟩, haU⟩
              exact hyU (hy_pref ⟨a, ha_S⟩)
        exact ⟨charSum_triple_le_one hdx13 hda10 (by omega) charSum_13_10_13_le_one,
          charSum_triple_le_one hdx13 hdb10 (by omega) charSum_13_10_13_le_one⟩

/-- Complete branching-vector bound for Subroutine 3 (preferring `y ∈ 𝒮ₓ ∩ U` when nonempty):
for every `B = pruneDominated D W L`, `B.length ≤ 2` and the exact list of potential drops has
`charSum ≤ 1` at `branchBase4`. -/
theorem sub3_charSum_le_one [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj]
    [DecidableRel D.Adj] {W U : Finset V} {x y : V} {L : List V}
    (hU : U ⊆ W) (hnss : NoSourceSink D W) (hsub1 : Sub1Done D W U)
    (hmax : ∀ v ∈ U, (nbrs D W v ∩ U).card ≤ (nbrs D W x ∩ U).card)
    (hxU : x ∈ U) (hdeg : 1 ≤ (nbrs D W x ∩ U).card)
    (hyS : y ∈ survivingSet D W U x)
    (hy_pref : (survivingSet D W U x ∩ U).Nonempty → y ∈ U)
    (hL_nd : L.Nodup) (hL : ∀ v, v ∈ L ↔ v ∈ outReach D W U y) :
    let B := pruneDominated D W L
    let drops := drop4 D W U x :: (List.finRange B.length).map fun i ↦
      drop4 D W U B[i] +
        3 * (((B.take i.val).toFinset ∩ U) \ (reachSet D W B[i] ∪ outReach D W U B[i])).card
    B.length ≤ 2 ∧ (∀ d ∈ drops, 1 ≤ d) ∧ charSum drops branchBase4 ≤ 1 := by
  intro B drops
  have hxW := hU hxU
  have hy_out : y ∈ outNbrs D W x := (mem_survivingSet_iff.mp hyS).1
  have hadj_xy := (mem_outNbrs_iff.mp hy_out).2
  have hB_nd : B.Nodup := pruneDominated_nodup D W L hL_nd
  have hB_sub_or : ∀ s ∈ B, s ∈ outReach D W U y := fun s hs ↦
    (hL s).mp (pruneDominated_subset D W L s hs)
  have hB_sub_C : B.toFinset ⊆ candSinkSet D W U x := fun s hs ↦
    mem_candSinkSet_iff.mpr ⟨y, hy_out, hB_sub_or s (List.mem_toFinset.mp hs)⟩
  have hC_le2 : (candSinkSet D W U x).card ≤ 2 :=
    card_candSinkSet_le_two_of_undecided_nbr hU hnss hsub1 hxU hdeg
  have hB_le2 : B.length ≤ 2 := by
    rw [← List.toFinset_card_of_nodup hB_nd]
    exact (Finset.card_le_card hB_sub_C).trans hC_le2
  have hdx8 : 8 ≤ drop4 D W U x := by
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (nbrs D W x ∩ U).card)
    have hu_n := (Finset.mem_inter.mp hu).1
    have huU := (Finset.mem_inter.mp hu).2
    have hxu : x ≠ u := by
      intro h; subst h; rcases (mem_nbrs_iff.mp hu_n).2 with h | h <;> exact irrefl x h
    exact (phi4_ge_eight_of_two_U (self_mem_reachSet hxW)
      (closedNbrs_subset_reachSet hxW (mem_closedNbrs_iff.mpr (Or.inr hu_n))) hxU huU hxu).trans
      (drop4_ge_phi4 D W U x)
  have hall_pos : ∀ d ∈ drops, 1 ≤ d := by
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd'
    · omega
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd'
      have hiU : B[i] ∈ U := (mem_outReach_iff.mp (hB_sub_or B[i] (List.getElem_mem _))).1
      have := five_le_drop4_of_noSourceSink hU hnss hiU
      omega
  refine ⟨hB_le2, hall_pos, ?_⟩
  have hB_inc : ∀ s₁ ∈ B, ∀ s₂ ∈ B, s₁ ≠ s₂ → ¬ outNbrs D W s₁ ⊆ outNbrs D W s₂ :=
    pruneDominated_incomparable D W L hL_nd
  suffices hgen : ∀ (B' : List V), B'.Nodup → (∀ s ∈ B', s ∈ outReach D W U y) →
      (∀ s₁ ∈ B', ∀ s₂ ∈ B', s₁ ≠ s₂ → ¬ outNbrs D W s₁ ⊆ outNbrs D W s₂) →
      B'.length ≤ 2 →
      charSum (drop4 D W U x :: (List.finRange B'.length).map fun i ↦
        drop4 D W U B'[i] +
          3 * (((B'.take i.val).toFinset ∩ U) \
            (reachSet D W B'[i] ∪ outReach D W U B'[i])).card) branchBase4 ≤ 1 by
    exact hgen B hB_nd hB_sub_or hB_inc hB_le2
  intro B' hB'_nd hB'_sub_or hB'_inc hB'_le2
  match B' with
  | [] =>
    exact charSum_singleton_le_one (by omega : 1 ≤ drop4 D W U x)
  | [s] =>
    have hs_or : s ∈ outReach D W U y := hB'_sub_or s List.mem_cons_self
    obtain ⟨hsU, hy_ins⟩ := mem_outReach_iff.mp hs_or
    have hxs : x ≠ s := fun h ↦
      Finset.disjoint_left.mp (inReach_disjoint_outNbrs W x) (h ▸ hy_ins) hy_out
    have hds8 : 8 ≤ drop4 D W U s :=
      (phi4_ge_eight_of_two_U (self_mem_reachSet (hU hsU))
        (mem_reachSet_of_adj_inReach hxW hadj_xy hy_ins) hsU hxU hxs.symm).trans
        (drop4_ge_phi4 D W U s)
    simpa [List.finRange_succ] using charSum_pair_le_one hdx8 hds8 charSum_8_8_le_one
  | [s₁, s₂] =>
    have hs₁_B : s₁ ∈ ([s₁, s₂] : List V) := List.mem_cons_self
    have hs₂_B : s₂ ∈ ([s₁, s₂] : List V) := List.mem_cons_of_mem _ List.mem_cons_self
    have hs₁_or : s₁ ∈ outReach D W U y := hB'_sub_or s₁ hs₁_B
    have hs₂_or : s₂ ∈ outReach D W U y := hB'_sub_or s₂ hs₂_B
    have hne : s₁ ≠ s₂ := by
      rw [List.nodup_cons] at hB'_nd
      exact fun h ↦ hB'_nd.1 (h ▸ List.mem_cons_self)
    have hinc₁₂ : ¬ outNbrs D W s₁ ⊆ outNbrs D W s₂ := hB'_inc s₁ hs₁_B s₂ hs₂_B hne
    have hinc₂₁ : ¬ outNbrs D W s₂ ⊆ outNbrs D W s₁ := hB'_inc s₂ hs₂_B s₁ hs₁_B hne.symm
    have hdrops_eq : (drop4 D W U x :: (List.finRange ([s₁, s₂] : List V).length).map fun i ↦
        drop4 D W U [s₁, s₂][i] +
          3 * (((([s₁, s₂] : List V).take i.val).toFinset ∩ U) \
            (reachSet D W [s₁, s₂][i] ∪ outReach D W U [s₁, s₂][i])).card) =
        [drop4 D W U x, drop4 D W U s₁,
          drop4 D W U s₂ +
            3 * (({s₁} ∩ U) \ (reachSet D W s₂ ∪ outReach D W U s₂)).card] := by
      simp [List.finRange_succ]
    rw [hdrops_eq]
    by_cases h1R : s₁ ∈ reachSet D W x
    · by_cases h2R : s₂ ∈ reachSet D W x
      · exact sub3_pair_both_in_R hU hnss hxU hy_out hs₁_or hs₂_or hne hinc₁₂ hinc₂₁ h1R h2R
      · exact (sub3_pair_one_in_R hU hnss hmax hxU hyS hy_pref hs₁_or hs₂_or hne hinc₁₂ hinc₂₁
          h1R h2R).1
    · by_cases h2R : s₂ ∈ reachSet D W x
      · exact (sub3_pair_one_in_R hU hnss hmax hxU hyS hy_pref hs₂_or hs₁_or hne.symm hinc₂₁ hinc₁₂
          h2R h1R).2
      · -- Both `s₁, s₂ ∉ R(x)` is impossible because `1 ≤ |N(x) ∩ U|` and `Sub1Done`!
        exfalso
        have hs₁_C : s₁ ∈ candSinkSet D W U x := mem_candSinkSet_iff.mpr ⟨y, hy_out, hs₁_or⟩
        have hs₂_C : s₂ ∈ candSinkSet D W U x := mem_candSinkSet_iff.mpr ⟨y, hy_out, hs₂_or⟩
        have hs₁_or_x : s₁ ∈ outReach D W U x := by
          rcases Finset.mem_union.mp (candSinkSet_subset_inNbrs_union_outReach hxW hs₁_C) with h | h
          · exact (h1R (inNbrs_subset_reachSet hxW h)).elim
          · exact h
        have hs₂_or_x : s₂ ∈ outReach D W U x := by
          rcases Finset.mem_union.mp (candSinkSet_subset_inNbrs_union_outReach hxW hs₂_C) with h | h
          · exact (h2R (inNbrs_subset_reachSet hxW h)).elim
          · exact h
        have hdrop_lt : drop4 D W U x < 15 := hsub1 x hxU
        have h6 := drop4_ge_phi4_add_six hs₁_or_x h1R hs₂_or_x h2R hne
        by_cases hR3 : 3 ≤ (reachSet D W x).card
        · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (nbrs D W x ∩ U).card)
          have hu_n := (Finset.mem_inter.mp hu).1
          have huU := (Finset.mem_inter.mp hu).2
          have hxu : x ≠ u := by
            intro h; subst h; rcases (mem_nbrs_iff.mp hu_n).2 with h | h <;> exact irrefl x h
          have huR : u ∈ reachSet D W x :=
            closedNbrs_subset_reachSet hxW (mem_closedNbrs_iff.mpr (Or.inr hu_n))
          have hlt : ({x, u} : Finset V).card < (reachSet D W x).card := by
            rw [Finset.card_pair hxu]; omega
          obtain ⟨w, hwR, hwnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwnot
          have h9 := phi4_ge_nine_of_two_U_one (self_mem_reachSet hxW) huR hwR hxU huU
            hxu (Ne.symm hwnot.1) (Ne.symm hwnot.2)
          omega
        · -- `|R(x)| = 2` forces `R(x) = {x, y}` with `y ∈ U`, giving `{y, s₁, s₂} ⊆ 𝒞ₓ`.
          obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (nbrs D W x ∩ U).card)
          have hu_n := (Finset.mem_inter.mp hu).1
          have huU := (Finset.mem_inter.mp hu).2
          have hxu : x ≠ u := by
            intro h; subst h; rcases (mem_nbrs_iff.mp hu_n).2 with h | h <;> exact irrefl x h
          have huR : u ∈ reachSet D W x :=
            closedNbrs_subset_reachSet hxW (mem_closedNbrs_iff.mpr (Or.inr hu_n))
          have hR_eq : reachSet D W x = {x, u} := by
            have hpair : ({x, u} : Finset V) ⊆ reachSet D W x := by
              intro v hv
              rcases Finset.mem_insert.mp hv with rfl | hv
              · exact self_mem_reachSet hxW
              · rw [Finset.mem_singleton.mp hv]; exact huR
            exact (Finset.eq_of_subset_of_card_le hpair (by rw [Finset.card_pair hxu]; omega)).symm
          have hyu : y = u := by
            have hyR := outNbrs_subset_reachSet D W x hy_out
            rw [hR_eq, Finset.mem_insert, Finset.mem_singleton] at hyR
            exact hyR.resolve_left (fun h ↦ not_mem_outNbrs_self W x (h ▸ hy_out))
          subst hyu
          have hy_C : y ∈ candSinkSet D W U x := mem_candSinkSet_iff.mpr
            ⟨y, hy_out, mem_outReach_iff.mpr ⟨huU, self_mem_inReach (hU huU)⟩⟩
          have hy_ne1 : y ≠ s₁ := fun h ↦ h1R (h ▸ huR)
          have hy_ne2 : y ≠ s₂ := fun h ↦ h2R (h ▸ huR)
          have h3sub : ({y, s₁, s₂} : Finset V) ⊆ candSinkSet D W U x := by
            intro v hv
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl
            · exact hy_C
            · exact hs₁_C
            · exact hs₂_C
          have h3 : 3 ≤ (candSinkSet D W U x).card := by
            have hcard3 : ({y, s₁, s₂} : Finset V).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_pair hne]
              simp [hy_ne1, hy_ne2]
            exact hcard3 ▸ Finset.card_le_card h3sub
          omega
  | _ :: _ :: _ :: _ =>
    simp at hB'_le2

/-! ### Subroutine 4 branching bounds -/

/-- Subroutine 4 branching bound: when `R⁺(y) = ∅` we drop at least `5`, and when `s ∈ R⁺(y)` we
drop at least `[8, 10]` (`(2.0, 2.5)`), giving `charSum ≤ 1` at `branchBase4`. -/
theorem sub4_charSum_le_one [DecidableEq V] {D : Digraph V} [Std.Irrefl D.Adj]
    [DecidableRel D.Adj] {W U : Finset V} {x y s : V}
    (hU : U ⊆ W) (hnss : NoSourceSink D W)
    (hind : ∀ v ∈ U, Disjoint (nbrs D W v) U)
    (hxU : x ∈ U) (hyS : y ∈ survivingSet D W U x) (hs_or : s ∈ outReach D W U y) :
    8 ≤ drop4 D W U x ∧ 10 ≤ drop4 D W U s ∧
      charSum [drop4 D W U x, drop4 D W U s] branchBase4 ≤ 1 := by
  have hxW := hU hxU
  have hy_out : y ∈ outNbrs D W x := (mem_survivingSet_iff.mp hyS).1
  have hadj_xy := (mem_outNbrs_iff.mp hy_out).2
  obtain ⟨hsU, hy_ins⟩ := mem_outReach_iff.mp hs_or
  have hsW := hU hsU
  have hxs : x ≠ s := fun h ↦
    Finset.disjoint_left.mp (inReach_disjoint_outNbrs W x) (h ▸ hy_ins) hy_out
  have hy_notU : y ∉ U := fun hyU ↦
    Finset.disjoint_left.mp (hind x hxU)
      (mem_nbrs_iff.mpr ⟨(mem_outNbrs_iff.mp hy_out).1, Or.inl hadj_xy⟩) hyU
  have hyx : y ≠ x := fun h ↦ hy_notU (h ▸ hxU)
  have hys : y ≠ s := fun h ↦ hy_notU (h ▸ hsU)
  have hx_not_os : x ∉ outNbrs D W s := fun h ↦
    Finset.disjoint_left.mp (hind s hsU)
      (mem_nbrs_iff.mpr ⟨hxW, Or.inl (mem_outNbrs_iff.mp h).2⟩) hxU
  have hx_ins : x ∈ inReach D W s := by
    obtain ⟨_, hpath⟩ := mem_inReach_iff.mp hy_ins
    have hy_mem : y ∈ W \ outNbrs D W s :=
      reachesIn_mem_left (Finset.mem_sdiff.mpr ⟨hsW, not_mem_outNbrs_self W s⟩) hpath
    exact mem_inReach_iff.mpr ⟨hsW,
      reachesIn_trans (reachesIn_single (Finset.mem_sdiff.mpr ⟨hxW, hx_not_os⟩) hy_mem hadj_xy)
        hpath⟩
  have hdx8 : 8 ≤ drop4 D W U x := by
    by_cases hsRx : s ∈ reachSet D W x
    · exact (phi4_ge_eight_of_two_U (self_mem_reachSet hxW) hsRx hxU hsU hxs).trans
        (drop4_ge_phi4 D W U x)
    · have h5 := phi4_ge_five_of_mem_U_and_other (self_mem_reachSet hxW)
        (outNbrs_subset_reachSet D W x hy_out) hxU hyx.symm
      have := drop4_ge_phi4_add_three (mem_outReach_iff.mpr ⟨hsU, hx_ins⟩) hsRx
      omega
  obtain ⟨t, ht_out⟩ := hnss.out_nonempty s hsW
  have hts : t ≠ s := fun h ↦ not_mem_outNbrs_self W s (h ▸ ht_out)
  have htx : t ≠ x := fun h ↦ hx_not_os (h ▸ ht_out)
  have hty : t ≠ y := fun h ↦
    Finset.disjoint_left.mp (inReach_disjoint_outNbrs W s) hy_ins (h ▸ ht_out)
  have hds10 : 10 ≤ drop4 D W U s :=
    (phi4_ge_ten_of_two_U_two (self_mem_reachSet hsW) (inReach_subset_reachSet D W s hx_ins)
      (inReach_subset_reachSet D W s hy_ins) (outNbrs_subset_reachSet D W s ht_out)
      hsU hxU hxs.symm hys.symm hts.symm hyx.symm htx.symm hty.symm).trans
      (drop4_ge_phi4 D W U s)
  exact ⟨hdx8, hds10, charSum_pair_le_one hdx8 hds10 charSum_8_10_le_one⟩

/-- Any `NoSourceSink` sub-instance `(W', U')` of `(W, U)` drops `phi4` by at least `4` whenever
`U` contains a sink `z` of `D[W]` (applied after `updateSink` in Subroutine 2 when `|𝒞ₓ| = 3`). -/
theorem phi4_le_sub_four_of_sink_in_U [DecidableEq V] {D : Digraph V} [DecidableRel D.Adj]
    {W U W' U' : Finset V} {z : V}
    (hU : U ⊆ W) (hW' : W' ⊆ W) (hU' : U' ⊆ U ∩ W') (hnss : NoSourceSink D W')
    (hzU : z ∈ U) (hz_sink : outNbrs D W z = ∅) :
    phi4 W' U' + 4 ≤ phi4 W U := by
  have hz_notW' : z ∉ W' := by
    intro hzW'
    obtain ⟨v, hv⟩ := hnss.out_nonempty z hzW'
    have hvW : v ∈ outNbrs D W z :=
      mem_outNbrs_iff.mpr ⟨hW' (mem_outNbrs_iff.mp hv).1, (mem_outNbrs_iff.mp hv).2⟩
    rw [hz_sink] at hvW
    exact Finset.notMem_empty v hvW
  have hsub : W' ⊆ W.erase z := fun v hv ↦
    Finset.mem_erase.mpr ⟨fun h ↦ hz_notW' (h ▸ hv), hW' hv⟩
  have hmono : phi4 W' U' ≤ phi4 (W.erase z) U :=
    phi4_mono hsub (hU'.trans Finset.inter_subset_left)
  have hsplit : phi4 W U = phi4 (W.erase z) U + phi4Val U z := by
    rw [phi4_eq_sum, phi4_eq_sum, ← Finset.add_sum_erase W (phi4Val U) (hU hzU)]
    omega
  rw [hsplit, phi4Val_of_mem hzU]
  omega

end Papers.arxiv_2303_10866

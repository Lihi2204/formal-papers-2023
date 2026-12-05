module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishna Gopal Benerjee, Adrish Banerjee,
   "Bounds on Size of Homopolymer Free Codes", arXiv:2305.10741 (v1),
   https://arxiv.org/abs/2305.10741. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_10741/README.md.
-/

public import Papers.arxiv_2305_10741.Enumeration

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases

/-!
# Sphere-Packing and Gilbert–Varshamov Bounds on Homopolymer Free Codes

This module formalizes Sections 3.3, 3.4, and 4 of `arXiv:2305.10741v1`:
1. **Packing, covering, and ball-size inequalities**: pairwise disjointness of radius-`⌊(d - 1)/2⌋`
   closed HF balls around a `d`-HF code, covering of `hfWords n α` by radius-`(d - 1)` closed HF
   balls around an inclusion-maximal `d`-HF code, and the 4-step min/average/max ball-size chain.
2. **Sphere-packing (SP) upper bounds**: unrestricted and family-restricted upper bounds on HF code
   cardinality (`upperBound1_nat`, `upperBound1`, `upperBound2`, `upperBound3`), together with a
   counterexample (`upperBound2_literal_counterexample`) separating `maxHFCodeCardContaining` from
   `maxHFCodeCardWithMinBall`.
3. **Gilbert–Varshamov (GV) lower bounds**: unrestricted and family-restricted lower bounds
   (`lowerBound1`, `lowerBound2_of_exists_maximal`, `lowerBound2_floor_of_exists_maximal`,
   `lowerBound3_of_exists_maximal`, `lowerBound3_floor_of_exists_maximal`), paired with ternary and
   DNA counterexamples showing inclusion-maximality is needed in the constrained families.
4. **Homopolymer free DNA codes (`q = 4`)**: asymptotic rate bound `R ≤ log_4 3` with
   `0.79248 < log_4 3 < 0.79249` and `q = 4` specializations of all six SP and GV bounds.

## Main declarations
* `pairwiseDisjoint_hfBall_of_isHFCode`, `sum_hfBallCard_le_card_hfWords`,
  `sum_hfBallCard_le_of_isHFCode`, `hfWords_subset_biUnion_hfBall_of_isMaximal`,
  `card_hfWords_le_sum_hfBallCard_of_isMaximal`, `card_hfWords_le_sum_hfBallCard_maxCode`,
  `exists_mem_hfBallCard_min`, `exists_mem_hfBallCard_max`, `bound_inequality`.
* `upperBound1_nat`, `upperBound1`, `upperBound2`, `upperBound2_literal_counterexample`,
  `upperBound3`.
* `lowerBound1`, `lowerBound2_of_exists_maximal`, `lowerBound2_floor_of_exists_maximal`,
  `lowerBound2_counterexample_ternary`, `lowerBound2_counterexample_dna`,
  `lowerBound3_of_exists_maximal`, `lowerBound3_floor_of_exists_maximal`,
  `lowerBound3_counterexample_dna`.
* `logb_four_three_bounds`, `dna_rate_bound`, `dna_rate_bound_fin4`, `dna_upperBound1`,
  `dna_upperBound2`, `dna_upperBound3`, `dna_lowerBound1`, `dna_lowerBound2_of_exists_maximal`,
  `dna_lowerBound3_of_exists_maximal`.

## Source correspondence
* `Arxiv.tex` (`arXiv:2305.10741v1`):
  * Lemmas `\label{bound 1}`, `\label{bound inequality}` (lines 398–430).
  * Theorems `\label{SP Bound Theorem 1}`–`\label{SP Bound Theorem 3}` (lines 433–456).
  * Theorems `\label{GV Bound Theorem 1}`–`\label{GV Bound Theorem 3}` (lines 462–485).
  * Section `\label{Sec: HF DNA Codes}` (lines 496–527): Propositions `\label{HF sphere Bound
    DNA}`, `\label{LB Ave DNA}`.

## Formalization Notes
* **Upper Bound 2 (`\label{SP Bound Theorem 2}`,
  `README.md#formalization-notes` §3)**:
  fails under the literal `maxHFCodeCardContaining` definition of line 176
  (`upperBound2_literal_counterexample`) and holds on the intended `maxHFCodeCardWithMinBall`
  family (`upperBound2`, `dna_upperBound2`).
* **Lower Bounds 2 & 3 (`\label{GV Bound Theorem 2}`, `README.md#formalization-notes` §4)**: require
  the extremal code
  in the constrained family to be inclusion-maximal in `hfWords n α`
  (`lowerBound2_counterexample_ternary`, `lowerBound2_counterexample_dna`,
  `lowerBound3_counterexample_dna`).
-/

public section

namespace Papers.arxiv_2305_10741

open Finset Filter Function
open scoped Topology

/-! ### Helper lemmas for floor/ceiling bounds and radius-1 HF spheres -/

section Helpers

private lemma nat_le_floor_div {a b c : ℕ} (hb : 0 < b) (h : a * b ≤ c) :
    a ≤ Nat.floor ((c : ℝ) / (b : ℝ)) := by
  refine Nat.le_floor ?_; rw [le_div_iff₀ (Nat.cast_pos.mpr hb)]; exact_mod_cast h

private lemma nat_ceil_div_le {a b c : ℕ} (hb : 0 < b) (h : c ≤ a * b) :
    Nat.ceil ((c : ℝ) / (b : ℝ)) ≤ a := by
  rw [Nat.ceil_le, div_le_iff₀ (Nat.cast_pos.mpr hb)]; exact_mod_cast h

private lemma maxHFCodeCardWithMaxBall_le {n d r : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {cmax : Fin n → α} (hcmax : IsHFSeq cmax) {K : ℕ}
    (hK : ∀ C : Finset (Fin n → α),
      IsHFCode d C → cmax ∈ C → (∀ c ∈ C, hfBallCard c r ≤ hfBallCard cmax r) → C.card ≤ K) :
    maxHFCodeCardWithMaxBall n d r α cmax ≤ K := by
  obtain ⟨C, hC, hmem, hmax, hcard⟩ :=
    exists_card_eq_maxHFCodeCardWithMaxBall (d := d) (r := r) hcmax
  exact hcard ▸ hK C hC hmem hmax

private lemma card_hfSphere_one {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (c : Fin n → α) :
    (hfSphere c 1).card = ∑ j : Fin n,
      ((Finset.univ.erase (c j)).filter fun x ↦ IsHFSeq (Function.update c j x)).card := by
  classical
  let B := fun j : Fin n ↦
    ((Finset.univ.erase (c j)).filter fun x ↦ IsHFSeq (Function.update c j x)).image
      (Function.update c j)
  have hpart : hfSphere c 1 = Finset.univ.biUnion B := by
    ext w; rw [mem_hfSphere, Finset.mem_biUnion]; constructor
    · rintro ⟨hw, hdist⟩
      obtain ⟨j, hj⟩ :=
        Finset.card_eq_one.mp (hdist : (Finset.univ.filter fun i ↦ c i ≠ w i).card = 1)
      have hcj : c j ≠ w j :=
        (Finset.mem_filter.mp (by rw [hj]; simp : j ∈ Finset.univ.filter fun i ↦ c i ≠ w i)).2
      have hw_eq : Function.update c j (w j) = w := by
        ext i; by_cases hij : i = j
        · subst hij; simp
        · have : i ∉ Finset.univ.filter fun k ↦ c k ≠ w k := by rw [hj]; simp [hij]
          simp [Function.update, hij, show c i = w i by simpa using this]
      exact ⟨j, Finset.mem_univ j, Finset.mem_image.mpr ⟨w j, Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨hcj.symm, Finset.mem_univ _⟩, by rw [hw_eq]; exact hw⟩, hw_eq⟩⟩
    · rintro ⟨j, -, hw⟩; rcases Finset.mem_image.mp hw with ⟨x, hx, rfl⟩
      rw [Finset.mem_filter, Finset.mem_erase] at hx; refine ⟨hx.2, ?_⟩
      have hfilt : (Finset.univ.filter fun i : Fin n ↦ c i ≠ Function.update c j x i) = {j} := by
        ext i; by_cases hij : i = j
        · subst hij; simp [hx.1.1.symm]
        · simp [Function.update, hij]
      rw [hammingDist, hfilt, Finset.card_singleton]
  have hdisj : (Set.univ : Set (Fin n)).PairwiseDisjoint B := by
    intro j₁ _ j₂ _ hne; refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
    rcases Finset.mem_image.mp hw₁ with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp hw₂ with ⟨x₂, hx₂, heq⟩
    have hval := congrFun heq j₁
    simp only [Function.update_self, Function.update_of_ne hne] at hval
    exact (Finset.mem_erase.mp (Finset.mem_filter.mp hx₁).1).1 hval.symm
  rw [hpart, Finset.card_biUnion (hdisj.subset (Set.subset_univ _))]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.card_image_of_injective _ fun x₁ x₂ h ↦ by
    simpa using congrFun h j

private lemma hfBallCard_one {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {c : Fin n → α} (hc : IsHFSeq c) : hfBallCard c 1 = 1 + (hfSphere c 1).card := by
  rw [hfBallCard_eq_sum_card_hfSphere, Finset.sum_range_succ, Finset.sum_range_one,
    hfSphere_zero_of_isHFSeq hc, Finset.card_singleton]

private lemma isHFSeq_update_iff {n : ℕ} {α : Type*} {c : Fin n → α} (hc : IsHFSeq c)
    (j : Fin n) (x : α) : IsHFSeq (Function.update c j x) ↔
      (∀ hj0 : 0 < j.1, c ⟨j.1 - 1, by omega⟩ ≠ x) ∧
        (∀ hj1 : j.1 + 1 < n, x ≠ c ⟨j.1 + 1, hj1⟩) := by
  rw [isHFSeq_iff]; constructor
  · intro hu; refine ⟨fun hj0 ↦ ?_, fun hj1 ↦ ?_⟩
    · have hp : (⟨j.1 - 1, by omega⟩ : Fin n) ≠ j := Fin.ne_of_val_ne (by dsimp only; omega)
      have hn : (⟨(⟨j.1 - 1, by omega⟩ : Fin n).1 + 1, by dsimp only; omega⟩ : Fin n) = j :=
        Fin.ext (by dsimp only; omega)
      simpa [Function.update, hp, hn] using hu ⟨j.1 - 1, by omega⟩ (by dsimp only; omega)
    · have hnext : (⟨j.1 + 1, hj1⟩ : Fin n) ≠ j := Fin.ne_of_val_ne (by dsimp only; omega)
      simpa [Function.update, hnext] using hu j hj1
  · rintro ⟨hleft, hright⟩ i hi; by_cases hij : i = j
    · subst hij
      rw [Function.update_self, Function.update_of_ne (Fin.ne_of_val_ne (by dsimp only; omega))]
      exact hright hi
    · by_cases hnj : (⟨i.1 + 1, hi⟩ : Fin n) = j
      · have hval : i.1 + 1 = j.1 := congrArg Fin.val hnj
        have hiprev : i = ⟨j.1 - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [Function.update_of_ne hij, hnj, Function.update_self, hiprev]; exact hleft (by omega)
      · simpa [Function.update, hij, hnj] using (isHFSeq_iff.mp hc) i hi

private lemma hfSphere_one_boundary_card {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {c : Fin n → α} (hc : IsHFSeq c) {j : Fin n}
    (hj0 : j.1 = 0 ∨ j.1 + 1 = n) (hn2 : 2 ≤ n) :
    ((Finset.univ.erase (c j)).filter fun x ↦ IsHFSeq (Function.update c j x)).card =
      Fintype.card α - 2 := by
  classical
  rcases hj0 with h0 | hlast
  · have h1 : 1 < n := by omega
    have hfilt : (Finset.univ.erase (c j)).filter (fun x ↦ IsHFSeq (Function.update c j x)) =
        (Finset.univ.erase (c j)).erase (c ⟨1, h1⟩) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        isHFSeq_update_iff hc j x]
      have hnext : (⟨j.1 + 1, by omega⟩ : Fin n) = ⟨1, h1⟩ := Fin.ext (by dsimp only; omega)
      exact ⟨fun ⟨hxne, _, hr⟩ ↦ ⟨hnext ▸ hr (by omega), hxne⟩,
        fun ⟨hne1, hxne⟩ ↦ ⟨hxne, fun h ↦ absurd h (by omega), fun _ ↦ hnext.symm ▸ hne1⟩⟩
    rw [hfilt, Finset.card_erase_of_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Nat.sub_sub]
    have hj_eq : j = ⟨0, by omega⟩ := Fin.ext h0
    exact Finset.mem_erase.mpr ⟨by simpa [hj_eq] using (hc.ne_succ h1).symm, Finset.mem_univ _⟩
  · have hfilt : (Finset.univ.erase (c j)).filter (fun x ↦ IsHFSeq (Function.update c j x)) =
        (Finset.univ.erase (c j)).erase (c ⟨j.1 - 1, by omega⟩) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        isHFSeq_update_iff hc j x]
      exact ⟨fun ⟨hxne, hl, _⟩ ↦ ⟨(hl (by omega)).symm, hxne⟩,
        fun ⟨hxne, hxj⟩ ↦ ⟨hxj, fun _ ↦ hxne.symm, fun h ↦ absurd h (by omega)⟩⟩
    rw [hfilt, Finset.card_erase_of_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Nat.sub_sub]
    have hsucc : j.1 - 1 + 1 < n := by omega
    have hj' : (⟨j.1 - 1 + 1, hsucc⟩ : Fin n) = j := Fin.ext (by dsimp only; omega)
    exact Finset.mem_erase.mpr ⟨by simpa [hj'] using hc.ne_succ hsucc, Finset.mem_univ _⟩

private lemma hfSphere_one_interior_eq {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {c : Fin n → α} (hc : IsHFSeq c) {j : Fin n} (hj0 : 0 < j.1) (hj1 : j.1 + 1 < n) :
    ((Finset.univ.erase (c j)).filter fun x ↦ IsHFSeq (Function.update c j x)).card =
      (Finset.univ \ ({c ⟨j.1 - 1, by omega⟩, c j, c ⟨j.1 + 1, hj1⟩} : Finset α)).card := by
  classical
  congr 1; ext x; rw [Finset.mem_filter, Finset.mem_erase, isHFSeq_update_iff hc j x,
    Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hxj, _⟩, hl, hr⟩; refine ⟨Finset.mem_univ _, ?_⟩
    rintro (rfl | rfl | rfl) <;> [exact hl hj0 rfl; exact hxj rfl; exact hr hj1 rfl]
  · rintro ⟨hx, hnot⟩; exact ⟨⟨fun heq ↦ hnot (Or.inr (Or.inl heq)), hx⟩,
      fun _ heq ↦ hnot (Or.inl heq.symm), fun _ heq ↦ hnot (Or.inr (Or.inr heq))⟩

private lemma hfSphere_one_interior_bounds {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {c : Fin n → α} (hc : IsHFSeq c) {j : Fin n} (hj0 : 0 < j.1) (hj1 : j.1 + 1 < n) :
    Fintype.card α - 3 ≤
        ((Finset.univ.erase (c j)).filter fun x ↦ IsHFSeq (Function.update c j x)).card ∧
      (c ⟨j.1 - 1, by omega⟩ = c ⟨j.1 + 1, hj1⟩ → Fintype.card α - 2 ≤
        ((Finset.univ.erase (c j)).filter fun x ↦ IsHFSeq (Function.update c j x)).card) := by
  rw [hfSphere_one_interior_eq hc hj0 hj1, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  have hc3 : ({c ⟨j.1 - 1, by omega⟩, c j, c ⟨j.1 + 1, hj1⟩} : Finset α).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
  refine ⟨by omega, fun heq ↦ ?_⟩
  have hc2 : ({c ⟨j.1 - 1, by omega⟩, c j, c ⟨j.1 + 1, hj1⟩} : Finset α).card ≤ 2 := by
    rw [heq, Finset.insert_eq_self.mpr (by simp)]; exact (Finset.card_insert_le _ _).trans (by simp)
  omega

end Helpers

/-! ### Packing, covering, and ball-size inequalities -/

/-- Distinct codewords of an HF code `C` of minimum distance at least `d` have pairwise disjoint
closed HF balls of radius `⌊(d - 1) / 2⌋`. -/
theorem pairwiseDisjoint_hfBall_of_isHFCode {n d : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {C : Finset (Fin n → α)} (hC : IsHFCode d C) :
    (C : Set (Fin n → α)).PairwiseDisjoint fun c ↦ hfBall c ((d - 1) / 2) := by
  intro c₁ hc₁ c₂ hc₂ hne; refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
  have hd₁ : hammingDist c₁ z ≤ (d - 1) / 2 := (mem_hfBall.mp hz₁).2
  have hd₂ : hammingDist c₂ z ≤ (d - 1) / 2 := (mem_hfBall.mp hz₂).2
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · simp only [Nat.zero_sub, Nat.zero_div, Nat.le_zero, hammingDist_eq_zero] at hd₁ hd₂
    exact hne (hd₁.trans hd₂.symm)
  · have hdc : d ≤ hammingDist c₁ c₂ := (isHFCode_iff.mp hC).2 c₁ hc₁ c₂ hc₂ hne
    have htri : hammingDist c₁ c₂ ≤ hammingDist c₁ z + hammingDist c₂ z := by
      simpa [hammingDist_comm z c₂] using hammingDist_triangle c₁ z c₂
    omega

/-- For any `(n, M, d)_q` HF code `C`, the sum of radius-`((d - 1) / 2)` closed HF ball sizes over
`C` is at most `(hfWords n α).card`. -/
theorem sum_hfBallCard_le_card_hfWords {n d : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {C : Finset (Fin n → α)} (hC : IsHFCode d C) :
    ∑ c ∈ C, hfBallCard c ((d - 1) / 2) ≤ (hfWords n α).card := by
  have hsum : ∑ c ∈ C, hfBallCard c ((d - 1) / 2) =
      (C.biUnion fun c ↦ hfBall c ((d - 1) / 2)).card := by
    simp only [hfBallCard_def]
    exact (Finset.card_biUnion (pairwiseDisjoint_hfBall_of_isHFCode hC)).symm
  rw [hsum]
  exact Finset.card_le_card (Finset.biUnion_subset.mpr fun c _ ↦ hfBall_subset_hfWords c _)

/-- For `1 ≤ n` and any `(n, M, d)_q` HF code `C`, the sum of radius-`((d - 1) / 2)` closed HF ball
sizes over `C` is at most `q * (q - 1) ^ (n - 1)` where `q = Fintype.card α`. -/
theorem sum_hfBallCard_le_of_isHFCode {n d : ℕ} (hn : 1 ≤ n) {α : Type*}
    [Fintype α] [DecidableEq α] {C : Finset (Fin n → α)} (hC : IsHFCode d C) :
    ∑ c ∈ C, hfBallCard c ((d - 1) / 2) ≤ Fintype.card α * (Fintype.card α - 1) ^ (n - 1) :=
  (sum_hfBallCard_le_card_hfWords hC).trans_eq (card_hfWords hn α)

/-- For `1 ≤ d` and any inclusion-maximal `d`-HF code `C`, the union of radius-`(d - 1)` closed
HF balls centered at `C` covers `hfWords n α`. -/
theorem hfWords_subset_biUnion_hfBall_of_isMaximal {n d : ℕ} (hd : 1 ≤ d) {α : Type*}
    [Fintype α] [DecidableEq α] {C : Finset (Fin n → α)} (hC : IsMaximalHFCode d C) :
    hfWords n α ⊆ C.biUnion fun c ↦ hfBall c (d - 1) := by
  intro a ha; by_cases haC : a ∈ C
  · exact Finset.mem_biUnion.mpr ⟨a, haC, self_mem_hfBall (mem_hfWords.mp ha) (d - 1)⟩
  · rcases isMaximalHFCode_iff.mp hC with ⟨hCcode, hCmax⟩
    have hex : ∃ c ∈ C, hammingDist c a < d := by
      by_contra hnone; push Not at hnone; apply hCmax a ha haC
      refine isHFCode_iff.mpr ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
      · rcases Finset.mem_insert.mp hx with rfl | hxC
        · exact mem_hfWords.mp ha
        · exact (isHFCode_iff.mp hCcode).1 x hxC
      · rcases Finset.mem_insert.mp hx with rfl | hxC <;>
          rcases Finset.mem_insert.mp hy with rfl | hyC
        · exact absurd rfl hxy
        · rw [hammingDist_comm]; exact hnone y hyC
        · exact hnone x hxC
        · exact (isHFCode_iff.mp hCcode).2 x hxC y hyC hxy
    obtain ⟨c, hcC, hcd⟩ := hex
    exact Finset.mem_biUnion.mpr ⟨c, hcC, mem_hfBall.mpr ⟨mem_hfWords.mp ha, by omega⟩⟩

/-- For `1 ≤ d` and any inclusion-maximal `d`-HF code `C`,
`(hfWords n α).card ≤ ∑ c ∈ C, hfBallCard c (d - 1)`. -/
theorem card_hfWords_le_sum_hfBallCard_of_isMaximal {n d : ℕ} (hd : 1 ≤ d) {α : Type*}
    [Fintype α] [DecidableEq α] {C : Finset (Fin n → α)} (hC : IsMaximalHFCode d C) :
    (hfWords n α).card ≤ ∑ c ∈ C, hfBallCard c (d - 1) :=
  (Finset.card_le_card (hfWords_subset_biUnion_hfBall_of_isMaximal hd hC)).trans
    (by simpa [hfBallCard_def] using
      (Finset.card_biUnion_le (s := C) (t := fun c ↦ hfBall c (d - 1))))

/-- For `1 ≤ n`, `1 ≤ d`, and any HF code `C` attaining the maximum cardinality
`maxHFCodeCard n d α`, `q * (q - 1) ^ (n - 1) ≤ ∑ c ∈ C, hfBallCard c (d - 1)`. -/
theorem card_hfWords_le_sum_hfBallCard_maxCode {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {α : Type*} [Fintype α] [DecidableEq α] {C : Finset (Fin n → α)}
    (hC : IsHFCode d C) (hmax : C.card = maxHFCodeCard n d α) :
    Fintype.card α * (Fintype.card α - 1) ^ (n - 1) ≤ ∑ c ∈ C, hfBallCard c (d - 1) := by
  have hCmax : IsMaximalHFCode d C := by
    refine isMaximalHFCode_iff.mpr ⟨hC, fun a _ haC hins ↦ ?_⟩
    have hle : (insert a C).card ≤ C.card := hmax ▸ hins.card_le_maxHFCodeCard
    rw [Finset.card_insert_of_notMem haC] at hle; omega
  rw [← card_hfWords hn α]; exact card_hfWords_le_sum_hfBallCard_of_isMaximal hd hCmax

/-- Existence of a codeword `cmin ∈ C` minimizing radius-`R` closed HF ball size on any nonempty
code `C`. -/
theorem exists_mem_hfBallCard_min {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {C : Finset (Fin n → α)} (hCne : C.Nonempty) (R : ℕ) :
    ∃ cmin ∈ C, ∀ c ∈ C, hfBallCard cmin R ≤ hfBallCard c R :=
  C.exists_min_image (fun c ↦ hfBallCard c R) hCne

/-- Existence of a codeword `cmax ∈ C` maximizing radius-`R` closed HF ball size on any nonempty
code `C`. -/
theorem exists_mem_hfBallCard_max {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {C : Finset (Fin n → α)} (hCne : C.Nonempty) (R : ℕ) :
    ∃ cmax ∈ C, ∀ c ∈ C, hfBallCard c R ≤ hfBallCard cmax R :=
  C.exists_max_image (fun c ↦ hfBallCard c R) hCne

/-- For any nonempty `(n, M, d)_q` HF code `C` with codewords `cmin, cmax ∈ C` attaining the
minimum and maximum radius-`R` closed ball sizes on `C`,
`minHFBallSize n R α ≤ hfBallCard cmin R ≤ avgHFBallSize C R ≤ hfBallCard cmax R ≤
maxHFBallSize n R α`. -/
theorem bound_inequality {n d R : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {C : Finset (Fin n → α)} (hC : IsHFCode d C) (hCne : C.Nonempty)
    {cmin cmax : Fin n → α} (hcmin : cmin ∈ C) (hcmax : cmax ∈ C)
    (hmin : ∀ c ∈ C, hfBallCard cmin R ≤ hfBallCard c R)
    (hmax : ∀ c ∈ C, hfBallCard c R ≤ hfBallCard cmax R) :
    (minHFBallSize n R α : ℝ) ≤ (hfBallCard cmin R : ℝ) ∧
      (hfBallCard cmin R : ℝ) ≤ avgHFBallSize C R ∧
      avgHFBallSize C R ≤ (hfBallCard cmax R : ℝ) ∧
      (hfBallCard cmax R : ℝ) ≤ (maxHFBallSize n R α : ℝ) := by
  have hpos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr hCne.card_pos
  have h2 : (hfBallCard cmin R : ℝ) ≤ avgHFBallSize C R := by
    rw [← mul_le_mul_iff_right₀ hpos, card_mul_avgHFBallSize hCne R]
    exact_mod_cast (by simpa using Finset.sum_le_sum fun c hc ↦ hmin c hc :
      C.card * hfBallCard cmin R ≤ ∑ c ∈ C, hfBallCard c R)
  have h3 : avgHFBallSize C R ≤ (hfBallCard cmax R : ℝ) := by
    rw [← mul_le_mul_iff_right₀ hpos, card_mul_avgHFBallSize hCne R]
    exact_mod_cast (by simpa using Finset.sum_le_sum fun c hc ↦ hmax c hc :
      ∑ c ∈ C, hfBallCard c R ≤ C.card * hfBallCard cmax R)
  exact ⟨Nat.cast_le.mpr (minHFBallSize_le (mem_hfWords.mpr ((isHFCode_iff.mp hC).1 cmin hcmin)) R),
    h2, h3,
    Nat.cast_le.mpr (le_maxHFBallSize (mem_hfWords.mpr ((isHFCode_iff.mp hC).1 cmax hcmax)) R)⟩

/-! ### Sphere-packing (SP) upper bounds -/

/-- For `1 ≤ n` and `2 ≤ Fintype.card α`, `maxHFCodeCard n d α` is at most the natural-number
quotient `(q * (q - 1) ^ (n - 1)) / minHFBallSize n ((d - 1) / 2) α`. -/
theorem upperBound1_nat {n d : ℕ} (hn : 1 ≤ n) {α : Type*} [Fintype α] [DecidableEq α]
    (hq : 2 ≤ Fintype.card α) :
    maxHFCodeCard n d α ≤
      (Fintype.card α * (Fintype.card α - 1) ^ (n - 1)) / minHFBallSize n ((d - 1) / 2) α := by
  obtain ⟨C, hCmax, hcard⟩ := exists_isMaximalHFCode_card_eq_maxHFCodeCard n d α
  have hC := (isMaximalHFCode_iff.mp hCmax).1
  rw [Nat.le_div_iff_mul_le (one_le_minHFBallSize (hfWords_nonempty α hq) _), ← hcard]
  have hsum : ∑ _c ∈ C, minHFBallSize n ((d - 1) / 2) α ≤ ∑ c ∈ C, hfBallCard c ((d - 1) / 2) :=
    Finset.sum_le_sum fun c hc ↦
      minHFBallSize_le (mem_hfWords.mpr ((isHFCode_iff.mp hC).1 c hc)) _
  exact (by simpa using hsum : C.card * _ ≤ _).trans (sum_hfBallCard_le_of_isHFCode hn hC)

/-- Unrestricted sphere-packing upper bound: for `1 ≤ n` and `2 ≤ Fintype.card α`,
`maxHFCodeCard n d α ≤ ⌊q * (q - 1) ^ (n - 1) / minHFBallSize n ((d - 1) / 2) α⌋`. -/
theorem upperBound1 {n d : ℕ} (hn : 1 ≤ n) {α : Type*} [Fintype α] [DecidableEq α]
    (hq : 2 ≤ Fintype.card α) :
    maxHFCodeCard n d α ≤
      Nat.floor (((Fintype.card α * (Fintype.card α - 1) ^ (n - 1) : ℕ) : ℝ) /
        (minHFBallSize n ((d - 1) / 2) α : ℝ)) := by
  have hpos := one_le_minHFBallSize (hfWords_nonempty (n := n) α hq) ((d - 1) / 2)
  exact nat_le_floor_div hpos ((Nat.le_div_iff_mul_le hpos).mp (upperBound1_nat (d := d) hn hq))

/-- Minimum-ball-family sphere-packing upper bound: for `1 ≤ n` and any HF word `cmin`,
`maxHFCodeCardWithMinBall n d ((d - 1) / 2) α cmin ≤
⌊q * (q - 1) ^ (n - 1) / hfBallCard cmin ((d - 1) / 2)⌋`. -/
theorem upperBound2 {n d : ℕ} (hn : 1 ≤ n) {α : Type*} [Fintype α] [DecidableEq α]
    {cmin : Fin n → α} (hcmin : IsHFSeq cmin) :
    maxHFCodeCardWithMinBall n d ((d - 1) / 2) α cmin ≤
      Nat.floor (((Fintype.card α * (Fintype.card α - 1) ^ (n - 1) : ℕ) : ℝ) /
        (hfBallCard cmin ((d - 1) / 2) : ℝ)) := by
  obtain ⟨C, hC, _, hmin, hcard⟩ :=
    exists_card_eq_maxHFCodeCardWithMinBall (d := d) (r := (d - 1) / 2) hcmin
  refine nat_le_floor_div (one_le_hfBallCard_of_isHFSeq hcmin _) ?_; rw [← hcard]
  have hsum : ∑ _c ∈ C, hfBallCard cmin ((d - 1) / 2) ≤ ∑ c ∈ C, hfBallCard c ((d - 1) / 2) :=
    Finset.sum_le_sum fun c hc ↦ hmin c hc
  exact (by simpa using hsum : C.card * _ ≤ _).trans (sum_hfBallCard_le_of_isHFCode hn hC)

/-- Over `Fin 3` at `(n, d) = (4, 3)` with `cmin = ![0, 1, 0, 1]`, an explicit `6`-word
`(4, 6, 3)_3` HF code contains `cmin`, while `hfBallCard cmin 1 = 5` and `⌊24 / 5⌋ = 4 < 6`, showing
`maxHFCodeCardContaining 4 3 (Fin 3) cmin` strictly exceeds the sphere-packing quotient. -/
theorem upperBound2_literal_counterexample :
    let cmin : Fin 4 → Fin 3 := ![0, 1, 0, 1]
    let C : Finset (Fin 4 → Fin 3) :=
      {![0, 1, 0, 1], ![0, 2, 1, 0], ![1, 0, 2, 1], ![1, 2, 0, 2], ![2, 0, 1, 2], ![2, 1, 2, 0]}
    IsHFCode 3 C ∧ cmin ∈ C ∧ C.card = 6 ∧ hfBallCard cmin ((3 - 1) / 2) = 5 ∧
      Nat.floor (((Fintype.card (Fin 3) * (Fintype.card (Fin 3) - 1) ^ (4 - 1) : ℕ) : ℝ) /
        (hfBallCard cmin ((3 - 1) / 2) : ℝ)) < maxHFCodeCardContaining 4 3 (Fin 3) cmin := by
  let cmin : Fin 4 → Fin 3 := ![0, 1, 0, 1]
  let C : Finset (Fin 4 → Fin 3) :=
    {![0, 1, 0, 1], ![0, 2, 1, 0], ![1, 0, 2, 1], ![1, 2, 0, 2], ![2, 0, 1, 2], ![2, 1, 2, 0]}
  have hC : IsHFCode 3 C := by
    refine isHFCode_iff.mpr ⟨fun c hc ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
    · simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> rw [isHFSeq_iff] <;> decide
    · simp only [C, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact absurd rfl hxy | decide
  have hmem : cmin ∈ C := by simp [C, cmin]
  have hcard : C.card = 6 := by decide
  have hball : hfBallCard cmin ((3 - 1) / 2) = 5 := by
    change hfBallCard cmin 1 = 5
    rw [hfBallCard_one (by rw [isHFSeq_iff]; decide), card_hfSphere_one]; decide
  have hfloor : Nat.floor (((Fintype.card (Fin 3) * (Fintype.card (Fin 3) - 1) ^ (4 - 1) : ℕ) : ℝ) /
      (hfBallCard cmin ((3 - 1) / 2) : ℝ)) = 4 := by
    rw [hball, Nat.floor_eq_iff (by positivity)]; norm_num
  have hle : 6 ≤ maxHFCodeCardContaining 4 3 (Fin 3) cmin :=
    hcard ▸ card_le_maxHFCodeCardContaining hC hmem
  exact ⟨hC, hmem, hcard, hball, lt_of_eq_of_lt hfloor (lt_of_lt_of_le (by omega) hle)⟩

/-- Average-ball-family sphere-packing upper bound: for `1 ≤ n` and `0 < U`,
`maxHFCodeCardWithAvg n d ((d - 1) / 2) α U ≤ ⌊q * (q - 1) ^ (n - 1) / U⌋`. -/
theorem upperBound3 {n d : ℕ} (hn : 1 ≤ n) {α : Type*} [Fintype α] [DecidableEq α]
    {U : ℝ} (hU : 0 < U) :
    maxHFCodeCardWithAvg n d ((d - 1) / 2) α U ≤
      Nat.floor (((Fintype.card α * (Fintype.card α - 1) ^ (n - 1) : ℕ) : ℝ) / U) := by
  by_cases hex : ∃ C : Finset (Fin n → α),
      IsHFCode d C ∧ C.Nonempty ∧ avgHFBallSize C ((d - 1) / 2) = U
  · obtain ⟨C, hC, hCne, havg, hcard⟩ := exists_card_eq_maxHFCodeCardWithAvg n d ((d - 1) / 2) hex
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hU, ← hcard, ← havg, card_mul_avgHFBallSize hCne ((d - 1) / 2)]
    exact_mod_cast sum_hfBallCard_le_of_isHFCode hn hC
  · rw [maxHFCodeCardWithAvg_eq_zero_of_not_exists n d ((d - 1) / 2) hex]
    exact Nat.zero_le _

/-! ### Gilbert–Varshamov (GV) lower bounds and counterexamples -/

/-- Unrestricted Gilbert–Varshamov lower bound: for `1 ≤ n`, `1 ≤ d`, and `2 ≤ Fintype.card α`,
`⌈q * (q - 1) ^ (n - 1) / maxHFBallSize n (d - 1) α⌉ ≤ maxHFCodeCard n d α`. -/
theorem lowerBound1 {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) {α : Type*} [Fintype α] [DecidableEq α]
    (hq : 2 ≤ Fintype.card α) :
    Nat.ceil (((Fintype.card α * (Fintype.card α - 1) ^ (n - 1) : ℕ) : ℝ) /
      (maxHFBallSize n (d - 1) α : ℝ)) ≤ maxHFCodeCard n d α := by
  obtain ⟨C, hCmax, hcard⟩ := exists_isMaximalHFCode_card_eq_maxHFCodeCard n d α
  have hC := (isMaximalHFCode_iff.mp hCmax).1
  refine nat_ceil_div_le (one_le_maxHFBallSize (hfWords_nonempty α hq) _) ?_
  rw [← hcard, ← card_hfWords hn α]
  have hsum : ∑ c ∈ C, hfBallCard c (d - 1) ≤ ∑ _c ∈ C, maxHFBallSize n (d - 1) α :=
    Finset.sum_le_sum fun c hc ↦
      le_maxHFBallSize (mem_hfWords.mpr ((isHFCode_iff.mp hC).1 c hc)) _
  exact (card_hfWords_le_sum_hfBallCard_of_isMaximal hd hCmax).trans (by simpa using hsum)

/-- Maximum-ball-family Gilbert–Varshamov ceiling bound: whenever an inclusion-maximal `d`-HF code
`C` contains `cmax` and `cmax` attains the maximum radius-`(d - 1)` closed ball size on `C`,
`⌈q * (q - 1) ^ (n - 1) / hfBallCard cmax (d - 1)⌉ ≤ maxHFCodeCardWithMaxBall n d (d - 1) α cmax`.
-/
theorem lowerBound2_of_exists_maximal {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) {α : Type*}
    [Fintype α] [DecidableEq α] {C : Finset (Fin n → α)} {cmax : Fin n → α}
    (hC : IsMaximalHFCode d C) (hcmax : cmax ∈ C)
    (hmax : ∀ c ∈ C, hfBallCard c (d - 1) ≤ hfBallCard cmax (d - 1)) :
    Nat.ceil (((Fintype.card α * (Fintype.card α - 1) ^ (n - 1) : ℕ) : ℝ) /
      (hfBallCard cmax (d - 1) : ℝ)) ≤ maxHFCodeCardWithMaxBall n d (d - 1) α cmax := by
  have hCcode := (isMaximalHFCode_iff.mp hC).1
  have hpos := one_le_hfBallCard_of_isHFSeq ((isHFCode_iff.mp hCcode).1 cmax hcmax) (d - 1)
  refine (nat_ceil_div_le hpos ?_).trans (card_le_maxHFCodeCardWithMaxBall hCcode hcmax hmax)
  rw [← card_hfWords hn α]
  have hsum : ∑ c ∈ C, hfBallCard c (d - 1) ≤ ∑ _c ∈ C, hfBallCard cmax (d - 1) :=
    Finset.sum_le_sum fun c hc ↦ hmax c hc
  exact (card_hfWords_le_sum_hfBallCard_of_isMaximal hd hC).trans (by simpa using hsum)

/-- Floor corollary of `lowerBound2_of_exists_maximal`. -/
theorem lowerBound2_floor_of_exists_maximal {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) {α : Type*}
    [Fintype α] [DecidableEq α] {C : Finset (Fin n → α)} {cmax : Fin n → α}
    (hC : IsMaximalHFCode d C) (hcmax : cmax ∈ C)
    (hmax : ∀ c ∈ C, hfBallCard c (d - 1) ≤ hfBallCard cmax (d - 1)) :
    Nat.floor (((Fintype.card α * (Fintype.card α - 1) ^ (n - 1) : ℕ) : ℝ) /
      (hfBallCard cmax (d - 1) : ℝ)) ≤ maxHFCodeCardWithMaxBall n d (d - 1) α cmax :=
  (Nat.floor_le_ceil _).trans (lowerBound2_of_exists_maximal hn hd hC hcmax hmax)

private lemma eq_of_ne_of_ne_fin3 (a b x y : Fin 3) (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x)
    (hay : a ≠ y) (hby : b ≠ y) : x = y := by revert a b x y; decide

private lemma ternary_ball_one_le_three_imp {c : Fin 4 → Fin 3} (hc : IsHFSeq c)
    (hle : hfBallCard c 1 ≤ 3) : c 0 ≠ c 2 ∧ c 1 ≠ c 3 := by
  rw [hfBallCard_one hc, card_hfSphere_one, Fin.sum_univ_four,
    hfSphere_one_boundary_card hc (j := 0) (Or.inl rfl) (by omega),
    hfSphere_one_boundary_card hc (j := 3) (Or.inr rfl) (by omega)] at hle
  simp only [Fintype.card_fin] at hle
  refine ⟨fun h02 ↦ ?_, fun h13 ↦ ?_⟩
  · have hge := (hfSphere_one_interior_bounds hc (j := 1) (by omega) (by omega)).2 h02
    simp only [Fintype.card_fin] at hge; omega
  · have hge := (hfSphere_one_interior_bounds hc (j := 2) (by omega) (by omega)).2 h13
    simp only [Fintype.card_fin] at hge; omega

/-- Over `Fin 3` at `(n, d) = (4, 2)` with `cmax = ![0, 1, 2, 0]`, `hfBallCard cmax 1 = 3` (giving
Gilbert–Varshamov quotient `8`), whereas every code in `maxHFCodeCardWithMaxBall 4 2 1 (Fin 3) cmax`
has cardinality at most `6 < 8`. -/
theorem lowerBound2_counterexample_ternary :
    let cmax : Fin 4 → Fin 3 := ![0, 1, 2, 0]
    hfBallCard cmax (2 - 1) = 3 ∧
      maxHFCodeCardWithMaxBall 4 2 (2 - 1) (Fin 3) cmax ≤ 6 ∧
      maxHFCodeCardWithMaxBall 4 2 (2 - 1) (Fin 3) cmax <
        Nat.floor (((Fintype.card (Fin 3) * (Fintype.card (Fin 3) - 1) ^ (4 - 1) : ℕ) : ℝ) /
          (hfBallCard cmax (2 - 1) : ℝ)) := by
  let cmax : Fin 4 → Fin 3 := ![0, 1, 2, 0]
  have hball : hfBallCard cmax (2 - 1) = 3 := by
    change hfBallCard cmax 1 = 3
    rw [hfBallCard_one (by rw [isHFSeq_iff]; decide), card_hfSphere_one]; decide
  have hle : maxHFCodeCardWithMaxBall 4 2 (2 - 1) (Fin 3) cmax ≤ 6 := by
    refine maxHFCodeCardWithMaxBall_le (by rw [isHFSeq_iff]; decide) fun C hC _ hmax ↦ ?_
    let pairs : Finset (Fin 3 × Fin 3) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
    have hinj : Set.InjOn (fun c : Fin 4 → Fin 3 ↦ (c 0, c 1)) (C : Set (Fin 4 → Fin 3)) := by
      intro c₁ hc₁ c₂ hc₂ heq
      have hf₁ := (isHFCode_iff.mp hC).1 c₁ hc₁; have hf₂ := (isHFCode_iff.mp hC).1 c₂ hc₂
      obtain ⟨hc₁02, hc₁13⟩ := ternary_ball_one_le_three_imp hf₁ ((hmax c₁ hc₁).trans_eq hball)
      obtain ⟨hc₂02, hc₂13⟩ := ternary_ball_one_le_three_imp hf₂ ((hmax c₂ hc₂).trans_eq hball)
      have h0 : c₁ 0 = c₂ 0 := congrArg Prod.fst heq; have h1 : c₁ 1 = c₂ 1 := congrArg Prod.snd heq
      have h2 : c₁ 2 = c₂ 2 := eq_of_ne_of_ne_fin3 (c₁ 0) (c₁ 1) (c₁ 2) (c₂ 2)
        (hf₁.ne_succ (i := 0) (by omega)) hc₁02 (hf₁.ne_succ (i := 1) (by omega))
        (h0 ▸ hc₂02) (h1 ▸ hf₂.ne_succ (i := 1) (by omega))
      have h3 : c₁ 3 = c₂ 3 := eq_of_ne_of_ne_fin3 (c₁ 1) (c₁ 2) (c₁ 3) (c₂ 3)
        (hf₁.ne_succ (i := 1) (by omega)) hc₁13 (hf₁.ne_succ (i := 2) (by omega))
        (h1 ▸ hc₂13) (h2 ▸ hf₂.ne_succ (i := 2) (by omega))
      funext i; fin_cases i <;> assumption
    have hmap : Set.MapsTo (fun c : Fin 4 → Fin 3 ↦ (c 0, c 1)) (C : Set (Fin 4 → Fin 3))
        (pairs : Set (Fin 3 × Fin 3)) := fun c hc ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ((isHFCode_iff.mp hC).1 c hc).ne_succ (i := 0) (by omega)⟩
    exact (Finset.card_le_card_of_injOn (fun c ↦ (c 0, c 1)) hmap hinj).trans_eq (by decide)
  have hfloor : Nat.floor (((Fintype.card (Fin 3) * (Fintype.card (Fin 3) - 1) ^ (4 - 1) : ℕ) : ℝ) /
      (hfBallCard cmax (2 - 1) : ℝ)) = 8 := by
    rw [hball, Nat.floor_eq_iff (by positivity)]; norm_num
  exact ⟨hball, hle, lt_of_le_of_lt hle (lt_of_lt_of_eq (by omega) hfloor.symm)⟩

private lemma dna6_ball_one_le_nine_imp {c : Fin 6 → Fin 4} (hc : IsHFSeq c)
    (hle : hfBallCard c 1 ≤ 9) : c 0 ≠ c 2 ∧ c 1 ≠ c 3 ∧ c 2 ≠ c 4 := by
  rw [hfBallCard_one hc, card_hfSphere_one, Fin.sum_univ_six,
    hfSphere_one_boundary_card hc (j := 0) (Or.inl rfl) (by omega),
    hfSphere_one_boundary_card hc (j := 5) (Or.inr rfl) (by omega)] at hle
  have b1 := hfSphere_one_interior_bounds hc (j := 1) (by omega) (by omega)
  have b2 := hfSphere_one_interior_bounds hc (j := 2) (by omega) (by omega)
  have b3 := hfSphere_one_interior_bounds hc (j := 3) (by omega) (by omega)
  have b4 := hfSphere_one_interior_bounds hc (j := 4) (by omega) (by omega)
  simp only [Fintype.card_fin] at hle b1 b2 b3 b4
  exact ⟨fun h02 ↦ by have := b1.2 h02; omega,
    fun h13 ↦ by have := b2.2 h13; omega, fun h24 ↦ by have := b3.2 h24; omega⟩

private def dnaNoRepeatTwoStep {k : ℕ} (T : Finset (Fin (k + 2) → Fin 4)) :
    Finset (Fin (k + 3) → Fin 4) :=
  T.biUnion fun u ↦ ((Finset.univ.erase (u (Fin.last (k + 1)))).erase (u ⟨k, by omega⟩)).image
    (Fin.snoc (α := fun _ ↦ Fin 4) u)

private def dnaNoRepeatSeq : (m : ℕ) → Finset (Fin (m + 2) → Fin 4)
  | 0 => hfWords 2 (Fin 4)
  | m + 1 => dnaNoRepeatTwoStep (dnaNoRepeatSeq m)

private lemma dnaNoRepeatSeq_spec (m : ℕ) :
    (∀ u ∈ dnaNoRepeatSeq m, IsHFSeq u) ∧ (dnaNoRepeatSeq m).card = 12 * 2 ^ m := by
  induction m with
  | zero =>
    refine ⟨fun u hu ↦ mem_hfWords.mp hu, ?_⟩
    change (hfWords 2 (Fin 4)).card = 12; rw [card_hfWords (by omega), Fintype.card_fin]; decide
  | succ m ih =>
    rcases ih with ⟨hT, hcard⟩; refine ⟨fun v hv ↦ ?_, ?_⟩
    · rcases Finset.mem_biUnion.mp hv with ⟨u, hu, hvu⟩
      rcases Finset.mem_image.mp hvu with ⟨b, hb, rfl⟩
      rw [isHFSeq_snoc_iff]
      exact ⟨hT u hu, (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1.symm⟩
    · let step := fun u ↦ ((Finset.univ.erase (u (Fin.last (m + 1)))).erase (u ⟨m, by omega⟩)).image
        (Fin.snoc (α := fun _ ↦ Fin 4) u)
      have hdisj : (dnaNoRepeatSeq m : Set (Fin (m + 2) → Fin 4)).PairwiseDisjoint step := by
        intro u₁ _ u₂ _ hne; refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
        rcases Finset.mem_image.mp hw₁ with ⟨b₁, _, rfl⟩
        rcases Finset.mem_image.mp hw₂ with ⟨b₂, _, heq⟩
        have hinit := congrArg Fin.init heq.symm; simp only [Fin.init_snoc] at hinit
        exact hne hinit
      have hterm : ∀ u ∈ dnaNoRepeatSeq m, (step u).card = 2 := by
        intro u hu; dsimp only [step]
        rw [Finset.card_image_of_injective _ (fun b₁ b₂ h ↦ by simpa using congrFun h (Fin.last _)),
          Finset.card_erase_of_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
        exact Finset.mem_erase.mpr ⟨(hT u hu).ne_succ (i := m) (by omega), Finset.mem_univ _⟩
      change ((dnaNoRepeatSeq m).biUnion step).card = 12 * 2 ^ (m + 1)
      rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul,
        hcard, pow_succ, mul_assoc]

private lemma mem_dnaNoRepeatTwoStep {k : ℕ} {T : Finset (Fin (k + 2) → Fin 4)}
    {v : Fin (k + 3) → Fin 4} (hinit : Fin.init v ∈ T)
    (hne1 : v (Fin.last (k + 2)) ≠ v ⟨k + 1, by omega⟩)
    (hne2 : v (Fin.last (k + 2)) ≠ v ⟨k, by omega⟩) : v ∈ dnaNoRepeatTwoStep T :=
  Finset.mem_biUnion.mpr ⟨Fin.init v, hinit, Finset.mem_image.mpr ⟨v (Fin.last (k + 2)),
    Finset.mem_erase.mpr ⟨by simpa [Fin.init] using hne2, Finset.mem_erase.mpr
      ⟨by simpa [Fin.init, Fin.last] using hne1, Finset.mem_univ _⟩⟩, Fin.snoc_init_self v⟩⟩

/-- Over `Fin 4` at `(n, d) = (6, 2)` with `cmax = ![0, 1, 2, 0, 1, 2]`, `hfBallCard cmax 1 = 9`
(giving floor and ceiling Gilbert–Varshamov quotients `108`), whereas every code in
`maxHFCodeCardWithMaxBall 6 2 1 (Fin 4) cmax` has cardinality at most `96 < 108`. -/
theorem lowerBound2_counterexample_dna :
    let cmax : Fin 6 → Fin 4 := ![0, 1, 2, 0, 1, 2]
    hfBallCard cmax (2 - 1) = 9 ∧
      maxHFCodeCardWithMaxBall 6 2 (2 - 1) (Fin 4) cmax ≤ 96 ∧
      maxHFCodeCardWithMaxBall 6 2 (2 - 1) (Fin 4) cmax <
        Nat.floor (((Fintype.card (Fin 4) * (Fintype.card (Fin 4) - 1) ^ (6 - 1) : ℕ) : ℝ) /
          (hfBallCard cmax (2 - 1) : ℝ)) ∧
      maxHFCodeCardWithMaxBall 6 2 (2 - 1) (Fin 4) cmax <
        Nat.ceil (((Fintype.card (Fin 4) * (Fintype.card (Fin 4) - 1) ^ (6 - 1) : ℕ) : ℝ) /
          (hfBallCard cmax (2 - 1) : ℝ)) := by
  let cmax : Fin 6 → Fin 4 := ![0, 1, 2, 0, 1, 2]
  have hball : hfBallCard cmax (2 - 1) = 9 := by
    change hfBallCard cmax 1 = 9
    rw [hfBallCard_one (by rw [isHFSeq_iff]; decide), card_hfSphere_one]; decide
  have hle : maxHFCodeCardWithMaxBall 6 2 (2 - 1) (Fin 4) cmax ≤ 96 := by
    refine maxHFCodeCardWithMaxBall_le (by rw [isHFSeq_iff]; decide) fun C hC _ hmax ↦ ?_
    have hinj : Set.InjOn Fin.init (C : Set (Fin 6 → Fin 4)) := by
      intro c₁ hc₁ c₂ hc₂ heq; by_contra hne
      have hd : 2 ≤ hammingDist c₁ c₂ := (isHFCode_iff.mp hC).2 c₁ hc₁ c₂ hc₂ hne
      have hdist_eq := hammingDist_eq_init_add c₁ c₂
      rw [heq, hammingDist_self, zero_add] at hdist_eq; split_ifs at hdist_eq <;> omega
    have hmap : Set.MapsTo Fin.init (C : Set (Fin 6 → Fin 4))
        (dnaNoRepeatSeq 3 : Set (Fin 5 → Fin 4)) := by
      intro c hc; have hcf : IsHFSeq c := (isHFCode_iff.mp hC).1 c hc
      obtain ⟨h02, h13, h24⟩ := dna6_ball_one_le_nine_imp hcf ((hmax c hc).trans_eq hball)
      refine mem_dnaNoRepeatTwoStep (mem_dnaNoRepeatTwoStep (mem_dnaNoRepeatTwoStep
        (mem_hfWords.mpr hcf.init.init.init.init)
        (hcf.init.init.init.ne_succ (i := 1) (by omega)).symm h02.symm)
        (hcf.init.init.ne_succ (i := 2) (by omega)).symm h13.symm)
        (hcf.init.ne_succ (i := 3) (by omega)).symm h24.symm
    exact (Finset.card_le_card_of_injOn Fin.init hmap hinj).trans_eq (dnaNoRepeatSeq_spec 3).2
  have hfloor : Nat.floor (((Fintype.card (Fin 4) * (Fintype.card (Fin 4) - 1) ^ (6 - 1) : ℕ) : ℝ) /
      (hfBallCard cmax (2 - 1) : ℝ)) = 108 := by
    rw [hball, Nat.floor_eq_iff (by positivity)]; norm_num
  have hceil : Nat.ceil (((Fintype.card (Fin 4) * (Fintype.card (Fin 4) - 1) ^ (6 - 1) : ℕ) : ℝ) /
      (hfBallCard cmax (2 - 1) : ℝ)) = 108 := by rw [hball, Nat.ceil_eq_iff (by norm_num)]; norm_num
  exact ⟨hball, hle, lt_of_le_of_lt hle (lt_of_lt_of_eq (by omega) hfloor.symm),
    lt_of_le_of_lt hle (lt_of_lt_of_eq (by omega) hceil.symm)⟩

/-- Average-ball-family Gilbert–Varshamov ceiling bound: if `1 ≤ n`, `1 ≤ d`, `0 < U`, and there
exists a nonempty inclusion-maximal `d`-HF code `C` with `avgHFBallSize C (d - 1) = U`, then
`⌈q * (q - 1) ^ (n - 1) / U⌉ ≤ maxHFCodeCardWithAvg n d (d - 1) α U`. -/
theorem lowerBound3_of_exists_maximal {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) {α : Type*}
    [Fintype α] [DecidableEq α] {U : ℝ} (hU : 0 < U) {C : Finset (Fin n → α)}
    (hC : IsMaximalHFCode d C) (hCne : C.Nonempty) (havg : avgHFBallSize C (d - 1) = U) :
    Nat.ceil (((Fintype.card α * (Fintype.card α - 1) ^ (n - 1) : ℕ) : ℝ) / U) ≤
      maxHFCodeCardWithAvg n d (d - 1) α U := by
  refine (Nat.ceil_le.mpr ?_).trans
    (card_le_maxHFCodeCardWithAvg (isMaximalHFCode_iff.mp hC).1 hCne havg)
  rw [div_le_iff₀ hU, ← havg, card_mul_avgHFBallSize hCne (d - 1)]
  exact_mod_cast
    (card_hfWords hn α).symm.trans_le (card_hfWords_le_sum_hfBallCard_of_isMaximal hd hC)

/-- Floor corollary of `lowerBound3_of_exists_maximal`. -/
theorem lowerBound3_floor_of_exists_maximal {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) {α : Type*}
    [Fintype α] [DecidableEq α] {U : ℝ} (hU : 0 < U) {C : Finset (Fin n → α)}
    (hC : IsMaximalHFCode d C) (hCne : C.Nonempty) (havg : avgHFBallSize C (d - 1) = U) :
    Nat.floor (((Fintype.card α * (Fintype.card α - 1) ^ (n - 1) : ℕ) : ℝ) / U) ≤
      maxHFCodeCardWithAvg n d (d - 1) α U :=
  (Nat.floor_le_ceil _).trans (lowerBound3_of_exists_maximal hn hd hU hC hCne havg)

private lemma dna3_ball_one_le_seven {c : Fin 3 → Fin 4} (hc : IsHFSeq c) :
    hfBallCard c 1 ≤ 7 ∧ (hfBallCard c 1 = 7 ↔ c 0 = c 2) := by
  rw [hfBallCard_one hc, card_hfSphere_one, Fin.sum_univ_three,
    hfSphere_one_boundary_card hc (j := 0) (Or.inl rfl) (by omega),
    hfSphere_one_boundary_card hc (j := 2) (Or.inr rfl) (by omega),
    hfSphere_one_interior_eq hc (j := 1) (by omega) (by omega)]
  have h0_eq : (⟨(1 : Fin 3).1 - 1, by omega⟩ : Fin 3) = 0 := rfl
  have h2_eq : (⟨(1 : Fin 3).1 + 1, by omega⟩ : Fin 3) = 2 := rfl
  rw [h0_eq, h2_eq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hc01 : c 0 ≠ c 1 := hc.ne_succ (i := 0) (by omega)
  have hc12 : c 1 ≠ c 2 := hc.ne_succ (i := 1) (by omega)
  by_cases hc02 : c 0 = c 2
  · have hpair : ({c 0, c 1, c 2} : Finset (Fin 4)) = {c 0, c 1} := by ext x; simp [hc02, or_comm]
    rw [hpair, Finset.card_pair hc01]; simp [hc02]
  · rw [Finset.card_insert_of_notMem (by simp [hc01, hc02]), Finset.card_pair hc12]; simp [hc02]

/-- Over `Fin 4` at `(n, d) = (3, 2)` and `U = 7`, `{![0, 1, 0], ![1, 2, 1]}` inhabits
`maxHFCodeCardWithAvg 3 2 1 (Fin 4) 7`, yet every code in the family has cardinality at most
`4 < 5 = ⌊36 / 7⌋ < 6 = ⌈36 / 7⌉`. -/
theorem lowerBound3_counterexample_dna :
    let C₀ : Finset (Fin 3 → Fin 4) := {![0, 1, 0], ![1, 2, 1]}
    IsHFCode 2 C₀ ∧ C₀.Nonempty ∧ avgHFBallSize C₀ (2 - 1) = 7 ∧
      maxHFCodeCardWithAvg 3 2 (2 - 1) (Fin 4) 7 ≤ 4 ∧
      Nat.floor (((Fintype.card (Fin 4) * (Fintype.card (Fin 4) - 1) ^ (3 - 1) : ℕ) : ℝ) /
        (7 : ℝ)) = 5 ∧
      Nat.ceil (((Fintype.card (Fin 4) * (Fintype.card (Fin 4) - 1) ^ (3 - 1) : ℕ) : ℝ) /
        (7 : ℝ)) = 6 ∧
      maxHFCodeCardWithAvg 3 2 (2 - 1) (Fin 4) 7 <
        Nat.floor (((Fintype.card (Fin 4) * (Fintype.card (Fin 4) - 1) ^ (3 - 1) : ℕ) : ℝ) /
          (7 : ℝ)) ∧
      maxHFCodeCardWithAvg 3 2 (2 - 1) (Fin 4) 7 <
        Nat.ceil (((Fintype.card (Fin 4) * (Fintype.card (Fin 4) - 1) ^ (3 - 1) : ℕ) : ℝ) /
          (7 : ℝ)) := by
  let a : Fin 3 → Fin 4 := ![0, 1, 0]; let b : Fin 3 → Fin 4 := ![1, 2, 1]
  let C₀ : Finset (Fin 3 → Fin 4) := {a, b}
  have hC₀ : IsHFCode 2 C₀ := by
    refine isHFCode_iff.mpr ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
    · simp only [C₀, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> rw [isHFSeq_iff] <;> decide
    · simp only [C₀, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | exact absurd rfl hxy | decide
  have hC₀ne : C₀.Nonempty := ⟨a, by simp [C₀]⟩; have hab : a ≠ b := by decide
  have havg₀ : avgHFBallSize C₀ (2 - 1) = 7 := by
    change avgHFBallSize C₀ 1 = 7
    rw [avgHFBallSize_def, Finset.sum_pair hab, Finset.card_pair hab,
      (dna3_ball_one_le_seven (by rw [isHFSeq_iff]; decide)).2.mpr rfl,
      (dna3_ball_one_le_seven (by rw [isHFSeq_iff]; decide)).2.mpr rfl]; norm_num
  obtain ⟨C, hC, hCne, havg, hcard⟩ :=
    exists_card_eq_maxHFCodeCardWithAvg 3 2 (2 - 1) ⟨C₀, hC₀, hC₀ne, havg₀⟩
  have hsumR : ((∑ c ∈ C, hfBallCard c 1 : ℕ) : ℝ) = ((∑ _c ∈ C, 7 : ℕ) : ℝ) := by
    change avgHFBallSize C 1 = 7 at havg
    simpa [← havg] using (card_mul_avgHFBallSize hCne 1).symm
  have hsumN : ∑ c ∈ C, hfBallCard c 1 = ∑ _c ∈ C, 7 := by exact_mod_cast hsumR
  have hall_eq : ∀ c ∈ C, hfBallCard c 1 = 7 := (Finset.sum_eq_sum_iff_of_le fun c hc ↦
    (dna3_ball_one_le_seven ((isHFCode_iff.mp hC).1 c hc)).1).mp hsumN
  have hinj : Set.InjOn (fun c : Fin 3 → Fin 4 ↦ c 0) (C : Set (Fin 3 → Fin 4)) := by
    intro c₁ hc₁ c₂ hc₂ h0; by_contra hne
    have h2 : c₁ 2 = c₂ 2 :=
      ((dna3_ball_one_le_seven ((isHFCode_iff.mp hC).1 c₁ hc₁)).2.mp (hall_eq c₁ hc₁)).symm.trans
        (h0.trans ((dna3_ball_one_le_seven ((isHFCode_iff.mp hC).1 c₂ hc₂)).2.mp (hall_eq c₂ hc₂)))
    have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ c₁ i ≠ c₂ i) ⊆ {1} := by
      intro i hi; fin_cases i <;> simp_all
    have hd1 : hammingDist c₁ c₂ ≤ 1 :=
      (Finset.card_le_card hfilt).trans_eq (Finset.card_singleton 1)
    have hd2 : 2 ≤ hammingDist c₁ c₂ := (isHFCode_iff.mp hC).2 c₁ hc₁ c₂ hc₂ hne; omega
  have hC_le : maxHFCodeCardWithAvg 3 2 (2 - 1) (Fin 4) 7 ≤ 4 := by
    rw [← hcard]; exact (Finset.card_le_card_of_injOn (fun c ↦ c 0)
      (fun _ _ ↦ Finset.mem_univ _) hinj).trans_eq (Finset.card_fin 4)
  have hfloor : Nat.floor (((Fintype.card (Fin 4) * (Fintype.card (Fin 4) - 1) ^ (3 - 1) : ℕ) : ℝ) /
      (7 : ℝ)) = 5 := by rw [Nat.floor_eq_iff (by positivity)]; norm_num
  have hceil : Nat.ceil (((Fintype.card (Fin 4) * (Fintype.card (Fin 4) - 1) ^ (3 - 1) : ℕ) : ℝ) /
      (7 : ℝ)) = 6 := by rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
  exact ⟨hC₀, hC₀ne, havg₀, hC_le, hfloor, hceil, by omega, by omega⟩

/-! ### Bounds on homopolymer free DNA codes (`q = 4`) -/

/-- Numerical enclosure `0.79248 < log_4 3 < 0.79249` for the asymptotic HF DNA code rate bound. -/
theorem logb_four_three_bounds :
    (0.79248 : ℝ) < Real.logb 4 3 ∧ Real.logb 4 3 < (0.79249 : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  rw [Real.logb, hlog4]; have h2log_pos : 0 < 2 * Real.log 2 := by positivity
  exact ⟨(lt_div_iff₀ h2log_pos).mpr (by nlinarith [Real.log_two_lt_d9, Real.log_three_gt_d9]),
    (div_lt_iff₀ h2log_pos).mpr (by nlinarith [Real.log_two_gt_d9, Real.log_three_lt_d9])⟩

/-- For any alphabet `α` of cardinality `4`, every convergent family of eventually nonempty HF codes
has asymptotic rate at most `log_4 3 ∈ (0.79248, 0.79249)`. -/
theorem dna_rate_bound {α : Type*} [Fintype α] [DecidableEq α] (hq : Fintype.card α = 4)
    {d : ℕ → ℕ} {C : ∀ n, Finset (Fin n → α)}
    (hC : ∀ᶠ n in atTop, IsHFCode (d n) (C n) ∧ (C n).Nonempty) {R : ℝ}
    (hR : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.logb (Fintype.card α) ((C n).card : ℝ))
      atTop (𝓝 R)) :
    R ≤ Real.logb 4 3 ∧ (0.79248 : ℝ) < Real.logb 4 3 ∧ Real.logb 4 3 < (0.79249 : ℝ) := by
  have hle := hfCode_asymp_rate_le (by omega : 2 ≤ Fintype.card α) hC hR
  rw [hq] at hle; norm_num at hle; exact ⟨hle, logb_four_three_bounds⟩

/-- Explicit `Fin 4` instantiation of `dna_rate_bound`. -/
theorem dna_rate_bound_fin4 {d : ℕ → ℕ} {C : ∀ n, Finset (Fin n → Fin 4)}
    (hC : ∀ᶠ n in atTop, IsHFCode (d n) (C n) ∧ (C n).Nonempty) {R : ℝ}
    (hR : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.logb (Fintype.card (Fin 4)) ((C n).card : ℝ))
      atTop (𝓝 R)) :
    R ≤ Real.logb 4 3 ∧ (0.79248 : ℝ) < Real.logb 4 3 ∧ Real.logb 4 3 < (0.79249 : ℝ) :=
  dna_rate_bound (Fintype.card_fin 4) hC hR

/-- Unrestricted sphere-packing upper bound specialized to quaternary (`q = 4`) HF codes. -/
theorem dna_upperBound1 {n d : ℕ} (hn : 1 ≤ n) {α : Type*} [Fintype α] [DecidableEq α]
    (hq : Fintype.card α = 4) : maxHFCodeCard n d α ≤
      Nat.floor (((4 * 3 ^ (n - 1) : ℕ) : ℝ) / (minHFBallSize n ((d - 1) / 2) α : ℝ)) := by
  have h := upperBound1 (d := d) hn (by omega : 2 ≤ Fintype.card α); rwa [hq] at h

/-- Minimum-ball-family sphere-packing upper bound specialized to quaternary (`q = 4`) HF codes. -/
theorem dna_upperBound2 {n d : ℕ} (hn : 1 ≤ n) {α : Type*} [Fintype α] [DecidableEq α]
    (hq : Fintype.card α = 4) {cmin : Fin n → α} (hcmin : IsHFSeq cmin) :
    maxHFCodeCardWithMinBall n d ((d - 1) / 2) α cmin ≤
      Nat.floor (((4 * 3 ^ (n - 1) : ℕ) : ℝ) / (hfBallCard cmin ((d - 1) / 2) : ℝ)) := by
  have h := upperBound2 (d := d) hn hcmin; rwa [hq] at h

/-- Average-ball-family sphere-packing upper bound specialized to quaternary (`q = 4`) HF codes. -/
theorem dna_upperBound3 {n d : ℕ} (hn : 1 ≤ n) {α : Type*} [Fintype α] [DecidableEq α]
    (hq : Fintype.card α = 4) {U : ℝ} (hU : 0 < U) :
    maxHFCodeCardWithAvg n d ((d - 1) / 2) α U ≤ Nat.floor (((4 * 3 ^ (n - 1) : ℕ) : ℝ) / U) := by
  have h := upperBound3 (d := d) (α := α) hn hU; rwa [hq] at h

/-- Unrestricted Gilbert–Varshamov lower bound specialized to quaternary (`q = 4`) HF codes. -/
theorem dna_lowerBound1 {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) {α : Type*} [Fintype α]
    [DecidableEq α] (hq : Fintype.card α = 4) :
    Nat.ceil (((4 * 3 ^ (n - 1) : ℕ) : ℝ) / (maxHFBallSize n (d - 1) α : ℝ)) ≤
      maxHFCodeCard n d α := by
  have h := lowerBound1 (d := d) hn hd (by omega : 2 ≤ Fintype.card α); rwa [hq] at h

/-- Maximum-ball-family Gilbert–Varshamov ceiling bound specialized to quaternary (`q = 4`) HF
codes containing an inclusion-maximal `d`-HF code. -/
theorem dna_lowerBound2_of_exists_maximal {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) {α : Type*}
    [Fintype α] [DecidableEq α] (hq : Fintype.card α = 4) {C : Finset (Fin n → α)}
    {cmax : Fin n → α} (hC : IsMaximalHFCode d C) (hcmax : cmax ∈ C)
    (hmax : ∀ c ∈ C, hfBallCard c (d - 1) ≤ hfBallCard cmax (d - 1)) :
    Nat.ceil (((4 * 3 ^ (n - 1) : ℕ) : ℝ) / (hfBallCard cmax (d - 1) : ℝ)) ≤
      maxHFCodeCardWithMaxBall n d (d - 1) α cmax := by
  have h := lowerBound2_of_exists_maximal hn hd hC hcmax hmax; rwa [hq] at h

/-- Average-ball-family Gilbert–Varshamov ceiling bound specialized to quaternary (`q = 4`) HF
codes containing a nonempty inclusion-maximal `d`-HF code with average closed ball size `U`. -/
theorem dna_lowerBound3_of_exists_maximal {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) {α : Type*}
    [Fintype α] [DecidableEq α] (hq : Fintype.card α = 4) {U : ℝ} (hU : 0 < U)
    {C : Finset (Fin n → α)} (hC : IsMaximalHFCode d C) (hCne : C.Nonempty)
    (havg : avgHFBallSize C (d - 1) = U) :
    Nat.ceil (((4 * 3 ^ (n - 1) : ℕ) : ℝ) / U) ≤ maxHFCodeCardWithAvg n d (d - 1) α U := by
  have h := lowerBound3_of_exists_maximal hn hd hU hC hCne havg; rwa [hq] at h

end Papers.arxiv_2305_10741

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shachar Lovett and Jiapeng Zhang, "Fractional
   Certificates for Bounded Functions", lipics-itcs-2023-84, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2023.84. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_84.FractionalDuality
import CslibFrontier.Foundations.Analysis.MarkovBrothersInequality
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Foundations.Data.BitString.Weight
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounding the Integrality Gap and Degree Bounds for Bounded Functions

This module proves the main query-complexity and degree bounds from Section 3.2 and Section 2 of
"Fractional Certificates for Bounded Functions" (`lipics-itcs-2023-84`):

* **Lemma 14**: `BS(f) ≤ 4 * d^2` for any `f : {0, 1}^n → [0, 1]` of degree at most `d`.
* **Lemma 24**: `FBS_{3ε}(f) / √(FBS_ε(f)) ≤ 8 * max(BS_ε(f), 1)` for `ε > 0`.
* **Claim 25 (literal counterexample & repaired bound)**: the literal bound `t ≤ (log_2 n)^4` fails
  at `n = 3` (verified by `claim25_literal_false`), while `t ≤ 3 * (log_2 n)^4` holds for all
  `2 ≤ n` (`claim25_repaired`).
* **Lemma 23**: `∃ t ∈ [1, 3 (log_2 n)^4]`, `FBS_ε(f) ≤ FBS_{ε/t}(f) ≤ 4096 * B_{ε/t}(f)^4`.
* **Theorem 15**: `FC_ε(f) ≤ 331776 * (B(f) / ε)^4 * (log_2 n)^{16}` (for `2 ≤ n`).
* **Theorem 13 / Theorem 2**: `FC_ε(f) ≤ C * d^8 * (log_2 n)^{16} / ε^4` (for `2 ≤ n`).
-/

public section

namespace Papers.lipics_itcs_2023_84

open Cslib Cslib.BitString Cslib.QueryComplexity Finset Polynomial
open scoped BigOperators

/-! ## Lemma 14: Block Sensitivity of Bounded Low-Degree Functions -/

private def flipBlocks {n m : ℕ} (B : Fin m → Block n) (x : BitString n) (y : BitString m) :
    BitString n :=
  flipBlock (({j | y j = true} : Finset (Fin m)).biUnion B) x

private theorem bitVal_flipBlocks_mem_lowDegree {n m : ℕ} {B : Fin m → Block n}
    (hB : Pairwise fun j j' => Disjoint (B j) (B j')) (x : BitString n) (i : Fin n) :
    (fun y => bitVal ℝ (flipBlocks B x y i)) ∈ lowDegree ℝ (Fin m) 1 := by
  by_cases hi : ∃ j, i ∈ B j
  · obtain ⟨j, hj⟩ := hi
    have hmem (y : BitString m) :
        i ∈ ({j | y j = true} : Finset (Fin m)).biUnion B ↔ y j = true := by
      simp only [mem_biUnion, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨j', hj', hij'⟩ => hB.eq (Finset.not_disjoint_iff.2 ⟨i, hij', hj⟩) ▸ hj',
        fun h => ⟨j, h, hj⟩⟩
    have h : (fun y => bitVal ℝ (flipBlocks B x y i)) = fun y => bitVal ℝ (x i ^^ y j) := by
      funext y
      unfold flipBlocks
      by_cases hy : y j = true
      · rw [flipBlock_apply_of_mem ((hmem y).2 hy), hy, Bool.xor_true]
      · rw [flipBlock_apply_of_notMem (mt (hmem y).1 hy), Bool.eq_false_iff.2 hy,
          Bool.xor_false]
    rw [h]
    cases x i
    · simpa using bitVal_mem_lowDegree (R := ℝ) j
    · have := one_sub_mem_lowDegree (bitVal_mem_lowDegree (R := ℝ) j)
      convert this using 1
      funext y
      simp [bitVal_not]
  · push Not at hi
    have h : (fun y => bitVal ℝ (flipBlocks B x y i)) = fun _ => bitVal ℝ (x i) := by
      funext y
      rw [flipBlocks, flipBlock_apply_of_notMem (by simp [hi])]
    rw [h]
    exact const_mem_lowDegree 1 _

private theorem sum_sub_le_two_mul_sq_degree {n d : ℕ} {f : BitString n → ℝ}
    (hf : IsBoundedCube f) (hdeg : HasDegreeLe f d) (x : BitString n)
    {F : Finset (Block n)} (hdisj : (F : Set (Block n)).PairwiseDisjoint id) :
    ∑ B ∈ F, (f (flipBlock B x) - f x) ≤ 2 * (d : ℝ) ^ 2 := by
  classical
  set m := #F
  rcases Nat.eq_zero_or_pos m with hm | hm
  · have hF0 : F = ∅ := Finset.card_eq_zero.mp hm
    simp only [hF0, Finset.sum_empty]
    positivity
  let B : Fin m → Block n := fun j => (F.equivFin.symm j).1
  have hBF (j : Fin m) : B j ∈ F := (F.equivFin.symm j).2
  have hBinj : Function.Injective B := fun j j' h =>
    F.equivFin.symm.injective (Subtype.ext h)
  have hB : Pairwise fun j j' => Disjoint (B j) (B j') := fun j j' hjj =>
    hdisj (hBF j) (hBF j') (hBinj.ne hjj)
  let g : BitString m → ℝ := fun y => f (flipBlocks B x y)
  have hg : g ∈ lowDegree ℝ (Fin m) d :=
    comp_mem_lowDegree (bitVal_flipBlocks_mem_lowDegree hB x) hdeg
  have hgI (y : BitString m) : g y ∈ Set.Icc (0 : ℝ) 1 := hf (flipBlocks B x y)
  obtain ⟨q, hqdeg, hq⟩ := exists_natDegree_le_eval_eq_layerAverage hg
  have hqI (k : ℕ) (hk : k ≤ m) : q.eval (k : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hq k (by rw [Fintype.card_fin]; exact hk), layerAverage]
    exact ⟨le_expect (weightLayer_nonempty hk) fun y _ => (hgI y).1,
      expect_le (weightLayer_nonempty hk) fun y _ => (hgI y).2⟩
  have hq₀ : q.eval 0 = f x := by
    have h0 := hq 0 (Nat.zero_le _)
    rw [Nat.cast_zero] at h0
    rw [h0, layerAverage]
    have hfilt : ({y : BitString m | weight y = 0} : Finset (BitString m)) =
        {fun _ => false} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hw
        funext j
        by_contra hj
        have hjt : y j = true := Bool.eq_true_of_not_eq_false hj
        have hge : 1 ≤ weight y := by
          rw [weight]
          exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjt⟩⟩
        omega
      · rintro rfl
        simp [weight]
    rw [hfilt, Finset.expect_singleton]
    have hem : ({j : Fin m | (fun _ : Fin m => false) j = true} : Finset (Fin m)) = ∅ := by
      ext j; simp
    simp [g, flipBlocks]
  let e1 : Fin m → BitString m := fun j i => decide (i = j)
  have he1_inj : Function.Injective e1 := fun j₁ j₂ h => by
    have hj := congrFun h j₁
    simpa [e1] using hj.symm
  have he1_img : ({y : BitString m | weight y = 1} : Finset (BitString m)) =
      Finset.univ.image e1 := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hw
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hw
      refine ⟨j, ?_⟩
      funext i
      have hi : i ∈ ({k : Fin m | y k = true} : Finset (Fin m)) ↔ i = j := by
        rw [hj, Finset.mem_singleton]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_cases hij : i = j
      · subst hij; simp only [e1, decide_true]; exact (hi.mpr rfl).symm
      · simp only [e1, hij, decide_false]
        exact (Bool.eq_false_iff.mpr fun ht => hij (hi.mp ht)).symm
    · rintro ⟨j, rfl⟩
      rw [weight]
      have hf1 : ({i : Fin m | e1 j i = true} : Finset (Fin m)) = {j} := by
        ext i; simp [e1]
      rw [hf1, Finset.card_singleton]
  have hq₁ : q.eval 1 = (∑ j : Fin m, f (flipBlock (B j) x)) / (m : ℝ) := by
    have h1 := hq 1 (by rw [Fintype.card_fin]; exact hm)
    rw [Nat.cast_one] at h1
    rw [h1, layerAverage, expect_eq_sum_div_card, he1_img,
      Finset.card_image_of_injective Finset.univ he1_inj, Finset.card_univ, Fintype.card_fin,
      Finset.sum_image (fun j₁ _ j₂ _ h => he1_inj h)]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hf1 : ({i : Fin m | e1 j i = true} : Finset (Fin m)) = {j} := by
      ext i; simp [e1]
    simp [g, flipBlocks, hf1]
  have hsum_F : ∑ B' ∈ F, (f (flipBlock B' x) - f x) =
      (m : ℝ) * (q.eval 1 - q.eval 0) := by
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have heq : (∑ B' ∈ F, (f (flipBlock B' x) - f x)) =
        ∑ j : Fin m, (f (flipBlock (B j) x) - f x) := by
      rw [← Finset.sum_coe_sort F fun B' => f (flipBlock B' x) - f x]
      exact (Fintype.sum_equiv F.equivFin.symm _ _ fun j => rfl).symm
    rw [heq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hq₁, hq₀]
    field_simp [hm_ne]
  rw [hsum_F]
  rcases le_or_gt (q.eval 1 - q.eval 0) 0 with hle | hpos
  · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) hle).trans (by positivity)
  · obtain ⟨ξ, hξ, hξq⟩ := exists_hasDerivAt_eq_slope (fun t => q.eval t)
      (fun t => (derivative q).eval t) zero_lt_one q.continuous.continuousOn
      fun t _ => q.hasDerivAt t
    rw [sub_zero, div_one] at hξq
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hc_le : q.eval 1 - q.eval 0 ≤ 1 := by
      have h1 := (hqI 1 hm).2
      have h0 := (hqI 0 (Nat.zero_le _)).1
      rw [Nat.cast_one] at h1
      rw [Nat.cast_zero] at h0
      linarith
    have hmark := Polynomial.mul_le_sq_mul_of_le_abs_eval_derivative hqdeg hm hqI
      (ξ := ξ) (c := q.eval 1 - q.eval 0) ⟨hξ.1.le, hξ.2.le.trans hm1⟩ hpos.le
      (by rw [hξq]; exact le_abs_self _)
    have hmul_comm : (m : ℝ) * (q.eval 1 - q.eval 0) = (q.eval 1 - q.eval 0) * (m : ℝ) := by ring
    rw [hmul_comm]
    refine hmark.trans ?_
    rw [sub_zero]
    nlinarith [sq_nonneg (d : ℝ)]

/-- **Lemma 14**: For any `[0, 1]`-valued function `f : {0, 1}^n → [0, 1]` of degree at most `d`,
`BS(f) ≤ 4 * d^2`. -/
theorem bs_le_four_mul_sq_degree {n d : ℕ} {f : BitString n → ℝ}
    (hf : IsBoundedCube f) (hdeg : HasDegreeLe f d) :
    bs f ≤ 4 * (d : ℝ) ^ 2 := by
  classical
  rw [bs_le_iff]
  intro x
  rw [bsAt_le_iff]
  intro F hFdisj
  let Fpos : Finset (Block n) := F.filter fun B => f x ≤ f (flipBlock B x)
  let Fneg : Finset (Block n) := F.filter fun B => f (flipBlock B x) < f x
  have hdisj_pos : (Fpos : Set (Block n)).PairwiseDisjoint id :=
    hFdisj.subset (Finset.filter_subset _ F)
  have hdisj_neg : (Fneg : Set (Block n)).PairwiseDisjoint id :=
    hFdisj.subset (Finset.filter_subset _ F)
  have hpart : ∑ B ∈ F, |f x - f (flipBlock B x)| =
      (∑ B ∈ Fpos, |f x - f (flipBlock B x)|) + (∑ B ∈ Fneg, |f x - f (flipBlock B x)|) := by
    have hdisj_pn : Disjoint Fpos Fneg := Finset.disjoint_left.mpr fun B h1 h2 => by
      simp only [Fpos, Fneg, Finset.mem_filter] at h1 h2
      linarith
    have hunion : Fpos ∪ Fneg = F := by
      ext B
      simp only [Fpos, Fneg, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro hB
        rcases le_or_gt (f x) (f (flipBlock B x)) with h | h
        · exact Or.inl ⟨hB, h⟩
        · exact Or.inr ⟨hB, h⟩
    rw [← Finset.sum_union hdisj_pn, hunion]
  have hsum_pos : ∑ B ∈ Fpos, |f x - f (flipBlock B x)| ≤ 2 * (d : ℝ) ^ 2 := by
    have heq : (∑ B ∈ Fpos, |f x - f (flipBlock B x)|) =
        ∑ B ∈ Fpos, (f (flipBlock B x) - f x) := by
      refine Finset.sum_congr rfl fun B hB => ?_
      have hle := (Finset.mem_filter.mp hB).2
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
    rw [heq]
    exact sum_sub_le_two_mul_sq_degree hf hdeg x hdisj_pos
  have hf1 : IsBoundedCube (fun z => 1 - f z) := fun z =>
    ⟨sub_nonneg.mpr (hf z).2, by linarith [(hf z).1]⟩
  have hdeg1 : HasDegreeLe (fun z => 1 - f z) d := one_sub_mem_lowDegree hdeg
  have hsum_neg : ∑ B ∈ Fneg, |f x - f (flipBlock B x)| ≤ 2 * (d : ℝ) ^ 2 := by
    have heq : (∑ B ∈ Fneg, |f x - f (flipBlock B x)|) =
        ∑ B ∈ Fneg, ((1 - f (flipBlock B x)) - (1 - f x)) := by
      refine Finset.sum_congr rfl fun B hB => ?_
      have hlt := (Finset.mem_filter.mp hB).2
      rw [abs_of_nonneg (sub_nonneg.mpr hlt.le)]
      ring
    rw [heq]
    exact sum_sub_le_two_mul_sq_degree hf1 hdeg1 x hdisj_neg
  linarith

/-! ## Lemma 24: Gap Amplification via Pairwise Intersections -/

private theorem flipBlock_flipBlock_symmDiff {n : ℕ} (A B : Block n) (x : BitString n) :
    flipBlock A (flipBlock B x) = flipBlock (symmDiff A B) x := by
  funext ℓ
  by_cases hA : ℓ ∈ A <;> by_cases hB : ℓ ∈ B
  · rw [flipBlock_apply_of_mem hA, flipBlock_apply_of_mem hB, Bool.not_not,
      flipBlock_apply_of_notMem (by simp [mem_symmDiff, hA, hB])]
  · rw [flipBlock_apply_of_mem hA, flipBlock_apply_of_notMem hB,
      flipBlock_apply_of_mem (by simp [mem_symmDiff, hA, hB])]
  · rw [flipBlock_apply_of_notMem hA, flipBlock_apply_of_mem hB,
      flipBlock_apply_of_mem (by simp [mem_symmDiff, hA, hB])]
  · rw [flipBlock_apply_of_notMem hA, flipBlock_apply_of_notMem hB,
      flipBlock_apply_of_notMem (by simp [mem_symmDiff, hA, hB])]

private def pairInterWithout {n k : ℕ} (y : Fin k → Block n) (r : Fin k) : Block n :=
  Finset.univ.biUnion fun p : {p : Fin k × Fin k // p.1 ≠ p.2 ∧ p.1 ≠ r ∧ p.2 ≠ r} =>
    y p.1.1 ∩ y p.1.2

private theorem symmDiff_sdiff_pairInter {n k : ℕ} (y : Fin k → Block n) (r : Fin k) :
    symmDiff (y r \ pairInter y) (pairInter y) =
      symmDiff (pairInterWithout y r \ y r) (y r) := by
  classical
  have hmem_pi : ∀ ℓ : Fin n, ℓ ∈ pairInter y ↔
      ∃ a b : Fin k, a ≠ b ∧ ℓ ∈ y a ∧ ℓ ∈ y b := fun _ => mem_pairInter
  have hmem_piw : ∀ ℓ : Fin n, ℓ ∈ pairInterWithout y r ↔
      ∃ a b : Fin k, a ≠ b ∧ a ≠ r ∧ b ≠ r ∧ ℓ ∈ y a ∧ ℓ ∈ y b := fun ℓ => by
    simp only [pairInterWithout, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter,
      Subtype.exists, Prod.exists]
    exact ⟨fun ⟨a, b, ⟨h1, h2, h3⟩, ha, hb⟩ => ⟨a, b, h1, h2, h3, ha, hb⟩,
      fun ⟨a, b, h1, h2, h3, ha, hb⟩ => ⟨a, b, ⟨h1, h2, h3⟩, ha, hb⟩⟩
  ext ℓ
  rw [mem_symmDiff, mem_symmDiff, Finset.mem_sdiff, Finset.mem_sdiff, hmem_pi, hmem_piw]
  by_cases hr : ℓ ∈ y r
  · by_cases he : ∃ a b : Fin k, a ≠ b ∧ ℓ ∈ y a ∧ ℓ ∈ y b
    · constructor
      · intro _; right; exact ⟨hr, fun h => absurd hr h.2⟩
      · intro _; right; exact ⟨he, fun h => absurd he h.2⟩
    · constructor
      · intro _; right; exact ⟨hr, fun h => absurd hr h.2⟩
      · intro _; left; exact ⟨⟨hr, he⟩, he⟩
  · constructor
    · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
      · exact absurd h1.1 hr
      · left
        rcases h1 with ⟨a, b, hab, ha, hb⟩
        exact ⟨⟨⟨a, b, hab, fun h => hr (h ▸ ha), fun h => hr (h ▸ hb), ha, hb⟩, hr⟩, hr⟩
    · rintro (⟨⟨⟨a, b, hab, _, _, ha, hb⟩, _⟩, _⟩ | ⟨h1, _⟩)
      · right; exact ⟨⟨a, b, hab, ha, hb⟩, fun h => hr h.1⟩
      · exact absurd h1 hr

private theorem pairInterWithout_insertNth {n m : ℕ} (r : Fin (m + 1)) (B : Block n)
    (y' : Fin m → Block n) :
    pairInterWithout (Fin.insertNth r B y') r = pairInter y' := by
  classical
  ext ℓ
  rw [mem_pairInter]
  simp only [pairInterWithout, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_inter, Subtype.exists, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨hab, har, hbr⟩, ha, hb⟩
    obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq har
    obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hbr
    have ha'b' : a' ≠ b' := fun h => hab (congrArg r.succAbove h)
    exact ⟨a', b', ha'b', by simpa [Fin.insertNth_apply_succAbove] using ha,
      by simpa [Fin.insertNth_apply_succAbove] using hb⟩
  · rintro ⟨a', b', hab, ha', hb'⟩
    exact ⟨r.succAbove a', r.succAbove b', ⟨(Fin.succAbove_right_injective).ne hab,
      Fin.succAbove_ne r a', Fin.succAbove_ne r b'⟩,
      by simpa [Fin.insertNth_apply_succAbove] using ha',
      by simpa [Fin.insertNth_apply_succAbove] using hb'⟩

/-- **Lemma 24**: For any function `f : {0, 1}^n → ℝ` and `ε > 0`,
`FBS_{3ε}(f) / √(FBS_ε(f)) ≤ 8 * max (BS_ε(f)) 1`. -/
theorem fbsEps_div_sqrt_le_bsEps {n : ℕ} (f : BitString n → ℝ) {ε : ℝ} (hε : 0 < ε) :
    fbsEps f (3 * ε) / Real.sqrt (fbsEps f ε) ≤ 8 * max (bsEps f ε : ℝ) 1 := by
  classical
  set p : ℝ := fbsEps f (3 * ε)
  set q : ℝ := fbsEps f ε
  by_cases hsmall : p / Real.sqrt q ≤ 4
  · have hmax : (1 : ℝ) ≤ max (bsEps f ε : ℝ) 1 := le_max_right _ _
    linarith
  push Not at hsmall
  have hsqrt_pos : 0 < Real.sqrt q := by
    by_contra hle
    push Not at hle
    have h0 : Real.sqrt q = 0 := le_antisymm hle (Real.sqrt_nonneg _)
    rw [h0, div_zero] at hsmall
    linarith
  have hq_pos : 0 < q := by
    by_contra hq0
    push Not at hq0
    rw [Real.sqrt_eq_zero_of_nonpos hq0] at hsqrt_pos
    exact lt_irrefl _ hsqrt_pos
  have hp_pos : 0 < p := by
    by_contra hp0
    push Not at hp0
    have hdiv0 : p / Real.sqrt q ≤ 0 := div_nonpos_of_nonpos_of_nonneg hp0 hsqrt_pos.le
    linarith
  obtain ⟨x, hxp⟩ := exists_eq_measureMax (fbsEpsAt f (3 * ε))
  have hxp' : fbsEpsAt f (3 * ε) x = p := hxp
  have hxS₃ : (sensBlocksEps f (3 * ε) x).Nonempty := by
    by_contra hne
    have hp0 : fbsEpsAt f (3 * ε) x = 0 := fbsEpsAt_eq_zero hne
    rw [hxp'] at hp0
    linarith
  have hn : 0 < n := pos_of_mem_sensBlocksEps_nonempty (by linarith) hxS₃
  set S₃ := sensBlocksEps f (3 * ε) x
  obtain ⟨p₀, ν, _, hp₀_nn, hν_dist, hν_smooth, _, _, hpS₃, _⟩ :=
    exists_optimal_smooth_cover hn hxS₃
  have hp₀_pos : 0 < p₀ := by
    have h := inv_card_le_pSmooth hn hxS₃ (empty_notMem_sensBlocksEps (by linarith) x)
    rw [hpS₃] at h
    exact lt_of_lt_of_le (by positivity) h
  have hp_eq : p = p₀⁻¹ := by
    rw [← hxp', fbsEpsAt_eq_of_nonempty hxS₃, hpS₃]
  have hp₀_eq : p₀ = p⁻¹ := by rw [hp_eq, inv_inv]
  have hinvq_le : ∀ w : BitString n, (sensBlocksEps f ε w).Nonempty →
      q⁻¹ ≤ pSmooth (sensBlocksEps f ε w) := by
    intro w hw
    have hle : fbsEpsAt f ε w ≤ q := fbsEpsAt_le_fbsEps f ε w
    have hpSw_pos : 0 < pSmooth (sensBlocksEps f ε w) := by
      have h := inv_card_le_pSmooth hn hw (empty_notMem_sensBlocksEps hε w)
      exact lt_of_lt_of_le (by positivity) h
    have hinv : (pSmooth (sensBlocksEps f ε w))⁻¹ ≤ q := by
      rwa [← fbsEpsAt_eq_of_nonempty hw]
    exact (inv_le_comm₀ hpSw_pos hq_pos).mp hinv
  obtain ⟨k, hk_def⟩ : ∃ k : ℕ, k = Nat.floor (p / (2 * Real.sqrt q)) := ⟨_, rfl⟩
  have hk_gt2 : (2 : ℝ) < p / (2 * Real.sqrt q) := by
    rw [lt_div_iff₀ (by positivity)]
    have := (lt_div_iff₀ hsqrt_pos).mp hsmall
    linarith
  have hk_ge2 : 2 ≤ k := hk_def ▸ Nat.le_floor (by norm_num; linarith)
  have hk_pos : 0 < k := by omega
  have hk_le : (k : ℝ) ≤ p / (2 * Real.sqrt q) := hk_def ▸ Nat.floor_le (by positivity)
  have hk_lt_succ : p / (2 * Real.sqrt q) < (k : ℝ) + 1 := hk_def ▸ Nat.lt_floor_add_one _
  set δ : ℝ := (p₀ * k) ^ 2 * q
  have hδ_nn : 0 ≤ δ := by positivity
  have hδ_le : δ ≤ 1 / 4 := by
    have hpk : p₀ * k ≤ 1 / (2 * Real.sqrt q) := by
      rw [hp₀_eq]
      calc
        p⁻¹ * (k : ℝ) ≤ p⁻¹ * (p / (2 * Real.sqrt q)) :=
          mul_le_mul_of_nonneg_left hk_le (inv_pos.mpr hp_pos).le
        _ = 1 / (2 * Real.sqrt q) := by field_simp [hp_pos.ne']
    have hpk_sq : (p₀ * k) ^ 2 ≤ (1 / (2 * Real.sqrt q)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hp₀_nn (Nat.cast_nonneg k)) hpk 2
    have hsq : (1 / (2 * Real.sqrt q)) ^ 2 * q = 1 / 4 := by
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hq_pos.le]
      field_simp [hq_pos.ne']
      ring
    calc
      δ = (p₀ * k) ^ 2 * q := rfl
      _ ≤ (1 / (2 * Real.sqrt q)) ^ 2 * q := mul_le_mul_of_nonneg_right hpk_sq hq_pos.le
      _ = 1 / 4 := hsq
  let μ : (Fin k → Block n) → ℝ := fun y => ∏ r : Fin k, ν (y r)
  have hμ_nn : ∀ y, 0 ≤ μ y := fun y => Finset.prod_nonneg fun r _ => hν_dist.1 (y r)
  have hμ_sum : ∑ y : Fin k → Block n, μ y = 1 := by
    rw [← Fintype.sum_pow ν k, hν_dist.2.1, one_pow]
  have hS₀_prob : (∑ y : Fin k → Block n with pairInter y ∈ sensBlocksEps f ε x, μ y) ≤ δ := by
    have heq : (∑ y : Fin k → Block n with pairInter y ∈ sensBlocksEps f ε x, μ y) =
        ∑ B ∈ sensBlocksEps f ε x, pairInterDist ν k B := by
      simp_rw [pairInterDist_apply]
      rw [Finset.sum_filter, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : pairInter y ∈ sensBlocksEps f ε x
      · simp [μ, hy]
      · simp [μ, hy]
    rw [heq]
    by_cases hne0 : (sensBlocksEps f ε x).Nonempty
    · exact prob_mem_le_div_of_smooth hn (inv_pos.mpr hq_pos) (hinvq_le x hne0)
        (isProbDistOn_pairInterDist hν_dist k) (isSmoothOn_pairInterDist hν_dist hν_smooth hp₀_nn k)
        (by positivity) |>.trans_eq (by rw [div_inv_eq_mul])
    · have hem : sensBlocksEps f ε x = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne0
      rw [hem, Finset.sum_empty]
      exact hδ_nn
  have hS_rem_prob : ∀ r : Fin k,
      (∑ y : Fin k → Block n with
        (pairInterWithout y r \ y r) ∈ sensBlocksEps f ε (flipBlock (y r) x), μ y) ≤ δ := by
    obtain ⟨m, hm_succ⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
    have hperm : ∀ {k' : ℕ} (_hk' : m + 1 = k') (r' : Fin k'),
        (∑ y : Fin k' → Block n with
          (pairInterWithout y r' \ y r') ∈ sensBlocksEps f ε (flipBlock (y r') x),
            ∏ i : Fin k', ν (y i)) ≤ δ := by
      rintro _ rfl r'
      let eIns := Fin.insertNthEquiv (fun _ : Fin (m + 1) => Block n) r'
      have heq_sum : (∑ p' : Block n × (Fin m → Block n),
          if (pairInter p'.2 \ p'.1) ∈ sensBlocksEps f ε (flipBlock p'.1 x)
          then ν p'.1 * ∏ j : Fin m, ν (p'.2 j) else 0) =
          ∑ y : Fin (m + 1) → Block n,
            if (pairInterWithout y r' \ y r') ∈ sensBlocksEps f ε (flipBlock (y r') x)
            then ∏ i : Fin (m + 1), ν (y i) else 0 := by
        refine Fintype.sum_equiv eIns _ _ fun p' => ?_
        cases p' with
        | mk B y' =>
          have hP : (pairInter y' \ B) ∈ sensBlocksEps f ε (flipBlock B x) ↔
              (pairInterWithout (eIns (B, y')) r' \ eIns (B, y') r') ∈
                sensBlocksEps f ε (flipBlock (eIns (B, y') r') x) := by
            dsimp only [eIns, Fin.insertNthEquiv_apply]
            rw [Fin.insertNth_apply_same (α := fun _ => Block n), pairInterWithout_insertNth]
          by_cases h : (pairInter y' \ B) ∈ sensBlocksEps f ε (flipBlock B x)
          · have h' := hP.mp h
            simp only [h, h', ↓reduceIte]
            symm
            rw [Fin.prod_univ_succAbove (fun i => ν (eIns (B, y') i)) r']
            dsimp only [eIns, Fin.insertNthEquiv_apply]
            simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
          · have h' := mt hP.mpr h
            simp only [h, h', ↓reduceIte]
      calc
        ∑ y : Fin (m + 1) → Block n with
            (pairInterWithout y r' \ y r') ∈ sensBlocksEps f ε (flipBlock (y r') x),
              ∏ i : Fin (m + 1), ν (y i)
            = ∑ y : Fin (m + 1) → Block n,
                if (pairInterWithout y r' \ y r') ∈ sensBlocksEps f ε (flipBlock (y r') x)
                then ∏ i : Fin (m + 1), ν (y i) else 0 := Finset.sum_filter _ _
        _ = ∑ p' : Block n × (Fin m → Block n),
              if (pairInter p'.2 \ p'.1) ∈ sensBlocksEps f ε (flipBlock p'.1 x)
              then ν p'.1 * ∏ j : Fin m, ν (p'.2 j) else 0 := heq_sum.symm
        _ = ∑ B : Block n, ∑ y' : Fin m → Block n,
              if (pairInter y' \ B) ∈ sensBlocksEps f ε (flipBlock B x)
              then ν B * ∏ j : Fin m, ν (y' j) else 0 := Fintype.sum_prod_type _
        _ ≤ ∑ B : Block n, ν B * δ := ?_
        _ = (∑ B : Block n, ν B) * δ := by rw [← Finset.sum_mul]
        _ = δ := by rw [hν_dist.2.1, one_mul]
      refine Finset.sum_le_sum fun B _ => ?_
      have hfac : (∑ y' : Fin m → Block n,
          if (pairInter y' \ B) ∈ sensBlocksEps f ε (flipBlock B x)
          then ν B * ∏ j : Fin m, ν (y' j) else 0) =
          ν B * ∑ y' : Fin m → Block n with
            (pairInter y' \ B) ∈ sensBlocksEps f ε (flipBlock B x), ∏ j : Fin m, ν (y' j) := by
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y' _ => ?_
        split_ifs <;> ring
      rw [hfac]
      refine mul_le_mul_of_nonneg_left ?_ (hν_dist.1 B)
      let DB : Block n → ℝ := fun A =>
        ∑ y' : Fin m → Block n with pairInter y' \ B = A, ∏ j : Fin m, ν (y' j)
      have hDB_dist : IsProbDistOn DB Finset.univ := by
        refine ⟨fun A => Finset.sum_nonneg fun y' _ => Finset.prod_nonneg fun j _ =>
          hν_dist.1 (y' j), ?_, fun _ h => absurd (Finset.mem_univ _) h⟩
        simp only [DB, Finset.sum_filter]
        rw [Finset.sum_comm]
        have hcol : (∑ y' : Fin m → Block n, ∑ A : Block n,
            if pairInter y' \ B = A then ∏ j : Fin m, ν (y' j) else 0) =
            ∑ y' : Fin m → Block n, ∏ j : Fin m, ν (y' j) :=
          Finset.sum_congr rfl fun y' _ => by simp
        rw [hcol, ← Fintype.sum_pow ν m, hν_dist.2.1, one_pow]
      have hDB_smooth : IsSmoothOn DB ((p₀ * k) ^ 2) := by
        intro ℓ
        have hsub1 : (∑ A with ℓ ∈ A, DB A) =
            ∑ y' : Fin m → Block n with ℓ ∈ pairInter y' \ B, ∏ j : Fin m, ν (y' j) := by
          simp only [DB, Finset.sum_filter]
          have hin : (∑ A : Block n, if ℓ ∈ A then
              ∑ y' : Fin m → Block n, (if pairInter y' \ B = A then ∏ j, ν (y' j) else 0)
              else 0) =
              ∑ A : Block n, ∑ y' : Fin m → Block n,
                if ℓ ∈ A ∧ pairInter y' \ B = A then ∏ j, ν (y' j) else 0 :=
            Finset.sum_congr rfl fun A _ => by by_cases hℓ : ℓ ∈ A <;> simp [hℓ]
          rw [hin, Finset.sum_comm]
          refine Finset.sum_congr rfl fun y' _ => ?_
          by_cases hℓy : ℓ ∈ pairInter y' \ B
          · have : (∑ A : Block n, if ℓ ∈ A ∧ pairInter y' \ B = A then
                ∏ j, ν (y' j) else 0) =
                ∑ A : Block n, if pairInter y' \ B = A then ∏ j, ν (y' j) else 0 :=
              Finset.sum_congr rfl fun A _ => by
                by_cases hA : pairInter y' \ B = A
                · subst hA; simp [hℓy]
                · simp [hA]
            rw [this]; simp [hℓy]
          · have : (∑ A : Block n, if ℓ ∈ A ∧ pairInter y' \ B = A then
                ∏ j, ν (y' j) else 0) = 0 :=
              Finset.sum_eq_zero fun A _ => by
                by_cases hA : pairInter y' \ B = A
                · subst hA; simp [hℓy]
                · simp [hA]
            rw [this]; simp [hℓy]
        have hsub2 : (∑ y' : Fin m → Block n with ℓ ∈ pairInter y' \ B, ∏ j, ν (y' j)) ≤
            ∑ y' : Fin m → Block n with ℓ ∈ pairInter y', ∏ j, ν (y' j) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun y' _ _ =>
            Finset.prod_nonneg fun j _ => hν_dist.1 (y' j))
          intro y' hy'
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ((Finset.mem_filter.mp hy').2 |> Finset.mem_sdiff.mp).1⟩
        have hsub3 : (∑ y' : Fin m → Block n with ℓ ∈ pairInter y', ∏ j, ν (y' j)) =
            ∑ A with ℓ ∈ A, pairInterDist ν m A := by
          rw [Finset.sum_filter (s := (Finset.univ : Finset (Fin m → Block n)))]
          conv_rhs => rw [Finset.sum_filter]
          simp_rw [pairInterDist_apply]
          have hin : (∑ A : Block n, if ℓ ∈ A then
              ∑ y' : Fin m → Block n, (if pairInter y' = A then ∏ j, ν (y' j) else 0)
              else 0) =
              ∑ A : Block n, ∑ y' : Fin m → Block n,
                if ℓ ∈ A ∧ pairInter y' = A then ∏ j, ν (y' j) else 0 :=
            Finset.sum_congr rfl fun A _ => by by_cases hℓ : ℓ ∈ A <;> simp [hℓ]
          rw [hin, Finset.sum_comm]
          refine Finset.sum_congr rfl fun y' _ => ?_
          by_cases hℓy : ℓ ∈ pairInter y'
          · have : (∑ A : Block n, if ℓ ∈ A ∧ pairInter y' = A then
                ∏ j, ν (y' j) else 0) =
                ∑ A : Block n, if pairInter y' = A then ∏ j, ν (y' j) else 0 :=
              Finset.sum_congr rfl fun A _ => by
                by_cases hA : pairInter y' = A
                · subst hA; simp [hℓy]
                · simp [hA]
            rw [this]; simp [hℓy]
          · have : (∑ A : Block n, if ℓ ∈ A ∧ pairInter y' = A then
                ∏ j, ν (y' j) else 0) = 0 :=
              Finset.sum_eq_zero fun A _ => by
                by_cases hA : pairInter y' = A
                · subst hA; simp [hℓy]
                · simp [hA]
            rw [this]; simp [hℓy]
        have hsm := isSmoothOn_pairInterDist hν_dist hν_smooth hp₀_nn m ℓ
        have hmk : (p₀ * (m : ℝ)) ^ 2 ≤ (p₀ * (k : ℝ)) ^ 2 := by
          refine pow_le_pow_left₀ (mul_nonneg hp₀_nn (Nat.cast_nonneg m)) ?_ 2
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show m ≤ k by omega)) hp₀_nn
        exact hsub1.le.trans (hsub2.trans (hsub3.le.trans (hsm.trans hmk)))
      have heqDB : (∑ y' : Fin m → Block n with
          (pairInter y' \ B) ∈ sensBlocksEps f ε (flipBlock B x), ∏ j : Fin m, ν (y' j)) =
          ∑ A ∈ sensBlocksEps f ε (flipBlock B x), DB A := by
        simp only [DB, Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y' _ => ?_
        by_cases hy : (pairInter y' \ B) ∈ sensBlocksEps f ε (flipBlock B x)
        · simp [hy]
        · simp [hy]
      rw [heqDB]
      by_cases hneB : (sensBlocksEps f ε (flipBlock B x)).Nonempty
      · exact prob_mem_le_div_of_smooth hn (inv_pos.mpr hq_pos)
          (hinvq_le (flipBlock B x) hneB) hDB_dist hDB_smooth (by positivity) |>.trans_eq
          (by rw [div_inv_eq_mul])
      · have hem : sensBlocksEps f ε (flipBlock B x) = ∅ :=
          Finset.not_nonempty_iff_eq_empty.mp hneB
        rw [hem, Finset.sum_empty]
        exact hδ_nn
    exact fun r => hperm hm_succ.symm r
  let good : (Fin k → Block n) → ℕ := fun y =>
    #(Finset.univ.filter fun r : Fin k =>
      (y r \ pairInter y) ∈ sensBlocksEps f ε (flipBlock (pairInter y) x))
  have hpoint : ∀ y : Fin k → Block n, (∀ r : Fin k, y r ∈ S₃) →
      (k : ℝ) ≤ (good y : ℝ) +
        (if pairInter y ∈ sensBlocksEps f ε x then (k : ℝ) else 0) +
        ∑ r : Fin k, if (pairInterWithout y r \ y r) ∈ sensBlocksEps f ε (flipBlock (y r) x)
          then (1 : ℝ) else 0 := by
    intro y hyS₃
    have hcard_le : k ≤ good y +
        (if pairInter y ∈ sensBlocksEps f ε x then k else 0) +
        #(Finset.univ.filter fun r : Fin k =>
          (pairInterWithout y r \ y r) ∈ sensBlocksEps f ε (flipBlock (y r) x)) := by
      by_cases he0 : pairInter y ∈ sensBlocksEps f ε x
      · simp [he0]; omega
      · simp only [he0, ↓reduceIte, add_zero]
        have huniv : Finset.univ ⊆
            (Finset.univ.filter fun r : Fin k =>
              (y r \ pairInter y) ∈ sensBlocksEps f ε (flipBlock (pairInter y) x)) ∪
            (Finset.univ.filter fun r : Fin k =>
              (pairInterWithout y r \ y r) ∈ sensBlocksEps f ε (flipBlock (y r) x)) := by
          intro r _
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hrem :
              (pairInterWithout y r \ y r) ∈ sensBlocksEps f ε (flipBlock (y r) x)
          · exact Or.inr hrem
          · left
            rw [mem_sensBlocksEps] at he0 hrem ⊢
            push Not at he0 hrem
            have hyr := mem_sensBlocksEps.mp (hyS₃ r)
            have hsw : flipBlock (y r \ pairInter y) (flipBlock (pairInter y) x) =
                flipBlock (pairInterWithout y r \ y r) (flipBlock (y r) x) := by
              rw [flipBlock_flipBlock_symmDiff, flipBlock_flipBlock_symmDiff,
                symmDiff_sdiff_pairInter]
            rw [hsw]
            have h1 := abs_sub_le (f (flipBlock (y r) x))
              (f (flipBlock (pairInterWithout y r \ y r) (flipBlock (y r) x))) (f x)
            have h2 := abs_sub_le
              (f (flipBlock (pairInterWithout y r \ y r) (flipBlock (y r) x)))
              (f (flipBlock (pairInter y) x)) (f x)
            rw [abs_sub_comm (f (flipBlock (y r) x))
              (f (flipBlock (pairInterWithout y r \ y r) (flipBlock (y r) x)))] at h1
            linarith
        have hle := (Finset.card_le_card huniv).trans (Finset.card_union_le _ _)
        simpa [good] using hle
    have hcard_real : (k : ℝ) ≤ (good y : ℝ) +
        (if pairInter y ∈ sensBlocksEps f ε x then (k : ℝ) else 0) +
        ((Finset.univ.filter fun r : Fin k =>
          (pairInterWithout y r \ y r) ∈ sensBlocksEps f ε (flipBlock (y r) x)).card : ℝ) := by
      exact_mod_cast hcard_le
    refine hcard_real.trans_eq ?_
    rw [Finset.card_filter]
    simp
  have hsum_good : (k : ℝ) / 2 ≤ ∑ y : Fin k → Block n, μ y * (good y : ℝ) := by
    have hsum_all : (k : ℝ) ≤ (∑ y : Fin k → Block n, μ y * (good y : ℝ)) +
        (∑ y : Fin k → Block n,
          μ y * (if pairInter y ∈ sensBlocksEps f ε x then (k : ℝ) else 0)) +
        ∑ r : Fin k, ∑ y : Fin k → Block n,
          μ y * (if (pairInterWithout y r \ y r) ∈ sensBlocksEps f ε (flipBlock (y r) x)
            then (1 : ℝ) else 0) := by
      have hk1 : (k : ℝ) = ∑ y : Fin k → Block n, μ y * (k : ℝ) := by
        rw [← Finset.sum_mul, hμ_sum, one_mul]
      have hcomm :
          (∑ r : Fin k, ∑ y : Fin k → Block n,
            μ y * (if (pairInterWithout y r \ y r) ∈ sensBlocksEps f ε (flipBlock (y r) x)
              then (1 : ℝ) else 0)) =
          ∑ y : Fin k → Block n, ∑ r : Fin k,
            μ y * (if (pairInterWithout y r \ y r) ∈ sensBlocksEps f ε (flipBlock (y r) x)
              then (1 : ℝ) else 0) := Finset.sum_comm
      conv_lhs => rw [hk1]
      rw [hcomm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases hyS₃ : ∀ r : Fin k, y r ∈ S₃
      · have hp := mul_le_mul_of_nonneg_left (hpoint y hyS₃) (hμ_nn y)
        refine hp.trans_eq ?_
        rw [mul_add, mul_add, ← Finset.mul_sum]
      · push Not at hyS₃
        obtain ⟨r₀, hr₀⟩ := hyS₃
        have hμ0 : μ y = 0 := Finset.prod_eq_zero (Finset.mem_univ r₀) (hν_dist.2.2 _ hr₀)
        simp [hμ0]
    have hbad0 : (∑ y : Fin k → Block n,
        μ y * (if pairInter y ∈ sensBlocksEps f ε x then (k : ℝ) else 0)) ≤ (k : ℝ) * δ := by
      have heq : (∑ y : Fin k → Block n,
          μ y * (if pairInter y ∈ sensBlocksEps f ε x then (k : ℝ) else 0)) =
          (k : ℝ) * ∑ y : Fin k → Block n with pairInter y ∈ sensBlocksEps f ε x, μ y := by
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hS₀_prob (Nat.cast_nonneg k)
    have hbad1 : (∑ r : Fin k, ∑ y : Fin k → Block n,
        μ y * (if (pairInterWithout y r \ y r) ∈ sensBlocksEps f ε (flipBlock (y r) x)
          then (1 : ℝ) else 0)) ≤ (k : ℝ) * δ := by
      calc
        ∑ r : Fin k, ∑ y : Fin k → Block n,
            μ y * (if (pairInterWithout y r \ y r) ∈ sensBlocksEps f ε (flipBlock (y r) x)
              then (1 : ℝ) else 0)
            = ∑ r : Fin k, ∑ y : Fin k → Block n with
                (pairInterWithout y r \ y r) ∈ sensBlocksEps f ε (flipBlock (y r) x), μ y := by
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
        _ ≤ ∑ _r : Fin k, δ := Finset.sum_le_sum fun r _ => hS_rem_prob r
        _ = (k : ℝ) * δ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith [show (k : ℝ) * δ ≤ (k : ℝ) * (1 / 4) from
      mul_le_mul_of_nonneg_left hδ_le (Nat.cast_nonneg k)]
  have hexists_y : ∃ y : Fin k → Block n, (k : ℝ) / 2 ≤ (good y : ℝ) := by
    by_contra hno
    push Not at hno
    have hlt : ∑ y : Fin k → Block n, μ y * (good y : ℝ) <
        ∑ y : Fin k → Block n, μ y * ((k : ℝ) / 2) := by
      have hle_all : ∀ y : Fin k → Block n, μ y * (good y : ℝ) ≤ μ y * ((k : ℝ) / 2) := fun y =>
        mul_le_mul_of_nonneg_left (hno y).le (hμ_nn y)
      obtain ⟨y₀, _, hy₀⟩ : ∃ y₀ ∈ (Finset.univ : Finset (Fin k → Block n)), 0 < μ y₀ := by
        by_contra hzero
        push Not at hzero
        have h0 : ∑ y : Fin k → Block n, μ y = 0 :=
          Finset.sum_eq_zero fun y hy => le_antisymm (hzero y hy) (hμ_nn y)
        linarith
      exact Finset.sum_lt_sum (fun y _ => hle_all y)
        ⟨y₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (hno y₀) hy₀⟩
    have hrhs : ∑ y : Fin k → Block n, μ y * ((k : ℝ) / 2) = (k : ℝ) / 2 := by
      rw [← Finset.sum_mul, hμ_sum, one_mul]
    linarith
  obtain ⟨y, hy_good⟩ := hexists_y
  let I : Finset (Fin k) := Finset.univ.filter fun r =>
    (y r \ pairInter y) ∈ sensBlocksEps f ε (flipBlock (pairInter y) x)
  let F : Finset (Block n) := I.image fun r => y r \ pairInter y
  have hF_sens : IsDisjointSensFamily f ε (flipBlock (pairInter y) x) F := by
    refine ⟨fun B hB => ?_, ?_⟩
    · rcases Finset.mem_image.mp hB with ⟨r, hr, rfl⟩
      exact (Finset.mem_filter.mp hr).2
    · rintro B₁ hB₁ B₂ hB₂ hne
      rcases Finset.mem_image.mp hB₁ with ⟨r₁, _, rfl⟩
      rcases Finset.mem_image.mp hB₂ with ⟨r₂, _, rfl⟩
      have hrne : r₁ ≠ r₂ := fun h => hne (by rw [h])
      dsimp only [Function.onFun, id_eq]
      rw [Finset.disjoint_left]
      intro ℓ h1 h2
      rw [Finset.mem_sdiff] at h1 h2
      have hℓ_pair : ℓ ∈ pairInter y := by
        rw [mem_pairInter]
        exact ⟨r₁, r₂, hrne, h1.1, h2.1⟩
      exact h1.2 hℓ_pair
  have hFinj : Set.InjOn (fun r : Fin k => y r \ pairInter y) (I : Set (Fin k)) := by
    intro r₁ hr₁ r₂ hr₂ heq
    by_contra hrne
    have hBne : y r₁ \ pairInter y ≠ ∅ :=
      mem_sensBlocksEps_ne_empty hε (Finset.mem_filter.mp hr₁).2
    obtain ⟨ℓ, hℓ⟩ := Finset.nonempty_iff_ne_empty.mpr hBne
    have hℓ₁ := Finset.mem_sdiff.mp hℓ
    have heq' : y r₁ \ pairInter y = y r₂ \ pairInter y := heq
    have hℓ₂ := Finset.mem_sdiff.mp (heq' ▸ hℓ)
    have hℓ_pair : ℓ ∈ pairInter y := by
      rw [mem_pairInter]
      exact ⟨r₁, r₂, hrne, hℓ₁.1, hℓ₂.1⟩
    exact hℓ₁.2 hℓ_pair
  have hFcard : #F = #I := Finset.card_image_of_injOn hFinj
  have hbs_ge : (#F : ℝ) ≤ (bsEps f ε : ℝ) := by
    have h1 : #F ≤ bsEpsAt f ε (flipBlock (pairInter y) x) :=
      le_bsEpsAt_of_isDisjointSensFamily hF_sens
    exact_mod_cast h1.trans (bsEpsAt_le_bsEps f ε (flipBlock (pairInter y) x))
  have hk_ge_div : ((k : ℝ) + 1) / 2 ≤ (k : ℝ) := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
    linarith
  have hk_strict : p / (8 * Real.sqrt q) < (k : ℝ) / 2 := by
    have hdiv : p / (8 * Real.sqrt q) = (p / (2 * Real.sqrt q)) / 4 := by ring
    linarith
  have hbs_lt : p / (8 * Real.sqrt q) < (bsEps f ε : ℝ) := by
    have hgood_eq : #I = good y := rfl
    have hgood_le : (good y : ℝ) ≤ (bsEps f ε : ℝ) := by
      rw [← hgood_eq, ← hFcard]
      exact hbs_ge
    linarith
  have hmax : (bsEps f ε : ℝ) ≤ max (bsEps f ε : ℝ) 1 := le_max_left _ _
  have hfinal : p / (8 * Real.sqrt q) < max (bsEps f ε : ℝ) 1 := lt_of_lt_of_le hbs_lt hmax
  have heq : p / Real.sqrt q = 8 * (p / (8 * Real.sqrt q)) := by ring
  linarith

/-! ## Claim 25: Concrete Counterexample to Literal Bound and Repaired Version -/

private noncomputable def claim25CounterexampleFn : BitString 3 → ℝ := fun x =>
  match x 0, x 1, x 2 with
  | false, false, false => 0
  | true, false, false => 1 / 12
  | true, true, true => 1 / 3
  | _, _, _ => 1 / 4

private theorem claim25Counterexample_bounded : IsBoundedCube claim25CounterexampleFn := by
  intro x
  unfold claim25CounterexampleFn
  cases x 0 <;> cases x 1 <;> cases x 2 <;> constructor <;> norm_num

private theorem flipBlock_singleton_false {n : ℕ} (i : Fin n) :
    flipBlock {i} (fun _ : Fin n => false) = fun j => decide (j = i) := by
  funext j
  by_cases hj : j = i
  · subst hj
    rw [flipBlock_apply_of_mem (Finset.mem_singleton_self j)]
    simp
  · rw [flipBlock_apply_of_notMem (Finset.mem_singleton.not.mpr hj)]
    simp [hj]

private theorem claim25Counterexample_fbs_ge_two :
    (2 : ℝ) ≤ fbsEps claim25CounterexampleFn (1 / 4) := by
  classical
  let x0 : BitString 3 := fun _ => false
  have hfx0 : claim25CounterexampleFn x0 = 0 := by
    simp [claim25CounterexampleFn, x0]
  have hB1 : ({(1 : Fin 3)} : Block 3) ∈ sensBlocksEps claim25CounterexampleFn (1 / 4) x0 := by
    rw [mem_sensBlocksEps]
    have hv : claim25CounterexampleFn (flipBlock {(1 : Fin 3)} x0) = 1 / 4 := by
      dsimp only [x0]
      rw [flipBlock_singleton_false]
      simp [claim25CounterexampleFn]
    rw [hv, hfx0]
    norm_num
  have hB2 : ({(2 : Fin 3)} : Block 3) ∈ sensBlocksEps claim25CounterexampleFn (1 / 4) x0 := by
    rw [mem_sensBlocksEps]
    have hv : claim25CounterexampleFn (flipBlock {(2 : Fin 3)} x0) = 1 / 4 := by
      dsimp only [x0]
      rw [flipBlock_singleton_false]
      simp [claim25CounterexampleFn]
    rw [hv, hfx0]
    norm_num
  have hdisj : IsDisjointSensFamily claim25CounterexampleFn (1 / 4) x0
      ({{(1 : Fin 3)}, {(2 : Fin 3)}} : Finset (Block 3)) := by
    refine ⟨fun B hB => ?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with rfl | rfl <;> assumption
    · intro a ha b hb hab
      dsimp only [Function.onFun, id_eq]
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
  have hbs2 : 2 ≤ bsEpsAt claim25CounterexampleFn (1 / 4) x0 := by
    have hle : ({({(1 : Fin 3)} : Block 3), {(2 : Fin 3)}} : Finset (Block 3)).card ≤
        bsEpsAt claim25CounterexampleFn (1 / 4) x0 :=
      Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdisj⟩)
    have hcard : ({({(1 : Fin 3)} : Block 3), {(2 : Fin 3)}} : Finset (Block 3)).card = 2 := by
      decide
    omega
  have hchain := (bsEpsAt_le_fbsEpsAt claim25CounterexampleFn
    (by norm_num : (0 : ℝ) < 1 / 4) x0).trans
    (fbsEpsAt_le_fbsEps claim25CounterexampleFn (1 / 4) x0)
  exact (by exact_mod_cast hbs2 : (2 : ℝ) ≤ _).trans hchain

/-- **Claim 25 literal counterexample**: The exact upper bound `t ≤ (log_2 n)^4` fails at
`n = 3`, `ε = 1 / 4`: for the concrete `[0, 1]`-valued function `claim25CounterexampleFn`,
every `t ∈ [1, (Real.logb 2 3)^4]` satisfies `FBS_{3ε/t}(f)^(4/3) < FBS_{ε/t}(f)`.
(Shifting the bound to `t ≤ 3 * (Real.logb 2 n)^4` repairs the off-by-one step; see
`claim25_repaired` below.) -/
theorem claim25_literal_false :
    ∃ (f : BitString 3 → ℝ) (ε : ℝ), IsBoundedCube f ∧ 0 < ε ∧ ε < 1 / 3 ∧
      2 ≤ fbsEps f ε ∧
      ∀ t : ℝ, 1 ≤ t → t ≤ (Real.logb 2 3) ^ 4 →
        (fbsEps f (3 * ε / t)) ^ (4 / 3 : ℝ) < fbsEps f (ε / t) := by
  classical
  refine ⟨claim25CounterexampleFn, 1 / 4, claim25Counterexample_bounded,
    by norm_num, by norm_num, claim25Counterexample_fbs_ge_two, ?_⟩
  intro t ht1 ht_ub
  have htpos : 0 < t := by linarith
  let x0 : BitString 3 := fun _ => false
  have hfx0 : claim25CounterexampleFn x0 = 0 := by
    simp [claim25CounterexampleFn, x0]
  have hn3 : (0 : ℕ) < 3 := by norm_num
  -- Lower bound on `fbsEps f (ε / t)` via `bsEpsAt f (ε / t) x0`
  have hsingle : ∀ i : Fin 3, (1 / 4 : ℝ) / t ≤
      |claim25CounterexampleFn (flipBlock {i} x0) - claim25CounterexampleFn x0| →
      {i} ∈ sensBlocksEps claim25CounterexampleFn ((1 / 4) / t) x0 := fun i hi =>
    mem_sensBlocksEps.mpr hi
  rcases lt_or_ge t 3 with ht_lt3 | ht_ge3
  · -- Case `1 ≤ t < 3`: `FBS_{ε/t} ≥ 2` while `FBS_{3ε/t} ≤ 1`
    have heps1 : (1 / 4 : ℝ) / t ≤ 1 / 4 := div_le_self (by norm_num) ht1
    have hB1 : ({(1 : Fin 3)}
      : Block 3) ∈ sensBlocksEps claim25CounterexampleFn ((1 / 4) / t) x0 := by
      refine hsingle 1 ?_
      have hv : claim25CounterexampleFn (flipBlock {(1 : Fin 3)} x0) = 1 / 4 := by
        dsimp only [x0]
        rw [flipBlock_singleton_false]
        simp [claim25CounterexampleFn]
      rw [hv, hfx0]
      norm_num
      exact heps1
    have hB2 : ({(2 : Fin 3)}
      : Block 3) ∈ sensBlocksEps claim25CounterexampleFn ((1 / 4) / t) x0 := by
      refine hsingle 2 ?_
      have hv : claim25CounterexampleFn (flipBlock {(2 : Fin 3)} x0) = 1 / 4 := by
        dsimp only [x0]
        rw [flipBlock_singleton_false]
        simp [claim25CounterexampleFn]
      rw [hv, hfx0]
      norm_num
      exact heps1
    have hfbs_lo : (2 : ℝ) ≤ fbsEps claim25CounterexampleFn ((1 / 4 : ℝ) / t) := by
      have hdisj : IsDisjointSensFamily claim25CounterexampleFn ((1 / 4 : ℝ) / t) x0
          ({{(1 : Fin 3)}, {(2 : Fin 3)}} : Finset (Block 3)) := by
        refine ⟨fun B hB => ?_, ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hB
          rcases hB with rfl | rfl <;> assumption
        · intro a ha b hb hab
          dsimp only [Function.onFun, id_eq]
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
      have hbs2 : 2 ≤ bsEpsAt claim25CounterexampleFn ((1 / 4 : ℝ) / t) x0 := by
        have hle : ({({(1 : Fin 3)} : Block 3), {(2 : Fin 3)}} : Finset (Block 3)).card ≤
            bsEpsAt claim25CounterexampleFn ((1 / 4 : ℝ) / t) x0 :=
          Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdisj⟩)
        have hcard : ({({(1 : Fin 3)} : Block 3), {(2 : Fin 3)}} : Finset (Block 3)).card = 2 := by
          decide
        omega
      have hchain := (bsEpsAt_le_fbsEpsAt claim25CounterexampleFn
        (by positivity : 0 < (1 / 4 : ℝ) / t) x0).trans
        (fbsEpsAt_le_fbsEps claim25CounterexampleFn ((1 / 4 : ℝ) / t) x0)
      exact (by exact_mod_cast hbs2 : (2 : ℝ) ≤ _).trans hchain
    have hcert_hi : certEps claim25CounterexampleFn (3 * (1 / 4) / t) ≤ 1 := by
      have hdiff_le : ∀ x B,
          3 * (1 / 4 : ℝ) / t ≤ |claim25CounterexampleFn (flipBlock B x) -
            claim25CounterexampleFn x| →
          (2 : Fin 3) ∈ B := by
        intro x B hB
        by_contra h2
        have hb2 : (flipBlock B x) 2 = x 2 := flipBlock_apply_of_notMem h2
        have hsmall : |claim25CounterexampleFn (flipBlock B x) - claim25CounterexampleFn x| ≤
          1 / 4 := by
          unfold claim25CounterexampleFn
          rw [hb2]
          cases (flipBlock B x) 0 <;> cases (flipBlock B x) 1 <;>
            cases x 0 <;> cases x 1 <;> cases x 2 <;> norm_num
        have hgt : (1 / 4 : ℝ) < 3 * (1 / 4 : ℝ) / t := by
          rw [lt_div_iff₀ htpos]; linarith
        linarith
      rw [certEps_le_iff]
      intro x
      have hhit : HitsAllBlocks (sensBlocksEps claim25CounterexampleFn (3 * (1 / 4) / t) x)
        {(2 : Fin 3)} := by
        intro B hB
        rw [Finset.disjoint_singleton_left, not_not]
        exact hdiff_le x B (mem_sensBlocksEps.mp hB)
      exact (certEpsAt_le_hitsAllBlocks _ _ _ hhit).trans (by simp)
    have hfc_hi : fbsEps claim25CounterexampleFn (3 * (1 / 4) / t) ≤ 1 := by
      have h := bsEps_le_fbsEps_eq_fcEps_le_certEps claim25CounterexampleFn
        (by positivity : 0 < 3 * (1 / 4) / t)
      have hc : (certEps claim25CounterexampleFn (3 * (1 / 4) / t) : ℝ) ≤ 1 := by
        exact_mod_cast hcert_hi
      linarith [h.2.1, h.2.2]
    have hfbs_nn : 0 ≤ fbsEps claim25CounterexampleFn (3 * (1 / 4) / t) := by
      have h0 := (bsEpsAt_le_fbsEpsAt claim25CounterexampleFn (by positivity) x0).trans
        (fbsEpsAt_le_fbsEps claim25CounterexampleFn (3 * (1 / 4) / t) x0)
      exact le_trans (Nat.cast_nonneg _) h0
    have hpow_le : (fbsEps claim25CounterexampleFn (3 * (1 / 4) / t)) ^ (4 / 3 : ℝ) ≤ 1 :=
      Real.rpow_le_one hfbs_nn hfc_hi (by norm_num)
    linarith
  · -- Case `t ≥ 3`: `FBS_{ε/t} ≥ 3` while `FBS_{3ε/t} ≤ 2`
    have heps1 : (1 / 4 : ℝ) / t ≤ 1 / 12 := by
      rw [div_le_iff₀ htpos]; linarith
    have hB0 : ({(0 : Fin 3)}
      : Block 3) ∈ sensBlocksEps claim25CounterexampleFn ((1 / 4) / t) x0 := by
      refine hsingle 0 ?_
      have hv : claim25CounterexampleFn (flipBlock {(0 : Fin 3)} x0) = 1 / 12 := by
        dsimp only [x0]
        rw [flipBlock_singleton_false]
        simp [claim25CounterexampleFn]
      rw [hv, hfx0]
      norm_num
      exact heps1
    have hB1 : ({(1 : Fin 3)}
      : Block 3) ∈ sensBlocksEps claim25CounterexampleFn ((1 / 4) / t) x0 := by
      refine hsingle 1 ?_
      have hv : claim25CounterexampleFn (flipBlock {(1 : Fin 3)} x0) = 1 / 4 := by
        dsimp only [x0]
        rw [flipBlock_singleton_false]
        simp [claim25CounterexampleFn]
      rw [hv, hfx0]
      norm_num
      linarith
    have hB2 : ({(2 : Fin 3)}
      : Block 3) ∈ sensBlocksEps claim25CounterexampleFn ((1 / 4) / t) x0 := by
      refine hsingle 2 ?_
      have hv : claim25CounterexampleFn (flipBlock {(2 : Fin 3)} x0) = 1 / 4 := by
        dsimp only [x0]
        rw [flipBlock_singleton_false]
        simp [claim25CounterexampleFn]
      rw [hv, hfx0]
      norm_num
      linarith
    have hfbs_lo : (3 : ℝ) ≤ fbsEps claim25CounterexampleFn ((1 / 4 : ℝ) / t) := by
      have hdisj : IsDisjointSensFamily claim25CounterexampleFn ((1 / 4 : ℝ) / t) x0
          ({{(0 : Fin 3)}, {(1 : Fin 3)}, {(2 : Fin 3)}} : Finset (Block 3)) := by
        refine ⟨fun B hB => ?_, ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hB
          rcases hB with rfl | rfl | rfl <;> assumption
        · intro a ha b hb hab
          dsimp only [Function.onFun, id_eq]
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp_all
      have hbs3 : 3 ≤ bsEpsAt claim25CounterexampleFn ((1 / 4 : ℝ) / t) x0 := by
        have hle : ({({(0 : Fin 3)} : Block 3), {(1 : Fin 3)},
          {(2 : Fin 3)}} : Finset (Block 3)).card ≤
            bsEpsAt claim25CounterexampleFn ((1 / 4 : ℝ) / t) x0 :=
          Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdisj⟩)
        have hcard :
            ({({(0 : Fin 3)} : Block 3), {(1 : Fin 3)}, {(2 : Fin 3)}} : Finset (Block 3)).card =
              3 := by
          decide
        omega
      have hchain := (bsEpsAt_le_fbsEpsAt claim25CounterexampleFn
        (by positivity : 0 < (1 / 4 : ℝ) / t) x0).trans
        (fbsEpsAt_le_fbsEps claim25CounterexampleFn ((1 / 4 : ℝ) / t) x0)
      exact (by exact_mod_cast hbs3 : (3 : ℝ) ≤ _).trans hchain
    have hcert_hi : certEps claim25CounterexampleFn (3 * (1 / 4) / t) ≤ 2 := by
      -- For `t ≤ (logb 2 3)^4 < 6.4`, `3 * (1 / 4) / t > 1 / 12`, so `{1, 2}` hits every block of
      -- diff > 1/12!
      have hlog_lt : Real.logb 2 3 < (8 / 5 : ℝ) := by
        -- `2 ^ (8/5) > 3` since `2^8 = 256 > 243 = 3^5`!
        rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
        have h5 : (3 : ℝ) ^ 5 < ((2 : ℝ) ^ (8 / 5 : ℝ)) ^ 5 := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (8 / 5 : ℝ)) 5, ← Real.rpow_mul (by norm_num)]
          norm_num
        by_contra h
        push Not at h
        have hp5 := pow_le_pow_left₀ (by positivity) h 5
        linarith
      have ht_lt : t < 7 := by
        have h1 : (Real.logb 2 3) ^ 4 < (8 / 5 : ℝ) ^ 4 := by
          refine pow_lt_pow_left₀ hlog_lt ?_ (by decide)
          exact Real.logb_nonneg (by norm_num) (by norm_num)
        norm_num at h1
        linarith
      have hthresh : (1 / 12 : ℝ) < 3 * (1 / 4 : ℝ) / t := by
        rw [lt_div_iff₀ htpos]; linarith
      have hhit12 : ∀ x B,
          3 * (1 / 4 : ℝ) / t ≤ |claim25CounterexampleFn (flipBlock B x) -
            claim25CounterexampleFn x| →
          (1 : Fin 3) ∈ B ∨ (2 : Fin 3) ∈ B := by
        intro x B hB
        by_contra h12
        rw [not_or] at h12
        have hb1 : (flipBlock B x) 1 = x 1 := flipBlock_apply_of_notMem h12.1
        have hb2 : (flipBlock B x) 2 = x 2 := flipBlock_apply_of_notMem h12.2
        have hsmall : |claim25CounterexampleFn (flipBlock B x) - claim25CounterexampleFn x| ≤
          1 / 12 := by
          unfold claim25CounterexampleFn
          rw [hb1, hb2]
          cases (flipBlock B x) 0 <;> cases x 0 <;> cases x 1 <;> cases x 2 <;> norm_num
        linarith
      rw [certEps_le_iff]
      intro x
      have hhit : HitsAllBlocks (sensBlocksEps claim25CounterexampleFn (3 * (1 / 4) / t) x)
          ({(1 : Fin 3), (2 : Fin 3)} : Finset (Fin 3)) := by
        intro B hB
        rw [Finset.not_disjoint_iff]
        rcases hhit12 x B (mem_sensBlocksEps.mp hB) with h1 | h2
        · exact ⟨1, by simp, h1⟩
        · exact ⟨2, by simp, h2⟩
      exact (certEpsAt_le_hitsAllBlocks _ _ _ hhit).trans (by decide)
    have hfc_hi : fbsEps claim25CounterexampleFn (3 * (1 / 4) / t) ≤ 2 := by
      have h := bsEps_le_fbsEps_eq_fcEps_le_certEps claim25CounterexampleFn
        (by positivity : 0 < 3 * (1 / 4 : ℝ) / t)
      have hc : (certEps claim25CounterexampleFn (3 * (1 / 4) / t) : ℝ) ≤ 2 := by
        exact_mod_cast hcert_hi
      linarith [h.2.1, h.2.2]
    have hfbs_nn : 0 ≤ fbsEps claim25CounterexampleFn (3 * (1 / 4) / t) := by
      have h0 := (bsEpsAt_le_fbsEpsAt claim25CounterexampleFn (by positivity) x0).trans
        (fbsEpsAt_le_fbsEps claim25CounterexampleFn (3 * (1 / 4) / t) x0)
      exact le_trans (Nat.cast_nonneg _) h0
    have hpow_le : (fbsEps claim25CounterexampleFn (3 * (1 / 4) / t)) ^ (4 / 3 : ℝ) ≤
        (2 : ℝ) ^ (4 / 3 : ℝ) :=
      Real.rpow_le_rpow hfbs_nn hfc_hi (by norm_num)
    have h2pow_lt3 : (2 : ℝ) ^ (4 / 3 : ℝ) < 3 := by
      rw [← Real.rpow_lt_rpow_iff (z := 3) (by positivity) (by positivity) (by norm_num)]
      rw [← Real.rpow_mul (by norm_num)]
      norm_num
    linarith

/-- Non-vacuity witness for `claim25_literal_false`: standing assumptions are inhabited at
`n = 3`. -/
theorem claim25_standing_nonvacuity :
    ∃ (f : BitString 3 → ℝ) (ε : ℝ), IsBoundedCube f ∧ 0 < ε ∧ ε < 1 / 3 ∧ 2 ≤ fbsEps f ε :=
  ⟨claim25CounterexampleFn, 1 / 4, claim25Counterexample_bounded, by norm_num, by norm_num,
    claim25Counterexample_fbs_ge_two⟩

private theorem fbsEps_le_nat_card {n : ℕ} (f : BitString n → ℝ) {ε : ℝ} (hε : 0 < ε) :
    fbsEps f ε ≤ (n : ℝ) := by
  have h1 := bsEps_le_fbsEps_eq_fcEps_le_certEps f hε
  have hcert : certEps f ε ≤ n := by
    rw [certEps_le_iff]
    intro x
    have h0 := empty_notMem_sensBlocksEps (f := f) hε x
    have hhit := univ_hitsAllBlocks_of_empty_notMem h0
    exact (certEpsAt_le_hitsAllBlocks f ε x hhit).trans (by simp)
  have hcn : (certEps f ε : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcert
  linarith [h1.2.1, h1.2.2]

theorem fbsEpsAt_antitone {n : ℕ} (f : BitString n → ℝ) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁)
    (h12 : ε₁ ≤ ε₂) (x : BitString n) :
    fbsEpsAt f ε₂ x ≤ fbsEpsAt f ε₁ x := by
  classical
  by_cases hS₂ : (sensBlocksEps f ε₂ x).Nonempty
  · have hsub : sensBlocksEps f ε₂ x ⊆ sensBlocksEps f ε₁ x := fun B hB =>
      mem_sensBlocksEps.mpr (h12.trans (mem_sensBlocksEps.mp hB))
    have hS₁ : (sensBlocksEps f ε₁ x).Nonempty := hS₂.mono hsub
    have hn : 0 < n := pos_of_mem_sensBlocksEps_nonempty hε₁ hS₁
    have hp1 : 0 < pSmooth (sensBlocksEps f ε₁ x) := by
      have h := inv_card_le_pSmooth hn hS₁ (empty_notMem_sensBlocksEps hε₁ x)
      exact lt_of_lt_of_le (by positivity) h
    have hp12 : pSmooth (sensBlocksEps f ε₁ x) ≤ pSmooth (sensBlocksEps f ε₂ x) := by
      refine le_csInf ⟨1, zero_le_one, ?_⟩ ?_
      · rcases hS₂ with ⟨B₀, hB₀⟩
        refine ⟨fun B => if B = B₀ then 1 else 0,
          ⟨fun B => by dsimp only; split_ifs <;> norm_num, by simp, fun B hB => ?_⟩,
          fun i => ?_⟩
        · have : B ≠ B₀ := fun h => hB (h ▸ hB₀)
          simp [this]
        · calc
            ∑ B with i ∈ B, (if B = B₀ then (1 : ℝ) else 0)
                ≤ ∑ B : Block n, (if B = B₀ then (1 : ℝ) else 0) :=
              Finset.sum_le_univ_sum_of_nonneg fun B => by split_ifs <;> norm_num
            _ = 1 := by simp
      · rintro p ⟨hp0, ν, hν, hs⟩
        have hν₁ : IsProbDistOn ν (sensBlocksEps f ε₁ x) :=
          ⟨hν.1, hν.2.1, fun B hB => hν.2.2 B fun h => hB (hsub h)⟩
        exact csInf_le ⟨0, fun _ hx => hx.1⟩ ⟨hp0, ν, hν₁, hs⟩
    rw [fbsEpsAt_eq_of_nonempty hS₁, fbsEpsAt_eq_of_nonempty hS₂]
    exact inv_anti₀ hp1 hp12
  · have hnn : 0 ≤ fbsEpsAt f ε₁ x :=
      (Nat.cast_nonneg _).trans (bsEpsAt_le_fbsEpsAt f hε₁ x)
    rw [fbsEpsAt_eq_zero hS₂]
    exact hnn

theorem fbsEps_antitone {n : ℕ} (f : BitString n → ℝ) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁)
    (h12 : ε₁ ≤ ε₂) :
    fbsEps f ε₂ ≤ fbsEps f ε₁ := by
  rw [fbsEps_le_iff]
  intro x
  exact (fbsEpsAt_antitone f hε₁ h12 x).trans (fbsEpsAt_le_fbsEps f ε₁ x)

/-- **Claim 25 (repaired)**: For `2 ≤ n`, any `f : BitString n → ℝ`, and `0 < ε` with
`2 ≤ FBS_ε(f)`, there exists `t ∈ [1, 3 * (log_2 n)^4]` such that
`FBS_{ε/t}(f) ≤ FBS_{3ε/t}(f) ^ (4/3)`. -/
theorem claim25_repaired {n : ℕ} (hn2 : 2 ≤ n) (f : BitString n → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hfbs : 2 ≤ fbsEps f ε) :
    ∃ t : ℝ, 1 ≤ t ∧ t ≤ 3 * (Real.logb 2 n) ^ 4 ∧
      fbsEps f (ε / t) ≤ (fbsEps f (3 * ε / t)) ^ (4 / 3 : ℝ) := by
  classical
  let g : ℕ → ℝ := fun m => fbsEps f (3 * ε / (3 : ℝ) ^ m)
  have hg1 : g 1 = fbsEps f ε := by
    simp [g]
  have hbound : ∀ m : ℕ, (∀ j < m, (g (j + 1)) ^ (4 / 3 : ℝ) < g (j + 2)) →
      (2 : ℝ) ^ ((4 / 3 : ℝ) ^ m) ≤ g (m + 1) := by
    intro m hm
    induction m with
    | zero =>
      simp only [pow_zero, Real.rpow_one, zero_add]
      linarith [hg1]
    | succ k ih =>
      have ihk := ih fun j hj => hm j (Nat.lt_succ_of_lt hj)
      have hstep := hm k (Nat.lt_succ_self k)
      have hk_nn : 0 ≤ (2 : ℝ) ^ ((4 / 3 : ℝ) ^ k) := by positivity
      have hrp : ((2 : ℝ) ^ ((4 / 3 : ℝ) ^ k)) ^ (4 / 3 : ℝ) ≤ (g (k + 1)) ^ (4 / 3 : ℝ) :=
        Real.rpow_le_rpow hk_nn ihk (by positivity)
      have hexp : ((2 : ℝ) ^ ((4 / 3 : ℝ) ^ k)) ^ (4 / 3 : ℝ) =
        (2 : ℝ) ^ ((4 / 3 : ℝ) ^ (k + 1)) := by
        rw [← Real.rpow_mul (by norm_num), pow_succ]
      linarith
  have hexists_stop : ∃ m : ℕ, g (m + 2) ≤ (g (m + 1)) ^ (4 / 3 : ℝ) := by
    by_contra hno
    push Not at hno
    have hpow_big : ∃ m : ℕ, Real.logb 2 n < (4 / 3 : ℝ) ^ m :=
      pow_unbounded_of_one_lt (Real.logb 2 n) (by norm_num : (1 : ℝ) < 4 / 3)
    obtain ⟨m, hm⟩ := hpow_big
    have h2 : (n : ℝ) < (2 : ℝ) ^ ((4 / 3 : ℝ) ^ m) := by
      have hnpos : (0 : ℝ) < n := by positivity
      have hbase : (2 : ℝ) ^ Real.logb 2 (n : ℝ) = (n : ℝ) :=
        Real.rpow_logb (by norm_num) (by norm_num) hnpos
      rw [← hbase]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hm
    have hg_le : g (m + 1) ≤ (n : ℝ) :=
      fbsEps_le_nat_card f (by positivity)
    have hlow := hbound m fun j _ => hno j
    linarith
  let m : ℕ := Nat.find hexists_stop
  have hm : g (m + 2) ≤ (g (m + 1)) ^ (4 / 3 : ℝ) := Nat.find_spec hexists_stop
  have hm_min : ∀ j < m, (g (j + 1)) ^ (4 / 3 : ℝ) < g (j + 2) := by
    intro j hj
    by_contra hle
    push Not at hle
    exact Nat.find_min hexists_stop hj hle
  have h2m : (2 : ℝ) ^ ((4 / 3 : ℝ) ^ m) ≤ g (m + 1) := hbound m hm_min
  have hgn : g (m + 1) ≤ (n : ℝ) := fbsEps_le_nat_card f (by positivity)
  have hnpos : (0 : ℝ) < n := by positivity
  have h43m : (4 / 3 : ℝ) ^ m ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hnpos]
    exact h2m.trans hgn
  have h3_le : (3 : ℝ) ≤ (4 / 3 : ℝ) ^ 4 := by norm_num
  have hlog_nn : 0 ≤ Real.logb 2 n :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
  have h3m_le : (3 : ℝ) ^ m ≤ (Real.logb 2 n) ^ 4 := by
    calc
      (3 : ℝ) ^ m ≤ ((4 / 3 : ℝ) ^ 4) ^ m := pow_le_pow_left₀ (by norm_num) h3_le m
      _ = ((4 / 3 : ℝ) ^ m) ^ 4 := by rw [← pow_mul, mul_comm 4 m, pow_mul]
      _ ≤ (Real.logb 2 n) ^ 4 := pow_le_pow_left₀ (by positivity) h43m 4
  refine ⟨(3 : ℝ) ^ (m + 1), ?_, ?_, ?_⟩
  · have : (1 : ℝ) ≤ (3 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
    exact this
  · rw [pow_succ']
    linarith
  · have he1 : ε / (3 : ℝ) ^ (m + 1) = 3 * ε / (3 : ℝ) ^ (m + 2) := by
      rw [pow_succ' (3 : ℝ) (m + 1)]
      field_simp
    have he2 : 3 * ε / (3 : ℝ) ^ (m + 1) = 3 * ε / (3 : ℝ) ^ (m + 1) := rfl
    simpa only [g, he1, he2] using hm

/-- **Lemma 23**: For `2 ≤ n`, `f : BitString n → ℝ`, and `ε > 0`, there exists
`t ∈ [1, 3 * (log_2 n)^4]` such that
`FBS_ε(f) ≤ FBS_{ε/t}(f) ≤ 4096 * max(BS_{ε/t}(f), 1)^4`. -/
theorem lemma23 {n : ℕ} (hn2 : 2 ≤ n) (f : BitString n → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 1 ≤ t ∧ t ≤ 3 * (Real.logb 2 n) ^ 4 ∧
      fbsEps f ε ≤ fbsEps f (ε / t) ∧
      fbsEps f (ε / t) ≤ 4096 * (max (bsEps f (ε / t) : ℝ) 1) ^ 4 := by
  have hlog1 : 1 ≤ Real.logb 2 n :=
    (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).mpr
      (by exact_mod_cast (by omega : 2 ≤ n))
  by_cases hfbs : fbsEps f ε < 2
  · refine ⟨1, le_rfl, ?_, by simp, ?_⟩
    · have : 1 ≤ (Real.logb 2 n) ^ 4 := one_le_pow₀ hlog1
      linarith
    · simp only [div_one]
      have hmax : (1 : ℝ) ≤ (max (bsEps f ε : ℝ) 1) ^ 4 := one_le_pow₀ (le_max_right _ _)
      linarith
  push Not at hfbs
  obtain ⟨t, ht1, ht_ub, hstep⟩ := claim25_repaired hn2 f hε hfbs
  refine ⟨t, ht1, ht_ub, ?_, ?_⟩
  · exact fbsEps_antitone f (by positivity) (div_le_self hε.le ht1)
  · set δ : ℝ := ε / t
    have hδ : 0 < δ := by positivity
    have hmono : fbsEps f ε ≤ fbsEps f δ :=
      fbsEps_antitone f hδ (div_le_self hε.le ht1)
    have hδ2 : 2 ≤ fbsEps f δ := hfbs.trans hmono
    have hlem24 := fbsEps_div_sqrt_le_bsEps f hδ
    have h3eq : 3 * ε / t = 3 * δ := by ring
    rw [h3eq] at hstep
    set B : ℝ := max (bsEps f δ : ℝ) 1
    have hB : 1 ≤ B := le_max_right _ _
    have hsqrt_pos : 0 < Real.sqrt (fbsEps f δ) := Real.sqrt_pos.mpr (by linarith)
    have hfbs3 : fbsEps f (3 * δ) ≤ 8 * B * Real.sqrt (fbsEps f δ) := by
      have := (div_le_iff₀ hsqrt_pos).mp hlem24
      linarith
    have hfbs3_nn : 0 ≤ fbsEps f (3 * δ) := by
      obtain ⟨x0, hx0⟩ := exists_eq_measureMax (fbsEpsAt f (3 * δ))
      rw [fbsEps_eq, ← hx0]
      exact (Nat.cast_nonneg _).trans (bsEpsAt_le_fbsEpsAt f (by positivity) x0)
    have hcub : (fbsEps f δ) ^ 3 ≤ (fbsEps f (3 * δ)) ^ 4 := by
      have hpow3 := pow_le_pow_left₀ (by linarith) hstep 3
      have hrp : ((fbsEps f (3 * δ)) ^ (4 / 3 : ℝ)) ^ (3 : ℕ) = (fbsEps f (3 * δ)) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast ((fbsEps f (3 * δ)) ^ (4 / 3 : ℝ)) 3,
          ← Real.rpow_mul hfbs3_nn, show (4 / 3 : ℝ) * ((3 : ℕ) : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
      exact hrp ▸ hpow3
    have hpow4 : (fbsEps f (3 * δ)) ^ 4 ≤ (8 * B * Real.sqrt (fbsEps f δ)) ^ 4 :=
      pow_le_pow_left₀ hfbs3_nn hfbs3 4
    have hexp4 : (8 * B * Real.sqrt (fbsEps f δ)) ^ 4 =
        4096 * B ^ 4 * (fbsEps f δ) ^ 2 := by
      have hsq : (Real.sqrt (fbsEps f δ)) ^ 4 = (fbsEps f δ) ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by linarith)]
      calc
        (8 * B * Real.sqrt (fbsEps f δ)) ^ 4 = 8 ^ 4 * B ^ 4 * (Real.sqrt (fbsEps f δ)) ^ 4 := by
          ring
        _ = 4096 * B ^ 4 * (fbsEps f δ) ^ 2 := by rw [hsq]; norm_num
    have hcomb : (fbsEps f δ) * (fbsEps f δ) ^ 2 ≤ (4096 * B ^ 4) * (fbsEps f δ) ^ 2 := by
      calc
        fbsEps f δ * (fbsEps f δ) ^ 2 = (fbsEps f δ) ^ 3 := by ring
        _ ≤ (fbsEps f (3 * δ)) ^ 4 := hcub
        _ ≤ 4096 * B ^ 4 * (fbsEps f δ) ^ 2 := hpow4.trans_eq hexp4
    have hsq_pos : 0 < (fbsEps f δ) ^ 2 := by positivity
    exact (mul_le_mul_iff_left₀ hsq_pos).mp hcomb

/-- **Theorem 15** (explicit bounded-range / `ε ≤ 1` form): for `2 ≤ n` and `0 < ε ≤ 1`,
`FC_ε(f) ≤ 331776 * (max(BS(f), 1) / ε)^4 * (log_2 n)^{16}`. -/
theorem fcEps_le_of_bs_le_one {n : ℕ} (hn2 : 2 ≤ n) (f : BitString n → ℝ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    fcEps f ε ≤ 331776 * (max (bs f) 1 / ε) ^ 4 * (Real.logb 2 n) ^ 16 := by
  rw [← fbsEps_eq_fcEps f hε]
  obtain ⟨t, ht1, ht_ub, hmono, h4096⟩ := lemma23 hn2 f hε
  set B : ℝ := max (bsEps f (ε / t) : ℝ) 1
  have hclaim12 : (bsEps f (ε / t) : ℝ) ≤ bs f * t / ε := by
    have h := mul_bsEps_le_bs f (ε := ε / t) (by positivity)
    have hdiv := (le_div_iff₀' (by positivity : 0 < ε / t)).mpr h
    refine hdiv.trans_eq ?_
    field_simp
  have ht_pos : 0 < t := by linarith
  have hlog_nn : 0 ≤ Real.logb 2 n :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ n))
  have h1_le : (1 : ℝ) ≤ max (bs f) 1 * t / ε := by
    have h1 : (1 : ℝ) ≤ max (bs f) 1 := le_max_right _ _
    have h2 : (1 : ℝ) ≤ max (bs f) 1 * t := by nlinarith
    exact (le_div_iff₀ hε).mpr (by linarith)
  have hbs_le : (bsEps f (ε / t) : ℝ) ≤ max (bs f) 1 * t / ε := by
    have h := mul_le_mul_of_nonneg_right (le_max_left (bs f) 1) ht_pos.le
    exact hclaim12.trans (div_le_div_of_nonneg_right h hε.le)
  have hB_le : B ≤ 3 * (max (bs f) 1 / ε) * (Real.logb 2 n) ^ 4 := by
    have hmax_le : B ≤ max (bs f) 1 * t / ε := max_le hbs_le h1_le
    refine hmax_le.trans ?_
    have hnn : 0 ≤ max (bs f) 1 / ε := div_nonneg (by positivity) hε.le
    calc
      max (bs f) 1 * t / ε = (max (bs f) 1 / ε) * t := by ring
      _ ≤ (max (bs f) 1 / ε) * (3 * (Real.logb 2 n) ^ 4) :=
          mul_le_mul_of_nonneg_left ht_ub hnn
      _ = 3 * (max (bs f) 1 / ε) * (Real.logb 2 n) ^ 4 := by ring
  have hB_nn : 0 ≤ B := le_trans zero_le_one (le_max_right _ _)
  have hpow4 : B ^ 4 ≤ (3 * (max (bs f) 1 / ε) * (Real.logb 2 n) ^ 4) ^ 4 :=
    pow_le_pow_left₀ hB_nn hB_le 4
  calc
    fbsEps f ε ≤ fbsEps f (ε / t) := hmono
    _ ≤ 4096 * B ^ 4 := h4096
    _ ≤ 4096 * (3 * (max (bs f) 1 / ε) * (Real.logb 2 n) ^ 4) ^ 4 := by
        linarith
    _ = 331776 * (max (bs f) 1 / ε) ^ 4 * (Real.logb 2 n) ^ 16 := by ring

/-- **Theorem 15** (for bounded functions `[0, 1]` and all `ε > 0`, `2 ≤ n`):
`FC_ε(f) ≤ 331776 * (max(BS(f), 1) / ε)^4 * (log_2 n)^{16}`. -/
theorem fcEps_le_of_bs {n : ℕ} (hn2 : 2 ≤ n) {f : BitString n → ℝ} (hf : IsBoundedCube f)
    {ε : ℝ} (hε : 0 < ε) :
    fcEps f ε ≤ 331776 * (max (bs f) 1 / ε) ^ 4 * (Real.logb 2 n) ^ 16 := by
  by_cases hε1 : ε ≤ 1
  · exact fcEps_le_of_bs_le_one hn2 f hε hε1
  · push Not at hε1
    have hem : ∀ x : BitString n, sensBlocksEps f ε x = ∅ := fun x => by
      ext B
      simp only [mem_sensBlocksEps, Finset.notMem_empty, iff_false, not_le]
      have h1 := (hf (flipBlock B x)).1
      have h2 := (hf (flipBlock B x)).2
      have h3 := (hf x).1
      have h4 := (hf x).2
      have hdiff : |f (flipBlock B x) - f x| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    have hfc0 : fcEps f ε = 0 := by
      have h0 : ∀ x, fcEpsAt f ε x = 0 :=
        fun x => fcEpsAt_eq_zero (Finset.not_nonempty_iff_eq_empty.mpr (hem x))
      apply le_antisymm
      · rw [fcEps_le_iff]
        intro x
        rw [h0 x]
      · obtain ⟨x0, hx0⟩ := exists_eq_measureMax (fcEpsAt f ε)
        rw [fcEps_eq, ← hx0, h0 x0]
    rw [hfc0]
    positivity

/-- **Theorem 13 / Theorem 2**: For `2 ≤ n`, any `f : {0, 1}^n → [0, 1]` of degree at most `d`,
and any `ε > 0`,
`FC_ε(f) ≤ 84934656 * max(d, 1)^8 * (log_2 n)^{16} / ε^4`. -/
theorem fcEps_le_of_degree {n d : ℕ} (hn2 : 2 ≤ n) {f : BitString n → ℝ}
    (hf : IsBoundedCube f) (hdeg : HasDegreeLe f d) {ε : ℝ} (hε : 0 < ε) :
    fcEps f ε ≤ 84934656 * (max (d : ℝ) 1) ^ 8 * (Real.logb 2 n) ^ 16 / ε ^ 4 := by
  have hbs := bs_le_four_mul_sq_degree hf hdeg
  have hmax_d : max (bs f) 1 ≤ 4 * (max (d : ℝ) 1) ^ 2 := by
    refine max_le ?_ ?_
    · refine hbs.trans ?_
      have hd : (d : ℝ) ≤ max (d : ℝ) 1 := le_max_left _ _
      nlinarith [sq_nonneg (max (d : ℝ) 1)]
    · have hd1 : (1 : ℝ) ≤ max (d : ℝ) 1 := le_max_right _ _
      nlinarith [one_le_pow₀ hd1 (n := 2)]
  have h15 := fcEps_le_of_bs hn2 hf hε
  have hdiv : max (bs f) 1 / ε ≤ 4 * (max (d : ℝ) 1) ^ 2 / ε :=
    div_le_div_of_nonneg_right hmax_d hε.le
  have hpow4 : (max (bs f) 1 / ε) ^ 4 ≤ (4 * (max (d : ℝ) 1) ^ 2 / ε) ^ 4 :=
    pow_le_pow_left₀ (div_nonneg (le_trans zero_le_one (le_max_right _ _)) hε.le) hdiv 4
  have hlog_nn : 0 ≤ (Real.logb 2 n) ^ 16 := by positivity
  calc
    fcEps f ε ≤ 331776 * (max (bs f) 1 / ε) ^ 4 * (Real.logb 2 n) ^ 16 := h15
    _ ≤ 331776 * (4 * (max (d : ℝ) 1) ^ 2 / ε) ^ 4 * (Real.logb 2 n) ^ 16 := by
        have := mul_le_mul_of_nonneg_left hpow4 (by norm_num : (0 : ℝ) ≤ 331776)
        exact mul_le_mul_of_nonneg_right this hlog_nn
    _ = 84934656 * (max (d : ℝ) 1) ^ 8 * (Real.logb 2 n) ^ 16 / ε ^ 4 := by ring

/-- Alias for **Theorem 2** (`fcEps_le_of_degree`). -/
theorem theorem2_fcEps_degree_bound {n d : ℕ} (hn2 : 2 ≤ n) {f : BitString n → ℝ}
    (hf : IsBoundedCube f) (hdeg : HasDegreeLe f d) {ε : ℝ} (hε : 0 < ε) :
    fcEps f ε ≤ 84934656 * (max (d : ℝ) 1) ^ 8 * (Real.logb 2 n) ^ 16 / ε ^ 4 :=
  fcEps_le_of_degree hn2 hf hdeg hε

end Papers.lipics_itcs_2023_84

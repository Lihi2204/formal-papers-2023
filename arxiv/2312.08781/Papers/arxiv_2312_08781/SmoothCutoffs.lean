module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Wu, Xuejun Wang, "The von Bahr-Esseen
   type inequality under sub-linear expectations and applications", arXiv:2312.08781v1,
   https://arxiv.org/abs/2312.08781v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_08781.Lemmas

import PaperLib.Analysis.Asymptotics.DyadicSlowVariation
import PaperLib.Probability.SublinearExpectation.ChoquetEND
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.PNat.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Smooth Radial Cutoffs and Truncated-Moment Convergence

This module formalizes the continuous piecewise-linear radial and annulus cutoffs, indicator
sandwich inequalities, dyadic annulus decompositions, and truncated-moment convergence series
from Section 3 of Wu and Wang ("The von Bahr-Esseen type inequality under sub-linear expectations
and applications", `arXiv:2312.08781v1`) under standard Lean axioms, together with the cusp
domain counterexample for `0 < s < 1` and sharp repairs.

## Main declarations

* `Papers.arxiv_2312_08781.cutoff_sandwich_L1`,
  `Papers.arxiv_2312_08781.pengRadialCutoff_sandwich_L1`,
  `Papers.arxiv_2312_08781.radialAnnulusCutoff_le_indicator_L2`,
  `Papers.arxiv_2312_08781.rpow_mul_cutoff_le_sum_Icc_L3`,
  `Papers.arxiv_2312_08781.rpow_mul_pengRadialCutoff_le_sum_Icc_L3`,
  `Papers.arxiv_2312_08781.max_abs_one_rpow_mul_cutoff_le`,
  `Papers.arxiv_2312_08781.max_abs_one_rpow_mul_pengRadialCutoff_le`,
  `Papers.arxiv_2312_08781.rpow_mul_pengRadialCutoff_le_L3`: pointwise indicator sandwiches and
  dyadic annulus decompositions for general local-Lipschitz cutoffs and piecewise-linear cutoffs.
* `Papers.arxiv_2312_08781.lemma3_3_counterexample`,
  `Papers.arxiv_2312_08781.lemma3_3_general_of_mem`,
  `Papers.arxiv_2312_08781.lemma3_3_general_of_one_le`,
  `Papers.arxiv_2312_08781.lemma3_3_general_max_abs_one`,
  `Papers.arxiv_2312_08781.lemma3_3_of_mem`,
  `Papers.arxiv_2312_08781.lemma3_3_of_one_le`,
  `Papers.arxiv_2312_08781.lemma3_3_max_abs_one`: truncated-moment convergence series for
  general local-Lipschitz cutoffs `g` and `pengRadialCutoff μ`, genuine-credal cusp counterexample
  for `0 < s < 1`, sharp membership and `1 ≤ s` repairs, and unconditional regularized-modulus
  versions.

## Source correspondence

Corresponds to the second half of Section 3 of `main.tex`:
- Cutoff indicator bounds and dyadic decompositions (`(L1)`--`(L3)`):
  `cutoff_sandwich_L1`, `pengRadialCutoff_sandwich_L1`, `radialAnnulusCutoff_le_indicator_L2`,
  `rpow_mul_cutoff_le_sum_Icc_L3`, `rpow_mul_pengRadialCutoff_le_sum_Icc_L3`,
  `max_abs_one_rpow_mul_cutoff_le`, `max_abs_one_rpow_mul_pengRadialCutoff_le`,
  `rpow_mul_pengRadialCutoff_le_L3`.
- Truncated-moment convergence series (`Lemma 3.3`): `lemma3_3_general_of_mem`,
  `lemma3_3_general_of_one_le`, `lemma3_3_general_max_abs_one`, `lemma3_3_of_mem`,
  `lemma3_3_of_one_le`, `lemma3_3_max_abs_one`, and `lemma3_3_counterexample`.

## Formalization Notes

In the truncated-moment series lemma, the source assumes `0 < p < s` without requiring `1 ≤ s` or
observable membership. For `0 < s < 1`, `x ↦ |x| ^ s * g(μ x / n^α)` has an infinite-slope cusp
at `0` and fails the local Lipschitz polynomial-growth condition `IsPengLocalLip`, so it lies
outside the canonical minimal Peng observable space `𝓗 = C_{l,Lip}(ℝ)` (`lemma3_3_counterexample`).
The conclusion holds whenever the truncated functions belong to `𝓗` (`lemma3_3_general_of_mem`,
`lemma3_3_of_mem`), in particular for all `1 ≤ s` (`lemma3_3_general_of_one_le`,
`lemma3_3_of_one_le`), and holds unconditionally for all `0 < p < s` when `|X|` is replaced by
`max |X| 1` (`lemma3_3_general_max_abs_one`, `lemma3_3_max_abs_one`).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2312_08781

/-! ### 1. Radial Cutoffs and Truncated-Moment Convergence -/

section CutoffsAndLemma33

private lemma summable_pnat_iff_nat {f : ℕ → ℝ} :
    Summable (fun n : ℕ+ ↦ f (n : ℕ)) ↔ Summable f := by
  let e : ℕ ≃ ℕ+ :=
    { toFun := fun k ↦ ⟨k + 1, Nat.succ_pos k⟩
      invFun := fun n ↦ (n : ℕ) - 1
      left_inv := fun k ↦ Nat.add_sub_cancel k 1
      right_inv := fun n ↦ Subtype.ext (Nat.sub_add_cancel n.pos) }
  rw [← Equiv.summable_iff e]; exact summable_nat_add_iff 1

private lemma dyadic_blocks_pairwiseDisjoint (N : ℕ) :
    (Finset.range N : Set ℕ).PairwiseDisjoint fun k ↦ Finset.Ico (2 ^ k) (2 ^ (k + 1)) := by
  intro i _ j _ hij
  change Disjoint (Finset.Ico (2 ^ i) (2 ^ (i + 1))) (Finset.Ico (2 ^ j) (2 ^ (j + 1)))
  rw [Finset.disjoint_left]
  intro m hmi hmj
  have hi := Finset.mem_Ico.mp hmi; have hj := Finset.mem_Ico.mp hmj
  rcases hij.lt_or_gt with h | h
  · have : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) h; omega
  · have : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) h; omega

private lemma finset_pnat_sum_le_dyadic_sum {f : ℕ → ℝ} (hf : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n)
    (s : Finset ℕ+) :
    ∑ n ∈ s, f (n : ℕ) ≤
      ∑ k ∈ Finset.range (s.sup (fun n : ℕ+ ↦ (n : ℕ)) + 1),
        ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f n := by
  let N : ℕ := s.sup (fun n : ℕ+ ↦ (n : ℕ)) + 1
  have hsub : s.image (fun n : ℕ+ ↦ (n : ℕ)) ⊆
      (Finset.range N).biUnion fun k ↦ Finset.Ico (2 ^ k) (2 ^ (k + 1)) := by
    intro m hm; obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
    have hn_le : (n : ℕ) < N := Nat.lt_succ_of_le (Finset.le_sup (f := fun n : ℕ+ ↦ (n : ℕ)) hn)
    let k := Nat.log 2 (n : ℕ)
    have hk1 : 2 ^ k ≤ (n : ℕ) := Nat.pow_log_le_self 2 (Nat.ne_of_gt n.pos)
    have hk2 : (n : ℕ) < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self one_lt_two _
    have hkN : k < N := by
      by_contra hge
      have := (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hge)).trans hk1
      have := (Nat.lt_two_pow_self (n := (n : ℕ))).trans (Nat.pow_lt_pow_right (by norm_num) hn_le)
      omega
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hkN, Finset.mem_Ico.mpr ⟨hk1, hk2⟩⟩
  calc ∑ n ∈ s, f (n : ℕ)
      = ∑ m ∈ s.image (fun n : ℕ+ ↦ (n : ℕ)), f m :=
        (Finset.sum_image fun _ _ _ _ h ↦ PNat.coe_injective h).symm
    _ ≤ ∑ m ∈ (Finset.range N).biUnion (fun k ↦ Finset.Ico (2 ^ k) (2 ^ (k + 1))), f m :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun m hm _ ↦ by
          obtain ⟨k, _, hmk⟩ := Finset.mem_biUnion.mp hm
          exact hf m (Nat.one_le_two_pow.trans (Finset.mem_Ico.mp hmk).1)
    _ = ∑ k ∈ Finset.range N, ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f m :=
        Finset.sum_biUnion (dyadic_blocks_pairwiseDisjoint N)

private lemma coe_finset_sum_ereal {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, ((f i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, EReal.coe_add, ih]

/-- Indicator sandwich inequalities for any radial cutoff `g : ℝ → ℝ` satisfying `0 ≤ g ≤ 1`,
`g = 1` on `[-μ, μ]`, and `g = 0` outside `[-1, 1]`. -/
theorem cutoff_sandwich_L1 {g : ℝ → ℝ} {μ : ℝ}
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    (hg_in : ∀ x, |x| ≤ μ → g x = 1) (hg_out : ∀ x, 1 < |x| → g x = 0) (x : ℝ) :
    (Set.indicator {x : ℝ | |x| ≤ μ} 1 x ≤ g x ∧
      g x ≤ Set.indicator {x : ℝ | |x| ≤ 1} 1 x) ∧
    (Set.indicator {x : ℝ | 1 < |x|} 1 x ≤ 1 - g x ∧
      1 - g x ≤ Set.indicator {x : ℝ | μ < |x|} 1 x) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · by_cases hx : |x| ≤ μ
    · rw [Set.indicator_of_mem hx, Pi.one_apply, hg_in x hx]
    · rw [Set.indicator_of_notMem hx]; exact hg0 x
  · by_cases hx : |x| ≤ 1
    · rw [Set.indicator_of_mem hx, Pi.one_apply]; exact hg1 x
    · rw [Set.indicator_of_notMem hx, hg_out x (not_le.mp hx)]
  · by_cases hx : 1 < |x|
    · rw [Set.indicator_of_mem hx, Pi.one_apply, hg_out x hx, sub_zero]
    · rw [Set.indicator_of_notMem hx, sub_nonneg]; exact hg1 x
  · by_cases hx : μ < |x|
    · rw [Set.indicator_of_mem hx, Pi.one_apply, sub_le_self_iff]; exact hg0 x
    · rw [Set.indicator_of_notMem hx, hg_in x (not_lt.mp hx), sub_self]

/-- Indicator sandwich inequalities for `pengRadialCutoff μ` and `1 - pengRadialCutoff μ`
(`μ < 1`). -/
theorem pengRadialCutoff_sandwich_L1 {μ : ℝ} (hμ1 : μ < 1) (x : ℝ) :
    (Set.indicator {x : ℝ | |x| ≤ μ} 1 x ≤ ProbabilityTheory.pengRadialCutoff μ x ∧
      ProbabilityTheory.pengRadialCutoff μ x ≤ Set.indicator {x : ℝ | |x| ≤ 1} 1 x) ∧
    (Set.indicator {x : ℝ | 1 < |x|} 1 x ≤ 1 - ProbabilityTheory.pengRadialCutoff μ x ∧
      1 - ProbabilityTheory.pengRadialCutoff μ x ≤ Set.indicator {x : ℝ | μ < |x|} 1 x) :=
  cutoff_sandwich_L1 (ProbabilityTheory.pengRadialCutoff_nonneg μ)
    (ProbabilityTheory.pengRadialCutoff_le_one μ)
    (fun _ hx ↦ ProbabilityTheory.pengRadialCutoff_eq_one hμ1 hx)
    (fun _ hx ↦ ProbabilityTheory.pengRadialCutoff_eq_zero hμ1 hx.le) x

/-- Support domination for the rescaled radial annulus cutoff
`radialAnnulusCutoff μ (2 ^ (-α))`. -/
theorem radialAnnulusCutoff_le_indicator_L2 {μ α : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (j : ℕ) (x : ℝ) :
    ProbabilityTheory.radialAnnulusCutoff μ ((2 : ℝ) ^ (-α))
        (x / (2 : ℝ) ^ ((j : ℝ) * α)) ≤
      Set.indicator
        {x : ℝ | μ * (2 : ℝ) ^ (((j : ℝ) - 1) * α) < |x| ∧
          |x| ≤ (1 + μ) * (2 : ℝ) ^ ((j : ℝ) * α)} 1 x := by
  let y : ℝ := x / (2 : ℝ) ^ ((j : ℝ) * α)
  have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ ((j : ℝ) * α) := Real.rpow_pos_of_pos two_pos _
  have hy_abs : |y| = |x| / (2 : ℝ) ^ ((j : ℝ) * α) := by
    dsimp only [y]; rw [abs_div, abs_of_pos h2j_pos]
  by_cases hx :
      μ * (2 : ℝ) ^ (((j : ℝ) - 1) * α) < |x| ∧ |x| ≤ (1 + μ) * (2 : ℝ) ^ ((j : ℝ) * α)
  · rw [Set.indicator_of_mem hx, Pi.one_apply]
    exact ProbabilityTheory.radialAnnulusCutoff_le_one μ ((2 : ℝ) ^ (-α)) y
  · rw [Set.indicator_of_notMem hx]
    have hy0 : |y| ≤ μ * (2 : ℝ) ^ (-α) ∨ 1 + μ ≤ |y| := by
      rcases not_and_or.mp hx with hlo | hhi
      · left
        have hle : |x| ≤ μ * (2 : ℝ) ^ (((j : ℝ) - 1) * α) := not_lt.mp hlo
        have hpow_eq : (2 : ℝ) ^ (((j : ℝ) - 1) * α) =
            (2 : ℝ) ^ (-α) * (2 : ℝ) ^ ((j : ℝ) * α) := by
          rw [← Real.rpow_add two_pos]; congr 1; ring
        rw [hpow_eq, ← mul_assoc] at hle
        exact hy_abs ▸ (div_le_iff₀ h2j_pos).mpr hle
      · right; exact (hy_abs ▸ (lt_div_iff₀ h2j_pos).mpr (not_le.mp hhi)).le
    rw [ProbabilityTheory.radialAnnulusCutoff_eq_zero hμ0 hμ1
      (Real.rpow_pos_of_pos two_pos (-α)) hy0]

/-- Pointwise dyadic annulus decomposition for general radial and annulus cutoffs `g` and
`g_ann` over `j ∈ Finset.Icc 1 k`. -/
theorem rpow_mul_cutoff_le_sum_Icc_L3 {g : ℝ → ℝ} {g_ann : ℕ → ℝ → ℝ} {α t : ℝ}
    (ht : 0 < t) (hg1 : ∀ y, g y ≤ 1) (hg_out : ∀ y, 1 < |y| → g y = 0)
    (hann0 : ∀ j y, 0 ≤ g_ann j y)
    (hann1 : ∀ j : ℕ, 1 ≤ j → ∀ y : ℝ,
      (2 : ℝ) ^ (-α) < |y| → |y| ≤ 1 → g_ann j y = 1)
    (k : ℕ) (x : ℝ) :
    |x| ^ t * g (x / (2 : ℝ) ^ ((k : ℝ) * α)) ≤
      1 + ∑ j ∈ Finset.Icc 1 k, |x| ^ t * g_ann j (x / (2 : ℝ) ^ ((j : ℝ) * α)) := by
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 k, |x| ^ t * g_ann j (x / (2 : ℝ) ^ ((j : ℝ) * α)) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg x) t) (hann0 j _)
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ ((k : ℝ) * α) := Real.rpow_pos_of_pos two_pos _
  rcases le_or_gt |x| 1 with hx1 | hx1
  · calc |x| ^ t * g (x / (2 : ℝ) ^ ((k : ℝ) * α))
        ≤ |x| ^ t * 1 :=
          mul_le_mul_of_nonneg_left (hg1 _) (Real.rpow_nonneg (abs_nonneg x) t)
      _ ≤ 1 ^ t * 1 :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg x) hx1 ht.le) zero_le_one
      _ = 1 := by rw [Real.one_rpow, mul_one]
      _ ≤ 1 + ∑ j ∈ Finset.Icc 1 k, |x| ^ t * g_ann j (x / (2 : ℝ) ^ ((j : ℝ) * α)) :=
          le_add_of_nonneg_right hsum_nn
  · rcases lt_or_ge ((2 : ℝ) ^ ((k : ℝ) * α)) |x| with hxk | hxk
    · have hgt1 : 1 < |x / (2 : ℝ) ^ ((k : ℝ) * α)| := by
        rw [abs_div, abs_of_pos h2k_pos]; exact (one_lt_div h2k_pos).mpr hxk
      rw [hg_out _ hgt1, mul_zero]; exact add_nonneg zero_le_one hsum_nn
    · have hk_pos : 1 ≤ k := by
        by_contra hk0
        have hk_z : k = 0 := by omega
        rw [hk_z, Nat.cast_zero, zero_mul, Real.rpow_zero] at hxk
        linarith
      let S : Finset ℕ := (Finset.Icc 1 k).filter fun j ↦ |x| ≤ (2 : ℝ) ^ ((j : ℝ) * α)
      have hk_mem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk_pos, le_rfl⟩, hxk⟩
      let j := S.min' ⟨k, hk_mem⟩
      have hj_mem := Finset.min'_mem S ⟨k, hk_mem⟩
      have hj_Icc := (Finset.mem_filter.mp hj_mem).1
      have hj_ge1 : 1 ≤ j := (Finset.mem_Icc.mp hj_Icc).1
      have hj_hi : |x| ≤ (2 : ℝ) ^ ((j : ℝ) * α) := (Finset.mem_filter.mp hj_mem).2
      have hj_lo : (2 : ℝ) ^ (((j : ℝ) - 1) * α) < |x| := by
        rcases eq_or_lt_of_le hj_ge1 with hj1 | hj1
        · rw [← hj1]; simpa using hx1
        · have hj'_Icc : j - 1 ∈ Finset.Icc 1 k :=
            Finset.mem_Icc.mpr ⟨by omega, (Nat.sub_le j 1).trans (Finset.mem_Icc.mp hj_Icc).2⟩
          have hj'_lt : j - 1 < j := by omega
          have hj'_not : ¬ |x| ≤ (2 : ℝ) ^ (((j - 1 : ℕ) : ℝ) * α) := fun h ↦
            (Finset.min'_le S (j - 1) (Finset.mem_filter.mpr ⟨hj'_Icc, h⟩)).not_gt hj'_lt
          rw [show ((j : ℝ) - 1) * α = ((j - 1 : ℕ) : ℝ) * α by
            rw [Nat.cast_sub hj_ge1, Nat.cast_one]]
          exact not_le.mp hj'_not
      have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ ((j : ℝ) * α) := Real.rpow_pos_of_pos two_pos _
      have hy_lo : (2 : ℝ) ^ (-α) < |x / (2 : ℝ) ^ ((j : ℝ) * α)| := by
        rw [abs_div, abs_of_pos h2j_pos, lt_div_iff₀ h2j_pos, ← Real.rpow_add two_pos,
          show -α + (j : ℝ) * α = ((j : ℝ) - 1) * α by ring]
        exact hj_lo
      have hy_hi : |x / (2 : ℝ) ^ ((j : ℝ) * α)| ≤ 1 := by
        rw [abs_div, abs_of_pos h2j_pos, div_le_one h2j_pos]; exact hj_hi
      have h_ann1 := hann1 j hj_ge1 _ hy_lo hy_hi
      have hterm_sum : |x| ^ t * g_ann j (x / (2 : ℝ) ^ ((j : ℝ) * α)) ≤
          ∑ j' ∈ Finset.Icc 1 k, |x| ^ t * g_ann j' (x / (2 : ℝ) ^ ((j' : ℝ) * α)) :=
        Finset.single_le_sum
          (f := fun j' : ℕ ↦ |x| ^ t * g_ann j' (x / (2 : ℝ) ^ ((j' : ℝ) * α)))
          (fun j' _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg x) t) (hann0 j' _)) hj_Icc
      calc |x| ^ t * g (x / (2 : ℝ) ^ ((k : ℝ) * α))
          ≤ |x| ^ t * 1 :=
            mul_le_mul_of_nonneg_left (hg1 _) (Real.rpow_nonneg (abs_nonneg x) t)
        _ = |x| ^ t * g_ann j (x / (2 : ℝ) ^ ((j : ℝ) * α)) := by rw [h_ann1]
        _ ≤ _ := hterm_sum.trans (le_add_of_nonneg_left zero_le_one)

/-- Pointwise dyadic annulus decomposition for `pengRadialCutoff μ` and
`radialAnnulusCutoff μ (2 ^ (-α))`. -/
theorem rpow_mul_pengRadialCutoff_le_sum_Icc_L3 {μ α t : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (ht : 0 < t) (k : ℕ) (x : ℝ) :
    |x| ^ t * ProbabilityTheory.pengRadialCutoff μ (x / (2 : ℝ) ^ ((k : ℝ) * α)) ≤
      1 + ∑ j ∈ Finset.Icc 1 k,
        |x| ^ t * ProbabilityTheory.radialAnnulusCutoff μ ((2 : ℝ) ^ (-α))
          (x / (2 : ℝ) ^ ((j : ℝ) * α)) :=
  rpow_mul_cutoff_le_sum_Icc_L3 ht (ProbabilityTheory.pengRadialCutoff_le_one μ)
    (fun _ hy ↦ ProbabilityTheory.pengRadialCutoff_eq_zero hμ1 hy.le)
    (fun _ y ↦ ProbabilityTheory.radialAnnulusCutoff_nonneg μ ((2 : ℝ) ^ (-α)) y)
    (fun _ _ _ hy_lo hy_hi ↦ ProbabilityTheory.radialAnnulusCutoff_eq_one hμ0 hμ1
      (Real.rpow_pos_of_pos two_pos (-α)) hy_lo.le hy_hi)
    k x

/-- Dyadic annulus decomposition for `(Max.max |x| 1) ^ s * g (x / R)` with any cutoff `g`
satisfying `g ≤ 1` and `g = 0` outside `[-1, 1]`. -/
theorem max_abs_one_rpow_mul_cutoff_le {g : ℝ → ℝ} {μ α s R : ℝ}
    (hg1 : ∀ y, g y ≤ 1) (hg_out : ∀ y, 1 < |y| → g y = 0)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hα : 0 < α) (hs : 0 < s) (hR : 0 < R)
    (K : ℕ) (hRK : R ≤ (2 : ℝ) ^ ((K : ℝ) * α)) (x : ℝ) :
    (Max.max |x| 1) ^ s * g (x / R) ≤
      1 + ∑ j ∈ Finset.range (K + 1),
        ((1 + μ) * (2 : ℝ) ^ ((j : ℝ) * α)) ^ s *
          ProbabilityTheory.radialAnnulusCutoff μ ((2 : ℝ) ^ (-α))
            (x / (2 : ℝ) ^ ((j : ℝ) * α)) := by
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (K + 1),
      ((1 + μ) * (2 : ℝ) ^ ((j : ℝ) * α)) ^ s *
        ProbabilityTheory.radialAnnulusCutoff μ ((2 : ℝ) ^ (-α))
          (x / (2 : ℝ) ^ ((j : ℝ) * α)) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (ProbabilityTheory.radialAnnulusCutoff_nonneg _ _ _)
  rcases le_or_gt |x| 1 with hx1 | hx1
  · rw [max_eq_right hx1, Real.one_rpow, one_mul]
    exact (hg1 (x / R)).trans (le_add_of_nonneg_right hsum_nn)
  · rw [max_eq_left hx1.le]
    rcases lt_or_ge R |x| with hxR | hxR
    · have hdiv1 : 1 < |x / R| := by rw [abs_div, abs_of_pos hR]; exact (one_lt_div hR).mpr hxR
      rw [hg_out _ hdiv1, mul_zero]
      exact add_nonneg zero_le_one hsum_nn
    · let S : Finset ℕ := (Finset.range (K + 1)).filter fun j ↦ |x| ≤ (2 : ℝ) ^ ((j : ℝ) * α)
      have hK_mem : K ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_self K), hxR.trans hRK⟩
      let j := S.min' ⟨K, hK_mem⟩
      have hj_mem := Finset.min'_mem S ⟨K, hK_mem⟩
      have hj_range := (Finset.mem_filter.mp hj_mem).1
      have hj_hi : |x| ≤ (2 : ℝ) ^ ((j : ℝ) * α) := (Finset.mem_filter.mp hj_mem).2
      have hj_lo : (2 : ℝ) ^ (((j : ℝ) - 1) * α) < |x| := by
        cases hj : j with
        | zero =>
          simpa using (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα)).trans hx1
        | succ j' =>
          have hj'_lt : j' < j := hj ▸ Nat.lt_succ_self j'
          have hj'_not : ¬ |x| ≤ (2 : ℝ) ^ ((j' : ℝ) * α) := fun h ↦
            (Finset.min'_le S j' (Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (hj'_lt.trans (Finset.mem_range.mp hj_range)), h⟩)).not_gt
              hj'_lt
          rw [show (((j' + 1 : ℕ) : ℝ) - 1) * α = (j' : ℝ) * α by push_cast; ring]
          exact not_le.mp hj'_not
      have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ ((j : ℝ) * α) := Real.rpow_pos_of_pos two_pos _
      have hy_lo : (2 : ℝ) ^ (-α) ≤ |x / (2 : ℝ) ^ ((j : ℝ) * α)| := by
        rw [abs_div, abs_of_pos h2j_pos, le_div_iff₀ h2j_pos, ← Real.rpow_add two_pos,
          show -α + (j : ℝ) * α = ((j : ℝ) - 1) * α by ring]
        exact hj_lo.le
      have hy_hi : |x / (2 : ℝ) ^ ((j : ℝ) * α)| ≤ 1 := by
        rw [abs_div, abs_of_pos h2j_pos, div_le_one h2j_pos]; exact hj_hi
      have h_ann1 := ProbabilityTheory.radialAnnulusCutoff_eq_one hμ0 hμ1
        (Real.rpow_pos_of_pos two_pos (-α)) hy_lo hy_hi
      have hterm_le : |x| ^ s ≤ ((1 + μ) * (2 : ℝ) ^ ((j : ℝ) * α)) ^ s *
          ProbabilityTheory.radialAnnulusCutoff μ ((2 : ℝ) ^ (-α))
            (x / (2 : ℝ) ^ ((j : ℝ) * α)) := by
        rw [h_ann1, mul_one]
        exact Real.rpow_le_rpow (abs_nonneg x)
          (hj_hi.trans (le_mul_of_one_le_left h2j_pos.le (by linarith))) hs.le
      have hterm_sum :
          ((1 + μ) * (2 : ℝ) ^ ((j : ℝ) * α)) ^ s *
            ProbabilityTheory.radialAnnulusCutoff μ ((2 : ℝ) ^ (-α))
              (x / (2 : ℝ) ^ ((j : ℝ) * α)) ≤
            ∑ j' ∈ Finset.range (K + 1),
              ((1 + μ) * (2 : ℝ) ^ ((j' : ℝ) * α)) ^ s *
                ProbabilityTheory.radialAnnulusCutoff μ ((2 : ℝ) ^ (-α))
                  (x / (2 : ℝ) ^ ((j' : ℝ) * α)) :=
        Finset.single_le_sum (f := fun j' : ℕ ↦
          ((1 + μ) * (2 : ℝ) ^ ((j' : ℝ) * α)) ^ s *
            ProbabilityTheory.radialAnnulusCutoff μ ((2 : ℝ) ^ (-α))
              (x / (2 : ℝ) ^ ((j' : ℝ) * α)))
          (fun j' _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) s)
            (ProbabilityTheory.radialAnnulusCutoff_nonneg _ _ _))
          hj_range
      calc |x| ^ s * g (x / R)
          ≤ |x| ^ s * 1 := mul_le_mul_of_nonneg_left (hg1 (x / R))
              (Real.rpow_nonneg (abs_nonneg x) s)
        _ = |x| ^ s := mul_one _
        _ ≤ _ := hterm_le.trans (hterm_sum.trans (le_add_of_nonneg_left zero_le_one))

/-- Dyadic annulus decomposition for `(Max.max |x| 1) ^ s * pengRadialCutoff μ (x / R)`. -/
theorem max_abs_one_rpow_mul_pengRadialCutoff_le {μ α s R : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hα : 0 < α) (hs : 0 < s) (hR : 0 < R)
    (K : ℕ) (hRK : R ≤ (2 : ℝ) ^ ((K : ℝ) * α)) (x : ℝ) :
    (Max.max |x| 1) ^ s * ProbabilityTheory.pengRadialCutoff μ (x / R) ≤
      1 + ∑ j ∈ Finset.range (K + 1),
        ((1 + μ) * (2 : ℝ) ^ ((j : ℝ) * α)) ^ s *
          ProbabilityTheory.radialAnnulusCutoff μ ((2 : ℝ) ^ (-α))
            (x / (2 : ℝ) ^ ((j : ℝ) * α)) :=
  max_abs_one_rpow_mul_cutoff_le (ProbabilityTheory.pengRadialCutoff_le_one μ)
    (fun _ hy ↦ ProbabilityTheory.pengRadialCutoff_eq_zero hμ1 hy.le)
    hμ0 hμ1 hα hs hR K hRK x

/-- Dyadic annulus decomposition for `|x| ^ s * pengRadialCutoff μ (x / R)`. -/
theorem rpow_mul_pengRadialCutoff_le_L3 {μ α s R : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hα : 0 < α) (hs : 0 < s) (hR : 0 < R)
    (K : ℕ) (hRK : R ≤ (2 : ℝ) ^ ((K : ℝ) * α)) (x : ℝ) :
    |x| ^ s * ProbabilityTheory.pengRadialCutoff μ (x / R) ≤
      1 + ∑ j ∈ Finset.range (K + 1),
        ((1 + μ) * (2 : ℝ) ^ ((j : ℝ) * α)) ^ s *
          ProbabilityTheory.radialAnnulusCutoff μ ((2 : ℝ) ^ (-α))
            (x / (2 : ℝ) ^ ((j : ℝ) * α)) :=
  (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg x) (le_max_left _ _) hs.le)
    (ProbabilityTheory.pengRadialCutoff_nonneg μ (x / R))).trans
    (max_abs_one_rpow_mul_pengRadialCutoff_le hμ0 hμ1 hα hs hR K hRK x)

private lemma not_isPengLocalLip_abs_rpow_mul_cutoff {g : ℝ → ℝ} {μ α s : ℝ}
    (hμ0 : 0 < μ) (hα : 0 < α) (hs0 : 0 < s) (hs1 : s < 1)
    (hg1 : ∀ x, |x| ≤ μ → g x = 1) (n : ℕ+) :
    ¬ ProbabilityTheory.IsPengLocalLip
      (fun x : ℝ ↦ |x| ^ s * g (μ * x / (n : ℝ) ^ α)) := by
  rw [ProbabilityTheory.isPengLocalLip_iff]
  rintro ⟨C, hC, m, hbound⟩
  have h3C1 : 1 < 3 * C + 1 := by linarith
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  let x : ℝ := (3 * C + 1) ^ (-1 / (1 - s))
  have hx_pos : 0 < x := Real.rpow_pos_of_pos (zero_lt_one.trans h3C1) _
  have hx_lt1 : x < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg h3C1 (div_neg_of_neg_of_pos (by norm_num) h1s)
  have hna_ge1 : 1 ≤ (n : ℝ) ^ α := Real.one_le_rpow (by exact_mod_cast n.pos) hα.le
  have hna_pos : 0 < (n : ℝ) ^ α := zero_lt_one.trans_le hna_ge1
  have hg_x : g (μ * x / (n : ℝ) ^ α) = 1 := by
    refine hg1 _ ?_
    rw [abs_div, abs_mul, abs_of_pos hμ0, abs_of_pos hx_pos, abs_of_pos hna_pos,
      div_le_iff₀ hna_pos]
    calc μ * x ≤ μ * 1 := mul_le_mul_of_nonneg_left hx_lt1.le hμ0.le
      _ = μ * 1 := rfl
      _ ≤ μ * (n : ℝ) ^ α := mul_le_mul_of_nonneg_left hna_ge1 hμ0.le
  have hb := hbound x 0
  rw [abs_zero, Real.zero_rpow hs0.ne', zero_mul, sub_zero, sub_zero, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos hx_pos, hg_x, mul_one,
    abs_of_pos (Real.rpow_pos_of_pos hx_pos s), abs_zero] at hb
  have hxm : x ^ m ≤ 1 := pow_le_one₀ hx_pos.le hx_lt1.le
  have h0m : (0 : ℝ) ^ m ≤ 1 := pow_le_one₀ le_rfl zero_le_one
  have h_up : x ^ s ≤ 3 * C * x := hb.trans (by
    calc C * (1 + x ^ m + (0 : ℝ) ^ m) * x
        ≤ C * 3 * x := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) hC.le) hx_pos.le
      _ = 3 * C * x := by ring)
  have hx_split : x = x ^ (1 - s) * x ^ s := by
    rw [← Real.rpow_add hx_pos, sub_add_cancel, Real.rpow_one]
  have h_1 : 1 ≤ 3 * C * x ^ (1 - s) := by
    refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hx_pos s)
    calc 1 * x ^ s = x ^ s := one_mul _
      _ ≤ 3 * C * x := h_up
      _ = (3 * C * x ^ (1 - s)) * x ^ s := by
          conv_lhs => rw [hx_split]
          ring
  have hx_1s : x ^ (1 - s) = (3 * C + 1)⁻¹ := by
    dsimp only [x]
    rw [← Real.rpow_mul (zero_lt_one.trans h3C1).le, div_mul_cancel₀ _ h1s.ne',
      Real.rpow_neg_one]
  rw [hx_1s] at h_1
  have h_contra : 3 * C + 1 ≤ 3 * C := by
    calc 3 * C + 1 = (3 * C + 1) * 1 := (mul_one _).symm
      _ ≤ (3 * C + 1) * (3 * C * (3 * C + 1)⁻¹) := by gcongr
      _ = 3 * C := by field_simp [(zero_lt_one.trans h3C1).ne']
  linarith

private lemma twoPointCredal_eval (f : ℝ → ℝ) :
    ProbabilityTheory.credalPengUpperExpectation
      ({ProbabilityTheory.twoPointSymmMeasure 1, ProbabilityTheory.twoPointSymmMeasure 2} :
        Set (Measure ℝ)) f =
      ((max ((1 / 2 : ℝ) * f (-1) + (1 / 2 : ℝ) * f 1)
        ((1 / 2 : ℝ) * f (-2) + (1 / 2 : ℝ) * f 2) : ℝ) : EReal) := by
  let Pset : Set (Measure ℝ) :=
    {ProbabilityTheory.twoPointSymmMeasure 1, ProbabilityTheory.twoPointSymmMeasure 2}
  have hQ : ∀ a : ℝ,
      ProbabilityTheory.extendedIntegral (ProbabilityTheory.twoPointSymmMeasure a)
        (fun ω ↦ (f ω : EReal)) =
      (((1 / 2 : ℝ) * f (-a) + (1 / 2 : ℝ) * f a : ℝ) : EReal) := fun a ↦ by
    rw [ProbabilityTheory.extendedIntegral_coe_of_integrable
      (ProbabilityTheory.integrable_twoPointSymmMeasure a f),
      ProbabilityTheory.integral_twoPointSymmMeasure]
  rw [ProbabilityTheory.credalPengUpperExpectation_apply,
    ProbabilityTheory.credalExtendedUpperExpectation_apply]
  refine le_antisymm (iSup₂_le fun P hP ↦ ?_) ?_
  · rcases hP with rfl | rfl
    · rw [hQ 1, EReal.coe_le_coe_iff]; exact le_max_left _ _
    · rw [hQ 2, EReal.coe_le_coe_iff]; exact le_max_right _ _
  · rcases le_total ((1 / 2 : ℝ) * f (-1) + (1 / 2 : ℝ) * f 1)
      ((1 / 2 : ℝ) * f (-2) + (1 / 2 : ℝ) * f 2) with hle | hle
    · rw [max_eq_right hle, ← hQ 2]
      exact le_iSup₂ (f := fun Q (_ : Q ∈ Pset) ↦
        ProbabilityTheory.extendedIntegral Q (fun ω ↦ (f ω : EReal)))
        _ (Set.mem_insert_of_mem _ rfl)
    · rw [max_eq_left hle, ← hQ 1]
      exact le_iSup₂ (f := fun Q (_ : Q ∈ Pset) ↦
        ProbabilityTheory.extendedIntegral Q (fun ω ↦ (f ω : EReal)))
        _ (Set.mem_insert _ _)

/-- Genuine-credal counterexample showing that for every `0 < p < s < 1`, `0 < μ < 1`, and
`0 < α`, on the canonical minimal Peng observable space `𝓗 = {φ : ℝ → ℝ | IsPengLocalLip φ}`
equipped with the symmetric two-measure credal sublinear expectation
`Eh = credalPengUpperExpectation {twoPointSymmMeasure 1, twoPointSymmMeasure 2}`, the coordinate
observable `X = id` satisfies `IsPengSublinearExpectation 𝓗 Eh`, strict second-moment Knightian
ambiguity `pengLowerExpectation Eh (X ^ 2) = 1 < 4 = Eh (X ^ 2)`, and
`ChoquetIntegrable (pengUpperCapacity 𝓗 Eh) (fun ω ↦ |X ω| ^ p * l (|X ω| ^ (1 / α)))` for the
non-constant slowly varying function `l(x) = Real.log (max x 2)`, yet for every cutoff `g : ℝ → ℝ`
equal to `1` on `[-μ, μ]` (in particular `pengRadialCutoff μ`) and every `n : ℕ+`, the
truncated-moment function `ω ↦ |X ω| ^ s * g (μ * X ω / n ^ α)` fails `IsPengLocalLip` at `0` and
lies outside `𝓗`. -/
theorem lemma3_3_counterexample {μ α p s : ℝ}
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hα : 0 < α) (hp : 0 < p) (hps : p < s) (hs1 : s < 1) :
    ∃ (𝓗 : Set (ℝ → ℝ)) (Eh : (ℝ → ℝ) → EReal) (X l : ℝ → ℝ),
      ProbabilityTheory.IsPengSublinearExpectation 𝓗 Eh ∧ X ∈ 𝓗 ∧
      ProbabilityTheory.pengLowerExpectation Eh (fun ω ↦ X ω ^ 2) = 1 ∧
      Eh (fun ω ↦ X ω ^ 2) = 4 ∧
      Asymptotics.IsSlowlyVarying l ∧ Measurable l ∧ (∀ x > 0, 0 < l x) ∧
      ProbabilityTheory.ChoquetIntegrable (ProbabilityTheory.pengUpperCapacity 𝓗 Eh)
        (fun ω ↦ |X ω| ^ p * l (|X ω| ^ (1 / α))) ∧
      (∀ n : ℕ+, (fun ω ↦ |X ω| ^ s *
        ProbabilityTheory.pengRadialCutoff μ (μ * X ω / (n : ℝ) ^ α)) ∉ 𝓗) ∧
      ∀ (g : ℝ → ℝ), (∀ x, |x| ≤ μ → g x = 1) →
        ∀ n : ℕ+, (fun ω ↦ |X ω| ^ s * g (μ * X ω / (n : ℝ) ^ α)) ∉ 𝓗 := by
  let Pset : Set (Measure ℝ) :=
    {ProbabilityTheory.twoPointSymmMeasure 1, ProbabilityTheory.twoPointSymmMeasure 2}
  let 𝓗 : Set (ℝ → ℝ) := {φ : ℝ → ℝ | ProbabilityTheory.IsPengLocalLip φ}
  let Eh : (ℝ → ℝ) → EReal := ProbabilityTheory.credalPengUpperExpectation Pset
  let l : ℝ → ℝ := fun x ↦ Real.log (max x 2)
  have hne : Pset.Nonempty := ⟨_, Set.mem_insert _ _⟩
  have hprob : ∀ P ∈ Pset, IsProbabilityMeasure P := fun P hP ↦ by
    rcases hP with rfl | rfl <;> infer_instance
  have hobs : ProbabilityTheory.IsPengObservableSpace 𝓗 :=
    ProbabilityTheory.isPengObservableSpace_iff.mpr
      ⟨fun _ hX ↦ hX.measurable, fun _ _ _ hX hφ ↦ hφ.comp_pi hX⟩
  have hsub : 𝓗 ⊆ ProbabilityTheory.credalMomentPengDomain Pset := fun φ hφ ↦
    ProbabilityTheory.mem_credalMomentPengDomain_iff.mpr ⟨hφ.measurable, fun _ P hP ↦ by
      rcases hP with rfl | rfl <;> exact ProbabilityTheory.integrable_twoPointSymmMeasure _ _⟩
  have hEh_big := ProbabilityTheory.isPengSublinearExpectation_credalMomentPengDomain hne hprob
  have hEh : ProbabilityTheory.IsPengSublinearExpectation 𝓗 Eh :=
    ProbabilityTheory.isPengSublinearExpectation_iff.mpr
      ⟨hobs, fun _ _ hX hY hXY ↦ hEh_big.mono (hsub hX) (hsub hY) hXY, hEh_big.map_const,
        fun _ _ hX hY h1 h2 ↦ hEh_big.map_add_le (hsub hX) (hsub hY) h1 h2,
        fun _ _ hc hX ↦ hEh_big.map_smul_of_pos hc (hsub hX)⟩
  have hX_mem : (id : ℝ → ℝ) ∈ 𝓗 := ProbabilityTheory.isPengLocalLip_id
  have hvar_u : Eh (fun ω ↦ (id ω) ^ 2) = 4 := by
    dsimp only [Eh, Pset, id_eq]
    rw [twoPointCredal_eval (fun ω : ℝ ↦ ω ^ 2)]; norm_num; rfl
  have hvar_l : ProbabilityTheory.pengLowerExpectation Eh (fun ω ↦ (id ω) ^ 2) = 1 := by
    rw [ProbabilityTheory.pengLowerExpectation_apply,
      show -(fun ω : ℝ ↦ (id ω) ^ 2) = fun ω ↦ -(ω ^ 2) from rfl]
    dsimp only [Eh, Pset]
    rw [twoPointCredal_eval (fun ω : ℝ ↦ -(ω ^ 2))]; norm_num
  have hl_pos : ∀ x : ℝ, 0 < l x := fun x ↦
    Real.log_pos (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) (le_max_right x 2))
  have hl_meas : Measurable l :=
    Continuous.measurable ((continuous_id.max continuous_const).log fun x ↦
      (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_right x 2)).ne')
  have hC_int : ProbabilityTheory.ChoquetIntegrable (ProbabilityTheory.pengUpperCapacity 𝓗 Eh)
      (fun ω : ℝ ↦ |id ω| ^ p * l (|id ω| ^ (1 / α))) := by
    let V := ProbabilityTheory.pengUpperCapacity 𝓗 Eh
    let Y : ℝ → ℝ := fun ω ↦ |id ω| ^ p * l (|id ω| ^ (1 / α))
    rw [ProbabilityTheory.choquetIntegrable_iff_choquetIntegralPos_ne_top_of_nonneg
      hEh.pengUpperCapacity_univ fun ω ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
        (hl_pos _).le]
    let M : ℝ := 3 ^ p * l (3 ^ (1 / α))
    have hV_zero : ∀ t > M, V {ω | t ≤ Y ω} = 0 := fun t ht ↦ by
      refine le_antisymm ?_ (hEh.pengUpperCapacity_nonneg _)
      let ξ : ℝ → ℝ := fun ω ↦ 1 - ProbabilityTheory.pengRadialCutoff (2 / 3) (ω / 3)
      have hξ_mem : ξ ∈ 𝓗 := by
        rw [show ξ = fun ω ↦ 1 - ProbabilityTheory.pengRadialCutoff (2 / 3) ((3 : ℝ)⁻¹ * id ω) by
          ext ω; dsimp only [ξ, id_eq]; ring_nf]
        exact hobs.sub_mem hobs.one_mem (hobs.comp_one (hobs.smul_mem (3 : ℝ)⁻¹ hX_mem)
          (ProbabilityTheory.isPengBoundedLip_pengRadialCutoff (2 / 3)).isPengLocalLip)
      have hξ_dom : ∀ ω : ℝ, ({ω | t ≤ Y ω} : Set ℝ).indicator 1 ω ≤ ξ ω := fun ω ↦ by
        by_cases hω : t ≤ Y ω
        · rw [Set.indicator_of_mem hω, Pi.one_apply]
          have hgt3 : 3 < |ω| := by
            by_contra hle3
            have h3 : |ω| ≤ 3 := not_lt.mp hle3
            have hY_le : Y ω ≤ M := by
              dsimp only [Y, M, l, id_eq]
              have h1 : |ω| ^ p ≤ 3 ^ p := Real.rpow_le_rpow (abs_nonneg _) h3 hp.le
              have h2 : |ω| ^ (1 / α) ≤ 3 ^ (1 / α) :=
                Real.rpow_le_rpow (abs_nonneg _) h3 (one_div_pos.mpr hα).le
              have h3' : Real.log (max (|ω| ^ (1 / α)) 2) ≤ Real.log (max (3 ^ (1 / α)) 2) :=
                Real.log_le_log (lt_of_lt_of_le two_pos (le_max_right _ _))
                  (max_le_max h2 le_rfl)
              exact mul_le_mul h1 h3' (hl_pos _).le (by positivity)
            linarith [Set.mem_ofPred_eq.mp hω]
          have hdiv1 : 1 ≤ |ω / 3| := by
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith
          dsimp only [ξ]
          rw [ProbabilityTheory.pengRadialCutoff_eq_zero (by norm_num) hdiv1, sub_zero]
        · rw [Set.indicator_of_notMem hω]; dsimp only [ξ]
          rw [sub_nonneg]; exact ProbabilityTheory.pengRadialCutoff_le_one _ _
      have hξ_pts : ∀ a : ℝ, |a| ≤ 2 → ξ a = 0 := fun a ha ↦ by
        dsimp only [ξ]
        rw [ProbabilityTheory.pengRadialCutoff_eq_one (by norm_num) (by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith), sub_self]
      have hEh_ξ : Eh ξ = 0 := by
        dsimp only [Eh, Pset]; rw [twoPointCredal_eval ξ]
        rw [hξ_pts (-1) (by norm_num), hξ_pts 1 (by norm_num),
          hξ_pts (-2) (by norm_num), hξ_pts 2 (by norm_num)]; norm_num
      exact (hEh.pengUpperCapacity_le_toReal_of_indicator_le hξ_mem hξ_dom
        (hEh_ξ ▸ EReal.zero_ne_top)).trans_eq (by rw [hEh_ξ]; simp)
    have h_lint : ProbabilityTheory.choquetIntegralPos V Y ≤
        ∫⁻ t in Set.Ioi (0 : ℝ), (Set.Ioc (0 : ℝ) M).indicator (fun _ ↦ (1 : ℝ≥0∞)) t := by
      rw [ProbabilityTheory.choquetIntegralPos_apply]
      refine MeasureTheory.setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
      by_cases htM : t ≤ M
      · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨ht, htM⟩)]
        exact ENNReal.ofReal_le_one.mpr (hEh.pengUpperCapacity_le_one _)
      · rw [Set.indicator_of_notMem (fun h ↦ htM (Set.mem_Ioc.mp h).2),
          hV_zero t (not_le.mp htM), ENNReal.ofReal_zero]
    have h_val : (∫⁻ t in Set.Ioi (0 : ℝ),
        (Set.Ioc (0 : ℝ) M).indicator (fun _ ↦ (1 : ℝ≥0∞)) t) = ENNReal.ofReal M := by
      rw [MeasureTheory.setLIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self, MeasureTheory.setLIntegral_const,
        one_mul, Real.volume_Ioc, sub_zero]
    exact (lt_of_le_of_lt (h_lint.trans_eq h_val) ENNReal.ofReal_lt_top).ne
  refine ⟨𝓗, Eh, id, l, hEh, hX_mem, hvar_l, hvar_u, Asymptotics.isSlowlyVarying_log_max_two,
    hl_meas, (fun x _ ↦ hl_pos x), hC_int,
    (fun n ↦ not_isPengLocalLip_abs_rpow_mul_cutoff hμ0 hα (hp.trans hps) hs1
      (fun _ hx ↦ ProbabilityTheory.pengRadialCutoff_eq_one hμ1 hx) n),
    fun g hg1 n ↦ not_isPengLocalLip_abs_rpow_mul_cutoff hμ0 hα (hp.trans hps) hs1 hg1 n⟩

private lemma potter_rpow_neg_mul_back_shift {l : ℝ → ℝ} (hl : Asymptotics.IsSlowlyVarying l)
    (hl_meas : Measurable l) (hl_pos : ∀ x > 0, 0 < l x) {r : ℝ} (hr : 0 < r) (D : ℕ) :
    ∃ C > (0 : ℝ), ∀ j : ℕ,
      (2 : ℝ) ^ (((j - D : ℕ) : ℝ) * (-r)) * l ((2 : ℝ) ^ (j - D)) ≤
        C * ((2 : ℝ) ^ ((j : ℝ) * (-r)) * l ((2 : ℝ) ^ j)) := by
  obtain ⟨T, hT, _, hpot⟩ := hl.exists_potter_bound hl_meas one_lt_two (half_pos hr)
  obtain ⟨K_p, hK_p⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop T)
  let g : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ ((n : ℝ) * (-r)) * l ((2 : ℝ) ^ n)
  have hg_pos : ∀ n : ℕ, 0 < g n := fun n ↦
    mul_pos (Real.rpow_pos_of_pos two_pos _) (hl_pos _ (by positivity))
  let C_pot : ℝ := 2 * (2 : ℝ) ^ ((D : ℝ) * (3 * r / 2))
  let R : ℕ → ℝ := fun j ↦ g (j - D) / g j
  let C : ℝ := max C_pot ((Finset.range (K_p + D + 1)).sup'
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩ R)
  refine ⟨C, lt_max_of_lt_left (by positivity), fun j ↦ ?_⟩
  change g (j - D) ≤ C * g j
  by_cases hj : K_p + D ≤ j
  · have hp := hpot ((2 : ℝ) ^ j) ((hK_p _ (Nat.le_sub_of_add_le hj)).trans
      (pow_le_pow_right₀ one_le_two (Nat.sub_le j D))) ((2 : ℝ) ^ (j - D))
      (hK_p _ (Nat.le_sub_of_add_le hj))
    have hdiv : (2 : ℝ) ^ (j - D) / (2 : ℝ) ^ j = ((2 : ℝ) ^ D)⁻¹ := by
      conv_lhs => rhs; rw [(Nat.sub_add_cancel (Nat.le_of_add_left_le hj)).symm, pow_add]
      rw [div_mul_cancel_left₀ (pow_pos two_pos _).ne']
    rw [Asymptotics.max_rpow_eq_of_le_one (div_pos (pow_pos two_pos _) (pow_pos two_pos _))
      (by rw [hdiv]; exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)) (half_pos hr),
      hdiv, Real.inv_rpow (pow_pos two_pos D).le, Real.rpow_neg (pow_pos two_pos D).le, inv_inv,
      ← Real.rpow_natCast (2 : ℝ) D, ← Real.rpow_mul two_pos.le] at hp
    have hl_le : l ((2 : ℝ) ^ (j - D)) ≤ 2 * (2 : ℝ) ^ ((D : ℝ) * (r / 2)) * l ((2 : ℝ) ^ j) :=
      (div_le_iff₀ (hl_pos _ (by positivity))).mp hp
    have hpow_le : (2 : ℝ) ^ (((j - D : ℕ) : ℝ) * (-r)) * (2 : ℝ) ^ ((D : ℝ) * (r / 2)) =
        (2 : ℝ) ^ ((D : ℝ) * (3 * r / 2)) * (2 : ℝ) ^ ((j : ℝ) * (-r)) := by
      rw [Nat.cast_sub (Nat.le_of_add_left_le hj), ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
      congr 1; ring
    have h_ge : g (j - D) ≤ C_pot * g j := by
      dsimp only [g, C_pot]
      calc (2 : ℝ) ^ (((j - D : ℕ) : ℝ) * (-r)) * l ((2 : ℝ) ^ (j - D))
          ≤ (2 : ℝ) ^ (((j - D : ℕ) : ℝ) * (-r)) *
              (2 * (2 : ℝ) ^ ((D : ℝ) * (r / 2)) * l ((2 : ℝ) ^ j)) := by gcongr
        _ = 2 * ((2 : ℝ) ^ (((j - D : ℕ) : ℝ) * (-r)) * (2 : ℝ) ^ ((D : ℝ) * (r / 2))) *
              l ((2 : ℝ) ^ j) := by ring
        _ = 2 * (2 : ℝ) ^ ((D : ℝ) * (3 * r / 2)) *
              ((2 : ℝ) ^ ((j : ℝ) * (-r)) * l ((2 : ℝ) ^ j)) := by rw [hpow_le]; ring
    exact h_ge.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hg_pos j).le)
  · exact (div_le_iff₀ (hg_pos j)).mp ((Finset.le_sup' R (Finset.mem_range.mpr
      (Nat.lt_succ_of_lt (Nat.lt_of_not_le hj)))).trans (le_max_right _ _))

private lemma summable_rpow_neg_one_sub_mul_sv {l : ℝ → ℝ} (hl : Asymptotics.IsSlowlyVarying l)
    (hl_meas : Measurable l) (hl_pos : ∀ x > 0, 0 < l x) {r : ℝ} (hr : 0 < r) :
    Summable (fun n : ℕ+ ↦ (n : ℝ) ^ (-1 - r) * l (n : ℝ)) := by
  obtain ⟨T, hT, hpos_l, hpot⟩ := hl.exists_potter_bound hl_meas one_lt_two (half_pos hr)
  let K : ℕ := Nat.ceil T + 1
  let C : ℝ := 2 * l T * T ^ (-(r / 2))
  have hsum_tail : Summable (fun k : ℕ ↦ ((k + K : ℕ) : ℝ) ^ (-1 - r) * l ((k + K : ℕ) : ℝ)) := by
    have h_rpow : Summable (fun k : ℕ ↦ C * ((k + K : ℕ) : ℝ) ^ (-1 - r / 2)) :=
      ((summable_nat_add_iff K).mpr (Real.summable_nat_rpow.mpr (by linarith))).mul_left C
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (hl_pos _ (by positivity)).le) (fun k ↦ ?_) h_rpow
    have hkT : T ≤ ((k + K : ℕ) : ℝ) := (Nat.le_ceil T).trans
      (by dsimp only [K]; exact_mod_cast (by omega : Nat.ceil T ≤ k + (Nat.ceil T + 1)))
    have hp := hpot T le_rfl ((k + K : ℕ) : ℝ) hkT
    rw [Asymptotics.max_rpow_eq_of_one_le ((one_le_div hT).mpr hkT) (half_pos hr)] at hp
    have hl_le : l ((k + K : ℕ) : ℝ) ≤ C * ((k + K : ℕ) : ℝ) ^ (r / 2) := by
      have h1 := (div_le_iff₀ (hpos_l T le_rfl)).mp hp
      rw [Real.div_rpow (Nat.cast_nonneg _) hT.le, div_eq_mul_inv, ← Real.rpow_neg hT.le] at h1
      exact h1.trans_eq (by dsimp only [C]; ring)
    have hkn_pos : (0 : ℝ) < ((k + K : ℕ) : ℝ) := by dsimp only [K]; positivity
    calc ((k + K : ℕ) : ℝ) ^ (-1 - r) * l ((k + K : ℕ) : ℝ)
        ≤ ((k + K : ℕ) : ℝ) ^ (-1 - r) * (C * ((k + K : ℕ) : ℝ) ^ (r / 2)) := by gcongr
      _ = C * (((k + K : ℕ) : ℝ) ^ (-1 - r) * ((k + K : ℕ) : ℝ) ^ (r / 2)) := by ring
      _ = C * ((k + K : ℕ) : ℝ) ^ (-1 - r / 2) := by
          rw [← Real.rpow_add hkn_pos]; congr 2; ring
  exact summable_pnat_iff_nat.mpr
    ((summable_nat_add_iff K (f := fun n : ℕ ↦ (n : ℝ) ^ (-1 - r) * l (n : ℝ))).mp hsum_tail)

private lemma lemma3_3_of_dom {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → ℝ)}
    {Eh : (Ω → ℝ) → EReal} {X : Ω → ℝ} {l g : ℝ → ℝ} {μ α p s : ℝ}
    (hEh : ProbabilityTheory.IsPengSublinearExpectation 𝓗 Eh) (hX : X ∈ 𝓗)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hα : 0 < α) (hp : 0 < p) (hs : p < s)
    (hl : Asymptotics.IsSlowlyVarying l) (hl_meas : Measurable l) (hl_pos : ∀ x > 0, 0 < l x)
    (hC : ProbabilityTheory.ChoquetIntegrable (ProbabilityTheory.pengUpperCapacity 𝓗 Eh)
      (fun ω ↦ |X ω| ^ p * l (|X ω| ^ (1 / α))))
    (hg1 : ∀ y, g y ≤ 1) (hg_out : ∀ y, 1 < |y| → g y = 0)
    (Z : ℕ+ → Ω → ℝ) (hZ_mem : ∀ n : ℕ+, Z n ∈ 𝓗)
    (hZ_nn : ∀ n : ℕ+, ∀ ω : Ω, 0 ≤ Z n ω)
    (hZ_dom : ∀ n : ℕ+, ∀ ω : Ω,
      Z n ω ≤ (Max.max |X ω| 1) ^ s * g (μ * X ω / (n : ℝ) ^ α)) :
    Summable (fun n : ℕ+ ↦
      (n : ℝ) ^ (α * p - α * s - 1) * l (n : ℝ) * (Eh (Z n)).toReal) := by
  let V := ProbabilityTheory.pengUpperCapacity 𝓗 Eh
  let r : ℝ := α * (s - p)
  have hr : 0 < r := mul_pos hα (sub_pos.mpr hs)
  have hs_pos : 0 < s := hp.trans hs
  have hexp_eq : α * p - α * s - 1 = -1 - r := by dsimp only [r]; ring
  have hsum_base := summable_rpow_neg_one_sub_mul_sv hl hl_meas hl_pos hr
  have hdyad_u : Summable (fun j : ℕ ↦
      (2 : ℝ) ^ ((j : ℝ) * (-r)) * l ((2 : ℝ) ^ j) *
        ((2 : ℝ) ^ ((j : ℝ) * α * s) *
          V {ω | μ * (2 : ℝ) ^ (((j : ℝ) - 1) * α) < |X ω|})) := by
    have hc0 : 0 < μ * (2 : ℝ) ^ (-α) := mul_pos hμ0 (Real.rpow_pos_of_pos two_pos (-α))
    have h_ii := (summable_pnat_iff_nat (f := fun j : ℕ ↦
        (2 : ℝ) ^ ((j : ℝ) * α * p) * l ((2 : ℝ) ^ j) *
          V {ω | μ * (2 : ℝ) ^ (-α) * (2 : ℝ) ^ ((j : ℝ) * α) < |X ω|})).mp
      (lemma3_2_ii hEh hp hα hl hl_meas hl_pos hC one_lt_two hc0)
    refine h_ii.congr fun j ↦ ?_
    have h1 : (2 : ℝ) ^ ((j : ℝ) * α * p) =
        (2 : ℝ) ^ ((j : ℝ) * (-r)) * (2 : ℝ) ^ ((j : ℝ) * α * s) := by
      rw [← Real.rpow_add two_pos]; congr 1; dsimp only [r]; ring
    have h2 : μ * (2 : ℝ) ^ (-α) * (2 : ℝ) ^ ((j : ℝ) * α) =
        μ * (2 : ℝ) ^ (((j : ℝ) - 1) * α) := by
      rw [mul_assoc, ← Real.rpow_add two_pos]; congr 2; ring
    rw [h1, h2]; ring
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
    (((tendsto_rpow_atTop_of_base_gt_one 2 one_lt_two).comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hα)).eventually_ge_atTop (1 / μ))
  have hK₀_le : 1 / μ ≤ (2 : ℝ) ^ ((K₀ : ℝ) * α) := hK₀ K₀ le_rfl
  let u : ℕ → ℝ := fun j ↦
    (2 : ℝ) ^ ((j : ℝ) * α * s) * V {ω | μ * (2 : ℝ) ^ (((j : ℝ) - 1) * α) < |X ω|}
  have hu_nn : ∀ j : ℕ, 0 ≤ u j := fun j ↦
    mul_nonneg (Real.rpow_pos_of_pos two_pos _).le (hEh.pengUpperCapacity_nonneg _)
  have hEh_bound : ∀ k : ℕ, ∀ n : ℕ+, (n : ℕ) ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ) →
      (Eh (Z n)).toReal ≤ 1 + (1 + μ) ^ s * ∑ j ∈ Finset.range (k + 2 + K₀), u j := by
    intro k n hn
    obtain ⟨_, hn_hi⟩ := Finset.mem_Ico.mp hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.pos
    let R : ℝ := (n : ℝ) ^ α / μ
    have hR : 0 < R := div_pos (Real.rpow_pos_of_pos hn_pos α) hμ0
    have hRK : R ≤ (2 : ℝ) ^ (((k + 1 + K₀ : ℕ) : ℝ) * α) := by
      have h1 : (n : ℝ) ^ α ≤ (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α) := by
        rw [show (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α) = ((2 : ℝ) ^ (k + 1)) ^ α by
          rw [← Real.rpow_natCast (2 : ℝ) (k + 1), ← Real.rpow_mul two_pos.le]]
        exact Real.rpow_le_rpow hn_pos.le (by exact_mod_cast hn_hi.le) hα.le
      calc R = (n : ℝ) ^ α * (1 / μ) := by dsimp only [R]; ring
        _ ≤ (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α) * (2 : ℝ) ^ ((K₀ : ℝ) * α) :=
            mul_le_mul h1 hK₀_le (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (((k + 1 + K₀ : ℕ) : ℝ) * α) := by
            rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring
    let ann : ℕ → Ω → ℝ := fun j ω ↦
      ProbabilityTheory.radialAnnulusCutoff μ ((2 : ℝ) ^ (-α))
        (X ω / (2 : ℝ) ^ ((j : ℝ) * α))
    have hann_mem : ∀ j : ℕ, ann j ∈ 𝓗 := fun j ↦
      (show ann j = fun ω ↦ ProbabilityTheory.radialAnnulusCutoff μ ((2 : ℝ) ^ (-α))
          (((2 : ℝ) ^ ((j : ℝ) * α))⁻¹ * X ω) by ext ω; dsimp only [ann]; rw [div_eq_inv_mul]) ▸
        hEh.isPengObservableSpace.comp_one (hEh.isPengObservableSpace.smul_mem _ hX)
          (ProbabilityTheory.isPengBoundedLip_radialAnnulusCutoff μ ((2 : ℝ) ^ (-α))).isPengLocalLip
    let c_j : ℕ → ℝ := fun j ↦ ((1 + μ) * (2 : ℝ) ^ ((j : ℝ) * α)) ^ s
    let g_j : ℕ → Ω → ℝ := fun j ω ↦ c_j j * ann j ω
    have hg_mem : ∀ j : ℕ, g_j j ∈ 𝓗 := fun j ↦
      hEh.isPengObservableSpace.smul_mem (c_j j) (hann_mem j)
    let S_rhs : Ω → ℝ := fun ω ↦ 1 + ∑ j ∈ Finset.range (k + 2 + K₀), g_j j ω
    have hS_mem : S_rhs ∈ 𝓗 := hEh.isPengObservableSpace.add_mem hEh.isPengObservableSpace.one_mem
      (hEh.isPengObservableSpace.sum_mem _ fun j _ ↦ hg_mem j)
    have hZ_le_S : Z n ≤ S_rhs := fun ω ↦ by
      have hdiv_eq : μ * X ω / (n : ℝ) ^ α = X ω / R := by dsimp only [R]; field_simp [hμ0.ne']
      calc Z n ω ≤ (Max.max |X ω| 1) ^ s * g (μ * X ω / (n : ℝ) ^ α) := hZ_dom n ω
        _ = (Max.max |X ω| 1) ^ s * g (X ω / R) := by rw [hdiv_eq]
        _ ≤ S_rhs ω := by
            simpa only [S_rhs, g_j, c_j, ann, show k + 1 + K₀ + 1 = k + 2 + K₀ by omega] using
              max_abs_one_rpow_mul_cutoff_le hg1 hg_out hμ0 hμ1 hα hs_pos hR (k + 1 + K₀) hRK (X ω)
    have h_cap_j : ∀ j : ℕ,
        Eh (ann j) ≤ (V {ω | μ * (2 : ℝ) ^ (((j : ℝ) - 1) * α) < |X ω|} : EReal) := fun j ↦
      hEh.le_pengUpperCapacity_of_le_indicator (hann_mem j) fun ω ↦ by
        refine (radialAnnulusCutoff_le_indicator_L2 hμ0 hμ1 j (X ω)).trans ?_
        by_cases hω : μ * (2 : ℝ) ^ (((j : ℝ) - 1) * α) < |X ω|
        · calc Set.indicator
                  {x : ℝ | μ * (2 : ℝ) ^ (((j : ℝ) - 1) * α) < |x| ∧
                    |x| ≤ (1 + μ) * (2 : ℝ) ^ ((j : ℝ) * α)} (1 : ℝ → ℝ) (X ω)
              ≤ 1 := Set.indicator_le_self' (fun _ _ ↦ zero_le_one) (X ω)
            _ = Set.indicator {ω' | μ * (2 : ℝ) ^ (((j : ℝ) - 1) * α) < |X ω'|}
                  (1 : Ω → ℝ) ω := by
                rw [Set.indicator_of_mem hω, Pi.one_apply]
        · have hnot : X ω ∉ {x : ℝ | μ * (2 : ℝ) ^ (((j : ℝ) - 1) * α) < |x| ∧
              |x| ≤ (1 + μ) * (2 : ℝ) ^ ((j : ℝ) * α)} := fun h ↦ hω h.1
          rw [Set.indicator_of_notMem hnot]
          exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
    have h_Eh_sum_le : Eh S_rhs ≤
        ((1 + (1 + μ) ^ s * ∑ j ∈ Finset.range (k + 2 + K₀), u j : ℝ) : EReal) := by
      have h_add : Eh S_rhs = (1 : EReal) +
          Eh (fun ω ↦ ∑ j ∈ Finset.range (k + 2 + K₀), g_j j ω) := by
        rw [show S_rhs = fun ω ↦ (∑ j ∈ Finset.range (k + 2 + K₀), g_j j ω) + 1 by
            ext ω; dsimp only [S_rhs]; ring,
          hEh.map_add_const (hEh.isPengObservableSpace.sum_mem _ fun j _ ↦ hg_mem j) 1,
          add_comm, EReal.coe_one]
      have h_sum_le := hEh.map_sum_le_of_nonneg (Finset.range (k + 2 + K₀))
        (fun j _ ↦ hg_mem j) (fun j _ ω ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _)
          (ProbabilityTheory.radialAnnulusCutoff_nonneg _ _ _))
      have h_term_le : ∀ j ∈ Finset.range (k + 2 + K₀),
          Eh (g_j j) ≤ (((1 + μ) ^ s * u j : ℝ) : EReal) := fun j _ ↦ by
        have hc_pos : 0 < c_j j := Real.rpow_pos_of_pos (by positivity) s
        have hc_eq : c_j j = (1 + μ) ^ s * (2 : ℝ) ^ ((j : ℝ) * α * s) := by
          dsimp only [c_j]
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul two_pos.le]
        calc Eh (g_j j) = (c_j j : EReal) * Eh (ann j) := hEh.map_smul_of_pos hc_pos (hann_mem j)
          _ ≤ (c_j j : EReal) * (V {ω | μ * (2 : ℝ) ^ (((j : ℝ) - 1) * α) < |X ω|} : EReal) :=
              mul_le_mul_of_nonneg_left (h_cap_j j) (EReal.coe_nonneg.mpr hc_pos.le)
          _ = (((1 + μ) ^ s * u j : ℝ) : EReal) := by
              rw [← EReal.coe_mul, hc_eq]; dsimp only [u]; congr 1; ring
      rw [h_add]
      calc (1 : EReal) + Eh (fun ω ↦ ∑ j ∈ Finset.range (k + 2 + K₀), g_j j ω)
          ≤ (1 : EReal) + ∑ j ∈ Finset.range (k + 2 + K₀), Eh (g_j j) := add_le_add le_rfl h_sum_le
        _ ≤ (1 : EReal) + ∑ j ∈ Finset.range (k + 2 + K₀), (((1 + μ) ^ s * u j : ℝ) : EReal) :=
            add_le_add le_rfl (Finset.sum_le_sum h_term_le)
        _ = ((1 + (1 + μ) ^ s * ∑ j ∈ Finset.range (k + 2 + K₀), u j : ℝ) : EReal) := by
            rw [← coe_finset_sum_ereal, ← Finset.mul_sum, ← EReal.coe_one, ← EReal.coe_add]
    have h_Zn_le := (hEh.mono (hZ_mem n) hS_mem hZ_le_S).trans h_Eh_sum_le
    have h_Zn_bot : Eh (Z n) ≠ ⊥ :=
      ((EReal.bot_lt_coe 0).trans_le (hEh.nonneg_of_nonneg (hZ_mem n) (hZ_nn n))).ne'
    exact EReal.coe_le_coe_iff.mp
      ((EReal.coe_toReal (h_Zn_le.trans_lt (EReal.coe_lt_top _)).ne h_Zn_bot).symm ▸ h_Zn_le)
  obtain ⟨_, _, c₂, hc₂, hratio⟩ := hl.dyadic_ratio_bounds hl_meas hl_pos
  obtain ⟨h_tail_sum, _, _, C_tail, hC_tail, h_tail_bd⟩ :=
    lemma3_1_iii hl hl_meas hl_pos (neg_lt_zero.mpr hr)
  obtain ⟨C_sh, hC_sh, hsh⟩ := potter_rpow_neg_mul_back_shift hl hl_meas hl_pos hr (K₀ + 1)
  let C_tot : ℝ := (1 + μ) ^ s * c₂ * C_tail * C_sh
  let B : ℝ := (∑' n : ℕ+, (n : ℝ) ^ (-1 - r) * l (n : ℝ)) +
    C_tot * ∑' j : ℕ, (2 : ℝ) ^ ((j : ℝ) * (-r)) * l ((2 : ℝ) ^ j) * u j
  refine summable_of_sum_le (c := B) (fun n ↦
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (hl_pos _ (Nat.cast_pos.mpr n.pos)).le)
      (EReal.toReal_nonneg (hEh.nonneg_of_nonneg (hZ_mem n) (hZ_nn n)))) fun s_fin ↦ ?_
  rw [show (fun n : ℕ+ ↦ (n : ℝ) ^ (α * p - α * s - 1) * l (n : ℝ) * (Eh (Z n)).toReal) =
      fun n : ℕ+ ↦ (n : ℝ) ^ (-1 - r) * l (n : ℝ) * (Eh (Z n)).toReal by ext n; rw [hexp_eq]]
  let mkPNat : ℕ → ℕ+ := fun m ↦ ⟨max m 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right m 1)⟩
  let f_nat : ℕ → ℝ := fun m ↦
    (m : ℝ) ^ (-1 - r) * l (m : ℝ) * (Eh (Z (mkPNat m))).toReal
  let w : ℕ → ℝ := fun k ↦
    ∑ n ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ), (n : ℝ) ^ (-1 - r) * l (n : ℝ)
  have hw_nn : ∀ k : ℕ, 0 ≤ w k := fun k ↦ Finset.sum_nonneg fun n hn ↦
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (hl_pos _ (by exact_mod_cast Nat.one_le_two_pow.trans (Finset.mem_Ico.mp hn).1)).le
  have hw_le : ∀ k : ℕ, w k ≤ c₂ * ((2 : ℝ) ^ ((k : ℝ) * (-r)) * l ((2 : ℝ) ^ k)) := fun k ↦ by
    have hcard : (Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ)).card = 2 ^ k := by
      rw [Nat.card_Ico, pow_succ']; omega
    have hterm : ∀ n ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ),
        (n : ℝ) ^ (-1 - r) * l (n : ℝ) ≤ ((2 : ℝ) ^ k) ^ (-1 - r) * (c₂ * l ((2 : ℝ) ^ k)) :=
      fun n hn ↦ by
        obtain ⟨hn_lo, _⟩ := Finset.mem_Ico.mp hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.one_le_two_pow.trans hn_lo
        have h_l := ((hratio k).2 n hn).2
        have h_exp := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)
          (by exact_mod_cast hn_lo : (2 : ℝ) ^ k ≤ (n : ℝ)) (by linarith : (-1 - r) ≤ 0)
        have h_l_nn : 0 ≤ l (n : ℝ) := (hl_pos _ hn_pos).le
        gcongr
    have h2k_eq : (2 : ℝ) ^ k * ((2 : ℝ) ^ k) ^ (-1 - r) = (2 : ℝ) ^ ((k : ℝ) * (-r)) := by
      rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos]
      congr 1; ring
    calc w k ≤ ∑ _n ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ),
            ((2 : ℝ) ^ k) ^ (-1 - r) * (c₂ * l ((2 : ℝ) ^ k)) := Finset.sum_le_sum hterm
      _ = (2 : ℝ) ^ k * (((2 : ℝ) ^ k) ^ (-1 - r) * (c₂ * l ((2 : ℝ) ^ k))) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      _ = c₂ * ((2 : ℝ) ^ ((k : ℝ) * (-r)) * l ((2 : ℝ) ^ k)) := by
          rw [← mul_assoc (2 ^ k : ℝ), h2k_eq]; ring
  let N : ℕ := s_fin.sup (fun n : ℕ+ ↦ (n : ℕ)) + 1
  have hf_nat_nn : ∀ m : ℕ, 1 ≤ m → 0 ≤ f_nat m := fun m hm ↦
    mul_nonneg
      (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hl_pos _ (by exact_mod_cast hm)).le)
      (EReal.toReal_nonneg (hEh.nonneg_of_nonneg (hZ_mem _) (hZ_nn _)))
  have h_dyad_block : ∀ k : ℕ,
      ∑ m ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ), f_nat m ≤
        w k + (1 + μ) ^ s * (w k * ∑ j ∈ Finset.range (k + 2 + K₀), u j) := fun k ↦ by
    have hpt : ∀ m ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ), f_nat m ≤
        ((m : ℝ) ^ (-1 - r) * l (m : ℝ)) *
          (1 + (1 + μ) ^ s * ∑ j ∈ Finset.range (k + 2 + K₀), u j) := fun m hm ↦ by
      have hm1 : 1 ≤ m := Nat.one_le_two_pow.trans (Finset.mem_Ico.mp hm).1
      have hm_eq : (mkPNat m : ℕ) = m := max_eq_left hm1
      have hm' : (mkPNat m : ℕ) ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ) := by rwa [hm_eq]
      exact mul_le_mul_of_nonneg_left (hEh_bound k (mkPNat m) hm')
        (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
          (hl_pos _ (by exact_mod_cast hm1)).le)
    calc ∑ m ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ), f_nat m
        ≤ ∑ m ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ), ((m : ℝ) ^ (-1 - r) * l (m : ℝ)) *
            (1 + (1 + μ) ^ s * ∑ j ∈ Finset.range (k + 2 + K₀), u j) := Finset.sum_le_sum hpt
      _ = w k * (1 + (1 + μ) ^ s * ∑ j ∈ Finset.range (k + 2 + K₀), u j) :=
          (Finset.sum_mul _ _ _).symm
      _ = w k + (1 + μ) ^ s * (w k * ∑ j ∈ Finset.range (k + 2 + K₀), u j) := by ring
  have h_w_sum : ∑ k ∈ Finset.range N, w k ≤ ∑' n : ℕ+, (n : ℝ) ^ (-1 - r) * l (n : ℝ) := by
    classical
    let S_nat : Finset ℕ :=
      (Finset.range N).biUnion fun k ↦ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ)
    let S_pnat : Finset ℕ+ := S_nat.preimage PNat.val PNat.coe_injective.injOn
    have hS_img : S_pnat.image PNat.val = S_nat := by
      rw [Finset.image_preimage]; ext m
      simp only [Finset.mem_filter, Set.mem_range, and_iff_left_iff_imp]
      intro hm; obtain ⟨k, _, hmk⟩ := Finset.mem_biUnion.mp hm
      exact ⟨⟨m, Nat.one_le_two_pow.trans (Finset.mem_Ico.mp hmk).1⟩, rfl⟩
    calc ∑ k ∈ Finset.range N, w k
        = ∑ m ∈ S_nat, (m : ℝ) ^ (-1 - r) * l (m : ℝ) :=
          (Finset.sum_biUnion (dyadic_blocks_pairwiseDisjoint N)).symm
      _ = ∑ n ∈ S_pnat, (n : ℝ) ^ (-1 - r) * l (n : ℝ) := by
          rw [← hS_img, Finset.sum_image fun _ _ _ _ h ↦ PNat.coe_injective h]
      _ ≤ ∑' n : ℕ+, (n : ℝ) ^ (-1 - r) * l (n : ℝ) :=
          hsum_base.sum_le_tsum S_pnat fun n _ ↦
            mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
              (hl_pos _ (Nat.cast_pos.mpr n.pos)).le
  let M_j : ℕ := N + 1 + K₀
  have h_swap : ∑ k ∈ Finset.range N, w k * ∑ j ∈ Finset.range (k + 2 + K₀), u j ≤
      ∑ j ∈ Finset.range M_j, u j * ∑ k ∈ Finset.Ico (j - (K₀ + 1)) N, w k := by
    have h_le_M : ∑ k ∈ Finset.range N, w k * ∑ j ∈ Finset.range (k + 2 + K₀), u j =
        ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range M_j, if j < k + 2 + K₀ then w k * u j else 0 := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_filter]
      have hflt :
          (Finset.range M_j).filter (fun j ↦ j < k + 2 + K₀) = Finset.range (k + 2 + K₀) := by
        ext j; have hkN : k < N := Finset.mem_range.mp hk
        simp only [Finset.mem_filter, Finset.mem_range, M_j]; omega
      rw [hflt]
    rw [h_le_M, Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) fun _ _ _ ↦
      mul_nonneg (hu_nn j) (hw_nn _)).trans_eq'
      (Finset.sum_congr rfl fun k _ ↦ mul_comm (u j) (w k))
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    exact Finset.mem_Ico.mpr ⟨Nat.sub_le_of_le_add (by omega), hk.1⟩
  have h_inner : ∀ j : ℕ, ∑ k ∈ Finset.Ico (j - (K₀ + 1)) N, w k ≤
      (c₂ * C_tail * C_sh) * ((2 : ℝ) ^ ((j : ℝ) * (-r)) * l ((2 : ℝ) ^ j)) := fun j ↦ by
    let a : ℕ := j - (K₀ + 1)
    let emb : ↥(Finset.Ico a N) ↪ {m : ℕ | a ≤ m} :=
      ⟨fun (m : ↥(Finset.Ico a N)) ↦ ⟨m.1, (Finset.mem_Ico.mp m.2).1⟩,
        fun _ _ h ↦ Subtype.ext (congrArg (fun z : {m : ℕ | a ≤ m} ↦ (z : ℕ)) h)⟩
    let S_sub : Finset {m : ℕ | a ≤ m} := (Finset.Ico a N).attach.map emb
    have h_tsum_sub : ∑ k ∈ Finset.Ico a N, (2 : ℝ) ^ ((k : ℝ) * (-r)) * l ((2 : ℝ) ^ k) ≤
        ∑' m : {m : ℕ | a ≤ m}, (2 : ℝ) ^ (((m : ℕ) : ℝ) * (-r)) * l ((2 : ℝ) ^ (m : ℕ)) := by
      have heq : ∑ k ∈ Finset.Ico a N, (2 : ℝ) ^ ((k : ℝ) * (-r)) * l ((2 : ℝ) ^ k) =
          ∑ m ∈ S_sub, (2 : ℝ) ^ (((m : ℕ) : ℝ) * (-r)) * l ((2 : ℝ) ^ (m : ℕ)) := by
        dsimp only [S_sub, emb]
        rw [Finset.sum_map, ← Finset.sum_attach (Finset.Ico a N)]; rfl
      rw [heq]
      exact (h_tail_sum a).sum_le_tsum S_sub fun _ _ ↦
        mul_nonneg (Real.rpow_pos_of_pos two_pos _).le (hl_pos _ (by positivity)).le
    calc ∑ k ∈ Finset.Ico a N, w k
        ≤ ∑ k ∈ Finset.Ico a N, c₂ * ((2 : ℝ) ^ ((k : ℝ) * (-r)) * l ((2 : ℝ) ^ k)) :=
          Finset.sum_le_sum fun k _ ↦ hw_le k
      _ = c₂ * ∑ k ∈ Finset.Ico a N, (2 : ℝ) ^ ((k : ℝ) * (-r)) * l ((2 : ℝ) ^ k) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ c₂ * ∑' m : {m : ℕ | a ≤ m}, (2 : ℝ) ^ (((m : ℕ) : ℝ) * (-r)) * l ((2 : ℝ) ^ (m : ℕ)) :=
          mul_le_mul_of_nonneg_left h_tsum_sub hc₂.le
      _ ≤ c₂ * (C_tail * (2 : ℝ) ^ ((a : ℝ) * (-r)) * l ((2 : ℝ) ^ a)) :=
          mul_le_mul_of_nonneg_left (h_tail_bd a).2 hc₂.le
      _ ≤ c₂ * (C_tail * (C_sh * ((2 : ℝ) ^ ((j : ℝ) * (-r)) * l ((2 : ℝ) ^ j)))) := by
          rw [mul_assoc C_tail]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hsh j) hC_tail.le) hc₂.le
      _ = (c₂ * C_tail * C_sh) * ((2 : ℝ) ^ ((j : ℝ) * (-r)) * l ((2 : ℝ) ^ j)) := by ring
  have h_dbl : ∑ k ∈ Finset.range N, w k * ∑ j ∈ Finset.range (k + 2 + K₀), u j ≤
      (c₂ * C_tail * C_sh) *
        ∑' j : ℕ, (2 : ℝ) ^ ((j : ℝ) * (-r)) * l ((2 : ℝ) ^ j) * u j := by
    calc ∑ k ∈ Finset.range N, w k * ∑ j ∈ Finset.range (k + 2 + K₀), u j
        ≤ ∑ j ∈ Finset.range M_j, u j * ∑ k ∈ Finset.Ico (j - (K₀ + 1)) N, w k := h_swap
      _ ≤ ∑ j ∈ Finset.range M_j,
            u j * ((c₂ * C_tail * C_sh) * ((2 : ℝ) ^ ((j : ℝ) * (-r)) * l ((2 : ℝ) ^ j))) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (h_inner j) (hu_nn j)
      _ = (c₂ * C_tail * C_sh) *
            ∑ j ∈ Finset.range M_j, (2 : ℝ) ^ ((j : ℝ) * (-r)) * l ((2 : ℝ) ^ j) * u j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ (c₂ * C_tail * C_sh) *
            ∑' j : ℕ, (2 : ℝ) ^ ((j : ℝ) * (-r)) * l ((2 : ℝ) ^ j) * u j :=
          mul_le_mul_of_nonneg_left
            (hdyad_u.sum_le_tsum (Finset.range M_j) fun j _ ↦
              mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos two_pos _).le
                (hl_pos _ (by positivity)).le) (hu_nn j))
            (mul_nonneg (mul_nonneg hc₂.le hC_tail.le) hC_sh.le)
  calc ∑ n ∈ s_fin, (n : ℝ) ^ (-1 - r) * l (n : ℝ) * (Eh (Z n)).toReal
      = ∑ n ∈ s_fin, f_nat (n : ℕ) := Finset.sum_congr rfl fun n _ ↦ by
          dsimp only [f_nat]
          rw [show mkPNat (n : ℕ) = n from Subtype.ext (max_eq_left n.pos)]
    _ ≤ ∑ k ∈ Finset.range N, ∑ m ∈ Finset.Ico (2 ^ k : ℕ) (2 ^ (k + 1) : ℕ), f_nat m :=
        finset_pnat_sum_le_dyadic_sum hf_nat_nn s_fin
    _ ≤ ∑ k ∈ Finset.range N, (w k + (1 + μ) ^ s * (w k * ∑ j ∈ Finset.range (k + 2 + K₀), u j)) :=
        Finset.sum_le_sum fun k _ ↦ h_dyad_block k
    _ = (∑ k ∈ Finset.range N, w k) +
          (1 + μ) ^ s * ∑ k ∈ Finset.range N, w k * ∑ j ∈ Finset.range (k + 2 + K₀), u j := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ (∑' n : ℕ+, (n : ℝ) ^ (-1 - r) * l (n : ℝ)) +
          (1 + μ) ^ s * ((c₂ * C_tail * C_sh) *
            ∑' j : ℕ, (2 : ℝ) ^ ((j : ℝ) * (-r)) * l ((2 : ℝ) ^ j) * u j) :=
        add_le_add h_w_sum (mul_le_mul_of_nonneg_left h_dbl (by positivity))
    _ = B := by dsimp only [B, C_tot]; ring

/-- Truncated-moment convergence for any radial cutoff `g : ℝ → ℝ` with `0 ≤ g ≤ 1` and
`g = 0` outside `[-1, 1]`, assuming observable membership of
`ω ↦ |X ω| ^ s * g (μ * X ω / n ^ α)`. -/
theorem lemma3_3_general_of_mem {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → ℝ)}
    {Eh : (Ω → ℝ) → EReal} {X : Ω → ℝ} {l g : ℝ → ℝ} {μ α p s : ℝ}
    (hEh : ProbabilityTheory.IsPengSublinearExpectation 𝓗 Eh) (hX : X ∈ 𝓗)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hα : 0 < α) (hp : 0 < p) (hs : p < s)
    (hl : Asymptotics.IsSlowlyVarying l) (hl_meas : Measurable l) (hl_pos : ∀ x > 0, 0 < l x)
    (hC : ProbabilityTheory.ChoquetIntegrable (ProbabilityTheory.pengUpperCapacity 𝓗 Eh)
      (fun ω ↦ |X ω| ^ p * l (|X ω| ^ (1 / α))))
    (hg0 : ∀ y, 0 ≤ g y) (hg1 : ∀ y, g y ≤ 1) (hg_out : ∀ y, 1 < |y| → g y = 0)
    (hmem : ∀ n : ℕ+, (fun ω ↦ |X ω| ^ s * g (μ * X ω / (n : ℝ) ^ α)) ∈ 𝓗) :
    Summable (fun n : ℕ+ ↦
      (n : ℝ) ^ (α * p - α * s - 1) * l (n : ℝ) *
        (Eh (fun ω ↦ |X ω| ^ s * g (μ * X ω / (n : ℝ) ^ α))).toReal) :=
  lemma3_3_of_dom hEh hX hμ0 hμ1 hα hp hs hl hl_meas hl_pos hC hg1 hg_out
    (fun n ω ↦ |X ω| ^ s * g (μ * X ω / (n : ℝ) ^ α))
    hmem
    (fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) s) (hg0 _))
    (fun _ _ ↦ mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (abs_nonneg _) (le_max_left _ _) (hp.trans hs).le) (hg0 _))

/-- Automatic truncated-moment convergence for `1 ≤ s` and any `g ∈ C_{l,Lip}(ℝ)` with
`0 ≤ g ≤ 1` and `g = 0` outside `[-1, 1]`. -/
theorem lemma3_3_general_of_one_le {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → ℝ)}
    {Eh : (Ω → ℝ) → EReal} {X : Ω → ℝ} {l g : ℝ → ℝ} {μ α p s : ℝ}
    (hEh : ProbabilityTheory.IsPengSublinearExpectation 𝓗 Eh) (hX : X ∈ 𝓗)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hα : 0 < α) (hp : 0 < p) (hs : p < s) (hs1 : 1 ≤ s)
    (hl : Asymptotics.IsSlowlyVarying l) (hl_meas : Measurable l) (hl_pos : ∀ x > 0, 0 < l x)
    (hC : ProbabilityTheory.ChoquetIntegrable (ProbabilityTheory.pengUpperCapacity 𝓗 Eh)
      (fun ω ↦ |X ω| ^ p * l (|X ω| ^ (1 / α))))
    (hg_lip : ProbabilityTheory.IsPengLocalLip g)
    (hg0 : ∀ y, 0 ≤ g y) (hg1 : ∀ y, g y ≤ 1) (hg_out : ∀ y, 1 < |y| → g y = 0) :
    Summable (fun n : ℕ+ ↦
      (n : ℝ) ^ (α * p - α * s - 1) * l (n : ℝ) *
        (Eh (fun ω ↦ |X ω| ^ s * g (μ * X ω / (n : ℝ) ^ α))).toReal) := by
  refine lemma3_3_general_of_mem hEh hX hμ0 hμ1 hα hp hs hl hl_meas hl_pos hC hg0 hg1 hg_out
    fun n ↦ ?_
  have h_cut : (fun ω ↦ g (μ * X ω / (n : ℝ) ^ α)) ∈ 𝓗 :=
    (show (fun ω ↦ g (μ * X ω / (n : ℝ) ^ α)) =
        fun ω ↦ g ((μ / (n : ℝ) ^ α) * X ω) by ext ω; ring_nf) ▸
      hEh.isPengObservableSpace.comp_one (hEh.isPengObservableSpace.smul_mem _ hX) hg_lip
  exact hEh.isPengObservableSpace.mul_mem (hEh.isPengObservableSpace.abs_rpow_mem hX hs1) h_cut

/-- Unconditional regularized truncated-moment convergence for all `0 < p < s` and any
`g ∈ C_{l,Lip}(ℝ)` with `0 ≤ g ≤ 1` and `g = 0` outside `[-1, 1]`. -/
theorem lemma3_3_general_max_abs_one {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → ℝ)}
    {Eh : (Ω → ℝ) → EReal} {X : Ω → ℝ} {l g : ℝ → ℝ} {μ α p s : ℝ}
    (hEh : ProbabilityTheory.IsPengSublinearExpectation 𝓗 Eh) (hX : X ∈ 𝓗)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hα : 0 < α) (hp : 0 < p) (hs : p < s)
    (hl : Asymptotics.IsSlowlyVarying l) (hl_meas : Measurable l) (hl_pos : ∀ x > 0, 0 < l x)
    (hC : ProbabilityTheory.ChoquetIntegrable (ProbabilityTheory.pengUpperCapacity 𝓗 Eh)
      (fun ω ↦ |X ω| ^ p * l (|X ω| ^ (1 / α))))
    (hg_lip : ProbabilityTheory.IsPengLocalLip g)
    (hg0 : ∀ y, 0 ≤ g y) (hg1 : ∀ y, g y ≤ 1) (hg_out : ∀ y, 1 < |y| → g y = 0) :
    Summable (fun n : ℕ+ ↦
      (n : ℝ) ^ (α * p - α * s - 1) * l (n : ℝ) *
        (Eh (fun ω ↦ (Max.max |X ω| 1) ^ s * g (μ * X ω / (n : ℝ) ^ α))).toReal) := by
  refine lemma3_3_of_dom hEh hX hμ0 hμ1 hα hp hs hl hl_meas hl_pos hC hg1 hg_out
    (fun n ω ↦ (Max.max |X ω| 1) ^ s * g (μ * X ω / (n : ℝ) ^ α))
    (fun n ↦ ?_)
    (fun _ _ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) s) (hg0 _))
    (fun _ _ ↦ le_rfl)
  have h_cut : (fun ω ↦ g (μ * X ω / (n : ℝ) ^ α)) ∈ 𝓗 :=
    (show (fun ω ↦ g (μ * X ω / (n : ℝ) ^ α)) =
        fun ω ↦ g ((μ / (n : ℝ) ^ α) * X ω) by ext ω; ring_nf) ▸
      hEh.isPengObservableSpace.comp_one (hEh.isPengObservableSpace.smul_mem _ hX) hg_lip
  exact hEh.isPengObservableSpace.mul_mem
    (hEh.isPengObservableSpace.max_abs_one_rpow_mem hX (hp.trans hs).le) h_cut

/-- Truncated-moment convergence for `pengRadialCutoff μ` assuming observable membership of
`ω ↦ |X ω| ^ s * pengRadialCutoff μ (μ * X ω / n ^ α)`. -/
theorem lemma3_3_of_mem {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → ℝ)} {Eh : (Ω → ℝ) → EReal}
    {X : Ω → ℝ} {l : ℝ → ℝ} {μ α p s : ℝ}
    (hEh : ProbabilityTheory.IsPengSublinearExpectation 𝓗 Eh) (hX : X ∈ 𝓗)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hα : 0 < α) (hp : 0 < p) (hs : p < s)
    (hl : Asymptotics.IsSlowlyVarying l) (hl_meas : Measurable l) (hl_pos : ∀ x > 0, 0 < l x)
    (hC : ProbabilityTheory.ChoquetIntegrable (ProbabilityTheory.pengUpperCapacity 𝓗 Eh)
      (fun ω ↦ |X ω| ^ p * l (|X ω| ^ (1 / α))))
    (hmem : ∀ n : ℕ+, (fun ω ↦ |X ω| ^ s *
      ProbabilityTheory.pengRadialCutoff μ (μ * X ω / (n : ℝ) ^ α)) ∈ 𝓗) :
    Summable (fun n : ℕ+ ↦
      (n : ℝ) ^ (α * p - α * s - 1) * l (n : ℝ) *
        (Eh (fun ω ↦ |X ω| ^ s *
          ProbabilityTheory.pengRadialCutoff μ (μ * X ω / (n : ℝ) ^ α))).toReal) :=
  lemma3_3_general_of_mem hEh hX hμ0 hμ1 hα hp hs hl hl_meas hl_pos hC
    (ProbabilityTheory.pengRadialCutoff_nonneg μ)
    (ProbabilityTheory.pengRadialCutoff_le_one μ)
    (fun _ hy ↦ ProbabilityTheory.pengRadialCutoff_eq_zero hμ1 hy.le) hmem

/-- Automatic truncated-moment convergence for `pengRadialCutoff μ` when `1 ≤ s`. -/
theorem lemma3_3_of_one_le {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → ℝ)}
    {Eh : (Ω → ℝ) → EReal} {X : Ω → ℝ} {l : ℝ → ℝ} {μ α p s : ℝ}
    (hEh : ProbabilityTheory.IsPengSublinearExpectation 𝓗 Eh) (hX : X ∈ 𝓗)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hα : 0 < α) (hp : 0 < p) (hs : p < s) (hs1 : 1 ≤ s)
    (hl : Asymptotics.IsSlowlyVarying l) (hl_meas : Measurable l) (hl_pos : ∀ x > 0, 0 < l x)
    (hC : ProbabilityTheory.ChoquetIntegrable (ProbabilityTheory.pengUpperCapacity 𝓗 Eh)
      (fun ω ↦ |X ω| ^ p * l (|X ω| ^ (1 / α)))) :
    Summable (fun n : ℕ+ ↦
      (n : ℝ) ^ (α * p - α * s - 1) * l (n : ℝ) *
        (Eh (fun ω ↦ |X ω| ^ s *
          ProbabilityTheory.pengRadialCutoff μ (μ * X ω / (n : ℝ) ^ α))).toReal) :=
  lemma3_3_general_of_one_le hEh hX hμ0 hμ1 hα hp hs hs1 hl hl_meas hl_pos hC
    (ProbabilityTheory.isPengBoundedLip_pengRadialCutoff μ).isPengLocalLip
    (ProbabilityTheory.pengRadialCutoff_nonneg μ)
    (ProbabilityTheory.pengRadialCutoff_le_one μ)
    (fun _ hy ↦ ProbabilityTheory.pengRadialCutoff_eq_zero hμ1 hy.le)

/-- Unconditional regularized truncated-moment convergence for `pengRadialCutoff μ` and all
`0 < p < s` using `(Max.max |X| 1) ^ s * pengRadialCutoff μ (μ * X / n^α) ∈ 𝓗`. -/
theorem lemma3_3_max_abs_one {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → ℝ)}
    {Eh : (Ω → ℝ) → EReal} {X : Ω → ℝ} {l : ℝ → ℝ} {μ α p s : ℝ}
    (hEh : ProbabilityTheory.IsPengSublinearExpectation 𝓗 Eh) (hX : X ∈ 𝓗)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) (hα : 0 < α) (hp : 0 < p) (hs : p < s)
    (hl : Asymptotics.IsSlowlyVarying l) (hl_meas : Measurable l) (hl_pos : ∀ x > 0, 0 < l x)
    (hC : ProbabilityTheory.ChoquetIntegrable (ProbabilityTheory.pengUpperCapacity 𝓗 Eh)
      (fun ω ↦ |X ω| ^ p * l (|X ω| ^ (1 / α)))) :
    Summable (fun n : ℕ+ ↦
      (n : ℝ) ^ (α * p - α * s - 1) * l (n : ℝ) *
        (Eh (fun ω ↦ (Max.max |X ω| 1) ^ s *
          ProbabilityTheory.pengRadialCutoff μ (μ * X ω / (n : ℝ) ^ α))).toReal) :=
  lemma3_3_general_max_abs_one hEh hX hμ0 hμ1 hα hp hs hl hl_meas hl_pos hC
    (ProbabilityTheory.isPengBoundedLip_pengRadialCutoff μ).isPengLocalLip
    (ProbabilityTheory.pengRadialCutoff_nonneg μ)
    (ProbabilityTheory.pengRadialCutoff_le_one μ)
    (fun _ hy ↦ ProbabilityTheory.pengRadialCutoff_eq_zero hμ1 hy.le)

end CutoffsAndLemma33

end Papers.arxiv_2312_08781

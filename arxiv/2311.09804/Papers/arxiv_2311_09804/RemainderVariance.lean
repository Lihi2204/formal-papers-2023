module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qunqiang Feng, Shuai Guo, Zhishui Hu,
   "Average Jaccard index of random graphs", arXiv:2311.09804, https://arxiv.org/abs/2311.09804,
   DOI: https://doi.org/10.1017/jpr.2023.112. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.Defs
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2311_09804.Basic
public import Papers.arxiv_2311_09804.RemainderDefinitions

import Papers.arxiv_2311_09804.RemainderEdgeBlocks
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Moments.Chebyshev

/-!
# Asymptotic Covariance and Variance Bounds for the Average Jaccard Remainder

This module proves the asymptotic covariance bounds for shared-vertex and disjoint-vertex remainder
pairs, deduces `Var[R_n] = O(n (1 - p))` and `Var[R_n] = o(n^2 p (1 - p))` as `n p → ∞`, and
establishes convergence in probability `R_n / (n √(p (1 - p))) →_P 0`, proved in Lean with
standard axioms. It re-exports `Papers.arxiv_2311_09804.RemainderDefinitions`.

## Main declarations

- **Asymptotic covariances of `pairRemainder`**:
  `cov_pairRemainder_one_two_one_three_isBigO` and `cov_pairRemainder_one_two_three_four_isBigO`.
- **Total remainder variance and convergence in probability**: `variance_totalRemainder_isBigO`,
  `variance_totalRemainder_isLittleO`, and `tendsto_prob_totalRemainder_div`.

## Source correspondence

`main.tex` (Section 3):
- Eqs. `(28)`–`(31)`:
  `cov_pairRemainder_one_two_one_three_isBigO`.
- Eqs. `(32)`–`(35)` (`\label{ER12R34}`–`\label{EV125V345}`):
  `cov_pairRemainder_one_two_three_four_isBigO`.
- Eq. `(24)`, unnumbered display at line 713, and preceding
  $R_n / (n \sqrt{p(1-p)}) \to_P 0$: `variance_totalRemainder_isBigO`,
  `variance_totalRemainder_isLittleO`, `tendsto_prob_totalRemainder_div`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_09804

open Asymptotics Filter MeasureTheory Measure ProbabilityTheory SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory SimpleGraph Topology

/-! ### 5. Asymptotic covariances of `pairRemainder` -/

section AsymptoticCovariances

/-- Asymptotic covariance of `pairRemainder` for pairs sharing one vertex: as `n * p n → ∞`,
`cov[pairRemainder · 0 1, pairRemainder · 0 2] = O((1 - p n) / n ^ 2)`. -/
theorem cov_pairRemainder_one_two_one_three_isBigO {p : ℕ → unitInterval}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop) :
    (fun n : ℕ ↦
        if hn : 3 ≤ n then
          cov[fun G : SimpleGraph (Fin n) ↦
                pairRemainder n (p n) G ⟨0, by omega⟩ ⟨1, by omega⟩,
              fun G : SimpleGraph (Fin n) ↦
                pairRemainder n (p n) G ⟨0, by omega⟩ ⟨2, by omega⟩; G(Fin n, p n)]
        else 0)
      =O[atTop] (fun n : ℕ ↦ (1 - (p n : ℝ)) / (n : ℝ) ^ 2) := by
  have hn_top := tendsto_natCast_of_tendsto_mul_unitInterval hp
  obtain ⟨C₁, hC₁_nn, hE₁⟩ := eventually_integral_scaledUnionErr_sq_le hp
  obtain ⟨C₂₀, hC₂₀_nn, hE₂₀⟩ := eventually_integral_scaledUnionErrShift_sq_le hp 0
  obtain ⟨C₂₁, hC₂₁_nn, hE₂₁⟩ := eventually_integral_scaledUnionErrShift_sq_le hp 1
  obtain ⟨C₃, hC₃_nn, hE₃⟩ := eventually_integral_inv_one_add_pow_four_le hp
  let C : ℝ := 4 * (C₁ + C₁ + 4 * (C₂₀ + C₂₁) + 4 * C₃)
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [hE₁, hE₂₀, hE₂₁, hE₃, hn_top.eventually_ge_atTop 4,
    hp.eventually_gt_atTop 0] with n h1n h20n h21n h3n hn4 hnp0
  obtain ⟨hn4', hn3', hn_pos, hp_pos, h1p_nn⟩ := unitInterval_mul_pos_setup hn4 hnp0
  have h1p_le : 1 - (p n : ℝ) ≤ 1 := sub_le_self 1 (unitInterval.nonneg (p n))
  simp only [hn3', ↓reduceDIte]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  let v₀ : Fin n := ⟨0, by omega⟩
  let v₁ : Fin n := ⟨1, by omega⟩
  let v₂ : Fin n := ⟨2, by omega⟩
  have h01 : v₀ ≠ v₁ := by simp [v₀, v₁, Fin.ext_iff]
  have h02 : v₀ ≠ v₂ := by simp [v₀, v₂, Fin.ext_iff]
  have h12 : v₁ ≠ v₂ := by simp [v₁, v₂, Fin.ext_iff]
  rw [covariance_pairRemainder_eq_sum hn3' hp_pos h01 h02]
  let F₁ : Finset (Fin n) := Finset.univ.filter fun k ↦ k ≠ v₀ ∧ k ≠ v₁
  let F₂ : Finset (Fin n) := Finset.univ.filter fun l ↦ l ≠ v₀ ∧ l ≠ v₂
  let P : Finset (Fin n × Fin n) := F₁ ×ˢ F₂
  let term : Fin n × Fin n → ℝ := fun x ↦
    ∫ G : SimpleGraph (Fin n),
      centeredPairContrib (p n) G v₀ v₁ x.1 * centeredPairContrib (p n) G v₀ v₂ x.2 *
        scaledUnionErr n (p n) (restUnionCount G v₀ v₁ {x.1}) *
        scaledUnionErr n (p n) (restUnionCount G v₀ v₂ {x.2}) ∂G(Fin n, p n)
  let S_d1 : Finset (Fin n × Fin n) := P.filter fun x ↦ x.1 = v₂ ∧ x.2 = v₁
  let S_d2 : Finset (Fin n × Fin n) := P.filter fun x ↦ 3 ≤ x.1.val ∧ x.1 = x.2
  let S_b1 : Finset (Fin n × Fin n) := P.filter fun x ↦ x.1 = v₂ ∧ 3 ≤ x.2.val
  let S_b2 : Finset (Fin n × Fin n) := P.filter fun x ↦ 3 ≤ x.1.val ∧ x.2 = v₁
  let S_in : Finset (Fin n × Fin n) := P.filter fun x ↦ 3 ≤ x.1.val ∧ 3 ≤ x.2.val ∧ x.1 ≠ x.2
  have hP_part : P = S_d1 ∪ (S_d2 ∪ (S_b1 ∪ (S_b2 ∪ S_in))) := by
    ext ⟨k, l⟩
    simp only [P, F₁, F₂, S_d1, S_d2, S_b1, S_b2, S_in, Finset.mem_union, Finset.mem_filter,
      Finset.mem_product, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hk0, hk1⟩, ⟨hl0, hl2⟩⟩
      have hk0' : k.val ≠ 0 := fun h ↦ hk0 (Fin.ext h)
      have hk1' : k.val ≠ 1 := fun h ↦ hk1 (Fin.ext h)
      have hl0' : l.val ≠ 0 := fun h ↦ hl0 (Fin.ext h)
      have hl2' : l.val ≠ 2 := fun h ↦ hl2 (Fin.ext h)
      by_cases hk2 : k = v₂ <;> by_cases hl1 : l = v₁
      · exact Or.inl ⟨⟨⟨hk0, hk1⟩, ⟨hl0, hl2⟩⟩, hk2, hl1⟩
      · have hl1' : l.val ≠ 1 := fun h ↦ hl1 (Fin.ext h)
        exact Or.inr (Or.inr (Or.inl ⟨⟨⟨hk0, hk1⟩, ⟨hl0, hl2⟩⟩, hk2, by omega⟩))
      · have hk2' : k.val ≠ 2 := fun h ↦ hk2 (Fin.ext h)
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨⟨hk0, hk1⟩, ⟨hl0, hl2⟩⟩, by omega, hl1⟩)))
      · have hk2' : k.val ≠ 2 := fun h ↦ hk2 (Fin.ext h)
        have hl1' : l.val ≠ 1 := fun h ↦ hl1 (Fin.ext h)
        by_cases heq : k = l
        · exact Or.inr (Or.inl ⟨⟨⟨hk0, hk1⟩, ⟨hl0, hl2⟩⟩, by omega, heq⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨⟨hk0, hk1⟩, ⟨hl0, hl2⟩⟩,
            by omega, by omega, heq⟩)))
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have h_uni : ∀ A B : Finset (Fin n × Fin n),
      ∑ x ∈ A ∪ B, |term x| ≤ (∑ x ∈ A, |term x|) + ∑ x ∈ B, |term x| := fun A B ↦ by
    have hsu := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun x ↦ |term x|)
    have hnn : 0 ≤ ∑ x ∈ A ∩ B, |term x| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hsum_le : |∑ x ∈ P, term x| ≤
      (∑ x ∈ S_d1, |term x|) + (∑ x ∈ S_d2, |term x|) + (∑ x ∈ S_b1, |term x|) +
        (∑ x ∈ S_b2, |term x|) + (∑ x ∈ S_in, |term x|) := by
    have h0 : |∑ x ∈ P, term x| ≤
        ∑ x ∈ S_d1 ∪ (S_d2 ∪ (S_b1 ∪ (S_b2 ∪ S_in))), |term x| := by
      rw [← hP_part]; exact Finset.abs_sum_le_sum_abs _ _
    linarith [h0, h_uni S_d1 (S_d2 ∪ (S_b1 ∪ (S_b2 ∪ S_in))),
      h_uni S_d2 (S_b1 ∪ (S_b2 ∪ S_in)), h_uni S_b1 (S_b2 ∪ S_in), h_uni S_b2 S_in]
  have hb_d1 : ∑ x ∈ S_d1, |term x| ≤ C₁ * (p n : ℝ) ^ 2 * (1 - (p n : ℝ)) / (n : ℝ) := by
    have hpt : ∀ x ∈ S_d1, |term x| ≤ C₁ * (p n : ℝ) ^ 2 * (1 - (p n : ℝ)) / (n : ℝ) := by
      rintro ⟨k, l⟩ hx
      simp only [S_d1, Finset.mem_filter] at hx
      rcases hx with ⟨hP, rfl, rfl⟩
      simp only [P, F₁, F₂, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hP
      have hdisj : Disjoint {s(v₁, v₂), s(v₀, v₂), s(v₀, v₁)}
          (pairRestEdges v₀ v₁ {v₂} ∪ pairRestEdges v₀ v₂ {v₁}) := by
        have hsub : ({s(v₁, v₂), s(v₀, v₂), s(v₀, v₁)} : Set (Sym2 (Fin n))) ⊆
            {e | ∀ x ∈ e, x ∈ ({v₀, v₁, v₂} : Set (Fin n))} := by
          rintro e (rfl | rfl | rfl) x hx <;>
            simp only [Sym2.mem_iff, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢ <;> tauto
        exact Disjoint.mono_left hsub
          ((disjoint_edgeSupport_pairRestEdges (T := {v₀, v₁, v₂}) (u := v₀) (v := v₁)
            (S := {v₂}) fun z hz ↦ by simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
              Finset.mem_singleton] at hz ⊢; tauto).union_right
            (disjoint_edgeSupport_pairRestEdges (T := {v₀, v₁, v₂}) (u := v₀) (v := v₂)
              (S := {v₁}) fun z hz ↦ by simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
                Finset.mem_singleton] at hz ⊢; tauto))
      have hV : ∀ G : SimpleGraph (Fin n),
          centeredPairContrib (p n) G v₀ v₁ v₂ * centeredPairContrib (p n) G v₀ v₂ v₁ =
            centeredPairVal (p n) (edgeInd G v₁ v₂) (edgeInd G v₀ v₂) *
              centeredPairVal (p n) (edgeInd G v₁ v₂) (edgeInd G v₀ v₁) := fun G ↦ by
        simp only [centeredPairContrib_eq_val, centeredPairVal_comm (p n) (edgeInd G v₀ v₂),
          centeredPairVal_comm (p n) (edgeInd G v₀ v₁), edgeInd_comm G v₂ v₁]
      have hbd := abs_integral_oneShared_diag_le (p n) h01 h02 hP.1.1 hP.1.2 hP.2.1 hP.2.2
        h12 h02 h01
        (by simpa only [Sym2.eq_swap] using sym2_ne_left (x := v₂) h01.symm)
        (by rw [Sym2.eq_swap (a := v₀)]; exact sym2_ne_left h02.symm)
        (sym2_ne_left h12.symm)
        hdisj hV
      calc |term (v₂, v₁)|
          ≤ (p n : ℝ) ^ 3 * (1 - (p n : ℝ)) * (C₁ / ((n : ℝ) * (p n : ℝ))) :=
            hbd.trans (mul_le_mul_of_nonneg_left h1n (by positivity))
        _ = C₁ * (p n : ℝ) ^ 2 * (1 - (p n : ℝ)) / (n : ℝ) := by
            field_simp [hn_pos.ne', hp_pos.ne']
    have hcard : S_d1.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ by
      simp only [S_d1, Finset.mem_filter] at hx hy
      exact Prod.ext (hx.2.1.trans hy.2.1.symm) (hx.2.2.trans hy.2.2.symm)
    calc ∑ x ∈ S_d1, |term x| ≤ S_d1.card • (C₁ * (p n : ℝ) ^ 2 * (1 - (p n : ℝ)) / (n : ℝ)) :=
          Finset.sum_le_card_nsmul _ _ _ hpt
      _ ≤ 1 * (C₁ * (p n : ℝ) ^ 2 * (1 - (p n : ℝ)) / (n : ℝ)) := by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = _ := one_mul _
  have hb_d2 : ∑ x ∈ S_d2, |term x| ≤ C₁ * (p n : ℝ) ^ 2 * (1 - (p n : ℝ)) := by
    have hpt : ∀ x ∈ S_d2, |term x| ≤ C₁ * (p n : ℝ) ^ 2 * (1 - (p n : ℝ)) / (n : ℝ) := by
      rintro ⟨k, l⟩ hx
      simp only [S_d2, Finset.mem_filter] at hx
      rcases hx with ⟨hP, hk3, rfl⟩
      simp only [P, F₁, F₂, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hP
      have hk2 : v₂ ≠ k := fun h ↦ by have := congrArg Fin.val h; simp [v₂] at this; omega
      have hdisj : Disjoint {s(v₀, k), s(v₁, k), s(v₂, k)}
          (pairRestEdges v₀ v₁ {k} ∪ pairRestEdges v₀ v₂ {k}) := by
        simp only [Set.disjoint_left, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union,
          mem_pairRestEdges, Finset.mem_singleton]
        rintro e (rfl | rfl | rfl)
          (⟨r, hr0, hr1, hrk, h | h⟩ | ⟨r, hr0, hr2, hrk, h | h⟩) <;>
          rw [Sym2.eq_iff] at h <;> rcases h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> simp_all
      have hbd := abs_integral_oneShared_diag_le (p n) h01 h02 hP.1.1 hP.1.2 hP.2.1 hP.2.2
        hP.1.1.symm hP.1.2.symm hk2
        (by simpa only [Sym2.eq_swap] using sym2_ne_left (x := k) h01)
        (by simpa only [Sym2.eq_swap] using sym2_ne_left (x := k) h02)
        (by simpa only [Sym2.eq_swap] using sym2_ne_left (x := k) h12)
        hdisj (fun _ ↦ rfl)
      calc |term (k, k)|
          ≤ (p n : ℝ) ^ 3 * (1 - (p n : ℝ)) * (C₁ / ((n : ℝ) * (p n : ℝ))) :=
            hbd.trans (mul_le_mul_of_nonneg_left h1n (by positivity))
        _ = C₁ * (p n : ℝ) ^ 2 * (1 - (p n : ℝ)) / (n : ℝ) := by
            field_simp [hn_pos.ne', hp_pos.ne']
    have hcard : S_d2.card ≤ n := by
      have hsub : S_d2 ⊆ (Finset.univ : Finset (Fin n)).image (fun k ↦ (k, k)) := by
        rintro ⟨k, l⟩ hx; simp only [S_d2, Finset.mem_filter] at hx
        exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, by rw [hx.2.2]⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
    calc ∑ x ∈ S_d2, |term x| ≤ S_d2.card • (C₁ * (p n : ℝ) ^ 2 * (1 - (p n : ℝ)) / (n : ℝ)) :=
          Finset.sum_le_card_nsmul _ _ _ hpt
      _ ≤ (n : ℝ) * (C₁ * (p n : ℝ) ^ 2 * (1 - (p n : ℝ)) / (n : ℝ)) := by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = C₁ * (p n : ℝ) ^ 2 * (1 - (p n : ℝ)) := by field_simp [hn_pos.ne']
  have hb_b1 : ∑ x ∈ S_b1, |term x| ≤ 2 * (C₂₀ + C₂₁) * (p n : ℝ) ^ 2 * (1 - (p n : ℝ)) := by
    let T₁ : Finset (Fin n) := Finset.univ.filter fun l ↦ 3 ≤ l.val
    have hmap : ∑ x ∈ S_b1, |term x| ≤ ∑ l ∈ T₁, |term (v₂, l)| := by
      have hsub : S_b1 ⊆ T₁.image (fun l ↦ (v₂, l)) := by
        rintro ⟨k, l⟩ hx; simp only [S_b1, Finset.mem_filter] at hx
        exact Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2.2⟩,
          Prod.ext hx.2.1.symm rfl⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _).trans_eq ?_
      exact Finset.sum_image fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).2
    refine hmap.trans (sum_bdy_bound hn4' (p n) hp_pos h01 h02 h12 h20n h21n fun l hl ↦ ?_)
    have hl3 : 3 ≤ l.val := (Finset.mem_filter.mp hl).2
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
      have := congrArg Fin.val h <;> simp [v₀, v₁, v₂] at this <;> omega
  have hb_b2 : ∑ x ∈ S_b2, |term x| ≤ 2 * (C₂₀ + C₂₁) * (p n : ℝ) ^ 2 * (1 - (p n : ℝ)) := by
    let T₂ : Finset (Fin n) := Finset.univ.filter fun k ↦ 3 ≤ k.val
    have hmap : ∑ x ∈ S_b2, |term x| ≤
        ∑ k ∈ T₂, |∫ G : SimpleGraph (Fin n),
          centeredPairContrib (p n) G v₀ v₂ v₁ * centeredPairContrib (p n) G v₀ v₁ k *
            scaledUnionErr n (p n) (restUnionCount G v₀ v₂ {v₁}) *
            scaledUnionErr n (p n) (restUnionCount G v₀ v₁ {k}) ∂G(Fin n, p n)| := by
      have hsub : S_b2 ⊆ T₂.image (fun k ↦ (k, v₁)) := by
        rintro ⟨k, l⟩ hx; simp only [S_b2, Finset.mem_filter] at hx
        exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.2.1⟩,
          Prod.ext rfl hx.2.2.symm⟩
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _).trans ?_
      rw [Finset.sum_image fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).1]
      refine le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
      dsimp only [term]; congr 1; congr 1; ext G; ring
    refine hmap.trans (sum_bdy_bound hn4' (p n) hp_pos h02 h01 h12.symm h20n h21n fun k hk ↦ ?_)
    have hk3 : 3 ≤ k.val := (Finset.mem_filter.mp hk).2
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
      have := congrArg Fin.val h <;> simp [v₀, v₁, v₂] at this <;> omega
  have hb_in : ∑ x ∈ S_in, |term x| ≤ 4 * C₃ * (p n : ℝ) ^ 2 * (1 - (p n : ℝ)) := by
    have hpt : ∀ x ∈ S_in, |term x| ≤ 4 * C₃ * (p n : ℝ) ^ 2 * (1 - (p n : ℝ)) / (n : ℝ) ^ 2 := by
      rintro ⟨k, l⟩ hx
      simp only [S_in, Finset.mem_filter] at hx
      rcases hx with ⟨hP, hk3, hl3, hkl⟩
      simp only [P, F₁, F₂, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hP
      have hk2 : k ≠ v₂ := fun h ↦ by have := congrArg Fin.val h; simp [v₂] at this; omega
      have hl1 : l ≠ v₁ := fun h ↦ by have := congrArg Fin.val h; simp [v₁] at this; omega
      have hbd := abs_integral_oneShared_int_le hn4' (p n) h01 h02 h12 hP.1.1 hP.1.2 hk2
        hP.2.1 hl1 hP.2.2 hkl
      have h2 : |term (k, l)| ≤ 4 * C₃ * (p n : ℝ) ^ 2 * (1 - (p n : ℝ)) ^ 4 / (n : ℝ) ^ 2 := by
        calc |term (k, l)| ≤ 4 * (n : ℝ) ^ 2 * (p n : ℝ) ^ 6 * (1 - (p n : ℝ)) ^ 4 *
              (C₃ / ((n : ℝ) * (p n : ℝ)) ^ 4) :=
            hbd.trans (mul_le_mul_of_nonneg_left h3n (by positivity))
          _ = 4 * C₃ * (p n : ℝ) ^ 2 * (1 - (p n : ℝ)) ^ 4 / (n : ℝ) ^ 2 := by
            field_simp [hn_pos.ne', hp_pos.ne']
      refine h2.trans ?_
      have h1p4_le : (1 - (p n : ℝ)) ^ 4 ≤ 1 - (p n : ℝ) := by
        have : (1 - (p n : ℝ)) ^ 3 ≤ 1 := pow_le_one₀ h1p_nn h1p_le
        nlinarith
      gcongr
    have hcard : S_in.card ≤ n * n :=
      (Finset.card_le_univ _).trans_eq (by simp [Fintype.card_prod])
    calc ∑ x ∈ S_in, |term x| ≤ S_in.card •
          (4 * C₃ * (p n : ℝ) ^ 2 * (1 - (p n : ℝ)) / (n : ℝ) ^ 2) :=
          Finset.sum_le_card_nsmul _ _ _ hpt
      _ ≤ (n : ℝ) ^ 2 * (4 * C₃ * (p n : ℝ) ^ 2 * (1 - (p n : ℝ)) / (n : ℝ) ^ 2) := by
          rw [nsmul_eq_mul]
          have hcn : (S_in.card : ℝ) ≤ (n : ℝ) ^ 2 := by
            exact_mod_cast hcard.trans_eq (by ring : n * n = n ^ 2)
          exact mul_le_mul_of_nonneg_right hcn (by positivity)
      _ = 4 * C₃ * (p n : ℝ) ^ 2 * (1 - (p n : ℝ)) := by field_simp [hn_pos.ne']
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4'
    linarith
  have hb_d1' : ∑ x ∈ S_d1, |term x| ≤ C₁ * (p n : ℝ) ^ 2 * (1 - (p n : ℝ)) :=
    hb_d1.trans (div_le_self (by positivity) hn1)
  have hnum_le : |∑ x ∈ P, term x| ≤
      (C₁ + C₁ + 4 * (C₂₀ + C₂₁) + 4 * C₃) * (p n : ℝ) ^ 2 * (1 - (p n : ℝ)) := by
    linarith [hsum_le, hb_d1', hb_d2, hb_b1, hb_b2, hb_in]
  have hden_pos : 0 < (((n : ℝ) - 2) * (p n : ℝ) * (2 - (p n : ℝ)) ^ 2) ^ 2 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4'
    have : 0 < (n : ℝ) - 2 := by linarith
    have : 0 < 2 - (p n : ℝ) := by linarith [unitInterval.le_one (p n)]
    positivity
  rw [abs_div, abs_of_pos hden_pos]
  calc |∑ x ∈ P, term x| / (((n : ℝ) - 2) * (p n : ℝ) * (2 - (p n : ℝ)) ^ 2) ^ 2
      ≤ ((C₁ + C₁ + 4 * (C₂₀ + C₂₁) + 4 * C₃) * (p n : ℝ) ^ 2 * (1 - (p n : ℝ))) /
          (((n : ℝ) * (p n : ℝ)) ^ 2 / 4) :=
        div_le_div₀ (by positivity) hnum_le (by positivity) (den_ge_sq hn4' (p n))
    _ = C * ((1 - (p n : ℝ)) / (n : ℝ) ^ 2) := by
        dsimp only [C]; field_simp [hn_pos.ne', hp_pos.ne']

private lemma integral_disjoint_zero_left {n : ℕ} (p : unitInterval) {v₀ v₁ v₂ v₃ k l : Fin n}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃) (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃)
    (hk0 : k ≠ v₀) (hk1 : k ≠ v₁) (hk2 : k ≠ v₂) (hk3 : k ≠ v₃) :
    ∫ G : SimpleGraph (Fin n),
      centeredPairContrib p G v₀ v₁ k * centeredPairContrib p G v₂ v₃ l *
        scaledUnionErr n p (restUnionCount G v₀ v₁ {k}) *
        scaledUnionErr n p (restUnionCount G v₂ v₃ {l}) ∂G(Fin n, p) = 0 := by
  let E₁ : Set (Sym2 (Fin n)) := {e | e = s(v₀, k) ∨ e = s(v₁, k)}
  let E₂ : Set (Sym2 (Fin n)) :=
    {e | e = s(v₂, l) ∨ e = s(v₃, l)} ∪ pairRestEdges v₀ v₁ {k} ∪ pairRestEdges v₂ v₃ {l}
  have hdisj : Disjoint E₁ E₂ := by
    simp only [Set.disjoint_left, E₁, E₂, Set.mem_union, Set.mem_ofPred_eq,
      mem_pairRestEdges, Finset.mem_singleton]
    rintro e (rfl | rfl)
      (((h | h) | ⟨r, hr0, hr1, hrk, h | h⟩) | ⟨r, hr2, hr3, hrl, h | h⟩) <;>
      rw [Sym2.eq_iff] at h <;> rcases h with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> simp_all
  have hfn : (fun G : SimpleGraph (Fin n) ↦
      centeredPairContrib p G v₀ v₁ k * centeredPairContrib p G v₂ v₃ l *
        scaledUnionErr n p (restUnionCount G v₀ v₁ {k}) *
        scaledUnionErr n p (restUnionCount G v₂ v₃ {l})) =
      fun G ↦ centeredPairContrib p G v₀ v₁ k *
        (centeredPairContrib p G v₂ v₃ l *
          scaledUnionErr n p (restUnionCount G v₀ v₁ {k}) *
          scaledUnionErr n p (restUnionCount G v₂ v₃ {l})) := by ext G; ring
  rw [hfn, integral_mul_eq_of_disjoint_edgeSet p hdisj
    (fun G₁ G₂ h ↦ centeredPairContrib_eq_of_edgeSet p h (Or.inl rfl) (Or.inr rfl))
    (fun G₁ G₂ h ↦ by
      have hV := centeredPairContrib_eq_of_edgeSet p h
        (Or.inl (Or.inl (Or.inl rfl))) (Or.inl (Or.inl (Or.inr rfl)))
      have hM1 := restUnionCount_eq_of_subset_inter_eq
        (Set.subset_union_right.trans Set.subset_union_left) h
      have hM2 := restUnionCount_eq_of_subset_inter_eq Set.subset_union_right h
      rw [hV, hM1, hM2])]
  rw [integral_centeredPairContrib p h01 hk0 hk1, zero_mul]

private lemma abs_integral_disjoint_active_le {n : ℕ} (p : unitInterval)
    {v₀ v₁ v₂ v₃ k l : Fin n}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hk23 : k = v₂ ∨ k = v₃) (hl01 : l = v₀ ∨ l = v₁) :
    |∫ G : SimpleGraph (Fin n),
        centeredPairContrib p G v₀ v₁ k * centeredPairContrib p G v₂ v₃ l *
          scaledUnionErr n p (restUnionCount G v₀ v₁ {k}) *
          scaledUnionErr n p (restUnionCount G v₂ v₃ {l}) ∂G(Fin n, p)| ≤
      10 * (p : ℝ) ^ 3 * (1 - (p : ℝ)) *
        ((∫ m : ℕ, scaledUnionErrShift n p 0 m ^ 2 ∂Bin(n - 4, pUnion p)) +
          ∫ m : ℕ, scaledUnionErrShift n p 1 m ^ 2 ∂Bin(n - 4, pUnion p)) := by
  let k' : Fin n := if k = v₂ then v₃ else v₂
  let l' : Fin n := if l = v₀ then v₁ else v₀
  have hkk' : k' ≠ k := by rcases hk23 with rfl | rfl <;> simp [k', h23, h23.symm]
  have hll' : l' ≠ l := by rcases hl01 with rfl | rfl <;> simp [l', h01, h01.symm]
  have hk0 : k ≠ v₀ := by rcases hk23 with rfl | rfl <;> [exact h02.symm; exact h03.symm]
  have hk1 : k ≠ v₁ := by rcases hk23 with rfl | rfl <;> [exact h12.symm; exact h13.symm]
  have hk'0 : k' ≠ v₀ := by
    rcases hk23 with rfl | rfl
    · exact (by simp [k', h03.symm])
    · exact (by simp [k', h23.symm, h02.symm])
  have hk'1 : k' ≠ v₁ := by
    rcases hk23 with rfl | rfl
    · exact (by simp [k', h13.symm])
    · exact (by simp [k', h23.symm, h12.symm])
  have hl2 : l ≠ v₂ := by rcases hl01 with rfl | rfl <;> [exact h02; exact h12]
  have hl3 : l ≠ v₃ := by rcases hl01 with rfl | rfl <;> [exact h03; exact h13]
  have hl'2 : l' ≠ v₂ := by
    rcases hl01 with rfl | rfl <;> [exact (by simp [l', h12]); exact (by simp [l', h01.symm, h02])]
  have hl'3 : l' ≠ v₃ := by
    rcases hl01 with rfl | rfl <;> [exact (by simp [l', h13]); exact (by simp [l', h01.symm, h03])]
  have hset_k : ({k, k'} : Finset (Fin n)) = {v₂, v₃} := by
    rcases hk23 with rfl | rfl
    · simp [k']
    · simp [k', h23.symm, Finset.pair_comm]
  have hset_l : ({l, l'} : Finset (Fin n)) = {v₀, v₁} := by
    rcases hl01 with rfl | rfl
    · simp [l']
    · simp [l', h01.symm, Finset.pair_comm]
  let E₁ : Set (Sym2 (Fin n)) := {e | ∀ x ∈ e, x ∈ ({v₀, v₁, v₂, v₃} : Set (Fin n))}
  let E₂ : Set (Sym2 (Fin n)) := pairRestEdges v₀ v₁ {v₂, v₃} ∪ pairRestEdges v₂ v₃ {v₀, v₁}
  have hdisj : Disjoint E₁ E₂ :=
    (disjoint_edgeSupport_pairRestEdges (T := {v₀, v₁, v₂, v₃}) (u := v₀) (v := v₁) (S := {v₂, v₃})
      fun x hx ↦ by simp at hx ⊢; tauto).union_right
      (disjoint_edgeSupport_pairRestEdges (T := {v₀, v₁, v₂, v₃}) (u := v₂) (v := v₃)
        (S := {v₀, v₁}) fun x hx ↦ by simp at hx ⊢; tauto)
  let F : Bool → Bool → SimpleGraph (Fin n) → ℝ := fun a b G ↦
    (centeredPairContrib p G v₀ v₁ k * centeredPairContrib p G v₂ v₃ l *
      boolInd (G.Adj v₀ k' ∨ G.Adj v₁ k') a * boolInd (G.Adj v₂ l' ∨ G.Adj v₃ l') b) *
    (scaledUnionErrShift n p (if a then 1 else 0) (restUnionCount G v₀ v₁ {v₂, v₃}) *
      scaledUnionErrShift n p (if b then 1 else 0) (restUnionCount G v₂ v₃ {v₀, v₁}))
  have hdecom : (fun G : SimpleGraph (Fin n) ↦
      centeredPairContrib p G v₀ v₁ k * centeredPairContrib p G v₂ v₃ l *
        scaledUnionErr n p (restUnionCount G v₀ v₁ {k}) *
        scaledUnionErr n p (restUnionCount G v₂ v₃ {l})) =
      fun G ↦ ∑ a : Bool, ∑ b : Bool, F a b G := by
    ext G
    have hs1 := restUnionCount_singleton_eq_add_pair G hk'0 hk'1 hkk'
    have hs2 := restUnionCount_singleton_eq_add_pair G hl'2 hl'3 hll'
    rw [hset_k] at hs1; rw [hset_l] at hs2
    rw [hs1, hs2, mul_assoc, sum_bool_mul_scaledUnionErr, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only [F]; ring
  rw [hdecom, integral_finsetSum Finset.univ fun _ _ ↦ integrable_binomialRandom_fun p _]
  simp_rw [integral_finsetSum Finset.univ fun _ _ ↦ integrable_binomialRandom_fun p _]
  have hE₁_mem : ∀ {x y : Fin n}, x ∈ ({v₀, v₁, v₂, v₃} : Set (Fin n)) →
      y ∈ ({v₀, v₁, v₂, v₃} : Set (Fin n)) → s(x, y) ∈ E₁ := fun hx hy z hz ↦ by
    simp only [Sym2.mem_iff] at hz; rcases hz with rfl | rfl <;> assumption
  have hV_three : ∃ a₁ b₁ a₂ b₂ a₃ b₃ : Fin n,
      a₁ ≠ b₁ ∧ a₂ ≠ b₂ ∧ a₃ ≠ b₃ ∧
      s(a₁, b₁) ≠ s(a₂, b₂) ∧ s(a₁, b₁) ≠ s(a₃, b₃) ∧ s(a₂, b₂) ≠ s(a₃, b₃) ∧
      ∀ G : SimpleGraph (Fin n),
        centeredPairContrib p G v₀ v₁ k * centeredPairContrib p G v₂ v₃ l =
          centeredPairVal p (edgeInd G a₁ b₁) (edgeInd G a₂ b₂) *
            centeredPairVal p (edgeInd G a₁ b₁) (edgeInd G a₃ b₃) := by
    have aux : ∀ {u₀ u₁ u₂ u₃ : Fin n},
        u₀ ≠ u₁ → u₀ ≠ u₂ → u₀ ≠ u₃ → u₁ ≠ u₂ → u₁ ≠ u₃ → u₂ ≠ u₃ →
        ∃ a₁ b₁ a₂ b₂ a₃ b₃ : Fin n, a₁ ≠ b₁ ∧ a₂ ≠ b₂ ∧ a₃ ≠ b₃ ∧
          s(a₁, b₁) ≠ s(a₂, b₂) ∧ s(a₁, b₁) ≠ s(a₃, b₃) ∧ s(a₂, b₂) ≠ s(a₃, b₃) ∧
          ∀ G : SimpleGraph (Fin n),
            centeredPairContrib p G u₀ u₁ u₂ * centeredPairContrib p G u₂ u₃ u₀ =
              centeredPairVal p (edgeInd G a₁ b₁) (edgeInd G a₂ b₂) *
                centeredPairVal p (edgeInd G a₁ b₁) (edgeInd G a₃ b₃) := by
      intro u₀ u₁ u₂ u₃ d01 d02 d03 d12 d13 d23
      refine ⟨u₂, u₀, u₁, u₂, u₃, u₀, d02.symm, d12, d03.symm, ?_, ?_, ?_, fun G ↦ ?_⟩
      · rw [ne_eq, Sym2.eq_iff]; rintro (⟨hA, _⟩ | ⟨_, hB⟩) <;> [exact d12.symm hA; exact d01 hB]
      · rw [ne_eq, Sym2.eq_iff]; rintro (⟨hA, _⟩ | ⟨hA, _⟩) <;> [exact d23 hA; exact d02.symm hA]
      · rw [ne_eq, Sym2.eq_iff]; rintro (⟨hA, _⟩ | ⟨hA, _⟩) <;> [exact d13 hA; exact d01.symm hA]
      · simp only [centeredPairContrib_eq_val, centeredPairVal_comm p (edgeInd G u₂ u₀),
          edgeInd_comm G u₀ u₂]
    rcases hl01 with hl | hl <;> rcases hk23 with hk | hk
    · simp_rw [hl, hk]; exact aux h01 h02 h03 h12 h13 h23
    · simp_rw [hl, hk, centeredPairContrib_comm (i := v₂)]
      exact aux h01 h03 h02 h13 h12 h23.symm
    · simp_rw [hl, hk, centeredPairContrib_comm (i := v₀)]
      exact aux h01.symm h12 h13 h02 h03 h23
    · simp_rw [hl, hk, centeredPairContrib_comm (i := v₀), centeredPairContrib_comm (i := v₂)]
      exact aux h01.symm h13 h12 h03 h02 h23.symm
  rcases hV_three with ⟨a₁, b₁, a₂, b₂, a₃, b₃, ha1, ha2, ha3, h12', h13', h23', hV_eq⟩
  let E_err : ℝ := (∫ m : ℕ, scaledUnionErrShift n p 0 m ^ 2 ∂Bin(n - 4, pUnion p)) +
    ∫ m : ℕ, scaledUnionErrShift n p 1 m ^ 2 ∂Bin(n - 4, pUnion p)
  have hE_nn : 0 ≤ E_err := add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
    (integral_nonneg fun _ ↦ sq_nonneg _)
  have hsplit : ∀ a b : Bool, |∫ G : SimpleGraph (Fin n), F a b G ∂G(Fin n, p)| ≤
      (∫ G : SimpleGraph (Fin n),
          |centeredPairContrib p G v₀ v₁ k * centeredPairContrib p G v₂ v₃ l| *
            boolInd (G.Adj v₀ k' ∨ G.Adj v₁ k') a * boolInd (G.Adj v₂ l' ∨ G.Adj v₃ l') b
          ∂G(Fin n, p)) * E_err := fun a b ↦ by
    let f₁ : SimpleGraph (Fin n) → ℝ := fun G ↦
      centeredPairContrib p G v₀ v₁ k * centeredPairContrib p G v₂ v₃ l *
        boolInd (G.Adj v₀ k' ∨ G.Adj v₁ k') a * boolInd (G.Adj v₂ l' ∨ G.Adj v₃ l') b
    let f₂ : SimpleGraph (Fin n) → ℝ := fun G ↦
      scaledUnionErrShift n p (if a then 1 else 0) (restUnionCount G v₀ v₁ {v₂, v₃}) *
        scaledUnionErrShift n p (if b then 1 else 0) (restUnionCount G v₂ v₃ {v₀, v₁})
    have hf₁ : ∀ G₁ G₂, G₁.edgeSet ∩ E₁ = G₂.edgeSet ∩ E₁ → f₁ G₁ = f₁ G₂ := fun G₁ G₂ h ↦ by
      have h0k : s(v₀, k) ∈ E₁ := hE₁_mem (by simp) (by rcases hk23 with rfl | rfl <;> simp)
      have h1k : s(v₁, k) ∈ E₁ := hE₁_mem (by simp) (by rcases hk23 with rfl | rfl <;> simp)
      have h2l : s(v₂, l) ∈ E₁ := hE₁_mem (by simp) (by rcases hl01 with rfl | rfl <;> simp)
      have h3l : s(v₃, l) ∈ E₁ := hE₁_mem (by simp) (by rcases hl01 with rfl | rfl <;> simp)
      have h0k' : s(v₀, k') ∈ E₁ := hE₁_mem (by simp) (by rcases hk23 with rfl | rfl <;> simp [k'])
      have h1k' : s(v₁, k') ∈ E₁ := hE₁_mem (by simp) (by rcases hk23 with rfl | rfl <;> simp [k'])
      have h2l' : s(v₂, l') ∈ E₁ := hE₁_mem (by simp) (by rcases hl01 with rfl | rfl <;> simp [l'])
      have h3l' : s(v₃, l') ∈ E₁ := hE₁_mem (by simp) (by rcases hl01 with rfl | rfl <;> simp [l'])
      dsimp only [f₁]
      rw [centeredPairContrib_eq_of_edgeSet p h h0k h1k,
        centeredPairContrib_eq_of_edgeSet p h h2l h3l,
        boolInd_congr (orInd_eq_of_edgeSet h h0k' h1k'),
        boolInd_congr (orInd_eq_of_edgeSet h h2l' h3l')]
    have hf₂ : ∀ G₁ G₂, G₁.edgeSet ∩ E₂ = G₂.edgeSet ∩ E₂ → f₂ G₁ = f₂ G₂ := fun G₁ G₂ h ↦ by
      dsimp only [f₂]
      rw [restUnionCount_eq_of_subset_inter_eq Set.subset_union_left h,
        restUnionCount_eq_of_subset_inter_eq Set.subset_union_right h]
    change |∫ G, f₁ G * f₂ G ∂G(Fin n, p)| ≤ _
    rw [integral_mul_eq_of_disjoint_edgeSet p hdisj hf₁ hf₂, abs_mul]
    have hI₁ : |∫ G : SimpleGraph (Fin n), f₁ G ∂G(Fin n, p)| ≤
        ∫ G : SimpleGraph (Fin n),
          |centeredPairContrib p G v₀ v₁ k * centeredPairContrib p G v₂ v₃ l| *
            boolInd (G.Adj v₀ k' ∨ G.Adj v₁ k') a * boolInd (G.Adj v₂ l' ∨ G.Adj v₃ l') b
          ∂G(Fin n, p) := by
      refine abs_integral_le_integral_abs.trans (integral_mono (integrable_binomialRandom_fun p _)
        (integrable_binomialRandom_fun p _) fun G ↦ ?_)
      dsimp only [f₁]
      rw [abs_mul, abs_mul, abs_of_nonneg (boolInd_nonneg _ _), abs_of_nonneg (boolInd_nonneg _ _)]
    have hI₂ : |∫ G : SimpleGraph (Fin n),
          scaledUnionErrShift n p (if a then 1 else 0) (restUnionCount G v₀ v₁ {v₂, v₃}) *
            scaledUnionErrShift n p (if b then 1 else 0) (restUnionCount G v₂ v₃ {v₀, v₁})
            ∂G(Fin n, p)| ≤ E_err := by
      refine (integral_scaledUnionErrShift_mul_le p h01 h23 (Finset.card_pair h23)
        (Finset.card_pair h01) (by simp [h02, h03]) (by simp [h12, h13])
        (by simp [h02.symm, h12.symm]) (by simp [h03.symm, h13.symm]) a b).trans ?_
      have h0_nn : 0 ≤ ∫ m : ℕ, scaledUnionErrShift n p 0 m ^ 2 ∂Bin(n - 4, pUnion p) :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have h1_nn : 0 ≤ ∫ m : ℕ, scaledUnionErrShift n p 1 m ^ 2 ∂Bin(n - 4, pUnion p) :=
        integral_nonneg fun _ ↦ sq_nonneg _
      cases a <;> cases b <;> dsimp only [E_err] <;>
        simp only [↓reduceIte, Bool.false_eq_true] <;> linarith
    have hpos_int : 0 ≤ ∫ G : SimpleGraph (Fin n),
        |centeredPairContrib p G v₀ v₁ k * centeredPairContrib p G v₂ v₃ l| *
          boolInd (G.Adj v₀ k' ∨ G.Adj v₁ k') a * boolInd (G.Adj v₂ l' ∨ G.Adj v₃ l') b
        ∂G(Fin n, p) :=
      integral_nonneg fun G ↦
        mul_nonneg (mul_nonneg (abs_nonneg _) (boolInd_nonneg _ _)) (boolInd_nonneg _ _)
    exact mul_le_mul hI₁ hI₂ (abs_nonneg _) hpos_int
  have hsum_ind : (∑ a : Bool, ∑ b : Bool,
      ∫ G : SimpleGraph (Fin n),
        |centeredPairContrib p G v₀ v₁ k * centeredPairContrib p G v₂ v₃ l| *
          boolInd (G.Adj v₀ k' ∨ G.Adj v₁ k') a * boolInd (G.Adj v₂ l' ∨ G.Adj v₃ l') b
        ∂G(Fin n, p)) =
      ∫ G : SimpleGraph (Fin n),
        |centeredPairContrib p G v₀ v₁ k * centeredPairContrib p G v₂ v₃ l| ∂G(Fin n, p) := by
    simp_rw [← integral_finsetSum Finset.univ fun _ _ ↦ integrable_binomialRandom_fun p _]
    congr 1; ext G
    simp only [← Finset.mul_sum, boolInd_sum_bool, mul_one]
  have hV_abs : ∫ G : SimpleGraph (Fin n),
      |centeredPairContrib p G v₀ v₁ k * centeredPairContrib p G v₂ v₃ l| ∂G(Fin n, p) ≤
      10 * (p : ℝ) ^ 3 * (1 - (p : ℝ)) := by
    simp_rw [hV_eq]; exact integral_abs_centeredPairVal_mul_le p ha1 ha2 ha3 h12' h13' h23'
  calc |∑ a : Bool, ∑ b : Bool, ∫ G : SimpleGraph (Fin n), F a b G ∂G(Fin n, p)|
      ≤ ∑ a : Bool, ∑ b : Bool, |∫ G : SimpleGraph (Fin n), F a b G ∂G(Fin n, p)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
          Finset.abs_sum_le_sum_abs _ _)
    _ ≤ (∑ a : Bool, ∑ b : Bool,
          ∫ G : SimpleGraph (Fin n),
            |centeredPairContrib p G v₀ v₁ k * centeredPairContrib p G v₂ v₃ l| *
              boolInd (G.Adj v₀ k' ∨ G.Adj v₁ k') a * boolInd (G.Adj v₂ l' ∨ G.Adj v₃ l') b
            ∂G(Fin n, p)) * E_err := by
        rw [Finset.sum_mul]; simp_rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hsplit a b
    _ = (∫ G : SimpleGraph (Fin n),
          |centeredPairContrib p G v₀ v₁ k * centeredPairContrib p G v₂ v₃ l|
          ∂G(Fin n, p)) * E_err := by
        rw [hsum_ind]
    _ ≤ 10 * (p : ℝ) ^ 3 * (1 - (p : ℝ)) * E_err := mul_le_mul_of_nonneg_right hV_abs hE_nn

/-- Asymptotic covariance of `pairRemainder` for disjoint vertex pairs: as `n * p n → ∞`,
`cov[pairRemainder · 0 1, pairRemainder · 2 3] = O((1 - p n) / n ^ 3)`. -/
theorem cov_pairRemainder_one_two_three_four_isBigO {p : ℕ → unitInterval}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop) :
    (fun n : ℕ ↦
        if hn : 4 ≤ n then
          cov[fun G : SimpleGraph (Fin n) ↦
                pairRemainder n (p n) G ⟨0, by omega⟩ ⟨1, by omega⟩,
              fun G : SimpleGraph (Fin n) ↦
                pairRemainder n (p n) G ⟨2, by omega⟩ ⟨3, by omega⟩; G(Fin n, p n)]
        else 0)
      =O[atTop] (fun n : ℕ ↦ (1 - (p n : ℝ)) / (n : ℝ) ^ 3) := by
  have hn_top := tendsto_natCast_of_tendsto_mul_unitInterval hp
  obtain ⟨C₂₀, hC₂₀_nn, hE₂₀⟩ := eventually_integral_scaledUnionErrShift_sq_le hp 0
  obtain ⟨C₂₁, hC₂₁_nn, hE₂₁⟩ := eventually_integral_scaledUnionErrShift_sq_le hp 1
  let C : ℝ := 160 * (C₂₀ + C₂₁)
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [hE₂₀, hE₂₁, hn_top.eventually_ge_atTop 4, hp.eventually_gt_atTop 0] with
    n h20n h21n hn4 hnp0
  obtain ⟨hn4', hn3', hn_pos, hp_pos, h1p_nn⟩ := unitInterval_mul_pos_setup hn4 hnp0
  simp only [hn4', ↓reduceDIte]
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  let v₀ : Fin n := ⟨0, by omega⟩
  let v₁ : Fin n := ⟨1, by omega⟩
  let v₂ : Fin n := ⟨2, by omega⟩
  let v₃ : Fin n := ⟨3, by omega⟩
  have h01 : v₀ ≠ v₁ := by simp [v₀, v₁, Fin.ext_iff]
  have h02 : v₀ ≠ v₂ := by simp [v₀, v₂, Fin.ext_iff]
  have h03 : v₀ ≠ v₃ := by simp [v₀, v₃, Fin.ext_iff]
  have h12 : v₁ ≠ v₂ := by simp [v₁, v₂, Fin.ext_iff]
  have h13 : v₁ ≠ v₃ := by simp [v₁, v₃, Fin.ext_iff]
  have h23 : v₂ ≠ v₃ := by simp [v₂, v₃, Fin.ext_iff]
  rw [covariance_pairRemainder_eq_sum hn3' hp_pos h01 h23]
  let F₁ : Finset (Fin n) := Finset.univ.filter fun k ↦ k ≠ v₀ ∧ k ≠ v₁
  let F₂ : Finset (Fin n) := Finset.univ.filter fun l ↦ l ≠ v₂ ∧ l ≠ v₃
  let P : Finset (Fin n × Fin n) := F₁ ×ˢ F₂
  let S_act : Finset (Fin n × Fin n) :=
    P.filter fun x ↦ (x.1 = v₂ ∨ x.1 = v₃) ∧ (x.2 = v₀ ∨ x.2 = v₁)
  let term : Fin n × Fin n → ℝ := fun x ↦
    ∫ G : SimpleGraph (Fin n),
      centeredPairContrib (p n) G v₀ v₁ x.1 * centeredPairContrib (p n) G v₂ v₃ x.2 *
        scaledUnionErr n (p n) (restUnionCount G v₀ v₁ {x.1}) *
        scaledUnionErr n (p n) (restUnionCount G v₂ v₃ {x.2}) ∂G(Fin n, p n)
  have hzero : ∀ x ∈ P, x ∉ S_act → term x = 0 := by
    rintro ⟨k, l⟩ hx hnot
    have hnot' : ¬ ((k = v₂ ∨ k = v₃) ∧ (l = v₀ ∨ l = v₁)) :=
      fun h ↦ hnot (Finset.mem_filter.mpr ⟨hx, h⟩)
    simp only [P, F₁, F₂, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨⟨hk0, hk1⟩, ⟨hl2, hl3⟩⟩
    by_cases hk23 : k = v₂ ∨ k = v₃
    · rcases not_or.mp (fun h ↦ hnot' ⟨hk23, h⟩) with ⟨hl0, hl1⟩
      have hzero_r := integral_disjoint_zero_left (p n) (l := k) h23 h02.symm h12.symm h03.symm
        h13.symm hl2 hl3 hl0 hl1
      have hswap : term (k, l) = ∫ G : SimpleGraph (Fin n),
          centeredPairContrib (p n) G v₂ v₃ l * centeredPairContrib (p n) G v₀ v₁ k *
            scaledUnionErr n (p n) (restUnionCount G v₂ v₃ {l}) *
            scaledUnionErr n (p n) (restUnionCount G v₀ v₁ {k}) ∂G(Fin n, p n) := by
        dsimp only [term]; congr 1; ext G; ring
      rw [hswap, hzero_r]
    · rcases not_or.mp hk23 with ⟨hk2, hk3⟩
      exact integral_disjoint_zero_left (p n) h01 h02 h03 h12 h13 hk0 hk1 hk2 hk3
  have hsum_eq : ∑ x ∈ P, term x = ∑ x ∈ S_act, term x :=
    (Finset.sum_subset (Finset.filter_subset _ _) hzero).symm
  have hpt : ∀ x ∈ S_act,
      |term x| ≤ 10 * (C₂₀ + C₂₁) * (p n : ℝ) ^ 2 * (1 - (p n : ℝ)) / (n : ℝ) := by
    rintro ⟨k, l⟩ hx
    simp only [S_act, Finset.mem_filter] at hx
    have hbd := abs_integral_disjoint_active_le (p n) h01 h02 h03 h12 h13 h23 hx.2.1 hx.2.2
    calc |term (k, l)|
        ≤ 10 * (p n : ℝ) ^ 3 * (1 - (p n : ℝ)) *
            (C₂₀ / ((n : ℝ) * (p n : ℝ)) + C₂₁ / ((n : ℝ) * (p n : ℝ))) :=
          hbd.trans (mul_le_mul_of_nonneg_left (add_le_add h20n h21n) (by positivity))
      _ = 10 * (C₂₀ + C₂₁) * (p n : ℝ) ^ 2 * (1 - (p n : ℝ)) / (n : ℝ) := by
          field_simp [hn_pos.ne', hp_pos.ne']
  have hcard : S_act.card ≤ 4 := by
    have hsub : S_act ⊆ ({(v₂, v₀), (v₂, v₁), (v₃, v₀), (v₃, v₁)} : Finset (Fin n × Fin n)) := by
      rintro ⟨k, l⟩ hx
      simp only [S_act, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        at hx ⊢
      rcases hx.2.1 with rfl | rfl <;> rcases hx.2.2 with rfl | rfl <;> tauto
    have hc1 := Finset.card_insert_le (v₂, v₀) {(v₂, v₁), (v₃, v₀), (v₃, v₁)}
    have hc2 := Finset.card_insert_le (v₂, v₁) {(v₃, v₀), (v₃, v₁)}
    have hc3 := Finset.card_insert_le (v₃, v₀) {(v₃, v₁)}
    have hc4 : ({(v₃, v₁)} : Finset (Fin n × Fin n)).card = 1 := Finset.card_singleton _
    exact (Finset.card_le_card hsub).trans (by omega)
  have hnum_le :
      |∑ x ∈ P, term x| ≤ 40 * (C₂₀ + C₂₁) * (p n : ℝ) ^ 2 * (1 - (p n : ℝ)) / (n : ℝ) := by
    rw [hsum_eq]
    calc |∑ x ∈ S_act, term x| ≤ ∑ x ∈ S_act, |term x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ S_act.card • (10 * (C₂₀ + C₂₁) * (p n : ℝ) ^ 2 * (1 - (p n : ℝ)) / (n : ℝ)) :=
          Finset.sum_le_card_nsmul _ _ _ hpt
      _ ≤ 4 * (10 * (C₂₀ + C₂₁) * (p n : ℝ) ^ 2 * (1 - (p n : ℝ)) / (n : ℝ)) := by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ = _ := by ring
  have hden_pos : 0 < (((n : ℝ) - 2) * (p n : ℝ) * (2 - (p n : ℝ)) ^ 2) ^ 2 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4'
    have : 0 < (n : ℝ) - 2 := by linarith
    have : 0 < 2 - (p n : ℝ) := by linarith [unitInterval.le_one (p n)]
    positivity
  rw [abs_div, abs_of_pos hden_pos]
  calc |∑ x ∈ P, term x| / (((n : ℝ) - 2) * (p n : ℝ) * (2 - (p n : ℝ)) ^ 2) ^ 2
      ≤ (40 * (C₂₀ + C₂₁) * (p n : ℝ) ^ 2 * (1 - (p n : ℝ)) / (n : ℝ)) /
          (((n : ℝ) * (p n : ℝ)) ^ 2 / 4) :=
        div_le_div₀ (by positivity) hnum_le (by positivity) (den_ge_sq hn4' (p n))
    _ = C * ((1 - (p n : ℝ)) / (n : ℝ) ^ 3) := by
        dsimp only [C]
        field_simp [hn_pos.ne', hp_pos.ne']
        ring

end AsymptoticCovariances

/-! ### 6. Asymptotic variance of `R_n` and convergence in probability -/

section AsymptoticTotalVariance

/-- Asymptotic variance bound `Var[totalRemainder n (p n)] = O(n * (1 - p n))` as
`n * p n → ∞`. -/
theorem variance_totalRemainder_isBigO {p : ℕ → unitInterval}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop) :
    (fun n : ℕ ↦ Var[totalRemainder n (p n); G(Fin n, p n)])
      =O[atTop] (fun n : ℕ ↦ (n : ℝ) * (1 - (p n : ℝ))) := by
  have hn_top := tendsto_natCast_of_tendsto_mul_unitInterval hp
  obtain ⟨C₀, hC₀⟩ := (variance_pairRemainder_isBigO hp).bound
  obtain ⟨C₁, hC₁⟩ := (cov_pairRemainder_one_two_one_three_isBigO hp).bound
  obtain ⟨C₂, hC₂⟩ := (cov_pairRemainder_one_two_three_four_isBigO hp).bound
  let K₀ : ℝ := max C₀ 0
  let K₁ : ℝ := max C₁ 0
  let K₂ : ℝ := max C₂ 0
  refine Asymptotics.isBigO_iff.mpr ⟨K₀ / 2 + K₁ + K₂ / 4, ?_⟩
  filter_upwards [hC₀, hC₁, hC₂, hn_top.eventually_ge_atTop 4, hp.eventually_ge_atTop 1] with
    n hC₀n hC₁n hC₂n hn4 hnp1
  have hn4' : 4 ≤ n := by exact_mod_cast hn4
  have hn3' : 3 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hp_pos : (0 : ℝ) < (p n : ℝ) := (mul_pos_iff_of_pos_left hn_pos).mp (by linarith)
  have h1p_nn : 0 ≤ 1 - (p n : ℝ) := sub_nonneg.mpr (unitInterval.le_one (p n))
  simp only [hn3', hn4', ↓reduceDIte] at hC₀n hC₁n hC₂n
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hC₀n hC₁n hC₂n
  have hv₀ : |Var[fun G : SimpleGraph (Fin n) ↦
      pairRemainder n (p n) G ⟨0, by omega⟩ ⟨1, by omega⟩; G(Fin n, p n)]| ≤
      K₀ * ((1 - (p n : ℝ)) / ((n : ℝ) ^ 2 * (p n : ℝ))) :=
    hC₀n.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hc₁ : |cov[fun G : SimpleGraph (Fin n) ↦
        pairRemainder n (p n) G ⟨0, by omega⟩ ⟨1, by omega⟩,
      fun G : SimpleGraph (Fin n) ↦
        pairRemainder n (p n) G ⟨0, by omega⟩ ⟨2, by omega⟩; G(Fin n, p n)]| ≤
      K₁ * ((1 - (p n : ℝ)) / (n : ℝ) ^ 2) :=
    hC₁n.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hc₂ : |cov[fun G : SimpleGraph (Fin n) ↦
        pairRemainder n (p n) G ⟨0, by omega⟩ ⟨1, by omega⟩,
      fun G : SimpleGraph (Fin n) ↦
        pairRemainder n (p n) G ⟨2, by omega⟩ ⟨3, by omega⟩; G(Fin n, p n)]| ≤
      K₂ * ((1 - (p n : ℝ)) / (n : ℝ) ^ 3) :=
    hC₂n.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have h1p_inv : (1 - (p n : ℝ)) / (p n : ℝ) ≤ (n : ℝ) * (1 - (p n : ℝ)) := by
    have hinv : 1 / (p n : ℝ) ≤ (n : ℝ) := (div_le_iff₀ hp_pos).mpr (by linarith)
    calc (1 - (p n : ℝ)) / (p n : ℝ) = (1 - (p n : ℝ)) * (1 / (p n : ℝ)) := by ring
      _ ≤ (1 - (p n : ℝ)) * (n : ℝ) := mul_le_mul_of_nonneg_left hinv h1p_nn
      _ = (n : ℝ) * (1 - (p n : ℝ)) := by ring
  have hnr4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4'
  have hc_0 : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) / 2 := by nlinarith
  have hc_1 : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
    have : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
    have : 0 ≤ (n : ℝ) - 2 := by linarith
    positivity
  have hc_2 : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) / 4 := by
    have : 0 ≤ (n : ℝ) - 3 := by linarith
    positivity
  have hc_0_le : (n : ℝ) * ((n : ℝ) - 1) / 2 ≤ (n : ℝ) ^ 2 / 2 := by nlinarith
  have hc_1_le : (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) ≤ (n : ℝ) ^ 3 := by
    have : (n : ℝ) * ((n : ℝ) - 1) ≤ (n : ℝ) ^ 2 := by nlinarith
    have : 0 ≤ (n : ℝ) - 2 := by linarith
    nlinarith
  have hc_2_le : (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) / 4 ≤ (n : ℝ) ^ 4 / 4 := by
    have : 0 ≤ (n : ℝ) - 3 := by linarith
    nlinarith
  have ht1 : |((n : ℝ) * ((n : ℝ) - 1) / 2) * Var[fun G : SimpleGraph (Fin n) ↦
      pairRemainder n (p n) G ⟨0, by omega⟩ ⟨1, by omega⟩; G(Fin n, p n)]| ≤
      (K₀ / 2) * ((n : ℝ) * (1 - (p n : ℝ))) := by
    rw [abs_mul, abs_of_nonneg hc_0]
    calc ((n : ℝ) * ((n : ℝ) - 1) / 2) * _
        ≤ ((n : ℝ) ^ 2 / 2) * (K₀ * ((1 - (p n : ℝ)) / ((n : ℝ) ^ 2 * (p n : ℝ)))) :=
          mul_le_mul hc_0_le hv₀ (abs_nonneg _) (by positivity)
      _ = (K₀ / 2) * ((1 - (p n : ℝ)) / (p n : ℝ)) := by field_simp [hn_pos.ne', hp_pos.ne']
      _ ≤ (K₀ / 2) * ((n : ℝ) * (1 - (p n : ℝ))) :=
          mul_le_mul_of_nonneg_left h1p_inv (by positivity)
  have ht2 : |((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) * cov[fun G : SimpleGraph (Fin n) ↦
        pairRemainder n (p n) G ⟨0, by omega⟩ ⟨1, by omega⟩,
      fun G : SimpleGraph (Fin n) ↦
        pairRemainder n (p n) G ⟨0, by omega⟩ ⟨2, by omega⟩; G(Fin n, p n)]| ≤
      K₁ * ((n : ℝ) * (1 - (p n : ℝ))) := by
    rw [abs_mul, abs_of_nonneg hc_1]
    calc ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) * _
        ≤ (n : ℝ) ^ 3 * (K₁ * ((1 - (p n : ℝ)) / (n : ℝ) ^ 2)) :=
          mul_le_mul hc_1_le hc₁ (abs_nonneg _) (by positivity)
      _ = K₁ * ((n : ℝ) * (1 - (p n : ℝ))) := by field_simp [hn_pos.ne']
  have ht3 : |((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) / 4) *
      cov[fun G : SimpleGraph (Fin n) ↦
          pairRemainder n (p n) G ⟨0, by omega⟩ ⟨1, by omega⟩,
        fun G : SimpleGraph (Fin n) ↦
          pairRemainder n (p n) G ⟨2, by omega⟩ ⟨3, by omega⟩; G(Fin n, p n)]| ≤
      (K₂ / 4) * ((n : ℝ) * (1 - (p n : ℝ))) := by
    rw [abs_mul, abs_of_nonneg hc_2]
    calc ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) / 4) * _
        ≤ ((n : ℝ) ^ 4 / 4) * (K₂ * ((1 - (p n : ℝ)) / (n : ℝ) ^ 3)) :=
          mul_le_mul hc_2_le hc₂ (abs_nonneg _) (by positivity)
      _ = (K₂ / 4) * ((n : ℝ) * (1 - (p n : ℝ))) := by field_simp [hn_pos.ne']
  rw [Real.norm_of_nonneg (variance_nonneg _ _), Real.norm_of_nonneg (by positivity),
    variance_totalRemainder_eq hn4' (p n)]
  calc ((n : ℝ) * ((n : ℝ) - 1) / 2) * Var[fun G : SimpleGraph (Fin n) ↦
          pairRemainder n (p n) G ⟨0, by omega⟩ ⟨1, by omega⟩; G(Fin n, p n)] +
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * cov[fun G : SimpleGraph (Fin n) ↦
            pairRemainder n (p n) G ⟨0, by omega⟩ ⟨1, by omega⟩,
          fun G : SimpleGraph (Fin n) ↦
            pairRemainder n (p n) G ⟨0, by omega⟩ ⟨2, by omega⟩; G(Fin n, p n)] +
        (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) / 4 *
          cov[fun G : SimpleGraph (Fin n) ↦
              pairRemainder n (p n) G ⟨0, by omega⟩ ⟨1, by omega⟩,
            fun G : SimpleGraph (Fin n) ↦
              pairRemainder n (p n) G ⟨2, by omega⟩ ⟨3, by omega⟩; G(Fin n, p n)]
      ≤ |((n : ℝ) * ((n : ℝ) - 1) / 2) * Var[fun G : SimpleGraph (Fin n) ↦
            pairRemainder n (p n) G ⟨0, by omega⟩ ⟨1, by omega⟩; G(Fin n, p n)]| +
          |((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) * cov[fun G : SimpleGraph (Fin n) ↦
              pairRemainder n (p n) G ⟨0, by omega⟩ ⟨1, by omega⟩,
            fun G : SimpleGraph (Fin n) ↦
              pairRemainder n (p n) G ⟨0, by omega⟩ ⟨2, by omega⟩; G(Fin n, p n)]| +
          |((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) / 4) *
            cov[fun G : SimpleGraph (Fin n) ↦
                pairRemainder n (p n) G ⟨0, by omega⟩ ⟨1, by omega⟩,
              fun G : SimpleGraph (Fin n) ↦
                pairRemainder n (p n) G ⟨2, by omega⟩ ⟨3, by omega⟩; G(Fin n, p n)]| := by
        linarith [le_abs_self (((n : ℝ) * ((n : ℝ) - 1) / 2) * Var[fun G : SimpleGraph (Fin n) ↦
            pairRemainder n (p n) G ⟨0, by omega⟩ ⟨1, by omega⟩; G(Fin n, p n)]),
          le_abs_self (((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2)) * cov[fun G : SimpleGraph (Fin n) ↦
              pairRemainder n (p n) G ⟨0, by omega⟩ ⟨1, by omega⟩,
            fun G : SimpleGraph (Fin n) ↦
              pairRemainder n (p n) G ⟨0, by omega⟩ ⟨2, by omega⟩; G(Fin n, p n)]),
          le_abs_self (((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) / 4) *
            cov[fun G : SimpleGraph (Fin n) ↦
                pairRemainder n (p n) G ⟨0, by omega⟩ ⟨1, by omega⟩,
              fun G : SimpleGraph (Fin n) ↦
                pairRemainder n (p n) G ⟨2, by omega⟩ ⟨3, by omega⟩; G(Fin n, p n)])]
    _ ≤ (K₀ / 2 + K₁ + K₂ / 4) * ((n : ℝ) * (1 - (p n : ℝ))) := by linarith

/-- Little-o variance bound `Var[totalRemainder n (p n)] = o(n ^ 2 * p n * (1 - p n))` as
`n * p n → ∞`. -/
theorem variance_totalRemainder_isLittleO {p : ℕ → unitInterval}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop) :
    (fun n : ℕ ↦ Var[totalRemainder n (p n); G(Fin n, p n)])
      =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2 * (p n : ℝ) * (1 - (p n : ℝ))) := by
  obtain ⟨C, hC⟩ := (variance_totalRemainder_isBigO hp).bound
  let K : ℝ := max C 0
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [hC, hp.eventually_gt_atTop (K / c)] with n hCn hnp
  have h1p_nn : 0 ≤ 1 - (p n : ℝ) := sub_nonneg.mpr (unitInterval.le_one (p n))
  have hp_nn : 0 ≤ (p n : ℝ) := unitInterval.nonneg (p n)
  rw [Real.norm_of_nonneg (variance_nonneg _ _), Real.norm_of_nonneg (by positivity)] at hCn ⊢
  have hle : Var[totalRemainder n (p n); G(Fin n, p n)] ≤ K * ((n : ℝ) * (1 - (p n : ℝ))) :=
    hCn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hKc : K ≤ c * ((n : ℝ) * (p n : ℝ)) := ((div_lt_iff₀ hc).mp hnp).le.trans_eq (mul_comm _ _)
  calc Var[totalRemainder n (p n); G(Fin n, p n)]
      ≤ K * ((n : ℝ) * (1 - (p n : ℝ))) := hle
    _ ≤ (c * ((n : ℝ) * (p n : ℝ))) * ((n : ℝ) * (1 - (p n : ℝ))) :=
        mul_le_mul_of_nonneg_right hKc (by positivity)
    _ = c * ((n : ℝ) ^ 2 * (p n : ℝ) * (1 - (p n : ℝ))) := by ring

/-- Convergence in probability of the normalized total remainder:
`totalRemainder n (p n) / (n * sqrt(p n * (1 - p n))) → 0` in probability as `n * p n → ∞`. -/
theorem tendsto_prob_totalRemainder_div {p : ℕ → unitInterval}
    (hp : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
        (G(Fin n, p n)).real {G : SimpleGraph (Fin n) |
          ε < |totalRemainder n (p n) G /
            ((n : ℝ) * Real.sqrt ((p n : ℝ) * (1 - (p n : ℝ))))|})
      atTop (𝓝 0) := by
  have hn_top := tendsto_natCast_of_tendsto_mul_unitInterval hp
  obtain ⟨C, hC⟩ := (variance_totalRemainder_isBigO hp).bound
  let K : ℝ := max C 0
  have hK : 0 ≤ K := le_max_right _ _
  have hbound0 : Tendsto (fun n : ℕ ↦ (K / ε ^ 2) / ((n : ℝ) * (p n : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound0
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hC, hn_top.eventually_ge_atTop 3, hp.eventually_gt_atTop 0] with n hCn hn3 hnp0
  have hn3' : 3 ≤ n := by exact_mod_cast hn3
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hp_pos : (0 : ℝ) < (p n : ℝ) := (mul_pos_iff_of_pos_left hn_pos).mp hnp0
  have h1p_nn : 0 ≤ 1 - (p n : ℝ) := sub_nonneg.mpr (unitInterval.le_one (p n))
  rcases h1p_nn.eq_or_lt with h1p0 | h1p_pos
  · have hemp : {G : SimpleGraph (Fin n) |
        ε < |totalRemainder n (p n) G /
          ((n : ℝ) * Real.sqrt ((p n : ℝ) * (1 - (p n : ℝ))))|} = ∅ := by
      ext G
      simp [← h1p0, hε.not_gt]
    rw [hemp, measureReal_empty]
    positivity
  · let d : ℝ := (n : ℝ) * Real.sqrt ((p n : ℝ) * (1 - (p n : ℝ)))
    let Y : SimpleGraph (Fin n) → ℝ := fun G ↦ totalRemainder n (p n) G / d
    have hd_pos : 0 < d := by positivity
    have hd_sq : d ^ 2 = (n : ℝ) ^ 2 * (p n : ℝ) * (1 - (p n : ℝ)) := by
      dsimp only [d]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hsub : {G : SimpleGraph (Fin n) | ε < |Y G|} ⊆ {G : SimpleGraph (Fin n) | ε ≤ ‖Y G‖} :=
      fun G hG ↦ hG.le.trans_eq (Real.norm_eq_abs _).symm
    have hcheb := TauCeti.meas_ge_le_integral_norm_sq_div_sq
      (integrable_binomialRandom_fun (p n) (fun G ↦ ‖Y G‖ ^ 2)) hε
    have hint_eq : ∫ G : SimpleGraph (Fin n), ‖Y G‖ ^ 2 ∂G(Fin n, p n) =
        Var[totalRemainder n (p n); G(Fin n, p n)] / d ^ 2 := by
      have hsq : (fun G : SimpleGraph (Fin n) ↦ ‖Y G‖ ^ 2) =
          fun G ↦ totalRemainder n (p n) G ^ 2 / d ^ 2 := by
        ext G; simp [Y, Real.norm_eq_abs, sq_abs, div_pow]
      rw [hsq, integral_div, ← variance_of_integral_eq_zero
        (measurable_totalRemainder n (p n)).aemeasurable (integral_totalRemainder hn3' hp_pos)]
    have hcheb_real :
        (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | ε ≤ ‖Y G‖} ≤
          (Var[totalRemainder n (p n); G(Fin n, p n)] / d ^ 2) / ε ^ 2 := by
      have hnn : 0 ≤ (Var[totalRemainder n (p n); G(Fin n, p n)] / d ^ 2) / ε ^ 2 :=
        div_nonneg (div_nonneg (variance_nonneg _ _) (sq_nonneg _)) (sq_nonneg _)
      have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
      rwa [← measureReal_def, hint_eq, ENNReal.toReal_ofReal hnn] at htoReal
    rw [Real.norm_of_nonneg (variance_nonneg _ _), Real.norm_of_nonneg (by positivity)] at hCn
    have hvar_le : Var[totalRemainder n (p n); G(Fin n, p n)] ≤ K * ((n : ℝ) * (1 - (p n : ℝ))) :=
      hCn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    calc (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | ε < |Y G|}
        ≤ (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | ε ≤ ‖Y G‖} := measureReal_mono hsub
      _ ≤ (Var[totalRemainder n (p n); G(Fin n, p n)] / d ^ 2) / ε ^ 2 := hcheb_real
      _ ≤ (K * ((n : ℝ) * (1 - (p n : ℝ))) / d ^ 2) / ε ^ 2 := by gcongr
      _ = (K / ε ^ 2) / ((n : ℝ) * (p n : ℝ)) := by
          rw [hd_sq]; field_simp [hn_pos.ne', hp_pos.ne', h1p_pos.ne', hε.ne']

end AsymptoticTotalVariance

end Papers.arxiv_2311_09804

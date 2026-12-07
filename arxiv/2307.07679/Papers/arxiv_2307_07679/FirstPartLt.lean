module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason M. Klusowski, Jonathan W. Siegel,
   "Sharp Convergence Rates for Matching Pursuit", arXiv:2307.07679 (v3),
   https://arxiv.org/abs/2307.07679, DOI: https://doi.org/10.1109/tit.2025.3564227.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2307_07679.BarAlpha

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Inner Product Bounds for `k < n` and Perturbed Atom `dTilde`

Formalizes the `k < n` and `dTilde` inner-product proposition in Section 3.4 of Klusowski and
Siegel (`arXiv:2307.07679v3`):
* `inner_rSeq_dSeq_lt_and_dTilde`: under `stepConditions`, `α_n ≥ 0`, `ξ_n → 1`, the `φ`
  normalization equation, and the `a ∈ [0, 1]` integral inequality, there exists `N₀ ≥ K` such
  that `|⟪r_{n-1}, d_k⟫| < q_n` for all `n > k ≥ N₀`, and for every `N ≥ N₀` there exists
  `ε₀ ∈ (0, 1]` such that `|⟪r_{n-1}, d̃_N⟫| < q_n` for all `ε ∈ (0, ε₀)` and `n > N`.

Every result in this module is proved unconditionally under standard Lean axioms.

## Main declarations

* `inner_rSeq_dSeq_lt_and_dTilde`

## Source correspondence

`matching-pursuit.tex` (`arXiv:2307.07679v3`):
* Lines 939–1045 (proposition and proof for `k < n` and `d̃_N`).
-/

public section

noncomputable section

open scoped InnerProductSpace RealInnerProductSpace Topology
open Asymptotics Filter MeasureTheory Set

namespace Papers.arxiv_2307_07679

/-! ### 1. Algebraic Inner-Product Expansions -/

private lemma inner_hVec_of_orth_ge {φ : ℝ → ℝ} {α : ℝ} {i k : ℕ} (hik : k ≤ i)
    {v : SeqL2} (hv : ∀ j ≥ k, ⟪v, stdBasis j⟫_ℝ = 0) :
    ⟪hVec φ α i, v⟫_ℝ =
      ∑ j ∈ Finset.Icc 1 (k - 1),
        ((α / (i : ℝ)) * φ ((j : ℝ) / (i : ℝ))) * ⟪v, stdBasis j⟫_ℝ := by
  rw [hVec_def, sum_inner]
  rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : k - 1 ≤ i - 1))]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm]
  · intro j hj hjnot
    rw [Finset.mem_Icc] at hj hjnot
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm, hv j (by omega), mul_zero]

private def innerWeightedSum (α : ℕ → ℝ) (φ : ℝ → ℝ) (j k n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc (k + 1) (n - 1), (α i / (i : ℝ)) * φ ((j : ℝ) / (i : ℝ))

private def innerUnwSum (φ : ℝ → ℝ) (j k n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc (k + 1) (n - 1), (1 / (i : ℝ)) * φ ((j : ℝ) / (i : ℝ))

private lemma sum_inner_hVec_dSeq_split (β : ℝ) (φ : ℝ → ℝ) {K k n : ℕ}
    (hK : 2 ≤ K) (hk : K ≤ k) :
    (∑ i ∈ Finset.Icc (k + 1) (n - 1), ⟪hVec φ (alphaSeq β φ K i) i, dSeq β φ K k⟫_ℝ) =
      (∑ j ∈ Finset.Icc 1 (k - 1),
        gammaParam β k * ⟪rSeq β φ K (k - 1), stdBasis j⟫_ℝ *
          innerWeightedSum (alphaSeq β φ K) φ j k n) +
      (∑ j ∈ Finset.Icc 1 (k - 1),
        (alphaSeq β φ K k / (k : ℝ)) * φ ((j : ℝ) / (k : ℝ)) *
          innerWeightedSum (alphaSeq β φ K) φ j k n) +
      xiSeq β φ K k * innerWeightedSum (alphaSeq β φ K) φ k k n := by
  have hstep : ∀ i ∈ Finset.Icc (k + 1) (n - 1),
      ⟪hVec φ (alphaSeq β φ K i) i, dSeq β φ K k⟫_ℝ =
        gammaParam β k * ⟪hVec φ (alphaSeq β φ K i) i, rSeq β φ K (k - 1)⟫_ℝ +
          ⟪hVec φ (alphaSeq β φ K i) i, hVec φ (alphaSeq β φ K k) k⟫_ℝ +
          xiSeq β φ K k * ⟪hVec φ (alphaSeq β φ K i) i, stdBasis k⟫_ℝ := fun i _ ↦ by
    rw [dSeq_def, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right]
  rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  · congr 1
    · have h1 : ∀ i ∈ Finset.Icc (k + 1) (n - 1),
          gammaParam β k * ⟪hVec φ (alphaSeq β φ K i) i, rSeq β φ K (k - 1)⟫_ℝ =
            ∑ j ∈ Finset.Icc 1 (k - 1),
              gammaParam β k * (((alphaSeq β φ K i / (i : ℝ)) * φ ((j : ℝ) / (i : ℝ))) *
                ⟪rSeq β φ K (k - 1), stdBasis j⟫_ℝ) := fun i hi ↦ by
        rw [Finset.mem_Icc] at hi
        rw [inner_hVec_of_orth_ge (k := k) (by omega) fun j hj ↦
          components_of_r_gt β φ (by omega) (by omega) (by omega), Finset.mul_sum]
      rw [Finset.mul_sum, Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [innerWeightedSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    · have h2 : ∀ i ∈ Finset.Icc (k + 1) (n - 1),
          ⟪hVec φ (alphaSeq β φ K i) i, hVec φ (alphaSeq β φ K k) k⟫_ℝ =
            ∑ j ∈ Finset.Icc 1 (k - 1),
              ((alphaSeq β φ K i / (i : ℝ)) * φ ((j : ℝ) / (i : ℝ))) *
                ((alphaSeq β φ K k / (k : ℝ)) * φ ((j : ℝ) / (k : ℝ))) := fun i hi ↦ by
        rw [Finset.mem_Icc] at hi
        rw [inner_hVec_of_orth_ge (by omega : k ≤ i) fun j hj ↦ by
          rw [inner_hVec_stdBasis, ite_eq_right_iff.mpr fun hmem ↦ by
            rw [Finset.mem_Icc] at hmem; omega]]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [inner_hVec_stdBasis, ite_eq_left_iff.mpr fun hnot ↦ absurd hj hnot]
      rw [Finset.sum_congr rfl h2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [innerWeightedSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
  · congr 1
    rw [innerWeightedSum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [inner_hVec_stdBasis, ite_eq_left_iff.mpr fun hnot ↦
      absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hnot]

/-! ### 2. Continuity, Uniform Bounds, and Riemann-Sum Estimates -/

private def targetIntegrand (β : ℝ) (φ : ℝ → ℝ) (a x : ℝ) : ℝ :=
  ((β - 1) + (β - 1) * (∫ z in x..1, φ z / z) + φ x) * (∫ z in (a * x)..x, φ z / z)

private def targetFunc (β : ℝ) (φ : ℝ → ℝ) (a : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..1, targetIntegrand β φ a x) + ∫ x in a..1, φ x / x

private lemma mem_Icc_mul_of_mem_Icc {a x : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 1) : a * x ∈ Icc (0 : ℝ) 1 ∧ a * x ≤ x :=
  ⟨⟨mul_nonneg ha.1 hx.1, (mul_le_of_le_one_left hx.1 ha.2).trans hx.2⟩,
    mul_le_of_le_one_left hx.1 ha.2⟩

private lemma sub_interval_log_integral_eq {φ : ℝ → ℝ}
    (hψ_cont : ContinuousOn (fun z ↦ φ z / z) (Icc 0 1))
    {a x : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ z in (a * x)..x, φ z / z =
      (∫ z in (a * x)..1, φ z / z) - ∫ z in x..1, φ z / z := by
  have hax := (mem_Icc_mul_of_mem_Icc ha hx).1
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_continuousOn_Icc hψ_cont hax hx)
    (intervalIntegrable_of_continuousOn_Icc hψ_cont hx ⟨zero_le_one, le_rfl⟩)
  linarith

private lemma targetIntegrand_continuous_and_lipschitz (β : ℝ) {φ : ℝ → ℝ}
    (hφ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) φ (Icc 0 1))
    (hφ_nonneg : ∀ x ∈ Icc 0 1, 0 ≤ φ x)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (hφ_zero : ∀ x ∈ Icc 0 δ, φ x = 0) :
    ∃ B ≥ 0, ∃ L ≥ 0, ∀ ⦃a : ℝ⦄, a ∈ Icc (0 : ℝ) 1 →
      ContinuousOn (targetIntegrand β φ a) (Icc 0 1) ∧
      (∀ x ∈ Icc 0 1, |targetIntegrand β φ a x| ≤ B) ∧
      (∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1,
        |targetIntegrand β φ a x - targetIntegrand β φ a y| ≤ L * |y - x|) := by
  obtain ⟨M₀, hM₀, M₁, hM₁, hφ_bd, _, hφ_lip⟩ := phi_bounds_and_lipschitz hφ_smooth
  obtain ⟨_, _, _, _, hψ_bd, _, hψ_cont⟩ := phi_div_id_lipschitz hφ_smooth hφ_nonneg hδ hφ_zero
  obtain ⟨M_J, hM_J, hJ_nn, hJ_ub, hJ_lip, hJ_cont⟩ :=
    upper_log_integral_lipschitz hφ_smooth hφ_nonneg hδ hφ_zero
  have hφ_cont : ContinuousOn φ (Icc 0 1) := hφ_smooth.continuousOn
  set H_bd : ℝ := |β - 1| + |β - 1| * M_J + M₀
  set H_lip : ℝ := |β - 1| * M_J + M₁
  refine ⟨H_bd * M_J, by positivity, H_bd * (2 * M_J) + H_lip * M_J, by positivity,
    fun a ha ↦ ?_⟩
  have hsub_cont : ContinuousOn (fun x ↦ ∫ z in (a * x)..x, φ z / z) (Icc 0 1) := by
    refine ContinuousOn.congr ?_ fun x hx ↦ sub_interval_log_integral_eq hψ_cont ha hx
    exact (hJ_cont.comp (continuous_const.mul continuous_id).continuousOn fun x hx ↦
      (mem_Icc_mul_of_mem_Icc ha hx).1).sub hJ_cont
  have hleft_cont :
      ContinuousOn (fun x ↦ (β - 1) + (β - 1) * (∫ z in x..1, φ z / z) + φ x) (Icc 0 1) :=
    ((continuousOn_const.add (continuousOn_const.mul hJ_cont)).add hφ_cont)
  have hI_bd : ∀ x ∈ Icc (0 : ℝ) 1, |∫ z in (a * x)..x, φ z / z| ≤ M_J := fun x hx ↦ by
    have hax := mem_Icc_mul_of_mem_Icc ha hx
    rw [sub_interval_log_integral_eq hψ_cont ha hx]
    have hnn : 0 ≤ (∫ z in (a * x)..1, φ z / z) - ∫ z in x..1, φ z / z := by
      rw [← sub_interval_log_integral_eq hψ_cont ha hx]
      exact intervalIntegral.integral_nonneg hax.2 fun z hz ↦
        (hψ_bd z ⟨hax.1.1.trans hz.1, hz.2.trans hx.2⟩).1
    rw [abs_of_nonneg hnn]
    linarith [hJ_ub (a * x) hax.1, hJ_nn x hx]
  have hI_lip : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |(∫ z in (a * x)..x, φ z / z) - (∫ z in (a * y)..y, φ z / z)| ≤
        (2 * M_J) * |y - x| := fun x hx y hy ↦ by
    have hax := (mem_Icc_mul_of_mem_Icc ha hx).1
    have hay := (mem_Icc_mul_of_mem_Icc ha hy).1
    rw [sub_interval_log_integral_eq hψ_cont ha hx, sub_interval_log_integral_eq hψ_cont ha hy,
      show ((∫ z in (a * x)..1, φ z / z) - ∫ z in x..1, φ z / z) -
          ((∫ z in (a * y)..1, φ z / z) - ∫ z in y..1, φ z / z) =
        ((∫ z in (a * x)..1, φ z / z) - ∫ z in (a * y)..1, φ z / z) -
          ((∫ z in x..1, φ z / z) - ∫ z in y..1, φ z / z) by ring]
    have htri := abs_sub
      ((∫ z in (a * x)..1, φ z / z) - ∫ z in (a * y)..1, φ z / z)
      ((∫ z in x..1, φ z / z) - ∫ z in y..1, φ z / z)
    have h1 : |(∫ z in (a * x)..1, φ z / z) - ∫ z in (a * y)..1, φ z / z| ≤ M_J * |y - x| := by
      refine (hJ_lip (a * x) hax (a * y) hay).trans (mul_le_mul_of_nonneg_left ?_ hM_J)
      rw [show a * y - a * x = a * (y - x) by ring, abs_mul, abs_of_nonneg ha.1]
      exact mul_le_of_le_one_left (abs_nonneg _) ha.2
    have h2 := hJ_lip x hx y hy
    linarith
  have hL_bd : ∀ x ∈ Icc (0 : ℝ) 1,
      |(β - 1) + (β - 1) * (∫ z in x..1, φ z / z) + φ x| ≤ H_bd := fun x hx ↦ by
    have ht1 := abs_add_le ((β - 1) + (β - 1) * (∫ z in x..1, φ z / z)) (φ x)
    have ht2 := abs_add_le (β - 1) ((β - 1) * (∫ z in x..1, φ z / z))
    rw [abs_mul, abs_of_nonneg (hJ_nn x hx)] at ht2
    have hm : |β - 1| * (∫ z in x..1, φ z / z) ≤ |β - 1| * M_J :=
      mul_le_mul_of_nonneg_left (hJ_ub x hx) (abs_nonneg _)
    dsimp [H_bd]
    linarith [hφ_bd x hx]
  have hL_lip : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |((β - 1) + (β - 1) * (∫ z in x..1, φ z / z) + φ x) -
        ((β - 1) + (β - 1) * (∫ z in y..1, φ z / z) + φ y)| ≤ H_lip * |y - x| :=
    fun x hx y hy ↦ by
      rw [show ((β - 1) + (β - 1) * (∫ z in x..1, φ z / z) + φ x) -
          ((β - 1) + (β - 1) * (∫ z in y..1, φ z / z) + φ y) =
        (β - 1) * ((∫ z in x..1, φ z / z) - ∫ z in y..1, φ z / z) + (φ x - φ y) by ring]
      have htri := abs_add_le ((β - 1) * ((∫ z in x..1, φ z / z) - ∫ z in y..1, φ z / z))
        (φ x - φ y)
      rw [abs_mul] at htri
      have h1 : |β - 1| * |(∫ z in x..1, φ z / z) - ∫ z in y..1, φ z / z| ≤
          (|β - 1| * M_J) * |y - x| := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hJ_lip x hx y hy) (abs_nonneg _)
      have h2 : |φ x - φ y| ≤ M₁ * |y - x| := by rw [abs_sub_comm]; exact hφ_lip x hx y hy
      dsimp [H_lip]
      linarith
  refine ⟨hleft_cont.mul hsub_cont, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rw [targetIntegrand, abs_mul]
    exact mul_le_mul (hL_bd x hx) (hI_bd x hx) (abs_nonneg _) (by positivity)
  · set u : ℝ → ℝ := fun x ↦ (β - 1) + (β - 1) * (∫ z in x..1, φ z / z) + φ x
    set v : ℝ → ℝ := fun x ↦ ∫ z in (a * x)..x, φ z / z
    change |u x * v x - u y * v y| ≤ _
    rw [show u x * v x - u y * v y = u x * (v x - v y) + (u x - u y) * v y by ring]
    have htri := abs_add_le (u x * (v x - v y)) ((u x - u y) * v y)
    rw [abs_mul, abs_mul] at htri
    have h1 := mul_le_mul (hL_bd x hx) (hI_lip x hx y hy) (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul (hL_lip x hx y hy) (hI_bd y hy) (abs_nonneg _) (by positivity)
    linarith

private lemma targetFunc_bddAbove_and_theta {β : ℝ} {φ : ℝ → ℝ}
    (hφ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) φ (Icc 0 1))
    (hφ_nonneg : ∀ x ∈ Icc 0 1, 0 ≤ φ x)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (hφ_zero : ∀ x ∈ Icc 0 δ, φ x = 0)
    (hφ_ineq2 : sSup ((fun a : ℝ ↦
      |(∫ x in (0 : ℝ)..1,
          ((β - 1) + (β - 1) * (∫ z in x..1, φ z / z) + φ x) *
            (∫ z in (a * x)..x, φ z / z)) +
        ∫ x in a..1, φ x / x|) '' Icc 0 1) < 1) :
    ∃ θ₂ ∈ Ioo (0 : ℝ) 1, ∀ a ∈ Icc (0 : ℝ) 1, |targetFunc β φ a| ≤ θ₂ := by
  obtain ⟨B, hB, _, _, hprops⟩ :=
    targetIntegrand_continuous_and_lipschitz β hφ_smooth hφ_nonneg hδ hφ_zero
  obtain ⟨M_J, _, hJ_nn, hJ_ub, _, _⟩ :=
    upper_log_integral_lipschitz hφ_smooth hφ_nonneg hδ hφ_zero
  have hbdd : BddAbove ((fun a : ℝ ↦ |targetFunc β φ a|) '' Icc 0 1) := by
    refine ⟨B + M_J, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    have hbd_a := (hprops ha).2.1
    have hnorm1 : |∫ x in (0 : ℝ)..1, targetIntegrand β φ a x| ≤ B := by
      have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (C := B) (f := targetIntegrand β φ a) fun x hx ↦ by
          rw [uIoc_of_le zero_le_one] at hx
          rw [Real.norm_eq_abs]
          exact hbd_a x ⟨hx.1.le, hx.2⟩
      simpa [Real.norm_eq_abs] using hn
    have hnorm2 : |∫ x in a..1, φ x / x| ≤ M_J := by
      rw [abs_of_nonneg (hJ_nn a ha)]
      exact hJ_ub a ha
    have htri := abs_add_le (∫ x in (0 : ℝ)..1, targetIntegrand β φ a x) (∫ x in a..1, φ x / x)
    dsimp only [targetFunc]
    linarith
  set S : ℝ := sSup ((fun a : ℝ ↦ |targetFunc β φ a|) '' Icc 0 1)
  have hS_lt : S < 1 := by simpa only [S, targetFunc, targetIntegrand] using hφ_ineq2
  refine ⟨max (1 / 2) S, ⟨by positivity, max_lt (by norm_num) hS_lt⟩, fun a ha ↦ ?_⟩
  exact (le_csSup hbdd ⟨a, ha, rfl⟩).trans (le_max_right _ _)

private lemma riemann_sum_Icc_pred_sub_integral_le {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1))
    {B L : ℝ} (hL : 0 ≤ L)
    (hbd : ∀ x ∈ Icc 0 1, |g x| ≤ B)
    (hlip : ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1, |g x - g y| ≤ L * |y - x|)
    {k : ℕ} (hk : 2 ≤ k) :
    |(1 / (k : ℝ)) * (∑ j ∈ Finset.Icc 1 (k - 1), g ((j : ℝ) / (k : ℝ))) -
      ∫ x in (0 : ℝ)..1, g x| ≤ (L + B) / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hriem := riemann_sum_Icc_sub_integral_le hg (by omega : 1 ≤ k) (by omega : k - 1 ≤ k)
    (div_nonneg hL hk_pos.le) fun x hx y hy hxy ↦ by
      calc |g x - g y| ≤ L * |y - x| := hlip x hx y hy
        _ = L * |x - y| := by rw [abs_sub_comm]
        _ ≤ L * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_left hxy hL
        _ = L / (k : ℝ) := by ring
  set b : ℝ := ((k - 1 : ℕ) : ℝ) / (k : ℝ)
  have hb_mem : b ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hk_pos).mpr (by exact_mod_cast Nat.sub_le k 1)⟩
  have h1b : 1 - b = 1 / (k : ℝ) := by
    dsimp [b]; rw [cast_sub_one_real (by omega)]; field_simp [hk_pos.ne']; ring
  have hsplit : (∫ x in (0 : ℝ)..b, g x) + (∫ x in b..1, g x) = ∫ x in (0 : ℝ)..1, g x :=
    intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_continuousOn_Icc hg ⟨le_rfl, zero_le_one⟩ hb_mem)
      (intervalIntegrable_of_continuousOn_Icc hg hb_mem ⟨zero_le_one, le_rfl⟩)
  have htail : |∫ x in b..1, g x| ≤ B / (k : ℝ) := by
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := b) (b := 1)
      (C := B) (f := g) fun x hx ↦ by
        rw [uIoc_of_le hb_mem.2] at hx
        rw [Real.norm_eq_abs]
        exact hbd x ⟨hb_mem.1.trans hx.1.le, hx.2⟩
    rw [Real.norm_eq_abs, h1b, abs_of_pos (one_div_pos.mpr hk_pos)] at hn
    rw [one_div] at hn
    simpa [div_eq_mul_inv] using hn
  rw [← hsplit,
    show (1 / (k : ℝ)) * (∑ j ∈ Finset.Icc 1 (k - 1), g ((j : ℝ) / (k : ℝ))) -
        ((∫ x in (0 : ℝ)..b, g x) + ∫ x in b..1, g x) =
      ((1 / (k : ℝ)) * (∑ j ∈ Finset.Icc 1 (k - 1), g ((j : ℝ) / (k : ℝ))) -
        ∫ x in (0 : ℝ)..b, g x) + (-(∫ x in b..1, g x)) by ring]
  have htri := abs_add_le
    ((1 / (k : ℝ)) * (∑ j ∈ Finset.Icc 1 (k - 1), g ((j : ℝ) / (k : ℝ))) -
      ∫ x in (0 : ℝ)..b, g x) (-(∫ x in b..1, g x))
  rw [abs_neg] at htri
  linarith [show L / (k : ℝ) + B / (k : ℝ) = (L + B) / (k : ℝ) by ring]

/-! ### 3. Uniform Inner-Sum Estimates -/

private lemma innerUnwSum_sub_integral_le {φ : ℝ → ℝ}
    (hφ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) φ (Icc 0 1))
    (hφ_nonneg : ∀ x ∈ Icc 0 1, 0 ≤ φ x)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (hφ_zero : ∀ x ∈ Icc 0 δ, φ x = 0) :
    ∃ C_in ≥ 0, ∃ M_in ≥ 0,
      (∀ ⦃j k n : ℕ⦄, 1 ≤ j → j ≤ k → k < n →
        |innerUnwSum φ j k n -
          ∫ z in (((k : ℝ) / (n : ℝ)) * ((j : ℝ) / (k : ℝ)))..((j : ℝ) / (k : ℝ)),
            φ z / z| ≤ C_in * (k : ℝ)⁻¹) ∧
      (∀ ⦃j k n : ℕ⦄, 1 ≤ j → j ≤ k → k < n →
        0 ≤ innerUnwSum φ j k n ∧ innerUnwSum φ j k n ≤ M_in) := by
  obtain ⟨C_est, hC_est, hest⟩ := phi_integral_estimates hφ_smooth hφ_nonneg ⟨δ, hδ, hφ_zero⟩
  obtain ⟨_, _, _, _, _, _, hψ_cont⟩ := phi_div_id_lipschitz hφ_smooth hφ_nonneg hδ hφ_zero
  obtain ⟨M_J, hM_J, hJ_nn, hJ_ub, hJ_lip, _⟩ :=
    upper_log_integral_lipschitz hφ_smooth hφ_nonneg hδ hφ_zero
  have hδ₀ : 0 < δ := hδ.1
  set C_in : ℝ := C_est / δ + M_J
  set M_in : ℝ := M_J + C_in
  have hC_in : 0 ≤ C_in := by positivity
  have hM_in : 0 ≤ M_in := by positivity
  have herr : ∀ ⦃j k n : ℕ⦄, 1 ≤ j → j ≤ k → k < n →
      |innerUnwSum φ j k n -
        ∫ z in (((k : ℝ) / (n : ℝ)) * ((j : ℝ) / (k : ℝ)))..((j : ℝ) / (k : ℝ)),
          φ z / z| ≤ C_in * (k : ℝ)⁻¹ := by
    intro j k n hj1 hjk hkn
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hkp1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hmul_eq : ((k : ℝ) / (n : ℝ)) * ((j : ℝ) / (k : ℝ)) = (j : ℝ) / (n : ℝ) := by
      field_simp [hk_pos.ne']
    rw [hmul_eq]
    rcases le_or_gt ((j : ℝ) / (k : ℝ)) δ with hle | hgt
    · have hsum0 : innerUnwSum φ j k n = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [Finset.mem_Icc] at hi
        have hi_ge : (k : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : k ≤ i)
        have hji : (j : ℝ) / (i : ℝ) ∈ Icc (0 : ℝ) δ :=
          ⟨by positivity, (div_le_div_of_nonneg_left (by positivity) hk_pos hi_ge).trans hle⟩
        rw [hφ_zero _ hji, mul_zero]
      have hint0 : (∫ z in ((j : ℝ) / (n : ℝ))..((j : ℝ) / (k : ℝ)), φ z / z) = 0 := by
        have hj_le : (j : ℝ) / (n : ℝ) ≤ (j : ℝ) / (k : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hk_pos (by exact_mod_cast hkn.le)
        have hcongr : EqOn (fun z ↦ φ z / z) (fun _ ↦ 0)
            (uIcc ((j : ℝ) / (n : ℝ)) ((j : ℝ) / (k : ℝ))) := fun z hz ↦ by
          rw [uIcc_of_le hj_le] at hz
          have hz_mem : z ∈ Icc (0 : ℝ) δ := ⟨le_trans (by positivity) hz.1, hz.2.trans hle⟩
          dsimp only
          rw [hφ_zero z hz_mem, zero_div]
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
      rw [hsum0, hint0, sub_zero, abs_zero]
      positivity
    · have h1 := hest hj1 (by omega : j ≤ k + 1) (by omega : k + 1 ≤ n)
      have hj_pos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
      have hδk_lt_j : δ * (k : ℝ) < (j : ℝ) := (lt_div_iff₀ hk_pos).mp hgt
      have hj_inv : (j : ℝ)⁻¹ ≤ δ⁻¹ * (k : ℝ)⁻¹ := by
        rw [inv_eq_one_div, inv_eq_one_div, inv_eq_one_div, div_mul_div_comm, one_mul]
        exact one_div_le_one_div_of_le (by positivity) hδk_lt_j.le
      have hC_bound : C_est * (j : ℝ)⁻¹ ≤ (C_est / δ) * (k : ℝ)⁻¹ := by
        calc C_est * (j : ℝ)⁻¹ ≤ C_est * (δ⁻¹ * (k : ℝ)⁻¹) :=
              mul_le_mul_of_nonneg_left hj_inv hC_est
          _ = (C_est / δ) * (k : ℝ)⁻¹ := by ring
      set u : ℝ := (j : ℝ) / (n : ℝ)
      set v₁ : ℝ := (j : ℝ) / ((k + 1 : ℕ) : ℝ)
      set v₂ : ℝ := (j : ℝ) / (k : ℝ)
      have hu_mem : u ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : j ≤ n))⟩
      have hv₁_mem : v₁ ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hkp1_pos).mpr (by exact_mod_cast (by omega : j ≤ k + 1))⟩
      have hv₂_mem : v₂ ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hk_pos).mpr (by exact_mod_cast hjk)⟩
      have hsplit : (∫ z in u..v₁, φ z / z) + (∫ z in v₁..v₂, φ z / z) = ∫ z in u..v₂, φ z / z :=
        intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_of_continuousOn_Icc hψ_cont hu_mem hv₁_mem)
          (intervalIntegrable_of_continuousOn_Icc hψ_cont hv₁_mem hv₂_mem)
      have hsplit2 : (∫ z in v₁..v₂, φ z / z) + (∫ z in v₂..1, φ z / z) = ∫ z in v₁..1, φ z / z :=
        intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_of_continuousOn_Icc hψ_cont hv₁_mem hv₂_mem)
          (intervalIntegrable_of_continuousOn_Icc hψ_cont hv₂_mem ⟨zero_le_one, le_rfl⟩)
      have hshift : |(∫ z in u..v₁, φ z / z) - ∫ z in u..v₂, φ z / z| ≤ M_J * (k : ℝ)⁻¹ := by
        rw [show (∫ z in u..v₁, φ z / z) - ∫ z in u..v₂, φ z / z = -(∫ z in v₁..v₂, φ z / z) by
          linarith, abs_neg, show (∫ z in v₁..v₂, φ z / z) =
            (∫ z in v₁..1, φ z / z) - ∫ z in v₂..1, φ z / z by linarith]
        refine (hJ_lip v₁ hv₁_mem v₂ hv₂_mem).trans (mul_le_mul_of_nonneg_left ?_ hM_J)
        have hdiff : v₂ - v₁ = (j : ℝ) / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
          dsimp [v₁, v₂]; push_cast
          field_simp [hk_pos.ne', (show (k : ℝ) + 1 ≠ 0 by positivity)]
          ring
        rw [hdiff, abs_of_nonneg (by positivity), inv_eq_one_div,
          div_le_div_iff₀ (mul_pos hk_pos hkp1_pos) hk_pos]
        have hjk1 : (j : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j ≤ k + 1)
        nlinarith
      have htri := abs_add_le
        (innerUnwSum φ j k n - ∫ z in u..v₁, φ z / z)
        ((∫ z in u..v₁, φ z / z) - ∫ z in u..v₂, φ z / z)
      have hsum_eq : innerUnwSum φ j k n - ∫ z in u..v₂, φ z / z =
          (innerUnwSum φ j k n - ∫ z in u..v₁, φ z / z) +
            ((∫ z in u..v₁, φ z / z) - ∫ z in u..v₂, φ z / z) := by ring
      rw [hsum_eq]
      change |innerUnwSum φ j k n - ∫ z in u..v₁, φ z / z| ≤ C_est * (j : ℝ)⁻¹ at h1
      linarith [show (C_est / δ) * (k : ℝ)⁻¹ + M_J * (k : ℝ)⁻¹ = C_in * (k : ℝ)⁻¹ by
        dsimp [C_in]; ring]
  refine ⟨C_in, hC_in, M_in, hM_in, herr, fun j k n hj1 hjk hkn ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnn : 0 ≤ innerUnwSum φ j k n := by
    refine Finset.sum_nonneg fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    have hi_pos : (0 : ℝ) < i := by exact_mod_cast (by omega : 0 < i)
    have hji : (j : ℝ) / (i : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hi_pos).mpr (by exact_mod_cast (by omega : j ≤ i))⟩
    exact mul_nonneg (by positivity) (hφ_nonneg _ hji)
  have hint_ub : ∫ z in (((k : ℝ) / (n : ℝ)) * ((j : ℝ) / (k : ℝ)))..((j : ℝ) / (k : ℝ)),
      φ z / z ≤ M_J := by
    have hk_mem : (k : ℝ) / (n : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast hkn.le)⟩
    have hj_mem : (j : ℝ) / (k : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hk_pos).mpr (by exact_mod_cast hjk)⟩
    rw [sub_interval_log_integral_eq hψ_cont hk_mem hj_mem]
    linarith [hJ_ub _ (mem_Icc_mul_of_mem_Icc hk_mem hj_mem).1, hJ_nn _ hj_mem]
  have he := (abs_le.mp (herr hj1 hjk hkn)).2
  have hkinv : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ k))
  have hCkinv : C_in * (k : ℝ)⁻¹ ≤ C_in := by
    simpa using mul_le_mul_of_nonneg_left hkinv hC_in
  exact ⟨hnn, by dsimp [M_in]; linarith⟩

private lemma innerWeightedSum_eq_zero_of_le_delta {φ : ℝ → ℝ}
    {δ : ℝ} (hφ_zero : ∀ x ∈ Icc 0 δ, φ x = 0)
    (α : ℕ → ℝ) {j k n : ℕ} (hk1 : 1 ≤ k) (hle : (j : ℝ) / (k : ℝ) ≤ δ) :
    innerWeightedSum α φ j k n = 0 := by
  have hk_pos : (0 : ℝ) < k := by positivity
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  have hi_ge : (k : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : k ≤ i)
  have hji : (j : ℝ) / (i : ℝ) ∈ Icc (0 : ℝ) δ :=
    ⟨by positivity, (div_le_div_of_nonneg_left (by positivity) hk_pos hi_ge).trans hle⟩
  rw [hφ_zero _ hji, mul_zero]

private lemma innerWeightedSum_sub_unw_le {φ : ℝ → ℝ}
    (hφ_nonneg : ∀ x ∈ Icc 0 1, 0 ≤ φ x)
    (α : ℕ → ℝ) {η : ℝ} {j k : ℕ} (n : ℕ) (hjk : j ≤ k)
    (hα : ∀ i ≥ k + 1, |α i - 1| ≤ η) :
    |innerWeightedSum α φ j k n - innerUnwSum φ j k n| ≤ η * innerUnwSum φ j k n := by
  rw [innerWeightedSum, innerUnwSum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rw [Finset.mem_Icc] at hi
  have hi_pos : (0 : ℝ) < i := by exact_mod_cast (by omega : 0 < i)
  have hji : (j : ℝ) / (i : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hi_pos).mpr (by exact_mod_cast (by omega : j ≤ i))⟩
  have hφ_nn := hφ_nonneg _ hji
  rw [show (α i / (i : ℝ)) * φ ((j : ℝ) / (i : ℝ)) - (1 / (i : ℝ)) * φ ((j : ℝ) / (i : ℝ)) =
      (α i - 1) * ((1 / (i : ℝ)) * φ ((j : ℝ) / (i : ℝ))) by ring,
    abs_mul, abs_of_nonneg (mul_nonneg (by positivity) hφ_nn)]
  exact mul_le_mul_of_nonneg_right (hα i hi.1) (mul_nonneg (by positivity) hφ_nn)

/-! ### 4. Uniform Convergence of `S(k, n)` to the Integral Functional -/

private lemma tendsto_nat_mul_gammaParam_mul_neg_qParam {β : ℝ} (hβ₁ : β < 1 / 2) :
    Tendsto (fun k : ℕ ↦ (k : ℝ) * gammaParam β k * (-qParam β (k - 1))) atTop (𝓝 (β - 1)) := by
  have hp_pos : 0 < 1 - 2 * β := by linarith
  set S : ℝ := Real.sqrt (1 - 2 * β)
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hp_pos
  have hγ := tendsto_of_sub_isBigO_neg (by linarith) (gammaParam_asymptotics hβ₁)
  have hq := tendsto_of_sub_isBigO_neg (by linarith) (qParam_sub_leading_isBigO hβ₁)
  have hprev : Tendsto (fun k : ℕ ↦ qParam β (k - 1) / qParam β k) atTop (𝓝 1) := by
    have h := ((qParam_prev_div_sub_one_isBigO hβ₁).trans_tendsto
      ((tendsto_rpow_neg_atTop zero_lt_one).comp tendsto_natCast_atTop_atTop)).add
      (tendsto_const_nhds (x := (1 : ℝ)))
    rw [zero_add] at h
    exact h.congr fun k ↦ sub_add_cancel (qParam β (k - 1) / qParam β k) 1
  have hprod := ((hγ.mul hq).mul hprev).neg
  have hlim : -(((1 - β) / S * S) * 1) = β - 1 := by
    field_simp [hS_pos.ne']; ring
  rw [← hlim]
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with k hk2
  have hk_pos : (0 : ℝ) < k := by positivity
  have hrp : (k : ℝ) ^ (-β) * (k : ℝ) ^ (β - 1) = (k : ℝ)⁻¹ := by
    rw [← Real.rpow_add hk_pos, show -β + (β - 1) = -1 by ring, Real.rpow_neg_one]
  have hq_ne : qParam β k ≠ 0 := qParam_ne_zero hβ₁ (by omega)
  have hrp1_ne : (k : ℝ) ^ (-β) ≠ 0 := (Real.rpow_pos_of_pos hk_pos _).ne'
  have hrp2_ne : (k : ℝ) ^ (β - 1) ≠ 0 := (Real.rpow_pos_of_pos hk_pos _).ne'
  calc -((gammaParam β k / (k : ℝ) ^ (-β) * (qParam β k / (k : ℝ) ^ (β - 1))) *
        (qParam β (k - 1) / qParam β k))
      = -(gammaParam β k * qParam β (k - 1) / ((k : ℝ) ^ (-β) * (k : ℝ) ^ (β - 1))) := by
          congr 1; field_simp [hq_ne, hrp1_ne, hrp2_ne]
    _ = (k : ℝ) * gammaParam β k * (-qParam β (k - 1)) := by
          rw [hrp, div_inv_eq_mul]; ring

private lemma gamma_r_coeff_diff_le {β : ℝ} (hβ₁ : β < 1 / 2) {φ : ℝ → ℝ} {K j k : ℕ}
    {M_J M_r ε_r_tot ε_r : ℝ} (hM_J : 0 ≤ M_J) (hM_r : 0 < M_r)
    (hε_r_tot : 0 < ε_r_tot) (hε_r : ε_r = ε_r_tot / (3 * (M_r + 1)))
    (hk2 : 2 ≤ k) (hj1 : 1 ≤ j) (hjk : j ≤ k - 1)
    (hJ_nn : ∀ x ∈ Icc 0 1, 0 ≤ ∫ z in x..1, φ z / z)
    (hJ_ub : ∀ x ∈ Icc 0 1, ∫ z in x..1, φ z / z ≤ M_J)
    (hJ_lip : ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1,
      |(∫ z in x..1, φ z / z) - (∫ z in y..1, φ z / z)| ≤ M_J * |y - x|)
    (hγq_ub : (k : ℝ) * gammaParam β k * qParam β (k - 1) ≤ M_r)
    (hγq_close : |(k : ℝ) * gammaParam β k * (-qParam β (k - 1)) - (β - 1)| ≤
      ε_r_tot / (3 * (1 + M_J)))
    (hc4_mul : 3 * (M_r * M_J) ≤ ε_r_tot * (k : ℝ))
    (hrc : |⟪rSeq β φ K (k - 1), stdBasis j⟫_ℝ -
      (-qParam β (k - 1)) * (1 + ∫ z in ((j : ℝ) / ((k - 1 : ℕ) : ℝ))..1, φ z / z)| ≤
        ε_r * qParam β (k - 1)) :
    |gammaParam β k * ⟪rSeq β φ K (k - 1), stdBasis j⟫_ℝ -
      ((β - 1) / (k : ℝ)) * (1 + ∫ z in ((j : ℝ) / (k : ℝ))..1, φ z / z)| ≤
        ε_r_tot / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
    rw [cast_sub_one_real (by omega)]; linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk2]
  have hxj_mem : (j : ℝ) / (k : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hk_pos).mpr (by exact_mod_cast (by omega : j ≤ k))⟩
  have hxj1_mem : (j : ℝ) / ((k - 1 : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hkm1_pos).mpr (by exact_mod_cast hjk)⟩
  set Jk : ℝ := ∫ z in ((j : ℝ) / (k : ℝ))..1, φ z / z
  set Jkm1 : ℝ := ∫ z in ((j : ℝ) / ((k - 1 : ℕ) : ℝ))..1, φ z / z
  have hJ_diff : |Jkm1 - Jk| ≤ M_J / (k : ℝ) := by
    refine (hJ_lip _ hxj1_mem _ hxj_mem).trans (mul_le_mul_of_nonneg_left ?_ hM_J)
    have heq : (j : ℝ) / ((k - 1 : ℕ) : ℝ) - (j : ℝ) / (k : ℝ) =
        (j : ℝ) / (((k - 1 : ℕ) : ℝ) * (k : ℝ)) := by
      rw [cast_sub_one_real (by omega)]
      field_simp [hk_pos.ne', (show (k : ℝ) - 1 ≠ 0 by
        linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk2])]
      ring
    rw [abs_sub_comm, heq, abs_of_nonneg (by positivity), inv_eq_one_div,
      div_le_div_iff₀ (mul_pos hkm1_pos hk_pos) hk_pos]
    have hjk' : (j : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hjk
    nlinarith
  have hdiff_split : gammaParam β k * ⟪rSeq β φ K (k - 1), stdBasis j⟫_ℝ -
      ((β - 1) / (k : ℝ)) * (1 + Jk) =
      gammaParam β k * (⟪rSeq β φ K (k - 1), stdBasis j⟫_ℝ -
        (-qParam β (k - 1)) * (1 + Jkm1)) +
      gammaParam β k * (-qParam β (k - 1)) * (Jkm1 - Jk) +
      ((k : ℝ) * gammaParam β k * (-qParam β (k - 1)) - (β - 1)) *
        ((1 / (k : ℝ)) * (1 + Jk)) := by
    field_simp [hk_pos.ne']; ring
  have hγ_pos : 0 < gammaParam β k := gammaParam_pos hβ₁ hk2
  have hq_pos : 0 < qParam β (k - 1) := qParam_pos hβ₁ (by omega : 1 ≤ k - 1)
  have hp1 : |gammaParam β k * (⟪rSeq β φ K (k - 1), stdBasis j⟫_ℝ -
      (-qParam β (k - 1)) * (1 + Jkm1))| ≤ (ε_r_tot / 3) / (k : ℝ) := by
    rw [abs_mul, abs_of_pos hγ_pos]
    calc gammaParam β k * |⟪rSeq β φ K (k - 1), stdBasis j⟫_ℝ -
          (-qParam β (k - 1)) * (1 + Jkm1)|
        ≤ gammaParam β k * (ε_r * qParam β (k - 1)) :=
          mul_le_mul_of_nonneg_left hrc hγ_pos.le
      _ = ((k : ℝ) * gammaParam β k * qParam β (k - 1)) * ε_r / (k : ℝ) := by
          field_simp [hk_pos.ne']
      _ ≤ (M_r * ε_r) / (k : ℝ) := by
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hγq_ub ?_) hk_pos.le
          rw [hε_r]; positivity
      _ ≤ (ε_r_tot / 3) / (k : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hk_pos.le
          rw [hε_r, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  have hp2 : |gammaParam β k * (-qParam β (k - 1)) * (Jkm1 - Jk)| ≤
      (ε_r_tot / 3) / (k : ℝ) := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos hγ_pos, abs_of_pos hq_pos]
    calc gammaParam β k * qParam β (k - 1) * |Jkm1 - Jk|
        ≤ (gammaParam β k * qParam β (k - 1)) * (M_J / (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hJ_diff (by positivity)
      _ = ((k : ℝ) * gammaParam β k * qParam β (k - 1)) * M_J / (k : ℝ) ^ 2 := by
          field_simp [hk_pos.ne']
      _ ≤ (M_r * M_J) / (k : ℝ) ^ 2 := by gcongr
      _ = (M_r * M_J / (k : ℝ)) / (k : ℝ) := by ring
      _ ≤ (ε_r_tot / 3) / (k : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hk_pos.le
          rw [div_le_div_iff₀ hk_pos (by norm_num)]
          linarith
  have hp3 : |((k : ℝ) * gammaParam β k * (-qParam β (k - 1)) - (β - 1)) *
      ((1 / (k : ℝ)) * (1 + Jk))| ≤ (ε_r_tot / 3) / (k : ℝ) := by
    have hpos : 0 ≤ (1 / (k : ℝ)) * (1 + Jk) :=
      mul_nonneg (by positivity) (by linarith [hJ_nn _ hxj_mem])
    rw [abs_mul, abs_of_nonneg hpos]
    calc |(k : ℝ) * gammaParam β k * (-qParam β (k - 1)) - (β - 1)| *
          ((1 / (k : ℝ)) * (1 + Jk))
        ≤ (ε_r_tot / (3 * (1 + M_J))) * ((1 / (k : ℝ)) * (1 + M_J)) := by
          refine mul_le_mul hγq_close
            (mul_le_mul_of_nonneg_left (by linarith [hJ_ub _ hxj_mem]) (by positivity))
            hpos (by positivity)
      _ = (ε_r_tot / 3) / (k : ℝ) := by
          field_simp [hk_pos.ne', show 1 + M_J ≠ 0 by positivity]
  rw [hdiff_split]
  have htri1 := abs_add_le
    (gammaParam β k * (⟪rSeq β φ K (k - 1), stdBasis j⟫_ℝ -
      (-qParam β (k - 1)) * (1 + Jkm1)) +
      gammaParam β k * (-qParam β (k - 1)) * (Jkm1 - Jk))
    (((k : ℝ) * gammaParam β k * (-qParam β (k - 1)) - (β - 1)) *
      ((1 / (k : ℝ)) * (1 + Jk)))
  have htri2 := abs_add_le
    (gammaParam β k * (⟪rSeq β φ K (k - 1), stdBasis j⟫_ℝ -
      (-qParam β (k - 1)) * (1 + Jkm1)))
    (gammaParam β k * (-qParam β (k - 1)) * (Jkm1 - Jk))
  linarith [show (ε_r_tot / 3) / (k : ℝ) + (ε_r_tot / 3) / (k : ℝ) +
    (ε_r_tot / 3) / (k : ℝ) = ε_r_tot / (k : ℝ) by ring]

private lemma uniform_sum_inner_hVec_dSeq_tendsto_zero {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1 / 2)
    {φ : ℝ → ℝ} (hφ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) φ (Icc 0 1))
    (hφ_nonneg : ∀ x ∈ Icc 0 1, 0 ≤ φ x)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (hφ_zero : ∀ x ∈ Icc 0 δ, φ x = 0)
    {K : ℕ} (hK2 : 2 ≤ K)
    (hα : Tendsto (alphaSeq β φ K) atTop (𝓝 1))
    (hξ : Tendsto (xiSeq β φ K) atTop (𝓝 1))
    (hr_coeff : ∀ ε > 0, ∃ K₁ ≥ K, ∀ k ≥ K₁, ∀ n ≥ k,
      |⟪rSeq β φ K n, stdBasis k⟫_ℝ -
        (-qParam β n) * (1 + ∫ z in ((k : ℝ) / (n : ℝ))..1, φ z / z)| ≤
          ε * qParam β n) :
    ∀ ε > 0, ∃ N₁ ≥ K, ∀ k ≥ N₁, ∀ n > k,
      |(∑ i ∈ Finset.Icc (k + 1) (n - 1),
          ⟪hVec φ (alphaSeq β φ K i) i, dSeq β φ K k⟫_ℝ) -
        targetFunc β φ ((k : ℝ) / (n : ℝ))| ≤ ε := by
  obtain ⟨M₀, hM₀, _, _, hφ_bd, _, _⟩ := phi_bounds_and_lipschitz hφ_smooth
  obtain ⟨M_J, hM_J, hJ_nn, hJ_ub, hJ_lip, _⟩ :=
    upper_log_integral_lipschitz hφ_smooth hφ_nonneg hδ hφ_zero
  obtain ⟨B_g, _, L_g, hL_g, hg_props⟩ :=
    targetIntegrand_continuous_and_lipschitz β hφ_smooth hφ_nonneg hδ hφ_zero
  obtain ⟨C_in, hC_in, M_in, hM_in, h_unw_err, h_unw_bd⟩ :=
    innerUnwSum_sub_integral_le hφ_smooth hφ_nonneg hδ hφ_zero
  have hδ₀ : 0 < δ := hδ.1
  have h1b_pos : 0 < 1 - β := by linarith
  set K_wt : ℝ := |β - 1| * (1 + M_J) + M₀ + 1
  set M_r : ℝ := 2 * (1 - β)
  have hK_wt_pos : 0 < K_wt := by positivity
  have hM_r_pos : 0 < M_r := by positivity
  have hK_ge1 : 1 ≤ K_wt := by
    dsimp [K_wt]; linarith [mul_nonneg (abs_nonneg (β - 1)) (by linarith : 0 ≤ 1 + M_J), hM₀]
  intro ε hε
  set ε_in : ℝ := ε / (8 * K_wt)
  set η_α : ℝ := min 1 (min (ε_in / (2 * (M_in + 1))) (ε / (16 * (M₀ + 1) * (M_in + 1))))
  set ε_r_tot : ℝ := ε / (16 * (M_in + 1))
  set ε_r : ℝ := ε_r_tot / (3 * (M_r + 1))
  have hε_in_pos : 0 < ε_in := by positivity
  have hη_α_pos : 0 < η_α := by positivity
  have hε_r_tot_pos : 0 < ε_r_tot := by positivity
  have hε_r_pos : 0 < ε_r := by positivity
  obtain ⟨Nα, hNα⟩ := Metric.tendsto_atTop.mp hα η_α hη_α_pos
  obtain ⟨Nξ, hNξ⟩ := Metric.tendsto_atTop.mp hξ (ε / (16 * (M_in + 1))) (by positivity)
  obtain ⟨K₁, hK₁_ge, hK₁⟩ := hr_coeff ε_r hε_r_pos
  have hγq_lim := tendsto_nat_mul_gammaParam_mul_neg_qParam hβ₁
  obtain ⟨Nγq, hNγq⟩ := Metric.tendsto_atTop.mp hγq_lim
    (min (1 - β) (ε_r_tot / (3 * (1 + M_J)))) (by positivity)
  set N_c1 : ℕ := Nat.ceil (2 * (C_in + 1) / ε_in) + 2
  set N_c2 : ℕ := Nat.ceil (4 * (L_g + B_g + 1) / ε) + 2
  set N_c3 : ℕ := Nat.ceil ((K₁ : ℝ) / δ) + 2
  set N_c4 : ℕ := Nat.ceil (3 * (M_r * M_J + 1) / ε_r_tot) + 2
  set N₁ : ℕ := max (max K (max Nα Nξ)) (max Nγq (max (max N_c1 N_c2) (max N_c3 N_c4)))
  refine ⟨N₁, le_trans (le_max_left _ _) (le_max_left _ _), fun k hk n hkn ↦ ?_⟩
  have hk_ge_K : K ≤ k := le_trans (le_max_left _ _) ((le_max_left _ _).trans hk)
  have hk2 : 2 ≤ k := hK2.trans hk_ge_K
  have hk_pos : (0 : ℝ) < k := by positivity
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hNα_k : ∀ i ≥ k, |alphaSeq β φ K i - 1| ≤ η_α := fun i hi ↦ by
    have h := hNα i (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
      ((le_max_left _ _).trans hk) |>.trans hi)
    rw [Real.dist_eq] at h; exact h.le
  have hη_in : η_α * M_in ≤ ε_in / 2 := by
    have hle : η_α ≤ ε_in / (2 * (M_in + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    calc η_α * M_in ≤ (ε_in / (2 * (M_in + 1))) * M_in := mul_le_mul_of_nonneg_right hle hM_in
      _ ≤ (ε_in / (2 * (M_in + 1))) * (M_in + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ε_in / 2 := by field_simp [show M_in + 1 ≠ 0 by positivity]
  have hC_in_le : C_in * (k : ℝ)⁻¹ ≤ ε_in / 2 := by
    have hgt : 2 * (C_in + 1) / ε_in < (k : ℝ) := lt_of_ceil_add_two_le
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        ((le_max_right _ _).trans hk))))
    have hmul : 2 * C_in ≤ ε_in * (k : ℝ) := by
      have := (div_lt_iff₀ hε_in_pos).mp hgt; linarith
    rw [inv_eq_one_div, mul_one_div, div_le_div_iff₀ hk_pos (by norm_num)]
    linarith
  set a : ℝ := (k : ℝ) / (n : ℝ)
  have ha_mem : a ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast hkn.le)⟩
  let I_a : ℝ → ℝ := fun x ↦ ∫ z in (a * x)..x, φ z / z
  have hin_err : ∀ j ∈ Finset.Icc 1 k,
      |innerWeightedSum (alphaSeq β φ K) φ j k n - I_a ((j : ℝ) / (k : ℝ))| ≤ ε_in := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have h1 := innerWeightedSum_sub_unw_le hφ_nonneg (alphaSeq β φ K) n hj.2
      fun i hi ↦ hNα_k i (by omega)
    have h2 := h_unw_bd hj.1 hj.2 hkn
    have h3 := h_unw_err hj.1 hj.2 hkn
    have htri := abs_add_le
      (innerWeightedSum (alphaSeq β φ K) φ j k n - innerUnwSum φ j k n)
      (innerUnwSum φ j k n - I_a ((j : ℝ) / (k : ℝ)))
    have hm : η_α * innerUnwSum φ j k n ≤ η_α * M_in :=
      mul_le_mul_of_nonneg_left h2.2 hη_α_pos.le
    calc |innerWeightedSum (alphaSeq β φ K) φ j k n - I_a ((j : ℝ) / (k : ℝ))|
        ≤ |innerWeightedSum (alphaSeq β φ K) φ j k n - innerUnwSum φ j k n| +
            |innerUnwSum φ j k n - I_a ((j : ℝ) / (k : ℝ))| := by
          rwa [sub_add_sub_cancel] at htri
      _ ≤ η_α * M_in + C_in * (k : ℝ)⁻¹ := by linarith
      _ ≤ ε_in / 2 + ε_in / 2 := add_le_add hη_in hC_in_le
      _ = ε_in := add_halves ε_in
  have hin_bd : ∀ j ∈ Finset.Icc 1 k,
      |innerWeightedSum (alphaSeq β φ K) φ j k n| ≤ 2 * M_in := fun j hj ↦ by
    rw [Finset.mem_Icc] at hj
    have h1 := innerWeightedSum_sub_unw_le hφ_nonneg (alphaSeq β φ K) n hj.2
      fun i hi ↦ hNα_k i (by omega)
    have h2 := h_unw_bd hj.1 hj.2 hkn
    have hη1 : η_α ≤ 1 := min_le_left _ _
    have htri := abs_add_le
      (innerWeightedSum (alphaSeq β φ K) φ j k n - innerUnwSum φ j k n)
      (innerUnwSum φ j k n)
    rw [sub_add_cancel, abs_of_nonneg h2.1] at htri
    nlinarith
  have hT3 : |xiSeq β φ K k * innerWeightedSum (alphaSeq β φ K) φ k k n -
      ∫ x in a..1, φ x / x| ≤ ε / 4 := by
    have hξ_k : |xiSeq β φ K k - 1| ≤ ε / (16 * (M_in + 1)) := by
      have h := hNξ k (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        ((le_max_left _ _).trans hk)))
      rw [Real.dist_eq] at h; exact h.le
    have hk_mem : k ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    have hIa1 : I_a ((k : ℝ) / (k : ℝ)) = ∫ x in a..1, φ x / x := by
      dsimp [I_a]; rw [div_self hk_pos.ne', mul_one]
    rw [show xiSeq β φ K k * innerWeightedSum (alphaSeq β φ K) φ k k n - ∫ x in a..1, φ x / x =
        (xiSeq β φ K k - 1) * innerWeightedSum (alphaSeq β φ K) φ k k n +
          (innerWeightedSum (alphaSeq β φ K) φ k k n - I_a ((k : ℝ) / (k : ℝ))) by
      rw [hIa1]; ring]
    have htri := abs_add_le
      ((xiSeq β φ K k - 1) * innerWeightedSum (alphaSeq β φ K) φ k k n)
      (innerWeightedSum (alphaSeq β φ K) φ k k n - I_a ((k : ℝ) / (k : ℝ)))
    rw [abs_mul] at htri
    have ht1 : |xiSeq β φ K k - 1| * |innerWeightedSum (alphaSeq β φ K) φ k k n| ≤ ε / 8 := by
      calc |xiSeq β φ K k - 1| * |innerWeightedSum (alphaSeq β φ K) φ k k n|
          ≤ (ε / (16 * (M_in + 1))) * (2 * M_in) :=
            mul_le_mul hξ_k (hin_bd k hk_mem) (abs_nonneg _) (by positivity)
        _ ≤ (ε / (16 * (M_in + 1))) * (2 * (M_in + 1)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = ε / 8 := by field_simp [show M_in + 1 ≠ 0 by positivity]; ring
    have ht2 : |innerWeightedSum (alphaSeq β φ K) φ k k n - I_a ((k : ℝ) / (k : ℝ))| ≤
        ε / 8 := by
      refine (hin_err k hk_mem).trans ?_
      dsimp [ε_in]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  set R₂ : ℝ := (1 / (k : ℝ)) *
    ∑ j ∈ Finset.Icc 1 (k - 1), φ ((j : ℝ) / (k : ℝ)) * I_a ((j : ℝ) / (k : ℝ))
  have hT2 : |(∑ j ∈ Finset.Icc 1 (k - 1),
      (alphaSeq β φ K k / (k : ℝ)) * φ ((j : ℝ) / (k : ℝ)) *
        innerWeightedSum (alphaSeq β φ K) φ j k n) - R₂| ≤ ε / 4 := by
    have hrew : (∑ j ∈ Finset.Icc 1 (k - 1),
        (alphaSeq β φ K k / (k : ℝ)) * φ ((j : ℝ) / (k : ℝ)) *
          innerWeightedSum (alphaSeq β φ K) φ j k n) - R₂ =
        ∑ j ∈ Finset.Icc 1 (k - 1), (1 / (k : ℝ)) *
          ((alphaSeq β φ K k - 1) * φ ((j : ℝ) / (k : ℝ)) *
            innerWeightedSum (alphaSeq β φ K) φ j k n +
            φ ((j : ℝ) / (k : ℝ)) *
              (innerWeightedSum (alphaSeq β φ K) φ j k n - I_a ((j : ℝ) / (k : ℝ)))) := by
      dsimp [R₂]; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrew]
    have hterm_le : ∀ j ∈ Finset.Icc 1 (k - 1),
        |(1 / (k : ℝ)) * ((alphaSeq β φ K k - 1) * φ ((j : ℝ) / (k : ℝ)) *
            innerWeightedSum (alphaSeq β φ K) φ j k n +
          φ ((j : ℝ) / (k : ℝ)) *
            (innerWeightedSum (alphaSeq β φ K) φ j k n - I_a ((j : ℝ) / (k : ℝ))))| ≤
        (1 / (k : ℝ)) * (ε / 4) := fun j hj ↦ by
      rw [Finset.mem_Icc] at hj
      have hj_mem : j ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hj.1, by omega⟩
      have hxj_mem : (j : ℝ) / (k : ℝ) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hk_pos).mpr (by exact_mod_cast (by omega : j ≤ k))⟩
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hk_pos)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have htri := abs_add_le
        ((alphaSeq β φ K k - 1) * φ ((j : ℝ) / (k : ℝ)) *
          innerWeightedSum (alphaSeq β φ K) φ j k n)
        (φ ((j : ℝ) / (k : ℝ)) *
          (innerWeightedSum (alphaSeq β φ K) φ j k n - I_a ((j : ℝ) / (k : ℝ))))
      rw [abs_mul, abs_mul, abs_mul] at htri
      have hα_le : |alphaSeq β φ K k - 1| ≤ ε / (16 * (M₀ + 1) * (M_in + 1)) :=
        (hNα_k k le_rfl).trans ((min_le_right _ _).trans (min_le_right _ _))
      have ht1 : |alphaSeq β φ K k - 1| * |φ ((j : ℝ) / (k : ℝ))| *
          |innerWeightedSum (alphaSeq β φ K) φ j k n| ≤ ε / 8 := by
        calc |alphaSeq β φ K k - 1| * |φ ((j : ℝ) / (k : ℝ))| *
              |innerWeightedSum (alphaSeq β φ K) φ j k n|
            ≤ (ε / (16 * (M₀ + 1) * (M_in + 1))) * M₀ * (2 * M_in) :=
              mul_le_mul (mul_le_mul hα_le (hφ_bd _ hxj_mem) (abs_nonneg _) (by positivity))
                (hin_bd j hj_mem) (abs_nonneg _) (by positivity)
          _ ≤ (ε / (16 * (M₀ + 1) * (M_in + 1))) * (M₀ + 1) * (2 * (M_in + 1)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
                (by linarith) (by positivity) (by positivity)
          _ = ε / 8 := by
              field_simp [show M₀ + 1 ≠ 0 by positivity, show M_in + 1 ≠ 0 by positivity]
              ring
      have ht2 : |φ ((j : ℝ) / (k : ℝ))| *
          |innerWeightedSum (alphaSeq β φ K) φ j k n - I_a ((j : ℝ) / (k : ℝ))| ≤ ε / 8 := by
        calc |φ ((j : ℝ) / (k : ℝ))| *
              |innerWeightedSum (alphaSeq β φ K) φ j k n - I_a ((j : ℝ) / (k : ℝ))|
            ≤ M₀ * ε_in := mul_le_mul (hφ_bd _ hxj_mem) (hin_err j hj_mem) (abs_nonneg _) hM₀
          _ ≤ K_wt * ε_in := by
              refine mul_le_mul_of_nonneg_right ?_ hε_in_pos.le
              have hnn : 0 ≤ |β - 1| * (1 + M_J) := by positivity
              dsimp [K_wt]; linarith
          _ = ε / 8 := by dsimp [ε_in]; field_simp [hK_wt_pos.ne']
      linarith
    calc _ ≤ ∑ _j ∈ Finset.Icc 1 (k - 1), (1 / (k : ℝ)) * (ε / 4) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_le)
      _ = ((k - 1 : ℕ) : ℝ) * ((1 / (k : ℝ)) * (ε / 4)) := by
          rw [Finset.sum_const, Nat.card_Icc, show k - 1 + 1 - 1 = k - 1 by omega, nsmul_eq_mul]
      _ ≤ (k : ℝ) * ((1 / (k : ℝ)) * (ε / 4)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast Nat.sub_le k 1
      _ = ε / 4 := by field_simp [hk_pos.ne']
  set R₁ : ℝ := (1 / (k : ℝ)) * ∑ j ∈ Finset.Icc 1 (k - 1),
    ((β - 1) + (β - 1) * (∫ z in ((j : ℝ) / (k : ℝ))..1, φ z / z)) *
      I_a ((j : ℝ) / (k : ℝ))
  have hT1 : |(∑ j ∈ Finset.Icc 1 (k - 1),
      gammaParam β k * ⟪rSeq β φ K (k - 1), stdBasis j⟫_ℝ *
        innerWeightedSum (alphaSeq β φ K) φ j k n) - R₁| ≤ ε / 4 := by
    have hγq_k := hNγq k (le_trans (le_max_left _ _) ((le_max_right _ _).trans hk))
    rw [Real.dist_eq] at hγq_k
    have hγq_ub : (k : ℝ) * gammaParam β k * qParam β (k - 1) ≤ M_r := by
      have hlt : -((k : ℝ) * gammaParam β k * qParam β (k - 1)) - (β - 1) > -(1 - β) := by
        have := (abs_lt.mp hγq_k).1
        linarith [show (k : ℝ) * gammaParam β k * (-qParam β (k - 1)) =
          -((k : ℝ) * gammaParam β k * qParam β (k - 1)) by ring,
          min_le_left (1 - β) (ε_r_tot / (3 * (1 + M_J)))]
      dsimp [M_r]; linarith
    have hγq_close : |(k : ℝ) * gammaParam β k * (-qParam β (k - 1)) - (β - 1)| ≤
        ε_r_tot / (3 * (1 + M_J)) := hγq_k.le.trans (min_le_right _ _)
    have hk_c3 : Nat.ceil ((K₁ : ℝ) / δ) + 2 ≤ k :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        ((le_max_right _ _).trans hk)))
    have hk_c4 : Nat.ceil (3 * (M_r * M_J + 1) / ε_r_tot) + 2 ≤ k :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        ((le_max_right _ _).trans hk)))
    have hc4_mul : 3 * (M_r * M_J) ≤ ε_r_tot * (k : ℝ) := by
      have := (div_lt_iff₀ hε_r_tot_pos).mp (lt_of_ceil_add_two_le hk_c4); linarith
    have hrew : (∑ j ∈ Finset.Icc 1 (k - 1),
        gammaParam β k * ⟪rSeq β φ K (k - 1), stdBasis j⟫_ℝ *
          innerWeightedSum (alphaSeq β φ K) φ j k n) - R₁ =
        (∑ j ∈ Finset.Icc 1 (k - 1),
          (gammaParam β k * ⟪rSeq β φ K (k - 1), stdBasis j⟫_ℝ -
            ((β - 1) / (k : ℝ)) * (1 + ∫ z in ((j : ℝ) / (k : ℝ))..1, φ z / z)) *
            innerWeightedSum (alphaSeq β φ K) φ j k n) +
        (∑ j ∈ Finset.Icc 1 (k - 1),
          ((β - 1) / (k : ℝ)) * (1 + ∫ z in ((j : ℝ) / (k : ℝ))..1, φ z / z) *
            (innerWeightedSum (alphaSeq β φ K) φ j k n - I_a ((j : ℝ) / (k : ℝ)))) := by
      dsimp [R₁]; rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hrew]
    have hA1 : |∑ j ∈ Finset.Icc 1 (k - 1),
        (gammaParam β k * ⟪rSeq β φ K (k - 1), stdBasis j⟫_ℝ -
          ((β - 1) / (k : ℝ)) * (1 + ∫ z in ((j : ℝ) / (k : ℝ))..1, φ z / z)) *
          innerWeightedSum (alphaSeq β φ K) φ j k n| ≤ ε / 8 := by
      have hterm1 : ∀ j ∈ Finset.Icc 1 (k - 1),
          |(gammaParam β k * ⟪rSeq β φ K (k - 1), stdBasis j⟫_ℝ -
            ((β - 1) / (k : ℝ)) * (1 + ∫ z in ((j : ℝ) / (k : ℝ))..1, φ z / z)) *
            innerWeightedSum (alphaSeq β φ K) φ j k n| ≤
          (1 / (k : ℝ)) * (ε / 8) := fun j hj ↦ by
        rw [Finset.mem_Icc] at hj
        rcases le_or_gt ((j : ℝ) / (k : ℝ)) δ with hle | hgt
        · rw [innerWeightedSum_eq_zero_of_le_delta hφ_zero _ (by omega) hle, mul_zero, abs_zero]
          positivity
        · have hj_mem : j ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hj.1, by omega⟩
          have hK1_lt_j : (K₁ : ℝ) < (j : ℝ) := by
            have := (div_lt_iff₀ hδ₀).mp (lt_of_ceil_add_two_le hk_c3)
            have := (lt_div_iff₀ hk_pos).mp hgt
            linarith
          have hj_ge_K1 : K₁ ≤ j := Nat.le_of_lt (by exact_mod_cast hK1_lt_j)
          have hcoef := gamma_r_coeff_diff_le hβ₁ hM_J hM_r_pos hε_r_tot_pos rfl hk2 hj.1 hj.2
            hJ_nn hJ_ub hJ_lip hγq_ub hγq_close hc4_mul (hK₁ j hj_ge_K1 (k - 1) hj.2)
          rw [abs_mul]
          calc |gammaParam β k * ⟪rSeq β φ K (k - 1), stdBasis j⟫_ℝ -
                ((β - 1) / (k : ℝ)) * (1 + ∫ z in ((j : ℝ) / (k : ℝ))..1, φ z / z)| *
                |innerWeightedSum (alphaSeq β φ K) φ j k n|
              ≤ (ε_r_tot / (k : ℝ)) * (2 * M_in) :=
                mul_le_mul hcoef (hin_bd j hj_mem) (abs_nonneg _) (by positivity)
            _ ≤ (ε_r_tot / (k : ℝ)) * (2 * (M_in + 1)) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = (1 / (k : ℝ)) * (ε / 8) := by
                dsimp [ε_r_tot]
                field_simp [hk_pos.ne', show M_in + 1 ≠ 0 by positivity]; ring
      calc _ ≤ ∑ _j ∈ Finset.Icc 1 (k - 1), (1 / (k : ℝ)) * (ε / 8) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm1)
        _ = ((k - 1 : ℕ) : ℝ) * ((1 / (k : ℝ)) * (ε / 8)) := by
            rw [Finset.sum_const, Nat.card_Icc, show k - 1 + 1 - 1 = k - 1 by omega, nsmul_eq_mul]
        _ ≤ (k : ℝ) * ((1 / (k : ℝ)) * (ε / 8)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le k 1) (by positivity)
        _ = ε / 8 := by field_simp [hk_pos.ne']
    have hA2 : |∑ j ∈ Finset.Icc 1 (k - 1),
        ((β - 1) / (k : ℝ)) * (1 + ∫ z in ((j : ℝ) / (k : ℝ))..1, φ z / z) *
          (innerWeightedSum (alphaSeq β φ K) φ j k n - I_a ((j : ℝ) / (k : ℝ)))| ≤ ε / 8 := by
      have hterm2 : ∀ j ∈ Finset.Icc 1 (k - 1),
          |((β - 1) / (k : ℝ)) * (1 + ∫ z in ((j : ℝ) / (k : ℝ))..1, φ z / z) *
            (innerWeightedSum (alphaSeq β φ K) φ j k n - I_a ((j : ℝ) / (k : ℝ)))| ≤
          (1 / (k : ℝ)) * (ε / 8) := fun j hj ↦ by
        rw [Finset.mem_Icc] at hj
        have hj_mem : j ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hj.1, by omega⟩
        have hxj_mem : (j : ℝ) / (k : ℝ) ∈ Icc (0 : ℝ) 1 :=
          ⟨by positivity, (div_le_one hk_pos).mpr (by exact_mod_cast (by omega : j ≤ k))⟩
        have hpos : 0 ≤ 1 + ∫ z in ((j : ℝ) / (k : ℝ))..1, φ z / z := by
          linarith [hJ_nn _ hxj_mem]
        rw [abs_mul, abs_mul, abs_div, abs_of_pos hk_pos, abs_of_nonneg hpos]
        calc (|β - 1| / (k : ℝ)) * (1 + ∫ z in ((j : ℝ) / (k : ℝ))..1, φ z / z) *
              |innerWeightedSum (alphaSeq β φ K) φ j k n - I_a ((j : ℝ) / (k : ℝ))|
            ≤ (|β - 1| / (k : ℝ)) * (1 + M_J) * ε_in := by
              gcongr
              · exact hJ_ub _ hxj_mem
              · exact hin_err j hj_mem
          _ = (1 / (k : ℝ)) * ((|β - 1| * (1 + M_J)) * ε_in) := by ring
          _ ≤ (1 / (k : ℝ)) * (K_wt * ε_in) := by
              gcongr; dsimp [K_wt]; linarith
          _ = (1 / (k : ℝ)) * (ε / 8) := by
              dsimp [ε_in]; field_simp [hK_wt_pos.ne']
      calc _ ≤ ∑ _j ∈ Finset.Icc 1 (k - 1), (1 / (k : ℝ)) * (ε / 8) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm2)
        _ = ((k - 1 : ℕ) : ℝ) * ((1 / (k : ℝ)) * (ε / 8)) := by
            rw [Finset.sum_const, Nat.card_Icc, show k - 1 + 1 - 1 = k - 1 by omega, nsmul_eq_mul]
        _ ≤ (k : ℝ) * ((1 / (k : ℝ)) * (ε / 8)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le k 1) (by positivity)
        _ = ε / 8 := by field_simp [hk_pos.ne']
    linarith [abs_add_le
      (∑ j ∈ Finset.Icc 1 (k - 1),
        (gammaParam β k * ⟪rSeq β φ K (k - 1), stdBasis j⟫_ℝ -
          ((β - 1) / (k : ℝ)) * (1 + ∫ z in ((j : ℝ) / (k : ℝ))..1, φ z / z)) *
          innerWeightedSum (alphaSeq β φ K) φ j k n)
      (∑ j ∈ Finset.Icc 1 (k - 1),
        ((β - 1) / (k : ℝ)) * (1 + ∫ z in ((j : ℝ) / (k : ℝ))..1, φ z / z) *
          (innerWeightedSum (alphaSeq β φ K) φ j k n - I_a ((j : ℝ) / (k : ℝ))))]
  have hRiem : |R₁ + R₂ - ∫ x in (0 : ℝ)..1, targetIntegrand β φ a x| ≤ ε / 4 := by
    have hsum_comb : R₁ + R₂ =
        (1 / (k : ℝ)) * ∑ j ∈ Finset.Icc 1 (k - 1), targetIntegrand β φ a ((j : ℝ) / (k : ℝ)) := by
      dsimp [R₁, R₂, targetIntegrand, I_a]
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    obtain ⟨hcont_g, hbd_g, hlip_g⟩ := hg_props ha_mem
    have hr := riemann_sum_Icc_pred_sub_integral_le hcont_g hL_g hbd_g hlip_g hk2
    rw [← hsum_comb] at hr
    have hk_c2 : Nat.ceil (4 * (L_g + B_g + 1) / ε) + 2 ≤ k :=
      le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
        ((le_max_right _ _).trans hk)))
    have hgt := lt_of_ceil_add_two_le hk_c2
    have hmul : 4 * (L_g + B_g) ≤ ε * (k : ℝ) := by
      have := (div_lt_iff₀ hε).mp hgt; linarith
    refine hr.trans ?_
    rw [div_le_div_iff₀ hk_pos (by norm_num)]
    linarith
  rw [sum_inner_hVec_dSeq_split β φ hK2 hk_ge_K]
  dsimp only [targetFunc]
  set S₁ := ∑ j ∈ Finset.Icc 1 (k - 1), gammaParam β k * ⟪rSeq β φ K (k - 1), stdBasis j⟫_ℝ *
    innerWeightedSum (alphaSeq β φ K) φ j k n
  set S₂ := ∑ j ∈ Finset.Icc 1 (k - 1), (alphaSeq β φ K k / (k : ℝ)) * φ ((j : ℝ) / (k : ℝ)) *
    innerWeightedSum (alphaSeq β φ K) φ j k n
  set S₃ := xiSeq β φ K k * innerWeightedSum (alphaSeq β φ K) φ k k n
  rw [show S₁ + S₂ + S₃ - ((∫ x in (0 : ℝ)..1, targetIntegrand β φ a x) + ∫ x in a..1, φ x / x) =
      (S₁ - R₁) + (S₂ - R₂) + (R₁ + R₂ - ∫ x in (0 : ℝ)..1, targetIntegrand β φ a x) +
        (S₃ - ∫ x in a..1, φ x / x) by ring]
  have htri1 := abs_add_le
    ((S₁ - R₁) + (S₂ - R₂) + (R₁ + R₂ - ∫ x in (0 : ℝ)..1, targetIntegrand β φ a x))
    (S₃ - ∫ x in a..1, φ x / x)
  have htri2 := abs_add_le ((S₁ - R₁) + (S₂ - R₂))
    (R₁ + R₂ - ∫ x in (0 : ℝ)..1, targetIntegrand β φ a x)
  have htri3 := abs_add_le (S₁ - R₁) (S₂ - R₂)
  linarith

/-! ### 5. Main Inner-Product Bounds for `k < n` and `dTilde` -/

/-- Inner-product bounds `<r_{n-1}, d_k> < q_n` for `n > k ≥ N₀` and
`<r_{n-1}, d̃_N> < q_n` for all `ε ∈ (0, ε₀)` and `n > N` (`matching-pursuit.tex:939–1045`). -/
theorem inner_rSeq_dSeq_lt_and_dTilde {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1 / 2) {φ : ℝ → ℝ}
    (hφ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) φ (Icc 0 1))
    (hφ_nonneg : ∀ x ∈ Icc 0 1, 0 ≤ φ x)
    (hφ_vanish : ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Icc 0 δ, φ x = 0)
    (hφ_eq1 : (∫ x in (0 : ℝ)..1, φ x * (1 + ∫ z in x..1, φ z / z)) = β / (1 - 2 * β))
    (hφ_ineq2 : sSup ((fun a : ℝ ↦
      |(∫ x in (0 : ℝ)..1,
          ((β - 1) + (β - 1) * (∫ z in x..1, φ z / z) + φ x) *
            (∫ z in (a * x)..x, φ z / z)) +
        ∫ x in a..1, φ x / x|) '' Icc 0 1) < 1)
    {K : ℕ} (hK2 : 2 ≤ K) (hcond : ∀ n ≥ K, stepConditions β φ K n)
    (hα_nonneg : ∀ n ≥ K, 0 ≤ alphaSeq β φ K n)
    (hξ : Tendsto (xiSeq β φ K) atTop (𝓝 1)) :
    ∃ N₀ ≥ K,
      (∀ k ≥ N₀, ∀ n > k, |⟪rSeq β φ K (n - 1), dSeq β φ K k⟫_ℝ| < qParam β n) ∧
      ∀ N ≥ N₀, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧
        ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ n > N,
          |⟪rSeq β φ K (n - 1), dTilde β φ K N ε⟫_ℝ| < qParam β n := by
  obtain ⟨δ, hδ, hφ_zero⟩ := hφ_vanish
  obtain ⟨hα, _, hr_coeff⟩ :=
    bar_alpha_lemma hβ₀ hβ₁ hφ_smooth hφ_nonneg ⟨δ, hδ, hφ_zero⟩ hφ_eq1 hK2 hcond hα_nonneg hξ
  obtain ⟨θ₂, hθ₂, htarget_le⟩ :=
    targetFunc_bddAbove_and_theta hφ_smooth hφ_nonneg hδ hφ_zero hφ_ineq2
  set θ₁ : ℝ := (θ₂ + 1) / 2
  set θ' : ℝ := (θ₁ + 1) / 2
  have hθ₁_gt : θ₂ < θ₁ := by dsimp [θ₁]; linarith [hθ₂.2]
  have hθ₁_pos : 0 < θ₁ := by dsimp [θ₁]; linarith [hθ₂.1]
  have hθ₁_lt1 : θ₁ < 1 := by dsimp [θ₁]; linarith [hθ₂.2]
  have hθ'_pos : 0 < θ' := by dsimp [θ']; linarith
  have hθ'_lt1 : θ' < 1 := by dsimp [θ']; linarith
  have hθ_gap : 0 < θ₁ - θ₂ := sub_pos.mpr hθ₁_gt
  obtain ⟨N₁, hN₁_ge, hN₁⟩ :=
    uniform_sum_inner_hVec_dSeq_tendsto_zero hβ₀ hβ₁ hφ_smooth hφ_nonneg hδ hφ_zero hK2
      hα hξ hr_coeff (θ₁ - θ₂) hθ_gap
  have hq_ratio : Tendsto (fun n : ℕ ↦ qParam β (n - 1) / qParam β n) atTop (𝓝 1) := by
    have h := ((qParam_prev_div_sub_one_isBigO hβ₁).trans_tendsto
      ((tendsto_rpow_neg_atTop zero_lt_one).comp tendsto_natCast_atTop_atTop)).add
      (tendsto_const_nhds (x := (1 : ℝ)))
    rw [zero_add] at h
    exact h.congr fun n ↦ sub_add_cancel (qParam β (n - 1) / qParam β n) 1
  set Q_max : ℝ := θ' / θ₁
  have hQ_gt1 : 1 < Q_max := (one_lt_div hθ₁_pos).mpr (by dsimp [θ']; linarith)
  have hQ_pos : 0 < Q_max := by positivity
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hq_ratio (Q_max - 1) (sub_pos.mpr hQ_gt1)
  set N₀ : ℕ := max N₁ N₂
  have hsum_bound : ∀ k ≥ N₀, ∀ n > k,
      |∑ i ∈ Finset.Icc (k + 1) (n - 1), ⟪hVec φ (alphaSeq β φ K i) i, dSeq β φ K k⟫_ℝ| ≤ θ₁ := by
    intro k hk n hkn
    have hk_N1 : N₁ ≤ k := (le_max_left N₁ N₂).trans hk
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have ha_mem : (k : ℝ) / (n : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast hkn.le)⟩
    have h1 := hN₁ k hk_N1 n hkn
    have h2 := htarget_le ((k : ℝ) / (n : ℝ)) ha_mem
    have htri := abs_add_le
      ((∑ i ∈ Finset.Icc (k + 1) (n - 1), ⟪hVec φ (alphaSeq β φ K i) i, dSeq β φ K k⟫_ℝ) -
        targetFunc β φ ((k : ℝ) / (n : ℝ)))
      (targetFunc β φ ((k : ℝ) / (n : ℝ)))
    rw [sub_add_cancel] at htri
    linarith
  have hq_ratio_le : ∀ n ≥ N₀ + 1, qParam β (n - 1) / qParam β n ≤ Q_max := fun n hn ↦ by
    have hn_N2 : N₂ ≤ n := (le_max_right N₁ N₂).trans (by omega)
    have h := hN₂ n hn_N2
    rw [Real.dist_eq, abs_lt] at h
    linarith
  refine ⟨N₀, hN₁_ge.trans (le_max_left N₁ N₂), fun k hk n hkn ↦ ?_, fun N hN ↦ ?_⟩
  · have hk_ge_K : K ≤ k := hN₁_ge.trans ((le_max_left N₁ N₂).trans hk)
    have hqn_pos : 0 < qParam β n := qParam_pos hβ₁ (by omega : 1 ≤ n)
    have hqn1_pos : 0 < qParam β (n - 1) := qParam_pos hβ₁ (by omega : 1 ≤ n - 1)
    rw [inner_rSeq_dSeq_of_lt hβ₁ hK2 hk_ge_K hkn (hcond k hk_ge_K), abs_mul, abs_neg,
      abs_of_pos hqn1_pos]
    calc qParam β (n - 1) *
          |∑ i ∈ Finset.Icc (k + 1) (n - 1), ⟪hVec φ (alphaSeq β φ K i) i, dSeq β φ K k⟫_ℝ|
        ≤ (Q_max * qParam β n) * θ₁ := by
          refine mul_le_mul ?_ (hsum_bound k hk n hkn) (abs_nonneg _) (by positivity)
          exact (div_le_iff₀ hqn_pos).mp (hq_ratio_le n (by omega))
      _ = θ' * qParam β n := by dsimp [Q_max]; field_simp [hθ₁_pos.ne']
      _ < 1 * qParam β n := mul_lt_mul_of_pos_right hθ'_lt1 hqn_pos
      _ = qParam β n := one_mul _
  · have hN_ge_K : K ≤ N := hN₁_ge.trans ((le_max_left N₁ N₂).trans hN)
    have hcondN := hcond N hN_ge_K
    have hrN_pos : 0 < ‖rSeq β φ K N‖ := by
      rw [(stepConditions_iff.mp hcondN).1]; exact Real.rpow_pos_of_pos (by positivity) _
    have hqN_pos : 0 < qParam β N := qParam_pos hβ₁ (by omega : 1 ≤ N)
    set I_N : ℕ := Nat.ceil ((N : ℝ) / δ) + 2
    set M_N : ℝ := (1 / ‖rSeq β φ K N‖) *
      ∑ i ∈ Finset.Icc (N + 1) I_N, |⟪hVec φ (alphaSeq β φ K i) i, rSeq β φ K N⟫_ℝ|
    have hM_N_nn : 0 ≤ M_N := by
      dsimp [M_N]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hvanish_rN : ∀ i ≥ I_N, ⟪hVec φ (alphaSeq β φ K i) i, rSeq β φ K N⟫_ℝ = 0 := by
      intro i hi
      have hi_gt : (N : ℝ) / δ < (i : ℝ) := lt_of_ceil_add_two_le hi
      have hi_pos : (0 : ℝ) < i := by exact_mod_cast (by omega : 0 < i)
      have hN_le_δi : (N : ℝ) / (i : ℝ) ≤ δ := by
        rw [div_le_iff₀ hi_pos]
        have := (div_lt_iff₀ hδ.1).mp hi_gt
        linarith
      have hN_lt_i : N < i := by
        have h1 : (N : ℝ) < (i : ℝ) * δ := (div_lt_iff₀ hδ.1).mp hi_gt
        have h2 : (i : ℝ) * δ ≤ (i : ℝ) := mul_le_of_le_one_right (by positivity) hδ.2.le
        exact_mod_cast h1.trans_le h2
      rw [inner_hVec_of_orth_ge (k := N + 1) (by omega) fun j hj ↦
        components_of_r_gt β φ (by omega) (by omega) (by omega)]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have hj_le_N : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hj.2
      have hji : (j : ℝ) / (i : ℝ) ∈ Icc (0 : ℝ) δ :=
        ⟨by positivity, (div_le_div_of_nonneg_right hj_le_N hi_pos.le).trans hN_le_δi⟩
      rw [hφ_zero _ hji, mul_zero, zero_mul]
    set C_err : ℝ := Q_max * (M_N + ‖rSeq β φ K N‖ / qParam β N)
    set ε₀ : ℝ := min 1 ((1 - θ') / (2 * C_err + 1))
    have hC_err_pos : 0 < C_err := by
      dsimp [C_err]
      have : 0 < ‖rSeq β φ K N‖ / qParam β N := div_pos hrN_pos hqN_pos
      positivity
    have hε₀_pos : 0 < ε₀ :=
      lt_min zero_lt_one (div_pos (sub_pos.mpr hθ'_lt1) (by positivity))
    refine ⟨ε₀, hε₀_pos, min_le_left _ _, fun ε hε n hNn ↦ ?_⟩
    have hqn_pos : 0 < qParam β n := qParam_pos hβ₁ (by omega : 1 ≤ n)
    have hqn1_pos : 0 < qParam β (n - 1) := qParam_pos hβ₁ (by omega : 1 ≤ n - 1)
    have hε_pos : 0 < ε := hε.1
    have hε_le1 : ε ≤ 1 := hε.2.le.trans (min_le_left _ _)
    have hsqrt_le1 : Real.sqrt (1 - ε ^ 2) ≤ 1 :=
      Real.sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith [sq_nonneg ε]⟩
    have hsqrt_nn : 0 ≤ Real.sqrt (1 - ε ^ 2) := Real.sqrt_nonneg _
    have hRN_bd : |∑ i ∈ Finset.Icc (N + 1) (n - 1),
        ⟪hVec φ (alphaSeq β φ K i) i, rSeq β φ K N⟫_ℝ| ≤
        ∑ i ∈ Finset.Icc (N + 1) I_N, |⟪hVec φ (alphaSeq β φ K i) i, rSeq β φ K N⟫_ℝ| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rcases le_or_gt (n - 1) I_N with hle | hgt
      · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hle)
          fun _ _ _ ↦ abs_nonneg _
      · have hzero : ∀ i ∈ Finset.Icc (N + 1) (n - 1), i ∉ Finset.Icc (N + 1) I_N →
            |⟪hVec φ (alphaSeq β φ K i) i, rSeq β φ K N⟫_ℝ| = 0 := fun i hi hnot ↦ by
          rw [Finset.mem_Icc] at hi hnot
          rw [hvanish_rN i (by omega), abs_zero]
        have hsub : Finset.Icc (N + 1) I_N ⊆ Finset.Icc (N + 1) (n - 1) :=
          Finset.Icc_subset_Icc_right hgt.le
        rw [Finset.sum_subset hsub hzero]
    have hdTilde_split :
        (∑ i ∈ Finset.Icc (N + 1) (n - 1),
          ⟪hVec φ (alphaSeq β φ K i) i, dTilde β φ K N ε⟫_ℝ) -
          ε * ‖rSeq β φ K N‖ / qParam β N =
        Real.sqrt (1 - ε ^ 2) *
          (∑ i ∈ Finset.Icc (N + 1) (n - 1), ⟪hVec φ (alphaSeq β φ K i) i, dSeq β φ K N⟫_ℝ) +
          ((ε / ‖rSeq β φ K N‖) *
            (∑ i ∈ Finset.Icc (N + 1) (n - 1), ⟪hVec φ (alphaSeq β φ K i) i, rSeq β φ K N⟫_ℝ) -
            ε * ‖rSeq β φ K N‖ / qParam β N) := by
      have hterm : ∀ i ∈ Finset.Icc (N + 1) (n - 1),
          ⟪hVec φ (alphaSeq β φ K i) i, dTilde β φ K N ε⟫_ℝ =
            (ε / ‖rSeq β φ K N‖) * ⟪hVec φ (alphaSeq β φ K i) i, rSeq β φ K N⟫_ℝ +
              Real.sqrt (1 - ε ^ 2) * ⟪hVec φ (alphaSeq β φ K i) i, dSeq β φ K N⟫_ℝ :=
        fun i _ ↦ by rw [dTilde_def, inner_add_right, inner_smul_right, inner_smul_right]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    rw [inner_rSeq_dTilde hβ₁ hK2 hN_ge_K hNn hcondN ε, hdTilde_split, abs_mul, abs_neg,
      abs_of_pos hqn1_pos]
    have htri1 := abs_add_le
      (Real.sqrt (1 - ε ^ 2) *
        (∑ i ∈ Finset.Icc (N + 1) (n - 1), ⟪hVec φ (alphaSeq β φ K i) i, dSeq β φ K N⟫_ℝ))
      ((ε / ‖rSeq β φ K N‖) *
        (∑ i ∈ Finset.Icc (N + 1) (n - 1), ⟪hVec φ (alphaSeq β φ K i) i, rSeq β φ K N⟫_ℝ) -
        ε * ‖rSeq β φ K N‖ / qParam β N)
    have htri2 := abs_sub
      ((ε / ‖rSeq β φ K N‖) *
        (∑ i ∈ Finset.Icc (N + 1) (n - 1), ⟪hVec φ (alphaSeq β φ K i) i, rSeq β φ K N⟫_ℝ))
      (ε * ‖rSeq β φ K N‖ / qParam β N)
    rw [abs_mul, abs_of_nonneg hsqrt_nn] at htri1
    rw [abs_mul, abs_of_pos (div_pos hε_pos hrN_pos),
      abs_of_pos (div_pos (mul_pos hε_pos hrN_pos) hqN_pos)] at htri2
    have hterm_rN : (ε / ‖rSeq β φ K N‖) *
        |∑ i ∈ Finset.Icc (N + 1) (n - 1), ⟪hVec φ (alphaSeq β φ K i) i, rSeq β φ K N⟫_ℝ| ≤
        ε * M_N := by
      calc (ε / ‖rSeq β φ K N‖) *
            |∑ i ∈ Finset.Icc (N + 1) (n - 1), ⟪hVec φ (alphaSeq β φ K i) i, rSeq β φ K N⟫_ℝ|
          ≤ (ε / ‖rSeq β φ K N‖) *
              ∑ i ∈ Finset.Icc (N + 1) I_N, |⟪hVec φ (alphaSeq β φ K i) i, rSeq β φ K N⟫_ℝ| :=
            mul_le_mul_of_nonneg_left hRN_bd (by positivity)
        _ = ε * M_N := by dsimp [M_N]; ring
    have hterm_dN : qParam β (n - 1) * (Real.sqrt (1 - ε ^ 2) *
        |∑ i ∈ Finset.Icc (N + 1) (n - 1), ⟪hVec φ (alphaSeq β φ K i) i, dSeq β φ K N⟫_ℝ|) ≤
        θ' * qParam β n := by
      calc qParam β (n - 1) * (Real.sqrt (1 - ε ^ 2) *
            |∑ i ∈ Finset.Icc (N + 1) (n - 1), ⟪hVec φ (alphaSeq β φ K i) i, dSeq β φ K N⟫_ℝ|)
          ≤ (Q_max * qParam β n) * (1 * θ₁) := by
            refine mul_le_mul ((div_le_iff₀ hqn_pos).mp (hq_ratio_le n (by omega)))
              (mul_le_mul hsqrt_le1 (hsum_bound N hN n hNn) (abs_nonneg _) zero_le_one)
              (by positivity) (by positivity)
        _ = θ' * qParam β n := by dsimp [Q_max]; field_simp [hθ₁_pos.ne']
    have hterm_eps : qParam β (n - 1) *
        ((ε / ‖rSeq β φ K N‖) *
          |∑ i ∈ Finset.Icc (N + 1) (n - 1), ⟪hVec φ (alphaSeq β φ K i) i, rSeq β φ K N⟫_ℝ| +
          ε * ‖rSeq β φ K N‖ / qParam β N) ≤ (ε * C_err) * qParam β n := by
      calc qParam β (n - 1) *
            ((ε / ‖rSeq β φ K N‖) *
              |∑ i ∈ Finset.Icc (N + 1) (n - 1), ⟪hVec φ (alphaSeq β φ K i) i, rSeq β φ K N⟫_ℝ| +
              ε * ‖rSeq β φ K N‖ / qParam β N)
          ≤ (Q_max * qParam β n) * (ε * M_N + ε * ‖rSeq β φ K N‖ / qParam β N) := by
            refine mul_le_mul ((div_le_iff₀ hqn_pos).mp (hq_ratio_le n (by omega)))
              (by linarith) (by positivity) (by positivity)
        _ = (ε * C_err) * qParam β n := by dsimp [C_err]; ring
    have hεC : ε * C_err < 1 - θ' := by
      have hε_lt : ε < (1 - θ') / (2 * C_err + 1) :=
        hε.2.trans_le (min_le_right _ _)
      have h1 : ε * (2 * C_err + 1) < 1 - θ' := (lt_div_iff₀ (by positivity)).mp hε_lt
      nlinarith
    calc qParam β (n - 1) *
          |Real.sqrt (1 - ε ^ 2) *
            (∑ i ∈ Finset.Icc (N + 1) (n - 1), ⟪hVec φ (alphaSeq β φ K i) i, dSeq β φ K N⟫_ℝ) +
            ((ε / ‖rSeq β φ K N‖) *
              (∑ i ∈ Finset.Icc (N + 1) (n - 1), ⟪hVec φ (alphaSeq β φ K i) i, rSeq β φ K N⟫_ℝ) -
              ε * ‖rSeq β φ K N‖ / qParam β N)|
        ≤ qParam β (n - 1) * (Real.sqrt (1 - ε ^ 2) *
            |∑ i ∈ Finset.Icc (N + 1) (n - 1), ⟪hVec φ (alphaSeq β φ K i) i, dSeq β φ K N⟫_ℝ| +
            ((ε / ‖rSeq β φ K N‖) *
              |∑ i ∈ Finset.Icc (N + 1) (n - 1), ⟪hVec φ (alphaSeq β φ K i) i, rSeq β φ K N⟫_ℝ| +
              ε * ‖rSeq β φ K N‖ / qParam β N)) :=
          mul_le_mul_of_nonneg_left (by linarith) hqn1_pos.le
      _ = qParam β (n - 1) * (Real.sqrt (1 - ε ^ 2) *
            |∑ i ∈ Finset.Icc (N + 1) (n - 1), ⟪hVec φ (alphaSeq β φ K i) i, dSeq β φ K N⟫_ℝ|) +
          qParam β (n - 1) *
            ((ε / ‖rSeq β φ K N‖) *
              |∑ i ∈ Finset.Icc (N + 1) (n - 1), ⟪hVec φ (alphaSeq β φ K i) i, rSeq β φ K N⟫_ℝ| +
              ε * ‖rSeq β φ K N‖ / qParam β N) := by ring
      _ ≤ θ' * qParam β n + (ε * C_err) * qParam β n := add_le_add hterm_dN hterm_eps
      _ = (θ' + ε * C_err) * qParam β n := by ring
      _ < 1 * qParam β n := mul_lt_mul_of_pos_right (by linarith) hqn_pos
      _ = qParam β n := one_mul _

end Papers.arxiv_2307_07679

end

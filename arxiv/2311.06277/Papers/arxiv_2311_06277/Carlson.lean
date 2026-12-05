module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Milutin Obradović and Nikola Tuneski, "On a special class of Schwartz functions", arXiv:2311.06277v1
(submitted 2023-10-26), https://arxiv.org/abs/2311.06277v1. Original paper copyright (c) 2023
Milutin Obradović and Nikola Tuneski, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4 (with standard errata repairs); no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2311_06277.Basic

import PaperLib.Analysis.UnivalentFunctions.CaratheodorySchur
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Complex.Conformal.Moebius

/-!
# Fourth-Order Schur Parameterization and Carlson's Coefficient Inequalities

This module establishes the fourth-order Schur coefficient parameterization on the Schwarz class
$\mathcal{B}_0$ (`Complex.IsSchwarzMap`), proves Carlson's sharp bounds on the first four Taylor
coefficients `Complex.taylorCoeffZero ω 1` through `Complex.taylorCoeffZero ω 4` for
`ω ∈ Complex.IsSchwarzMap`, and transfers these bounds to the derivative-bounded class
$\mathcal{B}'_0$ (`Complex.IsSchwarzDerivMap`) via the holomorphic map
`z ↦ z * deriv ω z`.

## Main declarations

- `Papers.arxiv_2311_06277.IsSchwarzMap.exists_coeff_one_to_four_repr`: fourth-order Schur
  parameterization of the first four Taylor coefficients of `ω ∈ Complex.IsSchwarzMap` by
  closed-unit-disc parameters `t₁, t₂, t₃, t₄ : ℂ`.
- `Papers.arxiv_2311_06277.IsSchwarzMap.norm_taylorCoeffZero_one_le`,
  `Papers.arxiv_2311_06277.IsSchwarzMap.norm_taylorCoeffZero_two_le`,
  `Papers.arxiv_2311_06277.IsSchwarzMap.norm_taylorCoeffZero_three_le`,
  `Papers.arxiv_2311_06277.IsSchwarzMap.norm_taylorCoeffZero_four_le`,
  `Papers.arxiv_2311_06277.IsSchwarzMap.carlson_inequalities`: Carlson's first four coefficient
  inequalities for the Schwarz class $\mathcal{B}_0$.
- `Papers.arxiv_2311_06277.IsSchwarzDerivMap.norm_taylorCoeffZero_one_le`,
  `Papers.arxiv_2311_06277.IsSchwarzDerivMap.norm_taylorCoeffZero_two_le`,
  `Papers.arxiv_2311_06277.IsSchwarzDerivMap.norm_taylorCoeffZero_three_le`,
  `Papers.arxiv_2311_06277.IsSchwarzDerivMap.norm_taylorCoeffZero_four_le`,
  `Papers.arxiv_2311_06277.IsSchwarzDerivMap.coeff_bounds`: corresponding coefficient bounds for
  the class $\mathcal{B}'_0$.

## Source correspondence

In `main.tex` (`lines 189–226`):

- Lemma 1 (`lines 203–212`):
  `Papers.arxiv_2311_06277.IsSchwarzMap.exists_coeff_one_to_four_repr`,
  `Papers.arxiv_2311_06277.IsSchwarzMap.norm_taylorCoeffZero_one_le`,
  `Papers.arxiv_2311_06277.IsSchwarzMap.norm_taylorCoeffZero_two_le`,
  `Papers.arxiv_2311_06277.IsSchwarzMap.norm_taylorCoeffZero_three_le`,
  `Papers.arxiv_2311_06277.IsSchwarzMap.norm_taylorCoeffZero_four_le`,
  `Papers.arxiv_2311_06277.IsSchwarzMap.carlson_inequalities`.
- Lemma 2 (`lines 216–225`):
  `Papers.arxiv_2311_06277.IsSchwarzDerivMap.norm_taylorCoeffZero_one_le`,
  `Papers.arxiv_2311_06277.IsSchwarzDerivMap.norm_taylorCoeffZero_two_le`,
  `Papers.arxiv_2311_06277.IsSchwarzDerivMap.norm_taylorCoeffZero_three_le`,
  `Papers.arxiv_2311_06277.IsSchwarzDerivMap.norm_taylorCoeffZero_four_le`,
  `Papers.arxiv_2311_06277.IsSchwarzDerivMap.coeff_bounds`.
-/

public section

open Filter Metric Set Topology Complex

namespace Papers.arxiv_2311_06277

/-! ### Fourth-order Schur coefficient parameterization on $\mathcal{B}_0$ -/

section SchurFourthOrder

private lemma exists_schur_step_coeffs {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) :
    ∃ t₁ : ℂ, ∃ g : ℂ → ℂ, ‖t₁‖ ≤ 1 ∧ IsSchwarzMap g ∧
      taylorCoeffZero ω 1 = t₁ ∧
      taylorCoeffZero ω 2 = ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * taylorCoeffZero g 1 ∧
      taylorCoeffZero ω 3 =
        ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) *
          (taylorCoeffZero g 2 - starRingEnd ℂ t₁ * taylorCoeffZero g 1 ^ 2) ∧
      taylorCoeffZero ω 4 = ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) *
        (taylorCoeffZero g 3 - 2 * starRingEnd ℂ t₁ * taylorCoeffZero g 1 * taylorCoeffZero g 2 +
          starRingEnd ℂ t₁ ^ 2 * taylorCoeffZero g 1 ^ 3) := by
  let ψ : ℂ → ℂ := dslope ω 0
  let t₁ : ℂ := ψ 0
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hψ_diff : DifferentiableOn ℂ ψ (ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds h0_mem)).mpr hω.differentiableOn
  have ht₁_le : ‖t₁‖ ≤ 1 := hω.norm_dslope_le_one h0_mem
  have hω_step : ∀ k : ℕ, taylorCoeffZero ω (k + 1) = taylorCoeffZero ψ k := fun k ↦
    (taylorCoeffZero_dslope_eq hω.differentiableOn hω.map_zero k).symm
  have hω1 : taylorCoeffZero ω 1 = t₁ := by
    rw [hω_step 0, taylorCoeffZero_zero]
  rcases ht₁_le.eq_or_lt with ht₁_eq | ht₁_lt
  · have hg0 : IsSchwarzMap (fun _ : ℂ ↦ (0 : ℂ)) :=
      isSchwarzMap_iff.mpr ⟨differentiableOn_const 0, fun _ _ ↦ by simp, rfl⟩
    have hismax : IsMaxOn (norm ∘ ψ) (ball 0 1) 0 := fun z hz ↦ by
      simp only [Function.comp_apply]
      change ‖ψ z‖ ≤ ‖t₁‖
      rw [ht₁_eq]
      exact hω.norm_dslope_le_one hz
    have hconst : EqOn ψ (fun _ ↦ t₁) (ball 0 1) :=
      eq_const_of_exists_max hψ_diff h0_mem hismax
    have hω_zero : ∀ k : ℕ, taylorCoeffZero ω (k + 2) = 0 := fun k ↦ by
      rw [hω_step (k + 1), taylorCoeffZero_congr_ball hconst (k + 1), taylorCoeffZero_const]
      simp
    have h1t₁ : ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) = 0 := by
      rw [ht₁_eq]
      norm_num
    refine ⟨t₁, fun _ ↦ 0, ht₁_le, hg0, hω1, ?_, ?_, ?_⟩ <;> simp [hω_zero 0, hω_zero 1,
      hω_zero 2, h1t₁]
  · have hψ_maps : MapsTo ψ (ball 0 1) (ball 0 1) := fun z hz ↦ by
      rw [mem_ball_zero_iff]
      refine lt_of_le_of_ne (hω.norm_dslope_le_one hz) fun hmax ↦ ?_
      have hismax : IsMaxOn (norm ∘ ψ) (ball 0 1) z := fun w hw ↦ by
        simp only [Function.comp_apply, hmax]
        exact hω.norm_dslope_le_one hw
      have hconst : EqOn ψ (Function.const ℂ (ψ z)) (ball 0 1) :=
        eq_const_of_exists_max hψ_diff hz hismax
      have h0 : ‖t₁‖ = 1 := by
        change ‖ψ 0‖ = 1
        rw [hconst h0_mem]
        exact hmax
      linarith
    let g : ℂ → ℂ := fun z ↦ (ψ z - t₁) / (1 - starRingEnd ℂ t₁ * ψ z)
    have hg : IsSchwarzMap g := isSchwarzMap_iff.mpr
      ⟨(TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one ht₁_lt).comp hψ_diff
          hψ_maps,
        (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ht₁_lt).comp hψ_maps, by
          simp [g, t₁]⟩
    let c : ℂ := starRingEnd ℂ t₁
    have heq_ball : EqOn (fun z ↦ ψ z * (1 + c * g z)) (fun z ↦ t₁ + g z) (ball 0 1) := by
      intro z hz
      have hψz_lt : ‖ψ z‖ < 1 := mem_ball_zero_iff.mp (hψ_maps hz)
      have hcψ_lt : ‖c * ψ z‖ < 1 := by
        rw [norm_mul, Complex.norm_conj]
        nlinarith [norm_nonneg t₁, norm_nonneg (ψ z)]
      have hden_ne : 1 - c * ψ z ≠ 0 :=
        (isUnit_one_sub_of_norm_lt_one hcψ_lt).ne_zero
      have hmul : g z * (1 - c * ψ z) = ψ z - t₁ := div_mul_cancel₀ (ψ z - t₁) hden_ne
      linear_combination -hmul
    let h : ℂ → ℂ := fun z ↦ 1 + c * g z
    have hh_diff : DifferentiableOn ℂ h (ball 0 1) :=
      (differentiableOn_const (1 : ℂ)).add (hg.differentiableOn.const_mul c)
    have hh0 : taylorCoeffZero h 0 = 1 := by
      simp [h, taylorCoeffZero_zero, hg.map_zero]
    have hh_succ : ∀ k : ℕ, taylorCoeffZero h (k + 1) = c * taylorCoeffZero g (k + 1) := fun k ↦ by
      change taylorCoeffZero (fun z ↦ (1 : ℂ) + c * g z) (k + 1) = c * taylorCoeffZero g (k + 1)
      rw [taylorCoeffZero_add (differentiableOn_const (1 : ℂ)) (hg.differentiableOn.const_mul c)
          (k + 1),
        taylorCoeffZero_const, taylorCoeffZero_const_mul]
      simp
    have hr_succ : ∀ k : ℕ,
        taylorCoeffZero (fun z ↦ t₁ + g z) (k + 1) = taylorCoeffZero g (k + 1) := fun k ↦ by
      rw [taylorCoeffZero_add (differentiableOn_const t₁) hg.differentiableOn (k + 1),
        taylorCoeffZero_const]
      simp
    have hcoeff : ∀ k : ℕ,
        ∑ i ∈ Finset.range (k + 2), taylorCoeffZero ψ i * taylorCoeffZero h (k + 1 - i) =
          taylorCoeffZero g (k + 1) := fun k ↦ by
      rw [← taylorCoeffZero_fun_mul hψ_diff hh_diff (k + 1),
        taylorCoeffZero_congr_ball heq_ball (k + 1), hr_succ k]
    have h1t₁ : 1 - c * t₁ = ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [c]
      rw [conj_mul', ofReal_sub, ofReal_one, ofReal_pow]
    have hψ0_eq : taylorCoeffZero ψ 0 = t₁ := taylorCoeffZero_zero ψ
    have hψ1 : taylorCoeffZero ψ 1 = ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * taylorCoeffZero g 1 := by
      have h0 := hcoeff 0
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.sub_zero, Nat.sub_self, hh0, mul_one, hh_succ 0, hψ0_eq] at h0
      rw [← h1t₁]
      linear_combination h0
    have hψ2 : taylorCoeffZero ψ 2 =
        ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * (taylorCoeffZero g 2 - c * taylorCoeffZero g 1 ^ 2) := by
      have h1 := hcoeff 1
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.reduceAdd, Nat.sub_zero, Nat.reduceSub, Nat.sub_self, hh0, mul_one,
        hh_succ 1, hh_succ 0, hψ0_eq] at h1
      rw [hψ1] at h1
      rw [← h1t₁] at h1 ⊢
      linear_combination h1
    have hψ3 : taylorCoeffZero ψ 3 = ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) *
        (taylorCoeffZero g 3 - 2 * c * taylorCoeffZero g 1 * taylorCoeffZero g 2 +
          c ^ 2 * taylorCoeffZero g 1 ^ 3) := by
      have h2 := hcoeff 2
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.reduceAdd, Nat.sub_zero, Nat.reduceSub, Nat.sub_self, hh0, mul_one,
        hh_succ 2, hh_succ 1, hh_succ 0, hψ0_eq] at h2
      rw [hψ1, hψ2] at h2
      rw [← h1t₁] at h2 ⊢
      linear_combination h2
    refine ⟨t₁, g, ht₁_le, hg, hω1, ?_, ?_, ?_⟩
    · rw [hω_step 1, hψ1]
    · rw [hω_step 2, hψ2]
    · rw [hω_step 3, hψ3]

/-- **Fourth-order Schur coefficient parameterization on $\mathcal{B}_0$.** For every Schwarz map
`ω`, there exist `t₁, t₂, t₃, t₄ : ℂ` with `‖t₁‖ ≤ 1`, `‖t₂‖ ≤ 1`, `‖t₃‖ ≤ 1`, and `‖t₄‖ ≤ 1`
parameterizing the first four Taylor coefficients `taylorCoeffZero ω 1` through
`taylorCoeffZero ω 4` at `0`. -/
theorem IsSchwarzMap.exists_coeff_one_to_four_repr {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) :
    ∃ t₁ t₂ t₃ t₄ : ℂ, ‖t₁‖ ≤ 1 ∧ ‖t₂‖ ≤ 1 ∧ ‖t₃‖ ≤ 1 ∧ ‖t₄‖ ≤ 1 ∧
      taylorCoeffZero ω 1 = t₁ ∧
      taylorCoeffZero ω 2 = ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) * t₂ ∧
      taylorCoeffZero ω 3 = ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) *
        (((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) * t₃ - starRingEnd ℂ t₁ * t₂ ^ 2) ∧
      taylorCoeffZero ω 4 = ((1 - ‖t₁‖ ^ 2 : ℝ) : ℂ) *
        (((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) *
            (((1 - ‖t₃‖ ^ 2 : ℝ) : ℂ) * t₄ - starRingEnd ℂ t₂ * t₃ ^ 2) -
          2 * starRingEnd ℂ t₁ * t₂ * ((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) * t₃ +
          starRingEnd ℂ t₁ ^ 2 * t₂ ^ 3) := by
  obtain ⟨t₁, g, ht₁, hg, hω1, hω2, hω3, hω4⟩ := exists_schur_step_coeffs hω
  obtain ⟨t₂, h, ht₂, hh, hg1, hg2, hg3, -⟩ := exists_schur_step_coeffs hg
  obtain ⟨t₃, t₄, ht₃, ht₄, hh1, hh2⟩ := hh.exists_deriv_and_second_repr
  have hh1' : taylorCoeffZero h 1 = t₃ := by
    rw [taylorCoeffZero_one, hh1]
  have hh2' : taylorCoeffZero h 2 = ((1 - ‖t₃‖ ^ 2 : ℝ) : ℂ) * t₄ := by
    rw [taylorCoeffZero_two, hh2]
  refine ⟨t₁, t₂, t₃, t₄, ht₁, ht₂, ht₃, ht₄, hω1, ?_, ?_, ?_⟩
  · rw [hω2, hg1]
  · rw [hω3, hg1, hg2, hh1']
  · rw [hω4, hg1, hg2, hg3, hh1', hh2']
    ring

end SchurFourthOrder

/-! ### Carlson's inequalities on $\mathcal{B}_0$ -/

section CarlsonSchwarz

/-- First Carlson inequality for `Complex.IsSchwarzMap`: `‖taylorCoeffZero ω 1‖ ≤ 1`. -/
theorem IsSchwarzMap.norm_taylorCoeffZero_one_le {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) :
    ‖taylorCoeffZero ω 1‖ ≤ 1 := by
  obtain ⟨t₁, _, _, _, ht₁, _, _, _, h1, -, -, -⟩ :=
    IsSchwarzMap.exists_coeff_one_to_four_repr hω
  simpa [h1] using ht₁

/-- Second Carlson inequality for `Complex.IsSchwarzMap`:
`‖taylorCoeffZero ω 2‖ ≤ 1 - ‖taylorCoeffZero ω 1‖ ^ 2`. -/
theorem IsSchwarzMap.norm_taylorCoeffZero_two_le {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) :
    ‖taylorCoeffZero ω 2‖ ≤ 1 - ‖taylorCoeffZero ω 1‖ ^ 2 := by
  obtain ⟨t₁, t₂, _, _, ht₁, ht₂, _, _, h1, h2, -, -⟩ :=
    IsSchwarzMap.exists_coeff_one_to_four_repr hω
  have h1t₁ : 0 ≤ 1 - ‖t₁‖ ^ 2 := by nlinarith [norm_nonneg t₁]
  rw [h1, h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1t₁]
  exact mul_le_of_le_one_right h1t₁ ht₂

/-- Third Carlson inequality for `Complex.IsSchwarzMap`:
`‖taylorCoeffZero ω 3‖ ≤ 1 - ‖taylorCoeffZero ω 1‖ ^ 2 -`
`‖taylorCoeffZero ω 2‖ ^ 2 / (1 + ‖taylorCoeffZero ω 1‖)`. -/
theorem IsSchwarzMap.norm_taylorCoeffZero_three_le {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) :
    ‖taylorCoeffZero ω 3‖ ≤
      1 - ‖taylorCoeffZero ω 1‖ ^ 2 - ‖taylorCoeffZero ω 2‖ ^ 2 / (1 + ‖taylorCoeffZero ω 1‖) := by
  obtain ⟨t₁, t₂, t₃, _, ht₁, _, ht₃, _, h1, h2, h3, -⟩ :=
    IsSchwarzMap.exists_coeff_one_to_four_repr hω
  have h1t₁ : 0 ≤ 1 - ‖t₁‖ ^ 2 := by nlinarith [norm_nonneg t₁]
  have h1t₂ : 0 ≤ 1 - ‖t₂‖ ^ 2 := by nlinarith [norm_nonneg t₂]
  have hpos : 0 < 1 + ‖t₁‖ := by linarith [norm_nonneg t₁]
  have hc2_sq : ‖taylorCoeffZero ω 2‖ ^ 2 / (1 + ‖t₁‖) =
      (1 - ‖t₁‖ ^ 2) * (1 - ‖t₁‖) * ‖t₂‖ ^ 2 := by
    rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1t₁, mul_pow]
    field_simp [hpos.ne']
    ring
  have hinner : ‖((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) * t₃ - starRingEnd ℂ t₁ * t₂ ^ 2‖ ≤
      (1 - ‖t₂‖ ^ 2) + ‖t₁‖ * ‖t₂‖ ^ 2 := by
    calc ‖((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) * t₃ - starRingEnd ℂ t₁ * t₂ ^ 2‖
        ≤ ‖((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) * t₃‖ + ‖starRingEnd ℂ t₁ * t₂ ^ 2‖ := norm_sub_le _ _
      _ = (1 - ‖t₂‖ ^ 2) * ‖t₃‖ + ‖t₁‖ * ‖t₂‖ ^ 2 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h1t₂, norm_mul, Complex.norm_conj,
            norm_pow]
      _ ≤ (1 - ‖t₂‖ ^ 2) + ‖t₁‖ * ‖t₂‖ ^ 2 := by
          gcongr
          exact mul_le_of_le_one_right h1t₂ ht₃
  rw [h1, hc2_sq, h3, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1t₁]
  calc (1 - ‖t₁‖ ^ 2) * ‖((1 - ‖t₂‖ ^ 2 : ℝ) : ℂ) * t₃ - starRingEnd ℂ t₁ * t₂ ^ 2‖
      ≤ (1 - ‖t₁‖ ^ 2) * ((1 - ‖t₂‖ ^ 2) + ‖t₁‖ * ‖t₂‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hinner h1t₁
    _ = 1 - ‖t₁‖ ^ 2 - (1 - ‖t₁‖ ^ 2) * (1 - ‖t₁‖) * ‖t₂‖ ^ 2 := by ring

/-- Fourth Carlson inequality for `Complex.IsSchwarzMap`:
`‖taylorCoeffZero ω 4‖ ≤ 1 - ‖taylorCoeffZero ω 1‖ ^ 2 - ‖taylorCoeffZero ω 2‖ ^ 2`. -/
theorem IsSchwarzMap.norm_taylorCoeffZero_four_le {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) :
    ‖taylorCoeffZero ω 4‖ ≤ 1 - ‖taylorCoeffZero ω 1‖ ^ 2 - ‖taylorCoeffZero ω 2‖ ^ 2 := by
  obtain ⟨t₁, t₂, t₃, t₄, ht₁, ht₂, ht₃, ht₄, h1, h2, -, h4⟩ :=
    IsSchwarzMap.exists_coeff_one_to_four_repr hω
  let x₂ : ℝ := ‖t₁‖ ^ 2
  let y₂ : ℝ := ‖t₂‖ ^ 2
  let z₂ : ℝ := ‖t₃‖ ^ 2
  have hx₂ : 0 ≤ x₂ := sq_nonneg _
  have hy₂ : 0 ≤ y₂ := sq_nonneg _
  have hz₂ : 0 ≤ z₂ := sq_nonneg _
  have h1x₂ : 0 ≤ 1 - x₂ := by dsimp only [x₂]; nlinarith [norm_nonneg t₁]
  have h1y₂ : 0 ≤ 1 - y₂ := by dsimp only [y₂]; nlinarith [norm_nonneg t₂]
  have h1z₂ : 0 ≤ 1 - z₂ := by dsimp only [z₂]; nlinarith [norm_nonneg t₃]
  let w : ℂ := ((1 - y₂ : ℝ) : ℂ) * starRingEnd ℂ t₂ * t₃ ^ 2 +
    2 * starRingEnd ℂ t₁ * t₂ * ((1 - y₂ : ℝ) : ℂ) * t₃ - starRingEnd ℂ t₁ ^ 2 * t₂ ^ 3
  have hw_bound : ‖w‖ ≤ x₂ * y₂ + (1 - y₂) * z₂ := by
    by_cases ht₂0 : t₂ = 0
    · have hw0 : w = 0 := by simp [w, ht₂0]
      rw [hw0, norm_zero]
      nlinarith
    · let A : ℂ := starRingEnd ℂ t₁ * t₂ ^ 2
      let S : ℂ := t₂ * w
      have hS_eq : S = ((1 - y₂ : ℝ) : ℂ) * (y₂ : ℂ) * t₃ ^ 2 +
          2 * ((1 - y₂ : ℝ) : ℂ) * A * t₃ - A ^ 2 := by
        have ht₂_conj : t₂ * starRingEnd ℂ t₂ = (y₂ : ℂ) := by
          rw [mul_conj', ofReal_pow]
        dsimp only [S, w, A]
        linear_combination (((1 - y₂ : ℝ) : ℂ) * t₃ ^ 2) * ht₂_conj
      have hid : y₂ * (x₂ * y₂ + (1 - y₂) * z₂) ^ 2 - ‖S‖ ^ 2 =
          y₂ * (1 - y₂) * ((1 - y₂) * z₂ - 2 * (A * starRingEnd ℂ t₃).re - x₂ * y₂) ^ 2 := by
        rw [hS_eq, ← normSq_eq_norm_sq]
        have hx₂_re : x₂ = t₁.re ^ 2 + t₁.im ^ 2 := by
          dsimp only [x₂]; rw [← normSq_eq_norm_sq, normSq_apply]; ring
        have hy₂_re : y₂ = t₂.re ^ 2 + t₂.im ^ 2 := by
          dsimp only [y₂]; rw [← normSq_eq_norm_sq, normSq_apply]; ring
        have hz₂_re : z₂ = t₃.re ^ 2 + t₃.im ^ 2 := by
          dsimp only [z₂]; rw [← normSq_eq_norm_sq, normSq_apply]; ring
        rw [hx₂_re, hy₂_re, hz₂_re]
        simp only [normSq_apply, A, sub_re, add_re, mul_re, pow_two, conj_re, conj_im, ofReal_re,
          ofReal_im, sub_im, add_im, mul_im, re_ofNat, im_ofNat, zero_mul, sub_zero, add_zero,
          mul_zero, neg_mul]
        ring
      have hrhs_nonneg : 0 ≤ y₂ * (1 - y₂) *
          ((1 - y₂) * z₂ - 2 * (A * starRingEnd ℂ t₃).re - x₂ * y₂) ^ 2 :=
        mul_nonneg (mul_nonneg hy₂ h1y₂) (sq_nonneg _)
      have hS_sq : y₂ * ‖w‖ ^ 2 ≤ y₂ * (x₂ * y₂ + (1 - y₂) * z₂) ^ 2 := by
        have h1 : ‖S‖ ^ 2 = y₂ * ‖w‖ ^ 2 := by
          dsimp only [S, y₂]
          rw [norm_mul, mul_pow]
        linarith
      have hy₂_pos : 0 < y₂ := by
        dsimp only [y₂]
        exact sq_pos_of_pos (norm_pos_iff.mpr ht₂0)
      have hw_sq : ‖w‖ ^ 2 ≤ (x₂ * y₂ + (1 - y₂) * z₂) ^ 2 :=
        le_of_mul_le_mul_left hS_sq hy₂_pos
      have hsum_nonneg : 0 ≤ x₂ * y₂ + (1 - y₂) * z₂ := by nlinarith
      nlinarith [norm_nonneg w]
  have hc4_eq : taylorCoeffZero ω 4 = ((1 - x₂ : ℝ) : ℂ) *
      (((1 - y₂ : ℝ) : ℂ) * ((1 - z₂ : ℝ) : ℂ) * t₄ - w) := by
    rw [h4]
    dsimp only [x₂, y₂, z₂, w]
    ring
  have hc2_sq : ‖taylorCoeffZero ω 2‖ ^ 2 = (1 - x₂) ^ 2 * y₂ := by
    rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1x₂, mul_pow]
  have h4_le : (1 - y₂) * (1 - z₂) * ‖t₄‖ ≤ (1 - y₂) * (1 - z₂) :=
    mul_le_of_le_one_right (mul_nonneg h1y₂ h1z₂) ht₄
  have hinner : ‖((1 - y₂ : ℝ) : ℂ) * ((1 - z₂ : ℝ) : ℂ) * t₄ - w‖ ≤
      (1 - y₂) * (1 - z₂) + (x₂ * y₂ + (1 - y₂) * z₂) := by
    calc ‖((1 - y₂ : ℝ) : ℂ) * ((1 - z₂ : ℝ) : ℂ) * t₄ - w‖
        ≤ ‖((1 - y₂ : ℝ) : ℂ) * ((1 - z₂ : ℝ) : ℂ) * t₄‖ + ‖w‖ := norm_sub_le _ _
      _ = (1 - y₂) * (1 - z₂) * ‖t₄‖ + ‖w‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1y₂,
            Complex.norm_real, Real.norm_of_nonneg h1z₂]
      _ ≤ (1 - y₂) * (1 - z₂) + (x₂ * y₂ + (1 - y₂) * z₂) := by linarith [hw_bound]
  rw [h1, hc2_sq, hc4_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1x₂]
  calc (1 - x₂) * ‖((1 - y₂ : ℝ) : ℂ) * ((1 - z₂ : ℝ) : ℂ) * t₄ - w‖
      ≤ (1 - x₂) * ((1 - y₂) * (1 - z₂) + (x₂ * y₂ + (1 - y₂) * z₂)) :=
        mul_le_mul_of_nonneg_left hinner h1x₂
    _ = 1 - x₂ - (1 - x₂) ^ 2 * y₂ := by ring

/-- **Carlson's inequalities on $\mathcal{B}_0$.** Every Schwarz map `ω` satisfies Carlson's
bounds on its first four Taylor coefficients at `0`. -/
theorem IsSchwarzMap.carlson_inequalities {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) :
    ‖taylorCoeffZero ω 1‖ ≤ 1 ∧
      ‖taylorCoeffZero ω 2‖ ≤ 1 - ‖taylorCoeffZero ω 1‖ ^ 2 ∧
      ‖taylorCoeffZero ω 3‖ ≤
        1 - ‖taylorCoeffZero ω 1‖ ^ 2 - ‖taylorCoeffZero ω 2‖ ^ 2 / (1 + ‖taylorCoeffZero ω 1‖) ∧
      ‖taylorCoeffZero ω 4‖ ≤ 1 - ‖taylorCoeffZero ω 1‖ ^ 2 - ‖taylorCoeffZero ω 2‖ ^ 2 :=
  ⟨IsSchwarzMap.norm_taylorCoeffZero_one_le hω, IsSchwarzMap.norm_taylorCoeffZero_two_le hω,
    IsSchwarzMap.norm_taylorCoeffZero_three_le hω, IsSchwarzMap.norm_taylorCoeffZero_four_le hω⟩

end CarlsonSchwarz

/-! ### Coefficient bounds on $\mathcal{B}'_0$ -/

section SchwarzDerivBounds

/-- First coefficient bound for `Papers.arxiv_2311_06277.IsSchwarzDerivMap`:
`‖taylorCoeffZero ω 1‖ ≤ 1`. -/
theorem IsSchwarzDerivMap.norm_taylorCoeffZero_one_le {ω : ℂ → ℂ} (hω : IsSchwarzDerivMap ω) :
    ‖taylorCoeffZero ω 1‖ ≤ 1 := by
  have h1 : taylorCoeffZero (fun z ↦ z * deriv ω z) 1 = taylorCoeffZero ω 1 := by
    simpa using taylorCoeffZero_id_mul_deriv_succ hω.differentiableOn 0
  simpa [h1] using IsSchwarzMap.norm_taylorCoeffZero_one_le hω.isSchwarzMap_mul_deriv

/-- Second coefficient bound for `Papers.arxiv_2311_06277.IsSchwarzDerivMap`:
`‖taylorCoeffZero ω 2‖ ≤ (1 - ‖taylorCoeffZero ω 1‖ ^ 2) / 2`. -/
theorem IsSchwarzDerivMap.norm_taylorCoeffZero_two_le {ω : ℂ → ℂ} (hω : IsSchwarzDerivMap ω) :
    ‖taylorCoeffZero ω 2‖ ≤ (1 - ‖taylorCoeffZero ω 1‖ ^ 2) / 2 := by
  have h1 : taylorCoeffZero (fun z ↦ z * deriv ω z) 1 = taylorCoeffZero ω 1 := by
    simpa using taylorCoeffZero_id_mul_deriv_succ hω.differentiableOn 0
  have h2 : taylorCoeffZero (fun z ↦ z * deriv ω z) 2 = 2 * taylorCoeffZero ω 2 := by
    rw [taylorCoeffZero_id_mul_deriv_succ hω.differentiableOn 1]
    norm_num
  have hle := IsSchwarzMap.norm_taylorCoeffZero_two_le hω.isSchwarzMap_mul_deriv
  rw [h1, h2, norm_mul, Complex.norm_ofNat] at hle
  linarith

/-- Third coefficient bound for `Papers.arxiv_2311_06277.IsSchwarzDerivMap`:
`‖taylorCoeffZero ω 3‖ ≤ (1 - ‖taylorCoeffZero ω 1‖ ^ 2 -`
`4 * ‖taylorCoeffZero ω 2‖ ^ 2 / (1 + ‖taylorCoeffZero ω 1‖)) / 3`. -/
theorem IsSchwarzDerivMap.norm_taylorCoeffZero_three_le {ω : ℂ → ℂ}
    (hω : IsSchwarzDerivMap ω) :
    ‖taylorCoeffZero ω 3‖ ≤
      (1 - ‖taylorCoeffZero ω 1‖ ^ 2 -
        4 * ‖taylorCoeffZero ω 2‖ ^ 2 / (1 + ‖taylorCoeffZero ω 1‖)) / 3 := by
  have h1 : taylorCoeffZero (fun z ↦ z * deriv ω z) 1 = taylorCoeffZero ω 1 := by
    simpa using taylorCoeffZero_id_mul_deriv_succ hω.differentiableOn 0
  have h2 : taylorCoeffZero (fun z ↦ z * deriv ω z) 2 = 2 * taylorCoeffZero ω 2 := by
    rw [taylorCoeffZero_id_mul_deriv_succ hω.differentiableOn 1]
    norm_num
  have h3 : taylorCoeffZero (fun z ↦ z * deriv ω z) 3 = 3 * taylorCoeffZero ω 3 := by
    rw [taylorCoeffZero_id_mul_deriv_succ hω.differentiableOn 2]
    norm_num
  have hle := IsSchwarzMap.norm_taylorCoeffZero_three_le hω.isSchwarzMap_mul_deriv
  rw [h1, h2, h3, norm_mul, Complex.norm_ofNat, norm_mul, Complex.norm_ofNat] at hle
  have hsq : (2 * ‖taylorCoeffZero ω 2‖) ^ 2 = 4 * ‖taylorCoeffZero ω 2‖ ^ 2 := by ring
  rw [hsq] at hle
  linarith

/-- Fourth coefficient bound for `Papers.arxiv_2311_06277.IsSchwarzDerivMap`:
`‖taylorCoeffZero ω 4‖ ≤ (1 - ‖taylorCoeffZero ω 1‖ ^ 2 - 4 * ‖taylorCoeffZero ω 2‖ ^ 2) / 4`. -/
theorem IsSchwarzDerivMap.norm_taylorCoeffZero_four_le {ω : ℂ → ℂ}
    (hω : IsSchwarzDerivMap ω) :
    ‖taylorCoeffZero ω 4‖ ≤
      (1 - ‖taylorCoeffZero ω 1‖ ^ 2 - 4 * ‖taylorCoeffZero ω 2‖ ^ 2) / 4 := by
  have h1 : taylorCoeffZero (fun z ↦ z * deriv ω z) 1 = taylorCoeffZero ω 1 := by
    simpa using taylorCoeffZero_id_mul_deriv_succ hω.differentiableOn 0
  have h2 : taylorCoeffZero (fun z ↦ z * deriv ω z) 2 = 2 * taylorCoeffZero ω 2 := by
    rw [taylorCoeffZero_id_mul_deriv_succ hω.differentiableOn 1]
    norm_num
  have h4 : taylorCoeffZero (fun z ↦ z * deriv ω z) 4 = 4 * taylorCoeffZero ω 4 := by
    rw [taylorCoeffZero_id_mul_deriv_succ hω.differentiableOn 3]
    norm_num
  have hle := IsSchwarzMap.norm_taylorCoeffZero_four_le hω.isSchwarzMap_mul_deriv
  rw [h1, h2, h4, norm_mul, Complex.norm_ofNat, norm_mul, Complex.norm_ofNat] at hle
  have hsq : (2 * ‖taylorCoeffZero ω 2‖) ^ 2 = 4 * ‖taylorCoeffZero ω 2‖ ^ 2 := by ring
  rw [hsq] at hle
  linarith

/-- **Coefficient bounds for the class $\mathcal{B}'_0$.** Every `ω ∈ Complex.IsSchwarzDerivMap`
satisfies the first four coefficient estimates induced by Carlson's inequalities on
`z ↦ z * deriv ω z`. -/
theorem IsSchwarzDerivMap.coeff_bounds {ω : ℂ → ℂ} (hω : IsSchwarzDerivMap ω) :
    ‖taylorCoeffZero ω 1‖ ≤ 1 ∧
      ‖taylorCoeffZero ω 2‖ ≤ (1 - ‖taylorCoeffZero ω 1‖ ^ 2) / 2 ∧
      ‖taylorCoeffZero ω 3‖ ≤
        (1 - ‖taylorCoeffZero ω 1‖ ^ 2 -
          4 * ‖taylorCoeffZero ω 2‖ ^ 2 / (1 + ‖taylorCoeffZero ω 1‖)) / 3 ∧
      ‖taylorCoeffZero ω 4‖ ≤
        (1 - ‖taylorCoeffZero ω 1‖ ^ 2 - 4 * ‖taylorCoeffZero ω 2‖ ^ 2) / 4 :=
  ⟨hω.norm_taylorCoeffZero_one_le, hω.norm_taylorCoeffZero_two_le,
    hω.norm_taylorCoeffZero_three_le, hω.norm_taylorCoeffZero_four_le⟩

end SchwarzDerivBounds

end Papers.arxiv_2311_06277

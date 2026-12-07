module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gao Huang, Song Li, Hang Xu, "Robust
   Outlier Bound Condition to Phase Retrieval with Adversarial Sparse Outliers",
   arXiv:2311.13219 (v1), https://arxiv.org/abs/2311.13219v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13219.CoreRecovery
public import Papers.arxiv_2311_13219.ROBCConcentration

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2311_13219.MainResults
import Papers.arxiv_2311_13219.ROBCAlgebra
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.Normed.Group.Cover

/-!
# Adversarial Recovery Failure Above `criticalOutlierRatio` and Boundary Witnesses

Adaptive rank-one/PSD impossibility counterexample above `criticalOutlierRatio` (Theorem 3),
boundary counterexamples explaining why `2 ≤ n` and `x₀ ≠ 0` are necessary, and joint
non-vacuity verification:

1. `thm3RateConst` and `theorem3_counterexample_recovery_failure`: dimension-free rank-1/PSD
   adversarial counterexample for `n ≥ 2`, `x₀ ≠ 0`, and `s ∈ (criticalOutlierRatio + 2 γ, 1)`
   strictly beating `rankOneLift x₀` in `\ell_1` objective loss with probability at least
   `1 - 7 * exp (-thm3RateConst * m * γ²)`.
2. `theorem3_boundary_dim_one` and `theorem3_boundary_zero_signal`: recovery strictly above
   `criticalOutlierRatio` without Rademacher signs when `n = 1` or `x₀ = 0`.
3. `theorem3_nonvacuous_witness`: joint satisfiability of `theorem3_counterexample_recovery_failure`
   at `n = 2`, `s = 1 / 5`, `γ = 1 / 100`, `x₀ = ![1, 0]`, with strictly positive probability.

## Source correspondence

Corresponds to `Adversarial_PhaseLift.tex`, Section 2
(`Theorem 3` at `Adversarial_PhaseLift.tex:278`) and Section 6.1 of `arXiv:2311.13219v1`.

## Formalization Notes

In `arXiv:2311.13219v1` Section 2 and Section 6.1, the
impossibility theorem omits the necessary conditions `2 ≤ n`, `x₀ ≠ 0`, and `s < 1`, and drops a
factor of `m` in the `2 ‖H_{T^\perp}‖₁` term while placing `m` inside `α = 2 / √(m r₀ γ)`. We
state `2 ≤ n`, `x₀ ≠ 0`, `s < 1`, use the corrected scaling `α = 2 / √(r₀ γ)`, and prove
`theorem3_boundary_dim_one` and `theorem3_boundary_zero_signal` demonstrating that both `2 ≤ n`
and `x₀ ≠ 0` are essential.
-/

public section
noncomputable section

open Filter Finset Matrix MeasureTheory Metric ProbabilityTheory Real Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal Topology

namespace Papers.arxiv_2311_13219

/-! ### 1. Adversarial Counterexample Parameters and Helpers -/

/-- Explicit exponential tail-rate constant for Theorem 3's adversarial counterexample. -/
def thm3RateConst : ℝ := min (lemma12Const robcSlopeConst) fixedPSDConcConst

theorem thm3RateConst_def :
    thm3RateConst = min (lemma12Const robcSlopeConst) fixedPSDConcConst := by rfl

@[simp] theorem thm3RateConst_pos : 0 < thm3RateConst := by
  rw [thm3RateConst_def]; exact lt_min (lemma12Const_pos robcSlopeConst_pos) fixedPSDConcConst_pos

private lemma p_thm3RateConst_lt_inv_billion : thm3RateConst < 1 / 10 ^ 9 := by
  have h1 : thm3RateConst ≤ lemma12Const robcSlopeConst := by
    rw [thm3RateConst_def]; exact min_le_left _ _
  have h2 : lemma12Const robcSlopeConst ≤ robcSlopeConst ^ 2 / 98304 := by
    rw [lemma12Const_def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have h3 : robcSlopeConst ^ 2 / 98304 < (1 / 128 : ℝ) ^ 2 / 98304 := by
    have hsq := pow_lt_pow_left₀ robcSlopeConst_bounds.2 robcSlopeConst_pos.le (by norm_num : 2 ≠ 0)
    linarith
  linarith [show ((1 / 128 : ℝ) ^ 2 / 98304 : ℝ) < 1 / 10 ^ 9 by norm_num]

private lemma p_thm3_m_ge_one_of_prob_pos {m : ℕ} {s γ : ℝ} (hγ : 0 < γ)
    (hs : criticalOutlierRatio + 2 * γ < s) (hs1 : s < 1)
    (hpos_prob : 0 < 1 - 7 * rexp (-thm3RateConst * (m : ℝ) * γ ^ 2)) :
    1 ≤ m ∧ (1 : ℝ) ≤ s * (m : ℝ) ∧ γ < 1 ∧ γ < s := by
  have hγ_lt1 : γ < 1 := by linarith [criticalOutlierRatio_mem_Ioo.1]
  have hγ_lt_s : γ < s := by linarith [criticalOutlierRatio_mem_Ioo.1]
  have hexp_pos : 0 < rexp (-thm3RateConst * (m : ℝ) * γ ^ 2) := Real.exp_pos _
  have h7_lt : 7 < rexp (thm3RateConst * (m : ℝ) * γ ^ 2) := by
    have h1 : (rexp (-thm3RateConst * (m : ℝ) * γ ^ 2))⁻¹ =
        rexp (thm3RateConst * (m : ℝ) * γ ^ 2) := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [← h1]
    exact (lt_inv_comm₀ (by norm_num) hexp_pos).mpr (by linarith)
  have hexp_gt1 : rexp 1 < rexp (thm3RateConst * (m : ℝ) * γ ^ 2) :=
    (by linarith [Real.exp_one_lt_d9] : rexp 1 < 7).trans h7_lt
  have harg_gt1 : 1 < thm3RateConst * (m : ℝ) * γ ^ 2 := Real.exp_lt_exp.mp hexp_gt1
  have hm0_ne : m ≠ 0 := by
    intro hm0; subst hm0; simp at harg_gt1; norm_num at harg_gt1
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0_ne
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hm_gt_bil : (10 ^ 9 : ℝ) < (m : ℝ) := by
    have h2 : thm3RateConst * (m : ℝ) < (1 / 10 ^ 9 : ℝ) * (m : ℝ) :=
      mul_lt_mul_of_pos_right p_thm3RateConst_lt_inv_billion hm_pos
    have h3 : (1 / 10 ^ 9 : ℝ) * (m : ℝ) * γ ^ 2 ≤ (1 / 10 ^ 9 : ℝ) * (m : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have h4 : thm3RateConst * (m : ℝ) * γ ^ 2 < (1 / 10 ^ 9 : ℝ) * (m : ℝ) * γ ^ 2 :=
      mul_lt_mul_of_pos_right h2 (sq_pos_of_pos hγ)
    linarith
  have hs_ge := criticalOutlierRatio_ge_one_div_million
  have hsm_ge1 : (1 : ℝ) ≤ s * (m : ℝ) := by nlinarith
  exact ⟨hm1, hsm_ge1, hγ_lt1, hγ_lt_s⟩

private lemma p_thm3_hw0_lift {n : ℕ} (e₁ e₂ : Fin n → ℝ) (α ρs : ℝ)
    (h1ρ2 : 0 ≤ 1 - ρs ^ 2) (hden : 0 < α ^ 2 + 2 * ρs) :
    let y₁ := ρs • e₁ + Real.sqrt (1 - ρs ^ 2) • e₂
    let w₀ := Real.sqrt (α ^ 2 + 2 * ρs) • e₁ +
      (Real.sqrt (1 - ρs ^ 2) / Real.sqrt (α ^ 2 + 2 * ρs)) • e₂
    rankOneLift w₀ = α ^ 2 • rankOneLift e₁ + symOuter e₁ y₁ +
      ((1 - ρs ^ 2) / (α ^ 2 + 2 * ρs)) • rankOneLift e₂ := by
  intro y₁ w₀
  set s₁ : ℝ := Real.sqrt (α ^ 2 + 2 * ρs)
  set s₂ : ℝ := Real.sqrt (1 - ρs ^ 2)
  have hs1 : s₁ * s₁ = α ^ 2 + 2 * ρs := Real.mul_self_sqrt hden.le
  have hs2 : s₂ * s₂ = 1 - ρs ^ 2 := Real.mul_self_sqrt h1ρ2
  have hs1_ne : s₁ ≠ 0 := (Real.sqrt_pos.mpr hden).ne'
  have hden_ne : α ^ 2 + 2 * ρs ≠ 0 := hden.ne'
  ext i j
  simp only [w₀, y₁, Matrix.add_apply, Matrix.smul_apply, rankOneLift_apply, symOuter_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  change (s₁ * e₁ i + s₂ / s₁ * e₂ i) * (s₁ * e₁ j + s₂ / s₁ * e₂ j) =
    α ^ 2 * (e₁ i * e₁ j) +
      (e₁ i * (ρs * e₁ j + s₂ * e₂ j) + (ρs * e₁ i + s₂ * e₂ i) * e₁ j) +
      (1 - ρs ^ 2) / (α ^ 2 + 2 * ρs) * (e₂ i * e₂ j)
  calc (s₁ * e₁ i + s₂ / s₁ * e₂ i) * (s₁ * e₁ j + s₂ / s₁ * e₂ j)
      = (s₁ * s₁) * (e₁ i * e₁ j) + (s₁ * (s₂ / s₁)) * (e₁ i * e₂ j + e₂ i * e₁ j) +
          ((s₂ * s₂) / (s₁ * s₁)) * (e₂ i * e₂ j) := by ring
    _ = (α ^ 2 + 2 * ρs) * (e₁ i * e₁ j) + s₂ * (e₁ i * e₂ j + e₂ i * e₁ j) +
          ((1 - ρs ^ 2) / (α ^ 2 + 2 * ρs)) * (e₂ i * e₂ j) := by
        rw [hs1, hs2, mul_div_cancel₀ _ hs1_ne]
    _ = _ := by ring

private lemma p_thm3_events_prob {m n : ℕ} (hm1 : 1 ≤ m) {s γ ρs r₀ : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (hγ : γ ∈ Ioo (0 : ℝ) s) (hγ_lt1 : γ < 1) (hr₀ : 0 < r₀)
    (hrc : thm3RateConst ≤ lemma12Const r₀) (hpsd_c : thm3RateConst ≤ fixedPSDConcConst)
    {x₁ y₁ e₂ : Fin n → ℝ} (hx₁ : dotProduct x₁ x₁ = 1) (hy₁ : dotProduct y₁ y₁ = 1)
    (hx₁y₁ : dotProduct x₁ y₁ = ρs) (he₂ : (rankOneLift e₂).PosSemidef) :
    let H_T0 := symOuter x₁ y₁
    let E₁ : Set (Fin m → Fin n → ℝ) := {a | (∀ i : Fin m, measureOp a H_T0 i ≠ 0) ∧
      ∃ S : Finset (Fin m), S.card = Nat.floor (s * (m : ℝ)) ∧ (S.card : ℝ) ≤ s * (m : ℝ) ∧
        (1 / (m : ℝ)) * ((measureL1On a Sᶜ H_T0 - measureL1On a S H_T0) / frobeniusNorm H_T0) ≤
          Real.sqrt (2 / (1 + ρs ^ 2)) * balanceFun ρs (s - γ) + r₀ * γ / 2}
    let E₂ : Set (Fin m → Fin n → ℝ) :=
      {a | (1 / (m : ℝ)) * measureL1 a (rankOneLift e₂) ≤
        2 * Matrix.traceNorm (rankOneLift e₂)}
    1 - 7 * rexp (-thm3RateConst * (m : ℝ) * γ ^ 2) ≤
      (stdGaussianMatrixMeasure m n).real (E₁ ∩ E₂) := by
  intro H_T0 E₁ E₂
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have hE₁_prob : 1 - 5 * rexp (-thm3RateConst * (m : ℝ) * γ ^ 2) ≤
      (stdGaussianMatrixMeasure m n).real E₁ := by
    have hlem := lemma12_fixed_symOuter_upper_exact_card_of_unit hm1 hx₁ hy₁ hs hγ hr₀
    dsimp only at hlem; rw [hx₁y₁] at hlem
    have hexp : rexp (-lemma12Const r₀ * (m : ℝ) * γ ^ 2) ≤
        rexp (-thm3RateConst * (m : ℝ) * γ ^ 2) := Real.exp_le_exp.mpr <| by
      have hmγ := mul_le_mul_of_nonneg_right hrc (mul_nonneg hm_pos.le (sq_nonneg γ))
      linarith
    linarith
  have hE₂_prob : 1 - 2 * rexp (-thm3RateConst * (m : ℝ) * γ ^ 2) ≤
      (stdGaussianMatrixMeasure m n).real E₂ := by
    have hpsd := measureL1_posSemidef_le_of_fixed hm1 he₂ (δ := 1) ⟨zero_lt_one, le_rfl⟩
    rw [show (1 + (1 : ℝ)) = 2 by norm_num, one_pow, mul_one] at hpsd
    have h1 : thm3RateConst * (m : ℝ) * γ ^ 2 ≤ fixedPSDConcConst * (m : ℝ) := by
      have ha : thm3RateConst * (m : ℝ) * γ ^ 2 ≤ thm3RateConst * (m : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (by nlinarith [hγ.1, hγ_lt1])
          (mul_nonneg thm3RateConst_pos.le hm_pos.le)
      have hb : thm3RateConst * (m : ℝ) * 1 ≤ fixedPSDConcConst * (m : ℝ) := by
        rw [mul_one]; exact mul_le_mul_of_nonneg_right hpsd_c hm_pos.le
      exact ha.trans hb
    have hexp : rexp (-fixedPSDConcConst * (m : ℝ)) ≤
        rexp (-thm3RateConst * (m : ℝ) * γ ^ 2) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hcont (S : Finset (Fin m)) : Continuous (fun a : Fin m → Fin n → ℝ ↦
      (1 / (m : ℝ)) * ((measureL1On a Sᶜ H_T0 - measureL1On a S H_T0) / frobeniusNorm H_T0)) :=
    (((continuous_measureL1On Sᶜ H_T0).sub (continuous_measureL1On S H_T0)).div_const _).const_mul
      _
  have hcont_i (i : Fin m) : Continuous (fun a : Fin m → Fin n → ℝ ↦ measureOp a H_T0 i) := by
    simp only [measureOp_apply, dotProduct, Matrix.mulVec]
    exact continuous_finsetSum Finset.univ fun j _ ↦
      ((continuous_apply j : Continuous (fun v : Fin n → ℝ ↦ v j)).comp
        (continuous_apply i : Continuous (fun a : Fin m → Fin n → ℝ ↦ a i))).mul
        (continuous_finsetSum Finset.univ fun k _ ↦
          ((continuous_apply k : Continuous (fun v : Fin n → ℝ ↦ v k)).comp
            (continuous_apply i :
              Continuous (fun a : Fin m → Fin n → ℝ ↦ a i))).const_mul _)
  have hpart1 : MeasurableSet {a : Fin m → Fin n → ℝ | ∀ i : Fin m, measureOp a H_T0 i ≠ 0} := by
    rw [show {a : Fin m → Fin n → ℝ | ∀ i : Fin m, measureOp a H_T0 i ≠ 0} =
        ⋂ i : Fin m, {a | measureOp a H_T0 i = 0}ᶜ by ext a; simp]
    exact MeasurableSet.iInter fun i ↦
      (measurableSet_eq_fun (hcont_i i).measurable measurable_const).compl
  have hpart2 : MeasurableSet {a : Fin m → Fin n → ℝ | ∃ S : Finset (Fin m),
      S.card = Nat.floor (s * (m : ℝ)) ∧ (S.card : ℝ) ≤ s * (m : ℝ) ∧
      (1 / (m : ℝ)) * ((measureL1On a Sᶜ H_T0 - measureL1On a S H_T0) / frobeniusNorm H_T0) ≤
        Real.sqrt (2 / (1 + ρs ^ 2)) * balanceFun ρs (s - γ) + r₀ * γ / 2} := by
    rw [show {a : Fin m → Fin n → ℝ | ∃ S : Finset (Fin m),
        S.card = Nat.floor (s * (m : ℝ)) ∧ (S.card : ℝ) ≤ s * (m : ℝ) ∧
        (1 / (m : ℝ)) * ((measureL1On a Sᶜ H_T0 - measureL1On a S H_T0) / frobeniusNorm H_T0) ≤
          Real.sqrt (2 / (1 + ρs ^ 2)) * balanceFun ρs (s - γ) + r₀ * γ / 2} =
        ⋃ S : Finset (Fin m), {a | S.card = Nat.floor (s * (m : ℝ)) ∧
          (S.card : ℝ) ≤ s * (m : ℝ) ∧
          (1 / (m : ℝ)) * ((measureL1On a Sᶜ H_T0 - measureL1On a S H_T0) /
            frobeniusNorm H_T0) ≤
            Real.sqrt (2 / (1 + ρs ^ 2)) * balanceFun ρs (s - γ) + r₀ * γ / 2} by ext a; simp]
    refine MeasurableSet.iUnion fun S ↦ ?_
    exact (MeasurableSet.const _).inter
      ((MeasurableSet.const _).inter (isClosed_le (hcont S) continuous_const).measurableSet)
  have hE₁m : MeasurableSet E₁ := hpart1.inter hpart2
  have hE₂m : MeasurableSet E₂ := by
    rw [show E₂ = {a : Fin m → Fin n → ℝ | (1 / (m : ℝ)) *
        measureL1On a Finset.univ (rankOneLift e₂) ≤
        2 * Matrix.traceNorm (rankOneLift e₂)} by
      ext a; simp [E₂, measureL1_def, measureL1On_def]]
    exact (isClosed_le ((continuous_measureL1On Finset.univ (rankOneLift e₂)).const_mul _)
      continuous_const).measurableSet
  have hc1 : (stdGaussianMatrixMeasure m n).real E₁ᶜ ≤
      5 * rexp (-thm3RateConst * (m : ℝ) * γ ^ 2) := by
    rw [measureReal_compl hE₁m, probReal_univ]; linarith
  have hc2 : (stdGaussianMatrixMeasure m n).real E₂ᶜ ≤
      2 * rexp (-thm3RateConst * (m : ℝ) * γ ^ 2) := by
    rw [measureReal_compl hE₂m, probReal_univ]; linarith
  have hu : (stdGaussianMatrixMeasure m n).real (E₁ ∩ E₂)ᶜ ≤
      7 * rexp (-thm3RateConst * (m : ℝ) * γ ^ 2) := by
    rw [Set.compl_inter]
    exact (measureReal_union_le (μ := stdGaussianMatrixMeasure m n) E₁ᶜ E₂ᶜ).trans (by linarith)
  rw [measureReal_compl (hE₁m.inter hE₂m), probReal_univ] at hu
  linarith

private lemma p_thm3_loss_strict {m n : ℕ} (hm1 : 1 ≤ m) {a : Fin m → Fin n → ℝ}
    {S : Finset (Fin m)} {x₀ x₁ y₁ e₂ w : Fin n → ℝ} {s γ ρs r₀ α β : ℝ}
    (hx₁ : dotProduct x₁ x₁ = 1) (hy₁ : dotProduct y₁ y₁ = 1) (hx₁y₁ : dotProduct x₁ y₁ = ρs)
    (he₂ : dotProduct e₂ e₂ = 1) (hρs_mem : ρs ∈ Icc (0 : ℝ) 1)
    (hρs_zero : balanceFun ρs criticalOutlierRatio = 0)
    (hs : criticalOutlierRatio + 2 * γ < s) (hγ : 0 < γ) (hγ_lt_c : γ ≤ 1 - criticalOutlierRatio)
    (hγ_lt_s : γ < s) (hs1 : s < 1) (hr₀ : 0 < r₀) (hr₀_eq : r₀ = robcSlopeConst)
    (hα : 0 < α) (hβ : 0 < β) (hα_sq_inv : 1 / α ^ 2 = r₀ * γ / 4)
    (hHT_ub : (1 / (m : ℝ)) *
      ((measureL1On a Sᶜ (symOuter x₁ y₁) - measureL1On a S (symOuter x₁ y₁)) /
        frobeniusNorm (symOuter x₁ y₁)) ≤
      Real.sqrt (2 / (1 + ρs ^ 2)) * balanceFun ρs (s - γ) + r₀ * γ / 2)
    (hperp_ub : (1 / (m : ℝ)) * measureL1 a (rankOneLift e₂) ≤
      2 * Matrix.traceNorm (rankOneLift e₂))
    (hX_split : rankOneLift w - rankOneLift x₀ =
      β ^ 2 • symOuter x₁ y₁ +
        β ^ 2 • (((1 - ρs ^ 2) / (α ^ 2 + 2 * ρs)) • rankOneLift e₂)) :
    let H_T : Matrix (Fin n) (Fin n) ℝ := β ^ 2 • symOuter x₁ y₁
    let η : Fin m → ℝ := measureOpOn a S H_T
    let b : Fin m → ℝ := fun i ↦ (dotProduct (a i) x₀) ^ 2 + η i
    vecL1 (measureOp a (rankOneLift w) - b) < vecL1 (measureOp a (rankOneLift x₀) - b) := by
  intro H_T η b
  set H_T0 : Matrix (Fin n) (Fin n) ℝ := symOuter x₁ y₁
  set H_perp0 : Matrix (Fin n) (Fin n) ℝ := ((1 - ρs ^ 2) / (α ^ 2 + 2 * ρs)) • rankOneLift e₂
  set H_perp : Matrix (Fin n) (Fin n) ℝ := β ^ 2 • H_perp0
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  have h1ρ2_nn : 0 ≤ 1 - ρs ^ 2 := by nlinarith [hρs_mem.1, hρs_mem.2]
  have hden_pos : 0 < α ^ 2 + 2 * ρs := by nlinarith [sq_pos_of_pos hα, hρs_mem.1]
  have hρs_Icc : ρs ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hρs_mem.1], hρs_mem.2⟩
  have hHT_frob : frobeniusNorm H_T0 = Real.sqrt 2 * Real.sqrt (1 + ρs ^ 2) := by
    rw [frobeniusNorm_symOuter_of_unit hx₁ hy₁, hx₁y₁, Real.sqrt_mul zero_le_two]
  have hHT_frob_pos : 0 < frobeniusNorm H_T0 := frobeniusNorm_symOuter_pos_of_unit hx₁ hy₁
  have hbal_le : balanceFun ρs (s - γ) ≤ -r₀ * γ := by
    have hsγ_ge : criticalOutlierRatio + γ ≤ s - γ := by linarith
    have hanti := antitoneOn_balanceFun hρs_Icc
      ⟨by linarith [criticalOutlierRatio_mem_Ioo.1], by linarith⟩
      ⟨by linarith [criticalOutlierRatio_mem_Ioo.1], by linarith⟩ hsγ_ge
    have hgap := balanceFun_criticalOutlierRatio_sub_ge hρs_Icc ⟨hγ, hγ_lt_c⟩
    rw [hρs_zero, zero_sub, ← robcSlopeConst_def, ← hr₀_eq] at hgap
    linarith
  have hdiff_HT0 : measureL1On a Sᶜ H_T0 - measureL1On a S H_T0 ≤ -(m : ℝ) * r₀ * γ := by
    have h1 := mul_le_mul_of_nonneg_right hHT_ub hHT_frob_pos.le
    have h2 : (1 / (m : ℝ)) *
        ((measureL1On a Sᶜ H_T0 - measureL1On a S H_T0) / frobeniusNorm H_T0) *
        frobeniusNorm H_T0 =
        (1 / (m : ℝ)) * (measureL1On a Sᶜ H_T0 - measureL1On a S H_T0) := by
      field_simp [hHT_frob_pos.ne']
    have h3 : Real.sqrt (2 / (1 + ρs ^ 2)) * frobeniusNorm H_T0 = 2 := by
      rw [hHT_frob, Real.sqrt_div zero_le_two]
      have hs1_pos : 0 < Real.sqrt (1 + ρs ^ 2) := Real.sqrt_pos.mpr (by positivity)
      calc Real.sqrt 2 / Real.sqrt (1 + ρs ^ 2) * (Real.sqrt 2 * Real.sqrt (1 + ρs ^ 2))
          = Real.sqrt 2 * Real.sqrt 2 := by field_simp [hs1_pos.ne']
        _ = 2 := Real.mul_self_sqrt zero_le_two
    have h4 : frobeniusNorm H_T0 * (r₀ * γ / 2) ≤ r₀ * γ := by
      have hf_le2 : frobeniusNorm H_T0 ≤ 2 := frobeniusNorm_symOuter_le_two_of_unit hx₁ hy₁
      nlinarith [mul_nonneg hr₀.le hγ.le]
    have hrhs_le : (Real.sqrt (2 / (1 + ρs ^ 2)) * balanceFun ρs (s - γ) + r₀ * γ / 2) *
        frobeniusNorm H_T0 ≤ -r₀ * γ := by
      rw [add_mul, mul_right_comm, h3]
      linarith
    have hfin := mul_le_mul_of_nonneg_left (h2.symm.trans_le (h1.trans hrhs_le)) hm_pos.le
    rw [← mul_assoc, mul_one_div_cancel hm_pos.ne', one_mul] at hfin
    linarith
  have hperp0_le : measureL1 a H_perp0 ≤ (m : ℝ) * r₀ * γ / 2 := by
    have hcoef_nn : 0 ≤ (1 - ρs ^ 2) / (α ^ 2 + 2 * ρs) := div_nonneg h1ρ2_nn hden_pos.le
    have hcoef_le : (1 - ρs ^ 2) / (α ^ 2 + 2 * ρs) ≤ r₀ * γ / 4 := by
      rw [← hα_sq_inv]
      exact div_le_div₀ zero_le_one (by linarith [sq_nonneg ρs]) (sq_pos_of_pos hα)
        (by linarith [hρs_mem.1])
    have htr : Matrix.traceNorm (rankOneLift e₂) = 1 := by
      rw [traceNorm_rankOneLift, ← dotProduct_self_eq_sum_sq, he₂]
    rw [htr, mul_one] at hperp_ub
    have hL1_e2 : measureL1 a (rankOneLift e₂) ≤ 2 * (m : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hperp_ub hm_pos.le
      rwa [← mul_assoc, mul_one_div_cancel hm_pos.ne', one_mul, mul_comm (m : ℝ) 2] at h1
    rw [show H_perp0 = ((1 - ρs ^ 2) / (α ^ 2 + 2 * ρs)) • rankOneLift e₂ from rfl,
      measureL1_smul, abs_of_nonneg hcoef_nn]
    calc ((1 - ρs ^ 2) / (α ^ 2 + 2 * ρs)) * measureL1 a (rankOneLift e₂)
        ≤ (r₀ * γ / 4) * (2 * (m : ℝ)) :=
          mul_le_mul hcoef_le hL1_e2 (by rw [measureL1_eq_vecL1]; exact vecL1_nonneg _)
            (by positivity)
      _ = (m : ℝ) * r₀ * γ / 2 := by ring
  have hdiff_X : measureOp a (rankOneLift w) - b =
      measureOp a (H_T + H_perp) - measureOpOn a S H_T := by
    ext i
    simp only [b, Pi.sub_apply, η]
    rw [← measureOp_rankOneLift a x₀ i, sub_add_eq_sub_sub, ← Pi.sub_apply, ← measureOp_sub,
      hX_split]
  have hdiff_X0 : vecL1 (measureOp a (rankOneLift x₀) - b) = β ^ 2 * measureL1On a S H_T0 := by
    have h1 : measureOp a (rankOneLift x₀) - b = -η := by
      ext i; rw [Pi.sub_apply, measureOp_rankOneLift]; simp [b]
    rw [h1, vecL1_neg, show η = measureOpOn a S (β ^ 2 • H_T0) from rfl, vecL1_def,
      ← Finset.sum_add_sum_compl S]
    have hSc : ∑ i ∈ Sᶜ, |measureOpOn a S (β ^ 2 • H_T0) i| = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [Finset.mem_compl.mp hi]
    rw [hSc, add_zero]
    have hS_eq : ∑ i ∈ S, |measureOpOn a S (β ^ 2 • H_T0) i| =
        measureL1On a S (β ^ 2 • H_T0) := by
      rw [measureL1On_def]; exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
    rw [hS_eq, measureL1On_smul, abs_of_pos (sq_pos_of_pos hβ)]
  have hhat_le : vecL1 (measureOp a (rankOneLift w) - b) ≤
      β ^ 2 * (measureL1On a Sᶜ H_T0 + measureL1 a H_perp0) := by
    rw [hdiff_X, vecL1_def, ← Finset.sum_add_sum_compl S]
    have hpt_S : ∑ i ∈ S, |(measureOp a (H_T + H_perp) - measureOpOn a S H_T) i| =
        β ^ 2 * measureL1On a S H_perp0 := by
      have h1 : ∑ i ∈ S, |(measureOp a (H_T + H_perp) - measureOpOn a S H_T) i| =
          measureL1On a S H_perp := by
        rw [measureL1On_def]; exact Finset.sum_congr rfl fun i hi ↦ by simp [measureOp_add, hi]
      rw [h1]; dsimp only [H_perp]; rw [measureL1On_smul, abs_of_pos (sq_pos_of_pos hβ)]
    have hpt_Sc : ∑ i ∈ Sᶜ, |(measureOp a (H_T + H_perp) - measureOpOn a S H_T) i| ≤
        β ^ 2 * measureL1On a Sᶜ H_T0 + β ^ 2 * measureL1On a Sᶜ H_perp0 := by
      have h1 : ∑ i ∈ Sᶜ, |(measureOp a (H_T + H_perp) - measureOpOn a S H_T) i| ≤
          measureL1On a Sᶜ H_T + measureL1On a Sᶜ H_perp := by
        rw [measureL1On_def, measureL1On_def, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        simp only [Pi.sub_apply, measureOpOn_apply, Finset.mem_compl.mp hi, ↓reduceIte, sub_zero,
          measureOp_add, Pi.add_apply]
        exact abs_add_le _ _
      dsimp only [H_T, H_perp] at h1
      rwa [measureL1On_smul, measureL1On_smul, abs_of_pos (sq_pos_of_pos hβ)] at h1
    have hsum_perp := measureL1On_add_compl a S H_perp0
    linarith [show β ^ 2 * (measureL1On a S H_perp0 + measureL1On a Sᶜ H_perp0) =
      β ^ 2 * measureL1 a H_perp0 by rw [hsum_perp]]
  have hsum_neg : measureL1On a Sᶜ H_T0 - measureL1On a S H_T0 + measureL1 a H_perp0 < 0 := by
    have hmγ_pos : 0 < (m : ℝ) * r₀ * γ := mul_pos (mul_pos hm_pos hr₀) hγ
    linarith
  have hstrict :
      β ^ 2 * measureL1On a Sᶜ H_T0 + β ^ 2 * measureL1 a H_perp0 <
        β ^ 2 * measureL1On a S H_T0 := by
    have h1 := mul_neg_of_pos_of_neg (sq_pos_of_pos hβ) hsum_neg
    rw [mul_add, mul_sub] at h1
    linarith
  rw [mul_add] at hhat_le
  linarith

/-! ### 2. Adversarial Recovery Failure Above `criticalOutlierRatio` (Theorem 3) -/

/-- **Adversarial Recovery Failure Above `criticalOutlierRatio`**:
for `n ≥ 2`, nonzero `x₀ : Fin n → ℝ`, `γ > 0`, and `s ∈ (criticalOutlierRatio + 2 γ, 1)`, under
`stdGaussianMatrixMeasure m n`, with probability at least
`1 - 7 * exp (-thm3RateConst * m * γ²)` there exist an outlier support `S` of exact cardinality
`⌊s m⌋₊` (`1 ≤ S.card ≤ s m`), a nonzero sparse outlier `η` supported on `S` (chosen adaptively
from `a` and `x₀`), and noiseless corrupted measurements `bᵢ = ⟨aᵢ, x₀⟩² + ηᵢ` such that
`rankOneLift x₀` fails to minimize the Robust-PhaseLift objective (being strictly beaten by a
rank-one PSD matrix `X_hat ≠ rankOneLift x₀`). -/
theorem theorem3_counterexample_recovery_failure {m n : ℕ} (hn : 2 ≤ n) {s γ : ℝ} (hγ : 0 < γ)
    (hs : criticalOutlierRatio + 2 * γ < s) (hs1 : s < 1) (x₀ : Fin n → ℝ) (hx₀ : x₀ ≠ 0) :
    1 - 7 * rexp (-thm3RateConst * (m : ℝ) * γ ^ 2) ≤
      (stdGaussianMatrixMeasure m n).real {a |
        ∃ (S : Finset (Fin m)) (η b : Fin m → ℝ),
          S.Nonempty ∧
          S.card = Nat.floor (s * (m : ℝ)) ∧
          (S.card : ℝ) ≤ s * (m : ℝ) ∧
          (∀ i ∉ S, η i = 0) ∧
          (∀ i ∈ S, η i ≠ 0) ∧
          (∀ i : Fin m, b i = (dotProduct (a i) x₀) ^ 2 + η i) ∧
          (¬ IsRobustPhaseLiftMinimizer a b (rankOneLift x₀)) ∧
          ∃ X_hat : Matrix (Fin n) (Fin n) ℝ,
            X_hat.PosSemidef ∧ X_hat ≠ rankOneLift x₀ ∧
            vecL1 (measureOp a X_hat - b) < vecL1 (measureOp a (rankOneLift x₀) - b)} := by
  by_cases htriv : 1 - 7 * rexp (-thm3RateConst * (m : ℝ) * γ ^ 2) ≤ 0
  · exact htriv.trans measureReal_nonneg
  push Not at htriv
  obtain ⟨hm1, hsm_ge1, hγ_lt1, hγ_lt_s⟩ := p_thm3_m_ge_one_of_prob_pos hγ hs hs1 htriv
  have hs_pos : 0 < s := hγ.trans hγ_lt_s
  have hγ_lt_c : γ ≤ 1 - criticalOutlierRatio := by linarith
  let e₁ : Fin n → ℝ := unitDir x₀
  have he₁ : dotProduct e₁ e₁ = 1 := dotProduct_unitDir_self hx₀
  let e₁E : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 e₁
  have hcard_lt : ({e₁E} : Finset (EuclideanSpace ℝ (Fin n))).card <
      Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [Finset.card_singleton, finrank_euclideanSpace_fin]; exact hn
  obtain ⟨e₂E, he₂_norm, he₂_orth⟩ :=
    TauCeti.exists_norm_eq_one_forall_inner_eq_zero_of_card_lt_finrank ({e₁E} : Finset _) hcard_lt
  let e₂ : Fin n → ℝ := e₂E.ofLp
  have he₂ : dotProduct e₂ e₂ = 1 := by
    have hsq := EuclideanSpace.norm_sq_eq e₂E; rw [he₂_norm, one_pow] at hsq
    rw [dotProduct_self_eq_sum_sq]; simpa [e₂, Real.norm_eq_abs, sq_abs] using hsq.symm
  have he₁₂ : dotProduct e₁ e₂ = 0 := by
    have hi := he₂_orth e₁E (Finset.mem_singleton_self e₁E)
    rw [PiLp.inner_apply] at hi
    simpa [dotProduct, e₁E, e₂, mul_comm] using hi
  obtain ⟨ρs, hρs_mem, hρs_zero⟩ := exists_rho_balanceFun_criticalOutlierRatio_eq_zero
  let x₁ : Fin n → ℝ := e₁
  let y₁ : Fin n → ℝ := ρs • e₁ + Real.sqrt (1 - ρs ^ 2) • e₂
  have hx₁ : dotProduct x₁ x₁ = 1 := he₁
  have h1ρ2_nn : 0 ≤ 1 - ρs ^ 2 := by nlinarith [hρs_mem.1, hρs_mem.2]
  have hy₁ : dotProduct y₁ y₁ = 1 := by
    dsimp [y₁]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      he₁, he₂, he₁₂, dotProduct_comm e₂ e₁]
    ring_nf; rw [Real.sq_sqrt h1ρ2_nn]; ring
  have hx₁y₁ : dotProduct x₁ y₁ = ρs := by
    dsimp [x₁, y₁]
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, he₁, he₁₂]; ring
  set r₀ : ℝ := robcSlopeConst
  have hr₀ : 0 < r₀ := robcSlopeConst_pos
  set α : ℝ := 2 / Real.sqrt (r₀ * γ)
  have hα : 0 < α := div_pos zero_lt_two (Real.sqrt_pos.mpr (mul_pos hr₀ hγ))
  have hα_sq_inv : 1 / α ^ 2 = r₀ * γ / 4 := by
    dsimp [α]; rw [div_pow, Real.sq_sqrt (mul_pos hr₀ hγ).le]
    field_simp [hr₀.ne', hγ.ne']; norm_num
  set β : ℝ := vecNorm x₀ / α
  have hβ : 0 < β := div_pos (div_pos_iff.mpr (Or.inl ⟨by
    exact lt_of_le_of_ne (by rw [vecNorm_def]; exact Real.sqrt_nonneg _)
      (Ne.symm fun h0 ↦ hx₀ <| by
        have hsq : dotProduct x₀ x₀ = 0 := by rw [← vecNorm_sq, h0, sq, mul_zero]
        rw [dotProduct_self_eq_sum_sq, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
          at hsq
        ext i; exact sq_eq_zero_iff.mp (hsq i (Finset.mem_univ i))),
    zero_lt_one⟩) |>.trans_eq (div_one _)) hα
  have hβα : β * α = vecNorm x₀ := by dsimp [β]; field_simp [hα.ne']
  have hden_pos : 0 < α ^ 2 + 2 * ρs := by nlinarith [sq_pos_of_pos hα, hρs_mem.1]
  let H_T0 : Matrix (Fin n) (Fin n) ℝ := symOuter x₁ y₁
  let H_perp0 : Matrix (Fin n) (Fin n) ℝ := ((1 - ρs ^ 2) / (α ^ 2 + 2 * ρs)) • rankOneLift e₂
  let w₀ : Fin n → ℝ := Real.sqrt (α ^ 2 + 2 * ρs) • e₁ +
    (Real.sqrt (1 - ρs ^ 2) / Real.sqrt (α ^ 2 + 2 * ρs)) • e₂
  have hw₀_lift : rankOneLift w₀ = α ^ 2 • rankOneLift e₁ + H_T0 + H_perp0 :=
    p_thm3_hw0_lift e₁ e₂ α ρs h1ρ2_nn hden_pos
  let w : Fin n → ℝ := β • w₀
  let X_hat : Matrix (Fin n) (Fin n) ℝ := rankOneLift w
  have hx₀_eq : x₀ = (β * α) • e₁ := by
    have hx₀_norm_ne : vecNorm x₀ ≠ 0 := fun h0 ↦ hx₀ <| by
      have hsq : dotProduct x₀ x₀ = 0 := by rw [← vecNorm_sq, h0, sq, mul_zero]
      rw [dotProduct_self_eq_sum_sq, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
        at hsq
      ext i; exact sq_eq_zero_iff.mp (hsq i (Finset.mem_univ i))
    rw [hβα, show e₁ = unitDir x₀ from rfl, unitDir_of_ne_zero hx₀, smul_smul,
      mul_inv_cancel₀ hx₀_norm_ne, one_smul]
  have hX_split : X_hat - rankOneLift x₀ = β ^ 2 • H_T0 + β ^ 2 • H_perp0 := by
    have hX_eq : X_hat = β ^ 2 • rankOneLift w₀ := by
      ext i j; simp [X_hat, w, rankOneLift_apply]; ring
    have hX0_eq : rankOneLift x₀ = β ^ 2 • (α ^ 2 • rankOneLift e₁) := by
      ext i j; conv_lhs => rw [hx₀_eq]
      simp [rankOneLift_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hX_eq, hX0_eq, hw₀_lift, smul_add, smul_add]; abel
  have hinter := p_thm3_events_prob hm1 ⟨hs_pos, hs1⟩ ⟨hγ, hγ_lt_s⟩ hγ_lt1 hr₀
    (by rw [thm3RateConst_def]; exact min_le_left _ _)
    (by rw [thm3RateConst_def]; exact min_le_right _ _)
    hx₁ hy₁ hx₁y₁ (posSemidef_rankOneLift e₂)
  refine hinter.trans (measureReal_mono ?_)
  rintro a ⟨⟨hnez, S, hScard, hSle, hHT_ub⟩, hperp_ub⟩
  have hSne : S.Nonempty := Finset.card_pos.mp (hScard ▸ Nat.floor_pos.mpr hsm_ge1)
  let H_T : Matrix (Fin n) (Fin n) ℝ := β ^ 2 • H_T0
  let η : Fin m → ℝ := measureOpOn a S H_T
  let b : Fin m → ℝ := fun i ↦ (dotProduct (a i) x₀) ^ 2 + η i
  have hη_supp : ∀ i ∉ S, η i = 0 := fun i hi ↦ by simp [η, hi]
  have hη_nz : ∀ i ∈ S, η i ≠ 0 := fun i hi ↦ by
    simpa only [η, H_T, measureOpOn_apply, hi, ↓reduceIte, measureOp_smul, Pi.smul_apply,
      smul_eq_mul] using mul_ne_zero (sq_pos_of_pos hβ).ne' (hnez i)
  have hloss_lt := p_thm3_loss_strict hm1 hx₁ hy₁ hx₁y₁ he₂ hρs_mem hρs_zero hs hγ hγ_lt_c
    hγ_lt_s hs1 hr₀ rfl hα hβ hα_sq_inv hHT_ub hperp_ub hX_split
  have hnot_min : ¬ IsRobustPhaseLiftMinimizer a b (rankOneLift x₀) := by
    intro hmin
    exact absurd ((isRobustPhaseLiftMinimizer_iff.mp hmin).2 X_hat (posSemidef_rankOneLift w))
      (not_le_of_gt hloss_lt)
  have hne : X_hat ≠ rankOneLift x₀ := fun h ↦ by
    change vecL1 (measureOp a X_hat - b) < _ at hloss_lt
    rw [h] at hloss_lt
    exact lt_irrefl _ hloss_lt
  exact ⟨S, η, b, hSne, hScard, hSle, hη_supp, hη_nz, fun i ↦ rfl, hnot_min,
    X_hat, posSemidef_rankOneLift w, hne, hloss_lt⟩

/-! ### 3. Boundary Counterexamples (`n = 1` and `x₀ = 0`) Explaining Theorem 3 Hypotheses -/

/-- **One-dimensional boundary counterexample to Theorem 3 (`n = 1`)**: there exists
`s₁ ∈ (criticalOutlierRatio, 3 / 20)` above the critical threshold such that at `n = 1`, for every
`m ≥ 1`, with probability at least `1 - 5 exp (-c₁ m)`, for EVERY `x₀ : Fin 1 → ℝ` and EVERY
adversarial outlier `η` with `|supp η| ≤ s₁ m` (without Rademacher signs), `rankOneLift x₀` is
the unique global Robust-PhaseLift minimizer. -/
theorem theorem3_boundary_dim_one :
    ∃ s₁ ∈ Ioo criticalOutlierRatio (3 / 20), ∃ c_1d : ℝ, 0 < c_1d ∧
      ∀ (m : ℕ), 1 ≤ m →
        1 - 5 * rexp (-c_1d * (m : ℝ)) ≤
          (stdGaussianMatrixMeasure m 1).real {a |
            ∀ (x₀ : Fin 1 → ℝ) (S : Finset (Fin m)), (S.card : ℝ) ≤ s₁ * (m : ℝ) →
              ∀ (η : Fin m → ℝ), (∀ i ∉ S, η i = 0) →
                let b : Fin m → ℝ := fun i ↦ (dotProduct (a i) x₀) ^ 2 + η i
                IsRobustPhaseLiftMinimizer a b (rankOneLift x₀) ∧
                  ∀ X_hat : Matrix (Fin 1) (Fin 1) ℝ,
                    IsRobustPhaseLiftSuboptimal a b x₀ X_hat → X_hat = rankOneLift x₀} := by
  obtain ⟨s₀, hs₀_mem, hbal1_pos⟩ := exists_outlierRatio_gt_criticalOutlierRatio_balanceFun_one_pos
  let γ₁ : ℝ :=
    min (criticalOutlierRatio / 2) (min ((s₀ - criticalOutlierRatio) / 2) (balanceFun 1 s₀))
  have hγ₁_pos : 0 < γ₁ := lt_min (half_pos criticalOutlierRatio_mem_Ioo.1)
    (lt_min (half_pos (sub_pos.mpr hs₀_mem.1)) hbal1_pos)
  have hγ₁_c : γ₁ < criticalOutlierRatio :=
    (min_le_left _ _).trans_lt (half_lt_self criticalOutlierRatio_mem_Ioo.1)
  have hγ₁_s₀ : γ₁ < s₀ - criticalOutlierRatio :=
    (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt
      (half_lt_self (sub_pos.mpr hs₀_mem.1)))
  have hγ₁_bal : γ₁ ≤ balanceFun 1 s₀ := (min_le_right _ _).trans (min_le_right _ _)
  let s₁ : ℝ := s₀ - γ₁
  have hs₁_mem : s₁ ∈ Ioo criticalOutlierRatio (3 / 20) := ⟨by linarith, by linarith [hs₀_mem.2]⟩
  refine ⟨s₁, hs₁_mem, lemma3RateConst * γ₁ ^ 2,
    mul_pos lemma3RateConst_pos (sq_pos_of_pos hγ₁_pos), fun m hm1 ↦ ?_⟩
  let u : Fin 1 → ℝ := fun _ ↦ 1
  have hu : dotProduct u u = 1 := by simp [u, dotProduct]
  have hlem3 := lemma3_fixed_symOuter_robc_parts_of_unit (m := m) hu hu s₁ ⟨hγ₁_pos, hγ₁_c⟩
  dsimp only at hlem3
  rw [hu, one_pow, show (1 : ℝ) + 1 = 2 by norm_num, div_self two_ne_zero, Real.sqrt_one,
    one_mul, one_mul, show s₁ + γ₁ = s₀ by dsimp [s₁]; ring,
    show -lemma3RateConst * (m : ℝ) * γ₁ ^ 2 = -(lemma3RateConst * γ₁ ^ 2) * (m : ℝ) by ring]
    at hlem3
  refine hlem3.trans (measureReal_mono (h₂ := measure_ne_top _ _) ?_)
  intro a ha x₀ S hS η hη_supp
  have hfrob : frobeniusNorm (symOuter u u) = 2 := by
    rw [frobeniusNorm_symOuter_of_unit hu hu, hu]
    rw [show (2 : ℝ) * (1 + 1 ^ 2) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hmargin : balanceFun 1 s₀ - robcSlopeConst * γ₁ / 4 > 0 := by
    have hlt := robcSlopeConst_bounds.2; nlinarith [robcSlopeConst_pos, hγ₁_bal]
  have hrobc_u : balanceFun 1 s₀ - robcSlopeConst * γ₁ / 4 ≤
      (1 / (m : ℝ)) * (measureL1On a Sᶜ (rankOneLift u) - measureL1On a S (rankOneLift u)) := by
    obtain ⟨hlo, hhi⟩ := ha S hS
    have hsym_eq : symOuter u u = (2 : ℝ) • rankOneLift u := by
      ext i j; simp [symOuter_apply, rankOneLift_apply, two_mul]
    rw [hfrob, hsym_eq, measureL1On_smul, abs_of_pos zero_lt_two] at hlo hhi
    have hlo' : balanceH1 1 s₀ - robcSlopeConst * γ₁ / 8 ≤
        (1 / (m : ℝ)) * measureL1On a Sᶜ (rankOneLift u) := by linarith
    have hhi' : (1 / (m : ℝ)) * measureL1On a S (rankOneLift u) ≤
        balanceH2 1 s₀ + robcSlopeConst * γ₁ / 8 := by linarith
    rw [balanceFun_def]
    linarith [show (1 / (m : ℝ)) * (measureL1On a Sᶜ (rankOneLift u) -
        measureL1On a S (rankOneLift u)) =
      (1 / (m : ℝ)) * measureL1On a Sᶜ (rankOneLift u) -
        (1 / (m : ℝ)) * measureL1On a S (rankOneLift u) by ring]
  let b : Fin m → ℝ := fun i ↦ (dotProduct (a i) x₀) ^ 2 + η i
  have hsub_eq : ∀ X_hat : Matrix (Fin 1) (Fin 1) ℝ,
      IsRobustPhaseLiftSuboptimal a b x₀ X_hat → X_hat = rankOneLift x₀ := by
    intro X_hat hsub
    have hcone :=
      measureL1On_compl_sub_measureL1On_le (ξ := 0) hη_supp (fun i ↦ by simp [b])
        (isRobustPhaseLiftSuboptimal_iff.mp hsub).2
    simp only [vecL1On_def, Pi.zero_apply, abs_zero, Finset.sum_const_zero, mul_zero] at hcone
    set H := X_hat - rankOneLift x₀
    set c := H 0 0
    have hH_eq : H = c • rankOneLift u := by
      ext i j; fin_cases i; fin_cases j; simp [c, rankOneLift_apply, u]
    rw [hH_eq, measureL1On_smul, measureL1On_smul] at hcone
    have h1 : |c| * (balanceFun 1 s₀ - robcSlopeConst * γ₁ / 4) ≤ 0 := by
      have hmul := mul_le_mul_of_nonneg_left hrobc_u (abs_nonneg c)
      have hdiv : |c| * ((1 / (m : ℝ)) *
          (measureL1On a Sᶜ (rankOneLift u) - measureL1On a S (rankOneLift u))) =
          (1 / (m : ℝ)) * (|c| * measureL1On a Sᶜ (rankOneLift u) -
            |c| * measureL1On a S (rankOneLift u)) := by ring
      rw [hdiv] at hmul
      exact hmul.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hcone)
    have hc0 : |c| = 0 := le_antisymm (nonpos_of_mul_nonpos_left h1 hmargin) (abs_nonneg c)
    rw [abs_eq_zero] at hc0
    exact sub_eq_zero.mp (by change H = 0; rw [hH_eq, hc0, zero_smul])
  refine ⟨?_, hsub_eq⟩
  rw [isRobustPhaseLiftMinimizer_iff]
  refine ⟨posSemidef_rankOneLift x₀, fun X hX ↦ ?_⟩
  by_contra hlt; push Not at hlt
  have hXeq := hsub_eq X (isRobustPhaseLiftSuboptimal_iff.mpr ⟨hX, hlt.le⟩)
  rw [hXeq] at hlt; exact lt_irrefl _ hlt

private lemma p_thm3_zero_signal_det {m n : ℕ} {a : Fin m → Fin n → ℝ}
    {S : Finset (Fin m)} {η : Fin m → ℝ} (hη_supp : ∀ i ∉ S, η i = 0)
    {s₀ : ℝ} (hbal1_pos : 0 < balanceFun 1 s₀)
    (hunit_robc : ∀ v : Fin n → ℝ, dotProduct v v = 1 →
      (balanceFun 1 s₀ / 2) * 1 ≤
        (1 / (m : ℝ)) * (measureL1On a Sᶜ (rankOneLift v) - measureL1On a S (rankOneLift v))) :
    IsRobustPhaseLiftMinimizer a η (rankOneLift (0 : Fin n → ℝ)) ∧
      ∀ X_hat : Matrix (Fin n) (Fin n) ℝ,
        IsRobustPhaseLiftSuboptimal a η 0 X_hat → X_hat = rankOneLift (0 : Fin n → ℝ) := by
  have hsub_eq : ∀ X_hat : Matrix (Fin n) (Fin n) ℝ,
      IsRobustPhaseLiftSuboptimal a η 0 X_hat → X_hat = rankOneLift (0 : Fin n → ℝ) := by
    intro X_hat hsub
    obtain ⟨hX_psd, hopt⟩ := isRobustPhaseLiftSuboptimal_iff.mp hsub
    have hrank0 : rankOneLift (0 : Fin n → ℝ) = 0 := by ext i j; simp
    have hcone :=
      measureL1On_compl_sub_measureL1On_le (ξ := 0) hη_supp (fun i ↦ by simp) hopt
    simp only [hrank0, sub_zero, vecL1On_def, Pi.zero_apply, abs_zero, Finset.sum_const_zero,
      mul_zero] at hcone
    have hHerm := hX_psd.isHermitian
    have hX_sum : ∀ i : Fin m, measureOp a X_hat i =
        ∑ k : Fin n, hHerm.eigenvalues k *
          measureOp a (rankOneLift ⇑(hHerm.eigenvectorBasis k)) i := fun i ↦ by
      rw [measureOp_eq_matInner, isHermitian_matInner_eq_sum_eigenvalues hHerm (rankOneLift (a i))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [measureOp_rankOneLift, rankOneLift_def, vecOuter_mulVec, dotProduct_smul, smul_eq_mul,
        dotProduct_comm _ (a i), sq]
    have hX_l1 (T : Finset (Fin m)) : measureL1On a T X_hat =
        ∑ k : Fin n, hHerm.eigenvalues k *
          measureL1On a T (rankOneLift ⇑(hHerm.eigenvectorBasis k)) := by
      rw [measureL1On_def]; simp_rw [hX_sum]
      have hterm : ∀ i ∈ T,
          |∑ k : Fin n, hHerm.eigenvalues k *
            measureOp a (rankOneLift ⇑(hHerm.eigenvectorBasis k)) i| =
          ∑ k : Fin n, hHerm.eigenvalues k *
            |measureOp a (rankOneLift ⇑(hHerm.eigenvectorBasis k)) i| := fun i _ ↦ by
        have hnn : ∀ k : Fin n, 0 ≤ hHerm.eigenvalues k *
            measureOp a (rankOneLift ⇑(hHerm.eigenvectorBasis k)) i := fun k ↦ by
          rw [measureOp_rankOneLift]; exact mul_nonneg (hX_psd.eigenvalues_nonneg k) (sq_nonneg _)
        rw [abs_of_nonneg (Finset.sum_nonneg fun k _ ↦ hnn k)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [measureOp_rankOneLift, abs_of_nonneg (sq_nonneg _)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.mul_sum, measureL1On_def]
    have htr_le0 : (balanceFun 1 s₀ / 2) * Matrix.traceNorm X_hat ≤ 0 := by
      rw [hHerm.traceNorm_eq_sum_abs_eigenvalues, Finset.mul_sum]
      have hsum_le : ∑ k : Fin n, (balanceFun 1 s₀ / 2) * |hHerm.eigenvalues k| ≤
          (1 / (m : ℝ)) * (measureL1On a Sᶜ X_hat - measureL1On a S X_hat) := by
        rw [hX_l1 Sᶜ, hX_l1 S, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [abs_of_nonneg (hX_psd.eigenvalues_nonneg k), ← mul_sub, ← mul_left_comm]
        have hk_unit : dotProduct (⇑(hHerm.eigenvectorBasis k))
            (⇑(hHerm.eigenvectorBasis k)) = 1 := by
          have h1 : ⟪hHerm.eigenvectorBasis k, hHerm.eigenvectorBasis k⟫_ℝ = 1 := by
            rw [real_inner_self_eq_norm_sq, hHerm.eigenvectorBasis.orthonormal.1 k, one_pow]
          rw [PiLp.inner_apply] at h1
          simpa only [dotProduct, RCLike.inner_apply, conj_trivial, mul_comm] using h1
        have hu_k := hunit_robc _ hk_unit
        rw [mul_one] at hu_k
        have hmul := mul_le_mul_of_nonneg_left hu_k (hX_psd.eigenvalues_nonneg k)
        linarith
      exact hsum_le.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hcone)
    have htr0 : Matrix.traceNorm X_hat = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right htr_le0 (half_pos hbal1_pos))
        (Matrix.traceNorm_nonneg X_hat)
    rw [hrank0]; exact Matrix.traceNorm_eq_zero_iff.mp htr0
  rw [isRobustPhaseLiftMinimizer_iff]
  refine ⟨⟨posSemidef_rankOneLift 0, fun X hX ↦ ?_⟩, hsub_eq⟩
  by_contra hlt; push Not at hlt
  have hXeq := hsub_eq X (isRobustPhaseLiftSuboptimal_iff.mpr ⟨hX, hlt.le⟩)
  rw [hXeq] at hlt; exact lt_irrefl _ hlt

/-- **Zero-signal boundary counterexample to Theorem 3 (`x₀ = 0`)**: there exists
`s₁ ∈ (criticalOutlierRatio, 3 / 20)` above the critical threshold such that at `x₀ = 0`, for all
`m, n` with `C₀ n ≤ m`, with probability at least `1 - 7 exp (-c₀ m)`, for EVERY outlier support
`|S| ≤ s₁ m` and EVERY outlier `η` supported on `S` (without Rademacher signs), `0 = rankOneLift 0`
is the unique global Robust-PhaseLift minimizer. -/
theorem theorem3_boundary_zero_signal :
    ∃ s₁ ∈ Ioo criticalOutlierRatio (3 / 20), ∃ C_0 c_0 : ℝ, 0 < C_0 ∧ 0 < c_0 ∧
      ∀ {m n : ℕ}, C_0 * (n : ℝ) ≤ (m : ℝ) →
        1 - 7 * rexp (-c_0 * (m : ℝ)) ≤
          (stdGaussianMatrixMeasure m n).real {a |
            ∀ (S : Finset (Fin m)), (S.card : ℝ) ≤ s₁ * (m : ℝ) →
              ∀ (η : Fin m → ℝ), (∀ i ∉ S, η i = 0) →
                IsRobustPhaseLiftMinimizer a η (rankOneLift (0 : Fin n → ℝ)) ∧
                  ∀ X_hat : Matrix (Fin n) (Fin n) ℝ,
                    IsRobustPhaseLiftSuboptimal a η 0 X_hat →
                      X_hat = rankOneLift (0 : Fin n → ℝ)} := by
  obtain ⟨s₀, hs₀_mem, hbal1_pos⟩ := exists_outlierRatio_gt_criticalOutlierRatio_balanceFun_one_pos
  let γ₁ : ℝ :=
    min (criticalOutlierRatio / 2) (min ((s₀ - criticalOutlierRatio) / 2) (balanceFun 1 s₀))
  have hγ₁_pos : 0 < γ₁ := lt_min (half_pos criticalOutlierRatio_mem_Ioo.1)
    (lt_min (half_pos (sub_pos.mpr hs₀_mem.1)) hbal1_pos)
  have hγ₁_c : γ₁ < criticalOutlierRatio :=
    (min_le_left _ _).trans_lt (half_lt_self criticalOutlierRatio_mem_Ioo.1)
  have hγ₁_s₀ : γ₁ < s₀ - criticalOutlierRatio :=
    (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt
      (half_lt_self (sub_pos.mpr hs₀_mem.1)))
  have hγ₁_bal : γ₁ ≤ balanceFun 1 s₀ := (min_le_right _ _).trans (min_le_right _ _)
  let s₁ : ℝ := s₀ - γ₁
  have hs₁_mem : s₁ ∈ Ioo criticalOutlierRatio (3 / 20) := ⟨by linarith, by linarith [hs₀_mem.2]⟩
  let ε : ℝ := min 1 (balanceFun 1 s₀ / 24)
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hbal1_pos (by norm_num))
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_le_bal : ε ≤ balanceFun 1 s₀ / 24 := min_le_right _ _
  let r_net : ℝ := lemma3RateConst * γ₁ ^ 2
  have hr_net : 0 < r_net := mul_pos lemma3RateConst_pos (sq_pos_of_pos hγ₁_pos)
  let C_0 : ℝ := max (4 * upperNuclearRIPConstC) (2 * max 1 (Real.log (3 / ε)) / r_net)
  let c_0 : ℝ := min (upperNuclearRIPConstc / 4) (r_net / 2)
  have hC₀_pos : 0 < C_0 := lt_max_of_lt_left (mul_pos (by norm_num) upperNuclearRIPConstC_pos)
  have hc₀_pos : 0 < c_0 :=
    lt_min (div_pos upperNuclearRIPConstc_pos (by norm_num)) (half_pos hr_net)
  refine ⟨s₁, hs₁_mem, C_0, c_0, hC₀_pos, hc₀_pos, fun {m n} hm_ge ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have huniv : {a : Fin m → Fin 0 → ℝ |
        ∀ (S : Finset (Fin m)), (S.card : ℝ) ≤ s₁ * (m : ℝ) →
          ∀ (η : Fin m → ℝ), (∀ i ∉ S, η i = 0) →
            IsRobustPhaseLiftMinimizer a η (rankOneLift (0 : Fin 0 → ℝ)) ∧
              ∀ X_hat : Matrix (Fin 0) (Fin 0) ℝ,
                IsRobustPhaseLiftSuboptimal a η 0 X_hat →
                  X_hat = rankOneLift (0 : Fin 0 → ℝ)} = Set.univ := by
      ext a; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro S _ η _
      rw [isRobustPhaseLiftMinimizer_iff]
      refine ⟨⟨posSemidef_rankOneLift 0, fun X _ ↦ ?_⟩, fun X _ ↦ Subsingleton.elim _ _⟩
      rw [(Subsingleton.elim X (rankOneLift 0) : X = rankOneLift 0)]
    rw [huniv, probReal_univ]; linarith [Real.exp_pos (-c_0 * (m : ℝ))]
  have hm_pos_real : (0 : ℝ) < m := (mul_pos hC₀_pos (Nat.cast_pos.mpr hn_pos)).trans_le hm_ge
  have hm1 : 1 ≤ m := by
    by_contra h0; have hm0 : m = 0 := by omega
    subst hm0; simp at hm_pos_real
  have hm_rip : upperNuclearRIPConstC * (n : ℝ) / (1 / 2 : ℝ) ^ 2 ≤ (m : ℝ) := by
    have hC : 4 * upperNuclearRIPConstC ≤ C_0 := le_max_left _ _
    rw [show upperNuclearRIPConstC * (n : ℝ) / (1 / 2 : ℝ) ^ 2 =
        4 * upperNuclearRIPConstC * (n : ℝ) by ring]
    exact (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg n)).trans hm_ge
  have hE₁ : 1 - 2 * rexp (-c_0 * (m : ℝ)) ≤
      (stdGaussianMatrixMeasure m n).real {a | HasUpperNuclearRIP a (1 + 1 / 2)} := by
    have hrip := lemma11_upperNuclearRIP hm1 ⟨by norm_num, by norm_num⟩ hm_rip
    have hc : c_0 ≤ upperNuclearRIPConstc / 4 := min_le_left _ _
    have hexp : rexp (-upperNuclearRIPConstc * (m : ℝ) * (1 / 2 : ℝ) ^ 2) ≤
        rexp (-c_0 * (m : ℝ)) := Real.exp_le_exp.mpr <| by
      rw [show -upperNuclearRIPConstc * (m : ℝ) * (1 / 2 : ℝ) ^ 2 =
        -(upperNuclearRIPConstc / 4) * (m : ℝ) by ring]
      nlinarith [hm_pos_real]
    linarith
  let ηcov : ℝ≥0 := ⟨ε, hε_pos.le⟩
  obtain ⟨N_net, hN_sub, hcover_m, hcard⟩ :=
    exists_finset_isCover_sphere_euclideanSpace n (η := ηcov) (NNReal.coe_ne_zero.mp hε_pos.ne')
  have hN_unit : ∀ u₀ ∈ N_net, dotProduct u₀.ofLp u₀.ofLp = 1 := fun u₀ hu₀ ↦ by
    have hsq := EuclideanSpace.norm_sq_eq u₀
    rw [(by simpa using hN_sub hu₀ : ‖u₀‖ = 1), one_pow] at hsq
    rw [dotProduct_self_eq_sum_sq]; simpa [Real.norm_eq_abs, sq_abs] using hsq.symm
  have hN_cover : ∀ u : Fin n → ℝ, dotProduct u u = 1 →
      ∃ u₀ ∈ N_net, dotProduct u₀.ofLp u₀.ofLp = 1 ∧ vecNorm (u - u₀.ofLp) ≤ ε := fun u hu ↦ by
    let uE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 u
    have huE : ‖uE‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
      rw [EuclideanSpace.norm_sq_eq, one_pow, dotProduct_self_eq_sum_sq] at *
      simpa [uE, Real.norm_eq_abs, sq_abs] using hu
    obtain ⟨u₀, hu₀_mem, hdist⟩ := hcover_m.exists_norm_sub_le (by simp [huE] : uE ∈ sphere 0 1)
    have hvec : vecNorm (u - u₀.ofLp) = ‖uE - u₀‖ :=
      (sq_eq_sq₀ (by rw [vecNorm_def]; exact Real.sqrt_nonneg _) (norm_nonneg _)).mp <| by
        rw [vecNorm_sq, dotProduct_self_eq_sum_sq, EuclideanSpace.norm_sq_eq]
        simp [uE, Real.norm_eq_abs, sq_abs]
    exact ⟨u₀, hu₀_mem, hN_unit u₀ hu₀_mem, hvec.trans_le hdist⟩
  have hN_card : (N_net.card : ℝ) ≤ (3 / ε) ^ n := by
    refine hcard.trans (pow_le_pow_left₀ (by positivity) ?_ n)
    change 1 + 2 / ε ≤ 3 / ε; have h1 : 1 ≤ 1 / ε := (one_le_div hε_pos).mpr hε_le1
    rw [show (3 : ℝ) / ε = 1 / ε + 2 / ε by ring]; linarith
  let c_net : ℝ := balanceFun 1 s₀ - robcSlopeConst * γ₁ / 4
  let BadNet (u₀ : EuclideanSpace ℝ (Fin n)) : Set (Fin m → Fin n → ℝ) :=
    {a | ∃ S : Finset (Fin m), (S.card : ℝ) ≤ s₁ * (m : ℝ) ∧
      (1 / (m : ℝ)) * (measureL1On a Sᶜ (rankOneLift u₀.ofLp) -
        measureL1On a S (rankOneLift u₀.ofLp)) < c_net}
  have hBad_meas : ∀ u₀, MeasurableSet (BadNet u₀) := fun u₀ ↦ by
    rw [show BadNet u₀ = ⋃ S : Finset (Fin m), {a | (S.card : ℝ) ≤ s₁ * (m : ℝ) ∧
        (1 / (m : ℝ)) * (measureL1On a Sᶜ (rankOneLift u₀.ofLp) -
          measureL1On a S (rankOneLift u₀.ofLp)) < c_net} by ext a; simp [BadNet]]
    refine MeasurableSet.iUnion fun S ↦ ?_
    exact (MeasurableSet.const _).inter (measurableSet_lt
      ((continuous_measureL1On Sᶜ _).measurable.sub
        (continuous_measureL1On S _).measurable |>.const_mul _) measurable_const)
  have hBad_prob : ∀ u₀ ∈ N_net,
      (stdGaussianMatrixMeasure m n).real (BadNet u₀) ≤ 5 * rexp (-r_net * (m : ℝ)) :=
    fun u₀ hu₀ ↦ by
      have hu := hN_unit u₀ hu₀
      have hlem3 := lemma3_fixed_symOuter_robc_parts_of_unit (m := m) hu hu s₁ ⟨hγ₁_pos, hγ₁_c⟩
      dsimp only at hlem3
      rw [hu, one_pow, show (1 : ℝ) + 1 = 2 by norm_num, div_self two_ne_zero, Real.sqrt_one,
        one_mul, one_mul, show s₁ + γ₁ = s₀ by dsimp [s₁]; ring] at hlem3
      have hfrob : frobeniusNorm (symOuter u₀.ofLp u₀.ofLp) = 2 := by
        rw [frobeniusNorm_symOuter_of_unit hu hu, hu,
          show (2 : ℝ) * (1 + 1 ^ 2) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hsym_eq : symOuter u₀.ofLp u₀.ofLp = (2 : ℝ) • rankOneLift u₀.ofLp := by
        ext i j; simp [symOuter_apply, rankOneLift_apply, two_mul]
      have hsub_compl : {a | ∀ S : Finset (Fin m), (S.card : ℝ) ≤ s₁ * (m : ℝ) →
          balanceH1 1 s₀ - robcSlopeConst * γ₁ / 8 ≤
            (1 / (m : ℝ)) * (measureL1On a Sᶜ (symOuter u₀.ofLp u₀.ofLp) /
              frobeniusNorm (symOuter u₀.ofLp u₀.ofLp)) ∧
          (1 / (m : ℝ)) * (measureL1On a S (symOuter u₀.ofLp u₀.ofLp) /
              frobeniusNorm (symOuter u₀.ofLp u₀.ofLp)) ≤
            balanceH2 1 s₀ + robcSlopeConst * γ₁ / 8} ⊆ (BadNet u₀)ᶜ := by
        rintro a ha ⟨S, hS, hlt⟩
        obtain ⟨hlo, hhi⟩ := ha S hS
        rw [hfrob, hsym_eq, measureL1On_smul, abs_of_pos zero_lt_two] at hlo hhi
        have hlo' : balanceH1 1 s₀ - robcSlopeConst * γ₁ / 8 ≤
            (1 / (m : ℝ)) * measureL1On a Sᶜ (rankOneLift u₀.ofLp) := by linarith
        have hhi' : (1 / (m : ℝ)) * measureL1On a S (rankOneLift u₀.ofLp) ≤
            balanceH2 1 s₀ + robcSlopeConst * γ₁ / 8 := by linarith
        have hc : c_net ≤ (1 / (m : ℝ)) * (measureL1On a Sᶜ (rankOneLift u₀.ofLp) -
            measureL1On a S (rankOneLift u₀.ofLp)) := by
          dsimp [c_net]; rw [balanceFun_def]; linarith
        linarith
      have hgood := hlem3.trans (measureReal_mono (s₂ := (BadNet u₀)ᶜ) hsub_compl)
      change _ ≤ (stdGaussianMatrixMeasure m n).real (BadNet u₀)ᶜ at hgood
      rw [measureReal_compl (hBad_meas u₀), probReal_univ] at hgood
      dsimp [r_net]
      rw [show -lemma3RateConst * (m : ℝ) * γ₁ ^ 2 = -(lemma3RateConst * γ₁ ^ 2) * (m : ℝ) by
        ring] at hgood
      linarith
  let Bad₂ : Set (Fin m → Fin n → ℝ) := ⋃ u₀ ∈ N_net, BadNet u₀
  have hBad₂_meas : MeasurableSet Bad₂ := N_net.measurableSet_biUnion fun u₀ _ ↦ hBad_meas u₀
  have hBad₂_prob : (stdGaussianMatrixMeasure m n).real Bad₂ ≤ 5 * rexp (-c_0 * (m : ℝ)) := by
    have hpow_exp : (N_net.card : ℝ) ≤ rexp ((n : ℝ) * max 1 (Real.log (3 / ε))) := by
      have h1 : (3 / ε) ^ n = rexp ((n : ℝ) * Real.log (3 / ε)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]; congr 1; ring
      refine hN_card.trans (h1.le.trans (Real.exp_le_exp.mpr ?_))
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg n)
    have hexp_le : (n : ℝ) * max 1 (Real.log (3 / ε)) - r_net * (m : ℝ) ≤ -c_0 * (m : ℝ) := by
      have hC : 2 * max 1 (Real.log (3 / ε)) / r_net ≤ C_0 := le_max_right _ _
      have h1 : (2 * max 1 (Real.log (3 / ε)) / r_net) * (n : ℝ) ≤ (m : ℝ) :=
        (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg n)).trans hm_ge
      have h2 : (n : ℝ) * max 1 (Real.log (3 / ε)) ≤ (r_net / 2) * (m : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left h1 (div_nonneg hr_net.le zero_le_two)
        have hid : r_net / 2 * (2 * max 1 (Real.log (3 / ε)) / r_net * (n : ℝ)) =
            (n : ℝ) * max 1 (Real.log (3 / ε)) := by field_simp [hr_net.ne']
        linarith
      have hc : c_0 ≤ r_net / 2 := min_le_right _ _
      nlinarith [hm_pos_real]
    calc (stdGaussianMatrixMeasure m n).real Bad₂
        ≤ (N_net.card : ℝ) * (5 * rexp (-r_net * (m : ℝ))) :=
          (measureReal_biUnion_finset_le _ _).trans
            ((Finset.sum_le_sum fun u₀ hu₀ ↦ hBad_prob u₀ hu₀).trans_eq
              (by simp [nsmul_eq_mul]))
      _ ≤ rexp ((n : ℝ) * max 1 (Real.log (3 / ε))) * (5 * rexp (-r_net * (m : ℝ))) :=
          mul_le_mul_of_nonneg_right hpow_exp (by positivity)
      _ = 5 * rexp ((n : ℝ) * max 1 (Real.log (3 / ε)) - r_net * (m : ℝ)) := by
          rw [← mul_left_comm, ← Real.exp_add]; ring_nf
      _ ≤ 5 * rexp (-c_0 * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by norm_num)
  have hE₁m : MeasurableSet {a : Fin m → Fin n → ℝ | HasUpperNuclearRIP a (1 + 1 / 2)} :=
    measurableSet_hasUpperNuclearRIP m n (1 + 1 / 2)
  have hinter : 1 - 7 * rexp (-c_0 * (m : ℝ)) ≤
      (stdGaussianMatrixMeasure m n).real
        ({a | HasUpperNuclearRIP a (1 + 1 / 2)} ∩ Bad₂ᶜ) := by
    have hc1 : (stdGaussianMatrixMeasure m n).real
        {a : Fin m → Fin n → ℝ | HasUpperNuclearRIP a (1 + 1 / 2)}ᶜ ≤
        2 * rexp (-c_0 * (m : ℝ)) := by
      rw [measureReal_compl hE₁m, probReal_univ]; linarith
    have hm_int : MeasurableSet ({a : Fin m → Fin n → ℝ | HasUpperNuclearRIP a (1 + 1 / 2)} ∩
        Bad₂ᶜ) := hE₁m.inter hBad₂_meas.compl
    have hu : (stdGaussianMatrixMeasure m n).real
        ({a : Fin m → Fin n → ℝ | HasUpperNuclearRIP a (1 + 1 / 2)} ∩ Bad₂ᶜ)ᶜ ≤
        7 * rexp (-c_0 * (m : ℝ)) := by
      rw [Set.compl_inter, compl_compl]
      exact (measureReal_union_le (μ := stdGaussianMatrixMeasure m n) _ _).trans (by linarith)
    rw [measureReal_compl hm_int, probReal_univ] at hu; linarith
  refine hinter.trans (measureReal_mono ?_)
  rintro a ⟨hrip, ha_net⟩ S hS η hη_supp
  have hc_net_ge : (3 / 4 : ℝ) * balanceFun 1 s₀ ≤ c_net := by
    have hlt := robcSlopeConst_bounds.2; dsimp [c_net]
    nlinarith [robcSlopeConst_pos, hγ₁_bal]
  refine p_thm3_zero_signal_det hη_supp hbal1_pos fun v hv ↦ ?_
  obtain ⟨u₀, hu₀_mem, hu₀_unit, hclose⟩ := hN_cover v hv
  have hu₀_ge : c_net ≤ (1 / (m : ℝ)) *
      (measureL1On a Sᶜ (rankOneLift u₀.ofLp) - measureL1On a S (rankOneLift u₀.ofLp)) := by
    by_contra hlt; push Not at hlt
    exact ha_net (Set.mem_biUnion hu₀_mem ⟨S, hS, hlt⟩)
  let D : Matrix (Fin n) (Fin n) ℝ := rankOneLift v - rankOneLift u₀.ofLp
  have hD_symm : D.IsSymm := by
    rw [Matrix.IsSymm, transpose_sub, (isSymm_rankOneLift v).eq, (isSymm_rankOneLift u₀.ofLp).eq]
  have hD_rank : D.rank ≤ 2 := by
    let M1 : Matrix (Fin n) (Fin 2) ℝ := Matrix.of fun i k ↦ if k = 0 then v i else -u₀.ofLp i
    let N1 : Matrix (Fin 2) (Fin n) ℝ := Matrix.of fun k j ↦ if k = 0 then v j else u₀.ofLp j
    have hMN : D = M1 * N1 := by
      ext i j; simp [D, rankOneLift_apply, M1, N1, Matrix.mul_apply, Fin.sum_univ_two]; ring
    rw [hMN]
    exact (Matrix.rank_mul_le_left M1 N1).trans
      ((Matrix.rank_le_width M1).trans_eq (Fintype.card_fin 2))
  have hD_frob : frobeniusNorm D ≤ 2 * ε := by
    have hsplit : D = vecOuter (v - u₀.ofLp) v + vecOuter u₀.ofLp (v - u₀.ofLp) := by
      ext i j; simp [D, vecOuter_apply, rankOneLift_apply]; ring
    have hv1 : vecNorm v = 1 := by rw [vecNorm_def, hv, Real.sqrt_one]
    have hu1 : vecNorm u₀.ofLp = 1 := by rw [vecNorm_def, hu₀_unit, Real.sqrt_one]
    rw [hsplit]
    refine (frobeniusNorm_add_le _ _).trans ?_
    rw [frobeniusNorm_vecOuter, frobeniusNorm_vecOuter, hv1, hu1, mul_one, one_mul]
    linarith
  have hD_tr : Matrix.traceNorm D ≤ 4 * ε := by
    have h1 := traceNorm_le_sqrt_rank_mul_frobeniusNorm hD_symm hD_rank
    have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    rw [Nat.cast_ofNat] at h1
    nlinarith [frobeniusNorm_nonneg D]
  have hrip_D : (1 / (m : ℝ)) * measureL1 a D ≤ 6 * ε := by
    have h1 := (hasUpperNuclearRIP_iff.mp hrip) D hD_symm
    nlinarith
  have hSc : measureL1On a Sᶜ (rankOneLift u₀.ofLp) ≤
      measureL1On a Sᶜ (rankOneLift v) + measureL1On a Sᶜ D := by
    have hEq : rankOneLift u₀.ofLp = rankOneLift v - D := by dsimp [D]; abel
    calc measureL1On a Sᶜ (rankOneLift u₀.ofLp)
        = measureL1On a Sᶜ (rankOneLift v - D) := by rw [hEq]
      _ ≤ measureL1On a Sᶜ (rankOneLift v) + measureL1On a Sᶜ D := measureL1On_sub_le a Sᶜ _ _
  have hS1 : measureL1On a S (rankOneLift v) ≤
      measureL1On a S (rankOneLift u₀.ofLp) + measureL1On a S D := by
    have hEq : rankOneLift v = rankOneLift u₀.ofLp + D := by dsimp [D]; abel
    calc measureL1On a S (rankOneLift v)
        = measureL1On a S (rankOneLift u₀.ofLp + D) := by rw [hEq]
      _ ≤ measureL1On a S (rankOneLift u₀.ofLp) + measureL1On a S D := measureL1On_add_le a S _ _
  have htri : measureL1On a Sᶜ (rankOneLift u₀.ofLp) - measureL1On a S (rankOneLift u₀.ofLp) -
      measureL1 a D ≤ measureL1On a Sᶜ (rankOneLift v) - measureL1On a S (rankOneLift v) := by
    linarith [measureL1On_add_compl a S D]
  have hmul := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ 1 / (m : ℝ))
  linarith [show (1 / (m : ℝ)) * (measureL1On a Sᶜ (rankOneLift u₀.ofLp) -
      measureL1On a S (rankOneLift u₀.ofLp) - measureL1 a D) =
    (1 / (m : ℝ)) * (measureL1On a Sᶜ (rankOneLift u₀.ofLp) -
      measureL1On a S (rankOneLift u₀.ofLp)) - (1 / (m : ℝ)) * measureL1 a D by ring]

/-! ### 4. Joint Non-Vacuity Witness for Theorem 3 -/

/-- Joint non-vacuity witness for `theorem3_counterexample_recovery_failure` at `n = 2`,
`s = 1 / 5`, `γ = 1 / 100`, `x₀ = ![1, 0]`, and explicit `m` giving strictly positive failure
probability. -/
theorem theorem3_nonvacuous_witness :
    ∃ (m n : ℕ) (s γ : ℝ) (x₀ : Fin n → ℝ),
      2 ≤ n ∧ 0 < γ ∧ criticalOutlierRatio + 2 * γ < s ∧ s < 1 ∧ x₀ ≠ 0 ∧
      0 < 1 - 7 * rexp (-thm3RateConst * (m : ℝ) * γ ^ 2) := by
  let γ : ℝ := 1 / 100
  let s : ℝ := 1 / 5
  let x₀ : Fin 2 → ℝ := ![1, 0]
  have hγ : 0 < γ := by norm_num [γ]
  have hs : criticalOutlierRatio + 2 * γ < s := by
    dsimp [s, γ]
    linarith [criticalOutlierRatio_lt_three_twentieths]
  have hs1 : s < 1 := by norm_num [s]
  have hx₀ : x₀ ≠ 0 := fun h ↦ by have h0 := congrFun h 0; simp [x₀] at h0
  let m : ℕ := Nat.ceil (4 / (thm3RateConst * γ ^ 2))
  have hm_exp : 4 / (thm3RateConst * γ ^ 2) ≤ (m : ℝ) := Nat.le_ceil _
  have hexp4 : rexp (-thm3RateConst * (m : ℝ) * γ ^ 2) ≤ rexp (-4) := by
    refine Real.exp_le_exp.mpr ?_
    have hmul := mul_le_mul_of_nonneg_right hm_exp (mul_pos thm3RateConst_pos (sq_pos_of_pos hγ)).le
    have hid : 4 / (thm3RateConst * γ ^ 2) * (thm3RateConst * γ ^ 2) = 4 := by
      field_simp [thm3RateConst_pos.ne', hγ.ne']
    rw [hid] at hmul; linarith
  have hexp_neg4 : 7 * rexp (-4) < 1 := by
    have he1 : (5 / 2 : ℝ) < rexp 1 := by linarith [Real.exp_one_gt_d9]
    have he4 : (7 : ℝ) < rexp 4 := by
      have h1 : (5 / 2 : ℝ) ^ 4 < (rexp 1) ^ 4 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at h1; norm_num at h1; linarith
    have hmul := mul_lt_mul_of_pos_right he4 (Real.exp_pos (-4))
    rw [← Real.exp_add, show (4 : ℝ) + -4 = 0 by norm_num, Real.exp_zero] at hmul
    linarith
  exact ⟨m, 2, s, γ, x₀, le_rfl, hγ, hs, hs1, hx₀, by linarith⟩

end Papers.arxiv_2311_13219
end

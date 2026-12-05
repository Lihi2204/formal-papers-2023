module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Minimum Weight
   Random Graphs with Edge Constraints", arXiv:2301.04800, https://arxiv.org/abs/2301.04800.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Papers.arxiv_2301_04800.TreeDeviation

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Rescaled Variance and Convergence in Probability for Minimum Weight Trees

This module formalizes the unnumbered inline corollary in the proof of Theorem 2.1 of
Ghurumuruhan Ganesan, *Minimum Weight Random Graphs with Edge Constraints* (`arXiv:2301.04800`,
Section 2), under standard Lean axioms.

From the variance bound `Var(M_n(τ)) ≤ n - 1` proved in
`Papers.arxiv_2301_04800.TreeDeviation`, we deduce:

1. **Rescaled variance bound**: for `1 ≤ n`, `τ ≤ n - 1`, any real exponent `α`, and independent
   `[0, 1]`-valued edge weights,
   `Var(M_n(τ) / n ^ (1 - α)) ≤ 2 / n ^ (1 - 2 * α)`.
2. **Convergence in probability**: when `α < 1 / 2` and `τ n ≤ n - 1` eventually,
   `(M_n(τ n) - E[M_n(τ n)]) / n ^ (1 - α)` converges to `0` in probability as `n → ∞`.
3. **Concrete non-vacuity witness**: both the main deviation bounds at `(ρ, α, n, τ) = (1/2, 1/3,
   2, 1)` and convergence in probability for `τ n = n / 2` hold on the canonical power-law
   complete-graph model `(powerLawProductMeasure n, powerLawEdgeWeight (1 / 3))`.

## Main declarations

* `Papers.arxiv_2301_04800.variance_minWeightTree_div_le`: rescaled variance bound
  `Var(M_n(τ) / n ^ (1 - α)) ≤ 2 / n ^ (1 - 2 * α)`.
* `Papers.arxiv_2301_04800.tendsto_measureReal_minWeightTree_sub_expectation_div`: convergence
  in probability of `(M_n(τ n) - E[M_n(τ n)]) / n ^ (1 - α)` to `0` for `α < 1 / 2`.
* `Papers.arxiv_2301_04800.exists_powerLawEdgeWeight_minWeightTree_concrete_witness`: concrete
  intended-domain non-vacuity witness on the canonical power-law model.

## Source correspondence

* `main.tex` (`\label{sec_mst}`, inline corollary in the proof of
  Theorem `\label{mst_thm}`):
  `Papers.arxiv_2301_04800.variance_minWeightTree_div_le`,
  `Papers.arxiv_2301_04800.tendsto_measureReal_minWeightTree_sub_expectation_div`.
-/

public section

namespace Papers.arxiv_2301_04800

open Filter MeasureTheory ProbabilityTheory Set

private lemma rpow_one_sub_sq_eq {n : ℕ} (hn : 1 ≤ n) (α : ℝ) :
    ((n : ℝ) ^ (1 - α)) ^ 2 = (n : ℝ) ^ (2 * (1 - α)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
  congr 1
  ring

private lemma nat_div_rpow_one_sub_sq {n : ℕ} (hn : 1 ≤ n) (α : ℝ) :
    (n : ℝ) / ((n : ℝ) ^ (1 - α)) ^ 2 = 1 / (n : ℝ) ^ (1 - 2 * α) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [rpow_one_sub_sq_eq hn α]
  calc (n : ℝ) / (n : ℝ) ^ (2 * (1 - α))
      = (n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ (2 * (1 - α)) := by rw [Real.rpow_one]
    _ = (n : ℝ) ^ (1 - 2 * (1 - α)) := (Real.rpow_sub hn_pos _ _).symm
    _ = (n : ℝ) ^ (-(1 - 2 * α)) := by congr 1; ring
    _ = 1 / (n : ℝ) ^ (1 - 2 * α) := by rw [Real.rpow_neg hn_pos.le, one_div]

/-- For `1 ≤ n`, `τ ≤ n - 1`, any real exponent `α`, and independent `[0, 1]`-valued edge weights
on `K_n`, the rescaled minimum tree weight `M_n(τ) / n ^ (1 - α)` has variance at most
`2 / n ^ (1 - 2 * α)`. -/
theorem variance_minWeightTree_div_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n τ : ℕ} (hn : 1 ≤ n) (hτ : τ ≤ n - 1) (α : ℝ)
    {w : (⊤ : SimpleGraph (Fin n)).edgeSet → Ω → ℝ}
    (hw_meas : ∀ e, Measurable (w e)) (hw_indep : iIndepFun w P)
    (hw_Icc : ∀ e, ∀ᵐ ω ∂P, w e ω ∈ Icc (0 : ℝ) 1) :
    ProbabilityTheory.variance
        (fun ω ↦ minWeightTree n τ (fun e ↦ w e ω) / (n : ℝ) ^ (1 - α)) P ≤
      2 / (n : ℝ) ^ (1 - 2 * α) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hfn : (fun ω ↦ minWeightTree n τ (fun e ↦ w e ω) / (n : ℝ) ^ (1 - α)) =
      fun ω ↦ minWeightTree n τ (fun e ↦ w e ω) * ((n : ℝ) ^ (1 - α))⁻¹ := by
    funext ω
    rw [div_eq_mul_inv]
  rw [hfn, variance_mul_const, inv_pow, ← div_eq_mul_inv]
  have hvar := variance_minWeightTree_le P hn hτ hw_meas hw_indep hw_Icc
  have hn_sub : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
  have hden_pos : 0 < (n : ℝ) ^ (1 - 2 * α) := Real.rpow_pos_of_pos hn_pos (1 - 2 * α)
  calc ProbabilityTheory.variance (fun ω ↦ minWeightTree n τ (fun e ↦ w e ω)) P /
          ((n : ℝ) ^ (1 - α)) ^ 2
      ≤ ((n - 1 : ℕ) : ℝ) / ((n : ℝ) ^ (1 - α)) ^ 2 :=
        div_le_div_of_nonneg_right hvar (sq_nonneg _)
    _ ≤ (n : ℝ) / ((n : ℝ) ^ (1 - α)) ^ 2 :=
        div_le_div_of_nonneg_right hn_sub (sq_nonneg _)
    _ = 1 / (n : ℝ) ^ (1 - 2 * α) := nat_div_rpow_one_sub_sq hn α
    _ ≤ 2 / (n : ℝ) ^ (1 - 2 * α) :=
        div_le_div_of_nonneg_right (by norm_num) hden_pos.le

/-- When `α < 1 / 2` and `τ n ≤ n - 1` eventually, the centered and rescaled minimum tree
weight `(M_n(τ n) - E[M_n(τ n)]) / n ^ (1 - α)` converges to `0` in probability for any sequence
of independent `[0, 1]`-valued edge weights on `K_n`. -/
theorem tendsto_measureReal_minWeightTree_sub_expectation_div
    {α : ℝ} (hα12 : α < 1 / 2)
    (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (τ : ℕ → ℕ) (hτ : ∀ᶠ n in atTop, τ n ≤ n - 1)
    (w : ∀ n, (⊤ : SimpleGraph (Fin n)).edgeSet → Ω n → ℝ)
    (hw_meas : ∀ n e, Measurable (w n e))
    (hw_indep : ∀ n, iIndepFun (w n) (P n))
    (hw_Icc : ∀ n e, ∀ᵐ ω ∂P n, w n e ω ∈ Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (P n).real {ω | ε ≤
        |minWeightTree n (τ n) (fun e ↦ w n e ω) -
          ∫ ω', minWeightTree n (τ n) (fun e ↦ w n e ω') ∂P n| / (n : ℝ) ^ (1 - α)})
      atTop (nhds 0) := by
  have h12α : 0 < 1 - 2 * α := by linarith
  have hlim : Tendsto (fun n : ℕ ↦ (2 / ε ^ 2) * (n : ℝ) ^ (-(1 - 2 * α))) atTop (nhds 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 - 2 * α))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop h12α).comp tendsto_natCast_atTop_atTop
    simpa using hpow.const_mul (2 / ε ^ 2)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hlim
  filter_upwards [eventually_ge_atTop 1, hτ] with n hn hτn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpow_pos : 0 < (n : ℝ) ^ (1 - α) := Real.rpow_pos_of_pos hn_pos (1 - α)
  let M : Ω n → ℝ := fun ω ↦ minWeightTree n (τ n) (fun e ↦ w n e ω)
  have hM_meas : Measurable M :=
    (measurable_minWeightTree n (τ n)).comp (Measurable.of_eval (hw_meas n))
  have hw_all : ∀ᵐ ω ∂P n, ∀ e, w n e ω ∈ Icc (0 : ℝ) 1 := ae_all_iff.mpr (hw_Icc n)
  have hM_memLp : MemLp M 2 (P n) := by
    refine MemLp.of_bound hM_meas.aestronglyMeasurable ((n - 1 : ℕ) : ℝ) ?_
    filter_upwards [hw_all] with ω hω
    have h0 : 0 ≤ M ω := minWeightTree_nonneg fun e ↦ (hω e).1
    have h1 : M ω ≤ ((n - 1 : ℕ) : ℝ) :=
      minWeightTree_le_sub_one_of_le_one hn hτn fun e ↦ (hω e).2
    rw [Real.norm_of_nonneg h0]
    exact h1
  let c : ℝ := ε * (n : ℝ) ^ (1 - α)
  have hc : 0 < c := mul_pos hε hpow_pos
  have hset : {ω | ε ≤ |M ω - ∫ ω', M ω' ∂P n| / (n : ℝ) ^ (1 - α)} =
      {ω | c ≤ |M ω - (P n)[M]|} := by
    ext ω
    simp only [mem_ofPred_eq, le_div_iff₀ hpow_pos, c]
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hM_memLp hc
  have hreal : (P n).real {ω | ε ≤ |M ω - ∫ ω', M ω' ∂P n| / (n : ℝ) ^ (1 - α)} ≤
      ProbabilityTheory.variance M (P n) / c ^ 2 := by
    rw [hset, measureReal_def]
    have hnonneg : 0 ≤ ProbabilityTheory.variance M (P n) / c ^ 2 :=
      div_nonneg (variance_nonneg M (P n)) (sq_nonneg c)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq (ENNReal.toReal_ofReal hnonneg)
  have hvar := variance_minWeightTree_le (P n) hn hτn (hw_meas n) (hw_indep n) (hw_Icc n)
  have hn_sub : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
  have hrpow_eq : (n : ℝ) / ((n : ℝ) ^ (1 - α)) ^ 2 = (n : ℝ) ^ (-(1 - 2 * α)) := by
    rw [nat_div_rpow_one_sub_sq hn α, one_div, ← Real.rpow_neg hn_pos.le]
  calc (P n).real {ω | ε ≤ |M ω - ∫ ω', M ω' ∂P n| / (n : ℝ) ^ (1 - α)}
      ≤ ProbabilityTheory.variance M (P n) / c ^ 2 := hreal
    _ ≤ ((n - 1 : ℕ) : ℝ) / c ^ 2 := div_le_div_of_nonneg_right hvar (sq_nonneg c)
    _ ≤ (n : ℝ) / c ^ 2 := div_le_div_of_nonneg_right hn_sub (sq_nonneg c)
    _ = (1 / ε ^ 2) * ((n : ℝ) / ((n : ℝ) ^ (1 - α)) ^ 2) := by
        dsimp [c]; rw [mul_pow]; field_simp [hε.ne', hpow_pos.ne']
    _ = (1 / ε ^ 2) * (n : ℝ) ^ (-(1 - 2 * α)) := by rw [hrpow_eq]
    _ ≤ (2 / ε ^ 2) * (n : ℝ) ^ (-(1 - 2 * α)) := by
        have h12 : (1 / ε ^ 2 : ℝ) ≤ 2 / ε ^ 2 :=
          div_le_div_of_nonneg_right (by norm_num) (sq_nonneg ε)
        exact mul_le_mul_of_nonneg_right h12 (Real.rpow_nonneg hn_pos.le _)

private lemma ae_powerLawEdgeWeight_mem_Icc (n : ℕ) {α : ℝ} (hα0 : 0 < α)
    (e : (⊤ : SimpleGraph (Fin n)).edgeSet) :
    ∀ᵐ ω ∂powerLawProductMeasure n, powerLawEdgeWeight α e ω ∈ Icc (0 : ℝ) 1 := by
  let μ₀ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hprob : IsProbabilityMeasure μ₀ := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  rw [powerLawProductMeasure_def]
  have hae0 : ∀ᵐ u ∂μ₀, u ∈ Icc (0 : ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have hae := (measurePreserving_eval (fun _ : (⊤ : SimpleGraph (Fin n)).edgeSet ↦ μ₀) e)
    |>.quasiMeasurePreserving.ae hae0
  refine hae.mono fun ω hω ↦ ?_
  rw [powerLawEdgeWeight_apply]
  exact ⟨Real.rpow_nonneg hω.1 α,
    (Real.rpow_le_rpow hω.1 hω.2 hα0.le).trans_eq (Real.one_rpow α)⟩

/-- Concrete intended-domain non-vacuity witness on the canonical power-law complete-graph model:
at `(ρ, α, n, τ) = (1/2, 1/3, 2, 1)`, the deviation, expectation, and variance bounds of
`exists_powerLawEdgeWeight_minWeightTree_bounds` hold with positive constants, and for
`τ n = n / 2` and `α = 1/3`, the centered rescaled minimum tree weight converges to `0` in
probability. -/
theorem exists_powerLawEdgeWeight_minWeightTree_concrete_witness :
    (∃ C₁ > 0, ∃ C₂ > 0, ∃ C₃ > 0,
      (1 - Real.exp (-C₃ * (2 : ℝ) ^ (1 - (1 / 3 : ℝ))) ≤
        (powerLawProductMeasure 2).real
          {ω | C₁ * (2 : ℝ) ^ (1 - (1 / 3 : ℝ)) ≤
              minWeightTree 2 1 (fun e ↦ powerLawEdgeWeight (1 / 3) e ω) ∧
            minWeightTree 2 1 (fun e ↦ powerLawEdgeWeight (1 / 3) e ω) ≤
              C₂ * (2 : ℝ) ^ (1 - (1 / 3 : ℝ))}) ∧
      (C₁ * (2 : ℝ) ^ (1 - (1 / 3 : ℝ)) ≤
          ∫ ω, minWeightTree 2 1 (fun e ↦ powerLawEdgeWeight (1 / 3) e ω)
            ∂powerLawProductMeasure 2 ∧
        ∫ ω, minWeightTree 2 1 (fun e ↦ powerLawEdgeWeight (1 / 3) e ω)
            ∂powerLawProductMeasure 2 ≤
          C₂ * (2 : ℝ) ^ (1 - (1 / 3 : ℝ))) ∧
      ProbabilityTheory.variance
          (fun ω ↦ minWeightTree 2 1 (fun e ↦ powerLawEdgeWeight (1 / 3) e ω))
          (powerLawProductMeasure 2) ≤
        2 * (2 : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ (powerLawProductMeasure n).real {ω | ε ≤
          |minWeightTree n (n / 2) (fun e ↦ powerLawEdgeWeight (1 / 3) e ω) -
            ∫ ω', minWeightTree n (n / 2) (fun e ↦ powerLawEdgeWeight (1 / 3) e ω')
              ∂powerLawProductMeasure n| / (n : ℝ) ^ (1 - (1 / 3 : ℝ))})
        atTop (nhds 0)) := by
  have hα0 : (0 : ℝ) < 1 / 3 := by norm_num
  constructor
  · obtain ⟨C₁, hC₁, C₂, hC₂, C₃, hC₃, hbound⟩ :=
      exists_powerLawEdgeWeight_minWeightTree_bounds (ρ := 1 / 2) (α := 1 / 3)
        (by norm_num) (by norm_num) hα0 (by norm_num)
    refine ⟨C₁, hC₁, C₂, hC₂, C₃, hC₃, ?_⟩
    simpa using hbound (n := 2) (τ := 1) (by omega) (by omega) (by norm_num)
  · intro ε hε
    refine tendsto_measureReal_minWeightTree_sub_expectation_div (by norm_num)
      (fun n ↦ (⊤ : SimpleGraph (Fin n)).edgeSet → ℝ) powerLawProductMeasure
      (fun n ↦ n / 2) ?_ (fun n ↦ powerLawEdgeWeight (n := n) (1 / 3))
      (fun n ↦ (powerLawEdgeWeight_satisfies_hypotheses n hα0).1)
      (fun n ↦ (powerLawEdgeWeight_satisfies_hypotheses n hα0).2.1)
      (fun n e ↦ ae_powerLawEdgeWeight_mem_Icc n hα0 e) hε
    filter_upwards [eventually_ge_atTop 1] with n hn
    omega

end Papers.arxiv_2301_04800

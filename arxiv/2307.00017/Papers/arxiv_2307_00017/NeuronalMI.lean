module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurycy Chwiłka, Jan Karbowski, "Explicit
   mutual information for simple networks and neurons with lognormal activities",
   arXiv:2307.00017 (v2), https://arxiv.org/abs/2307.00017, DOI:
   https://doi.org/10.1103/PhysRevE.109.014117. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00017.NeuronalGaussian
public import Papers.arxiv_2307_00017.NeuronalLognormal
public import Papers.arxiv_2307_00017.NeuronalLognormalExpansion

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Information Transfer for Neurons: Asymptotic Regimes and Comparison (Section IV)

This module completes the formalization of Section IV of Chwiłka and Karbowski
(`arXiv:2307.00017v2`, Eqs. (23)–(39) and Fig. 4), re-exporting `NeuronalLognormal`,
`NeuronalLognormalExpansion`, and `NeuronalGaussian`, and establishing:

- Positivity of the Wilkinson Schur-complement denominator `L_{fw} - (n / σ_f^2) L_f^2` for small
  presynaptic log-variance (`wilkinson_den_pos_of_small_sigmaF`) and strict negativity / divergence
  for large presynaptic log-variance (`wilkinson_den_neg_of_large_sigmaF`).
- Noisy-synapse decay (`σ_w^2 → ∞`) of both the exact Wilkinson lognormal mutual information
  (`tendsto_neuronalLognormalMI_atTop_sigmaW`) and its linear correlation sensitivity
  (`tendsto_repairedNeuronalG_atTop_sigmaW`).
- Small-`σ_f^2` scaling (`tendsto_repairedNeuronalG_div_sigmaF_zero`) and joint low-variability
  limits (`tendsto_wilkinson_ratio_low_var`, `tendsto_repairedNeuronalG_low_var`,
  `tendsto_neuronalLognormalMI_zero_low_var`,
  `tendsto_neuronalLognormalMI_zero_moment_ratio_low_var`, Eqs. (34)–(35)).
- Quantitative comparison between lognormal and Gaussian neuronal mutual information (Section IV.B):
  finite-variance divergence (`exists_sigmaF_wilkinson_den_eq_zero`), low-variability coincidence
  (`low_var_lognormal_gaussian_coincide`), and strict lognormal advantage at small presynaptic
  relative variance (`lognormal_gt_gaussian_zero_of_small_rf`).

All proofs use standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Asymptotics
open scoped ENNReal NNReal Matrix Topology

namespace Papers.arxiv_2307_00017

/-! ### 1. Denominator sign, noisy-synapse decay, and low-variability limits (Eqs. (34)–(35)) -/

section LognormalLimitsAndDenominator

private def phiLogVar (n : ℕ) (x : ℝ) : ℝ :=
  Real.log (1 + (1 / (n : ℝ)) * (Real.exp x - 1))

private lemma phiLogVar_zero (n : ℕ) : phiLogVar n 0 = 0 := by
  simp [phiLogVar]

private lemma continuous_phiLogVar {n : ℕ} (hn : 1 ≤ n) : Continuous (phiLogVar n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine Continuous.log (by fun_prop) fun x ↦ ?_
  have hexp : 0 < Real.exp x := Real.exp_pos x
  have hrew : 1 + (1 / (n : ℝ)) * (Real.exp x - 1) = ((n : ℝ) - 1 + Real.exp x) / (n : ℝ) := by
    field_simp [hn_pos.ne']; ring
  rw [hrew]; positivity

private lemma tendsto_log_one_add_div_nhdsWithin_zero :
    Tendsto (fun y : ℝ ↦ Real.log (1 + y) / y) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
  have hd : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) 1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).log (by norm_num)
  have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
    (nhdsWithin_mono 0 fun _ (hy : _ ∈ Ioi 0) ↦ hy.ne')
  refine hs.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  simp [smul_eq_mul, div_eq_mul_inv, mul_comm]

private lemma tendsto_phiLogVar_div_nhdsWithin_zero {n : ℕ} :
    Tendsto (fun x : ℝ ↦ phiLogVar n x / x) (nhdsWithin 0 (Ioi 0)) (nhds (1 / (n : ℝ))) := by
  have hd : HasDerivAt (fun x : ℝ ↦ Real.log (1 + (1 / (n : ℝ)) * (Real.exp x - 1)))
      (1 / (n : ℝ)) 0 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + (1 / (n : ℝ)) * (Real.exp x - 1)) (1 / (n : ℝ)) 0 := by
      simpa using ((Real.hasDerivAt_exp 0).sub_const 1).const_mul (1 / (n : ℝ)) |>.const_add 1
    simpa using h1.log (by simp)
  have hs := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
    (nhdsWithin_mono 0 fun _ (hx : _ ∈ Ioi 0) ↦ hx.ne')
  refine hs.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  dsimp only [phiLogVar]
  simp [smul_eq_mul, div_eq_mul_inv, mul_comm]

private lemma tendsto_phiLogVar_comp_div_zero (n : ℕ) {s : ℝ}
    {σ : ℝ → ℝ} (hσ_pos : ∀ᶠ t in nhdsWithin 0 (Ioi 0), 0 < σ t)
    (hσ_lim : Tendsto σ (nhdsWithin 0 (Ioi 0)) (nhds 0))
    (hσ_ratio : Tendsto (fun t ↦ σ t / t) (nhdsWithin 0 (Ioi 0)) (nhds s)) :
    Tendsto (fun t ↦ phiLogVar n (σ t) / t) (nhdsWithin 0 (Ioi 0)) (nhds (s / (n : ℝ))) := by
  have hmap : Tendsto σ (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hσ_lim, hσ_pos⟩
  have hmul := ((tendsto_phiLogVar_div_nhdsWithin_zero (n := n)).comp hmap).mul hσ_ratio
  have heq : (1 / (n : ℝ)) * s = s / (n : ℝ) := by ring
  rw [heq] at hmul
  refine hmul.congr' ?_
  filter_upwards [hσ_pos] with t ht
  dsimp only [Function.comp_apply]
  rw [div_mul_div_cancel₀ ht.ne']

private lemma tendsto_phiLogVar_linear_div_zero (n : ℕ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun t : ℝ ↦ phiLogVar n (t * s) / t) (nhdsWithin 0 (Ioi 0)) (nhds (s / (n : ℝ))) := by
  refine tendsto_phiLogVar_comp_div_zero n ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact mul_pos ht hs
  · have hcont : Continuous (fun t : ℝ ↦ t * s) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact (mul_div_cancel_left₀ s ht.ne').symm

/-- For fixed `1 ≤ n` and `0 < σwSq`, the Wilkinson Schur-complement denominator
`L_{fw} - (n / σ_f^2) L_f^2` is strictly positive for all sufficiently small `σ_f^2 > 0`. -/
theorem wilkinson_den_pos_of_small_sigmaF {n : ℕ} (hn : 1 ≤ n) {σwSq : ℝ} (hσw : 0 < σwSq) :
    ∀ᶠ σfSq in nhdsWithin (0 : ℝ) (Ioi 0),
      ((n : ℝ) / σfSq) * (Real.log (1 + (1 / (n : ℝ)) * (Real.exp σfSq - 1))) ^ 2 <
        Real.log (1 + (1 / (n : ℝ)) * (Real.exp (σfSq + σwSq) - 1)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let Lw : ℝ := phiLogVar n σwSq
  have hLw_pos : 0 < Lw := by
    dsimp only [Lw, phiLogVar]
    refine Real.log_pos ?_
    have hexp : 1 < Real.exp σwSq := Real.one_lt_exp_iff.mpr hσw
    have hterm : 0 < (1 / (n : ℝ)) * (Real.exp σwSq - 1) := by positivity
    linarith
  have hlim_rhs : Tendsto (fun x : ℝ ↦ phiLogVar n (x + σwSq))
      (nhdsWithin 0 (Ioi 0)) (nhds Lw) := by
    have hcont : Continuous (fun x : ℝ ↦ phiLogVar n (x + σwSq)) :=
      (continuous_phiLogVar hn).comp (continuous_id.add continuous_const)
    have h0 : phiLogVar n (0 + σwSq) = Lw := by rw [zero_add]
    rw [← h0]
    exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim_lhs : Tendsto (fun x : ℝ ↦ ((n : ℝ) / x) * (phiLogVar n x) ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have h1 := tendsto_phiLogVar_div_nhdsWithin_zero (n := n)
    have h2 : Tendsto (phiLogVar n) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa [phiLogVar_zero] using
        ((continuous_phiLogVar hn).tendsto 0).mono_left nhdsWithin_le_nhds
    have hprod : Tendsto (fun x : ℝ ↦ (n : ℝ) * (phiLogVar n x / x * phiLogVar n x))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa using (h1.mul h2).const_mul (n : ℝ)
    refine hprod.congr fun x ↦ by ring
  have hdiff : Tendsto (fun x : ℝ ↦ phiLogVar n (x + σwSq) - ((n : ℝ) / x) * (phiLogVar n x) ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds Lw) := by
    simpa using hlim_rhs.sub hlim_lhs
  filter_upwards [hdiff (Ioi_mem_nhds hLw_pos)] with x hx
  change 0 < phiLogVar n (x + σwSq) - ((n : ℝ) / x) * (phiLogVar n x) ^ 2 at hx
  dsimp only [phiLogVar] at hx
  linarith

/-- For fixed `2 ≤ n` and `0 ≤ σwSq`, the Wilkinson Schur-complement denominator
`L_{fw} - (n / σ_f^2) L_f^2` becomes strictly negative for sufficiently large `σ_f^2`,
explaining the finite-variance divergence of `MI_{ln}` noted in Section IV. -/
theorem wilkinson_den_neg_of_large_sigmaF {n : ℕ} (hn : 2 ≤ n) {σwSq : ℝ} (hσw : 0 ≤ σwSq) :
    ∀ᶠ σfSq in Filter.atTop,
      Real.log (1 + (1 / (n : ℝ)) * (Real.exp (σfSq + σwSq) - 1)) <
        ((n : ℝ) / σfSq) * (Real.log (1 + (1 / (n : ℝ)) * (Real.exp σfSq - 1))) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by linarith)
  have hbig : ∀ᶠ x : ℝ in Filter.atTop, max (Real.log n + 1) (4 * Real.log n + σwSq + 1) < x :=
    Filter.eventually_gt_atTop _
  filter_upwards [hbig] with x hx
  have hx1 : Real.log n + 1 < x := lt_of_le_of_lt (le_max_left _ _) hx
  have hx2 : 4 * Real.log n + σwSq + 1 < x := lt_of_le_of_lt (le_max_right _ _) hx
  have hx_pos : 0 < x := by linarith
  have hupper : Real.log (1 + (1 / (n : ℝ)) * (Real.exp (x + σwSq) - 1)) ≤ x + σwSq := by
    have hpos_arg : 0 < 1 + (1 / (n : ℝ)) * (Real.exp (x + σwSq) - 1) := by
      have hexp : 1 < Real.exp (x + σwSq) := Real.one_lt_exp_iff.mpr (by linarith)
      have hterm : 0 < (1 / (n : ℝ)) * (Real.exp (x + σwSq) - 1) := by positivity
      linarith
    rw [Real.log_le_iff_le_exp hpos_arg]
    have hexp_ge_n : (n : ℝ) ≤ Real.exp (x + σwSq) := by
      rw [← Real.exp_log hn_pos]
      exact Real.exp_le_exp.mpr (by linarith)
    have hrew : 1 + (1 / (n : ℝ)) * (Real.exp (x + σwSq) - 1) =
        ((n : ℝ) - 1) / (n : ℝ) + Real.exp (x + σwSq) / (n : ℝ) := by
      field_simp [hn_pos.ne']; ring
    rw [hrew]
    have h1 : ((n : ℝ) - 1) / (n : ℝ) ≤ Real.exp (x + σwSq) / (n : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hn_pos.le
    have h2 : Real.exp (x + σwSq) / (n : ℝ) + Real.exp (x + σwSq) / (n : ℝ) ≤
        Real.exp (x + σwSq) := by
      rw [← two_mul, mul_div_assoc', div_le_iff₀ hn_pos]
      nlinarith [Real.exp_pos (x + σwSq)]
    linarith
  have hlower_lf : x - Real.log n < Real.log (1 + (1 / (n : ℝ)) * (Real.exp x - 1)) := by
    have harg_pos : 0 < 1 + (1 / (n : ℝ)) * (Real.exp x - 1) := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have hexp : 0 < Real.exp x := Real.exp_pos x
      have hrew : 1 + (1 / (n : ℝ)) * (Real.exp x - 1) =
          ((n : ℝ) - 1 + Real.exp x) / (n : ℝ) := by
        field_simp [hn_pos.ne']; ring
      rw [hrew]; positivity
    rw [Real.lt_log_iff_exp_lt harg_pos, Real.exp_sub, Real.exp_log hn_pos]
    have hrew : Real.exp x / (n : ℝ) = (1 / (n : ℝ)) * Real.exp x := by ring
    rw [hrew]
    have h1n : (1 / (n : ℝ)) < 1 := by rw [div_lt_one hn_pos]; linarith
    linarith
  have hsub_pos : 0 < x - Real.log n := by linarith
  have hsq : (x - Real.log n) ^ 2 < (Real.log (1 + (1 / (n : ℝ)) * (Real.exp x - 1))) ^ 2 :=
    sq_lt_sq' (by linarith) hlower_lf
  have hquad : x + σwSq < ((n : ℝ) / x) * (x - Real.log n) ^ 2 := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hx_pos]
    have hmul2 : 2 * (x - Real.log n) ^ 2 ≤ (n : ℝ) * (x - Real.log n) ^ 2 :=
      mul_le_mul_of_nonneg_right hn2 (sq_nonneg _)
    nlinarith [sq_nonneg (Real.log n)]
  linarith [mul_lt_mul_of_pos_left hsq (div_pos hn_pos hx_pos)]

/-- Noisy-synapse limit (`σ_w^2 → ∞`): for fixed `1 ≤ n` and any `σfSq, γ`, the
Wilkinson lognormal mutual information vanishes (`neuronalLognormalMI n σfSq σwSq γ → 0`). -/
theorem tendsto_neuronalLognormalMI_atTop_sigmaW {n : ℕ} (hn : 1 ≤ n) (σfSq γ : ℝ) :
    Tendsto (fun σwSq : ℝ ↦ neuronalLognormalMI n σfSq σwSq γ) Filter.atTop (nhds 0) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let Q : ℝ := ((wilkinsonLogCovYf n σfSq γ)ᵀ * (kmsMatrix n σfSq γ)⁻¹ *
    wilkinsonLogCovYf n σfSq γ) 0 0
  have hV_top : Tendsto (fun σwSq : ℝ ↦ wilkinsonLogVarY n σfSq σwSq γ)
      Filter.atTop Filter.atTop := by
    have harg_top : Tendsto (fun σwSq : ℝ ↦ (1 / (n : ℝ)) * Real.exp (σfSq + σwSq) +
        (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
          Real.exp (σfSq * γ ^ Int.natAbs ((i : ℤ) - (j : ℤ))))
        Filter.atTop Filter.atTop := by
      have hexp : Tendsto (fun w : ℝ ↦ Real.exp (σfSq + w)) Filter.atTop Filter.atTop :=
        (Real.tendsto_exp_atTop.comp
          (Filter.tendsto_atTop_add_const_left Filter.atTop σfSq tendsto_id)).congr fun _ ↦ rfl
      exact Filter.tendsto_atTop_add_const_right Filter.atTop _
        (hexp.const_mul_atTop (one_div_pos.mpr hn_pos))
    exact (Real.tendsto_log_atTop.comp harg_top).congr fun w ↦
      (wilkinsonLogVarY_def n σfSq w γ).symm
  have hratio : Tendsto (fun σwSq : ℝ ↦
      wilkinsonLogVarY n σfSq σwSq γ / (wilkinsonLogVarY n σfSq σwSq γ - Q))
      Filter.atTop (nhds 1) := by
    have hinv : Tendsto (fun σwSq : ℝ ↦ 1 - Q * (wilkinsonLogVarY n σfSq σwSq γ)⁻¹)
        Filter.atTop (nhds 1) := by
      have h0 : Tendsto (fun σwSq : ℝ ↦ Q * (wilkinsonLogVarY n σfSq σwSq γ)⁻¹)
          Filter.atTop (nhds 0) := by
        simpa using (tendsto_inv_atTop_zero.comp hV_top).const_mul Q
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    have hinv' : Tendsto (fun σwSq : ℝ ↦ (1 - Q * (wilkinsonLogVarY n σfSq σwSq γ)⁻¹)⁻¹)
        Filter.atTop (nhds 1) := by simpa using hinv.inv₀ one_ne_zero
    refine hinv'.congr' ?_
    filter_upwards [hV_top (Filter.eventually_gt_atTop (max |Q| 1))] with w hw
    have hw_pos : 0 < wilkinsonLogVarY n σfSq w γ :=
      lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hw.le
    have hsub_ne : wilkinsonLogVarY n σfSq w γ - Q ≠ 0 := by
      have : |Q| < wilkinsonLogVarY n σfSq w γ := lt_of_le_of_lt (le_max_left _ _) hw
      linarith [(abs_lt.mp this).2]
    field_simp [hw_pos.ne', hsub_ne]
  have hlog : Tendsto (fun σwSq : ℝ ↦ (1 / Real.log 4) *
        Real.log (wilkinsonLogVarY n σfSq σwSq γ / (wilkinsonLogVarY n σfSq σwSq γ - Q)))
      Filter.atTop (nhds 0) := by
    simpa using ((Real.continuousAt_log one_ne_zero).tendsto.comp hratio).const_mul (1 / Real.log 4)
  simpa [neuronalLognormalMI_def, Q] using hlog

/-- Noisy-synapse limit of the linear correlation sensitivity (`repairedNeuronalG → 0` as
`σ_w^2 → ∞`). -/
theorem tendsto_repairedNeuronalG_atTop_sigmaW {n : ℕ} (hn : 2 ≤ n) (σfSq : ℝ) :
    Tendsto (fun σwSq : ℝ ↦ repairedNeuronalG n σfSq σwSq) Filter.atTop (nhds 0) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let Lf : ℝ := Real.log (1 + (1 / (n : ℝ)) * (Real.exp σfSq - 1))
  let Df : ℝ := Real.exp σfSq + (n : ℝ) - 1
  let A : ℝ := (2 * (1 - 1 / (n : ℝ))) / (Df * Lf) - (1 - 1 / (n : ℝ)) / σfSq
  let q₀ : ℝ := ((n : ℝ) / σfSq) * Lf ^ 2
  have hexp_top : Tendsto (fun w : ℝ ↦ Real.exp (σfSq + w)) Filter.atTop Filter.atTop :=
    (Real.tendsto_exp_atTop.comp
      (Filter.tendsto_atTop_add_const_left Filter.atTop σfSq tendsto_id)).congr fun _ ↦ rfl
  have hLfw_top : Tendsto (fun w : ℝ ↦ Real.log (1 + (1 / (n : ℝ)) * (Real.exp (σfSq + w) - 1)))
      Filter.atTop Filter.atTop := by
    have h1 : Tendsto (fun w : ℝ ↦ (1 / (n : ℝ)) * (Real.exp (σfSq + w) - 1) + 1)
        Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right Filter.atTop 1
        ((Filter.tendsto_atTop_add_const_right Filter.atTop (-1) hexp_top).const_mul_atTop
          (one_div_pos.mpr hn_pos))
    exact (Real.tendsto_log_atTop.comp (h1.congr fun w ↦ by ring)).congr fun _ ↦ rfl
  have hDfw_top : Tendsto (fun w : ℝ ↦ Real.exp (σfSq + w) + (n : ℝ) - 1)
      Filter.atTop Filter.atTop :=
    (Filter.tendsto_atTop_add_const_right Filter.atTop ((n : ℝ) - 1) hexp_top).congr fun w ↦ by ring
  have hden1 : Tendsto (fun w : ℝ ↦
      Real.log (1 + (1 / (n : ℝ)) * (Real.exp (σfSq + w) - 1)) - q₀)
      Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop (-q₀) hLfw_top
  have hterm1 : Tendsto (fun w : ℝ ↦
      (2 * (n : ℝ) * Lf ^ 2 * A) /
        (Real.log (1 + (1 / (n : ℝ)) * (Real.exp (σfSq + w) - 1)) - q₀))
      Filter.atTop (nhds 0) := by
    simp_rw [div_eq_mul_inv]
    simpa using (tendsto_inv_atTop_zero.comp hden1).const_mul (2 * (n : ℝ) * Lf ^ 2 * A)
  have hterm2 : Tendsto (fun w : ℝ ↦
      (2 * (n : ℝ) * Lf ^ 2 * (1 - 1 / (n : ℝ))) /
        ((Real.exp (σfSq + w) + (n : ℝ) - 1) *
          Real.log (1 + (1 / (n : ℝ)) * (Real.exp (σfSq + w) - 1)) *
          (Real.log (1 + (1 / (n : ℝ)) * (Real.exp (σfSq + w) - 1)) - q₀)))
      Filter.atTop (nhds 0) := by
    have hprod := (hDfw_top.atTop_mul_atTop₀ hLfw_top).atTop_mul_atTop₀ hden1
    simp_rw [div_eq_mul_inv]
    simpa using (tendsto_inv_atTop_zero.comp hprod).const_mul
      (2 * (n : ℝ) * Lf ^ 2 * (1 - 1 / (n : ℝ)))
  have hdiff : Tendsto (fun w : ℝ ↦
      (2 * (n : ℝ) * Lf ^ 2 * A) /
          (Real.log (1 + (1 / (n : ℝ)) * (Real.exp (σfSq + w) - 1)) - q₀) -
        (2 * (n : ℝ) * Lf ^ 2 * (1 - 1 / (n : ℝ))) /
          ((Real.exp (σfSq + w) + (n : ℝ) - 1) *
            Real.log (1 + (1 / (n : ℝ)) * (Real.exp (σfSq + w) - 1)) *
            (Real.log (1 + (1 / (n : ℝ)) * (Real.exp (σfSq + w) - 1)) - q₀)))
      Filter.atTop (nhds 0) := by
    simpa only [sub_self] using hterm1.sub hterm2
  refine hdiff.congr' ?_
  filter_upwards [hLfw_top (Filter.eventually_gt_atTop (max |q₀| 1)),
    hDfw_top (Filter.eventually_gt_atTop 0)] with w hw hDfw_pos
  have hLfw_pos : 0 < Real.log (1 + (1 / (n : ℝ)) * (Real.exp (σfSq + w) - 1)) :=
    lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hw.le
  have hden1_pos : 0 < Real.log (1 + (1 / (n : ℝ)) * (Real.exp (σfSq + w) - 1)) - q₀ := by
    have hq_lt : |q₀| < Real.log (1 + (1 / (n : ℝ)) * (Real.exp (σfSq + w) - 1)) :=
      lt_of_le_of_lt (le_max_left _ _) hw
    linarith [(abs_lt.mp hq_lt).2]
  have hDfw_ne : Real.exp (σfSq + w) + (n : ℝ) - 1 ≠ 0 := by
    change 0 < Real.exp (σfSq + w) + (n : ℝ) - 1 at hDfw_pos
    exact hDfw_pos.ne'
  rw [repairedNeuronalG_def]
  set Lfw := Real.log (1 + (1 / (n : ℝ)) * (Real.exp (σfSq + w) - 1))
  set Dfw := Real.exp (σfSq + w) + (n : ℝ) - 1
  change (2 * (n : ℝ) * Lf ^ 2 * A) / (Lfw - q₀) -
      (2 * (n : ℝ) * Lf ^ 2 * (1 - 1 / (n : ℝ))) / (Dfw * Lfw * (Lfw - q₀)) =
    (2 * (n : ℝ) * Lf ^ 2 * (A * Lfw - (1 - 1 / (n : ℝ)) / Dfw)) / (Lfw * (Lfw - q₀))
  have hLfw_ne : Lfw ≠ 0 := hLfw_pos.ne'
  have hden1_ne : Lfw - q₀ ≠ 0 := hden1_pos.ne'
  field_simp [hLfw_ne, hden1_ne, hDfw_ne]

/-- Small presynaptic variability limit (`σ_f^2 → 0⁺`) at fixed synaptic log-variance `σ_w^2 > 0`:
`repairedNeuronalG n σ_f^2 σ_w^2 / σ_f^2 → 2 * (1 - 1 / n) / (n * L_w)` (which approaches
`2 / (n * L_w)` for `n ≫ 1`, matching Section IV.A). -/
theorem tendsto_repairedNeuronalG_div_sigmaF_zero {n : ℕ} (hn : 2 ≤ n) {σwSq : ℝ} (hσw : 0 < σwSq) :
    let Lw := Real.log (1 + (1 / (n : ℝ)) * (Real.exp σwSq - 1))
    Tendsto (fun σfSq : ℝ ↦ repairedNeuronalG n σfSq σwSq / σfSq)
      (nhdsWithin 0 (Ioi 0)) (nhds (2 * (1 - 1 / (n : ℝ)) / ((n : ℝ) * Lw))) := by
  intro Lw
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hLw_pos : 0 < Lw := by
    dsimp only [Lw]
    refine Real.log_pos ?_
    have hexp : 1 < Real.exp σwSq := Real.one_lt_exp_iff.mpr hσw
    have hterm : 0 < (1 / (n : ℝ)) * (Real.exp σwSq - 1) := by positivity
    linarith
  have hLf_div := tendsto_phiLogVar_div_nhdsWithin_zero (n := n)
  have hLf_lim : Tendsto (phiLogVar n) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa [phiLogVar_zero] using
      ((continuous_phiLogVar (by omega : 1 ≤ n)).tendsto 0).mono_left nhdsWithin_le_nhds
  have hLfw_lim : Tendsto (fun x : ℝ ↦ phiLogVar n (x + σwSq))
      (nhdsWithin 0 (Ioi 0)) (nhds Lw) := by
    have hcont : Continuous (fun x : ℝ ↦ phiLogVar n (x + σwSq)) :=
      (continuous_phiLogVar (by omega : 1 ≤ n)).comp (continuous_id.add continuous_const)
    have h0 : phiLogVar n (0 + σwSq) = Lw := by rw [zero_add]; rfl
    rw [← h0]
    exact (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hDf_lim : Tendsto (fun x : ℝ ↦ Real.exp x + (n : ℝ) - 1)
      (nhdsWithin 0 (Ioi 0)) (nhds (n : ℝ)) := by
    have hcont : Continuous (fun x : ℝ ↦ Real.exp x + (n : ℝ) - 1) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hDfw_lim : Tendsto (fun x : ℝ ↦ Real.exp (x + σwSq) + (n : ℝ) - 1)
      (nhdsWithin 0 (Ioi 0)) (nhds (Real.exp σwSq + (n : ℝ) - 1)) := by
    have hcont : Continuous (fun x : ℝ ↦ Real.exp (x + σwSq) + (n : ℝ) - 1) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hDfw_pos : 0 < Real.exp σwSq + (n : ℝ) - 1 := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hexp : 0 < Real.exp σwSq := Real.exp_pos _
    linarith
  have hq_lim : Tendsto (fun x : ℝ ↦ ((n : ℝ) / x) * (phiLogVar n x) ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hprod : Tendsto (fun x : ℝ ↦ (n : ℝ) * (phiLogVar n x / x * phiLogVar n x))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa using (hLf_div.mul hLf_lim).const_mul (n : ℝ)
    exact hprod.congr fun x ↦ by ring
  have hden1_lim : Tendsto (fun x : ℝ ↦
      phiLogVar n (x + σwSq) - ((n : ℝ) / x) * (phiLogVar n x) ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds Lw) := by
    simpa using hLfw_lim.sub hq_lim
  have hden_lim : Tendsto (fun x : ℝ ↦
      phiLogVar n (x + σwSq) * (phiLogVar n (x + σwSq) - ((n : ℝ) / x) * (phiLogVar n x) ^ 2))
      (nhdsWithin 0 (Ioi 0)) (nhds (Lw * Lw)) :=
    hLfw_lim.mul hden1_lim
  have hnum1 : Tendsto (fun x : ℝ ↦
      2 * (n : ℝ) * (phiLogVar n x / x) *
        (2 * (1 - 1 / (n : ℝ)) / (Real.exp x + (n : ℝ) - 1)) * phiLogVar n (x + σwSq))
      (nhdsWithin 0 (Ioi 0))
      (nhds (2 * (n : ℝ) * (1 / (n : ℝ)) * (2 * (1 - 1 / (n : ℝ)) / (n : ℝ)) * Lw)) :=
    ((((hLf_div.const_mul (2 * (n : ℝ))).mul
      ((tendsto_const_nhds (x := 2 * (1 - 1 / (n : ℝ)))).div hDf_lim hn_pos.ne')).mul hLfw_lim))
  have hnum2 : Tendsto (fun x : ℝ ↦
      2 * (n : ℝ) * (phiLogVar n x / x) ^ 2 * (1 - 1 / (n : ℝ)) * phiLogVar n (x + σwSq))
      (nhdsWithin 0 (Ioi 0))
      (nhds (2 * (n : ℝ) * (1 / (n : ℝ)) ^ 2 * (1 - 1 / (n : ℝ)) * Lw)) :=
    ((((hLf_div.pow 2).const_mul (2 * (n : ℝ))).mul_const (1 - 1 / (n : ℝ))).mul hLfw_lim)
  have hnum3 : Tendsto (fun x : ℝ ↦
      2 * (n : ℝ) * (phiLogVar n x / x) * phiLogVar n x *
        ((1 - 1 / (n : ℝ)) / (Real.exp (x + σwSq) + (n : ℝ) - 1)))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have h := (((hLf_div.const_mul (2 * (n : ℝ))).mul hLf_lim).mul
      ((tendsto_const_nhds (x := 1 - 1 / (n : ℝ))).div hDfw_lim hDfw_pos.ne'))
    simpa using h
  have htot : Tendsto (fun x : ℝ ↦
      (2 * (n : ℝ) * (phiLogVar n x / x) *
          (2 * (1 - 1 / (n : ℝ)) / (Real.exp x + (n : ℝ) - 1)) * phiLogVar n (x + σwSq) -
        2 * (n : ℝ) * (phiLogVar n x / x) ^ 2 * (1 - 1 / (n : ℝ)) * phiLogVar n (x + σwSq) -
        2 * (n : ℝ) * (phiLogVar n x / x) * phiLogVar n x *
          ((1 - 1 / (n : ℝ)) / (Real.exp (x + σwSq) + (n : ℝ) - 1))) /
        (phiLogVar n (x + σwSq) *
          (phiLogVar n (x + σwSq) - ((n : ℝ) / x) * (phiLogVar n x) ^ 2)))
      (nhdsWithin 0 (Ioi 0))
      (nhds ((2 * (n : ℝ) * (1 / (n : ℝ)) * (2 * (1 - 1 / (n : ℝ)) / (n : ℝ)) * Lw -
        2 * (n : ℝ) * (1 / (n : ℝ)) ^ 2 * (1 - 1 / (n : ℝ)) * Lw - 0) / (Lw * Lw))) :=
    ((hnum1.sub hnum2).sub hnum3).div hden_lim (mul_ne_zero hLw_pos.ne' hLw_pos.ne')
  have hlim_eq : (2 * (n : ℝ) * (1 / (n : ℝ)) * (2 * (1 - 1 / (n : ℝ)) / (n : ℝ)) * Lw -
      2 * (n : ℝ) * (1 / (n : ℝ)) ^ 2 * (1 - 1 / (n : ℝ)) * Lw - 0) / (Lw * Lw) =
      2 * (1 - 1 / (n : ℝ)) / ((n : ℝ) * Lw) := by
    field_simp [hn_pos.ne', hLw_pos.ne']
    ring
  rw [hlim_eq] at htot
  refine htot.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hLfw_lim (Ioi_mem_nhds hLw_pos),
    hden1_lim (Ioi_mem_nhds hLw_pos), hDf_lim (Ioi_mem_nhds hn_pos),
    hDfw_lim (Ioi_mem_nhds hDfw_pos)] with x (hx : 0 < x) hLfw_p hden1_p hDf_p hDfw_p
  have hLf_pos : 0 < phiLogVar n x := by
    dsimp only [phiLogVar]
    refine Real.log_pos ?_
    have hexp : 1 < Real.exp x := Real.one_lt_exp_iff.mpr hx
    have hterm : 0 < (1 / (n : ℝ)) * (Real.exp x - 1) := by positivity
    linarith
  change 0 < phiLogVar n (x + σwSq) at hLfw_p
  change 0 < phiLogVar n (x + σwSq) - ((n : ℝ) / x) * (phiLogVar n x) ^ 2 at hden1_p
  change 0 < Real.exp x + (n : ℝ) - 1 at hDf_p
  change 0 < Real.exp (x + σwSq) + (n : ℝ) - 1 at hDfw_p
  rw [repairedNeuronalG_def]
  set a := phiLogVar n x
  set b := phiLogVar n (x + σwSq)
  set df := Real.exp x + (n : ℝ) - 1
  set dfw := Real.exp (x + σwSq) + (n : ℝ) - 1
  change (2 * (n : ℝ) * (a / x) * (2 * (1 - 1 / (n : ℝ)) / df) * b -
      2 * (n : ℝ) * (a / x) ^ 2 * (1 - 1 / (n : ℝ)) * b -
      2 * (n : ℝ) * (a / x) * a * ((1 - 1 / (n : ℝ)) / dfw)) /
      (b * (b - ((n : ℝ) / x) * a ^ 2)) =
    ((2 * (n : ℝ) * a ^ 2 *
      (((2 * (1 - 1 / (n : ℝ))) / (df * a) - (1 - 1 / (n : ℝ)) / x) * b -
        (1 - 1 / (n : ℝ)) / dfw)) /
      (b * (b - ((n : ℝ) / x) * a ^ 2))) / x
  have ha : a ≠ 0 := hLf_pos.ne'
  have hb : b ≠ 0 := hLfw_p.ne'
  have hd1 : b - ((n : ℝ) / x) * a ^ 2 ≠ 0 := hden1_p.ne'
  have hdf : df ≠ 0 := hDf_p.ne'
  have hdfw : dfw ≠ 0 := hDfw_p.ne'
  field_simp [hx.ne', hn_pos.ne', ha, hb, hd1, hdf, hdfw]

/-- Low-variability limit (`σ_f^2 = t * sf`, `σ_w^2 = t * sw`, `t → 0⁺`) of the unperturbed
lognormal MI ratio `L_{fw} / (L_{fw} - (n / σ_f^2) L_f^2) → 1 + sf / sw` (Eq. (34)). -/
theorem tendsto_wilkinson_ratio_low_var {n : ℕ} (hn : 1 ≤ n) {sf sw : ℝ}
    (hsf : 0 < sf) (hsw : 0 < sw) :
    Tendsto (fun t : ℝ ↦
        let Lf := Real.log (1 + (1 / (n : ℝ)) * (Real.exp (t * sf) - 1))
        let Lfw := Real.log (1 + (1 / (n : ℝ)) * (Real.exp (t * sf + t * sw) - 1))
        Lfw / (Lfw - ((n : ℝ) / (t * sf)) * Lf ^ 2))
      (nhdsWithin 0 (Ioi 0)) (nhds (1 + sf / sw)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hLf_t := tendsto_phiLogVar_linear_div_zero n hsf
  have hLfw_t : Tendsto (fun t : ℝ ↦ phiLogVar n (t * sf + t * sw) / t)
      (nhdsWithin 0 (Ioi 0)) (nhds ((sf + sw) / (n : ℝ))) :=
    (tendsto_phiLogVar_linear_div_zero n (by linarith : 0 < sf + sw)).congr fun t ↦ by
      rw [show t * (sf + sw) = t * sf + t * sw by ring]
  have hq_t : Tendsto (fun t : ℝ ↦ ((n : ℝ) / sf) * (phiLogVar n (t * sf) / t) ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds (sf / (n : ℝ))) := by
    have h := (hLf_t.pow 2).const_mul ((n : ℝ) / sf)
    have heq : ((n : ℝ) / sf) * (sf / (n : ℝ)) ^ 2 = sf / (n : ℝ) := by
      field_simp [hn_pos.ne', hsf.ne']
    rwa [heq] at h
  have hden_t : Tendsto (fun t : ℝ ↦
      phiLogVar n (t * sf + t * sw) / t - ((n : ℝ) / sf) * (phiLogVar n (t * sf) / t) ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds (sw / (n : ℝ))) := by
    have h := hLfw_t.sub hq_t
    have heq : (sf + sw) / (n : ℝ) - sf / (n : ℝ) = sw / (n : ℝ) := by ring
    rwa [heq] at h
  have hdiv : Tendsto (fun t : ℝ ↦
      (phiLogVar n (t * sf + t * sw) / t) /
        (phiLogVar n (t * sf + t * sw) / t -
          ((n : ℝ) / sf) * (phiLogVar n (t * sf) / t) ^ 2))
      (nhdsWithin 0 (Ioi 0)) (nhds (((sf + sw) / (n : ℝ)) / (sw / (n : ℝ)))) :=
    hLfw_t.div hden_t (div_ne_zero hsw.ne' hn_pos.ne')
  have hlim_eq : ((sf + sw) / (n : ℝ)) / (sw / (n : ℝ)) = 1 + sf / sw := by
    field_simp [hn_pos.ne', hsw.ne']; ring
  rw [hlim_eq] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    hden_t (Ioi_mem_nhds (div_pos hsw hn_pos))] with t (ht : 0 < t) hden_p
  change 0 < phiLogVar n (t * sf + t * sw) / t -
      ((n : ℝ) / sf) * (phiLogVar n (t * sf) / t) ^ 2 at hden_p
  set a := phiLogVar n (t * sf)
  set b := phiLogVar n (t * sf + t * sw)
  change (b / t) / (b / t - ((n : ℝ) / sf) * (a / t) ^ 2) =
    b / (b - ((n : ℝ) / (t * sf)) * a ^ 2)
  have hd1 : b / t - ((n : ℝ) / sf) * (a / t) ^ 2 ≠ 0 := hden_p.ne'
  have hd2 : b - ((n : ℝ) / (t * sf)) * a ^ 2 ≠ 0 := by
    intro h0
    apply hd1
    have : b / t - ((n : ℝ) / sf) * (a / t) ^ 2 = (b - ((n : ℝ) / (t * sf)) * a ^ 2) / t := by
      field_simp [ht.ne', hsf.ne']
    rw [this, h0, zero_div]
  field_simp [ht.ne', hsf.ne', hd1, hd2]

/-- Low-variability limit (`σ_f^2 = t * sf`, `σ_w^2 = t * sw`, `t → 0⁺`) of the linear
correlation sensitivity `repairedNeuronalG n (t * sf) (t * sw) → 2 * (1 - 1 / n) * sf / (sw + sf)`
(whose large-`n` limit is `2 * sf / (sw + sf)` in Eq. (34)). -/
theorem tendsto_repairedNeuronalG_low_var {n : ℕ} (hn : 2 ≤ n) {sf sw : ℝ}
    (hsf : 0 < sf) (hsw : 0 < sw) :
    Tendsto (fun t : ℝ ↦ repairedNeuronalG n (t * sf) (t * sw))
      (nhdsWithin 0 (Ioi 0)) (nhds (2 * (1 - 1 / (n : ℝ)) * sf / (sw + sf))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hLf_t := tendsto_phiLogVar_linear_div_zero n hsf
  have hLfw_t : Tendsto (fun t : ℝ ↦ phiLogVar n (t * sf + t * sw) / t)
      (nhdsWithin 0 (Ioi 0)) (nhds ((sf + sw) / (n : ℝ))) :=
    (tendsto_phiLogVar_linear_div_zero n (by linarith : 0 < sf + sw)).congr
      fun t ↦ by rw [show t * (sf + sw) = t * sf + t * sw by ring]
  have hDf_lim : Tendsto (fun t : ℝ ↦ Real.exp (t * sf) + (n : ℝ) - 1)
      (nhdsWithin 0 (Ioi 0)) (nhds (n : ℝ)) := by
    have hcont : Continuous (fun t : ℝ ↦ Real.exp (t * sf) + (n : ℝ) - 1) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hDfw_lim : Tendsto (fun t : ℝ ↦ Real.exp (t * sf + t * sw) + (n : ℝ) - 1)
      (nhdsWithin 0 (Ioi 0)) (nhds (n : ℝ)) := by
    have hcont : Continuous (fun t : ℝ ↦ Real.exp (t * sf + t * sw) + (n : ℝ) - 1) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hq_t : Tendsto (fun t : ℝ ↦ ((n : ℝ) / sf) * (phiLogVar n (t * sf) / t) ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds (sf / (n : ℝ))) := by
    have h := (hLf_t.pow 2).const_mul ((n : ℝ) / sf)
    have heq : ((n : ℝ) / sf) * (sf / (n : ℝ)) ^ 2 = sf / (n : ℝ) := by
      field_simp [hn_pos.ne', hsf.ne']
    rwa [heq] at h
  have hden1_t : Tendsto (fun t : ℝ ↦
      phiLogVar n (t * sf + t * sw) / t - ((n : ℝ) / sf) * (phiLogVar n (t * sf) / t) ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds (sw / (n : ℝ))) := by
    have h := hLfw_t.sub hq_t
    have heq : (sf + sw) / (n : ℝ) - sf / (n : ℝ) = sw / (n : ℝ) := by ring
    rwa [heq] at h
  have hden_t := hLfw_t.mul hden1_t
  have hnum1 : Tendsto (fun t : ℝ ↦
      2 * (n : ℝ) * (phiLogVar n (t * sf) / t) *
        (2 * (1 - 1 / (n : ℝ)) / (Real.exp (t * sf) + (n : ℝ) - 1)) *
        (phiLogVar n (t * sf + t * sw) / t))
      (nhdsWithin 0 (Ioi 0))
      (nhds (2 * (n : ℝ) * (sf / (n : ℝ)) * (2 * (1 - 1 / (n : ℝ)) / (n : ℝ)) *
        ((sf + sw) / (n : ℝ)))) :=
    ((hLf_t.const_mul (2 * (n : ℝ))).mul
      ((tendsto_const_nhds (x := 2 * (1 - 1 / (n : ℝ)))).div hDf_lim hn_pos.ne')).mul hLfw_t
  have hnum2 : Tendsto (fun t : ℝ ↦
      2 * (n : ℝ) * (phiLogVar n (t * sf) / t) ^ 2 *
        ((1 - 1 / (n : ℝ)) / sf) * (phiLogVar n (t * sf + t * sw) / t))
      (nhdsWithin 0 (Ioi 0))
      (nhds (2 * (n : ℝ) * (sf / (n : ℝ)) ^ 2 * ((1 - 1 / (n : ℝ)) / sf) *
        ((sf + sw) / (n : ℝ)))) :=
    (((hLf_t.pow 2).const_mul (2 * (n : ℝ))).mul_const ((1 - 1 / (n : ℝ)) / sf)).mul hLfw_t
  have hnum3 : Tendsto (fun t : ℝ ↦
      2 * (n : ℝ) * (phiLogVar n (t * sf) / t) ^ 2 *
        ((1 - 1 / (n : ℝ)) / (Real.exp (t * sf + t * sw) + (n : ℝ) - 1)))
      (nhdsWithin 0 (Ioi 0))
      (nhds (2 * (n : ℝ) * (sf / (n : ℝ)) ^ 2 * ((1 - 1 / (n : ℝ)) / (n : ℝ)))) :=
    ((hLf_t.pow 2).const_mul (2 * (n : ℝ))).mul
      ((tendsto_const_nhds (x := 1 - 1 / (n : ℝ))).div hDfw_lim hn_pos.ne')
  have hdiv : Tendsto (fun t : ℝ ↦
      (2 * (n : ℝ) * (phiLogVar n (t * sf) / t) *
          (2 * (1 - 1 / (n : ℝ)) / (Real.exp (t * sf) + (n : ℝ) - 1)) *
          (phiLogVar n (t * sf + t * sw) / t) -
        2 * (n : ℝ) * (phiLogVar n (t * sf) / t) ^ 2 *
          ((1 - 1 / (n : ℝ)) / sf) * (phiLogVar n (t * sf + t * sw) / t) -
        2 * (n : ℝ) * (phiLogVar n (t * sf) / t) ^ 2 *
          ((1 - 1 / (n : ℝ)) / (Real.exp (t * sf + t * sw) + (n : ℝ) - 1))) /
        ((phiLogVar n (t * sf + t * sw) / t) *
          (phiLogVar n (t * sf + t * sw) / t -
            ((n : ℝ) / sf) * (phiLogVar n (t * sf) / t) ^ 2)))
      (nhdsWithin 0 (Ioi 0))
      (nhds ((2 * (n : ℝ) * (sf / (n : ℝ)) * (2 * (1 - 1 / (n : ℝ)) / (n : ℝ)) *
          ((sf + sw) / (n : ℝ)) -
        2 * (n : ℝ) * (sf / (n : ℝ)) ^ 2 * ((1 - 1 / (n : ℝ)) / sf) *
          ((sf + sw) / (n : ℝ)) -
        2 * (n : ℝ) * (sf / (n : ℝ)) ^ 2 * ((1 - 1 / (n : ℝ)) / (n : ℝ))) /
        (((sf + sw) / (n : ℝ)) * (sw / (n : ℝ))))) :=
    ((hnum1.sub hnum2).sub hnum3).div hden_t
      (mul_ne_zero (div_ne_zero (by linarith) hn_pos.ne') (div_ne_zero hsw.ne' hn_pos.ne'))
  have hlim_eq :
      (2 * (n : ℝ) * (sf / (n : ℝ)) * (2 * (1 - 1 / (n : ℝ)) / (n : ℝ)) *
          ((sf + sw) / (n : ℝ)) -
        2 * (n : ℝ) * (sf / (n : ℝ)) ^ 2 * ((1 - 1 / (n : ℝ)) / sf) *
          ((sf + sw) / (n : ℝ)) -
        2 * (n : ℝ) * (sf / (n : ℝ)) ^ 2 * ((1 - 1 / (n : ℝ)) / (n : ℝ))) /
        (((sf + sw) / (n : ℝ)) * (sw / (n : ℝ))) =
      2 * (1 - 1 / (n : ℝ)) * sf / (sw + sf) := by
    field_simp [hn_pos.ne', hsf.ne', hsw.ne', (by linarith : sw + sf ≠ 0)]
    ring
  rw [hlim_eq] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    hLfw_t (Ioi_mem_nhds (div_pos (by linarith) hn_pos)),
    hden1_t (Ioi_mem_nhds (div_pos hsw hn_pos)),
    hDf_lim (Ioi_mem_nhds hn_pos),
    hDfw_lim (Ioi_mem_nhds hn_pos)] with t (ht : 0 < t) hLfw_p hden1_p hDf_p hDfw_p
  have hLf_pos : 0 < phiLogVar n (t * sf) := by
    dsimp only [phiLogVar]
    refine Real.log_pos ?_
    have hexp : 1 < Real.exp (t * sf) := Real.one_lt_exp_iff.mpr (mul_pos ht hsf)
    have hterm : 0 < (1 / (n : ℝ)) * (Real.exp (t * sf) - 1) := by positivity
    linarith
  change 0 < phiLogVar n (t * sf + t * sw) / t at hLfw_p
  change 0 < phiLogVar n (t * sf + t * sw) / t -
      ((n : ℝ) / sf) * (phiLogVar n (t * sf) / t) ^ 2 at hden1_p
  change 0 < Real.exp (t * sf) + (n : ℝ) - 1 at hDf_p
  change 0 < Real.exp (t * sf + t * sw) + (n : ℝ) - 1 at hDfw_p
  rw [repairedNeuronalG_def]
  set a := phiLogVar n (t * sf)
  set b := phiLogVar n (t * sf + t * sw)
  set df := Real.exp (t * sf) + (n : ℝ) - 1
  set dfw := Real.exp (t * sf + t * sw) + (n : ℝ) - 1
  change (2 * (n : ℝ) * (a / t) * (2 * (1 - 1 / (n : ℝ)) / df) * (b / t) -
      2 * (n : ℝ) * (a / t) ^ 2 * ((1 - 1 / (n : ℝ)) / sf) * (b / t) -
      2 * (n : ℝ) * (a / t) ^ 2 * ((1 - 1 / (n : ℝ)) / dfw)) /
      ((b / t) * (b / t - ((n : ℝ) / sf) * (a / t) ^ 2)) =
    (2 * (n : ℝ) * a ^ 2 *
      (((2 * (1 - 1 / (n : ℝ))) / (df * a) - (1 - 1 / (n : ℝ)) / (t * sf)) * b -
        (1 - 1 / (n : ℝ)) / dfw)) /
      (b * (b - ((n : ℝ) / (t * sf)) * a ^ 2))
  have ha : a ≠ 0 := hLf_pos.ne'
  have hb_t : b / t ≠ 0 := hLfw_p.ne'
  have hb : b ≠ 0 := fun h0 ↦ hb_t (by rw [h0, zero_div])
  have hd1_t : b / t - ((n : ℝ) / sf) * (a / t) ^ 2 ≠ 0 := hden1_p.ne'
  have hd1 : b - ((n : ℝ) / (t * sf)) * a ^ 2 ≠ 0 := by
    intro h0
    apply hd1_t
    have : b / t - ((n : ℝ) / sf) * (a / t) ^ 2 = (b - ((n : ℝ) / (t * sf)) * a ^ 2) / t := by
      field_simp [ht.ne', hsf.ne']
    rw [this, h0, zero_div]
  field_simp [ht.ne', hn_pos.ne', hsf.ne', ha, hb_t, hb, hd1_t, hd1, hDf_p.ne', hDfw_p.ne']

/-- Low-variability limit of uncorrelated lognormal MI (Eq. (34) at `γ = 0`):
`neuronalLognormalMI n (t * sf) (t * sw) 0 → (1 / ln 4) ln (1 + sf / sw)` as `t → 0⁺`. -/
theorem tendsto_neuronalLognormalMI_zero_low_var {n : ℕ} (hn : 1 ≤ n) {sf sw : ℝ}
    (hsf : 0 < sf) (hsw : 0 < sw) :
    Tendsto (fun t : ℝ ↦ neuronalLognormalMI n (t * sf) (t * sw) 0)
      (nhdsWithin 0 (Ioi 0)) (nhds ((1 / Real.log 4) * Real.log (1 + sf / sw))) := by
  have hrat := tendsto_wilkinson_ratio_low_var hn hsf hsw
  have hlog := ((Real.continuousAt_log (by positivity)).tendsto.comp hrat).const_mul
    (1 / Real.log 4)
  refine hlog.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  dsimp only [Function.comp_apply]
  rw [neuronalLognormalMI_zero_eq hn (mul_pos ht hsf)]

/-- Low-variability limit in terms of relative variances `rf = Var(f) / ⟨f⟩^2` and
`rw = Var(w) / ⟨w⟩^2` (Eq. (35) at `γ = 0`): setting `σ_f^2 = ln (1 + t * rf)` and
`σ_w^2 = ln (1 + t * rw)`, as `t → 0⁺`, `MI_{ln}(0) → (1 / ln 4) ln (1 + rf / rw)`. -/
theorem tendsto_neuronalLognormalMI_zero_moment_ratio_low_var {n : ℕ} (hn : 1 ≤ n)
    {rf rw : ℝ} (hrf : 0 < rf) (hrw : 0 < rw) :
    Tendsto (fun t : ℝ ↦
        neuronalLognormalMI n (Real.log (1 + t * rf)) (Real.log (1 + t * rw)) 0)
      (nhdsWithin 0 (Ioi 0)) (nhds ((1 / Real.log 4) * Real.log (1 + rf / rw))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog_div : ∀ r : ℝ, 0 < r →
      Tendsto (fun t : ℝ ↦ Real.log (1 + t * r) / t) (nhdsWithin 0 (Ioi 0)) (nhds r) := by
    intro r hr
    have hcont : Continuous (fun t : ℝ ↦ t * r) := by fun_prop
    have hlim0 : Tendsto (fun t : ℝ ↦ t * r) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have hpos0 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), 0 < t * r := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact mul_pos ht hr
    have hmap : Tendsto (fun t : ℝ ↦ t * r) (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlim0, hpos0⟩
    have hcomp := (tendsto_log_one_add_div_nhdsWithin_zero.comp hmap).const_mul r
    rw [mul_one] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    dsimp only [Function.comp_apply]
    field_simp [ht.ne', hr.ne']
  have hlog_lim : ∀ r : ℝ, Tendsto (fun t : ℝ ↦ Real.log (1 + t * r))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    intro r
    have hc : ContinuousAt (fun t : ℝ ↦ Real.log (1 + t * r)) 0 :=
      (Real.continuousAt_log (by norm_num)).comp
        (by fun_prop : ContinuousAt (fun t : ℝ ↦ 1 + t * r) 0)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hLf_t : Tendsto (fun t : ℝ ↦ phiLogVar n (Real.log (1 + t * rf)) / t)
      (nhdsWithin 0 (Ioi 0)) (nhds (rf / (n : ℝ))) := by
    refine tendsto_phiLogVar_comp_div_zero n ?_ (hlog_lim rf) (hlog_div rf hrf)
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact Real.log_pos (by linarith [mul_pos ht hrf])
  have hsum_div : Tendsto (fun t : ℝ ↦
      (Real.log (1 + t * rf) + Real.log (1 + t * rw)) / t)
      (nhdsWithin 0 (Ioi 0)) (nhds (rf + rw)) :=
    ((hlog_div rf hrf).add (hlog_div rw hrw)).congr fun t ↦ by ring
  have hLfw_t : Tendsto (fun t : ℝ ↦
      phiLogVar n (Real.log (1 + t * rf) + Real.log (1 + t * rw)) / t)
      (nhdsWithin 0 (Ioi 0)) (nhds ((rf + rw) / (n : ℝ))) := by
    refine tendsto_phiLogVar_comp_div_zero n ?_ ?_ hsum_div
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact add_pos (Real.log_pos (by linarith [mul_pos ht hrf]))
        (Real.log_pos (by linarith [mul_pos ht hrw]))
    · simpa using (hlog_lim rf).add (hlog_lim rw)
  have hq_t : Tendsto (fun t : ℝ ↦
      ((n : ℝ) / (Real.log (1 + t * rf) / t)) * (phiLogVar n (Real.log (1 + t * rf)) / t) ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds (rf / (n : ℝ))) := by
    have h := ((tendsto_const_nhds (x := (n : ℝ))).div (hlog_div rf hrf) hrf.ne').mul
      (hLf_t.pow 2)
    have heq : ((n : ℝ) / rf) * (rf / (n : ℝ)) ^ 2 = rf / (n : ℝ) := by
      field_simp [hn_pos.ne', hrf.ne']
    rwa [heq] at h
  have hden_t : Tendsto (fun t : ℝ ↦
      phiLogVar n (Real.log (1 + t * rf) + Real.log (1 + t * rw)) / t -
        ((n : ℝ) / (Real.log (1 + t * rf) / t)) * (phiLogVar n (Real.log (1 + t * rf)) / t) ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds (rw / (n : ℝ))) := by
    have h := hLfw_t.sub hq_t
    have heq : (rf + rw) / (n : ℝ) - rf / (n : ℝ) = rw / (n : ℝ) := by ring
    rwa [heq] at h
  have hrat : Tendsto (fun t : ℝ ↦
      (phiLogVar n (Real.log (1 + t * rf) + Real.log (1 + t * rw)) / t) /
        (phiLogVar n (Real.log (1 + t * rf) + Real.log (1 + t * rw)) / t -
          ((n : ℝ) / (Real.log (1 + t * rf) / t)) *
            (phiLogVar n (Real.log (1 + t * rf)) / t) ^ 2))
      (nhdsWithin 0 (Ioi 0)) (nhds (((rf + rw) / (n : ℝ)) / (rw / (n : ℝ)))) :=
    hLfw_t.div hden_t (div_ne_zero hrw.ne' hn_pos.ne')
  have hlim_eq : ((rf + rw) / (n : ℝ)) / (rw / (n : ℝ)) = 1 + rf / rw := by
    field_simp [hn_pos.ne', hrw.ne']; ring
  rw [hlim_eq] at hrat
  have hlog := ((Real.continuousAt_log (by positivity)).tendsto.comp hrat).const_mul
    (1 / Real.log 4)
  refine hlog.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    hden_t (Ioi_mem_nhds (div_pos hrw hn_pos))] with t (ht : 0 < t) hden_p
  change 0 < phiLogVar n (Real.log (1 + t * rf) + Real.log (1 + t * rw)) / t -
      ((n : ℝ) / (Real.log (1 + t * rf) / t)) *
        (phiLogVar n (Real.log (1 + t * rf)) / t) ^ 2 at hden_p
  have hsf_pos : 0 < Real.log (1 + t * rf) := Real.log_pos (by linarith [mul_pos ht hrf])
  dsimp only [Function.comp_apply]
  rw [neuronalLognormalMI_zero_eq hn hsf_pos]
  set s := Real.log (1 + t * rf)
  set a := phiLogVar n s
  set b := phiLogVar n (s + Real.log (1 + t * rw))
  change (1 / Real.log 4) * Real.log ((b / t) / (b / t - ((n : ℝ) / (s / t)) * (a / t) ^ 2)) =
    (1 / Real.log 4) * Real.log (b / (b - ((n : ℝ) / s) * a ^ 2))
  congr 2
  have hs : s ≠ 0 := hsf_pos.ne'
  have hd1 : b / t - ((n : ℝ) / (s / t)) * (a / t) ^ 2 ≠ 0 := hden_p.ne'
  have hd2 : b - ((n : ℝ) / s) * a ^ 2 ≠ 0 := by
    intro h0
    apply hd1
    have : b / t - ((n : ℝ) / (s / t)) * (a / t) ^ 2 = (b - ((n : ℝ) / s) * a ^ 2) / t := by
      field_simp [ht.ne', hs]
    rw [this, h0, zero_div]
  field_simp [ht.ne', hs, hd1, hd2]

end LognormalLimitsAndDenominator

/-! ### 2. Comparison between lognormal and Gaussian neuronal mutual information (Section IV.B) -/

section LognormalVsGaussianComparison

/-- Finite-variance divergence of `MI_{ln}` (Section IV.B, Fig. 4): for any `2 ≤ n` and fixed
synaptic log-variance `0 < σwSq`, there exists a finite presynaptic log-variance `0 < σfSq` where
the Wilkinson Schur-complement denominator `L_{fw} - (n / σ_f^2) L_f^2` vanishes. By contrast,
`neuronalGaussianMI_zero_le` proves `MI_g(0) ≤ (1 / ln 4) ln (1 + mw^2 / vw)` for all `vf > 0`. -/
theorem exists_sigmaF_wilkinson_den_eq_zero {n : ℕ} (hn : 2 ≤ n) {σwSq : ℝ} (hσw : 0 < σwSq) :
    ∃ σfSq : ℝ, 0 < σfSq ∧
      Real.log (1 + (1 / (n : ℝ)) * (Real.exp (σfSq + σwSq) - 1)) =
        ((n : ℝ) / σfSq) * (Real.log (1 + (1 / (n : ℝ)) * (Real.exp σfSq - 1))) ^ 2 := by
  let g : ℝ → ℝ := fun x ↦
    phiLogVar n (x + σwSq) - ((n : ℝ) / x) * (phiLogVar n x) ^ 2
  obtain ⟨a, ha_gt, ha_pos⟩ :=
    ((wilkinson_den_pos_of_small_sigmaF (by omega : 1 ≤ n) hσw).and
      self_mem_nhdsWithin).exists
  change 0 < a at ha_pos
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (wilkinson_den_neg_of_large_sigmaF hn hσw.le)
  let b : ℝ := max (a + 1) M
  have hab : a ≤ b := le_trans (by linarith) (le_max_left _ _)
  have hb_lt := hM b (le_max_right _ _)
  have hcont : ContinuousOn g (Icc a b) := by
    refine ContinuousOn.sub ?_ ?_
    · exact ((continuous_phiLogVar (by omega : 1 ≤ n)).comp
        (continuous_id.add continuous_const)).continuousOn
    · exact ContinuousOn.mul
        (continuousOn_const.div continuousOn_id fun x hx ↦ (lt_of_lt_of_le ha_pos hx.1).ne')
        ((continuous_phiLogVar (by omega : 1 ≤ n)).continuousOn.pow 2)
  have hga : 0 ≤ g a := by
    dsimp only [g, phiLogVar]
    linarith
  have hgb : g b ≤ 0 := by
    dsimp only [g, phiLogVar]
    linarith
  obtain ⟨c, hc_mem, hgc⟩ := intermediate_value_Icc' hab hcont ⟨hgb, hga⟩
  refine ⟨c, lt_of_lt_of_le ha_pos hc_mem.1, ?_⟩
  dsimp only [g, phiLogVar] at hgc
  linarith

/-- Low-variability coincidence of lognormal and Gaussian neuronal MI (Section IV.B): when
`Var(f) / ⟨f⟩^2 = t * sf` and `Var(w) / ⟨w⟩^2 = t * sw` with `t → 0⁺`, both `MI_{ln}(0)` and
`MI_g(0)` converge to the identical limit `(1 / ln 4) ln (1 + sf / sw)`. -/
theorem low_var_lognormal_gaussian_coincide {n : ℕ} (hn : 1 ≤ n) {mf mw sf sw : ℝ}
    (hmf : mf ≠ 0) (hmw : mw ≠ 0) (hsf : 0 < sf) (hsw : 0 < sw) :
    Tendsto (fun t : ℝ ↦
        neuronalLognormalMI n (Real.log (1 + t * sf)) (Real.log (1 + t * sw)) 0)
      (nhdsWithin 0 (Ioi 0)) (nhds ((1 / Real.log 4) * Real.log (1 + sf / sw))) ∧
    Tendsto (fun t : ℝ ↦
        neuronalGaussianMI n mf (t * sf * mf ^ 2) 0
          (gaussianReal mw ⟨max 0 (t * sw * mw ^ 2), le_max_left _ _⟩))
      (nhdsWithin 0 (Ioi 0)) (nhds ((1 / Real.log 4) * Real.log (1 + sf / sw))) := by
  refine ⟨tendsto_neuronalLognormalMI_zero_moment_ratio_low_var hn hsf hsw, ?_⟩
  have hmf2 : 0 < mf ^ 2 := sq_pos_of_ne_zero hmf
  have hmw2 : 0 < mw ^ 2 := sq_pos_of_ne_zero hmw
  have hratio : Tendsto (fun t : ℝ ↦ 1 + (mw ^ 2 * (t * sf * mf ^ 2)) /
      ((mf ^ 2 + t * sf * mf ^ 2) * (t * sw * mw ^ 2)))
      (nhdsWithin 0 (Ioi 0)) (nhds (1 + sf / sw)) := by
    have h1 : Tendsto (fun t : ℝ ↦ 1 + (sf / sw) * (1 + t * sf)⁻¹)
        (nhdsWithin 0 (Ioi 0)) (nhds (1 + sf / sw)) := by
      have hc : Continuous (fun t : ℝ ↦ 1 + t * sf) := by fun_prop
      have hc0 : Tendsto (fun t : ℝ ↦ 1 + t * sf) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have hinv : Tendsto (fun t : ℝ ↦ (1 + t * sf)⁻¹) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
        simpa using hc0.inv₀ one_ne_zero
      simpa using (hinv.const_mul (sf / sw)).const_add 1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have h1tsf : 1 + t * sf ≠ 0 := by positivity
    field_simp [ht.ne', hsw.ne', hmf2.ne', hmw2.ne', h1tsf]
  have hlog := ((Real.continuousAt_log (by positivity)).tendsto.comp hratio).const_mul
    (1 / Real.log 4)
  refine hlog.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  let vw : ℝ≥0 := ⟨max 0 (t * sw * mw ^ 2), le_max_left _ _⟩
  have hvw_val : (vw : ℝ) = t * sw * mw ^ 2 := max_eq_right (by positivity)
  have hvw_pos : 0 < (vw : ℝ) := by rw [hvw_val]; positivity
  dsimp only [Function.comp_apply]
  rw [neuronalGaussianMI_zero_eq hn mf (t * sf * mf ^ 2) (gaussianReal mw vw)
    IsGaussian.memLp_two_id integral_id_gaussianReal variance_id_gaussianReal
    (by positivity) hvw_pos, hvw_val]

/-- Strict lognormal advantage over Gaussian MI for small presynaptic relative variance `rf > 0`
at any fixed synaptic relative variance `rw > 0`: setting `σ_f^2 = ln (1 + rf)`,
`σ_w^2 = ln (1 + rw)`, `vf = rf * mf^2`, and `vw = rw * mw^2`, for all sufficiently small
`rf > 0` we have `MI_g(0) < MI_{ln}(0)`. -/
theorem lognormal_gt_gaussian_zero_of_small_rf {n : ℕ} (hn : 1 ≤ n) {mf mw rw : ℝ}
    (hmf : mf ≠ 0) (hmw : mw ≠ 0) (hrw : 0 < rw) :
    ∀ᶠ rf in nhdsWithin (0 : ℝ) (Ioi 0),
      neuronalGaussianMI n mf (rf * mf ^ 2) 0
          (gaussianReal mw ⟨rw * mw ^ 2, by positivity⟩) <
        neuronalLognormalMI n (Real.log (1 + rf)) (Real.log (1 + rw)) 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hmf2 : 0 < mf ^ 2 := sq_pos_of_ne_zero hmf
  have hmw2 : 0 < mw ^ 2 := sq_pos_of_ne_zero hmw
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  let vw : ℝ≥0 := ⟨rw * mw ^ 2, by positivity⟩
  have hvw_val : (vw : ℝ) = rw * mw ^ 2 := rfl
  have hvw_pos : 0 < (vw : ℝ) := by rw [hvw_val]; positivity
  let Lw : ℝ := Real.log (1 + rw / (n : ℝ))
  have hLw_pos : 0 < Lw := Real.log_pos (by linarith [div_pos hrw hn_pos])
  have hLw_lt : Lw < rw / (n : ℝ) := by
    have hne1 : 1 + rw / (n : ℝ) ≠ 1 := by linarith [div_pos hrw hn_pos]
    have h := Real.log_lt_sub_one_of_pos (by positivity : 0 < 1 + rw / (n : ℝ)) hne1
    dsimp only [Lw]; linarith
  have hslope_diff : (1 / Real.log 4) * (1 / rw) <
      (1 / Real.log 4) * (1 / ((n : ℝ) * Lw)) := by
    refine mul_lt_mul_of_pos_left
      (one_div_lt_one_div_of_lt (mul_pos hn_pos hLw_pos) ?_) (one_div_pos.mpr hlog4)
    calc
      (n : ℝ) * Lw < (n : ℝ) * (rw / (n : ℝ)) := mul_lt_mul_of_pos_left hLw_lt hn_pos
      _ = rw := mul_div_cancel₀ rw hn_pos.ne'
  have hlog_rf_lim : Tendsto (fun rf : ℝ ↦ Real.log (1 + rf))
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hc : ContinuousAt (fun rf : ℝ ↦ Real.log (1 + rf)) 0 :=
      (Real.continuousAt_log (by norm_num)).comp
        (by fun_prop : ContinuousAt (fun rf : ℝ ↦ 1 + rf) 0)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hLf_div : Tendsto (fun rf : ℝ ↦ phiLogVar n (Real.log (1 + rf)) / rf)
      (nhdsWithin 0 (Ioi 0)) (nhds (1 / (n : ℝ))) := by
    refine tendsto_phiLogVar_comp_div_zero n ?_ hlog_rf_lim tendsto_log_one_add_div_nhdsWithin_zero
    filter_upwards [self_mem_nhdsWithin] with rf (hrf : 0 < rf)
    exact Real.log_pos (by linarith)
  have hLfw_lim : Tendsto (fun rf : ℝ ↦
      phiLogVar n (Real.log (1 + rf) + Real.log (1 + rw)))
      (nhdsWithin 0 (Ioi 0)) (nhds Lw) := by
    have hsum_lim : Tendsto (fun rf : ℝ ↦ Real.log (1 + rf) + Real.log (1 + rw))
        (nhdsWithin 0 (Ioi 0)) (nhds (Real.log (1 + rw))) := by
      simpa using hlog_rf_lim.add_const (Real.log (1 + rw))
    have hcomp := ((continuous_phiLogVar hn).tendsto (Real.log (1 + rw))).comp hsum_lim
    have heq0 : phiLogVar n (Real.log (1 + rw)) = Lw := by
      dsimp only [phiLogVar, Lw]
      rw [Real.exp_log (by linarith : 0 < 1 + rw)]
      congr 1; field_simp [hn_pos.ne']; ring
    rwa [heq0] at hcomp
  have hq_div : Tendsto (fun rf : ℝ ↦
      ((n : ℝ) / (Real.log (1 + rf) / rf)) * (phiLogVar n (Real.log (1 + rf)) / rf) ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds (1 / (n : ℝ))) := by
    have h := ((tendsto_const_nhds (x := (n : ℝ))).div
      tendsto_log_one_add_div_nhdsWithin_zero one_ne_zero).mul (hLf_div.pow 2)
    have heq : ((n : ℝ) / 1) * (1 / (n : ℝ)) ^ 2 = 1 / (n : ℝ) := by
      field_simp [hn_pos.ne']
    rwa [heq] at h
  have hq_lim : Tendsto (fun rf : ℝ ↦
      ((n : ℝ) / Real.log (1 + rf)) * (phiLogVar n (Real.log (1 + rf))) ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hid0 : Tendsto (fun rf : ℝ ↦ rf) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have h : Tendsto (fun rf : ℝ ↦
        (((n : ℝ) / (Real.log (1 + rf) / rf)) *
          (phiLogVar n (Real.log (1 + rf)) / rf) ^ 2) * rf)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa using hq_div.mul hid0
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with rf (hrf : 0 < rf)
    have hsf_pos : 0 < Real.log (1 + rf) := Real.log_pos (by linarith)
    set s := Real.log (1 + rf)
    set a := phiLogVar n s
    change (((n : ℝ) / (s / rf)) * (a / rf) ^ 2) * rf = ((n : ℝ) / s) * a ^ 2
    field_simp [hrf.ne', hsf_pos.ne']
  have hden_lim : Tendsto (fun rf : ℝ ↦
      phiLogVar n (Real.log (1 + rf) + Real.log (1 + rw)) -
        ((n : ℝ) / Real.log (1 + rf)) * (phiLogVar n (Real.log (1 + rf))) ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds Lw) := by
    simpa using hLfw_lim.sub hq_lim
  have hln_slope : Tendsto (fun rf : ℝ ↦
      neuronalLognormalMI n (Real.log (1 + rf)) (Real.log (1 + rw)) 0 / rf)
      (nhdsWithin 0 (Ioi 0)) (nhds ((1 / Real.log 4) * (1 / ((n : ℝ) * Lw)))) := by
    let u : ℝ → ℝ := fun rf ↦
      (((n : ℝ) / (Real.log (1 + rf) / rf)) * (phiLogVar n (Real.log (1 + rf)) / rf) ^ 2) /
        (phiLogVar n (Real.log (1 + rf) + Real.log (1 + rw)) -
          ((n : ℝ) / Real.log (1 + rf)) * (phiLogVar n (Real.log (1 + rf))) ^ 2)
    have hu_lim : Tendsto u (nhdsWithin 0 (Ioi 0)) (nhds ((1 / (n : ℝ)) / Lw)) :=
      hq_div.div hden_lim hLw_pos.ne'
    have hu_pos : ∀ᶠ rf in nhdsWithin 0 (Ioi 0), 0 < u rf :=
      hu_lim (Ioi_mem_nhds (div_pos (one_div_pos.mpr hn_pos) hLw_pos))
    have hprod_lim : Tendsto (fun rf : ℝ ↦ rf * u rf) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa using (tendsto_id.mono_left nhdsWithin_le_nhds).mul hu_lim
    have hprod_pos : ∀ᶠ rf in nhdsWithin 0 (Ioi 0), 0 < rf * u rf := by
      filter_upwards [self_mem_nhdsWithin, hu_pos] with rf (hrf : 0 < rf) hu
      exact mul_pos hrf hu
    have hmap : Tendsto (fun rf : ℝ ↦ rf * u rf)
        (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hprod_lim, hprod_pos⟩
    have hcomp := ((tendsto_log_one_add_div_nhdsWithin_zero.comp hmap).mul hu_lim).const_mul
      (1 / Real.log 4)
    have hlim_eq : (1 / Real.log 4) * (1 * ((1 / (n : ℝ)) / Lw)) =
        (1 / Real.log 4) * (1 / ((n : ℝ) * Lw)) := by
      field_simp [hn_pos.ne', hLw_pos.ne']
    rw [hlim_eq] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hden_lim (Ioi_mem_nhds hLw_pos), hu_pos] with
      rf (hrf : 0 < rf) hden_pos hu
    change 0 < phiLogVar n (Real.log (1 + rf) + Real.log (1 + rw)) -
        ((n : ℝ) / Real.log (1 + rf)) * (phiLogVar n (Real.log (1 + rf))) ^ 2 at hden_pos
    have hsf_pos : 0 < Real.log (1 + rf) := Real.log_pos (by linarith)
    dsimp only [Function.comp_apply]
    rw [neuronalLognormalMI_zero_eq hn hsf_pos]
    have harg_eq :
        Real.log (1 + (1 / (n : ℝ)) * (Real.exp (Real.log (1 + rf) + Real.log (1 + rw)) - 1)) /
        (Real.log (1 + (1 / (n : ℝ)) * (Real.exp (Real.log (1 + rf) + Real.log (1 + rw)) - 1)) -
          ((n : ℝ) / Real.log (1 + rf)) *
            (Real.log (1 + (1 / (n : ℝ)) * (Real.exp (Real.log (1 + rf)) - 1))) ^ 2) =
        1 + rf * u rf := by
      set s := Real.log (1 + rf)
      set a := phiLogVar n s
      set b := phiLogVar n (s + Real.log (1 + rw))
      change b / (b - ((n : ℝ) / s) * a ^ 2) =
        1 + rf * ((((n : ℝ) / (s / rf)) * (a / rf) ^ 2) / (b - ((n : ℝ) / s) * a ^ 2))
      have hs : s ≠ 0 := hsf_pos.ne'
      have hd : b - ((n : ℝ) / s) * a ^ 2 ≠ 0 := hden_pos.ne'
      have hbs : b * s - (n : ℝ) * a ^ 2 ≠ 0 := by
        intro h0
        apply hd
        have : b - ((n : ℝ) / s) * a ^ 2 = (b * s - (n : ℝ) * a ^ 2) / s := by field_simp [hs]
        rw [this, h0, zero_div]
      field_simp [hrf.ne', hs, hd, hbs]
      ring
    rw [harg_eq]
    have hru_ne : rf * u rf ≠ 0 := (mul_pos hrf hu).ne'
    field_simp [hrf.ne', hru_ne]
  have hg_slope : Tendsto (fun rf : ℝ ↦
      neuronalGaussianMI n mf (rf * mf ^ 2) 0 (gaussianReal mw vw) / rf)
      (nhdsWithin 0 (Ioi 0)) (nhds ((1 / Real.log 4) * (1 / rw))) := by
    let v : ℝ → ℝ := fun rf ↦ 1 / ((1 + rf) * rw)
    have hv_lim : Tendsto v (nhdsWithin 0 (Ioi 0)) (nhds (1 / rw)) := by
      have hc : ContinuousAt v 0 := by
        dsimp only [v]
        refine continuousAt_const.div ?_ (by linarith)
        fun_prop
      simpa [v] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hv_pos : ∀ᶠ rf in nhdsWithin 0 (Ioi 0), 0 < v rf :=
      hv_lim (Ioi_mem_nhds (one_div_pos.mpr hrw))
    have hprod_lim : Tendsto (fun rf : ℝ ↦ rf * v rf) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      simpa using (tendsto_id.mono_left nhdsWithin_le_nhds).mul hv_lim
    have hprod_pos : ∀ᶠ rf in nhdsWithin 0 (Ioi 0), 0 < rf * v rf := by
      filter_upwards [self_mem_nhdsWithin, hv_pos] with rf (hrf : 0 < rf) hv
      exact mul_pos hrf hv
    have hmap : Tendsto (fun rf : ℝ ↦ rf * v rf)
        (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hprod_lim, hprod_pos⟩
    have hcomp := ((tendsto_log_one_add_div_nhdsWithin_zero.comp hmap).mul hv_lim).const_mul
      (1 / Real.log 4)
    have hlim_eq : (1 / Real.log 4) * (1 * (1 / rw)) = (1 / Real.log 4) * (1 / rw) := by ring
    rw [hlim_eq] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with rf (hrf : 0 < rf)
    dsimp only [Function.comp_apply]
    rw [neuronalGaussianMI_zero_eq hn mf (rf * mf ^ 2) (gaussianReal mw vw)
      IsGaussian.memLp_two_id integral_id_gaussianReal variance_id_gaussianReal
      (by positivity) hvw_pos, hvw_val]
    dsimp only [v]
    have h1rf : 1 + rf ≠ 0 := by positivity
    have harg_eq : 1 + (mw ^ 2 * (rf * mf ^ 2)) / ((mf ^ 2 + rf * mf ^ 2) * (rw * mw ^ 2)) =
        1 + rf * (1 / ((1 + rf) * rw)) := by
      field_simp [hmf2.ne', hmw2.ne', hrw.ne', h1rf]
    rw [harg_eq]
    have hrv_ne : rf * (1 / ((1 + rf) * rw)) ≠ 0 := by positivity
    field_simp [hrf.ne', hrv_ne]
  have hdiff := hln_slope.sub hg_slope
  filter_upwards [self_mem_nhdsWithin, hdiff (Ioi_mem_nhds (sub_pos.mpr hslope_diff))] with
    rf (hrf : 0 < rf) hpos
  change 0 < neuronalLognormalMI n (Real.log (1 + rf)) (Real.log (1 + rw)) 0 / rf -
      neuronalGaussianMI n mf (rf * mf ^ 2) 0 (gaussianReal mw vw) / rf at hpos
  have hdiv_lt : neuronalGaussianMI n mf (rf * mf ^ 2) 0 (gaussianReal mw vw) / rf <
      neuronalLognormalMI n (Real.log (1 + rf)) (Real.log (1 + rw)) 0 / rf := by
    linarith
  convert (div_lt_div_iff_of_pos_right hrf).mp hdiv_lt

end LognormalVsGaussianComparison

end Papers.arxiv_2307_00017

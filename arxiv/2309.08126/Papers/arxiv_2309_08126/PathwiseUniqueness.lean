module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxun Li, Yanni Xiao, "Analysis of a
   stochastic SIR model with media effects", arXiv:2309.08126 (v1),
   https://arxiv.org/abs/2309.08126v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08126.TruncatedSIR

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LipschitzSDE
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import TauCeti.Probability.Process.HittingTime

/-!
# Pathwise Uniqueness and Truncated Exit-Box Estimates for the Stochastic SIR Model

This module establishes pathwise uniqueness for positive solutions of the stochastic SIR model
with media effects and constructs the regular truncated approximations together with box exit
stopping times and sample-path upper bounds needed for Theorem 2.1 of Li and Xiao
(`arXiv:2309.08126v1`):
1. `Papers.arxiv_2309_08126.IsStochasticSIRSolution.indist_of_ae_pos`: any two positive strong
   solutions starting from `(S₀, I₀, R₀) ∈ ℝ₊³` are `P`-indistinguishable.
2. `Papers.arxiv_2309_08126.exists_regular_trunc_solution`,
   `Papers.arxiv_2309_08126.exitTimeGammaBox`,
   `Papers.arxiv_2309_08126.isStoppingTime_exitTimeGammaBox`,
   `Papers.arxiv_2309_08126.mem_gammaBox3_of_lt_exitTime`,
   `Papers.arxiv_2309_08126.mem_closure_gammaBox3_of_le_exitTime`, and
   `Papers.arxiv_2309_08126.ae_population_bound_up_to_exitTime`.

## Main declarations

* `Papers.arxiv_2309_08126.IsStochasticSIRSolution.indist_of_ae_pos`
* `Papers.arxiv_2309_08126.exitTimeGammaBox`
* `Papers.arxiv_2309_08126.isStoppingTime_exitTimeGammaBox`
* `Papers.arxiv_2309_08126.exists_regular_trunc_solution`
* `Papers.arxiv_2309_08126.ae_population_bound_up_to_exitTime`

## Source correspondence

* `LiXiao0131.tex` (`arXiv:2309.08126v1`, Section 2.1):
  * Theorem 2.1, uniqueness, stopping times `τ_k`, and equation
    `\label{thm3.1-S,I,R}` (`S, I, R ≤ N(0) ∨ Λ/μ` on `[0, τ_k]`):
    `IsStochasticSIRSolution.indist_of_ae_pos` and `ae_population_bound_up_to_exitTime`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2309_08126

section PathwiseUniquenessAndBoxes

theorem trunc_eqOn_gammaBox3_succ (p : StochasticSIRParams) (k : ℕ) :
    Set.EqOn (truncDrift p ((k : ℝ) + 1)) (sirDrift p) (gammaBox3 (k + 1)) ∧
    Set.EqOn (truncDiff p ((k : ℝ) + 1)) (sirDiff p) (gammaBox3 (k + 1)) := by
  have hk1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have hcl : ∀ x ∈ gammaBox3 (k + 1), ∀ i : Fin 3, clampBox ((k : ℝ) + 1) (x i) = x i := by
    intro x hx i
    rw [mem_gammaBox3_iff, mem_gammaBox_iff, Nat.cast_add, Nat.cast_one] at hx
    apply clampBox_eq_self
    rw [abs_le]
    rcases i with ⟨_ | _ | _ | i, hi⟩
    · have h0 : (0 : ℝ) < x 0 := lt_trans (div_pos one_pos (by positivity)) hx.1
      change -((k : ℝ) + 1) ≤ x 0 ∧ x 0 ≤ (k : ℝ) + 1
      exact ⟨by linarith [hx.2.1], hx.2.1.le⟩
    · have h1 : (0 : ℝ) < x 1 := lt_trans (div_pos one_pos (by positivity)) hx.2.2.1
      change -((k : ℝ) + 1) ≤ x 1 ∧ x 1 ≤ (k : ℝ) + 1
      exact ⟨by linarith [hx.2.2.2.1], hx.2.2.2.1.le⟩
    · have h2 : (0 : ℝ) < x 2 := lt_trans (div_pos one_pos (by positivity)) hx.2.2.2.2.1
      change -((k : ℝ) + 1) ≤ x 2 ∧ x 2 ≤ (k : ℝ) + 1
      exact ⟨by linarith [hx.2.2.2.2.2], hx.2.2.2.2.2.le⟩
    · omega
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · ext i
    fin_cases i <;>
      simp [truncIncidence_apply, hcl x hx 0, hcl x hx 1, hcl x hx 2, mul_assoc]
  · ext i
    fin_cases i <;>
      simp [truncIncidence_apply, hcl x hx 0, hcl x hx 1, mul_assoc]

theorem brownianIntegrable_of_isStronglyPredictable_bdd
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {H : ℝ≥0 → Ω → ℝ}
    (hH_pred : IsStronglyPredictable ℱ H) {M : ℝ} (_hM : 0 ≤ M)
    (hH_bdd : ∀ s ω, |H s ω| ≤ M) :
    BrownianIntegrable ℱ P H := by
  refine ⟨hH_pred, fun T ↦ ?_⟩
  have hmeas : AEStronglyMeasurable (Function.uncurry H)
      (((volume.restrict (Set.Ioc 0 (T : ℝ))).comap ((↑) : ℝ≥0 → ℝ)).prod P) :=
    (hH_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable
  exact MemLp.of_bound hmeas M (.of_forall fun p ↦ by
    rw [Real.norm_eq_abs]; exact hH_bdd p.1 p.2)

theorem isItoProcess_congr_ae_coeffs
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X μ₁ σ₁ μ₂ σ₂ : ℝ≥0 → Ω → ℝ}
    (hX : IsItoProcess ℱ W P X μ₁ σ₁)
    (hμ₂_pred : IsStronglyPredictable ℱ μ₂)
    (hμ₂_int : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn (fun s ↦ μ₂ s ω) (Set.Ioc 0 T) nnvolume)
    (hσ₂_loc : LocallyBrownianIntegrable ℱ P σ₂)
    (heq_μ : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, μ₁ s ω = μ₂ s ω)
    (heq_σ : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, σ₁ s ω = σ₂ s ω) :
    IsItoProcess ℱ W P X μ₂ σ₂ := by
  have hW := hX.isFilteredPreBrownian
  have hcW := hX.ae_continuous_W
  have hloc_eq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      hW.localItoIntegral σ₁ t ω = hW.localItoIntegral σ₂ t ω := by
    have hsub_loc : LocallyBrownianIntegrable ℱ P (σ₁ - σ₂) :=
      hX.locallyBrownianIntegrable_diff.sub hσ₂_loc
    have hdiff_zero := ae_all_iff.mpr fun q : ℚ ↦
      hW.localItoIntegral_eq_zero_on_event_ae hcW hsub_loc (q : ℝ).toNNReal
    filter_upwards [heq_σ, hW.ae_continuous_localItoIntegral hcW hsub_loc, hdiff_zero,
      hW.localItoIntegral_sub_indist hcW hX.locallyBrownianIntegrable_diff hσ₂_loc]
      with ω hσω hc_diff hzq hsub t
    have hq0 : ∀ q : ℚ, hW.localItoIntegral (σ₁ - σ₂) (q : ℝ).toNNReal ω = 0 :=
      fun q ↦ hzq q fun s _ ↦ sub_eq_zero.mpr (hσω s)
    have hcl : (t : ℝ≥0) ∈ closure (Set.range (fun q : ℚ ↦ (q : ℝ).toNNReal)) := by
      rw [mem_closure_iff_nhds]; intro U hU
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
      obtain ⟨q, hq1, _⟩ := exists_rat_btwn (lt_add_of_pos_right (t : ℝ) hε)
      refine ⟨(q : ℝ).toNNReal, hball ?_, ⟨q, rfl⟩⟩
      rw [Metric.mem_ball, NNReal.dist_eq, Real.coe_toNNReal q (le_trans t.coe_nonneg hq1.le),
        abs_of_nonneg (sub_nonneg.mpr hq1.le)]
      linarith
    have h0 : hW.localItoIntegral (σ₁ - σ₂) t ω = 0 :=
      (isClosed_eq hc_diff continuous_const).closure_subset_iff.mpr
        (by rintro _ ⟨q, rfl⟩; exact hq0 q) hcl
    have hsub_t := hsub t; simp only [Pi.sub_apply] at hsub_t; linarith
  refine ⟨hW, hcW, hX.isStronglyPredictable_X, hX.ae_continuous_X, hμ₂_pred, hμ₂_int, hσ₂_loc, ?_⟩
  filter_upwards [hX.eq_indist, heq_μ, hloc_eq] with ω hXeq hμω hσω t
  have h1 := hXeq t
  have hint_eq : (∫ s in Set.Ioc 0 t, μ₁ s ω ∂nnvolume) = ∫ s in Set.Ioc 0 t, μ₂ s ω ∂nnvolume :=
    setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ hμω s
  rw [h1, hint_eq, hσω t]

private lemma isBrownianItoProcess_of_isItoProcess_bdd
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X₀ : Ω → ℝ} {X μ σ : ℝ≥0 → Ω → ℝ}
    (hX : IsItoProcess ℱ W P X μ σ) (hX₀ : StronglyMeasurable[ℱ 0] X₀)
    (hX₀_L2 : MemLp X₀ 2 P) (hX0 : ∀ᵐ ω ∂P, X 0 ω = X₀ ω)
    (hμ_bi : BrownianIntegrable ℱ P μ) (hσ_bi : BrownianIntegrable ℱ P σ) :
    IsBrownianItoProcess hX.isFilteredPreBrownian X₀ μ σ X := by
  have hW := hX.isFilteredPreBrownian
  have hcW := hX.ae_continuous_W
  rw [isBrownianItoProcess_iff]
  refine ⟨hX₀, hX₀_L2, hμ_bi, hσ_bi, hX.isStronglyPredictable_X.stronglyAdapted,
    hX.ae_continuous_X, fun t ↦ ?_⟩
  filter_upwards [hX.eq_indist, hX0,
    (hW.localItoIntegral_eq_itoIntegral_indist hcW hσ_bi).ae_eq_eval t] with ω hXt hX0ω hloc
  have hXt' := hXt t
  have htm : timeMeasure t = nnvolume.restrict (Set.Ioc 0 t) := by
    rw [timeMeasure_def, nnvolume_def]
  rw [htm, ← hX0ω, ← hloc]
  exact hXt'

private lemma isBrownianItoProcess_congr_indist
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {hW : IsFilteredPreBrownianReal ℱ W P}
    {X₀ : Ω → ℝ} {b₁ σ₁ b₂ σ₂ X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianItoProcess hW X₀ b₁ σ₁ X) (hY_sa : StronglyAdapted ℱ Y)
    (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hb₂_bi : BrownianIntegrable ℱ P b₂) (hσ₂_bi : BrownianIntegrable ℱ P σ₂)
    (hind : Y ≡ᵐ[P] X)
    (hb_ae : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, b₁ s ω = b₂ s ω)
    (hσ_ae : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, σ₁ s ω = σ₂ s ω)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) :
    IsBrownianItoProcess hW X₀ b₂ σ₂ Y := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [isBrownianItoProcess_iff]
  refine ⟨hX.stronglyMeasurable_init, hX.memLp_init, hb₂_bi, hσ₂_bi, hY_sa, hY_cont, fun t ↦ ?_⟩
  have hdiff0 : ∀ᵐ ω ∂P, hW.itoIntegral (σ₁ - σ₂) t ω = 0 := by
    have hloc0 := hW.localItoIntegral_eq_zero_on_event_ae hcW
      (hX.brownianIntegrable_diffusion.locallyBrownianIntegrable.sub
        hσ₂_bi.locallyBrownianIntegrable) t
    have hito_eq := (hW.localItoIntegral_eq_itoIntegral_indist hcW
      (hX.brownianIntegrable_diffusion.sub hσ₂_bi)).ae_eq_eval t
    filter_upwards [hσ_ae, hloc0, hito_eq] with ω hσω hloc hloc_ito
    rw [← hloc_ito]
    exact hloc fun s _ ↦ sub_eq_zero.mpr (hσω s)
  have hito_sub :=
    (hW.itoIntegral_sub_indist hcW hX.brownianIntegrable_diffusion hσ₂_bi).ae_eq_eval t
  filter_upwards [hind.ae_eq_eval t, hX.ae_eq_decomp t, hb_ae, hdiff0, hito_sub]
    with ω hYX hXeq hbω hd0 hsub
  have hint : ∫ s, b₁ s ω ∂timeMeasure t = ∫ s, b₂ s ω ∂timeMeasure t :=
    integral_congr_ae (ae_of_all _ fun s ↦ hbω s)
  have hdiff_eq : hW.itoIntegral σ₁ t ω = hW.itoIntegral σ₂ t ω := by
    simp only [Pi.sub_apply] at hd0 hsub
    linarith
  rw [hYX, hXeq, hint, hdiff_eq]

private lemma continuous_truncCoeff_coord (p : StochasticSIRParams) {R : ℝ} (hR : 0 ≤ R)
    (i : Fin 3) :
    Continuous (fun x : Fin 3 → ℝ ↦ truncDrift p R x i) ∧
    Continuous (fun x : Fin 3 → ℝ ↦ truncDiff p R x i) := by
  obtain ⟨L, _, hlip⟩ := isLipschitzBoundSDECoeff_trunc p hR
  have hlip' := isLipschitzBoundSDECoeff_iff.mp hlip
  have hL : 0 ≤ L := hlip'.1
  have hcont_of_lip {f : (Fin 3 → ℝ) → ℝ}
      (hf : ∀ y x, |f y - f x| ≤ L * ∑ j : Fin 3, |y j - x j|) : Continuous f := by
    refine continuous_iff_continuousAt.mpr fun x ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
    refine ⟨ε / (3 * L + 1), by positivity, fun {y} hy ↦ ?_⟩
    have hy' : dist y x < ε / (3 * L + 1) := hy
    rw [Real.dist_eq]
    have hcomp (j : Fin 3) : |y j - x j| ≤ dist y x := by
      simpa only [Real.dist_eq] using dist_le_pi_dist y x j
    have hsum : ∑ j : Fin 3, |y j - x j| ≤ 3 * dist y x := by
      calc ∑ j : Fin 3, |y j - x j| ≤ ∑ _j : Fin 3, dist y x := Finset.sum_le_sum fun j _ ↦ hcomp j
        _ = 3 * dist y x := by simp [Finset.sum_const, nsmul_eq_mul]
    have hbd := (hf y x).trans (mul_le_mul_of_nonneg_left hsum hL)
    calc |f y - f x| ≤ L * (3 * dist y x) := hbd
      _ = (3 * L) * dist y x := by ring
      _ ≤ (3 * L) * (ε / (3 * L + 1)) := mul_le_mul_of_nonneg_left hy'.le (by positivity)
      _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
  exact ⟨hcont_of_lip fun y x ↦ hlip'.2.2.1 y x i, hcont_of_lip fun y x ↦ hlip'.2.2.2.1 y x i⟩

private lemma isBrownianSDESystemSolution_sir_of_ae_pos
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {p : StochasticSIRParams}
    {S₀ I₀ R₀ : ℝ} {S I R : ℝ≥0 → Ω → ℝ}
    (hnull0 : ∀ s : Set Ω, P s = 0 → MeasurableSet[ℱ 0] s)
    (sol : IsStochasticSIRSolution ℱ B P p S₀ I₀ R₀ S I R)
    (hpos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (S t ω, I t ω, R t ω) ∈ positiveOctant) :
    let B₀ : ℝ := max (S₀ + I₀ + R₀) (p.Λ / p.μ)
    let R_box : ℝ := max B₀ 1 + 1
    IsBrownianSDESystemSolution sol.2.1.isFilteredPreBrownian
      (fun _ ↦ ![S₀, I₀, R₀]) (truncDrift p R_box) (truncDiff p R_box) ![S, I, R] := by
  intro B₀ R_box
  have hB := sol.2.1.isFilteredPreBrownian
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hpop := sol.ae_totalPopulation_le
  let N_null : Set Ω := {ω | ¬((∀ t : ℝ≥0, (S t ω, I t ω, R t ω) ∈ positiveOctant) ∧
      (∀ t : ℝ≥0, S t ω + I t ω + R t ω ≤ B₀) ∧
      Continuous (fun t ↦ S t ω) ∧ Continuous (fun t ↦ I t ω) ∧
      Continuous (fun t ↦ R t ω))}
  have hN_ae : ∀ᵐ ω ∂P, ω ∉ N_null := by
    filter_upwards [hpos, hpop, sol.2.1.ae_continuous_X, sol.2.2.1.ae_continuous_X,
      sol.2.2.2.ae_continuous_X] with ω hp hN hcS hcI hcR
    exact not_not.mpr ⟨hp, hN, hcS, hcI, hcR⟩
  have hN_null : P N_null = 0 := by
    rw [ae_iff] at hN_ae
    rwa [show {ω | ¬ω ∉ N_null} = N_null from by ext ω; simp] at hN_ae
  have hN_meas0 : MeasurableSet[ℱ 0] N_null := hnull0 N_null hN_null
  classical
  let S_cl (t : ℝ≥0) (ω : Ω) : ℝ := if ω ∈ N_null then 0 else S t ω
  let I_cl (t : ℝ≥0) (ω : Ω) : ℝ := if ω ∈ N_null then 0 else I t ω
  let R_cl (t : ℝ≥0) (ω : Ω) : ℝ := if ω ∈ N_null then 0 else R t ω
  have hB₀_nn : 0 ≤ B₀ := by
    obtain ⟨ω, hω⟩ := hN_ae.exists
    have hg : (∀ t, (S t ω, I t ω, R t ω) ∈ positiveOctant) ∧
        (∀ t, S t ω + I t ω + R t ω ≤ B₀) ∧ Continuous (fun t ↦ S t ω) ∧
        Continuous (fun t ↦ I t ω) ∧ Continuous (fun t ↦ R t ω) := by
      simpa [N_null] using hω
    have ⟨hS0, hI0, hR0⟩ := hg.1 0
    linarith [hg.2.1 0]
  have hR_box_pos : 0 < R_box := by dsimp [R_box]; positivity
  have hB_le_box : B₀ ≤ R_box := by dsimp [R_box]; linarith [le_max_left B₀ 1]
  have hcl_bdd (t : ℝ≥0) (ω : Ω) :
      (0 ≤ S_cl t ω ∧ S_cl t ω ≤ R_box) ∧
      (0 ≤ I_cl t ω ∧ I_cl t ω ≤ R_box) ∧
      (0 ≤ R_cl t ω ∧ R_cl t ω ≤ R_box) := by
    by_cases hω : ω ∈ N_null
    · simp only [S_cl, I_cl, R_cl, ite_eq_left hω]
      exact ⟨⟨le_rfl, hR_box_pos.le⟩, ⟨le_rfl, hR_box_pos.le⟩, ⟨le_rfl, hR_box_pos.le⟩⟩
    · simp only [S_cl, I_cl, R_cl, ite_eq_right hω]
      have hg : (∀ t, (S t ω, I t ω, R t ω) ∈ positiveOctant) ∧
          (∀ t, S t ω + I t ω + R t ω ≤ B₀) ∧ Continuous (fun t ↦ S t ω) ∧
          Continuous (fun t ↦ I t ω) ∧ Continuous (fun t ↦ R t ω) := by
        simpa [N_null] using hω
      have ⟨hSt, hIt, hRt⟩ := hg.1 t
      have hNt := hg.2.1 t
      exact ⟨⟨hSt.le, by linarith⟩, ⟨hIt.le, by linarith⟩, ⟨hRt.le, by linarith⟩⟩
  have h_ite_pred {Z : ℝ≥0 → Ω → ℝ} (hZ_sa : StronglyAdapted ℱ Z)
      (hZ_cont : ∀ ω, ω ∉ N_null → Continuous (fun t ↦ Z t ω)) :
      IsStronglyPredictable ℱ (fun t ω ↦ if ω ∈ N_null then (0 : ℝ) else Z t ω) := by
    refine StronglyAdapted.isStronglyPredictable_of_continuous
      (fun t ↦ StronglyMeasurable.ite (ℱ.mono bot_le _ hN_meas0)
        stronglyMeasurable_const (hZ_sa t)) fun ω ↦ ?_
    by_cases hω : ω ∈ N_null
    · rw [show (fun t ↦ if ω ∈ N_null then (0 : ℝ) else Z t ω) = fun _ ↦ 0 from
        funext fun _ ↦ ite_eq_left hω]
      exact continuous_const
    · rw [show (fun t ↦ if ω ∈ N_null then (0 : ℝ) else Z t ω) = fun t ↦ Z t ω from
        funext fun _ ↦ ite_eq_right hω]
      exact hZ_cont ω hω
  have hS_pred : IsStronglyPredictable ℱ S_cl :=
    h_ite_pred sol.2.1.isStronglyPredictable_X.stronglyAdapted fun ω hω ↦ (not_not.mp hω).2.2.1
  have hI_pred : IsStronglyPredictable ℱ I_cl :=
    h_ite_pred sol.2.2.1.isStronglyPredictable_X.stronglyAdapted fun ω hω ↦ (not_not.mp hω).2.2.2.1
  have hR_pred : IsStronglyPredictable ℱ R_cl :=
    h_ite_pred sol.2.2.2.isStronglyPredictable_X.stronglyAdapted fun ω hω ↦ (not_not.mp hω).2.2.2.2
  have hcl_eq (t : ℝ≥0) (ω : Ω) :
      truncDrift p R_box ![S_cl t ω, I_cl t ω, R_cl t ω] =
        sirDrift p ![S_cl t ω, I_cl t ω, R_cl t ω] ∧
      truncDiff p R_box ![S_cl t ω, I_cl t ω, R_cl t ω] =
        sirDiff p ![S_cl t ω, I_cl t ω, R_cl t ω] := by
    have hb := hcl_bdd t ω
    have c0 : clampBox R_box (S_cl t ω) = S_cl t ω :=
      clampBox_eq_self (abs_le.mpr ⟨by linarith [hb.1.1], hb.1.2⟩)
    have c1 : clampBox R_box (I_cl t ω) = I_cl t ω :=
      clampBox_eq_self (abs_le.mpr ⟨by linarith [hb.2.1.1], hb.2.1.2⟩)
    have c2 : clampBox R_box (R_cl t ω) = R_cl t ω :=
      clampBox_eq_self (abs_le.mpr ⟨by linarith [hb.2.2.1], hb.2.2.2⟩)
    refine ⟨?_, ?_⟩
    · ext i; fin_cases i <;>
        simp [truncIncidence_apply, c0, c1, c2, mul_assoc]
    · ext i; fin_cases i <;>
        simp [truncIncidence_apply, c0, c1, mul_assoc]
  obtain ⟨_, M, hlip_bd⟩ := isLipschitzBoundSDECoeff_trunc p hR_box_pos.le
  obtain ⟨_, hM, _, _, hb_bdd, hσ_bdd⟩ := isLipschitzBoundSDECoeff_iff.mp hlip_bd
  have hvec_meas : @Measurable (ℝ≥0 × Ω) (Fin 3 → ℝ) ℱ.predictable _
      (fun q ↦ ![S_cl q.1 q.2, I_cl q.1 q.2, R_cl q.1 q.2]) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    rw [measurable_pi_iff]
    intro i; fin_cases i
    · exact hS_pred.measurable
    · exact hI_pred.measurable
    · exact hR_pred.measurable
  have hb_pred (i : Fin 3) :
      IsStronglyPredictable ℱ (fun t ω ↦ truncDrift p R_box ![S_cl t ω, I_cl t ω, R_cl t ω] i) :=
    ((continuous_truncCoeff_coord p hR_box_pos.le i).1.measurable.comp
      hvec_meas).stronglyMeasurable
  have hσ_pred (i : Fin 3) :
      IsStronglyPredictable ℱ (fun t ω ↦ truncDiff p R_box ![S_cl t ω, I_cl t ω, R_cl t ω] i) :=
    ((continuous_truncCoeff_coord p hR_box_pos.le i).2.measurable.comp
      hvec_meas).stronglyMeasurable
  have hvec_ae : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      (![S_cl s ω, I_cl s ω, R_cl s ω] : Fin 3 → ℝ) = (fun j ↦ ![S, I, R] j s ω) := by
    filter_upwards [hN_ae] with ω hω s
    ext j; fin_cases j <;> simp [S_cl, I_cl, R_cl, ite_eq_right hω]
  have hb_ae_eq (i : Fin 3) : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      truncDrift p R_box (fun j ↦ ![S, I, R] j s ω) i =
        truncDrift p R_box ![S_cl s ω, I_cl s ω, R_cl s ω] i :=
    hvec_ae.mono fun ω hω s ↦ congrFun (congrArg (truncDrift p R_box) (hω s).symm) i
  have hσ_ae_eq (i : Fin 3) : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      truncDiff p R_box (fun j ↦ ![S, I, R] j s ω) i =
        truncDiff p R_box ![S_cl s ω, I_cl s ω, R_cl s ω] i :=
    hvec_ae.mono fun ω hω s ↦ congrFun (congrArg (truncDiff p R_box) (hω s).symm) i
  have hb_int (i : Fin 3) :
      ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn
        (fun s ↦ truncDrift p R_box ![S_cl s ω, I_cl s ω, R_cl s ω] i) (Set.Ioc 0 T) nnvolume :=
    (brownianIntegrable_of_isStronglyPredictable_bdd (hb_pred i) hM fun s ω ↦
      hb_bdd _ i).locallyBrownianIntegrable.ae_integrableOn
  have hσ_loc (i : Fin 3) :
      LocallyBrownianIntegrable ℱ P
        (fun t ω ↦ truncDiff p R_box ![S_cl t ω, I_cl t ω, R_cl t ω] i) :=
    (brownianIntegrable_of_isStronglyPredictable_bdd (hσ_pred i) hM fun s ω ↦
      hσ_bdd _ i).locallyBrownianIntegrable
  have hX_coord (i : Fin 3) : IsItoProcess ℱ B P (![S, I, R] i)
      (fun t ω ↦ truncDrift p R_box (fun j ↦ ![S, I, R] j t ω) i)
      (fun t ω ↦ truncDiff p R_box (fun j ↦ ![S, I, R] j t ω) i) := by
    have heq_b : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
        (match i with
          | 0 => p.Λ - p.β * Real.exp (-p.α * I s ω) * S s ω * I s ω - p.μ * S s ω
          | 1 => p.β * Real.exp (-p.α * I s ω) * S s ω * I s ω - (p.μ + p.γ) * I s ω
          | 2 => p.γ * I s ω - p.μ * R s ω) =
        truncDrift p R_box ![S_cl s ω, I_cl s ω, R_cl s ω] i := by
      filter_upwards [hN_ae] with ω hω s
      have hs : S_cl s ω = S s ω := ite_eq_right hω
      have hi : I_cl s ω = I s ω := ite_eq_right hω
      have hr : R_cl s ω = R s ω := ite_eq_right hω
      rw [(hcl_eq s ω).1, hs, hi, hr]
      fin_cases i <;> rfl
    have heq_σ : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
        (match i with
          | 0 => -p.σ * Real.exp (-p.α * I s ω) * S s ω * I s ω
          | 1 => p.σ * Real.exp (-p.α * I s ω) * S s ω * I s ω
          | 2 => (0 : ℝ)) =
        truncDiff p R_box ![S_cl s ω, I_cl s ω, R_cl s ω] i := by
      filter_upwards [hN_ae] with ω hω s
      have hs : S_cl s ω = S s ω := ite_eq_right hω
      have hi : I_cl s ω = I s ω := ite_eq_right hω
      rw [(hcl_eq s ω).2, hs, hi]
      fin_cases i <;> rfl
    have hstep1 : IsItoProcess ℱ B P (![S, I, R] i)
        (fun t ω ↦ truncDrift p R_box ![S_cl t ω, I_cl t ω, R_cl t ω] i)
        (fun t ω ↦ truncDiff p R_box ![S_cl t ω, I_cl t ω, R_cl t ω] i) := by
      fin_cases i
      · exact isItoProcess_congr_ae_coeffs sol.2.1 (hb_pred 0) (hb_int 0) (hσ_loc 0) heq_b heq_σ
      · exact isItoProcess_congr_ae_coeffs sol.2.2.1 (hb_pred 1) (hb_int 1) (hσ_loc 1) heq_b heq_σ
      · exact isItoProcess_congr_ae_coeffs sol.2.2.2 (hb_pred 2) (hb_int 2) (hσ_loc 2) heq_b heq_σ
    have hvec_orig : @Measurable (ℝ≥0 × Ω) (Fin 3 → ℝ) ℱ.predictable _
        (fun q ↦ fun j : Fin 3 ↦ ![S, I, R] j q.1 q.2) := by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      rw [measurable_pi_iff]
      intro j; fin_cases j
      · exact sol.2.1.isStronglyPredictable_X.measurable
      · exact sol.2.2.1.isStronglyPredictable_X.measurable
      · exact sol.2.2.2.isStronglyPredictable_X.measurable
    have hb_orig_pred :
        IsStronglyPredictable ℱ (fun t ω ↦ truncDrift p R_box (fun j ↦ ![S, I, R] j t ω) i) :=
      ((continuous_truncCoeff_coord p hR_box_pos.le i).1.measurable.comp
        hvec_orig).stronglyMeasurable
    have hσ_orig_pred :
        IsStronglyPredictable ℱ (fun t ω ↦ truncDiff p R_box (fun j ↦ ![S, I, R] j t ω) i) :=
      ((continuous_truncCoeff_coord p hR_box_pos.le i).2.measurable.comp
        hvec_orig).stronglyMeasurable
    exact isItoProcess_congr_ae_coeffs hstep1 hb_orig_pred
      (brownianIntegrable_of_isStronglyPredictable_bdd hb_orig_pred hM fun s ω ↦
        hb_bdd _ i).locallyBrownianIntegrable.ae_integrableOn
      (brownianIntegrable_of_isStronglyPredictable_bdd hσ_orig_pred hM fun s ω ↦
        hσ_bdd _ i).locallyBrownianIntegrable
      ((hb_ae_eq i).mono fun _ h s ↦ (h s).symm)
      ((hσ_ae_eq i).mono fun _ h s ↦ (h s).symm)
  rw [isBrownianSDESystemSolution_iff]
  intro i
  have hinit_eq : ∀ᵐ ω ∂P, (![S, I, R] i) 0 ω = (![S₀, I₀, R₀] : Fin 3 → ℝ) i := by
    filter_upwards [sol.1] with ω ⟨h0S, h0I, h0R⟩
    fin_cases i <;> simp [h0S, h0I, h0R]
  exact isBrownianItoProcess_of_isItoProcess_bdd (hX_coord i) stronglyMeasurable_const
    (memLp_const _) hinit_eq
    (brownianIntegrable_of_isStronglyPredictable_bdd (hX_coord i).stronglyPredictable_drift hM
      fun s ω ↦ hb_bdd _ i)
    (brownianIntegrable_of_isStronglyPredictable_bdd
      (hX_coord i).locallyBrownianIntegrable_diff.isStronglyPredictable hM
      fun s ω ↦ hσ_bdd _ i)

/-- **Pathwise uniqueness**: any two positive strong solutions
`(S₁, I₁, R₁)` and `(S₂, I₂, R₂)` of the stochastic SIR model with the same positive initial
condition `(S₀, I₀, R₀) ∈ ℝ₊³` are `P`-indistinguishable. -/
theorem IsStochasticSIRSolution.indist_of_ae_pos
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {p : StochasticSIRParams}
    {S₀ I₀ R₀ : ℝ} {S₁ I₁ R₁ S₂ I₂ R₂ : ℝ≥0 → Ω → ℝ}
    (hnull0 : ∀ s : Set Ω, P s = 0 → MeasurableSet[ℱ 0] s)
    (sol₁ : IsStochasticSIRSolution ℱ B P p S₀ I₀ R₀ S₁ I₁ R₁)
    (sol₂ : IsStochasticSIRSolution ℱ B P p S₀ I₀ R₀ S₂ I₂ R₂)
    (hpos₁ : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (S₁ t ω, I₁ t ω, R₁ t ω) ∈ positiveOctant)
    (hpos₂ : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (S₂ t ω, I₂ t ω, R₂ t ω) ∈ positiveOctant) :
    (S₁ ≡ᵐ[P] S₂) ∧ (I₁ ≡ᵐ[P] I₂) ∧ (R₁ ≡ᵐ[P] R₂) := by
  have hcB := sol₁.2.1.ae_continuous_W
  let B₀ : ℝ := max (S₀ + I₀ + R₀) (p.Λ / p.μ)
  let R_box : ℝ := max B₀ 1 + 1
  have hR_box_nn : 0 ≤ R_box := by dsimp [R_box]; positivity
  obtain ⟨L, _, hlip⟩ := isLipschitzBoundSDECoeff_trunc p hR_box_nn
  have hsol₁ := isBrownianSDESystemSolution_sir_of_ae_pos hnull0 sol₁ hpos₁
  have hsol₂ := isBrownianSDESystemSolution_sir_of_ae_pos hnull0 sol₂ hpos₂
  have hind := isBrownianSDESystemSolution_indist_of_lipschitz hcB hlip.isLipschitzSDECoeff
    hsol₁ hsol₂
  exact ⟨hind 0, hind 1, hind 2⟩

theorem exists_regular_trunc_solution
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P)
    (hcB : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    (hnull0 : ∀ s : Set Ω, P s = 0 → MeasurableSet[ℱ 0] s)
    (p : StochasticSIRParams) (S₀ I₀ R₀ : ℝ) (k : ℕ) :
    ∃ X : Fin 3 → ℝ≥0 → Ω → ℝ,
      IsBrownianSDESystemSolution hB (fun _ ↦ ![S₀, I₀, R₀])
        (truncDrift p ((k : ℝ) + 1)) (truncDiff p ((k : ℝ) + 1)) X ∧
      (∀ (i : Fin 3) (ω : Ω), X i 0 ω = (![S₀, I₀, R₀] : Fin 3 → ℝ) i) ∧
      (∀ (i : Fin 3) (ω : Ω), Continuous (fun t ↦ X i t ω)) ∧
      (∀ i : Fin 3, StronglyAdapted ℱ (X i)) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨L, M, hcoeff⟩ := isLipschitzBoundSDECoeff_trunc p (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
  obtain ⟨X_raw, -, hX_raw⟩ := exists_isBrownianSDESystemSolution_of_lipschitzBound hB hcB
    (X₀ := fun _ ↦ ![S₀, I₀, R₀]) (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ memLp_const _) hcoeff
  rw [isBrownianSDESystemSolution_iff] at hX_raw
  let N_null : Set Ω := {ω | ¬((∀ i : Fin 3, X_raw i 0 ω = (![S₀, I₀, R₀] : Fin 3 → ℝ) i) ∧
      (∀ i : Fin 3, Continuous (fun t ↦ X_raw i t ω)))}
  have hN_ae : ∀ᵐ ω ∂P, ω ∉ N_null := by
    filter_upwards [ae_all_iff.mpr fun i ↦ (hX_raw i).zero_ae_eq hcB,
      ae_all_iff.mpr fun i ↦ (hX_raw i).ae_continuous] with ω h0 hc
    exact not_not.mpr ⟨h0, hc⟩
  have hN_null : P N_null = 0 := by
    rw [ae_iff] at hN_ae
    rwa [show {ω | ¬ω ∉ N_null} = N_null from by ext ω; simp] at hN_ae
  have hN_meas0 : MeasurableSet[ℱ 0] N_null := hnull0 N_null hN_null
  classical
  let X (i : Fin 3) (t : ℝ≥0) (ω : Ω) : ℝ :=
    if ω ∈ N_null then (![S₀, I₀, R₀] : Fin 3 → ℝ) i else X_raw i t ω
  have hX0 (i : Fin 3) (ω : Ω) : X i 0 ω = (![S₀, I₀, R₀] : Fin 3 → ℝ) i := by
    by_cases hω : ω ∈ N_null
    · simp only [X, ite_eq_left hω]
    · simp only [X, ite_eq_right hω]
      have hω' : (∀ i : Fin 3, X_raw i 0 ω = (![S₀, I₀, R₀] : Fin 3 → ℝ) i) ∧
          (∀ i : Fin 3, Continuous (fun t ↦ X_raw i t ω)) := by
        simpa [N_null] using hω
      exact hω'.1 i
  have hX_cont (i : Fin 3) (ω : Ω) : Continuous (fun t ↦ X i t ω) := by
    by_cases hω : ω ∈ N_null
    · rw [show (fun t ↦ X i t ω) = fun _ ↦ (![S₀, I₀, R₀] : Fin 3 → ℝ) i from
        funext fun _ ↦ ite_eq_left hω]
      exact continuous_const
    · rw [show (fun t ↦ X i t ω) = fun t ↦ X_raw i t ω from
        funext fun _ ↦ ite_eq_right hω]
      have hω' : (∀ i : Fin 3, X_raw i 0 ω = (![S₀, I₀, R₀] : Fin 3 → ℝ) i) ∧
          (∀ i : Fin 3, Continuous (fun t ↦ X_raw i t ω)) := by
        simpa [N_null] using hω
      exact hω'.2 i
  have hX_sa (i : Fin 3) : StronglyAdapted ℱ (X i) := fun t ↦
    StronglyMeasurable.ite (ℱ.mono bot_le _ hN_meas0) stronglyMeasurable_const
      ((hX_raw i).stronglyAdapted t)
  have hX_ind (i : Fin 3) : X i ≡ᵐ[P] X_raw i := by
    rw [indist_iff_forall_ae_eq (.of_forall (hX_cont i)) (hX_raw i).ae_continuous]
    intro t
    filter_upwards [hN_ae] with ω hω
    exact ite_eq_right hω
  have hvec_X : @Measurable (ℝ≥0 × Ω) (Fin 3 → ℝ) ℱ.predictable _
      (fun q ↦ fun j : Fin 3 ↦ X j q.1 q.2) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    rw [measurable_pi_iff]
    intro j
    exact ((hX_sa j).isStronglyPredictable_of_continuous (hX_cont j)).measurable
  have hlip_bd := (isLipschitzBoundSDECoeff_iff.mp hcoeff)
  have hM : 0 ≤ M := hlip_bd.2.1
  have hX_ae_all : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, ∀ j : Fin 3, X j s ω = X_raw j s ω := by
    filter_upwards [hN_ae] with ω hω s j
    exact ite_eq_right hω
  refine ⟨X, ?_, hX0, hX_cont, hX_sa⟩
  rw [isBrownianSDESystemSolution_iff]
  intro i
  have hb_pred : IsStronglyPredictable ℱ
      (fun t ω ↦ truncDrift p ((k : ℝ) + 1) (fun j ↦ X j t ω) i) :=
    ((continuous_truncCoeff_coord p (by positivity) i).1.measurable.comp hvec_X).stronglyMeasurable
  have hσ_pred : IsStronglyPredictable ℱ
      (fun t ω ↦ truncDiff p ((k : ℝ) + 1) (fun j ↦ X j t ω) i) :=
    ((continuous_truncCoeff_coord p (by positivity) i).2.measurable.comp hvec_X).stronglyMeasurable
  refine isBrownianItoProcess_congr_indist (hX_raw i) (hX_sa i)
    (.of_forall (hX_cont i))
    (brownianIntegrable_of_isStronglyPredictable_bdd hb_pred hM fun _ _ ↦ hlip_bd.2.2.2.2.1 _ i)
    (brownianIntegrable_of_isStronglyPredictable_bdd hσ_pred hM fun _ _ ↦ hlip_bd.2.2.2.2.2 _ i)
    (hX_ind i)
    (hX_ae_all.mono fun _ hω s ↦ by
      congr 1; funext j; exact (hω s j).symm)
    (hX_ae_all.mono fun _ hω s ↦ by
      congr 1; funext j; exact (hω s j).symm)
    hcB

/-- First exit time `τ_k` of the 3-coordinate process `X` from the open box
`(1 / (k + 1), k + 1)³` (`gammaBox3 k`), defined as the hitting time of `(gammaBox3 k)ᶜ` from
`0`. -/
def exitTimeGammaBox {Ω : Type*} (X : Fin 3 → ℝ≥0 → Ω → ℝ) (k : ℕ) :
    Ω → WithTop ℝ≥0 :=
  hittingAfter (fun t ω i ↦ X i t ω) (gammaBox3 k)ᶜ 0

theorem isStoppingTime_exitTimeGammaBox {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {X : Fin 3 → ℝ≥0 → Ω → ℝ}
    (hX_sa : ∀ i : Fin 3, StronglyAdapted ℱ (X i))
    (hX_cont : ∀ (i : Fin 3) (ω : Ω), Continuous (fun t ↦ X i t ω)) (k : ℕ) :
    IsStoppingTime ℱ (exitTimeGammaBox X k) := by
  have hadapt : Adapted ℱ (fun t ω i ↦ X i t ω) := fun t ↦ by
    let : MeasurableSpace Ω := ℱ t
    exact measurable_pi_iff.mpr fun i ↦ (hX_sa i t).measurable
  have hcont : ∀ ω, Continuous (fun t ↦ (fun i ↦ X i t ω)) :=
    fun ω ↦ continuous_pi_iff.mpr fun i ↦ hX_cont i ω
  exact hadapt.isStoppingTime_hittingAfter_compl_of_isOpen hcont (isOpen_gammaBox3 k) 0

theorem mem_gammaBox3_of_lt_exitTime {Ω : Type*} {X : Fin 3 → ℝ≥0 → Ω → ℝ}
    (hX_cont : ∀ (i : Fin 3) (ω : Ω), Continuous (fun t ↦ X i t ω))
    {k : ℕ} {t : ℝ≥0} {ω : Ω} (ht : (t : WithTop ℝ≥0) < exitTimeGammaBox X k ω) :
    (fun i ↦ X i t ω) ∈ gammaBox3 k := by
  by_contra hnot
  have hcont : Continuous (fun u ↦ (fun i ↦ X i u ω)) :=
    continuous_pi_iff.mpr fun i ↦ hX_cont i ω
  have hle : exitTimeGammaBox X k ω ≤ t :=
    ((isOpen_gammaBox3 k).isClosed_compl.hittingAfter_le_iff hcont).mpr
      ⟨t, ⟨zero_le, le_rfl⟩, hnot⟩
  exact not_lt_of_ge hle ht

theorem mem_closure_gammaBox3_of_le_exitTime {Ω : Type*} {X : Fin 3 → ℝ≥0 → Ω → ℝ}
    (hX_cont : ∀ (i : Fin 3) (ω : Ω), Continuous (fun t ↦ X i t ω))
    {k : ℕ} {ω : Ω} (h0 : (fun i ↦ X i 0 ω) ∈ gammaBox3 k)
    {t : ℝ≥0} (ht : (t : WithTop ℝ≥0) ≤ exitTimeGammaBox X k ω) :
    (fun i ↦ X i t ω) ∈ closure (gammaBox3 k) := by
  rcases lt_or_eq_of_le ht with hlt | heq
  · exact subset_closure (mem_gammaBox3_of_lt_exitTime hX_cont hlt)
  · have hcont : Continuous (fun u ↦ (fun i ↦ X i u ω)) :=
      continuous_pi_iff.mpr fun i ↦ hX_cont i ω
    have ht0 : 0 < t := by
      rw [pos_iff_ne_zero]; intro htz; subst htz
      obtain ⟨u, hu0, hu_mem⟩ :=
        ((isOpen_gammaBox3 k).isClosed_compl.hittingAfter_le_iff hcont).mp heq.symm.le
      have : u = 0 := le_antisymm hu0.2 hu0.1
      subst this
      exact hu_mem h0
    let u : ℕ → ℝ≥0 := fun n ↦ (((n + 1 : ℝ) / (n + 2 : ℝ)) * (t : ℝ)).toNNReal
    have hu_lt (n : ℕ) : u n < t := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by positivity)]
      have hfrac : (n + 1 : ℝ) / (n + 2 : ℝ) < 1 := by rw [div_lt_one (by positivity)]; linarith
      nlinarith [show (0 : ℝ) < t from ht0]
    have hu_tendsto : Tendsto u atTop (𝓝 t) := by
      have hfrac : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ) / (n + 2 : ℝ)) atTop (𝓝 1) := by
        have heq1 : (fun n : ℕ ↦ (n + 1 : ℝ) / (n + 2 : ℝ)) =
            fun n : ℕ ↦ 1 - (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) := by
          ext n; push_cast; field_simp; ring
        rw [heq1]
        simpa using tendsto_const_nhds.sub
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.comp (tendsto_add_atTop_nat 1))
      have h1 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) / (n + 2 : ℝ)) * (t : ℝ))
          atTop (𝓝 (t : ℝ)) := by
        simpa using hfrac.mul_const (t : ℝ)
      have h2 := (continuous_real_toNNReal.tendsto (t : ℝ)).comp h1
      simpa only [Function.comp_def, Real.toNNReal_coe] using h2
    refine mem_closure_of_tendsto (hcont.tendsto t |>.comp hu_tendsto) (.of_forall fun n ↦ ?_)
    exact mem_gammaBox3_of_lt_exitTime hX_cont (heq ▸ WithTop.coe_lt_coe.mpr (hu_lt n))

theorem exists_exitTimeGammaBox_eq {Ω : Type*} {X : Fin 3 → ℝ≥0 → Ω → ℝ}
    (hX_cont : ∀ (i : Fin 3) (ω : Ω), Continuous (fun t ↦ X i t ω))
    {k : ℕ} {ω : Ω} (hfin : exitTimeGammaBox X k ω ≠ ⊤) :
    ∃ u : ℝ≥0, exitTimeGammaBox X k ω = u ∧ (fun i ↦ X i u ω) ∉ gammaBox3 k := by
  have hcont : Continuous (fun t ↦ (fun i ↦ X i t ω)) :=
    continuous_pi_iff.mpr fun i ↦ hX_cont i ω
  obtain ⟨u, hu_eq, _, hu_not⟩ :=
    (isOpen_gammaBox3 k).isClosed_compl.exists_hittingAfter_eq hcont hfin
  exact ⟨u, hu_eq, hu_not⟩

private lemma linear_ode_carrying_solution' {a μ : ℝ} (hμ : μ ≠ 0) {y : ℝ → ℝ}
    (hy_cont : Continuous y)
    (hy_int : ∀ t : ℝ, 0 ≤ t → y t = y 0 + ∫ s in (0 : ℝ)..t, (a - μ * y s)) :
    ∀ t : ℝ, 0 ≤ t → y t = a / μ + (y 0 - a / μ) * Real.exp (-μ * t) := by
  let g : ℝ → ℝ :=
    fun t ↦ Real.exp (μ * t) * (y 0 + (∫ s in (0 : ℝ)..t, (a - μ * y s)) - a / μ)
  have hint_deriv : ∀ t : ℝ,
      HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, (a - μ * y s)) (a - μ * y t) t :=
    fun t ↦ intervalIntegral.integral_hasDerivAt_right
      ((continuous_const.sub (continuous_const.mul hy_cont)).intervalIntegrable 0 t)
      ((continuous_const.sub (continuous_const.mul hy_cont)).stronglyMeasurableAtFilter _ _)
      (continuous_const.sub (continuous_const.mul hy_cont)).continuousAt
  have hg_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt g 0 t := by
    intro t ht
    have hexp : HasDerivAt (fun u ↦ Real.exp (μ * u)) (Real.exp (μ * t) * μ) t := by
      simpa using (HasDerivAt.const_mul μ (hasDerivAt_id t)).exp
    have hsub : HasDerivAt (fun u ↦ y 0 + (∫ s in (0 : ℝ)..u, (a - μ * y s)) - a / μ)
        (a - μ * y t) t := ((hint_deriv t).const_add (y 0)).sub_const (a / μ)
    have hprod := hexp.mul hsub
    have hval : (Real.exp (μ * t) * μ) * (y 0 + (∫ s in (0 : ℝ)..t, (a - μ * y s)) - a / μ) +
        Real.exp (μ * t) * (a - μ * y t) = 0 := by
      rw [← hy_int t ht]
      calc
        Real.exp (μ * t) * μ * (y t - a / μ) + Real.exp (μ * t) * (a - μ * y t)
          = Real.exp (μ * t) * (a - μ * (a / μ)) := by ring
        _ = 0 := by rw [mul_div_cancel₀ a hμ, sub_self, mul_zero]
    rwa [hval] at hprod
  intro t ht
  have hint0 : ∫ s in (0 : ℝ)..t, (0 : ℝ) = g t - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ hg_deriv x (Set.uIcc_of_le ht ▸ hx).1) intervalIntegrable_const
  simp only [intervalIntegral.integral_zero, g, intervalIntegral.integral_same, mul_zero,
    Real.exp_zero, one_mul, add_zero] at hint0
  have hgt : Real.exp (μ * t) * (y t - a / μ) = y 0 - a / μ := by
    have : Real.exp (μ * t) * (y 0 + (∫ s in (0 : ℝ)..t, (a - μ * y s)) - a / μ) = y 0 - a / μ := by
      linarith
    rwa [← hy_int t ht] at this
  calc
    y t = a / μ + Real.exp (-μ * t) * (Real.exp (μ * t) * (y t - a / μ)) := by
      rw [← mul_assoc, ← Real.exp_add]
      have : -μ * t + μ * t = 0 := by ring
      rw [this, Real.exp_zero, one_mul]; ring
    _ = a / μ + (y 0 - a / μ) * Real.exp (-μ * t) := by rw [hgt]; ring

theorem ae_population_bound_up_to_exitTime
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {hB : IsFilteredPreBrownianReal ℱ B P}
    (hcB : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω))
    (p : StochasticSIRParams) {S₀ I₀ R₀ : ℝ} {k : ℕ} (hk : 1 ≤ k)
    {X : Fin 3 → ℝ≥0 → Ω → ℝ}
    (hX_sol : IsBrownianSDESystemSolution hB (fun _ ↦ ![S₀, I₀, R₀])
      (truncDrift p ((k : ℝ) + 1)) (truncDiff p ((k : ℝ) + 1)) X)
    (hX0 : ∀ (i : Fin 3) (ω : Ω), X i 0 ω = (![S₀, I₀, R₀] : Fin 3 → ℝ) i)
    (hX_cont : ∀ (i : Fin 3) (ω : Ω), Continuous (fun t ↦ X i t ω))
    (hX_sa : ∀ i : Fin 3, StronglyAdapted ℱ (X i))
    (h0_box : (![S₀, I₀, R₀] : Fin 3 → ℝ) ∈ gammaBox3 k) :
    let B₀ : ℝ := max (S₀ + I₀ + R₀) (p.Λ / p.μ)
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ exitTimeGammaBox X k ω →
      X 0 t ω ≤ B₀ ∧ X 1 t ω ≤ B₀ ∧ X 2 t ω ≤ B₀ := by
  intro B₀
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let τ := exitTimeGammaBox X k
  have hX_pred (i : Fin 3) : IsStronglyPredictable ℱ (X i) :=
    (hX_sa i).isStronglyPredictable_of_continuous (hX_cont i)
  have hX_ito (i : Fin 3) := ((isBrownianSDESystemSolution_iff.mp hX_sol) i).isItoProcess
    hcB (hX_pred i)
  have hN_ito := ((hX_ito 0).add (hX_ito 1)).add (hX_ito 2)
  have hσN_zero : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      hB.localItoIntegral
        (((fun t ω ↦ truncDiff p ((k : ℝ) + 1) (fun j ↦ X j t ω) 0) +
          fun t ω ↦ truncDiff p ((k : ℝ) + 1) (fun j ↦ X j t ω) 1) +
          fun t ω ↦ truncDiff p ((k : ℝ) + 1) (fun j ↦ X j t ω) 2) t ω = 0 := by
    have hzero_fn : (((fun t ω ↦ truncDiff p ((k : ℝ) + 1) (fun j ↦ X j t ω) 0) +
          fun t ω ↦ truncDiff p ((k : ℝ) + 1) (fun j ↦ X j t ω) 1) +
          fun t ω ↦ truncDiff p ((k : ℝ) + 1) (fun j ↦ X j t ω) 2) = 0 := by
      ext t ω
      simp only [Pi.add_apply, truncDiff_zero, truncDiff_one, truncDiff_two, Pi.zero_apply]
      ring
    rw [hzero_fn]
    have h0_loc : LocallyBrownianIntegrable ℱ P (0 : ℝ≥0 → Ω → ℝ) :=
      ((brownianIntegrable_const_iff (P := P)).mpr
        ⟨stronglyMeasurable_const, memLp_const 0⟩).locallyBrownianIntegrable
    filter_upwards [ae_all_iff.mpr fun q : ℚ ↦
      hB.localItoIntegral_eq_zero_on_event_ae hcB h0_loc (q : ℝ).toNNReal,
      hB.ae_continuous_localItoIntegral hcB h0_loc] with ω hq hc t
    have hcl : (t : ℝ≥0) ∈ closure (Set.range (fun q : ℚ ↦ (q : ℝ).toNNReal)) := by
      rw [mem_closure_iff_nhds]; intro U hU
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
      obtain ⟨q, hq1, _⟩ := exists_rat_btwn (lt_add_of_pos_right (t : ℝ) hε)
      refine ⟨(q : ℝ).toNNReal, hball ?_, ⟨q, rfl⟩⟩
      rw [Metric.mem_ball, NNReal.dist_eq, Real.coe_toNNReal q (le_trans t.coe_nonneg hq1.le),
        abs_of_nonneg (sub_nonneg.mpr hq1.le)]
      linarith
    exact (isClosed_eq hc continuous_const).closure_subset_iff.mpr
      (by rintro _ ⟨q, rfl⟩; exact hq q fun _ _ ↦ rfl) hcl
  filter_upwards [hN_ito.eq_indist, hσN_zero] with ω hNeq hσ0 t ht
  have hmem_t : (fun i ↦ X i t ω) ∈ gammaBox3 (k + 1) :=
    closure_gammaBox3_subset hk (Nat.lt_succ_self k)
      (mem_closure_gammaBox3_of_le_exitTime hX_cont
        (by convert h0_box using 1; ext i; exact hX0 i ω) ht)
  have hpos_t : 0 < X 0 t ω ∧ 0 < X 1 t ω ∧ 0 < X 2 t ω := by
    rw [mem_gammaBox3_iff, mem_gammaBox_iff] at hmem_t
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    exact ⟨lt_trans (div_pos one_pos hk1) hmem_t.1,
      lt_trans (div_pos one_pos hk1) hmem_t.2.2.1,
      lt_trans (div_pos one_pos hk1) hmem_t.2.2.2.2.1⟩
  let y : ℝ → ℝ := fun s ↦ X 0 s.toNNReal ω + X 1 s.toNNReal ω + X 2 s.toNNReal ω
  have hy_cont : Continuous y :=
    ((hX_cont 0 ω).add ((hX_cont 1 ω).add (hX_cont 2 ω))).comp continuous_real_toNNReal |>.congr
      fun s ↦ by dsimp [y]; ring
  have hy0 : y 0 = S₀ + I₀ + R₀ := by
    dsimp [y]; simp [hX0 0 ω, hX0 1 ω, hX0 2 ω]
  have hy_int : ∀ s : ℝ, 0 ≤ s → s ≤ (t : ℝ) →
      y s = y 0 + ∫ u in (0 : ℝ)..s, (p.Λ - p.μ * y u) := by
    intro s hs hst
    have h1 := hNeq s.toNNReal
    dsimp only [Pi.add_apply] at h1
    rw [hσ0 s.toNNReal, add_zero] at h1
    have h1' : y s = y 0 + ∫ u in Set.Ioc (0 : ℝ) s,
        (truncDrift p ((k : ℝ) + 1) (fun j ↦ X j u.toNNReal ω) 0 +
         truncDrift p ((k : ℝ) + 1) (fun j ↦ X j u.toNNReal ω) 1 +
         truncDrift p ((k : ℝ) + 1) (fun j ↦ X j u.toNNReal ω) 2) := by
      have hconv : (∫ u : ℝ≥0 in Set.Ioc 0 s.toNNReal,
          (truncDrift p ((k : ℝ) + 1) (fun j ↦ X j u ω) 0 +
           truncDrift p ((k : ℝ) + 1) (fun j ↦ X j u ω) 1 +
           truncDrift p ((k : ℝ) + 1) (fun j ↦ X j u ω) 2) ∂nnvolume) =
          ∫ u in Set.Ioc (0 : ℝ) s,
            (truncDrift p ((k : ℝ) + 1) (fun j ↦ X j u.toNNReal ω) 0 +
             truncDrift p ((k : ℝ) + 1) (fun j ↦ X j u.toNNReal ω) 1 +
             truncDrift p ((k : ℝ) + 1) (fun j ↦ X j u.toNNReal ω) 2) := by
        rw [← Real.coe_toNNReal s hs,
          ← integral_timeMeasure_eq_setIntegral s.toNNReal
            (fun u ↦ truncDrift p ((k : ℝ) + 1) (fun j ↦ X j u ω) 0 +
              truncDrift p ((k : ℝ) + 1) (fun j ↦ X j u ω) 1 +
              truncDrift p ((k : ℝ) + 1) (fun j ↦ X j u ω) 2),
          timeMeasure_def, nnvolume_def, Real.toNNReal_coe]
      dsimp [y]
      rw [hconv] at h1
      rw [Real.toNNReal_zero, h1]
      simp only [truncDrift_zero, truncDrift_one, truncDrift_two, add_assoc]
    have h2 : y s = y 0 + ∫ u in (0 : ℝ)..s,
        (truncDrift p ((k : ℝ) + 1) (fun j ↦ X j u.toNNReal ω) 0 +
         truncDrift p ((k : ℝ) + 1) (fun j ↦ X j u.toNNReal ω) 1 +
         truncDrift p ((k : ℝ) + 1) (fun j ↦ X j u.toNNReal ω) 2) := by
      rw [intervalIntegral.integral_of_le hs]
      exact h1'
    rw [h2]
    congr 1
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu ↦ ?_)
    rw [Set.uIoc_of_le hs] at hu
    have hu_le : (u.toNNReal : WithTop ℝ≥0) ≤ τ ω := by
      refine (WithTop.coe_le_coe.mpr ?_).trans ht
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal u hu.1.le]
      exact hu.2.trans hst
    have hmem_u : (fun i ↦ X i u.toNNReal ω) ∈ gammaBox3 (k + 1) :=
      closure_gammaBox3_subset hk (Nat.lt_succ_self k)
        (mem_closure_gammaBox3_of_le_exitTime hX_cont
          (by convert h0_box using 1; ext i; exact hX0 i ω) hu_le)
    rw [(trunc_eqOn_gammaBox3_succ p k).1 hmem_u]
    simp only [sirDrift_zero, sirDrift_one, sirDrift_two]
    dsimp [y]
    ring
  let y_ext : ℝ → ℝ := fun s ↦
    if s ≤ (t : ℝ) then y s
    else p.Λ / p.μ + (y t - p.Λ / p.μ) * Real.exp (-p.μ * (s - (t : ℝ)))
  have hy_ext_cont : Continuous y_ext := by
    refine Continuous.if_le hy_cont ?_ continuous_id continuous_const fun x hx ↦ ?_
    · fun_prop
    · simp [hx]
  have hy_ext0 : y_ext 0 = S₀ + I₀ + R₀ := by
    dsimp [y_ext]; rw [ite_eq_left t.coe_nonneg]; exact hy0
  have hy_ext_t : y_ext t = y t := by dsimp [y_ext]; rw [ite_eq_left le_rfl]
  have hy_ext_int : ∀ s : ℝ, 0 ≤ s →
      y_ext s = y_ext 0 + ∫ u in (0 : ℝ)..s, (p.Λ - p.μ * y_ext u) := by
    intro s hs
    by_cases hst : s ≤ (t : ℝ)
    · dsimp [y_ext]
      rw [ite_eq_left hst, ite_eq_left t.coe_nonneg]
      have h1 := hy_int s hs hst
      rw [h1]; congr 1
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu ↦ ?_)
      rw [Set.uIoc_of_le hs] at hu
      rw [ite_eq_left (hu.2.trans hst)]
    · push Not at hst
      have ht_eq : y t = y_ext 0 + ∫ u in (0 : ℝ)..(t : ℝ), (p.Λ - p.μ * y_ext u) := by
        have h1 := hy_int t t.coe_nonneg le_rfl
        rw [hy_ext0, ← hy0, h1]; congr 1
        refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu ↦ ?_)
        rw [Set.uIoc_of_le t.coe_nonneg] at hu
        dsimp [y_ext]; rw [ite_eq_left hu.2]
      let g_tail : ℝ → ℝ :=
        fun u ↦ p.Λ / p.μ + (y t - p.Λ / p.μ) * Real.exp (-p.μ * (u - (t : ℝ)))
      have hg_deriv : ∀ u ∈ Set.uIcc (t : ℝ) s, HasDerivAt g_tail (p.Λ - p.μ * g_tail u) u := by
        intro u _
        have h1 : HasDerivAt (fun v ↦ -p.μ * (v - (t : ℝ))) (-p.μ) u := by
          simpa using ((hasDerivAt_id u).sub_const (t : ℝ)).const_mul (-p.μ)
        have h2 := (h1.exp.const_mul (y t - p.Λ / p.μ)).const_add (p.Λ / p.μ)
        convert h2 using 1
        dsimp [g_tail]
        have hμ : p.μ ≠ 0 := p.hμ.ne'
        field_simp; ring
      have hg_cont : Continuous g_tail := by unfold g_tail; fun_prop
      have htail_int : ∫ u in (t : ℝ)..s, (p.Λ - p.μ * y_ext u) = g_tail s - g_tail t := by
        have hcongr : ∫ u in (t : ℝ)..s, (p.Λ - p.μ * y_ext u) =
            ∫ u in (t : ℝ)..s, (p.Λ - p.μ * g_tail u) := by
          refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu ↦ ?_)
          rw [Set.uIoc_of_le hst.le] at hu
          dsimp [y_ext, g_tail]
          rw [ite_eq_right (not_le_of_gt hu.1)]
        rw [hcongr]
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv
          ((continuous_const.sub (continuous_const.mul hg_cont)).intervalIntegrable _ _)
      have hlin_cont : Continuous (fun u : ℝ ↦ p.Λ - p.μ * y_ext u) :=
        continuous_const.sub (continuous_const.mul hy_ext_cont)
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hlin_cont.intervalIntegrable (μ := (volume : Measure ℝ)) (0 : ℝ) (t : ℝ))
        (hlin_cont.intervalIntegrable (μ := (volume : Measure ℝ)) (t : ℝ) s)
      dsimp [y_ext] at hsplit ⊢
      rw [ite_eq_right (not_le_of_gt hst), ← hsplit, ← add_assoc, ← ht_eq, htail_int]
      dsimp [g_tail]
      simp [sub_self, Real.exp_zero]
  have hsol_t := linear_ode_carrying_solution' p.hμ.ne' hy_ext_cont hy_ext_int t t.coe_nonneg
  rw [hy_ext_t, hy_ext0] at hsol_t
  have hexp_le : Real.exp (-p.μ * (t : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [p.hμ, t.coe_nonneg])
  have hexp_nn : 0 ≤ Real.exp (-p.μ * (t : ℝ)) := (Real.exp_pos _).le
  have hy_le_B₀ : y t ≤ B₀ := by
    dsimp [B₀]
    rw [hsol_t]
    rcases le_total (S₀ + I₀ + R₀) (p.Λ / p.μ) with hle | hge
    · rw [max_eq_right hle]; nlinarith
    · rw [max_eq_left hge]; nlinarith
  have hy_val : y t = X 0 t ω + X 1 t ω + X 2 t ω := by
    dsimp [y]; simp [Real.toNNReal_coe]
  rw [hy_val] at hy_le_B₀
  exact ⟨by linarith [hpos_t.1, hpos_t.2.1, hpos_t.2.2],
    by linarith [hpos_t.1, hpos_t.2.1, hpos_t.2.2],
    by linarith [hpos_t.1, hpos_t.2.1, hpos_t.2.2]⟩

end PathwiseUniquenessAndBoxes
end Papers.arxiv_2309_08126
end

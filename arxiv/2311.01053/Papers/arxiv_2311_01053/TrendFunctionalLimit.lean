module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikkel Bennedsen, Eric Hillebrand, Siem Jan
   Koopman, "A Regression-Based Approach to the CO2 Airborne Fraction: Enhancing Statistical
   Precision and Tackling Zero Emissions", arXiv:2311.01053 (v1),
   https://arxiv.org/abs/2311.01053v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.SkorokhodSpace.Convergence
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2311_01053.LaggedWalkLimit

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Probability.FunctionalLimit.ConvergenceModes
import PaperLib.Probability.SkorokhodSpace.Compactness
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Linear-Trend Skorokhod Functional and Brownian Gaussian Limit

This module isolates the continuous-mapping and Gaussian-limit machinery on $\mathcal{D}[0, 1]$
used by `RegressionAsymptotics` in the proof of Proposition S1: arithmetic and Skorokhod
continuity helpers, the Riemann-sum functional
$f \mapsto f(1) - \int_0^1 f(r)\,dr$, its diagonal convergence at continuous limit paths, and the
exact centered Gaussian distribution $\mathcal{N}(0, b^2 V_{00} / 3)$ of
$b (B_1(1) - \int_0^1 B_1(r)\,dr)$.

## Main declarations

- `trendFunctionalSeq`, `trendFunctional`, and `tendsto_trendFunctionalSeq_diag_of_continuous`.
- `hasLaw_mul_trendFunctional_brownian`: $b\,\Phi(B_1) \sim \mathcal{N}(0, b^2 V_{00} / 3)$ for
  any bivariate Brownian motion `IsBivariateBrownianD01 B P'`.

## Source correspondence

All references point to `AF_analysis_NCC_v50_joint_R2_arxiv.tex`
(`arXiv:2311.01053v1`, strictly before `\end{document}`):
- Section S1, Proposition S1  (lines 650–660): functional convergence of the
  numerator $T^{-3/2} \sum_{t=1}^T b t u_t$ to $b(B_1(1) - \int_0^1 B_1(r)\,dr) \sim
  \mathcal{N}(0, b^2 \Sigma_{11} / 3)$.
-/

public section

namespace Papers.arxiv_2311_01053

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal Topology unitInterval

/-! ### Arithmetic, Grid, and Skorokhod Continuity Helpers -/

section ArithmeticAndSkorokhodHelpers

/-- Reindex a sum over `Finset.Icc 1 T` to `Finset.range T` via `k ↦ k + 1`. -/
theorem sum_Icc_one_eq_sum_range (f : ℕ → ℝ) :
    ∀ T : ℕ, ∑ t ∈ Finset.Icc 1 T, f t = ∑ k ∈ Finset.range T, f (k + 1)
  | 0 => by simp
  | T + 1 => by
      have hset : Finset.Icc 1 (T + 1) = insert (T + 1) (Finset.Icc 1 T) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hset, Finset.sum_insert (by simp), sum_Icc_one_eq_sum_range f T, Finset.sum_range_succ,
        add_comm]

private lemma six_mul_sum_Icc_sq :
    ∀ T : ℕ, 6 * (∑ t ∈ Finset.Icc 1 T, (t : ℝ) ^ 2) =
      (T : ℝ) * ((T : ℝ) + 1) * (2 * (T : ℝ) + 1)
  | 0 => by simp
  | T + 1 => by
      rw [sum_Icc_one_eq_sum_range (fun t ↦ (t : ℝ) ^ 2) (T + 1), Finset.sum_range_succ,
        ← sum_Icc_one_eq_sum_range (fun t ↦ (t : ℝ) ^ 2) T, mul_add, six_mul_sum_Icc_sq T]
      push_cast; ring

private lemma tendsto_inv_natCast_atTop : Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

private lemma tendsto_inv_cube_mul_sum_sq :
    Tendsto (fun T : ℕ ↦ ((T : ℝ) ^ 3)⁻¹ * ∑ t ∈ Finset.Icc 1 T, (t : ℝ) ^ 2)
      atTop (𝓝 (1 / 3 : ℝ)) := by
  have h0 := tendsto_inv_natCast_atTop
  have hlim : Tendsto
      (fun T : ℕ ↦ (1 / 3 : ℝ) + (1 / 2 : ℝ) * (T : ℝ)⁻¹ + (1 / 6 : ℝ) * ((T : ℝ)⁻¹) ^ 2)
      atTop (𝓝 ((1 / 3 : ℝ) + (1 / 2 : ℝ) * 0 + (1 / 6 : ℝ) * 0 ^ 2)) :=
    ((tendsto_const_nhds.add (h0.const_mul (1 / 2))).add ((h0.pow 2).const_mul (1 / 6)))
  have hlim' : Tendsto
      (fun T : ℕ ↦ (1 / 3 : ℝ) + (1 / 2 : ℝ) * (T : ℝ)⁻¹ + (1 / 6 : ℝ) * ((T : ℝ)⁻¹) ^ 2)
      atTop (𝓝 (1 / 3 : ℝ)) := by
    convert hlim using 2; ring
  refine hlim'.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : ∑ t ∈ Finset.Icc 1 T, (t : ℝ) ^ 2 =
      (T : ℝ) * ((T : ℝ) + 1) * (2 * (T : ℝ) + 1) / 6 := by linarith [six_mul_sum_Icc_sq T]
  rw [hsum]; field_simp; ring

/-- Algebraic identity `(T ^ (3 / 2))⁻¹ = T⁻¹ * T ^ (-(1 / 2))` for `1 ≤ T`. -/
theorem inv_rpow_three_halves_eq {T : ℕ} (hT : 1 ≤ T) :
    ((T : ℝ) ^ ((3 : ℝ) / 2))⁻¹ = (T : ℝ)⁻¹ * (T : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hsplit : (T : ℝ) ^ ((3 : ℝ) / 2) = (T : ℝ) * (T : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by ring, Real.rpow_add hT_pos, Real.rpow_one]
  rw [hsplit, mul_inv, Real.rpow_neg hT_pos.le]

/-- Algebraic identity `(T ^ (3 / 2)) ^ 2 = T ^ 3` for `T : ℕ`. -/
theorem rpow_three_halves_sq {T : ℕ} :
    ((T : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (T : ℝ) ^ 3 := by
  have hT_nonneg : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
  rw [← Real.rpow_natCast, ← Real.rpow_mul hT_nonneg]
  norm_num

/-- `(T : ℝ) ^ (-(1 / 2 : ℝ)) → 0` as `T → ∞`. -/
theorem tendsto_rpow_neg_half_atTop :
    Tendsto (fun T : ℕ ↦ (T : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop

/-- Almost sure convergence implies convergence of tail `P.real` probabilities. -/
theorem tendsto_measureReal_abs_sub_of_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {c : ℝ}
    (hX : ∀ n, AEMeasurable (X n) P)
    (hae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 c)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |X n ω - c|}) atTop (𝓝 0) := by
  have him : TendstoInMeasure P X atTop (fun _ ↦ c) :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ (hX n).aestronglyMeasurable) hae
  intro ε hε
  simpa only [Real.norm_eq_abs] using tendstoInMeasure_iff_measureReal_norm.mp him ε hε

/-- Multiplying a sequence converging in distribution by a deterministic sequence `a n → 0`
yields convergence in probability to `0`. -/
theorem tendsto_measureReal_mul_zero_of_tendstoInDistribution {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {W : ℕ → Ω → ℝ} {Z : Ω' → ℝ} {a : ℕ → ℝ}
    (hW : TendstoInDistribution W atTop Z (fun _ ↦ P) P')
    (ha : Tendsto a atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ P.real {ω | ε ≤ |a n * W n ω|}) atTop (𝓝 0) := by
  have hprod : TendstoInDistribution (fun n ω ↦ a n * W n ω) atTop (fun _ : Ω' ↦ (0 : ℝ))
      (fun _ ↦ P) P' := by
    simpa only [zero_mul] using
      hW.continuous_comp_prodMk_of_tendsto_measure_dist_ge (c := (0 : ℝ))
        (W := fun n _ ↦ a n) (g := fun p : ℝ × ℝ ↦ p.2 * p.1)
        (continuous_snd.mul continuous_fst) (fun _ ↦ aemeasurable_const)
        (fun ε hε ↦ by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [ha.eventually (Metric.ball_mem_nhds 0 hε)] with n hn
          have h_emp : {ω : Ω | ε ≤ dist (a n) 0} = ∅ :=
            Set.eq_empty_of_forall_notMem fun _ hge ↦ not_lt_of_ge hge hn
          rw [h_emp, measureReal_empty])
  have him : TendstoInMeasure P (fun n ω ↦ a n * W n ω) atTop (fun _ ↦ 0) := by
    have hself : TendstoInDistribution (fun n ω ↦ a n * W n ω) atTop (fun _ : Ω ↦ (0 : ℝ))
        (fun _ ↦ P) P := by
      refine ⟨hprod.forall_aemeasurable, aemeasurable_const, ?_⟩
      have hpm : (⟨P'.map (fun _ : Ω' ↦ (0 : ℝ)), inferInstance⟩ : ProbabilityMeasure ℝ) =
          ⟨P.map (fun _ : Ω ↦ (0 : ℝ)), inferInstance⟩ :=
        ProbabilityMeasure.toMeasure_injective (by
          change P'.map (fun _ : Ω' ↦ (0 : ℝ)) = P.map (fun _ : Ω ↦ (0 : ℝ))
          rw [Measure.map_const, Measure.map_const, measure_univ, measure_univ])
      exact hpm ▸ hprod.tendsto
    exact (tendstoInMeasure_iff_tendstoInDistribution_of_ae_const hself.forall_aemeasurable
      ⟨0, Eventually.of_forall fun _ ↦ rfl⟩).mpr hself
  intro ε hε
  simpa only [Real.norm_eq_abs, sub_zero] using tendstoInMeasure_iff_measureReal_norm.mp him ε hε

/-- Uniform grid point `min 1 (k / n)` in the unit interval `[0, 1]`. -/
noncomputable def gridPt (n k : ℕ) : I :=
  ⟨min 1 ((k : ℝ) / (n : ℝ)), ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩⟩

private lemma gridPt_coe {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    (gridPt n k : ℝ) = (k : ℝ) / (n : ℝ) := by
  dsimp only [gridPt]
  exact min_eq_right ((div_le_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_le.mpr hk))

private lemma gridPt_self {n : ℕ} (hn : 1 ≤ n) : gridPt n n = 1 :=
  Subtype.ext <| by rw [gridPt_coe hn le_rfl, div_self (Nat.cast_ne_zero.mpr (by omega))]; rfl

private lemma cadlagPartialSum_gridPt {Ω : Type*} (X : ℕ → Ω → ℝ) {n k : ℕ}
    (hn : 1 ≤ n) (hk : k ≤ n) (ω : Ω) :
    cadlagPartialSum X n ω (gridPt n k) =
      (n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ i ∈ Finset.Icc 1 k, X i ω := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [cadlagPartialSum_apply, gridPt_coe hn hk, mul_div_cancel₀ _ hn0, Nat.floor_natCast]

/-- The set of continuous paths `C[0, 1]` inside the Skorokhod space `SkorokhodD01` is closed
under the $J_1$-metric. -/
theorem isClosed_continuous_skorokhodD01 :
    IsClosed {f : SkorokhodD01 | Continuous f} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro f hf
  simp only [mem_compl_iff, mem_ofPred_eq] at hf
  have hnot : ∃ t : I, ¬ ContinuousAt f t := by
    by_contra hall
    push Not at hall
    exact hf (continuous_iff_continuousAt.mpr hall)
  obtain ⟨t, ht⟩ := hnot
  have ht_pos : 0 < t := by
    rcases eq_or_lt_of_le (unitInterval.nonneg' (t := t)) with ht0 | ht0
    · exfalso; apply ht; rw [← ht0, Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hδ_lt⟩ := Metric.tendsto_nhdsWithin_nhds.mp
        (f.isCadlag.tendsto_nhdsGT (by norm_num : (0 : I) < 1)) ε hε
      refine ⟨δ, hδ, fun {y} hy ↦ ?_⟩
      rcases eq_or_lt_of_le (unitInterval.nonneg' (t := y)) with hy0 | hy0
      · simpa [hy0] using hε
      · exact hδ_lt hy0 hy
    · exact ht0
  obtain ⟨L, hL⟩ := f.isCadlag.exists_tendsto_nhdsLT ht_pos
  have hL_ne : L ≠ f t := by
    rintro rfl; apply ht; rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp hL ε hε
    rcases eq_or_lt_of_le (unitInterval.le_one' (t := t)) with ht1 | ht1
    · refine ⟨δ₁, hδ₁, fun {y} hy ↦ ?_⟩
      rcases lt_trichotomy y t with hlt | rfl | hgt
      · exact h₁ hlt hy
      · simpa using hε
      · exact absurd (ht1 ▸ hgt) (not_lt_of_ge unitInterval.le_one')
    · obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.tendsto_nhdsWithin_nhds.mp
        (f.isCadlag.tendsto_nhdsGT ht1) ε hε
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {y} hy ↦ ?_⟩
      rcases lt_trichotomy y t with hlt | rfl | hgt
      · exact h₁ hlt (lt_of_lt_of_le hy (min_le_left _ _))
      · simpa using hε
      · exact h₂ hgt (lt_of_lt_of_le hy (min_le_right _ _))
  let η : ℝ := |f t - L| / 4
  have hη : 0 < η := div_pos (abs_pos.mpr (sub_ne_zero.mpr hL_ne.symm)) (by norm_num)
  refine Metric.mem_nhds_iff.mpr ⟨η, hη, fun g hg ↦ ?_⟩
  simp only [mem_compl_iff, mem_ofPred_eq]
  intro hg_cont
  have hdist : skorokhodJ1Dist f g < η := by
    simpa [Metric.mem_ball, SkorokhodD01.dist_eq, skorokhodJ1Dist_comm] using hg
  obtain ⟨lam, hlam⟩ := exists_timeChange01_skorokhodJ1Cost_lt hdist
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp hL η hη
  have hcomp_cont : ContinuousAt (fun s : I ↦ g (lam⁻¹ s)) t :=
    (hg_cont.comp lam.symm.continuous).continuousAt
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.continuousAt_iff.mp hcomp_cont η hη
  let δ : ℝ := min (min δ₁ δ₂) (t : ℝ)
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (Subtype.coe_lt_coe.mpr ht_pos)
  let s : I := ⟨(t : ℝ) - δ / 2,
    ⟨by linarith [t.2.1, min_le_right (min δ₁ δ₂) (t : ℝ)], by linarith [t.2.2, hδ_pos]⟩⟩
  have hst : s < t := Subtype.coe_lt_coe.mpr (show (s : ℝ) < (t : ℝ) by dsimp [s]; linarith)
  have hdist_st : dist s t < δ := by
    rw [Subtype.dist_eq, Real.dist_eq, show (s : ℝ) - (t : ℝ) = -(δ / 2) by dsimp [s]; ring,
      abs_neg, abs_of_pos (half_pos hδ_pos)]
    linarith
  have hfs_L : |f s - L| < η := by
    simpa [Real.dist_eq] using
      h₁ hst (lt_of_lt_of_le hdist_st ((min_le_left _ _).trans (min_le_left _ _)))
  have hgs_gt : |g (lam⁻¹ s) - g (lam⁻¹ t)| < η := by
    simpa [Real.dist_eq] using
      h₂ (lt_of_lt_of_le hdist_st ((min_le_left _ _).trans (min_le_right _ _)))
  have hfs_gs : |f s - g (lam⁻¹ s)| < η := by
    have h := (abs_apply_sub_le_skorokhodJ1Cost f g lam (lam⁻¹ s)).trans_lt hlam
    rwa [TimeChange01.apply_inv_apply] at h
  have hft_gt : |f t - g (lam⁻¹ t)| < η := by
    have h := (abs_apply_sub_le_skorokhodJ1Cost f g lam (lam⁻¹ t)).trans_lt hlam
    rwa [TimeChange01.apply_inv_apply] at h
  have htri : |f t - L| ≤ |f t - g (lam⁻¹ t)| + |g (lam⁻¹ t) - g (lam⁻¹ s)| +
      |g (lam⁻¹ s) - f s| + |f s - L| := by
    linarith [abs_sub_le (f t) (g (lam⁻¹ t)) L, abs_sub_le (g (lam⁻¹ t)) (g (lam⁻¹ s)) L,
      abs_sub_le (g (lam⁻¹ s)) (f s) L]
  rw [abs_sub_comm (g (lam⁻¹ t)) (g (lam⁻¹ s)), abs_sub_comm (g (lam⁻¹ s)) (f s)] at htri
  have hlt4 : |f t - L| < 4 * η := by linarith
  have h4η : 4 * η = |f t - L| := by dsimp [η]; ring
  linarith

private lemma tendsto_supAbsFunctional_sub_of_continuous {u : ℕ → SkorokhodD01}
    {h : SkorokhodD01} (hh : Continuous h) (hu : Tendsto u atTop (𝓝 h)) :
    Tendsto (fun n ↦ supAbsFunctional (u n - h)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hh) (ε / 3) (by positivity)
  filter_upwards [hu (Metric.ball_mem_nhds h (lt_min hδ (by positivity : 0 < ε / 3)))]
    with n hn
  have hdist : skorokhodJ1Dist h (u n) < min δ (ε / 3) := by
    simpa [Metric.mem_ball, SkorokhodD01.dist_eq, skorokhodJ1Dist_comm] using hn
  obtain ⟨lam, hlam⟩ := exists_timeChange01_skorokhodJ1Cost_lt hdist
  have hle : supAbsFunctional (u n - h) ≤ 2 * (ε / 3) := by
    refine supAbsFunctional_le fun t ↦ ?_
    change |u n t - h t| ≤ _
    have h1 : |h (lam t) - u n t| < ε / 3 :=
      (abs_apply_sub_le_skorokhodJ1Cost h (u n) lam t).trans_lt (hlam.trans_le (min_le_right _ _))
    have h2 : dist (lam t) t < δ := by
      simpa [Subtype.dist_eq, Real.dist_eq] using
        (abs_timeChange_sub_le_skorokhodJ1Cost h (u n) lam t).trans_lt
          (hlam.trans_le (min_le_left _ _))
    have h3 : |h (lam t) - h t| < ε / 3 := by simpa [Real.dist_eq] using huc h2
    have htri := abs_sub_le (u n t) (h (lam t)) (h t)
    rw [abs_sub_comm (u n t) (h (lam t))] at htri
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (supAbsFunctional_nonneg _)]
  linarith

end ArithmeticAndSkorokhodHelpers

/-! ### Linear-Trend Skorokhod Functional and Brownian Limit Law -/

section TrendFunctionalAndGaussianLimit

/-- Discrete Riemann-sum approximation $f(1) - \frac{1}{n} \sum_{t=0}^{n-1} f(t/n)$ to
$f(1) - \int_0^1 f(r)\,dr$ on $\mathcal{D}[0, 1]$. -/
noncomputable def trendFunctionalSeq (n : ℕ) (f : SkorokhodD01) : ℝ :=
  f 1 - (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, f (gridPt n t)

/-- Definitional expansion of `trendFunctionalSeq`. -/
theorem trendFunctionalSeq_def (n : ℕ) (f : SkorokhodD01) :
    trendFunctionalSeq n f = f 1 - (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, f (gridPt n t) := by
  rfl

/-- Measurability of `trendFunctionalSeq n` on `SkorokhodD01`. -/
theorem measurable_trendFunctionalSeq (n : ℕ) : Measurable (trendFunctionalSeq n) :=
  (SkorokhodD01.measurable_eval 1).sub
    ((Finset.measurable_sum _ fun t _ ↦ SkorokhodD01.measurable_eval (gridPt n t)).const_mul _)

private lemma sum_Icc_nat_mul_eq (a : ℕ → ℝ) :
    ∀ n : ℕ, ∑ t ∈ Finset.Icc 1 n, (t : ℝ) * a t =
      (n : ℝ) * (∑ i ∈ Finset.Icc 1 n, a i) -
        ∑ t ∈ Finset.range n, ∑ i ∈ Finset.Icc 1 t, a i
  | 0 => by simp
  | n + 1 => by
      have hset : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hset, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_range_succ,
        sum_Icc_nat_mul_eq a n]
      push_cast; ring

/-- Exact identity $n^{-3/2} \sum_{t=1}^n t u_t = \Phi_n(B_n)$ relating the linear-trend weighted
partial sum to `trendFunctionalSeq n (cadlagPartialSum u n ω)` for `1 ≤ n`. -/
theorem trendFunctionalSeq_cadlagPartialSum {Ω : Type*} (u : ℕ → Ω → ℝ) {n : ℕ}
    (hn : 1 ≤ n) (ω : Ω) :
    ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹ * ∑ t ∈ Finset.Icc 1 n, (t : ℝ) * u t ω =
      trendFunctionalSeq n (cadlagPartialSum u n ω) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [inv_rpow_three_halves_eq hn, sum_Icc_nat_mul_eq (fun t ↦ u t ω) n,
    trendFunctionalSeq, cadlagPartialSum_one_right]
  have hsum_gp : ∑ t ∈ Finset.range n, cadlagPartialSum u n ω (gridPt n t) =
      (n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ t ∈ Finset.range n, ∑ i ∈ Finset.Icc 1 t, u i ω := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t ht ↦
      cadlagPartialSum_gridPt u hn (Finset.mem_range.mp ht).le ω
  rw [hsum_gp]
  field_simp [hn0]

private lemma sum_range_add_one_mul_sub (g : ℕ → ℝ) :
    ∀ k : ℕ, ∑ j ∈ Finset.range k, ((j : ℝ) + 1) * (g (j + 1) - g j) =
      (k : ℝ) * g k - ∑ j ∈ Finset.range k, g j
  | 0 => by simp
  | k + 1 => by
      rw [Finset.sum_range_succ, sum_range_add_one_mul_sub g k, Finset.sum_range_succ]
      push_cast; ring

private lemma trendFunctionalSeq_eq_sum_increments {m : ℕ} (hm : 1 ≤ m) (f : SkorokhodD01) :
    trendFunctionalSeq m f = ∑ j ∈ Finset.range m,
      (((j : ℝ) + 1) / (m : ℝ)) * (f (gridPt m (j + 1)) - f (gridPt m j)) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum := sum_range_add_one_mul_sub (fun k ↦ f (gridPt m k)) m
  have hmul : ∑ j ∈ Finset.range m,
      (((j : ℝ) + 1) / (m : ℝ)) * (f (gridPt m (j + 1)) - f (gridPt m j)) =
      (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m,
        ((j : ℝ) + 1) * (f (gridPt m (j + 1)) - f (gridPt m j)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [trendFunctionalSeq, hmul, hsum, ← gridPt_self hm]
  field_simp [hm0]

private lemma abs_trendFunctionalSeq_sub_le {n : ℕ} (hn : 1 ≤ n) (f g : SkorokhodD01) :
    |trendFunctionalSeq n f - trendFunctionalSeq n g| ≤ 2 * supAbsFunctional (f - g) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [trendFunctionalSeq, trendFunctionalSeq]
  have hrew : (f 1 - (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, f (gridPt n t)) -
      (g 1 - (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, g (gridPt n t)) =
      (f - g) 1 - (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, (f - g) (gridPt n t) := by
    simp only [SkorokhodD01.sub_apply, Finset.sum_sub_distrib]; ring
  rw [hrew]
  have h1 : |(f - g) 1| ≤ supAbsFunctional (f - g) := abs_apply_le_supAbsFunctional (f - g) 1
  have h2 : |(n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, (f - g) (gridPt n t)| ≤
      supAbsFunctional (f - g) := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    calc (n : ℝ)⁻¹ * |∑ t ∈ Finset.range n, (f - g) (gridPt n t)|
        ≤ (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, |(f - g) (gridPt n t)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (n : ℝ)⁻¹ * ∑ _t ∈ Finset.range n, supAbsFunctional (f - g) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun t _ ↦ abs_apply_le_supAbsFunctional (f - g) (gridPt n t))
            (by positivity)
      _ = supAbsFunctional (f - g) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hn0, one_mul]
  linarith [abs_sub ((f - g) 1) ((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, (f - g) (gridPt n t))]

private lemma sum_range_mul (g : ℕ → ℝ) (n : ℕ) :
    ∀ m : ℕ, ∑ i ∈ Finset.range (m * n), g i =
      ∑ j ∈ Finset.range m, ∑ r ∈ Finset.range n, g (j * n + r)
  | 0 => by simp
  | m + 1 => by
      rw [Nat.succ_mul, Finset.sum_range_add, sum_range_mul g n m, Finset.sum_range_succ]

private lemma cauchySeq_trendFunctionalSeq_of_continuous {f : SkorokhodD01} (hf : Continuous f) :
    CauchySeq (fun n ↦ trendFunctionalSeq n f) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) (ε / 3) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
  let N : ℕ := max 1 N₀
  have hN1 : 1 ≤ N := le_max_left 1 N₀
  have hN_inv : (N : ℝ)⁻¹ < δ := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hlt : 1 / δ < (N : ℝ) := hN₀.trans_le (Nat.cast_le.mpr (le_max_right 1 N₀))
    rw [← one_div]
    exact (div_lt_iff₀ hN_pos).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hlt)
  have href : ∀ m n : ℕ, N ≤ m → 1 ≤ n →
      |((m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, f (gridPt m j)) -
        (((m * n : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (m * n), f (gridPt (m * n) i))| ≤ ε / 3 := by
    intro m n hm hn
    have hm1 : 1 ≤ m := hN1.trans hm
    have hmn1 : 1 ≤ m * n := Nat.mul_pos hm1 hn
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm_inv : (m : ℝ)⁻¹ < δ :=
      (inv_anti₀ (Nat.cast_pos.mpr hN1) (Nat.cast_le.mpr hm)).trans_lt hN_inv
    rw [sum_range_mul (fun i ↦ f (gridPt (m * n) i)) n m]
    have hdiff : ((m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, f (gridPt m j)) -
        (((m * n : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range m,
          ∑ r ∈ Finset.range n, f (gridPt (m * n) (j * n + r))) =
        (m : ℝ)⁻¹ * (n : ℝ)⁻¹ * ∑ j ∈ Finset.range m, ∑ r ∈ Finset.range n,
          (f (gridPt m j) - f (gridPt (m * n) (j * n + r))) := by
      have hsub_eq :
          ∑ j ∈ Finset.range m, ∑ r ∈ Finset.range n,
            (f (gridPt m j) - f (gridPt (m * n) (j * n + r))) =
          (n : ℝ) * (∑ j ∈ Finset.range m, f (gridPt m j)) -
            ∑ j ∈ Finset.range m, ∑ r ∈ Finset.range n, f (gridPt (m * n) (j * n + r)) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          Finset.mul_sum]
      rw [hsub_eq]; push_cast; field_simp [hm0, hn0]
    rw [hdiff, abs_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)),
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    have hterm : ∀ j ∈ Finset.range m, ∀ r ∈ Finset.range n,
        |f (gridPt m j) - f (gridPt (m * n) (j * n + r))| ≤ ε / 3 := by
      intro j hj r hr
      have hj' : j < m := Finset.mem_range.mp hj
      have hr' : r < n := Finset.mem_range.mp hr
      have hjnr : j * n + r ≤ m * n := by
        have h1 : j + 1 ≤ m := hj'
        have h2 : j * n + r < (j + 1) * n := by rw [Nat.add_mul, one_mul]; omega
        exact (h2.le).trans (Nat.mul_le_mul_right n h1)
      have hdist_pt : dist (gridPt m j) (gridPt (m * n) (j * n + r)) < δ := by
        rw [Subtype.dist_eq, Real.dist_eq, gridPt_coe hm1 hj'.le, gridPt_coe hmn1 hjnr]
        have hpt : (j : ℝ) / (m : ℝ) - (((j * n + r : ℕ) : ℝ) / ((m * n : ℕ) : ℝ)) =
            -((r : ℝ) / ((m : ℝ) * (n : ℝ))) := by
          push_cast; field_simp [hm0, hn0]; ring
        rw [hpt, abs_neg, abs_of_nonneg (by positivity)]
        have hr_lt : (r : ℝ) / ((m : ℝ) * (n : ℝ)) < (m : ℝ)⁻¹ := by
          have hr_cast : (r : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hr'
          calc (r : ℝ) / ((m : ℝ) * (n : ℝ))
              < (n : ℝ) / ((m : ℝ) * (n : ℝ)) :=
                div_lt_div_of_pos_right hr_cast
                  (mul_pos (Nat.cast_pos.mpr hm1) (Nat.cast_pos.mpr hn))
            _ = (m : ℝ)⁻¹ := by field_simp [hm0, hn0]
        exact hr_lt.trans hm_inv
      exact (by simpa [Real.dist_eq] using huc hdist_pt :
        |f (gridPt m j) - f (gridPt (m * n) (j * n + r))| < ε / 3).le
    calc (m : ℝ)⁻¹ * (n : ℝ)⁻¹ * |∑ j ∈ Finset.range m, ∑ r ∈ Finset.range n,
          (f (gridPt m j) - f (gridPt (m * n) (j * n + r)))|
        ≤ (m : ℝ)⁻¹ * (n : ℝ)⁻¹ * ∑ j ∈ Finset.range m, ∑ r ∈ Finset.range n,
            |f (gridPt m j) - f (gridPt (m * n) (j * n + r))| := by
          gcongr
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ (m : ℝ)⁻¹ * (n : ℝ)⁻¹ * ∑ _j ∈ Finset.range m, ∑ _r ∈ Finset.range n, (ε / 3) := by
          gcongr with j hj r hr
          exact hterm j hj r hr
      _ = ε / 3 := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [hm0, hn0]
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hm1 : 1 ≤ m := hN1.trans hm
  have hn1 : 1 ≤ n := hN1.trans hn
  have h1 := href m n hm hn1
  have h2 := href n m hn hm1
  have hcomm : ((n * m : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n * m), f (gridPt (n * m) i) =
      ((m * n : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (m * n), f (gridPt (m * n) i) := by
    rw [Nat.mul_comm n m]
  rw [hcomm] at h2
  rw [Real.dist_eq, trendFunctionalSeq, trendFunctionalSeq]
  have hrew : (f 1 - (m : ℝ)⁻¹ * ∑ t ∈ Finset.range m, f (gridPt m t)) -
      (f 1 - (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, f (gridPt n t)) =
      (((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, f (gridPt n t)) -
        (((m * n : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (m * n), f (gridPt (m * n) i))) -
      (((m : ℝ)⁻¹ * ∑ t ∈ Finset.range m, f (gridPt m t)) -
        (((m * n : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (m * n), f (gridPt (m * n) i))) := by ring
  rw [hrew]
  linarith [abs_sub
    (((n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, f (gridPt n t)) -
      (((m * n : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (m * n), f (gridPt (m * n) i)))
    (((m : ℝ)⁻¹ * ∑ t ∈ Finset.range m, f (gridPt m t)) -
      (((m * n : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (m * n), f (gridPt (m * n) i)))]

/-- Limit linear-trend functional $\Phi(f) = f(1) - \int_0^1 f(r)\,dr$ on $\mathcal{D}[0, 1]$,
defined via the Riemann-sum limit on continuous paths and `0` elsewhere. -/
noncomputable def trendFunctional (f : SkorokhodD01) : ℝ := by
  classical
  exact if Continuous f then limUnder atTop (fun n ↦ trendFunctionalSeq n f) else 0

/-- Evaluation of `trendFunctional` on a continuous path `f`. -/
theorem trendFunctional_of_continuous {f : SkorokhodD01} (hf : Continuous f) :
    trendFunctional f = limUnder atTop (fun n ↦ trendFunctionalSeq n f) := by
  classical
  simp [trendFunctional, hf]

/-- `trendFunctional` vanishes off the continuous locus. -/
theorem trendFunctional_of_not_continuous {f : SkorokhodD01} (hf : ¬ Continuous f) :
    trendFunctional f = 0 := by
  classical
  simp [trendFunctional, hf]

private lemma tendsto_trendFunctionalSeq_of_continuous {f : SkorokhodD01} (hf : Continuous f) :
    Tendsto (fun n ↦ trendFunctionalSeq n f) atTop (𝓝 (trendFunctional f)) := by
  have hcauchy : CauchySeq (fun n ↦ trendFunctionalSeq n f) :=
    cauchySeq_trendFunctionalSeq_of_continuous hf
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hlim : limUnder atTop (fun n ↦ trendFunctionalSeq n f) = L := hL.limUnder_eq
  simpa [trendFunctional_of_continuous hf, hlim] using hL

/-- Measurability of `trendFunctional` on `SkorokhodD01`. -/
theorem measurable_trendFunctional : Measurable trendFunctional := by
  classical
  have hC : MeasurableSet {f : SkorokhodD01 | Continuous f} :=
    isClosed_continuous_skorokhodD01.measurableSet
  refine measurable_of_tendsto_metrizable
    (f := fun n (f : SkorokhodD01) ↦ if Continuous f then trendFunctionalSeq n f else 0)
    (fun n ↦ (measurable_trendFunctionalSeq n).ite hC measurable_const)
    (tendsto_pi_nhds.mpr fun f ↦ ?_)
  by_cases hf : Continuous f
  · simpa [hf] using tendsto_trendFunctionalSeq_of_continuous hf
  · simp [trendFunctional_of_not_continuous hf, hf]

/-- Diagonal Skorokhod convergence $\Phi_n(u_n) \to \Phi(h)$ whenever $u_n \to h$ in $J_1$ at a
continuous limit path $h \in C[0, 1]$. -/
theorem tendsto_trendFunctionalSeq_diag_of_continuous {h : SkorokhodD01} (hh : Continuous h)
    {u : ℕ → SkorokhodD01} (hu : Tendsto u atTop (𝓝 h)) :
    Tendsto (fun n ↦ trendFunctionalSeq n (u n)) atTop (𝓝 (trendFunctional h)) := by
  have hsup := (tendsto_supAbsFunctional_sub_of_continuous hh hu).const_mul 2
  rw [mul_zero] at hsup
  have hseq := tendsto_trendFunctionalSeq_of_continuous hh
  have hzero : Tendsto (fun n ↦ trendFunctionalSeq n (u n) - trendFunctionalSeq n h) atTop
      (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [neg_zero] using hsup.neg)
      hsup ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hle := abs_trendFunctionalSeq_sub_le hn (u n) h
      linarith [(abs_le.mp hle).1]
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hle := abs_trendFunctionalSeq_sub_le hn (u n) h
      linarith [(abs_le.mp hle).2]
  simpa only [sub_add_cancel, zero_add] using hzero.add hseq

/-- Nonnegativity of diagonal entries `vecCov P' X i i` of a vector covariance matrix. -/
theorem vecCov_diag_nonneg {Ω' ι : Type*} [MeasurableSpace Ω'] (P' : Measure Ω')
    (X : Ω' → ι → ℝ) (i : ι) : 0 ≤ vecCov P' X i i := by
  rw [vecCov_apply, covariance]
  exact integral_nonneg fun _ ↦ mul_self_nonneg _

/-- Under `IsBivariateBrownianD01 B P'`, the scaled linear-trend functional
$b (B_1(1) - \int_0^1 B_1(r)\,dr)$ has law $\mathcal{N}(0, b^2 V_{00} / 3)$. -/
theorem hasLaw_mul_trendFunctional_brownian {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {B : Ω' → SkorokhodD01 × SkorokhodD01}
    (hB : IsBivariateBrownianD01 B P') (b : ℝ) :
    HasLaw (fun ω' ↦ b * trendFunctional (B ω').1)
      (gaussianReal 0 (NNReal.mk
        (b ^ 2 * vecCov P' (fun ω' ↦ ![(B ω').1 1, (B ω').2 1]) 0 0 / 3)
        (div_nonneg (mul_nonneg (sq_nonneg b) (vecCov_diag_nonneg P' _ 0)) (by norm_num)))) P' := by
  obtain ⟨hB_meas, hB_gp, hB_mean, hB_cov, hB_cont⟩ := (isBivariateBrownianD01_def B P').mp hB
  let V := vecCov P' (fun ω' ↦ ![(B ω').1 1, (B ω').2 1])
  have hV00_nonneg : 0 ≤ V 0 0 := vecCov_diag_nonneg P' _ 0
  let hB1_gp : IsGaussianProcess (fun (t : I) ω' ↦ (B ω').1 t) P' := by
    simpa using hB_gp.comp_left
      (fun _ ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0)
  have hB1_L2 : ∀ r : I, MemLp (fun ω' ↦ (B ω').1 r) 2 P' := fun r ↦
    (hB1_gp.hasGaussianLaw_eval r).memLp_two
  have hB1_mean : ∀ r : I, ∫ ω', (B ω').1 r ∂P' = 0 := fun r ↦ by
    simpa [vecMean_apply] using congr_fun (hB_mean r) 0
  have hB1_cov : ∀ r s : I,
      cov[fun ω' ↦ (B ω').1 r, fun ω' ↦ (B ω').1 s; P'] = min (r : ℝ) (s : ℝ) * V 0 0 :=
    fun r s ↦ by simpa [V] using hB_cov r s 0 0
  let Y : ℕ → Ω' → ℝ := fun m ω' ↦ b * trendFunctionalSeq m (B ω').1
  have hY_gauss : ∀ m : ℕ, 1 ≤ m → HasGaussianLaw (Y m) P' := by
    intro m _
    let pt : ℕ → I := fun t ↦ if t = m then 1 else gridPt m t
    let wt : ℕ → ℝ := fun t ↦ if t = m then b else -(b / (m : ℝ))
    have hY_eq : Y m = fun ω' ↦ ∑ t ∈ Finset.range (m + 1), wt t • (B ω').1 (pt t) := by
      ext ω'
      dsimp only [Y, trendFunctionalSeq]
      rw [Finset.sum_range_succ]
      have hmain : wt m • (B ω').1 (pt m) = b * (B ω').1 1 := by simp [pt, wt]
      have hrest : ∑ t ∈ Finset.range m, wt t • (B ω').1 (pt t) =
          -(b * ((m : ℝ)⁻¹ * ∑ t ∈ Finset.range m, (B ω').1 (gridPt m t))) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have htm : t ≠ m := (Finset.mem_range.mp ht).ne
        simp only [pt, wt, ite_eq_right_iff.mpr fun h ↦ absurd h htm, smul_eq_mul]
        ring
      rw [hmain, hrest]; ring
    rw [hY_eq]
    exact ((hB1_gp.comp_right pt).smul wt).hasGaussianLaw_fun_sum
  have hY_mean : ∀ m : ℕ, 1 ≤ m → ∫ ω', Y m ω' ∂P' = 0 := by
    intro m _
    dsimp only [Y, trendFunctionalSeq]
    simp_rw [mul_sub, ← mul_assoc]
    have hsum_int : Integrable
        (fun ω' ↦ b * (m : ℝ)⁻¹ * ∑ t ∈ Finset.range m, (B ω').1 (gridPt m t)) P' :=
      (integrable_finsetSum _ fun t _ ↦ (hB1_L2 (gridPt m t)).integrable one_le_two).const_mul _
    rw [integral_sub ((hB1_L2 1).integrable one_le_two |>.const_mul b) hsum_int,
      integral_const_mul, hB1_mean 1, mul_zero, zero_sub, integral_const_mul,
      integral_finsetSum _ fun t _ ↦ (hB1_L2 (gridPt m t)).integrable one_le_two]
    simp_rw [hB1_mean, Finset.sum_const_zero, mul_zero, neg_zero]
  have hY_var : ∀ m : ℕ, 1 ≤ m →
      Var[Y m; P'] = b ^ 2 * V 0 0 * (((m : ℝ) ^ 3)⁻¹ * ∑ t ∈ Finset.Icc 1 m, (t : ℝ) ^ 2) := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    let Δ : ℕ → Ω' → ℝ := fun j ω' ↦ (B ω').1 (gridPt m (j + 1)) - (B ω').1 (gridPt m j)
    let c : ℕ → ℝ := fun j ↦ b * (((j : ℝ) + 1) / (m : ℝ))
    have hΔ_L2 : ∀ j : ℕ, MemLp (Δ j) 2 P' := fun j ↦
      (hB1_L2 (gridPt m (j + 1))).sub (hB1_L2 (gridPt m j))
    have hΔ_cov : ∀ j k : ℕ, j < m → k < m →
        cov[Δ j, Δ k; P'] = if j = k then V 0 0 / (m : ℝ) else 0 := by
      intro j k hj hk
      rw [covariance_fun_sub_fun_sub (hB1_L2 _) (hB1_L2 _) (hB1_L2 _) (hB1_L2 _)]
      rw [hB1_cov, hB1_cov, hB1_cov, hB1_cov, gridPt_coe hm (by omega : j + 1 ≤ m),
        gridPt_coe hm hj.le, gridPt_coe hm (by omega : k + 1 ≤ m), gridPt_coe hm hk.le]
      rcases lt_trichotomy j k with hlt | rfl | hgt
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt.ne]
        have h1 : ((j + 1 : ℕ) : ℝ) / (m : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (m : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast (by omega : j + 1 ≤ k + 1)) hm_pos.le
        have h2 : ((j + 1 : ℕ) : ℝ) / (m : ℝ) ≤ (k : ℝ) / (m : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast (by omega : j + 1 ≤ k)) hm_pos.le
        have h3 : (j : ℝ) / (m : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (m : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast (by omega : j ≤ k + 1)) hm_pos.le
        have h4 : (j : ℝ) / (m : ℝ) ≤ (k : ℝ) / (m : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hlt.le) hm_pos.le
        rw [min_eq_left h1, min_eq_left h2, min_eq_left h3, min_eq_left h4]; ring
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        have hle : (j : ℝ) / (m : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / (m : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hm_pos.le
        rw [min_self, min_eq_right hle, min_eq_left hle, min_self]
        push_cast; field_simp [hm_pos.ne']; ring
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt.ne']
        have h1 : ((k + 1 : ℕ) : ℝ) / (m : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / (m : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k + 1 ≤ j + 1)) hm_pos.le
        have h2 : (k : ℝ) / (m : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / (m : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k ≤ j + 1)) hm_pos.le
        have h3 : ((k + 1 : ℕ) : ℝ) / (m : ℝ) ≤ (j : ℝ) / (m : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k + 1 ≤ j)) hm_pos.le
        have h4 : (k : ℝ) / (m : ℝ) ≤ (j : ℝ) / (m : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hgt.le) hm_pos.le
        rw [min_eq_right h1, min_eq_right h2, min_eq_right h3, min_eq_right h4]; ring
    have hY_sum : Y m = fun ω' ↦ ∑ j ∈ Finset.range m, c j * Δ j ω' := by
      ext ω'
      dsimp only [Y]
      rw [trendFunctionalSeq_eq_sum_increments hm (B ω').1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [c, Δ]; ring
    rw [← covariance_self ((hY_gauss m hm).aemeasurable), hY_sum,
      covariance_fun_sum_fun_sum' (fun j _ ↦ (hΔ_L2 j).const_mul _)
        (fun k _ ↦ (hΔ_L2 k).const_mul _)]
    have hterm : ∀ j ∈ Finset.range m,
        (∑ k ∈ Finset.range m, cov[fun ω' ↦ c j * Δ j ω', fun ω' ↦ c k * Δ k ω'; P']) =
          (c j) ^ 2 * (V 0 0 / (m : ℝ)) := by
      intro j hj
      have hj' : j < m := Finset.mem_range.mp hj
      have hinner : ∀ k ∈ Finset.range m,
          cov[fun ω' ↦ c j * Δ j ω', fun ω' ↦ c k * Δ k ω'; P'] =
            if j = k then (c j) ^ 2 * (V 0 0 / (m : ℝ)) else 0 := by
        intro k hk
        rw [covariance_const_mul_left, covariance_const_mul_right,
          hΔ_cov j k hj' (Finset.mem_range.mp hk)]
        split_ifs with hjk
        · subst hjk; ring
        · ring
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ absurd hj h]
    rw [Finset.sum_congr rfl hterm, sum_Icc_one_eq_sum_range (fun t ↦ (t : ℝ) ^ 2) m,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [c]; push_cast; field_simp [hm_pos.ne']
  let Z : Ω' → ℝ := fun ω' ↦ b * trendFunctional (B ω').1
  have hZ_meas : AEMeasurable Z P' :=
    ((measurable_trendFunctional.comp measurable_fst).comp_aemeasurable hB_meas).const_mul b
  refine ⟨hZ_meas, Measure.ext_of_charFun (funext fun θ ↦ ?_)⟩
  have hchar_Y_lim : Tendsto (fun m ↦ charFun (P'.map (Y m)) θ) atTop
      (𝓝 (charFun (P'.map Z) θ)) := by
    have hmap_Y : ∀ m : ℕ, charFun (P'.map (Y m)) θ =
        ∫ ω', Complex.exp ((θ : ℂ) * ((Y m ω' : ℝ) : ℂ) * Complex.I) ∂P' := fun m ↦ by
      have hYm : AEMeasurable (Y m) P' :=
        (((measurable_trendFunctionalSeq m).comp measurable_fst).comp_aemeasurable
          hB_meas).const_mul b
      rw [charFun_apply_real, integral_map hYm (by fun_prop)]
    have hmap_Z : charFun (P'.map Z) θ =
        ∫ ω', Complex.exp ((θ : ℂ) * ((Z ω' : ℝ) : ℂ) * Complex.I) ∂P' := by
      rw [charFun_apply_real, integral_map hZ_meas (by fun_prop)]
    simp_rw [hmap_Y, hmap_Z]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_
      (integrable_const 1) ?_ ?_
    · intro m
      have hYm : AEMeasurable (Y m) P' :=
        (((measurable_trendFunctionalSeq m).comp measurable_fst).comp_aemeasurable
          hB_meas).const_mul b
      have hcont_c : Continuous fun x : ℝ ↦ Complex.exp ((θ : ℂ) * (x : ℂ) * Complex.I) :=
        Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
      exact (hcont_c.measurable.comp_aemeasurable hYm).aestronglyMeasurable
    · intro m
      refine ae_of_all _ fun ω' ↦ ?_
      have hnorm : ‖Complex.exp ((θ : ℂ) * ((Y m ω' : ℝ) : ℂ) * Complex.I)‖ = 1 := by
        rw [show (θ : ℂ) * ((Y m ω' : ℝ) : ℂ) * Complex.I = ((θ * Y m ω' : ℝ) : ℂ) * Complex.I
          by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      exact hnorm.le
    · filter_upwards [hB_cont] with ω' hcont
      have hYt : Tendsto (fun m ↦ Y m ω') atTop (𝓝 (Z ω')) :=
        (tendsto_trendFunctionalSeq_of_continuous hcont.1).const_mul b
      have hcexp : Continuous fun x : ℝ ↦ Complex.exp ((θ : ℂ) * (x : ℂ) * Complex.I) :=
        Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
      exact hcexp.continuousAt.tendsto.comp hYt
  have hchar_gauss_lim : Tendsto (fun m ↦ charFun (P'.map (Y m)) θ) atTop
      (𝓝 (charFun (gaussianReal 0 (NNReal.mk (b ^ 2 * V 0 0 / 3)
        (div_nonneg (mul_nonneg (sq_nonneg b) hV00_nonneg) (by norm_num)))) θ)) := by
    have hvar_lim : Tendsto (fun m ↦ Var[Y m; P']) atTop (𝓝 (b ^ 2 * V 0 0 / 3)) := by
      have hlim := tendsto_inv_cube_mul_sum_sq.const_mul (b ^ 2 * V 0 0)
      have hlim' : Tendsto (fun m : ℕ ↦ b ^ 2 * V 0 0 *
          (((m : ℝ) ^ 3)⁻¹ * ∑ t ∈ Finset.Icc 1 m, (t : ℝ) ^ 2)) atTop (𝓝 (b ^ 2 * V 0 0 / 3)) := by
        convert hlim using 2; ring
      refine hlim'.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with m hm
      exact (hY_var m hm).symm
    have hexp_lim : Tendsto (fun m : ℕ ↦
        Complex.exp (-((Var[Y m; P'] : ℂ) * (θ : ℂ) ^ 2 / 2))) atTop
        (𝓝 (charFun (gaussianReal 0 (NNReal.mk (b ^ 2 * V 0 0 / 3)
          (div_nonneg (mul_nonneg (sq_nonneg b) hV00_nonneg) (by norm_num)))) θ)) := by
      rw [charFun_gaussianReal]
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, NNReal.coe_mk]
      have hlin : Tendsto (fun m : ℕ ↦ -((Var[Y m; P'] : ℂ) * (θ : ℂ) ^ 2 / 2)) atTop
          (𝓝 (-(((b ^ 2 * V 0 0 / 3 : ℝ) : ℂ) * (θ : ℂ) ^ 2 / 2))) :=
        (((Complex.continuous_ofReal.tendsto _).comp hvar_lim).mul_const ((θ : ℂ) ^ 2)).div_const
          2 |>.neg
      exact (Complex.continuous_exp.continuousAt.tendsto.comp hlin).congr'
        (Eventually.of_forall fun _ ↦ rfl)
    refine hexp_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with m hm
    rw [(hY_gauss m hm).map_eq_gaussianReal, hY_mean m hm, charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub,
      Real.coe_toNNReal _ (variance_nonneg _ P')]
  exact tendsto_nhds_unique hchar_Y_lim hchar_gauss_lim

end TrendFunctionalAndGaussianLimit

end Papers.arxiv_2311_01053

end

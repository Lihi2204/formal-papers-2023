module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheikh Tidiane Seck, Salha Mamane, "Strong
   uniform convergence rates of the linear wavelet estimator of a multivariate copula density",
   arXiv:2303.05627, https://arxiv.org/abs/2303.05627. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Copula.Multivariate.Measure
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2303_05627.Defs
public import Papers.arxiv_2303_05627.Estimators
public import Papers.arxiv_2303_05627.Hypotheses
public import Papers.arxiv_2303_05627.Witnesses

import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Papers.arxiv_2303_05627.RankAndBias

/-!
# Statement Discrepancies and Counterexamples

Genuine-carrier disproofs of four source discrepancies in Seck and Mamane (arXiv:2303.05627) under
standard Lean axioms: failure of `WaveletH3Fin` at `y = 0` and divergence of `hatEstimatorLit`
from `hatEstimatorFin` (`Erratum 1`), non-vanishing boundary bias of `estBn` on `(0, 1)ᵈ`
(`Erratum 2`), uniform bias violation on `B³_{∞,∞}((0, 1)²)` without polynomial reproduction
(`Erratum 3`), and failure of the unguarded disjoint empirical-process proposition without rate
conditions and under the literal variance scaling (`Erratum 4`).
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

namespace Papers.arxiv_2303_05627

/-! ### 1. Erratum 1: Truncated Finite-Sum Kernel and Unnormalized Rank Observations -/

/-- The cubic B-spline truncated finite-sum kernel fails `WaveletH3Fin` for every `j : ℕ`,
because `waveletKernelFin cubicBSpline j x 0 = 0` for all `x`. -/
theorem not_waveletH3Fin_cubicBSpline (j : ℕ) : ¬ WaveletH3Fin cubicBSpline j := fun h ↦ by
  have h0 := (WaveletH3Fin_def cubicBSpline j).mp h 0
  have hker (x : ℝ) : waveletKernelFin cubicBSpline j x 0 = 0 := by
    rw [waveletKernelFin_apply]; refine Finset.sum_eq_zero fun l hl ↦ ?_
    have : (1 : ℝ) ≤ l := by exact_mod_cast (Finset.mem_Icc.mp hl).1
    rw [cubicBSpline_eq_zero_of_le_zero (x := 0 - (l : ℝ)) (by linarith), mul_zero]
  simp_rw [hker, integral_zero] at h0; exact zero_ne_one h0

/-- The literal unnormalized rank-sum wavelet estimator `hatEstimatorLit` differs from
`hatEstimatorFin` on a valid sample inside `(0, 1)ᵈ`. -/
theorem exists_hatEstimatorLit_ne_hatEstimatorFin :
    ∃ (d j n : ℕ) (φ : ℝ → ℝ) (X : ℕ → Fin d → ℝ) (u : Fin d → ℝ),
      1 ≤ d ∧ 1 ≤ n ∧ u ∈ unitOpenCube d ∧
        hatEstimatorLit d φ j n X u ≠ hatEstimatorFin d φ j n X u := by
  let X : ℕ → Fin 1 → ℝ := fun i _ ↦ (i : ℝ); let u : Fin 1 → ℝ := fun _ ↦ (3 / 4 : ℝ)
  have hk (y : ℝ) : waveletKernelFinRescaled cubicBSpline 1 y (3 / 4) =
      (1 / 24 : ℝ) * cubicBSpline (2 * y - 1) := by
    rw [waveletKernelFinRescaled_apply, waveletKernelFin_apply,
      show Finset.Icc (1 : ℤ) ((2 : ℤ) ^ 1) = {1, 2} by decide, Finset.sum_pair (by decide),
      show (2 : ℝ) ^ 1 * (3 / 4 : ℝ) - ((1 : ℤ) : ℝ) = 1 / 2 by norm_num,
      cubicBSpline_Icc01 (x := 1 / 2) (by norm_num) (by norm_num),
      cubicBSpline_eq_zero_of_le_zero (by norm_num : (2 : ℝ) ^ 1 * (3 / 4) - (2 : ℤ) ≤ 0)]
    norm_num; ring
  have hI {a b : ℝ} (h : a ≤ b) := indicator_of_mem (mem_Iic.mpr h) (1 : ℝ → ℝ)
  refine ⟨1, 1, 2, cubicBSpline, X, u, le_rfl, by omega,
    mem_unitOpenCube.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩, ?_⟩
  rw [hatEstimatorLit_apply, hatEstimatorFin_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [tensorKernelFinRescaled_apply, Fin.prod_univ_one, u, hk, marginalEmpSumLit_apply,
    marginalEmpCdf_apply, Fin.sum_univ_two, X, Fin.val_zero, Fin.val_one, Nat.cast_zero,
    Nat.cast_one, hI le_rfl, hI zero_le_one,
    indicator_of_notMem (mem_Iic.not.mpr (by norm_num) : (1 : ℝ) ∉ Iic (0 : ℝ))]; norm_num

/-! ### 2. Shared I.I.D. Copula Sample and Rate Helpers -/

private lemma copula_iid_setup {d : ℕ} [NeZero d] (C : MultivariateCopula d) :
    let μ : Measure (ℕ → Fin d → ℝ) := Measure.infinitePi fun _ ↦ C.measure
    let X : ℕ → (ℕ → Fin d → ℝ) → Fin d → ℝ := fun i ω ↦ ω i
    let F : Fin d → ℝ → ℝ := fun m t ↦ cdf (μ.map (fun ω' ↦ X 0 ω' m)) t
    (∀ i, Measurable (X i)) ∧ iIndepFun X μ ∧ (∀ i, μ.map (X i) = μ.map (X 0)) ∧
      (∀ m, Measurable (F m)) ∧ (∀ i, μ.map (fun ω m ↦ F m (X i ω m)) = C.measure) := by
  intro μ X F
  have hX (i : ℕ) : μ.map (X i) = C.measure := (measurePreserving_eval_infinitePi _ i).map_eq
  have hF (m : Fin d) : Measurable (F m) := (monotone_cdf _).measurable
  have hFm : Measurable (fun (x : Fin d → ℝ) m ↦ F m (x m)) :=
    measurable_pi_iff.mpr fun m ↦ (hF m).comp (measurable_pi_apply m)
  refine ⟨measurable_pi_apply, iIndepFun_infinitePi fun _ ↦ measurable_id,
    fun i ↦ (hX i).trans (hX 0).symm, hF, fun i ↦ ?_⟩
  rw [show (fun ω m ↦ F m (X i ω m)) = (fun x m ↦ F m (x m)) ∘ X i from rfl,
    ← Measure.map_map hFm (measurable_pi_apply i), hX i, Measure.map_congr ?_, Measure.map_id]
  filter_upwards [C.ae_mem_Icc_measure] with x hx; ext m; dsimp only [F]
  rw [show (fun ω' ↦ X 0 ω' m) = (fun y : Fin d → ℝ ↦ y m) ∘ X 0 from rfl,
    ← Measure.map_map (measurable_pi_apply m) (measurable_pi_apply 0), hX 0, C.map_eval_measure,
    cdf_unitUniformMeasure, min_eq_left (hx m).2, max_eq_right (hx m).1, id]

private lemma bddAbove_abs_estBn {d B : ℕ} [NeZero d] {φ : ℝ → ℝ} (h1 : WaveletH1 φ B)
    {C : MultivariateCopula d} {c : (Fin d → ℝ) → ℝ} (hc : IsCopulaDensity d C c)
    (hbdd : ∃ M : ℝ, ∀ u ∈ unitOpenCube d, |c u| ≤ M) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Fin d → ℝ → ℝ} {X : ℕ → Ω → Fin d → ℝ}
    (hXm : ∀ i, Measurable (X i)) (hFm : ∀ m, Measurable (F m))
    (hU : ∀ i, μ.map (fun ω m ↦ F m (X i ω m)) = C.measure) (j₀ : ℕ) {n : ℕ} (hn : 0 < n) :
    BddAbove ((fun u ↦ |estBn μ d φ j₀ n F X c u|) '' unitOpenCube d) := by
  obtain ⟨Φ, h2⟩ := h1.exists_waveletH2; obtain ⟨M_c, hMc⟩ := hbdd
  obtain ⟨_, _, ⟨M, _, _, _, hΦM, _⟩, hdom, _⟩ := (WaveletH2_def φ Φ).mp h2
  refine ⟨(2 : ℝ) ^ (d * j₀) * M ^ d + max M_c 0, ?_⟩; rintro _ ⟨u, hu, rfl⟩; dsimp only
  rw [estBn_apply, integral_tildeEstimatorZ_eq h1 hc hXm hFm hU hn j₀ u]
  have hker (s) : |tensorKernelZRescaled d φ j₀ s u| ≤ (2 : ℝ) ^ (d * j₀) * M ^ d := by
    rw [tensorKernelZRescaled_eq, abs_mul, abs_of_pos (by positivity), tensorKernelZ_apply,
      Finset.abs_prod]
    exact mul_le_mul_of_nonneg_left ((Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun _ _ ↦
      (hdom _ _).trans (hΦM _)).trans_eq (by simp only [Finset.prod_const, Finset.card_univ,
        Fintype.card_fin])) (by positivity)
  have hmeas : Measurable (fun s ↦ tensorKernelZRescaled d φ j₀ s u) := by
    simp_rw [tensorKernelZRescaled_eq, tensorKernelZ_apply]
    exact (continuous_const.mul (continuous_finsetProd _ fun _ _ ↦ (continuous_waveletKernelZ_fst
      h1.continuous h1.support _).comp (continuous_const.mul (continuous_apply _)))).measurable
  exact (abs_sub _ _).trans (add_le_add (abs_integral_le_integral_abs.trans <|
    (setIntegral_mono_on (hc.integrable_mul (Integrable.of_bound hmeas.aestronglyMeasurable _
      (Eventually.of_forall fun s ↦ (Real.norm_eq_abs _).trans_le (hker s)))).abs
      (hc.integrableOn.const_mul _) (measurableSet_unitOpenCube d) fun s _ ↦ by
        rw [abs_mul, abs_of_nonneg (hc.nonneg s)]
        exact mul_le_mul_of_nonneg_right (hker s) (hc.nonneg s)).trans_eq <| by
      rw [integral_const_mul, hc.setIntegral_unitOpenCube_eq_one, mul_one])
    ((hMc u hu).trans (le_max_left _ 0)))

private lemma tendsto_mul_two_rpow_neg {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) {c : ℕ}
    (hc : 1 ≤ c) (A : ℝ) : Tendsto (fun n ↦ A * (2 : ℝ) ^ (-(c : ℝ) * (j n : ℝ))) atTop (𝓝 0) :=
  (show Tendsto (fun n ↦ A * ((2 : ℝ) ^ (c * j n))⁻¹) atTop (𝓝 0) by
    simpa only [mul_zero, Function.comp_apply] using (tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp
        (tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left _ hc) hj))).const_mul A).congr
    fun n ↦ by rw [← rpow_natCast, ← rpow_neg zero_le_two, Nat.cast_mul, neg_mul]

private lemma two_zpow_neg_le_16 {j : ℕ} (hj : 4 ≤ j) : (2 : ℝ) ^ (-(j : ℤ)) ≤ 1 / 16 := by
  rw [zpow_neg, zpow_natCast]; exact (inv_anti₀ (by norm_num) ((by norm_num :
    (16 : ℝ) = 2 ^ 4).trans_le (pow_le_pow_right₀ one_le_two hj))).trans_eq (by norm_num)

/-! ### 3. Erratum 2: Non-Vanishing Boundary Bias on `(0, 1)ᵈ` -/

private lemma integral_waveletKernelZ_cubicBSpline_quarter_bounds (j : ℕ) :
    0 ≤ (∫ x in (0 : ℝ)..((2 : ℝ) ^ j), waveletKernelZ cubicBSpline x (1 / 4)) ∧
      (∫ x in (0 : ℝ)..((2 : ℝ) ^ j), waveletKernelZ cubicBSpline x (1 / 4)) ≤
        1 - (121 / 9216 : ℝ) := by
  let f : ℝ → ℝ := fun x ↦ waveletKernelZ cubicBSpline x (1 / 4)
  have hf_nn (x : ℝ) : 0 ≤ f x := by
    dsimp only [f]; rw [waveletKernelZ_eq_sum_Icc cubicBSpline_h1.support]
    exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (cubicBSpline_nonneg _) (cubicBSpline_nonneg _)
  have hf_int : Integrable f := cubicBSpline_h3.integrable (1 / 4)
  refine ⟨intervalIntegral.integral_nonneg (by positivity) fun x _ ↦ hf_nn x, ?_⟩
  have hleft : (121 / 9216 : ℝ) ≤ ∫ x in Ioc (-1 : ℝ) 0, f x := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 0),
      ← show ∫ x in (-1 : ℝ)..0, (121 / 2304 : ℝ) * (x + 1) ^ 3 = 121 / 9216 by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right
          (fun t : ℝ ↦ t ^ 3) 1, integral_pow]; norm_num]
    refine intervalIntegral.integral_mono_on (by norm_num) ((continuous_const.mul
      ((continuous_id.add continuous_const).pow 3)).intervalIntegrable _ _)
      hf_int.intervalIntegrable fun x hx ↦ ?_
    have hterm : (121 / 2304 : ℝ) * (x + 1) ^ 3 = cubicBSpline (x - ((-1 : ℤ) : ℝ)) *
        cubicBSpline ((1 / 4 : ℝ) - ((-1 : ℤ) : ℝ)) := by
      rw [show x - ((-1 : ℤ) : ℝ) = x + 1 by push_cast; ring, show (1 / 4 : ℝ) - ((-1 : ℤ) : ℝ) =
        5 / 4 by norm_num, cubicBSpline_Icc01 (by linarith [hx.1]) (by linarith [hx.2]),
        cubicBSpline_Icc12 (by norm_num) (by norm_num)]; ring
    dsimp only [f]; rw [waveletKernelZ_eq_sum_Icc cubicBSpline_h1.support]
    exact hterm.trans_le <| Finset.single_le_sum
      (f := fun l : ℤ ↦ cubicBSpline (x - l) * cubicBSpline (1 / 4 - l))
      (fun _ _ ↦ mul_nonneg (cubicBSpline_nonneg _) (cubicBSpline_nonneg _)) (by
        rw [show ⌈(1 / 4 : ℝ)⌉ = 1 from Int.ceil_eq_iff.mpr (by norm_num),
          show ⌊(1 / 4 : ℝ)⌋ = 0 from Int.floor_eq_iff.mpr (by norm_num), Finset.mem_Icc]; omega)
  have hsum : (∫ x in Ioc (-1 : ℝ) 0, f x) + (∫ x in Ioc 0 ((2 : ℝ) ^ j), f x) ≤ 1 := by
    rw [← setIntegral_union (disjoint_left.mpr fun _ (h1 : _ ∈ Ioc (-1 : ℝ) 0)
        (h2 : _ ∈ Ioc (0 : ℝ) ((2 : ℝ) ^ j)) ↦ h1.2.not_gt h2.1) measurableSet_Ioc
      hf_int.integrableOn hf_int.integrableOn,
      ← (WaveletH3_def cubicBSpline).mp cubicBSpline_h3 _]
    exact setIntegral_le_integral hf_int (Eventually.of_forall hf_nn)
  rw [intervalIntegral.integral_of_le (by positivity)]; linarith

/-- **Erratum 2 (Boundary bias on `(0, 1)ᵈ`)**: for every `d ≥ 1`, `cubicBSpline` and `c ≡ 1`
satisfy all Theorem 1 assumptions while `estBn` stays `≥ 121 / 9216` near the boundary, refuting
uniform `O(2^{-j(N + α)})` decay on `(0, 1)ᵈ`. -/
theorem exists_boundary_bias_lower_bound (d : ℕ) [NeZero d] :
    ∃ (φ : ℝ → ℝ) (B N : ℕ) (α : ℝ) (C : ProbabilityTheory.MultivariateCopula d)
      (c : (Fin d → ℝ) → ℝ) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (F : Fin d → ℝ → ℝ) (X : ℕ → Ω → Fin d → ℝ),
      WaveletH1 φ B ∧ HasPolyReproduction φ N ∧ Condition1N φ B 3 ∧
        IsCopulaDensity d C c ∧ ContinuousOn c (unitOpenCube d) ∧ InBesovInfInf d N α c ∧
        (∀ i, Measurable (X i)) ∧ iIndepFun X μ ∧ (∀ i, μ.map (X i) = μ.map (X 0)) ∧
        (∀ m, Measurable (F m)) ∧ (μ.map (fun ω m ↦ F m (X 0 ω m)) = C.measure) ∧
        (∀ j n : ℕ, 1 ≤ n → ∃ u₀ ∈ unitOpenCube d,
          (121 / 9216 : ℝ) ≤ |estBn μ d φ j n F X c u₀|) ∧
        (∀ j : ℕ → ℕ, Tendsto j atTop atTop →
          ¬ ∃ A : ℝ, ∀ᶠ n in atTop,
            sSup ((fun u ↦ |estBn μ d φ (j n) n F X c u|) '' unitOpenCube d) ≤
              A * (2 : ℝ) ^ (-((N : ℝ) + α) * (j n : ℝ))) := by
  let C := MultivariateCopula.indep d; let c : (Fin d → ℝ) → ℝ := fun _ ↦ 1
  let Ω := ℕ → Fin d → ℝ; let μ : Measure Ω := Measure.infinitePi fun _ ↦ C.measure
  let X : ℕ → Ω → Fin d → ℝ := fun i ω ↦ ω i
  let F : Fin d → ℝ → ℝ := fun m t ↦ cdf (μ.map (fun ω' ↦ X 0 ω' m)) t
  obtain ⟨hX_meas, hX_indep, hX_ident, hF_meas, hU_law⟩ := copula_iid_setup C
  have hbound : ∀ j n : ℕ, 1 ≤ n → ∃ u₀ ∈ unitOpenCube d,
      (121 / 9216 : ℝ) ≤ |estBn μ d cubicBSpline j n F X c u₀| := fun j n hn ↦ by
    let u₀ : Fin d → ℝ := fun _ ↦ (2 : ℝ) ^ (-(j : ℤ) - 2)
    refine ⟨u₀, mem_unitOpenCube.mpr fun _ ↦ ⟨by positivity,
      zpow_lt_one_of_neg₀ (by norm_num : (1 : ℝ) < 2) (by omega)⟩, ?_⟩
    rw [estBn_apply, integral_tildeEstimatorZ_eq cubicBSpline_h1 (isCopulaDensity_indep_one d)
      hX_meas hF_meas hU_law hn j u₀]
    let I := ∫ x in (0 : ℝ)..((2 : ℝ) ^ j), waveletKernelZ cubicBSpline x (1 / 4)
    have h1D : (∫ t in Ioo (0 : ℝ) 1, waveletKernelZRescaled cubicBSpline j t (u₀ 0)) = I := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      simp only [waveletKernelZRescaled_apply, show (2 : ℝ) ^ j * u₀ 0 = 1 / 4 by
        dsimp only [u₀]; rw [zpow_sub₀ two_ne_zero, zpow_neg, zpow_natCast]; field_simp; norm_num]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left
        (fun x ↦ waveletKernelZ cubicBSpline x (1 / 4)) (by positivity : (2 : ℝ) ^ j ≠ 0),
        smul_eq_mul, mul_zero, mul_one, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    have hprod_eq :
        ∫ s in unitOpenCube d, tensorKernelZRescaled d cubicBSpline j s u₀ * c s = I ^ d := by
      let g := (Ioo (0 : ℝ) 1).indicator (fun t ↦ waveletKernelZRescaled cubicBSpline j t (u₀ 0))
      simp_rw [c, mul_one]; rw [← integral_indicator (measurableSet_unitOpenCube d),
        show (unitOpenCube d).indicator (fun s ↦ tensorKernelZRescaled d cubicBSpline j s u₀) =
          fun s ↦ ∏ m : Fin d, g (s m) from funext fun s ↦ by
          by_cases hs : s ∈ unitOpenCube d
          · rw [indicator_of_mem hs, tensorKernelZRescaled_apply]
            exact Finset.prod_congr rfl fun m _ ↦ by
              dsimp only [g, u₀]; rw [indicator_of_mem (mem_unitOpenCube.mp hs m)]
          · obtain ⟨m, hm⟩ := not_forall.mp (mem_unitOpenCube.not.mp hs)
            rw [indicator_of_notMem hs, Finset.prod_eq_zero (Finset.mem_univ m)
              (by dsimp only [g]; rw [indicator_of_notMem (mem_Ioo.not.mpr hm)])],
        integral_fintype_prod_volume_eq_pow, Fintype.card_fin,
        integral_indicator measurableSet_Ioo, h1D]
    have ⟨hI_nn, hI_le⟩ := integral_waveletKernelZ_cubicBSpline_quarter_bounds j
    have hpow : I ^ d ≤ 1 - 121 / 9216 := (pow_le_pow_left₀ hI_nn hI_le d).trans
      ((pow_le_pow_of_le_one (by norm_num) (by norm_num) (NeZero.pos d)).trans_eq (pow_one _))
    rw [hprod_eq, abs_of_nonpos (by linarith)]; linarith
  refine ⟨cubicBSpline, 4, 1, 1, C, c, Ω, inferInstance, μ, inferInstance, F, X,
    cubicBSpline_h1, cubicBSpline_poly1, cubicBSpline_cond3, isCopulaDensity_indep_one d,
    continuousOn_const, const_one_inBesovInfInf d 1 zero_lt_one le_rfl, hX_meas, hX_indep,
    hX_ident, hF_meas, hU_law 0, hbound, fun j hj_lim ⟨A, hA⟩ ↦ ?_⟩
  obtain ⟨n, hn1, hsup_le, hrhs_lt⟩ := ((eventually_ge_atTop 1).and (hA.and
    ((tendsto_mul_two_rpow_neg hj_lim (by omega : 1 ≤ 2) A).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 121 / 9216))))).exists
  obtain ⟨u₀, hu₀, hlow⟩ := hbound (j n) n hn1
  simp only [Nat.cast_one, show ((1 : ℝ) + 1) = (2 : ℕ) by norm_num] at hsup_le
  exact lt_irrefl _ (((hlow.trans (le_csSup (bddAbove_abs_estBn cubicBSpline_h1
    (isCopulaDensity_indep_one d) ⟨1, fun _ _ ↦ by norm_num⟩ hX_meas hF_meas hU_law (j n) hn1)
    ⟨u₀, hu₀, rfl⟩)).trans hsup_le).trans_lt hrhs_lt)

/-! ### 4. Erratum 3: Bias Violation Without Polynomial Reproduction -/

private lemma estBn_quadCopula_half_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Fin 2 → ℝ → ℝ} {X : ℕ → Ω → Fin 2 → ℝ}
    (hX_meas : ∀ i, Measurable (X i)) (hF_meas : ∀ m, Measurable (F m))
    (hU_law : ∀ i, μ.map (fun ω m ↦ F m (X i ω m)) = quadCopula.measure)
    {j n : ℕ} (hj : 4 ≤ j) (hn : 1 ≤ n) :
    estBn μ 2 cubicBSpline j n F X quadCopulaDensity (fun _ ↦ (1 / 2 : ℝ)) =
      -((2 : ℝ) ^ (-(j : ℤ))) ^ 2 + 4 * ((2 : ℝ) ^ (-(j : ℤ))) ^ 4 := by
  let u₀ : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ); let r : ℝ := (2 : ℝ) ^ (-(j : ℤ))
  have hjB : (4 : ℝ) * r < (1 / 2 : ℝ) := by linarith [two_zpow_neg_le_16 hj]
  rw [estBn_interior_eq_integral cubicBSpline_h1 cubicBSpline_h3 isCopulaDensity_quadCopula
    hX_meas hF_meas hU_law hn j hjB (mem_interiorCube.mpr fun _ ↦ ⟨le_rfl, by norm_num⟩)]
  let y : ℝ := (2 : ℝ) ^ j * (1 / 2 : ℝ)
  let k : ℝ → ℝ := fun t ↦ waveletKernelZ cubicBSpline (y + t) y
  have hk_supp (t : ℝ) (ht : t ∉ Icc (-4 : ℝ) 4) : k t = 0 :=
    waveletKernelZ_eq_zero_of_abs_sub_gt cubicBSpline_h1.support <| by
      rw [add_sub_cancel_left]; norm_cast; exact not_le.mp fun h ↦ ht (abs_le.mp h)
  have hk_m0 : ∫ t : ℝ, k t * t ^ 0 = 1 := by
    simpa only [pow_zero, mul_one] using (integral_add_left_eq_self (μ := volume)
      (fun x ↦ waveletKernelZ cubicBSpline x y) y).trans
      ((WaveletH3_def cubicBSpline).mp cubicBSpline_h3 y)
  have hk_m2 : ∫ t : ℝ, k t * t ^ 2 = (2 / 3 : ℝ) := by
    simpa only [add_sub_cancel_left] using (integral_add_left_eq_self (μ := volume)
      (fun x ↦ waveletKernelZ cubicBSpline x y * (x - y) ^ 2) y).trans
      (cubicBSpline_second_moment_eq y)
  let g2 (p0 p1 : ℕ) (h : Fin 2 → ℝ) := (k (h 0) * h 0 ^ p0) * (k (h 1) * h 1 ^ p1)
  have heq_integrand (h : Fin 2 → ℝ) : tensorKernelZ 2 cubicBSpline
      (fun m ↦ (2 : ℝ) ^ j * u₀ m + h m) (fun m ↦ (2 : ℝ) ^ j * u₀ m) *
      (quadCopulaDensity (u₀ + r • h) - quadCopulaDensity u₀) = (-(3 / 4 : ℝ) * r ^ 2) *
      g2 2 0 h + (-(3 / 4 : ℝ) * r ^ 2) * g2 0 2 h + (9 * r ^ 4) * g2 2 2 h := by
    by_cases hh : ∀ m : Fin 2, h m ∈ Icc (-4 : ℝ) 4
    · have hur : u₀ + r • h ∈ unitOpenCube 2 := mem_unitOpenCube.mpr fun m ↦ by
        simp only [u₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact ⟨by nlinarith [(hh m).1, (hh m).2, show 0 < r by positivity],
          by nlinarith [(hh m).1, (hh m).2, show 0 < r by positivity]⟩
      rw [quadCopulaDensity_eq_of_mem_unitOpenCube hur, quadCopulaDensity_eq_of_mem_unitOpenCube
        (mem_unitOpenCube.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩), quadCopulaFun_apply,
        quadCopulaFun_apply, tensorKernelZ_apply, Fin.prod_univ_two]
      simp only [u₀, y, k, g2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · obtain ⟨m, hm⟩ := not_forall.mp hh; have hk0 : k (h m) = 0 := hk_supp (h m) hm
      rw [tensorKernelZ_apply, Finset.prod_eq_zero (Finset.mem_univ m) (by simpa only [u₀, y, k]
        using hk0), zero_mul]; dsimp only [g2]
      rcases (show m = 0 ∨ m = 1 from by fin_cases m <;> [left; right] <;> rfl) with
        rfl | rfl <;> · rw [hk0]; ring
  have hiu (p : ℕ) : Integrable (fun t ↦ k t * t ^ p) :=
    Continuous.integrable_of_hasCompactSupport (((continuous_waveletKernelZ_fst
      cubicBSpline_h1.continuous cubicBSpline_h1.support y).comp
        (continuous_const.add continuous_id)).mul (continuous_pow p))
      (.of_support_subset_isCompact isCompact_Icc fun t ht ↦ by_contra fun hnt ↦
        ht (mul_eq_zero_of_left (hk_supp t hnt) _))
  have hterm (p0 p1 : ℕ) : Integrable (g2 p0 p1) ∧
      ∫ h : Fin 2 → ℝ, g2 p0 p1 h = (∫ t : ℝ, k t * t ^ p0) * (∫ t : ℝ, k t * t ^ p1) :=
    have hprod : g2 p0 p1 = fun h ↦
        ∏ m : Fin 2, ![fun t ↦ k t * t ^ p0, fun t ↦ k t * t ^ p1] m (h m) :=
      funext fun _ ↦ by dsimp only [g2]; rw [Fin.prod_univ_two]; rfl
    ⟨hprod ▸ Integrable.fin_nat_prod (μ := fun _ : Fin 2 ↦ (volume : Measure ℝ))
      fun m ↦ by fin_cases m <;> exact hiu _,
      by rw [hprod, integral_fin_nat_prod_volume_eq_prod, Fin.prod_univ_two]; rfl⟩
  have ⟨hi0, he0⟩ := hterm 2 0; have ⟨hi1, he1⟩ := hterm 0 2; have ⟨hi2, he2⟩ := hterm 2 2
  have hi01 : Integrable (fun h ↦ -(3 / 4 : ℝ) * r ^ 2 * g2 2 0 h +
      -(3 / 4 : ℝ) * r ^ 2 * g2 0 2 h) := (hi0.const_mul _).add (hi1.const_mul _)
  rw [integral_congr_ae (Eventually.of_forall heq_integrand), integral_add hi01 (hi2.const_mul _),
    integral_add (hi0.const_mul _) (hi1.const_mul _)]
  simp only [integral_const_mul, he0, he1, he2, hk_m0, hk_m2]; dsimp only [r]; ring

/-- **Erratum 3 (Insufficient regularity without polynomial reproduction)**: `cubicBSpline` and
`quadCopula` satisfy all literal Theorem 1 hypotheses (`Condition1N cubicBSpline 4 3`,
`quadCopulaDensity ∈ B³_{∞,∞}((0, 1)²)`), yet the bias at `(1/2, 1/2)` is `-2^{-2j} + 4·2^{-4j}`,
refuting uniform `O(2^{-3j})` decay. -/
theorem exists_bias_violation_without_poly_reproduction :
    ∃ (φ : ℝ → ℝ) (B N : ℕ) (α : ℝ) (C : ProbabilityTheory.MultivariateCopula 2)
      (c : (Fin 2 → ℝ) → ℝ) (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (F : Fin 2 → ℝ → ℝ) (X : ℕ → Ω → Fin 2 → ℝ),
      WaveletH1 φ B ∧ WaveletH3 φ ∧ Condition1N φ B 3 ∧
        IsCopulaDensity 2 C c ∧ ContinuousOn c (unitOpenCube 2) ∧ InBesovInfInf 2 N α c ∧
        (∀ i, Measurable (X i)) ∧ iIndepFun X μ ∧ (∀ i, μ.map (X i) = μ.map (X 0)) ∧
        (∀ m, Measurable (F m)) ∧ (μ.map (fun ω m ↦ F m (X 0 ω m)) = C.measure) ∧
        (∀ j n : ℕ, 4 ≤ j → 1 ≤ n →
          estBn μ 2 φ j n F X c (fun _ ↦ (1 / 2 : ℝ)) =
            -((2 : ℝ) ^ (-(j : ℤ))) ^ 2 + 4 * ((2 : ℝ) ^ (-(j : ℤ))) ^ 4) ∧
        (∀ j n : ℕ, 4 ≤ j → 1 ≤ n →
          (3 / 4 : ℝ) * (2 : ℝ) ^ (-2 * (j : ℝ)) ≤
            |estBn μ 2 φ j n F X c (fun _ ↦ (1 / 2 : ℝ))|) ∧
        (∀ j : ℕ → ℕ, Tendsto j atTop atTop →
          ¬ ∃ A : ℝ, ∀ᶠ n in atTop,
            sSup ((fun u ↦ |estBn μ 2 φ (j n) n F X c u|) '' unitOpenCube 2) ≤
              A * (2 : ℝ) ^ (-((N : ℝ) + α) * (j n : ℝ))) := by
  let Ω := ℕ → Fin 2 → ℝ; let μ : Measure Ω := Measure.infinitePi fun _ ↦ quadCopula.measure
  let X : ℕ → Ω → Fin 2 → ℝ := fun i ω ↦ ω i
  let F : Fin 2 → ℝ → ℝ := fun m t ↦ cdf (μ.map (fun ω' ↦ X 0 ω' m)) t
  obtain ⟨hX_meas, hX_indep, hX_ident, hF_meas, hU_law⟩ := copula_iid_setup quadCopula
  have hbesov := quadCopulaDensity_inBesovInfInf 2 zero_lt_one le_rfl
  have hlow (j n : ℕ) (hj : 4 ≤ j) (hn : 1 ≤ n) : (3 / 4 : ℝ) * (2 : ℝ) ^ (-2 * (j : ℝ)) ≤
      |estBn μ 2 cubicBSpline j n F X quadCopulaDensity (fun _ ↦ (1 / 2 : ℝ))| := by
    rw [estBn_quadCopula_half_eq hX_meas hF_meas hU_law hj hn]; let r : ℝ := (2 : ℝ) ^ (-(j : ℤ))
    have h4r : 4 * r ^ 2 ≤ 1 / 4 := by
      have := two_zpow_neg_le_16 hj; nlinarith [show 0 < r by positivity]
    have hsq : r ^ 2 = (2 : ℝ) ^ (-2 * (j : ℝ)) := by
      dsimp only [r]; rw [← rpow_intCast, ← rpow_natCast _ 2, ← rpow_mul zero_le_two]
      congr 1; push_cast; ring
    rw [abs_of_nonpos (by nlinarith [sq_nonneg r]), neg_add, neg_neg, hsq]
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-2 * (j : ℝ)) by positivity]
  refine ⟨cubicBSpline, 4, 2, 1, quadCopula, quadCopulaDensity, Ω, inferInstance, μ,
    inferInstance, F, X, cubicBSpline_h1, cubicBSpline_h3, cubicBSpline_cond3,
    isCopulaDensity_quadCopula, (show Continuous quadCopulaDensity by
      rw [quadCopulaDensity_def]; exact continuous_const.max
        (by rw [quadCopulaFun_def]; continuity)).continuousOn,
    hbesov, hX_meas, hX_indep, hX_ident, hF_meas, hU_law 0,
    fun _ _ hj hn ↦ estBn_quadCopula_half_eq hX_meas hF_meas hU_law hj hn,
    hlow, fun j hj_lim ⟨A, hA⟩ ↦ ?_⟩
  obtain ⟨n, ⟨hn1, hj4⟩, hsup_le, hrhs_lt⟩ := ((eventually_ge_atTop 1).and
    (hj_lim.eventually (eventually_ge_atTop 4))).and (hA.and ((tendsto_mul_two_rpow_neg
      hj_lim le_rfl A).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 3 / 4)))) |>.exists
  have hlt := mul_lt_mul_of_pos_right hrhs_lt (rpow_pos_of_pos zero_lt_two (-2 * (j n : ℝ)))
  rw [mul_assoc, ← rpow_add zero_lt_two, show -((1 : ℕ) : ℝ) * (j n : ℝ) + -2 * (j n : ℝ) =
    -(((2 : ℕ) : ℝ) + 1) * (j n : ℝ) by push_cast; ring] at hlt
  exact hlt.not_ge ((hlow (j n) n hj4 hn1).trans ((le_csSup (bddAbove_abs_estBn cubicBSpline_h1
    isCopulaDensity_quadCopula hbesov.bounded hX_meas hF_meas hU_law (j n) hn1)
    ⟨_, mem_unitOpenCube.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩, rfl⟩).trans hsup_le))

/-! ### 5. Erratum 4: Counterexamples to the Disjoint Empirical-Process Proposition -/

private abbrev err4P : Measure ℝ := unitUniformMeasure
private abbrev err4μ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ err4P
private abbrev err4X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
private abbrev err4k (p n : ℕ) : ℕ := (n + 2) ^ p
private abbrev err4a (c₀ : ℝ) (p n : ℕ) : ℝ := (c₀ * ((n : ℝ) + 2) ^ p)⁻¹
private abbrev err4g (p : ℕ) (q : ℕ → ℝ) (sgn : ℝ) (n : ℕ) (i : Fin (err4k p n)) (s : ℝ) :
    ℝ := sgn * (Ico ((i : ℝ) * q n) (((i : ℝ) + 1) * q n)).indicator (1 : ℝ → ℝ) s
private abbrev err4q (p d n : ℕ) : ℝ := ((n : ℝ) + 1) ^ d * err4a 8 p n ^ 2

private lemma err4X_meas (i : ℕ) : Measurable (err4X i) := measurable_pi_apply i
private lemma err4X_indep : iIndepFun err4X err4μ := iIndepFun_infinitePi fun _ ↦ measurable_id
private lemma err4X_law (i : ℕ) : err4μ.map (err4X i) = err4P :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ err4P) i).map_eq

private abbrev err4DisjointProps (p : ℕ) (c₀ : ℝ) (q : ℕ → ℝ) (sgn : ℝ) : Prop :=
  (∀ n, 0 < err4a c₀ p n) ∧ Tendsto (err4a c₀ p) atTop (𝓝 0) ∧
    (∀ n i, Measurable (err4g p q sgn n i)) ∧ (∀ n (i j : Fin (err4k p n)), i ≠ j →
      err4P {s | err4g p q sgn n i s ≠ 0 ∧ err4g p q sgn n j s ≠ 0} = 0) ∧
    (∀ n, ∑ i : Fin (err4k p n), err4P.real {s | err4g p q sgn n i s ≠ 0} ≤ 1 / 2) ∧
    (∃ r > 0, Tendsto (fun n ↦ err4a c₀ p n * (err4k p n : ℝ)) atTop (𝓝 r)) ∧
    (∃ B > 0, ∀ᶠ n in atTop, ∀ i : Fin (err4k p n), ∀ s, |err4g p q sgn n i s| ≤ B)

private lemma disjoint_Ico_witness_setup (c₀ : ℝ) (hc₀ : 1 ≤ c₀) (p : ℕ) (hp : 1 ≤ p)
    (q : ℕ → ℝ) (hq_pos : ∀ n, 0 < q n) (hkq_half : ∀ n, (err4k p n : ℝ) * q n ≤ 1 / 2)
    (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
    err4DisjointProps p c₀ q sgn ∧ (∀ n i, ∫ s, err4g p q sgn n i s ∂err4P = sgn * q n) ∧
      (∀ n i, Var[err4g p q sgn n i; err4P] = q n * (1 - q n)) := by
  have ⟨hsgn_sq, hsgn_ne, habs_sgn⟩ : sgn ^ 2 = 1 ∧ sgn ≠ 0 ∧ |sgn| = 1 := by
    rcases hsgn with rfl | rfl <;> norm_num
  let I n (i : Fin (err4k p n)) := Ico ((i : ℝ) * q n) (((i : ℝ) + 1) * q n)
  have hg_meas n i : Measurable (err4g p q sgn n i) :=
    measurable_const.mul (measurable_one.indicator measurableSet_Ico)
  have hg_ne n i s : err4g p q sgn n i s ≠ 0 ↔ s ∈ I n i := by
    dsimp only [err4g]; by_cases hs : s ∈ I n i
    · rw [indicator_of_mem hs, Pi.one_apply, mul_one]; exact iff_of_true hsgn_ne hs
    · rw [indicator_of_notMem hs, mul_zero]; exact iff_of_false (not_not.mpr rfl) hs
  have hP_I (n : ℕ) (i : Fin (err4k p n)) : err4P.real (I n i) = q n := by
    have hsub : I n i ⊆ Icc (0 : ℝ) 1 := fun s hs ↦
      ⟨hs.1.trans' (mul_nonneg (Nat.cast_nonneg _) (hq_pos n).le),
      hs.2.le.trans <| (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt i.isLt)
        (hq_pos n).le).trans ((hkq_half n).trans (by norm_num))⟩
    dsimp only [err4P]; rw [measureReal_def, unitUniformMeasure_def, Measure.restrict_apply
      measurableSet_Ico, inter_eq_left.mpr hsub, Real.volume_Ico,
      ENNReal.toReal_ofReal (by nlinarith [(hq_pos n).le])]; ring
  have hint_g n i : ∫ s, err4g p q sgn n i s ∂err4P = sgn * q n := by
    dsimp only [err4g]; rw [integral_const_mul, integral_indicator_one measurableSet_Ico, hP_I]
  have hg_bd n i s : |err4g p q sgn n i s| ≤ 1 := by
    dsimp only [err4g]; rw [abs_mul, habs_sgn, one_mul, indicator_apply]; split_ifs <;> norm_num
  refine ⟨⟨fun _ ↦ inv_pos.mpr (by positivity), tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
    (fun n : ℕ ↦ (by linarith : (n : ℝ) ≤ n + 2).trans ((le_self_pow₀ (by
      linarith [Nat.cast_nonneg (α := ℝ) n]) (by omega)).trans (le_mul_of_one_le_left
        (by positivity) hc₀))) tendsto_natCast_atTop_atTop), hg_meas, fun n i j hij ↦ by
      have hm {a b : ℕ} (h : a < b) : ((a : ℝ) + 1) * q n ≤ b * q n :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h) (hq_pos n).le
      rw [show {s | err4g p q sgn n i s ≠ 0 ∧ err4g p q sgn n j s ≠ 0} = ∅ from
        eq_empty_iff_forall_notMem.mpr fun s ⟨h1, h2⟩ ↦ by
          have hsi := (hg_ne n i s).mp h1; have hsj := (hg_ne n j s).mp h2
          rcases lt_or_gt_of_ne (Fin.val_injective.ne hij) with hlt | hlt <;>
            linarith [hm hlt, hsi.1, hsi.2, hsj.1, hsj.2], measure_empty],
    fun n ↦ by
      rw [Finset.sum_congr rfl fun i _ ↦ (congrArg err4P.real (ext (hg_ne n i))).trans
        (hP_I n i), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact hkq_half n,
    ⟨c₀⁻¹, inv_pos.mpr (by linarith), tendsto_const_nhds.congr fun n ↦ by
      dsimp only [err4a, err4k]; push_cast; field_simp [(by positivity : (n : ℝ) + 2 ≠ 0)]⟩,
    ⟨1, zero_lt_one, Eventually.of_forall hg_bd⟩⟩, hint_g, fun n i ↦ ?_⟩
  rw [variance_eq_sub (memLp_of_bounded (a := -1) (b := 1) (Eventually.of_forall fun s ↦
      abs_le.mp (hg_bd n i s)) (hg_meas n i).aestronglyMeasurable 2),
    show (err4g p q sgn n i) ^ 2 = (I n i).indicator (1 : ℝ → ℝ) from funext fun s ↦ by
      dsimp only [Pi.pow_apply, err4g]; rw [mul_pow, hsgn_sq, one_mul, indicator_apply]
      split_ifs <;> norm_num,
    integral_indicator_one measurableSet_Ico, hP_I n i, hint_g n i, mul_pow, hsgn_sq]; ring

private lemma err4_bc_common (p d : ℕ) (hd : d ≤ 1) (hp : 3 + d ≤ p) (s : ℕ → ℝ)
    (hs : ∀ᶠ n : ℕ in atTop, (n : ℝ) / 2 * err4a 8 p n ^ 2 ≤ s n * err4q p d n ∧
      s n * err4q p d n ≤ 2 * (n : ℝ) * err4a 8 p n ^ 2) :
    err4DisjointProps p 8 (err4q p d) 1 ∧ (∃ μ₁ μ₂ : ℝ, ∀ᶠ n in atTop, ∀ i : Fin (err4k p n),
      err4a 8 p n * μ₁ ≤ ∫ t, err4g p (err4q p d) 1 n i t ∂err4P ∧
        ∫ t, err4g p (err4q p d) 1 n i t ∂err4P ≤ err4a 8 p n * μ₂) ∧
      (∃ σ₁ σ₂ : ℝ, 0 < σ₁ ∧ σ₁ < σ₂ ∧ ∀ᶠ n in atTop, ∀ i : Fin (err4k p n),
        σ₁ * Real.sqrt (n : ℝ) * err4a 8 p n ≤ Real.sqrt (s n * Var[err4g p (err4q p d) 1 n i;
            err4P]) ∧ Real.sqrt (s n * Var[err4g p (err4q p d) 1 n i; err4P]) ≤
          σ₂ * Real.sqrt (n : ℝ) * err4a 8 p n) ∧
      (∀ den : (∀ n, Fin (err4k p n) → ℝ), (∀ n i, 0 ≤ den n i) → ¬ (∀ᵐ ω ∂err4μ, ∀ ε : ℝ,
        0 < ε → ε < 1 → ∀ᶠ n in atTop, ∃ i : Fin (err4k p n), 1 - ε ≤ (∑ l : Fin n,
          err4g p (err4q p d) 1 n i (err4X l ω) - (n : ℝ) * ∫ t, err4g p (err4q p d) 1 n i t
            ∂err4P) / den n i)) := by
  have hq_pos (n : ℕ) : 0 < err4q p d n := by positivity
  have hq_le_a (n : ℕ) : err4q p d n ≤ err4a 8 p n := by
    dsimp only [err4q, err4a]; rw [sq, ← mul_assoc]
    refine mul_le_of_le_one_left (by positivity) ((mul_inv_le_iff₀ (by positivity)).mpr ?_)
    rw [one_mul]; exact ((pow_le_pow_left₀ (by positivity) (by linarith) d).trans
      (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by omega))).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hle (n : ℕ) : (n : ℝ) * (err4k p n : ℝ) * err4q p d n ≤ 1 / (64 * ((n : ℝ) + 2) ^ 2) := by
    rw [show (n : ℝ) * (err4k p n : ℝ) * err4q p d n =
        (n : ℝ) * ((n : ℝ) + 1) ^ d / (64 * ((n : ℝ) + 2) ^ p) by
      dsimp only [err4q, err4a, err4k]; push_cast
      field_simp [(by positivity : (n : ℝ) + 2 ≠ 0)]; ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    calc (n : ℝ) * ((n : ℝ) + 1) ^ d * (64 * ((n : ℝ) + 2) ^ 2)
      _ ≤ ((n : ℝ) + 2) * ((n : ℝ) + 2) ^ d * (64 * ((n : ℝ) + 2) ^ 2) := by
          gcongr <;> linarith [Nat.cast_nonneg (α := ℝ) n]
      _ = 64 * ((n : ℝ) + 2) ^ (d + 1 + 2) := by ring
      _ ≤ 1 * (64 * ((n : ℝ) + 2) ^ p) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (a := (n : ℝ) + 2)
            (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by omega)) (by norm_num)
  have hkq_half (n : ℕ) : (err4k p n : ℝ) * err4q p d n ≤ 1 / 2 :=
    ((mul_le_mul_of_nonneg_left (hq_le_a n) (Nat.cast_nonneg _)).trans_eq (by
      dsimp only [err4k, err4a]; push_cast; field_simp [(by positivity : (n : ℝ) + 2 ≠ 0)] :
        (err4k p n : ℝ) * err4a 8 p n = 1 / 8)).trans (by norm_num)
  obtain ⟨hprops, hint_g, hvar_g⟩ := disjoint_Ico_witness_setup 8 (by norm_num) p (by omega)
    (err4q p d) hq_pos hkq_half 1 (Or.inl rfl)
  refine ⟨hprops, ⟨0, 1, Eventually.of_forall fun n i ↦ by
      rw [hint_g n i, mul_zero, mul_one, one_mul]; exact ⟨(hq_pos n).le, hq_le_a n⟩⟩,
    ⟨1 / 2, 2, by norm_num, by norm_num, hs.mono fun n ⟨hlo, hhi⟩ i ↦ by
      have hq : err4q p d n ≤ 1 / 2 := (le_mul_of_one_le_left (hq_pos n).le
        (by exact_mod_cast Nat.one_le_pow p (n + 2) (by omega))).trans (hkq_half n)
      rw [hvar_g n i]
      refine ⟨(Real.sqrt_sq (by positivity)).symm.trans_le (Real.sqrt_le_sqrt ?_),
        (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by positivity))⟩ <;>
      · rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        nlinarith [hq_pos n, show (0 : ℝ) ≤ (n : ℝ) / 2 * err4a 8 p n ^ 2 by positivity]⟩,
    fun den hden hconc ↦ ?_⟩
  let I n (i : Fin (err4k p n)) := Ico ((i : ℝ) * err4q p d n) (((i : ℝ) + 1) * err4q p d n)
  let E n : Set (ℕ → ℝ) := ⋃ l : Fin n, ⋃ i : Fin (err4k p n), (err4X l) ⁻¹' I n i
  have hE_le (n : ℕ) : err4μ.real (E n) ≤ (n : ℝ) * (err4k p n : ℝ) * err4q p d n := by
    refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun l _ ↦
      (measureReal_iUnion_fintype_le _).trans_eq
        (Finset.sum_congr rfl (g := fun _ ↦ err4q p d n) fun i _ ↦ ?_)).trans_eq ?_)
    · rw [← map_measureReal_apply (err4X_meas l) measurableSet_Ico, err4X_law]
      simpa only [err4g, integral_const_mul, one_mul, integral_indicator_one measurableSet_Ico]
        using hint_g n i
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hbc : ∀ᵐ ω ∂err4μ, ω ∉ limsup E atTop := ae_iff.mpr <| by
    simpa only [not_not, ofPred_mem_eq] using measure_limsup_eq_zero_of_summable_measureReal <|
      Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun n ↦ (hE_le n).trans (hle n))
        ((((summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)).mul_left
          (64 : ℝ)⁻¹).congr fun n ↦ by push_cast; field_simp)
  refine ((hbc.and hconc).mono fun ω ⟨hω, hω_ge⟩ ↦ ?_).exists.elim fun _ h ↦ h
  obtain ⟨N, hN⟩ := by
    simpa only [limsup_eq_iInf_iSup_of_nat, iInf_eq_iInter, iSup_eq_iUnion, mem_iInter,
      mem_iUnion, mem_preimage, E, not_forall, not_exists, exists_prop] using hω
  obtain ⟨n, hnN, i, hi_ge⟩ :=
    ((eventually_ge_atTop N).and (hω_ge (1 / 2) (by norm_num) (by norm_num))).exists
  rw [Finset.sum_eq_zero fun l _ ↦ by
      dsimp only [err4g]; rw [indicator_of_notMem (fun h ↦ hN n ⟨hnN, l, i, h⟩) _, mul_zero],
    hint_g n i, one_mul] at hi_ge
  linarith [div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (mul_nonneg (Nat.cast_nonneg n) (hq_pos n).le)) (hden n i)]

/-- **Erratum 4a (Missing rate conditions)**: even with `Var[g] ≍ a n`, omitting the rate
conditions allows `n * a n ≤ 1 / 4`, bounding the normalized deviation below `1 / 4 < 1 / 2`. -/
theorem not_appendixA_prop2_without_rate_conds :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (μ : Measure (ℕ → ℝ))
      (_ : IsProbabilityMeasure μ) (X : ℕ → (ℕ → ℝ) → ℝ) (a : ℕ → ℝ) (k : ℕ → ℕ)
      (g : ∀ n, Fin (k n) → ℝ → ℝ), (∀ i, Measurable (X i)) ∧ iIndepFun X μ ∧
        (∀ i, μ.map (X i) = P) ∧ (∀ n, 0 < a n) ∧ Tendsto a atTop (𝓝 0) ∧
        (∀ n i, Measurable (g n i)) ∧ (∀ n (i j : Fin (k n)), i ≠ j →
          P {s | g n i s ≠ 0 ∧ g n j s ≠ 0} = 0) ∧
        (∀ n, ∑ i : Fin (k n), P.real {s | g n i s ≠ 0} ≤ 1 / 2) ∧
        (∃ r > 0, Tendsto (fun n ↦ a n * (k n : ℝ)) atTop (𝓝 r)) ∧
        (∃ μ₁ μ₂ : ℝ, ∀ᶠ n in atTop, ∀ i : Fin (k n),
          a n * μ₁ ≤ ∫ s, g n i s ∂P ∧ ∫ s, g n i s ∂P ≤ a n * μ₂) ∧
        (∃ σ₁ σ₂ : ℝ, 0 < σ₁ ∧ σ₁ < σ₂ ∧ ∀ᶠ n in atTop, ∀ i : Fin (k n),
          a n * σ₁ ^ 2 ≤ Var[g n i; P] ∧ Var[g n i; P] ≤ a n * σ₂ ^ 2) ∧
        (∃ B > 0, ∀ᶠ n in atTop, ∀ i : Fin (k n), ∀ s, |g n i s| ≤ B) ∧
        ¬ (∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ n in atTop, ∃ i : Fin (k n),
          1 - ε ≤ (∑ l : Fin n, g n i (X l ω) - (n : ℝ) * ∫ s, g n i s ∂P) /
            Real.sqrt ((n : ℝ) * Var[g n i; P] * (2 * |Real.log (a n)|))) := by
  let q : ℕ → ℝ := fun n ↦ err4a 4 2 n / 2
  have ha_pos (n : ℕ) : 0 < err4a 4 2 n := inv_pos.mpr (by positivity)
  have hkq_half (n : ℕ) : (err4k 2 n : ℝ) * q n ≤ 1 / 2 := by
    dsimp only [q, err4a, err4k]; push_cast; field_simp [(by positivity : (n : ℝ) + 2 ≠ 0)]
    norm_num
  obtain ⟨⟨_, ha_lim, hg_meas, hdisj, hprob, hr, hbdd⟩, hint_g, hvar_g⟩ :=
    disjoint_Ico_witness_setup 4 (by norm_num) 2 (by omega) q (fun n ↦ half_pos (ha_pos n))
      hkq_half (-1) (Or.inr rfl)
  have ha_le16 (n) : err4a 4 2 n ≤ 1 / 16 := (inv_le_iff_one_le_mul₀ (by positivity)).mpr
    (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  refine ⟨err4P, inferInstance, err4μ, inferInstance, err4X, err4a 4 2, err4k 2, err4g 2 q (-1),
    err4X_meas, err4X_indep, err4X_law, ha_pos, ha_lim, hg_meas, hdisj, hprob, hr,
    ⟨-1, 0, Eventually.of_forall fun n i ↦ by
      rw [hint_g n i]; dsimp only [q]; exact ⟨by linarith [ha_pos n], by linarith [ha_pos n]⟩⟩,
    ⟨1 / 2, 1, by norm_num, by norm_num, Eventually.of_forall fun n i ↦ by
      rw [hvar_g n i]; dsimp only [q]
      exact ⟨by nlinarith [ha_pos n, ha_le16 n], by nlinarith [ha_pos n]⟩⟩, hbdd, fun hconc ↦ ?_⟩
  obtain ⟨ω, hω⟩ := hconc.exists; obtain ⟨n, hn1, i, hi⟩ := ((eventually_ge_atTop 1).and
    (hω (1 / 2) (by norm_num) (by norm_num))).exists
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hnum_le : ∑ l : Fin n, err4g 2 q (-1) n i (err4X l ω) -
      (n : ℝ) * ∫ s, err4g 2 q (-1) n i s ∂err4P ≤ (n : ℝ) * err4a 4 2 n / 2 := by
    have hs0 : ∑ l : Fin n, err4g 2 q (-1) n i (err4X l ω) ≤ 0 := Finset.sum_nonpos fun _ _ ↦
      mul_nonpos_of_nonpos_of_nonneg (by norm_num) (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    rw [hint_g n i]; dsimp only [q]; linarith
  have hlog_ge : (2 : ℝ) ≤ |Real.log (err4a 4 2 n)| := le_abs.mpr <| Or.inr <| le_neg.mp <|
    (Real.log_le_iff_le_exp (ha_pos n)).mpr <| (ha_le16 n).trans <| by
      rw [Real.exp_neg, show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add, inv_eq_one_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      nlinarith [Real.exp_pos 1, Real.exp_one_lt_d9]
  have hna_pos : 0 < (n : ℝ) * err4a 4 2 n := mul_pos hn_pos (ha_pos n)
  have hna_le : (n : ℝ) * err4a 4 2 n ≤ 1 / 4 :=
    (mul_inv_le_iff₀ (by positivity)).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  have hden_ge : Real.sqrt ((n : ℝ) * err4a 4 2 n) ≤ Real.sqrt ((n : ℝ) *
      Var[err4g 2 q (-1) n i; err4P] * (2 * |Real.log (err4a 4 2 n)|)) := Real.sqrt_le_sqrt <| by
    have hv : err4a 4 2 n / 4 ≤ Var[err4g 2 q (-1) n i; err4P] := by
      rw [hvar_g n i]; dsimp only [q]; nlinarith [ha_pos n, ha_le16 n]
    nlinarith [mul_nonneg hn_pos.le (variance_nonneg (err4g 2 q (-1) n i) err4P)]
  nlinarith [hden_ge, Real.sqrt_pos.mpr hna_pos, Real.sq_sqrt hna_pos.le,
    (le_div_iff₀ (lt_of_lt_of_le (Real.sqrt_pos.mpr hna_pos) hden_ge)).mp hi]

/-- **Erratum 4b (Literal variance scaling `σ₁ √n a_n ≤ √Var[g] ≤ σ₂ √n a_n`)**: under the
literal variance hypothesis, Borel–Cantelli forces all `g n i (X l ω)` to vanish eventually almost
surely, refuting the lower bound at `ε = 1 / 2`. -/
theorem not_appendixA_prop2_literal_var_scaling :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (μ : Measure (ℕ → ℝ))
      (_ : IsProbabilityMeasure μ) (X : ℕ → (ℕ → ℝ) → ℝ) (a : ℕ → ℝ) (k : ℕ → ℕ)
      (g : ∀ n, Fin (k n) → ℝ → ℝ), (∀ i, Measurable (X i)) ∧ iIndepFun X μ ∧
        (∀ i, μ.map (X i) = P) ∧ (∀ n, 0 < a n) ∧ Tendsto a atTop (𝓝 0) ∧
        (∀ n i, Measurable (g n i)) ∧ (∀ n (i j : Fin (k n)), i ≠ j →
          P {s | g n i s ≠ 0 ∧ g n j s ≠ 0} = 0) ∧
        (∀ n, ∑ i : Fin (k n), P.real {s | g n i s ≠ 0} ≤ 1 / 2) ∧
        (∃ r > 0, Tendsto (fun n ↦ a n * (k n : ℝ)) atTop (𝓝 r)) ∧
        (∃ μ₁ μ₂ : ℝ, ∀ᶠ n in atTop, ∀ i : Fin (k n),
          a n * μ₁ ≤ ∫ s, g n i s ∂P ∧ ∫ s, g n i s ∂P ≤ a n * μ₂) ∧
        (∃ σ₁ σ₂ : ℝ, 0 < σ₁ ∧ σ₁ < σ₂ ∧ ∀ᶠ n in atTop, ∀ i : Fin (k n),
          σ₁ * Real.sqrt (n : ℝ) * a n ≤ Real.sqrt Var[g n i; P] ∧
            Real.sqrt Var[g n i; P] ≤ σ₂ * Real.sqrt (n : ℝ) * a n) ∧
        (∃ B > 0, ∀ᶠ n in atTop, ∀ i : Fin (k n), ∀ s, |g n i s| ≤ B) ∧
        ¬ (∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ n in atTop, ∃ i : Fin (k n),
          1 - ε ≤ (∑ l : Fin n, g n i (X l ω) - (n : ℝ) * ∫ s, g n i s ∂P) /
            Real.sqrt ((n : ℝ) * Var[g n i; P] * (2 * |Real.log (a n)|))) := by
  obtain ⟨⟨ha0, haL, hgm, hdj, hpr, hr, hbd⟩, hmu, ⟨σ₁, σ₂, hσ1, hσ2, hσ⟩, href⟩ :=
    err4_bc_common 4 1 le_rfl le_rfl (fun _ ↦ 1) ((eventually_ge_atTop 1).mono fun (n : ℕ) hn ↦ by
      have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; dsimp only [err4q]; rw [pow_one, one_mul]
      constructor <;> nlinarith [sq_nonneg (err4a 8 4 n)])
  exact ⟨err4P, inferInstance, err4μ, inferInstance, err4X, err4a 8 4, err4k 4,
    err4g 4 (err4q 4 1) 1, err4X_meas, err4X_indep, err4X_law, ha0, haL, hgm, hdj, hpr, hr, hmu,
    ⟨σ₁, σ₂, hσ1, hσ2, by simpa only [one_mul] using hσ⟩, hbd, href _ fun _ _ ↦ by positivity⟩

/-- **Erratum 4c (Variance scaling with `√(n * Var[g])`)**: even interpreting `σ̄(g)` as
`√(n * Var[g; P])`, choosing `a n = (8 (n + 2)³)⁻¹`, `k n = (n + 2)³`, and `q n = a_n²`
triggers Borel–Cantelli and refutes both normalized conclusions at `ε = 1 / 2`. -/
theorem not_appendixA_prop2_sqrt_n_var_scaling :
    ∃ (P : Measure ℝ) (_ : IsProbabilityMeasure P) (μ : Measure (ℕ → ℝ))
      (_ : IsProbabilityMeasure μ) (X : ℕ → (ℕ → ℝ) → ℝ) (a : ℕ → ℝ) (k : ℕ → ℕ)
      (g : ∀ n, Fin (k n) → ℝ → ℝ), (∀ i, Measurable (X i)) ∧ iIndepFun X μ ∧
        (∀ i, μ.map (X i) = P) ∧ (∀ n, 0 < a n) ∧ Tendsto a atTop (𝓝 0) ∧
        (∀ n i, Measurable (g n i)) ∧ (∀ n (i j : Fin (k n)), i ≠ j →
          P {s | g n i s ≠ 0 ∧ g n j s ≠ 0} = 0) ∧
        (∀ n, ∑ i : Fin (k n), P.real {s | g n i s ≠ 0} ≤ 1 / 2) ∧
        (∃ r > 0, Tendsto (fun n ↦ a n * (k n : ℝ)) atTop (𝓝 r)) ∧
        (∃ μ₁ μ₂ : ℝ, ∀ᶠ n in atTop, ∀ i : Fin (k n),
          a n * μ₁ ≤ ∫ s, g n i s ∂P ∧ ∫ s, g n i s ∂P ≤ a n * μ₂) ∧
        (∃ σ₁ σ₂ : ℝ, 0 < σ₁ ∧ σ₁ < σ₂ ∧ ∀ᶠ n in atTop, ∀ i : Fin (k n),
          σ₁ * Real.sqrt (n : ℝ) * a n ≤ Real.sqrt ((n : ℝ) * Var[g n i; P]) ∧
            Real.sqrt ((n : ℝ) * Var[g n i; P]) ≤ σ₂ * Real.sqrt (n : ℝ) * a n) ∧
        (∃ B > 0, ∀ᶠ n in atTop, ∀ i : Fin (k n), ∀ s, |g n i s| ≤ B) ∧
        ¬ (∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ n in atTop, ∃ i : Fin (k n),
          1 - ε ≤ (∑ l : Fin n, g n i (X l ω) - (n : ℝ) * ∫ s, g n i s ∂P) /
            Real.sqrt ((n : ℝ) * Var[g n i; P] * (2 * |Real.log (a n)|))) ∧
        ¬ (∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ᶠ n in atTop, ∃ i : Fin (k n),
          1 - ε ≤ (∑ l : Fin n, g n i (X l ω) - (n : ℝ) * ∫ s, g n i s ∂P) /
            (Real.sqrt (n : ℝ) * Real.sqrt ((n : ℝ) * Var[g n i; P]) *
              Real.sqrt (2 * |Real.log (a n)|))) := by
  obtain ⟨⟨ha0, haL, hgm, hdj, hpr, hr, hbd⟩, hmu, hσ, href⟩ :=
    err4_bc_common 3 0 (by omega) le_rfl (fun n ↦ (n : ℝ)) (Eventually.of_forall fun n ↦ by
      dsimp only [err4q]; rw [pow_zero, one_mul]; constructor <;>
        nlinarith [sq_nonneg (err4a 8 3 n), Nat.cast_nonneg (α := ℝ) n])
  exact ⟨err4P, inferInstance, err4μ, inferInstance, err4X, err4a 8 3, err4k 3,
    err4g 3 (err4q 3 0) 1, err4X_meas, err4X_indep, err4X_law, ha0, haL, hgm, hdj, hpr, hr, hmu,
    hσ, hbd, href _ (fun _ _ ↦ by positivity), href _ (fun _ _ ↦ by positivity)⟩

end Papers.arxiv_2303_05627

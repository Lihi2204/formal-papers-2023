module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huajian Jiang, Xiaojun Cui, "Metric
   viscosity solutions and distance-like functions on the Wasserstein space", arXiv:2311.10618,
   https://arxiv.org/abs/2311.10618, DOI: https://doi.org/10.1016/j.difgeo.2026.102387. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
 -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2311_10618.MetricProperties
public import Papers.arxiv_2311_10618.WassersteinSolutions
public import TauCeti.MeasureTheory.OptimalTransport.DynamicPlan

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Geodesic.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Geodesic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Isometry
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Rearrangement
import TauCeti.Probability.Distributions.Dirac
import TauCeti.Probability.Quantile
import TauCeti.Topology.MetricSpace.GeodesicPath

/-!
# Wasserstein Examples, `(CS)` Counterexamples, and Non-Vacuity Witnesses

Wasserstein-space examples, counterexamples, and non-vacuity checks for Huajian Jiang and Xiaojun
Cui (`arXiv:2311.10618`), Sections 1, 3, and 4:
- `Example \ref{ex3}` (`ex3Seq`, `tendsto_ex3_sub_eq_zero`, `isDlCFunction_zero_wassersteinSpace`,
  `not_isDlGFunction_zero_wassersteinSpace`,
  `not_isMetricViscositySolutionOn_zero_wassersteinSpace`): a sequence of `dl_C`-generating
  distance functions converging pointwise to `0`, which is a `dl_C`-function in `P_2(ℝ)` that is
  neither a `dl_G`-function nor a metric viscosity solution.
- `Example \ref{Ex1}` (`satisfiesRelCompactCSCondition_of_mem_isRay`,
  `satisfiesCSCondition_of_mem_isRay`) and `Example \ref{ex111}`
  (`satisfiesRelCompactCSCondition_diracWasserstein`, `satisfiesCSCondition_diracWasserstein`):
  sequences on a ray and diverging Dirac measures satisfy `(CS)`.
- `Example \ref{ex5}` (`ex5Seq`, `ex5Geodesic`, `unique_isUnitSpeedGeodesic_ex5Seq`,
  `not_exists_tendsto_ex5Geodesic_one`, `not_satisfiesCSCondition_ex5Seq`): a diverging sequence in
  `P_p(ℝ)` (`1 < p < ∞`) failing `(CS)`.
- `Example L855–857` (`ex855Sets`, `ex856Sets_empty`, `repairedDiracLevelSets`,
  `satisfiesClosedSetCSCondition_repairedDiracLevelSets`): singleton sets from `Example \ref{ex5}`
  failing closed-set `(CS)`, empty spheres `K_0, K_1` at off-support `ω_0`, and the repaired
  nonempty compact Dirac spheres satisfying closed-set `(CS)`.
- Non-vacuity witnesses on `P_2(ℝ)` for `Theorem \ref{The1.2}`, `Theorem \ref{Pro111}`,
  `Weak KAM Property`, and `Proposition \ref{Pro4.8}`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2311_10618

open Filter MeasureTheory Set Topology
open TauCeti (WassersteinSpace geodesicPaths)
open scoped ENNReal NNReal

private abbrev pm {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] {p : ℝ≥0∞}
    (ν : WassersteinSpace p X) : Measure X :=
  ((ν : ProbabilityMeasure X) : Measure X)

private lemma pm_diracWasserstein (p : ℝ≥0∞) (x : ℝ) :
    pm (diracWasserstein p x) = Measure.dirac x :=
  coe_diracWasserstein p x

/-! ### Two-Point Measures on `ℝ` and Exact Quantile / Distance Formulas -/

section TwoPoint

private lemma isProbabilityMeasure_twoPointMeasure {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) (x y : ℝ) :
    IsProbabilityMeasure
      (ENNReal.ofReal (1 - w) • Measure.dirac x + ENNReal.ofReal w • Measure.dirac y) := ⟨by
  simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.2 hw.2) hw.1, sub_add_cancel, ENNReal.ofReal_one]⟩

/-- Two-point probability measure `(1 - w) δ_x + w δ_y` in `WassersteinSpace p ℝ`. -/
def twoPointWasserstein (p : ℝ≥0∞) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) (x y : ℝ) :
    WassersteinSpace p ℝ :=
  have hprob : IsProbabilityMeasure
      (ENNReal.ofReal (1 - w) • Measure.dirac x + ENNReal.ofReal w • Measure.dirac y) := ⟨by
    simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_add (sub_nonneg.2 hw.2) hw.1, sub_add_cancel, ENNReal.ofReal_one]⟩
  have hmom : TauCeti.HasFiniteMoment p
      (ENNReal.ofReal (1 - w) • Measure.dirac x + ENNReal.ofReal w • Measure.dirac y) := by
    classical
    refine TauCeti.hasFiniteMoment_of_ae_mem_finset (s := {x, y}) x (mem_ae_iff.2 ?_)
    rw [add_apply, smul_apply, smul_apply, Measure.dirac_apply, Measure.dirac_apply,
      Set.indicator_of_notMem (by simp), Set.indicator_of_notMem (by simp),
      smul_zero, smul_zero, add_zero]
  WassersteinSpace.mk ⟨_, hprob⟩ hmom

@[simp]
theorem coe_twoPointWasserstein (p : ℝ≥0∞) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) (x y : ℝ) :
    (((twoPointWasserstein p hw x y : WassersteinSpace p ℝ) : ProbabilityMeasure ℝ) :
      Measure ℝ) =
      ENNReal.ofReal (1 - w) • Measure.dirac x + ENNReal.ofReal w • Measure.dirac y :=
  congrArg ProbabilityMeasure.toMeasure (WassersteinSpace.coe_mk _ _)

private lemma pm_twoPointWasserstein (p : ℝ≥0∞) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) (x y : ℝ) :
    pm (twoPointWasserstein p hw x y) =
      ENNReal.ofReal (1 - w) • Measure.dirac x + ENNReal.ofReal w • Measure.dirac y :=
  coe_twoPointWasserstein p hw x y

theorem twoPointWasserstein_self (p : ℝ≥0∞) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    twoPointWasserstein p hw x x = diracWasserstein p x := by
  apply WassersteinSpace.ext
  apply ProbabilityMeasure.toMeasure_injective
  rw [coe_twoPointWasserstein, coe_diracWasserstein, ← add_smul,
    ← ENNReal.ofReal_add (sub_nonneg.2 hw.2) hw.1, sub_add_cancel, ENNReal.ofReal_one, one_smul]

private lemma cdf_twoPointMeasure {w x y z : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) (hxy : x < y) :
    ProbabilityTheory.cdf
        (ENNReal.ofReal (1 - w) • Measure.dirac x + ENNReal.ofReal w • Measure.dirac y) z =
      if z < x then 0 else if z < y then 1 - w else 1 := by
  have : IsProbabilityMeasure
      (ENNReal.ofReal (1 - w) • Measure.dirac x + ENNReal.ofReal w • Measure.dirac y) :=
    isProbabilityMeasure_twoPointMeasure hw x y
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Iic,
    Measure.dirac_apply' _ measurableSet_Iic]
  by_cases hzx : z < x
  · have hzy : z < y := hzx.trans hxy
    simp [hzx, not_le.2 hzx, not_le.2 hzy]
  · have hxz : x ≤ z := not_lt.1 hzx
    by_cases hzy : z < y
    · simp [hzx, hzy, hxz, not_le.2 hzy, ENNReal.toReal_ofReal (sub_nonneg.2 hw.2)]
    · have hyz : y ≤ z := not_lt.1 hzy
      simp only [hzx, hzy, hxz, hyz, ↓reduceIte, Set.mem_Iic, Set.indicator_of_mem,
        Pi.one_apply, mul_one, ← ENNReal.ofReal_add (sub_nonneg.2 hw.2) hw.1, sub_add_cancel,
        ENNReal.ofReal_one, ENNReal.toReal_one]

/-- Every point of `(0, 1]` lies in `[0, 1]`. -/
theorem mem_Icc_of_Ioc {w : ℝ} (hw : w ∈ Ioc (0 : ℝ) 1) : w ∈ Icc (0 : ℝ) 1 :=
  ⟨hw.1.le, hw.2⟩

private lemma quantile_twoPointMeasure_of_lt {w x y t : ℝ} (hw : w ∈ Ioc (0 : ℝ) 1)
    (hxy : x < y) (ht : t ∈ Ioo (0 : ℝ) 1) :
    (ENNReal.ofReal (1 - w) • Measure.dirac x + ENNReal.ofReal w • Measure.dirac y).quantile t =
      if t ≤ 1 - w then x else y := by
  set μ : Measure ℝ :=
    ENNReal.ofReal (1 - w) • Measure.dirac x + ENNReal.ofReal w • Measure.dirac y
  have hw_icc : w ∈ Icc (0 : ℝ) 1 := mem_Icc_of_Ioc hw
  by_cases htw : t ≤ 1 - w
  · simp only [htw, ↓reduceIte]
    refine le_antisymm ((Measure.quantile_le_iff μ ht.1 ht.2).2 ?_) (by_contra fun hlt ↦ ?_)
    · rw [cdf_twoPointMeasure hw_icc hxy]
      simp only [lt_irrefl x, hxy, ↓reduceIte]
      exact htw
    · have hle := Measure.le_cdf_quantile μ ht.2
      rw [cdf_twoPointMeasure hw_icc hxy] at hle
      simp only [not_le.1 hlt, ↓reduceIte] at hle
      exact (ht.1.trans_le hle).false
  · simp only [htw, ↓reduceIte]
    refine le_antisymm ((Measure.quantile_le_iff μ ht.1 ht.2).2 ?_) (by_contra fun hlt ↦ ?_)
    · rw [cdf_twoPointMeasure hw_icc hxy]
      simp only [hxy.not_gt, lt_irrefl y, ↓reduceIte]
      exact ht.2.le
    · have hle := Measure.le_cdf_quantile μ ht.2
      rw [cdf_twoPointMeasure hw_icc hxy] at hle
      by_cases hqx : μ.quantile t < x
      · simp only [hqx, ↓reduceIte] at hle
        exact (ht.1.trans_le hle).false
      · simp only [hqx, not_le.1 hlt, ↓reduceIte] at hle
        exact htw hle

private lemma quantile_twoPointWasserstein_zero {p : ℝ≥0∞} {w : ℝ} (hw : w ∈ Ioc (0 : ℝ) 1)
    {y : ℝ} (hy : 0 ≤ y) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (pm (twoPointWasserstein p (mem_Icc_of_Ioc hw) 0 y)).quantile t =
      if t ≤ 1 - w then 0 else y := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · rw [twoPointWasserstein_self, pm_diracWasserstein, Measure.quantile_dirac 0 ht.1 ht.2.le]
    simp
  · rw [pm_twoPointWasserstein]
    exact quantile_twoPointMeasure_of_lt hw hy_pos ht

/-- Exact `p`-Wasserstein distance between two two-point measures sharing the atom `0` with the
same second-atom weight `w ∈ (0, 1]`. -/
theorem dist_twoPointWasserstein_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {w : ℝ} (hw : w ∈ Ioc (0 : ℝ) 1) {y₁ y₂ : ℝ} (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) :
    dist (twoPointWasserstein p (mem_Icc_of_Ioc hw) 0 y₁)
        (twoPointWasserstein p (mem_Icc_of_Ioc hw) 0 y₂) =
      |y₁ - y₂| * w ^ (1 / p.toReal) := by
  let hw_icc : w ∈ Icc (0 : ℝ) 1 := mem_Icc_of_Ioc hw
  let μ₁ := twoPointWasserstein p hw_icc 0 y₁
  let μ₂ := twoPointWasserstein p hw_icc 0 y₂
  have hq_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have hed_pow : edist μ₁ μ₂ ^ p.toReal =
      ENNReal.ofReal w * ‖y₁ - y₂‖ₑ ^ p.toReal := by
    rw [WassersteinSpace.edist_def]
    change TauCeti.wassersteinEDist p (pm μ₁) (pm μ₂) ^ p.toReal = _
    rw [TauCeti.wassersteinEDist_rpow_eq_lintegral_rpow_enorm_quantile_sub Fact.out
      (pm μ₁) (pm μ₂)]
    have hcongr : ∫⁻ t in Ioo (0 : ℝ) 1,
        ‖(pm μ₁).quantile t - (pm μ₂).quantile t‖ₑ ^ p.toReal =
        ∫⁻ t in Ioo (0 : ℝ) 1,
          (Ioo (1 - w) 1).indicator (fun _ ↦ ‖y₁ - y₂‖ₑ ^ p.toReal) t := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [quantile_twoPointWasserstein_zero hw hy₁ ht, quantile_twoPointWasserstein_zero hw hy₂ ht]
      by_cases htw : t ≤ 1 - w
      · have hnot : t ∉ Ioo (1 - w) 1 := fun h ↦ htw.not_gt h.1
        simp only [htw, ↓reduceIte, sub_self, eNorm_zero, ENNReal.zero_rpow_of_pos hq_pos,
          Set.indicator_of_notMem hnot]
      · have hmem : t ∈ Ioo (1 - w) 1 := ⟨not_le.1 htw, ht.2⟩
        simp [htw, hmem]
    rw [hcongr, lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.2 (Ioo_subset_Ioo_left (sub_nonneg.2 hw.2)), setLIntegral_const,
      Real.volume_Ioo, sub_sub_cancel, mul_comm]
  have hed : edist μ₁ μ₂ = ENNReal.ofReal (|y₁ - y₂| * w ^ (1 / p.toReal)) := by
    calc edist μ₁ μ₂
        = (edist μ₁ μ₂ ^ p.toReal) ^ (1 / p.toReal) := by
          rw [one_div, ENNReal.rpow_rpow_inv hq_pos.ne']
      _ = (ENNReal.ofReal w * ‖y₁ - y₂‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by rw [hed_pow]
      _ = (ENNReal.ofReal w) ^ (1 / p.toReal) * (‖y₁ - y₂‖ₑ ^ p.toReal) ^ (1 / p.toReal) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
      _ = ENNReal.ofReal (w ^ (1 / p.toReal)) * ‖y₁ - y₂‖ₑ := by
          rw [one_div, ENNReal.rpow_rpow_inv hq_pos.ne',
            ENNReal.ofReal_rpow_of_nonneg hw.1.le (by positivity)]
      _ = ENNReal.ofReal (|y₁ - y₂| * w ^ (1 / p.toReal)) := by
          rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (Real.rpow_nonneg hw.1.le _), mul_comm]
  rw [← ENNReal.toReal_ofReal (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hw.1.le _)), ← hed,
    ← dist_edist]

end TwoPoint

/-! ### Counterexample to Pointwise Stability and `dl_C = dl_G` (`Example \ref{ex3}`) -/

section Example3

/-- The sequence weight `1 / (n + 1) ^ 2` lies in `(0, 1]`. -/
theorem ex3Weight_mem (n : ℕ) : 1 / ((n : ℝ) + 1) ^ 2 ∈ Ioc (0 : ℝ) 1 := by
  have hpos : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hsq : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := one_le_pow₀ hpos
  exact ⟨by positivity, div_le_one_of_le₀ hsq (by positivity)⟩

/-- Sequence `ω_n = (1 - 1/(n+1)²) δ_0 + (1/(n+1)²) δ_{(n+1)²}` in `WassersteinSpace 2 ℝ`. -/
def ex3Seq (n : ℕ) : WassersteinSpace 2 ℝ :=
  twoPointWasserstein 2 (mem_Icc_of_Ioc (ex3Weight_mem n)) 0 (((n : ℝ) + 1) ^ 2)

/-- Definitional unfolding of `ex3Seq`. -/
theorem ex3Seq_def (n : ℕ) :
    ex3Seq n = twoPointWasserstein 2 (mem_Icc_of_Ioc (ex3Weight_mem n)) 0 (((n : ℝ) + 1) ^ 2) :=
  rfl

/-- Exact distance `W_2(δ_0, ex3Seq n) = n + 1`. -/
theorem dist_dirac_zero_ex3Seq (n : ℕ) :
    dist (diracWasserstein 2 0) (ex3Seq n) = (n : ℝ) + 1 := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [← twoPointWasserstein_self 2 (mem_Icc_of_Ioc (ex3Weight_mem n)) 0]
  dsimp only [ex3Seq]
  rw [dist_twoPointWasserstein_zero (by norm_num) (ex3Weight_mem n) le_rfl (by positivity)]
  rw [ENNReal.toReal_ofNat, zero_sub, abs_neg, abs_of_nonneg (by positivity), one_div,
    Real.inv_rpow (by positivity), ← Real.rpow_natCast ((n : ℝ) + 1) 2, ← Real.rpow_mul hn.le]
  norm_num; field_simp

/-- Each shifted distance function `μ ↦ W_2(μ, ex3Seq n) - W_2(δ_0, ex3Seq n)` is a strong metric
viscosity solution on any open set `Ω ⊆ (Set.range ex3Seq)ᶜ`. -/
theorem isStrongMetricViscositySolutionOn_ex3 (n : ℕ) {Ω : Set (WassersteinSpace 2 ℝ)}
    (hΩ : IsOpen Ω) (hsub : Ω ⊆ (Set.range ex3Seq)ᶜ) :
    IsStrongMetricViscositySolutionOn
      (fun μ ↦ dist μ (ex3Seq n) - dist (diracWasserstein 2 0) (ex3Seq n)) Ω :=
  isStrongMetricViscositySolutionOn_dist_sub_const_of_isGeodesicSpace _ hΩ
    (hsub.trans (Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 (Set.mem_range_self n))))

/-- Pointwise convergence `lim_{n → ∞} [W_2(μ, ex3Seq n) - W_2(δ_0, ex3Seq n)] = 0` for every
`μ : WassersteinSpace 2 ℝ`. -/
theorem tendsto_ex3_sub_eq_zero (μ : WassersteinSpace 2 ℝ) :
    Tendsto (fun n ↦ dist μ (ex3Seq n) - dist (diracWasserstein 2 0) (ex3Seq n))
      atTop (𝓝 0) := by
  let Q : ℝ → ℝ := (pm μ).quantile
  have hmem : MemLp Q 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (TauCeti.hasFiniteMoment_iff_memLp_quantile _).1 μ.hasFiniteMoment
  have hprobI : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  have hQ_int : Integrable Q (volume.restrict (Ioo (0 : ℝ) 1)) := hmem.integrable one_le_two
  have hQ2_int : Integrable (fun t ↦ Q t ^ 2) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hmem.integrable_sq
  have hdist_sq (n : ℕ) : dist μ (ex3Seq n) ^ 2 - ((n : ℝ) + 1) ^ 2 =
      (∫ t in Ioo (0 : ℝ) 1, Q t ^ 2) -
        2 * ((n : ℝ) + 1) ^ 2 * ∫ t in Ioo (1 - 1 / ((n : ℝ) + 1) ^ 2) 1, Q t := by
    let N : ℝ := (n : ℝ) + 1
    have hN : 0 < N := by positivity
    let w : ℝ := 1 / N ^ 2
    have hw : w ∈ Ioc (0 : ℝ) 1 := ex3Weight_mem n
    let Qn : ℝ → ℝ := fun t ↦ if t ≤ 1 - w then 0 else N ^ 2
    have hQn_int : Integrable Qn (volume.restrict (Ioo (0 : ℝ) 1)) := by
      have hm : Measurable Qn :=
        Measurable.ite (measurableSet_le measurable_id measurable_const)
          measurable_const measurable_const
      exact Integrable.of_mem_Icc 0 (N ^ 2) hm.aemeasurable (ae_of_all _ fun t ↦ by
        dsimp [Qn]; split_ifs
        · exact ⟨le_rfl, sq_nonneg N⟩
        · exact ⟨sq_nonneg N, le_rfl⟩)
    have hsq_int : Integrable (fun t ↦ (Q t - Qn t) ^ 2) (volume.restrict (Ioo (0 : ℝ) 1)) := by
      have heq : (fun t ↦ (Q t - Qn t) ^ 2) = fun t ↦ Q t ^ 2 - 2 * Q t * Qn t + Qn t ^ 2 := by
        ext t; ring
      rw [heq]
      have hcross : Integrable (fun t ↦ 2 * Q t * Qn t) (volume.restrict (Ioo (0 : ℝ) 1)) := by
        have hb : ∀ t, ‖2 * Q t * Qn t‖ ≤ (2 * N ^ 2) * |Q t| := fun t ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos]
          have hqn : |Qn t| ≤ N ^ 2 := by
            dsimp [Qn]; split_ifs
            · simpa using sq_nonneg N
            · rw [abs_of_nonneg (sq_nonneg N)]
          calc 2 * |Q t| * |Qn t| ≤ 2 * |Q t| * N ^ 2 :=
                mul_le_mul_of_nonneg_left hqn (by positivity)
            _ = 2 * N ^ 2 * |Q t| := by ring
        refine Integrable.mono' (hQ_int.abs.const_mul (2 * N ^ 2))
          (((hQ_int.aestronglyMeasurable.const_mul 2).mul hQn_int.aestronglyMeasurable))
          (ae_of_all _ hb)
      have hQn2_int : Integrable (fun t ↦ Qn t ^ 2) (volume.restrict (Ioo (0 : ℝ) 1)) := by
        have hm : Measurable (fun t ↦ Qn t ^ 2) :=
          (Measurable.ite (measurableSet_le measurable_id measurable_const)
            measurable_const measurable_const).pow_const 2
        exact Integrable.of_mem_Icc 0 (N ^ 4) hm.aemeasurable (ae_of_all _ fun t ↦ by
          dsimp [Qn]; split_ifs
          · norm_num; positivity
          · exact ⟨sq_nonneg _, le_of_eq (by ring)⟩)
      exact (hQ2_int.sub hcross).add hQn2_int
    have hed : edist μ (ex3Seq n) ^ 2 =
        ENNReal.ofReal (∫ t in Ioo (0 : ℝ) 1, (Q t - Qn t) ^ 2) := by
      rw [WassersteinSpace.edist_def]
      change TauCeti.wassersteinEDist 2 (pm μ) (pm (ex3Seq n)) ^ 2 = _
      have h2 := TauCeti.wassersteinEDist_rpow_eq_lintegral_rpow_enorm_quantile_sub
        (p := 2) Fact.out (pm μ) (pm (ex3Seq n))
      rw [ENNReal.toReal_ofNat] at h2
      have hcongr : ∫⁻ t in Ioo (0 : ℝ) 1, ‖Q t - (pm (ex3Seq n)).quantile t‖ₑ ^ (2 : ℝ) =
          ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal ((Q t - Qn t) ^ 2) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        have hq := quantile_twoPointWasserstein_zero (p := 2) hw (sq_nonneg N) ht
        change (pm (ex3Seq n)).quantile t = Qn t at hq
        rw [hq, Real.eNorm_eq_ofReal_abs,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
      rw [← ENNReal.rpow_two, h2, hcongr, ← ofReal_integral_eq_lintegral_ofReal hsq_int
        (ae_of_all _ fun _ ↦ sq_nonneg _)]
    have hdist_eq : dist μ (ex3Seq n) ^ 2 = ∫ t in Ioo (0 : ℝ) 1, (Q t - Qn t) ^ 2 := by
      have hed' : ENNReal.ofReal (dist μ (ex3Seq n) ^ 2) =
          ENNReal.ofReal (∫ t in Ioo (0 : ℝ) 1, (Q t - Qn t) ^ 2) := by
        rw [ENNReal.ofReal_pow dist_nonneg 2, ← edist_dist, ← hed]
      rw [ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _)
        (integral_nonneg fun _ ↦ sq_nonneg _)] at hed'
      exact hed'
    have hsplit : ∫ t in Ioo (0 : ℝ) 1, (Q t - Qn t) ^ 2 =
        ∫ t in Ioo (0 : ℝ) 1,
          (Q t ^ 2 + (Ioo (1 - w) 1).indicator (fun t ↦ N ^ 4 - 2 * N ^ 2 * Q t) t) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      dsimp only [Qn]
      by_cases htw : t ≤ 1 - w
      · have hnot : t ∉ Ioo (1 - w) 1 := fun h ↦ htw.not_gt h.1
        simp [htw, hnot]
      · have hmem' : t ∈ Ioo (1 - w) 1 := ⟨not_le.1 htw, ht.2⟩
        simp [htw, hmem']; ring
    have hind_int : Integrable
        ((Ioo (1 - w) 1).indicator (fun t ↦ N ^ 4 - 2 * N ^ 2 * Q t))
        (volume.restrict (Ioo (0 : ℝ) 1)) := by
      rw [integrable_indicator_iff measurableSet_Ioo]
      exact ((integrable_const (N ^ 4)).sub (hQ_int.const_mul (2 * N ^ 2))).integrableOn
    have hIoo_sub : Ioo (1 - w) 1 ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_left (sub_nonneg.2 hw.2)
    have hind_val : ∫ t in Ioo (0 : ℝ) 1,
        (Ioo (1 - w) 1).indicator (fun t ↦ N ^ 4 - 2 * N ^ 2 * Q t) t =
        N ^ 2 - 2 * N ^ 2 * ∫ t in Ioo (1 - w) 1, Q t := by
      rw [setIntegral_indicator measurableSet_Ioo, inter_eq_right.2 hIoo_sub,
        integral_sub (IntegrableOn.mono_set (integrable_const (N ^ 4)) hIoo_sub)
          (IntegrableOn.mono_set (hQ_int.const_mul (2 * N ^ 2)) hIoo_sub),
        integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (by dsimp [w]; linarith [hw.1]), sub_sub_cancel]
      have hne : N ^ 2 ≠ 0 := pow_ne_zero 2 hN.ne'
      dsimp [w]; field_simp
    rw [hdist_eq, hsplit, integral_add hQ2_int hind_int, hind_val]
    dsimp [N, w]; ring
  have hQ2_tail :
      Tendsto (fun n : ℕ ↦ ∫ t in Ioo (1 - 1 / ((n : ℝ) + 1) ^ 2) 1, Q t ^ 2) atTop (𝓝 0) := by
    let F : ℕ → ℝ → ℝ := fun n ↦
      (Ioo (1 - 1 / ((n : ℝ) + 1) ^ 2) 1).indicator (fun t ↦ Q t ^ 2)
    have hF_meas (n : ℕ) : AEStronglyMeasurable (F n) (volume.restrict (Ioo (0 : ℝ) 1)) :=
      hQ2_int.aestronglyMeasurable.indicator measurableSet_Ioo
    have hF_bd (n : ℕ) : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), ‖F n t‖ ≤ Q t ^ 2 :=
      ae_of_all _ fun t ↦ by
        rw [Real.norm_eq_abs]; dsimp only [F]
        by_cases h : t ∈ Ioo (1 - 1 / ((n : ℝ) + 1) ^ 2) 1
        · rw [Set.indicator_of_mem h, abs_of_nonneg (sq_nonneg _)]
        · rw [Set.indicator_of_notMem h, abs_zero]; exact sq_nonneg _
    have hF_lim : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
        Tendsto (fun n ↦ F n t) atTop (𝓝 0) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht_pos : 0 < 1 - t := sub_pos.2 ht.2
      have htend_inv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) atTop (𝓝 0) := by
        simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
            (tendsto_natCast_atTop_atTop.atTop_add
              (tendsto_const_nhds (x := (1 : ℝ)))))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_order.1 htend_inv).2 (1 - t) ht_pos] with n hn
      have hnot : t ∉ Ioo (1 - 1 / ((n : ℝ) + 1) ^ 2) 1 := fun h ↦ by linarith [h.1]
      dsimp only [F]
      rw [Set.indicator_of_notMem hnot]
    have hlim := tendsto_integral_of_dominated_convergence (fun t ↦ Q t ^ 2) hF_meas hQ2_int
      hF_bd hF_lim
    rw [integral_zero] at hlim
    refine hlim.congr fun n ↦ ?_
    dsimp [F]
    rw [setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.2 (Ioo_subset_Ioo_left (sub_nonneg.2 (ex3Weight_mem n).2))]
  rw [Metric.tendsto_atTop]
  intro ε hε
  set M : ℝ := ∫ t in Ioo (0 : ℝ) 1, Q t ^ 2
  have hM0 : 0 ≤ M := integral_nonneg fun _ ↦ sq_nonneg _
  set r : ℝ := Real.sqrt (ε / 3)
  have hr2 : r ^ 2 = ε / 3 := Real.sq_sqrt (by positivity)
  have hr_pos : 0 < r := Real.sqrt_pos.2 (by positivity)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 <|
    (tendsto_order.1 (tendsto_const_nhds (x := M) |>.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))).2
      (ε / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.1 (hQ2_tail.const_mul (1 / r ^ 2)))
    (ε / 3) (by positivity)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, dist_dirac_zero_ex3Seq]
  let N : ℝ := (n : ℝ) + 1
  have hN : 0 < N := by positivity
  have hdiff_factor : |dist μ (ex3Seq n) - N| * (dist μ (ex3Seq n) + N) =
      |dist μ (ex3Seq n) ^ 2 - N ^ 2| := by
    rw [← abs_of_pos (by linarith [dist_nonneg (x := μ) (y := ex3Seq n)] :
      0 < dist μ (ex3Seq n) + N), ← abs_mul]
    congr 1; ring
  have hdiv_N : |dist μ (ex3Seq n) - N| ≤ |dist μ (ex3Seq n) ^ 2 - N ^ 2| / N := by
    rw [le_div_iff₀ hN, ← hdiff_factor]
    exact mul_le_mul_of_nonneg_left (by linarith [dist_nonneg (x := μ) (y := ex3Seq n)])
      (abs_nonneg _)
  have habs_sq : |dist μ (ex3Seq n) ^ 2 - N ^ 2| ≤
      M + 2 * N ^ 2 * ∫ t in Ioo (1 - 1 / N ^ 2) 1, |Q t| := by
    rw [hdist_sq n]
    refine (abs_sub M _).trans (add_le_add (le_of_eq (abs_of_nonneg hM0)) ?_)
    rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (sq_pos_of_pos hN)]
    exact mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) (by positivity)
  have hamgm : 2 * N ^ 2 * (∫ t in Ioo (1 - 1 / N ^ 2) 1, |Q t|) / N ≤
      r ^ 2 + (1 / r ^ 2) * ∫ t in Ioo (1 - 1 / N ^ 2) 1, Q t ^ 2 := by
    have hpt : ∀ t ∈ Ioo (1 - 1 / N ^ 2) 1,
        2 * N * |Q t| ≤ r ^ 2 * N ^ 2 + (1 / r ^ 2) * Q t ^ 2 := fun t _ ↦ by
      have hsq : 0 ≤ (r * N - |Q t| / r) ^ 2 := sq_nonneg _
      have hrn : r ≠ 0 := hr_pos.ne'
      have hexp : r ^ 2 * N ^ 2 + (1 / r ^ 2) * Q t ^ 2 - 2 * N * |Q t| =
          (r * N - |Q t| / r) ^ 2 := by
        rw [← sq_abs (Q t)]; field_simp; ring
      linarith
    have hsub : Ioo (1 - 1 / N ^ 2) 1 ⊆ Ioo (0 : ℝ) 1 :=
      Ioo_subset_Ioo_left (sub_nonneg.2 (ex3Weight_mem n).2)
    have h1_int : IntegrableOn (fun t ↦ 2 * N * |Q t|) (Ioo (1 - 1 / N ^ 2) 1) volume :=
      IntegrableOn.mono_set (hQ_int.abs.const_mul (2 * N)) hsub
    have ha_int : IntegrableOn (fun _ : ℝ ↦ r ^ 2 * N ^ 2) (Ioo (1 - 1 / N ^ 2) 1) volume :=
      IntegrableOn.mono_set (integrable_const (r ^ 2 * N ^ 2)) hsub
    have hb_int : IntegrableOn (fun t ↦ (1 / r ^ 2) * Q t ^ 2) (Ioo (1 - 1 / N ^ 2) 1) volume :=
      IntegrableOn.mono_set (hQ2_int.const_mul (1 / r ^ 2)) hsub
    have h2_int : IntegrableOn (fun t ↦ r ^ 2 * N ^ 2 + (1 / r ^ 2) * Q t ^ 2)
        (Ioo (1 - 1 / N ^ 2) 1) volume :=
      show Integrable ((fun _ : ℝ ↦ r ^ 2 * N ^ 2) + fun t ↦ (1 / r ^ 2) * Q t ^ 2)
        (volume.restrict (Ioo (1 - 1 / N ^ 2) 1)) from ha_int.add hb_int
    have hmono := setIntegral_mono_on h1_int h2_int measurableSet_Ioo hpt
    have hrhs : ∫ t in Ioo (1 - 1 / N ^ 2) 1, (r ^ 2 * N ^ 2 + (1 / r ^ 2) * Q t ^ 2) =
        r ^ 2 + (1 / r ^ 2) * ∫ t in Ioo (1 - 1 / N ^ 2) 1, Q t ^ 2 := by
      rw [integral_add ha_int hb_int, setIntegral_const, smul_eq_mul, Measure.real_def,
        Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [(ex3Weight_mem n).1]),
        sub_sub_cancel, integral_const_mul]
      have hNne : N ^ 2 ≠ 0 := pow_ne_zero 2 hN.ne'
      field_simp
    rw [integral_const_mul] at hmono
    calc 2 * N ^ 2 * (∫ t in Ioo (1 - 1 / N ^ 2) 1, |Q t|) / N
        = (2 * N) * ∫ t in Ioo (1 - 1 / N ^ 2) 1, |Q t| := by field_simp
      _ ≤ r ^ 2 + (1 / r ^ 2) * ∫ t in Ioo (1 - 1 / N ^ 2) 1, Q t ^ 2 := hmono.trans_eq hrhs
  have h1 := hN₁ n (le_trans (le_max_left N₁ N₂) hn)
  have h2 := hN₂ n (le_trans (le_max_right N₁ N₂) hn)
  rw [Real.dist_eq, mul_zero, sub_zero, abs_of_nonneg (by
    exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))] at h2
  calc |dist μ (ex3Seq n) - N|
      ≤ (M + 2 * N ^ 2 * ∫ t in Ioo (1 - 1 / N ^ 2) 1, |Q t|) / N :=
        hdiv_N.trans (div_le_div_of_nonneg_right habs_sq hN.le)
    _ = M / N + 2 * N ^ 2 * (∫ t in Ioo (1 - 1 / N ^ 2) 1, |Q t|) / N := by ring
    _ ≤ M / N + (r ^ 2 + (1 / r ^ 2) * ∫ t in Ioo (1 - 1 / N ^ 2) 1, Q t ^ 2) :=
        add_le_add le_rfl hamgm
    _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
    _ = ε := by ring

/-- The zero function on `WassersteinSpace 2 ℝ` is a `dl_C`-function (`Example \ref{ex3}`). -/
theorem isDlCFunction_zero_wassersteinSpace :
    IsDlCFunction (fun _ : WassersteinSpace 2 ℝ ↦ (0 : ℝ)) := by
  refine ⟨fun n ↦ {ex3Seq n}, fun n ↦ (n : ℝ) + 1, ⟨fun n ↦ ⟨ex3Seq n, rfl⟩,
    fun _ ↦ isClosed_singleton, fun ω ↦ ?_⟩, fun ω ↦ ?_⟩
  · refine tendsto_atTop_mono' atTop (.of_forall fun n ↦ ?_)
      ((tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))).atTop_add
        (tendsto_const_nhds (x := -dist ω (diracWasserstein 2 0))))
    dsimp only
    rw [Metric.infDist_singleton]
    have htri := dist_triangle (diracWasserstein 2 0) ω (ex3Seq n)
    linarith [dist_dirac_zero_ex3Seq n, dist_comm ω (diracWasserstein 2 0)]
  · simpa only [Metric.infDist_singleton, dist_dirac_zero_ex3Seq] using tendsto_ex3_sub_eq_zero ω

/-- The zero function on `WassersteinSpace 2 ℝ` is not a `dl_G`-function (`Remark L120`,
`Example \ref{ex3}`). -/
theorem not_isDlGFunction_zero_wassersteinSpace :
    ¬ IsDlGFunction (fun _ : WassersteinSpace 2 ℝ ↦ (0 : ℝ)) := by
  intro h
  obtain ⟨⟨ω, hω⟩, -⟩ := (isDlGFunction_iff.1 h (diracWasserstein 2 0) (-1) (by norm_num))
  norm_num at hω

/-- The zero function is not a metric viscosity solution on any nonempty open subset `Ω` of
`WassersteinSpace 2 ℝ` (`Example \ref{ex3}`). -/
theorem not_isMetricViscositySolutionOn_zero_wassersteinSpace {Ω : Set (WassersteinSpace 2 ℝ)}
    (hne : Ω.Nonempty) : ¬ IsMetricViscositySolutionOn (fun _ ↦ (0 : ℝ)) Ω := by
  intro h
  obtain ⟨ω, hω⟩ := hne
  have h1 := h.2 ω hω
  rw [ennrealLocalSlopeOn_def] at h1
  have h0 : limsup (fun x ↦ ENNReal.ofReal ((0 : ℝ) - 0) / edist ω x) (𝓝[Ω \ {ω}] ω) = 0 := by
    simp only [sub_self, ENNReal.ofReal_zero, ENNReal.zero_div]
    exact le_antisymm (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun _ ↦ le_rfl))
      bot_le
  rw [h0] at h1
  exact zero_ne_one h1

end Example3

/-! ### `(CS)` Examples and Counterexamples (`Ex1`, `ex111`, `ex5`, `L855–857`) -/

section CSExamples

/-- Any diverging sequence lying on a ray satisfies the relative-compactness `(CS)` condition
(`Example \ref{Ex1}`). -/
theorem satisfiesRelCompactCSCondition_of_mem_isRay {Y : Type*} [MetricSpace Y] {γ : ℝ → Y}
    (hγ : IsRay γ) {t : ℕ → ℝ} (ht0 : ∀ n, 0 ≤ t n) (ht_div : Tendsto t atTop atTop) :
    SatisfiesRelCompactCSCondition (fun n ↦ γ (t n)) := by
  let k : ℝ := dist (γ 0) (γ 1)
  have hk : 0 < k := (isRay_iff_pos_dist.1 hγ).1
  let μ₀ : ℝ → Y := fun s ↦ γ (s / k)
  have hdist {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) : dist (μ₀ s) (μ₀ r) = |s - r| := by
    dsimp [μ₀]
    rw [(isRay_iff_pos_dist.1 hγ).2 _ (div_nonneg hs hk.le) _ (div_nonneg hr hk.le), ← sub_div,
      abs_div, abs_of_pos hk, div_mul_cancel₀ _ hk.ne']
  have hdiv : Tendsto (fun n ↦ dist (γ 0) (γ (t n))) atTop atTop := by
    refine tendsto_atTop_atTop.2 fun b ↦ ?_
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.1 ht_div (b / k)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [(isRay_iff_pos_dist.1 hγ).2 0 le_rfl (t n) (ht0 n), zero_sub, abs_neg,
      abs_of_nonneg (ht0 n), mul_comm]
    exact (div_le_iff₀' hk).1 (hN n hn)
  have hμ (n : ℕ) : IsUnitSpeedGeodesic μ₀ (γ 0) (γ (t n)) := by
    have hd : dist (γ 0) (γ (t n)) = t n * k := by
      rw [(isRay_iff_pos_dist.1 hγ).2 0 le_rfl (t n) (ht0 n), zero_sub, abs_neg,
        abs_of_nonneg (ht0 n)]
    refine ⟨by simp [μ₀], ?_, fun s hs r hr ↦ hdist hs.1 hr.1⟩
    dsimp [μ₀]; rw [hd, mul_div_cancel_right₀ _ hk.ne']
  refine ⟨1, γ 0, fun _ ↦ μ₀, one_pos, hdiv, hμ, hdiv.eventually_ge_atTop 1, ?_⟩
  refine (isCompact_singleton (x := μ₀ 1)).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ isClosed_singleton)
  rintro _ ⟨_, rfl⟩; rfl

/-- Any diverging sequence lying on a ray satisfies the `(CS)` condition (`Example \ref{Ex1}`). -/
theorem satisfiesCSCondition_of_mem_isRay {Y : Type*} [MetricSpace Y] {γ : ℝ → Y}
    (hγ : IsRay γ) {t : ℕ → ℝ} (ht0 : ∀ n, 0 ≤ t n) (ht_div : Tendsto t atTop atTop) :
    SatisfiesCSCondition (fun n ↦ γ (t n)) :=
  (satisfiesRelCompactCSCondition_of_mem_isRay hγ ht0 ht_div).satisfiesCSCondition

/-- Concrete witness of `Example \ref{Ex1}` in `P_p(ℝ)`: `n ↦ δ_n` lies on the ray `t ↦ δ_t`. -/
theorem satisfiesCSCondition_nat_diracWasserstein {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    SatisfiesCSCondition (fun n : ℕ ↦ diracWasserstein p (n : ℝ)) := by
  have hiso : Isometry (diracWasserstein p : ℝ → WassersteinSpace p ℝ) := isometry_diracWasserstein
  refine satisfiesCSCondition_of_mem_isRay (γ := fun t : ℝ ↦ diracWasserstein p t)
    (isRay_iff_pos_dist.2 ⟨?_, fun s hs t ht ↦ ?_⟩) Nat.cast_nonneg tendsto_natCast_atTop_atTop
  · rw [hiso.dist_eq, Real.dist_eq]; norm_num
  · simp only [hiso.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_one, mul_one]

/-- Diverging sequences of Dirac measures `{δ_{x_n}}` in `P_p(X)` (`1 ≤ p`) satisfy the relative-
compactness `(CS)` condition when `X` is complete, separable, locally compact, and length
(`Example \ref{ex111}`). -/
theorem satisfiesRelCompactCSCondition_diracWasserstein {X : Type*} [MetricSpace X]
    [CompleteSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [LocallyCompactSpace X] [TauCeti.IsLengthSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {x : ℕ → X} {x₀ : X} (hdiv : Tendsto (fun n ↦ dist x₀ (x n)) atTop atTop) :
    SatisfiesRelCompactCSCondition (fun n ↦ diracWasserstein p (x n)) := by
  obtain ⟨σ, y₀, μ, hσ, hdiv₀, hμ, hge, hcpt⟩ :=
    satisfiesRelCompactCSCondition_of_locallyCompactSpace hdiv
  have hiso : Isometry (diracWasserstein p : X → WassersteinSpace p X) := isometry_diracWasserstein
  have hdiv_w : Tendsto (fun n ↦ dist (diracWasserstein p y₀) (diracWasserstein p (x n)))
      atTop atTop := by
    simpa only [hiso.dist_eq] using hdiv₀
  have hμ_w (n : ℕ) : IsUnitSpeedGeodesic (fun t ↦ diracWasserstein p (μ n t))
      (diracWasserstein p y₀) (diracWasserstein p (x n)) :=
    ⟨congrArg (diracWasserstein p) (hμ n).1,
      by rw [hiso.dist_eq]; exact congrArg (diracWasserstein p) (hμ n).2.1,
      fun s hs t ht ↦ by rw [hiso.dist_eq] at hs ht ⊢; exact (hμ n).2.2 s hs t ht⟩
  have hge_w : ∀ᶠ n in atTop, σ ≤ dist (diracWasserstein p y₀) (diracWasserstein p (x n)) := by
    simpa only [hiso.dist_eq] using hge
  refine ⟨σ, diracWasserstein p y₀, _, hσ, hdiv_w, hμ_w, hge_w, ?_⟩
  refine (hcpt.image hiso.continuous).of_isClosed_subset isClosed_closure (closure_minimal ?_
    (hcpt.image hiso.continuous).isClosed)
  rintro _ ⟨⟨n, hn⟩, rfl⟩
  rw [hiso.dist_eq] at hn
  exact ⟨μ n σ, subset_closure ⟨⟨n, hn⟩, rfl⟩, rfl⟩

/-- Diverging sequences of Dirac measures `{δ_{x_n}}` in `P_p(X)` satisfy `(CS)`
(`Example \ref{ex111}`). -/
theorem satisfiesCSCondition_diracWasserstein {X : Type*} [MetricSpace X]
    [CompleteSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [LocallyCompactSpace X] [TauCeti.IsLengthSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {x : ℕ → X} {x₀ : X} (hdiv : Tendsto (fun n ↦ dist x₀ (x n)) atTop atTop) :
    SatisfiesCSCondition (fun n ↦ diracWasserstein p (x n)) :=
  (satisfiesRelCompactCSCondition_diracWasserstein hdiv).satisfiesCSCondition

/-- The sequence weight `1 / (n + 1) ^ p.toReal` lies in `(0, 1]`. -/
theorem ex5Weight_mem {p : ℝ≥0∞} (n : ℕ) :
    1 / ((n : ℝ) + 1) ^ p.toReal ∈ Ioc (0 : ℝ) 1 := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp0 : 0 ≤ p.toReal := ENNReal.toReal_nonneg
  have hpow : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ p.toReal := Real.one_le_rpow h1 hp0
  exact ⟨by positivity, div_le_one_of_le₀ hpow (by positivity)⟩

/-- Sequence `ω_n = (1 - 1/(n+1)^p) δ_0 + (1/(n+1)^p) δ_{(n+1)^2}` in `P_p(ℝ)`
(`Example \ref{ex5}`). -/
def ex5Seq (p : ℝ≥0∞) (n : ℕ) : WassersteinSpace p ℝ :=
  twoPointWasserstein p (mem_Icc_of_Ioc (ex5Weight_mem (p := p) n)) 0 (((n : ℝ) + 1) ^ 2)

/-- Definitional unfolding of `ex5Seq`. -/
theorem ex5Seq_def (p : ℝ≥0∞) (n : ℕ) :
    ex5Seq p n =
      twoPointWasserstein p (mem_Icc_of_Ioc (ex5Weight_mem (p := p) n)) 0 (((n : ℝ) + 1) ^ 2) :=
  rfl

/-- Exact distance `W_p(δ_0, ex5Seq p n) = n + 1` for `1 ≤ p < ∞` (`Example \ref{ex5}`). -/
theorem dist_dirac_zero_ex5Seq {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (n : ℕ) :
    dist (diracWasserstein p 0) (ex5Seq p n) = (n : ℝ) + 1 := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have hN : 0 < (n : ℝ) + 1 := by positivity
  rw [← twoPointWasserstein_self p (mem_Icc_of_Ioc (ex5Weight_mem (p := p) n)) 0]
  dsimp only [ex5Seq]
  rw [dist_twoPointWasserstein_zero hp (ex5Weight_mem (p := p) n) le_rfl (by positivity)]
  rw [zero_sub, abs_neg, abs_of_nonneg (by positivity), one_div,
    Real.inv_rpow (by positivity), ← Real.rpow_mul hN.le, mul_one_div_cancel hq.ne',
    Real.rpow_one]
  field_simp

/-- The unique unit-speed geodesic from `δ_0` to `ex5Seq p n` (`Example \ref{ex5}`). -/
def ex5Geodesic (p : ℝ≥0∞) (n : ℕ) (t : ℝ) : WassersteinSpace p ℝ :=
  twoPointWasserstein p (mem_Icc_of_Ioc (ex5Weight_mem (p := p) n)) 0 (t * ((n : ℝ) + 1))

/-- Definitional unfolding of `ex5Geodesic`. -/
theorem ex5Geodesic_def (p : ℝ≥0∞) (n : ℕ) (t : ℝ) :
    ex5Geodesic p n t =
      twoPointWasserstein p (mem_Icc_of_Ioc (ex5Weight_mem (p := p) n)) 0 (t * ((n : ℝ) + 1)) :=
  rfl

/-- `ex5Geodesic p n` is a unit-speed geodesic connecting `δ_0` to `ex5Seq p n`. -/
theorem isUnitSpeedGeodesic_ex5Geodesic {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (n : ℕ) :
    IsUnitSpeedGeodesic (ex5Geodesic p n) (diracWasserstein p 0) (ex5Seq p n) := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have hN : 0 < (n : ℝ) + 1 := by positivity
  refine ⟨?_, ?_, fun s hs t ht ↦ ?_⟩
  · dsimp [ex5Geodesic]; rw [zero_mul, twoPointWasserstein_self]
  · rw [dist_dirac_zero_ex5Seq hp n]; dsimp only [ex5Geodesic, ex5Seq]; congr 1; ring
  · dsimp [ex5Geodesic]
    rw [dist_dirac_zero_ex5Seq hp n] at hs ht
    rw [dist_twoPointWasserstein_zero hp (ex5Weight_mem (p := p) n)
      (mul_nonneg hs.1 hN.le) (mul_nonneg ht.1 hN.le), ← sub_mul, abs_mul, abs_of_pos hN,
      one_div, Real.inv_rpow (by positivity), ← Real.rpow_mul hN.le, mul_one_div_cancel hq.ne',
      Real.rpow_one, mul_assoc, mul_inv_cancel₀ hN.ne', mul_one]

/-- For `1 < p < ∞`, `ex5Geodesic p n` is the unique unit-speed geodesic joining `δ_0` to
`ex5Seq p n` on `[0, n + 1]` (`Example \ref{ex5}`). -/
theorem unique_isUnitSpeedGeodesic_ex5Seq {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p ≠ ∞)
    (n : ℕ) {γ : ℝ → WassersteinSpace p ℝ}
    (hγ : IsUnitSpeedGeodesic γ (diracWasserstein p 0) (ex5Seq p n)) :
    EqOn γ (ex5Geodesic p n) (Icc 0 ((n : ℝ) + 1)) := by
  intro t ht
  have hN : 0 < (n : ℝ) + 1 := by positivity
  have hseg1 := hγ.isGeodesicSegment
  have hseg2 := (isUnitSpeedGeodesic_ex5Geodesic hp n).isGeodesicSegment
  have heq := TauCeti.WassersteinSpace.eqOn_of_isGeodesicSegment hp1 hp hseg1 hseg2
  have hs : t / ((n : ℝ) + 1) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg ht.1 hN.le, (div_le_one hN).2 ht.2⟩
  have hres := heq hs
  dsimp only at hres
  rwa [dist_dirac_zero_ex5Seq hp n, div_mul_cancel₀ _ hN.ne'] at hres

/-- The sequence `n ↦ ex5Geodesic p n 1` on `∂B_1(δ_0)` has no convergent subsequence in
`P_p(ℝ)` (`Example \ref{ex5}`). -/
theorem not_exists_tendsto_ex5Geodesic_one {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    ¬ ∃ (μ : WassersteinSpace p ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (fun k ↦ ex5Geodesic p (φ k) 1) atTop (𝓝 μ) := by
  rintro ⟨μ, φ, hφ, hlim⟩
  have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have hw_lim : Tendsto (fun k ↦ 1 / ((φ k : ℝ) + 1) ^ p.toReal) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
      ((tendsto_rpow_atTop hq).comp
        ((tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).atTop_add
          (tendsto_const_nhds (x := (1 : ℝ)))))
  have hweak := (TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.tendsto μ).comp hlim
  have hdirac_weak : Tendsto (fun k ↦ (ex5Geodesic p (φ k) 1 : ProbabilityMeasure ℝ)) atTop
      (𝓝 (diracProba 0)) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    have hint (k : ℕ) :
        ∫ x, f x ∂((ex5Geodesic p (φ k) 1 : ProbabilityMeasure ℝ) : Measure ℝ) =
          (1 - 1 / ((φ k : ℝ) + 1) ^ p.toReal) * f 0 +
            (1 / ((φ k : ℝ) + 1) ^ p.toReal) * f ((φ k : ℝ) + 1) := by
      change ∫ x, f x ∂(pm (ex5Geodesic p (φ k) 1)) = _
      dsimp [ex5Geodesic]
      rw [pm_twoPointWasserstein, one_mul]
      have hi1 : Integrable f (ENNReal.ofReal (1 - 1 / ((φ k : ℝ) + 1) ^ p.toReal) •
          Measure.dirac (0 : ℝ)) :=
        (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
      have hi2 : Integrable f (ENNReal.ofReal (1 / ((φ k : ℝ) + 1) ^ p.toReal) •
          Measure.dirac ((φ k : ℝ) + 1)) :=
        (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
      have hw := ex5Weight_mem (p := p) (φ k)
      rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
        smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal (sub_nonneg.2 hw.2),
        ENNReal.toReal_ofReal hw.1.le, integral_dirac f 0, integral_dirac f ((φ k : ℝ) + 1)]
    have h0_lim : Tendsto (fun k ↦ (1 - 1 / ((φ k : ℝ) + 1) ^ p.toReal) * f 0) atTop
        (𝓝 (f 0)) := by
      simpa only [sub_zero, one_mul] using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hw_lim).mul_const (f 0)
    have h1_lim : Tendsto (fun k ↦ (1 / ((φ k : ℝ) + 1) ^ p.toReal) * f ((φ k : ℝ) + 1)) atTop
        (𝓝 0) := by
      refine squeeze_zero_norm (fun k ↦ ?_) (by simpa only [zero_mul] using hw_lim.mul_const ‖f‖)
      rw [norm_mul, Real.norm_of_nonneg (ex5Weight_mem (p := p) (φ k)).1.le]
      exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _)
        (ex5Weight_mem (p := p) (φ k)).1.le
    have hdir : ∫ x, f x ∂(diracProba (0 : ℝ) : Measure ℝ) = f 0 := by
      change ∫ x, f x ∂(Measure.dirac (0 : ℝ)) = f 0
      exact integral_dirac f 0
    simpa only [hint, hdir, add_zero] using h0_lim.add h1_lim
  rw [← toProbabilityMeasure_diracWasserstein p 0] at hdirac_weak
  have hμ_eq : μ = diracWasserstein p 0 :=
    WassersteinSpace.ext (tendsto_nhds_unique hweak hdirac_weak)
  have hdist1 (k : ℕ) : dist (diracWasserstein p 0) (ex5Geodesic p (φ k) 1) = 1 := by
    refine (isUnitSpeedGeodesic_ex5Geodesic hp (φ k)).dist_source_apply ⟨zero_le_one, ?_⟩
    rw [dist_dirac_zero_ex5Seq hp (φ k)]
    linarith [Nat.cast_nonneg (α := ℝ) (φ k)]
  have hdist_lim : Tendsto (fun k ↦ dist (diracWasserstein p 0) (ex5Geodesic p (φ k) 1)) atTop
      (𝓝 (dist (diracWasserstein p 0) μ)) :=
    (tendsto_const_nhds (x := diracWasserstein p 0)).dist hlim
  rw [hμ_eq, dist_self] at hdist_lim
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds.congr fun k ↦ (hdist1 k).symm)
    hdist_lim)

/-- For `1 < p < ∞`, `ex5Seq p` fails the `(CS)` condition (`Example \ref{ex5}`). -/
theorem not_satisfiesCSCondition_ex5Seq {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp : p ≠ ∞) :
    ¬ SatisfiesCSCondition (ex5Seq p) := by
  intro hcs
  obtain ⟨σ, ω₀, μ, hσ, hdiv, hμ, _, z, φ, hφ, hlim⟩ := hcs
  have hex := (satisfiesCSCondition_wasserstein_invariant hp1 hp σ 1 hσ one_pos ω₀
    (diracWasserstein p 0) (ex5Seq p) hdiv μ (ex5Geodesic p) hμ
    (fun n ↦ isUnitSpeedGeodesic_ex5Geodesic hp n)).1 ⟨z, φ, hφ, hlim⟩
  exact not_exists_tendsto_ex5Geodesic_one hp hex

/-- For `1 < p < ∞`, `ex5Seq p` fails `SatisfiesRelCompactCSCondition` (`Example \ref{ex5}`). -/
theorem not_satisfiesRelCompactCSCondition_ex5Seq {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp : p ≠ ∞) : ¬ SatisfiesRelCompactCSCondition (ex5Seq p) :=
  fun h ↦ not_satisfiesCSCondition_ex5Seq hp1 hp h.satisfiesCSCondition

/-- The singleton sequence `{ex5Seq p n}` diverges to infinity yet fails closed-set `(CS)`
(`Example L855`). -/
theorem isInfinityDivergingSets_ex855Sets {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    IsInfinityDivergingSets (fun n ↦ ({ex5Seq p n} : Set (WassersteinSpace p ℝ))) := by
  have : Nonempty (WassersteinSpace p ℝ) := ⟨diracWasserstein p 0⟩
  refine isInfinityDivergingSets_iff_exists.2 ⟨fun n ↦ ⟨ex5Seq p n, rfl⟩,
    fun _ ↦ isClosed_singleton, diracWasserstein p 0, ?_⟩
  simp_rw [Metric.infDist_singleton, dist_dirac_zero_ex5Seq hp]
  exact tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))

/-- The singleton sequence `{ex5Seq p n}` fails the closed-set `(CS)` condition (`Example L855`).
-/
theorem not_satisfiesClosedSetCSCondition_ex855Sets {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp : p ≠ ∞) :
    ¬ SatisfiesClosedSetCSCondition (fun n ↦ ({ex5Seq p n} : Set (WassersteinSpace p ℝ))) := by
  intro h
  obtain ⟨z, hz, -, hcs⟩ := h.2 (diracWasserstein p 0)
  have hzeq : z = ex5Seq p := funext fun n ↦ mem_singleton_iff.1 (hz n)
  exact not_satisfiesCSCondition_ex5Seq hp1 hp (hzeq ▸ hcs)

/-- Counterexample to the unguarded Dirac-sphere definition `K_n = {δ_x | W_2(δ_x, ω_0) = n}` at
`ω_0 = (1/2) δ_0 + (1/2) δ_4` (`Example L856` erratum): both `K_0` and `K_1` are empty. -/
theorem ex856Sets_empty :
    let ω₀ : WassersteinSpace 2 ℝ :=
      twoPointWasserstein 2 (w := (1 / 2 : ℝ)) (mem_Icc_of_Ioc ⟨by norm_num, by norm_num⟩) 0 4
    {diracWasserstein 2 x | (x : ℝ) (_ : dist (diracWasserstein 2 x) ω₀ = 0)} = ∅ ∧
      {diracWasserstein 2 x | (x : ℝ) (_ : dist (diracWasserstein 2 x) ω₀ = 1)} = ∅ := by
  intro ω₀
  have hge (x : ℝ) : 2 ≤ dist (diracWasserstein 2 x) ω₀ := by
    have hed : (4 : ℝ≥0∞) ≤ edist (diracWasserstein 2 x) ω₀ ^ (2 : ℝ) := by
      rw [WassersteinSpace.edist_def]
      have h2 := TauCeti.wassersteinEDist_rpow_eq_lintegral_rpow_enorm_quantile_sub
        (p := 2) Fact.out (pm (diracWasserstein 2 x)) (pm ω₀)
      rw [ENNReal.toReal_ofNat] at h2
      change TauCeti.wassersteinEDist 2 (pm (diracWasserstein 2 x)) (pm ω₀) ^ (2 : ℝ) = _ at h2
      rw [h2]
      have hsub : Ioo (0 : ℝ) (1 / 2) ∪ Ioo ((1 / 2 : ℝ)) 1 ⊆ Ioo (0 : ℝ) 1 :=
        union_subset (Ioo_subset_Ioo_right (by norm_num)) (Ioo_subset_Ioo_left (by norm_num))
      have hdisj : Disjoint (Ioo (0 : ℝ) (1 / 2)) (Ioo ((1 / 2 : ℝ)) 1) := by
        rw [Set.disjoint_iff_inter_eq_empty]
        ext t; simp only [mem_inter_iff, mem_Ioo, mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, h1⟩, ⟨h2, _⟩⟩; linarith
      have h1 : ENNReal.ofReal (1 / 2 * x ^ 2) ≤
          ∫⁻ t in Ioo (0 : ℝ) (1 / 2),
            ‖(pm (diracWasserstein 2 x)).quantile t - (pm ω₀).quantile t‖ₑ ^ (2 : ℝ) := by
        have hcongr : ∫⁻ t in Ioo (0 : ℝ) (1 / 2),
            ‖(pm (diracWasserstein 2 x)).quantile t - (pm ω₀).quantile t‖ₑ ^ (2 : ℝ) =
            ∫⁻ _ in Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal (x ^ 2) := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
          have hq1 : (pm (diracWasserstein 2 x)).quantile t = x := by
            rw [pm_diracWasserstein]; exact Measure.quantile_dirac x ht.1 (by linarith [ht.2])
          have hq2 : (pm ω₀).quantile t = 0 := by
            dsimp [ω₀]
            rw [quantile_twoPointWasserstein_zero (w := 1 / 2) ⟨by norm_num, by norm_num⟩
              (by norm_num : (0 : ℝ) ≤ 4) ⟨ht.1, by linarith [ht.2]⟩]
            simp only [show t ≤ 1 - (1 / 2 : ℝ) by linarith [ht.2], ↓reduceIte]
          rw [hq1, hq2, sub_zero, Real.eNorm_eq_ofReal_abs,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
            show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
        rw [hcongr, setLIntegral_const, Real.volume_Ioo, sub_zero,
          ← ENNReal.ofReal_mul (by positivity), mul_comm]
      have h2 : ENNReal.ofReal (1 / 2 * (x - 4) ^ 2) ≤
          ∫⁻ t in Ioo ((1 / 2 : ℝ)) 1,
            ‖(pm (diracWasserstein 2 x)).quantile t - (pm ω₀).quantile t‖ₑ ^ (2 : ℝ) := by
        have hcongr : ∫⁻ t in Ioo ((1 / 2 : ℝ)) 1,
            ‖(pm (diracWasserstein 2 x)).quantile t - (pm ω₀).quantile t‖ₑ ^ (2 : ℝ) =
            ∫⁻ _ in Ioo ((1 / 2 : ℝ)) 1, ENNReal.ofReal ((x - 4) ^ 2) := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
          have hq1 : (pm (diracWasserstein 2 x)).quantile t = x := by
            rw [pm_diracWasserstein]; exact Measure.quantile_dirac x (by linarith [ht.1]) ht.2.le
          have hq2 : (pm ω₀).quantile t = 4 := by
            dsimp [ω₀]
            rw [quantile_twoPointWasserstein_zero (w := 1 / 2) ⟨by norm_num, by norm_num⟩
              (by norm_num : (0 : ℝ) ≤ 4) ⟨by linarith [ht.1], ht.2⟩]
            simp only [show ¬ t ≤ 1 - (1 / 2 : ℝ) by linarith [ht.1], ↓reduceIte]
          rw [hq1, hq2, Real.eNorm_eq_ofReal_abs,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
            show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
        rw [hcongr, setLIntegral_const, Real.volume_Ioo, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
          ← ENNReal.ofReal_mul (by positivity), mul_comm]
      have hsum : ENNReal.ofReal (1 / 2 * x ^ 2 + 1 / 2 * (x - 4) ^ 2) ≤
          ∫⁻ t in Ioo (0 : ℝ) 1,
            ‖(pm (diracWasserstein 2 x)).quantile t - (pm ω₀).quantile t‖ₑ ^ (2 : ℝ) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity)]
        calc ENNReal.ofReal (1 / 2 * x ^ 2) + ENNReal.ofReal (1 / 2 * (x - 4) ^ 2)
            ≤ (∫⁻ t in Ioo (0 : ℝ) (1 / 2), _) + (∫⁻ t in Ioo ((1 / 2 : ℝ)) 1, _) :=
              add_le_add h1 h2
          _ = ∫⁻ t in Ioo (0 : ℝ) (1 / 2) ∪ Ioo ((1 / 2 : ℝ)) 1, _ :=
              (lintegral_union measurableSet_Ioo hdisj).symm
          _ ≤ ∫⁻ t in Ioo (0 : ℝ) 1, _ := lintegral_mono_set hsub
      calc (4 : ℝ≥0∞)
          = ENNReal.ofReal 4 := by norm_num
        _ ≤ ENNReal.ofReal (1 / 2 * x ^ 2 + 1 / 2 * (x - 4) ^ 2) :=
            ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (x - 2)])
        _ ≤ ∫⁻ t in Ioo (0 : ℝ) 1,
              ‖(pm (diracWasserstein 2 x)).quantile t - (pm ω₀).quantile t‖ₑ ^ (2 : ℝ) := hsum
    have hr : (4 : ℝ) ≤ dist (diracWasserstein 2 x) ω₀ ^ 2 := by
      rw [← ENNReal.ofReal_le_ofReal_iff (sq_nonneg _), ENNReal.ofReal_pow dist_nonneg 2,
        ← edist_dist]
      simpa [ENNReal.rpow_natCast] using hed
    nlinarith [dist_nonneg (x := diracWasserstein 2 x) (y := ω₀)]
  constructor <;> refine eq_empty_of_forall_notMem fun μ hμ ↦ ?_
  · obtain ⟨x, hx, rfl⟩ := hμ; linarith [hge x]
  · obtain ⟨x, hx, rfl⟩ := hμ; linarith [hge x]

/-- Repaired Dirac sphere sequence `K'_n = {δ_x | W_p(δ_x, ω₀) = n + W_p(δ_{x₀}, ω₀)}`
(`Example L856`). -/
def repairedDiracLevelSets {X : Type*} [MetricSpace X] [CompleteSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (ω₀ : WassersteinSpace p X) (x₀ : X) (n : ℕ) : Set (WassersteinSpace p X) :=
  {diracWasserstein p x |
    (x : X) (_ : dist (diracWasserstein p x) ω₀ = (n : ℝ) + dist (diracWasserstein p x₀) ω₀)}

/-- Definitional unfolding of `repairedDiracLevelSets`. -/
theorem repairedDiracLevelSets_def {X : Type*} [MetricSpace X] [CompleteSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (ω₀ : WassersteinSpace p X) (x₀ : X) (n : ℕ) :
    repairedDiracLevelSets p ω₀ x₀ n = {diracWasserstein p x |
      (x : X) (_ : dist (diracWasserstein p x) ω₀ = (n : ℝ) + dist (diracWasserstein p x₀) ω₀)} :=
  rfl

/-- Over an unbounded complete separable locally compact length space `X`, `repairedDiracLevelSets`
is nonempty, compact, diverging, and satisfies the closed-set `(CS)` condition (`Example L856`). -/
theorem satisfiesClosedSetCSCondition_repairedDiracLevelSets {X : Type*} [MetricSpace X]
    [CompleteSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [LocallyCompactSpace X] [TauCeti.IsLengthSpace X]
    (hunb : ¬ Bornology.IsBounded (Set.univ : Set X)) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ω₀ : WassersteinSpace p X) (x₀ : X) :
    SatisfiesClosedSetCSCondition (repairedDiracLevelSets p ω₀ x₀) := by
  have : ProperSpace X := TauCeti.IsLengthSpace.properSpace_of_locallyCompactSpace
  have : TauCeti.IsGeodesicSpace X := TauCeti.IsLengthSpace.isGeodesicSpace_of_properSpace
  have hiso : Isometry (diracWasserstein p : X → WassersteinSpace p X) := isometry_diracWasserstein
  have hne (n : ℕ) : (repairedDiracLevelSets p ω₀ x₀ n).Nonempty := by
    let R : ℝ := (n : ℝ) + 2 * dist (diracWasserstein p x₀) ω₀
    have hR0 : 0 ≤ R := by positivity
    obtain ⟨y, hy_sph⟩ := nonempty_sphere_of_not_isBounded hunb x₀ hR0
    have hdy_x₀ : dist x₀ y = R := by rw [dist_comm]; exact Metric.mem_sphere.1 hy_sph
    have hdy_ω₀ : (n : ℝ) + dist (diracWasserstein p x₀) ω₀ ≤ dist (diracWasserstein p y) ω₀ := by
      have htri := dist_triangle (diracWasserstein p x₀) ω₀ (diracWasserstein p y)
      rw [hiso.dist_eq, hdy_x₀, dist_comm ω₀] at htri
      dsimp [R] at htri; linarith
    obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x₀ y
    have hcont : ContinuousOn (fun t ↦ dist (diracWasserstein p (γ t)) ω₀) (Icc 0 1) :=
      (continuous_id.dist continuous_const).comp_continuousOn
        (hiso.continuous.comp_continuousOn hγ.continuousOn)
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc zero_le_one hcont (by
      rw [hγ.source, hγ.target]
      exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], hdy_ω₀⟩)
    exact ⟨diracWasserstein p (γ t), γ t, ht, rfl⟩
  have hcl (n : ℕ) : IsClosed (repairedDiracLevelSets p ω₀ x₀ n) := by
    have heq : repairedDiracLevelSets p ω₀ x₀ n = Set.range (diracWasserstein p : X →
        WassersteinSpace p X) ∩
        {ω : WassersteinSpace p X | dist ω ω₀ = (n : ℝ) + dist (diracWasserstein p x₀) ω₀} := by
      ext ω; constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, rfl⟩, hx⟩
      · rintro ⟨⟨x, rfl⟩, hx⟩; exact ⟨x, hx, rfl⟩
    rw [heq]
    exact hiso.isClosedEmbedding.isClosed_range.inter
      (isClosed_eq (continuous_id.dist continuous_const) continuous_const)
  have hcpt (n : ℕ) : IsCompact (repairedDiracLevelSets p ω₀ x₀ n) := by
    let R : ℝ := (n : ℝ) + 2 * dist (diracWasserstein p x₀) ω₀
    have hsub : repairedDiracLevelSets p ω₀ x₀ n ⊆
        diracWasserstein p '' Metric.closedBall x₀ R := by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨x, Metric.mem_closedBall.2 ?_, rfl⟩
      rw [← hiso.dist_eq]
      linarith [dist_triangle (diracWasserstein p x) ω₀ (diracWasserstein p x₀),
        dist_comm (diracWasserstein p x₀) ω₀]
    exact ((isCompact_closedBall x₀ R).image hiso.continuous).of_isClosed_subset (hcl n) hsub
  have hdiv : ∀ ω : WassersteinSpace p X,
      Tendsto (fun n ↦ Metric.infDist ω (repairedDiracLevelSets p ω₀ x₀ n)) atTop atTop := by
    intro ω
    refine tendsto_atTop_mono (fun n ↦ (Metric.le_infDist (hne n)).2 fun z hz ↦ ?_)
      (tendsto_natCast_atTop_atTop.atTop_add
        (tendsto_const_nhds (x := dist (diracWasserstein p x₀) ω₀ - dist ω ω₀)))
    obtain ⟨x, hx, rfl⟩ := hz
    have htri := dist_triangle (diracWasserstein p x) ω ω₀
    linarith [dist_comm ω (diracWasserstein p x)]
  refine ⟨⟨hne, hcl, hdiv⟩, fun ω ↦ ?_⟩
  have hex_min (n : ℕ) : ∃ z ∈ repairedDiracLevelSets p ω₀ x₀ n,
      dist ω z = Metric.infDist ω (repairedDiracLevelSets p ω₀ x₀ n) := by
    obtain ⟨z, hz, hmin⟩ := (hcpt n).exists_isMinOn (hne n)
      (continuous_const.dist continuous_id).continuousOn
    refine ⟨z, hz, le_antisymm ?_ (Metric.infDist_le_dist_of_mem hz)⟩
    exact (Metric.le_infDist (hne n)).2 fun w hw ↦ hmin hw
  choose z hz hdist_eq using hex_min
  choose x hx_eq hzx using hz
  have hdiv_x : Tendsto (fun n ↦ dist x₀ (x n)) atTop atTop := by
    refine tendsto_atTop_atTop.2 fun b ↦ ?_
    obtain ⟨N, hN⟩ := tendsto_atTop_atTop.1 (hdiv ω) (b + dist ω (diracWasserstein p x₀))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_comm, ← hiso.dist_eq, hzx n]
    linarith [hN n hn, hdist_eq n, dist_triangle ω (diracWasserstein p x₀) (z n),
      dist_comm (diracWasserstein p x₀) (z n)]
  have hcs_z : SatisfiesCSCondition z := by
    simpa only [hzx] using satisfiesCSCondition_diracWasserstein (p := p) hdiv_x
  refine ⟨z, fun n ↦ hzx n ▸ ⟨x n, hx_eq n, rfl⟩, ?_, hcs_z⟩
  simpa only [hdist_eq, sub_self] using tendsto_const_nhds

end CSExamples

/-! ### Concrete Non-Vacuity Witnesses on `P_2(ℝ)` (`Theorems \ref{The1.2}, \ref{Pro111}`,
Weak KAM, `Proposition \ref{Pro4.8}`) -/

section NonVacuity

/-- The Dirac ray `t ↦ δ_t` is an isometric ray in `P_2(ℝ)`. -/
private lemma isIsometricRay_dirac_two :
    Metric.IsIsometricRay (fun t : ℝ ↦ diracWasserstein 2 t) := by
  rw [Metric.isIsometricRay_iff]
  intro s _ t _
  rw [(isometry_diracWasserstein (p := 2)).dist_eq, Real.dist_eq]

/-- Concrete witness for `Theorem \ref{The1.2}`: the Busemann function along `t ↦ δ_t` in
`P_2(ℝ)` is a `dl_C`-function generated by `{δ_n}` satisfying closed-set `(CS)` and hence is a
strong metric viscosity solution on `P_2(ℝ)`. -/
theorem isStrongMetricViscositySolution_busemannRay_dirac_two :
    IsStrongMetricViscositySolution
      (Metric.busemannRay (fun t : ℝ ↦ diracWasserstein 2 t)) := by
  have hunb : ¬ Bornology.IsBounded (Set.univ : Set ℝ) := fun h ↦ by
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 h
    have := Metric.mem_closedBall.1 (hR (mem_univ (R + 1)))
    norm_num [Real.dist_eq] at this
    linarith [abs_nonneg (R + 1), le_abs_self (R + 1)]
  let H : ℕ → Set (WassersteinSpace 2 ℝ) := fun n ↦ {diracWasserstein 2 (n : ℝ)}
  have hne (n : ℕ) : (H n).Nonempty := ⟨diracWasserstein 2 (n : ℝ), rfl⟩
  have hcl (n : ℕ) : IsClosed (H n) := isClosed_singleton
  have hdiv : ∀ ω : WassersteinSpace 2 ℝ, Tendsto (fun n ↦ Metric.infDist ω (H n)) atTop atTop :=
    fun ω ↦ by
      simp_rw [H, Metric.infDist_singleton]
      refine tendsto_atTop_mono' atTop (.of_forall fun n ↦ ?_)
        (tendsto_natCast_atTop_atTop.atTop_add
          (tendsto_const_nhds (x := -dist ω (diracWasserstein 2 0))))
      have htri := dist_triangle (diracWasserstein 2 0) ω (diracWasserstein 2 (n : ℝ))
      rw [(isometry_diracWasserstein (p := 2)).dist_eq, Real.dist_eq, zero_sub, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg n)] at htri
      linarith [dist_comm ω (diracWasserstein 2 0)]
  have hcs : SatisfiesClosedSetCSCondition H := by
    refine ⟨⟨hne, hcl, hdiv⟩, fun ω ↦ ?_⟩
    refine ⟨fun n ↦ diracWasserstein 2 (n : ℝ), fun _ ↦ rfl, by
      simp [H, Metric.infDist_singleton], ?_⟩
    exact satisfiesCSCondition_diracWasserstein (p := 2) (x₀ := 0) (by
      simpa [Real.dist_eq, Nat.cast_nonneg] using tendsto_natCast_atTop_atTop)
  have hlim : ∀ ω : WassersteinSpace 2 ℝ,
      Tendsto (fun n ↦ Metric.infDist ω (H n) - (n : ℝ)) atTop
        (𝓝 (Metric.busemannRay (fun t : ℝ ↦ diracWasserstein 2 t) ω)) := fun ω ↦ by
    simp_rw [H, Metric.infDist_singleton]
    exact (Metric.tendsto_dist_sub_busemannRay isIsometricRay_dirac_two ω).comp
      tendsto_natCast_atTop_atTop
  exact isStrongMetricViscositySolution_dlC_of_closedSetCSCondition
    (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top hcs hlim

/-- Concrete witness for `Theorem \ref{Pro111}`: the Wasserstein lift of `x ↦ -x` is a strong
metric viscosity solution on `P_2(ℝ)`. -/
theorem isStrongMetricViscositySolution_liftWasserstein_neg_id :
    IsStrongMetricViscositySolution
      (liftWasserstein (fun x : ℝ ↦ -x) : WassersteinSpace 2 ℝ → ℝ) := by
  have hunb : ¬ Bornology.IsBounded (Set.univ : Set ℝ) := fun h ↦ by
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 h
    have := Metric.mem_closedBall.1 (hR (mem_univ (R + 1)))
    norm_num [Real.dist_eq] at this
    linarith [abs_nonneg (R + 1), le_abs_self (R + 1)]
  have hlip : LipschitzWith 1 (fun x : ℝ ↦ -x) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by simp [Real.dist_eq]
  have hvis : IsMetricViscositySolution (fun x : ℝ ↦ -x) := by
    refine ⟨(locallyLipschitzWithOneOn_of_lipschitzOnWith isOpen_univ
      hlip.lipschitzOnWith).locallyLipschitzOn, fun y _ ↦ le_antisymm
      (ennrealLocalSlopeOn_le_of_lipschitzOnWith hlip.lipschitzOnWith
        (nhdsWithin_le_nhds univ_mem) (mem_univ y)) ?_⟩
    rw [ennrealLocalSlopeOn_def]
    refine le_limsup_of_frequently_le ?_ (by isBoundedDefault)
    rw [Filter.frequently_iff]
    intro V hV
    obtain ⟨r, hr, hr_sub⟩ :=
      (Metric.nhds_basis_ball.inf_principal ((Set.univ : Set ℝ) \ {y})).mem_iff.1 hV
    refine ⟨y + r / 2, hr_sub ⟨Metric.mem_ball.2 (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]; exact half_lt_self hr),
      mem_univ _, ne_of_gt (by linarith)⟩, ?_⟩
    rw [edist_dist, Real.dist_eq, sub_add_cancel_left, abs_neg, abs_of_pos (half_pos hr)]
    simp [ENNReal.div_self (ENNReal.ofReal_pos.2 (half_pos hr)).ne' ENNReal.ofReal_ne_top]
  exact isStrongMetricViscositySolution_liftWasserstein hunb ENNReal.ofNat_ne_top hvis

/-- Concrete witness for the Weak KAM uniqueness proposition and `Proposition \ref{Pro4.8}` on
`P_2(ℝ)`: `t ↦ δ_t` is a unit-speed negative gradient ray of `liftWasserstein (fun x ↦ -x)`, any
unit-speed negative gradient ray starting at `δ_1` equals `t ↦ δ_{t + 1}`, and the Busemann
infimum representation evaluates to `0` at `δ_0`. -/
theorem liftWasserstein_neg_id_weakKAM_and_busemann_witness :
    (∀ (γt : ℝ → WassersteinSpace 2 ℝ),
      IsUnitSpeedNegativeGradientRay
        (liftWasserstein (fun x : ℝ ↦ -x) : WassersteinSpace 2 ℝ → ℝ) γt →
      γt 0 = diracWasserstein 2 1 →
      ∀ t ≥ 0, γt t = diracWasserstein 2 (t + 1)) ∧
    (0 : ℝ) = ⨅ γ : {γ : ℝ → WassersteinSpace 2 ℝ //
      IsUnitSpeedNegativeGradientRay
        (liftWasserstein (fun x : ℝ ↦ -x) : WassersteinSpace 2 ℝ → ℝ) γ},
      liftWasserstein (fun x : ℝ ↦ -x) (γ.1 0) + Metric.busemannRay γ.1 (diracWasserstein 2 0) := by
  let u : WassersteinSpace 2 ℝ → ℝ := liftWasserstein (fun x : ℝ ↦ -x)
  let γ : ℝ → WassersteinSpace 2 ℝ := fun t ↦ diracWasserstein 2 t
  have hu_sol := isStrongMetricViscositySolution_liftWasserstein_neg_id
  have hγ_ray : IsUnitSpeedRay γ := isUnitSpeedRay_iff_isIsometricRay.2 isIsometricRay_dirac_two
  have hu_dirac (t : ℝ) : u (γ t) = -t := by
    change ∫ x, (-x) ∂(pm (diracWasserstein 2 t)) = -t
    rw [pm_diracWasserstein, integral_dirac (fun x : ℝ ↦ -x) t]
  have hγ_ng : IsUnitSpeedNegativeGradientRay u γ := by
    refine (isUnitSpeedNegativeGradientRay_def u γ).mpr ⟨hγ_ray, fun t₁ ht₁ t₂ ht₂ hle ↦ ?_⟩
    rw [hu_dirac, hu_dirac, Metric.isIsometricRay_iff.1 isIsometricRay_dirac_two ht₂ ht₁,
      abs_of_nonneg (sub_nonneg.2 hle)]
    ring
  have hnb : (geodesicPaths ℝ).IsNonbranchingGeodesics :=
    TauCeti.isNonbranchingGeodesics_geodesicPaths
  refine ⟨fun γt hγt hγt0 t ht ↦ ?_, ?_⟩
  · exact unique_subray_of_isStrongMetricViscositySolution hnb (by norm_num : (1 : ℝ≥0∞) < 2)
      ENNReal.ofNat_ne_top hu_sol hγ_ng one_pos hγt hγt0 t ht
  · have hrep := isStrongMetricViscositySolution_eq_iInf_busemannRay hu_sol (diracWasserstein 2 0)
    have h0 : u (diracWasserstein 2 0) = 0 := by simpa only [γ, neg_zero] using hu_dirac 0
    change u (diracWasserstein 2 0) = _ at hrep
    rwa [h0] at hrep

end NonVacuity

/-! ### Non-Uniqueness of Optimal Couplings and Endpoint Plans (`Lemma \ref{Lem3.10}` Erratum) -/

section Lem310Counterexample

open scoped unitInterval

private lemma eLpNorm_edist_sq_twoPoint_coupling
    {a₀ a₁ b₀ b₁ : EuclideanSpace ℝ (Fin 2)}
    (hdist : ∀ x ∈ ({a₀, a₁} : Set (EuclideanSpace ℝ (Fin 2))),
      ∀ y ∈ ({b₀, b₁} : Set (EuclideanSpace ℝ (Fin 2))), dist x y = 1)
    {μ ν : WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2))}
    (hμ : pm μ = (2⁻¹ : ℝ≥0∞) • Measure.dirac a₀ + (2⁻¹ : ℝ≥0∞) • Measure.dirac a₁)
    (hν : pm ν = (2⁻¹ : ℝ≥0∞) • Measure.dirac b₀ + (2⁻¹ : ℝ≥0∞) • Measure.dirac b₁)
    {π : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))}
    (hπ : TauCeti.IsCoupling π (pm μ) (pm ν)) :
    eLpNorm (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ edist z.1 z.2) 2 π =
      1 := by
  have hprob : IsProbabilityMeasure π := ⟨by rw [← Measure.fst_univ, hπ.fst_eq, measure_univ]⟩
  have hmA : MeasurableSet ({a₀, a₁} : Set (EuclideanSpace ℝ (Fin 2))) :=
    (measurableSet_singleton a₁).insert a₀
  have hmB : MeasurableSet ({b₀, b₁} : Set (EuclideanSpace ℝ (Fin 2))) :=
    (measurableSet_singleton b₁).insert b₀
  have hae1 : ∀ᵐ z ∂π, z.1 ∈ ({a₀, a₁} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [ae_iff]
    change π (Prod.fst ⁻¹' ({a₀, a₁} : Set (EuclideanSpace ℝ (Fin 2)))ᶜ) = 0
    rw [← Measure.fst_apply hmA.compl, hπ.fst_eq, hμ]
    simp
  have hae2 : ∀ᵐ z ∂π, z.2 ∈ ({b₀, b₁} : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [ae_iff]
    change π (Prod.snd ⁻¹' ({b₀, b₁} : Set (EuclideanSpace ℝ (Fin 2)))ᶜ) = 0
    rw [← Measure.snd_apply hmB.compl, hπ.snd_eq, hν]
    simp
  have hae : ∀ᵐ z ∂π, edist z.1 z.2 = 1 :=
    (hae1.and hae2).mono fun z ⟨hz1, hz2⟩ ↦ by
      rw [edist_dist, hdist z.1 hz1 z.2 hz2, ENNReal.ofReal_one]
  rw [eLpNorm_congr_ae (g := fun _ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      (1 : ℝ≥0∞)) (hae.mono fun z hz ↦ by simp [hz]),
    eLpNorm_const (1 : ℝ≥0∞) two_ne_zero (IsProbabilityMeasure.ne_zero π)]
  simp [measure_univ]

/-- Non-uniqueness of optimal couplings and geodesic dynamic endpoint laws `(e_0, e_1)_# α`
in `P_2(ℝ²)` (`Lemma \ref{Lem3.10}` proof erratum, lines 796–797 of `main.tex`): over the complete,
separable, locally compact, non-compact geodesic space `EuclideanSpace ℝ (Fin 2)` with `p = 2 > 1`,
two distinct unit-speed geodesics `γ₁ ≠ γ₂` joining `μ` and `ν` admit geodesic dynamic plans
`α₁, α₂` whose endpoint laws `α₁.endpointLaw ≠ α₂.endpointLaw` are distinct optimal couplings. -/
theorem exists_ne_endpointLaw_isUnitSpeedGeodesic_wassersteinSpace :
    ∃ (μ ν : WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2)))
      (γ₁ γ₂ : ℝ → WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2)))
      (α₁ α₂ : Measure C(unitInterval, EuclideanSpace ℝ (Fin 2))),
      dist μ ν = 1 ∧
      IsUnitSpeedGeodesic γ₁ μ ν ∧ IsUnitSpeedGeodesic γ₂ μ ν ∧
      IsProbabilityMeasure α₁ ∧ IsProbabilityMeasure α₂ ∧
      (∀ᵐ c ∂α₁, c ∈ geodesicPaths (EuclideanSpace ℝ (Fin 2))) ∧
      (∀ᵐ c ∂α₂, c ∈ geodesicPaths (EuclideanSpace ℝ (Fin 2))) ∧
      (∀ t : unitInterval, α₁.timeMarginal t =
        ((γ₁ t : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) :
          Measure (EuclideanSpace ℝ (Fin 2)))) ∧
      (∀ t : unitInterval, α₂.timeMarginal t =
        ((γ₂ t : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) :
          Measure (EuclideanSpace ℝ (Fin 2)))) ∧
      TauCeti.IsOptimalCoupling (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        edist z.1 z.2 ^ (2 : ℝ)) α₁.endpointLaw
        ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) : Measure (EuclideanSpace ℝ (Fin 2)))
        ((ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) :
          Measure (EuclideanSpace ℝ (Fin 2))) ∧
      TauCeti.IsOptimalCoupling (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        edist z.1 z.2 ^ (2 : ℝ)) α₂.endpointLaw
        ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) : Measure (EuclideanSpace ℝ (Fin 2)))
        ((ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) :
          Measure (EuclideanSpace ℝ (Fin 2))) ∧
      α₁.endpointLaw ≠ α₂.endpointLaw ∧ γ₁ ≠ γ₂ := by
  let E := EuclideanSpace ℝ (Fin 2)
  let a₀ : E := WithLp.toLp 2 ![0, 0]
  let a₁ : E := WithLp.toLp 2 ![1, 1]
  let b₀ : E := WithLp.toLp 2 ![0, 1]
  let b₁ : E := WithLp.toLp 2 ![1, 0]
  have hdist : ∀ x ∈ ({a₀, a₁} : Set E), ∀ y ∈ ({b₀, b₁} : Set E), dist x y = 1 := by
    intro x hx y hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      · rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
        norm_num [a₀, a₁, b₀, b₁, Real.dist_eq]
  let mμ : Measure E := (2⁻¹ : ℝ≥0∞) • Measure.dirac a₀ + (2⁻¹ : ℝ≥0∞) • Measure.dirac a₁
  let mν : Measure E := (2⁻¹ : ℝ≥0∞) • Measure.dirac b₀ + (2⁻¹ : ℝ≥0∞) • Measure.dirac b₁
  have hpμ : IsProbabilityMeasure mμ := ⟨by
    simp only [mμ, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
      ENNReal.inv_two_add_inv_two]⟩
  have hpν : IsProbabilityMeasure mν := ⟨by
    simp only [mν, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
      ENNReal.inv_two_add_inv_two]⟩
  have hmμ : TauCeti.HasFiniteMoment 2 mμ := by
    classical
    refine TauCeti.hasFiniteMoment_of_ae_mem_finset (s := {a₀, a₁}) a₀ (mem_ae_iff.2 ?_)
    simp [mμ]
  have hmν : TauCeti.HasFiniteMoment 2 mν := by
    classical
    refine TauCeti.hasFiniteMoment_of_ae_mem_finset (s := {b₀, b₁}) b₀ (mem_ae_iff.2 ?_)
    simp [mν]
  let μ : WassersteinSpace 2 E := WassersteinSpace.mk ⟨mμ, hpμ⟩ hmμ
  let ν : WassersteinSpace 2 E := WassersteinSpace.mk ⟨mν, hpν⟩ hmν
  have hμ_coe : pm μ = mμ := congrArg ProbabilityMeasure.toMeasure (WassersteinSpace.coe_mk _ _)
  have hν_coe : pm ν = mν := congrArg ProbabilityMeasure.toMeasure (WassersteinSpace.coe_mk _ _)
  let π₁ : Measure (E × E) :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (a₀, b₀) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (a₁, b₁)
  let π₂ : Measure (E × E) :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (a₀, b₁) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (a₁, b₀)
  have hpπ₁ : IsProbabilityMeasure π₁ := ⟨by
    simp only [π₁, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
      ENNReal.inv_two_add_inv_two]⟩
  have hpπ₂ : IsProbabilityMeasure π₂ := ⟨by
    simp only [π₂, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one,
      ENNReal.inv_two_add_inv_two]⟩
  have hcπ₁ : TauCeti.IsCoupling π₁ (pm μ) (pm ν) :=
    ⟨Measure.ext fun A hA ↦ by
      rw [Measure.fst_apply hA, hμ_coe]
      dsimp only [mμ, π₁]
      rw [add_apply, add_apply, smul_apply, smul_apply, smul_apply, smul_apply,
        Measure.dirac_apply' _ (measurable_fst hA), Measure.dirac_apply' _ (measurable_fst hA),
        Measure.dirac_apply' _ hA, Measure.dirac_apply' _ hA]
      rfl,
     Measure.ext fun A hA ↦ by
      rw [Measure.snd_apply hA, hν_coe]
      dsimp only [mν, π₁]
      rw [add_apply, add_apply, smul_apply, smul_apply, smul_apply, smul_apply,
        Measure.dirac_apply' _ (measurable_snd hA), Measure.dirac_apply' _ (measurable_snd hA),
        Measure.dirac_apply' _ hA, Measure.dirac_apply' _ hA]
      rfl⟩
  have hcπ₂ : TauCeti.IsCoupling π₂ (pm μ) (pm ν) :=
    ⟨Measure.ext fun A hA ↦ by
      rw [Measure.fst_apply hA, hμ_coe]
      dsimp only [mμ, π₂]
      rw [add_apply, add_apply, smul_apply, smul_apply, smul_apply, smul_apply,
        Measure.dirac_apply' _ (measurable_fst hA), Measure.dirac_apply' _ (measurable_fst hA),
        Measure.dirac_apply' _ hA, Measure.dirac_apply' _ hA]
      rfl,
     Measure.ext fun A hA ↦ by
      rw [Measure.snd_apply hA, hν_coe]
      dsimp only [mν, π₂]
      rw [add_apply, add_apply, smul_apply, smul_apply, smul_apply, smul_apply,
        Measure.dirac_apply' _ (measurable_snd hA), Measure.dirac_apply' _ (measurable_snd hA),
        Measure.dirac_apply' _ hA, Measure.dirac_apply' _ hA]
      exact add_comm _ _⟩
  have hnorm₁ : eLpNorm (fun z : E × E ↦ edist z.1 z.2) 2 π₁ = 1 :=
    eLpNorm_edist_sq_twoPoint_coupling hdist hμ_coe hν_coe hcπ₁
  have hnorm₂ : eLpNorm (fun z : E × E ↦ edist z.1 z.2) 2 π₂ = 1 :=
    eLpNorm_edist_sq_twoPoint_coupling hdist hμ_coe hν_coe hcπ₂
  obtain ⟨π₀, hcπ₀, hoptπ₀⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
    two_ne_zero ENNReal.ofNat_ne_top (pm μ) (pm ν)
    (TauCeti.exists_isCoupling_of_wassersteinEDist_ne_top
      (WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ ν))
  have hw_eq : TauCeti.wassersteinEDist 2 (pm μ) (pm ν) = 1 := by
    rw [← hoptπ₀]
    exact eLpNorm_edist_sq_twoPoint_coupling hdist hμ_coe hν_coe hcπ₀
  have hdist_eq : dist μ ν = 1 := by
    rw [dist_edist, WassersteinSpace.edist_def]
    change (TauCeti.wassersteinEDist 2 (pm μ) (pm ν)).toReal = 1
    rw [hw_eq, ENNReal.toReal_one]
  have hopt₁ : TauCeti.IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ))
      π₁ (pm μ) (pm ν) :=
    (TauCeti.isOptimalCoupling_edist_rpow_iff measurable_edist two_ne_zero
      ENNReal.ofNat_ne_top).2 ⟨hcπ₁, by rw [hnorm₁, hw_eq]⟩
  have hopt₂ : TauCeti.IsOptimalCoupling (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ))
      π₂ (pm μ) (pm ν) :=
    (TauCeti.isOptimalCoupling_edist_rpow_iff measurable_edist two_ne_zero
      ENNReal.ofNat_ne_top).2 ⟨hcπ₂, by rw [hnorm₂, hw_eq]⟩
  obtain ⟨γ₁, hγ₁_seg, hγ₁_t⟩ := TauCeti.WassersteinSpace.exists_isGeodesicSegment_map_smul_add_smul
    hcπ₁ (by rw [hnorm₁, hw_eq])
  obtain ⟨γ₂, hγ₂_seg, hγ₂_t⟩ := TauCeti.WassersteinSpace.exists_isGeodesicSegment_map_smul_add_smul
    hcπ₂ (by rw [hnorm₂, hw_eq])
  have hgeo_unit {γ : ℝ → WassersteinSpace 2 E} (hseg : TauCeti.IsGeodesicSegment γ μ ν) :
      IsUnitSpeedGeodesic γ μ ν :=
    ⟨hseg.source, hdist_eq ▸ hseg.target, fun s hs t ht ↦ by
      rw [hdist_eq] at hs ht; simpa [hdist_eq] using hseg.dist_eq s hs t ht⟩
  let α₁ : Measure C(I, E) := π₁.map TauCeti.segmentPath
  let α₂ : Measure C(I, E) := π₂.map TauCeti.segmentPath
  have hpα₁ : IsProbabilityMeasure α₁ :=
    ⟨by rw [Measure.map_apply TauCeti.segmentPath.continuous.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hpα₂ : IsProbabilityMeasure α₂ :=
    ⟨by rw [Measure.map_apply TauCeti.segmentPath.continuous.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hmα₁ (t : I) : α₁.timeMarginal t = pm (γ₁ t) := by
    rw [Measure.timeMarginal_map_segmentPath]
    exact (hγ₁_t t.1 t.2).symm
  have hmα₂ (t : I) : α₂.timeMarginal t = pm (γ₂ t) := by
    rw [Measure.timeMarginal_map_segmentPath]
    exact (hγ₂_t t.1 t.2).symm
  have hend₁ : α₁.endpointLaw = π₁ := Measure.endpointLaw_map_segmentPath π₁
  have hend₂ : α₂.endpointLaw = π₂ := Measure.endpointLaw_map_segmentPath π₂
  have hne_end : α₁.endpointLaw ≠ α₂.endpointLaw := by
    intro h
    rw [hend₁, hend₂] at h
    have heval := congrArg (fun m : Measure (E × E) ↦ m {(a₀, b₀)}) h
    have h01 : (a₀, b₁) ≠ (a₀, b₀) := fun heq ↦ by
      have h1 := congrArg (fun p : E × E ↦ p.2 0) heq; norm_num [b₀, b₁] at h1
    have h10 : (a₁, b₀) ≠ (a₀, b₀) := fun heq ↦ by
      have h1 := congrArg (fun p : E × E ↦ p.1 0) heq; norm_num [a₀, a₁] at h1
    have h11 : (a₁, b₁) ≠ (a₀, b₀) := fun heq ↦ by
      have h1 := congrArg (fun p : E × E ↦ p.1 0) heq; norm_num [a₀, a₁] at h1
    dsimp only [π₁, π₂] at heval
    rw [add_apply, add_apply, smul_apply, smul_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton (a₀, b₀)),
      Measure.dirac_apply' _ (measurableSet_singleton (a₀, b₀)),
      Measure.dirac_apply' _ (measurableSet_singleton (a₀, b₀)),
      Measure.dirac_apply' _ (measurableSet_singleton (a₀, b₀)),
      Set.indicator_of_mem (Set.mem_singleton _),
      Set.indicator_of_notMem (fun hm ↦ h11 (Set.mem_singleton_iff.1 hm)),
      Set.indicator_of_notMem (fun hm ↦ h01 (Set.mem_singleton_iff.1 hm)),
      Set.indicator_of_notMem (fun hm ↦ h10 (Set.mem_singleton_iff.1 hm))] at heval
    simp only [Pi.one_apply, smul_eq_mul, mul_one, mul_zero, add_zero] at heval
    exact ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top heval
  have hne_γ : γ₁ ≠ γ₂ := by
    intro h
    let mid : E := WithLp.toLp 2 ![0, (1 / 2 : ℝ)]
    have heq_m : ((γ₁ (1 / 2) : ProbabilityMeasure E) : Measure E) {mid} =
        ((γ₂ (1 / 2) : ProbabilityMeasure E) : Measure E) {mid} := by rw [h]
    rw [hγ₁_t (1 / 2) (by norm_num), hγ₂_t (1 / 2) (by norm_num)] at heq_m
    have hcont : Continuous (fun z : E × E ↦ (1 - (1 / 2 : ℝ)) • z.1 + (1 / 2 : ℝ) • z.2) := by
      fun_prop
    rw [Measure.map_apply hcont.measurable (measurableSet_singleton mid),
      Measure.map_apply hcont.measurable (measurableSet_singleton mid)] at heq_m
    have hm1 : (a₀, b₀) ∈ (fun z : E × E ↦ (1 - (1 / 2 : ℝ)) • z.1 + (1 / 2 : ℝ) • z.2) ⁻¹'
        {mid} := by
      ext i
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
      fin_cases i <;> norm_num [a₀, b₀, mid]
    have hm2 : (a₀, b₁) ∉ (fun z : E × E ↦ (1 - (1 / 2 : ℝ)) • z.1 + (1 / 2 : ℝ) • z.2) ⁻¹'
        {mid} := by
      intro hmem
      have h0 := congrArg (fun x : E ↦ x 0) hmem
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply] at h0
      norm_num [a₀, b₁, mid] at h0
    have hm3 : (a₁, b₀) ∉ (fun z : E × E ↦ (1 - (1 / 2 : ℝ)) • z.1 + (1 / 2 : ℝ) • z.2) ⁻¹'
        {mid} := by
      intro hmem
      have h0 := congrArg (fun x : E ↦ x 0) hmem
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply] at h0
      norm_num [a₁, b₀, mid] at h0
    have hm4 : (a₁, b₁) ∉ (fun z : E × E ↦ (1 - (1 / 2 : ℝ)) • z.1 + (1 / 2 : ℝ) • z.2) ⁻¹'
        {mid} := by
      intro hmem
      have h0 := congrArg (fun x : E ↦ x 0) hmem
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply] at h0
      norm_num [a₁, b₁, mid] at h0
    dsimp only [π₁, π₂] at heq_m
    rw [add_apply, add_apply, smul_apply, smul_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ ((measurableSet_singleton mid).preimage hcont.measurable),
      Measure.dirac_apply' _ ((measurableSet_singleton mid).preimage hcont.measurable),
      Measure.dirac_apply' _ ((measurableSet_singleton mid).preimage hcont.measurable),
      Measure.dirac_apply' _ ((measurableSet_singleton mid).preimage hcont.measurable),
      Set.indicator_of_mem hm1, Set.indicator_of_notMem hm4, Set.indicator_of_notMem hm2,
      Set.indicator_of_notMem hm3] at heq_m
    simp only [Pi.one_apply, smul_eq_mul, mul_one, mul_zero, add_zero] at heq_m
    exact ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top heq_m
  exact ⟨μ, ν, γ₁, γ₂, α₁, α₂, hdist_eq, hgeo_unit hγ₁_seg, hgeo_unit hγ₂_seg,
    hpα₁, hpα₂, Measure.ae_mem_geodesicPaths_map_segmentPath π₁,
    Measure.ae_mem_geodesicPaths_map_segmentPath π₂, hmα₁, hmα₂,
    hend₁ ▸ hopt₁, hend₂ ▸ hopt₂, hne_end, hne_γ⟩

end Lem310Counterexample

end Papers.arxiv_2311_10618

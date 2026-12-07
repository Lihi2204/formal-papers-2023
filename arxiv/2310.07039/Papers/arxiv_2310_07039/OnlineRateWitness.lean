module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Walden Huang, Stephen Roberts,
   Jan-Peter Calliess, "Lipschitz Interpolation: Non-parametric Convergence under Bounded
   Stochastic Noise", arXiv:2310.07039, https://arxiv.org/abs/2310.07039. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Julien Walden Huang, Stephen Roberts, and Jan-Peter Calliess, "Lipschitz Interpolation:
Non-parametric Convergence under Bounded Stochastic Noise", arXiv:2310.07039 (v1),
https://arxiv.org/abs/2310.07039. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import Mathlib.Probability.Process.Filtration
public import Mathlib.Topology.MetricSpace.Snowflaking
public import Papers.arxiv_2310_07039.ConvergenceRate
public import Papers.arxiv_2310_07039.Defs
public import Papers.arxiv_2310_07039.DoeblinSampling
public import Papers.arxiv_2310_07039.OnlineLearning
public import Papers.arxiv_2310_07039.OnlineRate
public import Papers.arxiv_2310_07039.RateSequence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.ProductMeasure
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Intended-Domain Non-Vacuity Witnesses for Online Convergence Rate Theorems

Joint intended-domain witnesses verifying that every hypothesis of
`online_convergence_rate`, `limsup_online_convergence_rate`,
`altLipschitzCeiling_online_convergence_rate`, `altLipschitzFloor_online_convergence_rate`, and
`cor_online_conv_rate_narx` (Corollary 4.3) is jointly consistent and
satisfied on genuinely non-constant snowflaked Lipschitz functions and non-degenerate regular
sampling processes.

## Main declarations

- `Papers.arxiv_2310_07039.onlineRate_unitCube_nonvacuity`: joint witness on `[0, 1]^d` with
  causal filtration `ℱ`, adapted i.i.d. uniform inputs, independent future uniform noise on
  `[-1, 1]`, `IsRegularSampling` with `M = 1`, and a non-constant snowflaked `1`-Lipschitz target.
- `Papers.arxiv_2310_07039.cor_online_conv_rate_narx_nonvacuity`: joint causal NARX witness
  (`d_y = 1, d_u = 0, s = 1`) with bounded controls `𝒰 = [-3, 3]`, uniform noise on `[-1, 1]`,
  non-constant clamped target `f(y, u) = (1 / 2) * clamp(-1, 1, y + u)`, and `IsRegularSampling`
  on `[-3/2, 3/2] × [-3, 3]` with Doeblin stride `M = 2` and minorization constant `C = 1 / 144`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open Metric.Snowflaking (toSnowflaking ofSnowflaking)
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2310_07039

section Helpers

private noncomputable def boxSampleMeasure (d : ℕ) (p : ℝ≥0∞) :
    Measure (PiLp p (fun _ : Fin d ↦ ℝ)) :=
  (haarPiLp p d).withDensity
    (({v : PiLp p (fun _ : Fin d ↦ ℝ) | ∀ i : Fin d, v i ∈ Set.Icc (0 : ℝ) 1}).indicator
      fun _ ↦ (1 : ℝ≥0∞))

private lemma isProbabilityMeasure_boxSampleMeasure (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsProbabilityMeasure (boxSampleMeasure d p) := by
  let 𝓧 : Set (PiLp p (fun _ : Fin d ↦ ℝ)) := {v | ∀ i : Fin d, v i ∈ Set.Icc (0 : ℝ) 1}
  have hm : MeasurableSet 𝓧 := (hasRegularBallGeom_unitCube d p).1.isClosed.measurableSet
  have hpre : (WithLp.toLp p) ⁻¹' 𝓧 =
      Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1 := by
    ext y
    simp only [Set.mem_preimage, 𝓧, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
      forall_true_left]
  have hhaar : haarPiLp p d 𝓧 = 1 := by
    rw [haarPiLp_def, Measure.map_apply (WithLp.measurable_toLp p _) hm, hpre,
      MeasureTheory.volume_pi_pi]
    simp
  refine ⟨?_⟩
  rw [boxSampleMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    lintegral_indicator hm, setLIntegral_const, one_mul, hhaar]

private noncomputable def intervalUniformMeasure (a b : ℝ) : Measure ℝ :=
  volume.withDensity ((Set.Icc a b).indicator fun _ ↦ ENNReal.ofReal (b - a)⁻¹)

private lemma isProbabilityMeasure_intervalUniformMeasure {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure (intervalUniformMeasure a b) := by
  refine ⟨?_⟩
  have hpos : 0 < b - a := sub_pos.mpr hab
  rw [intervalUniformMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]

private lemma volume_pi_map_signFlip' (d : ℕ) (ε : Fin d → Bool) :
    Measure.map (fun (x : Fin d → ℝ) i ↦ if ε i then x i else -x i)
      (volume : Measure (Fin d → ℝ)) = volume := by
  let g : (i : Fin d) → ℝ → ℝ := fun i t ↦ if ε i then t else -t
  have hg : ∀ i, MeasurePreserving (g i) volume volume := fun i ↦ by
    cases hε : ε i
    · simpa [g, hε] using Measure.measurePreserving_neg (volume : Measure ℝ)
    · have hgid : g i = id := funext fun t ↦ by simp [g, hε]
      rw [hgid]
      exact MeasurePreserving.id (volume : Measure ℝ)
  exact (volume_preserving_pi hg).map_eq

private lemma hasRegularBallGeom_pi_Icc {d : ℕ} (hd : 1 ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (a b : Fin d → ℝ) (hab : ∀ i, a i < b i) :
    HasRegularBallGeom
      {x : PiLp p (fun _ : Fin d ↦ ℝ) | ∀ i : Fin d, x i ∈ Set.Icc (a i) (b i)} := by
  let 𝓧 : Set (PiLp p (fun _ : Fin d ↦ ℝ)) :=
    {x | ∀ i : Fin d, x i ∈ Set.Icc (a i) (b i)}
  have h𝓧_eq : 𝓧 = WithLp.toLp p '' Set.pi Set.univ fun i : Fin d ↦ Set.Icc (a i) (b i) := by
    ext x
    simp only [𝓧, Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left]
    exact ⟨fun hx ↦ ⟨WithLp.ofLp x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ by subst hyx; exact hy⟩
  have hcomp : IsCompact 𝓧 := by
    rw [h𝓧_eq]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (PiLp.continuousLinearEquiv p ℝ (fun _ : Fin d ↦ ℝ)).symm.continuous
  have hconv : Convex ℝ 𝓧 := fun x hx y hy u v hu hv huv i ↦
    (convex_Icc (a i) (b i)) (hx i) (hy i) hu hv huv
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  let r₀ : ℝ := (Finset.univ : Finset (Fin d)).inf' hne fun i ↦ (b i - a i) / 2
  have hr₀ : 0 < r₀ := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ half_pos (sub_pos.mpr (hab i))
  have hr₀_le : ∀ i : Fin d, r₀ ≤ (b i - a i) / 2 := fun i ↦
    Finset.inf'_le (fun j ↦ (b j - a j) / 2) (Finset.mem_univ i)
  refine ⟨hcomp, hconv, r₀, hr₀, (2 : ℝ)⁻¹ ^ d,
    ⟨pow_pos (by norm_num) d, pow_le_one₀ (by norm_num) (by norm_num)⟩, ?_⟩
  intro x hx r hr
  have : (haarPiLp p d).IsAddHaarMeasure := isAddHaarMeasure_haarPiLp p d
  let σ : Fin d → ℝ := fun i ↦ if x i ≤ (a i + b i) / 2 then 1 else -1
  let V : Set (PiLp p (fun _ : Fin d ↦ ℝ)) :=
    {v | ‖v‖ < r ∧ ∀ i : Fin d, 0 < σ i * v i}
  have hV_open : IsOpen V := by
    have h1 : IsOpen {v : PiLp p (fun _ : Fin d ↦ ℝ) | ‖v‖ < r} := by
      simpa only [Metric.ball, dist_zero_right] using
        (Metric.isOpen_ball (x := (0 : PiLp p (fun _ : Fin d ↦ ℝ))) (ε := r))
    have h2 : IsOpen {v : PiLp p (fun _ : Fin d ↦ ℝ) | ∀ i : Fin d, 0 < σ i * v i} := by
      have heq : {v : PiLp p (fun _ : Fin d ↦ ℝ) | ∀ i : Fin d, 0 < σ i * v i} =
          ⋂ i : Fin d, {v : PiLp p (fun _ : Fin d ↦ ℝ) | 0 < σ i * v i} := by
        ext v; simp
      rw [heq]
      exact isOpen_iInter_of_finite fun i ↦
        isOpen_lt continuous_const (continuous_const.mul (PiLp.continuous_apply p _ i))
    exact h1.inter h2
  have hV_sub : (x + ·) '' V ⊆ Metric.ball x r ∩ 𝓧 := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨?_, fun i ↦ ?_⟩
    · dsimp only
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hv.1
    · dsimp only
      rw [PiLp.add_apply]
      have hvi_abs : |v i| ≤ ‖v‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
      have hvi_lt : |v i| < (b i - a i) / 2 :=
        hvi_abs.trans_lt ((hv.1.trans hr.2).trans_le (hr₀_le i))
      have hσv := hv.2 i
      dsimp only [σ] at hσv
      split_ifs at hσv with hxi
      · have hlt : v i < (b i - a i) / 2 := (abs_lt.mp hvi_lt).2
        exact ⟨by linarith [(hx i).1], by linarith⟩
      · have hgt : -((b i - a i) / 2) < v i := (abs_lt.mp hvi_lt).1
        exact ⟨by linarith, by linarith [(hx i).2]⟩
  have hV_meas : haarPiLp p d V ≤ haarPiLp p d (Metric.ball x r ∩ 𝓧) := by
    calc
      haarPiLp p d V = haarPiLp p d ((x + ·) '' V) := by
        have himg : (x + ·) '' V = (-x + ·) ⁻¹' V := by
          ext y
          simp only [Set.mem_image, Set.mem_preimage]
          exact ⟨fun ⟨v, hv, hy⟩ ↦ by simpa [← hy] using hv,
            fun hy ↦ ⟨-x + y, hy, by simp⟩⟩
        rw [himg, measure_preimage_add]
      _ ≤ haarPiLp p d (Metric.ball x r ∩ 𝓧) := measure_mono hV_sub
  let flip : (Fin d → Bool) → (PiLp p (fun _ : Fin d ↦ ℝ) → PiLp p (fun _ : Fin d ↦ ℝ)) :=
    fun ε v ↦ WithLp.toLp p fun i ↦ if ε i then v i else -v i
  have hflip_meas : ∀ ε, Measurable (flip ε) := fun ε ↦
    (WithLp.measurable_toLp p _).comp
      (measurable_pi_iff.mpr fun i ↦ by
        cases ε i
        · exact (PiLp.continuous_apply p _ i).measurable.neg
        · exact (PiLp.continuous_apply p _ i).measurable)
  have hflip_pres : ∀ ε, MeasurePreserving (flip ε) (haarPiLp p d) (haarPiLp p d) := fun ε ↦ by
    refine ⟨hflip_meas ε, ?_⟩
    rw [haarPiLp_def, Measure.map_map (hflip_meas ε) (WithLp.measurable_toLp p _)]
    have hcomp_eq : (flip ε ∘ WithLp.toLp p) =
        WithLp.toLp p ∘ (fun (x : Fin d → ℝ) i ↦ if ε i then x i else -x i) := rfl
    have hsign_meas : Measurable (fun (x : Fin d → ℝ) i ↦ if ε i then x i else -x i) :=
      measurable_pi_iff.mpr fun i ↦ by
        cases ε i
        · exact (measurable_pi_apply i).neg
        · exact measurable_pi_apply i
    rw [hcomp_eq, ← Measure.map_map (WithLp.measurable_toLp p _) hsign_meas,
      volume_pi_map_signFlip' d ε]
  let Z : Set (PiLp p (fun _ : Fin d ↦ ℝ)) := ⋃ i : Fin d, {v | v i = 0}
  have hZ_null : haarPiLp p d Z = 0 := by
    refine measure_iUnion_null fun i ↦ ?_
    let proj : PiLp p (fun _ : Fin d ↦ ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun v ↦ v i
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hker : {v : PiLp p (fun _ : Fin d ↦ ℝ) | v i = 0} =
        (LinearMap.ker proj : Set (PiLp p (fun _ : Fin d ↦ ℝ))) := rfl
    have hne_top : LinearMap.ker proj ≠ ⊤ := by
      intro htop
      let eᵢ : PiLp p (fun _ : Fin d ↦ ℝ) := WithLp.toLp p fun j ↦ if j = i then (1 : ℝ) else 0
      have hmem : eᵢ ∈ LinearMap.ker proj := htop ▸ Submodule.mem_top
      have h0 : (eᵢ i) = 0 := hmem
      simp [eᵢ] at h0
    rw [hker]
    exact Measure.addHaar_submodule (haarPiLp p d) (LinearMap.ker proj) hne_top
  have hcover : Metric.ball (0 : PiLp p (fun _ : Fin d ↦ ℝ)) r \ Z ⊆
      ⋃ ε : Fin d → Bool, (flip ε) ⁻¹' V := by
    rintro v ⟨hv_ball, hv_nz⟩
    have hv_nz' : ∀ i : Fin d, v i ≠ 0 := fun i hi ↦ hv_nz (Set.mem_iUnion.mpr ⟨i, hi⟩)
    let ε : Fin d → Bool := fun i ↦ decide (0 < σ i * v i)
    refine Set.mem_iUnion.mpr ⟨ε, ?_⟩
    have hnorm_flip : ‖flip ε v‖ = ‖v‖ := by
      have hpt : ∀ i, ‖(flip ε v) i‖ = ‖v i‖ := fun i ↦ by
        dsimp [flip]
        cases ε i <;> simp
      by_cases hp : p = ∞
      · subst hp; simp only [PiLp.norm_eq_ciSup, hpt]
      · have hp_pos : 0 < p.toReal :=
          ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
        simp only [PiLp.norm_eq_sum hp_pos, hpt]
    refine ⟨by simpa [Metric.mem_ball, dist_zero_right, hnorm_flip] using hv_ball, fun i ↦ ?_⟩
    dsimp [flip]
    by_cases hpos : 0 < σ i * v i
    · have hεi : ε i = true := decide_eq_true hpos
      simpa [hεi] using hpos
    · have hεi : ε i = false := decide_eq_false hpos
      have hneg : σ i * v i < 0 := lt_of_le_of_ne (not_lt.mp hpos) fun h0 ↦ by
        have hσ0 : σ i ≠ 0 := by dsimp [σ]; split_ifs <;> norm_num
        exact hv_nz' i ((mul_eq_zero.mp h0).resolve_left hσ0)
      have hmul : 0 < σ i * (-v i) := by linarith
      simpa [hεi] using hmul
  have hball_le : haarPiLp p d (Metric.ball (0 : PiLp p (fun _ : Fin d ↦ ℝ)) r) ≤
      (2 : ℝ≥0∞) ^ d * haarPiLp p d V := by
    calc
      haarPiLp p d (Metric.ball 0 r)
          = haarPiLp p d (Metric.ball 0 r \ Z) := (measure_sdiff_null hZ_null).symm
      _ ≤ haarPiLp p d (⋃ ε : Fin d → Bool, (flip ε) ⁻¹' V) := measure_mono hcover
      _ ≤ ∑ ε : Fin d → Bool, haarPiLp p d ((flip ε) ⁻¹' V) := measure_iUnion_fintype_le _ _
      _ = ∑ _ε : Fin d → Bool, haarPiLp p d V :=
          Finset.sum_congr rfl fun ε _ ↦
            (hflip_pres ε).measure_preimage hV_open.measurableSet.nullMeasurableSet
      _ = (2 : ℝ≥0∞) ^ d * haarPiLp p d V := by simp [Finset.sum_const, Fintype.card_bool]
  have hball_x_le : haarPiLp p d (Metric.ball x r) ≤
      (2 : ℝ≥0∞) ^ d * haarPiLp p d (Metric.ball x r ∩ 𝓧) := by
    rw [Measure.addHaar_ball_center (haarPiLp p d) x r]
    exact hball_le.trans (mul_le_mul_right hV_meas _)
  have hfin_inter : haarPiLp p d (Metric.ball x r ∩ 𝓧) ≠ ⊤ :=
    ((measure_mono Set.inter_subset_left).trans_lt Metric.isBounded_ball.measure_lt_top).ne
  have hreal_le : (haarPiLp p d (Metric.ball x r)).toReal ≤
      (2 : ℝ) ^ d * (haarPiLp p d (Metric.ball x r ∩ 𝓧)).toReal := by
    have hne : (2 : ℝ≥0∞) ^ d * haarPiLp p d (Metric.ball x r ∩ 𝓧) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) hfin_inter
    have hto := ENNReal.toReal_mono hne hball_x_le
    simpa [ENNReal.toReal_mul, ENNReal.toReal_pow] using hto
  calc
    (2 : ℝ)⁻¹ ^ d * (haarPiLp p d (Metric.ball x r)).toReal
        ≤ (2 : ℝ)⁻¹ ^ d * ((2 : ℝ) ^ d * (haarPiLp p d (Metric.ball x r ∩ 𝓧)).toReal) :=
          mul_le_mul_of_nonneg_left hreal_le (pow_nonneg (by norm_num) d)
    _ = ((2 : ℝ)⁻¹ * 2) ^ d * (haarPiLp p d (Metric.ball x r ∩ 𝓧)).toReal := by
          rw [← mul_assoc, mul_pow]
    _ = (haarPiLp p d (Metric.ball x r ∩ 𝓧)).toReal := by simp

end Helpers

section OnlineUnitCubeWitness

/-- Joint intended-domain non-vacuity check for `online_convergence_rate`,
`limsup_online_convergence_rate`, `altLipschitzCeiling_online_convergence_rate`, and
`altLipschitzFloor_online_convergence_rate`: on the unit hypercube `𝓧 = [0, 1]^d` (`1 ≤ d`,
`1 ≤ p`, `α ∈ (0, 1]`), causal uniform sampling, conditionally independent future uniform noise on
`[-1, 1]`, and the non-constant snowflaked `1`-Lipschitz target function
`f x = dist (toSnowflaking x) (toSnowflaking 0)` jointly witness all hypotheses and all four
online convergence rate conclusions. -/
theorem onlineRate_unitCube_nonvacuity (d : ℕ) (hd : 1 ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
      (x : ℕ → Ω → PiLp p (fun _ : Fin d ↦ ℝ)) (e : ℕ → Ω → ℝ)
      (f : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ),
      let 𝓧 : Set (PiLp p (fun _ : Fin d ↦ ℝ)) :=
        {v | ∀ i : Fin d, v i ∈ Set.Icc (0 : ℝ) 1}
      IsProbabilityMeasure P ∧
      Bornology.IsBounded 𝓧 ∧
      HasRegularBallGeom 𝓧 ∧
      (∀ k, Measurable[ℱ k] (x k)) ∧
      (∀ k, ∀ᵐ ω ∂P, x k ω ∈ 𝓧) ∧
      IsRegularSampling ℱ x P 𝓧 ∧
      (∀ k, Measurable[ℱ (k + 1)] (e k)) ∧
      (∀ k, Indep (ℱ k) (MeasurableSpace.comap (e k) inferInstance) P) ∧
      IsBoundaryNoise e P 1 1 ∧
      LipschitzOnWith (1 : ℝ≥0) (f ∘ ofSnowflaking)
        (toSnowflaking '' 𝓧 : Set (Metric.Snowflaking _ α hα₀ hα₁)) ∧
      ((0 : PiLp p (fun _ : Fin d ↦ ℝ)) ∈ 𝓧 ∧ f 0 = 0 ∧ ∃ x₁ ∈ 𝓧, 0 < f x₁) ∧
      (∃ C : ℝ, 0 ≤ C ∧
        ∀ᶠ n in atTop, ∀ (g : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ),
          LipschitzOnWith (1 : ℝ≥0) (g ∘ ofSnowflaking)
            (toSnowflaking '' 𝓧 : Set (Metric.Snowflaking _ α hα₀ hα₁)) →
          (convRateSeq d α 1 n)⁻¹ * ∫ ω, |g (x (n + 1) ω) -
            lipschitzInterp (X := Metric.Snowflaking _ α hα₀ hα₁)
              (Finset.range (n + 1)) (rangeSucc_nonempty n)
              (fun i ↦ toSnowflaking (x i ω)) (fun i ↦ g (x i ω) + e i ω) 1
              (toSnowflaking (x (n + 1) ω))| ∂P ≤ C) ∧
      (∃ C : ℝ, 0 ≤ C ∧
        ∀ (g : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ),
          LipschitzOnWith (1 : ℝ≥0) (g ∘ ofSnowflaking)
            (toSnowflaking '' 𝓧 : Set (Metric.Snowflaking _ α hα₀ hα₁)) →
          Filter.IsBoundedUnder (· ≤ ·) atTop (fun n ↦ (convRateSeq d α 1 n)⁻¹ *
            ∫ ω, |g (x (n + 1) ω) -
              lipschitzInterp (X := Metric.Snowflaking _ α hα₀ hα₁)
                (Finset.range (n + 1)) (rangeSucc_nonempty n)
                (fun i ↦ toSnowflaking (x i ω)) (fun i ↦ g (x i ω) + e i ω) 1
                (toSnowflaking (x (n + 1) ω))| ∂P) ∧
          Filter.limsup (fun n ↦ (convRateSeq d α 1 n)⁻¹ * ∫ ω, |g (x (n + 1) ω) -
            lipschitzInterp (X := Metric.Snowflaking _ α hα₀ hα₁)
              (Finset.range (n + 1)) (rangeSucc_nonempty n)
              (fun i ↦ toSnowflaking (x i ω)) (fun i ↦ g (x i ω) + e i ω) 1
              (toSnowflaking (x (n + 1) ω))| ∂P) atTop ≤ C) ∧
      (∃ C : ℝ, 0 ≤ C ∧
        ∀ᶠ n in atTop, ∀ (g : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ),
          LipschitzOnWith (1 : ℝ≥0) (g ∘ ofSnowflaking)
            (toSnowflaking '' 𝓧 : Set (Metric.Snowflaking _ α hα₀ hα₁)) →
          (convRateSeq d α 1 n)⁻¹ * ∫ ω, |g (x (n + 1) ω) -
            altLipschitzCeiling (X := Metric.Snowflaking _ α hα₀ hα₁)
              (Finset.range (n + 1)) (rangeSucc_nonempty n)
              (fun i ↦ toSnowflaking (x i ω)) (fun i ↦ g (x i ω) + e i ω) 1 1
              (toSnowflaking (x (n + 1) ω))| ∂P ≤ C) ∧
      (∃ C : ℝ, 0 ≤ C ∧
        ∀ᶠ n in atTop, ∀ (g : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ),
          LipschitzOnWith (1 : ℝ≥0) (g ∘ ofSnowflaking)
            (toSnowflaking '' 𝓧 : Set (Metric.Snowflaking _ α hα₀ hα₁)) →
          (convRateSeq d α 1 n)⁻¹ * ∫ ω, |g (x (n + 1) ω) -
            altLipschitzFloor (X := Metric.Snowflaking _ α hα₀ hα₁)
              (Finset.range (n + 1)) (rangeSucc_nonempty n)
              (fun i ↦ toSnowflaking (x i ω)) (fun i ↦ g (x i ω) + e i ω) 1 1
              (toSnowflaking (x (n + 1) ω))| ∂P ≤ C) := by
  let μ_x := boxSampleMeasure d p
  let μ_e := intervalUniformMeasure (-1) 1
  have : IsProbabilityMeasure μ_x := isProbabilityMeasure_boxSampleMeasure d p
  have : IsProbabilityMeasure μ_e := isProbabilityMeasure_intervalUniformMeasure (by norm_num)
  let Ω : Type := ℕ → (PiLp p (fun _ : Fin d ↦ ℝ) × ℝ)
  let P : Measure Ω := Measure.infinitePi fun _ ↦ μ_x.prod μ_e
  have hP : IsProbabilityMeasure P := inferInstance
  let Z : ℕ → Ω → (PiLp p (fun _ : Fin d ↦ ℝ) × ℝ) := fun i ω ↦ ω i
  have hZ_indep : iIndepFun Z P := TauCeti.Probability.iIndepFun_eval_infinitePi _
  let ℱ : Filtration ℕ inferInstance :=
    ⟨fun k ↦ TauCeti.Probability.blockSigma Z (Set.Iic (2 * k)),
      fun _ _ hkl ↦ TauCeti.Probability.blockSigma_mono (Set.Iic_subset_Iic.mpr (by omega)),
      fun _ ↦ TauCeti.Probability.blockSigma_le _ fun i _ ↦ measurable_pi_apply i⟩
  let x : ℕ → Ω → PiLp p (fun _ : Fin d ↦ ℝ) := fun k ω ↦ (ω (2 * k)).1
  let e : ℕ → Ω → ℝ := fun k ω ↦ (ω (2 * k + 1)).2
  let f : PiLp p (fun _ : Fin d ↦ ℝ) → ℝ := fun v ↦
    dist (toSnowflaking v : Metric.Snowflaking _ α hα₀ hα₁) (toSnowflaking 0)
  let 𝓧 : Set (PiLp p (fun _ : Fin d ↦ ℝ)) := {v | ∀ i : Fin d, v i ∈ Set.Icc (0 : ℝ) 1}
  have hreg_geom : HasRegularBallGeom 𝓧 := hasRegularBallGeom_unitCube d p
  have hbdd : Bornology.IsBounded 𝓧 := hreg_geom.1.isBounded
  have hm𝓧 : MeasurableSet 𝓧 := hreg_geom.1.isClosed.measurableSet
  have hx_meas : ∀ k, Measurable[ℱ k] (x k) := fun k ↦
    measurable_fst.comp
      (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (i := 2 * k)
        (Set.mem_Iic.mpr le_rfl))
  have he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k) := fun k ↦
    measurable_snd.comp
      (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (i := 2 * k + 1)
        (Set.mem_Iic.mpr (by omega)))
  have he_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (e k) inferInstance) P := fun k ↦ by
    have hdisj : Disjoint (Set.Iic (2 * k)) {2 * k + 1} :=
      Set.disjoint_singleton_right.mpr (by simp only [Set.mem_Iic]; omega)
    have hind := TauCeti.Probability.indep_blockSigma_of_disjoint hZ_indep measurable_pi_apply hdisj
    have hle : MeasurableSpace.comap (e k) inferInstance ≤
        TauCeti.Probability.blockSigma Z {2 * k + 1} :=
      (measurable_snd.comp
        (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (i := 2 * k + 1)
          (Set.mem_singleton (2 * k + 1)))).comap_le
    exact indep_of_indep_of_le_right hind hle
  have hmap_x : ∀ k, Measure.map (x k) P = μ_x := fun k ↦ by
    have hcomp : x k = Prod.fst ∘ Z (2 * k) := rfl
    rw [hcomp, ← Measure.map_map measurable_fst (measurable_pi_apply (2 * k)),
      Measure.infinitePi_map_eval, Measure.map_fst_prod, measure_univ, one_smul]
  have hx_all : ∀ k, ∀ᵐ ω ∂P, x k ω ∈ 𝓧 := fun k ↦ by
    rw [ae_iff]
    have hpre : {ω | ¬ x k ω ∈ 𝓧} = x k ⁻¹' 𝓧ᶜ := rfl
    rw [hpre, ← Measure.map_apply ((hx_meas k).mono (ℱ.le k) le_rfl) hm𝓧.compl, hmap_x k]
    dsimp only [μ_x]
    rw [boxSampleMeasure, withDensity_apply _ hm𝓧.compl]
    exact le_antisymm
      ((setLIntegral_mono' hm𝓧.compl fun v hv ↦ (Set.indicator_of_notMem hv _).le).trans
        (by simp))
      bot_le
  have hmap_e : ∀ k, Measure.map (e k) P = μ_e := fun k ↦ by
    have hcomp : e k = Prod.snd ∘ Z (2 * k + 1) := rfl
    rw [hcomp, ← Measure.map_map measurable_snd (measurable_pi_apply (2 * k + 1)),
      Measure.infinitePi_map_eval, Measure.map_snd_prod, measure_univ, one_smul]
  have hindep_e : iIndepFun e P :=
    (hZ_indep.precomp (fun i j (h : 2 * i + 1 = 2 * j + 1) ↦ by omega)).comp
      (fun _ v ↦ v.2) fun _ ↦ measurable_snd
  have hnoise : IsBoundaryNoise e P 1 1 :=
    isBoundaryNoise_of_uniform one_pos hindep_e
      (fun k ↦ measurable_snd.comp (measurable_pi_apply _)) fun k ↦ by
      rw [hmap_e k]
      simp [μ_e, intervalUniformMeasure, show (1 : ℝ) - (-1) = 2 by norm_num]
  have hreg : IsRegularSampling ℱ x P 𝓧 := by
    refine ⟨0, 1, le_rfl, fun k _ ↦ hx_all k, 1, one_pos, fun k _ F hF A hA𝓧 hAm ↦ ?_⟩
    have hdisj : Disjoint (Set.Iic (2 * k)) {2 * (k + 1)} :=
      Set.disjoint_singleton_right.mpr (by simp only [Set.mem_Iic]; omega)
    have hind := TauCeti.Probability.indep_blockSigma_of_disjoint hZ_indep measurable_pi_apply hdisj
    have hxk1_m : Measurable[TauCeti.Probability.blockSigma Z {2 * (k + 1)}] (x (k + 1)) :=
      measurable_fst.comp
        (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (i := 2 * (k + 1))
          (Set.mem_singleton (2 * (k + 1))))
    have hpre_m : MeasurableSet[TauCeti.Probability.blockSigma Z {2 * (k + 1)}]
        (x (k + 1) ⁻¹' A) := hxk1_m hAm
    have hinter := (Indep_iff _ _ P).mp hind F (x (k + 1) ⁻¹' A) hF hpre_m
    have hPx : P (x (k + 1) ⁻¹' A) = haarPiLp p d A := by
      rw [← Measure.map_apply ((hx_meas (k + 1)).mono (ℱ.le (k + 1)) le_rfl) hAm, hmap_x (k + 1)]
      dsimp only [μ_x]
      rw [boxSampleMeasure, withDensity_apply _ hAm]
      calc
        ∫⁻ v in A, 𝓧.indicator (fun _ ↦ (1 : ℝ≥0∞)) v ∂haarPiLp p d
            = ∫⁻ _ in A, (1 : ℝ≥0∞) ∂haarPiLp p d :=
              setLIntegral_congr_fun hAm fun v hv ↦ Set.indicator_of_mem (hA𝓧 hv) _
        _ = haarPiLp p d A := by rw [setLIntegral_const, one_mul]
    have htoReal : P.real (F ∩ x (k + 1) ⁻¹' A) = P.real F * (haarPiLp p d A).toReal := by
      rw [Measure.real, hinter, hPx, ENNReal.toReal_mul]
      rfl
    have hset : F ∩ {ω | x (k + 1) ω ∈ A} = F ∩ x (k + 1) ⁻¹' A := rfl
    rw [hset, htoReal]
    linarith
  have hf_lip : LipschitzOnWith (1 : ℝ≥0) (f ∘ ofSnowflaking)
      (toSnowflaking '' 𝓧 : Set (Metric.Snowflaking _ α hα₀ hα₁)) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro u _ v _
    simp only [Function.comp_def, Real.dist_eq, NNReal.coe_one, one_mul]
    exact abs_dist_sub_le u v (toSnowflaking 0)
  have hf_nonconst : (0 : PiLp p (fun _ : Fin d ↦ ℝ)) ∈ 𝓧 ∧ f 0 = 0 ∧ ∃ x₁ ∈ 𝓧, 0 < f x₁ := by
    refine ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, ?_,
      WithLp.toLp p (fun _ : Fin d ↦ (1 : ℝ)), fun _ ↦ ⟨zero_le_one, le_rfl⟩, ?_⟩
    · simp [f, Real.zero_rpow hα₀.ne']
    · simp only [f, Metric.Snowflaking.dist_toSnowflaking_toSnowflaking]
      refine Real.rpow_pos_of_pos (dist_pos.mpr fun h ↦ ?_) α
      have h0 := congrArg (fun z : PiLp p (fun _ : Fin d ↦ ℝ) ↦ z ⟨0, hd⟩) h
      norm_num at h0
  exact ⟨Ω, inferInstance, P, ℱ, x, e, f, hP, hbdd, hreg_geom, hx_meas, hx_all, hreg, he_meas,
    he_indep, hnoise, hf_lip, hf_nonconst,
    online_convergence_rate ℱ hα₀ hα₁ hbdd Subset.rfl hreg_geom hx_meas hx_all hreg he_meas
      he_indep hnoise (Lstar := 1) (L := 1) le_rfl,
    limsup_online_convergence_rate ℱ hα₀ hα₁ hbdd Subset.rfl hreg_geom hx_meas hx_all hreg he_meas
      he_indep hnoise (Lstar := 1) (L := 1) le_rfl,
    altLipschitzCeiling_online_convergence_rate ℱ hα₀ hα₁ hbdd Subset.rfl hreg_geom hx_meas hx_all
      hreg he_meas he_indep hnoise (Lstar := 1) (L := 1) le_rfl,
    altLipschitzFloor_online_convergence_rate ℱ hα₀ hα₁ hbdd Subset.rfl hreg_geom hx_meas hx_all
      hreg he_meas he_indep hnoise (Lstar := 1) (L := 1) le_rfl⟩

end OnlineUnitCubeWitness

section NarxWitness

private noncomputable def narxClampFn : ((Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ)) → ℝ :=
  fun z ↦ (1 / 2 : ℝ) * max (-1 : ℝ) (min 1 (z.1 0 + z.2 0 0))

private lemma abs_narxClampFn_le (z : (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ)) :
    |narxClampFn z| ≤ 1 / 2 := by
  dsimp [narxClampFn]
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h1 : |max (-1 : ℝ) (min 1 (z.1 0 + z.2 0 0))| ≤ 1 := by
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  linarith

private lemma abs_clamp_sub_le (t₁ t₂ : ℝ) :
    |max (-1 : ℝ) (min 1 t₁) - max (-1 : ℝ) (min 1 t₂)| ≤ |t₁ - t₂| := by
  have hlip : LipschitzWith 1 (fun t : ℝ ↦ max (-1 : ℝ) (min 1 t)) :=
    (LipschitzWith.id.const_min (1 : ℝ)).const_max (-1 : ℝ)
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hlip.dist_le_mul t₁ t₂

private lemma lipschitzWith_narxClampFn (p : ℝ≥0∞) [Fact (1 ≤ p)] {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    LipschitzWith 1 (narxClampFn ∘ (narxPiLpEquiv 1 0 1 p).symm ∘
      (ofSnowflaking :
        Metric.Snowflaking (PiLp p (fun _ : Fin (1 + (0 + 1) * 1) ↦ ℝ)) α hα₀ hα₁ → _)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u₁ u₂
  let v := ofSnowflaking u₁
  let w := ofSnowflaking u₂
  rw [← Metric.Snowflaking.toSnowflaking_ofSnowflaking u₁,
    ← Metric.Snowflaking.toSnowflaking_ofSnowflaking u₂]
  change |narxClampFn ((narxPiLpEquiv 1 0 1 p).symm (ofSnowflaking (toSnowflaking v))) -
      narxClampFn ((narxPiLpEquiv 1 0 1 p).symm (ofSnowflaking (toSnowflaking w)))| ≤
    (1 : ℝ≥0) * dist (toSnowflaking v : Metric.Snowflaking _ α hα₀ hα₁) (toSnowflaking w)
  simp only [Metric.Snowflaking.ofSnowflaking_toSnowflaking,
    Metric.Snowflaking.dist_toSnowflaking_toSnowflaking, NNReal.coe_one, one_mul]
  by_cases hr0 : dist v w = 0
  · rw [eq_of_dist_eq_zero hr0, sub_self, abs_zero, dist_self, Real.zero_rpow hα₀.ne']
  · have hr_pos : 0 < dist v w := lt_of_le_of_ne dist_nonneg (Ne.symm hr0)
    by_cases hr1 : dist v w ≤ 1
    · have hc0 : |v 0 - w 0| ≤ dist v w := by
        simpa only [dist_eq_norm, PiLp.sub_apply, Real.norm_eq_abs] using
          PiLp.norm_apply_le (v - w) 0
      have hc1 : |v 1 - w 1| ≤ dist v w := by
        simpa only [dist_eq_norm, PiLp.sub_apply, Real.norm_eq_abs] using
          PiLp.norm_apply_le (v - w) 1
      have hsymm : ∀ z : PiLp p (fun _ : Fin (1 + (0 + 1) * 1) ↦ ℝ),
          (narxPiLpEquiv 1 0 1 p).symm z = (fun _ ↦ z 0, fun _ _ ↦ z 1) := fun z ↦ by
        apply (narxPiLpEquiv 1 0 1 p).injective
        rw [Equiv.apply_symm_apply]
        ext r
        rw [narxPiLpEquiv_apply]
        fin_cases r
        · have h0 : finSumFinEquiv.symm (0 : Fin (1 + (0 + 1) * 1)) = Sum.inl 0 := by decide
          simp [Fin.zero_eta, h0]
        · have h1 : finSumFinEquiv.symm (1 : Fin (1 + (0 + 1) * 1)) = Sum.inr 0 := by decide
          simp [Fin.mk_one, h1]
      have hsub : |(narxClampFn ((narxPiLpEquiv 1 0 1 p).symm v)) -
          (narxClampFn ((narxPiLpEquiv 1 0 1 p).symm w))| ≤ dist v w := by
        rw [hsymm v, hsymm w]
        dsimp [narxClampFn]
        rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have hcl := abs_clamp_sub_le (v 0 + v 1) (w 0 + w 1)
        have htri : |(v 0 + v 1) - (w 0 + w 1)| ≤ |v 0 - w 0| + |v 1 - w 1| := by
          rw [show (v 0 + v 1) - (w 0 + w 1) = (v 0 - w 0) + (v 1 - w 1) by ring]
          exact abs_add_le _ _
        linarith
      have hrpow : dist v w ≤ dist v w ^ α := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hr_pos hr1 hα₁
      exact hsub.trans hrpow
    · have hr_gt : 1 < dist v w := lt_of_not_ge hr1
      have hbd : |narxClampFn ((narxPiLpEquiv 1 0 1 p).symm v) -
          narxClampFn ((narxPiLpEquiv 1 0 1 p).symm w)| ≤ 1 := by
        have h1 := abs_narxClampFn_le ((narxPiLpEquiv 1 0 1 p).symm v)
        have h2 := abs_narxClampFn_le ((narxPiLpEquiv 1 0 1 p).symm w)
        exact (abs_sub _ _).trans (by linarith)
      exact hbd.trans (Real.one_lt_rpow hr_gt hα₀).le

private lemma narxOutput_succ_eq (f : ((Fin 1 → ℝ) × (Fin (0 + 1) → Fin 1 → ℝ)) → ℝ)
    (y_init : ℤ → (ℕ → ℝ) → ℝ) (u : ℤ → (ℕ → ℝ) → Fin 1 → ℝ) (e : ℕ → (ℕ → ℝ) → ℝ)
    (k : ℕ) (ω : ℕ → ℝ) :
    narxOutput f y_init u e (k + 1) ω =
      f (fun _ ↦ narxOutput f y_init u e k ω, fun _ ↦ u (k + 1) ω) + e (k + 1) ω := by
  rw [narxOutput_eq]
  congr 1
  refine congrArg f (Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_))
  · have hj : j = 0 := Fin.ext (by omega)
    subst hj
    simp [narxState_def]
  · have hj : j = 0 := Fin.ext (by omega)
    subst hj
    simp [narxState_def]

private lemma measurable_narxOutput_block (Z : ℕ → (ℕ → ℝ) → ℝ)
    (u : ℤ → (ℕ → ℝ) → Fin 1 → ℝ)
    (hu_eq : ∀ k : ℕ, u k = fun ω _ ↦ Z (2 * k) ω)
    (e : ℕ → (ℕ → ℝ) → ℝ)
    (he_eq : ∀ k : ℕ, e k = fun ω ↦ Z (2 * k + 1) ω)
    (y_init : ℤ → (ℕ → ℝ) → ℝ) (hy_eq : ∀ i, y_init i = fun _ ↦ 0) :
    ∀ k : ℕ, Measurable[TauCeti.Probability.blockSigma Z (Set.Iic (2 * k + 1))]
      (narxOutput narxClampFn y_init u e k) := by
  have hf_meas : Measurable narxClampFn := by
    have h1 : Measurable (fun z : (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ) ↦ z.1 0) :=
      (measurable_pi_apply 0).comp measurable_fst
    have h2 : Measurable (fun z : (Fin 1 → ℝ) × (Fin 1 → Fin 1 → ℝ) ↦ z.2 0 0) :=
      (measurable_pi_apply 0).comp ((measurable_pi_apply 0).comp measurable_snd)
    exact measurable_const.mul (measurable_const.max (measurable_const.min (h1.add h2)))
  intro k
  induction k with
  | zero =>
    have h0 : narxOutput narxClampFn y_init u e 0 =
        fun ω ↦ narxClampFn (fun _ ↦ 0, fun _ _ ↦ Z 0 ω) + Z 1 ω := by
      ext ω
      rw [narxOutput_eq]
      congr 1
      · refine congrArg narxClampFn (Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_))
        · have hj : j = 0 := Fin.ext (by omega)
          subst hj
          simp [narxState_def, hy_eq]
        · have hj : j = 0 := Fin.ext (by omega)
          subst hj
          rw [narxState_def]
          ext r
          simpa using congrFun (congrFun (hu_eq 0) ω) r
      · exact congrFun (he_eq 0) ω
    rw [h0]
    have hm0 : Measurable[TauCeti.Probability.blockSigma Z (Set.Iic 1)] (Z 0) :=
      TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (i := 0)
        (Set.mem_Iic.mpr (by omega))
    have hm1 : Measurable[TauCeti.Probability.blockSigma Z (Set.Iic 1)] (Z 1) :=
      TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (i := 1)
        (Set.mem_Iic.mpr (by omega))
    have hp : Measurable[TauCeti.Probability.blockSigma Z (Set.Iic 1)]
        (fun ω ↦ ((fun _ : Fin 1 ↦ (0 : ℝ)), (fun (_ _ : Fin 1) ↦ Z 0 ω))) :=
      Measurable.prodMk measurable_const
        (@Measurable.of_eval _ _ _ (TauCeti.Probability.blockSigma Z (Set.Iic 1)) _ _ fun _ ↦
          @Measurable.of_eval _ _ _ (TauCeti.Probability.blockSigma Z (Set.Iic 1)) _ _ fun _ ↦
            hm0)
    exact (hf_meas.comp hp).add hm1
  | succ k ih =>
    have hs : narxOutput narxClampFn y_init u e (k + 1) =
        fun ω ↦ narxClampFn (fun _ ↦ narxOutput narxClampFn y_init u e k ω,
          fun _ _ ↦ Z (2 * (k + 1)) ω) + Z (2 * (k + 1) + 1) ω := by
      ext ω
      rw [narxOutput_succ_eq]
      congr 1
      · refine congrArg narxClampFn (Prod.ext rfl (funext fun j ↦ ?_))
        have hj : j = 0 := Fin.ext (by omega)
        subst hj
        simpa using congrFun (hu_eq (k + 1)) ω
      · exact congrFun (he_eq (k + 1)) ω
    rw [hs]
    have hmono : TauCeti.Probability.blockSigma Z (Set.Iic (2 * k + 1)) ≤
        TauCeti.Probability.blockSigma Z (Set.Iic (2 * (k + 1) + 1)) :=
      TauCeti.Probability.blockSigma_mono (Set.Iic_subset_Iic.mpr (by omega))
    have hyk : Measurable[TauCeti.Probability.blockSigma Z (Set.Iic (2 * (k + 1) + 1))]
        (narxOutput narxClampFn y_init u e k) := ih.mono hmono le_rfl
    have hmu : Measurable[TauCeti.Probability.blockSigma Z (Set.Iic (2 * (k + 1) + 1))]
        (Z (2 * (k + 1))) :=
      TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (i := 2 * (k + 1))
        (Set.mem_Iic.mpr (by omega))
    have hme : Measurable[TauCeti.Probability.blockSigma Z (Set.Iic (2 * (k + 1) + 1))]
        (Z (2 * (k + 1) + 1)) :=
      TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (i := 2 * (k + 1) + 1)
        (Set.mem_Iic.mpr le_rfl)
    have hp : Measurable[TauCeti.Probability.blockSigma Z (Set.Iic (2 * (k + 1) + 1))]
        (fun ω ↦ ((fun _ : Fin 1 ↦ narxOutput narxClampFn y_init u e k ω),
          (fun (_ _ : Fin 1) ↦ Z (2 * (k + 1)) ω))) :=
      Measurable.prodMk
        (@Measurable.of_eval _ _ _
          (TauCeti.Probability.blockSigma Z (Set.Iic (2 * (k + 1) + 1))) _ _ fun _ ↦ hyk)
        (@Measurable.of_eval _ _ _
          (TauCeti.Probability.blockSigma Z (Set.Iic (2 * (k + 1) + 1))) _ _ fun _ ↦
            @Measurable.of_eval _ _ _
              (TauCeti.Probability.blockSigma Z (Set.Iic (2 * (k + 1) + 1))) _ _ fun _ ↦ hmu)
    exact (hf_meas.comp hp).add hme

private lemma measurePreserving_add_left_volume (c : ℝ) :
    MeasurePreserving (c + ·) (volume : Measure ℝ) (volume : Measure ℝ) := by
  refine ⟨measurable_const_add c, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_const_add c) hs]
  exact measure_preimage_add (volume : Measure ℝ) c s

private lemma prod_uniform_shifted_measure_ge (p : ℝ≥0∞) (A : Set (PiLp p (fun _ : Fin 2 ↦ ℝ)))
    (hAm : MeasurableSet A) (c : ℝ) :
    let μ_e := intervalUniformMeasure (-1) 1
    let μ_u := intervalUniformMeasure (-3) 3
    let A₂ : Set (ℝ × ℝ) := (MeasurableEquiv.piFinTwo fun _ : Fin 2 ↦ ℝ).symm ⁻¹'
      ((WithLp.toLp p) ⁻¹' A)
    ENNReal.ofReal (1 / 12 : ℝ) *
        (volume.prod volume) (A₂ ∩ (Set.Icc (c - 1) (c + 1) ×ˢ Set.Icc (-3 : ℝ) 3)) ≤
      (μ_e.prod μ_u) {q : ℝ × ℝ | (c + q.1, q.2) ∈ A₂} := by
  intro μ_e μ_u A₂
  have : IsProbabilityMeasure μ_e := isProbabilityMeasure_intervalUniformMeasure (by norm_num)
  have : IsProbabilityMeasure μ_u := isProbabilityMeasure_intervalUniformMeasure (by norm_num)
  have hA_pre : MeasurableSet ((WithLp.toLp p) ⁻¹' A) := hAm.preimage (WithLp.measurable_toLp p _)
  have hA₂_m : MeasurableSet A₂ :=
    hA_pre.preimage (MeasurableEquiv.piFinTwo fun _ : Fin 2 ↦ ℝ).symm.measurable
  have hshift_m : MeasurableSet {q : ℝ × ℝ | (c + q.1, q.2) ∈ A₂} :=
    hA₂_m.preimage ((measurable_const_add c).comp measurable_fst |>.prodMk measurable_snd)
  rw [Measure.prod_apply hshift_m]
  have hmp := measurePreserving_add_left_volume c
  have hemb : MeasurableEmbedding (c + ·) := (MeasurableEquiv.addLeft c).measurableEmbedding
  let g : ℝ → ℝ≥0∞ := fun z ↦ μ_u {u2 | (z, u2) ∈ A₂}
  have hg_m : Measurable g := measurable_measure_prodMk_left hA₂_m
  have hgc_m : Measurable (fun e1 : ℝ ↦ μ_u {u2 | (c + e1, u2) ∈ A₂}) :=
    hg_m.comp (measurable_const_add c)
  have hmap_e : ∫⁻ e1, μ_u {u2 | (c + e1, u2) ∈ A₂} ∂μ_e =
      ENNReal.ofReal (1 / 2 : ℝ) * ∫⁻ e1 in Set.Icc (-1 : ℝ) 1, g (c + e1) ∂volume := by
    dsimp [μ_e]
    rw [intervalUniformMeasure, lintegral_withDensity_eq_lintegral_mul _
      (measurable_const.indicator measurableSet_Icc) hgc_m]
    have hmul : (fun a ↦ ((Set.Icc (-1 : ℝ) 1).indicator
          (fun _ ↦ ENNReal.ofReal ((1 : ℝ) - (-1))⁻¹) *
          fun x ↦ μ_u {u2 | (c + x, u2) ∈ A₂}) a) =
        (Set.Icc (-1 : ℝ) 1).indicator (fun a ↦ ENNReal.ofReal (1 / 2 : ℝ) * g (c + a)) := by
      ext a
      by_cases ha : a ∈ Set.Icc (-1 : ℝ) 1
      · simp [g, Set.indicator_of_mem ha, show (1 : ℝ) - (-1) = 2 by norm_num, one_div]
      · simp [Set.indicator_of_notMem ha]
    rw [hmul, lintegral_indicator measurableSet_Icc]
    exact lintegral_const_mul _ (hg_m.comp (measurable_const_add c))
  have himg : (c + ·) '' Set.Icc (-1 : ℝ) 1 = Set.Icc (c - 1) (c + 1) := by
    ext z
    simp only [Set.mem_image, Set.mem_Icc]
    exact ⟨fun ⟨t, ht, htz⟩ ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      fun hz ↦ ⟨z - c, ⟨by linarith [hz.1], by linarith [hz.2]⟩, by ring⟩⟩
  have hvol_shift : ∫⁻ e1 in Set.Icc (-1 : ℝ) 1, g (c + e1) ∂volume =
      ∫⁻ z in Set.Icc (c - 1) (c + 1), g z ∂volume := by
    rw [hmp.setLIntegral_comp_emb hemb g (Set.Icc (-1 : ℝ) 1), himg]
  have hg_eq : ∀ z, g z = ENNReal.ofReal (1 / 6 : ℝ) *
      (volume : Measure ℝ) {u2 | (z, u2) ∈ A₂ ∧ u2 ∈ Set.Icc (-3 : ℝ) 3} := fun z ↦ by
    dsimp [g, μ_u]
    rw [intervalUniformMeasure]
    have hzm : MeasurableSet {u2 | (z, u2) ∈ A₂} := hA₂_m.preimage measurable_prodMk_left
    rw [withDensity_apply _ hzm, lintegral_indicator measurableSet_Icc]
    have hset : Set.Icc (-3 : ℝ) 3 ∩ {u2 | (z, u2) ∈ A₂} =
        {u2 | (z, u2) ∈ A₂ ∧ u2 ∈ Set.Icc (-3 : ℝ) 3} := by
      ext u2; simp [and_comm]
    rw [Measure.restrict_restrict measurableSet_Icc, hset, setLIntegral_const,
      show ((3 : ℝ) - (-3))⁻¹ = 1 / 6 by norm_num]
  have hprod_eq : (volume.prod volume) (A₂ ∩ (Set.Icc (c - 1) (c + 1) ×ˢ Set.Icc (-3 : ℝ) 3)) =
      ∫⁻ z in Set.Icc (c - 1) (c + 1),
        (volume : Measure ℝ) {u2 | (z, u2) ∈ A₂ ∧ u2 ∈ Set.Icc (-3 : ℝ) 3} ∂volume := by
    have hS : MeasurableSet (A₂ ∩ (Set.Icc (c - 1) (c + 1) ×ˢ Set.Icc (-3 : ℝ) 3)) :=
      hA₂_m.inter (measurableSet_Icc.prod measurableSet_Icc)
    rw [Measure.prod_apply hS, ← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : z ∈ Set.Icc (c - 1) (c + 1)
    · rw [Set.indicator_of_mem hz]
      congr 1
      ext u2
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, Set.mem_ofPred_eq, hz,
        true_and]
    · rw [Set.indicator_of_notMem hz]
      have h0 : Prod.mk z ⁻¹' (A₂ ∩ (Set.Icc (c - 1) (c + 1) ×ˢ Set.Icc (-3 : ℝ) 3)) = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ hmem ↦ hz hmem.2.1
      rw [h0, measure_empty]
  have hvol_sec_m : Measurable (fun z : ℝ ↦
      (volume : Measure ℝ) {u2 | (z, u2) ∈ A₂ ∧ u2 ∈ Set.Icc (-3 : ℝ) 3}) := by
    have hm : MeasurableSet (A₂ ∩ (Set.univ ×ˢ Set.Icc (-3 : ℝ) 3)) :=
      hA₂_m.inter (MeasurableSet.univ.prod measurableSet_Icc)
    have hfn_eq : (fun z : ℝ ↦
        (volume : Measure ℝ) {u2 | (z, u2) ∈ A₂ ∧ u2 ∈ Set.Icc (-3 : ℝ) 3}) =
        fun z ↦ (volume : Measure ℝ) (Prod.mk z ⁻¹' (A₂ ∩ (Set.univ ×ˢ Set.Icc (-3 : ℝ) 3))) := by
      ext z
      congr 1
      ext u2
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod,
        Set.mem_univ, true_and]
    rw [hfn_eq]
    exact measurable_measure_prodMk_left hm
  change _ ≤ ∫⁻ e1, μ_u {u2 | (c + e1, u2) ∈ A₂} ∂μ_e
  rw [hmap_e, hvol_shift]
  simp_rw [hg_eq]
  rw [lintegral_const_mul _ hvol_sec_m, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num),
    show (1 / 2 : ℝ) * (1 / 6 : ℝ) = 1 / 12 by norm_num, ← hprod_eq]

/-- Joint intended-domain non-vacuity check for `cor_online_conv_rate_narx`: in the causal NARX
system `y_n = f(y_{n-1}, u_n) + e_n` (`d_y = 1, d_u = 0, s = 1`) with bounded controls
`u_n ∈ [-3, 3]`, uniform noise `e_n ∈ [-1, 1]`, non-constant snowflaked `1`-Lipschitz dynamics
`f(y, u) = (1 / 2) * clamp(-1, 1, y + u)`, and compact regular state box
`𝓧bar = [-3/2, 3/2] × [-3, 3]`, Doeblin regular sampling holds with stride `M = 2` and
minorization constant `C = 1 / 144`, jointly witnessing all hypotheses and the convergence-rate
conclusion of `cor_online_conv_rate_narx`. -/
theorem cor_online_conv_rate_narx_nonvacuity (p : ℝ≥0∞) [Fact (1 ≤ p)] {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℕ mΩ)
      (𝒰 : Set (Fin 1 → ℝ)) (u : ℤ → Ω → Fin 1 → ℝ) (y_init : ℤ → Ω → ℝ) (e : ℕ → Ω → ℝ)
      (f : ((Fin 1 → ℝ) × (Fin (0 + 1) → Fin 1 → ℝ)) → ℝ)
      (𝓧bar : Set (PiLp p (fun _ : Fin (1 + (0 + 1) * 1) ↦ ℝ))),
      IsProbabilityMeasure P ∧
      Bornology.IsBounded 𝒰 ∧
      (∀ i : ℤ, Measurable[ℱ i.toNat] (u i)) ∧
      (∀ i : ℤ, ∀ᵐ ω ∂P, u i ω ∈ 𝒰) ∧
      (∀ i : ℤ, Measurable[ℱ 0] (y_init i)) ∧
      (∀ i : ℤ, ∀ᵐ ω ∂P, |y_init i ω| ≤ (0 : ℝ)) ∧
      (∀ k, Measurable[ℱ (k + 1)] (e k)) ∧
      (∀ k, Indep (ℱ k) (MeasurableSpace.comap (e k) inferInstance) P) ∧
      IsBoundaryNoise e P 1 1 ∧
      LipschitzWith 1 (f ∘ (narxPiLpEquiv 1 0 1 p).symm ∘
        (ofSnowflaking :
          Metric.Snowflaking (PiLp p (fun _ : Fin (1 + (0 + 1) * 1) ↦ ℝ)) α hα₀ hα₁ → _)) ∧
      (∀ z, |f z| ≤ (1 / 2 : ℝ)) ∧
      (f (0, 0) = 0 ∧ f (0, fun _ _ ↦ 1) = 1 / 2) ∧
      HasRegularBallGeom 𝓧bar ∧
      IsRegularSampling ℱ
        (fun k ω ↦ narxPiLpEquiv 1 0 1 p (narxState f y_init u e k ω)) P 𝓧bar ∧
      (∃ C : ℝ, 0 ≤ C ∧
        Filter.IsBoundedUnder (· ≤ ·) atTop (fun n ↦ (convRateSeq (1 + (0 + 1) * 1) α 1 n)⁻¹ *
          ∫ ω, |f (narxState f y_init u e (n + 1) ω) -
            lipschitzInterp (X := Metric.Snowflaking _ α hα₀ hα₁)
              (Finset.range (n + 1)) (rangeSucc_nonempty n)
              (fun i ↦ toSnowflaking (narxPiLpEquiv 1 0 1 p (narxState f y_init u e i ω)))
              (fun i ↦ narxOutput f y_init u e i ω) 1
              (toSnowflaking (narxPiLpEquiv 1 0 1 p (narxState f y_init u e (n + 1) ω)))| ∂P) ∧
        Filter.limsup (fun n ↦ (convRateSeq (1 + (0 + 1) * 1) α 1 n)⁻¹ *
          ∫ ω, |f (narxState f y_init u e (n + 1) ω) -
            lipschitzInterp (X := Metric.Snowflaking _ α hα₀ hα₁)
              (Finset.range (n + 1)) (rangeSucc_nonempty n)
              (fun i ↦ toSnowflaking (narxPiLpEquiv 1 0 1 p (narxState f y_init u e i ω)))
              (fun i ↦ narxOutput f y_init u e i ω) 1
              (toSnowflaking (narxPiLpEquiv 1 0 1 p (narxState f y_init u e (n + 1) ω)))| ∂P)
          atTop ≤ C) := by
  let μ_u := intervalUniformMeasure (-3) 3
  let μ_e := intervalUniformMeasure (-1) 1
  have : IsProbabilityMeasure μ_u := isProbabilityMeasure_intervalUniformMeasure (by norm_num)
  have : IsProbabilityMeasure μ_e := isProbabilityMeasure_intervalUniformMeasure (by norm_num)
  let μ_coord : ℕ → Measure ℝ := fun n ↦ if Even n then μ_u else μ_e
  have : ∀ n, IsProbabilityMeasure (μ_coord n) := fun n ↦ by
    dsimp [μ_coord]; split_ifs <;> infer_instance
  let P : Measure (ℕ → ℝ) := Measure.infinitePi μ_coord
  have hP : IsProbabilityMeasure P := inferInstance
  let Z : ℕ → (ℕ → ℝ) → ℝ := fun n ω ↦ ω n
  have hZ_indep : iIndepFun Z P := TauCeti.Probability.iIndepFun_eval_infinitePi μ_coord
  let ℱ : Filtration ℕ inferInstance :=
    ⟨fun k ↦ TauCeti.Probability.blockSigma Z (Set.Iic (2 * k)),
      fun _ _ hkl ↦ TauCeti.Probability.blockSigma_mono (Set.Iic_subset_Iic.mpr (by omega)),
      fun _ ↦ TauCeti.Probability.blockSigma_le _ fun i _ ↦ measurable_pi_apply i⟩
  let 𝒰 : Set (Fin 1 → ℝ) := Metric.closedBall 0 3
  let u : ℤ → (ℕ → ℝ) → Fin 1 → ℝ := fun i ω _ ↦ if 0 ≤ i then ω (2 * i.toNat) else 0
  let y_init : ℤ → (ℕ → ℝ) → ℝ := fun _ _ ↦ 0
  let e : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω (2 * k + 1)
  let 𝓧bar : Set (PiLp p (fun _ : Fin 2 ↦ ℝ)) :=
    {v | ∀ i : Fin 2, v i ∈ Set.Icc (![-3 / 2, -3] i) (![3 / 2, 3] i)}
  have hbdd_𝒰 : Bornology.IsBounded 𝒰 := Metric.isBounded_closedBall
  have hu_meas : ∀ i : ℤ, Measurable[ℱ i.toNat] (u i) := fun i ↦ by
    refine @Measurable.of_eval _ _ _ (ℱ i.toNat) _ _ fun _ ↦ ?_
    by_cases hi : 0 ≤ i
    · have heq : (fun ω : ℕ → ℝ ↦ if 0 ≤ i then ω (2 * i.toNat) else 0) =
          Z (2 * i.toNat) := by ext ω; simp [Z, hi]
      rw [heq]
      exact TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (i := 2 * i.toNat)
        (Set.mem_Iic.mpr le_rfl)
    · have heq : (fun ω : ℕ → ℝ ↦ if 0 ≤ i then ω (2 * i.toNat) else 0) = fun _ ↦ 0 := by
        ext ω; simp [hi]
      rw [heq]
      exact measurable_const
  have hmap_even : ∀ m : ℕ, Measure.map (Z (2 * m)) P = μ_u := fun m ↦ by
    rw [Measure.infinitePi_map_eval]
    simp [μ_coord]
  have hmap_odd : ∀ m : ℕ, Measure.map (Z (2 * m + 1)) P = μ_e := fun m ↦ by
    rw [Measure.infinitePi_map_eval]
    simp [μ_coord]
  have hu_ae : ∀ i : ℤ, ∀ᵐ ω ∂P, u i ω ∈ 𝒰 := fun i ↦ by
    by_cases hi : 0 ≤ i
    · have hmem : ∀ᵐ ω ∂P, ω (2 * i.toNat) ∈ Set.Icc (-3 : ℝ) 3 := by
        rw [ae_iff]
        have hpre : {ω : ℕ → ℝ | ¬ ω (2 * i.toNat) ∈ Set.Icc (-3 : ℝ) 3} =
            Z (2 * i.toNat) ⁻¹' (Set.Icc (-3 : ℝ) 3)ᶜ := rfl
        rw [hpre, ← Measure.map_apply (measurable_pi_apply _) isClosed_Icc.measurableSet.compl,
          hmap_even i.toNat]
        dsimp [μ_u]
        rw [intervalUniformMeasure, withDensity_apply _ isClosed_Icc.measurableSet.compl]
        exact le_antisymm
          ((setLIntegral_mono' isClosed_Icc.measurableSet.compl fun t ht ↦
            (Set.indicator_of_notMem ht _).le).trans (by simp))
          bot_le
      filter_upwards [hmem] with ω hω
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_const]
      dsimp [u]
      simp only [hi, ↓reduceIte]
      exact abs_le.mpr hω
    · filter_upwards with ω
      dsimp [u]
      simp [𝒰, hi]
  have hy_meas : ∀ i : ℤ, Measurable[ℱ 0] (y_init i) := fun _ ↦ measurable_const
  have hy_bdd : ∀ i : ℤ, ∀ᵐ ω ∂P, |y_init i ω| ≤ (0 : ℝ) := fun _ ↦ ae_of_all _ fun _ ↦ by
    simp [y_init]
  have he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k) := fun k ↦
    TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (i := 2 * k + 1)
      (Set.mem_Iic.mpr (by omega))
  have he_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (e k) inferInstance) P := fun k ↦ by
    have hdisj : Disjoint (Set.Iic (2 * k)) {2 * k + 1} :=
      Set.disjoint_singleton_right.mpr (by simp only [Set.mem_Iic]; omega)
    have hind := TauCeti.Probability.indep_blockSigma_of_disjoint hZ_indep measurable_pi_apply hdisj
    have hle : MeasurableSpace.comap (e k) inferInstance ≤
        TauCeti.Probability.blockSigma Z {2 * k + 1} :=
      (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (i := 2 * k + 1)
        (Set.mem_singleton (2 * k + 1))).comap_le
    exact indep_of_indep_of_le_right hind hle
  have hindep_e : iIndepFun e P :=
    hZ_indep.precomp (fun i j (h : 2 * i + 1 = 2 * j + 1) ↦ by omega)
  have hnoise : IsBoundaryNoise e P 1 1 :=
    isBoundaryNoise_of_uniform one_pos hindep_e (fun k ↦ measurable_pi_apply _) fun k ↦ by
      rw [show e k = Z (2 * k + 1) from rfl, hmap_odd k]
      simp [μ_e, intervalUniformMeasure, show (1 : ℝ) - (-1) = 2 by norm_num]
  have hf_lip := lipschitzWith_narxClampFn p hα₀ hα₁
  have hf_val : narxClampFn (0, 0) = 0 ∧ narxClampFn (0, fun _ _ ↦ 1) = 1 / 2 := by
    constructor <;> simp [narxClampFn]
  have hreg_bar : HasRegularBallGeom 𝓧bar :=
    hasRegularBallGeom_pi_Icc (by decide : 1 ≤ 2) p _ _ fun i ↦ by
      fin_cases i <;> norm_num
  let X : ℕ → (ℕ → ℝ) → PiLp p (fun _ : Fin 2 ↦ ℝ) :=
    fun k ω ↦ narxPiLpEquiv 1 0 1 p (narxState narxClampFn y_init u e k ω)
  have hX_coords : ∀ m ω, X m ω =
      WithLp.toLp p ![((narxState narxClampFn y_init u e m ω).1 0),
        ((narxState narxClampFn y_init u e m ω).2 0 0)] := fun m ω ↦ by
    ext r
    dsimp [X]
    rw [narxPiLpEquiv_apply]
    fin_cases r
    · have h0 : finSumFinEquiv.symm (0 : Fin (1 + (0 + 1) * 1)) = Sum.inl 0 := by decide
      simp [Fin.zero_eta, h0]
    · have h1 : finSumFinEquiv.symm (1 : Fin (1 + (0 + 1) * 1)) = Sum.inr 0 := by decide
      have h1p : finProdFinEquiv.symm (0 : Fin ((0 + 1) * 1)) = ((0 : Fin 1), (0 : Fin 1)) := by
        decide
      simp [Fin.mk_one, h1, h1p]
  have hae_y : ∀ k, ∀ᵐ ω ∂P, narxOutput narxClampFn y_init u e k ω ∈
      Set.Icc (-3 / 2 : ℝ) (3 / 2) := fun k ↦ by
    filter_upwards [hnoise.isGeneralNoise.2.2.2.1 k] with ω hω
    rw [narxOutput_eq]
    have hf_b := abs_le.mp (abs_narxClampFn_le (narxState narxClampFn y_init u e k ω))
    exact ⟨by linarith [hf_b.1, hω.1], by linarith [hf_b.2, hω.2]⟩
  have hX_ae_bar : ∀ k, ∀ᵐ ω ∂P, X k ω ∈ 𝓧bar := fun k ↦ by
    have hu_k : ∀ᵐ ω ∂P, ω (2 * k) ∈ Set.Icc (-3 : ℝ) 3 := by
      filter_upwards [hu_ae (k : ℤ)] with ω hω
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_const] at hω
      dsimp [u] at hω
      exact abs_le.mp hω
    have hy_prev : ∀ᵐ ω ∂P,
        (narxState narxClampFn y_init u e k ω).1 0 ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2) := by
      cases k with
      | zero =>
        filter_upwards with ω
        simp [narxState_def, y_init]
        norm_num
      | succ m =>
        filter_upwards [hae_y m] with ω hω
        simpa [narxState_def] using hω
    filter_upwards [hy_prev, hu_k] with ω hyω huω
    rw [hX_coords k ω]
    intro i
    fin_cases i
    · simpa [WithLp.ofLp_toLp] using hyω
    · simpa [narxState_def, u, WithLp.ofLp_toLp] using huω
  have hreg : IsRegularSampling ℱ X P 𝓧bar := by
    refine ⟨0, 2, by decide, fun k _ ↦ hX_ae_bar k, 1 / 144, by norm_num,
      fun k _ F hF A hA𝓧 hAm ↦ ?_⟩
    let S : Set ℕ := Set.Iic (2 * k + 1)
    let T : Set ℕ := {2 * k + 2, 2 * k + 3, 2 * k + 4}
    have hST : Disjoint S T := by
      rw [Set.disjoint_iff]
      intro m ⟨hmS, hmT⟩
      simp only [S, Set.mem_Iic] at hmS
      simp only [T, Set.mem_insert_iff, Set.mem_singleton_iff] at hmT
      omega
    let U : (ℕ → ℝ) → ℝ × ℝ := fun ω ↦ (F.indicator (fun _ ↦ (1 : ℝ)) ω,
      narxOutput narxClampFn y_init u e k ω)
    let V : (ℕ → ℝ) → ℝ × ℝ × ℝ := fun ω ↦ (ω (2 * k + 2), ω (2 * k + 3), ω (2 * k + 4))
    have hF_mS : MeasurableSet[TauCeti.Probability.blockSigma Z S] F :=
      TauCeti.Probability.blockSigma_mono (Set.Iic_subset_Iic.mpr (by omega)) _ hF
    have hy_mS : Measurable[TauCeti.Probability.blockSigma Z S]
        (narxOutput narxClampFn y_init u e k) :=
      measurable_narxOutput_block Z u (fun m ↦ by ext ω _; simp [u, Z])
        e (fun _ ↦ rfl) y_init (fun _ ↦ rfl) k
    have hU_mS : Measurable[TauCeti.Probability.blockSigma Z S] U :=
      (measurable_const.indicator hF_mS).prodMk hy_mS
    have hV_mT : Measurable[TauCeti.Probability.blockSigma Z T] V :=
      (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (i := 2 * k + 2)
        (by simp [T])).prodMk
        ((TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (i := 2 * k + 3)
          (by simp [T])).prodMk
          (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (i := 2 * k + 4)
            (by simp [T])))
    have hU_top : Measurable U :=
      hU_mS.mono (TauCeti.Probability.blockSigma_le S fun _ _ ↦ measurable_pi_apply _) le_rfl
    have hV_top : Measurable V :=
      hV_mT.mono (TauCeti.Probability.blockSigma_le T fun _ _ ↦ measurable_pi_apply _) le_rfl
    have hind_UV : IndepFun U V P := by
      have hind_sig := TauCeti.Probability.indep_blockSigma_of_disjoint hZ_indep
        measurable_pi_apply hST
      exact (IndepFun_iff_Indep U V P).mpr
        (indep_of_indep_of_le hind_sig hU_mS.comap_le hV_mT.comap_le)
    have hmap_UV : Measure.map (fun ω ↦ (U ω, V ω)) P = (Measure.map U P).prod (Measure.map V P) :=
      (indepFun_iff_map_prod_eq_prod_map_map hU_top.aemeasurable hV_top.aemeasurable).mp hind_UV
    have hmap_V : Measure.map V P = μ_u.prod (μ_e.prod μ_u) := by
      let V₂ : (ℕ → ℝ) → ℝ × ℝ := fun ω ↦ (ω (2 * k + 3), ω (2 * k + 4))
      have hind1 : IndepFun (Z (2 * k + 2)) V₂ P := by
        have hdisj1 : Disjoint ({2 * k + 2} : Set ℕ) {2 * k + 3, 2 * k + 4} := by
          rw [Set.disjoint_singleton_left]
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          omega
        have hs1 := TauCeti.Probability.indep_blockSigma_of_disjoint hZ_indep
          measurable_pi_apply hdisj1
        have hm1 : Measurable[TauCeti.Probability.blockSigma Z {2 * k + 2}] (Z (2 * k + 2)) :=
          TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (i := 2 * k + 2)
            (Set.mem_singleton _)
        have hm2 : Measurable[TauCeti.Probability.blockSigma Z {2 * k + 3, 2 * k + 4}] V₂ :=
          (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (i := 2 * k + 3)
            (by simp)).prodMk
            (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (i := 2 * k + 4)
              (by simp))
        exact (IndepFun_iff_Indep _ _ P).mpr (indep_of_indep_of_le hs1 hm1.comap_le hm2.comap_le)
      have hind2 : IndepFun (Z (2 * k + 3)) (Z (2 * k + 4)) P :=
        hZ_indep.indepFun (by omega : 2 * k + 3 ≠ 2 * k + 4)
      have hV_comp : V = fun ω ↦ (Z (2 * k + 2) ω, V₂ ω) := rfl
      rw [hV_comp, (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply _).aemeasurable
        ((measurable_pi_apply _).prodMk (measurable_pi_apply _)).aemeasurable).mp hind1]
      change (Measure.map (Z (2 * k + 2)) P).prod
          (Measure.map (fun ω ↦ (Z (2 * k + 3) ω, Z (2 * k + 4) ω)) P) = _
      rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply _).aemeasurable
          (measurable_pi_apply _).aemeasurable).mp hind2,
        show 2 * k + 2 = 2 * (k + 1) by omega, hmap_even (k + 1),
        show 2 * k + 3 = 2 * (k + 1) + 1 by omega, hmap_odd (k + 1),
        show 2 * k + 4 = 2 * (k + 2) by omega, hmap_even (k + 2)]
    let Φ : ℝ → ℝ × ℝ × ℝ → PiLp p (fun _ : Fin 2 ↦ ℝ) := fun y0 t ↦
      WithLp.toLp p ![(1 / 2 : ℝ) * max (-1 : ℝ) (min 1 (y0 + t.1)) + t.2.1, t.2.2]
    have hX_eq_Φ : ∀ ω, X (k + 2) ω = Φ (U ω).2 (V ω) := fun ω ↦ by
      rw [hX_coords (k + 2) ω]
      congr 1
      ext r
      fin_cases r
      · change (narxState narxClampFn y_init u e (k + 2) ω).1 0 =
          (1 / 2 : ℝ) *
            max (-1 : ℝ) (min 1 (narxOutput narxClampFn y_init u e k ω + ω (2 * k + 2))) +
            ω (2 * k + 3)
        rw [narxState_def]
        dsimp only
        have hi_eq : ((k + 2 : ℕ) : ℤ) - (1 : ℕ) + (0 : Fin 1) = (k + 1 : ℕ) := by omega
        have hi_nn : (0 : ℤ) ≤ (k + 1 : ℕ) := by omega
        rw [hi_eq]
        simp only [hi_nn, ↓reduceIte, Int.toNat_natCast, narxOutput_succ_eq]
        have hu1_nn : (0 : ℤ) ≤ (k : ℤ) + 1 := by omega
        dsimp [narxClampFn, u]
        simp only [hu1_nn, ↓reduceIte, show 2 * (k + 1) = 2 * k + 2 by omega,
          show e (k + 1) ω = ω (2 * k + 3) by dsimp [e]; ring_nf]
      · change (narxState narxClampFn y_init u e (k + 2) ω).2 0 0 = ω (2 * k + 4)
        rw [narxState_def]
        dsimp [u]
        have hu2_nn : (0 : ℤ) ≤ (k : ℤ) + 2 - 0 + 0 := by omega
        have hu2_nat : ((k : ℤ) + 2 - 0 + 0).toNat = k + 2 := by omega
        simp only [hu2_nn, ↓reduceIte, hu2_nat, show 2 * (k + 2) = 2 * k + 4 by omega]
    let E_set : Set ((ℝ × ℝ) × (ℝ × ℝ × ℝ)) := {q | q.1.1 = 1 ∧ Φ q.1.2 q.2 ∈ A}
    have hΦ_meas : Measurable (Function.uncurry Φ) := by
      have hm1 : Measurable (fun z : ℝ × (ℝ × ℝ × ℝ) ↦
          (1 / 2 : ℝ) * max (-1 : ℝ) (min 1 (z.1 + z.2.1)) + z.2.2.1) :=
        (measurable_const.mul (measurable_const.max (measurable_const.min
          (measurable_fst.add (measurable_fst.comp measurable_snd))))).add
          (measurable_fst.comp (measurable_snd.comp measurable_snd))
      have hm2 : Measurable (fun z : ℝ × (ℝ × ℝ × ℝ) ↦ z.2.2.2) :=
        measurable_snd.comp (measurable_snd.comp measurable_snd)
      refine (WithLp.measurable_toLp p _).comp (measurable_pi_iff.mpr fun r ↦ ?_)
      fin_cases r
      · simpa using hm1
      · simpa using hm2
    have hE_meas : MeasurableSet E_set :=
      ((measurable_fst.comp measurable_fst) (measurableSet_singleton 1)).inter
        (hAm.preimage (hΦ_meas.comp (Measurable.prodMk (measurable_snd.comp measurable_fst)
          measurable_snd)))
    have hpre_eq : F ∩ {ω | X (k + 2) ω ∈ A} = (fun ω ↦ (U ω, V ω)) ⁻¹' E_set := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, E_set, U]
      rw [hX_eq_Φ ω]
      constructor
      · rintro ⟨hωF, hωA⟩
        exact ⟨Set.indicator_of_mem hωF _, hωA⟩
      · rintro ⟨h1, hωA⟩
        refine ⟨?_, hωA⟩
        by_contra hnot
        rw [Set.indicator_of_notMem hnot] at h1
        norm_num at h1
    have hmeas_eq : P (F ∩ {ω | X (k + 2) ω ∈ A}) =
        ∫⁻ uv, (Measure.map V P) {t | (uv, t) ∈ E_set} ∂(Measure.map U P) := by
      rw [hpre_eq, ← Measure.map_apply (hU_top.prodMk hV_top) hE_meas, hmap_UV,
        Measure.prod_apply hE_meas]
      rfl
    let e₂ := MeasurableEquiv.piFinTwo fun _ : Fin 2 ↦ ℝ
    let A₂ : Set (ℝ × ℝ) := e₂.symm ⁻¹' ((WithLp.toLp p) ⁻¹' A)
    have hA_pre_m : MeasurableSet ((WithLp.toLp p) ⁻¹' A) :=
      hAm.preimage (WithLp.measurable_toLp p _)
    have hA₂_m : MeasurableSet A₂ := hA_pre_m.preimage e₂.symm.measurable
    have hA₂_vol : (volume.prod volume) A₂ = haarPiLp p 2 A := by
      have hmp := MeasureTheory.volume_preserving_piFinTwo fun _ : Fin 2 ↦ ℝ
      have hvol_eq : (volume : Measure (ℝ × ℝ)) = (volume.prod volume) := rfl
      rw [← hvol_eq, haarPiLp_def, Measure.map_apply (WithLp.measurable_toLp p _) hAm]
      have hpre_e₂ : e₂ ⁻¹' A₂ = (WithLp.toLp p) ⁻¹' A := by
        ext v; simp [A₂]
      rw [← hpre_e₂]
      exact (hmp.measure_preimage hA₂_m.nullMeasurableSet).symm
    have hA₂_sub : A₂ ⊆ (Set.Icc (-3 / 2 : ℝ) (3 / 2) ×ˢ Set.Icc (-3 : ℝ) 3) := by
      intro q hq
      have hmem : WithLp.toLp p (e₂.symm q) ∈ A := hq
      have hbar := hA𝓧 hmem
      have h0 := hbar 0
      have h1 := hbar 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, e₂,
        MeasurableEquiv.piFinTwo_symm_apply] at h0 h1
      exact ⟨h0, h1⟩
    have hV_lb : ∀ y0 ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2),
        ENNReal.ofReal (1 / 144 : ℝ) * haarPiLp p 2 A ≤
          (Measure.map V P) {t | Φ y0 t ∈ A} := by
      intro y0 hy0
      rw [hmap_V]
      have hS_m : MeasurableSet {t : ℝ × ℝ × ℝ | Φ y0 t ∈ A} :=
        hAm.preimage (hΦ_meas.comp (measurable_const.prodMk measurable_id))
      rw [Measure.prod_apply hS_m]
      let I₁ : Set ℝ := Set.Icc (-3 : ℝ) (-5 / 2)
      let I₂ : Set ℝ := Set.Icc (5 / 2 : ℝ) 3
      have hI₁₂ : Disjoint I₁ I₂ := by
        rw [Set.disjoint_iff]
        intro t ⟨ht1, ht2⟩
        linarith [ht1.2, ht2.1]
      have h_split : (∫⁻ u1 in I₁, (μ_e.prod μ_u) {q | Φ y0 (u1, q) ∈ A} ∂μ_u) +
          (∫⁻ u1 in I₂, (μ_e.prod μ_u) {q | Φ y0 (u1, q) ∈ A} ∂μ_u) ≤
          ∫⁻ u1, (μ_e.prod μ_u) {q | Φ y0 (u1, q) ∈ A} ∂μ_u := by
        rw [← lintegral_union measurableSet_Icc hI₁₂]
        exact setLIntegral_le_lintegral _ _
      have hμu_I1 : μ_u I₁ = ENNReal.ofReal (1 / 12 : ℝ) := by
        dsimp only [μ_u, I₁]
        rw [intervalUniformMeasure, withDensity_apply _ measurableSet_Icc,
          lintegral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
          Set.inter_eq_self_of_subset_right
            (show Set.Icc (-3 : ℝ) (-5 / 2) ⊆ Set.Icc (-3) 3 from
              fun t ht ↦ ⟨ht.1, by linarith [ht.2]⟩),
          setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; norm_num
      have hμu_I2 : μ_u I₂ = ENNReal.ofReal (1 / 12 : ℝ) := by
        dsimp only [μ_u, I₂]
        rw [intervalUniformMeasure, withDensity_apply _ measurableSet_Icc,
          lintegral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
          Set.inter_eq_self_of_subset_right
            (show Set.Icc (5 / 2 : ℝ) 3 ⊆ Set.Icc (-3) 3 from
              fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩),
          setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; norm_num
      have hpart1 : ENNReal.ofReal (1 / 144 : ℝ) *
          (volume.prod volume) (A₂ ∩ (Set.Icc (-3 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-3 : ℝ) 3)) ≤
          ∫⁻ u1 in I₁, (μ_e.prod μ_u) {q | Φ y0 (u1, q) ∈ A} ∂μ_u := by
        have hconst : ∀ u1 ∈ I₁,
            ENNReal.ofReal (1 / 12 : ℝ) * (volume.prod volume)
              (A₂ ∩ (Set.Icc (-3 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-3 : ℝ) 3)) ≤
              (μ_e.prod μ_u) {q | Φ y0 (u1, q) ∈ A} := fun u1 hu1 ↦ by
          have hclamp : (1 / 2 : ℝ) * max (-1 : ℝ) (min 1 (y0 + u1)) = -1 / 2 := by
            have hle : y0 + u1 ≤ -1 := by linarith [hy0.2, hu1.2]
            rw [min_eq_right (by linarith), max_eq_left hle]
            norm_num
          have hset_eq : {q : ℝ × ℝ | Φ y0 (u1, q) ∈ A} =
              {q : ℝ × ℝ | (-1 / 2 + q.1, q.2) ∈ A₂} := by
            ext q
            simp only [Set.mem_ofPred_eq, Φ, hclamp, A₂, Set.mem_preimage]
            have heq : (![-1 / 2 + q.1, q.2] : Fin 2 → ℝ) = e₂.symm (-1 / 2 + q.1, q.2) := by
              ext r; fin_cases r <;> rfl
            rw [← heq]
          rw [hset_eq]
          have hlb := prod_uniform_shifted_measure_ge p A hAm (-1 / 2)
          simpa only [show (-1 / 2 : ℝ) - 1 = -3 / 2 by norm_num,
            show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using hlb
        calc
          ENNReal.ofReal (1 / 144 : ℝ) *
              (volume.prod volume) (A₂ ∩ (Set.Icc (-3 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-3 : ℝ) 3))
              = ENNReal.ofReal (1 / 12 : ℝ) * (ENNReal.ofReal (1 / 12 : ℝ) *
                  (volume.prod volume)
                    (A₂ ∩ (Set.Icc (-3 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-3 : ℝ) 3))) := by
                rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
                congr 2; norm_num
          _ = ∫⁻ _ in I₁, ENNReal.ofReal (1 / 12 : ℝ) * (volume.prod volume)
                  (A₂ ∩ (Set.Icc (-3 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-3 : ℝ) 3)) ∂μ_u := by
                rw [setLIntegral_const, hμu_I1, mul_comm]
          _ ≤ ∫⁻ u1 in I₁, (μ_e.prod μ_u) {q | Φ y0 (u1, q) ∈ A} ∂μ_u :=
                setLIntegral_mono' measurableSet_Icc hconst
      have hpart2 : ENNReal.ofReal (1 / 144 : ℝ) *
          (volume.prod volume) (A₂ ∩ (Set.Icc (-1 / 2 : ℝ) (3 / 2) ×ˢ Set.Icc (-3 : ℝ) 3)) ≤
          ∫⁻ u1 in I₂, (μ_e.prod μ_u) {q | Φ y0 (u1, q) ∈ A} ∂μ_u := by
        have hconst : ∀ u1 ∈ I₂,
            ENNReal.ofReal (1 / 12 : ℝ) * (volume.prod volume)
              (A₂ ∩ (Set.Icc (-1 / 2 : ℝ) (3 / 2) ×ˢ Set.Icc (-3 : ℝ) 3)) ≤
              (μ_e.prod μ_u) {q | Φ y0 (u1, q) ∈ A} := fun u1 hu1 ↦ by
          have hclamp : (1 / 2 : ℝ) * max (-1 : ℝ) (min 1 (y0 + u1)) = 1 / 2 := by
            have hge : 1 ≤ y0 + u1 := by linarith [hy0.1, hu1.1]
            rw [min_eq_left hge, max_eq_right (by norm_num)]
            norm_num
          have hset_eq : {q : ℝ × ℝ | Φ y0 (u1, q) ∈ A} =
              {q : ℝ × ℝ | (1 / 2 + q.1, q.2) ∈ A₂} := by
            ext q
            simp only [Set.mem_ofPred_eq, Φ, hclamp, A₂, Set.mem_preimage]
            have heq : (![1 / 2 + q.1, q.2] : Fin 2 → ℝ) = e₂.symm (1 / 2 + q.1, q.2) := by
              ext r; fin_cases r <;> rfl
            rw [← heq]
          rw [hset_eq]
          have hlb := prod_uniform_shifted_measure_ge p A hAm (1 / 2)
          simpa only [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num,
            show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] using hlb
        calc
          ENNReal.ofReal (1 / 144 : ℝ) *
              (volume.prod volume) (A₂ ∩ (Set.Icc (-1 / 2 : ℝ) (3 / 2) ×ˢ Set.Icc (-3 : ℝ) 3))
              = ENNReal.ofReal (1 / 12 : ℝ) * (ENNReal.ofReal (1 / 12 : ℝ) *
                  (volume.prod volume)
                    (A₂ ∩ (Set.Icc (-1 / 2 : ℝ) (3 / 2) ×ˢ Set.Icc (-3 : ℝ) 3))) := by
                rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
                congr 2; norm_num
          _ = ∫⁻ _ in I₂, ENNReal.ofReal (1 / 12 : ℝ) * (volume.prod volume)
                  (A₂ ∩ (Set.Icc (-1 / 2 : ℝ) (3 / 2) ×ˢ Set.Icc (-3 : ℝ) 3)) ∂μ_u := by
                rw [setLIntegral_const, hμu_I2, mul_comm]
          _ ≤ ∫⁻ u1 in I₂, (μ_e.prod μ_u) {q | Φ y0 (u1, q) ∈ A} ∂μ_u :=
                setLIntegral_mono' measurableSet_Icc hconst
      have hcov_A₂ : A₂ ⊆
          (A₂ ∩ (Set.Icc (-3 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-3 : ℝ) 3)) ∪
          (A₂ ∩ (Set.Icc (-1 / 2 : ℝ) (3 / 2) ×ˢ Set.Icc (-3 : ℝ) 3)) := by
        intro q hq
        have hs := hA₂_sub hq
        by_cases hq1 : q.1 ≤ 1 / 2
        · exact Or.inl ⟨hq, ⟨⟨hs.1.1, hq1⟩, hs.2⟩⟩
        · exact Or.inr ⟨hq, ⟨⟨by linarith, hs.1.2⟩, hs.2⟩⟩
      have hunion_le : (volume.prod volume) A₂ ≤
          (volume.prod volume) (A₂ ∩ (Set.Icc (-3 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-3 : ℝ) 3)) +
          (volume.prod volume) (A₂ ∩ (Set.Icc (-1 / 2 : ℝ) (3 / 2) ×ˢ Set.Icc (-3 : ℝ) 3)) :=
        (measure_mono hcov_A₂).trans (measure_union_le _ _)
      calc
        ENNReal.ofReal (1 / 144 : ℝ) * haarPiLp p 2 A
            = ENNReal.ofReal (1 / 144 : ℝ) * (volume.prod volume) A₂ := by rw [hA₂_vol]
        _ ≤ ENNReal.ofReal (1 / 144 : ℝ) *
              ((volume.prod volume) (A₂ ∩ (Set.Icc (-3 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-3 : ℝ) 3)) +
               (volume.prod volume)
                 (A₂ ∩ (Set.Icc (-1 / 2 : ℝ) (3 / 2) ×ˢ Set.Icc (-3 : ℝ) 3))) := by
              gcongr
        _ = ENNReal.ofReal (1 / 144 : ℝ) *
              (volume.prod volume) (A₂ ∩ (Set.Icc (-3 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-3 : ℝ) 3)) +
            ENNReal.ofReal (1 / 144 : ℝ) *
              (volume.prod volume) (A₂ ∩ (Set.Icc (-1 / 2 : ℝ) (3 / 2) ×ˢ Set.Icc (-3 : ℝ) 3)) :=
              mul_add _ _ _
        _ ≤ (∫⁻ u1 in I₁, (μ_e.prod μ_u) {q | Φ y0 (u1, q) ∈ A} ∂μ_u) +
            (∫⁻ u1 in I₂, (μ_e.prod μ_u) {q | Φ y0 (u1, q) ∈ A} ∂μ_u) :=
              add_le_add hpart1 hpart2
        _ ≤ ∫⁻ u1, (μ_e.prod μ_u) {q | Φ y0 (u1, q) ∈ A} ∂μ_u := h_split
    let GoodU : Set (ℝ × ℝ) := {uv | uv.1 = 1 ∧ uv.2 ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2)}
    have hGoodU_m : MeasurableSet GoodU :=
      (measurable_fst (measurableSet_singleton 1)).inter (measurable_snd measurableSet_Icc)
    have hU_good_eq : (Measure.map U P) GoodU = P F := by
      rw [Measure.map_apply hU_top hGoodU_m]
      have hF_top : MeasurableSet F := ℱ.le k _ hF
      let GoodY : Set (ℕ → ℝ) :=
        {ω | narxOutput narxClampFn y_init u e k ω ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2)}
      let BadY : Set (ℕ → ℝ) :=
        {ω | ¬ narxOutput narxClampFn y_init u e k ω ∈ Set.Icc (-3 / 2 : ℝ) (3 / 2)}
      have hsub_null : P (F ∩ BadY) = 0 :=
        measure_mono_null Set.inter_subset_right (ae_iff.mp (hae_y k))
      have hpre_good : U ⁻¹' GoodU = F ∩ GoodY := by
        ext ω
        simp only [Set.mem_preimage, GoodU, GoodY, Set.mem_ofPred_eq, U, Set.mem_inter_iff]
        constructor
        · rintro ⟨h1, hy⟩
          refine ⟨?_, hy⟩
          by_contra hnot
          rw [Set.indicator_of_notMem hnot] at h1
          norm_num at h1
        · rintro ⟨hωF, hy⟩
          exact ⟨Set.indicator_of_mem hωF _, hy⟩
      rw [hpre_good]
      have hsym : F = (F ∩ GoodY) ∪ (F ∩ BadY) := by
        ext ω
        simp only [Set.mem_union, Set.mem_inter_iff, GoodY, BadY, Set.mem_ofPred_eq]
        tauto
      have hdisj_FB : Disjoint (F ∩ GoodY) (F ∩ BadY) :=
        Set.disjoint_left.mpr fun _ (h1 : _ ∧ _) (h2 : _ ∧ _) ↦ h2.2 h1.2
      have hm_BadY : MeasurableSet (F ∩ BadY) :=
        hF_top.inter (measurableSet_Icc.preimage (hy_mS.mono
          (TauCeti.Probability.blockSigma_le S fun _ _ ↦ measurable_pi_apply _) le_rfl)).compl
      conv_rhs => rw [hsym]
      rw [measure_union hdisj_FB hm_BadY, hsub_null, add_zero]
    have hP_enn_lb : ENNReal.ofReal (1 / 144 : ℝ) * haarPiLp p 2 A * P F ≤
        P (F ∩ {ω | X (k + 2) ω ∈ A}) := by
      rw [hmeas_eq]
      calc
        ENNReal.ofReal (1 / 144 : ℝ) * haarPiLp p 2 A * P F
            = (ENNReal.ofReal (1 / 144 : ℝ) * haarPiLp p 2 A) * (Measure.map U P) GoodU := by
              rw [hU_good_eq]
        _ = ∫⁻ _ in GoodU, ENNReal.ofReal (1 / 144 : ℝ) * haarPiLp p 2 A ∂(Measure.map U P) := by
              rw [setLIntegral_const]
        _ ≤ ∫⁻ uv in GoodU, (Measure.map V P) {t | (uv, t) ∈ E_set} ∂(Measure.map U P) := by
              refine setLIntegral_mono' hGoodU_m fun uv huv ↦ ?_
              have hset : {t | (uv, t) ∈ E_set} = {t | Φ uv.2 t ∈ A} := by
                ext t; simp [E_set, huv.1]
              rw [hset]
              exact hV_lb uv.2 huv.2
        _ ≤ ∫⁻ uv, (Measure.map V P) {t | (uv, t) ∈ E_set} ∂(Measure.map U P) :=
              setLIntegral_le_lintegral _ _
    have hfin_haar : haarPiLp p 2 A ≠ ⊤ := by
      have : (haarPiLp p 2).IsAddHaarMeasure := isAddHaarMeasure_haarPiLp p 2
      exact ((measure_mono hA𝓧).trans_lt hreg_bar.1.isBounded.measure_lt_top).ne
    have hfin_lhs : ENNReal.ofReal (1 / 144 : ℝ) * haarPiLp p 2 A * P F ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_haar) (measure_ne_top P _)
    have hto := ENNReal.toReal_mono (measure_ne_top P _) hP_enn_lb
    simpa [Measure.real, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 144)] using hto
  exact ⟨ℕ → ℝ, inferInstance, P, ℱ, 𝒰, u, y_init, e, narxClampFn, 𝓧bar, hP, hbdd_𝒰, hu_meas,
    hu_ae, hy_meas, hy_bdd, he_meas, he_indep, hnoise, hf_lip, abs_narxClampFn_le, hf_val,
    hreg_bar, hreg, cor_online_conv_rate_narx ℱ 1 0 1 hα₀ hα₁ hbdd_𝒰 hu_meas hu_ae hy_meas
      hy_bdd he_meas he_indep hnoise hf_lip abs_narxClampFn_le le_rfl hreg_bar hreg⟩

end NarxWitness

end Papers.arxiv_2310_07039

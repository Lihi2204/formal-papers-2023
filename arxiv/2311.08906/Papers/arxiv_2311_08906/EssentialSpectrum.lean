module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Borisov, Andrey Piatnitski, Elena
   Zhizhina, "Non-local convolution type operators with potential: essential and infinite
   discrete spectrum", arXiv:2311.08906v1, https://arxiv.org/abs/2311.08906v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fredholm.EssentialSpectrum
public import PaperLib.Analysis.Spectral.EssentialMinimax.Basic
public import Papers.arxiv_2311_08906.Defs

import PaperLib.Analysis.IntegralEquation.Compact
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.DerivedSet
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel.Transport

/-!
# Essential Spectrum of Non-Local Convolution Operators with Potential

Characterization of the essential spectrum of `nonlocalOp a V = convolutionOp a + potentialOp V` on
`L²(ℝᵈ; ℂ)` (`Theorem \ref{T1}` of `arXiv:2311.08906`), together with compactness of
`convolutionOp a ∘L potentialOp V` and spectral edge formulas for `essentialInf` and `essentialSup`.

## Main declarations

* `Papers.«arxiv-2311.08906».mem_essentialSpectrum_of_weaklyNull`: weak Weyl sequence criterion.
* `Papers.«arxiv-2311.08906».isCompactOperator_convolutionOp_comp_potentialOp`: compactness of
  `convolutionOp a ∘L potentialOp V` for `a ∈ L¹` and `V ∈ L^∞` vanishing at infinity.
* `Papers.«arxiv-2311.08906».realEssentialSpectrum_nonlocalOp`,
  `Papers.«arxiv-2311.08906».essentialSpectrum_nonlocalOp`: exact essential spectrum identity
  `σ_ess(L) = [a_min, a_max] ∪ essRange V`.
* `Papers.«arxiv-2311.08906».theorem_T1`: full statement of Theorem 1 (`\label{T1}`), including
  the essential spectrum, containment of the discrete spectrum, and accumulation on the boundary.

## Source correspondence

* `main.tex` (`arXiv:2311.08906`):
  Section 3 (`\label{T1}`, `main.tex:321-414`).

-/

public section

noncomputable section

open MeasureTheory Filter Set Topology ContinuousLinearMap FourierTransform
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate ContDiff SchwartzMap

namespace Papers.arxiv_2311_08906

section HilbertAndWeyl

variable {d : ℕ}

/-- When `0 < d`, `L²(ℝᵈ; ℂ)` is infinite-dimensional. -/
theorem not_finiteDimensional_L2 (hd : 0 < d) :
    ¬ FiniteDimensional ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  refine L2.not_finiteDimensional_of_pairwise_disjoint
    (A := fun k : ℕ ↦ Metric.ball ((k : ℝ) • e) (1 / 4))
    (fun _ ↦ measurableSet_ball)
    (fun k ↦ Metric.isOpen_ball.measure_ne_zero volume
      ⟨(k : ℝ) • e, Metric.mem_ball_self (by norm_num)⟩)
    (fun _ ↦ measure_ball_lt_top.ne) ?_
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hi hj
  rw [Metric.mem_ball, dist_eq_norm] at hi hj
  have hdiff : ‖((i : ℝ) - (j : ℝ)) • e‖ ≤ ‖x - (i : ℝ) • e‖ + ‖x - (j : ℝ) • e‖ := by
    calc ‖((i : ℝ) - (j : ℝ)) • e‖
        = ‖(x - (j : ℝ) • e) - (x - (i : ℝ) • e)‖ := by
          congr 1; rw [sub_smul]; abel
      _ ≤ ‖x - (j : ℝ) • e‖ + ‖x - (i : ℝ) • e‖ := norm_sub_le _ _
      _ = ‖x - (i : ℝ) • e‖ + ‖x - (j : ℝ) • e‖ := add_comm _ _
  rw [norm_smul, Real.norm_eq_abs, he, mul_one] at hdiff
  have h1 : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by
    rcases lt_or_gt_of_ne hij with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      rw [abs_of_neg (by linarith)]; linarith
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      rw [abs_of_pos (by linarith)]; linarith
  linarith

/-- Weak Weyl criterion on a complex Hilbert space: a weakly null sequence of unit vectors `u n`
satisfying `‖T (u n) - μ • u n‖ → 0` witnesses `μ ∈ essentialSpectrum ℂ T`. -/
theorem mem_essentialSpectrum_of_weaklyNull {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →L[ℂ] H) (μ : ℂ) {u : ℕ → H}
    (hu_norm : ∀ n, ‖u n‖ = 1)
    (hu_approx : Tendsto (fun n ↦ ‖T (u n) - μ • u n‖) atTop (𝓝 0))
    (hu_weak : ∀ v : H, Tendsto (fun n ↦ ⟪v, u n⟫_ℂ) atTop (𝓝 0)) :
    μ ∈ essentialSpectrum ℂ T := by
  rw [mem_essentialSpectrum_iff]
  intro hF
  obtain ⟨S, hSA, -⟩ := (TauCeti.isFredholm_iff_exists_isCompactOperator_comp_sub_one).mp hF
  let K : H →L[ℂ] H := 1 - S.comp (T - μ • 1)
  have hK : IsCompactOperator K := by
    rw [show K = -(S.comp (T - μ • 1) - 1) by dsimp [K]; abel]
    simpa only [FunLike.coe_neg] using hSA.neg
  obtain ⟨y, -, φ, hφ_mono, hφ_lim⟩ := (hK.isCompact_closure_image_closedBall 1).tendsto_subseq
    fun n ↦ subset_closure ⟨u n, by simp [Metric.mem_closedBall, hu_norm n], rfl⟩
  have hSA_lim : Tendsto (fun n ↦ S ((T - μ • 1) (u (φ n)))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (g := fun n ↦ ‖S‖ * ‖T (u (φ n)) - μ • u (φ n)‖)
      (fun _ ↦ norm_nonneg _) (fun n ↦ (S.le_opNorm _).trans_eq (by simp)) ?_
    simpa using (tendsto_const_nhds (x := ‖S‖)).mul (hu_approx.comp hφ_mono.tendsto_atTop)
  have hu_lim : Tendsto (fun n ↦ u (φ n)) atTop (𝓝 y) :=
    ((hφ_lim.add hSA_lim).congr fun n ↦ by
      change (u (φ n) - S ((T - μ • 1) (u (φ n)))) + S ((T - μ • 1) (u (φ n))) = u (φ n)
      abel).trans (by rw [add_zero])
  have hy_norm : ‖y‖ = 1 :=
    tendsto_nhds_unique (continuous_norm.continuousAt.tendsto.comp hu_lim)
      ((tendsto_const_nhds (x := (1 : ℝ))).congr fun n ↦ (hu_norm (φ n)).symm)
  have hy_inner1 : Tendsto (fun n ↦ ⟪y, u (φ n)⟫_ℂ) atTop (𝓝 ⟪y, y⟫_ℂ) :=
    (continuous_const.inner continuous_id).continuousAt.tendsto.comp hu_lim
  have hy_inner2 : Tendsto (fun n ↦ ⟪y, u (φ n)⟫_ℂ) atTop (𝓝 0) :=
    (hu_weak y).comp hφ_mono.tendsto_atTop
  have hy_zero : ⟪y, y⟫_ℂ = 0 := tendsto_nhds_unique hy_inner1 hy_inner2
  have hy0 : y = 0 := inner_self_eq_zero.mp hy_zero
  rw [hy0, norm_zero] at hy_norm
  exact zero_ne_one hy_norm

private theorem tendsto_inner_of_support_measure_tendsto
    {φ : ℕ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hnorm : ∀ n, ‖φ n‖ = 1) {S : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hSm : ∀ n, MeasurableSet (S n))
    (hS0 : Tendsto (fun n ↦ (volume : Measure (EuclideanSpace ℝ (Fin d))) (S n)) atTop (𝓝 0))
    (hsupp : ∀ n, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      x ∉ S n → (φ n : EuclideanSpace ℝ (Fin d) → ℂ) x = 0)
    (v : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Tendsto (fun n ↦ ⟪v, φ n⟫_ℂ) atTop (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin d)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hint_v : HasFiniteIntegral (fun x : E ↦ ‖(v : E → ℂ) x‖ ^ 2) volume := by
    have hi : Integrable (fun x : E ↦ ‖(v : E → ℂ) x‖ ^ 2) volume := by
      simpa using (Lp.memLp v).integrable_norm_rpow (by norm_num) (by norm_num)
    exact hi.hasFiniteIntegral
  have hset_int : Tendsto
      (fun n ↦ ∫ x in S n, ‖(v : E → ℂ) x‖ ^ 2) atTop (𝓝 0) :=
    hint_v.tendsto_setIntegral_nhds_zero hS0
  have hbound (n : ℕ) :
      ‖⟪v, φ n⟫_ℂ‖ ≤ Real.sqrt (∫ x in S n, ‖(v : E → ℂ) x‖ ^ 2) := by
    let w : E → ℂ := (S n).indicator (v : E → ℂ)
    have hw : MemLp w 2 (volume : Measure E) :=
      (Lp.memLp v).indicator (hSm n).nullMeasurableSet
    have hinner_eq : ⟪v, φ n⟫_ℂ = ⟪hw.toLp w, φ n⟫_ℂ := by
      rw [L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hw.coeFn_toLp, hsupp n] with x hwx hsx
      rw [hwx]
      by_cases hx : x ∈ S n
      · simp [w, Set.indicator_of_mem hx]
      · simp [hsx hx]
    rw [hinner_eq]
    calc ‖⟪hw.toLp w, φ n⟫_ℂ‖
        ≤ ‖hw.toLp w‖ * ‖φ n‖ := norm_inner_le_norm _ _
      _ = ‖hw.toLp w‖ := by rw [hnorm n, mul_one]
      _ = Real.sqrt (‖hw.toLp w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = Real.sqrt (∫ x in S n, ‖(v : E → ℂ) x‖ ^ 2) := by
          rw [← Lp.integral_norm_sq_eq_norm_sq (hw.toLp w), ← integral_indicator (hSm n)]
          congr 1
          refine integral_congr_ae ?_
          filter_upwards [hw.coeFn_toLp] with x hwx
          rw [hwx]
          by_cases hx : x ∈ S n <;> simp [w, hx]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
  simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hset_int

end HilbertAndWeyl

section ConvolutionEssentialSpectrum

variable {d : ℕ}

private theorem nullSingletonClass_volume (hd : 0 < d) :
    NullSingletonClass (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  refine ⟨fun x ↦ le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) zero_le⟩
  rw [zero_add]
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let C : ℝ := √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)
  have hvol (r : ℝ) (hr : 0 < r) :
      (volume : Measure (EuclideanSpace ℝ (Fin d))) {x} ≤ ENNReal.ofReal (r ^ d * C) := by
    refine (measure_mono (Set.singleton_subset_iff.mpr (Metric.mem_closedBall_self hr.le))).trans ?_
    rw [EuclideanSpace.volume_closedBall, Fintype.card_fin,
      ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (pow_nonneg hr.le d)]
  have htend : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (r ^ d * C)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (r ^ d * C)) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal ((0 : ℝ) ^ d * C))) :=
      ((ENNReal.continuous_ofReal.comp ((continuous_id.pow d).mul_const C)).tendsto 0).mono_left
        nhdsWithin_le_nhds
    simpa [zero_pow hd.ne', ENNReal.ofReal_zero] using h0
  obtain ⟨r, hr_lt, hr_pos⟩ := ((htend.eventually (gt_mem_nhds hε)).and self_mem_nhdsWithin).exists
  exact (hvol r hr_pos).trans hr_lt.le

private def bumpRad (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem bumpRad_pos (n : ℕ) : 0 < bumpRad n := by
  unfold bumpRad; positivity

private def shiftedBump (c : EuclideanSpace ℝ (Fin d)) (n : ℕ) : ContDiffBump c :=
  ⟨bumpRad n / 2, bumpRad n, half_pos (bumpRad_pos n), half_lt_self (bumpRad_pos n)⟩

private def rawBumpSchwartz (c : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  ((shiftedBump c n).hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (shiftedBump c n).contDiff)

private theorem rawBumpSchwartz_apply (c : EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (η : EuclideanSpace ℝ (Fin d)) :
    rawBumpSchwartz c n η = ((shiftedBump c n η : ℝ) : ℂ) := rfl

private theorem rawBumpSchwartz_l2_pos (hd : 0 < d) (c : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    0 < ‖(rawBumpSchwartz c n).toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))‖ := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  refine norm_pos_iff.mpr fun h0 ↦ ?_
  have hae : (rawBumpSchwartz c n : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] 0 :=
    ((rawBumpSchwartz c n).coeFn_toLp 2 volume).symm.trans (h0 ▸ Lp.coeFn_zero ℂ 2 volume)
  have hzero : rawBumpSchwartz c n c = 0 :=
    congrFun (((rawBumpSchwartz c n).continuous.ae_eq_iff_eq volume continuous_zero).mp hae) c
  have hone : rawBumpSchwartz c n c = 1 := by
    rw [rawBumpSchwartz_apply,
      (shiftedBump c n).one_of_mem_closedBall
        (Metric.mem_closedBall_self (shiftedBump c n).rIn_pos.le)]
    simp
  exact one_ne_zero (hone.symm.trans hzero)

private def unitBallConst (d : ℕ) : ℝ := √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)

private theorem unitBallConst_eq (d : ℕ) :
    unitBallConst d = √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := rfl

private theorem unitBallConst_pos (d : ℕ) : 0 < unitBallConst d := by
  have : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  unfold unitBallConst; positivity

private theorem rawBumpSchwartz_l2_lb (hd : 0 < d) (c : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    (bumpRad n / 2) ^ d * unitBallConst d ≤
      ‖(rawBumpSchwartz c n).toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))‖ ^ 2 := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hball : volume.real (Metric.closedBall c (bumpRad n / 2)) =
      (bumpRad n / 2) ^ d * unitBallConst d := by
    rw [Measure.real, EuclideanSpace.volume_closedBall, Fintype.card_fin, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (half_pos (bumpRad_pos n)).le,
      ← unitBallConst_eq, ENNReal.toReal_ofReal (unitBallConst_pos d).le]
  rw [← Lp.integral_norm_sq_eq_norm_sq ((rawBumpSchwartz c n).toLp 2 volume)]
  have hsq_eq : ∫ η, ‖((rawBumpSchwartz c n).toLp 2 volume :
        EuclideanSpace ℝ (Fin d) → ℂ) η‖ ^ 2 = ∫ η, (shiftedBump c n η) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [(rawBumpSchwartz c n).coeFn_toLp 2 volume] with η hη
    rw [hη, rawBumpSchwartz_apply, Complex.norm_real,
      Real.norm_of_nonneg (shiftedBump c n).nonneg]
  have hint_b : Integrable (fun η ↦ (shiftedBump c n η) ^ 2)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    refine ((Lp.memLp ((rawBumpSchwartz c n).toLp 2 volume)).integrable_norm_rpow
      (by norm_num) (by norm_num)).congr ?_
    filter_upwards [(rawBumpSchwartz c n).coeFn_toLp 2 volume] with η hη
    simp [hη, rawBumpSchwartz_apply, Real.norm_of_nonneg (shiftedBump c n).nonneg]
  rw [hsq_eq, ← hball]
  calc volume.real (Metric.closedBall c (bumpRad n / 2))
      = ∫ _ in Metric.closedBall c (bumpRad n / 2), (1 : ℝ) := by simp
    _ = ∫ η in Metric.closedBall c (bumpRad n / 2), (shiftedBump c n η) ^ 2 := by
        refine setIntegral_congr_fun measurableSet_closedBall fun η hη ↦ ?_
        rw [(shiftedBump c n).one_of_mem_closedBall hη, one_pow]
    _ ≤ ∫ η, (shiftedBump c n η) ^ 2 :=
        setIntegral_le_integral hint_b (ae_of_all _ fun _ ↦ sq_nonneg _)

private theorem rawBumpSchwartz_l1_ub (hd : 0 < d) (c : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    ∫ η, ‖rawBumpSchwartz c n η‖ ≤ (bumpRad n) ^ d * unitBallConst d := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hball : volume.real (Metric.ball c (bumpRad n)) = (bumpRad n) ^ d * unitBallConst d := by
    rw [Measure.real, EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal (bumpRad_pos n).le, ← unitBallConst_eq,
      ENNReal.toReal_ofReal (unitBallConst_pos d).le]
  have hfn : (fun η ↦ ‖rawBumpSchwartz c n η‖) =
      (Metric.ball c (bumpRad n)).indicator (fun η ↦ shiftedBump c n η) := by
    funext η
    by_cases hη : η ∈ Metric.ball c (bumpRad n)
    · rw [Set.indicator_of_mem hη, rawBumpSchwartz_apply, Complex.norm_real,
        Real.norm_of_nonneg (shiftedBump c n).nonneg]
    · have hz : shiftedBump c n η = 0 := by
        rw [← Function.notMem_support, (shiftedBump c n).support_eq]; exact hη
      simp [Set.indicator_of_notMem hη, rawBumpSchwartz_apply, hz]
  rw [hfn, integral_indicator measurableSet_ball, ← hball]
  calc ∫ η in Metric.ball c (bumpRad n), shiftedBump c n η
      ≤ ∫ _ in Metric.ball c (bumpRad n), (1 : ℝ) := by
        refine setIntegral_mono_on ?_ (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne)
          measurableSet_ball fun η _ ↦ (shiftedBump c n).le_one
        exact ((shiftedBump c n).continuous.continuousOn.integrableOn_compact
          (isCompact_closedBall c (bumpRad n))).mono_set Metric.ball_subset_closedBall
    _ = volume.real (Metric.ball c (bumpRad n)) := by simp

private def normBumpSchwartz (c : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  ((‖(rawBumpSchwartz c n).toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))‖⁻¹ : ℝ) : ℂ) •
    rawBumpSchwartz c n

private theorem normBumpSchwartz_apply (c : EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (η : EuclideanSpace ℝ (Fin d)) :
    normBumpSchwartz c n η =
      ((‖(rawBumpSchwartz c n).toLp 2
          (volume : Measure (EuclideanSpace ℝ (Fin d)))‖⁻¹ : ℝ) : ℂ) *
        ((shiftedBump c n η : ℝ) : ℂ) :=
  rfl

private theorem normBumpSchwartz_norm (hd : 0 < d) (c : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    ‖(normBumpSchwartz c n).toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))‖ = 1 := by
  have hsm : (normBumpSchwartz c n).toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) =
      ((‖(rawBumpSchwartz c n).toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))‖⁻¹ : ℝ) : ℂ) •
        (rawBumpSchwartz c n).toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    apply Lp.ext
    filter_upwards [(normBumpSchwartz c n).coeFn_toLp 2 volume,
      Lp.coeFn_smul
        ((‖(rawBumpSchwartz c n).toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))‖⁻¹ : ℝ) : ℂ)
        ((rawBumpSchwartz c n).toLp 2 volume),
      (rawBumpSchwartz c n).coeFn_toLp 2 volume] with η h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3]; rfl
  rw [hsm, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (rawBumpSchwartz_l2_pos hd c n).ne']

private theorem normBumpSchwartz_l1_tendsto (hd : 0 < d) (c : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n ↦ ∫ η, ‖normBumpSchwartz c n η‖) atTop (𝓝 0) := by
  let s : ℕ → ℝ := fun n ↦ Real.sqrt ((bumpRad n / 2) ^ d * unitBallConst d)
  have hbound (n : ℕ) : ∫ η, ‖normBumpSchwartz c n η‖ ≤ (2 : ℝ) ^ d * s n := by
    have hl1 : ∫ η, ‖normBumpSchwartz c n η‖ =
        ‖(rawBumpSchwartz c n).toLp 2 volume‖⁻¹ * ∫ η, ‖rawBumpSchwartz c n η‖ := by
      have heq : (fun η ↦ ‖normBumpSchwartz c n η‖) =
          fun η ↦ ‖(rawBumpSchwartz c n).toLp 2 volume‖⁻¹ * ‖rawBumpSchwartz c n η‖ := by
        funext η
        simp only [normBumpSchwartz_apply, ← rawBumpSchwartz_apply, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      rw [heq, integral_const_mul]
    have hrp : 0 < (bumpRad n / 2) ^ d * unitBallConst d :=
      mul_pos (pow_pos (half_pos (bumpRad_pos n)) d) (unitBallConst_pos d)
    have hsq : s n ≤ ‖(rawBumpSchwartz c n).toLp 2 volume‖ :=
      Real.sqrt_le_iff.mpr ⟨norm_nonneg _, rawBumpSchwartz_l2_lb hd c n⟩
    have hinv : ‖(rawBumpSchwartz c n).toLp 2 volume‖⁻¹ ≤ (s n)⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr hrp) hsq
    have hs2 : s n * s n = (bumpRad n / 2) ^ d * unitBallConst d :=
      Real.mul_self_sqrt hrp.le
    have hsn_pos : 0 < s n := Real.sqrt_pos.mpr hrp
    have hvol_eq : (bumpRad n) ^ d * unitBallConst d = (2 : ℝ) ^ d * (s n * s n) := by
      rw [hs2, ← mul_assoc, ← mul_pow, mul_div_cancel₀ _ two_ne_zero]
    calc ∫ η, ‖normBumpSchwartz c n η‖
        = ‖(rawBumpSchwartz c n).toLp 2 volume‖⁻¹ * ∫ η, ‖rawBumpSchwartz c n η‖ := hl1
      _ ≤ (s n)⁻¹ * ((bumpRad n) ^ d * unitBallConst d) :=
          mul_le_mul hinv (rawBumpSchwartz_l1_ub hd c n)
            (integral_nonneg fun _ ↦ norm_nonneg _) (inv_nonneg.mpr hsn_pos.le)
      _ = (s n)⁻¹ * ((2 : ℝ) ^ d * (s n * s n)) := by rw [hvol_eq]
      _ = (2 : ℝ) ^ d * s n := by field_simp
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hbound ?_
  have hs_tend : Tendsto s atTop (𝓝 0) := by
    have ht : Tendsto bumpRad atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have h0 : Tendsto (fun n ↦ Real.sqrt ((bumpRad n / 2) ^ d * unitBallConst d)) atTop
        (𝓝 (Real.sqrt (((0 : ℝ) / 2) ^ d * unitBallConst d))) :=
      (((ht.div_const 2).pow d).mul_const (unitBallConst d)).sqrt
    simpa [zero_div, zero_pow hd.ne'] using h0
  simpa using (tendsto_const_nhds (x := (2 : ℝ) ^ d)).mul hs_tend

private def wavePacket (ξ₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  𝓕⁻ ((normBumpSchwartz ((2 * Real.pi)⁻¹ • ξ₀) n).toLp 2 volume)

private theorem wavePacket_norm (hd : 0 < d) (ξ₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    ‖wavePacket ξ₀ n‖ = 1 := by
  dsimp [wavePacket]
  rw [← Lp.norm_fourier_eq, FourierTransform.fourier_fourierInv_eq,
    normBumpSchwartz_norm hd ((2 * Real.pi)⁻¹ • ξ₀) n]

private theorem wavePacket_fourier (ξ₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    𝓕 (wavePacket ξ₀ n) = (normBumpSchwartz ((2 * Real.pi)⁻¹ • ξ₀) n).toLp 2 volume := by
  dsimp [wavePacket]
  exact FourierTransform.fourier_fourierInv_eq _

private theorem wavePacket_linf_bound (ξ₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ‖(wavePacket ξ₀ n : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ≤
        ∫ η : EuclideanSpace ℝ (Fin d), ‖normBumpSchwartz ((2 * Real.pi)⁻¹ • ξ₀) n η‖ := by
  have hae : (wavePacket ξ₀ n : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      ⇑(𝓕⁻ (normBumpSchwartz ((2 * Real.pi)⁻¹ • ξ₀) n) :
        𝓢(EuclideanSpace ℝ (Fin d), ℂ)) := by
    dsimp [wavePacket]
    rw [SchwartzMap.toLp_fourierInv_eq]
    exact (𝓕⁻ (normBumpSchwartz ((2 * Real.pi)⁻¹ • ξ₀) n) :
      𝓢(EuclideanSpace ℝ (Fin d), ℂ)).coeFn_toLp 2 volume
  filter_upwards [hae] with x hx
  rw [hx, SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg]
  exact Real.norm_fourier_le_integral_norm _ (-x)

private theorem wavePacket_conv_tendsto (hd : 0 < d) {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsym : ∀ x, a (-x) = starRingEnd ℂ (a x)) (ξ₀ : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n ↦
      ‖convolutionOp a (wavePacket ξ₀ n) - (kernelFourierRe a ξ₀ : ℂ) • wavePacket ξ₀ n‖)
      atTop (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin d)
  let c : E := (2 * Real.pi)⁻¹ • ξ₀
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcont : ContinuousAt (fun η : E ↦ kernelFourier a ((2 * Real.pi) • η)) c :=
    ((continuous_kernelFourier ha).comp (continuous_const_smul (2 * Real.pi))).continuousAt
  have hval : kernelFourier a ((2 * Real.pi) • c) = (kernelFourierRe a ξ₀ : ℂ) := by
    have hsc : (2 * Real.pi) • c = ξ₀ := by
      dsimp [c]; rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
    rw [hsc, kernelFourier_eq_ofReal_re hsym ξ₀]
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto bumpRad atTop (𝓝 0)).eventually
      (Iio_mem_nhds hδ)).exists_forall_of_atTop
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hnorm_eq : ‖convolutionOp a (wavePacket ξ₀ n) -
        (kernelFourierRe a ξ₀ : ℂ) • wavePacket ξ₀ n‖ =
      ‖(kernelSymbol a - (kernelFourierRe a ξ₀ : ℂ) • 1) • 𝓕 (wavePacket ξ₀ n)‖ := by
    rw [← Lp.norm_fourier_eq]
    let e := Lp.fourierTransformₗᵢ E ℂ
    change ‖e (convolutionOp a (wavePacket ξ₀ n) -
        (kernelFourierRe a ξ₀ : ℂ) • wavePacket ξ₀ n)‖ = _
    rw [map_sub, map_smul]
    change ‖𝓕 (convolutionOp a (wavePacket ξ₀ n)) -
        (kernelFourierRe a ξ₀ : ℂ) • 𝓕 (wavePacket ξ₀ n)‖ = _
    rw [fourier_convolutionOp a (wavePacket ξ₀ n)]
    congr 1; apply Lp.ext
    filter_upwards [Lp.coeFn_sub (kernelSymbol a • 𝓕 (wavePacket ξ₀ n))
        ((kernelFourierRe a ξ₀ : ℂ) • 𝓕 (wavePacket ξ₀ n)),
      Lp.coeFn_lpSMul (r := 2) (μ := (volume : Measure E)) (kernelSymbol a) (𝓕 (wavePacket ξ₀ n)),
      Lp.coeFn_smul ((kernelFourierRe a ξ₀ : ℂ)) (𝓕 (wavePacket ξ₀ n)),
      Lp.coeFn_lpSMul (r := 2) (μ := (volume : Measure E))
        (kernelSymbol a - (kernelFourierRe a ξ₀ : ℂ) • 1) (𝓕 (wavePacket ξ₀ n)),
      Lp.coeFn_sub (kernelSymbol a) ((kernelFourierRe a ξ₀ : ℂ) • (1 : Lp ℂ ∞ volume)),
      Lp.coeFn_smul ((kernelFourierRe a ξ₀ : ℂ)) (1 : Lp ℂ ∞ volume),
      Lp.coeFn_one (E := ℂ) (μ := volume)] with η h1 h2 h3 h4 h5 h6 h7
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply', h3, h4, Pi.smul_apply', h5, Pi.sub_apply, h6]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [h7, Pi.one_apply, mul_one, sub_mul]
  rw [hnorm_eq, wavePacket_fourier]
  have hbound_lp : ‖(kernelSymbol a - (kernelFourierRe a ξ₀ : ℂ) • 1) •
        (normBumpSchwartz c n).toLp 2 (volume : Measure E)‖ ≤
      (ε / 2) * ‖(normBumpSchwartz c n).toLp 2 (volume : Measure E)‖ := by
    have hsc_norm : ‖((ε / 2 : ℝ) : ℂ) • (normBumpSchwartz c n).toLp 2 (volume : Measure E)‖ =
        (ε / 2) * ‖(normBumpSchwartz c n).toLp 2 (volume : Measure E)‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (half_pos hε).le]
    rw [← hsc_norm]
    refine Lp.norm_le_norm_of_ae_le (μ := (volume : Measure E)) ?_
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (μ := (volume : Measure E))
        (kernelSymbol a - (kernelFourierRe a ξ₀ : ℂ) • 1)
        ((normBumpSchwartz c n).toLp 2 (volume : Measure E)),
      Lp.coeFn_sub (kernelSymbol a) ((kernelFourierRe a ξ₀ : ℂ) • (1 : Lp ℂ ∞ volume)),
      Lp.coeFn_smul ((kernelFourierRe a ξ₀ : ℂ)) (1 : Lp ℂ ∞ volume),
      Lp.coeFn_one (E := ℂ) (μ := volume),
      kernelSymbol_ae ha,
      (normBumpSchwartz c n).coeFn_toLp 2 (volume : Measure E),
      Lp.coeFn_smul ((ε / 2 : ℝ) : ℂ)
        ((normBumpSchwartz c n).toLp 2 (volume : Measure E))] with η hsm hsub hsc hone hka hφ1 hφ2
    rw [hsm, Pi.smul_apply', smul_eq_mul, hsub, Pi.sub_apply, hsc, Pi.smul_apply, smul_eq_mul,
      hone, Pi.one_apply, mul_one, hka, hφ2, Pi.smul_apply, smul_eq_mul, hφ1, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (half_pos hε).le]
    by_cases hball : η ∈ Metric.ball c (bumpRad n)
    · have hdiff := (hδ_ball ((Metric.mem_ball.mp hball).trans (hN n hn))).le
      rw [hval, dist_eq_norm] at hdiff
      exact mul_le_mul_of_nonneg_right hdiff (norm_nonneg _)
    · have hb0 : shiftedBump c n η = 0 := by
        rw [← Function.notMem_support, (shiftedBump c n).support_eq]; exact hball
      simp [normBumpSchwartz_apply, hb0]
  rw [normBumpSchwartz_norm hd c n, mul_one] at hbound_lp
  linarith

private theorem potentialSymbol_ae_abs_le {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), |V x| ≤ ‖potentialSymbol V‖ := by
  filter_upwards [potentialSymbol_ae hV, Lp.ae_norm_le_norm_top (potentialSymbol V)] with x hx hnx
  have hx' : (potentialSymbol V : EuclideanSpace ℝ (Fin d) → ℂ) x = (V x : ℂ) := hx
  have hnx' : ‖(potentialSymbol V : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ≤ ‖potentialSymbol V‖ := hnx
  rwa [hx', Complex.norm_real, Real.norm_eq_abs] at hnx'

private theorem wavePacket_pot_tendsto (hd : 0 < d) {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hV0 : VanishesAtInfty V) (ξ₀ : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n ↦ ‖potentialOp V (wavePacket ξ₀ n)‖) atTop (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin d)
  let c : E := (2 * Real.pi)⁻¹ • ξ₀
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  obtain ⟨N₀, hN₀⟩ := (vanishesAtInfty_def V).mp hV0 δ hδ
  let R := max N₀ 0
  have hVR : ∀ᵐ x ∂(volume : Measure E), R ≤ ‖x‖ → |V x| ≤ δ :=
    hN₀.mono fun x hx hRx ↦ hx ((le_max_left N₀ 0).trans hRx)
  let M := ‖potentialSymbol V‖
  have hM_ae : ∀ᵐ x ∂(volume : Measure E), |V x| ≤ M := potentialSymbol_ae_abs_le hV
  let B : Set E := Metric.ball 0 R
  have hB_meas : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hB_ne_top : (volume : Measure E) B ≠ ⊤ := measure_ball_lt_top.ne
  let K : ℝ := M ^ 2 * volume.real B
  have hsq_bound (n : ℕ) :
      ‖potentialOp V (wavePacket ξ₀ n)‖ ^ 2 ≤
        K * (∫ η : E, ‖normBumpSchwartz c n η‖) ^ 2 + δ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (potentialOp V (wavePacket ξ₀ n))]
    have h_int_u : Integrable (fun x : E ↦ ‖(wavePacket ξ₀ n : E → ℂ) x‖ ^ 2) volume := by
      simpa using (Lp.memLp (wavePacket ξ₀ n)).integrable_norm_rpow (by norm_num) (by norm_num)
    have h_int_pot : Integrable
        (fun x : E ↦ ‖(potentialOp V (wavePacket ξ₀ n) : E → ℂ) x‖ ^ 2) volume := by
      simpa using (Lp.memLp (potentialOp V (wavePacket ξ₀ n))).integrable_norm_rpow
        (by norm_num) (by norm_num)
    let c_n : ℝ := M ^ 2 * (∫ η : E, ‖normBumpSchwartz c n η‖) ^ 2
    have h_int_ind : Integrable (B.indicator (fun _ : E ↦ c_n)) volume :=
      (integrableOn_const hB_ne_top).integrable_indicator hB_meas
    have h_rhs_int : Integrable (fun x : E ↦ B.indicator (fun _ : E ↦ c_n) x +
        δ ^ 2 * ‖(wavePacket ξ₀ n : E → ℂ) x‖ ^ 2) volume := h_int_ind.add (h_int_u.const_mul _)
    have h_ae_le : ∀ᵐ x ∂(volume : Measure E),
        ‖(potentialOp V (wavePacket ξ₀ n) : E → ℂ) x‖ ^ 2 ≤
          B.indicator (fun _ : E ↦ c_n) x + δ ^ 2 * ‖(wavePacket ξ₀ n : E → ℂ) x‖ ^ 2 := by
      filter_upwards [potentialOp_ae hV (wavePacket ξ₀ n),
        wavePacket_linf_bound ξ₀ n, hM_ae, hVR] with x hx hun hxM hxδ
      rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      by_cases hxB : x ∈ B
      · have hprod : |V x| ^ 2 * ‖(wavePacket ξ₀ n : E → ℂ) x‖ ^ 2 ≤ c_n :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hxM 2)
            (pow_le_pow_left₀ (norm_nonneg _) hun 2) (sq_nonneg _) (sq_nonneg M)
        rw [Set.indicator_of_mem hxB]
        linarith [mul_nonneg (sq_nonneg δ) (sq_nonneg ‖(wavePacket ξ₀ n : E → ℂ) x‖)]
      · have hxR : R ≤ ‖x‖ := by simpa [B, Metric.mem_ball, dist_zero_right, not_lt] using hxB
        rw [Set.indicator_of_notMem hxB, zero_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hxδ hxR) 2) (sq_nonneg _)
    calc ∫ x : E, ‖(potentialOp V (wavePacket ξ₀ n) : E → ℂ) x‖ ^ 2
        ≤ ∫ x : E, B.indicator (fun _ : E ↦ c_n) x +
            δ ^ 2 * ‖(wavePacket ξ₀ n : E → ℂ) x‖ ^ 2 :=
          integral_mono_ae h_int_pot h_rhs_int h_ae_le
      _ = (∫ x : E, B.indicator (fun _ : E ↦ c_n) x) +
            ∫ x : E, δ ^ 2 * ‖(wavePacket ξ₀ n : E → ℂ) x‖ ^ 2 :=
          integral_add h_int_ind (h_int_u.const_mul _)
      _ = K * (∫ η : E, ‖normBumpSchwartz c n η‖) ^ 2 + δ ^ 2 := by
          rw [integral_indicator hB_meas, setIntegral_const, smul_eq_mul, integral_const_mul,
            Lp.integral_norm_sq_eq_norm_sq (wavePacket ξ₀ n), wavePacket_norm hd ξ₀ n,
            one_pow, mul_one]
          dsimp [K, c_n]; ring
  have hK_tendsto : Tendsto (fun n ↦ K * (∫ η : E, ‖normBumpSchwartz c n η‖) ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := K)).mul ((normBumpSchwartz_l1_tendsto hd c).pow 2)
  obtain ⟨N, hN⟩ := (hK_tendsto.eventually (Iio_mem_nhds
    (by positivity : 0 < 3 * δ ^ 2))).exists_forall_of_atTop
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have h4 : 4 * δ ^ 2 = ε ^ 2 := by dsimp [δ]; ring
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp (by linarith [hN n hn, hsq_bound n])

private theorem wavePacket_weak_tendsto (hd : 0 < d) (ξ₀ : EuclideanSpace ℝ (Fin d))
    (v : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Tendsto (fun n ↦ ⟪v, wavePacket ξ₀ n⟫_ℂ) atTop (𝓝 0) := by
  let E := EuclideanSpace ℝ (Fin d)
  let c : E := (2 * Real.pi)⁻¹ • ξ₀
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hinner_eq (n : ℕ) :
      ⟪v, wavePacket ξ₀ n⟫_ℂ = ⟪𝓕 v, (normBumpSchwartz c n).toLp 2 volume⟫_ℂ := by
    rw [← Lp.inner_fourier_eq, wavePacket_fourier]
  simp_rw [hinner_eq]
  have hvol : Tendsto (fun n ↦ (volume : Measure E) (Metric.ball c (bumpRad n))) atTop (𝓝 0) := by
    have hball (n : ℕ) : (volume : Measure E) (Metric.ball c (bumpRad n)) =
        ENNReal.ofReal ((bumpRad n) ^ d * unitBallConst d) := by
      rw [EuclideanSpace.volume_ball, Fintype.card_fin,
        ← ENNReal.ofReal_pow (bumpRad_pos n).le,
        ← ENNReal.ofReal_mul (pow_nonneg (bumpRad_pos n).le d)]
      rfl
    simp_rw [hball]
    have h0 : Tendsto (fun n ↦ ENNReal.ofReal ((bumpRad n) ^ d * unitBallConst d)) atTop
        (𝓝 (ENNReal.ofReal ((0 : ℝ) ^ d * unitBallConst d))) :=
      (ENNReal.continuous_ofReal.comp ((continuous_id.pow d).mul_const
        (unitBallConst d))).tendsto 0 |>.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto bumpRad atTop (𝓝 0))
    simpa [zero_pow hd.ne', ENNReal.ofReal_zero] using h0
  have hsupp (n : ℕ) : ∀ᵐ η ∂(volume : Measure E),
      η ∉ Metric.ball c (bumpRad n) →
        ((normBumpSchwartz c n).toLp 2 (volume : Measure E) : E → ℂ) η = 0 := by
    filter_upwards [(normBumpSchwartz c n).coeFn_toLp 2 (volume : Measure E)] with η hη hball
    have hb0 : shiftedBump c n η = 0 := by
      rw [← Function.notMem_support, (shiftedBump c n).support_eq]; exact hball
    rw [hη, normBumpSchwartz_apply, hb0, Complex.ofReal_zero, mul_zero]
  exact tendsto_inner_of_support_measure_tendsto
    (normBumpSchwartz_norm hd c) (fun _ ↦ measurableSet_ball) hvol hsupp (𝓕 v)

private theorem kernelFourierRe_mem_realEssentialSpectrum (hd : 0 < d)
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsym : ∀ x, a (-x) = starRingEnd ℂ (a x))
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hV0 : VanishesAtInfty V) (ξ₀ : EuclideanSpace ℝ (Fin d)) :
    kernelFourierRe a ξ₀ ∈ realEssentialSpectrum (nonlocalOp a V) := by
  have hu_approx : Tendsto (fun n ↦
      ‖nonlocalOp a V (wavePacket ξ₀ n) - (kernelFourierRe a ξ₀ : ℂ) • wavePacket ξ₀ n‖)
      atTop (𝓝 0) := by
    refine squeeze_zero
      (g := fun n ↦ ‖convolutionOp a (wavePacket ξ₀ n) -
          (kernelFourierRe a ξ₀ : ℂ) • wavePacket ξ₀ n‖ +
        ‖potentialOp V (wavePacket ξ₀ n)‖)
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
    · rw [nonlocalOp_apply, add_sub_right_comm]
      exact norm_add_le _ _
    · simpa using (wavePacket_conv_tendsto hd ha hsym ξ₀).add
        (wavePacket_pot_tendsto hd hV hV0 ξ₀)
  exact mem_realEssentialSpectrum_iff.mpr
    (mem_essentialSpectrum_of_weaklyNull (nonlocalOp a V) (kernelFourierRe a ξ₀ : ℂ)
      (wavePacket_norm hd ξ₀) hu_approx (wavePacket_weak_tendsto hd ξ₀))

/-- `[aMin a, aMax a] ⊆ realEssentialSpectrum (nonlocalOp a V)`. -/
theorem aMin_aMax_subset_realEssentialSpectrum (hd : 0 < d)
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsym : ∀ x, a (-x) = starRingEnd ℂ (a x))
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hV0 : VanishesAtInfty V) :
    Set.Icc (aMin a) (aMax a) ⊆ realEssentialSpectrum (nonlocalOp a V) := by
  rw [← closure_range_kernelFourierRe ha]
  have hclosed : IsClosed (realEssentialSpectrum (nonlocalOp a V)) :=
    (isCompact_realEssentialSpectrum (nonlocalOp a V)).isClosed
  refine hclosed.closure_subset_iff.mpr ?_
  rintro _ ⟨ξ₀, rfl⟩
  exact kernelFourierRe_mem_realEssentialSpectrum hd ha hsym hV hV0 ξ₀

end ConvolutionEssentialSpectrum

section PotentialEssentialSpectrum

variable {d : ℕ}

private theorem potentialOp_congr_ae {V V' : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hV' : MemLp V' ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hVV' : V =ᵐ[volume] V') : potentialOp V = potentialOp V' := by
  ext1 u; apply Lp.ext
  filter_upwards [potentialOp_ae hV u, potentialOp_ae hV' u, hVV'] with x h1 h2 hx
  rw [h1, h2, hx]

/-- `essRange V volume ⊆ realEssentialSpectrum (nonlocalOp a V)`. -/
theorem essRange_subset_realEssentialSpectrum (hd : 0 < d)
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    essRange V (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊆
      realEssentialSpectrum (nonlocalOp a V) := by
  let E := EuclideanSpace ℝ (Fin d)
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have : NullSingletonClass (volume : Measure E) := nullSingletonClass_volume hd
  let V' : E → ℝ := hV.aestronglyMeasurable.mk V
  have hVV' : V =ᵐ[volume] V' := hV.aestronglyMeasurable.ae_eq_mk
  have hV'_meas : Measurable V' := hV.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hV'mem : MemLp V' ∞ (volume : Measure E) := hV.ae_eq hVV'
  have hpot_eq : potentialOp V = potentialOp V' := potentialOp_congr_ae hV hV'mem hVV'
  intro μ hμ
  have hμ' : μ ∈ essRange V' (volume : Measure E) := essRange_congr_ae hVV' ▸ hμ
  have hex (n : ℕ) : ∃ F : Set E, MeasurableSet F ∧
      F ⊆ V' ⁻¹' Metric.ball μ (1 / ((n : ℝ) + 1)) ∧
      0 < (volume : Measure E) F ∧
      (volume : Measure E) F ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    have hpos_r : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hnz := mem_essRange_iff_ball.mp hμ' (1 / ((n : ℝ) + 1)) hpos_r
    have hpre_meas : MeasurableSet (V' ⁻¹' Metric.ball μ (1 / ((n : ℝ) + 1))) :=
      hV'_meas Metric.isOpen_ball.measurableSet
    have hunion : (V' ⁻¹' Metric.ball μ (1 / ((n : ℝ) + 1))) =
        ⋃ k : ℕ, (V' ⁻¹' Metric.ball μ (1 / ((n : ℝ) + 1))) ∩ Metric.ball 0 (k + 1) := by
      ext x
      simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right,
        Set.mem_iUnion, Set.mem_inter_iff]
      refine ⟨fun hx ↦ ?_, fun ⟨_, hx, _⟩ ↦ hx⟩
      obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
      exact ⟨k, hx, hk.trans (by linarith)⟩
    have hex_k : ∃ k : ℕ, (volume : Measure E)
        ((V' ⁻¹' Metric.ball μ (1 / ((n : ℝ) + 1))) ∩ Metric.ball 0 (k + 1)) ≠ 0 := by
      by_contra h0; push Not at h0
      exact hnz (by rw [hunion]; exact measure_iUnion_null h0)
    obtain ⟨k, hk⟩ := hex_k
    let S := (V' ⁻¹' Metric.ball μ (1 / ((n : ℝ) + 1))) ∩ Metric.ball 0 (k + 1)
    have hS_meas : MeasurableSet S := hpre_meas.inter Metric.isOpen_ball.measurableSet
    have hS_lt_top : (volume : Measure E) S < ⊤ :=
      (measure_mono Set.inter_subset_right).trans_lt measure_ball_lt_top
    let t := min ((volume : Measure E) S) (ENNReal.ofReal (1 / ((n : ℝ) + 1)))
    have ht_pos : 0 < t := lt_min (pos_iff_ne_zero.mpr hk) (ENNReal.ofReal_pos.mpr hpos_r)
    obtain ⟨F, hFS, hFmeas, hFt⟩ :=
      Measure.exists_subset_measure_eq_of_nullSingleton (volume : Measure E)
        hS_meas hS_lt_top.ne (min_le_left _ _)
    exact ⟨F, hFmeas, hFS.trans Set.inter_subset_left, hFt ▸ ht_pos, hFt ▸ min_le_right _ _⟩
  choose F hF_meas hF_sub hF_pos hF_le using hex
  have hF_ne_top (n : ℕ) : (volume : Measure E) (F n) ≠ ⊤ :=
    ((hF_le n).trans_lt ENNReal.ofReal_lt_top).ne
  have hFr_pos (n : ℕ) : 0 < volume.real (F n) :=
    ENNReal.toReal_pos (hF_pos n).ne' (hF_ne_top n)
  have hFr_le (n : ℕ) : volume.real (F n) ≤ 1 / ((n : ℝ) + 1) := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hF_le n)
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  let c : ℕ → ℂ := fun n ↦ ((Real.sqrt (volume.real (F n)))⁻¹ : ℝ)
  let f : ℕ → E → ℂ := fun n ↦ (F n).indicator (fun _ ↦ c n)
  have hf_mem2 (n : ℕ) : MemLp (f n) 2 (volume : Measure E) :=
    (Lp.memLp (indicatorConstLp 2 (hF_meas n) (hF_ne_top n) (c n))).ae_eq indicatorConstLp_coeFn
  have hf_int (n : ℕ) : Integrable (f n) (volume : Measure E) :=
    (integrableOn_const (hF_ne_top n)).integrable_indicator (hF_meas n)
  let φ : ℕ → Lp ℂ 2 (volume : Measure E) := fun n ↦ (hf_mem2 n).toLp (f n)
  have hφ_eq_ind (n : ℕ) : φ n = indicatorConstLp 2 (hF_meas n) (hF_ne_top n) (c n) :=
    Lp.ext ((hf_mem2 n).coeFn_toLp.trans indicatorConstLp_coeFn.symm)
  have hφ_norm (n : ℕ) : ‖φ n‖ = 1 := by
    rw [hφ_eq_ind n, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
    have hc : ‖c n‖ = (Real.sqrt (volume.real (F n)))⁻¹ := by
      dsimp [c]; rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    have hvr : volume.real (F n) ^ (1 / (2 : ℝ≥0∞).toReal) = Real.sqrt (volume.real (F n)) := by
      simp [Real.sqrt_eq_rpow]
    rw [hc, hvr, inv_mul_cancel₀ (Real.sqrt_pos.mpr (hFr_pos n)).ne']
  have hf_l1 (n : ℕ) : ∫ x : E, ‖f n x‖ = Real.sqrt (volume.real (F n)) := by
    have hfn : (fun x : E ↦ ‖f n x‖) =
        (F n).indicator (fun _ ↦ (Real.sqrt (volume.real (F n)))⁻¹) := by
      funext x; by_cases hx : x ∈ F n <;> simp [f, c, hx]
    rw [hfn, integral_indicator (hF_meas n), setIntegral_const, smul_eq_mul]
    nth_rw 1 [← Real.mul_self_sqrt (hFr_pos n).le]
    rw [mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (hFr_pos n)).ne', mul_one]
  have hφ_pot : Tendsto (fun n ↦ ‖potentialOp V (φ n) - (μ : ℂ) • φ n‖) atTop (𝓝 0) := by
    have hbd (n : ℕ) : ‖potentialOp V (φ n) - (μ : ℂ) • φ n‖ ≤ 1 / ((n : ℝ) + 1) := by
      rw [hpot_eq]
      have hsc_norm : ‖((1 / ((n : ℝ) + 1) : ℝ) : ℂ) • φ n‖ = 1 / ((n : ℝ) + 1) := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hφ_norm n, mul_one]
      rw [← hsc_norm]
      refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [Lp.coeFn_sub (potentialOp V' (φ n)) ((μ : ℂ) • φ n),
        potentialOp_ae hV'mem (φ n), Lp.coeFn_smul (μ : ℂ) (φ n), (hf_mem2 n).coeFn_toLp,
        Lp.coeFn_smul ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) (φ n)] with x hsub hpot hsm1 hφf hsm2
      rw [hsub, Pi.sub_apply, hpot, hsm1, Pi.smul_apply, smul_eq_mul, ← sub_mul, norm_mul,
        hsm2, Pi.smul_apply, hφf, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      by_cases hx : x ∈ F n
      · have hdist : dist (V' x) μ < 1 / ((n : ℝ) + 1) := hF_sub n hx
        rw [Real.dist_eq] at hdist
        have hcdist : ‖(V' x : ℂ) - (μ : ℂ)‖ < 1 / ((n : ℝ) + 1) := by
          rwa [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hcdist.le (norm_nonneg _)
      · have hfx : f n x = 0 := Set.indicator_of_notMem hx _
        simp [hfx]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbd tendsto_one_div_add_atTop_nhds_zero_nat
  have hφ_conv : Tendsto (fun n ↦ ‖convolutionOp a (φ n)‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hfour_linf (n : ℕ) : ∀ᵐ η ∂(volume : Measure E),
        ‖((𝓕 (φ n) : Lp ℂ 2 volume) : E → ℂ) η‖ ≤ Real.sqrt (volume.real (F n)) := by
      filter_upwards [(hf_int n).coeFn_fourier_toLp (hf_mem2 n)] with η hη
      rw [hη, ← hf_l1 n]; exact Real.norm_fourier_le_integral_norm (f n) η
    obtain ⟨δ, hδ, hδ_sq⟩ : ∃ δ > 0, δ ^ 2 < ε ^ 2 / 2 := ⟨ε / 2, half_pos hε, by nlinarith⟩
    have hrl : Tendsto (fun ξ : E ↦ kernelFourier a ξ) (cocompact E) (𝓝 0) :=
      tendsto_kernelFourier_cocompact a
    obtain ⟨K, hK_cmp, hK_out⟩ :=
      (Filter.hasBasis_cocompact.tendsto_iff Metric.nhds_basis_ball).mp hrl δ hδ
    obtain ⟨R, hR⟩ := hK_cmp.isBounded.subset_closedBall 0
    let R' := max R 0 / (2 * Real.pi)
    let B : Set E := Metric.closedBall 0 R'
    have hB_meas : MeasurableSet B := measurableSet_closedBall
    have hB_ne_top : (volume : Measure E) B ≠ ⊤ := measure_closedBall_lt_top.ne
    let A₁ : ℝ := ∫ z : E, ‖a z‖
    let K_const : ℝ := A₁ ^ 2 * volume.real B
    have hsq_bd (n : ℕ) :
        ‖convolutionOp a (φ n)‖ ^ 2 ≤ K_const * (1 / ((n : ℝ) + 1)) + δ ^ 2 := by
      rw [← Lp.norm_fourier_eq, fourier_convolutionOp, ← Lp.integral_norm_sq_eq_norm_sq]
      have h_int_four : Integrable
          (fun η : E ↦ ‖((𝓕 (φ n) : Lp ℂ 2 volume) : E → ℂ) η‖ ^ 2) volume := by
        simpa using (Lp.memLp (𝓕 (φ n))).integrable_norm_rpow (by norm_num) (by norm_num)
      have h_int_prod : Integrable (fun η : E ↦
          ‖((kernelSymbol a • 𝓕 (φ n) : Lp ℂ 2 volume) : E → ℂ) η‖ ^ 2) volume := by
        simpa using
          (Lp.memLp (kernelSymbol a • 𝓕 (φ n))).integrable_norm_rpow (by norm_num) (by norm_num)
      let c_n : ℝ := A₁ ^ 2 * (1 / ((n : ℝ) + 1))
      have h_int_ind : Integrable (B.indicator (fun _ : E ↦ c_n)) volume :=
        (integrableOn_const hB_ne_top).integrable_indicator hB_meas
      have h_rhs_int : Integrable (fun η : E ↦ B.indicator (fun _ : E ↦ c_n) η +
          δ ^ 2 * ‖((𝓕 (φ n) : Lp ℂ 2 volume) : E → ℂ) η‖ ^ 2) volume :=
        h_int_ind.add (h_int_four.const_mul _)
      have h_ae : ∀ᵐ η ∂(volume : Measure E),
          ‖((kernelSymbol a • 𝓕 (φ n) : Lp ℂ 2 volume) : E → ℂ) η‖ ^ 2 ≤
            B.indicator (fun _ : E ↦ c_n) η +
              δ ^ 2 * ‖((𝓕 (φ n) : Lp ℂ 2 volume) : E → ℂ) η‖ ^ 2 := by
        filter_upwards [Lp.coeFn_lpSMul (r := 2) (kernelSymbol a) (𝓕 (φ n)),
          kernelSymbol_ae ha, hfour_linf n] with η hsm hka hinf
        rw [hsm, Pi.smul_apply', smul_eq_mul, hka, norm_mul, mul_pow]
        by_cases hηB : η ∈ B
        · have hk2 : ‖kernelFourier a ((2 * Real.pi) • η)‖ ^ 2 ≤ A₁ ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_kernelFourier_le a _) 2
          have hfn2 : ‖((𝓕 (φ n) : Lp ℂ 2 volume) : E → ℂ) η‖ ^ 2 ≤ 1 / ((n : ℝ) + 1) :=
            (pow_le_pow_left₀ (norm_nonneg _) hinf 2).trans_eq
              (Real.sq_sqrt (hFr_pos n).le) |>.trans (hFr_le n)
          rw [Set.indicator_of_mem hηB]
          have hprod : ‖kernelFourier a ((2 * Real.pi) • η)‖ ^ 2 *
              ‖((𝓕 (φ n) : Lp ℂ 2 volume) : E → ℂ) η‖ ^ 2 ≤ c_n :=
            mul_le_mul hk2 hfn2 (sq_nonneg _) (by positivity)
          linarith [mul_nonneg (sq_nonneg δ) (sq_nonneg ‖((𝓕 (φ n) : Lp ℂ 2 volume) : E → ℂ) η‖)]
        · have hnotK : (2 * Real.pi) • η ∉ K := fun hmem ↦ hηB <| by
            have hball : (2 * Real.pi) • η ∈ Metric.closedBall 0 R := hR hmem
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
              Real.norm_of_nonneg (by positivity)] at hball
            rw [Metric.mem_closedBall, dist_zero_right]
            exact (le_div_iff₀' (by positivity : (0 : ℝ) < 2 * Real.pi)).mpr
              (hball.trans (le_max_left R 0))
          have hk2 : ‖kernelFourier a ((2 * Real.pi) • η)‖ ^ 2 ≤ δ ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _)
              (by simpa [Metric.mem_ball, dist_zero_right] using hK_out _ hnotK :
                ‖kernelFourier a ((2 * Real.pi) • η)‖ < δ).le 2
          rw [Set.indicator_of_notMem hηB, zero_add]
          exact mul_le_mul_of_nonneg_right hk2 (sq_nonneg _)
      calc ∫ η : E, ‖((kernelSymbol a • 𝓕 (φ n) : Lp ℂ 2 volume) : E → ℂ) η‖ ^ 2
          ≤ ∫ η : E, B.indicator (fun _ : E ↦ c_n) η +
              δ ^ 2 * ‖((𝓕 (φ n) : Lp ℂ 2 volume) : E → ℂ) η‖ ^ 2 :=
            integral_mono_ae h_int_prod h_rhs_int h_ae
        _ = (∫ η : E, B.indicator (fun _ : E ↦ c_n) η) +
              ∫ η : E, δ ^ 2 * ‖((𝓕 (φ n) : Lp ℂ 2 volume) : E → ℂ) η‖ ^ 2 :=
            integral_add h_int_ind (h_int_four.const_mul _)
        _ = K_const * (1 / ((n : ℝ) + 1)) + δ ^ 2 := by
            rw [integral_indicator hB_meas, setIntegral_const, smul_eq_mul, integral_const_mul,
              Lp.integral_norm_sq_eq_norm_sq (𝓕 (φ n)), Lp.norm_fourier_eq, hφ_norm n, one_pow,
              mul_one]
            dsimp [K_const, c_n]; ring
    have hK_tend : Tendsto (fun n : ℕ ↦ K_const * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := K_const)).mul tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨N, hN⟩ :=
      (hK_tend.eventually (Iio_mem_nhds (by positivity : 0 < ε ^ 2 / 2))).exists_forall_of_atTop
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp (by linarith [hN n hn, hsq_bd n])
  have hφ_approx : Tendsto (fun n ↦ ‖nonlocalOp a V (φ n) - (μ : ℂ) • φ n‖) atTop (𝓝 0) := by
    refine squeeze_zero
      (g := fun n ↦ ‖convolutionOp a (φ n)‖ + ‖potentialOp V (φ n) - (μ : ℂ) • φ n‖)
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using hφ_conv.add hφ_pot)
    rw [nonlocalOp_apply, add_sub_assoc]
    exact norm_add_le _ _
  have hvol_F : Tendsto (fun n ↦ (volume : Measure E) (F n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le) hF_le
    simpa [Function.comp_def, one_div, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hφ_supp (n : ℕ) : ∀ᵐ x ∂(volume : Measure E), x ∉ F n → (φ n : E → ℂ) x = 0 := by
    filter_upwards [(hf_mem2 n).coeFn_toLp] with x hfx hx
    rw [hfx]; exact Set.indicator_of_notMem hx _
  exact mem_realEssentialSpectrum_iff.mpr
    (mem_essentialSpectrum_of_weaklyNull (nonlocalOp a V) (μ : ℂ) hφ_norm hφ_approx
      (tendsto_inner_of_support_measure_tendsto hφ_norm hF_meas hvol_F hφ_supp))

end PotentialEssentialSpectrum

section CompactPerturbation

variable {d : ℕ}

private theorem kernelFourier_sub {a b : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hb : Integrable b (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (ξ : EuclideanSpace ℝ (Fin d)) :
    kernelFourier (a - b) ξ = kernelFourier a ξ - kernelFourier b ξ := by
  let E := EuclideanSpace ℝ (Fin d)
  have hphase (f : E → ℂ) (hf : Integrable f volume) :
      Integrable (fun z : E ↦ Complex.exp (-(⟪z, ξ⟫_ℝ : ℂ) * Complex.I) * f z) volume := by
    refine hf.norm.mono' ?_ (ae_of_all _ fun z ↦ ?_)
    · have hcont : Continuous (fun z : E ↦ Complex.exp (-(⟪z, ξ⟫_ℝ : ℂ) * Complex.I)) :=
        Complex.continuous_exp.comp
          (((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).neg).mul
            continuous_const)
      exact hcont.aestronglyMeasurable.mul hf.aestronglyMeasurable
    · rw [norm_mul, Complex.norm_exp, mul_comm (-(⟪z, ξ⟫_ℝ : ℂ)) Complex.I,
        show (Complex.I * (-(⟪z, ξ⟫_ℝ : ℂ))).re = 0 by simp, Real.exp_zero, one_mul]
  rw [kernelFourier_def, kernelFourier_def, kernelFourier_def,
    ← integral_sub (hphase a ha) (hphase b hb)]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only [Pi.sub_apply]
  ring

private theorem convolutionOp_sub {a b : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hb : Integrable b (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    convolutionOp (a - b) = convolutionOp a - convolutionOp b := by
  rw [convolutionOp_eq_fourierMultiplierCLM, convolutionOp_eq_fourierMultiplierCLM,
    convolutionOp_eq_fourierMultiplierCLM]
  have hsym_sub : kernelSymbol (a - b) = kernelSymbol a - kernelSymbol b := by
    apply Lp.ext
    filter_upwards [kernelSymbol_ae (ha.sub hb), Lp.coeFn_sub (kernelSymbol a) (kernelSymbol b),
      kernelSymbol_ae ha, kernelSymbol_ae hb] with η h1 h2 h3 h4
    rw [h1, h2, Pi.sub_apply, h3, h4, kernelFourier_sub ha hb]
  rw [hsym_sub, sub_eq_add_neg, Lp.fourierMultiplierCLM_add,
    show -kernelSymbol b = (-1 : ℂ) • kernelSymbol b from (neg_one_smul ℂ _).symm,
    Lp.fourierMultiplierCLM_smul, neg_one_smul, ← sub_eq_add_neg]

private theorem convolutionOp_congr_ae {a b : EuclideanSpace ℝ (Fin d) → ℂ}
    (hab : a =ᵐ[volume] b) : convolutionOp a = convolutionOp b := by
  have hint_iff : Integrable a volume ↔ Integrable b volume := integrable_congr hab
  by_cases ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d)))
  · have hb : Integrable b volume := hint_iff.mp ha
    rw [convolutionOp_eq_fourierMultiplierCLM, convolutionOp_eq_fourierMultiplierCLM]
    congr 1
    apply Lp.ext
    filter_upwards [kernelSymbol_ae ha, kernelSymbol_ae hb] with η h1 h2
    rw [h1, h2, kernelFourier_def, kernelFourier_def]
    refine integral_congr_ae ?_
    filter_upwards [hab] with z hz
    rw [hz]
  · have hb : ¬ Integrable b volume := fun h ↦ ha (hint_iff.mpr h)
    rw [convolutionOp_of_not_integrable ha, convolutionOp_of_not_integrable hb]

private theorem potentialOp_sub_indicator_norm_le {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (V_N : EuclideanSpace ℝ (Fin d) → ℝ)
    (hVN : MemLp V_N ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hbd : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), |V x - V_N x| ≤ δ) :
    ‖potentialOp V - potentialOp V_N‖ ≤ δ := by
  refine opNorm_le_bound _ hδ fun u ↦ ?_
  have h_apply : (potentialOp V - potentialOp V_N) u = potentialOp V u - potentialOp V_N u :=
    sub_apply _ _ _
  have hsq : ‖(potentialOp V - potentialOp V_N) u‖ ^ 2 ≤ (δ * ‖u‖) ^ 2 := by
    rw [h_apply, ← Lp.integral_norm_sq_eq_norm_sq, mul_pow,
      ← Lp.integral_norm_sq_eq_norm_sq u, ← integral_const_mul]
    have hi1 : Integrable (fun x ↦ ‖((potentialOp V u - potentialOp V_N u :
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
          EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2) volume := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        (Lp.memLp (potentialOp V u - potentialOp V_N u)).integrable_norm_rpow
          (by norm_num) (by norm_num)
    have hi2 : Integrable (fun x ↦ δ ^ 2 * ‖(u : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2) volume := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        ((Lp.memLp u).integrable_norm_rpow (by norm_num) (by norm_num)).const_mul (δ ^ 2)
    refine integral_mono_ae hi1 hi2 ?_
    filter_upwards [Lp.coeFn_sub (potentialOp V u) (potentialOp V_N u),
      potentialOp_ae hV u, potentialOp_ae hVN u, hbd] with x hsub hv hvn hx
    rw [hsub, Pi.sub_apply, hv, hvn, ← sub_mul, ← Complex.ofReal_sub, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) hx 2) (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hδ (norm_nonneg _))).mp hsq

/-- For `a ∈ L¹(ℝᵈ)` and `V ∈ L^∞(ℝᵈ)` vanishing at infinity, the operator
`convolutionOp a ∘L potentialOp V` is compact on `L²(ℝᵈ; ℂ)`. -/
theorem isCompactOperator_convolutionOp_comp_potentialOp
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hV0 : VanishesAtInfty V) :
    IsCompactOperator (convolutionOp a ∘L potentialOp V) := by
  let E := EuclideanSpace ℝ (Fin d)
  let a' : E → ℂ := ha.aestronglyMeasurable.mk a
  have haa' : a =ᵐ[volume] a' := ha.aestronglyMeasurable.ae_eq_mk
  have ha'_meas : Measurable a' := ha.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have ha' : Integrable a' (volume : Measure E) := ha.congr haa'
  have hca : convolutionOp a = convolutionOp a' := convolutionOp_congr_ae haa'
  let V' : E → ℝ := hV.aestronglyMeasurable.mk V
  have hVV' : V =ᵐ[volume] V' := hV.aestronglyMeasurable.ae_eq_mk
  have hV'_meas : Measurable V' := hV.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hV'mem : MemLp V' ∞ (volume : Measure E) := hV.ae_eq hVV'
  have hV'0 : VanishesAtInfty V' := (vanishesAtInfty_def V').mpr fun δ hδ ↦ by
    obtain ⟨N, hN⟩ := (vanishesAtInfty_def V).mp hV0 δ hδ
    exact ⟨N, (hN.and hVV').mono fun x ⟨hVx, hEq⟩ hNx ↦ by rw [← hEq]; exact hVx hNx⟩
  have hpot_eq : potentialOp V = potentialOp V' := potentialOp_congr_ae hV hV'mem hVV'
  rw [hca, hpot_eq]
  let V_N : ℕ → E → ℝ := fun N ↦ (Metric.ball (0 : E) N).indicator V'
  have hVN_mem (N : ℕ) : MemLp (V_N N) ∞ (volume : Measure E) :=
    MemLp.indicator measurableSet_ball.nullMeasurableSet hV'mem
  have hVN_tend : Tendsto (fun N : ℕ ↦ convolutionOp a' ∘L potentialOp (V_N N)) atTop
      (𝓝 (convolutionOp a' ∘L potentialOp V')) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hδ_lt⟩ : ∃ δ > 0, (‖convolutionOp a'‖ + 1) * δ < ε :=
      ⟨ε / (2 * (‖convolutionOp a'‖ + 1)), by positivity, by
        calc (‖convolutionOp a'‖ + 1) * (ε / (2 * (‖convolutionOp a'‖ + 1)))
            = ε / 2 := by field_simp
          _ < ε := half_lt_self hε⟩
    obtain ⟨N₀, hN₀⟩ := (vanishesAtInfty_def V').mp hV'0 δ hδ
    obtain ⟨N, hN⟩ := exists_nat_ge N₀
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm, ← ContinuousLinearMap.comp_sub]
    have hbd_ae : ∀ᵐ x ∂(volume : Measure E), |V' x - V_N n x| ≤ δ := by
      filter_upwards [hN₀] with x hx
      by_cases hxB : x ∈ Metric.ball (0 : E) n
      · simp [V_N, Set.indicator_of_mem hxB, hδ.le]
      · have hNx : N₀ ≤ ‖x‖ := (hN.trans (Nat.cast_le.mpr hn)).trans
          (by simpa [Metric.mem_ball, dist_zero_right, not_lt] using hxB)
        simpa [V_N, Set.indicator_of_notMem hxB] using hx hNx
    have hpot_bd := potentialOp_sub_indicator_norm_le hV'mem (V_N n) (hVN_mem n) hδ.le hbd_ae
    calc ‖convolutionOp a' ∘L (potentialOp (V_N n) - potentialOp V')‖
        ≤ ‖convolutionOp a'‖ * ‖potentialOp (V_N n) - potentialOp V'‖ := opNorm_comp_le _ _
      _ = ‖convolutionOp a'‖ * ‖potentialOp V' - potentialOp (V_N n)‖ := by rw [norm_sub_rev]
      _ ≤ ‖convolutionOp a'‖ * δ := mul_le_mul_of_nonneg_left hpot_bd (norm_nonneg _)
      _ < (‖convolutionOp a'‖ + 1) * δ := mul_lt_mul_of_pos_right (lt_add_one _) hδ
      _ < ε := hδ_lt
  refine isCompactOperator_of_tendsto hVN_tend (Eventually.of_forall fun N ↦ ?_)
  let S_M : ℕ → Set E := fun M ↦ {x : E | ‖x‖ ≤ (M : ℝ) ∧ ‖a' x‖ ≤ (M : ℝ)}
  have hSM_meas (M : ℕ) : MeasurableSet (S_M M) :=
    (measurableSet_le continuous_norm.measurable measurable_const).inter
      (measurableSet_le (continuous_norm.measurable.comp ha'_meas) measurable_const)
  let a_M : ℕ → E → ℂ := fun M ↦ (S_M M).indicator a'
  have haM_int (M : ℕ) : Integrable (a_M M) (volume : Measure E) := ha'.indicator (hSM_meas M)
  have haM_l1_tend : Tendsto (fun M : ℕ ↦ ∫ z : E, ‖a' z - a_M M z‖) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : E, (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence (fun z : E ↦ ‖a' z‖) ?_ ha'.norm ?_ ?_
    · exact fun M ↦ (ha'_meas.sub (ha'_meas.indicator (hSM_meas M))).norm.aestronglyMeasurable
    · exact fun M ↦ ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; by_cases hz : z ∈ S_M M <;> simp [a_M, hz]
    · refine ae_of_all _ fun z ↦ tendsto_const_nhds.congr' ?_
      obtain ⟨M₀, hM₀⟩ := exists_nat_ge (max ‖z‖ ‖a' z‖)
      refine eventually_atTop.mpr ⟨M₀, fun M hM ↦ ?_⟩
      have h1 : (M₀ : ℝ) ≤ M := by exact_mod_cast hM
      have hz_in : z ∈ S_M M :=
        ⟨(le_max_left _ _).trans (hM₀.trans h1), (le_max_right _ _).trans (hM₀.trans h1)⟩
      simp [a_M, Set.indicator_of_mem hz_in]
  have haM_tend : Tendsto (fun M : ℕ ↦ convolutionOp (a_M M) ∘L potentialOp (V_N N)) atTop
      (𝓝 (convolutionOp a' ∘L potentialOp (V_N N))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let P := ‖potentialOp (V_N N)‖ + 1
    have hP : 0 < P := by positivity
    obtain ⟨M, hM⟩ :=
      (haM_l1_tend.eventually (Iio_mem_nhds (by positivity : 0 < ε / P))).exists_forall_of_atTop
    refine ⟨M, fun m hm ↦ ?_⟩
    rw [dist_eq_norm, ← ContinuousLinearMap.sub_comp, ← convolutionOp_sub (haM_int m) ha']
    have hnorm_a : ‖convolutionOp (a_M m - a')‖ ≤ ∫ z : E, ‖a' z - a_M m z‖ :=
      (norm_convolutionOp_le (a_M m - a')).trans_eq
        (integral_congr_ae (.of_forall fun z ↦ by simp [norm_sub_rev]))
    calc ‖convolutionOp (a_M m - a') ∘L potentialOp (V_N N)‖
        ≤ ‖convolutionOp (a_M m - a')‖ * ‖potentialOp (V_N N)‖ := opNorm_comp_le _ _
      _ ≤ (∫ z : E, ‖a' z - a_M m z‖) * ‖potentialOp (V_N N)‖ :=
          mul_le_mul_of_nonneg_right hnorm_a (norm_nonneg _)
      _ < (ε / P) * P :=
          mul_lt_mul' (hM m hm).le (lt_add_one _) (norm_nonneg _) (by positivity)
      _ = ε := by field_simp
  refine isCompactOperator_of_tendsto haM_tend (Eventually.of_forall fun M ↦ ?_)
  let K : E × E → ℂ := fun p ↦ a_M M (p.1 - p.2) * (V_N N p.2 : ℂ)
  have hV_N_meas : Measurable (fun y : E ↦ (V_N N y : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (hV'_meas.indicator measurableSet_ball)
  have haM_meas : Measurable (a_M M) := ha'_meas.indicator (hSM_meas M)
  have hK_meas : AEStronglyMeasurable K (volume.prod volume) :=
    ((hV_N_meas.aestronglyMeasurable).convolution_integrand (ContinuousLinearMap.mul ℂ ℂ)
      haM_meas.aestronglyMeasurable).congr (.of_forall fun p ↦ by simp [K, mul_comm])
  let CV : ℝ := ‖potentialSymbol (V_N N)‖
  have hVN_ae : ∀ᵐ y ∂(volume : Measure E), |V_N N y| ≤ CV := potentialSymbol_ae_abs_le (hVN_mem N)
  have hK_ae_bound : ∀ᵐ p ∂((volume : Measure E).prod (volume : Measure E)),
      ‖K p‖ ≤ ‖(Metric.closedBall (0 : E) (M + N) ×ˢ Metric.closedBall (0 : E) N).indicator
        (fun _ : E × E ↦ ((M : ℂ) * (CV : ℂ))) p‖ := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hVN_ae] with p hp
    by_cases hpB : p ∈ Metric.closedBall (0 : E) (M + N) ×ˢ Metric.closedBall (0 : E) N
    · rw [Set.indicator_of_mem hpB]
      have haM_bd : ‖a_M M (p.1 - p.2)‖ ≤ M := by
        dsimp [a_M]
        by_cases hs : p.1 - p.2 ∈ S_M M
        · rw [Set.indicator_of_mem hs]; exact hs.2
        · rw [Set.indicator_of_notMem hs, norm_zero]; positivity
      have hMCV : ‖((M : ℂ) * (CV : ℂ))‖ = (M : ℝ) * CV := by
        rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      rw [hMCV]
      calc ‖K p‖ = ‖a_M M (p.1 - p.2)‖ * |V_N N p.2| := by
            simp [K, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ (M : ℝ) * CV := mul_le_mul haM_bd hp (abs_nonneg _) (Nat.cast_nonneg M)
    · rw [Set.indicator_of_notMem hpB, norm_zero]
      have hKp0 : K p = 0 := by
        by_cases hp2 : p.2 ∈ Metric.closedBall (0 : E) N
        · have h1 : (M : ℝ) + N < ‖p.1‖ := by
            simpa [Metric.mem_closedBall, dist_zero_right, not_le] using fun h1 ↦ hpB ⟨h1, hp2⟩
          have h2 : ‖p.2‖ ≤ N := by simpa [Metric.mem_closedBall, dist_zero_right] using hp2
          have hnotS : p.1 - p.2 ∉ S_M M := fun hs ↦
            not_lt.mpr hs.1 (by linarith [norm_le_norm_sub_add p.1 p.2])
          simp [K, a_M, Set.indicator_of_notMem hnotS]
        · exact by simp [K, V_N, Set.indicator_of_notMem
            (fun h ↦ hp2 (Metric.ball_subset_closedBall h))]
      simp [hKp0]
  have hB_meas : MeasurableSet
      (Metric.closedBall (0 : E) (M + N) ×ˢ Metric.closedBall (0 : E) N) :=
    measurableSet_closedBall.prod measurableSet_closedBall
  have hB_ne_top : ((volume : Measure E).prod (volume : Measure E))
      (Metric.closedBall (0 : E) (M + N) ×ˢ Metric.closedBall (0 : E) N) ≠ ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top measure_closedBall_lt_top.ne measure_closedBall_lt_top.ne
  have hK_memLp : MemLp K 2 ((volume : Measure E).prod (volume : Measure E)) :=
    ((Lp.memLp (indicatorConstLp 2 hB_meas hB_ne_top ((M : ℂ) * (CV : ℂ)))).ae_eq
      indicatorConstLp_coeFn).norm.mono' hK_meas hK_ae_bound
  refine isCompactOperator_of_ae_eq_integral_of_memLp hK_memLp fun u ↦ ?_
  have hae_conv := convolutionOp_ae_eq_convolution (haM_int M) (Lp.memLp (potentialOp (V_N N) u))
  have htoLp : (Lp.memLp (potentialOp (V_N N) u)).toLp (potentialOp (V_N N) u : E → ℂ) =
      potentialOp (V_N N) u := Lp.ext (MemLp.coeFn_toLp _)
  rw [htoLp] at hae_conv
  filter_upwards [hae_conv] with x hx
  rw [comp_apply, hx]
  simp only [MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply']
  rw [← integral_sub_left_eq_self
    (fun t : E ↦ a_M M t * ((potentialOp (V_N N) u : E → ℂ) (x - t))) volume x]
  refine integral_congr_ae ?_
  filter_upwards [potentialOp_ae (hVN_mem N) u] with y hy
  rw [Set.mem_ofPred_eq] at hy
  simp only [K, sub_sub_cancel, hy, mul_assoc]

end CompactPerturbation

section EssentialSpectrumTheorem

variable {d : ℕ}

/-- Exact complex spectrum of `convolutionOp a`:
`spectrum ℂ (convolutionOp a) = Complex.ofReal '' Set.Icc (aMin a) (aMax a)`. -/
theorem spectrum_convolutionOp {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsym : ∀ x, a (-x) = starRingEnd ℂ (a x)) :
    spectrum ℂ (convolutionOp a) = Complex.ofReal '' Set.Icc (aMin a) (aMax a) := by
  let e := Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ
  have hconj : e.conjStarAlgEquiv (convolutionOp a) =
      Lp.multiplicationOperator (E := ℂ) (kernelSymbol a) := by
    ext1 f
    simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply, ContinuousLinearMap.comp_apply,
      convolutionOp_eq_fourierMultiplierCLM]
    change 𝓕 (Lp.fourierMultiplierCLM ℂ (kernelSymbol a) (𝓕⁻ f)) =
      Lp.multiplicationOperator (E := ℂ) (kernelSymbol a) f
    rw [Lp.fourier_fourierMultiplierCLM, FourierTransform.fourier_fourierInv_eq,
      Lp.multiplicationOperator_apply]
  have hspec : spectrum ℂ (convolutionOp a) =
      spectrum ℂ (Lp.multiplicationOperator (E := ℂ) (kernelSymbol a)) := by
    rw [← hconj]
    exact (AlgEquiv.spectrum_eq e.conjStarAlgEquiv.toAlgEquiv (convolutionOp a)).symm
  rw [hspec, Lp.spectrum_multiplicationOperator]
  have hks_ae : (kernelSymbol a : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
      fun η ↦ (kernelFourierRe a ((2 * Real.pi) • η) : ℂ) := by
    filter_upwards [kernelSymbol_ae ha] with η hη
    rw [hη, kernelFourier_eq_ofReal_re hsym]
  rw [essRange_congr_ae hks_ae, essRange_complex_ofReal, essRange_kernelFourierRe_rescale ha]

private theorem isUnit_potentialOp_sub_of_notMem_essRange
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    {μ : ℝ} (hnot_V : μ ∉ essRange V (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    IsUnit (potentialOp V - (μ : ℂ) • (1 :
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))) := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isClosed_essRange V volume).isOpen_compl _ hnot_V
  let V' : E → ℝ := hV.aestronglyMeasurable.mk V
  have hVV' : V =ᵐ[volume] V' := hV.aestronglyMeasurable.ae_eq_mk
  have hV'_meas : Measurable V' := hV.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  let g : E → ℝ := fun x ↦ (V' x - μ)⁻¹
  have hg_meas : Measurable g := (hV'_meas.sub measurable_const).inv
  have hge : ∀ᵐ x ∂(volume : Measure E), δ ≤ |V' x - μ| := by
    filter_upwards [ae_mem_essRange V volume, hVV'] with x hx hVx
    by_contra hlt
    push Not at hlt
    exact hball (by rw [Metric.mem_ball, Real.dist_eq, hVx]; exact hlt) hx
  have hg_mem : MemLp g ∞ (volume : Measure E) := by
    refine memLp_top_of_bound hg_meas.aestronglyMeasurable δ⁻¹ ?_
    filter_upwards [hge] with x hx
    rw [Real.norm_eq_abs, abs_inv]
    exact inv_anti₀ hδ hx
  have hmul1 : (potentialOp V - (μ : ℂ) • 1) * potentialOp g = 1 := by
    ext1 u; apply Lp.ext
    have hpt : (potentialOp V - (μ : ℂ) • 1) (potentialOp g u) =
        potentialOp V (potentialOp g u) - (μ : ℂ) • potentialOp g u := rfl
    filter_upwards [Lp.coeFn_sub (potentialOp V (potentialOp g u)) ((μ : ℂ) • potentialOp g u),
      potentialOp_ae hV (potentialOp g u), potentialOp_ae hg_mem u,
      Lp.coeFn_smul (μ : ℂ) (potentialOp g u), hVV', hge] with x hsub hv hg hsm hVx hx
    change ((potentialOp V - (μ : ℂ) • 1) (potentialOp g u) : E → ℂ) x = (u : E → ℂ) x
    rw [hpt, hsub, Pi.sub_apply, hv, hsm, Pi.smul_apply, smul_eq_mul, hg, hVx, ← sub_mul,
      ← mul_assoc]
    have hne : ((V' x : ℂ) - (μ : ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr (abs_pos.mp (hδ.trans_le hx))
    have hinv : ((V' x : ℂ) - (μ : ℂ)) * (g x : ℂ) = 1 := by
      dsimp [g]; rw [Complex.ofReal_inv, Complex.ofReal_sub]; exact mul_inv_cancel₀ hne
    rw [hinv, one_mul]
  have hmul2 : potentialOp g * (potentialOp V - (μ : ℂ) • 1) = 1 := by
    ext1 u; apply Lp.ext
    have hpt : (potentialOp V - (μ : ℂ) • 1) u = potentialOp V u - (μ : ℂ) • u := rfl
    filter_upwards [potentialOp_ae hg_mem ((potentialOp V - (μ : ℂ) • 1) u),
      Lp.coeFn_sub (potentialOp V u) ((μ : ℂ) • u),
      potentialOp_ae hV u, Lp.coeFn_smul (μ : ℂ) u, hVV', hge] with x hg hsub hv hsm hVx hx
    change (potentialOp g ((potentialOp V - (μ : ℂ) • 1) u) : E → ℂ) x = (u : E → ℂ) x
    rw [hg, hpt, hsub, Pi.sub_apply, hv, hsm, Pi.smul_apply, smul_eq_mul, hVx, ← sub_mul,
      ← mul_assoc]
    have hne : ((V' x : ℂ) - (μ : ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.mpr (abs_pos.mp (hδ.trans_le hx))
    have hinv : (g x : ℂ) * ((V' x : ℂ) - (μ : ℂ)) = 1 := by
      dsimp [g]; rw [Complex.ofReal_inv, Complex.ofReal_sub]; exact inv_mul_cancel₀ hne
    rw [hinv, one_mul]
  exact ⟨⟨potentialOp V - (μ : ℂ) • 1, potentialOp g, hmul1, hmul2⟩, rfl⟩

/-- **Main essential spectrum identity (`\label{T1}` of `arXiv:2311.08906`)**, real slice:
`realEssentialSpectrum (nonlocalOp a V) = Set.Icc (aMin a) (aMax a) ∪ essRange V volume`. -/
theorem realEssentialSpectrum_nonlocalOp (hd : 0 < d)
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsym : ∀ x, a (-x) = starRingEnd ℂ (a x))
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hV0 : VanishesAtInfty V) :
    realEssentialSpectrum (nonlocalOp a V) =
      Set.Icc (aMin a) (aMax a) ∪ essRange V (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  refine Subset.antisymm ?_
    (Set.union_subset (aMin_aMax_subset_realEssentialSpectrum hd ha hsym hV hV0)
      (essRange_subset_realEssentialSpectrum hd ha hV))
  intro μ hμ
  by_contra hnot
  have hnot_a : μ ∉ Set.Icc (aMin a) (aMax a) := fun h ↦ hnot (Or.inl h)
  have hnot_V : μ ∉ essRange V volume := fun h ↦ hnot (Or.inr h)
  have hμ_ne0 : μ ≠ 0 := fun h ↦ hnot_a (h ▸ aMin_le_zero_le_aMax hd a)
  have hμc_ne0 : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ_ne0
  have hnot_spec_a : (μ : ℂ) ∉ spectrum ℂ (convolutionOp a) := by
    rw [spectrum_convolutionOp ha hsym]
    rintro ⟨t, ht, htc⟩
    exact hnot_a ((Complex.ofReal_injective htc) ▸ ht)
  have hu_a : IsUnit (convolutionOp a - (μ : ℂ) • 1) := by
    rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one] at hnot_spec_a
    simpa [neg_sub] using hnot_spec_a.neg
  have hu_V : IsUnit (potentialOp V - (μ : ℂ) • 1) :=
    isUnit_potentialOp_sub_of_notMem_essRange hV hnot_V
  have hu_prod : IsUnit ((-(μ : ℂ)⁻¹) •
      ((convolutionOp a - (μ : ℂ) • 1) ∘L (potentialOp V - (μ : ℂ) • 1))) := by
    rw [← smul_one_mul (-(μ : ℂ)⁻¹)]
    exact ((IsUnit.mk0 (-(μ : ℂ)⁻¹) (neg_ne_zero.mpr (inv_ne_zero hμc_ne0))).map
      (algebraMap ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ] _))).mul
      (hu_a.mul hu_V)
  have hK : IsCompactOperator ((μ : ℂ)⁻¹ • (convolutionOp a ∘L potentialOp V)) := by
    simpa only [FunLike.coe_smul] using
      (isCompactOperator_convolutionOp_comp_potentialOp ha hV hV0).smul ((μ : ℂ)⁻¹)
  have hid : nonlocalOp a V - (μ : ℂ) • 1 =
      (-(μ : ℂ)⁻¹) • ((convolutionOp a - (μ : ℂ) • 1) ∘L (potentialOp V - (μ : ℂ) • 1)) +
        (μ : ℂ)⁻¹ • (convolutionOp a ∘L potentialOp V) := by
    ext1 u
    have hinv : (μ : ℂ)⁻¹ * (μ : ℂ) = 1 := inv_mul_cancel₀ hμc_ne0
    have hinv2 : (μ : ℂ)⁻¹ * ((μ : ℂ) * (μ : ℂ)) = (μ : ℂ) := by
      rw [← mul_assoc, hinv, one_mul]
    simp only [nonlocalOp_apply, sub_apply, add_apply, smul_apply, comp_apply,
      map_sub, map_smul, one_apply_eq_self]
    simp only [smul_sub, smul_smul, neg_mul, hinv, hinv2, neg_smul, one_smul]
    abel
  have hweyl : (nonlocalOp a V - (μ : ℂ) • 1).IsWeyl :=
    hid ▸ hu_prod.isWeyl.add_of_isCompactOperator hK
  exact (mem_essentialSpectrum_iff.mp (mem_realEssentialSpectrum_iff.mp hμ)) hweyl.isFredholm

/-- **Main essential spectrum identity (`\label{T1}` of `arXiv:2311.08906`)**, complex plane:
`essentialSpectrum ℂ (nonlocalOp a V) =
  Complex.ofReal '' ([aMin a, aMax a] ∪ essRange V volume)`. -/
theorem essentialSpectrum_nonlocalOp (hd : 0 < d)
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsym : ∀ x, a (-x) = starRingEnd ℂ (a x))
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hV0 : VanishesAtInfty V) :
    essentialSpectrum ℂ (nonlocalOp a V) =
      Complex.ofReal ''
        (Set.Icc (aMin a) (aMax a) ∪ essRange V (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
  rw [← ofReal_image_realEssentialSpectrum (isSelfAdjoint_nonlocalOp hsym V),
    realEssentialSpectrum_nonlocalOp hd ha hsym hV hV0]

/-- For `V ∈ L^∞(ℝᵈ)` and `0 < d`, `vMin V ∈ essRange V volume`. -/
theorem vMin_mem_essRange (hd : 0 < d) {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    vMin V ∈ essRange V (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  let E := EuclideanSpace ℝ (Fin d)
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hne0 : (volume : Measure E) ≠ 0 := fun hz ↦ (Metric.isOpen_ball.measure_ne_zero
    (volume : Measure E) ⟨0, Metric.mem_ball_self zero_lt_one⟩) (by simp [hz])
  have hne_ae : (ae (volume : Measure E)).NeBot := ae_neBot.mpr hne0
  by_contra hnot
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isClosed_essRange V volume).isOpen_compl _ hnot
  obtain ⟨hlo, hhi⟩ := ae_vMin_le_and_le_vMax hV
  have hcob : IsCoboundedUnder (· ≥ ·) (ae (volume : Measure E)) V :=
    Filter.IsBoundedUnder.isCoboundedUnder_ge ⟨vMax V, hhi⟩
  have hae_le : ∀ᵐ x ∂(volume : Measure E), vMin V + δ ≤ V x := by
    filter_upwards [ae_mem_essRange V volume, hlo] with x hx hle
    by_contra hlt; push Not at hlt
    exact hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith) hx
  have hle_inf : vMin V + δ ≤ essInf V (volume : Measure E) := le_essInf_of_ae_le _ hae_le hcob
  rw [← vMin_def] at hle_inf; linarith

/-- For `V ∈ L^∞(ℝᵈ)` and `0 < d`, `vMax V ∈ essRange V volume`. -/
theorem vMax_mem_essRange (hd : 0 < d) {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    vMax V ∈ essRange V (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  let E := EuclideanSpace ℝ (Fin d)
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hne0 : (volume : Measure E) ≠ 0 := fun hz ↦ (Metric.isOpen_ball.measure_ne_zero
    (volume : Measure E) ⟨0, Metric.mem_ball_self zero_lt_one⟩) (by simp [hz])
  have hne_ae : (ae (volume : Measure E)).NeBot := ae_neBot.mpr hne0
  by_contra hnot
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isClosed_essRange V volume).isOpen_compl _ hnot
  obtain ⟨hlo, hhi⟩ := ae_vMin_le_and_le_vMax hV
  have hcob : IsCoboundedUnder (· ≤ ·) (ae (volume : Measure E)) V :=
    Filter.IsBoundedUnder.isCoboundedUnder_le ⟨vMin V, hlo⟩
  have hae_le : ∀ᵐ x ∂(volume : Measure E), V x ≤ vMax V - δ := by
    filter_upwards [ae_mem_essRange V volume, hhi] with x hx hle
    by_contra hlt; push Not at hlt
    exact hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith) hx
  have hle_sup : essSup V (volume : Measure E) ≤ vMax V - δ := essSup_le_of_ae_le _ hae_le hcob
  rw [← vMax_def] at hle_sup; linarith

/-- Bottom of the essential spectrum: `essentialInf (nonlocalOp a V) = muZero a V`. -/
theorem essentialInf_nonlocalOp (hd : 0 < d)
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsym : ∀ x, a (-x) = starRingEnd ℂ (a x))
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hV0 : VanishesAtInfty V) :
    essentialInf (nonlocalOp a V) = muZero a V := by
  rw [essentialInf_def, realEssentialSpectrum_nonlocalOp hd ha hsym hV hV0, muZero_def]
  have h0_a := aMin_le_zero_le_aMax hd a
  have ha_mem : aMin a ∈ Set.Icc (aMin a) (aMax a) := ⟨le_rfl, h0_a.1.trans h0_a.2⟩
  have hv_mem : vMin V ∈ essRange V volume := vMin_mem_essRange hd hV
  have hne : (Set.Icc (aMin a) (aMax a) ∪ essRange V volume).Nonempty := ⟨aMin a, Or.inl ha_mem⟩
  obtain ⟨hlo_V, _⟩ := ae_vMin_le_and_le_vMax hV
  have hsub_V : essRange V (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊆ Set.Ici (vMin V) :=
    essRange_subset_of_ae isClosed_Ici hlo_V
  refine le_antisymm ?_ ?_
  · refine le_min
        (csInf_le (bddBelow_realEssentialSpectrum (nonlocalOp a V) |>.mono ?_) (Or.inl ha_mem))
        (csInf_le (bddBelow_realEssentialSpectrum (nonlocalOp a V) |>.mono ?_) (Or.inr hv_mem)) <;>
      exact (realEssentialSpectrum_nonlocalOp hd ha hsym hV hV0).ge
  · refine le_csInf hne fun x hx ↦ ?_
    rcases hx with hx_a | hx_V
    · exact (min_le_left _ _).trans hx_a.1
    · exact (min_le_right _ _).trans (hsub_V hx_V)

/-- Top of the essential spectrum: `essentialSup (nonlocalOp a V) = muOne a V`. -/
theorem essentialSup_nonlocalOp (hd : 0 < d)
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsym : ∀ x, a (-x) = starRingEnd ℂ (a x))
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hV0 : VanishesAtInfty V) :
    essentialSup (nonlocalOp a V) = muOne a V := by
  rw [essentialSup_def, realEssentialSpectrum_nonlocalOp hd ha hsym hV hV0, muOne_def]
  have h0_a := aMin_le_zero_le_aMax hd a
  have ha_mem : aMax a ∈ Set.Icc (aMin a) (aMax a) := ⟨h0_a.1.trans h0_a.2, le_rfl⟩
  have hv_mem : vMax V ∈ essRange V volume := vMax_mem_essRange hd hV
  have hne : (Set.Icc (aMin a) (aMax a) ∪ essRange V volume).Nonempty := ⟨aMax a, Or.inl ha_mem⟩
  obtain ⟨_, hhi_V⟩ := ae_vMin_le_and_le_vMax hV
  have hsub_V : essRange V (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊆ Set.Iic (vMax V) :=
    essRange_subset_of_ae isClosed_Iic hhi_V
  refine le_antisymm ?_ ?_
  · refine csSup_le hne fun x hx ↦ ?_
    rcases hx with hx_a | hx_V
    · exact hx_a.2.trans (le_max_left _ _)
    · exact (hsub_V hx_V).trans (le_max_right _ _)
  · refine max_le
        (le_csSup (bddAbove_realEssentialSpectrum (nonlocalOp a V) |>.mono ?_) (Or.inl ha_mem))
        (le_csSup (bddAbove_realEssentialSpectrum (nonlocalOp a V) |>.mono ?_) (Or.inr hv_mem)) <;>
      exact (realEssentialSpectrum_nonlocalOp hd ha hsym hV hV0).ge

/-- `essentialInf (-nonlocalOp a V) = -muOne a V`, matching the minimax sign flip used for
eigenvalues above `μ₁`. -/
theorem essentialInf_neg_nonlocalOp (hd : 0 < d)
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsym : ∀ x, a (-x) = starRingEnd ℂ (a x))
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hV0 : VanishesAtInfty V) :
    essentialInf (-nonlocalOp a V) = -muOne a V := by
  rw [essentialInf_neg, essentialSup_nonlocalOp hd ha hsym hV hV0]

/-- **Theorem 1 (`\label{T1}`, `main.tex:321-331`)**:
For `0 < d`, `a ∈ L¹(ℝᵈ)` with `a(-x) = conj(a(x))`, and `V ∈ L^∞(ℝᵈ)` vanishing at infinity:
1. `σ_ess(L) = [a_min, a_max] ∪ essRange V` (both complex and real forms);
2. `σ_disc(L) ⊆ [a_min + V_min, a_max + V_max] \ ([a_min, a_max] ∪ essRange V)`;
3. Every accumulation point of `σ_disc(L)` lies in `frontier ([a_min, a_max] ∪ essRange V)`. -/
theorem theorem_T1 (hd : 0 < d)
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsym : ∀ x, a (-x) = starRingEnd ℂ (a x))
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hV0 : VanishesAtInfty V) :
    essentialSpectrum ℂ (nonlocalOp a V) =
        Complex.ofReal '' (Set.Icc (aMin a) (aMax a) ∪ essRange V volume) ∧
      realEssentialSpectrum (nonlocalOp a V) =
        Set.Icc (aMin a) (aMax a) ∪ essRange V volume ∧
      discreteSpectrum ℂ (nonlocalOp a V) ⊆
        Complex.ofReal '' (Set.Icc (aMin a + vMin V) (aMax a + vMax V) \
          (Set.Icc (aMin a) (aMax a) ∪ essRange V volume)) ∧
      realDiscreteSpectrum (nonlocalOp a V) ⊆
        Set.Icc (aMin a + vMin V) (aMax a + vMax V) \
          (Set.Icc (aMin a) (aMax a) ∪ essRange V volume) ∧
      (∀ μ : ℝ, AccPt μ (𝓟 (realDiscreteSpectrum (nonlocalOp a V))) →
        μ ∈ frontier (Set.Icc (aMin a) (aMax a) ∪ essRange V volume)) ∧
      (∀ μ : ℂ, AccPt μ (𝓟 (discreteSpectrum ℂ (nonlocalOp a V))) →
        μ ∈ Complex.ofReal '' frontier (Set.Icc (aMin a) (aMax a) ∪ essRange V volume)) := by
  have hreal_ess := realEssentialSpectrum_nonlocalOp hd ha hsym hV hV0
  have hcomp_ess := essentialSpectrum_nonlocalOp hd ha hsym hV hV0
  have hsa := isSelfAdjoint_nonlocalOp hsym V
  have hreal_disc : realDiscreteSpectrum (nonlocalOp a V) ⊆
      Set.Icc (aMin a + vMin V) (aMax a + vMax V) \
        (Set.Icc (aMin a) (aMax a) ∪ essRange V volume) := by
    intro μ hμ
    have hnot_ess : μ ∉ Set.Icc (aMin a) (aMax a) ∪ essRange V volume := hreal_ess ▸
      (disjoint_realEssentialSpectrum_realDiscreteSpectrum (nonlocalOp a V)).notMem_of_mem_right hμ
    obtain ⟨u, hu_ker, hu_ne0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (Submodule.nontrivial_iff_ne_bot.mp (nontrivial_ker_of_mem_realDiscreteSpectrum hsa hμ))
    have hu_eig : nonlocalOp a V u = (μ : ℂ) • u := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, smul_apply,
        one_apply_eq_self] at hu_ker
      exact sub_eq_zero.mp hu_ker
    have hpos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu_ne0)
    have hinner : (⟪nonlocalOp a V u, u⟫_ℂ).re = μ * ‖u‖ ^ 2 := by
      rw [hu_eig, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul,
        inner_self_eq_norm_sq_to_K]; norm_cast
    obtain ⟨hlo, hhi⟩ := quadForm_nonlocalOp_bounds ha hsym hV u
    rw [hinner] at hlo hhi
    exact ⟨⟨le_of_mul_le_mul_right hlo hpos, le_of_mul_le_mul_right hhi hpos⟩, hnot_ess⟩
  have hcomp_disc : discreteSpectrum ℂ (nonlocalOp a V) ⊆
      Complex.ofReal '' (Set.Icc (aMin a + vMin V) (aMax a + vMax V) \
        (Set.Icc (aMin a) (aMax a) ∪ essRange V volume)) := by
    rw [← ofReal_image_realDiscreteSpectrum hsa]; exact Set.image_mono hreal_disc
  have hacc_real : ∀ μ : ℝ, AccPt μ (𝓟 (realDiscreteSpectrum (nonlocalOp a V))) →
      μ ∈ frontier (Set.Icc (aMin a) (aMax a) ∪ essRange V volume) := by
    intro μ hμ
    rw [← hreal_ess, frontier_eq_closure_inter_closure]
    have hμ_cl_disc : μ ∈ closure (realDiscreteSpectrum (nonlocalOp a V)) :=
      mem_closure_iff_nhds_ne_bot.mpr hμ.clusterPt.ne
    have hμ_spec : μ ∈ realSpectrum (nonlocalOp a V) := (isCompact_realSpectrum
      (nonlocalOp a V)).isClosed.closure_subset_iff.mpr
        (realDiscreteSpectrum_subset_realSpectrum (nonlocalOp a V)) hμ_cl_disc
    have hμ_not_disc : μ ∉ realDiscreteSpectrum (nonlocalOp a V) := by
      intro hdisc
      have hdisc_c : (μ : ℂ) ∈
          spectrum ℂ (nonlocalOp a V) \ essentialSpectrum ℂ (nonlocalOp a V) := by
        simpa [mem_realDiscreteSpectrum_iff, discreteSpectrum_def] using hdisc
      apply ((mem_spectrum_diff_essentialSpectrum_iff_of_isSelfAdjoint hsa).mp hdisc_c).2.1
      have hmap : AccPt (Complex.ofReal μ)
          (𝓟 (Complex.ofReal '' realDiscreteSpectrum (nonlocalOp a V))) :=
        Filter.map_principal ▸ AccPt.map hμ Complex.continuous_ofReal.continuousAt
          Complex.ofReal_injective
      exact hmap.mono (principal_mono.mpr ((ofReal_image_realDiscreteSpectrum hsa).symm ▸
        discreteSpectrum_subset_spectrum (nonlocalOp a V)))
    have hμ_ess : μ ∈ realEssentialSpectrum (nonlocalOp a V) := by
      rw [realDiscreteSpectrum_eq_sdiff] at hμ_not_disc
      exact by_contra fun hne ↦ hμ_not_disc ⟨hμ_spec, hne⟩
    exact ⟨subset_closure hμ_ess, closure_mono (disjoint_realEssentialSpectrum_realDiscreteSpectrum
      (nonlocalOp a V)).subset_compl_left hμ_cl_disc⟩
  have hacc_comp : ∀ μ : ℂ, AccPt μ (𝓟 (discreteSpectrum ℂ (nonlocalOp a V))) →
      μ ∈ Complex.ofReal '' frontier (Set.Icc (aMin a) (aMax a) ∪ essRange V volume) := by
    intro μ hμ
    have him : μ ∈ Set.range Complex.ofReal :=
      Complex.isometry_ofReal.isClosedEmbedding.isClosed_range.closure_subset_iff.mpr
        ((ofReal_image_realDiscreteSpectrum hsa).symm ▸ Set.image_subset_range _ _)
        (mem_closure_iff_nhds_ne_bot.mpr hμ.clusterPt.ne)
    obtain ⟨x, rfl⟩ := him
    refine ⟨x, hacc_real x ?_, rfl⟩
    rw [accPt_iff_frequently, Filter.frequently_iff] at hμ ⊢
    intro U hU
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨z, hz_ball, hz_ne, hz_disc⟩ := hμ (Metric.ball_mem_nhds (x : ℂ) hδ)
    obtain ⟨y, hy_disc, rfl⟩ : z ∈ Complex.ofReal '' realDiscreteSpectrum (nonlocalOp a V) := by
      simpa [ofReal_image_realDiscreteSpectrum hsa] using hz_disc
    refine ⟨y, hball ?_, fun hxy ↦ hz_ne (by rw [hxy]), hy_disc⟩
    simpa [Metric.mem_ball, Complex.dist_eq, Real.dist_eq,
      ← Complex.ofReal_sub, Complex.norm_real] using hz_ball
  exact ⟨hcomp_ess, hreal_ess, hcomp_disc, hreal_disc, hacc_real, hacc_comp⟩

end EssentialSpectrumTheorem

end Papers.arxiv_2311_08906

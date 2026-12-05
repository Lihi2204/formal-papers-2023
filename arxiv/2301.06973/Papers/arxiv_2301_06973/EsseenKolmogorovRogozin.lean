module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jürgen Angst, Dominique Malicet, Guillaume
   Poly, "Almost sure behavior of the critical points of random polynomials", arXiv:2301.06973v1,
   https://arxiv.org/abs/2301.06973v1, DOI: https://doi.org/10.1112/blms.12963. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06973.NonDegeneracy
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib

import PaperLib.Statistics.Nonparametric.MultidimensionalFejerKernel.EuclideanKernel
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Independence.Integration

/-!
# Esseen Concentration Inequality and Multidimensional Kolmogorov–Rogozin Inequality

This module formalizes the multidimensional Esseen concentration inequality and the
unconditional multidimensional Kolmogorov–Rogozin anti-concentration inequality for sums of
independent and identically distributed non-degenerate random vectors in `ℝ^d` and `ℂ^d`, from
Section 2.2 of Jürgen Angst, Dominique Malicet, and Guillaume Poly, *Almost sure behavior of the
critical points of random polynomials* (`arXiv:2301.06973`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2301.06973».esseen_concentration_inequality` and
  `Papers.«arxiv-2301.06973».iSup_esseen_concentration_inequality`: multidimensional Esseen
  concentration inequality bounding `P.real {ω | ‖X ω - x‖ ≤ r}` uniformly in `x ∈ ℝ^d` by
  `κ * r ^ d * ∫ t in closedBall 0 (ε / r), ‖E[exp(i ⟨t, X⟩)]‖ dt` for a constant `κ > 0`
  depending only on `d` and `ε`.
* `Papers.«arxiv-2301.06973».kolmogorov_rogozin_real` and
  `Papers.«arxiv-2301.06973».iSup_kolmogorov_rogozin_real`: multidimensional Kolmogorov–Rogozin
  anti-concentration bound `P.real {ω | ‖S_n ω - x‖ ≤ r} ≤ C / n ^ (d / 2)` for sums of i.i.d.
  non-degenerate `ℝ^d`-valued random vectors without moment assumptions.
* `Papers.«arxiv-2301.06973».kolmogorov_rogozin_complex` and
  `Papers.«arxiv-2301.06973».iSup_kolmogorov_rogozin_complex`: multidimensional Kolmogorov–Rogozin
  anti-concentration bound for sums of i.i.d. non-degenerate `ℂ^d`-valued random vectors, proved by
  complexification to a non-degenerate unit-norm real projection.

## Source correspondence

* `main.tex`, `\label{eq.esseen}` (lines 224–232):
  `esseen_concentration_inequality`, `iSup_esseen_concentration_inequality`.
* `main.tex`, `\label{prop.kolmorogo}` (lines 172–177, 223–266):
  `kolmogorov_rogozin_real`, `iSup_kolmogorov_rogozin_real`, `kolmogorov_rogozin_complex`,
  `iSup_kolmogorov_rogozin_complex`.
-/

public section

open MeasureTheory ProbabilityTheory PaperLib.Real
open scoped ENNReal RealInnerProductSpace Pointwise

namespace Papers.arxiv_2301_06973

/-! ### Multidimensional Esseen concentration inequality -/

section Esseen

private lemma two_div_pi_le_sinc {u : ℝ} (hu : |u| ≤ Real.pi / 2) :
    2 / Real.pi ≤ Real.sinc u := by
  wlog hu0 : 0 ≤ u generalizing u
  · have hneg : |(-u)| ≤ Real.pi / 2 := by simpa using hu
    simpa [Real.sinc_neg] using this hneg (by linarith)
  rcases eq_or_lt_of_le hu0 with rfl | hpos
  · rw [Real.sinc_zero, div_le_one Real.pi_pos]
    linarith [Real.two_le_pi]
  · rw [Real.sinc_of_ne_zero hpos.ne', le_div_iff₀ hpos]
    exact Real.mul_le_sin hu0 (abs_le.mp hu).2

private noncomputable def esseenConst (d : ℕ) (ε : ℝ) : ℝ :=
  if d = 0 then 1
  else (Real.pi / (8 * min (ε / (2 * Real.pi * Real.sqrt d)) (1 / 2))) ^ d

private lemma esseenConst_pos (d : ℕ) {ε : ℝ} (hε : 0 < ε) : 0 < esseenConst d ε := by
  dsimp only [esseenConst]
  split_ifs with hd
  · exact zero_lt_one
  · have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    have hc : 0 < min (ε / (2 * Real.pi * Real.sqrt d)) (1 / 2) :=
      lt_min (div_pos hε (mul_pos (mul_pos two_pos Real.pi_pos) (Real.sqrt_pos.mpr hdpos)))
        one_half_pos
    exact pow_pos (div_pos Real.pi_pos (mul_pos (by norm_num) hc)) d

private lemma continuous_charFun_euclidean {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hXm : AEMeasurable X P) :
    Continuous fun t : EuclideanSpace ℝ (Fin d) ↦
      ∫ ω, Complex.exp ((⟪t, X ω⟫ : ℂ) * Complex.I) ∂P := by
  let Xm := hXm.mk X
  have hXXm : X =ᵐ[P] Xm := hXm.ae_eq_mk
  have hmeas : Measurable Xm := hXm.measurable_mk
  have heq :
      (fun t : EuclideanSpace ℝ (Fin d) ↦
        ∫ ω, Complex.exp ((⟪t, X ω⟫ : ℂ) * Complex.I) ∂P) =
        fun t ↦ ∫ ω, Complex.exp ((⟪t, Xm ω⟫ : ℂ) * Complex.I) ∂P := by
    ext t
    refine integral_congr_ae ?_
    filter_upwards [hXXm] with ω hω
    simp [hω]
  rw [heq]
  refine continuous_of_dominated (F := fun t ω ↦ Complex.exp ((⟪t, Xm ω⟫ : ℂ) * Complex.I))
    (bound := fun _ ↦ (1 : ℝ)) ?_ ?_ (integrable_const (1 : ℝ)) ?_
  · intro t
    exact (Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp
        ((continuous_const.inner continuous_id).measurable.comp hmeas)).mul_const
        Complex.I)).aestronglyMeasurable
  · intro t
    refine ae_of_all P fun ω ↦ ?_
    rw [Complex.norm_exp_ofReal_mul_I]
  · refine ae_of_all P fun ω ↦ ?_
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul_const
        Complex.I)

private lemma integrableOn_closedBall_norm_charFun {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {d : ℕ} {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hXm : AEMeasurable X P) (R : ℝ) :
    IntegrableOn
      (fun t : EuclideanSpace ℝ (Fin d) ↦
        ‖∫ ω, Complex.exp ((⟪t, X ω⟫ : ℂ) * Complex.I) ∂P‖)
      (Metric.closedBall 0 R) :=
  (continuous_charFun_euclidean P hXm).norm.continuousOn.integrableOn_compact
    (isCompact_closedBall 0 R)

/-- Multidimensional Esseen concentration inequality on `ℝ^d`: for any `d : ℕ` and `ε > 0`,
there exists a positive constant `κ` depending only on `d` and `ε` such that for every
probability measure `P`, every a.e.-measurable `ℝ^d`-valued random vector `X`, every `r > 0`, and
every center `x ∈ ℝ^d`,
`P.real {ω | ‖X ω - x‖ ≤ r} ≤ κ * r ^ d * ∫ t in closedBall 0 (ε / r), ‖E[exp(i ⟨t, X⟩)]‖`. -/
theorem esseen_concentration_inequality (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {X : Ω → EuclideanSpace ℝ (Fin d)}, AEMeasurable X P →
      ∀ {r : ℝ}, 0 < r → ∀ x : EuclideanSpace ℝ (Fin d),
        P.real {ω | ‖X ω - x‖ ≤ r} ≤
          κ * r ^ d *
            ∫ t in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (ε / r),
              ‖∫ ω, Complex.exp ((⟪t, X ω⟫ : ℂ) * Complex.I) ∂P‖ := by
  refine ⟨esseenConst d ε, esseenConst_pos d hε, ?_⟩
  intro Ω _ P _ X hXm r hr x
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have huniv : {ω | ‖X ω - x‖ ≤ r} = (Set.univ : Set Ω) := by
      ext ω
      simp [Subsingleton.elim (X ω - x) 0, hr.le]
    have hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) (ε / r) = Set.univ := by
      ext t
      simp [Subsingleton.elim t 0, (div_pos hε hr).le]
    have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 0))) Set.univ = 1 := by
      rw [volume_euclideanSpace_eq_dirac]
      simp
    have hint_one :
        ∫ t in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) (ε / r),
          ‖∫ ω, Complex.exp ((⟪t, X ω⟫ : ℂ) * Complex.I) ∂P‖ = 1 := by
      rw [hball, Measure.restrict_univ]
      have hconst :
          (fun t : EuclideanSpace ℝ (Fin 0) ↦
            ‖∫ ω, Complex.exp ((⟪t, X ω⟫ : ℂ) * Complex.I) ∂P‖) = fun _ ↦ (1 : ℝ) := by
        ext t
        have ht0 : t = 0 := Subsingleton.elim _ _
        subst ht0
        simp
      rw [hconst, integral_const, measureReal_def, hvol, ENNReal.toReal_one, one_smul]
    rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one, hint_one, pow_zero, mul_one,
      mul_one]
    simp [esseenConst]
  · let Xm : Ω → EuclideanSpace ℝ (Fin d) := hXm.mk X
    have hXXm : X =ᵐ[P] Xm := hXm.ae_eq_mk
    have hXm_meas : Measurable Xm := hXm.measurable_mk
    let Sm : Set Ω := {ω | ‖Xm ω - x‖ ≤ r}
    have hSm_meas : MeasurableSet Sm :=
      measurableSet_le (hXm_meas.sub measurable_const).norm measurable_const
    have hS_ae : ({ω | ‖X ω - x‖ ≤ r} : Set Ω) =ᵐ[P] Sm := by
      filter_upwards [hXXm] with ω hω
      simp [Sm, hω]
    have hPS_eq : P.real {ω | ‖X ω - x‖ ≤ r} = P.real Sm := by
      simp only [measureReal_def, measure_congr hS_ae]
    have hchar_eq :
        (fun t : EuclideanSpace ℝ (Fin d) ↦
          ‖∫ ω, Complex.exp ((⟪t, X ω⟫ : ℂ) * Complex.I) ∂P‖) =
          fun t ↦ ‖∫ ω, Complex.exp ((⟪t, Xm ω⟫ : ℂ) * Complex.I) ∂P‖ := by
      ext t
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hXXm] with ω hω using by simp [hω]
    rw [hPS_eq, hchar_eq]
    set c : ℝ := min (ε / (2 * Real.pi * Real.sqrt d)) (1 / 2)
    have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hc_pos : 0 < c :=
      lt_min (div_pos hε (mul_pos (mul_pos two_pos Real.pi_pos) (Real.sqrt_pos.mpr hdpos)))
        one_half_pos
    have hc_half : c ≤ 1 / 2 := min_le_right _ _
    have hc_eps : c ≤ ε / (2 * Real.pi * Real.sqrt d) := min_le_left _ _
    set T0 : ℝ := c / r
    have hT0_pos : 0 < T0 := div_pos hc_pos hr
    let T : Fin d → ℝ := fun _ ↦ T0
    have hT_pos : ∀ i : Fin d, 0 < T i := fun _ ↦ hT0_pos
    let y : Ω → Fin d → ℝ := fun ω i ↦ Xm ω i - x i
    have hy_meas : Measurable y :=
      measurable_pi_iff.mpr fun i ↦
        ((PiLp.continuous_apply 2 _ i).measurable.comp hXm_meas).sub measurable_const
    have hfejer_lb : ∀ ω ∈ Sm,
        ((4 * c / Real.pi ^ 2) * r⁻¹) ^ d ≤ mEuclideanFejerKernel T (y ω) := by
      intro ω hω
      have hnorm : ‖Xm ω - x‖ ≤ r := Set.mem_ofPred_eq.mp hω
      rw [mEuclideanFejerKernel_def]
      calc
        ((4 * c / Real.pi ^ 2) * r⁻¹) ^ d
          = ∏ _i : Fin d, ((4 * c / Real.pi ^ 2) * r⁻¹) := by simp
        _ ≤ ∏ i : Fin d, euclideanFejerKernel (T i) (y ω i) := by
          gcongr with i
          have hyi_le : |y ω i| ≤ r := by
            simpa [y] using (PiLp.norm_apply_le (Xm ω - x) i).trans hnorm
          have harg_le : |Real.pi * T0 * y ω i| ≤ Real.pi / 2 := by
            rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hT0_pos]
            calc
              Real.pi * T0 * |y ω i| ≤ Real.pi * (c / r) * r := by
                gcongr
              _ = Real.pi * c := by field_simp [hr.ne']
              _ ≤ Real.pi * (1 / 2) := by gcongr
              _ = Real.pi / 2 := by ring
          have hsinc : 2 / Real.pi ≤ Real.sinc (Real.pi * T0 * y ω i) :=
            two_div_pi_le_sinc harg_le
          have hsinc_sq : (2 / Real.pi) ^ 2 ≤ Real.sinc (Real.pi * T0 * y ω i) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hsinc 2
          rw [euclideanFejerKernel_of_pos hT0_pos]
          calc
            (4 * c / Real.pi ^ 2) * r⁻¹ = T0 * (2 / Real.pi) ^ 2 := by
              simp only [T0]
              ring
            _ ≤ T0 * Real.sinc (Real.pi * T0 * y ω i) ^ 2 :=
              mul_le_mul_of_nonneg_left hsinc_sq hT0_pos.le
    set K0 : ℝ := (Real.pi ^ 2 / (4 * c)) ^ d
    have hK0_pos : 0 < K0 := pow_pos (div_pos (sq_pos_of_pos Real.pi_pos) (by positivity)) d
    have hpt_le : ∀ ω : Ω,
        Sm.indicator (fun _ ↦ (1 : ℝ)) ω ≤
          (K0 * r ^ d) * mEuclideanFejerKernel T (y ω) := by
      intro ω
      by_cases hω : ω ∈ Sm
      · rw [Set.indicator_of_mem hω]
        have hmul := mul_le_mul_of_nonneg_left (hfejer_lb ω hω) (by positivity : 0 ≤ K0 * r ^ d)
        have hinv : K0 * r ^ d * ((4 * c / Real.pi ^ 2) * r⁻¹) ^ d = 1 := by
          dsimp only [K0]
          have h1 : Real.pi ^ 2 / (4 * c) * r * ((4 * c / Real.pi ^ 2) * r⁻¹) = 1 := by
            field_simp [hc_pos.ne', hr.ne', Real.pi_ne_zero]
          rw [← mul_pow, ← mul_pow, h1, one_pow]
        linarith
      · rw [Set.indicator_of_notMem hω]
        exact mul_nonneg (by positivity) (mEuclideanFejerKernel_nonneg T (y ω))
    have hfejer_int : Integrable (fun ω ↦ mEuclideanFejerKernel T (y ω)) P := by
      refine (integrable_const (∏ i : Fin d, T i)).mono' ?_ (ae_of_all P fun ω ↦ ?_)
      · exact ((continuous_mEuclideanFejerKernel T).measurable.comp
          hy_meas).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mEuclideanFejerKernel_nonneg T (y ω))]
        exact mEuclideanFejerKernel_le (fun i ↦ (hT_pos i).le) (y ω)
    have hPR_le : P.real Sm ≤ (K0 * r ^ d) * ∫ ω, mEuclideanFejerKernel T (y ω) ∂P := by
      rw [← integral_indicator_one hSm_meas]
      calc
        ∫ ω, Sm.indicator (fun _ ↦ (1 : ℝ)) ω ∂P
          ≤ ∫ ω, (K0 * r ^ d) * mEuclideanFejerKernel T (y ω) ∂P :=
            integral_mono ((integrable_const 1).indicator hSm_meas) (hfejer_int.const_mul _) hpt_le
        _ = (K0 * r ^ d) * ∫ ω, mEuclideanFejerKernel T (y ω) ∂P := integral_const_mul _ _
    let F : Ω → (Fin d → ℝ) → ℂ := fun ω ξ ↦
      (mEuclideanBartlettWeight T ξ : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, ξ i * y ω i)
    have hF_meas : Measurable (Function.uncurry F) := by
      have hbw : Measurable fun p : Ω × (Fin d → ℝ) ↦ (mEuclideanBartlettWeight T p.2 : ℂ) :=
        Complex.continuous_ofReal.measurable.comp
          ((continuous_mEuclideanBartlettWeight T).measurable.comp measurable_snd)
      have hphase : Measurable fun p : Ω × (Fin d → ℝ) ↦
          ∑ i : Fin d, p.2 i * y p.1 i :=
        Finset.measurable_sum _ fun i _ ↦
          ((measurable_pi_apply i).comp measurable_snd).mul
            ((measurable_pi_apply i).comp (hy_meas.comp measurable_fst))
      have hexp : Measurable fun p : Ω × (Fin d → ℝ) ↦
          Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, p.2 i * y p.1 i) :=
        Complex.continuous_exp.measurable.comp
          (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hphase))
      exact hbw.mul hexp
    have hF_int : Integrable (Function.uncurry F) (P.prod volume) := by
      refine ((integrable_mEuclideanBartlettWeight T).comp_snd P).mono'
        hF_meas.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
      dsimp only [Function.uncurry]
      have hphase_norm :
          ‖Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, p.2 i * y p.1 i)‖ = 1 := by
        have hcast :
            2 * (Real.pi : ℂ) * Complex.I * ((∑ i : Fin d, p.2 i * y p.1 i : ℝ) : ℂ) =
              ((2 * Real.pi * ∑ i : Fin d, p.2 i * y p.1 i : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
        rw [hcast, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hphase_norm, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (mEuclideanBartlettWeight_nonneg T p.2)]
    have hswap :
        ∫ ω, (mEuclideanFejerKernel T (y ω) : ℂ) ∂P =
          ∫ ξ : Fin d → ℝ, ∫ ω, F ω ξ ∂P := by
      have hrep : ∀ ω : Ω, (mEuclideanFejerKernel T (y ω) : ℂ) = ∫ ξ : Fin d → ℝ, F ω ξ :=
        fun ω ↦ (integral_mEuclideanBartlettWeight_mul_cexp hT_pos (y ω)).symm
      simp_rw [hrep]
      exact integral_integral_swap hF_int
    have hinner_eq : ∀ ξ : Fin d → ℝ,
        ∫ ω, F ω ξ ∂P =
          (mEuclideanBartlettWeight T ξ : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, ξ i * x i) *
            ∫ ω, Complex.exp ((⟪(2 * Real.pi) • WithLp.toLp 2 ξ, Xm ω⟫ : ℂ) * Complex.I) ∂P := by
      intro ξ
      have hfac : ∀ ω : Ω,
          F ω ξ =
            ((mEuclideanBartlettWeight T ξ : ℂ) *
              Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin d, ξ i * x i)) *
              Complex.exp ((⟪(2 * Real.pi) • WithLp.toLp 2 ξ, Xm ω⟫ : ℂ) * Complex.I) := by
        intro ω
        dsimp only [F, y]
        conv_rhs => rw [mul_assoc, ← Complex.exp_add]
        congr 2
        have hdot :
            (⟪(2 * Real.pi) • WithLp.toLp 2 ξ, Xm ω⟫ : ℝ) =
              2 * Real.pi * ∑ i : Fin d, ξ i * Xm ω i := by
          rw [PiLp.inner_apply]
          simp only [RCLike.inner_apply, conj_trivial, PiLp.smul_apply, smul_eq_mul,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        rw [hdot]
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        push_cast
        ring
      simp_rw [hfac, integral_const_mul]
    have hnorm_inner : ∀ ξ : Fin d → ℝ,
        ‖∫ ω, F ω ξ ∂P‖ =
          mEuclideanBartlettWeight T ξ *
            ‖∫ ω, Complex.exp
              ((⟪(2 * Real.pi) • WithLp.toLp 2 ξ, Xm ω⟫ : ℂ) * Complex.I) ∂P‖ := by
      intro ξ
      rw [hinner_eq ξ, norm_mul, norm_mul]
      have hphase_norm :
          ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((∑ i : Fin d, ξ i * x i : ℝ) : ℂ))‖ =
            1 := by
        have hcast :
            -2 * (Real.pi : ℂ) * Complex.I * ((∑ i : Fin d, ξ i * x i : ℝ) : ℂ) =
              ((-2 * Real.pi * ∑ i : Fin d, ξ i * x i : ℝ) : ℂ) * Complex.I := by
          push_cast
          ring
        rw [hcast, Complex.norm_exp_ofReal_mul_I]
      rw [hphase_norm, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (mEuclideanBartlettWeight_nonneg T ξ)]
    let B : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-T0) T0
    have hB_compact : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
    let g : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun t ↦ ‖∫ ω, Complex.exp ((⟪t, Xm ω⟫ : ℂ) * Complex.I) ∂P‖
    have hg_cont : Continuous g := (continuous_charFun_euclidean P hXm_meas.aemeasurable).norm
    have h_int_fejer_le :
        ∫ ω, mEuclideanFejerKernel T (y ω) ∂P ≤
          ∫ ξ in B, g ((2 * Real.pi) • WithLp.toLp 2 ξ) := by
      have hnonneg_int : 0 ≤ ∫ ω, mEuclideanFejerKernel T (y ω) ∂P :=
        integral_nonneg fun ω ↦ mEuclideanFejerKernel_nonneg T (y ω)
      have hnorm_eq :
          ∫ ω, mEuclideanFejerKernel T (y ω) ∂P =
            ‖∫ ω, (mEuclideanFejerKernel T (y ω) : ℂ) ∂P‖ := by
        rw [integral_complex_ofReal, Complex.norm_real, Real.norm_of_nonneg hnonneg_int]
      have hswap_norm :
          ‖∫ ω, (mEuclideanFejerKernel T (y ω) : ℂ) ∂P‖ ≤
            ∫ ξ : Fin d → ℝ, ‖∫ ω, F ω ξ ∂P‖ := by
        rw [hswap]
        exact norm_integral_le_integral_norm _
      have hvanish : ∀ ξ ∉ B, ‖∫ ω, F ω ξ ∂P‖ = 0 := by
        intro ξ hξ
        simp only [B, Set.mem_univ_pi, Set.mem_Icc, not_forall] at hξ
        obtain ⟨i, hi⟩ := hξ
        have hle_abs : T0 ≤ |ξ i| := by
          rcases lt_or_ge (ξ i) (-T0) with hlt | hge
          · rw [abs_of_neg (by linarith)]
            linarith
          · have hgt : T0 < ξ i := by
              by_contra hle
              exact hi ⟨hge, not_lt.mp hle⟩
            rw [abs_of_pos (lt_trans hT0_pos hgt)]
            exact hgt.le
        have hbw0 : mEuclideanBartlettWeight T ξ = 0 := by
          rw [mEuclideanBartlettWeight_def]
          exact Finset.prod_eq_zero (Finset.mem_univ i)
            (euclideanBartlettWeight_of_le_abs hle_abs)
        rw [hnorm_inner ξ, hbw0, zero_mul]
      have hg_pi_cont : Continuous fun ξ : Fin d → ℝ ↦ g ((2 * Real.pi) • WithLp.toLp 2 ξ) :=
        hg_cont.comp ((continuous_const_smul _).comp (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)))
      calc
        ∫ ω, mEuclideanFejerKernel T (y ω) ∂P
          ≤ ∫ ξ : Fin d → ℝ, ‖∫ ω, F ω ξ ∂P‖ := hnorm_eq.symm ▸ hswap_norm
        _ = ∫ ξ in B, ‖∫ ω, F ω ξ ∂P‖ :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero hvanish).symm
        _ ≤ ∫ ξ in B, g ((2 * Real.pi) • WithLp.toLp 2 ξ) := by
          refine setIntegral_mono_on (hF_int.integral_prod_right.norm.integrableOn)
            (hg_pi_cont.continuousOn.integrableOn_compact hB_compact) hB_compact.measurableSet ?_
          intro ξ _
          rw [hnorm_inner ξ]
          exact mul_le_of_le_one_left (norm_nonneg _) (mEuclideanBartlettWeight_le_one T ξ)
    let e : (Fin d → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin d) := MeasurableEquiv.toLp 2 (Fin d → ℝ)
    have he_mp : MeasurePreserving e.symm :=
      EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
    have h_euc_eq :
        ∫ ξ in B, g ((2 * Real.pi) • WithLp.toLp 2 ξ) =
          ∫ u in e.symm ⁻¹' B, g ((2 * Real.pi) • u) := by
      rw [← he_mp.setIntegral_preimage_emb e.symm.measurableEmbedding
        (fun ξ ↦ g ((2 * Real.pi) • WithLp.toLp 2 ξ)) B]
      refine setIntegral_congr_fun (he_mp.measurable (hB_compact.measurableSet)) fun u _ ↦ ?_
      rfl
    have h_smul_eq :
        ∫ u in e.symm ⁻¹' B, g ((2 * Real.pi) • u) =
          ((2 * Real.pi) ^ d)⁻¹ * ∫ t in (2 * Real.pi) • (e.symm ⁻¹' B), g t := by
      have h2pi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
      rw [Measure.setIntegral_comp_smul_of_pos volume g (e.symm ⁻¹' B) h2pi, smul_eq_mul,
        finrank_euclideanSpace_fin]
    have h_sub_ball :
        (2 * Real.pi) • (e.symm ⁻¹' B) ⊆
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (ε / r) := by
      rintro t ⟨u, hu, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      have hu_norm_sq : ‖u‖ ^ 2 ≤ d * T0 ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        calc
          ∑ i : Fin d, (u i) ^ 2 ≤ ∑ _i : Fin d, T0 ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hui : u i ∈ Set.Icc (-T0) T0 := hu i (Set.mem_univ i)
            have habs : |u i| ≤ T0 := abs_le.mpr hui
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
          _ = d * T0 ^ 2 := by simp
      have hu_norm : ‖u‖ ≤ Real.sqrt d * T0 := by
        have hsqrt := Real.sqrt_le_sqrt hu_norm_sq
        rwa [Real.sqrt_sq (norm_nonneg u), Real.sqrt_mul (Nat.cast_nonneg d),
          Real.sqrt_sq hT0_pos.le] at hsqrt
      calc
        (2 * Real.pi) * ‖u‖ ≤ (2 * Real.pi) * (Real.sqrt d * T0) :=
          mul_le_mul_of_nonneg_left hu_norm (by positivity)
        _ = (2 * Real.pi * Real.sqrt d * c) / r := by
          simp only [T0]
          ring
        _ ≤ (2 * Real.pi * Real.sqrt d * (ε / (2 * Real.pi * Real.sqrt d))) / r := by
          gcongr
        _ = ε / r := by
          have hnz : 2 * Real.pi * Real.sqrt d ≠ 0 := by positivity
          field_simp [hnz]
    have h_ball_int : IntegrableOn g (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (ε / r)) :=
      integrableOn_closedBall_norm_charFun P hXm_meas.aemeasurable (ε / r)
    have h_mono_ball :
        ∫ t in (2 * Real.pi) • (e.symm ⁻¹' B), g t ≤
          ∫ t in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (ε / r), g t :=
      setIntegral_mono_set h_ball_int (ae_of_all _ fun t ↦ norm_nonneg _)
        h_sub_ball.eventuallySubset
    have hconst_eq : K0 * r ^ d * ((2 * Real.pi) ^ d)⁻¹ = esseenConst d ε * r ^ d := by
      have hd0 : d ≠ 0 := hd.ne'
      simp only [esseenConst, hd0, ↓reduceIte, K0, c]
      rw [mul_right_comm, ← div_eq_mul_inv, ← div_pow]
      congr 2
      field_simp [Real.pi_ne_zero, hc_pos.ne']
      norm_num
    calc
      P.real Sm ≤ (K0 * r ^ d) * ∫ ω, mEuclideanFejerKernel T (y ω) ∂P := hPR_le
      _ ≤ (K0 * r ^ d) * ∫ ξ in B, g ((2 * Real.pi) • WithLp.toLp 2 ξ) :=
        mul_le_mul_of_nonneg_left h_int_fejer_le (by positivity)
      _ = (K0 * r ^ d) * (((2 * Real.pi) ^ d)⁻¹ * ∫ t in (2 * Real.pi) • (e.symm ⁻¹' B), g t) := by
        rw [h_euc_eq, h_smul_eq]
      _ = (K0 * r ^ d * ((2 * Real.pi) ^ d)⁻¹) * ∫ t in (2 * Real.pi) • (e.symm ⁻¹' B), g t := by
        ring
      _ ≤ (esseenConst d ε * r ^ d) *
          ∫ t in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (ε / r), g t := by
        rw [hconst_eq]
        exact mul_le_mul_of_nonneg_left h_mono_ball
          (mul_nonneg (esseenConst_pos d hε).le (pow_nonneg hr.le d))

/-- Supremum form of the multidimensional Esseen concentration inequality on `ℝ^d`. -/
theorem iSup_esseen_concentration_inequality (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ κ > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {X : Ω → EuclideanSpace ℝ (Fin d)}, AEMeasurable X P →
      ∀ {r : ℝ}, 0 < r →
        ⨆ x : EuclideanSpace ℝ (Fin d), P.real {ω | ‖X ω - x‖ ≤ r} ≤
          κ * r ^ d *
            ∫ t in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (ε / r),
              ‖∫ ω, Complex.exp ((⟪t, X ω⟫ : ℂ) * Complex.I) ∂P‖ := by
  obtain ⟨κ, hκ, hbound⟩ := esseen_concentration_inequality d hε
  refine ⟨κ, hκ, ?_⟩
  intro Ω _ P _ X hXm r hr
  exact ciSup_le fun x ↦ hbound P hXm hr x

end Esseen

/-! ### Multidimensional Kolmogorov–Rogozin inequality -/

section KolmogorovRogozin

private lemma charFun_sum_range_eq_pow {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {d : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hXm : ∀ k, AEMeasurable (X k) P)
    (hindep : iIndepFun X P) (hident : ∀ k, IdentDistrib (X k) (X 0) P P)
    (n : ℕ) (t : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, Complex.exp ((⟪t, ∑ k ∈ Finset.range n, X k ω⟫ : ℂ) * Complex.I) ∂P =
      (∫ ω, Complex.exp ((⟪t, X 0 ω⟫ : ℂ) * Complex.I) ∂P) ^ n := by
  have hind_fin : iIndepFun (fun k : Fin n ↦ X k.val) P :=
    hindep.precomp Fin.val_injective
  let f : EuclideanSpace ℝ (Fin d) → ℂ := fun v ↦ Complex.exp ((⟪t, v⟫ : ℂ) * Complex.I)
  have hf_cont : Continuous f :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).mul_const
        Complex.I)
  have heq :
      (fun ω ↦ Complex.exp ((⟪t, ∑ k ∈ Finset.range n, X k ω⟫ : ℂ) * Complex.I)) =
        fun ω ↦ ∏ k : Fin n, f (X k.val ω) := by
    ext ω
    rw [inner_sum, ← Fin.sum_univ_eq_sum_range (fun k ↦ ⟪t, X k ω⟫), Complex.ofReal_sum,
      Finset.sum_mul, Complex.exp_sum]
  rw [heq, hind_fin.integral_fun_prod_comp (fun k ↦ hXm k.val)
    (fun _ ↦ hf_cont.stronglyMeasurable.aestronglyMeasurable)]
  have hid_term : ∀ k : Fin n,
      ∫ ω, f (X k.val ω) ∂P = ∫ ω, Complex.exp ((⟪t, X 0 ω⟫ : ℂ) * Complex.I) ∂P := by
    intro k
    exact ((hident k.val).comp hf_cont.measurable).integral_eq
  simp_rw [hid_term, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma integrable_exp_neg_mul_norm_sq (d : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-b * ‖u‖ ^ 2)) := by
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℝ) := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have he_mp : MeasurePreserving e :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hpi : Integrable (fun v : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (-b * (v i) ^ 2)) :=
    Integrable.fintype_prod fun _ ↦ integrable_exp_neg_mul_sq hb
  have hcomp :
      (fun u : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-b * ‖u‖ ^ 2)) =
        (fun v : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (-b * (v i) ^ 2)) ∘ e := by
    ext u
    dsimp only [Function.comp_apply]
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Real.exp_sum]
    rfl
  rw [hcomp]
  exact (he_mp.integrable_comp_emb e.measurableEmbedding).mpr hpi

private lemma integral_exp_neg_mul_norm_sq (d : ℕ) (b : ℝ) :
    ∫ u : EuclideanSpace ℝ (Fin d), Real.exp (-b * ‖u‖ ^ 2) =
      (Real.sqrt (Real.pi / b)) ^ d := by
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℝ) := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have he_mp : MeasurePreserving e :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hcomp : ∀ u : EuclideanSpace ℝ (Fin d),
      Real.exp (-b * ‖u‖ ^ 2) = ∏ i : Fin d, Real.exp (-b * (e u i) ^ 2) := by
    intro u
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Real.exp_sum]
    rfl
  simp_rw [hcomp]
  rw [he_mp.integral_comp e.measurableEmbedding
    (fun v : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (-b * (v i) ^ 2)),
    integral_fintype_prod_volume_eq_prod (fun _ t ↦ Real.exp (-b * t ^ 2)),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, integral_gaussian b]

private lemma kolmogorov_rogozin_real_pos {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hXm : ∀ k, AEMeasurable (X k) P) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hnd : IsNonDegenerateReal P (X 0))
    {r : ℝ} (hr : 0 < r) :
    ∃ C > 0, ∀ n ≥ 1, ∀ x : EuclideanSpace ℝ (Fin d),
      P.real {ω | ‖(∑ k ∈ Finset.range n, X k ω) - x‖ ≤ r} ≤
        C / (n : ℝ) ^ ((d : ℝ) / 2) := by
  obtain ⟨δ, hδ, κ, hκ, hpetrov⟩ := petrov_charFun_bound P (hXm 0) hnd
  have hε : 0 < r * δ := mul_pos hr hδ
  obtain ⟨K, hK, hesseen⟩ := esseen_concentration_inequality d hε
  let I : ℝ := ∫ u : EuclideanSpace ℝ (Fin d), Real.exp (-(κ / 2) * ‖u‖ ^ 2)
  have hI_eq : I = (Real.sqrt (Real.pi / (κ / 2))) ^ d :=
    integral_exp_neg_mul_norm_sq d (κ / 2)
  have hI_pos : 0 < I := by
    rw [hI_eq]
    exact pow_pos (Real.sqrt_pos.mpr (div_pos Real.pi_pos (half_pos hκ))) d
  refine ⟨K * r ^ d * I, by positivity, fun n hn x ↦ ?_⟩
  have hSm : AEMeasurable (fun ω ↦ ∑ k ∈ Finset.range n, X k ω) P :=
    Finset.aemeasurable_fun_sum _ fun k _ ↦ hXm k
  have hess := hesseen P hSm hr x
  have heps_div : r * δ / r = δ := by field_simp [hr.ne']
  rw [heps_div] at hess
  have hchar_le : ∀ t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) δ,
      ‖∫ ω, Complex.exp ((⟪t, ∑ k ∈ Finset.range n, X k ω⟫ : ℂ) * Complex.I) ∂P‖ ≤
        Real.exp (-(κ / 2) * ‖Real.sqrt n • t‖ ^ 2) := by
    intro t ht
    rw [Metric.mem_closedBall, dist_zero_right] at ht
    rw [charFun_sum_range_eq_pow P hXm hindep hident n t, norm_pow]
    have hpt := (hpetrov t ht).1.trans (hpetrov t ht).2
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hpt n
    rw [← Real.exp_nat_mul] at hpow
    refine hpow.trans_eq ?_
    congr 1
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg n), mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg n)]
    ring
  have h_ball_int1 :
      IntegrableOn
        (fun t : EuclideanSpace ℝ (Fin d) ↦
          ‖∫ ω, Complex.exp ((⟪t, ∑ k ∈ Finset.range n, X k ω⟫ : ℂ) * Complex.I) ∂P‖)
        (Metric.closedBall 0 δ) :=
    integrableOn_closedBall_norm_charFun P hSm δ
  have h_ball_int2 :
      IntegrableOn
        (fun t : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(κ / 2) * ‖Real.sqrt n • t‖ ^ 2))
        (Metric.closedBall 0 δ) := by
    refine Continuous.continuousOn ?_ |>.integrableOn_compact (isCompact_closedBall 0 δ)
    exact Real.continuous_exp.comp
      (continuous_const.mul ((continuous_const_smul (Real.sqrt n)).norm.pow 2))
  have h_int_mono :
      ∫ t in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) δ,
        ‖∫ ω, Complex.exp ((⟪t, ∑ k ∈ Finset.range n, X k ω⟫ : ℂ) * Complex.I) ∂P‖ ≤
        ∫ t in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) δ,
          Real.exp (-(κ / 2) * ‖Real.sqrt n • t‖ ^ 2) :=
    setIntegral_mono_on h_ball_int1 h_ball_int2 measurableSet_closedBall hchar_le
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have h_chg :
      ∫ t in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) δ,
        Real.exp (-(κ / 2) * ‖Real.sqrt n • t‖ ^ 2) =
        ((n : ℝ) ^ ((d : ℝ) / 2))⁻¹ *
          ∫ u in Real.sqrt n • Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) δ,
            Real.exp (-(κ / 2) * ‖u‖ ^ 2) := by
    rw [Measure.setIntegral_comp_smul_of_pos volume
      (fun u : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(κ / 2) * ‖u‖ ^ 2))
      (Metric.closedBall 0 δ) hsqrt_pos, smul_eq_mul, finrank_euclideanSpace_fin]
    congr 2
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 2 : ℝ)) d,
      ← Real.rpow_mul hn_pos.le]
    ring_nf
  have h_set_le :
      ∫ u in Real.sqrt n • Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) δ,
        Real.exp (-(κ / 2) * ‖u‖ ^ 2) ≤ I :=
    setIntegral_le_integral (integrable_exp_neg_mul_norm_sq d (half_pos hκ))
      (ae_of_all _ fun u ↦ (Real.exp_pos _).le)
  calc
    P.real {ω | ‖(∑ k ∈ Finset.range n, X k ω) - x‖ ≤ r}
      ≤ K * r ^ d *
          ∫ t in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) δ,
            ‖∫ ω, Complex.exp ((⟪t, ∑ k ∈ Finset.range n, X k ω⟫ : ℂ) * Complex.I) ∂P‖ :=
        hess
    _ ≤ K * r ^ d *
          (((n : ℝ) ^ ((d : ℝ) / 2))⁻¹ *
            ∫ u in Real.sqrt n • Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) δ,
              Real.exp (-(κ / 2) * ‖u‖ ^ 2)) := by
        gcongr
        exact h_int_mono.trans_eq h_chg
    _ ≤ K * r ^ d * (((n : ℝ) ^ ((d : ℝ) / 2))⁻¹ * I) := by
        gcongr
    _ = K * r ^ d * I / (n : ℝ) ^ ((d : ℝ) / 2) := by
        rw [div_eq_mul_inv]
        ring

/-- Multidimensional Kolmogorov–Rogozin inequality for i.i.d. non-degenerate random vectors in
`ℝ^d`, without any moment assumption. -/
theorem kolmogorov_rogozin_real {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hXm : ∀ k, AEMeasurable (X k) P) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hnd : IsNonDegenerateReal P (X 0))
    (r : ℝ) :
    ∃ C > 0, ∀ n ≥ 1, ∀ x : EuclideanSpace ℝ (Fin d),
      P.real {ω | ‖(∑ k ∈ Finset.range n, X k ω) - x‖ ≤ r} ≤
        C / (n : ℝ) ^ ((d : ℝ) / 2) := by
  have hr' : 0 < max r 1 := lt_of_lt_of_le zero_lt_one (le_max_right r 1)
  obtain ⟨C, hC, hbound⟩ := kolmogorov_rogozin_real_pos P hXm hindep hident hnd hr'
  refine ⟨C, hC, fun n hn x ↦ ?_⟩
  have hsub :
      {ω | ‖(∑ k ∈ Finset.range n, X k ω) - x‖ ≤ r} ⊆
        {ω | ‖(∑ k ∈ Finset.range n, X k ω) - x‖ ≤ max r 1} :=
    fun ω hω ↦ le_trans hω (le_max_left r 1)
  exact (measureReal_mono hsub).trans (hbound n hn x)

/-- Supremum form of the multidimensional Kolmogorov–Rogozin inequality for i.i.d. non-degenerate
random vectors in `ℝ^d`. -/
theorem iSup_kolmogorov_rogozin_real {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hXm : ∀ k, AEMeasurable (X k) P) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hnd : IsNonDegenerateReal P (X 0))
    (r : ℝ) :
    ∃ C > 0, ∀ n ≥ 1,
      ⨆ x : EuclideanSpace ℝ (Fin d),
        P.real {ω | ‖(∑ k ∈ Finset.range n, X k ω) - x‖ ≤ r} ≤
          C / (n : ℝ) ^ ((d : ℝ) / 2) := by
  obtain ⟨C, hC, hbound⟩ := kolmogorov_rogozin_real P hXm hindep hident hnd r
  exact ⟨C, hC, fun n hn ↦ ciSup_le fun x ↦ hbound n hn x⟩

private noncomputable def realProjCLM (d : ℕ) (a b : ℝ) :
    EuclideanSpace ℂ (Fin d) →+ EuclideanSpace ℝ (Fin d) where
  toFun v := WithLp.toLp 2 fun i ↦ a * (v i).re + b * (v i).im
  map_zero' := by
    ext i
    simp
  map_add' u v := by
    ext i
    simp [Complex.add_re, Complex.add_im]
    ring

private lemma continuous_realProjCLM (d : ℕ) (a b : ℝ) : Continuous (realProjCLM d a b) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  exact (continuous_const.mul (Complex.continuous_re.comp (PiLp.continuous_apply 2 _ i))).add
    (continuous_const.mul (Complex.continuous_im.comp (PiLp.continuous_apply 2 _ i)))

private lemma norm_realProjCLM_le {d : ℕ} {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1)
    (v : EuclideanSpace ℂ (Fin d)) : ‖realProjCLM d a b v‖ ≤ ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hvi : ‖v i‖ ^ 2 = (v i).re ^ 2 + (v i).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  change (a * (v i).re + b * (v i).im) ^ 2 ≤ ‖v i‖ ^ 2
  rw [hvi]
  nlinarith [sq_nonneg (a * (v i).im - b * (v i).re)]

/-- Multidimensional Kolmogorov–Rogozin inequality for i.i.d. non-degenerate random vectors in
`ℂ^d`, without any moment assumption. -/
theorem kolmogorov_rogozin_complex {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} {X : ℕ → Ω → EuclideanSpace ℂ (Fin d)}
    (hXm : ∀ k, AEMeasurable (X k) P) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hnd : IsNonDegenerateVec P (X 0))
    (r : ℝ) :
    ∃ C > 0, ∀ n ≥ 1, ∀ x : EuclideanSpace ℂ (Fin d),
      P.real {ω | ‖(∑ k ∈ Finset.range n, X k ω) - x‖ ≤ r} ≤
        C / (n : ℝ) ^ ((d : ℝ) / 2) := by
  obtain ⟨a, b, hab, hnd_re⟩ := exists_real_comb_isNonDegenerate P (hXm 0) hnd
  let π : EuclideanSpace ℂ (Fin d) →+ EuclideanSpace ℝ (Fin d) := realProjCLM d a b
  have hπ_meas : Measurable π := (continuous_realProjCLM d a b).measurable
  let Y : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun k ω ↦ π (X k ω)
  have hYm : ∀ k, AEMeasurable (Y k) P := fun k ↦ hπ_meas.comp_aemeasurable (hXm k)
  have hindepY : iIndepFun Y P := hindep.comp (fun _ ↦ π) (fun _ ↦ hπ_meas)
  have hidentY : ∀ k, IdentDistrib (Y k) (Y 0) P P := fun k ↦ (hident k).comp hπ_meas
  obtain ⟨C, hC, hbound⟩ := kolmogorov_rogozin_real P hYm hindepY hidentY hnd_re r
  refine ⟨C, hC, fun n hn x ↦ ?_⟩
  have hsub :
      {ω | ‖(∑ k ∈ Finset.range n, X k ω) - x‖ ≤ r} ⊆
        {ω | ‖(∑ k ∈ Finset.range n, Y k ω) - π x‖ ≤ r} := by
    intro ω hω
    have hdiff : (∑ k ∈ Finset.range n, Y k ω) - π x = π ((∑ k ∈ Finset.range n, X k ω) - x) := by
      rw [map_sub, map_sum]
    exact (hdiff ▸ norm_realProjCLM_le hab _).trans hω
  exact (measureReal_mono hsub).trans (hbound n hn (π x))

/-- Supremum form of the multidimensional Kolmogorov–Rogozin inequality for i.i.d. non-degenerate
random vectors in `ℂ^d`. -/
theorem iSup_kolmogorov_rogozin_complex {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {d : ℕ} {X : ℕ → Ω → EuclideanSpace ℂ (Fin d)}
    (hXm : ∀ k, AEMeasurable (X k) P) (hindep : iIndepFun X P)
    (hident : ∀ k, IdentDistrib (X k) (X 0) P P) (hnd : IsNonDegenerateVec P (X 0))
    (r : ℝ) :
    ∃ C > 0, ∀ n ≥ 1,
      ⨆ x : EuclideanSpace ℂ (Fin d),
        P.real {ω | ‖(∑ k ∈ Finset.range n, X k ω) - x‖ ≤ r} ≤
          C / (n : ℝ) ^ ((d : ℝ) / 2) := by
  obtain ⟨C, hC, hbound⟩ := kolmogorov_rogozin_complex P hXm hindep hident hnd r
  exact ⟨C, hC, fun n hn ↦ ciSup_le fun x ↦ hbound n hn x⟩

end KolmogorovRogozin

end Papers.arxiv_2301_06973
